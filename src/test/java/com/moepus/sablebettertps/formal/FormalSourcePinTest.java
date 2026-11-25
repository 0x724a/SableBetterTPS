// Formal-Spec: formal/SableBetterTpsVerify/SourcePin.lean sha256:0fa8da50882334ba5fb26e0cbcf511bb01239691e3970e6f4a208ebaa4323b94
package com.moepus.sablebettertps.formal;

import java.io.IOException;
import java.nio.file.*;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import static org.junit.jupiter.api.Assertions.*;

class FormalSourcePinTest {
    private final Path root = Path.of("").toAbsolutePath();

    @Test void checksEveryReciprocalDigest() throws IOException {
        SourcePins.verify(SourcePins.discover(root));
    }

    @Test void ignoresFormattingAndCommentsAndPreservesTokens() {
        equal("java", "\ufeff// Formal-Spec: pin\nint/**/a = x + y;", "int a=x+y;");
        equal("lean", "  def x := 1 /- /- note -/ note -/\n\n  -- note\n  def y := 2", "  def x:=1\n  def y:=2");
        equal("tla", "A == x (* (* note *) note *) + y", "A==x+y");
        equal("java", "double y = -1;", "double y=-1;");
        different("java", "double y=1e +9;", "double y=1e+9;");
        different("java", "return x;", "returnx;");
        different("java", "x + +y", "x++y");
        different("tla", "x < = y", "x <= y");
        different("lean", "by\n  exact h", "by\n    exact h");
        different("lean", "xs[0]", "xs [0]");
        different("lean", "(f x)[0]", "(f x) [0]");
        different("lean", "x.foo", "x .foo");
        different("lean", "f -1", "f - 1");
        different("lean", "f -1", "f-1");
        different("lean", "f! x", "f !x");
        different("lean", "s!\"hi\"", "s! \"hi\"");
    }

    @Test void distinguishesLeanSubscriptFromCoeFunApplicationAndChecksMixinManifest(@TempDir Path dir)
            throws IOException {
        String prelude = """
                structure Buffer where
                  slot : Nat
                instance : GetElem Buffer Nat Nat (fun _ _ => True) where
                  getElem b _ _ := b.slot
                instance : CoeFun Buffer (fun _ => List Nat → Nat) where
                  coe _ xs := xs.length + 6
                def xs : Buffer := ⟨3⟩
                """;
        String subscriptProg = prelude + "def result : Nat := xs[0]\n";
        String appProg = prelude + "def result : Nat := xs [0]\n";
        different("lean", subscriptProg, appProg);

        Path mixinDir = dir.resolve("src/main/java/com/moepus/sablebettertps/mixin/sample");
        Path resDir = dir.resolve("src/main/resources");
        Files.createDirectories(mixinDir);
        Files.createDirectories(resDir);
        Files.writeString(mixinDir.resolve("SampleMixin.java"), "@Mixin(Object.class) class SampleMixin {}\n");
        String validManifest = """
                {
                  "required": true,
                  "minVersion": "0.8",
                  "package": "com.moepus.sablebettertps.mixin",
                  "plugin": "com.moepus.sablebettertps.MixinPlugin",
                  "compatibilityLevel": "JAVA_21",
                  "mixins": ["sample.SampleMixin"],
                  "injectors": { "defaultRequire": 1 },
                  "overwrites": { "requireAnnotations": true }
                }
                """;
        Files.writeString(resDir.resolve("sablebettertps.mixins.json"),
                validManifest.replace("\"sample.SampleMixin\"", ""));
        assertThrows(IllegalStateException.class, () -> SourcePins.verifyMixinManifest(dir));
        Files.writeString(resDir.resolve("sablebettertps.mixins.json"),
                validManifest.replace("\"defaultRequire\": 1", "\"defaultRequire\": 0"));
        assertThrows(IllegalStateException.class, () -> SourcePins.verifyMixinManifest(dir));
        Files.writeString(resDir.resolve("sablebettertps.mixins.json"),
                validManifest.replace("\"requireAnnotations\": true", "\"requireAnnotations\": false"));
        assertThrows(IllegalStateException.class, () -> SourcePins.verifyMixinManifest(dir));
        Files.writeString(resDir.resolve("sablebettertps.mixins.json"),
                validManifest.replace("\"required\": true,", "\"required\": true, \"refmap\": \"extra.json\","));
        assertThrows(IllegalStateException.class, () -> SourcePins.verifyMixinManifest(dir));
        Files.writeString(resDir.resolve("sablebettertps.mixins.json"), validManifest);
        assertDoesNotThrow(() -> SourcePins.verifyMixinManifest(dir));
    }

    @Test void translatesJavaEscapesBeforeComments() {
        String escaped = "\\" + "u";
        String first = "int x=1; // ignored " + escaped + "000a x=2;";
        different("java", first, first.replace("x=2", "x=3"));
        equal("java", first, "int x=1; x=2;");
        equal("java", "a;" + escaped + "002f" + escaped + "002f x=3;", "a;");
        equal("java", "a;" + escaped + "uuu002f/ignored", "a;");
        different("java", "//" + "\\" + escaped + "000a x=2;", first);
        equal("java", "//" + escaped + "005c" + escaped + "000a x=2;", "x=2;");
    }

    @Test void preservesRawStringsAndTlaLayout() {
        for (String hashes : new String[]{"#", "##"}) {
            var first = "def x := r" + hashes + "\"a\" --first\"" + hashes;
            different("lean", first, first.replace("first", "second"));
        }
        different("tla", "[]P", "[ ]P");
        different("tla", "x \\in S", "x \\ in S");
        different("tla", "A == /\\ P\n     /\\ Q", "A == /\\ P\n       /\\ Q");
        different("tla", "A == /\\ P\n     /\\ Q", "A ==  /\\ P\n     /\\ Q");
    }

    @Test void retainsLiteralContentsAndQuotedNames() {
        different("java", "\"// not comment\"", "\"//  not comment\"");
        different("java", "char x=' ';", "char x='x';");
        different("java", "\"\"\"\n/*a*/\n\"\"\"", "\"\"\"\n/*b*/\n\"\"\"");
        different("lean", "x' := \"-- not comment\"", "x' := \"--  not comment\"");
        different("lean", "«a/-x-/»", "«a/-y-/»");
        different("tla", "\"\\\\* not comment\"", "\"\\\\*  not comment\"");
    }

    @Test void rejectsOneSidedChangesAndMissingEdges(@TempDir Path dir) throws IOException {
        String javaRel = "src/Sample.java", leanRel = "formal/Spec.lean", tlaRel = "formal/Spec.tla";
        String javaBody = "class Sample { int value = 1; }\n";
        String leanBody = "def check (q : Nat) :=\n  if q = 0 then 1 else q\n";
        String tlaBody = "Init ==\n  /\\ x = 0\n";
        String javaHash = SourcePins.digest(javaRel, javaBody);
        String leanHash = SourcePins.digest(leanRel, leanBody);
        String tlaHash = SourcePins.digest(tlaRel, tlaBody);

        var javaFile = dir.resolve(javaRel);
        var leanFile = dir.resolve(leanRel);
        var tlaFile = dir.resolve(tlaRel);
        Files.createDirectories(javaFile.getParent());
        Files.createDirectories(leanFile.getParent());
        String javaSource = "// Formal-Spec: " + leanRel + " sha256:" + leanHash + "\n"
                + "// Formal-Spec: " + tlaRel + " sha256:" + tlaHash + "\n" + javaBody;
        String leanSource = "-- Java-Source: " + javaRel + " sha256:" + javaHash + "\n" + leanBody;
        String tlaSource = "\\* Java-Source: " + javaRel + " sha256:" + javaHash + "\n" + tlaBody;
        Files.writeString(javaFile, javaSource);
        Files.writeString(leanFile, leanSource);
        Files.writeString(tlaFile, tlaSource);

        SourcePins.verifyReciprocal(SourcePins.discover(dir));
        assertThrows(IllegalStateException.class, () -> SourcePins.verify(SourcePins.discover(dir)));

        Files.writeString(javaFile, javaSource.replace("value = 1", "value = 2"));
        assertThrows(IllegalStateException.class, () -> SourcePins.verifyReciprocal(SourcePins.discover(dir)));
        Files.writeString(javaFile, javaSource);

        Files.writeString(leanFile, leanSource.replace("  if q = 0", "   if q = 0"));
        assertThrows(IllegalStateException.class, () -> SourcePins.verifyReciprocal(SourcePins.discover(dir)));
        Files.writeString(leanFile, leanSource);

        Files.writeString(tlaFile, tlaSource.replace("x = 0", "x = 1"));
        assertThrows(IllegalStateException.class, () -> SourcePins.verifyReciprocal(SourcePins.discover(dir)));
        Files.writeString(tlaFile, tlaSource);

        Files.writeString(leanFile, leanBody);
        assertThrows(IllegalStateException.class, () -> SourcePins.verifyReciprocal(SourcePins.discover(dir)));
    }

    private static void equal(String ext, String first, String second) {
        assertEquals(SourcePins.digest("test." + ext, first), SourcePins.digest("test." + ext, second));
    }

    private static void different(String ext, String first, String second) {
        assertNotEquals(SourcePins.digest("test." + ext, first), SourcePins.digest("test." + ext, second));
    }
}
