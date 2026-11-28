package com.moepus.sablebettertps.rapier;

import com.moepus.sablebettertps.storage.WovenClasses;
import dev.ryanhcode.sable.physics.impl.rapier.Rapier3D;
import java.lang.reflect.InvocationTargetException;
import java.util.Arrays;
import org.objectweb.asm.*;
import org.objectweb.asm.commons.GeneratorAdapter;

final class NativeFixture {
    static void run(String method) throws Throwable {
        var parent = NativeFixture.class.getClassLoader();
        var loader = new ClassLoader(parent) {
            @Override protected Class<?> loadClass(String name, boolean resolve) throws ClassNotFoundException {
                if (!(name.startsWith("com.moepus.sablebettertps.rapier.") && !name.equals(NativeFixture.class.getName())
                        || name.equals(Rapier3D.class.getName()) || name.endsWith(".RapierPhysicsScene")
                        || name.endsWith(".RapierContraptionAccess") || name.endsWith(".RapierVoxelColliderData") || name.endsWith(".SubLevelPhysicsSystem")
                        || name.endsWith(".RapierPhysicsPipeline") || name.endsWith(".RapierVoxelColliderBakery")))
                    return super.loadClass(name, resolve);
                var loaded = findLoadedClass(name);
                if (loaded != null) return loaded;
                try {
                    byte[] bytes;
                    if (name.startsWith("dev.ryanhcode.") || name.endsWith(".RapierContraptionAccess")) {
                        var node = WovenClasses.bytecode(parent.loadClass(name));
                        if (name.equals(Rapier3D.class.getName())) {
                            node.methods.removeIf(m -> m.name.equals("<clinit>"));
                            for (var nativeMethod : node.methods) {
                                if ((nativeMethod.access & Opcodes.ACC_NATIVE) == 0) continue;
                                if (Arrays.stream(RapierRuntimeTest.class.getDeclaredMethods()).noneMatch(
                                        hook -> hook.getName().equals(nativeMethod.name) && Type.getMethodDescriptor(hook).equals(nativeMethod.desc))) continue;
                                nativeMethod.access &= ~Opcodes.ACC_NATIVE;
                                var code = new GeneratorAdapter(nativeMethod, nativeMethod.access, nativeMethod.name, nativeMethod.desc);
                                code.loadArgs();
                                code.visitMethodInsn(Opcodes.INVOKESTATIC, Type.getInternalName(RapierRuntimeTest.class),
                                        nativeMethod.name, nativeMethod.desc, false);
                                code.returnValue();
                                code.endMethod();
                            }
                        }
                        var writer = new ClassWriter(ClassWriter.COMPUTE_MAXS);
                        node.accept(writer);
                        bytes = writer.toByteArray();
                    } else try (var in = parent.getResourceAsStream(name.replace('.', '/') + ".class")) {
                        bytes = in.readAllBytes();
                    }
                    return defineClass(name, bytes, 0, bytes.length);
                } catch (Exception ex) { throw new ClassNotFoundException(name, ex); }
            }
        };
        var test = loader.loadClass(RapierRuntimeTest.class.getName()).getDeclaredMethod(method);
        test.setAccessible(true);
        try { test.invoke(null); }
        catch (InvocationTargetException ex) { throw ex.getCause(); }
    }
}
