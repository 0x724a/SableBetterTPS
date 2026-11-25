// Formal-Spec: formal/SableBetterTpsVerify/TwoPhaseStorage.lean sha256:2e776df03c02a85dcdde8f4a82556fa00770215f093e7ac86d5662f1953f4554
// Formal-Spec: formal/tla/AsyncTwoPhaseStorage.cfg sha256:12e2b46b84b1b1aeb230ad786855c8992f540cf46bff0a5a1cc4ca3338d69bfe
// Formal-Spec: formal/tla/AsyncTwoPhaseStorage.tla sha256:09eee253798ee6be2667fff02dd475672f835b5362eac07984a33fade4f02cab
package com.moepus.sablebettertps.mixin.storage;

import com.moepus.sablebettertps.storage.AsyncSaveScope;
import net.minecraft.server.level.ServerLevel;
import net.minecraft.util.ProgressListener;
import org.mixinlite.injector.MethodScope;
import org.spongepowered.asm.mixin.Mixin;
import org.spongepowered.asm.mixin.Unique;

@Mixin(ServerLevel.class)
abstract class ServerLevelSaveMixin {
    @MethodScope(method = "save(Lnet/minecraft/util/ProgressListener;ZZ)V", exit = "sablebettertps$endSave")
    private Boolean sablebettertps$beginSave(ProgressListener listener, boolean flush, boolean skip) {
        return AsyncSaveScope.enter(!flush);
    }

    @Unique
    private void sablebettertps$endSave(Boolean previous) {
        AsyncSaveScope.exit(previous);
    }
}
