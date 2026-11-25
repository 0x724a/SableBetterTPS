// Formal-Spec: formal/SableBetterTpsVerify/TwoPhaseStorage.lean sha256:2e776df03c02a85dcdde8f4a82556fa00770215f093e7ac86d5662f1953f4554
package com.moepus.sablebettertps.mixin.storage;

import dev.ryanhcode.sable.sublevel.storage.serialization.SubLevelData;
import java.util.ArrayList;
import java.util.List;
import java.util.UUID;
import org.spongepowered.asm.mixin.Mixin;
import org.spongepowered.asm.mixin.injection.At;
import org.spongepowered.asm.mixin.injection.ModifyVariable;

@Mixin(value = SubLevelData.class, remap = false)
abstract class SubLevelDataMixin {
    @ModifyVariable(method = "<init>", at = @At("HEAD"), argsOnly = true)
    private static List<UUID> sablebettertps$ownDependencies(List<UUID> ids) {
        return ids.isEmpty() ? ids : new ArrayList<>(ids);
    }
}
