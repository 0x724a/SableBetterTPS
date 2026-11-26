// Formal-Spec: formal/SableBetterTpsVerify/AllocationScope.lean sha256:b0e69a183e4d456f2b63ec1c71aa886407ac03dfa45f61bddd9e07687c65b73e
package com.moepus.sablebettertps.mixin.lifecycle;

import com.llamalad7.mixinextras.injector.wrapmethod.WrapMethod;
import com.llamalad7.mixinextras.injector.wrapoperation.Operation;
import com.moepus.sablebettertps.assembly.SubLevelAllocationTracker;
import dev.ryanhcode.sable.api.sublevel.SubLevelContainer;
import dev.ryanhcode.sable.companion.math.Pose3d;
import dev.ryanhcode.sable.sublevel.SubLevel;
import dev.ryanhcode.sable.sublevel.storage.SubLevelRemovalReason;
import java.util.UUID;
import org.spongepowered.asm.mixin.Mixin;
import org.spongepowered.asm.mixin.injection.At;
import org.spongepowered.asm.mixin.injection.Inject;
import org.spongepowered.asm.mixin.injection.callback.CallbackInfoReturnable;

@Mixin(value = SubLevelContainer.class, remap = false)
abstract class SubLevelContainerAllocationMixin {
    @WrapMethod(method = "allocateSubLevel")
    private SubLevel sablebettertps$allocate(UUID id, int x, int z, Pose3d pose, Operation<SubLevel> allocate) {
        if (!SubLevelAllocationTracker.placing()) return allocate.call(id, x, z, pose);
        var container = (SubLevelContainer) (Object) this;
        var prior = container.getSubLevel(id);
        try {
            return allocate.call(id, x, z, pose);
        } catch (Throwable failure) {
            var partial = container.getSubLevel(id);
            if (prior == null && partial != null && container.getSubLevel(x, z) == partial) {
                try { container.removeSubLevel(partial, SubLevelRemovalReason.REMOVED); }
                catch (Throwable cleanup) { failure.addSuppressed(cleanup); }
            }
            throw failure;
        }
    }

    @Inject(method = "allocateNewSubLevel", at = @At("RETURN"))
    private void sablebettertps$recordAllocation(Pose3d pose, CallbackInfoReturnable<SubLevel> cir) {
        SubLevelAllocationTracker.recordAllocation(cir.getReturnValue());
    }
}
