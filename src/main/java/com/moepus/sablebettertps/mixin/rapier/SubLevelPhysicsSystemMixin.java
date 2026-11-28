// Formal-Spec: formal/SableBetterTpsVerify/VoxelMaterialDedup.lean sha256:3a1d41d3c7a6b45acbbc093c8ff3b4c40707fb1fbf3790197a02f1779b3f8f29
package com.moepus.sablebettertps.mixin.rapier;

import com.llamalad7.mixinextras.injector.wrapmethod.WrapMethod;
import com.llamalad7.mixinextras.injector.wrapoperation.Operation;
import com.moepus.sablebettertps.rapier.PoseHarvest;
import dev.ryanhcode.sable.api.physics.PhysicsPipeline;
import dev.ryanhcode.sable.api.physics.object.ArbitraryPhysicsObject;
import dev.ryanhcode.sable.api.sublevel.ServerSubLevelContainer;
import dev.ryanhcode.sable.api.sublevel.SubLevelContainer;
import dev.ryanhcode.sable.sublevel.system.SubLevelPhysicsSystem;
import java.util.Collection;
import org.spongepowered.asm.mixin.*;

@Mixin(value = SubLevelPhysicsSystem.class, priority = 900, remap = false)
abstract class SubLevelPhysicsSystemMixin {
    @Shadow public static boolean IN_PHYSICS_STEP;
    @Shadow public static SubLevelPhysicsSystem currentlySteppingSystem;
    @Shadow @Final private Collection<ArbitraryPhysicsObject> queuedWakeUps;

    @Shadow @Final private PhysicsPipeline pipeline;
    @Unique private static int sablebettertps$globalStepDepth;
    @Unique private int sablebettertps$stepDepth;

    @WrapMethod(method = "tick")
    private void sablebettertps$tick(SubLevelContainer container, Operation<Void> original) {
        if (sablebettertps$stepDepth > 0) {
            return;
        }
        boolean nested = sablebettertps$globalStepDepth > 0;
        boolean prevInStep = IN_PHYSICS_STEP;
        SubLevelPhysicsSystem prevSystem = currentlySteppingSystem;
        try {
            original.call(container);
        } finally {
            if (nested) {
                IN_PHYSICS_STEP = prevInStep;
                currentlySteppingSystem = prevSystem;
            } else if (sablebettertps$globalStepDepth == 0) {
                IN_PHYSICS_STEP = false;
                currentlySteppingSystem = null;
            }
        }
    }

    @WrapMethod(method = "updateAllPoses")
    private void sablebettertps$harvest(ServerSubLevelContainer container, Operation<Void> original) {
        var states = pipeline instanceof PoseHarvest harvest ? harvest.sablebettertps$beginPoseHarvest() : null;
        try {
            original.call(container);
        } finally {
            if (states != null) states.clear();
        }
    }

    @WrapMethod(method = "tickPipelinePhysics")
    private void sablebettertps$step(ServerSubLevelContainer container, Operation<Void> original) {
        if (sablebettertps$stepDepth > 0) {
            return;
        }
        boolean prevInStep = IN_PHYSICS_STEP;
        SubLevelPhysicsSystem prevSystem = currentlySteppingSystem;
        sablebettertps$globalStepDepth++;
        sablebettertps$stepDepth++;
        IN_PHYSICS_STEP = false;
        currentlySteppingSystem = (SubLevelPhysicsSystem) (Object) this;
        try {
            original.call(container);
        } finally {
            int localRem = --sablebettertps$stepDepth;
            int globalRem = --sablebettertps$globalStepDepth;
            if (localRem == 0) {
                queuedWakeUps.clear();
            }
            if (globalRem == 0) {
                IN_PHYSICS_STEP = false;
                currentlySteppingSystem = null;
            } else {
                IN_PHYSICS_STEP = prevInStep;
                currentlySteppingSystem = prevSystem;
            }
        }
    }
}
