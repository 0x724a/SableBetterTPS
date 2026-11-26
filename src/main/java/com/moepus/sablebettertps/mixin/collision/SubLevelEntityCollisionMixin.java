// Formal-Spec: formal/SableBetterTpsVerify/EntityCollisionPrune.lean sha256:58c466b13dad64b32a6fd25b30bc78326b084be46844ba0b3cb352a102782a21
package com.moepus.sablebettertps.mixin.collision;

import com.llamalad7.mixinextras.injector.ModifyExpressionValue;
import com.llamalad7.mixinextras.injector.ModifyReceiver;
import com.llamalad7.mixinextras.injector.wrapoperation.Operation;
import com.llamalad7.mixinextras.injector.wrapoperation.WrapOperation;
import com.moepus.sablebettertps.collision.CollisionScratchAccess;
import com.moepus.sablebettertps.collision.SubLevelVoxelScan;
import dev.ryanhcode.sable.api.math.LevelReusedVectors;
import dev.ryanhcode.sable.sublevel.SubLevel;
import dev.ryanhcode.sable.sublevel.entity_collision.SubLevelEntityCollision;
import it.unimi.dsi.fastutil.objects.ObjectSet;
import net.minecraft.core.BlockPos;
import net.minecraft.world.entity.Entity;
import net.minecraft.world.phys.Vec3;
import org.joml.Quaterniondc;
import org.mixinlite.injector.MethodScope;
import org.spongepowered.asm.mixin.Mixin;
import org.spongepowered.asm.mixin.Unique;
import org.spongepowered.asm.mixin.injection.At;

@Mixin(value = SubLevelEntityCollision.class, priority = 900, remap = false)
abstract class SubLevelEntityCollisionMixin {
    @MethodScope(method = "collide", exit = "sablebettertps$exitCollide", skipExitOnNull = true, remap = false)
    private static LevelReusedVectors sablebettertps$enterCollide(
            Entity entity,
            Vec3 collisionMotionMoj,
            Vec3 velocityMotionMoj,
            LevelReusedVectors sink) {
        if (sink != null) {
            ((CollisionScratchAccess) sink).sablebettertps$enterScope();
        }
        return sink;
    }

    @Unique
    private static void sablebettertps$exitCollide(LevelReusedVectors sink) {
        ((CollisionScratchAccess) sink).sablebettertps$exitScope();
    }

    @ModifyExpressionValue(method = "collide", at = @At(value = "INVOKE",
            target = "Ldev/ryanhcode/sable/ActiveSableCompanion;getTrackingSubLevel(Lnet/minecraft/world/entity/Entity;)Ldev/ryanhcode/sable/sublevel/SubLevel;",
            ordinal = 1))
    private static SubLevel sablebettertps$recordTrackingSubLevel(
            SubLevel tracking,
            Entity entity,
            Vec3 collisionMotionMoj,
            Vec3 velocityMotionMoj,
            LevelReusedVectors sink) {
        ((CollisionScratchAccess) sink).sablebettertps$setTrackingSubLevel(tracking);
        return tracking;
    }

    @ModifyExpressionValue(method = "collide", at = @At(value = "INVOKE",
            target = "Ldev/ryanhcode/sable/api/entity/EntitySubLevelUtil;getCustomEntityOrientation(Lnet/minecraft/world/entity/Entity;F)Lorg/joml/Quaterniondc;",
            ordinal = 0))
    private static Quaterniondc sablebettertps$recordInitialOrientation(
            Quaterniondc orientation,
            Entity entity,
            Vec3 collisionMotionMoj,
            Vec3 velocityMotionMoj,
            LevelReusedVectors sink) {
        ((CollisionScratchAccess) sink).sablebettertps$setCustomOrientation(orientation);
        return orientation;
    }

    @ModifyReceiver(method = "collide", at = @At(value = "INVOKE",
            target = "Lit/unimi/dsi/fastutil/objects/ObjectSet;iterator()Lit/unimi/dsi/fastutil/objects/ObjectIterator;",
            ordinal = 0))
    private static ObjectSet<SubLevel> sablebettertps$recordEmptySubLevels(
            ObjectSet<SubLevel> intersecting,
            Entity entity,
            Vec3 collisionMotionMoj,
            Vec3 velocityMotionMoj,
            LevelReusedVectors sink) {
        SubLevelVoxelScan.recordEmptySubLevels(
                sink, ((CollisionScratchAccess) sink).sablebettertps$frameStack(), intersecting);
        return intersecting;
    }

    @ModifyReceiver(method = "collide", at = @At(value = "INVOKE",
            target = "Ldev/ryanhcode/sable/sublevel/SubLevel;logicalPose()Ldev/ryanhcode/sable/companion/math/Pose3d;",
            ordinal = 0))
    private static SubLevel sablebettertps$recordActiveSubLevel(
            SubLevel subLevel,
            Entity entity,
            Vec3 collisionMotionMoj,
            Vec3 velocityMotionMoj,
            LevelReusedVectors sink) {
        ((CollisionScratchAccess) sink).sablebettertps$setActiveSubLevel(subLevel);
        return subLevel;
    }

    @WrapOperation(method = "collide", at = @At(value = "INVOKE",
            target = "Lnet/minecraft/core/BlockPos;betweenClosed(Lnet/minecraft/core/BlockPos;Lnet/minecraft/core/BlockPos;)Ljava/lang/Iterable;"))
    private static Iterable<BlockPos> sablebettertps$collectNonAirBlocks(
            BlockPos firstPos,
            BlockPos secondPos,
            Operation<Iterable<BlockPos>> original,
            Entity entity,
            Vec3 collisionMotionMoj,
            Vec3 velocityMotionMoj,
            LevelReusedVectors sink) {
        return SubLevelVoxelScan.resolveSubstepBlocks(
                firstPos, secondPos, ((CollisionScratchAccess) sink).sablebettertps$frameStack());
    }
}
