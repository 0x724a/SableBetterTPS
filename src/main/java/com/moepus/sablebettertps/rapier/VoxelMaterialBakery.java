// Formal-Spec: formal/SableBetterTpsVerify/VoxelMaterialDedup.lean sha256:3a1d41d3c7a6b45acbbc093c8ff3b4c40707fb1fbf3790197a02f1779b3f8f29
package com.moepus.sablebettertps.rapier;

import dev.ryanhcode.sable.api.block.BlockSubLevelCollisionShape;
import dev.ryanhcode.sable.api.physics.callback.BlockSubLevelCollisionCallback;
import dev.ryanhcode.sable.api.physics.collider.SableCollisionContext;
import dev.ryanhcode.sable.physics.config.block_properties.PhysicsBlockPropertyHelper;
import dev.ryanhcode.sable.physics.impl.rapier.collider.PhysicsColliderBlockGetter;
import dev.ryanhcode.sable.physics.impl.rapier.collider.RapierVoxelColliderData;
import java.util.concurrent.ConcurrentHashMap;
import net.minecraft.core.BlockPos;
import net.minecraft.world.level.block.state.BlockState;
import net.minecraft.world.phys.shapes.Shapes;
import net.minecraft.world.phys.shapes.VoxelShape;

public final class VoxelMaterialBakery {
    private VoxelMaterialBakery() {}

    public static VoxelShape resolveShape(ScratchPool<PhysicsColliderBlockGetter> getters, BlockState state, boolean fluid) {
        if (fluid) return Shapes.block();
        var getter = getters.acquire();
        var previous = getter.getBlockState(BlockPos.ZERO);
        getter.setup(state);
        try {
            return state.getBlock() instanceof BlockSubLevelCollisionShape block
                    ? block.getSubLevelCollisionShape(getter, state)
                    : state.getCollisionShape(getter, BlockPos.ZERO, SableCollisionContext.get());
        } finally {
            getter.setup(previous);
            getters.release(getter);
        }
    }

    public static RapierVoxelColliderData finishMaterial(
            ConcurrentHashMap<BlockState, VoxelMaterialKey> materials,
            BlockState state, boolean fluid, VoxelShape shape,
            BlockSubLevelCollisionCallback callback) {
        var material = VoxelMaterialKey.of(PhysicsBlockPropertyHelper.getFriction(state), PhysicsBlockPropertyHelper.getVolume(state),
                PhysicsBlockPropertyHelper.getRestitution(state), fluid, callback, shape).shared();
        materials.put(state, material);
        if (material.packedId() == 0) return RapierVoxelColliderData.EMPTY;
        return new RapierVoxelColliderData(material.packedId() - 1);
    }
}
