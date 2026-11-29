// Formal-Spec: formal/SableBetterTpsVerify/VoxelMaterialDedup.lean sha256:3a1d41d3c7a6b45acbbc093c8ff3b4c40707fb1fbf3790197a02f1779b3f8f29
package com.moepus.sablebettertps.rapier;

import dev.ryanhcode.sable.api.block.BlockSubLevelCollisionShape;
import dev.ryanhcode.sable.api.block.BlockWithSubLevelCollisionCallback;
import dev.ryanhcode.sable.api.physics.collider.SableCollisionContext;
import dev.ryanhcode.sable.physics.chunk.VoxelNeighborhoodState;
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

    public static RapierVoxelColliderData buildPhysicsDataForBlock(
            ConcurrentHashMap<BlockState, VoxelMaterialKey> materials,
            ScratchPool<PhysicsColliderBlockGetter> getters,
            BlockState state) {
        var cached = materials.get(state);
        if (cached != null) return cached.packedId() == 0 ? RapierVoxelColliderData.EMPTY : new RapierVoxelColliderData(cached.packedId() - 1);
        boolean fluid = VoxelNeighborhoodState.isLiquid(state);
        VoxelShape shape = Shapes.block();
        if (!fluid) {
            var getter = getters.acquire();
            var previous = getter.getBlockState(BlockPos.ZERO);
            getter.setup(state);
            try {
                shape = state.getBlock() instanceof BlockSubLevelCollisionShape block
                        ? block.getSubLevelCollisionShape(getter, state)
                        : state.getCollisionShape(getter, BlockPos.ZERO, SableCollisionContext.get());
            } finally {
                getter.setup(previous);
                getters.release(getter);
            }
        }
        if (shape.isEmpty()) {
            materials.put(state, VoxelMaterialKey.EMPTY);
            return RapierVoxelColliderData.EMPTY;
        }
        var material = VoxelMaterialKey.of(PhysicsBlockPropertyHelper.getFriction(state), PhysicsBlockPropertyHelper.getVolume(state),
                PhysicsBlockPropertyHelper.getRestitution(state), fluid, BlockWithSubLevelCollisionCallback.sable$getCallback(state), shape).shared();
        materials.put(state, material);
        if (material.packedId() == 0) return RapierVoxelColliderData.EMPTY;
        return new RapierVoxelColliderData(material.packedId() - 1);
    }
}
