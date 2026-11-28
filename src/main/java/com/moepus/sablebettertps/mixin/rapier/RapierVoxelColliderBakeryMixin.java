// Formal-Spec: formal/SableBetterTpsVerify/VoxelMaterialDedup.lean sha256:3a1d41d3c7a6b45acbbc093c8ff3b4c40707fb1fbf3790197a02f1779b3f8f29
package com.moepus.sablebettertps.mixin.rapier;

import com.moepus.sablebettertps.rapier.ScratchPool;
import com.moepus.sablebettertps.rapier.SectionColliderAccess;
import com.moepus.sablebettertps.rapier.VoxelMaterialKey;
import dev.ryanhcode.sable.api.block.BlockSubLevelCollisionShape;
import dev.ryanhcode.sable.api.block.BlockWithSubLevelCollisionCallback;
import dev.ryanhcode.sable.api.physics.collider.SableCollisionContext;
import dev.ryanhcode.sable.physics.chunk.VoxelNeighborhoodState;
import dev.ryanhcode.sable.physics.config.block_properties.PhysicsBlockPropertyHelper;
import dev.ryanhcode.sable.physics.impl.rapier.collider.*;
import java.util.concurrent.ConcurrentHashMap;
import java.util.function.Function;
import net.minecraft.core.BlockPos;
import net.minecraft.world.level.BlockGetter;
import net.minecraft.world.level.block.state.BlockState;
import net.minecraft.world.phys.shapes.Shapes;
import net.minecraft.world.phys.shapes.VoxelShape;
import org.spongepowered.asm.mixin.*;

@Mixin(value = RapierVoxelColliderBakery.class, priority = 900, remap = false)
abstract class RapierVoxelColliderBakeryMixin implements SectionColliderAccess {
    @Shadow @Final private PhysicsColliderBlockGetter level;
    @Shadow @Final private Function<BlockState, RapierVoxelColliderData> blockPhysicsDataBuilder;
    @Unique private volatile ScratchPool<PhysicsColliderBlockGetter> sablebettertps$getters;
    @Unique private final ConcurrentHashMap<BlockState, VoxelMaterialKey> sablebettertps$materials = new ConcurrentHashMap<>();
    @Unique private volatile SectionColliderAccess.DescriptorTable sablebettertps$descriptors =
            SectionColliderAccess.DescriptorTable.EMPTY;

    @Unique
    private ScratchPool<PhysicsColliderBlockGetter> sablebettertps$getters() {
        var pool = sablebettertps$getters;
        if (pool != null) return pool;
        synchronized (this) {
            if (sablebettertps$getters == null) {
                sablebettertps$getters = new ScratchPool<>(16, () -> new PhysicsColliderBlockGetter(level));
            }
            return sablebettertps$getters;
        }
    }

    /**
     * @author MoePus
     * @reason Resolve geometry before allocating a process-wide native material.
     */
    @Overwrite
    private RapierVoxelColliderData buildPhysicsDataForBlock(BlockState state) {
        var cached = sablebettertps$materials.get(state);
        if (cached != null) return cached.packedId() == 0 ? RapierVoxelColliderData.EMPTY : new RapierVoxelColliderData(cached.packedId() - 1);
        boolean fluid = VoxelNeighborhoodState.isLiquid(state);
        VoxelShape shape = Shapes.block();
        if (!fluid) {
            var pool = sablebettertps$getters();
            var getter = pool.acquire();
            var previous = getter.getBlockState(BlockPos.ZERO);
            getter.setup(state);
            try {
                shape = state.getBlock() instanceof BlockSubLevelCollisionShape block
                        ? block.getSubLevelCollisionShape(getter, state)
                        : state.getCollisionShape(getter, BlockPos.ZERO, SableCollisionContext.get());
            } finally {
                getter.setup(previous);
                pool.release(getter);
            }
        }
        if (shape.isEmpty()) {
            sablebettertps$materials.put(state, VoxelMaterialKey.EMPTY);
            return RapierVoxelColliderData.EMPTY;
        }
        var material = VoxelMaterialKey.of(PhysicsBlockPropertyHelper.getFriction(state), PhysicsBlockPropertyHelper.getVolume(state),
                PhysicsBlockPropertyHelper.getRestitution(state), fluid, BlockWithSubLevelCollisionCallback.sable$getCallback(state), shape).shared();
        sablebettertps$materials.put(state, material);
        if (material.packedId() == 0) return RapierVoxelColliderData.EMPTY;
        return new RapierVoxelColliderData(material.packedId() - 1);
    }

    @Override
    public int sablebettertps$packedId(BlockState state) {
        var material = sablebettertps$materials.get(state);
        if (material != null) return material.packedId();
        var data = blockPhysicsDataBuilder.apply(state);
        return data.handle() + 1;
    }

    @Override
    public SectionColliderAccess.DescriptorTable sablebettertps$descriptorTable() {
        var table = sablebettertps$descriptors;
        return table != null ? table : SectionColliderAccess.DescriptorTable.EMPTY;
    }

    @Override
    public int sablebettertps$descriptor(BlockGetter getter, BlockState state) {
        int cached = sablebettertps$descriptorTable().find(state);
        if (cached != SectionColliderAccess.MISS_SENTINEL) return cached;
        int computed = SectionColliderAccess.computeDescriptor(getter, state, sablebettertps$packedId(state));
        synchronized (this) {
            var cur = sablebettertps$descriptorTable();
            var next = cur.withPut(state, computed);
            if (next != cur) sablebettertps$descriptors = next;
        }
        return computed;
    }
}
