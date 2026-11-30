// Formal-Spec: formal/SableBetterTpsVerify/VoxelMaterialDedup.lean sha256:3a1d41d3c7a6b45acbbc093c8ff3b4c40707fb1fbf3790197a02f1779b3f8f29
package com.moepus.sablebettertps.mixin.rapier;

import com.llamalad7.mixinextras.injector.wrapmethod.WrapMethod;
import com.llamalad7.mixinextras.injector.wrapoperation.Operation;
import com.llamalad7.mixinextras.sugar.Local;
import com.moepus.sablebettertps.rapier.*;
import dev.ryanhcode.sable.Sable;
import dev.ryanhcode.sable.api.physics.PhysicsPipelineBody;
import dev.ryanhcode.sable.api.sublevel.KinematicContraption;
import dev.ryanhcode.sable.api.sublevel.SubLevelContainer;
import dev.ryanhcode.sable.companion.math.BoundingBox3i;
import dev.ryanhcode.sable.companion.math.Pose3d;
import dev.ryanhcode.sable.physics.chunk.VoxelNeighborhoodState;
import dev.ryanhcode.sable.physics.impl.rapier.*;
import dev.ryanhcode.sable.physics.impl.rapier.collider.RapierVoxelColliderBakery;
import dev.ryanhcode.sable.sublevel.ServerSubLevel;
import dev.ryanhcode.sable.util.LevelAccelerator;
import it.unimi.dsi.fastutil.ints.Int2ObjectMap;
import it.unimi.dsi.fastutil.objects.Object2ObjectMap;
import it.unimi.dsi.fastutil.objects.ReferenceList;
import java.util.Arrays;
import net.minecraft.core.BlockPos;
import net.minecraft.core.Direction;
import net.minecraft.core.SectionPos;
import net.minecraft.server.level.ServerLevel;
import net.minecraft.world.level.block.state.BlockState;
import net.minecraft.world.level.chunk.LevelChunk;
import net.minecraft.world.level.chunk.LevelChunkSection;
import org.joml.Quaterniondc;
import org.joml.Vector3d;
import org.joml.Vector3dc;
import org.mixinlite.injector.InjectLite;
import org.spongepowered.asm.mixin.*;
import org.spongepowered.asm.mixin.injection.At;
import org.spongepowered.asm.mixin.injection.Redirect;

@Mixin(value = RapierPhysicsPipeline.class, priority = 900, remap = false)
abstract class RapierPhysicsPipelineMixin implements SafeMotionReader, PoseHarvest {
    @Shadow @Final private ServerLevel level;
    @Shadow @Final private LevelAccelerator accelerator;
    @Shadow @Final private RapierVoxelColliderBakery colliderBakery;
    @Shadow @Final private Int2ObjectMap<ServerSubLevel> activeSubLevels;
    @Shadow @Final private Object2ObjectMap<KinematicContraption, ContraptionTransform> activeContraptions;
    @Shadow @Final private ReferenceList<PhysicsPipelineBody> queuedWakeUps;
    @Shadow private RapierPhysicsScene scene;
    @Shadow protected abstract long getSceneHandle();
    @Shadow public abstract int getNextRuntimeID();
    @Shadow protected abstract void assertBodyValid(PhysicsPipelineBody body);
    @Shadow private static int packBlockState(VoxelNeighborhoodState state, int id) { throw new AssertionError(); }
    @Unique private static final Direction[] sablebettertps$directions = Direction.values();
    @Unique private volatile ScratchPool<int[]> sablebettertps$sections;
    @Unique private volatile ScratchPool<double[]> sablebettertps$motions;
    @Unique private volatile ScratchPool<BlockPos.MutableBlockPos> sablebettertps$positions;
    @Unique private volatile ScratchPool<int[]> sablebettertps$blockUpdates;
    @Unique private final BodyStates sablebettertps$states = new BodyStates();

    @Unique
    private ScratchPool<int[]> sablebettertps$sections() {
        var pool = sablebettertps$sections;
        if (pool != null) return pool;
        synchronized (this) {
            if (sablebettertps$sections == null) sablebettertps$sections = new ScratchPool<>(8, () -> new int[4096]);
            return sablebettertps$sections;
        }
    }

    @Unique
    private ScratchPool<double[]> sablebettertps$motions() {
        var pool = sablebettertps$motions;
        if (pool != null) return pool;
        synchronized (this) {
            if (sablebettertps$motions == null) sablebettertps$motions = new ScratchPool<>(8, () -> new double[6]);
            return sablebettertps$motions;
        }
    }

    @Unique
    private ScratchPool<BlockPos.MutableBlockPos> sablebettertps$positions() {
        var pool = sablebettertps$positions;
        if (pool != null) return pool;
        synchronized (this) {
            if (sablebettertps$positions == null) {
                sablebettertps$positions = new ScratchPool<>(8, BlockPos.MutableBlockPos::new);
            }
            return sablebettertps$positions;
        }
    }

    @Unique
    private static LevelChunkSection sablebettertps$nonEmptySection(LevelChunk chunk, int sectionY) {
        if (chunk == null) return null;
        int idx = sectionY - chunk.getMinSection();
        var sections = chunk.getSections();
        if (idx < 0 || idx >= sections.length) return null;
        var sec = sections[idx];
        return sec == null || sec.hasOnlyAir() ? null : sec;
    }

    @Unique
    private int sablebettertps$faceDescriptor(SectionColliderAccess bakery, SectionColliderAccess.DescriptorTable table,
                                              LevelChunk adjChunk, LevelChunkSection adjSection,
                                              int wx, int wy, int wz, BlockPos.MutableBlockPos fallbackPos) {
        BlockState state;
        if (adjChunk != null) {
            if (adjSection == null) return 0;
            state = adjSection.getBlockState(wx & 15, wy & 15, wz & 15);
        } else {
            state = accelerator.getBlockState(fallbackPos.set(wx, wy, wz));
        }
        int d = table.find(state);
        return d != SectionColliderAccess.MISS_SENTINEL ? d : bakery.sablebettertps$descriptor(accelerator, state);
    }

    @Unique
    private static final int SECTION_COORD_LIMIT = 0x0400_0000;

    @Unique
    private void sablebettertps$packSection(LevelChunkSection section, int x, int y, int z, int[] blocks) {
        if (section == null || section.hasOnlyAir()
                || x < -SECTION_COORD_LIMIT || x > SECTION_COORD_LIMIT
                || y < -SECTION_COORD_LIMIT || y > SECTION_COORD_LIMIT
                || z < -SECTION_COORD_LIMIT || z > SECTION_COORD_LIMIT) {
            Arrays.fill(blocks, 0);
            return;
        }
        LevelChunk chunk = accelerator.getChunk(x, z);
        LevelChunkSection sourceSection = section;
        if (chunk != null) {
            sourceSection = sablebettertps$nonEmptySection(chunk, y);
            if (sourceSection == null) {
                Arrays.fill(blocks, 0);
                return;
            }
        }
        var bakery = (SectionColliderAccess) colliderBakery;
        var table = bakery.sablebettertps$descriptorTable();
        int[] descriptors = sablebettertps$sections().acquire();
        BlockPos.MutableBlockPos fallbackPos = null;
        try {
            BlockState lastState = null;
            int lastDesc = 0;
            boolean anyDynamic = false;
            for (int by = 0; by < 16; by++) {
                int yOff = by << 8;
                for (int bz = 0; bz < 16; bz++) {
                    int yzOff = yOff + (bz << 4);
                    for (int bx = 0; bx < 16; bx++) {
                        BlockState state = sourceSection.getBlockState(bx, by, bz);
                        if (state != lastState) {
                            lastState = state;
                            int d = table.find(state);
                            if (d == SectionColliderAccess.MISS_SENTINEL) {
                                d = bakery.sablebettertps$descriptor(accelerator, state);
                                table = bakery.sablebettertps$descriptorTable();
                            }
                            lastDesc = d;
                        }
                        descriptors[yzOff + bx] = lastDesc;
                        if ((lastDesc & SectionColliderAccess.CENTER_DYNAMIC_FLAG) != 0) {
                            anyDynamic = true;
                        }
                    }
                }
            }
            if (!anyDynamic) {
                for (int i = 0; i < 4096; i++) {
                    blocks[i] = descriptors[i] & SectionColliderAccess.STATIC_MASK;
                }
                return;
            }
            LevelChunk chunkXNeg = null, chunkXPos = null, chunkZNeg = null, chunkZPos = null;
            LevelChunkSection secXNeg = null, secXPos = null, secYNeg = null, secYPos = null, secZNeg = null, secZPos = null;
            boolean initXNeg = false, initXPos = false, initYNeg = false, initYPos = false, initZNeg = false, initZPos = false;
            int baseX = x << 4, baseY = y << 4, baseZ = z << 4;
            for (int by = 0; by < 16; by++) {
                int yOff = by << 8;
                int wy = baseY + by;
                for (int bz = 0; bz < 16; bz++) {
                    int yzOff = yOff + (bz << 4);
                    int wz = baseZ + bz;
                    for (int bx = 0; bx < 16; bx++) {
                        int idx = yzOff + bx;
                        int center = descriptors[idx];
                        if ((center & SectionColliderAccess.CENTER_DYNAMIC_FLAG) == 0) {
                            blocks[idx] = center & SectionColliderAccess.STATIC_MASK;
                            continue;
                        }
                        int wx = baseX + bx;
                        int xn;
                        if (bx > 0) {
                            xn = descriptors[idx - 1];
                        } else {
                            if (!initXNeg) {
                                chunkXNeg = accelerator.getChunk(x - 1, z);
                                secXNeg = sablebettertps$nonEmptySection(chunkXNeg, y);
                                if (chunkXNeg == null && fallbackPos == null) fallbackPos = sablebettertps$positions().acquire();
                                initXNeg = true;
                            }
                            xn = sablebettertps$faceDescriptor(bakery, table, chunkXNeg, secXNeg, wx - 1, wy, wz, fallbackPos);
                        }
                        int xp;
                        if (bx < 15) {
                            xp = descriptors[idx + 1];
                        } else {
                            if (!initXPos) {
                                chunkXPos = accelerator.getChunk(x + 1, z);
                                secXPos = sablebettertps$nonEmptySection(chunkXPos, y);
                                if (chunkXPos == null && fallbackPos == null) fallbackPos = sablebettertps$positions().acquire();
                                initXPos = true;
                            }
                            xp = sablebettertps$faceDescriptor(bakery, table, chunkXPos, secXPos, wx + 1, wy, wz, fallbackPos);
                        }
                        int yn;
                        if (by > 0) {
                            yn = descriptors[idx - 256];
                        } else {
                            if (!initYNeg) {
                                secYNeg = sablebettertps$nonEmptySection(chunk, y - 1);
                                if (chunk == null && fallbackPos == null) fallbackPos = sablebettertps$positions().acquire();
                                initYNeg = true;
                            }
                            yn = sablebettertps$faceDescriptor(bakery, table, chunk, secYNeg, wx, wy - 1, wz, fallbackPos);
                        }
                        int yp;
                        if (by < 15) {
                            yp = descriptors[idx + 256];
                        } else {
                            if (!initYPos) {
                                secYPos = sablebettertps$nonEmptySection(chunk, y + 1);
                                if (chunk == null && fallbackPos == null) fallbackPos = sablebettertps$positions().acquire();
                                initYPos = true;
                            }
                            yp = sablebettertps$faceDescriptor(bakery, table, chunk, secYPos, wx, wy + 1, wz, fallbackPos);
                        }
                        int zn;
                        if (bz > 0) {
                            zn = descriptors[idx - 16];
                        } else {
                            if (!initZNeg) {
                                chunkZNeg = accelerator.getChunk(x, z - 1);
                                secZNeg = sablebettertps$nonEmptySection(chunkZNeg, y);
                                if (chunkZNeg == null && fallbackPos == null) fallbackPos = sablebettertps$positions().acquire();
                                initZNeg = true;
                            }
                            zn = sablebettertps$faceDescriptor(bakery, table, chunkZNeg, secZNeg, wx, wy, wz - 1, fallbackPos);
                        }
                        int zp;
                        if (bz < 15) {
                            zp = descriptors[idx + 16];
                        } else {
                            if (!initZPos) {
                                chunkZPos = accelerator.getChunk(x, z + 1);
                                secZPos = sablebettertps$nonEmptySection(chunkZPos, y);
                                if (chunkZPos == null && fallbackPos == null) fallbackPos = sablebettertps$positions().acquire();
                                initZPos = true;
                            }
                            zp = sablebettertps$faceDescriptor(bakery, table, chunkZPos, secZPos, wx, wy, wz + 1, fallbackPos);
                        }
                        blocks[idx] = SectionColliderAccess.packVoxel(center, xn, xp, yn, yp, zn, zp);
                    }
                }
            }
        } finally {
            if (fallbackPos != null) sablebettertps$positions().release(fallbackPos);
            sablebettertps$sections().release(descriptors);
        }
    }

    @Unique
    private int sablebettertps$collider(BlockState state) {
        return ((SectionColliderAccess) colliderBakery).sablebettertps$packedId(state);
    }

    @Redirect(method = "handleChunkSectionAddition", at = @At(value = "INVOKE",
            target = "Lnet/minecraft/world/level/chunk/LevelChunkSection;hasOnlyAir()Z"))
    private boolean sablebettertps$packAddedSection(LevelChunkSection section,
            @Local(argsOnly = true, ordinal = 0) int x,
            @Local(argsOnly = true, ordinal = 1) int y,
            @Local(argsOnly = true, ordinal = 2) int z,
            @Local int[] blocks) {
        if (!section.hasOnlyAir()) {
            sablebettertps$packSection(section, x, y, z, blocks);
        }
        return true;
    }

    /** @author MoePus
     * @reason Reclaim the section on the surface that owns it. */
    @Overwrite
    public void handleChunkSectionRemoval(int x, int y, int z) {
        RapierPipelineOps.handleChunkSectionRemoval(level, getSceneHandle(), x, y, z);
    }

    @Unique
    private ScratchPool<int[]> sablebettertps$blockUpdates() {
        var pool = sablebettertps$blockUpdates;
        if (pool != null) return pool;
        synchronized (this) {
            if (sablebettertps$blockUpdates == null) sablebettertps$blockUpdates = new ScratchPool<>(8, () -> new int[28]);
            return sablebettertps$blockUpdates;
        }
    }

    /** @author MoePus
     * @reason Reuse cached block descriptors and skip neighbor queries for non-dynamic voxels. */
    @Overwrite
    public void handleBlockChange(SectionPos sectionPos, LevelChunkSection section, int x, int y, int z,
                                  BlockState oldState, BlockState newState) {
        var updates = sablebettertps$blockUpdates().acquire();
        try {
            RapierPipelineOps.computeBlockChanges(accelerator, (SectionColliderAccess) colliderBakery,
                    sablebettertps$positions(), sectionPos, x, y, z, newState, updates);
            long handle = getSceneHandle();
            for (int i = 0; i < 28; i += 4) {
                Rapier3D.changeBlock(handle, updates[i], updates[i + 1], updates[i + 2], updates[i + 3]);
            }
        } finally {
            sablebettertps$blockUpdates().release(updates);
        }
    }

    @WrapMethod(method = "remove(Ldev/ryanhcode/sable/sublevel/ServerSubLevel;)V")
    private void sablebettertps$invalidateRemovedBody(ServerSubLevel body, Operation<Void> original) {
        int id = body.getRuntimeId();
        sablebettertps$states.beginMutation(id);
        try {
            original.call(body);
        } finally {
            sablebettertps$states.endMutation(id);
        }
    }

    @WrapMethod(method = "teleport")
    private void sablebettertps$invalidateTeleportedBody(
            PhysicsPipelineBody body, Vector3dc pos, Quaterniondc rot, Operation<Void> original) {
        int id = body.getRuntimeId();
        sablebettertps$states.beginMutation(id);
        try {
            original.call(body, pos, rot);
        } finally {
            sablebettertps$states.endMutation(id);
        }
    }

    /** @author MoePus
     * @reason Upload colliding sections and the initial transform as one registration. */
    @Overwrite
    public void add(KinematicContraption body) {
        RapierPipelineOps.addContraption(level, getSceneHandle(), activeContraptions,
                (SectionColliderAccess) colliderBakery, sablebettertps$sections(), sablebettertps$positions(),
                body, getNextRuntimeID());
    }

    /** @author MoePus
     * @reason Release the native collider under its registered ID. */
    @Overwrite
    public void remove(KinematicContraption body) {
        RapierPipelineOps.removeContraption(getSceneHandle(), activeContraptions, body);
    }

    /** @author MoePus
     * @reason Include center of mass and mount in transform comparisons. */
    @Overwrite
    private void updateContraptionPose(KinematicContraption body, double partial) {
        RapierPipelineOps.updateContraptionPose(level, getSceneHandle(), activeContraptions,
                (SectionColliderAccess) colliderBakery, sablebettertps$sections(), sablebettertps$positions(),
                body, partial);
    }

    @Override
    public BodyStates sablebettertps$beginPoseHarvest() {
        sablebettertps$states.refresh(getSceneHandle(), activeSubLevels);
        return sablebettertps$states;
    }

    @WrapMethod(method = "physicsTick")
    private void sablebettertps$step(double dt, Operation<Void> original) {
        try {
            original.call(dt);
        } catch (RuntimeException | Error ex) {
            queuedWakeUps.clear();
            throw ex;
        }
    }

    /** @author MoePus
     * @reason Read a coherent pose and signal a missing body through the recovery sentinel. */
    @Overwrite
    public Pose3d readPose(ServerSubLevel body, Pose3d dest) {
        assertBodyValid(body);
        return RapierPipelineOps.readPose(sablebettertps$states, getSceneHandle(), body, dest);
    }

    /** @author MoePus
     * @reason Read linear velocity from the native body. */
    @Overwrite
    public Vector3d getLinearVelocity(PhysicsPipelineBody body, Vector3d dest) {
        assertBodyValid(body);
        return RapierPipelineOps.getLinearVelocity(this, body, dest);
    }

    /** @author MoePus
     * @reason Read angular velocity from the native body. */
    @Overwrite
    public Vector3d getAngularVelocity(PhysicsPipelineBody body, Vector3d dest) {
        assertBodyValid(body);
        return RapierPipelineOps.getAngularVelocity(this, body, dest);
    }

    @Override
    public boolean sablebettertps$tryReadBodyMotion(PhysicsPipelineBody body, Vector3d linear, Vector3d angular) {
        if (scene == null || body.isRemoved()) return false;
        int id = body.getRuntimeId();
        double[] motion = sablebettertps$motions().acquire();
        try {
            if (!RapierBridge.tryReadBodyMotion(getSceneHandle(), id, motion)) return false;
            if (linear != null) linear.set(motion[0], motion[1], motion[2]);
            if (angular != null) angular.set(motion[3], motion[4], motion[5]);
            return true;
        } finally {
            sablebettertps$motions().release(motion);
        }
    }
}
