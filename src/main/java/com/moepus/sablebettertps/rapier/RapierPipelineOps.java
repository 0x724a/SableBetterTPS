// Formal-Spec: formal/SableBetterTpsVerify/VoxelMaterialDedup.lean sha256:3a1d41d3c7a6b45acbbc093c8ff3b4c40707fb1fbf3790197a02f1779b3f8f29
package com.moepus.sablebettertps.rapier;

import com.moepus.sablebettertps.mixin.rapier.RapierContraptionAccess;
import dev.ryanhcode.sable.Sable;
import dev.ryanhcode.sable.api.physics.PhysicsPipelineBody;
import dev.ryanhcode.sable.api.sublevel.KinematicContraption;
import dev.ryanhcode.sable.api.sublevel.SubLevelContainer;
import dev.ryanhcode.sable.companion.math.BoundingBox3i;
import dev.ryanhcode.sable.companion.math.Pose3d;
import dev.ryanhcode.sable.physics.chunk.VoxelNeighborhoodState;
import dev.ryanhcode.sable.physics.impl.rapier.Rapier3D;
import dev.ryanhcode.sable.sublevel.ServerSubLevel;
import dev.ryanhcode.sable.util.LevelAccelerator;
import it.unimi.dsi.fastutil.objects.Object2ObjectMap;
import java.util.Arrays;
import net.minecraft.core.BlockPos;
import net.minecraft.core.Direction;
import net.minecraft.core.SectionPos;
import net.minecraft.server.level.ServerLevel;
import net.minecraft.world.level.block.state.BlockState;
import net.minecraft.world.level.chunk.LevelChunk;
import net.minecraft.world.level.chunk.LevelChunkSection;
import org.joml.Vector3d;

public final class RapierPipelineOps {
    private static final Direction[] DIRECTIONS = Direction.values();

    private RapierPipelineOps() {}

    public static LevelChunkSection nonEmptySection(LevelChunk chunk, int sectionY) {
        if (chunk == null) return null;
        int idx = sectionY - chunk.getMinSection();
        var sections = chunk.getSections();
        if (idx < 0 || idx >= sections.length) return null;
        var sec = sections[idx];
        return sec == null || sec.hasOnlyAir() ? null : sec;
    }

    public static void handleChunkSectionRemoval(ServerLevel level, long sceneHandle, int x, int y, int z) {
        var plot = SubLevelContainer.getContainer(level).getPlot(x, z);
        int owner = plot != null && plot.getSubLevel() instanceof ServerSubLevel ship ? Rapier3D.getID(ship) : -1;
        RapierBridge.removeOwnedChunk(sceneHandle, x, y, z, owner);
    }

    private static int worldDescriptor(LevelAccelerator accelerator, SectionColliderAccess bakery,
                                       SectionColliderAccess.DescriptorTable table,
                                       LevelChunk chunk, int chunkX, int chunkZ,
                                       int wx, int wy, int wz, BlockPos.MutableBlockPos scratch) {
        BlockState state;
        if (chunk != null && (wx >> 4) == chunkX && (wz >> 4) == chunkZ) {
            var sec = nonEmptySection(chunk, wy >> 4);
            if (sec == null) return 0;
            state = sec.getBlockState(wx & 15, wy & 15, wz & 15);
        } else {
            scratch.set(wx, wy, wz);
            state = accelerator.getBlockState(scratch);
        }
        int d = table.find(state);
        return d != SectionColliderAccess.MISS_SENTINEL ? d : bakery.sablebettertps$descriptor(accelerator, state);
    }

    public static void computeBlockChanges(LevelAccelerator accelerator, SectionColliderAccess bakery,
                                           ScratchPool<BlockPos.MutableBlockPos> positions,
                                           SectionPos sectionPos, int x, int y, int z,
                                           BlockState newState, int[] out28) {
        accelerator.clearCache();
        int cx = sectionPos.x();
        int cz = sectionPos.z();
        x += sectionPos.minBlockX();
        y += sectionPos.minBlockY();
        z += sectionPos.minBlockZ();
        var table = bakery.sablebettertps$descriptorTable();
        var chunk = accelerator.getChunk(cx, cz);
        var scratch = positions.acquire();
        try {
            for (int i = 0; i <= DIRECTIONS.length; i++) {
                boolean center = i == DIRECTIONS.length;
                int px = x, py = y, pz = z;
                if (!center) {
                    Direction dir = DIRECTIONS[i];
                    px += dir.getStepX();
                    py += dir.getStepY();
                    pz += dir.getStepZ();
                }
                int centerDesc;
                if (center) {
                    int d = table.find(newState);
                    if (d == SectionColliderAccess.MISS_SENTINEL) {
                        d = bakery.sablebettertps$descriptor(accelerator, newState);
                        table = bakery.sablebettertps$descriptorTable();
                    }
                    centerDesc = d;
                } else {
                    centerDesc = worldDescriptor(accelerator, bakery, table, chunk, cx, cz, px, py, pz, scratch);
                }
                int packed;
                if ((centerDesc & SectionColliderAccess.CENTER_DYNAMIC_FLAG) == 0) {
                    packed = centerDesc & SectionColliderAccess.STATIC_MASK;
                } else {
                    int xn = worldDescriptor(accelerator, bakery, table, chunk, cx, cz, px - 1, py, pz, scratch);
                    int xp = worldDescriptor(accelerator, bakery, table, chunk, cx, cz, px + 1, py, pz, scratch);
                    int yn = worldDescriptor(accelerator, bakery, table, chunk, cx, cz, px, py - 1, pz, scratch);
                    int yp = worldDescriptor(accelerator, bakery, table, chunk, cx, cz, px, py + 1, pz, scratch);
                    int zn = worldDescriptor(accelerator, bakery, table, chunk, cx, cz, px, py, pz - 1, scratch);
                    int zp = worldDescriptor(accelerator, bakery, table, chunk, cx, cz, px, py, pz + 1, scratch);
                    packed = SectionColliderAccess.packVoxel(centerDesc, xn, xp, yn, yp, zn, zp);
                }
                int base = i << 2;
                out28[base] = px;
                out28[base + 1] = py;
                out28[base + 2] = pz;
                out28[base + 3] = packed;
            }
        } finally {
            positions.release(scratch);
        }
    }

    public static void addContraption(ServerLevel level, long sceneHandle,
                                      Object2ObjectMap<KinematicContraption, ContraptionTransform> activeContraptions,
                                      SectionColliderAccess bakery,
                                      ScratchPool<int[]> sections, ScratchPool<BlockPos.MutableBlockPos> positions,
                                      KinematicContraption body, int runtimeId) {
        if (activeContraptions.containsKey(body)) throw new IllegalStateException("Contraption is already registered");
        var state = new ContraptionTransform(runtimeId);
        syncContraption(level, sceneHandle, bakery, sections, positions, body, state, 1);
        activeContraptions.put(body, state);
    }

    public static void removeContraption(long sceneHandle,
                                         Object2ObjectMap<KinematicContraption, ContraptionTransform> activeContraptions,
                                         KinematicContraption body) {
        var state = activeContraptions.remove(body);
        if (state != null && state.mountId != null) RapierContraptionAccess.remove(sceneHandle, state.id);
    }

    public static void updateContraptionPose(ServerLevel level, long sceneHandle,
                                             Object2ObjectMap<KinematicContraption, ContraptionTransform> activeContraptions,
                                             SectionColliderAccess bakery,
                                             ScratchPool<int[]> sections, ScratchPool<BlockPos.MutableBlockPos> positions,
                                             KinematicContraption body, double partial) {
        syncContraption(level, sceneHandle, bakery, sections, positions, body, activeContraptions.get(body), partial);
    }

    private static void uploadContraption(long scene, int id, SectionColliderAccess bakery,
                                          ScratchPool<int[]> sections, ScratchPool<BlockPos.MutableBlockPos> positions,
                                          KinematicContraption body, BoundingBox3i b) {
        if (b.minX > b.maxX || b.minY > b.maxY || b.minZ > b.maxZ) return;
        var getter = body.sable$blockGetter();
        var pos = positions.acquire();
        int[] blocks = sections.acquire();
        try {
            int cornerBits = VoxelNeighborhoodState.CORNER.ordinal();
            for (int sy = b.minY >> 4; sy <= b.maxY >> 4; sy++) {
                int y0 = Math.max(b.minY, sy << 4);
                int y1 = Math.min(b.maxY, (sy << 4) | 15);
                for (int sz = b.minZ >> 4; sz <= b.maxZ >> 4; sz++) {
                    int z0 = Math.max(b.minZ, sz << 4);
                    int z1 = Math.min(b.maxZ, (sz << 4) | 15);
                    for (int sx = b.minX >> 4; sx <= b.maxX >> 4; sx++) {
                        int x0 = Math.max(b.minX, sx << 4);
                        int x1 = Math.min(b.maxX, (sx << 4) | 15);
                        boolean nonempty = false;
                        for (long yl = y0; yl <= y1; yl++) {
                            int y = (int) yl;
                            for (long zl = z0; zl <= z1; zl++) {
                                int z = (int) zl;
                                for (long xl = x0; xl <= x1; xl++) {
                                    int x = (int) xl;
                                    var block = getter.getBlockState(pos.set(x, y, z));
                                    if (block.isAir()) continue;
                                    int collider = bakery.sablebettertps$packedId(block);
                                    if (collider == 0) continue;
                                    if (!nonempty) Arrays.fill(blocks, 0);
                                    nonempty = true;
                                    blocks[(x & 15) + ((z & 15) << 4) + ((y & 15) << 8)] = (collider << 16) | cornerBits;
                                }
                            }
                        }
                        if (nonempty) RapierContraptionAccess.upload(scene, id, sx, sy, sz, blocks);
                    }
                }
            }
        } finally {
            sections.release(blocks);
            positions.release(pos);
        }
    }

    public static void syncContraption(ServerLevel level, long sceneHandle, SectionColliderAccess bakery,
                                       ScratchPool<int[]> sections, ScratchPool<BlockPos.MutableBlockPos> positions,
                                       KinematicContraption body, ContraptionTransform state, double partial) {
        var mount = (ServerSubLevel) Sable.HELPER.getContaining(level, body.sable$getPosition());
        var mass = body.sable$getMassTracker();
        if (mass == null || mass.getCenterOfMass() == null || mount != null
                && (mount.getMassTracker() == null || mount.getMassTracker().getCenterOfMass() == null)) {
            if (state.mountId != null) RapierContraptionAccess.remove(sceneHandle, state.id);
            state.mountId = null;
            return;
        }
        int mountId = mount == null ? -1 : Rapier3D.getID(mount);
        boolean bind = state.mountId == null || state.mountId != mountId;
        if (!state.update(body, mount, partial, bind)) return;
        if (bind) {
            if (state.mountId != null) RapierContraptionAccess.remove(sceneHandle, state.id);
            state.mountId = null;
            RapierContraptionAccess.create(sceneHandle, mountId, state.id, state.pose);
        }
        try {
            if (bind) {
                var bounds = new BoundingBox3i();
                body.sable$getLocalBounds(bounds);
                if (body.sable$shouldCollide()) uploadContraption(sceneHandle, state.id, bakery, sections, positions, body, bounds);
                RapierContraptionAccess.bounds(sceneHandle, state.id, bounds.minX, bounds.minY, bounds.minZ,
                        bounds.maxX, bounds.maxY, bounds.maxZ);
            }
            RapierContraptionAccess.transform(sceneHandle, state.id, state.center, state.pose, state.velocity);
            if (bind) state.mountId = mountId;
        } catch (RuntimeException | Error ex) {
            RapierContraptionAccess.remove(sceneHandle, state.id);
            state.mountId = null;
            throw ex;
        }
    }

    public static Pose3d readPose(BodyStates states, long sceneHandle, ServerSubLevel body, Pose3d dest) {
        int id = body.getRuntimeId();
        if (states.pose(id, dest)) return dest;
        var row = new double[13];
        if (RapierBridge.readBodyStatesBatch(sceneHandle, new int[]{id}, 1, row) != 1) {
            dest.position().set(Double.NaN);
            dest.orientation().set(Double.NaN, Double.NaN, Double.NaN, Double.NaN);
        } else {
            dest.position().set(row[0], row[1], row[2]);
            dest.orientation().set(row[3], row[4], row[5], row[6]);
        }
        return dest;
    }

    public static Vector3d getLinearVelocity(SafeMotionReader reader, PhysicsPipelineBody body, Vector3d dest) {
        if (!reader.sablebettertps$tryReadBodyMotion(body, dest, null)) dest.zero();
        return dest;
    }

    public static Vector3d getAngularVelocity(SafeMotionReader reader, PhysicsPipelineBody body, Vector3d dest) {
        if (!reader.sablebettertps$tryReadBodyMotion(body, null, dest)) dest.zero();
        return dest;
    }
}
