// Formal-Spec: formal/SableBetterTpsVerify/EntityCollisionPrune.lean sha256:58c466b13dad64b32a6fd25b30bc78326b084be46844ba0b3cb352a102782a21
package com.moepus.sablebettertps.collision;

import dev.ryanhcode.sable.api.math.LevelReusedVectors;
import dev.ryanhcode.sable.companion.math.BoundingBox3d;
import dev.ryanhcode.sable.companion.math.BoundingBox3ic;
import dev.ryanhcode.sable.companion.math.Pose3d;
import dev.ryanhcode.sable.sublevel.SubLevel;
import dev.ryanhcode.sable.sublevel.plot.LevelPlot;
import dev.ryanhcode.sable.sublevel.plot.PlotChunkHolder;
import it.unimi.dsi.fastutil.objects.ObjectSet;
import java.util.Collections;
import net.minecraft.core.BlockPos;
import net.minecraft.world.level.ChunkPos;
import net.minecraft.world.level.Level;
import net.minecraft.world.level.chunk.LevelChunk;
import net.minecraft.world.level.chunk.LevelChunkSection;
import org.joml.Quaterniondc;

public final class SubLevelVoxelScan {
    private static final double MAX_LOCAL_COLLISION_VOLUME = 1.25E8;

    private SubLevelVoxelScan() {}

    /**
     * Records candidates whose padded trajectory box contains only air without mutating {@code intersecting},
     * preserving stock substep loop entry, {@code fma} motion accumulation, {@code firstCollisions} initialization,
     * and per-candidate {@code subLevelPose} yaw updates.
     */
    public static void recordEmptySubLevels(
            LevelReusedVectors sink,
            CollisionFrameStack stack,
            ObjectSet<SubLevel> intersecting) {
        Quaterniondc customOrientation = stack.customOrientation();
        if (customOrientation != null || intersecting.isEmpty()) {
            return;
        }
        SubLevel trackingSubLevel = stack.trackingSubLevel();
        BoundingBox3d fullBounds = sink.fullContextBounds;
        Pose3d lastPose = sink.lastPose;
        BoundingBox3d localBounds = sink.localBounds;
        BoundingBox3d localBounds2 = sink.localBounds2;
        for (SubLevel subLevel : intersecting) {
            if (subLevel == trackingSubLevel) {
                continue;
            }
            Pose3d logicalPose = subLevel.logicalPose();
            lastPose.set(subLevel.lastPose());
            if (lastPose.rotationPoint().lengthSquared() <= 0.0) {
                lastPose.rotationPoint().set(logicalPose.rotationPoint());
            }
            fullBounds.transformInverse(lastPose, sink.bakedMatrix, localBounds);
            fullBounds.transformInverse(logicalPose, sink.bakedMatrix, localBounds2);
            localBounds.expandTo(localBounds2, localBounds);
            if (!isFiniteValidBox(localBounds) || localBounds.volume() > MAX_LOCAL_COLLISION_VOLUME) {
                continue;
            }
            int minX = saturateSub1(saturateFloor(localBounds.minX));
            int minY = saturateSub1(saturateFloor(localBounds.minY));
            int minZ = saturateSub1(saturateFloor(localBounds.minZ));
            int maxX = saturateAdd1(saturateFloor(localBounds.maxX));
            int maxY = saturateAdd1(saturateFloor(localBounds.maxY));
            int maxZ = saturateAdd1(saturateFloor(localBounds.maxZ));
            LevelPlot plot = subLevel.getPlot();
            int version = plot instanceof PlotChunkLookup lookup ? lookup.sablebettertps$mutationVersion() : 0;
            if (!hasAnyNonAir(subLevel, minX, minY, minZ, maxX, maxY, maxZ)) {
                stack.recordVerifiedEmpty(
                        subLevel, version, subLevel.lastPose(), logicalPose, minX, minY, minZ, maxX, maxY, maxZ);
            }
        }
    }

    public static Iterable<BlockPos> resolveSubstepBlocks(
            BlockPos first,
            BlockPos second,
            CollisionFrameStack stack) {
        SubLevel active = stack.activeSubLevel();
        if (active == null) {
            return BlockPos.betweenClosed(first, second);
        }
        int qMinX = Math.min(first.getX(), second.getX());
        int qMinY = Math.min(first.getY(), second.getY());
        int qMinZ = Math.min(first.getZ(), second.getZ());
        int qMaxX = Math.max(first.getX(), second.getX());
        int qMaxY = Math.max(first.getY(), second.getY());
        int qMaxZ = Math.max(first.getZ(), second.getZ());
        LevelPlot plot = active.getPlot();
        int curVersion = plot instanceof PlotChunkLookup lookup ? lookup.sablebettertps$mutationVersion() : 0;
        if (stack.isVerifiedEmpty(active, curVersion, qMinX, qMinY, qMinZ, qMaxX, qMaxY, qMaxZ)) {
            return Collections.emptyList();
        }
        return collectNonAir(first, second, active, stack.currentPositions());
    }

    public static boolean hasAnyNonAir(SubLevel subLevel, int minX, int minY, int minZ, int maxX, int maxY, int maxZ) {
        if (minX > maxX || minY > maxY || minZ > maxZ) {
            return false;
        }
        Level level = subLevel.getLevel();
        minY = Math.max(minY, level.getMinBuildHeight());
        maxY = Math.min(maxY, level.getMaxBuildHeight() - 1);
        if (minY > maxY) {
            return false;
        }
        LevelPlot plot = subLevel.getPlot();
        boolean serverSide = !level.isClientSide;
        if (serverSide) {
            BoundingBox3ic plotBox = plot.getBoundingBox();
            if (plotBox == null) {
                return false;
            }
            minX = Math.max(minX, plotBox.minX());
            minY = Math.max(minY, plotBox.minY());
            minZ = Math.max(minZ, plotBox.minZ());
            maxX = Math.min(maxX, plotBox.maxX());
            maxY = Math.min(maxY, plotBox.maxY());
            maxZ = Math.min(maxZ, plotBox.maxZ());
            if (minX > maxX || minY > maxY || minZ > maxZ) {
                return false;
            }
        }
        int minCx = minX >> 4;
        int maxCx = maxX >> 4;
        int minCz = minZ >> 4;
        int maxCz = maxZ >> 4;
        for (int cz = minCz; cz <= maxCz; cz++) {
            int chunkZ0 = Math.max(minZ, cz << 4) & 15;
            int chunkZ1 = Math.min(maxZ, (cz << 4) | 15) & 15;
            for (int cx = minCx; cx <= maxCx; cx++) {
                PlotChunkHolder holder = lookupHolder(plot, cx, cz);
                if (holder == null) {
                    continue;
                }
                int lx0 = Math.max(minX, cx << 4) & 15;
                int lx1 = Math.min(maxX, (cx << 4) | 15) & 15;
                int lz0 = chunkZ0;
                int lz1 = chunkZ1;
                int wy0 = minY;
                int wy1 = maxY;
                if (serverSide) {
                    BoundingBox3ic hb = holder.getBoundingBox();
                    if (hb == null) {
                        continue;
                    }
                    lx0 = Math.max(lx0, hb.minX());
                    wy0 = Math.max(wy0, hb.minY());
                    lz0 = Math.max(lz0, hb.minZ());
                    lx1 = Math.min(lx1, hb.maxX());
                    wy1 = Math.min(wy1, hb.maxY());
                    lz1 = Math.min(lz1, hb.maxZ());
                    if (lx0 > lx1 || wy0 > wy1 || lz0 > lz1) {
                        continue;
                    }
                }
                LevelChunk chunk = holder.getChunk();
                if (chunk == null) {
                    continue;
                }
                LevelChunkSection[] sections = chunk.getSections();
                int minSec = chunk.getMinSection();
                int sy0 = wy0 >> 4;
                int sy1 = wy1 >> 4;
                for (int sy = sy0; sy <= sy1; sy++) {
                    int secIdx = sy - minSec;
                    if (secIdx < 0 || secIdx >= sections.length) {
                        continue;
                    }
                    LevelChunkSection sec = sections[secIdx];
                    if (sec == null || sec.hasOnlyAir()) {
                        continue;
                    }
                    int ly0 = Math.max(wy0, sy << 4) & 15;
                    int ly1 = Math.min(wy1, (sy << 4) | 15) & 15;
                    for (int ly = ly0; ly <= ly1; ly++) {
                        for (int lz = lz0; lz <= lz1; lz++) {
                            for (int lx = lx0; lx <= lx1; lx++) {
                                if (!sec.getBlockState(lx, ly, lz).isAir()) {
                                    return true;
                                }
                            }
                        }
                    }
                }
            }
        }
        return false;
    }

    public static Iterable<BlockPos> collectNonAir(
            BlockPos first,
            BlockPos second,
            SubLevel subLevel,
            SparseBlockPositions out) {
        int rawMinX = Math.min(first.getX(), second.getX());
        int rawMinY = Math.min(first.getY(), second.getY());
        int rawMinZ = Math.min(first.getZ(), second.getZ());
        int rawMaxX = Math.max(first.getX(), second.getX());
        int rawMaxY = Math.max(first.getY(), second.getY());
        int rawMaxZ = Math.max(first.getZ(), second.getZ());

        int minX = rawMinX;
        int minY = rawMinY;
        int minZ = rawMinZ;
        int maxX = rawMaxX;
        int maxY = rawMaxY;
        int maxZ = rawMaxZ;

        Level level = subLevel.getLevel();
        LevelPlot plot = subLevel.getPlot();
        PlotChunkLookup plotLookup = plot instanceof PlotChunkLookup lookup ? lookup : null;
        int capturedVersion = plotLookup != null ? plotLookup.sablebettertps$mutationVersion() : 0;

        minY = Math.max(minY, level.getMinBuildHeight());
        maxY = Math.min(maxY, level.getMaxBuildHeight() - 1);
        if (minY > maxY) {
            out.clear();
            out.bindWindow(plotLookup, capturedVersion, rawMinX, rawMinY, rawMinZ, rawMaxX, rawMaxY, rawMaxZ);
            return plotLookup != null ? out : Collections.emptyList();
        }

        boolean serverSide = !level.isClientSide;
        if (serverSide) {
            BoundingBox3ic plotBox = plot.getBoundingBox();
            if (plotBox == null) {
                out.clear();
                out.bindWindow(plotLookup, capturedVersion, rawMinX, rawMinY, rawMinZ, rawMaxX, rawMaxY, rawMaxZ);
                return plotLookup != null ? out : Collections.emptyList();
            }
            minX = Math.max(minX, plotBox.minX());
            minY = Math.max(minY, plotBox.minY());
            minZ = Math.max(minZ, plotBox.minZ());
            maxX = Math.min(maxX, plotBox.maxX());
            maxY = Math.min(maxY, plotBox.maxY());
            maxZ = Math.min(maxZ, plotBox.maxZ());
            if (minX > maxX || minY > maxY || minZ > maxZ) {
                out.clear();
                out.bindWindow(plotLookup, capturedVersion, rawMinX, rawMinY, rawMinZ, rawMaxX, rawMaxY, rawMaxZ);
                return plotLookup != null ? out : Collections.emptyList();
            }
        }

        if (serverSide) {
            int minCx = minX >> 4;
            int maxCx = maxX >> 4;
            int minCz = minZ >> 4;
            int maxCz = maxZ >> 4;
            int tightMinX = Integer.MAX_VALUE;
            int tightMinY = Integer.MAX_VALUE;
            int tightMinZ = Integer.MAX_VALUE;
            int tightMaxX = Integer.MIN_VALUE;
            int tightMaxY = Integer.MIN_VALUE;
            int tightMaxZ = Integer.MIN_VALUE;
            for (int cz = minCz; cz <= maxCz; cz++) {
                long baseZ = (long) cz << 4;
                for (int cx = minCx; cx <= maxCx; cx++) {
                    PlotChunkHolder holder = lookupHolder(plot, cx, cz);
                    if (holder == null) {
                        continue;
                    }
                    BoundingBox3ic hb = holder.getBoundingBox();
                    if (hb == null || hb.minX() > hb.maxX() || hb.minY() > hb.maxY() || hb.minZ() > hb.maxZ()) {
                        continue;
                    }
                    long baseX = (long) cx << 4;
                    int hx0 = Math.max(minX, saturateInt(baseX + hb.minX()));
                    int hy0 = Math.max(minY, hb.minY());
                    int hz0 = Math.max(minZ, saturateInt(baseZ + hb.minZ()));
                    int hx1 = Math.min(maxX, saturateInt(baseX + hb.maxX()));
                    int hy1 = Math.min(maxY, hb.maxY());
                    int hz1 = Math.min(maxZ, saturateInt(baseZ + hb.maxZ()));
                    if (hx0 <= hx1 && hy0 <= hy1 && hz0 <= hz1) {
                        tightMinX = Math.min(tightMinX, hx0);
                        tightMinY = Math.min(tightMinY, hy0);
                        tightMinZ = Math.min(tightMinZ, hz0);
                        tightMaxX = Math.max(tightMaxX, hx1);
                        tightMaxY = Math.max(tightMaxY, hy1);
                        tightMaxZ = Math.max(tightMaxZ, hz1);
                    }
                }
            }
            if (tightMinX > tightMaxX) {
                out.clear();
                out.bindWindow(plotLookup, capturedVersion, rawMinX, rawMinY, rawMinZ, rawMaxX, rawMaxY, rawMaxZ);
                return plotLookup != null ? out : Collections.emptyList();
            }
            minX = tightMinX;
            minY = tightMinY;
            minZ = tightMinZ;
            maxX = tightMaxX;
            maxY = tightMaxY;
            maxZ = tightMaxZ;
        }

        out.clear();
        out.bindWindow(plotLookup, capturedVersion, rawMinX, rawMinY, rawMinZ, rawMaxX, rawMaxY, rawMaxZ);
        long clampedVolume = clampedBoxVolume(minX, minY, minZ, maxX, maxY, maxZ);
        boolean allowEarlyDenseSwitch = clampedVolume >= 64L && clampedVolume <= 4096L;
        long scannedCells = 0L;
        int lastCz = Integer.MIN_VALUE;
        int lastCx = Integer.MIN_VALUE;
        PlotChunkHolder cachedHolder = null;
        boolean holderValid = false;

        for (long zl = minZ; zl <= maxZ; zl++) {
            int z = (int) zl;
            int cz = z >> 4;
            int lz = z & 15;
            for (long yl = minY; yl <= maxY; yl++) {
                int y = (int) yl;
                int sy = y >> 4;
                int ly = y & 15;
                int x = minX;
                while (x <= maxX) {
                    int cx = x >> 4;
                    int chunkEndX = Math.min(maxX, (cx << 4) | 15);
                    if (!holderValid || cx != lastCx || cz != lastCz) {
                        cachedHolder = lookupHolder(plot, cx, cz);
                        lastCx = cx;
                        lastCz = cz;
                        holderValid = true;
                    }
                    LevelChunkSection sec = resolveSection(cachedHolder, serverSide, lz, y, sy);
                    if (sec != null) {
                        for (long wxl = x; wxl <= chunkEndX; wxl++) {
                            int wx = (int) wxl;
                            scannedCells++;
                            if (!sec.getBlockState(wx & 15, ly, lz).isAir()) {
                                out.add(wx, y, z);
                                int found = out.size();
                                if ((allowEarlyDenseSwitch && scannedCells <= 32L && found >= 24)
                                        || (clampedVolume >= 64L && found * 2L >= clampedVolume)) {
                                    out.useDirectClamped(minX, minY, minZ, maxX, maxY, maxZ);
                                    return out;
                                }
                            }
                        }
                    } else {
                        scannedCells += (long) chunkEndX - (long) x + 1L;
                    }
                    if (chunkEndX >= maxX) {
                        break;
                    }
                    x = chunkEndX + 1;
                }
            }
        }
        return out.isEmpty() && plotLookup == null ? Collections.emptyList() : out;
    }

    private static long clampedBoxVolume(int minX, int minY, int minZ, int maxX, int maxY, int maxZ) {
        long dx = (long) maxX - (long) minX + 1L;
        long dy = (long) maxY - (long) minY + 1L;
        long dz = (long) maxZ - (long) minZ + 1L;
        if (dx > 65536L || dy > 65536L || dz > 65536L) return Long.MAX_VALUE;
        long xy = dx * dy;
        if (xy > Long.MAX_VALUE / dz) return Long.MAX_VALUE;
        return xy * dz;
    }

    private static LevelChunkSection resolveSection(
            PlotChunkHolder holder, boolean serverSide, int lz, int wy, int sy) {
        if (holder == null) {
            return null;
        }
        if (serverSide) {
            BoundingBox3ic hb = holder.getBoundingBox();
            if (hb == null || wy < hb.minY() || wy > hb.maxY() || lz < hb.minZ() || lz > hb.maxZ()) {
                return null;
            }
        }
        LevelChunk chunk = holder.getChunk();
        if (chunk == null) {
            return null;
        }
        LevelChunkSection[] sections = chunk.getSections();
        int secIdx = sy - chunk.getMinSection();
        if (secIdx < 0 || secIdx >= sections.length) {
            return null;
        }
        LevelChunkSection sec = sections[secIdx];
        return sec == null || sec.hasOnlyAir() ? null : sec;
    }

    private static PlotChunkHolder lookupHolder(LevelPlot plot, int cx, int cz) {
        if (plot instanceof PlotChunkLookup lookup) {
            return lookup.sablebettertps$getChunkHolder(cx, cz);
        }
        return plot.getChunkHolder(plot.toLocal(new ChunkPos(cx, cz)));
    }

    private static boolean isFiniteValidBox(BoundingBox3d box) {
        return Double.isFinite(box.minX) && Double.isFinite(box.minY) && Double.isFinite(box.minZ)
                && Double.isFinite(box.maxX) && Double.isFinite(box.maxY) && Double.isFinite(box.maxZ)
                && box.minX <= box.maxX && box.minY <= box.maxY && box.minZ <= box.maxZ;
    }

    private static int saturateFloor(double value) {
        double f = Math.floor(value);
        if (f <= (double) Integer.MIN_VALUE) return Integer.MIN_VALUE;
        if (f >= (double) Integer.MAX_VALUE) return Integer.MAX_VALUE;
        return (int) f;
    }

    private static int saturateSub1(int value) {
        return value == Integer.MIN_VALUE ? Integer.MIN_VALUE : value - 1;
    }

    private static int saturateAdd1(int value) {
        return value == Integer.MAX_VALUE ? Integer.MAX_VALUE : value + 1;
    }

    private static int saturateInt(long value) {
        if (value < Integer.MIN_VALUE) return Integer.MIN_VALUE;
        if (value > Integer.MAX_VALUE) return Integer.MAX_VALUE;
        return (int) value;
    }
}
