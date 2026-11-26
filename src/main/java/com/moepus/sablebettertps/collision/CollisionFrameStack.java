// Formal-Spec: formal/SableBetterTpsVerify/EntityCollisionPrune.lean sha256:58c466b13dad64b32a6fd25b30bc78326b084be46844ba0b3cb352a102782a21
package com.moepus.sablebettertps.collision;

import dev.ryanhcode.sable.companion.math.Pose3d;
import dev.ryanhcode.sable.companion.math.Pose3dc;
import dev.ryanhcode.sable.sublevel.SubLevel;
import java.util.Arrays;
import org.joml.Quaterniondc;

public final class CollisionFrameStack {
    private static final class VerifiedEmptyFrame {
        private static final int INDEX_THRESHOLD = 16;

        SubLevel[] ships = new SubLevel[8];
        int[] versions = new int[8];
        Pose3d[] lastPoses = new Pose3d[8];
        Pose3d[] logicalPoses = new Pose3d[8];
        int[] bounds = new int[8 * 6];
        int[] table;
        boolean indexed;
        int count;

        void clear() {
            Arrays.fill(ships, 0, count, null);
            if (indexed) {
                Arrays.fill(table, 0);
                indexed = false;
            }
            count = 0;
        }

        private static int mixIdentity(SubLevel ship) {
            int h = System.identityHashCode(ship) * 0x9E3779B9;
            return h ^ (h >>> 16);
        }

        private void rebuildTable(int minCap) {
            int cap = table == null ? 32 : table.length;
            while (cap < minCap) cap <<= 1;
            if (table == null || table.length < cap) {
                table = new int[cap];
            } else {
                Arrays.fill(table, 0);
            }
            int mask = cap - 1;
            for (int idx = 0; idx < count; idx++) {
                int slot = mixIdentity(ships[idx]) & mask;
                while (table[slot] != 0) {
                    slot = (slot + 1) & mask;
                }
                table[slot] = idx + 1;
            }
            indexed = true;
        }

        private int findSlot(SubLevel ship) {
            if (!indexed) {
                for (int i = 0; i < count; i++) {
                    if (ships[i] == ship) return i;
                }
                return -1;
            }
            int mask = table.length - 1;
            int slot = mixIdentity(ship) & mask;
            while (true) {
                int entry = table[slot];
                if (entry == 0) return -1;
                int idx = entry - 1;
                if (ships[idx] == ship) return idx;
                slot = (slot + 1) & mask;
            }
        }

        void record(SubLevel ship, int version, Pose3dc lastPose, Pose3dc logicalPose,
                    int minX, int minY, int minZ, int maxX, int maxY, int maxZ) {
            int existing = findSlot(ship);
            int i = existing >= 0 ? existing : count;
            if (existing < 0 && i >= ships.length) {
                int cap = ships.length << 1;
                ships = Arrays.copyOf(ships, cap);
                versions = Arrays.copyOf(versions, cap);
                lastPoses = Arrays.copyOf(lastPoses, cap);
                logicalPoses = Arrays.copyOf(logicalPoses, cap);
                bounds = Arrays.copyOf(bounds, cap * 6);
            }
            ships[i] = ship;
            versions[i] = version;
            Pose3d lp = lastPoses[i];
            if (lp == null) lastPoses[i] = lp = new Pose3d();
            lp.set(lastPose);
            Pose3d gp = logicalPoses[i];
            if (gp == null) logicalPoses[i] = gp = new Pose3d();
            gp.set(logicalPose);
            int b = i * 6;
            bounds[b] = minX;
            bounds[b + 1] = minY;
            bounds[b + 2] = minZ;
            bounds[b + 3] = maxX;
            bounds[b + 4] = maxY;
            bounds[b + 5] = maxZ;
            if (existing < 0) {
                count = i + 1;
                if (!indexed) {
                    if (count >= INDEX_THRESHOLD) {
                        rebuildTable(count << 1);
                    }
                } else if (count << 1 > table.length) {
                    rebuildTable(table.length << 1);
                } else {
                    int mask = table.length - 1;
                    int slot = mixIdentity(ship) & mask;
                    while (table[slot] != 0) {
                        slot = (slot + 1) & mask;
                    }
                    table[slot] = i + 1;
                }
            }
        }

        private static boolean samePose(Pose3dc a, Pose3dc b) {
            return a.position().equals(b.position())
                    && a.orientation().equals(b.orientation())
                    && a.rotationPoint().equals(b.rotationPoint())
                    && a.scale().equals(b.scale());
        }

        boolean matchesEmpty(SubLevel ship, int curVersion, int qMinX, int qMinY, int qMinZ,
                             int qMaxX, int qMaxY, int qMaxZ) {
            int i = findSlot(ship);
            if (i < 0 || versions[i] != curVersion) return false;
            if (!samePose(lastPoses[i], ship.lastPose()) || !samePose(logicalPoses[i], ship.logicalPose())) {
                return false;
            }
            int b = i * 6;
            return bounds[b] <= qMinX && qMaxX <= bounds[b + 3]
                    && bounds[b + 1] <= qMinY && qMaxY <= bounds[b + 4]
                    && bounds[b + 2] <= qMinZ && qMaxZ <= bounds[b + 5];
        }
    }

    private SparseBlockPositions[] frames;
    private Quaterniondc[] orientations;
    private SubLevel[] tracking;
    private SubLevel[] active;
    private VerifiedEmptyFrame[] emptyFrames;
    private int depth;

    private int ensureFrameSlot() {
        int idx = depth > 0 ? depth - 1 : 0;
        if (frames == null) {
            int cap = Math.max(4, idx + 1);
            frames = new SparseBlockPositions[cap];
            orientations = new Quaterniondc[cap];
            tracking = new SubLevel[cap];
            active = new SubLevel[cap];
            emptyFrames = new VerifiedEmptyFrame[cap];
        } else if (idx >= frames.length) {
            int cap = frames.length;
            while (cap <= idx) cap <<= 1;
            frames = Arrays.copyOf(frames, cap);
            orientations = Arrays.copyOf(orientations, cap);
            tracking = Arrays.copyOf(tracking, cap);
            active = Arrays.copyOf(active, cap);
            emptyFrames = Arrays.copyOf(emptyFrames, cap);
        }
        return idx;
    }

    public void enterScope() {
        depth++;
        int idx = ensureFrameSlot();
        orientations[idx] = null;
        tracking[idx] = null;
        active[idx] = null;
        if (emptyFrames[idx] != null) emptyFrames[idx].clear();
    }

    public void exitScope() {
        if (depth > 0) {
            int idx = depth - 1;
            if (orientations != null && idx < orientations.length) {
                orientations[idx] = null;
                tracking[idx] = null;
                active[idx] = null;
                if (emptyFrames[idx] != null) emptyFrames[idx].clear();
            }
            depth--;
        }
    }

    public void setCustomOrientation(Quaterniondc orientation) {
        orientations[ensureFrameSlot()] = orientation;
    }

    public Quaterniondc customOrientation() {
        return orientations[ensureFrameSlot()];
    }

    public void setTrackingSubLevel(SubLevel ship) {
        tracking[ensureFrameSlot()] = ship;
    }

    public SubLevel trackingSubLevel() {
        return tracking[ensureFrameSlot()];
    }

    public void setActiveSubLevel(SubLevel ship) {
        active[ensureFrameSlot()] = ship;
    }

    public SubLevel activeSubLevel() {
        return active[ensureFrameSlot()];
    }

    public SparseBlockPositions currentPositions() {
        int idx = ensureFrameSlot();
        SparseBlockPositions slot = frames[idx];
        if (slot == null) {
            slot = new SparseBlockPositions();
            frames[idx] = slot;
        }
        return slot;
    }

    public void recordVerifiedEmpty(SubLevel ship, int version, Pose3dc lastPose, Pose3dc logicalPose,
                                    int minX, int minY, int minZ, int maxX, int maxY, int maxZ) {
        int idx = ensureFrameSlot();
        VerifiedEmptyFrame ef = emptyFrames[idx];
        if (ef == null) emptyFrames[idx] = ef = new VerifiedEmptyFrame();
        ef.record(ship, version, lastPose, logicalPose, minX, minY, minZ, maxX, maxY, maxZ);
    }

    public boolean isVerifiedEmpty(SubLevel ship, int curVersion,
                                   int qMinX, int qMinY, int qMinZ, int qMaxX, int qMaxY, int qMaxZ) {
        int idx = ensureFrameSlot();
        VerifiedEmptyFrame ef = emptyFrames[idx];
        return ef != null && ef.matchesEmpty(ship, curVersion, qMinX, qMinY, qMinZ, qMaxX, qMaxY, qMaxZ);
    }
}
