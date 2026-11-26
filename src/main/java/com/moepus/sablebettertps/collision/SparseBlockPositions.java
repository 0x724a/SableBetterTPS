// Formal-Spec: formal/SableBetterTpsVerify/EntityCollisionPrune.lean sha256:58c466b13dad64b32a6fd25b30bc78326b084be46844ba0b3cb352a102782a21
package com.moepus.sablebettertps.collision;

import java.util.Arrays;
import java.util.Iterator;
import java.util.NoSuchElementException;
import net.minecraft.core.BlockPos;

public final class SparseBlockPositions implements Iterable<BlockPos> {
    private int[] coords = new int[64 * 3];
    private int count;
    private boolean directClamped;
    private int cMinX, cMinY, cMinZ, cMaxX, cMaxY, cMaxZ;
    private final Cursor[] cursors = new Cursor[8];
    private int issuedCursors;
    private PlotChunkLookup plotLookup;
    private int capturedVersion;
    private int qMinX, qMinY, qMinZ, qMaxX, qMaxY, qMaxZ;

    public void clear() {
        count = 0;
        directClamped = false;
        issuedCursors = 0;
        plotLookup = null;
    }

    public void bindWindow(PlotChunkLookup lookup, int version,
                           int minX, int minY, int minZ, int maxX, int maxY, int maxZ) {
        this.plotLookup = lookup;
        this.capturedVersion = version;
        this.qMinX = minX;
        this.qMinY = minY;
        this.qMinZ = minZ;
        this.qMaxX = maxX;
        this.qMaxY = maxY;
        this.qMaxZ = maxZ;
    }

    public void useDirectClamped(int minX, int minY, int minZ, int maxX, int maxY, int maxZ) {
        this.count = 0;
        this.directClamped = true;
        this.cMinX = minX;
        this.cMinY = minY;
        this.cMinZ = minZ;
        this.cMaxX = maxX;
        this.cMaxY = maxY;
        this.cMaxZ = maxZ;
    }

    public boolean isEmpty() {
        return !directClamped && count == 0;
    }

    public boolean isDirectClamped() {
        return directClamped;
    }

    public int size() {
        return count;
    }

    public void add(int x, int y, int z) {
        int base = count * 3;
        if (base + 3 > coords.length) {
            coords = Arrays.copyOf(coords, coords.length << 1);
        }
        coords[base] = x;
        coords[base + 1] = y;
        coords[base + 2] = z;
        count++;
    }

    @Override
    public Iterator<BlockPos> iterator() {
        int slot = issuedCursors++;
        Cursor cursor;
        if (slot < cursors.length) {
            cursor = cursors[slot];
            if (cursor == null) {
                cursor = new Cursor();
                cursors[slot] = cursor;
            }
        } else {
            cursor = new Cursor();
        }
        cursor.reset(coords, count, directClamped,
                cMinX, cMinY, cMinZ, cMaxX, cMaxY, cMaxZ,
                plotLookup, capturedVersion,
                qMinX, qMinY, qMinZ, qMaxX, qMaxY, qMaxZ);
        return cursor;
    }

    private static final class Cursor implements Iterator<BlockPos> {
        private final BlockPos.MutableBlockPos current = new BlockPos.MutableBlockPos();
        private int[] snapCoords;
        private int snapCount;
        private int index;
        private PlotChunkLookup plotLookup;
        private int capturedVersion;
        private int qMinX, qMinY, qMinZ, qMaxX, qMaxY, qMaxZ;
        private boolean directMode;
        private boolean mutatedMode;
        private int dMinX, dMinY, dMinZ, dMaxX, dMaxY, dMaxZ;
        private boolean started;
        private int lastX, lastY, lastZ;
        private boolean nextReady;
        private boolean exhausted;
        private int nextX, nextY, nextZ;

        void reset(int[] snapCoords, int snapCount, boolean directClamped,
                   int cMinX, int cMinY, int cMinZ, int cMaxX, int cMaxY, int cMaxZ,
                   PlotChunkLookup plotLookup, int capturedVersion,
                   int qMinX, int qMinY, int qMinZ, int qMaxX, int qMaxY, int qMaxZ) {
            this.snapCoords = snapCoords;
            this.snapCount = snapCount;
            this.index = 0;
            this.plotLookup = plotLookup;
            this.capturedVersion = capturedVersion;
            this.qMinX = qMinX;
            this.qMinY = qMinY;
            this.qMinZ = qMinZ;
            this.qMaxX = qMaxX;
            this.qMaxY = qMaxY;
            this.qMaxZ = qMaxZ;
            this.directMode = directClamped;
            this.mutatedMode = false;
            this.dMinX = cMinX;
            this.dMinY = cMinY;
            this.dMinZ = cMinZ;
            this.dMaxX = cMaxX;
            this.dMaxY = cMaxY;
            this.dMaxZ = cMaxZ;
            this.started = false;
            this.nextReady = false;
            this.exhausted = false;
        }

        private void prepareNext() {
            if (!mutatedMode && plotLookup != null && plotLookup.sablebettertps$mutationVersion() != capturedVersion) {
                mutatedMode = true;
                directMode = true;
                nextReady = false;
                exhausted = false;
                dMinX = qMinX;
                dMinY = qMinY;
                dMinZ = qMinZ;
                dMaxX = qMaxX;
                dMaxY = qMaxY;
                dMaxZ = qMaxZ;
            }
            if (nextReady || exhausted) {
                return;
            }
            if (!directMode) {
                if (index >= snapCount) {
                    exhausted = true;
                    return;
                }
                int base = index * 3;
                index++;
                nextX = snapCoords[base];
                nextY = snapCoords[base + 1];
                nextZ = snapCoords[base + 2];
                nextReady = true;
                return;
            }
            if (dMinX > dMaxX || dMinY > dMaxY || dMinZ > dMaxZ) {
                exhausted = true;
                return;
            }
            if (!started) {
                nextX = dMinX;
                nextY = dMinY;
                nextZ = dMinZ;
                nextReady = true;
                return;
            }
            if (lastX < dMaxX) {
                nextX = lastX + 1;
                nextY = lastY;
                nextZ = lastZ;
                nextReady = true;
            } else if (lastY < dMaxY) {
                nextX = dMinX;
                nextY = lastY + 1;
                nextZ = lastZ;
                nextReady = true;
            } else if (lastZ < dMaxZ) {
                nextX = dMinX;
                nextY = dMinY;
                nextZ = lastZ + 1;
                nextReady = true;
            } else {
                exhausted = true;
            }
        }

        @Override
        public boolean hasNext() {
            prepareNext();
            return nextReady;
        }

        @Override
        public BlockPos next() {
            prepareNext();
            if (!nextReady) {
                throw new NoSuchElementException();
            }
            nextReady = false;
            started = true;
            lastX = nextX;
            lastY = nextY;
            lastZ = nextZ;
            return current.set(nextX, nextY, nextZ);
        }
    }
}
