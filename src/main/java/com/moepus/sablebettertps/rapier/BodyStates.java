// Formal-Spec: formal/SableBetterTpsVerify/VoxelMaterialDedup.lean sha256:3a1d41d3c7a6b45acbbc093c8ff3b4c40707fb1fbf3790197a02f1779b3f8f29
package com.moepus.sablebettertps.rapier;

import dev.ryanhcode.sable.companion.math.Pose3d;
import it.unimi.dsi.fastutil.ints.Int2IntOpenHashMap;
import it.unimi.dsi.fastutil.ints.Int2ObjectMap;

/** Only the harvesting thread consumes the batched poses; in-flight body mutations exclude stale rows. */
public final class BodyStates {
    private final Int2IntOpenHashMap offsets = new Int2IntOpenHashMap();
    private final Int2IntOpenHashMap mutating = new Int2IntOpenHashMap();
    private Thread reader;
    private int depth;
    private int[] ids = {};
    private double[] rows = {};

    public BodyStates() {
        offsets.defaultReturnValue(-1);
    }

    public synchronized void refresh(long scene, Int2ObjectMap<?> bodies) {
        Thread current = Thread.currentThread();
        if (reader != null) {
            if (reader == current) depth++;
            return;
        }
        int count = bodies.size();
        if (count == 0) return;
        if (ids.length < count) {
            ids = new int[count];
            rows = new double[Math.multiplyExact(count, 13)];
        }
        bodies.keySet().toArray(ids);
        if (RapierBridge.readBodyStatesBatch(scene, ids, count, rows) <= 0) return;
        offsets.clear();
        for (int i = 0; i < count; i++) {
            int id = ids[i];
            if (!Double.isNaN(rows[i * 13]) && mutating.get(id) <= 0) {
                offsets.put(id, i * 13);
            }
        }
        reader = current;
        depth = 1;
    }

    public synchronized void clear() {
        if (reader != Thread.currentThread()) return;
        if (--depth <= 0) {
            depth = 0;
            reader = null;
            offsets.clear();
        }
    }

    public synchronized void beginMutation(int id) {
        mutating.addTo(id, 1);
        if (reader != null) offsets.remove(id);
    }

    public synchronized void endMutation(int id) {
        int next = mutating.get(id) - 1;
        if (next <= 0) mutating.remove(id);
        else mutating.put(id, next);
        if (reader != null) offsets.remove(id);
    }

    public synchronized void invalidate(int id) {
        if (reader != null) offsets.remove(id);
    }

    public synchronized boolean pose(int id, Pose3d dest) {
        if (reader != Thread.currentThread() || mutating.get(id) > 0) return false;
        int i = offsets.get(id);
        if (i < 0) return false;
        dest.position().set(rows[i], rows[i + 1], rows[i + 2]);
        dest.orientation().set(rows[i + 3], rows[i + 4], rows[i + 5], rows[i + 6]);
        return true;
    }
}
