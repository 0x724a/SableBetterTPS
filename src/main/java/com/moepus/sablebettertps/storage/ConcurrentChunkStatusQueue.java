// Formal-Spec: formal/SableBetterTpsVerify/ChunkStatusAndTracking.lean sha256:91a3a9aaada3faf449fbf47d048cd4120afdb7fd4f429688933057941614fc0b
// Formal-Spec: formal/tla/AsyncTwoPhaseStorage.cfg sha256:12e2b46b84b1b1aeb230ad786855c8992f540cf46bff0a5a1cc4ca3338d69bfe
// Formal-Spec: formal/tla/AsyncTwoPhaseStorage.tla sha256:09eee253798ee6be2667fff02dd475672f835b5362eac07984a33fade4f02cab
package com.moepus.sablebettertps.storage;

import it.unimi.dsi.fastutil.longs.LongArrayList;
import java.util.concurrent.ConcurrentHashMap;

public final class ConcurrentChunkStatusQueue {
    private static final long[] NONE = {};
    private static final DrainSnapshot EMPTY = new DrainSnapshot(NONE, NONE);
    private final ConcurrentHashMap<Long, Boolean> pending = new ConcurrentHashMap<>();

    public record DrainSnapshot(long[] toUnload, long[] toLoad) {}

    public void update(long chunkKey, boolean loaded) {
        pending.put(chunkKey, loaded);
    }

    public void restoreIfAbsent(long chunkKey, boolean loaded) {
        pending.putIfAbsent(chunkKey, loaded);
    }

    public DrainSnapshot drain() {
        if (pending.isEmpty()) return EMPTY;
        var unload = new LongArrayList();
        var load = new LongArrayList();
        for (Long key : pending.keySet()) {
            Boolean state = pending.get(key);
            if (state != null && pending.remove(key, state)) (state ? load : unload).add(key.longValue());
        }
        return unload.isEmpty() && load.isEmpty() ? EMPTY : new DrainSnapshot(unload.toLongArray(), load.toLongArray());
    }
}
