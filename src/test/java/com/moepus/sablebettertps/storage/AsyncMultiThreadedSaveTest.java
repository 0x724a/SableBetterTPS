package com.moepus.sablebettertps.storage;

import dev.ryanhcode.sable.sublevel.storage.HoldingSubLevel;
import dev.ryanhcode.sable.sublevel.storage.holding.*;
import dev.ryanhcode.sable.sublevel.storage.serialization.SubLevelStorage;
import java.io.IOException;
import java.nio.file.*;
import java.util.*;
import java.util.concurrent.*;
import java.util.concurrent.atomic.AtomicBoolean;
import net.minecraft.world.level.ChunkPos;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import static org.junit.jupiter.api.Assertions.*;

class AsyncMultiThreadedSaveTest {
    @Test void coalescesConcurrentPostsAcrossDrains() throws Exception {
        var queue = new ConcurrentChunkStatusQueue();
        var start = new CyclicBarrier(5);
        var observed = new HashMap<Long, Boolean>();
        try (var pool = Executors.newFixedThreadPool(4)) {
            var writers = new ArrayList<Future<?>>();
            for (int thread = 0; thread < 4; thread++) {
                int offset = thread * 32;
                writers.add(pool.submit(() -> {
                    start.await();
                    for (int i = 0; i < 10_000; i++) {
                        queue.update(offset + (i & 31), (i & 32) == 0);
                        queue.update(-1, (i & 1) == 0);
                    }
                    return null;
                }));
            }
            start.await();
            for (int i = 0; i < 10_000; i++) apply(queue.drain(), observed);
            for (var writer : writers) writer.get();
            queue.update(-1, false);
            apply(queue.drain(), observed);
        }
        for (int i = 0; i < 128; i++) {
            int last = 9999 - ((9999 - (i & 31)) & 31);
            assertEquals((last & 32) == 0, observed.get((long) i));
        }
        assertEquals(false, observed.get(-1L));
        assertEquals(129, observed.size());
        assertEquals(0, queue.drain().toLoad().length);
    }

    private static void apply(ConcurrentChunkStatusQueue.DrainSnapshot snapshot, Map<Long, Boolean> state) {
        for (long key : snapshot.toUnload()) state.put(key, false);
        for (long key : snapshot.toLoad()) state.put(key, true);
    }

    @Test void restoresWovenSaveScopeAcrossReturnAndThrow(@TempDir Path dir) throws Throwable {
        WovenClasses.run(getClass(), "saveScope", dir);
    }

    static void saveScope(Path folder) throws Exception {
        var level = WovenClasses.saveReceiver();
        level.save(null, false, true);
        assertFalse(AsyncSaveScope.isAsync());
        var previous = AsyncSaveScope.enter(true);
        try {
            var failure = new IllegalStateException("Interrupted save");
            var listener = (net.minecraft.util.ProgressListener) java.lang.reflect.Proxy.newProxyInstance(
                    AsyncMultiThreadedSaveTest.class.getClassLoader(), new Class<?>[]{net.minecraft.util.ProgressListener.class},
                    (receiver, method, args) -> {
                        assertFalse(AsyncSaveScope.isAsync());
                        throw failure;
                    });
            assertSame(failure, assertThrows(IllegalStateException.class, () -> level.save(listener, true, false)));
            assertTrue(AsyncSaveScope.isAsync());
        } finally { AsyncSaveScope.exit(previous); }
    }

    private static volatile CountDownLatch entered, release;
    private static volatile String pausedForce;

    static void beforeForce(String method) throws IOException {
        if (!method.equals(pausedForce)) return;
        entered.countDown();
        try {
            if (!release.await(10, TimeUnit.SECONDS)) throw new IOException("Timed out waiting to force storage");
        } catch (InterruptedException ex) { throw new IOException(ex); }
    }

    private static void pauseAt(String method) {
        entered = new CountDownLatch(1);
        release = new CountDownLatch(1);
        pausedForce = method;
    }

    private static void resume() {
        pausedForce = null;
        release.countDown();
    }

    private static void autosave(SubLevelHoldingChunkMap map) {
        var previous = AsyncSaveScope.enter(true);
        try { map.saveAll(); }
        finally { AsyncSaveScope.exit(previous); }
    }

    @Test void servesMigrationAndDeletionFromMemoryWhilePayloadForceIsPaused(@TempDir Path dir) throws Throwable {
        WovenClasses.run(getClass(), "pausedSave", dir);
    }

    static void pausedSave(Path dir) throws Exception {
        var oldPos = new ChunkPos(0, 0);
        var newPos = new ChunkPos(32, 0);
        var ship = HoldingFixture.data(UUID.randomUUID(), List.of());
        var deleted = HoldingFixture.data(UUID.randomUUID(), List.of());
        GlobalSavedSubLevelPointer old, dead, next;
        try (var storage = new SubLevelStorage(dir)) {
            var io = (CheckedSubLevelStorage) storage;
            var f = new HoldingFixture(dir, storage);
            old = storage.attemptSaveSubLevel(oldPos, ship);
            dead = storage.attemptSaveSubLevel(oldPos, deleted);
            HoldingFixture.stageIndex(storage, oldPos, old, dead);
            storage.flush();

            var destination = f.chunk(newPos, true);
            destination.markKeepLoaded();
            var held = new HoldingSubLevel(ship, old);
            destination.acceptHoldingSubLevel(held);
            var source = f.chunk(oldPos, false);
            source.markKeepLoaded();
            ((HoldingChunkAccess) source).sablebettertps$entries().remove(deleted.uuid());
            @SuppressWarnings("unchecked")
            Set<GlobalSavedSubLevelPointer> deletions = mapField(f.map, "queuedDeletion", Set.class);
            deletions.add(dead);

            pauseAt("write");
            var saving = CompletableFuture.runAsync(() -> autosave(f.map));
            try {
                assertTrue(entered.await(5, TimeUnit.SECONDS));
                assertFalse(saving.isDone());
                assertEquals(old, held.pointer());
                var index = io.sablebettertps$loadHoldingChunkChecked(newPos).value().getSubLevelPointers();
                assertEquals(1, index.size());
                assertEquals(ship.uuid(), storage.attemptLoadSubLevel(newPos, index.getFirst()).uuid());
                assertNull(storage.attemptLoadSubLevel(oldPos, dead.local()));
                var reserved = storage.attemptSaveSubLevel(oldPos, deleted);
                assertNotEquals(old, reserved);
                assertNotEquals(dead, reserved);
            } finally { resume(); }
            saving.get(5, TimeUnit.SECONDS);
            next = held.pointer();
            assertEquals(newPos, next.chunkPos());
            ship.fullTag().putInt("epoch", 2);
            pauseAt("write");
            try {
                autosave(f.map);
                assertTrue(entered.await(5, TimeUnit.SECONDS));
                ship.fullTag().putInt("changed", 8);
                var image = storage.attemptLoadSubLevel(newPos, next.local()).fullTag();
                assertEquals(2, image.getInt("epoch"));
                assertFalse(image.contains("changed"));
                image.putInt("changed", 9);
                assertFalse(storage.attemptLoadSubLevel(newPos, next.local()).fullTag().contains("changed"));
            } finally { resume(); }
            storage.flush();
            var reused = storage.attemptSaveSubLevel(oldPos, ship);
            assertEquals(old, reused);
            storage.attemptSaveSubLevel(reused, null);
        }
        try (var storage = new SubLevelStorage(dir)) {
            assertNull(storage.attemptLoadHoldingChunk(oldPos));
            assertNull(storage.attemptLoadSubLevel(oldPos, dead.local()));
            assertNull(storage.attemptLoadSubLevel(oldPos, old.local()));
            assertEquals(List.of(next.local()), storage.attemptLoadHoldingChunk(newPos).getSubLevelPointers());
            var persisted = storage.attemptLoadSubLevel(newPos, next.local());
            assertEquals(ship.uuid(), persisted.uuid());
            assertEquals(2, persisted.fullTag().getInt("epoch"));
            assertFalse(persisted.fullTag().contains("changed"));
        }
    }

    @Test void releasesRetiredSlotOnlyAfterItsHeaderIsDurable(@TempDir Path dir) throws Throwable {
        WovenClasses.run(getClass(), "reclaim", dir);
    }

    static void reclaim(Path dir) throws Exception {
        var pos = new ChunkPos(-2, -1);
        var ship = HoldingFixture.data(UUID.randomUUID(), List.of());
        try (var storage = new SubLevelStorage(dir)) {
            var io = (CheckedSubLevelStorage) storage;
            var old = storage.attemptSaveSubLevel(pos, ship);
            HoldingFixture.stageIndex(storage, pos, old);
            storage.flush();
            assertFalse(io.sablebettertps$saveSubLevelAtPointerChecked(old, null));
            storage.attemptRemoveHoldingChunk(pos);
            storage.attemptSaveSubLevel(old, null);
            pauseAt("reclaim");
            var done = io.sablebettertps$coordinator().submit();
            try {
                assertTrue(entered.await(5, TimeUnit.SECONDS));
                CompletableFuture.runAsync(() ->
                        assertEquals(StorageReadStatus.ABSENT, io.sablebettertps$loadSubLevelChecked(pos, old.local()).status())).get(5, TimeUnit.SECONDS);
                assertFalse(done.isDone());
                assertNotEquals(old, storage.attemptSaveSubLevel(pos, ship));
                assertFalse(io.sablebettertps$saveSubLevelAtPointerChecked(old, ship));
            } finally { resume(); }
            done.get(5, TimeUnit.SECONDS);
            assertEquals(old, storage.attemptSaveSubLevel(pos, ship));
        }
    }

    @Test void readsWholeSnapshotsAcrossConcurrentCommits(@TempDir Path dir) throws Throwable {
        WovenClasses.run(getClass(), "hammer", dir);
    }

    static void hammer(Path dir) throws Exception {
        var a = new ChunkPos(0, 0);
        var b = new ChunkPos(1, 0);
        var ship = HoldingFixture.data(UUID.randomUUID(), List.of());
        var stop = new AtomicBoolean();
        var ready = new CountDownLatch(7);
        try (var storage = new SubLevelStorage(dir); var threads = Executors.newFixedThreadPool(8)) {
            var io = (CheckedSubLevelStorage) storage;
            var readers = new ArrayList<Future<?>>();
            for (int t = 0; t < 7; t++) readers.add(threads.submit(() -> {
                ready.countDown();
                int reads = 0;
                do {
                    for (var pos : List.of(a, b)) {
                        var chunk = io.sablebettertps$loadHoldingChunkChecked(pos);
                        assertNotEquals(StorageReadStatus.IO_ERROR, chunk.status());
                        if (chunk.value() == null) continue;
                        for (var p : chunk.value().getSubLevelPointers()) {
                            var data = io.sablebettertps$loadSubLevelChecked(pos, p);
                            // The pointer may retire between these two independent reads.
                            assertNotEquals(StorageReadStatus.IO_ERROR, data.status());
                            if (data.value() != null) {
                                assertEquals(ship.uuid(), data.value().uuid());
                                var tag = data.value().fullTag();
                                assertEquals(tag.getInt("version"), tag.getInt("mirror"));
                            }
                        }
                    }
                } while (++reads < 100 || !stop.get());
            }));
            try {
                threads.submit(() -> {
                    assertTrue(ready.await(5, TimeUnit.SECONDS));
                    GlobalSavedSubLevelPointer prior = null;
                    for (int i = 1; i <= 256; i++) {
                        var pos = i % 2 == 0 ? a : b;
                        ship.fullTag().putInt("version", i);
                        ship.fullTag().putInt("mirror", i);
                        var next = storage.attemptSaveSubLevel(pos, ship);
                        if (prior != null) assertNotEquals(prior.local(), next.local());
                        HoldingFixture.stageIndex(storage, pos, next);
                        if (prior != null) {
                            storage.attemptRemoveHoldingChunk(prior.chunkPos());
                            storage.attemptSaveSubLevel(prior, null);
                        }
                        io.sablebettertps$coordinator().submit();
                        if (i % 8 == 0) storage.flush();
                        prior = next;
                    }
                    return null;
                }).get(30, TimeUnit.SECONDS);
            } finally { stop.set(true); }
            for (var reader : readers) reader.get(10, TimeUnit.SECONDS);
        }
        try (var storage = new SubLevelStorage(dir)) {
            assertNull(storage.attemptLoadHoldingChunk(b));
            var p = storage.attemptLoadHoldingChunk(a).getSubLevelPointers().getFirst();
            assertEquals(256, storage.attemptLoadSubLevel(a, p).fullTag().getInt("version"));
        }
    }

    private static <T> T mapField(SubLevelHoldingChunkMap map, String field, Class<T> type) throws Exception {
        var f = SubLevelHoldingChunkMap.class.getDeclaredField(field);
        f.setAccessible(true);
        return type.cast(f.get(map));
    }

}
