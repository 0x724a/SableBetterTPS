package com.moepus.sablebettertps.storage;

import dev.ryanhcode.sable.sublevel.storage.HoldingSubLevel;
import dev.ryanhcode.sable.sublevel.storage.holding.*;
import dev.ryanhcode.sable.sublevel.storage.region.*;
import dev.ryanhcode.sable.sublevel.storage.serialization.*;
import java.io.IOException;
import java.nio.ByteBuffer;
import java.nio.channels.FileChannel;
import java.nio.file.*;
import java.util.*;
import net.minecraft.nbt.CompoundTag;
import net.minecraft.world.level.ChunkPos;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import static org.junit.jupiter.api.Assertions.*;

class CheckedStorageAndTwoPhaseCommitTest {
    @Test void distinguishesUnallocatedCorruptAndPresentSlots(@TempDir Path dir) throws Throwable {
        WovenClasses.run(getClass(), "sectors", dir);
    }

    static void sectors(Path dir) throws Exception {
        Path path = dir.resolve("r.0.0.0.slvls");
        var tag = new CompoundTag();
        tag.putString("payload", "cargo");
        var key = new SectorFileStore.Key(0, 0, 0);
        try (var stock = new SubLevelStorageFile(path, dir)) { stock.write(2, tag); }
        try (var file = new SectorFileStore(dir, key, false)) {
            assertNull(file.read(1));
            assertEquals(tag, file.read(2));
            int oldSpan = file.span(2);
            var updatedTag = new CompoundTag();
            updatedTag.putString("payload", "updated-cargo");
            file.write(Map.of(2, updatedTag));
            int newSpan = file.span(2);
            assertNotEquals(oldSpan >>> 8, newSpan >>> 8, "Copy-on-write update must allocate a disjoint physical sector");
            assertEquals(updatedTag, file.read(2));
            file.write(Map.of(2, tag, 4, tag));
        }
        try (var stock = new SubLevelStorageFile(path, dir)) { assertEquals(tag, stock.read(4)); }
        var pos = new ChunkPos(1, 2);
        try (var storage = new SubLevelStorage(dir)) {
            var io = (CheckedSubLevelStorage) storage;
            assertEquals(StorageReadStatus.ABSENT, io.sablebettertps$loadHoldingChunkChecked(pos).status());
            var missing = new SavedSubLevelPointer((short) 0, (short) 9);
            assertEquals(StorageReadStatus.ABSENT, io.sablebettertps$loadSubLevelChecked(pos, missing).status());
            var index = new SubLevelHoldingChunk(pos);
            index.getSubLevelPointers().add(missing);
            assertFalse(io.sablebettertps$stageHoldingChunk(pos, index));
            try (var region = new SubLevelRegionFile(dir.resolve("r.0.0.slvlr"), dir)) {
                region.trySave(pos.getRegionLocalX(), pos.getRegionLocalZ(), index);
            }
        }
        try (var storage = new SubLevelStorage(dir)) {
            var io = (CheckedSubLevelStorage) storage;
            assertEquals(StorageReadStatus.ABSENT, io.sablebettertps$loadSubLevelChecked(pos,
                    new SavedSubLevelPointer((short) 0, (short) 9)).status());
        }
        var truncated = dir.resolve("r.1.0.slvlr");
        Files.write(truncated, new byte[]{1, 2, 3});
        assertThrows(IOException.class, () -> new SectorFileStore(dir, new SectorFileStore.Key(1, 0, -1), false));
        assertArrayEquals(new byte[]{1, 2, 3}, Files.readAllBytes(truncated));

        var negPos = new ChunkPos(-1, 34);
        var negKey = new SectorFileStore.Key(negPos, -1);
        int negSlot = negPos.getRegionLocalX() | negPos.getRegionLocalZ() << 5;
        var nextPtr = new SavedSubLevelPointer((short) 2, (short) 61);
        try (var store = new SectorFileStore(dir, negKey, true)) {
            var idx = new CompoundTag();
            idx.putIntArray("pointers", new int[]{nextPtr.packed()});
            store.write(Map.of(negSlot, idx));
        }
        try (var stock = new SubLevelRegionFile(negKey.path(dir), dir)) {
            assertEquals(List.of(nextPtr), stock.read(negPos).getSubLevelPointers());
        }
    }

    @Test void retriesMigrationThroughWriteAndFlushFailures(@TempDir Path dir) throws Throwable {
        WovenClasses.run(getClass(), "migration", dir);
    }

    @Test void persistsInterimEditsAfterRetriedMigrationAndIsolatesNestedTransactions(@TempDir Path dir) throws Throwable {
        WovenClasses.run(getClass(), "interimStampAndNestedSavepoints", dir);
    }

    static void interimStampAndNestedSavepoints(Path dir) throws Exception {
        // 1. Retried publication must stamp the persisted snapshot (rev=1), never an unpersisted interim edit (rev=2)
        var stampDir = dir.resolve("stamp");
        Files.createDirectories(stampDir);
        var oldPos = new ChunkPos(1, 0);
        var newPos = new ChunkPos(40, 0);
        var data = HoldingFixture.data(UUID.randomUUID(), List.of());
        data.fullTag().putInt("rev", 1);
        try (var storage = new FaultStorage(stampDir)) {
            var f = new HoldingFixture(stampDir, storage);
            var old = storage.attemptSaveSubLevel(oldPos, data);
            HoldingFixture.stageIndex(storage, oldPos, old);
            storage.flush();
            var dstChunk = f.chunk(newPos, true);
            dstChunk.markKeepLoaded();
            f.chunk(oldPos, false).markKeepLoaded();
            var held = new HoldingSubLevel(data, old);
            dstChunk.acceptHoldingSubLevel(held);

            storage.failFlush = true;
            f.map.saveAll();
            assertEquals(old, held.pointer());

            // Edit in-memory NBT to rev=2 while publication of rev=1 is still pending retry
            held.data().fullTag().putInt("rev", 2);
            storage.failFlush = false;
            f.map.saveAll();
            f.map.saveAll();
            assertNotEquals(old, held.pointer());
            var dstKey = new SectorFileStore.Key(newPos, held.pointer().storageIndex());
            try (var file = new SectorFileStore(stampDir, dstKey, false)) {
                var diskTag = file.read(held.pointer().subLevelIndex());
                assertNotNull(diskTag);
                assertEquals(2, diskTag.getInt("rev"), "Interim NBT edit during pending migration must be persisted");
            }
        }

        // 2. Nested stageChanges savepoint isolation: failed outer leaves zero durable/overlay residue,
        //    and failed inner rolls back without corrupting outer transaction
        var txDir = dir.resolve("nested");
        Files.createDirectories(txDir);
        var pos = new ChunkPos(0, 0);
        try (var engine = new SubLevelStorageEngine(txDir)) {
            var outerTag = HoldingFixture.data(UUID.randomUUID(), List.of()).fullTag();
            boolean committedA = engine.stageChanges(() -> {
                assertTrue(engine.stageChanges(() -> true));
                assertNotNull(engine.allocate(pos, outerTag));
                return false;
            });
            assertFalse(committedA);
            engine.flush();
            assertEquals(StorageReadStatus.ABSENT, engine.read(pos).status());
            assertFalse(Files.exists(new SectorFileStore.Key(pos, 0).path(txDir)));

            var childTag = HoldingFixture.data(UUID.randomUUID(), List.of()).fullTag();
            boolean committedB = engine.stageChanges(() -> {
                assertTrue(engine.stageChanges(() -> {
                    var ptr = engine.allocate(pos, childTag);
                    assertNotNull(ptr);
                    var idx = new SubLevelHoldingChunk(pos);
                    idx.getSubLevelPointers().add(ptr.local());
                    return engine.stage(pos, idx);
                }));
                return false;
            });
            assertFalse(committedB);
            engine.flush();
            assertEquals(StorageReadStatus.ABSENT, engine.read(pos).status());
            assertFalse(Files.exists(new SectorFileStore.Key(pos, 0).path(txDir)));

            var keepTag = HoldingFixture.data(UUID.randomUUID(), List.of()).fullTag();
            var dropTag = HoldingFixture.data(UUID.randomUUID(), List.of()).fullTag();
            final GlobalSavedSubLevelPointer[] keptPtr = new GlobalSavedSubLevelPointer[1];
            boolean committedC = engine.stageChanges(() -> {
                keptPtr[0] = engine.allocate(pos, keepTag);
                assertEquals(0, keptPtr[0].subLevelIndex(), "Rolled-back outer allocations must release slot 0");
                assertFalse(engine.stageChanges(() -> {
                    var dropped = engine.allocate(pos, dropTag);
                    assertEquals(1, dropped.subLevelIndex());
                    return false;
                }));
                var idx = new SubLevelHoldingChunk(pos);
                idx.getSubLevelPointers().add(keptPtr[0].local());
                return engine.stage(pos, idx);
            });
            assertTrue(committedC);
            engine.flush();
            assertEquals(List.of(keptPtr[0].local()), engine.read(pos).value().getSubLevelPointers());
            assertEquals(1, engine.allocate(pos, dropTag).subLevelIndex(), "Failed inner savepoint must release slot 1");
        }

        // 3. ServerLevelSaveMixin enters AsyncSaveScope(!flush) and restores previous state on exit
        var level = WovenClasses.saveReceiver();
        assertFalse(AsyncSaveScope.isAsync());
        var observed = new ArrayList<Boolean>();
        var probe = new net.minecraft.util.ProgressListener() {
            @Override public void progressStartNoAbort(net.minecraft.network.chat.Component c) {
                observed.add(AsyncSaveScope.isAsync());
                throw new IllegalStateException("probe exit");
            }
            @Override public void progressStart(net.minecraft.network.chat.Component c) {}
            @Override public void progressStage(net.minecraft.network.chat.Component c) {}
            @Override public void progressStagePercentage(int p) {}
            @Override public void stop() {}
        };
        assertThrows(IllegalStateException.class, () -> level.save(probe, false, false));
        assertFalse(AsyncSaveScope.isAsync());
        Boolean prev = AsyncSaveScope.enter(true);
        try {
            assertThrows(IllegalStateException.class, () -> level.save(probe, true, false));
            assertTrue(AsyncSaveScope.isAsync());
        } finally {
            AsyncSaveScope.exit(prev);
        }
        assertFalse(AsyncSaveScope.isAsync());
        assertEquals(List.of(true, false), observed);
    }

    @Test void stockStorageReadsNewExternalShip(@TempDir Path dir) throws Throwable {
        WovenClasses.run(getClass(), "saveExternal", dir);
        var pos = new ChunkPos(0, 0);
        try (var stock = new SubLevelStorage(dir)) {
            var local = stock.attemptLoadHoldingChunk(pos).getSubLevelPointers().getFirst();
            var data = stock.attemptLoadSubLevel(pos, local);
            assertArrayEquals(cargo(), data.fullTag().getByteArray("inventory"));
        }
    }

    private static byte[] cargo() {
        var bytes = new byte[1_100_000];
        new Random(145).nextBytes(bytes);
        return bytes;
    }

    static void saveExternal(Path dir) throws Exception {
        var pos = new ChunkPos(0, 0);
        var ship = HoldingFixture.data(UUID.randomUUID(), List.of());
        ship.fullTag().putByteArray("inventory", cargo());
        var other = new SectorFileStore.Key(pos, 1);
        Files.createDirectories(other.legacy(dir, 0).getParent());
        try (var file = new SubLevelStorageFile(other.path(dir), other.legacy(dir, 0).getParent())) {
            file.write(0, ship.fullTag());
        }
        try (var storage = new SubLevelStorage(dir)) {
            var pointer = storage.attemptSaveSubLevel(pos, ship);
            assertNotEquals(0, pointer.subLevelIndex());
            var chunk = new SubLevelHoldingChunk(pos);
            chunk.getSubLevelPointers().add(pointer.local());
            storage.attemptSaveHoldingChunk(pos, chunk);
            storage.flush();
            assertArrayEquals(cargo(), storage.attemptLoadSubLevel(pos, pointer.local()).fullTag().getByteArray("inventory"));
        }
    }

    @Test void reclaimHonorsPrivateSidecars(@TempDir Path dir) throws Exception {
        var large = new CompoundTag();
        large.putByteArray("payload", cargo());
        var a = new SectorFileStore.Key(0, 0, 0);
        var b = new SectorFileStore.Key(0, 0, 1);
        for (var key : List.of(a, b)) {
            var path = key == a ? key.legacy(dir, 0) : key.side(dir, 0);
            Files.createDirectories(path.getParent());
            try (var stock = new SubLevelStorageFile(key.path(dir), path.getParent())) { stock.write(0, large); }
        }
        var clear = Collections.<Integer, CompoundTag>singletonMap(0, null);
        var images = List.of(RollbackJournal.capture(dir, a, clear));
        RollbackJournal.begin(dir, images);
        RollbackJournal.reclaim(dir, RollbackJournal.commit(dir, images));
        assertFalse(Files.exists(a.legacy(dir, 0)));
        try (var file = new SectorFileStore(dir, b, false)) { assertEquals(large, file.read(0)); }
    }

    @org.junit.jupiter.params.ParameterizedTest
    @org.junit.jupiter.params.provider.ValueSource(strings = {"payload", "partial", "torn", "forced", "committed"})
    void recoversInterruptedMigration(String boundary, @TempDir Path dir) throws Exception {
        var old = new SectorFileStore.Key(-1, 0, 0);
        var source = new SectorFileStore.Key(-1, 0, -1);
        var next = new SectorFileStore.Key(1, 0, 0);
        var target = new SectorFileStore.Key(1, 0, -1);
        var ship = new CompoundTag();
        ship.putUUID("uuid", UUID.randomUUID());
        var direct = new CompoundTag();
        direct.putUUID("uuid", UUID.randomUUID());
        var pointers = new CompoundTag();
        pointers.putIntArray("pointers", new int[]{0});
        var remove = Collections.<Integer, CompoundTag>singletonMap(0, null);
        try (var file = new SectorFileStore(dir, old, true)) { file.write(Map.of(0, ship, 8, direct)); }
        try (var file = new SectorFileStore(dir, source, true)) { file.write(Map.of(0, pointers)); }
        try (var file = new SectorFileStore(dir, next, true)) { file.write(Map.of(17, direct)); }
        byte[] priorRegion = Files.readAllBytes(source.path(dir));
        var images = List.of(RollbackJournal.capture(dir, old, remove),
                RollbackJournal.capture(dir, next, Map.of(0, ship)),
                RollbackJournal.capture(dir, source, remove),
                RollbackJournal.capture(dir, target, Map.of(0, pointers)));
        RollbackJournal.begin(dir, images);
        try (var file = new SectorFileStore(dir, next, false)) { file.write(Map.of(0, ship)); }
        if (!boundary.equals("payload")) {
            try (var file = new SectorFileStore(dir, target, true)) { file.write(Map.of(0, pointers)); }
        }
        if (boundary.equals("torn")) {
            try (var file = FileChannel.open(source.path(dir), StandardOpenOption.WRITE)) {
                SectorFileStore.writeFully(file, ByteBuffer.wrap(new byte[]{-1, -1}), 1);
                SectorFileStore.writeFully(file, ByteBuffer.wrap(new byte[5]), 4096);
                file.force(true);
            }
        }
        boolean committed = boundary.equals("committed");
        if (boundary.equals("forced") || committed) {
            try (var file = new SectorFileStore(dir, source, false)) { file.write(remove); }
            if (committed) {
                RollbackJournal.commit(dir, images);
                try (var file = FileChannel.open(old.path(dir), StandardOpenOption.WRITE)) {
                    SectorFileStore.writeFully(file, ByteBuffer.wrap(new byte[SectorFileStore.HEADER]), 0);
                    file.force(true);
                }
            }
        }
        var engine = new SubLevelStorageEngine(dir);
        try {
            assertFalse(Files.exists(dir.resolve(".tx_journal")));
            assertEquals(committed, Files.exists(target.path(dir)));
            if (!committed) assertArrayEquals(priorRegion, Files.readAllBytes(source.path(dir)));
            try (var file = new SectorFileStore(dir, next, false)) {
                assertEquals(direct, file.read(17));
                assertEquals(committed ? ship : null, file.read(0));
            }
            try (var file = new SectorFileStore(dir, old, false)) {
                assertEquals(committed ? null : ship, file.read(0));
                assertEquals(direct, file.read(8));
            }
            assertEquals(committed ? 1 : 0, engine.allocate(new ChunkPos(32, 0), direct).subLevelIndex());
        } finally { engine.close(); }
    }

    @Test void quarantinesBadChecksumBeforeOpeningAnySectorFile(@TempDir Path dir) throws IOException {
        var key = new SectorFileStore.Key(0, 0, -1);
        RollbackJournal.begin(dir, List.of(RollbackJournal.capture(dir, key, Map.of(2, new CompoundTag()))));
        var path = dir.resolve(".tx_journal");
        byte[] data = Files.readAllBytes(path);
        data[20] ^= 1;
        Files.write(path, data);
        Files.write(key.path(dir), new byte[]{7});
        assertThrows(IOException.class, () -> new SubLevelStorageEngine(dir));
        assertArrayEquals(data, Files.readAllBytes(dir.resolve(".tx_corrupt")));
        assertThrows(IOException.class, () -> new SubLevelStorageEngine(dir));
        assertArrayEquals(new byte[]{7}, Files.readAllBytes(key.path(dir)));
    }

    @Test void readsSparsePayloadAboveTwoGiB(@TempDir Path dir) throws IOException {
        var key = new SectorFileStore.Key(0, 0, 0);
        var tag = new CompoundTag();
        tag.putString("name", "distant sector");
        byte[] record;
        try (var file = new SectorFileStore(dir, key, true)) {
            file.write(Map.of(0, tag));
            record = file.sectors(file.span(0));
        }
        int start = 524289;
        try (var channel = FileChannel.open(key.path(dir), StandardOpenOption.WRITE)) {
            SectorFileStore.writeFully(channel, ByteBuffer.allocate(4).putInt(0, start << 8 | 1), 0);
            SectorFileStore.writeFully(channel, ByteBuffer.wrap(record), (long) start * 4096);
        }
        try (var file = new SectorFileStore(dir, key, false)) { assertEquals(tag, file.read(0)); }
    }

    @Test void evictsReadChannelsAndPrunesClosedEmptyFiles(@TempDir Path dir) throws Throwable {
        WovenClasses.run(getClass(), "prune", dir);
    }

    static void prune(Path dir) throws Exception {
        var pruning = dev.ryanhcode.sable.SableServerConfig.SUB_LEVEL_STORAGE_PRUNING;
        HoldingFixture.set(net.neoforged.neoforge.common.ModConfigSpec.ConfigValue.class, pruning, "cachedValue", true);
        var tag = new CompoundTag();
        tag.putUUID("uuid", UUID.randomUUID());
        var pos = new ChunkPos(0, 0);
        var key = new SectorFileStore.Key(pos, 0);
        try (var engine = new SubLevelStorageEngine(dir)) {
            for (int i = 0; i <= 128; i++) {
                try (var file = new SectorFileStore(dir, new SectorFileStore.Key(i, 0, 0), true)) {
                    file.write(Map.of(0, tag));
                }
                assertEquals(StorageReadStatus.ABSENT, engine.read(new ChunkPos(i * 32, 0)).status());
            }
            var pointer = new GlobalSavedSubLevelPointer(pos, (short) 0, (short) 0);
            assertFalse(engine.stage(pointer, new CompoundTag()));
            assertTrue(engine.stage(pointer, null));
            SubLevelStorageEngine.await(engine.submit());
            assertFalse(Files.exists(key.path(dir)));
            assertTrue(Files.isRegularFile(new SectorFileStore.Key(1, 0, 0).path(dir)));
            assertEquals(0, engine.allocate(pos, tag).subLevelIndex());
        } finally { pruning.clearCache(); }
    }

    static void migration(Path dir) throws Exception {
        var oldPos = new ChunkPos(1, 0);
        var newPos = new ChunkPos(40, 0);
        var data = HoldingFixture.data(UUID.randomUUID(), List.of());
        try (var storage = new FaultStorage(dir)) {
            var f = new HoldingFixture(dir, storage);
            var old = storage.attemptSaveSubLevel(oldPos, data);
            var priorIndex = new SubLevelHoldingChunk(oldPos);
            priorIndex.getSubLevelPointers().add(old.local());
            assertTrue(((CheckedSubLevelStorage) storage).sablebettertps$stageHoldingChunk(oldPos, priorIndex));
            var chunk = f.chunk(newPos, true);
            chunk.markKeepLoaded();
            var held = new HoldingSubLevel(data, old);
            chunk.acceptHoldingSubLevel(held);
            f.chunk(oldPos, false).markKeepLoaded();
            storage.flush();
            var points = dev.ryanhcode.sable.sublevel.tracking_points.SubLevelTrackingPointSavedData.getOrLoad(f.level);
            var player = UUID.randomUUID();
            points.setTrackingPoint(player, new dev.ryanhcode.sable.sublevel.tracking_points.TrackingPoint(true,
                    data.uuid(), old, new org.joml.Vector3d(), null));
            storage.failData = true;
            f.map.saveAll();
            storage.failData = false;
            storage.failIndex = true;
            f.map.saveAll();
            assertEquals(old, held.pointer());
            assertEquals(old, points.getTrackingPoint(player).lastSavedSubLevelPointer());
            assertDurable(dir, old, true, true);
            assertFalse(Files.exists(new SectorFileStore.Key(newPos, 0).path(dir)));
            storage.failIndex = false;
            storage.failDetach = true;
            f.map.saveAll();
            assertEquals(old, held.pointer());
            storage.failDetach = false;
            storage.failFlush = true;
            f.map.saveAll();
            assertEquals(old, held.pointer());
            assertDurable(dir, old, true, true);
            storage.failFlush = false;
            f.map.saveAll();
            assertDurable(dir, old, false, false);
            assertDurable(dir, held.pointer(), true, true);
            assertEquals(held.pointer(), points.getTrackingPoint(player).lastSavedSubLevelPointer());
        }
    }

    @Test void recreatesAbsentIndexAndPreservesUnreadableIndex(@TempDir Path dir) throws Throwable {
        WovenClasses.run(getClass(), "sameChunk", dir);
    }

    static void sameChunk(Path dir) throws Exception {
        var pos = new ChunkPos(3, 4);
        var healthyPos = new ChunkPos(35, 4);
        var data = HoldingFixture.data(UUID.randomUUID(), List.of());
        var healthyData = HoldingFixture.data(UUID.randomUUID(), List.of());
        try (var storage = new FaultStorage(dir)) {
            var p = storage.attemptSaveSubLevel(pos, data);
            var f = new HoldingFixture(dir, storage);
            var chunk = f.chunk(pos, true);
            chunk.markKeepLoaded();
            var held = new HoldingSubLevel(data, p);
            chunk.acceptHoldingSubLevel(held);
            f.map.saveAll();
            f.map.saveAll();
            assertEquals(List.of(p.local()), chunk.getSubLevelPointers());
            assertDurable(dir, p, true, true);
        }
        var region = dir.resolve("r.0.0.slvlr");
        byte[] damage = {4, 3, 2, 1};
        Files.write(region, damage);
        try (var storage = new FaultStorage(dir)) {
            var f = new HoldingFixture(dir, storage);
            var chunk = f.chunk(pos, true);
            chunk.markKeepLoaded();
            var p = new GlobalSavedSubLevelPointer(pos, (short) 0, (short) 0);
            var held = new HoldingSubLevel(data, p);
            chunk.acceptHoldingSubLevel(held);
            var otherChunk = f.chunk(healthyPos, true);
            otherChunk.markKeepLoaded();
            var otherHeld = new HoldingSubLevel(healthyData, null);
            otherChunk.acceptHoldingSubLevel(otherHeld);
            f.map.saveAll();
            assertSame(chunk, f.chunk(pos, true));
            assertEquals(p, held.pointer());
            assertNotNull(otherHeld.pointer());
            assertDurable(dir, otherHeld.pointer(), true, true);
        }
        assertArrayEquals(damage, Files.readAllBytes(region));
    }

    static void assertDurable(Path dir, GlobalSavedSubLevelPointer pointer, boolean indexed, boolean present) throws Exception {
        var pos = pointer.chunkPos();
        var key = new SectorFileStore.Key(pos, -1);
        try (var index = Files.exists(key.path(dir)) ? new SectorFileStore(dir, key, false) : null) {
            var tag = index == null ? null : index.read(pos.getRegionLocalX() | pos.getRegionLocalZ() << 5);
            assertEquals(indexed, tag != null && Arrays.stream(tag.getIntArray("pointers")).anyMatch(p -> p == pointer.local().packed()));
        }
        key = new SectorFileStore.Key(pos, pointer.storageIndex());
        try (var file = Files.exists(key.path(dir)) ? new SectorFileStore(dir, key, false) : null) {
            assertEquals(present, file != null && file.read(pointer.subLevelIndex()) != null);
        }
    }

    static class FaultStorage extends SubLevelStorage {
        boolean failData, failIndex, failFlush, failDetach;

        FaultStorage(Path dir) { super(dir); }
        @Override public GlobalSavedSubLevelPointer attemptSaveSubLevel(ChunkPos pos, SubLevelData data) {
            return failData ? null : super.attemptSaveSubLevel(pos, data);
        }
        public boolean sablebettertps$stageHoldingChunk(ChunkPos pos, SubLevelHoldingChunk chunk) {
            if (chunk == null ? failDetach : failIndex) return false;
            super.attemptSaveHoldingChunk(pos, chunk);
            return true;
        }
        @Override public void flush() throws IOException {
            if (failFlush) throw new IOException("Simulated device flush failure");
            super.flush();
        }
    }
}
