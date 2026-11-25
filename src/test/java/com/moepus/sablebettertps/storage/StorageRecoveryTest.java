package com.moepus.sablebettertps.storage;

import dev.ryanhcode.sable.sublevel.ServerSubLevel;
import dev.ryanhcode.sable.sublevel.storage.HoldingSubLevel;
import dev.ryanhcode.sable.sublevel.storage.serialization.SubLevelStorage;
import dev.ryanhcode.sable.sublevel.storage.holding.*;
import dev.ryanhcode.sable.sublevel.tracking_points.*;
import java.nio.ByteBuffer;
import java.nio.channels.FileChannel;
import java.nio.file.*;
import java.util.*;
import net.minecraft.nbt.CompoundTag;
import net.minecraft.world.level.ChunkPos;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import static org.junit.jupiter.api.Assertions.*;

class StorageRecoveryTest {
    private static class Storage extends SubLevelStorage {
        boolean failReads;
        Storage(Path directory) { super(directory); }

        public StorageReadResult<SubLevelHoldingChunk> sablebettertps$loadHoldingChunkChecked(ChunkPos pos) {
            return failReads ? StorageReadResult.error() : ((CheckedSubLevelStorage) this).sablebettertps$coordinator().read(pos);
        }
    }

    private static GlobalSavedSubLevelPointer save(SubLevelStorage storage, ChunkPos pos, UUID id) throws Exception {
        var pointer = storage.attemptSaveSubLevel(pos, HoldingFixture.data(id, List.of()));
        var chunk = new SubLevelHoldingChunk(pos);
        chunk.getSubLevelPointers().add(pointer.local());
        storage.attemptSaveHoldingChunk(pos, chunk);
        storage.flush();
        return pointer;
    }

    @Test void deletionSurvivesUnreadableIndexAndRestart(@TempDir Path dir) throws Throwable {
        WovenClasses.run(getClass(), "delete", dir);
    }

    static void delete(Path dir) throws Exception {
        var pos = new ChunkPos(4, -3);
        var id = UUID.randomUUID();
        GlobalSavedSubLevelPointer pointer;
        var path = new SectorFileStore.Key(pos, -1).path(dir);
        byte[] intact;
        try (var storage = new Storage(dir)) {
            pointer = save(storage, pos, id);
            intact = Files.readAllBytes(path);
        }
        Files.write(path, new byte[]{5});
        try (var storage = new Storage(dir)) {
            var f = new HoldingFixture(dir, storage);
            var ship = HoldingFixture.bare(ServerSubLevel.class);
            ship.setUniqueId(id);
            ship.setLastSerializationPointer(pointer);
            ship.markRemoved();
            f.map.queueDeletion(ship);
            f.map.saveAll();
            f.map.close();
        }
        assertThrows(IllegalStateException.class, () -> StockStorageGuard.check(dir));
        try (var storage = new SubLevelStorage(dir)) {
            var io = (CheckedSubLevelStorage) storage;
            assertEquals(StorageReadStatus.IO_ERROR, io.sablebettertps$loadHoldingChunkChecked(pos).status());
            Files.write(path, intact);
            var recovered = storage.attemptLoadHoldingChunk(pos);
            assertTrue(recovered == null || recovered.getSubLevelPointers().isEmpty());
            assertNull(storage.attemptLoadSubLevel(pos, pointer.local()));
        }
        try (var storage = new SubLevelStorage(dir)) {
            assertNull(storage.attemptLoadHoldingChunk(pos));
            assertNull(storage.attemptLoadSubLevel(pos, pointer.local()));
        }
        StockStorageGuard.check(dir);
    }

    @Test void failedHydrationCannotPublishAnEmptyIndex(@TempDir Path dir) throws Throwable {
        WovenClasses.run(getClass(), "hydrate", dir);
    }

    static void hydrate(Path dir) throws Exception {
        var id = UUID.randomUUID();
        var pos = new ChunkPos(0, 0);
        try (var storage = new Storage(dir)) {
            var pointer = save(storage, pos, id);
            var f = new HoldingFixture(dir, storage);
            storage.failReads = true;
            f.map.updateChunkStatus(pos, true);
            ((HoldingGroupAccess) f.map).sablebettertps$engine().processUnloads();
            var shell = f.chunk(pos, true);
            assertTrue(shell.getSubLevelPointers().isEmpty());
            storage.failReads = false;
            storage.attemptSaveHoldingChunk(pos, shell);
            storage.flush();
            assertEquals(List.of(pointer.local()), storage.attemptLoadHoldingChunk(pos).getSubLevelPointers());
            ((HoldingGroupAccess) f.map).sablebettertps$engine().processUnloads();
            assertEquals(List.of(pointer.local()), shell.getSubLevelPointers());
            assertEquals(id, f.map.getHoldingSubLevel(id).data().uuid());
        }
    }

    @Test void secondWriterCannotRecoverTheLiveJournal(@TempDir Path dir) throws Throwable {
        WovenClasses.run(getClass(), "exclusive", dir);
    }

    static void exclusive(Path dir) throws Exception {
        try (var storage = new SubLevelStorage(dir)) {
            var journal = dir.resolve(".tx_journal");
            Files.write(journal, new byte[]{17});
            assertThrows(IllegalStateException.class, () -> new SubLevelStorage(dir.resolve(".")));
            assertArrayEquals(new byte[]{17}, Files.readAllBytes(journal));
            Files.delete(journal);
        }
        try (var lock = FileChannel.open(dir.resolve("storage.lock"), StandardOpenOption.WRITE);
             var held = lock.lock()) {
            assertThrows(IllegalStateException.class, () -> new SubLevelStorage(dir));
        }
        try (var reopened = new SubLevelStorage(dir)) { reopened.flush(); }

        var guardDir = dir.resolve("guard");
        Files.createDirectories(guardDir);
        RollbackJournal.begin(guardDir, List.of());
        assertThrows(IllegalStateException.class, () -> StockStorageGuard.check(guardDir));
        RollbackJournal.commit(guardDir, List.of());
        assertThrows(IllegalStateException.class, () -> StockStorageGuard.check(guardDir));
        try (var recovered = new SubLevelStorageEngine(guardDir)) { StockStorageGuard.check(guardDir); }
    }

    @Test void healsDanglingPointersAndDrainsAbsentDeletionsWithoutTickRetries(@TempDir Path dir) throws Throwable {
        WovenClasses.run(getClass(), "healDangling", dir);
    }

    static void healDangling(Path dir) throws Exception {
        var pos = new ChunkPos(2, 2);
        var remotePos = new ChunkPos(64, 0);
        var aliveId = UUID.randomUUID();
        GlobalSavedSubLevelPointer alive;
        try (var storage = new SubLevelStorage(dir)) {
            alive = save(storage, pos, aliveId);
            save(storage, remotePos, UUID.randomUUID());
        }
        var orphan = new SavedSubLevelPointer((short) 0, (short) 5);
        var retiredAbsent = new GlobalSavedSubLevelPointer(pos, (short) 7, (short) 6);
        try (var file = new SectorFileStore(dir, new SectorFileStore.Key(pos, -1), false)) {
            var index = new CompoundTag();
            index.putIntArray("pointers", new int[]{alive.local().packed(), orphan.packed(), retiredAbsent.local().packed()});
            file.write(Map.of(pos.getRegionLocalX() | pos.getRegionLocalZ() << 5, index));
        }
        var marker = dir.resolve(".tx_deleted." + UUID.randomUUID() + "." + pos.toLong() + "." + retiredAbsent.local().packed());
        Files.write(marker, new byte[0]);
        var direct = new CompoundTag();
        direct.putString("custom", "non-ship");
        try (var file = new SectorFileStore(dir, new SectorFileStore.Key(pos, 2), true)) {
            file.write(Map.of(0, direct));
        }

        var reads = new java.util.concurrent.atomic.AtomicInteger();
        class CountingStorage extends SubLevelStorage {
            CountingStorage(Path p) { super(p); }
            public StorageReadResult<dev.ryanhcode.sable.sublevel.storage.serialization.SubLevelData> sablebettertps$loadSubLevelChecked(
                    ChunkPos c, SavedSubLevelPointer p) {
                reads.incrementAndGet();
                return ((CheckedSubLevelStorage) this).sablebettertps$coordinator().load(c, p);
            }
        }
        UUID freshId = UUID.randomUUID();
        var freshHeld = new HoldingSubLevel(HoldingFixture.data(freshId, List.of()), null);
        try (var storage = new CountingStorage(dir)) {
            assertFalse(Files.exists(marker));
            storage.flush();
            var coordinator = ((CheckedSubLevelStorage) storage).sablebettertps$coordinator();
            assertTrue(coordinator.isKnownAbsent(UUID.randomUUID()));
            assertFalse(coordinator.isKnownAbsent(aliveId));
            var f = new HoldingFixture(dir, storage);
            f.map.updateChunkStatus(pos, true);
            var engine = ((HoldingGroupAccess) f.map).sablebettertps$engine();
            engine.processUnloads();
            int initialReads = reads.get();
            assertEquals(2, initialReads);
            for (int tick = 1; tick <= 5; tick++) {
                f.level.tick = tick;
                engine.processUnloads();
            }
            assertEquals(initialReads, reads.get());
            assertEquals(List.of(alive.local()), f.chunk(pos, false).getSubLevelPointers());
            assertEquals(1, engine.cleanStampCount());
            var replacement = new HoldingSubLevel(HoldingFixture.data(aliveId, List.of()), alive);
            f.chunk(pos, false).acceptHoldingSubLevel(replacement);
            ((HoldingChunkAccess) f.chunk(pos, false)).sablebettertps$entries().remove(aliveId);
            engine.processChanges();
            assertEquals(0, engine.cleanStampCount());
            f.chunk(pos, false).acceptHoldingSubLevel(new HoldingSubLevel(HoldingFixture.data(aliveId, List.of()), alive));
            f.chunk(pos, false).acceptHoldingSubLevel(freshHeld);
            var login = SubLevelTrackingPointSavedData.getOrLoad(f.level);
            var player = UUID.randomUUID();
            login.setTrackingPoint(player, new TrackingPoint(true, freshId, null, new org.joml.Vector3d(), null));
            f.map.saveAll();
            assertNotNull(freshHeld.pointer());
            assertEquals(freshHeld.pointer(), login.getTrackingPoint(player).lastSavedSubLevelPointer());
            ((HoldingChunkAccess) f.chunk(pos, false)).sablebettertps$entries().remove(freshId);
            f.map.saveAll();
            assertNull(f.map.getHoldingSubLevel(freshId));
        }
        try (var file = new SectorFileStore(dir, new SectorFileStore.Key(pos, 3), true)) {
            var bad = new CompoundTag();
            bad.putUUID("uuid", UUID.randomUUID());
            file.write(Map.of(0, bad));
            SectorFileStore.writeFully(file.channel, ByteBuffer.wrap(new byte[]{99}), file.offset(file.span(0)) + 4);
        }
        try (var storage = new SubLevelStorage(dir)) {
            var io = (CheckedSubLevelStorage) storage;
            assertEquals(StorageReadStatus.IO_ERROR,
                    io.sablebettertps$loadSubLevelChecked(pos, new SavedSubLevelPointer((short) 3, (short) 0)).status());
            assertFalse(io.sablebettertps$coordinator().isKnownAbsent(UUID.randomUUID()));
            assertEquals(List.of(alive.local(), freshHeld.pointer().local()),
                    storage.attemptLoadHoldingChunk(pos).getSubLevelPointers());
            var reused = storage.attemptSaveSubLevel(pos, HoldingFixture.data(UUID.randomUUID(), List.of()));
            assertEquals(2, reused.subLevelIndex());
        }
    }

    @Test void closeSubmitsStagedPayloadsWhenDeletionDrainFailsAndRetainsFailedReclaims(@TempDir Path dir) throws Throwable {
        WovenClasses.run(getClass(), "closeAndReclaimResilience", dir);
    }

    @Test void scrubsCrossRegionDuplicateUuidAfterAbruptExitAndSeparatesInspectionFromHydration(@TempDir Path dir)
            throws Throwable {
        WovenClasses.run(getClass(), "crossRegionRetireAndInvalidPayload", dir);
    }

    static void crossRegionRetireAndInvalidPayload(Path dir) throws Exception {
        // 1. Cross-region duplicate UUID alias at (0,0) and (32,0) scrubbed on reopen after abrupt exit post-retire
        var retireDir = dir.resolve("retire");
        Files.createDirectories(retireDir);
        var posA = new ChunkPos(0, 0);
        var posB = new ChunkPos(32, 0);
        var dupId = UUID.randomUUID();
        var bystanderId = UUID.randomUUID();
        GlobalSavedSubLevelPointer ptrA;
        GlobalSavedSubLevelPointer ptrB;
        GlobalSavedSubLevelPointer ptrBystander;
        try (var storage = new SubLevelStorage(retireDir)) {
            ptrA = save(storage, posA, dupId);
            ptrB = storage.attemptSaveSubLevel(posB, HoldingFixture.data(dupId, List.of()));
            ptrBystander = storage.attemptSaveSubLevel(posB, HoldingFixture.data(bystanderId, List.of()));
            var idxB = new SubLevelHoldingChunk(posB);
            idxB.getSubLevelPointers().add(ptrB.local());
            idxB.getSubLevelPointers().add(ptrBystander.local());
            storage.attemptSaveHoldingChunk(posB, idxB);
            storage.flush();
        }
        // Open engine, call retire(dupId, ptrA), and release OS file lock directly without calling drainDeletions/close
        var abortedEngine = new SubLevelStorageEngine(retireDir);
        abortedEngine.retire(dupId, ptrA);
        var markerPath = retireDir.resolve(".tx_deleted." + dupId + "." + posA.toLong() + "." + ptrA.local().packed());
        assertTrue(Files.exists(markerPath));
        releaseAbruptlyWithoutDrain(abortedEngine);

        try (var reopened = new SubLevelStorage(retireDir)) {
            assertFalse(Files.exists(markerPath), "Deletion marker must be removed once all regions are scrubbed");
            var io = (CheckedSubLevelStorage) reopened;
            assertEquals(StorageReadStatus.ABSENT, io.sablebettertps$loadHoldingChunkChecked(posA).status());
            assertEquals(StorageReadStatus.ABSENT, io.sablebettertps$loadSubLevelChecked(posA, ptrA.local()).status());
            var chunkB = io.sablebettertps$loadHoldingChunkChecked(posB);
            assertEquals(StorageReadStatus.PRESENT, chunkB.status());
            assertEquals(List.of(ptrBystander.local()), chunkB.value().getSubLevelPointers());
            assertEquals(StorageReadStatus.ABSENT, io.sablebettertps$loadSubLevelChecked(posB, ptrB.local()).status());
            assertEquals(bystanderId, reopened.attemptLoadSubLevel(posB, ptrBystander.local()).uuid());
            assertTrue(io.sablebettertps$coordinator().isKnownAbsent(dupId));
            assertFalse(io.sablebettertps$coordinator().isKnownAbsent(bystanderId));
        }

        // 2. Valid UUID owner Y with invalid world_bounds (minX=7 > maxX=3):
        //    inventory identifies owner Y and confirms unrelated X absent, while full load returns IO_ERROR and schedules retry
        var boundsDir = dir.resolve("bounds");
        Files.createDirectories(boundsDir);
        var idY = UUID.randomUUID();
        var idX = UUID.randomUUID();
        var badData = HoldingFixture.data(idY, List.of());
        var inverted = new CompoundTag();
        inverted.putDouble("minX", 7.0);
        inverted.putDouble("maxX", 3.0);
        inverted.putDouble("minY", 0.0);
        inverted.putDouble("maxY", 2.0);
        inverted.putDouble("minZ", 0.0);
        inverted.putDouble("maxZ", 2.0);
        badData.fullTag().put("world_bounds", inverted);
        GlobalSavedSubLevelPointer badPtr;
        try (var storage = new SubLevelStorage(boundsDir)) {
            badPtr = storage.attemptSaveSubLevel(posA, badData);
            HoldingFixture.stageIndex(storage, posA, badPtr);
            storage.flush();
        }
        try (var storage = new SubLevelStorage(boundsDir)) {
            var io = (CheckedSubLevelStorage) storage;
            var coordinator = io.sablebettertps$coordinator();
            assertFalse(coordinator.isKnownAbsent(idY), "Owner inspection must still detect UUID Y");
            assertTrue(coordinator.isKnownAbsent(idX), "Invalid bounds on Y must not block knownAbsent on unrelated X");
            assertEquals(StorageReadStatus.IO_ERROR, io.sablebettertps$loadSubLevelChecked(posA, badPtr.local()).status());
            var f = new HoldingFixture(boundsDir, storage);
            f.map.updateChunkStatus(posA, true);
            var engine = ((HoldingGroupAccess) f.map).sablebettertps$engine();
            engine.processUnloads();
            assertEquals(List.of(badPtr.local()), f.chunk(posA, false).getSubLevelPointers(),
                    "Failed full hydration must preserve the durable slot pointer in the holding index");
            var retriesObj = engineField(engine, "retries");
            var hasScheduled = retriesObj.getClass().getDeclaredMethod("hasScheduled");
            hasScheduled.setAccessible(true);
            assertTrue((Boolean) hasScheduled.invoke(retriesObj),
                    "Failed full hydration must schedule retry for incomplete payload");
        }

        // 3. Empty plot with stale cached selfMassTracker must return null from SubLevelCodec.snapshot (preserving prior slot)
        var emptySub = HoldingFixture.bare(ServerSubLevel.class);
        var emptyPlot = HoldingFixture.bare(dev.ryanhcode.sable.sublevel.plot.ServerLevelPlot.class);
        HoldingFixture.set(dev.ryanhcode.sable.sublevel.plot.LevelPlot.class, emptyPlot, "loadedChunks", List.of());
        HoldingFixture.set(dev.ryanhcode.sable.sublevel.plot.LevelPlot.class, emptyPlot, "plotPos", new ChunkPos(0, 0));
        HoldingFixture.set(dev.ryanhcode.sable.sublevel.plot.LevelPlot.class, emptyPlot, "logSize", 7);
        HoldingFixture.set(dev.ryanhcode.sable.sublevel.SubLevel.class, emptySub, "plot", emptyPlot);
        HoldingFixture.set(dev.ryanhcode.sable.sublevel.SubLevel.class, emptySub, "uniqueId", UUID.randomUUID());
        HoldingFixture.set(dev.ryanhcode.sable.sublevel.SubLevel.class, emptySub, "pose", new dev.ryanhcode.sable.companion.math.Pose3d());
        var staleSelf = new dev.ryanhcode.sable.api.physics.mass.MassTracker();
        HoldingFixture.set(dev.ryanhcode.sable.api.physics.mass.MassTracker.class, staleSelf,
                "centerOfMass", new org.joml.Vector3d(4.0, 5.0, 6.0));
        var merged = new dev.ryanhcode.sable.api.physics.mass.MergedMassTracker(emptySub, staleSelf);
        HoldingFixture.set(ServerSubLevel.class, emptySub, "massTracker", merged);
        assertNull(SubLevelCodec.snapshot(emptySub, List.of()),
                "Emptied plot with stale cached massCenter must not snapshot as a non-empty ship");

        // 4. HoldingPromoter cyclic dependency graph (A -> B -> C -> B) terminates and rolls back loaded prefix on C failure
        var cycleDir = dir.resolve("cycle");
        Files.createDirectories(cycleDir);
        try (var storage = new SubLevelStorage(cycleDir)) {
            var f = new HoldingFixture(cycleDir, storage);
            var stubContainer = new CycleStubContainer(f.level);
            var physics = HoldingFixture.bare(CycleStubPhysics.class);
            stubContainer.takePhysicsSystem(physics);
            f.level.container = stubContainer;
            HoldingFixture.set(SubLevelHoldingChunkMap.class, f.map, "container", stubContainer);
            HoldingFixture.set(dev.ryanhcode.sable.api.sublevel.ServerSubLevelContainer.class, stubContainer, "holdingChunkMap", f.map);

            UUID idA = UUID.randomUUID(), idB = UUID.randomUUID(), idC = UUID.randomUUID();
            var dataA = HoldingFixture.data(idA, List.of(idB));
            var dataB = HoldingFixture.data(idB, List.of(idC));
            var dataC = HoldingFixture.data(idC, List.of(idB));
            dataB.fullTag().getCompound("plot").putInt("plot_x", 1);
            // Make C fail decodeAndInstantiate cleanly (out-of-bounds plot_x = -1) while A and B are valid non-empty plots
            addStoneSection(dataA.fullTag());
            addStoneSection(dataB.fullTag());
            dataC.fullTag().getCompound("plot").putInt("plot_x", -1);
            var heldA = new HoldingSubLevel(dataA, new GlobalSavedSubLevelPointer(posA, (short) 0, (short) 0));
            var heldB = new HoldingSubLevel(dataB, new GlobalSavedSubLevelPointer(posA, (short) 0, (short) 1));
            var heldC = new HoldingSubLevel(dataC, new GlobalSavedSubLevelPointer(posA, (short) 0, (short) 2));
            var source = new it.unimi.dsi.fastutil.objects.Object2ObjectOpenHashMap<UUID, HoldingSubLevel>();
            source.put(idA, heldA);
            source.put(idB, heldB);
            source.put(idC, heldC);
            var engine = ((HoldingGroupAccess) f.map).sablebettertps$engine();
            var promoterField = HoldingMapEngine.class.getDeclaredField("promoter");
            promoterField.setAccessible(true);
            var promoter = (HoldingPromoter) promoterField.get(engine);
            var group = promoter.takeGroup(source, heldA, true, new HashSet<>());
            assertEquals(3, group.size(), "Cyclic dependency traversal must terminate and collect exact closure");
            promoter.promote(group);
            assertNull(stubContainer.getSubLevel(idA), "Failed group member C must roll back already-instantiated A");
            assertNull(stubContainer.getSubLevel(idB), "Failed group member C must roll back already-instantiated B");
            assertFalse(stubContainer.getOccupancy().get(stubContainer.getIndex(0, 0)));
            assertFalse(stubContainer.getOccupancy().get(stubContainer.getIndex(1, 0)));
            assertNotNull(f.map.getHoldingSubLevel(idA));
            assertNotNull(f.map.getHoldingSubLevel(idB));
            assertNotNull(f.map.getHoldingSubLevel(idC));
        }

        // 5. Same-tx and nested-tx allocate -> retire -> abort/commit immediately releases reserved slot 0
        var txSlotDir = dir.resolve("tx-slot");
        Files.createDirectories(txSlotDir);
        var txPos = new ChunkPos(0, 0);
        var initialTag = HoldingFixture.data(UUID.randomUUID(), List.of()).fullTag();
        var nextTag = HoldingFixture.data(UUID.randomUUID(), List.of()).fullTag();
        try (var engine = new SubLevelStorageEngine(txSlotDir)) {
            boolean aborted = engine.stageChanges(() -> {
                var p0 = engine.allocate(txPos, initialTag);
                assertEquals(0, p0.subLevelIndex());
                assertTrue(engine.stage(p0, null));
                return false;
            });
            assertFalse(aborted);
            engine.flush();
            assertFalse(Files.exists(new SectorFileStore.Key(txPos, 0).path(txSlotDir)));
            assertEquals(0, engine.allocate(txPos, nextTag).subLevelIndex(),
                    "Aborted allocate-then-retire transaction must release transient slot 0 immediately");
        }
        var txSlotCommitDir = dir.resolve("tx-slot-commit");
        Files.createDirectories(txSlotCommitDir);
        try (var engine = new SubLevelStorageEngine(txSlotCommitDir)) {
            boolean committed = engine.stageChanges(() -> {
                boolean childOk = engine.stageChanges(() -> {
                    var p0 = engine.allocate(txPos, initialTag);
                    assertEquals(0, p0.subLevelIndex());
                    return true;
                });
                assertTrue(childOk);
                assertTrue(engine.stage(new GlobalSavedSubLevelPointer(txPos, (short) 0, (short) 0), null));
                return true;
            });
            assertTrue(committed);
            assertEquals(0, engine.allocate(txPos, nextTag).subLevelIndex(),
                    "Committed transient allocate-then-retire transaction must release unowned slot 0 immediately");
        }

        // 6. Corrupt slot in Region B with unknown owner retains durable tombstone until repaired
        var corruptAliasDir = dir.resolve("corrupt-alias");
        Files.createDirectories(corruptAliasDir);
        var regAPos = new ChunkPos(0, 0);
        var regBPos = new ChunkPos(32, 0);
        var retiredUuid = UUID.randomUUID();
        GlobalSavedSubLevelPointer regAPtr;
        GlobalSavedSubLevelPointer regBPtr;
        byte[] intactShardB;
        var shardBKey = new SectorFileStore.Key(regBPos, 0);
        try (var storage = new SubLevelStorage(corruptAliasDir)) {
            regAPtr = save(storage, regAPos, retiredUuid);
            regBPtr = storage.attemptSaveSubLevel(regBPos, HoldingFixture.data(retiredUuid, List.of()));
            HoldingFixture.stageIndex(storage, regBPos, regBPtr);
            storage.flush();
            intactShardB = Files.readAllBytes(shardBKey.path(corruptAliasDir));
        }
        // Corrupt slot 0 header prefix in Region B so inspect() fails with unknown owner while Region B's .slvlr remains readable
        try (var shardB = new SectorFileStore(corruptAliasDir, shardBKey, false)) {
            SectorFileStore.writeFully(shardB.channel, ByteBuffer.wrap(new byte[]{99}), shardB.offset(shardB.span(0)) + 4);
        }
        var tombEngine = new SubLevelStorageEngine(corruptAliasDir);
        tombEngine.retire(retiredUuid, regAPtr);
        var tombMarker = corruptAliasDir.resolve(".tx_deleted." + retiredUuid + "." + regAPos.toLong() + "." + regAPtr.local().packed());
        assertTrue(Files.exists(tombMarker));
        releaseAbruptlyWithoutDrain(tombEngine);

        try (var reopenedDamaged = new SubLevelStorage(corruptAliasDir)) {
            assertDoesNotThrow(reopenedDamaged::flush);
            assertTrue(Files.exists(tombMarker),
                    "Tombstone must be retained while another region has a corrupt slot with unknown owner");
            var io = (CheckedSubLevelStorage) reopenedDamaged;
            assertEquals(StorageReadStatus.ABSENT, io.sablebettertps$loadSubLevelChecked(regAPos, regAPtr.local()).status());
        }
        // Restore intact shard B: reopening must now scrub Region B's duplicate UUID alias and clear the tombstone
        Files.write(shardBKey.path(corruptAliasDir), intactShardB);
        try (var reopenedRepaired = new SubLevelStorage(corruptAliasDir)) {
            assertFalse(Files.exists(tombMarker),
                    "Tombstone must drain once unknown-owner slot becomes readable and is scrubbed");
            var io = (CheckedSubLevelStorage) reopenedRepaired;
            assertEquals(StorageReadStatus.ABSENT, io.sablebettertps$loadHoldingChunkChecked(regBPos).status());
            assertEquals(StorageReadStatus.ABSENT, io.sablebettertps$loadSubLevelChecked(regBPos, regBPtr.local()).status());
            assertTrue(io.sablebettertps$coordinator().isKnownAbsent(retiredUuid));
        }
        StockStorageGuard.check(corruptAliasDir);
    }

    private static final class CycleStubPlot extends dev.ryanhcode.sable.sublevel.plot.ServerLevelPlot {
        private CycleStubPlot() { super(null, 0, 0, 0, null); }
        @Override public void load(CompoundTag tag) {}
    }

    private static final class CycleStubShip extends ServerSubLevel {
        CycleStubPlot plot;
        net.minecraft.server.level.ServerLevel world;
        private CycleStubShip() { super(null, 0, 0, null); }
        @Override public dev.ryanhcode.sable.sublevel.plot.ServerLevelPlot getPlot() { return plot; }
        @Override public net.minecraft.server.level.ServerLevel getLevel() { return world; }
        @Override public void updateLastPose() {}
        @Override public void updateBoundingBox() {}
        @Override public void forceUpdateGlobalBounds() {}
        @Override public void deleteAllEntities() {}
        @Override public void onRemove() {}
    }

    private static final class CycleStubPhysics extends dev.ryanhcode.sable.sublevel.system.SubLevelPhysicsSystem {
        private CycleStubPhysics() { super(null); }
        @Override public dev.ryanhcode.sable.api.physics.PhysicsPipeline getPipeline() {
            return (dev.ryanhcode.sable.api.physics.PhysicsPipeline) java.lang.reflect.Proxy.newProxyInstance(
                    getClass().getClassLoader(),
                    new Class<?>[]{dev.ryanhcode.sable.api.physics.PhysicsPipeline.class},
                    (p, m, a) -> null);
        }
    }

    private static final class CycleStubContainer extends dev.ryanhcode.sable.api.sublevel.ServerSubLevelContainer {
        CycleStubContainer(net.minecraft.server.level.ServerLevel level) { super(level, 2, 7, 0, 0); }
        @Override protected dev.ryanhcode.sable.sublevel.SubLevel createSubLevel(
                int x, int z, dev.ryanhcode.sable.companion.math.Pose3d pose, UUID id) {
            var ship = HoldingFixture.bare(CycleStubShip.class);
            ship.world = getLevel();
            ship.plot = HoldingFixture.bare(CycleStubPlot.class);
            ship.setUniqueId(id);
            try {
                HoldingFixture.set(dev.ryanhcode.sable.sublevel.plot.LevelPlot.class, ship.plot, "plotPos", new ChunkPos(x, z));
                var holder = HoldingFixture.bare(dev.ryanhcode.sable.sublevel.plot.PlotChunkHolder.class);
                var chunk = HoldingFixture.bare(net.minecraft.world.level.chunk.LevelChunk.class);
                var section = HoldingFixture.bare(net.minecraft.world.level.chunk.LevelChunkSection.class);
                HoldingFixture.set(net.minecraft.world.level.chunk.LevelChunkSection.class, section, "nonEmptyBlockCount", (short) 1);
                HoldingFixture.set(net.minecraft.world.level.chunk.ChunkAccess.class, chunk, "sections",
                        new net.minecraft.world.level.chunk.LevelChunkSection[]{section});
                HoldingFixture.set(dev.ryanhcode.sable.sublevel.plot.PlotChunkHolder.class, holder, "chunk", chunk);
                HoldingFixture.set(dev.ryanhcode.sable.sublevel.plot.LevelPlot.class, ship.plot, "loadedChunks", List.of(holder));
                HoldingFixture.set(dev.ryanhcode.sable.sublevel.SubLevel.class, ship, "pose",
                        new dev.ryanhcode.sable.companion.math.Pose3d(pose));
                HoldingFixture.set(dev.ryanhcode.sable.sublevel.SubLevel.class, ship, "lastPose",
                        new dev.ryanhcode.sable.companion.math.Pose3d(pose));
            } catch (Exception ex) { throw new AssertionError(ex); }
            return ship;
        }
    }

    private static void addStoneSection(CompoundTag fullTag) {
        var entry = new CompoundTag();
        entry.putString("Name", "minecraft:stone");
        var palette = new net.minecraft.nbt.ListTag();
        palette.add(entry);
        var blockStates = new CompoundTag();
        blockStates.put("palette", palette);
        var sec = new CompoundTag();
        sec.put("block_states", blockStates);
        var sections = new CompoundTag();
        sections.put("0", sec);
        var chunk = new CompoundTag();
        chunk.put("sections", sections);
        fullTag.getCompound("plot").getCompound("chunks").put(Long.toString(new ChunkPos(0, 0).toLong()), chunk);
    }

    @SuppressWarnings("unchecked")
    private static void releaseAbruptlyWithoutDrain(SubLevelStorageEngine engine) throws Exception {
        var lockField = SubLevelStorageEngine.class.getDeclaredField("lock");
        lockField.setAccessible(true);
        ((FileChannel) lockField.get(engine)).close();
        var closeCache = SubLevelStorageEngine.class.getDeclaredMethod("closeCache");
        closeCache.setAccessible(true);
        closeCache.invoke(engine);
        var folderField = SubLevelStorageEngine.class.getDeclaredField("folder");
        folderField.setAccessible(true);
        Path realFolder = (Path) folderField.get(engine);
        var openField = SubLevelStorageEngine.class.getDeclaredField("OPEN");
        openField.setAccessible(true);
        ((Set<Path>) openField.get(null)).remove(realFolder);
    }

    static void closeAndReclaimResilience(Path dir) throws Exception {
        var healthyPos = new ChunkPos(0, 0);
        var damagedPos = new ChunkPos(32, 0);
        var healthy = HoldingFixture.data(UUID.randomUUID(), List.of());
        Files.write(dir.resolve("r.1.0.slvlr"), new byte[]{9, 9});
        var badMarker = dir.resolve(".tx_deleted." + UUID.randomUUID() + "." + damagedPos.toLong() + ".0");
        Files.write(badMarker, new byte[0]);
        GlobalSavedSubLevelPointer staged;
        try (var engine = new SubLevelStorageEngine(dir)) {
            assertFalse(engine.isKnownAbsent(UUID.randomUUID()));
            assertFalse(engine.isKnownAbsent(UUID.randomUUID()));
            staged = engine.allocate(healthyPos, healthy.fullTag());
            var index = new SubLevelHoldingChunk(healthyPos);
            index.getSubLevelPointers().add(staged.local());
            assertTrue(engine.stage(healthyPos, index));
            assertThrows(java.io.IOException.class, engine::close);
        }
        assertTrue(Files.exists(badMarker));
        Files.delete(badMarker);
        Files.delete(dir.resolve("r.1.0.slvlr"));

        class RejectRetireStorage extends SubLevelStorage {
            boolean rejectRetire = true;
            boolean throwOnWrite;
            RejectRetireStorage(Path p) { super(p); }
            @Override public GlobalSavedSubLevelPointer attemptSaveSubLevel(ChunkPos pos,
                    dev.ryanhcode.sable.sublevel.storage.serialization.SubLevelData data) {
                if (throwOnWrite) throw new java.io.UncheckedIOException(new java.io.IOException("Disk full"));
                return super.attemptSaveSubLevel(pos, data);
            }
            public boolean sablebettertps$saveSubLevelAtPointerChecked(GlobalSavedSubLevelPointer p,
                    dev.ryanhcode.sable.sublevel.storage.serialization.SubLevelData d) {
                if (d == null && rejectRetire) return false;
                return ((CheckedSubLevelStorage) this).sablebettertps$coordinator().stage(p, d == null ? null : d.fullTag());
            }
        }
        try (var storage = new RejectRetireStorage(dir)) {
            assertEquals(healthy.uuid(), storage.attemptLoadSubLevel(healthyPos, staged.local()).uuid());
            var f = new HoldingFixture(dir, storage);
            f.chunk(healthyPos, false).markKeepLoaded();
            ((HoldingChunkAccess) f.chunk(healthyPos, false)).sablebettertps$entries().remove(healthy.uuid());
            @SuppressWarnings("unchecked")
            Set<GlobalSavedSubLevelPointer> deletions = (Set<GlobalSavedSubLevelPointer>) mapField(f.map, "queuedDeletion");
            deletions.add(staged);
            f.map.saveAll();
            @SuppressWarnings("unchecked")
            Set<GlobalSavedSubLevelPointer> pending = (Set<GlobalSavedSubLevelPointer>) engineField(
                    ((HoldingGroupAccess) f.map).sablebettertps$engine(), "pendingSlotReclaims");
            assertTrue(pending.contains(staged));
            storage.throwOnWrite = true;
            var unsaved = new HoldingSubLevel(HoldingFixture.data(UUID.randomUUID(), List.of()), null);
            f.chunk(healthyPos, false).acceptHoldingSubLevel(unsaved);
            assertDoesNotThrow(f.map::saveAll);
            storage.throwOnWrite = false;
            ((HoldingChunkAccess) f.chunk(healthyPos, false)).sablebettertps$entries().remove(unsaved.data().uuid());
            storage.rejectRetire = false;
            f.map.saveAll();
            assertTrue(pending.isEmpty());
            assertNull(storage.attemptLoadSubLevel(healthyPos, staged.local()));
        }
    }

    private static Object mapField(SubLevelHoldingChunkMap map, String name) throws Exception {
        var f = SubLevelHoldingChunkMap.class.getDeclaredField(name);
        f.setAccessible(true);
        return f.get(map);
    }

    private static Object engineField(HoldingMapEngine engine, String name) throws Exception {
        var f = HoldingMapEngine.class.getDeclaredField(name);
        f.setAccessible(true);
        return f.get(engine);
    }
}
