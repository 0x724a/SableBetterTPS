package com.moepus.sablebettertps.lifecycle;

import com.moepus.sablebettertps.assembly.SubLevelAllocationTracker;
import com.moepus.sablebettertps.rapier.SafeMotionReader;
import com.moepus.sablebettertps.storage.*;
import dev.ryanhcode.sable.api.block.BlockEntitySubLevelActor;
import dev.ryanhcode.sable.api.physics.PhysicsPipeline;
import dev.ryanhcode.sable.api.sublevel.*;
import dev.ryanhcode.sable.companion.math.*;
import dev.ryanhcode.sable.sublevel.*;
import dev.ryanhcode.sable.sublevel.plot.*;
import dev.ryanhcode.sable.sublevel.storage.*;
import dev.ryanhcode.sable.sublevel.storage.holding.*;
import dev.ryanhcode.sable.sublevel.storage.serialization.*;
import java.lang.reflect.Proxy;
import java.nio.file.Path;
import java.util.*;
import net.minecraft.core.BlockPos;
import net.minecraft.nbt.CompoundTag;
import net.minecraft.server.level.ServerLevel;
import net.minecraft.world.level.ChunkPos;
import net.minecraft.world.level.chunk.*;
import org.joml.Vector3d;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import static org.junit.jupiter.api.Assertions.*;

class LifecycleRollbackAndAntiDupeTest {
    @Test void keepsDecodeFailuresAndRetiresOnlyConfirmedEmptyPlots(@TempDir Path dir) throws Throwable {
        WovenClasses.run(getClass(), "decode", dir);
    }

    static void decode(Path dir) throws Exception {
        try (var storage = new SubLevelStorage(dir)) {
            var f = new HoldingFixture(dir, storage);
            var container = install(f);
            var data = HoldingFixture.data(UUID.randomUUID(), List.of());
            var pos = new ChunkPos(0, 0);
            var pointer = storage.attemptSaveSubLevel(pos, data);
            var io = (CheckedSubLevelStorage) storage;
            HoldingFixture.stageIndex(storage, pos, pointer);
            f.chunk(pos, false).markKeepLoaded();
            var held = f.map.getHoldingSubLevel(data.uuid());
            // loadHoldingSubLevel receives an entry withdrawn from its holding chunk.
            ((HoldingChunkAccess) f.chunk(pos, false)).sablebettertps$entries().remove(data.uuid());
            container.failDecode = true;
            f.map.loadHoldingSubLevel(held);
            assertTrue(container.getOccupancy().isEmpty());
            assertNull(container.getSubLevel(data.uuid()));
            assertTrue(container.getAllSubLevels().isEmpty());
            assertSame(held, f.map.getHoldingSubLevel(data.uuid()));
            f.map.saveAll();
            assertEquals(List.of(pointer.local()), io.sablebettertps$loadHoldingChunkChecked(pos).value().getSubLevelPointers());
            assertEquals(data.uuid(), io.sablebettertps$loadSubLevelChecked(pos, pointer.local()).value().uuid());

            container.failDecode = false;
            f.tickHoldingChunks();
            assertTrue(container.getOccupancy().isEmpty());
            f.map.saveAll();
            assertEquals(StorageReadStatus.ABSENT, io.sablebettertps$loadHoldingChunkChecked(pos).status());
            assertEquals(StorageReadStatus.ABSENT, io.sablebettertps$loadSubLevelChecked(pos, pointer.local()).status());
        }
    }

    @Test void restoresReservedPlotWhenAllocationObserverFails(@TempDir Path dir) throws Throwable {
        WovenClasses.run(getClass(), "failedAllocation", dir);
    }

    static void failedAllocation(Path dir) throws Exception {
        try (var storage = new SubLevelStorage(dir)) {
            var f = new HoldingFixture(dir, storage);
            var container = install(f);
            var data = HoldingFixture.data(UUID.randomUUID(), List.of());
            var pos = new ChunkPos(0, 0);
            var pointer = storage.attemptSaveSubLevel(pos, data);
            var held = new HoldingSubLevel(data, pointer);
            var chunk = f.chunk(pos, true);
            chunk.acceptHoldingSubLevel(held);
            container.getOccupancy().set(container.getIndex(0, 0));
            container.addObserver(new SubLevelObserver() {
                @Override public void onSubLevelAdded(SubLevel ship) {
                    ((ServerSubLevel) ship).setLastSerializationPointer(pointer);
                    throw new IllegalArgumentException("Registration failed");
                }
            });
            assertSame(SubLevelCodec.Rejected.FAILED, SubLevelCodec.decodeAndInstantiate(f.level, data));
            assertTrue(container.getOccupancy().get(container.getIndex(0, 0)));
            assertTrue(container.getAllSubLevels().isEmpty());
            assertSame(held, f.map.getHoldingSubLevel(data.uuid()));
            assertEquals(List.of(held), List.copyOf(((HoldingChunkAccess) chunk).sablebettertps$entries().values()));
            assertNotNull(storage.attemptLoadSubLevel(pos, pointer.local()));
        }
    }

    @Test void preservesUnsavedAndModifiedHoldingInventories(@TempDir Path dir) throws Throwable {
        WovenClasses.run(getClass(), "heldInventories", dir);
    }

    static void heldInventories(Path dir) throws Exception {
        for (boolean saved : List.of(false, true)) {
            try (var storage = new SubLevelStorage(dir.resolve(Boolean.toString(saved)))) {
                var f = new HoldingFixture(dir, storage);
                var container = install(f);
                var pos = new ChunkPos(6, -4);
                var chunk = f.chunk(pos, true);
                chunk.markKeepLoaded();
                var data = HoldingFixture.data(UUID.randomUUID(), List.of());
                var pointer = saved ? storage.attemptSaveSubLevel(pos, data) : null;
                if (pointer != null) chunk.getSubLevelPointers().add(pointer.local());
                data.fullTag().putInt("inventory", 37);
                var held = new HoldingSubLevel(data, pointer);
                chunk.acceptHoldingSubLevel(held);
                ((HoldingChunkAccess) chunk).sablebettertps$entries().remove(data.uuid());
                container.failDecode = true;
                f.map.loadHoldingSubLevel(held);
                assertSame(held, f.map.getHoldingSubLevel(data.uuid()));
                assertSame(held, ((HoldingChunkAccess) chunk).sablebettertps$entries().get(data.uuid()));
                int attempts = container.allocations;
                f.tickHoldingChunks();
                assertEquals(attempts, container.allocations);
                assertSame(held, ((HoldingChunkAccess) chunk).sablebettertps$entries().get(data.uuid()));
                f.map.saveAll();
                assertNotNull(held.pointer());
                assertEquals(37, storage.attemptLoadSubLevel(pos, held.pointer().local()).fullTag().getInt("inventory"));
            }
        }
    }

    @Test void placementRollsBackRegistrationWhenAnAdditionObserverThrows(@TempDir Path dir) throws Throwable {
        WovenClasses.run(getClass(), "placementObserver", dir);
    }

    static void placementObserver(Path dir) throws Exception {
        try (var storage = new SubLevelStorage(dir)) {
            var f = new HoldingFixture(dir, storage);
            var container = install(f);
            var bodies = new HashSet<UUID>();
            container.addObserver(new SubLevelObserver() {
                @Override public void onSubLevelAdded(SubLevel sub) {
                    bodies.add(sub.getUniqueId());
                    throw new IllegalStateException("Observer failed");
                }
                @Override public void onSubLevelRemoved(SubLevel sub, SubLevelRemovalReason reason) {
                    bodies.remove(sub.getUniqueId());
                }
            });
            SubLevelAllocationTracker.runSchematicPlacement(() -> container.allocateNewSubLevel(new Pose3d()));
            assertTrue(bodies.isEmpty());
            assertTrue(container.getOccupancy().isEmpty());
            assertNull(container.getSubLevel(0, 0));
            assertTrue(container.getAllSubLevels().isEmpty());
        }
    }

    @Test void rejectsInvalidBoundsAndPartialPopulatedPlots(@TempDir Path dir) throws Throwable {
        WovenClasses.run(getClass(), "partial", dir);
    }

    static void partial(Path dir) throws Exception {
        try (var storage = new SubLevelStorage(dir)) {
            var f = new HoldingFixture(dir, storage);
            var container = install(f);
            var data = HoldingFixture.data(UUID.randomUUID(), List.of());
            var raw = data.fullTag().copy();
            for (double x : new double[]{Double.NaN, Double.POSITIVE_INFINITY, -2, 29_000_000}) {
                raw.getCompound("world_bounds").putDouble("maxX", x);
                assertThrows(IllegalArgumentException.class, () -> SubLevelSerializer.fromData(raw));
            }
            container.blocks = 1;
            var chunk = new CompoundTag();
            var sections = new CompoundTag();
            sections.put("0", new CompoundTag());
            chunk.put("sections", sections);
            data.fullTag().getCompound("plot").getCompound("chunks").put("0", chunk);
            var pos = new ChunkPos(0, 0);
            var pointer = storage.attemptSaveSubLevel(pos, data);
            var index = new SubLevelHoldingChunk(pos);
            index.getSubLevelPointers().add(pointer.local());
            storage.attemptSaveHoldingChunk(pos, index);
            storage.flush();
            var saved = storage.attemptLoadSubLevel(pos, pointer.local()).fullTag();
            f.chunk(pos, false).markKeepLoaded();
            f.map.loadHoldingSubLevel(f.map.getHoldingSubLevel(data.uuid()));
            assertEquals(0, container.allocations);
            assertNull(container.getSubLevel(data.uuid()));
            f.map.saveAll();
            assertEquals(saved, storage.attemptLoadSubLevel(pos, pointer.local()).fullTag());
        }
    }

    @Test void failedDependencyRestoresPreviouslyPromotedMembers(@TempDir Path dir) throws Throwable {
        WovenClasses.run(getClass(), "dependencyRollback", dir);
    }

    static void dependencyRollback(Path dir) throws Exception {
        try (var storage = new SubLevelStorage(dir)) {
            var f = new HoldingFixture(dir, storage);
            var container = install(f);
            container.blocks = 1;
            var pos = new ChunkPos(0, 0);
            var chunk = f.chunk(pos, true);
            chunk.markKeepLoaded();
            var id = UUID.randomUUID();
            var dependency = new HoldingSubLevel(HoldingFixture.data(UUID.randomUUID(), List.of(id)), null);
            dependency.data().fullTag().getCompound("plot").putInt("plot_x", 1);
            var root = new HoldingSubLevel(HoldingFixture.data(id, List.of(dependency.data().uuid())), null);
            chunk.acceptHoldingSubLevel(root);
            chunk.acceptHoldingSubLevel(dependency);
            f.map.saveAll();
            container.addObserver(new SubLevelObserver() {
                @Override public void onSubLevelAdded(SubLevel sub) {
                    if (sub.getUniqueId().equals(dependency.data().uuid())) throw new IllegalStateException("Cannot register body");
                }
            });
            f.map.snatchAndLoad(root.pointer(), id);
            assertEquals(2, container.allocations);
            assertTrue(container.getAllSubLevels().isEmpty());
            assertTrue(container.getOccupancy().isEmpty());
            assertSame(root, f.map.getHoldingSubLevel(id));
            assertSame(dependency, f.map.getHoldingSubLevel(dependency.data().uuid()));
            assertEquals(id, storage.attemptLoadSubLevel(pos, root.pointer().local()).uuid());
        }
    }

    @Test void unloadingUninitializedShellRehydratesItsOldSlot(@TempDir Path dir) throws Throwable {
        WovenClasses.run(getClass(), "shellUnload", dir);
    }

    static void shellUnload(Path dir) throws Exception {
        var flag = dev.ryanhcode.sable.SableConfig.SUB_LEVELS_WITH_PLAYERS_CANNOT_UNLOAD;
        HoldingFixture.set(net.neoforged.neoforge.common.ModConfigSpec.ConfigValue.class, flag, "cachedValue", false);
        try (var storage = new SubLevelStorage(dir)) {
            var f = new HoldingFixture(dir, storage);
            var container = install(f);
            var pos = new ChunkPos(0, 0);
            var id = UUID.randomUUID();
            var pointer = storage.attemptSaveSubLevel(pos, HoldingFixture.data(id, List.of()));
            var index = new SubLevelHoldingChunk(pos);
            index.getSubLevelPointers().add(pointer.local());
            storage.attemptSaveHoldingChunk(pos, index);
            var live = (ServerSubLevel) container.allocateSubLevel(id, 0, 0, new Pose3d());
            live.setLastSerializationPointer(pointer);
            f.chunk(pos, false).markKeepLoaded();
            f.map.moveToUnloaded(live, pos);
            assertNull(container.getSubLevel(id));
            ((HoldingGroupAccess) f.map).sablebettertps$engine().processUnloads();
            assertEquals(pointer, f.map.getHoldingSubLevel(id).pointer());
        } finally { flag.clearCache(); }
    }

    @Test void chunkUnloadHonorsForcedDependencyAndPlayer(@TempDir Path dir) throws Throwable {
        WovenClasses.run(getClass(), "protectedUnload", dir);
    }

    static void protectedUnload(Path dir) throws Exception {
        var flag = dev.ryanhcode.sable.SableConfig.SUB_LEVELS_WITH_PLAYERS_CANNOT_UNLOAD;
        try (var storage = new SubLevelStorage(dir)) {
            var f = new HoldingFixture(dir, storage);
            var container = install(f);
            var pos = new ChunkPos(0, 0);
            f.chunk(pos, true);
            var root = (Ship) container.allocateSubLevel(UUID.randomUUID(), 0, 0, new Pose3d());
            var dependency = (Ship) container.allocateSubLevel(UUID.randomUUID(), 1, 0, new Pose3d());
            ((Physics) container.physicsSystem()).intersections = List.of(root, dependency);
            var engine = ((HoldingGroupAccess) f.map).sablebettertps$engine();
            HoldingFixture.set(net.neoforged.neoforge.common.ModConfigSpec.ConfigValue.class, flag, "cachedValue", false);
            engine.processUnload(pos, List.of(dependency));
            assertEquals(2, container.getAllSubLevels().size());
            var player = HoldingFixture.bare(net.minecraft.server.level.ServerPlayer.class);
            player.setBoundingBox(new net.minecraft.world.phys.AABB(1, 1, 1, 2, 2, 2));
            f.level.setPlayers(List.of(player));
            HoldingFixture.set(net.neoforged.neoforge.common.ModConfigSpec.ConfigValue.class, flag, "cachedValue", true);
            engine.processUnload(pos, List.of());
            assertEquals(2, container.getAllSubLevels().size());
        } finally { flag.clearCache(); }
    }

    @Test void nestedPlacementReclaimsOnlyItsOwnRegistrations(@TempDir Path dir) throws Throwable {
        WovenClasses.run(getClass(), "allocationScopes", dir);
    }

    static void allocationScopes(Path dir) throws Exception {
        try (var storage = new SubLevelStorage(dir)) {
            var container = install(new HoldingFixture(dir, storage));
            var parent = UUID.randomUUID();
            var child = UUID.randomUUID();
            var merged = UUID.randomUUID();
            assertThrows(IllegalArgumentException.class, () -> SubLevelAllocationTracker.duringPlacement(() -> {
                SubLevelAllocationTracker.recordAllocation(container.allocateSubLevel(parent, 0, 0, new Pose3d()));
                assertThrows(IllegalStateException.class, () -> SubLevelAllocationTracker.duringPlacement(() -> {
                    SubLevelAllocationTracker.recordAllocation(container.allocateSubLevel(child, 1, 0, new Pose3d()));
                    throw new IllegalStateException();
                }));
                assertNull(container.getSubLevel(child));
                assertNotNull(container.getSubLevel(parent));
                SubLevelAllocationTracker.duringPlacement(() -> {
                    SubLevelAllocationTracker.recordAllocation(container.allocateSubLevel(merged, 1, 0, new Pose3d()));
                    return null;
                });
                assertNotNull(container.getSubLevel(merged));
                throw new IllegalArgumentException();
            }));
            assertTrue(container.getAllSubLevels().isEmpty());
            assertTrue(container.getOccupancy().isEmpty());
        }
    }

    @Test void isolatesCallbacksAndDeletesMinedShips(@TempDir Path dir) throws Throwable {
        WovenClasses.run(getClass(), "removal", dir);
    }

    static void removal(Path dir) throws Exception {
        try (var storage = new SubLevelStorage(dir)) {
            var f = new HoldingFixture(dir, storage);
            var container = install(f);
            var data = HoldingFixture.data(UUID.randomUUID(), List.of());
            var pos = new ChunkPos(0, 0);
            var pointer = storage.attemptSaveSubLevel(pos, data);
            var io = (CheckedSubLevelStorage) storage;
            HoldingFixture.stageIndex(storage, pos, pointer);
            var sub = (Ship) container.allocateSubLevel(data.uuid(), 0, 0, data.pose());
            sub.setLastSerializationPointer(pointer);
            f.chunk(pos, false).markKeepLoaded();
            f.map.saveAll();
            assertSame(sub, container.getSubLevel(data.uuid()));
            assertEquals(data.uuid(), io.sablebettertps$loadSubLevelChecked(pos, pointer.local()).value().uuid());
            var calls = new ArrayList<String>();
            container.addObserver(new SubLevelObserver() {
                @Override public void onSubLevelRemoved(SubLevel ship, SubLevelRemovalReason reason) {
                    calls.add("physics");
                    throw new IllegalStateException("Observer unavailable");
                }
            });
            container.addObserver(new SubLevelObserver() {
                @Override public void onSubLevelRemoved(SubLevel ship, SubLevelRemovalReason reason) {
                    calls.add("tracking");
                }
            });
            sub.failCleanup = true;
            sub.markRemoved();
            f.map.saveAll();
            assertEquals(List.of("physics", "tracking"), calls);
            assertTrue(sub.entitiesCalled && sub.removeCalled);
            assertNull(container.getSubLevel(0, 0));
            assertNull(container.getSubLevel(data.uuid()));
            assertTrue(container.getAllSubLevels().isEmpty());
            assertTrue(container.getOccupancy().get(container.getIndex(0, 0)));
            assertTrue(SubLevelOccupancySavedData.getOrLoad(f.level).isDirty());
            assertEquals(StorageReadStatus.ABSENT, io.sablebettertps$loadHoldingChunkChecked(pos).status());
            assertEquals(StorageReadStatus.ABSENT, io.sablebettertps$loadSubLevelChecked(pos, pointer.local()).status());
        }
    }

    @Test void rollbackDrainsObserverAllocationsAndGuardsReentrantSameSlotReplacement(@TempDir Path dir) throws Throwable {
        WovenClasses.run(getClass(), "reentrantLifecycle", dir);
    }

    static void reentrantLifecycle(Path dir) throws Exception {
        try (var storage = new SubLevelStorage(dir)) {
            var f = new HoldingFixture(dir, storage);
            var container = install(f);
            var chainCount = new int[]{0};
            var chainActive = new boolean[]{true};
            var observer = new SubLevelObserver() {
                @Override public void onSubLevelRemoved(SubLevel sub, SubLevelRemovalReason reason) {
                    if (chainActive[0] && chainCount[0] < 65) {
                        chainCount[0]++;
                        container.allocateNewSubLevel(new Pose3d());
                    }
                }
            };
            container.addObserver(observer);
            assertThrows(IllegalStateException.class, () -> SubLevelAllocationTracker.duringPlacement(() -> {
                container.allocateNewSubLevel(new Pose3d());
                throw new IllegalStateException("Placement aborted");
            }));
            chainActive[0] = false;
            assertEquals(65, chainCount[0]);
            assertTrue(container.getAllSubLevels().isEmpty());
            assertTrue(container.getOccupancy().isEmpty());

            var cleanupSlotId = UUID.randomUUID();
            var cleanupTarget = (Ship) container.allocateSubLevel(cleanupSlotId, 1, 1, new Pose3d());
            var cleanupCalls = new int[]{0};
            cleanupTarget.onEntitiesCleanup = () -> {
                cleanupCalls[0]++;
                container.removeSubLevel(cleanupTarget, SubLevelRemovalReason.REMOVED);
            };
            container.removeSubLevel(cleanupTarget, SubLevelRemovalReason.REMOVED);
            assertEquals(1, cleanupCalls[0]);
            assertNull(container.getSubLevel(1, 1));
            assertNull(container.getSubLevel(cleanupSlotId));

            var sharedId = UUID.randomUUID();
            var first = (Ship) container.allocateSubLevel(sharedId, 0, 0, new Pose3d());
            var neighbor = new SubLevel[1];
            var observerCalls = new int[]{0};
            container.addObserver(new SubLevelObserver() {
                @Override public void onSubLevelRemoved(SubLevel sub, SubLevelRemovalReason reason) {
                    if (sub == first) {
                        observerCalls[0]++;
                        container.removeSubLevel(first, SubLevelRemovalReason.REMOVED);
                        assertThrows(IllegalArgumentException.class,
                                () -> container.allocateSubLevel(sharedId, 0, 0, new Pose3d()));
                        neighbor[0] = container.allocateNewSubLevel(new Pose3d());
                    }
                }
            });
            container.removeSubLevel(first, SubLevelRemovalReason.REMOVED);
            assertEquals(1, observerCalls[0]);
            assertNull(container.getSubLevel(0, 0));
            assertNull(container.getSubLevel(sharedId));
            assertFalse(container.getOccupancy().get(container.getIndex(0, 0)));
            assertNotNull(neighbor[0]);
            assertSame(neighbor[0], container.getSubLevel(0, 1));
            assertSame(neighbor[0], container.getSubLevel(neighbor[0].getUniqueId()));
            assertEquals(List.of(neighbor[0]), List.copyOf(container.getAllSubLevels()));
            assertTrue(container.getOccupancy().get(container.getIndex(0, 1)));
            var reused = container.allocateSubLevel(sharedId, 0, 0, new Pose3d());
            assertSame(reused, container.getSubLevel(0, 0));
            assertSame(reused, container.getSubLevel(sharedId));
        }
    }

    private static LevelChunkSection section(Plot plot, int count) throws Exception {
        var holder = HoldingFixture.bare(PlotChunkHolder.class);
        var chunk = HoldingFixture.bare(LevelChunk.class);
        var section = HoldingFixture.bare(LevelChunkSection.class);
        HoldingFixture.set(ChunkAccess.class, chunk, "sections", new LevelChunkSection[]{section});
        HoldingFixture.set(PlotChunkHolder.class, holder, "chunk", chunk);
        HoldingFixture.set(LevelPlot.class, plot, "loadedChunks", List.of(holder));
        HoldingFixture.set(LevelChunkSection.class, section, "nonEmptyBlockCount", (short) count);
        return section;
    }

    @Test void savesZeroMassBlocksAndOmitsDetachedMotion(@TempDir Path dir) throws Throwable {
        WovenClasses.run(getClass(), "motion", dir);
    }

    static void motion(Path dir) throws Exception {
        try (var storage = new SubLevelStorage(dir)) {
            var f = new HoldingFixture(dir, storage);
            var container = install(f);
            var ship = (Ship) container.allocateSubLevel(UUID.randomUUID(), 0, 0, new Pose3d());
            section(ship.plot, 0);
            assertFalse(SubLevelCodec.hasBlocks(ship.plot));
            var deps = List.of(ship.getUniqueId(), UUID.randomUUID());
            var shell = SubLevelSerializer.toData(ship, deps);
            var pose = dev.ryanhcode.sable.util.SableNBTUtils.readPose3d(shell.fullTag().getCompound("pose"));
            assertEquals(new Vector3d(0.5, 0.5, 0.5), pose.rotationPoint());
            section(ship.plot, 1);
            assertTrue(SubLevelCodec.hasBlocks(ship.plot));
            var data = SubLevelSerializer.toData(ship, deps);
            assertNotNull(data);
            assertTrue(ship.rebuilt && ship.updated);
            assertEquals(List.of(deps.getLast()), data.dependencies());
            assertFalse(data.fullTag().contains("linear_velocity"));
            assertFalse(data.fullTag().contains("angular_velocity"));
            pose = dev.ryanhcode.sable.util.SableNBTUtils.readPose3d(data.fullTag().getCompound("pose"));
            assertEquals(new Vector3d(3.5, 4.5, 5.5), pose.rotationPoint());
            ((Physics) container.physicsSystem()).linear = 3;
            ((Physics) container.physicsSystem()).motionAvailable = true;
            var moving = SubLevelSerializer.toData(ship, deps).fullTag();
            assertTrue(moving.contains("linear_velocity"));
            assertTrue(moving.contains("angular_velocity"));
            ((Physics) container.physicsSystem()).linear = Double.POSITIVE_INFINITY;
            var invalid = SubLevelSerializer.toData(ship, deps).fullTag();
            assertFalse(invalid.contains("linear_velocity"));
            assertFalse(invalid.contains("angular_velocity"));
            var physics = (Physics) container.physicsSystem();
            physics.standardMotion = true;
            physics.linear = 1.5;
            var ordinary = SubLevelSerializer.toData(ship, deps).fullTag();
            assertEquals(1.5, ordinary.getCompound("linear_velocity").getDouble("x"));
            assertEquals(Math.toRadians(2), ordinary.getCompound("angular_velocity").getDouble("y"));
        }
    }

    @Test void rejectsInvalidMetadataAndRollsBackPhysicsSetup(@TempDir Path dir) throws Throwable {
        WovenClasses.run(getClass(), "invalid", dir);
    }

    static void invalid(Path dir) throws Exception {
        try (var storage = new SubLevelStorage(dir)) {
            var f = new HoldingFixture(dir, storage);
            var container = install(f);
            var data = HoldingFixture.data(UUID.randomUUID(), List.of());
            data.fullTag().getCompound("plot").putInt("data_version", -1);
            assertNull(SubLevelSerializer.fullyLoad(f.level, data));
            assertEquals(0, container.allocations);
            data.fullTag().getCompound("plot").putInt("data_version", 1);
            data.fullTag().getCompound("pose").getCompound("position").putDouble("x", Double.NaN);
            assertNull(SubLevelSerializer.fullyLoad(f.level, data));
            assertEquals(0, container.allocations);
            data.fullTag().getCompound("pose").getCompound("position").putDouble("x", 0);
            var chunks = data.fullTag().getCompound("plot").getCompound("chunks");
            chunks.putInt("0", 0);
            assertNull(SubLevelSerializer.fullyLoad(f.level, data));
            var chunk = new CompoundTag();
            chunks.put("0", chunk);
            for (boolean hasSection : List.of(false, true)) {
                if (hasSection) chunk.putInt("sections", 0);
                assertSame(SubLevelCodec.Rejected.FAILED, SubLevelCodec.decodeAndInstantiate(f.level, data));
                assertEquals(0, container.allocations);
            }
            chunk.put("sections", new CompoundTag());
            container.blocks = 1;
            var physics = (Physics) container.physicsSystem();
            physics.failTeleport = true;
            assertSame(SubLevelCodec.Rejected.FAILED, SubLevelCodec.decodeAndInstantiate(f.level, data));
            assertTrue(container.getOccupancy().isEmpty());
            physics.failTeleport = false;
            var angular = new CompoundTag();
            angular.putDouble("z", Double.NaN);
            data.fullTag().put("angular_velocity", angular);
            var loaded = SubLevelSerializer.fullyLoad(f.level, data);
            assertNotNull(loaded);
            assertEquals(0, physics.motionWrites);
            assertSame(loaded, container.getSubLevel(data.uuid()));
            assertSame(SubLevelCodec.Rejected.FAILED, SubLevelCodec.decodeAndInstantiate(f.level, data));
            assertSame(loaded, container.getSubLevel(data.uuid()));
        }
    }

    private static Container install(HoldingFixture fixture) throws Exception {
        var container = new Container(fixture.level);
        container.takePhysicsSystem(HoldingFixture.bare(Physics.class));
        fixture.level.container = container;
        HoldingFixture.set(SubLevelHoldingChunkMap.class, fixture.map, "container", container);
        HoldingFixture.set(ServerSubLevelContainer.class, container, "holdingChunkMap", fixture.map);
        return container;
    }

    private static final class Container extends ServerSubLevelContainer {
        boolean failDecode;
        int blocks, allocations;
        Container(ServerLevel level) { super(level, 2, 7, 0, 0); }

        @Override protected SubLevel createSubLevel(int x, int z, Pose3d pose, UUID id) {
            allocations++;
            var ship = HoldingFixture.bare(Ship.class);
            ship.world = getLevel();
            ship.plot = HoldingFixture.bare(Plot.class);
            ship.plot.fail = failDecode;
            ship.setUniqueId(id);
            try {
                HoldingFixture.set(LevelPlot.class, ship.plot, "plotPos", new ChunkPos(x, z));
                HoldingFixture.set(LevelPlot.class, ship.plot, "loadedChunks", List.of());
                if (blocks > 0) section(ship.plot, blocks);
                HoldingFixture.set(SubLevel.class, ship, "pose", pose);
            } catch (Exception ex) { throw new AssertionError(ex); }
            return ship;
        }
    }

    private static final class Physics extends dev.ryanhcode.sable.sublevel.system.SubLevelPhysicsSystem {
        boolean failTeleport, motionAvailable, standardMotion;
        double linear;
        int motionWrites;
        private Physics() { super(null); }
        List<SubLevel> intersections;
        @Override public Iterable<SubLevel> queryIntersecting(BoundingBox3dc bounds) {
            return intersections == null ? List.of() : intersections;
        }
        @Override public PhysicsPipeline getPipeline() {
            return (PhysicsPipeline) Proxy.newProxyInstance(getClass().getClassLoader(),
                    standardMotion ? new Class<?>[]{PhysicsPipeline.class} : new Class<?>[]{PhysicsPipeline.class, SafeMotionReader.class},
                    (proxy, method, args) -> {
                        if (method.getName().equals("getLinearVelocity")) return ((Vector3d) args[1]).set(linear, 0, 0);
                        if (method.getName().equals("getAngularVelocity")) return ((Vector3d) args[1]).set(0, Math.toRadians(2), 0);
                        if (method.getName().equals("sablebettertps$tryReadBodyMotion")) {
                            ((Vector3d) args[1]).set(linear, 0, 0);
                            ((Vector3d) args[2]).set(0, 2, 0);
                            return motionAvailable;
                        }
                        if (method.getName().equals("addLinearAndAngularVelocity")) motionWrites++;
                        if (method.getName().equals("teleport") && failTeleport) throw new IllegalArgumentException("Detached scene");
                        return null;
                    });
        }
    }

    private static final class Plot extends ServerLevelPlot {
        boolean fail;
        private Plot() { super(null, 0, 0, 0, null); }
        @Override public void load(CompoundTag tag) {
            if (fail) throw new IllegalArgumentException("Damaged section");
        }
        @Override public Iterable<BlockEntitySubLevelActor> getBlockEntityActors() { return List.of(); }
        @Override public BoundingBox3ic getBoundingBox() { return new BoundingBox3i(3, 4, 5, 3, 4, 5); }
        @Override public BlockPos getCenterBlock() { return BlockPos.ZERO; }
        @Override public CompoundTag save() { return new CompoundTag(); }
    }

    private static final class Ship extends ServerSubLevel {
        Plot plot;
        ServerLevel world;
        boolean entitiesCalled, removeCalled, failCleanup;
        boolean rebuilt, updated;
        Runnable onEntitiesCleanup;
        private Ship() { super(null, 0, 0, null); }
        @Override public ServerLevelPlot getPlot() { return plot; }
        @Override public ServerLevel getLevel() { return world; }
        @Override public void buildMassTracker() { rebuilt = true; }
        @Override public void updateMergedMassData(float partialTick) { updated = partialTick == 1.0f; }
        @Override public void updateLastPose() {}
        @Override public void updateBoundingBox() {}
        @Override public void forceUpdateGlobalBounds() {}
        @Override public BoundingBox3dc boundingBox() { return new BoundingBox3d(1, 1, 1, 2, 2, 2); }
        @Override public void deleteAllEntities() {
            entitiesCalled = true;
            if (onEntitiesCleanup != null) onEntitiesCleanup.run();
            if (failCleanup) throw new IllegalStateException("Entity cleanup failed");
        }
        @Override public void onRemove() {
            removeCalled = true;
            if (failCleanup) throw new IllegalStateException("Plot cleanup failed");
        }
    }
}
