package com.moepus.sablebettertps.ticket;

import com.moepus.sablebettertps.storage.WovenClasses;
import dev.ryanhcode.sable.SableConfig;
import dev.ryanhcode.sable.api.physics.PhysicsPipeline;
import dev.ryanhcode.sable.api.sublevel.ServerSubLevelContainer;
import dev.ryanhcode.sable.companion.math.*;
import dev.ryanhcode.sable.mixinterface.plot.SubLevelContainerHolder;
import dev.ryanhcode.sable.physics.config.dimension_physics.*;
import dev.ryanhcode.sable.sublevel.*;
import dev.ryanhcode.sable.sublevel.storage.SubLevelRemovalReason;
import dev.ryanhcode.sable.sublevel.system.SubLevelPhysicsSystem;
import dev.ryanhcode.sable.sublevel.system.ticket.*;
import it.unimi.dsi.fastutil.longs.LongOpenHashSet;
import java.lang.reflect.Proxy;
import java.nio.file.Path;
import java.util.*;
import net.minecraft.core.SectionPos;
import net.minecraft.server.level.*;
import net.minecraft.world.level.ChunkPos;
import net.minecraft.world.level.chunk.*;
import net.neoforged.neoforge.common.ModConfigSpec;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.objectweb.asm.tree.MethodInsnNode;
import static com.moepus.sablebettertps.storage.HoldingFixture.*;
import static org.junit.jupiter.api.Assertions.*;

class PhysicsTicketManagerTest {
    @Test void retainsChunkLoadInvocationDescriptors(@TempDir Path dir) throws Throwable {
        WovenClasses.run(getClass(), "selectors", dir);
    }

    static void selectors(Path dir) throws Exception {
        var node = WovenClasses.bytecode(PhysicsChunkTicketManager.class);
        assertTrue(node.interfaces.contains("com/moepus/sablebettertps/ticket/PhysicsTicketEngine$ManagerAccess"));
        assertTrue(PhysicsTicketEngine.Access.class.isAssignableFrom(PhysicsChunkTicketManager.class));
        var calls = new HashMap<String, String>();
        for (var method : node.methods) {
            if (!Set.of("addTicket", "inhabitChunk").contains(method.name)) continue;
            for (var insn : method.instructions) {
                if (insn instanceof MethodInsnNode call && call.name.equals("getChunk")) {
                    assertNull(calls.put(method.name, call.owner + call.desc));
                }
            }
        }
        assertEquals(Map.of("addTicket", "net/minecraft/world/level/Level(II)Lnet/minecraft/world/level/chunk/LevelChunk;",
                "inhabitChunk", "net/minecraft/server/level/ServerLevel(IILnet/minecraft/world/level/chunk/status/ChunkStatus;Z)Lnet/minecraft/world/level/chunk/ChunkAccess;"), calls);
    }

    @Test void updatesOnlyEnteringSectionsAndExpiresVacatedTickets(@TempDir Path dir) throws Throwable {
        WovenClasses.run(getClass(), "residency", dir);
    }

    static void residency(Path dir) throws Exception {
        var level = level(false);
        var manager = new PhysicsChunkTicketManager();
        var tickets = new CountingTickets();
        set(PhysicsChunkTicketManager.class, manager, "physicsChunks", tickets);
        var system = bare(SubLevelPhysicsSystem.class);
        set(SubLevelPhysicsSystem.class, system, "arbitraryObjects", List.of());
        var removed = new ArrayList<SectionPos>();
        var pipeline = (PhysicsPipeline) Proxy.newProxyInstance(PhysicsPipeline.class.getClassLoader(),
                new Class<?>[]{PhysicsPipeline.class}, (proxy, method, args) -> {
                    if (method.getName().equals("handleChunkSectionRemoval")) {
                        removed.add(SectionPos.of((int) args[0], (int) args[1], (int) args[2]));
                    }
                    return null;
                });
        var grid = level.grid;
        var ship = ship(2, 30);
        var other = ship(17, 23);
        grid.live.addAll(List.of(ship, other));
        var flag = SableConfig.SUB_LEVELS_WITH_PLAYERS_CANNOT_UNLOAD;
        set(ModConfigSpec.ConfigValue.class, flag, "cachedValue", false);
        try {
            manager.update(level, grid, system, pipeline, 0.05);
            assertEquals(4, tickets.size());
            assertEquals(4, level.chunkReads);
            var overlap = tickets.get(SectionPos.of(1, 1, 0));
            assertEquals(List.of(ship, other), List.copyOf(overlap.residentSubLevels()));
            var exited = tickets.get(SectionPos.of(0, 1, 0));
            tickets.gets = 0;
            level.now = 1;
            manager.update(level, grid, system, pipeline, 0.05);
            assertEquals(0, tickets.gets);
            // Stationary ships renew at ship level without rewriting per-section timestamps until a ship vacates a section
            assertTrue(tickets.values().stream().allMatch(ticket -> ticket.lastInhabitedTick() == 0));

            ship.bounds.move(16, 0, 0);
            level.now = 2;
            manager.update(level, grid, system, pipeline, 0.05);
            assertEquals(2, tickets.gets);
            assertEquals(6, level.chunkReads);
            assertEquals(1, exited.lastInhabitedTick());
            assertTrue(exited.residentSubLevels().isEmpty());
            manager.addTicketForSection(level, overlap.pos());
            assertEquals(2, overlap.lastInhabitedTick());
            assertSame(overlap, tickets.get(overlap.pos()));
            assertEquals(List.of(ship, other), hits(manager, new BoundingBox3d(18, 1, 2, 22, 24, 4)));
            assertEquals(List.of(ship), hits(manager, new BoundingBox3d(33, 1, 2, 40, 24, 4)));
            assertTrue(hits(manager, new BoundingBox3d(25, 1, 9, 28, 24, 10)).isEmpty());

            level.now = 21;
            manager.update(level, grid, system, pipeline, 0.05);
            assertTrue(removed.isEmpty());
            level.now = 22;
            manager.update(level, grid, system, pipeline, 0.05);
            assertEquals(Set.of(SectionPos.of(0, 0, 0), exited.pos()), Set.copyOf(removed));

            // Shared section (`overlap`) stays alive after `ship` leaves at tick 22 while `other` remains through tick 30,
            // then expires at exact tick 51 (30 + 21) after `other` also departs!
            grid.removeSubLevel(0, 0, SubLevelRemovalReason.UNLOADED);
            grid.live.remove(ship);
            assertEquals(List.of(other), List.copyOf(overlap.residentSubLevels()));
            assertEquals(List.of(other), hits(manager, new BoundingBox3d(18, 1, 2, 22, 24, 4)));
            level.now = 30;
            manager.update(level, grid, system, pipeline, 0.05);
            other.onRemove();
            level.now = 31;
            manager.update(level, grid, system, pipeline, 0.05);
            grid.live.clear();
            assertTrue(overlap.residentSubLevels().isEmpty());
            assertEquals(30, overlap.lastInhabitedTick());
            removed.clear();
            level.now = 50;
            manager.update(level, grid, system, pipeline, 0.05);
            assertFalse(removed.contains(overlap.pos()));
            level.now = 51;
            manager.update(level, grid, system, pipeline, 0.05);
            assertTrue(removed.contains(overlap.pos()));
        } finally {
            DimensionPhysicsData.clearPhysics();
            flag.clearCache();
        }
    }

    @Test void ignoringChunksStillExpiresInhabitedTickets(@TempDir Path dir) throws Throwable {
        WovenClasses.run(getClass(), "ignoreChunks", dir);
    }

    static void ignoreChunks(Path dir) throws Exception {
        var level = level(true);
        var manager = new PhysicsChunkTicketManager();
        var owners = new it.unimi.dsi.fastutil.longs.Long2ObjectOpenHashMap<it.unimi.dsi.fastutil.objects.ObjectArraySet<InhabitedChunkTicket>>();
        owners.put(0L, new it.unimi.dsi.fastutil.objects.ObjectArraySet<>());
        set(PhysicsChunkTicketManager.class, manager, "forcedInhabitedChunks", owners);
        try {
            manager.update(level, level.grid, null, null, 0);
            assertTrue(owners.isEmpty());
            var expiry = WovenClasses.bytecode(PhysicsChunkTicketManager.class).methods.stream()
                    .filter(m -> m.name.equals("expireForcedInhabitedChunks")).findFirst().orElseThrow();
            assertEquals(Set.of("net/minecraft/server/level/DistanceManager", "net/minecraft/server/level/TickingTracker"),
                    Arrays.stream(expiry.instructions.toArray()).filter(MethodInsnNode.class::isInstance)
                            .map(MethodInsnNode.class::cast).filter(call -> call.name.equals("removeTicket"))
                            .map(call -> call.owner).collect(java.util.stream.Collectors.toSet()));
        } finally { DimensionPhysicsData.clearPhysics(); }
    }

    private static List<SubLevel> hits(PhysicsChunkTicketManager manager, BoundingBox3d box) {
        var result = new ArrayList<SubLevel>();
        manager.queryIntersecting(box).forEach(result::add);
        return result;
    }

    @Test void refreshesForcedReferencesAcrossMovementAndTimeJumps(@TempDir Path dir) throws Throwable {
        WovenClasses.run(getClass(), "forced", dir);
    }

    static void forced(Path dir) throws Exception {
        var level = level();
        var engine = new PhysicsTicketEngine();
        var ship = ship(2, 30);
        var columns = new ArrayList<InhabitedChunkTicket>();
        var access = new PhysicsTicketEngine.Access() {
            public PhysicsChunkTicket sablebettertps$enterSection(ServerLevel world, PhysicsPipeline pipe, SectionPos pos, long now) {
                return new PhysicsChunkTicket(pos, now, new LinkedHashSet<>());
            }
            public InhabitedChunkTicket sablebettertps$inhabit(ServerLevel world, DistanceManager distance, UUID id, long now, int x, int z) {
                var ticket = new InhabitedChunkTicket(id, now, null);
                columns.add(ticket);
                return ticket;
            }
        };
        var unloaded = new LongOpenHashSet();
        for (int time = 0; time <= 2; time++) {
            if (time == 2) ship.bounds.move(16, 0, 0);
            assertNull(engine.updateShip(access, level, null, null, ship, ship.bounds, ship.bounds.chunkBoundsFrom(),
                    true, false, unloaded, time));
        }
        assertEquals(List.of(1L, 2L, 2L), columns.stream().map(InhabitedChunkTicket::lastInhabitedTick).toList());
        engine.updateShip(access, level, null, null, ship, ship.bounds, ship.bounds.chunkBoundsFrom(), false, false, unloaded, 3);
        engine.updateShip(access, level, null, null, ship, ship.bounds, ship.bounds.chunkBoundsFrom(), true, false, unloaded, 4);
        assertEquals(5, columns.size());
        engine.updateShip(access, level, null, null, ship, ship.bounds, ship.bounds.chunkBoundsFrom(), true, false, unloaded, 25);
        assertEquals(7, columns.size());

        unloaded.add(ChunkPos.asLong(1, 0));
        assertEquals(new ChunkPos(1, 0), engine.updateShip(access, level, null, null, ship, ship.bounds,
                ship.bounds.chunkBoundsFrom(), false, false, unloaded, 26));

        assertFalse(PhysicsTicketEngine.isExpired(Long.MIN_VALUE + 10L, Long.MIN_VALUE + 10L));
        assertFalse(PhysicsTicketEngine.isExpired(Long.MIN_VALUE, Long.MIN_VALUE + 19L));
        assertTrue(PhysicsTicketEngine.isExpired(Long.MIN_VALUE, Long.MIN_VALUE + 21L));
    }

    @Test void registersLoadedColumnsWhenUnloadIsVetoedByRemoteDependentPlayer(@TempDir Path dir) throws Throwable {
        WovenClasses.run(getClass(), "vetoedDependencyResidency", dir);
    }

    static void vetoedDependencyResidency(Path dir) throws Exception {
        var flag = SableConfig.SUB_LEVELS_WITH_PLAYERS_CANNOT_UNLOAD;
        set(ModConfigSpec.ConfigValue.class, flag, "cachedValue", true);
        try (var storage = new dev.ryanhcode.sable.sublevel.storage.serialization.SubLevelStorage(dir)) {
            var holding = new com.moepus.sablebettertps.storage.HoldingFixture(dir, storage);
            var level = level(false);
            var loadedColumns = Set.of(ChunkPos.asLong(-2, 0), ChunkPos.asLong(-32, 0));
            level.loadedPredicate = (x, z) -> loadedColumns.contains(ChunkPos.asLong(x, z));
            set(dev.ryanhcode.sable.sublevel.storage.holding.SubLevelHoldingChunkMap.class, holding.map, "level", level);
            set(dev.ryanhcode.sable.sublevel.storage.holding.SubLevelHoldingChunkMap.class, holding.map, "container", level.grid);
            var hmEngine = ((com.moepus.sablebettertps.storage.HoldingGroupAccess) holding.map).sablebettertps$engine();
            set(com.moepus.sablebettertps.storage.HoldingMapEngine.class, hmEngine, "level", level);
            set(com.moepus.sablebettertps.storage.HoldingMapEngine.class, hmEngine, "container", level.grid);
            set(ServerSubLevelContainer.class, level.grid, "holdingChunkMap", holding.map);
            var system = bare(SubLevelPhysicsSystem.class);
            set(SubLevelPhysicsSystem.class, system, "level", level);
            set(SubLevelPhysicsSystem.class, system, "arbitraryObjects", List.of());
            set(SubLevelPhysicsSystem.class, system, "pipeline", (PhysicsPipeline) Proxy.newProxyInstance(
                    PhysicsPipeline.class.getClassLoader(), new Class<?>[]{PhysicsPipeline.class}, (p, m, a) -> null));
            level.grid.takePhysicsSystem(system);

            var remoteB = ship(-510, -504);
            var shipA = ship(-20, -2);
            set(SubLevel.class, remoteB, "level", level);
            set(SubLevel.class, shipA, "level", level);
            remoteB.plot = bare(ActorPlot.class);
            remoteB.plot.actors = List.of();
            shipA.plot = bare(ActorPlot.class);
            shipA.plot.actors = List.of(new dev.ryanhcode.sable.api.block.BlockEntitySubLevelActor() {
                @Override public Iterable<SubLevel> sable$getLoadingDependencies() {
                    return List.of(remoteB);
                }
            });
            level.grid.live.addAll(List.of(shipA, remoteB));

            var player = bare(ServerPlayer.class);
            player.setBoundingBox(new net.minecraft.world.phys.AABB(-508, 4, 3, -507, 6, 4));
            level.players = List.of(player);

            var forcedMap = new it.unimi.dsi.fastutil.longs.Long2ObjectOpenHashMap<it.unimi.dsi.fastutil.objects.ObjectArraySet<InhabitedChunkTicket>>();
            var manager = new PhysicsChunkTicketManager();
            set(PhysicsChunkTicketManager.class, manager, "forcedInhabitedChunks", forcedMap);
            var tickets = new CountingTickets();
            set(PhysicsChunkTicketManager.class, manager, "physicsChunks", tickets);
            var pipeline = (PhysicsPipeline) Proxy.newProxyInstance(PhysicsPipeline.class.getClassLoader(),
                    new Class<?>[]{PhysicsPipeline.class}, (p, m, a) -> null);

            level.now = Long.MIN_VALUE + 10L;
            manager.update(level, level.grid, system, pipeline, 0.05);
            assertTrue(level.grid.live.contains(shipA));
            var loadedSection = tickets.get(SectionPos.of(-2, 1, 0));
            assertNotNull(loadedSection);
            assertTrue(loadedSection.residentSubLevels().contains(shipA));
            assertNull(tickets.get(SectionPos.of(-1, 1, 0)));

            manager.update(level, level.grid, system, pipeline, 0.05);
            assertTrue(tickets.get(SectionPos.of(-2, 1, 0)).residentSubLevels().contains(shipA));

            // Steady-state tick over negative-coordinate world ships deduplicates column queries per unique column.
            level.loadedPredicate = (x, z) -> true;
            var worldA = ship(-30, -2);
            var worldB = ship(-14, -2);
            level.grid.live.clear();
            level.grid.live.addAll(List.of(worldA, worldB));
            tickets.clear();
            level.now = 100L;
            manager.update(level, level.grid, system, pipeline, 0.05);
            assertEquals(4, tickets.size());
            level.columnQueries = 0;
            level.now = 101L;
            manager.update(level, level.grid, system, pipeline, 0.05);
            assertEquals(2, level.columnQueries);

            // 100 disjoint 16x16x8 stationary ships (204,800 sections): stationary tick performs 0 per-section timestamp writes
            level.grid.live.clear();
            tickets.clear();
            set(ChunkAccess.class, level.chunk, "sections", new LevelChunkSection[8]);
            for (int i = 0; i < 100; i++) {
                int bx = -(i + 10) * 320;
                var bigShip = bare(Ship.class);
                bigShip.setUniqueId(UUID.randomUUID());
                bigShip.bounds = new BoundingBox3d(bx + 2, 2, 2, bx + 254, 125, 254);
                set(SubLevel.class, bigShip, "pose", new Pose3d());
                set(SubLevel.class, bigShip, "lastPose", new Pose3d());
                level.grid.live.add(bigShip);
            }
            level.now = 200L;
            manager.update(level, level.grid, system, pipeline, 0.05);
            assertEquals(204_800, tickets.size());
            tickets.gets = 0;
            level.now = 201L;
            manager.update(level, level.grid, system, pipeline, 0.05);
            assertEquals(0, tickets.gets);
            assertTrue(tickets.values().stream().allMatch(t -> t.lastInhabitedTick() == 200L));

            // Real DistanceManager + TickingTracker integration:
            // (1) Steady player-protected overhanging column renews without 22-tick eviction/repack churn or natural-column tickets;
            // (2) 1-tick absence at t=361 followed by re-entry at t=362..390 renews the existing ticket in-place without expiring at 381/382;
            // (3) Permanent departure after t=390 removes the ticket via production expireForcedInhabitedChunks at t=411,
            //     demotes the column via TickingTracker at t=412, and moves the ship into holding at t=412.
            level.grid.live.clear();
            tickets.clear();
            forcedMap.clear();
            set(ChunkAccess.class, level.chunk, "sections", new LevelChunkSection[4]);
            var dm = (SelectiveDistanceManager) level.getChunkSource().chunkMap.getDistanceManager();
            var tracker = WovenClasses.tickingTracker(dm);
            dm.delegateToTracker = true;
            long naturalCol = ChunkPos.asLong(-9, 0);
            long overhangCol = ChunkPos.asLong(-10, 0);
            tracker.addTicket(naturalCol, WovenClasses.newTicket(
                    TicketType.PLAYER, ChunkLevel.byStatus(FullChunkStatus.BLOCK_TICKING), new ChunkPos(-9, 0)));
            tracker.runAllUpdates();
            assertTrue(dm.inBlockTickingRange(naturalCol));
            assertFalse(dm.inBlockTickingRange(overhangCol));

            var overhangShip = ship(-158, -138); // spans columns -10 and -9 (expanded by 1.0 -> [-159, -137] -> chunks -10..-9)
            set(SubLevel.class, overhangShip, "level", level);
            overhangShip.plot = bare(ActorPlot.class);
            overhangShip.plot.actors = List.of();
            level.grid.live.add(overhangShip);
            var deckPlayer = bare(ServerPlayer.class);
            deckPlayer.setBoundingBox(new net.minecraft.world.phys.AABB(-150, 4, 3, -149, 6, 4));
            level.players = List.of(deckPlayer);

            var sectionAdds = new java.util.concurrent.atomic.AtomicInteger();
            var sectionRemovals = new java.util.concurrent.atomic.AtomicInteger();
            var countingPipe = (PhysicsPipeline) Proxy.newProxyInstance(
                    PhysicsPipeline.class.getClassLoader(), new Class<?>[]{PhysicsPipeline.class}, (p, m, a) -> {
                        if (m.getName().equals("handleChunkSectionAddition")) sectionAdds.incrementAndGet();
                        else if (m.getName().equals("handleChunkSectionRemoval")) sectionRemovals.incrementAndGet();
                        return null;
                    });

            var unloadedAt = new java.util.concurrent.atomic.AtomicReference<ChunkPos>();
            var captureHolding = bare(CaptureHoldingMap.class);
            captureHolding.onUnload = (s, pos) -> {
                if (s == overhangShip) {
                    unloadedAt.set(pos);
                    level.grid.live.remove(s);
                }
            };
            set(ServerSubLevelContainer.class, level.grid, "holdingChunkMap", captureHolding);

            level.now = 300L;
            tracker.runAllUpdates();
            manager.update(level, level.grid, system, countingPipe, 0.05);
            int initialAdds = sectionAdds.get();
            assertTrue(initialAdds > 0);
            assertEquals(0, sectionRemovals.get());
            assertNull(forcedMap.get(naturalCol), "Naturally loaded column must not allocate forced inhabited ticket");
            var initialHeld = forcedMap.get(overhangCol).iterator().next();
            assertEquals(300L, initialHeld.lastInhabitedTick());

            for (long t = 301L; t <= 360L; t++) {
                level.now = t;
                tracker.runAllUpdates();
                assertTrue(dm.inBlockTickingRange(overhangCol));
                manager.update(level, level.grid, system, countingPipe, 0.05);
            }
            assertEquals(360L, initialHeld.lastInhabitedTick());
            assertEquals(initialAdds, sectionAdds.get());
            assertEquals(0, sectionRemovals.get());
            assertNull(forcedMap.get(naturalCol));

            // 1-tick absence at t=361 followed by re-entry at t=362..390 must renew the exact same ticket across 380..390
            level.players = List.of();
            level.now = 361L;
            tracker.runAllUpdates();
            manager.update(level, level.grid, system, countingPipe, 0.05);
            assertEquals(360L, initialHeld.lastInhabitedTick());

            level.players = List.of(deckPlayer);
            for (long t = 362L; t <= 390L; t++) {
                level.now = t;
                tracker.runAllUpdates();
                manager.update(level, level.grid, system, countingPipe, 0.05);
                assertSame(initialHeld, forcedMap.get(overhangCol).iterator().next());
                assertEquals(t, initialHeld.lastInhabitedTick());
                assertTrue(dm.inBlockTickingRange(overhangCol));
            }
            assertEquals(initialAdds, sectionAdds.get(), "Grace-period re-entry must not repack sections at 381/382");
            assertEquals(0, sectionRemovals.get(), "Grace-period re-entry must not evict sections at 381/382");

            // Permanent departure at t=391 (last renewed at 390):
            // t=391..410 retains ticket; t=411 removes ticket via production expireForcedInhabitedChunks;
            // t=412 demotes column via TickingTracker and moves ship into holding.
            level.players = List.of();
            for (long t = 391L; t <= 410L; t++) {
                level.now = t;
                tracker.runAllUpdates();
                manager.update(level, level.grid, system, countingPipe, 0.05);
                assertFalse(forcedMap.isEmpty());
                assertTrue(dm.inBlockTickingRange(overhangCol));
                assertTrue(level.grid.live.contains(overhangShip));
            }

            level.now = 411L;
            tracker.runAllUpdates();
            assertTrue(dm.inBlockTickingRange(overhangCol));
            manager.update(level, level.grid, system, countingPipe, 0.05);
            assertTrue(forcedMap.isEmpty(), "Production expireForcedInhabitedChunks must remove expired ticket at t=411");
            assertTrue(dm.inBlockTickingRange(overhangCol), "Column remains loaded until next TickingTracker update");
            assertNull(unloadedAt.get(), "Ship remains live before column demotion propagates");

            level.now = 412L;
            tracker.runAllUpdates();
            assertFalse(dm.inBlockTickingRange(overhangCol), "TickingTracker must demote overhang column at t=412");
            assertTrue(dm.inBlockTickingRange(naturalCol), "Naturally ticketed column must remain loaded");
            manager.update(level, level.grid, system, countingPipe, 0.05);
            assertTrue(sectionRemovals.get() > 0, "Overhanging sections must be evicted upon column demotion");
            assertEquals(new ChunkPos(-10, 0), unloadedAt.get());
            assertFalse(level.grid.live.contains(overhangShip), "Ship must enter holding at t=412 upon column demotion");
        } finally {
            DimensionPhysicsData.clearPhysics();
            flag.clearCache();
        }
    }

    private static final class CountingTickets extends HashMap<SectionPos, PhysicsChunkTicket> {
        int gets;
        @Override public PhysicsChunkTicket get(Object pos) { gets++; return super.get(pos); }
    }

    private static final class World extends ServerLevel implements SubLevelContainerHolder {
        Grid grid;
        ServerChunkCache cache;
        LevelChunk chunk;
        int chunkReads;
        int columnQueries;
        long now;
        List<ServerPlayer> players = List.of();
        java.util.function.BiPredicate<Integer, Integer> loadedPredicate;
        private World() { super(null, null, null, null, null, null, null, false, 0, List.of(), false, null); }
        @Override public Grid sable$getPlotContainer() { return grid; }
        @Override public ServerChunkCache getChunkSource() { return cache; }
        @Override public LevelChunk getChunk(int x, int z) { chunkReads++; return chunk; }
        @Override public ChunkAccess getChunk(int x, int z, net.minecraft.world.level.chunk.status.ChunkStatus status, boolean load) {
            chunkReads++;
            return chunk;
        }
        @Override public int getHeight() { return chunk != null && chunk.getSections() != null ? chunk.getSections().length * 16 : 64; }
        @Override public int getMinBuildHeight() { return 0; }
        @Override public long getGameTime() { return now; }
        @Override public List<ServerPlayer> getPlayers(java.util.function.Predicate<? super ServerPlayer> predicate) {
            return players.stream().filter(predicate).toList();
        }
    }

    private static final class SelectiveDistanceManager extends DistanceManager {
        World owner;
        boolean delegateToTracker;
        SelectiveDistanceManager() { super(Runnable::run, Runnable::run); }
        @Override protected boolean isChunkToRemove(long pos) { return false; }
        @Override protected ChunkHolder getChunk(long pos) { return null; }
        @Override protected ChunkHolder updateChunkScheduling(long pos, int level, ChunkHolder holder, int old) { return holder; }
        @Override public boolean inBlockTickingRange(long key) {
            if (owner != null) owner.columnQueries++;
            if (delegateToTracker) return super.inBlockTickingRange(key);
            return owner == null || owner.loadedPredicate == null || owner.loadedPredicate.test(ChunkPos.getX(key), ChunkPos.getZ(key));
        }
    }

    private static final class SelectiveChunkMap extends ChunkMap {
        DistanceManager distanceManager;
        private SelectiveChunkMap() { super(null, null, null, null, null, null, null, null, null, null, null, 0, false); }
        @Override public DistanceManager getDistanceManager() { return distanceManager; }
    }

    private static World level(boolean ignoreChunks) throws Exception {
        var level = level();
        var key = net.minecraft.world.level.Level.OVERWORLD;
        set(net.minecraft.world.level.Level.class, level, "dimension", key);
        DimensionPhysicsData.putPhysics(key, new DimensionPhysics(key.location(), 0, Optional.empty(), Optional.empty(),
                Optional.empty(), Optional.empty(), Optional.empty(), ignoreChunks));
        return level;
    }

    private static World level() throws Exception {
        var level = bare(World.class);
        level.players = List.of();
        level.grid = new Grid(level);
        level.chunk = bare(LevelChunk.class);
        set(ChunkAccess.class, level.chunk, "sections", new LevelChunkSection[4]);
        level.cache = bare(ServerChunkCache.class);
        var dm = new SelectiveDistanceManager();
        dm.owner = level;
        var chunkMap = bare(SelectiveChunkMap.class);
        chunkMap.distanceManager = dm;
        set(ServerChunkCache.class, level.cache, "chunkMap", chunkMap);
        return level;
    }

    private static final class Grid extends ServerSubLevelContainer {
        final List<ServerSubLevel> live = new ArrayList<>();
        Grid(ServerLevel level) { super(level, 2, 7, 0, 0); }
        @Override public List<ServerSubLevel> getAllSubLevels() { return live; }
        @Override public ServerSubLevel getSubLevel(UUID id) {
            return live.stream().filter(s -> id.equals(s.getUniqueId())).findFirst().orElse(null);
        }
        @Override public ServerSubLevel getSubLevel(int x, int z) { return live.getFirst(); }
        @Override public Iterable<SubLevel> queryIntersecting(BoundingBox3dc box) { return List.of(); }
    }

    private static final class CaptureHoldingMap extends dev.ryanhcode.sable.sublevel.storage.holding.SubLevelHoldingChunkMap {
        java.util.function.BiConsumer<ServerSubLevel, ChunkPos> onUnload;
        private CaptureHoldingMap() { super(null, null); }
        @Override public void moveToUnloaded(ServerSubLevel subLevel, ChunkPos pos) { onUnload.accept(subLevel, pos); }
    }

    private static final class ActorPlot extends dev.ryanhcode.sable.sublevel.plot.ServerLevelPlot {
        List<dev.ryanhcode.sable.api.block.BlockEntitySubLevelActor> actors = List.of();
        private ActorPlot() { super(null, 0, 0, 0, null); }
        @Override public Iterable<dev.ryanhcode.sable.api.block.BlockEntitySubLevelActor> getBlockEntityActors() { return actors; }
    }

    private static final class Ship extends ServerSubLevel {
        BoundingBox3d bounds;
        ActorPlot plot;
        private Ship() { super(null, 0, 0, null); }
        @Override public BoundingBox3dc boundingBox() { return bounds; }
        @Override public dev.ryanhcode.sable.sublevel.plot.ServerLevelPlot getPlot() { return plot; }
        @Override public void onRemove() { markRemoved(); }
    }

    private static Ship ship(int minX, int maxX) throws Exception {
        var ship = bare(Ship.class);
        ship.setUniqueId(UUID.randomUUID());
        ship.bounds = new BoundingBox3d(minX, 2, 2, maxX, 26, 5);
        set(SubLevel.class, ship, "pose", new Pose3d());
        set(SubLevel.class, ship, "lastPose", new Pose3d());
        return ship;
    }
}
