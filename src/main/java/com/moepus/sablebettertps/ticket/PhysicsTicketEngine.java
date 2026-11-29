// Formal-Spec: formal/SableBetterTpsVerify/PhysicsTicketDelta.lean sha256:064fbad25ae1f78c434a0b3d6370a6aaa2f45b53b35c03eeba9691e2ac97c343
package com.moepus.sablebettertps.ticket;

import dev.ryanhcode.sable.SableConfig;
import dev.ryanhcode.sable.api.physics.PhysicsPipeline;
import dev.ryanhcode.sable.api.sublevel.*;
import dev.ryanhcode.sable.companion.math.*;
import dev.ryanhcode.sable.physics.config.dimension_physics.DimensionPhysicsData;
import dev.ryanhcode.sable.sublevel.*;
import dev.ryanhcode.sable.sublevel.storage.SubLevelRemovalReason;
import dev.ryanhcode.sable.sublevel.system.SubLevelPhysicsSystem;
import dev.ryanhcode.sable.sublevel.system.ticket.*;
import it.unimi.dsi.fastutil.longs.Long2ByteOpenHashMap;
import it.unimi.dsi.fastutil.longs.Long2ObjectMap;
import it.unimi.dsi.fastutil.longs.Long2ObjectOpenHashMap;
import it.unimi.dsi.fastutil.longs.LongOpenHashSet;
import it.unimi.dsi.fastutil.objects.ObjectArrayList;
import it.unimi.dsi.fastutil.objects.ObjectArraySet;
import java.util.*;
import net.minecraft.core.SectionPos;
import net.minecraft.server.level.*;
import net.minecraft.util.Mth;
import net.minecraft.world.level.ChunkPos;
import net.minecraft.world.level.Level;
import org.joml.Vector3d;

import static dev.ryanhcode.sable.sublevel.system.ticket.PhysicsChunkTicketManager.isChunkLoadedEnough;

public final class PhysicsTicketEngine implements SubLevelObserver {
    public interface Access {
        PhysicsChunkTicket sablebettertps$enterSection(ServerLevel level, PhysicsPipeline pipeline, SectionPos pos, long now);
        InhabitedChunkTicket sablebettertps$inhabit(ServerLevel level, DistanceManager distance, UUID id, long now, int x, int z);
    }

    public interface ManagerAccess extends Access {
        Map<SectionPos, PhysicsChunkTicket> sablebettertps$physicsChunks();
        Long2ObjectMap<ObjectArraySet<InhabitedChunkTicket>> sablebettertps$forcedInhabitedChunks();
        void sablebettertps$expireForcedInhabitedChunks(long now, DistanceManager distance);
        PhysicsChunkTicket sablebettertps$addTicket(Level level, PhysicsPipeline pipeline, SectionPos pos,
                                                    int x, int y, int z, int index, long now);
    }

    private final IdentityHashMap<SubLevel, Footprint> ships = new IdentityHashMap<>();
    private final Long2ByteOpenHashMap columnStates = new Long2ByteOpenHashMap();
    private final Map<SectionPos, PhysicsChunkTicket> trackedTickets = new HashMap<>();
    private final Long2ObjectOpenHashMap<ObjectArrayList<PhysicsChunkTicket>> ticketsByColumn = new Long2ObjectOpenHashMap<>();
    private final Map<SectionPos, PhysicsChunkTicket> uninhabitedTickets = new HashMap<>();
    private long lastExpireTick = Long.MIN_VALUE;
    private boolean hasLastExpireTick;

    public void beginTick() {
        columnStates.clear();
    }

    public void invalidateColumnCache() {
        columnStates.clear();
    }

    public void invalidateColumn(int x, int z) {
        columnStates.remove(ChunkPos.asLong(x, z));
    }

    public boolean isColumnLoaded(ServerLevel level, int x, int z) {
        long key = ChunkPos.asLong(x, z);
        byte cached = columnStates.get(key);
        if (cached != 0) return cached == 1;
        boolean loaded = isChunkLoadedEnough(level, x, z);
        columnStates.put(key, loaded ? (byte) 1 : (byte) 2);
        return loaded;
    }

    public static boolean isExpired(long lastInhabitedTick, long now) {
        return now >= Long.MIN_VALUE + 20L && lastInhabitedTick < now - 20L;
    }

    private static long maxSignedTick(long a, long b) {
        return a >= b ? a : b;
    }

    public void registerTicket(PhysicsChunkTicket ticket) {
        var pos = ticket.pos();
        var prev = trackedTickets.put(pos, ticket);
        if (prev != ticket) {
            long colKey = ChunkPos.asLong(pos.x(), pos.z());
            var list = ticketsByColumn.get(colKey);
            if (list == null) {
                list = new ObjectArrayList<>(8);
                ticketsByColumn.put(colKey, list);
            } else if (prev != null) {
                list.remove(prev);
            }
            list.add(ticket);
        }
        var residents = ticket.residentSubLevels();
        if (residents == null || residents.isEmpty()) {
            uninhabitedTickets.put(pos, ticket);
        } else {
            uninhabitedTickets.remove(pos);
        }
    }

    private void markUninhabited(PhysicsChunkTicket ticket) {
        if (trackedTickets.get(ticket.pos()) == ticket) {
            uninhabitedTickets.put(ticket.pos(), ticket);
        }
    }

    private void reconcileIfNeeded(Map<SectionPos, PhysicsChunkTicket> tickets) {
        if (trackedTickets.size() == tickets.size()) return;
        trackedTickets.clear();
        ticketsByColumn.clear();
        uninhabitedTickets.clear();
        for (var ticket : tickets.values()) {
            registerTicket(ticket);
        }
    }

    private static final class Footprint {
        final int x0, x1, y0, y1, z0, z1, height;
        final PhysicsChunkTicket[] sections;
        final InhabitedChunkTicket[] inhabited;
        boolean forced, needsFill = true, hasRefreshed;
        long lastRefreshedTick;

        Footprint(BoundingBox3i bounds, int minY, int maxY) {
            x0 = bounds.minX(); x1 = bounds.maxX();
            z0 = bounds.minZ(); z1 = bounds.maxZ();
            y0 = minY; y1 = maxY;
            height = Math.max(0, y1 - y0 + 1);
            inhabited = new InhabitedChunkTicket[Math.multiplyExact(x1 - x0 + 1, z1 - z0 + 1)];
            sections = new PhysicsChunkTicket[Math.multiplyExact(inhabited.length, height)];
        }

        boolean matches(BoundingBox3i bounds, int minY, int maxY) {
            return x0 == bounds.minX() && x1 == bounds.maxX() && z0 == bounds.minZ() && z1 == bounds.maxZ()
                    && y0 == minY && y1 == maxY;
        }

        int column(int x, int z) { return (x - x0) * (z1 - z0 + 1) + z - z0; }

        int index(int x, int y, int z) { return column(x, z) * height + y - y0; }

        void transfer(PhysicsTicketEngine owner, ServerSubLevel ship, Footprint next) {
            for (var ticket : sections) {
                if (ticket == null) continue;
                var p = ticket.pos();
                if (next != null && p.x() >= next.x0 && p.x() <= next.x1 && p.z() >= next.z0 && p.z() <= next.z1
                        && p.y() >= next.y0 && p.y() <= next.y1) {
                    next.sections[next.index(p.x(), p.y(), p.z())] = ticket;
                } else {
                    var residents = ticket.residentSubLevels();
                    if (residents != null && residents.remove(ship)) {
                        if (hasRefreshed) {
                            ticket.setLastInhabitedTick(maxSignedTick(ticket.lastInhabitedTick(), lastRefreshedTick));
                        }
                        if (residents.isEmpty()) {
                            owner.markUninhabited(ticket);
                        }
                    }
                }
            }
            if (next == null) return;
            next.forced = forced;
            next.lastRefreshedTick = lastRefreshedTick;
            next.hasRefreshed = hasRefreshed;
            for (int x = Math.max(x0, next.x0); x <= Math.min(x1, next.x1); x++) {
                for (int z = Math.max(z0, next.z0); z <= Math.min(z1, next.z1); z++) {
                    next.inhabited[next.column(x, z)] = inhabited[column(x, z)];
                }
            }
        }
    }

    @Override
    public void onSubLevelRemoved(SubLevel ship, SubLevelRemovalReason reason) {
        var old = ships.remove(ship);
        if (old != null) old.transfer(this, (ServerSubLevel) ship, null);
    }

    public void clearResidents() {
        for (var entry : ships.entrySet()) entry.getValue().transfer(this, (ServerSubLevel) entry.getKey(), null);
        ships.clear();
    }

    private void evictTicket(Map<SectionPos, PhysicsChunkTicket> tickets, PhysicsPipeline pipeline,
                             PhysicsChunkTicket ticket, boolean removeFromColumnList) {
        var pos = ticket.pos();
        pipeline.handleChunkSectionRemoval(pos.x(), pos.y(), pos.z());
        tickets.remove(pos);
        trackedTickets.remove(pos);
        uninhabitedTickets.remove(pos);
        if (removeFromColumnList) {
            long colKey = ChunkPos.asLong(pos.x(), pos.z());
            var colList = ticketsByColumn.get(colKey);
            if (colList != null) {
                colList.remove(ticket);
                if (colList.isEmpty()) ticketsByColumn.remove(colKey);
            }
        }
        var residents = ticket.residentSubLevels();
        if (residents != null) {
            for (var ship : residents) {
                var f = ships.get(ship);
                if (f != null) {
                    f.sections[f.index(pos.x(), pos.y(), pos.z())] = null;
                    f.needsFill = true;
                }
            }
            residents.clear();
        }
    }

    public void expire(ServerLevel level, ServerSubLevelContainer container, PhysicsPipeline pipeline,
                       Map<SectionPos, PhysicsChunkTicket> tickets, long now) {
        if (tickets.isEmpty()) {
            if (!trackedTickets.isEmpty()) {
                trackedTickets.clear();
                ticketsByColumn.clear();
                uninhabitedTickets.clear();
            }
            lastExpireTick = now;
            hasLastExpireTick = true;
            return;
        }
        reconcileIfNeeded(tickets);
        for (var colIt = ticketsByColumn.long2ObjectEntrySet().fastIterator(); colIt.hasNext();) {
            var entry = colIt.next();
            long colKey = entry.getLongKey();
            int cx = ChunkPos.getX(colKey), cz = ChunkPos.getZ(colKey);
            if (isColumnLoaded(level, cx, cz)) continue;
            var list = entry.getValue();
            for (int i = 0; i < list.size(); i++) {
                evictTicket(tickets, pipeline, list.get(i), false);
            }
            colIt.remove();
        }
        if (hasLastExpireTick && isExpired(lastExpireTick, now)) {
            for (var f : ships.values()) {
                if (!f.hasRefreshed) continue;
                for (var ticket : f.sections) {
                    if (ticket != null) {
                        ticket.setLastInhabitedTick(maxSignedTick(ticket.lastInhabitedTick(), f.lastRefreshedTick));
                    }
                }
            }
            for (var ticket : new ArrayList<>(trackedTickets.values())) {
                var pos = ticket.pos();
                if (isExpired(ticket.lastInhabitedTick(), now) && container.getPlot(pos.x(), pos.z()) == null) {
                    evictTicket(tickets, pipeline, ticket, true);
                }
            }
        } else if (!uninhabitedTickets.isEmpty()) {
            for (var it = uninhabitedTickets.values().iterator(); it.hasNext();) {
                var ticket = it.next();
                var residents = ticket.residentSubLevels();
                if (residents != null && !residents.isEmpty()) {
                    it.remove();
                    continue;
                }
                var pos = ticket.pos();
                if (!isExpired(ticket.lastInhabitedTick(), now) || container.getPlot(pos.x(), pos.z()) != null) {
                    continue;
                }
                it.remove();
                pipeline.handleChunkSectionRemoval(pos.x(), pos.y(), pos.z());
                tickets.remove(pos);
                trackedTickets.remove(pos);
                long colKey = ChunkPos.asLong(pos.x(), pos.z());
                var colList = ticketsByColumn.get(colKey);
                if (colList != null) {
                    colList.remove(ticket);
                    if (colList.isEmpty()) ticketsByColumn.remove(colKey);
                }
            }
        }
        lastExpireTick = now;
        hasLastExpireTick = true;
    }

    private static boolean hasPlayerInBox(ServerLevel level, BoundingBox3d box) {
        return !level.getPlayers(player -> {
            var center = player.getBoundingBox().getCenter();
            return box.contains(center.x, center.y, center.z);
        }).isEmpty();
    }

    /** Returns the first unavailable column when the ship must move into holding. */
    public ChunkPos updateShip(Access access, ServerLevel level, DistanceManager distance, PhysicsPipeline pipeline,
                               ServerSubLevel ship, BoundingBox3d box, BoundingBox3i bounds, boolean forced,
                               boolean protectPlayers, LongOpenHashSet unloaded, long now) {
        int minY = Math.max(bounds.minY(), level.getMinSection());
        int maxY = Math.min(bounds.maxY(), level.getMaxSection() - 1);
        var f = ships.get(ship);
        if (f == null || !f.matches(bounds, minY, maxY)) {
            var next = new Footprint(bounds, minY, maxY);
            if (f != null) f.transfer(this, ship, next);
            ships.put(ship, next);
            f = next;
        }
        int playerCheck = 0;
        for (int x = f.x0; x <= f.x1; x++) for (int z = f.z0; z <= f.z1; z++) {
            long key = ChunkPos.asLong(x, z);
            boolean loaded = isColumnLoaded(level, x, z);
            boolean heldActive = f.inhabited[f.column(x, z)] != null;
            boolean inhabit = forced;
            if (!forced && (!loaded || !unloaded.isEmpty() && unloaded.contains(key))) {
                unloaded.add(key);
                if (playerCheck == 0) {
                    playerCheck = protectPlayers && hasPlayerInBox(level, box) ? 1 : -1;
                }
                if (playerCheck < 0) return new ChunkPos(x, z);
                inhabit = true;
            } else if (!forced && heldActive && protectPlayers) {
                if (playerCheck == 0) {
                    playerCheck = hasPlayerInBox(level, box) ? 1 : -1;
                }
                inhabit = playerCheck > 0;
            }
            updateInhabitedColumn(access, level, distance, ship, f, x, z, inhabit, forced, now);
        }
        f.forced = forced;
        fillAndRefreshSections(access, level, pipeline, ship, f, true, now);
        return null;
    }

    /** Completes loaded-section registration when `moveToUnloaded` vetoes unloading a protected dependency chain. */
    public void retainProtectedShip(Access access, ServerLevel level, PhysicsPipeline pipeline,
                                    ServerSubLevel ship, LongOpenHashSet unloaded, long now) {
        var f = ships.get(ship);
        if (f == null) return;
        f.forced = false;
        Arrays.fill(f.inhabited, null);
        for (int x = f.x0; x <= f.x1; x++) {
            for (int z = f.z0; z <= f.z1; z++) {
                if (!isColumnLoaded(level, x, z)) unloaded.add(ChunkPos.asLong(x, z));
            }
        }
        fillAndRefreshSections(access, level, pipeline, ship, f, false, now);
    }

    private static void updateInhabitedColumn(Access access, ServerLevel level, DistanceManager distance,
                                              ServerSubLevel ship, Footprint f, int x, int z,
                                              boolean inhabit, boolean forced, long now) {
        int col = f.column(x, z);
        var held = f.inhabited[col];
        if (!inhabit) {
            if (held != null && isExpired(held.lastInhabitedTick(), now)) {
                f.inhabited[col] = null;
            }
        } else if (held == null || isExpired(held.lastInhabitedTick(), now) || forced && !f.forced) {
            f.inhabited[col] = access.sablebettertps$inhabit(level, distance, ship.getUniqueId(), now, x, z);
        } else if (held.lastInhabitedTick() != now) {
            held.setLastInhabitedTick(now);
        }
    }

    private void fillAndRefreshSections(Access access, ServerLevel level, PhysicsPipeline pipeline,
                                        ServerSubLevel ship, Footprint f, boolean assumeAllLoaded, long now) {
        if (f.needsFill) {
            boolean allFilled = true;
            for (int x = f.x0; x <= f.x1; x++) {
                for (int z = f.z0; z <= f.z1; z++) {
                    boolean colReady = assumeAllLoaded || f.forced || isColumnLoaded(level, x, z);
                    if (!colReady) {
                        allFilled = false;
                        continue;
                    }
                    for (int y = f.y0; y <= f.y1; y++) {
                        int index = f.index(x, y, z);
                        if (f.sections[index] != null) continue;
                        var ticket = access.sablebettertps$enterSection(level, pipeline, SectionPos.of(x, y, z), now);
                        ticket.residentSubLevels().add(ship);
                        registerTicket(ticket);
                        f.sections[index] = ticket;
                    }
                }
            }
            f.needsFill = !allFilled;
        }
        f.lastRefreshedTick = now;
        f.hasRefreshed = true;
    }

    public void update(ManagerAccess access, ServerLevel level, ServerSubLevelContainer container,
                       SubLevelPhysicsSystem system, PhysicsPipeline pipeline, double timeStep) {
        var physicsChunks = access.sablebettertps$physicsChunks();
        var forcedInhabitedChunks = access.sablebettertps$forcedInhabitedChunks();
        long now = level.getGameTime();
        beginTick();
        expire(level, container, pipeline, physicsChunks, now);
        var distance = level.getChunkSource().chunkMap.getDistanceManager();
        if (now >= Long.MIN_VALUE + 20L) {
            boolean hadForced = !forcedInhabitedChunks.isEmpty();
            access.sablebettertps$expireForcedInhabitedChunks(now, distance);
            if (hadForced) invalidateColumnCache();
        }
        if (DimensionPhysicsData.of(level).ignoreChunks()) {
            clearResidents();
            return;
        }
        var forced = container.collectForceLoadedSubLevels();
        boolean protectPlayers = SableConfig.SUB_LEVELS_WITH_PLAYERS_CANNOT_UNLOAD.getAsBoolean();
        var unloaded = new LongOpenHashSet();
        var box = new BoundingBox3d();
        var bounds = new BoundingBox3i();

        objects: for (var it = system.getArbitraryObjects().iterator(); it.hasNext();) {
            var object = it.next();
            object.getBoundingBox(box);
            box.expand(1.0, box);
            box.chunkBoundsFrom(bounds);
            for (int x = bounds.minX(); x <= bounds.maxX(); x++) {
                for (int z = bounds.minZ(); z <= bounds.maxZ(); z++) {
                    long key = ChunkPos.asLong(x, z);
                    if (!isColumnLoaded(level, x, z) || unloaded.contains(key)) {
                        object.onUnloaded(container.getHoldingChunkMap(), new ChunkPos(x, z));
                        unloaded.add(key);
                        it.remove();
                        continue objects;
                    }
                }
            }
            for (int x = bounds.minX(); x <= bounds.maxX(); x++) {
                for (int z = bounds.minZ(); z <= bounds.maxZ(); z++) {
                    for (int y = Math.max(level.getMinSection(), bounds.minY()); y <= bounds.maxY() && y < level.getMaxSection(); y++) {
                        SectionPos secPos = SectionPos.of(x, y, z);
                        boolean freshTicket = !physicsChunks.containsKey(secPos);
                        var ticket = access.sablebettertps$addTicket(level, pipeline, secPos, x, y, z,
                                level.getSectionIndexFromSectionY(y), now);
                        registerTicket(ticket);
                        if (freshTicket) invalidateColumn(x, z);
                    }
                }
            }
        }

        var predicted = new BoundingBox3d();
        var velocity = new Vector3d();
        // Moving one ship to holding can remove several dependencies from the live list.
        for (var ship : List.copyOf(container.getAllSubLevels())) {
            if (ship.isRemoved() || container.getSubLevel(ship.getUniqueId()) != ship) {
                onSubLevelRemoved(ship, SubLevelRemovalReason.UNLOADED);
                continue;
            }
            box.set(ship.boundingBox());
            if (ship.lastPose().position().distanceSquared(ship.logicalPose().position()) > 0.05 * 0.05) {
                system.getPipeline().getLinearVelocity(ship, velocity.zero());
                predicted.set(box).move(0, Mth.clamp(velocity.y * timeStep, -20.0, 20.0), 0);
                box.expandTo(predicted);
            }
            box.expand(1.0, box);
            box.chunkBoundsFrom(bounds);
            var missing = updateShip(access, level, distance, pipeline, ship, box, bounds,
                    forced.contains(ship), protectPlayers, unloaded, now);
            if (missing != null) {
                container.getHoldingChunkMap().moveToUnloaded(ship, missing);
                invalidateColumnCache();
                if (!ship.isRemoved() && container.getSubLevel(ship.getUniqueId()) == ship) {
                    retainProtectedShip(access, level, pipeline, ship, unloaded, now);
                }
            }
        }
    }

    public static void addTicketForSection(PhysicsTicketEngine residency,
                                           Map<SectionPos, PhysicsChunkTicket> physicsChunks,
                                           ServerLevel level, SectionPos pos) {
        var ticket = physicsChunks.get(pos);
        long now = level.getGameTime();
        if (ticket == null) {
            ticket = new PhysicsChunkTicket(pos, now, null);
            physicsChunks.put(pos, ticket);
        } else {
            ticket.setLastInhabitedTick(now);
        }
        if (residency != null) {
            residency.registerTicket(ticket);
        }
    }

    public static Iterable<SubLevel> queryIntersecting(Map<SectionPos, PhysicsChunkTicket> physicsChunks,
                                                       BoundingBox3dc box) {
        if (physicsChunks.isEmpty()) return List.of();
        var hits = new LinkedHashSet<SubLevel>();
        var bounds = box.chunkBoundsFrom();
        long dx = (long) bounds.maxX() - bounds.minX() + 1;
        long dy = (long) bounds.maxY() - bounds.minY() + 1;
        long dz = (long) bounds.maxZ() - bounds.minZ() + 1;
        int limit = physicsChunks.size();
        if (dx <= 0 || dy <= 0 || dz <= 0 || dx > limit || dy > limit || dz > limit || dx * dy * dz > limit) {
            for (var ticket : physicsChunks.values()) {
                var pos = ticket.pos();
                if (pos.x() < bounds.minX() || pos.x() > bounds.maxX() || pos.y() < bounds.minY()
                        || pos.y() > bounds.maxY() || pos.z() < bounds.minZ() || pos.z() > bounds.maxZ()
                        || ticket.residentSubLevels() == null) continue;
                for (var ship : ticket.residentSubLevels()) {
                    if (ship.boundingBox().intersects(box)) hits.add(ship);
                }
            }
            return hits;
        }
        for (int x = bounds.minX(); x <= bounds.maxX(); x++) {
            for (int z = bounds.minZ(); z <= bounds.maxZ(); z++) {
                for (int y = bounds.minY(); y <= bounds.maxY(); y++) {
                    var ticket = physicsChunks.get(SectionPos.of(x, y, z));
                    if (ticket == null || ticket.residentSubLevels() == null) continue;
                    for (var ship : ticket.residentSubLevels()) {
                        if (ship.boundingBox().intersects(box)) hits.add(ship);
                    }
                }
            }
        }
        return hits;
    }
}
