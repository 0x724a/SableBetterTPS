// Formal-Spec: formal/SableBetterTpsVerify/PhysicsTicketDelta.lean sha256:064fbad25ae1f78c434a0b3d6370a6aaa2f45b53b35c03eeba9691e2ac97c343
package com.moepus.sablebettertps.mixin.ticket;

import com.moepus.sablebettertps.ticket.PhysicsTicketEngine;
import dev.ryanhcode.sable.SableConfig;
import dev.ryanhcode.sable.api.physics.PhysicsPipeline;
import dev.ryanhcode.sable.api.sublevel.ServerSubLevelContainer;
import dev.ryanhcode.sable.companion.math.*;
import dev.ryanhcode.sable.physics.config.dimension_physics.DimensionPhysicsData;
import dev.ryanhcode.sable.sublevel.SubLevel;
import dev.ryanhcode.sable.sublevel.storage.SubLevelRemovalReason;
import dev.ryanhcode.sable.sublevel.system.SubLevelPhysicsSystem;
import dev.ryanhcode.sable.sublevel.system.ticket.*;
import it.unimi.dsi.fastutil.longs.*;
import it.unimi.dsi.fastutil.objects.ObjectArraySet;
import java.util.*;
import net.minecraft.core.SectionPos;
import net.minecraft.server.level.*;
import net.minecraft.util.Mth;
import net.minecraft.world.level.*;
import org.joml.Vector3d;
import org.spongepowered.asm.mixin.*;

@Mixin(value = PhysicsChunkTicketManager.class, priority = 900, remap = false)
abstract class PhysicsChunkTicketManagerMixin implements PhysicsTicketEngine.Access {
    @Shadow @Final private Map<SectionPos, PhysicsChunkTicket> physicsChunks;
    @Shadow @Final private Long2ObjectMap<ObjectArraySet<InhabitedChunkTicket>> forcedInhabitedChunks;
    @Shadow protected abstract void expireForcedInhabitedChunks(long now, DistanceManager distance);
    @Shadow protected abstract void inhabitChunk(ServerLevel level, DistanceManager distance, UUID id, long now, long key, int x, int z);
    @Shadow protected abstract PhysicsChunkTicket addTicket(Level level, PhysicsPipeline pipeline, SectionPos pos,
                                                             int x, int y, int z, int index, long now);
    @Unique private PhysicsTicketEngine sablebettertps$residency;

    /**
     * @author MoePus
     * @reason Track incremental section residency and refresh stationary ship footprints without volume scans.
     */
    @Overwrite
    public void update(ServerLevel level, ServerSubLevelContainer container, SubLevelPhysicsSystem system,
                       PhysicsPipeline pipeline, double timeStep) {
        if (sablebettertps$residency == null) {
            sablebettertps$residency = new PhysicsTicketEngine();
            container.addObserver(sablebettertps$residency);
        }
        long now = level.getGameTime();
        sablebettertps$residency.beginTick();
        sablebettertps$residency.expire(level, container, pipeline, physicsChunks, now);
        var distance = level.getChunkSource().chunkMap.getDistanceManager();
        if (now >= Long.MIN_VALUE + 20L) {
            boolean hadForced = !forcedInhabitedChunks.isEmpty();
            expireForcedInhabitedChunks(now, distance);
            if (hadForced) sablebettertps$residency.invalidateColumnCache();
        }
        if (DimensionPhysicsData.of(level).ignoreChunks()) {
            sablebettertps$residency.clearResidents();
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
                    if (!sablebettertps$residency.isColumnLoaded(level, x, z) || unloaded.contains(key)) {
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
                        var ticket = addTicket(level, pipeline, secPos, x, y, z, level.getSectionIndexFromSectionY(y), now);
                        sablebettertps$residency.registerTicket(ticket);
                        if (freshTicket) sablebettertps$residency.invalidateColumn(x, z);
                    }
                }
            }
        }

        var predicted = new BoundingBox3d();
        var velocity = new Vector3d();
        // Moving one ship to holding can remove several dependencies from the live list.
        for (var ship : List.copyOf(container.getAllSubLevels())) {
            if (ship.isRemoved() || container.getSubLevel(ship.getUniqueId()) != ship) {
                sablebettertps$residency.onSubLevelRemoved(ship, SubLevelRemovalReason.UNLOADED);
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
            var missing = sablebettertps$residency.updateShip(this, level, distance, pipeline, ship, box, bounds,
                    forced.contains(ship), protectPlayers, unloaded, now);
            if (missing != null) {
                container.getHoldingChunkMap().moveToUnloaded(ship, missing);
                sablebettertps$residency.invalidateColumnCache();
                if (!ship.isRemoved() && container.getSubLevel(ship.getUniqueId()) == ship) {
                    sablebettertps$residency.retainProtectedShip(this, level, pipeline, ship, unloaded, now);
                }
            }
        }
    }

    @Override
    public PhysicsChunkTicket sablebettertps$enterSection(ServerLevel level, PhysicsPipeline pipeline, SectionPos pos, long now) {
        boolean freshTicket = !physicsChunks.containsKey(pos);
        var ticket = addTicket(level, pipeline, pos, pos.x(), pos.y(), pos.z(), level.getSectionIndexFromSectionY(pos.y()), now);
        if (freshTicket && sablebettertps$residency != null) {
            sablebettertps$residency.invalidateColumn(pos.x(), pos.z());
        }
        if (ticket.residentSubLevels() == null) {
            ticket = new PhysicsChunkTicket(pos, now, new ObjectArraySet<>());
            physicsChunks.put(pos, ticket);
        }
        return ticket;
    }

    @Override
    public InhabitedChunkTicket sablebettertps$inhabit(ServerLevel level, DistanceManager distance, UUID id, long now, int x, int z) {
        long key = ChunkPos.asLong(x, z);
        inhabitChunk(level, distance, id, now, key, x, z);
        if (sablebettertps$residency != null) {
            sablebettertps$residency.invalidateColumn(x, z);
        }
        var owner = new InhabitedChunkTicket(id, now, null);
        for (var held : forcedInhabitedChunks.get(key)) if (held.equals(owner)) return held;
        throw new IllegalStateException("Missing inhabited chunk ticket for " + id);
    }

    /**
     * @author MoePus
     * @reason Preserve existing resident sets when refreshing section tickets.
     */
    @Overwrite
    public void addTicketForSection(ServerLevel level, SectionPos pos) {
        var ticket = physicsChunks.get(pos);
        long now = level.getGameTime();
        if (ticket == null) {
            ticket = new PhysicsChunkTicket(pos, now, null);
            physicsChunks.put(pos, ticket);
        } else {
            ticket.setLastInhabitedTick(now);
        }
        if (sablebettertps$residency != null) {
            sablebettertps$residency.registerTicket(ticket);
        }
    }

    /**
     * @author MoePus
     * @reason Return deduplicated intersecting sub-levels from incremental section residency sets.
     */
    @Overwrite
    public Iterable<SubLevel> queryIntersecting(BoundingBox3dc box) {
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
