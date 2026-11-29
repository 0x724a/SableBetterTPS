// Formal-Spec: formal/SableBetterTpsVerify/PhysicsTicketDelta.lean sha256:064fbad25ae1f78c434a0b3d6370a6aaa2f45b53b35c03eeba9691e2ac97c343
package com.moepus.sablebettertps.mixin.ticket;

import com.moepus.sablebettertps.ticket.PhysicsTicketEngine;
import dev.ryanhcode.sable.api.physics.PhysicsPipeline;
import dev.ryanhcode.sable.api.sublevel.ServerSubLevelContainer;
import dev.ryanhcode.sable.companion.math.BoundingBox3dc;
import dev.ryanhcode.sable.sublevel.SubLevel;
import dev.ryanhcode.sable.sublevel.system.SubLevelPhysicsSystem;
import dev.ryanhcode.sable.sublevel.system.ticket.*;
import it.unimi.dsi.fastutil.longs.Long2ObjectMap;
import it.unimi.dsi.fastutil.objects.ObjectArraySet;
import java.util.Map;
import java.util.UUID;
import net.minecraft.core.SectionPos;
import net.minecraft.server.level.DistanceManager;
import net.minecraft.server.level.ServerLevel;
import net.minecraft.world.level.ChunkPos;
import net.minecraft.world.level.Level;
import org.spongepowered.asm.mixin.*;

@Mixin(value = PhysicsChunkTicketManager.class, priority = 900, remap = false)
abstract class PhysicsChunkTicketManagerMixin implements PhysicsTicketEngine.ManagerAccess {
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
        sablebettertps$residency.update(this, level, container, system, pipeline, timeStep);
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

    @Override public Map<SectionPos, PhysicsChunkTicket> sablebettertps$physicsChunks() { return physicsChunks; }
    @Override public Long2ObjectMap<ObjectArraySet<InhabitedChunkTicket>> sablebettertps$forcedInhabitedChunks() { return forcedInhabitedChunks; }
    @Override public void sablebettertps$expireForcedInhabitedChunks(long now, DistanceManager distance) { expireForcedInhabitedChunks(now, distance); }
    @Override public PhysicsChunkTicket sablebettertps$addTicket(Level level, PhysicsPipeline pipeline, SectionPos pos,
                                                                 int x, int y, int z, int index, long now) {
        return addTicket(level, pipeline, pos, x, y, z, index, now);
    }

    /**
     * @author MoePus
     * @reason Preserve existing resident sets when refreshing section tickets.
     */
    @Overwrite
    public void addTicketForSection(ServerLevel level, SectionPos pos) {
        PhysicsTicketEngine.addTicketForSection(sablebettertps$residency, physicsChunks, level, pos);
    }

    /**
     * @author MoePus
     * @reason Return deduplicated intersecting sub-levels from incremental section residency sets.
     */
    @Overwrite
    public Iterable<SubLevel> queryIntersecting(BoundingBox3dc box) {
        return PhysicsTicketEngine.queryIntersecting(physicsChunks, box);
    }
}
