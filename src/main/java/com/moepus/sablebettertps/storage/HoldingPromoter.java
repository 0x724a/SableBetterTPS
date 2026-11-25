// Formal-Spec: formal/SableBetterTpsVerify/TwoPhaseStorage.lean sha256:2e776df03c02a85dcdde8f4a82556fa00770215f093e7ac86d5662f1953f4554
package com.moepus.sablebettertps.storage;

import com.moepus.sablebettertps.config.ConfigManager;
import com.moepus.sablebettertps.storage.SubLevelFootprintTicketTracker.Footprint;
import dev.ryanhcode.sable.Sable;
import dev.ryanhcode.sable.api.sublevel.ServerSubLevelContainer;
import dev.ryanhcode.sable.mixinterface.toast.SableToastableServer;
import dev.ryanhcode.sable.sublevel.ServerSubLevel;
import dev.ryanhcode.sable.sublevel.storage.*;
import dev.ryanhcode.sable.sublevel.storage.holding.GlobalSavedSubLevelPointer;
import dev.ryanhcode.sable.sublevel.system.ticket.PhysicsChunkTicketManager;
import it.unimi.dsi.fastutil.longs.Long2ByteOpenHashMap;
import it.unimi.dsi.fastutil.longs.LongOpenHashSet;
import it.unimi.dsi.fastutil.objects.Object2ObjectMap;
import it.unimi.dsi.fastutil.objects.ObjectArrayList;
import java.util.*;
import net.minecraft.core.BlockPos;
import net.minecraft.server.level.ServerLevel;
import net.minecraft.world.level.ChunkPos;

final class HoldingPromoter {
    private static final class ClosureSummary {
        final boolean blocked;
        final boolean ready;
        final UUID minKey;
        final int memberCount;
        final boolean nearPlayer;
        final boolean unloadedOverCap;
        final LongOpenHashSet unloadedChunks;
        final LongOpenHashSet smallAllChunks;
        final LongOpenHashSet loadedOutsideSim;

        ClosureSummary(boolean blocked, boolean ready, UUID minKey, int memberCount, boolean nearPlayer,
                       boolean unloadedOverCap, LongOpenHashSet unloadedChunks,
                       LongOpenHashSet smallAllChunks, LongOpenHashSet loadedOutsideSim) {
            this.blocked = blocked;
            this.ready = ready;
            this.minKey = minKey;
            this.memberCount = memberCount;
            this.nearPlayer = nearPlayer;
            this.unloadedOverCap = unloadedOverCap;
            this.unloadedChunks = unloadedChunks;
            this.smallAllChunks = smallAllChunks;
            this.loadedOutsideSim = loadedOutsideSim;
        }
    }

    private static final class TarjanFrame {
        final UUID id;
        final HoldingSubLevel held;
        final List<HoldingSubLevel> childHoldings;
        int nextChild;

        TarjanFrame(UUID id, HoldingSubLevel held, List<HoldingSubLevel> childHoldings) {
            this.id = id;
            this.held = held;
            this.childHoldings = childHoldings;
        }
    }

    private final ServerLevel level;
    private final ServerSubLevelContainer container;
    private final HoldingMapEngine engine;
    private final Map<UUID, ClosureSummary> passSummaries = new HashMap<>();
    private final Long2ByteOpenHashMap passColLoaded = new Long2ByteOpenHashMap();
    private List<ChunkPos> passPlayers = List.of();
    private int passSimDistance = 8;
    private boolean passPlayersResolved;
    private boolean inPass;

    HoldingPromoter(ServerLevel level, ServerSubLevelContainer container, HoldingMapEngine engine) {
        this.level = level;
        this.container = container;
        this.engine = engine;
    }

    void beginPass() {
        inPass = true;
        passSummaries.clear();
        passColLoaded.clear();
        passPlayers = List.of();
        passPlayersResolved = false;
    }

    void endPass() {
        inPass = false;
        passSummaries.clear();
        passColLoaded.clear();
        passPlayers = List.of();
        passPlayersResolved = false;
    }

    void invalidatePass() {
        if (inPass) {
            passSummaries.clear();
            passColLoaded.clear();
            passPlayersResolved = false;
        }
    }

    boolean isSettledUnready(UUID id) {
        if (!inPass) return false;
        var s = passSummaries.get(id);
        return s != null && s.blocked;
    }

    void promote(Collection<HoldingSubLevel> group) {
        if (group.isEmpty()) return;
        invalidatePass();
        record Registration(ServerSubLevel sub, int index, boolean occupied, GlobalSavedSubLevelPointer ticket) {}
        var loaded = new ArrayList<Registration>(group.size());
        for (var held : group) {
            var plot = held.data().fullTag().getCompound("plot");
            int index = container.getIndex(plot.getInt("plot_x"), plot.getInt("plot_z"));
            boolean occupied = index >= 0 && container.getOccupancy().get(index);
            var info = container.getAllTickets().get(held.data().uuid());
            var ticket = info == null ? null : info.getPointer();
            var result = SubLevelCodec.decodeAndInstantiate(level, held.data());
            engine.forget(held.data().uuid());
            if (result instanceof SubLevelCodec.Loaded success) {
                success.subLevel().setLastSerializationPointer(held.pointer());
                loaded.add(new Registration(success.subLevel(), index, occupied, ticket));
                continue;
            }
            for (var registration : loaded.reversed()) {
                container.removeSubLevel(registration.sub, SubLevelRemovalReason.UNLOADED);
                container.getOccupancy().set(registration.index, registration.occupied);
                SubLevelOccupancySavedData.getOrLoad(level).setDirty();
                var tickets = container.getAllTickets().get(registration.sub.getUniqueId());
                if (tickets != null) tickets.setPointer(registration.ticket);
            }
            for (var member : group) {
                var data = member.data();
                if (member == held && result == SubLevelCodec.Rejected.CONFIRMED_EMPTY) {
                    if (member.pointer() != null) engine.retire(data.uuid(), member.pointer());
                } else if (container.getSubLevel(data.uuid()) == null) {
                    var pos = data.getOriginLoadedChunk();
                    if (pos == null) {
                        var center = data.pose().position();
                        pos = new ChunkPos(BlockPos.containing(center.x, center.y, center.z));
                    }
                    engine.restoreQuarantined(pos, member);
                }
            }
            if (result == SubLevelCodec.Rejected.FAILED && level.getServer() instanceof SableToastableServer toastable) {
                toastable.sable$reportSubLevelLoadFailure(held.pointer());
            }
            return;
        }
    }

    void collectReady(Object2ObjectMap<UUID, HoldingSubLevel> entries, Set<UUID> visited,
                      Object2ObjectMap<UUID, HoldingSubLevel> ready) {
        visited.clear();
        for (var root : new ObjectArrayList<>(entries.values())) {
            var id = root.data().uuid();
            if (visited.contains(id) || !entries.containsKey(id)) continue;
            for (var held : takeGroup(entries, root, false, visited)) ready.put(held.data().uuid(), held);
        }
    }

    Collection<HoldingSubLevel> takeGroup(Object2ObjectMap<UUID, HoldingSubLevel> source, HoldingSubLevel root,
                                          boolean force, Set<UUID> visited) {
        UUID rootId = root.data().uuid();
        if (!force && inPass) {
            int cap = ConfigManager.get().dependencyTicketCap();
            var summary = passSummaries.get(rootId);
            if (summary == null) {
                summary = computePassSummaries(source, root, cap);
            }
            visited.add(rootId);
            if (summary.blocked) {
                return List.of();
            }
            if (!summary.ready) {
                refreshUnreadySummary(source, root, summary, cap);
                return List.of();
            }
        }
        var group = new LinkedHashMap<UUID, HoldingSubLevel>();
        var work = new ArrayDeque<HoldingSubLevel>();
        work.add(root);
        boolean ready = true;
        boolean unresolved = false;
        boolean quarantined = false;
        var footprints = new ArrayList<Footprint>();
        while (!work.isEmpty()) {
            var held = work.remove();
            var data = held.data();
            UUID curId = data.uuid();
            if (group.putIfAbsent(curId, held) != null) continue;
            visited.add(curId);
            if (!force && engine.isQuarantined(held)) {
                quarantined = true;
                ready = false;
            }
            var bounds = Footprint.of(data.bounds());
            footprints.add(bounds);
            if (!force && ready && !footprintLoaded(bounds)) ready = false;
            boolean changed = false;
            for (var it = data.dependencies().iterator(); it.hasNext();) {
                UUID id = it.next();
                if (container.getSubLevel(id) != null) continue;
                var dep = source.get(id);
                if (dep == null) dep = engine.findHolding(id);
                if (!id.equals(curId) && dep != null) {
                    work.add(dep);
                } else if (!id.equals(curId) && !engine.isKnownAbsent(id)) {
                    unresolved = true;
                } else {
                    Sable.LOGGER.warn("Removing stale dependency {} from sub-level {}", id, curId);
                    it.remove();
                    changed = true;
                }
            }
            if (changed) SubLevelCodec.putDependencies(data.fullTag(), data.dependencies());
        }
        if (quarantined || unresolved) {
            return List.of();
        }
        if (!ready) {
            var key = Collections.min(group.keySet());
            engine.refreshGroupTickets(key, footprints, ConfigManager.get().dependencyTicketCap());
            return List.of();
        }
        for (var entry : group.entrySet()) {
            engine.withdrawPromoted(source, entry.getKey(), entry.getValue());
        }
        return group.values();
    }

    private void ensurePassPlayers() {
        if (passPlayersResolved) return;
        passPlayersResolved = true;
        var rawPlayers = level.players();
        if (rawPlayers == null || rawPlayers.isEmpty()) {
            passPlayers = List.of();
            return;
        }
        var srv = level.getServer();
        passSimDistance = srv != null && srv.getPlayerList() != null ? srv.getPlayerList().getSimulationDistance() : 8;
        var active = new ArrayList<ChunkPos>(rawPlayers.size());
        for (var p : rawPlayers) {
            if (!p.isSpectator()) active.add(p.chunkPosition());
        }
        passPlayers = active;
    }

    private boolean isNearPassPlayer(Footprint fp) {
        ensurePassPlayers();
        if (passPlayers.isEmpty()) return false;
        for (var p : passPlayers) {
            if (fp.near(p, passSimDistance)) return true;
        }
        return false;
    }

    private void refreshUnreadySummary(Object2ObjectMap<UUID, HoldingSubLevel> source, HoldingSubLevel root,
                                       ClosureSummary summary, int cap) {
        if (cap <= 0) {
            engine.refreshGroupTickets(summary.minKey, List.of(Footprint.of(root.data().bounds())), cap);
            return;
        }
        if (!summary.nearPlayer) return;
        if (summary.unloadedOverCap) {
            engine.warnAndReleaseFootprintTickets(summary.minKey, cap + 1, summary.memberCount, cap);
            return;
        }
        if (summary.smallAllChunks != null) {
            engine.applyFootprintTargets(summary.minKey, summary.smallAllChunks);
            return;
        }
        if (!engine.hasActiveFootprintTickets(summary.minKey)) {
            engine.applyFootprintTargets(summary.minKey, summary.unloadedChunks);
            return;
        }
        if (summary.loadedOutsideSim != null) {
            var targets = new LongOpenHashSet(summary.unloadedChunks);
            var it = summary.loadedOutsideSim.iterator();
            while (it.hasNext()) {
                long key = it.nextLong();
                if (engine.isHeldFootprintTicket(summary.minKey, key)) {
                    targets.add(key);
                    if (targets.size() > cap) {
                        engine.warnAndReleaseFootprintTickets(summary.minKey, targets.size(), summary.memberCount, cap);
                        return;
                    }
                }
            }
            engine.applyFootprintTargets(summary.minKey, targets);
            return;
        }
        var footprints = new ArrayList<Footprint>();
        var seen = new HashSet<UUID>();
        var queue = new ArrayDeque<HoldingSubLevel>();
        queue.add(root);
        while (!queue.isEmpty()) {
            var held = queue.remove();
            if (!seen.add(held.data().uuid())) continue;
            footprints.add(Footprint.of(held.data().bounds()));
            for (var depId : held.data().dependencies()) {
                if (container.getSubLevel(depId) != null) continue;
                var dep = source.get(depId);
                if (dep == null) dep = engine.findHolding(depId);
                if (dep != null) queue.add(dep);
            }
        }
        engine.refreshGroupTickets(summary.minKey, footprints, cap);
    }

    private ClosureSummary computePassSummaries(Object2ObjectMap<UUID, HoldingSubLevel> source,
                                                HoldingSubLevel start, int cap) {
        var dfn = new HashMap<UUID, Integer>();
        var low = new HashMap<UUID, Integer>();
        var onStack = new HashSet<UUID>();
        var localUnresolved = new HashSet<UUID>();
        var tarjanStack = new ArrayDeque<HoldingSubLevel>();
        var callStack = new ArrayDeque<TarjanFrame>();
        var resolvedDeps = new HashMap<UUID, List<HoldingSubLevel>>();
        int nextIndex = 1;

        var rootFrame = openTarjanFrame(source, start, localUnresolved, resolvedDeps);
        dfn.put(rootFrame.id, nextIndex);
        low.put(rootFrame.id, nextIndex++);
        onStack.add(rootFrame.id);
        tarjanStack.push(start);
        callStack.push(rootFrame);

        while (!callStack.isEmpty()) {
            var top = callStack.peek();
            if (top.nextChild < top.childHoldings.size()) {
                var childHeld = top.childHoldings.get(top.nextChild++);
                UUID childId = childHeld.data().uuid();
                if (passSummaries.containsKey(childId)) {
                    continue;
                }
                Integer childDfn = dfn.get(childId);
                if (childDfn == null) {
                    var childFrame = openTarjanFrame(source, childHeld, localUnresolved, resolvedDeps);
                    dfn.put(childId, nextIndex);
                    low.put(childId, nextIndex++);
                    onStack.add(childId);
                    tarjanStack.push(childHeld);
                    callStack.push(childFrame);
                } else if (onStack.contains(childId)) {
                    low.put(top.id, Math.min(low.get(top.id), childDfn));
                }
                continue;
            }
            callStack.pop();
            if (!callStack.isEmpty()) {
                var parent = callStack.peek();
                low.put(parent.id, Math.min(low.get(parent.id), low.get(top.id)));
            }
            if (!low.get(top.id).equals(dfn.get(top.id))) {
                continue;
            }
            var component = new ArrayList<HoldingSubLevel>();
            var compIds = new HashSet<UUID>();
            while (true) {
                var member = tarjanStack.pop();
                UUID memberId = member.data().uuid();
                onStack.remove(memberId);
                component.add(member);
                compIds.add(memberId);
                if (memberId.equals(top.id)) break;
            }
            var summary = buildComponentSummary(component, compIds, localUnresolved, resolvedDeps, cap);
            for (var member : component) {
                passSummaries.put(member.data().uuid(), summary);
            }
        }
        return passSummaries.get(start.data().uuid());
    }

    private TarjanFrame openTarjanFrame(Object2ObjectMap<UUID, HoldingSubLevel> source, HoldingSubLevel held,
                                        Set<UUID> localUnresolved,
                                        Map<UUID, List<HoldingSubLevel>> resolvedDeps) {
        var data = held.data();
        UUID curId = data.uuid();
        var children = new ArrayList<HoldingSubLevel>(data.dependencies().size());
        boolean changed = false;
        for (var it = data.dependencies().iterator(); it.hasNext();) {
            UUID depId = it.next();
            if (container.getSubLevel(depId) != null) continue;
            var dep = source.get(depId);
            if (dep == null) dep = engine.findHolding(depId);
            if (!depId.equals(curId) && dep != null) {
                children.add(dep);
            } else if (!depId.equals(curId) && !engine.isKnownAbsent(depId)) {
                localUnresolved.add(curId);
            } else {
                Sable.LOGGER.warn("Removing stale dependency {} from sub-level {}", depId, curId);
                it.remove();
                changed = true;
            }
        }
        if (changed) SubLevelCodec.putDependencies(data.fullTag(), data.dependencies());
        resolvedDeps.put(curId, children);
        return new TarjanFrame(curId, held, children);
    }

    private ClosureSummary buildComponentSummary(List<HoldingSubLevel> component, Set<UUID> compIds,
                                                 Set<UUID> localUnresolved,
                                                 Map<UUID, List<HoldingSubLevel>> resolvedDeps, int cap) {
        boolean blocked = false;
        boolean allLoaded = true;
        boolean nearPlayer = false;
        UUID minKey = component.getFirst().data().uuid();
        int memberCount = component.size();
        var localFootprints = new Footprint[component.size()];
        var localLoaded = new boolean[component.size()];

        for (int i = 0; i < component.size(); i++) {
            var member = component.get(i);
            UUID id = member.data().uuid();
            if (id.compareTo(minKey) < 0) minKey = id;
            if (engine.isQuarantined(member) || localUnresolved.contains(id)) {
                blocked = true;
            }
            var fp = Footprint.of(member.data().bounds());
            localFootprints[i] = fp;
            if (!nearPlayer && isNearPassPlayer(fp)) nearPlayer = true;
            boolean loaded = !blocked && footprintLoaded(fp);
            localLoaded[i] = loaded;
            if (!loaded) allLoaded = false;
        }

        var childSummaries = new ArrayList<ClosureSummary>();
        var seenChild = new HashSet<ClosureSummary>();
        for (var member : component) {
            for (var dep : resolvedDeps.getOrDefault(member.data().uuid(), List.of())) {
                if (compIds.contains(dep.data().uuid())) continue;
                var cs = passSummaries.get(dep.data().uuid());
                if (cs != null && seenChild.add(cs)) {
                    childSummaries.add(cs);
                    if (cs.minKey.compareTo(minKey) < 0) minKey = cs.minKey;
                    memberCount = Math.min(1_000_000, memberCount + cs.memberCount);
                    if (cs.blocked) blocked = true;
                    if (!cs.ready) allLoaded = false;
                    if (cs.nearPlayer) nearPlayer = true;
                }
            }
        }

        if (blocked) {
            return new ClosureSummary(true, false, minKey, memberCount, false, false, null, null, null);
        }
        if (allLoaded) {
            return new ClosureSummary(false, true, minKey, memberCount, nearPlayer, false, null, null, null);
        }
        if (!nearPlayer || cap <= 0) {
            return new ClosureSummary(false, false, minKey, memberCount, nearPlayer, false, null, null, null);
        }

        int initCap = (int) Math.min((long) cap + 2L, 512L);
        var unloaded = new LongOpenHashSet(initCap);
        var smallAll = new LongOpenHashSet(initCap);
        var loadedOutSim = new LongOpenHashSet(initCap);

        for (var cs : childSummaries) {
            if (cs.unloadedOverCap) {
                return new ClosureSummary(false, false, minKey, memberCount, true, true, null, null, null);
            }
            if (cs.unloadedChunks != null) {
                unloaded.addAll(cs.unloadedChunks);
                if (unloaded.size() > cap) {
                    return new ClosureSummary(false, false, minKey, memberCount, true, true, null, null, null);
                }
            }
            if (smallAll != null) {
                if (cs.smallAllChunks == null) {
                    smallAll = null;
                } else {
                    smallAll.addAll(cs.smallAllChunks);
                    if (smallAll.size() > cap) smallAll = null;
                }
            }
            if (loadedOutSim != null) {
                if (cs.loadedOutsideSim == null) {
                    loadedOutSim = null;
                } else {
                    loadedOutSim.addAll(cs.loadedOutsideSim);
                    if (loadedOutSim.size() > cap) loadedOutSim = null;
                }
            }
        }

        ensurePassPlayers();
        for (int i = 0; i < localFootprints.length; i++) {
            var fp = localFootprints[i];
            long area = (fp.maxX() - fp.minX() + 1L) * (fp.maxZ() - fp.minZ() + 1L);
            if (smallAll != null && area > cap) smallAll = null;
            if (localLoaded[i] && smallAll == null && loadedOutSim == null) continue;
            for (int x = fp.minX(); x <= fp.maxX(); x++) {
                for (int z = fp.minZ(); z <= fp.maxZ(); z++) {
                    long key = ChunkPos.asLong(x, z);
                    boolean colLoaded = localLoaded[i] || isColumnLoaded(x, z);
                    if (!colLoaded) {
                        unloaded.add(key);
                        if (unloaded.size() > cap) {
                            return new ClosureSummary(false, false, minKey, memberCount, true, true, null, null, null);
                        }
                    } else if (loadedOutSim != null
                            && !SubLevelFootprintTicketTracker.isPlayerSimCovered(level, passPlayers, passSimDistance, x, z)) {
                        loadedOutSim.add(key);
                        if (loadedOutSim.size() > cap) loadedOutSim = null;
                    }
                    if (smallAll != null) {
                        smallAll.add(key);
                        if (smallAll.size() > cap) smallAll = null;
                    }
                }
            }
        }

        return new ClosureSummary(false, false, minKey, memberCount, true, false, unloaded, smallAll, loadedOutSim);
    }

    private boolean footprintLoaded(Footprint bounds) {
        for (int x = bounds.minX(); x <= bounds.maxX(); x++) {
            for (int z = bounds.minZ(); z <= bounds.maxZ(); z++) {
                if (!isColumnLoaded(x, z)) return false;
            }
        }
        return true;
    }

    private boolean isColumnLoaded(int x, int z) {
        if (!inPass) {
            return PhysicsChunkTicketManager.isChunkLoadedEnough(level, x, z);
        }
        long key = ChunkPos.asLong(x, z);
        byte cached = passColLoaded.get(key);
        if (cached != 0) return cached == 1;
        boolean loaded = PhysicsChunkTicketManager.isChunkLoadedEnough(level, x, z);
        passColLoaded.put(key, loaded ? (byte) 1 : (byte) 2);
        return loaded;
    }
}
