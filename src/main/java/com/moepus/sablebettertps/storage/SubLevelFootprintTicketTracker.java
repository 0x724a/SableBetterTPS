// Formal-Spec: formal/SableBetterTpsVerify/ChunkStatusAndTracking.lean sha256:91a3a9aaada3faf449fbf47d048cd4120afdb7fd4f429688933057941614fc0b
package com.moepus.sablebettertps.storage;

import com.mojang.logging.LogUtils;
import dev.ryanhcode.sable.companion.math.BoundingBox3dc;
import dev.ryanhcode.sable.sublevel.system.ticket.PhysicsChunkTicketManager;
import it.unimi.dsi.fastutil.longs.Long2LongOpenHashMap;
import it.unimi.dsi.fastutil.longs.LongOpenHashSet;
import java.util.*;
import net.minecraft.server.level.*;
import net.minecraft.util.Mth;
import net.minecraft.world.level.ChunkPos;

public final class SubLevelFootprintTicketTracker {
    public static final TicketType<UUID> FOOTPRINT_TICKET_TYPE =
            TicketType.create("sablebettertps_footprint", UUID::compareTo);

    public record Footprint(int minX, int minZ, int maxX, int maxZ) {
        public static Footprint of(BoundingBox3dc b) {
            return new Footprint(Mth.floor(b.minX() - 1) >> 4, Mth.floor(b.minZ() - 1) >> 4,
                    Mth.floor(b.maxX() + 1) >> 4, Mth.floor(b.maxZ() + 1) >> 4);
        }

        public Footprint union(Footprint other) {
            return new Footprint(Math.min(minX, other.minX), Math.min(minZ, other.minZ),
                    Math.max(maxX, other.maxX), Math.max(maxZ, other.maxZ));
        }

        boolean near(ChunkPos player, int distance) {
            long dx = Math.max((long) minX - player.x, (long) player.x - maxX);
            long dz = Math.max((long) minZ - player.z, (long) player.z - maxZ);
            return Math.max(dx, dz) <= Math.max(2, distance);
        }
    }

    private final Map<UUID, Long2LongOpenHashMap> active = new HashMap<>();
    private final Set<UUID> warnedOversizedIds = new HashSet<>();

    public static boolean isExpired(long lastTick, long now) {
        return now >= Long.MIN_VALUE + 21L && lastTick < now - 20L;
    }

    public void refresh(ServerLevel level, UUID id, Footprint bounds, int cap) {
        refreshGroup(level, id, List.of(bounds), cap);
    }

    public void refreshGroup(ServerLevel level, UUID id, List<Footprint> members, int cap) {
        if (cap <= 0) {
            releaseAll(level, id);
            return;
        }
        if (members.isEmpty()) return;
        int distance = level.getServer().getPlayerList().getSimulationDistance();
        var activePlayers = new ArrayList<ChunkPos>();
        boolean nearAny = false;
        for (var player : level.players()) {
            if (player.isSpectator()) continue;
            var pos = player.chunkPosition();
            activePlayers.add(pos);
            if (!nearAny) {
                for (var member : members) {
                    if (member.near(pos, distance)) {
                        nearAny = true;
                        break;
                    }
                }
            }
        }
        if (!nearAny) return;
        if (members.size() == 1) {
            var b = members.getFirst();
            long area = (b.maxX - b.minX + 1L) * (b.maxZ - b.minZ + 1L);
            if (area <= cap) {
                promoteRect(level, id, b, cap);
                return;
            }
        }
        promoteOverhang(level, id, members, cap, activePlayers, distance);
    }

    private void promoteRect(ServerLevel level, UUID id, Footprint bounds, int cap) {
        var chunks = active.computeIfAbsent(id, ignored -> {
            var times = new Long2LongOpenHashMap();
            times.defaultReturnValue(Long.MIN_VALUE);
            return times;
        });
        long tick = level.getGameTime();
        int r = radius();
        for (int x = bounds.minX; x <= bounds.maxX; x++) {
            for (int z = bounds.minZ; z <= bounds.maxZ; z++) {
                if (chunks.put(ChunkPos.asLong(x, z), tick) == Long.MIN_VALUE) {
                    level.getChunkSource().addRegionTicket(FOOTPRINT_TICKET_TYPE,
                            new ChunkPos(x, z), r, id);
                }
            }
        }
        if (chunks.size() > cap) {
            for (var it = chunks.long2LongEntrySet().fastIterator(); it.hasNext() && chunks.size() > cap;) {
                long key = it.next().getLongKey();
                int x = ChunkPos.getX(key), z = ChunkPos.getZ(key);
                if (x < bounds.minX || x > bounds.maxX || z < bounds.minZ || z > bounds.maxZ) {
                    level.getChunkSource().removeRegionTicket(FOOTPRINT_TICKET_TYPE,
                            new ChunkPos(key), r, id);
                    it.remove();
                }
            }
        }
    }

    boolean hasActive(UUID id) {
        return active.containsKey(id);
    }

    boolean isHeldBy(UUID id, long chunkKey) {
        var map = active.get(id);
        return map != null && map.containsKey(chunkKey);
    }

    void warnAndRelease(ServerLevel level, UUID id, int minUncovered, int memberCount, int cap) {
        if (warnedOversizedIds.add(id)) {
            LogUtils.getLogger().warn(
                    "Sub-level {} requires at least {} chunk tickets outside loaded chunks across {} footprint(s) (cap {}); increase dependencyTicketCap or force-load chunks to promote",
                    id, minUncovered, memberCount, cap);
        }
        releaseAll(level, id);
    }

    void applyTargets(ServerLevel level, UUID id, LongOpenHashSet targets) {
        if (targets.isEmpty() && !active.containsKey(id)) return;
        var chunks = active.computeIfAbsent(id, ignored -> {
            var times = new Long2LongOpenHashMap();
            times.defaultReturnValue(Long.MIN_VALUE);
            return times;
        });
        long tick = level.getGameTime();
        int r = radius();
        var addIt = targets.iterator();
        while (addIt.hasNext()) {
            long key = addIt.nextLong();
            if (chunks.put(key, tick) == Long.MIN_VALUE) {
                level.getChunkSource().addRegionTicket(FOOTPRINT_TICKET_TYPE,
                        new ChunkPos(key), r, id);
            }
        }
        for (var it = chunks.long2LongEntrySet().fastIterator(); it.hasNext();) {
            var entry = it.next();
            long key = entry.getLongKey();
            if (!targets.contains(key)) {
                level.getChunkSource().removeRegionTicket(FOOTPRINT_TICKET_TYPE,
                        new ChunkPos(key), r, id);
                it.remove();
            }
        }
        if (chunks.isEmpty()) active.remove(id);
    }

    private void promoteOverhang(ServerLevel level, UUID id, List<Footprint> members, int cap,
                                 List<ChunkPos> players, int distance) {
        var current = active.get(id);
        int initCap = (int) Math.min((long) cap + 2L, 512L);
        var uncovered = new LongOpenHashSet(initCap);
        boolean single = members.size() == 1;
        LongOpenHashSet coveredSmall = single ? null : new LongOpenHashSet(initCap);
        search:
        for (var b : members) {
            for (int x = b.minX; x <= b.maxX; x++) {
                for (int z = b.minZ; z <= b.maxZ; z++) {
                    long key = ChunkPos.asLong(x, z);
                    if (!single && (uncovered.contains(key) || coveredSmall != null && coveredSmall.contains(key))) {
                        continue;
                    }
                    boolean heldByUs = current != null && current.containsKey(key);
                    if (!externallyCovered(level, players, distance, heldByUs, x, z)) {
                        uncovered.add(key);
                        if (uncovered.size() > cap) break search;
                        if (coveredSmall != null && uncovered.size() + coveredSmall.size() > cap) {
                            coveredSmall = null;
                        }
                    } else if (coveredSmall != null) {
                        coveredSmall.add(key);
                        if (uncovered.size() + coveredSmall.size() > cap) {
                            coveredSmall = null;
                        }
                    }
                }
            }
        }
        if (uncovered.size() > cap) {
            warnAndRelease(level, id, uncovered.size(), members.size(), cap);
            return;
        }
        if (coveredSmall != null) {
            uncovered.addAll(coveredSmall);
        }
        applyTargets(level, id, uncovered);
    }

    static boolean isPlayerSimCovered(ServerLevel level, List<ChunkPos> players, int distance, int x, int z) {
        var source = level.getChunkSource();
        if (source == null || source.chunkMap == null) return false;
        for (var p : players) {
            if (Math.max(Math.abs(x - p.x), Math.abs(z - p.z)) < distance
                    && PhysicsChunkTicketManager.isChunkLoadedEnough(level, p.x, p.z)) {
                return true;
            }
        }
        return false;
    }

    private static boolean externallyCovered(ServerLevel level, List<ChunkPos> players, int distance,
                                             boolean heldByUs, int x, int z) {
        var source = level.getChunkSource();
        if (source == null || source.chunkMap == null) return false;
        if (!heldByUs) return PhysicsChunkTicketManager.isChunkLoadedEnough(level, x, z);
        return isPlayerSimCovered(level, players, distance, x, z);
    }

    private void releaseAll(ServerLevel level, UUID id) {
        var chunks = active.remove(id);
        if (chunks == null) return;
        int r = radius();
        for (var it = chunks.long2LongEntrySet().fastIterator(); it.hasNext();) {
            level.getChunkSource().removeRegionTicket(FOOTPRINT_TICKET_TYPE,
                    new ChunkPos(it.next().getLongKey()), r, id);
        }
    }

    private static int radius() {
        return ChunkLevel.byStatus(FullChunkStatus.FULL) - ChunkLevel.byStatus(FullChunkStatus.ENTITY_TICKING);
    }

    public void expire(ServerLevel level, UUID deleted, boolean closing) {
        if (active.isEmpty() && deleted == null && !closing) return;
        long tick = level.getGameTime();
        int r = radius();
        active.entrySet().removeIf(entry -> {
            var id = entry.getKey();
            var chunks = entry.getValue();
            for (var it = chunks.long2LongEntrySet().fastIterator(); it.hasNext();) {
                var ticket = it.next();
                if (closing || id.equals(deleted) || isExpired(ticket.getLongValue(), tick)) {
                    level.getChunkSource().removeRegionTicket(FOOTPRINT_TICKET_TYPE,
                            new ChunkPos(ticket.getLongKey()), r, id);
                    it.remove();
                }
            }
            return chunks.isEmpty();
        });
        if (deleted != null) warnedOversizedIds.remove(deleted);
        if (closing) warnedOversizedIds.clear();
    }
}
