package com.moepus.sablebettertps.storage;

import dev.ryanhcode.sable.api.sublevel.*;
import dev.ryanhcode.sable.companion.math.*;
import dev.ryanhcode.sable.mixinterface.plot.SubLevelContainerHolder;
import dev.ryanhcode.sable.sublevel.storage.holding.*;
import dev.ryanhcode.sable.sublevel.storage.serialization.*;
import dev.ryanhcode.sable.util.SableNBTUtils;
import it.unimi.dsi.fastutil.longs.*;
import it.unimi.dsi.fastutil.objects.*;
import java.lang.reflect.*;
import java.nio.file.Path;
import java.util.*;
import net.minecraft.nbt.CompoundTag;
import net.minecraft.server.MinecraftServer;
import net.minecraft.server.level.*;
import net.minecraft.world.level.ChunkPos;
import net.minecraft.world.level.storage.DimensionDataStorage;

public final class HoldingFixture {
    public final Level level;
    public final ServerSubLevelContainer container;
    public final SubLevelHoldingChunkMap map;

    public HoldingFixture(Path dir, SubLevelStorage storage) throws Exception {
        level = bare(Level.class);
        level.cache = bare(Cache.class);
        level.cache.tickets = new HashSet<>();
        level.cache.saved = new DimensionDataStorage(dir.toFile(), null, null);
        container = new ServerSubLevelContainer(level, 2, 7, 0, 0);
        level.container = container;
        map = bare(IdleMap.class);
        for (Field field : SubLevelHoldingChunkMap.class.getDeclaredFields()) {
            if (Modifier.isStatic(field.getModifiers()) || field.getType().isPrimitive()) continue;
            Class<?> type = field.getType();
            Object value;
            if (type == HoldingMapEngine.class) continue;
            if (type == ServerLevel.class) value = level;
            else if (type == ServerSubLevelContainer.class) value = container;
            else if (type == SubLevelStorage.class) value = storage;
            else if (type == Object2ObjectMap.class) value = new Object2ObjectOpenHashMap<>();
            else if (type == Long2ObjectMap.class) value = new Long2ObjectOpenHashMap<>();
            else if (type == LongSet.class) value = new LongOpenHashSet();
            else if (Set.class.isAssignableFrom(type)) value = new ObjectOpenHashSet<>();
            else value = type.getConstructor().newInstance();
            field.setAccessible(true);
            field.set(map, value);
        }
        set(ServerSubLevelContainer.class, container, "holdingChunkMap", map);
    }

    public static <T> T bare(Class<T> type) {
        try {
            var unsafe = Class.forName("sun.misc.Unsafe");
            var field = unsafe.getDeclaredField("theUnsafe");
            field.setAccessible(true);
            return type.cast(unsafe.getMethod("allocateInstance", Class.class).invoke(field.get(null), type));
        } catch (ReflectiveOperationException ex) { throw new AssertionError(ex); }
    }

    public static void set(Class<?> owner, Object receiver, String name, Object value) throws Exception {
        var f = owner.getDeclaredField(name);
        f.setAccessible(true);
        f.set(receiver, value);
    }

    public static SubLevelData data(UUID id, List<UUID> deps) {
        var pose = new Pose3d();
        var tag = new CompoundTag();
        tag.putUUID("uuid", id);
        tag.put("pose", SableNBTUtils.writePose3d(pose));
        var bounds = new BoundingBox3d(1, 1, 1, 2, 2, 2);
        tag.put("world_bounds", SableNBTUtils.writeBoundingBox(bounds));
        var plot = new CompoundTag();
        plot.putInt("log_size", 7);
        plot.putInt("plot_x", 0);
        plot.putInt("plot_z", 0);
        plot.put("chunks", new CompoundTag());
        tag.put("plot", plot);
        return new SubLevelData(id, bounds, pose, deps, tag);
    }

    public static void stageIndex(SubLevelStorage storage, ChunkPos pos, GlobalSavedSubLevelPointer... pointers) {
        var chunk = new SubLevelHoldingChunk(pos);
        for (var p : pointers) chunk.getSubLevelPointers().add(p.local());
        org.junit.jupiter.api.Assertions.assertTrue(((CheckedSubLevelStorage) storage).sablebettertps$stageHoldingChunk(pos, chunk));
    }

    public SubLevelHoldingChunk chunk(ChunkPos pos, boolean create) throws Exception {
        var get = SubLevelHoldingChunkMap.class.getDeclaredMethod("getOrLoadHoldingChunk", ChunkPos.class, boolean.class);
        get.setAccessible(true);
        return (SubLevelHoldingChunk) get.invoke(map, pos, create);
    }

    public static final class Level extends ServerLevel implements SubLevelContainerHolder {
        Cache cache;
        MinecraftServer server;
        List<ServerPlayer> players;
        long tick;
        public ServerSubLevelContainer container;
        private Level() { super(null, null, null, null, null, null, null, false, 0, List.of(), false, null); }
        @Override public ServerSubLevelContainer sable$getPlotContainer() { return container; }
        @Override public ServerChunkCache getChunkSource() { return cache; }
        @Override public DimensionDataStorage getDataStorage() { return cache.saved; }
        @Override public MinecraftServer getServer() { return server; }
        public void setPlayers(List<ServerPlayer> players) { this.players = players; }
        @Override public List<ServerPlayer> players() { return players; }
        @Override public List<ServerPlayer> getPlayers(java.util.function.Predicate<? super ServerPlayer> filter) {
            return players.stream().filter(filter).toList();
        }
        @Override public long getGameTime() { return tick; }
    }

    static final class Cache extends ServerChunkCache {
        DimensionDataStorage saved;
        record Entry(TicketType<?> type, ChunkPos pos, int radius, Object key) {}
        Set<Entry> tickets;
        DistanceManager distanceManager;
        private Cache() { super(null, null, null, null, null, null, 0, 0, false, null, null, null); }
        @Override public DimensionDataStorage getDataStorage() { return saved; }
        @Override public <T> void addRegionTicket(TicketType<T> type, ChunkPos pos, int radius, T key) {
            if (distanceManager != null) distanceManager.addRegionTicket(type, pos, radius, key);
            org.junit.jupiter.api.Assertions.assertTrue(tickets.add(new Entry(type, pos, radius, key)));
        }
        @Override public <T> void removeRegionTicket(TicketType<T> type, ChunkPos pos, int radius, T key) {
            if (distanceManager != null) distanceManager.removeRegionTicket(type, pos, radius, key);
            org.junit.jupiter.api.Assertions.assertTrue(tickets.remove(new Entry(type, pos, radius, key)));
        }
    }

    public void tickHoldingChunks() {
        ((IdleMap) map).tickHoldingChunks();
    }

    private static final class IdleMap extends SubLevelHoldingChunkMap {
        private IdleMap() { super(null, null); }
        void tickHoldingChunks() { super.processChanges(); }
        @Override public void processChanges() {}
    }
}
