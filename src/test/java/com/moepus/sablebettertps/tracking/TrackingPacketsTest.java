package com.moepus.sablebettertps.tracking;

import com.moepus.sablebettertps.rapier.RapierRuntimeTest;
import com.moepus.sablebettertps.storage.HoldingFixture;
import com.moepus.sablebettertps.storage.WovenClasses;
import dev.ryanhcode.sable.SableConfig;
import dev.ryanhcode.sable.api.sublevel.*;
import dev.ryanhcode.sable.companion.math.*;
import dev.ryanhcode.sable.mixinterface.udp.ServerConnectionListenerExtension;
import dev.ryanhcode.sable.network.packets.*;
import dev.ryanhcode.sable.network.packets.tcp.*;
import dev.ryanhcode.sable.network.udp.*;
import dev.ryanhcode.sable.sublevel.*;
import dev.ryanhcode.sable.sublevel.plot.*;
import dev.ryanhcode.sable.sublevel.system.SubLevelTrackingSystem;
import foundry.veil.api.network.VeilPacketManager;
import io.netty.channel.Channel;
import java.nio.file.Path;
import java.util.*;
import net.minecraft.network.protocol.Packet;
import net.minecraft.network.protocol.common.ClientboundCustomPayloadPacket;
import net.minecraft.network.protocol.game.ClientboundBundlePacket;
import net.minecraft.server.*;
import net.minecraft.server.dedicated.DedicatedServer;
import net.minecraft.server.level.*;
import net.minecraft.server.network.*;
import net.minecraft.world.entity.Entity;
import net.minecraft.world.level.ChunkPos;
import net.minecraft.world.phys.Vec3;
import org.joml.Vector3d;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import static org.junit.jupiter.api.Assertions.*;

class TrackingPacketsTest {
    @Test void emitsOneOrderedSnapshotPerPlayerAndTick(@TempDir Path dir) throws Throwable {
        WovenClasses.run(getClass(), "tracking", dir);
    }

    private static final class Players extends ServerConnectionListener implements ServerConnectionListenerExtension {
        Udp udp;
        Players() { super(null); }
        public void sable$setupUDPServer(Channel channel) {}
        public SableUDPServer sable$getServer() { return udp; }
    }

    private static final class Client extends ServerGamePacketListenerImpl {
        final List<Packet<?>> sent = new ArrayList<>();
        Client() { super(null, null, null, null); }
        @Override public void send(Packet<?> packet) { sent.add(packet); }
    }

    private static final class Udp extends SableUDPServer {
        List<SableUDPPacket> sent;
        Udp() { super(null, null); }
        @Override public boolean isConnectedTo(ServerPlayer player) { return true; }
        @Override public boolean sendUDPPacket(ServerPlayer player, SableUDPPacket packet, boolean flush) {
            assertTrue(flush);
            sent.add(packet);
            return true;
        }
    }

    private static final class Container extends ServerSubLevelContainer {
        final List<ServerSubLevel> ships = new ArrayList<>();
        int scans;
        Container(ServerLevel level) { super(level, 5, 2, 0, 0); }
        @Override public ServerSubLevel getSubLevel(UUID id) {
            return ships.stream().filter(s -> id.equals(s.getUniqueId())).findFirst().orElse(null);
        }
        @Override public List<ServerSubLevel> getAllSubLevels() { scans++; return ships; }
    }

    private static ServerSubLevel ship(ServerLevel level, int x) throws Exception {
        var ship = HoldingFixture.bare(ServerSubLevel.class);
        var plot = HoldingFixture.bare(ServerLevelPlot.class);
        HoldingFixture.set(LevelPlot.class, plot, "plotPos", new ChunkPos(x, 0));
        HoldingFixture.set(LevelPlot.class, plot, "loadedChunks", List.of());
        HoldingFixture.set(SubLevel.class, ship, "plot", plot);
        HoldingFixture.set(SubLevel.class, ship, "level", level);
        HoldingFixture.set(SubLevel.class, ship, "pose", new Pose3d());
        HoldingFixture.set(SubLevel.class, ship, "lastPose", new Pose3d());
        HoldingFixture.set(ServerSubLevel.class, ship, "lastNetworkedPose", new Pose3d());
        HoldingFixture.set(ServerSubLevel.class, ship, "lastNetworkedBoundingBox", new BoundingBox3i());
        HoldingFixture.set(ServerSubLevel.class, ship, "trackingPlayers", new HashSet<UUID>());
        HoldingFixture.set(ServerSubLevel.class, ship, "latestLinearVelocity", new Vector3d(x, 0, 0));
        HoldingFixture.set(ServerSubLevel.class, ship, "latestAngularVelocity", new Vector3d());
        plot.setBoundingBox(new BoundingBox3i(0, 0, 0, 3, 3, 3));
        ship.logicalPose().position().x = x + 1;
        ship.setUniqueId(UUID.randomUUID());
        return ship;
    }

    static void tracking(Path dir) throws Exception {
        var node = WovenClasses.bytecode(SubLevelTrackingSystem.class);
        RapierRuntimeTest.assertCall(node, "tick", VeilPacketManager.class, "player",
                "(Lnet/minecraft/server/level/ServerPlayer;)Lfoundry/veil/api/network/VeilPacketManager$PacketSink;");
        var fixture = fixture();
        var level = fixture.level;
        var container = fixture.container;
        var connections = fixture.connections;
        var player = fixture.player;
        var client = fixture.client;
        var system = fixture.system;
        var pluginTicks = new ArrayList<Integer>();
        var needed = new HashSet<UUID>();
        system.addTrackingPlugin(new SubLevelTrackingPlugin() {
            @Override public Iterable<UUID> neededPlayers() { return needed; }
            @Override public void sendTrackingData(int tick) { pluginTicks.add(tick); }
        });

        for (int i = 0; i < 17; i++) {
            var ship = ship(level, i);
            container.ships.add(ship);
            ship.getTrackingPlayers().add(player.getUUID());
            if (i == 0) {
                ship.getTrackingPlayers().add(UUID.randomUUID());
                system.onSubLevelAdded(ship);
            }
        }
        system.tick(container);
        assertEquals(1, container.scans);
        assertEquals(Set.of(player.getUUID()), container.ships.getFirst().getTrackingPlayers());
        assertEquals(20, client.sent.size()); // full sync, seventeen bounds, two movement bundles
        var first = snapshot(client.sent.get(18));
        assertEquals(16, first.entries().size());
        assertEquals(1, snapshot(client.sent.get(19)).entries().size());
        client.sent.clear();

        connections.udp = HoldingFixture.bare(Udp.class);
        connections.udp.sent = new ArrayList<>();
        for (var ship : container.ships) ship.logicalPose().position().x += 5;
        system.tick(container);
        assertTrue(client.sent.isEmpty());
        var udp = connections.udp.sent;
        assertEquals(3, udp.size());
        assertInstanceOf(ClientboundSableSnapshotInfoDualPacket.class, udp.getFirst());
        assertEquals(16, ((ClientboundSableSnapshotDualPacket) udp.get(1)).entries().size());
        assertEquals(1, ((ClientboundSableSnapshotDualPacket) udp.get(2)).entries().size());
        assertEquals(1.0, first.entries().getFirst().pose().position().x);
        udp.clear();

        system.tick(container);
        assertEquals(17, client.sent.size());
        assertTrue(client.sent.stream().allMatch(p -> ((ClientboundCustomPayloadPacket) p).payload() instanceof ClientboundStopMovingSubLevelPacket));
        assertEquals(1, udp.size());
        client.sent.clear();
        udp.clear();
        needed.add(player.getUUID());
        system.tick(container);
        assertInfo(client.sent.removeFirst(), false);
        needed.clear();
        system.tick(container);
        assertInfo(client.sent.removeFirst(), true);
        system.tick(container);
        assertTrue(client.sent.isEmpty());
        assertEquals(List.of(0, 1, 2, 3, 4, 5), pluginTicks);
        assertEquals(6, system.getInterpolationTick());
        assertEquals(6, container.scans);

        HoldingFixture.set(Entity.class, player, "level", HoldingFixture.bare(HoldingFixture.Level.class));
        system.onSubLevelAdded(container.ships.getFirst());
        system.tick(container);
        assertTrue(container.ships.stream().allMatch(ship -> ship.getTrackingPlayers().isEmpty()));
        assertTrue(client.sent.isEmpty());
    }

    @Test void releasesOversizedIdleBuffers() {
        var updates = new PlayerUpdates();
        updates.moves.ensureCapacity(4096);
        updates.stops.ensureCapacity(4096);
        updates.clear();
        assertTrue(((Object[]) updates.moves.elements()).length <= 256);
        assertTrue(updates.stops.elements().length <= 256);
    }

    private record Fixture(HoldingFixture.Level level, Container container, Players connections, ServerPlayer player,
                           Client client, SubLevelTrackingSystem system) {}

    private static Fixture fixture() throws Exception {
        var level = HoldingFixture.bare(HoldingFixture.Level.class);
        var container = new Container(level);
        level.container = container;
        var server = HoldingFixture.bare(DedicatedServer.class);
        var connections = new Players();
        HoldingFixture.set(MinecraftServer.class, server, "connection", connections);
        HoldingFixture.set(MinecraftServer.class, server, "tickRateManager", new ServerTickRateManager(server));
        HoldingFixture.set(HoldingFixture.Level.class, level, "server", server);
        var player = HoldingFixture.bare(ServerPlayer.class);
        var client = HoldingFixture.bare(Client.class);
        HoldingFixture.set(Client.class, client, "sent", new ArrayList<>());
        player.connection = client;
        HoldingFixture.set(Entity.class, player, "level", level);
        HoldingFixture.set(Entity.class, player, "position", Vec3.ZERO);
        player.setUUID(UUID.randomUUID());
        var players = new ArrayList<>(List.of(player));
        HoldingFixture.set(HoldingFixture.Level.class, level, "players", players);
        var system = new SubLevelTrackingSystem(level);
        container.takeTrackingSystem(system);
        HoldingFixture.set(net.neoforged.neoforge.common.ModConfigSpec.ConfigValue.class,
                SableConfig.SUB_LEVEL_TRACKING_RANGE, "cachedValue", 128.0);
        return new Fixture(level, container, connections, player, client, system);
    }

    @Test void preservesSeventeenPlotsWhenTravelIsVetoed(@TempDir Path dir) throws Throwable {
        WovenClasses.run(getClass(), "travel", dir);
    }

    static void travel(Path dir) throws Exception {
        var f = fixture();
        var target = HoldingFixture.bare(HoldingFixture.Level.class);
        var oldWorld = net.minecraft.world.level.Level.OVERWORLD;
        var newWorld = net.minecraft.world.level.Level.NETHER;
        HoldingFixture.set(net.minecraft.world.level.Level.class, f.level, "dimension", oldWorld);
        HoldingFixture.set(net.minecraft.world.level.Level.class, target, "dimension", newWorld);
        HoldingFixture.set(HoldingFixture.Level.class, target, "server", f.level.getServer());
        HoldingFixture.set(MinecraftServer.class, f.level.getServer(), "levels", Map.of(oldWorld, f.level, newWorld, target));
        var transition = new net.minecraft.world.level.portal.DimensionTransition(target, Vec3.ZERO, Vec3.ZERO,
                0, 0, player -> {});
        for (int i = 0; i < 17; i++) f.container.ships.add(ship(f.level, i));
        f.system.tick(f.container);
        assertEquals(17, f.container.ships.stream().filter(s -> s.getTrackingPlayers().contains(f.player.getUUID())).count());
        int firstBounds = 0;
        while (firstBounds < f.client.sent.size() && f.client.sent.get(firstBounds) instanceof ClientboundBundlePacket)
            firstBounds++;
        assertEquals(17, firstBounds);
        f.client.sent.clear();

        var method = WovenClasses.bytecode(ServerPlayer.class).methods.stream().filter(m -> m.name.equals("changeDimension")
                && m.desc.endsWith(")Lnet/minecraft/world/entity/Entity;")).findFirst().orElseThrow();
        var calls = Arrays.stream(method.instructions.toArray()).filter(i -> i instanceof org.objectweb.asm.tree.MethodInsnNode)
                .map(i -> ((org.objectweb.asm.tree.MethodInsnNode) i).name).toList();
        int purge = java.util.stream.IntStream.range(0, calls.size()).filter(i -> calls.get(i).contains("purgeDepartingPlayer"))
                .findFirst().orElseThrow();
        assertTrue(calls.indexOf("onTravelToDimension") >= 0 && calls.indexOf("isRemoved") > calls.indexOf("onTravelToDimension"));
        assertTrue(purge > calls.indexOf("isRemoved"));
        assertEquals("removePlayerImmediately", calls.get(purge + 1));

        java.util.function.Consumer<net.neoforged.neoforge.event.entity.EntityTravelToDimensionEvent> veto =
                event -> event.setCanceled(true);
        var bus = net.neoforged.neoforge.common.NeoForge.EVENT_BUS;
        var shutdown = bus.getClass().getDeclaredField("shutdown");
        shutdown.setAccessible(true);
        boolean wasShutdown = shutdown.getBoolean(bus);
        bus.start();
        bus.addListener(net.neoforged.neoforge.event.entity.EntityTravelToDimensionEvent.class, veto);
        try { assertNull(f.player.changeDimension(transition)); }
        finally {
            bus.unregister(veto);
            shutdown.setBoolean(bus, wasShutdown);
        }
        f.system.tick(f.container);
        assertTrue(f.client.sent.stream().noneMatch(ClientboundBundlePacket.class::isInstance));
        assertTrue(f.container.ships.stream().allMatch(s -> s.getTrackingPlayers().contains(f.player.getUUID())));
        f.client.sent.clear();

        var updating = SubLevelTrackingSystem.class.getDeclaredField("currentlyUpdatingPlayers");
        updating.setAccessible(true);
        var ids = (Set<?>) updating.get(f.system);
        assertTrue(ids.contains(f.player.getUUID()));
        assertSame(f.player, PlayerTrackingPurger.playerInLevel(f.player, f.level));
        assertNull(PlayerTrackingPurger.playerInLevel(f.player, target));
        assertNull(PlayerTrackingPurger.playerInLevel(null, f.level));
        var queued = ship(f.level, 18);
        queued.getTrackingPlayers().add(f.player.getUUID());
        f.system.onSubLevelAdded(queued);
        HoldingFixture.set(Entity.class, f.player, "level", target);
        TrackingSyncEventHandler.changedDimension(new net.neoforged.neoforge.event.entity.player.PlayerEvent.PlayerChangedDimensionEvent(
                f.player, oldWorld, newWorld));
        assertFalse(ids.contains(f.player.getUUID()));
        assertTrue(queued.getTrackingPlayers().isEmpty());
        assertTrue(f.container.ships.stream().allMatch(s -> s.getTrackingPlayers().isEmpty()));
        f.system.tick(f.container);
        assertTrue(f.client.sent.isEmpty());
    }

    @Test void excludesShipsRemovedByTrackingPlugins(@TempDir Path dir) throws Throwable {
        WovenClasses.run(getClass(), "pluginRemoval", dir);
    }

    static void pluginRemoval(Path dir) throws Exception {
        var f = fixture();
        var removed = ship(f.level, 0);
        var other = ship(f.level, 1);
        f.container.ships.addAll(List.of(removed, other));
        f.system.addTrackingPlugin(new SubLevelTrackingPlugin() {
            public Iterable<UUID> neededPlayers() { return List.of(); }
            public void sendTrackingData(int tick) { removed.markRemoved(); }
        });
        f.system.tick(f.container);
        var entries = snapshot(f.client.sent.getLast()).entries();
        assertEquals(1, entries.size());
        assertEquals(other.logicalPose().position(), entries.getFirst().pose().position());
    }

    @Test void isolatesPluginMutationsSoleRemovalNewShipSyncAndNestedTicks(@TempDir Path dir) throws Throwable {
        WovenClasses.run(getClass(), "edgeCases", dir);
    }

    static void edgeCases(Path dir) throws Exception {
        // 1. Player already in currentlyUpdatingPlayers for ship A immediately receives full sync on entering ship B.
        var f = fixture();
        var shipA = ship(f.level, 0);
        f.container.ships.add(shipA);
        f.system.tick(f.container);
        var updatingField = SubLevelTrackingSystem.class.getDeclaredField("currentlyUpdatingPlayers");
        updatingField.setAccessible(true);
        var updating = (Set<?>) updatingField.get(f.system);
        assertTrue(updating.contains(f.player.getUUID()));
        f.client.sent.clear();
        shipA.logicalPose().position().x += 2;
        var shipB = ship(f.level, 1);
        f.container.ships.add(shipB);
        f.system.tick(f.container);
        assertTrue(shipB.getTrackingPlayers().contains(f.player.getUUID()));
        assertTrue(f.client.sent.stream().anyMatch(ClientboundBundlePacket.class::isInstance));
        f.client.sent.clear();

        // 2. Plugin mutating logicalPose during sendTrackingData does not flip pre-classified STOP into MOVE.
        var f2 = fixture();
        var stopping = ship(f2.level, 0);
        stopping.getTrackingPlayers().add(f2.player.getUUID());
        stopping.lastNetworkedPose().set(stopping.logicalPose());
        stopping.lastNetworkedBoundingBox().set(stopping.getPlot().getBoundingBox());
        stopping.setLastNetworkedStopped(false);
        f2.container.ships.add(stopping);
        f2.system.addTrackingPlugin(new SubLevelTrackingPlugin() {
            @Override public Iterable<UUID> neededPlayers() { return List.of(); }
            @Override public void sendTrackingData(int tick) { stopping.logicalPose().position().x += 10; }
        });
        f2.system.tick(f2.container);
        assertEquals(1, f2.client.sent.size());
        assertInstanceOf(ClientboundStopMovingSubLevelPacket.class,
                ((ClientboundCustomPayloadPacket) f2.client.sent.getFirst()).payload());

        // 3. Plugin removing the sole changed ship for an already-updating player sends stop SnapshotInfo and clears updating.
        var f3 = fixture();
        var sole = ship(f3.level, 0);
        sole.getTrackingPlayers().add(f3.player.getUUID());
        sole.lastNetworkedBoundingBox().set(sole.getPlot().getBoundingBox());
        f3.container.ships.add(sole);
        @SuppressWarnings("unchecked")
        var updating3 = (Set<UUID>) updatingField.get(f3.system);
        updating3.add(f3.player.getUUID());
        f3.system.addTrackingPlugin(new SubLevelTrackingPlugin() {
            @Override public Iterable<UUID> neededPlayers() { return List.of(); }
            @Override public void sendTrackingData(int tick) { sole.markRemoved(); }
        });
        f3.system.tick(f3.container);
        assertEquals(1, f3.client.sent.size());
        assertInfo(f3.client.sent.getFirst(), true);
        assertFalse(updating3.contains(f3.player.getUUID()));

        // 4. Re-entrant tick inside neededPlayers() preserves outer player frame without NPE.
        var f4 = fixture();
        var moving = ship(f4.level, 0);
        moving.getTrackingPlayers().add(f4.player.getUUID());
        moving.lastNetworkedBoundingBox().set(moving.getPlot().getBoundingBox());
        f4.container.ships.add(moving);
        var entered = new boolean[]{false};
        f4.system.addTrackingPlugin(new SubLevelTrackingPlugin() {
            @Override public Iterable<UUID> neededPlayers() {
                if (!entered[0]) {
                    entered[0] = true;
                    f4.system.tick(f4.container);
                }
                return List.of();
            }
            @Override public void sendTrackingData(int tick) {}
        });
        assertDoesNotThrow(() -> f4.system.tick(f4.container));

        // 5. Re-entrant tick inside sendTrackingData(0) emits distinct consecutive tick IDs [0, 1] then [2]
        //    AND delivers SnapshotInfo / Snapshot packets on the wire in strictly monotonic [0, 1, 2] order!
        var f5 = fixture();
        var reentrantTicks = new ArrayList<Integer>();
        var reenteredSend = new boolean[]{false};
        var f5Needed = new HashSet<UUID>(Set.of(f5.player.getUUID()));
        f5.system.addTrackingPlugin(new SubLevelTrackingPlugin() {
            @Override public Iterable<UUID> neededPlayers() { return f5Needed; }
            @Override public void sendTrackingData(int tick) {
                reentrantTicks.add(tick);
                if (!reenteredSend[0]) {
                    reenteredSend[0] = true;
                    f5Needed.clear();
                    f5.system.tick(f5.container);
                }
            }
        });
        f5.system.tick(f5.container);
        assertEquals(2, f5.client.sent.size());
        assertEquals(0, infoTick(f5.client.sent.get(0)));
        assertInfo(f5.client.sent.get(0), false);
        assertEquals(1, infoTick(f5.client.sent.get(1)));
        assertInfo(f5.client.sent.get(1), true);
        f5.client.sent.clear();
        f5Needed.add(f5.player.getUUID());
        f5.system.tick(f5.container);
        assertEquals(List.of(0, 1, 2), reentrantTicks);
        assertEquals(3, f5.system.getInterpolationTick());
        assertEquals(2, infoTick(f5.client.sent.getFirst()));

        // Re-entrant tick with moving ship also delivers movement + stop in [0, 1] wire order
        var f5Move = fixture();
        var moveShip = ship(f5Move.level, 0);
        moveShip.getTrackingPlayers().add(f5Move.player.getUUID());
        moveShip.lastNetworkedBoundingBox().set(moveShip.getPlot().getBoundingBox());
        f5Move.container.ships.add(moveShip);
        var reenteredMove = new boolean[]{false};
        f5Move.system.addTrackingPlugin(new SubLevelTrackingPlugin() {
            @Override public Iterable<UUID> neededPlayers() { return List.of(); }
            @Override public void sendTrackingData(int tick) {
                if (!reenteredMove[0]) {
                    reenteredMove[0] = true;
                    moveShip.logicalPose().position().x += 3;
                    f5Move.system.tick(f5Move.container);
                }
            }
        });
        f5Move.system.tick(f5Move.container);
        assertEquals(2, f5Move.client.sent.size());
        assertEquals(0, snapshotTick(f5Move.client.sent.get(0)));
        assertEquals(1, snapshotTick(f5Move.client.sent.get(1)));

        // 6. Zero-recipient moving ships advance network pose and stopped flag without building snapshot packets.
        var f6 = fixture();
        f6.level.setPlayers(List.of());
        var emptyAudienceShip = ship(f6.level, 4);
        f6.container.ships.add(emptyAudienceShip);
        f6.system.tick(f6.container);
        assertEquals(emptyAudienceShip.logicalPose().position().x, emptyAudienceShip.lastNetworkedPose().position().x);
        assertFalse(emptyAudienceShip.getLastNetworkedStopped());
        f6.system.tick(f6.container);
        assertTrue(emptyAudienceShip.getLastNetworkedStopped());
        assertTrue(f6.client.sent.isEmpty());
    }

    private static ClientboundSableSnapshotDualPacket snapshot(Packet<?> packet) {
        var payloads = ((ClientboundBundlePacket) packet).subPackets().iterator();
        assertInfo(payloads.next(), false);
        var snapshot = assertInstanceOf(ClientboundSableSnapshotDualPacket.class,
                ((ClientboundCustomPayloadPacket) payloads.next()).payload());
        assertFalse(payloads.hasNext());
        return snapshot;
    }

    private static int snapshotTick(Packet<?> packet) {
        var payloads = ((ClientboundBundlePacket) packet).subPackets().iterator();
        return infoTick(payloads.next());
    }

    private static int infoTick(Packet<?> packet) {
        var info = assertInstanceOf(ClientboundSableSnapshotInfoDualPacket.class, ((ClientboundCustomPayloadPacket) packet).payload());
        var buf = new net.minecraft.network.FriendlyByteBuf(io.netty.buffer.Unpooled.buffer());
        try {
            info.encode(buf);
            buf.readInt();
            return buf.readInt();
        } finally {
            buf.release();
        }
    }

    private static void assertInfo(Packet<?> packet, boolean stopped) {
        var info = assertInstanceOf(ClientboundSableSnapshotInfoDualPacket.class, ((ClientboundCustomPayloadPacket) packet).payload());
        var buf = new net.minecraft.network.FriendlyByteBuf(io.netty.buffer.Unpooled.buffer());
        try {
            info.encode(buf);
            buf.readInt();
            buf.readInt();
            assertEquals(stopped, buf.readBoolean());
        } finally {
            buf.release();
        }
    }
}
