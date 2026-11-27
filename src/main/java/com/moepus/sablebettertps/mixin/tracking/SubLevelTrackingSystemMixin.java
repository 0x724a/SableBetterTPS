// Formal-Spec: formal/SableBetterTpsVerify/TrackingSinglePass.lean sha256:93cbeb8ed72d815237864747c6c5fa93201bba5f5dd6ff2edefc9a29837f7fb7
package com.moepus.sablebettertps.mixin.tracking;

import com.llamalad7.mixinextras.injector.ModifyExpressionValue;
import com.moepus.sablebettertps.tracking.*;
import dev.ryanhcode.sable.api.sublevel.SubLevelContainer;
import dev.ryanhcode.sable.api.sublevel.SubLevelTrackingPlugin;
import dev.ryanhcode.sable.network.packets.ClientboundSableSnapshotDualPacket;
import dev.ryanhcode.sable.network.packets.ClientboundSableSnapshotInfoDualPacket;
import dev.ryanhcode.sable.network.packets.tcp.*;
import dev.ryanhcode.sable.network.udp.SableUDPServer;
import dev.ryanhcode.sable.sublevel.ServerSubLevel;
import dev.ryanhcode.sable.sublevel.SubLevel;
import dev.ryanhcode.sable.sublevel.system.SubLevelTrackingSystem;
import foundry.veil.api.network.VeilPacketManager;
import it.unimi.dsi.fastutil.objects.Object2ObjectOpenHashMap;
import it.unimi.dsi.fastutil.objects.ObjectArrayList;
import java.util.*;
import net.minecraft.network.protocol.common.ClientboundCustomPayloadPacket;
import net.minecraft.network.protocol.common.custom.CustomPacketPayload;
import net.minecraft.server.level.ServerLevel;
import net.minecraft.server.level.ServerPlayer;
import net.minecraft.world.entity.player.Player;
import org.joml.Vector3dc;
import org.spongepowered.asm.mixin.*;
import org.spongepowered.asm.mixin.injection.At;

@Mixin(value = SubLevelTrackingSystem.class, priority = 900, remap = false)
abstract class SubLevelTrackingSystemMixin implements TrackingPurgeAccess {
    @Shadow @Final private ServerLevel level;
    @Shadow @Final private List<SubLevel> additionQueue;
    @Shadow @Final private Set<UUID> currentlyUpdatingPlayers;
    @Shadow @Final private Set<UUID> pluginNeededPlayers;
    @Shadow @Final private List<SubLevelTrackingPlugin> plugins;
    @Shadow private int interpolationTick;
    @Shadow private long lastSendMs;
    @Shadow protected abstract boolean shouldLoad(Player player, Vector3dc position);
    @Shadow protected abstract void sendFullSync(ServerPlayer player, ServerSubLevel ship, CustomPacketPayload extra);
    @Shadow protected abstract void sendRemoval(VeilPacketManager.PacketSink sink, ServerSubLevel ship);
    @Shadow private static long getSubLevelLong(ServerSubLevel ship, SubLevelContainer container) { throw new AssertionError(); }

    @Unique private final Object2ObjectOpenHashMap<UUID, PlayerUpdates> sablebettertps$players = new Object2ObjectOpenHashMap<>();
    @Unique private final PlayerUpdates.StagedFrame sablebettertps$staged = new PlayerUpdates.StagedFrame();
    @Unique private final ObjectArrayList<PlayerUpdates.OutboundFrame> sablebettertps$deferred = new ObjectArrayList<>();
    @Unique private int sablebettertps$tickDepth;

    @ModifyExpressionValue(method = "lambda$serverWidePlayerSink$0", at = @At(value = "INVOKE",
            target = "Lnet/minecraft/server/players/PlayerList;getPlayer(Ljava/util/UUID;)Lnet/minecraft/server/level/ServerPlayer;"))
    private ServerPlayer sablebettertps$localPlayer(ServerPlayer candidate) {
        return PlayerTrackingPurger.playerInLevel(candidate, level);
    }

    /** @author MoePus
     * @reason Collect membership, bounds and pre-plugin interpolation changes in container order with isolated tick frames. */
    @Overwrite
    public void tick(SubLevelContainer container) {
        boolean rootFrame = sablebettertps$tickDepth++ == 0;
        Object2ObjectOpenHashMap<UUID, PlayerUpdates> framePlayers =
                rootFrame ? sablebettertps$players : new Object2ObjectOpenHashMap<>();
        PlayerUpdates.StagedFrame staged =
                rootFrame ? sablebettertps$staged : new PlayerUpdates.StagedFrame();
        try {
            var players = level.players();
            for (int i = 0; i < players.size(); i++) {
                var player = players.get(i);
                if (player.serverLevel() == level && !player.hasDisconnected()) {
                    UUID id = player.getUUID();
                    var u = framePlayers.computeIfAbsent(id, k -> new PlayerUpdates());
                    u.uuid = id;
                    u.player = player;
                }
            }
            framePlayers.values().removeIf(updates -> updates.player == null);
            for (int i = 0; i < additionQueue.size(); i++) {
                var ship = (ServerSubLevel) additionQueue.get(i);
                if (ship.isRemoved()) continue;
                var tracking = ship.getTrackingPlayers();
                var pos = ship.logicalPose().position();
                for (var updates : framePlayers.values()) {
                    if (shouldLoad(updates.player, pos)) tracking.add(updates.uuid);
                }
                var from = ship.getSplitFromSubLevel();
                var extra = from != null && container.getSubLevel(from) != null
                        ? new ClientboundRecentlySplitSubLevelPacket(ship.getUniqueId(), from, ship.getSplitFromPose()) : null;
                for (var it = tracking.iterator(); it.hasNext();) {
                    var updates = framePlayers.get(it.next());
                    if (updates == null || updates.player.serverLevel() != level || updates.player.hasDisconnected()) it.remove();
                    else sendFullSync(updates.player, ship, extra);
                }
                ship.clearSplitFrom();
            }
            additionQueue.clear();

            var ships = container.getAllSubLevels();
            int activePlayerCount = framePlayers.size();
            for (int i = 0; i < ships.size(); i++) {
                var ship = (ServerSubLevel) ships.get(i);
                if (ship.isRemoved()) continue;
                var tracking = ship.getTrackingPlayers();
                var pos = ship.logicalPose().position();
                for (var it = tracking.iterator(); it.hasNext();) {
                    var updates = framePlayers.get(it.next());
                    if (updates == null) it.remove();
                    else if (!shouldLoad(updates.player, pos)) {
                        sendRemoval(VeilPacketManager.player(updates.player), ship);
                        it.remove();
                    }
                }
                if (activePlayerCount > 0 && (!(tracking instanceof Set<?>) || tracking.size() < activePlayerCount)) {
                    for (var updates : framePlayers.values()) {
                        var player = updates.player;
                        if (shouldLoad(player, pos) && !tracking.contains(updates.uuid)) {
                            tracking.add(updates.uuid);
                            sendFullSync(player, ship, null);
                        }
                    }
                }
            }

            // Classify motion/stop and freeze primitive pose/velocity BEFORE invoking tracking plugins without allocating payload objects.
            for (var sub : ships) {
                var ship = (ServerSubLevel) sub;
                if (ship.isRemoved()) continue;
                var bounds = ship.getPlot().getBoundingBox();
                if (!bounds.equals(ship.lastNetworkedBoundingBox())) {
                    ship.lastNetworkedBoundingBox().set(bounds);
                    ship.playerSink().sendPacket(new ClientboundChangeBoundsSubLevelPacket(getSubLevelLong(ship, container), bounds));
                }
                var pose = ship.logicalPose();
                boolean moving = !pose.withinTolerance(ship.lastNetworkedPose(), 0.015 / 16, Math.toRadians(0.015));
                if (moving) {
                    ship.lastNetworkedPose().set(pose);
                    ship.setLastNetworkedStopped(false);
                    staged.stageMove(ship, getSubLevelLong(ship, container), pose, ship.latestLinearVelocity, ship.latestAngularVelocity);
                } else if (!ship.getLastNetworkedStopped()) {
                    ship.setLastNetworkedStopped(true);
                    staged.stageStop(ship, getSubLevelLong(ship, container));
                }
            }

            long now = System.currentTimeMillis();
            int elapsed = lastSendMs == -1 ? (int) (1000 / level.getServer().tickRateManager().tickrate()) : (int) (now - lastSendMs);
            lastSendMs = now;
            Set<UUID> frameNeeded = rootFrame ? pluginNeededPlayers : new HashSet<>();
            frameNeeded.clear();
            for (var plugin : plugins) for (var uuid : plugin.neededPlayers()) frameNeeded.add(uuid);
            int tickId = interpolationTick++;
            PlayerUpdates.OutboundFrame deferredSlot = null;
            if (!rootFrame) {
                deferredSlot = new PlayerUpdates.OutboundFrame(elapsed, tickId);
                sablebettertps$deferred.add(deferredSlot);
            }
            Set<UUID> preUpdating = plugins.isEmpty() ? null : new HashSet<>(currentlyUpdatingPlayers);
            if (!plugins.isEmpty()) {
                currentlyUpdatingPlayers.addAll(frameNeeded);
                if (!framePlayers.isEmpty()) {
                    for (int i = 0, n = staged.size(); i < n; i++) {
                        var ship = staged.ship(i);
                        if (ship.isRemoved() || container.getSubLevel(ship.getUniqueId()) != ship) continue;
                        for (var uuid : ship.getTrackingPlayers()) {
                            var u = framePlayers.get(uuid);
                            if (u != null && u.player != null) currentlyUpdatingPlayers.add(uuid);
                        }
                    }
                }
            }
            int expectedNextTick = interpolationTick;
            for (var plugin : plugins) plugin.sendTrackingData(tickId);
            boolean hadNestedTick = interpolationTick != expectedNextTick;
            if (!hadNestedTick && preUpdating != null) {
                currentlyUpdatingPlayers.clear();
                currentlyUpdatingPlayers.addAll(preUpdating);
            }

            Set<UUID> activeUpdating = hadNestedTick && preUpdating != null ? preUpdating : currentlyUpdatingPlayers;
            if (!framePlayers.isEmpty()) {
                for (int i = 0, n = staged.size(); i < n; i++) {
                    var ship = staged.ship(i);
                    if (ship.isRemoved() || container.getSubLevel(ship.getUniqueId()) != ship) continue;
                    var tracking = ship.getTrackingPlayers();
                    if (tracking.isEmpty()) continue;
                    boolean moving = staged.isMoving(i);
                    long plotId = staged.plotId(i);
                    ClientboundSableSnapshotDualPacket.Entry entry = null;
                    for (var uuid : tracking) {
                        var updates = framePlayers.get(uuid);
                        if (updates == null || updates.player == null) continue;
                        activeUpdating.add(uuid);
                        if (moving) {
                            if (entry == null) entry = staged.buildEntry(i);
                            updates.moves.add(entry);
                        } else {
                            updates.stops.add(plotId);
                        }
                    }
                }
            }

            activeUpdating.addAll(frameNeeded);
            for (var it = activeUpdating.iterator(); it.hasNext();) {
                var id = it.next();
                var updates = framePlayers.get(id);
                if (updates == null || updates.player == null || updates.player.serverLevel() != level || updates.player.hasDisconnected()) {
                    it.remove();
                } else if (!updates.pending()) {
                    boolean stop = !frameNeeded.contains(id);
                    if (deferredSlot != null) {
                        deferredSlot.recordIdle(updates.player, stop);
                    } else {
                        updates.player.connection.send(new ClientboundCustomPayloadPacket(
                                new ClientboundSableSnapshotInfoDualPacket(elapsed, tickId, stop)));
                    }
                    if (stop) it.remove();
                }
            }

            SableUDPServer udp = deferredSlot == null ? SableUDPServer.getServer(level.getServer()) : null;
            for (var updates : framePlayers.values()) {
                if (updates.pending() && updates.player != null && updates.player.serverLevel() == level && !updates.player.hasDisconnected()) {
                    if (deferredSlot != null) deferredSlot.recordBatch(updates);
                    else updates.send(udp, elapsed, tickId);
                }
            }
            if (rootFrame && !sablebettertps$deferred.isEmpty()) {
                SableUDPServer flushUdp = SableUDPServer.getServer(level.getServer());
                for (int i = 0; i < sablebettertps$deferred.size(); i++) {
                    sablebettertps$deferred.get(i).flush(level, flushUdp);
                }
                sablebettertps$deferred.clear();
            }
        } finally {
            if (--sablebettertps$tickDepth == 0) {
                sablebettertps$deferred.clear();
            }
            staged.clear();
            for (var updates : framePlayers.values()) updates.clear();
        }
    }

    @Override
    public void sablebettertps$purgePlayer(SubLevelContainer container, UUID playerUuid) {
        sablebettertps$players.remove(playerUuid);
        PlayerTrackingPurger.purgePlayer(playerUuid, currentlyUpdatingPlayers, container.getAllSubLevels(), additionQueue);
    }
}
