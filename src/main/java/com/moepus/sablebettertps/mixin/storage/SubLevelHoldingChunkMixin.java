// Formal-Spec: formal/SableBetterTpsVerify/TwoPhaseStorage.lean sha256:2e776df03c02a85dcdde8f4a82556fa00770215f093e7ac86d5662f1953f4554
package com.moepus.sablebettertps.mixin.storage;

import com.moepus.sablebettertps.storage.*;
import dev.ryanhcode.sable.sublevel.storage.HoldingSubLevel;
import dev.ryanhcode.sable.sublevel.storage.holding.SubLevelHoldingChunk;
import dev.ryanhcode.sable.sublevel.storage.serialization.SubLevelData;
import it.unimi.dsi.fastutil.objects.*;
import java.util.*;
import net.minecraft.server.level.ServerLevel;
import net.minecraft.world.level.ChunkPos;
import org.spongepowered.asm.mixin.*;

@Mixin(value = SubLevelHoldingChunk.class, priority = 900, remap = false)
abstract class SubLevelHoldingChunkMixin implements HoldingChunkAccess {
    @Shadow @Final private Object2ObjectMap<UUID, HoldingSubLevel> loadedHoldingSubLevels;
    @Shadow @Final private ObjectOpenHashSet<UUID> visitedSet;
    @Unique private HoldingMapEngine sablebettertps$owner;

    @Unique private boolean sablebettertps$readFailed;

    @Shadow public abstract ChunkPos getChunkPos();
    @Shadow private static boolean canLoadSubLevel(ServerLevel level, SubLevelData data) { throw new AssertionError(); }

    /**
     * @author MoePus
     * @reason Synchronize global holding lookup and record the origin chunk on insertion.
     */
    @Overwrite
    public void acceptHoldingSubLevel(HoldingSubLevel held) {
        if (sablebettertps$owner != null) sablebettertps$owner.register(getChunkPos(), held);
        held.data().setOriginLoadedChunk(getChunkPos());
        loadedHoldingSubLevels.put(held.data().uuid(), held);
    }

    @Override public void sablebettertps$attach(HoldingMapEngine owner) { sablebettertps$owner = owner; }
    @Override public Object2ObjectMap<UUID, HoldingSubLevel> sablebettertps$entries() { return loadedHoldingSubLevels; }

    @Override public boolean sablebettertps$hydrated() {
        return !sablebettertps$readFailed;
    }

    @Override public void sablebettertps$setHydrated(boolean hydrated) {
        sablebettertps$readFailed = !hydrated;
    }

    /**
     * @author MoePus
     * @reason Withdraw the requested ship and its available dependencies together.
     */
    @Overwrite
    protected Collection<HoldingSubLevel> snatch(UUID id) {
        var root = loadedHoldingSubLevels.get(id);
        if (root == null) return null;
        visitedSet.clear();
        return sablebettertps$owner.takeGroup(loadedHoldingSubLevels, root, true, visitedSet);
    }

    /**
     * @author MoePus
     * @reason Evaluate dependent footprints before promoting the group to live ships.
     */
    @Overwrite
    public void collectReadySubLevels(ServerLevel level, Object2ObjectMap<UUID, HoldingSubLevel> ready) {
        if (loadedHoldingSubLevels.isEmpty()) return;
        if (sablebettertps$owner == null) {
            var container = dev.ryanhcode.sable.api.sublevel.SubLevelContainer.getContainer(level);
            if (container == null) return;
            sablebettertps$attach(((HoldingGroupAccess) container.getHoldingChunkMap()).sablebettertps$engine());
        }
        int before = ready.size();
        sablebettertps$owner.collectReady(loadedHoldingSubLevels, visitedSet, ready);
        if (ready.size() > before) {
            for (var it = ready.values().iterator(); it.hasNext();) {
                var held = it.next();
                if (!canLoadSubLevel(level, held.data())) {
                    it.remove();
                    acceptHoldingSubLevel(held);
                }
            }
        }
    }
}
