// Formal-Spec: formal/SableBetterTpsVerify/TwoPhaseStorage.lean sha256:2e776df03c02a85dcdde8f4a82556fa00770215f093e7ac86d5662f1953f4554
package com.moepus.sablebettertps.mixin.storage;

import com.moepus.sablebettertps.storage.*;
import dev.ryanhcode.sable.api.sublevel.ServerSubLevelContainer;
import dev.ryanhcode.sable.sublevel.ServerSubLevel;
import dev.ryanhcode.sable.sublevel.storage.*;
import dev.ryanhcode.sable.sublevel.storage.holding.*;
import dev.ryanhcode.sable.sublevel.storage.serialization.*;
import it.unimi.dsi.fastutil.longs.*;
import it.unimi.dsi.fastutil.objects.*;
import java.util.*;
import net.minecraft.server.level.ServerLevel;
import net.minecraft.world.level.ChunkPos;
import org.spongepowered.asm.mixin.*;

@Mixin(value = SubLevelHoldingChunkMap.class, priority = 900, remap = false)
abstract class SubLevelHoldingChunkMapMixin implements HoldingGroupAccess {
    @Shadow @Final private ServerLevel level;
    @Shadow @Final private ServerSubLevelContainer container;
    @Shadow @Final private SubLevelStorage storage;
    @Shadow @Final private Object2ObjectMap<UUID, HoldingSubLevel> allHoldingSubLevels;
    @Shadow @Final private Long2ObjectMap<SubLevelHoldingChunk> loadedHoldingChunks;
    @Shadow @Final private LongSet dirtyHoldingChunks;
    @Shadow @Final private ObjectSet<ChunkPos> queuedUnloads;
    @Shadow @Final private ObjectSet<GlobalSavedSubLevelPointer> queuedDeletion;
    /**
     * @author MoePus
     * @reason Coalesce chunk visibility updates across posting threads.
     */
    @Overwrite
    public void updateChunkStatus(ChunkPos pos, boolean loaded) {
        sablebettertps$engine().updateChunkStatus(pos, loaded);
    }

    /**
     * @author MoePus
     * @reason Drain status snapshots, promote ready groups, and refresh footprint tickets.
     */
    @Overwrite
    public void processChanges() {
        sablebettertps$engine().processChanges();
    }

    /**
     * @author MoePus
     * @reason Retain failed loads in quarantine and retire only confirmed empty plots.
     */
    @Overwrite
    public void loadHoldingSubLevel(HoldingSubLevel held) {
        sablebettertps$engine().loadHoldingSubLevel(held);
    }

    /**
     * @author MoePus
     * @reason Resolve stale ticket locations by identity and promote dependencies together.
     */
    @Overwrite
    public void snatchAndLoad(GlobalSavedSubLevelPointer pointer, UUID id) {
        sablebettertps$engine().snatchAndLoad(pointer, id);
    }

    @Unique private volatile HoldingMapEngine sablebettertps$holding;

    @Override
    public HoldingMapEngine sablebettertps$engine() {
        var engine = sablebettertps$holding;
        if (engine != null) return engine;
        synchronized (this) {
            if (sablebettertps$holding == null) {
                sablebettertps$holding = new HoldingMapEngine(level, container, storage, allHoldingSubLevels,
                        loadedHoldingChunks, dirtyHoldingChunks, queuedUnloads, queuedDeletion);
            }
            return sablebettertps$holding;
        }
    }

    /**
     * @author MoePus
     * @reason Distinguish missing indices from failed reads during chunk hydration.
     */
    @Overwrite
    private SubLevelHoldingChunk getOrLoadHoldingChunk(ChunkPos pos, boolean create) {
        return sablebettertps$engine().getOrLoadHoldingChunk(pos, create);
    }

    /**
     * @author MoePus
     * @reason Detach deleted ships from holding indices before reclaiming their slots.
     */
    @Overwrite
    public void queueDeletion(ServerSubLevel sub) {
        sablebettertps$engine().queueDeletion(sub);
    }

    /**
     * @author MoePus
     * @reason Preserve unsaved dependency payloads before detaching live ships.
     */
    @Overwrite
    public void moveToUnloaded(ServerSubLevel root, ChunkPos pos) {
        sablebettertps$engine().moveToUnloaded(root, pos);
    }

    /**
     * @author MoePus
     * @reason Stage payloads, publish holding indices and reclaim only unreferenced slots.
     */
    @Overwrite
    public void saveAll() {
        processChanges();
        sablebettertps$engine().saveAll();
    }

    /**
     * @author MoePus
     * @reason Release footprint tickets before closing the underlying storage engine.
     */
    @Overwrite
    public void close() throws Exception {
        sablebettertps$engine().close();
    }
}
