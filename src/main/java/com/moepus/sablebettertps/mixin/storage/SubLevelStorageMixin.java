// Formal-Spec: formal/SableBetterTpsVerify/TwoPhaseStorage.lean sha256:2e776df03c02a85dcdde8f4a82556fa00770215f093e7ac86d5662f1953f4554
package com.moepus.sablebettertps.mixin.storage;

import com.moepus.sablebettertps.storage.*;
import com.mojang.logging.LogUtils;
import dev.ryanhcode.sable.sublevel.storage.holding.*;
import dev.ryanhcode.sable.sublevel.storage.serialization.*;
import java.io.IOException;
import java.nio.file.Path;
import net.minecraft.world.level.ChunkPos;
import org.jetbrains.annotations.Nullable;
import org.mixinlite.injector.InjectLite;
import org.spongepowered.asm.mixin.*;
import org.spongepowered.asm.mixin.injection.*;

@Mixin(value = SubLevelStorage.class, remap = false)
abstract class SubLevelStorageMixin implements CheckedSubLevelStorage {
    @Unique private SubLevelStorageEngine sablebettertps$io;

    @InjectLite(method = "<init>", at = @At("RETURN"))
    private void sablebettertps$open(Path path) throws IOException {
        sablebettertps$io = new SubLevelStorageEngine(path);
    }

    @Override public SubLevelStorageEngine sablebettertps$coordinator() { return sablebettertps$io; }

    /**
     * @author MoePus
     * @reason Read the effective holding index including staged updates.
     */
    @Overwrite
    public SubLevelHoldingChunk attemptLoadHoldingChunk(ChunkPos pos) {
        return sablebettertps$loadHoldingChunkChecked(pos).value();
    }

    /**
     * @author MoePus
     * @reason Read the effective payload including staged updates.
     */
    @Overwrite
    public SubLevelData attemptLoadSubLevel(ChunkPos pos, SavedSubLevelPointer pointer) {
        return sablebettertps$loadSubLevelChecked(pos, pointer).value();
    }

    /**
     * @author MoePus
     * @reason Reserve the slot and stage an immutable payload together.
     */
    @Overwrite
    public GlobalSavedSubLevelPointer attemptSaveSubLevel(ChunkPos pos, SubLevelData data) {
        return sablebettertps$io.allocate(pos, data.fullTag());
    }

    /**
     * @author MoePus
     * @reason Validate slot ownership before staging its replacement.
     */
    @Overwrite
    public void attemptSaveSubLevel(GlobalSavedSubLevelPointer pointer, SubLevelData data) {
        if (!sablebettertps$saveSubLevelAtPointerChecked(pointer, data)) {
            LogUtils.getLogger().warn("Rejected sub-level payload stage at {}", pointer);
        }
    }

    /**
     * @author MoePus
     * @reason Publish the holding index with the payload generation.
     */
    @Overwrite
    public void attemptSaveHoldingChunk(ChunkPos pos, SubLevelHoldingChunk chunk) {
        if (!sablebettertps$io.stage(pos, chunk)) {
            LogUtils.getLogger().warn("Rejected holding chunk stage at {}", pos);
        }
    }

    /**
     * @author MoePus
     * @reason Stage index removal before reclaiming its slots.
     */
    @Overwrite
    public void attemptRemoveHoldingChunk(ChunkPos pos) {
        if (!sablebettertps$io.stage(pos, null)) {
            LogUtils.getLogger().warn("Rejected holding chunk removal stage at {}", pos);
        }
    }

    @Override
    public StorageReadResult<SubLevelHoldingChunk> sablebettertps$loadHoldingChunkChecked(ChunkPos pos) {
        return sablebettertps$io.read(pos);
    }

    @Override
    public StorageReadResult<SubLevelData> sablebettertps$loadSubLevelChecked(ChunkPos pos, SavedSubLevelPointer pointer) {
        return sablebettertps$io.load(pos, pointer);
    }

    @Override
    public boolean sablebettertps$stageHoldingChunk(ChunkPos pos, @Nullable SubLevelHoldingChunk chunk) {
        return sablebettertps$io.stage(pos, chunk);
    }

    @Override
    public boolean sablebettertps$saveSubLevelAtPointerChecked(GlobalSavedSubLevelPointer pointer, SubLevelData data) {
        return sablebettertps$io.stage(pointer, data == null ? null : data.fullTag());
    }

    /**
     * @author MoePus
     * @reason Wait for payloads, holding indices and retirements to reach disk.
     */
    @Overwrite
    public void flush() throws IOException {
        sablebettertps$io.flush();
    }

    /**
     * @author MoePus
     * @reason Release empty holding and payload files.
     */
    @Overwrite
    public void pruneCache() throws IOException { sablebettertps$io.pruneCache(); }

    /**
     * @author MoePus
     * @reason Drain outstanding writes and release the read channels.
     */
    @Overwrite
    public void close() throws IOException { sablebettertps$io.close(); }

    @Override
    public boolean sablebettertps$flushChecked() {
        try {
            flush();
            return true;
        } catch (IOException ex) {
            LogUtils.getLogger().error("Cannot flush sub-level files", ex);
            return false;
        }
    }
}
