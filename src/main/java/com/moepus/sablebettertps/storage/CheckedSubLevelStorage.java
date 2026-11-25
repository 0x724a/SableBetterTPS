package com.moepus.sablebettertps.storage;

import dev.ryanhcode.sable.sublevel.storage.holding.GlobalSavedSubLevelPointer;
import dev.ryanhcode.sable.sublevel.storage.holding.SavedSubLevelPointer;
import dev.ryanhcode.sable.sublevel.storage.holding.SubLevelHoldingChunk;
import dev.ryanhcode.sable.sublevel.storage.serialization.SubLevelData;
import net.minecraft.world.level.ChunkPos;
import org.jetbrains.annotations.Nullable;

public interface CheckedSubLevelStorage {
    SubLevelStorageEngine sablebettertps$coordinator();
    StorageReadResult<SubLevelHoldingChunk> sablebettertps$loadHoldingChunkChecked(ChunkPos pos);
    StorageReadResult<SubLevelData> sablebettertps$loadSubLevelChecked(ChunkPos pos, SavedSubLevelPointer pointer);
    boolean sablebettertps$stageHoldingChunk(ChunkPos pos, @Nullable SubLevelHoldingChunk chunk);
    boolean sablebettertps$saveSubLevelAtPointerChecked(GlobalSavedSubLevelPointer pointer, @Nullable SubLevelData data);
    boolean sablebettertps$flushChecked();
}
