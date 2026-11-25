package com.moepus.sablebettertps.storage;

import dev.ryanhcode.sable.sublevel.storage.HoldingSubLevel;
import it.unimi.dsi.fastutil.objects.Object2ObjectMap;
import java.util.UUID;

public interface HoldingChunkAccess {
    void sablebettertps$attach(HoldingMapEngine owner);
    Object2ObjectMap<UUID, HoldingSubLevel> sablebettertps$entries();
    boolean sablebettertps$hydrated();
    void sablebettertps$setHydrated(boolean hydrated);
}
