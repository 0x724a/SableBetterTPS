package com.moepus.sablebettertps.tracking;

import dev.ryanhcode.sable.api.sublevel.SubLevelContainer;
import java.util.UUID;

public interface TrackingPurgeAccess {
    void sablebettertps$purgePlayer(SubLevelContainer container, UUID playerUuid);
}
