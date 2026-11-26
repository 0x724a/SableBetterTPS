// Formal-Spec: formal/SableBetterTpsVerify/AllocationScope.lean sha256:b0e69a183e4d456f2b63ec1c71aa886407ac03dfa45f61bddd9e07687c65b73e
package com.moepus.sablebettertps.assembly;

import dev.ryanhcode.sable.sublevel.SubLevel;
import dev.ryanhcode.sable.sublevel.storage.SubLevelRemovalReason;

public interface RemovalInFlightAccess {
    boolean sablebettertps$beginRemoving(SubLevel subLevel);
    void sablebettertps$removeClaimed(SubLevel subLevel, int x, int z, SubLevelRemovalReason reason);
}
