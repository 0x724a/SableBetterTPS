// Formal-Spec: formal/SableBetterTpsVerify/EntityCollisionPrune.lean sha256:58c466b13dad64b32a6fd25b30bc78326b084be46844ba0b3cb352a102782a21
package com.moepus.sablebettertps.collision;

import dev.ryanhcode.sable.sublevel.plot.PlotChunkHolder;

public interface PlotChunkLookup {
    PlotChunkHolder sablebettertps$getChunkHolder(int globalChunkX, int globalChunkZ);

    default int sablebettertps$mutationVersion() {
        return 0;
    }
}
