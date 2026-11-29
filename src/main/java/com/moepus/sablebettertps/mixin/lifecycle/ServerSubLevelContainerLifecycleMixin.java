// Formal-Spec: formal/SableBetterTpsVerify/AllocationScope.lean sha256:b0e69a183e4d456f2b63ec1c71aa886407ac03dfa45f61bddd9e07687c65b73e
package com.moepus.sablebettertps.mixin.lifecycle;

import com.moepus.sablebettertps.assembly.SubLevelRemovalOps;
import dev.ryanhcode.sable.api.sublevel.*;
import dev.ryanhcode.sable.sublevel.storage.SubLevelRemovalReason;
import dev.ryanhcode.sable.sublevel.storage.holding.SubLevelHoldingChunkMap;
import net.minecraft.world.level.Level;
import org.spongepowered.asm.mixin.*;

@Mixin(value = ServerSubLevelContainer.class, priority = 900, remap = false)
abstract class ServerSubLevelContainerLifecycleMixin extends SubLevelContainer {
    @Shadow private SubLevelHoldingChunkMap holdingChunkMap;

    protected ServerSubLevelContainerLifecycleMixin(Level level, int side, int plot, int x, int z) {
        super(level, side, plot, x, z);
    }

    /**
     * @author MoePus
     * @reason Release container registration and queue the disk slot once per instance even if entity cleanup fails.
     */
    @Overwrite
    public void removeSubLevel(int x, int z, SubLevelRemovalReason reason) {
        SubLevelRemovalOps.removeServerSubLevel(this, holdingChunkMap, x, z, reason);
    }
}
