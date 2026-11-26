// Formal-Spec: formal/SableBetterTpsVerify/AllocationScope.lean sha256:b0e69a183e4d456f2b63ec1c71aa886407ac03dfa45f61bddd9e07687c65b73e
package com.moepus.sablebettertps.mixin.lifecycle;

import com.moepus.sablebettertps.assembly.RemovalInFlightAccess;
import dev.ryanhcode.sable.Sable;
import dev.ryanhcode.sable.api.sublevel.*;
import dev.ryanhcode.sable.sublevel.ServerSubLevel;
import dev.ryanhcode.sable.sublevel.storage.*;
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
        var sub = (ServerSubLevel) getSubLevel(x, z);
        if (sub == null) throw new IllegalStateException("No sub-level at " + x + ", " + z);
        var guard = (RemovalInFlightAccess) this;
        if (!guard.sablebettertps$beginRemoving(sub)) return;
        if (reason != SubLevelRemovalReason.REMOVED) {
            guard.sablebettertps$removeClaimed(sub, x, z, reason);
            return;
        }
        boolean released = false;
        try {
            sub.deleteAllEntities();
            released = true;
        } catch (Throwable ex) {
            if (ex instanceof VirtualMachineError || ex instanceof LinkageError) throw (Error) ex;
            Sable.LOGGER.error("Failed deleting entities for sub-level {}", sub.getUniqueId(), ex);
        } finally {
            try {
                guard.sablebettertps$removeClaimed(sub, x, z, reason);
            } finally {
                if (!released && getSubLevel(x, z) == null) {
                    getOccupancy().set(getIndex(x, z));
                    SubLevelOccupancySavedData.getOrLoad(sub.getLevel()).setDirty();
                }
                if (getSubLevel(sub.getUniqueId()) == null) {
                    holdingChunkMap.queueDeletion(sub);
                }
            }
        }
    }
}
