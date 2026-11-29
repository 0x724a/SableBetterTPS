// Formal-Spec: formal/SableBetterTpsVerify/AllocationScope.lean sha256:b0e69a183e4d456f2b63ec1c71aa886407ac03dfa45f61bddd9e07687c65b73e
package com.moepus.sablebettertps.assembly;

import dev.ryanhcode.sable.Sable;
import dev.ryanhcode.sable.api.sublevel.*;
import dev.ryanhcode.sable.sublevel.ServerSubLevel;
import dev.ryanhcode.sable.sublevel.SubLevel;
import dev.ryanhcode.sable.sublevel.storage.*;
import dev.ryanhcode.sable.sublevel.storage.holding.SubLevelHoldingChunkMap;
import java.util.*;
import net.minecraft.server.level.ServerLevel;
import net.minecraft.world.level.Level;

public final class SubLevelRemovalOps {
    private SubLevelRemovalOps() {}

    public static void removeServerSubLevel(SubLevelContainer container, SubLevelHoldingChunkMap holdingChunkMap,
                                            int x, int z, SubLevelRemovalReason reason) {
        var sub = (ServerSubLevel) container.getSubLevel(x, z);
        if (sub == null) throw new IllegalStateException("No sub-level at " + x + ", " + z);
        var guard = (RemovalInFlightAccess) container;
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
                if (!released && container.getSubLevel(x, z) == null) {
                    container.getOccupancy().set(container.getIndex(x, z));
                    SubLevelOccupancySavedData.getOrLoad(sub.getLevel()).setDirty();
                }
                if (container.getSubLevel(sub.getUniqueId()) == null) {
                    holdingChunkMap.queueDeletion(sub);
                }
            }
        }
    }

    public static void removeSubLevel(SubLevelContainer container, int x, int z, SubLevelRemovalReason reason) {
        var sub = container.getSubLevel(x, z);
        if (sub == null) throw new IllegalStateException("No sub-level at " + x + ", " + z);
        var guard = (RemovalInFlightAccess) container;
        if (!guard.sablebettertps$beginRemoving(sub)) return;
        guard.sablebettertps$removeClaimed(sub, x, z, reason);
    }

    public static void removeClaimed(SubLevelContainer container, SubLevel[] subLevels, List<SubLevel> allSubLevels,
                                     Map<UUID, SubLevel> subLevelsByUUID, List<SubLevelObserver> observers,
                                     Level level, Set<SubLevel> removing,
                                     SubLevel sub, int x, int z, SubLevelRemovalReason reason) {
        int index = container.getIndex(x, z);
        boolean released = true;
        try {
            try {
                for (var observer : List.copyOf(observers)) {
                    try {
                        observer.onSubLevelRemoved(sub, reason);
                    } catch (Throwable ex) {
                        if (ex instanceof VirtualMachineError || ex instanceof LinkageError) throw (Error) ex;
                        if (observer instanceof dev.ryanhcode.sable.sublevel.system.SubLevelPhysicsSystem) released = false;
                        Sable.LOGGER.error("Observer failed removing sub-level {}", sub.getUniqueId(), ex);
                    }
                }
            } finally {
                try {
                    sub.onRemove();
                } catch (Throwable ex) {
                    if (ex instanceof VirtualMachineError || ex instanceof LinkageError) throw (Error) ex;
                    released = false;
                    Sable.LOGGER.error("Failed releasing sub-level {}", sub.getUniqueId(), ex);
                }
            }
        } finally {
            removing.remove(sub);
            if (subLevels[index] == sub) subLevels[index] = null;
            allSubLevels.remove(sub);
            subLevelsByUUID.remove(sub.getUniqueId(), sub);
            if (reason == SubLevelRemovalReason.REMOVED && subLevels[index] == null) {
                container.getOccupancy().set(index, !released);
                if (level instanceof ServerLevel server) SubLevelOccupancySavedData.getOrLoad(server).setDirty();
            }
        }
    }
}
