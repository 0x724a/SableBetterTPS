// Formal-Spec: formal/SableBetterTpsVerify/AllocationScope.lean sha256:b0e69a183e4d456f2b63ec1c71aa886407ac03dfa45f61bddd9e07687c65b73e
package com.moepus.sablebettertps.mixin.lifecycle;

import com.moepus.sablebettertps.assembly.RemovalInFlightAccess;
import dev.ryanhcode.sable.Sable;
import dev.ryanhcode.sable.api.sublevel.*;
import dev.ryanhcode.sable.sublevel.SubLevel;
import dev.ryanhcode.sable.sublevel.storage.SubLevelOccupancySavedData;
import dev.ryanhcode.sable.sublevel.storage.SubLevelRemovalReason;
import java.util.*;
import net.minecraft.server.level.ServerLevel;
import net.minecraft.world.level.Level;
import org.spongepowered.asm.mixin.*;

@Mixin(value = SubLevelContainer.class, remap = false)
abstract class SubLevelContainerLifecycleMixin implements RemovalInFlightAccess {
    @Shadow @Final protected SubLevel[] subLevels;
    @Shadow @Final private List<SubLevel> allSubLevels;
    @Shadow @Final private Map<UUID, SubLevel> subLevelsByUUID;
    @Shadow @Final private List<SubLevelObserver> observers;
    @Shadow @Final private Level level;
    @Shadow public abstract SubLevel getSubLevel(int x, int z);
    @Shadow public abstract int getIndex(int x, int z);
    @Shadow public abstract BitSet getOccupancy();

    @Unique private Set<SubLevel> sablebettertps$removing;

    @Unique
    private Set<SubLevel> sablebettertps$removingSet() {
        if (sablebettertps$removing == null) {
            sablebettertps$removing = Collections.newSetFromMap(new IdentityHashMap<>());
        }
        return sablebettertps$removing;
    }

    @Override
    public boolean sablebettertps$beginRemoving(SubLevel subLevel) {
        return sablebettertps$removingSet().add(subLevel);
    }

    @Override
    public void sablebettertps$removeClaimed(SubLevel sub, int x, int z, SubLevelRemovalReason reason) {
        int index = getIndex(x, z);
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
            sablebettertps$removingSet().remove(sub);
            if (subLevels[index] == sub) subLevels[index] = null;
            allSubLevels.remove(sub);
            subLevelsByUUID.remove(sub.getUniqueId(), sub);
            if (reason == SubLevelRemovalReason.REMOVED && subLevels[index] == null) {
                getOccupancy().set(index, !released);
                if (level instanceof ServerLevel server) SubLevelOccupancySavedData.getOrLoad(server).setDirty();
            }
        }
    }

    /**
     * @author MoePus
     * @reason Clear registration and occupancy by instance identity even when removal callbacks fail or re-enter.
     */
    @Overwrite
    public void removeSubLevel(int x, int z, SubLevelRemovalReason reason) {
        var sub = getSubLevel(x, z);
        if (sub == null) throw new IllegalStateException("No sub-level at " + x + ", " + z);
        if (!sablebettertps$beginRemoving(sub)) return;
        sablebettertps$removeClaimed(sub, x, z, reason);
    }
}
