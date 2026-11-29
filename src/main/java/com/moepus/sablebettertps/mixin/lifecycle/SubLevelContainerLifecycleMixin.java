// Formal-Spec: formal/SableBetterTpsVerify/AllocationScope.lean sha256:b0e69a183e4d456f2b63ec1c71aa886407ac03dfa45f61bddd9e07687c65b73e
package com.moepus.sablebettertps.mixin.lifecycle;

import com.moepus.sablebettertps.assembly.RemovalInFlightAccess;
import com.moepus.sablebettertps.assembly.SubLevelRemovalOps;
import dev.ryanhcode.sable.api.sublevel.*;
import dev.ryanhcode.sable.sublevel.SubLevel;
import dev.ryanhcode.sable.sublevel.storage.SubLevelRemovalReason;
import java.util.*;
import net.minecraft.world.level.Level;
import org.spongepowered.asm.mixin.*;

@Mixin(value = SubLevelContainer.class, remap = false)
abstract class SubLevelContainerLifecycleMixin implements RemovalInFlightAccess {
    @Shadow @Final protected SubLevel[] subLevels;
    @Shadow @Final private List<SubLevel> allSubLevels;
    @Shadow @Final private Map<UUID, SubLevel> subLevelsByUUID;
    @Shadow @Final private List<SubLevelObserver> observers;
    @Shadow @Final private Level level;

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
        SubLevelRemovalOps.removeClaimed((SubLevelContainer) (Object) this, subLevels, allSubLevels,
                subLevelsByUUID, observers, level, sablebettertps$removingSet(), sub, x, z, reason);
    }

    /**
     * @author MoePus
     * @reason Clear registration and occupancy by instance identity even when removal callbacks fail or re-enter.
     */
    @Overwrite
    public void removeSubLevel(int x, int z, SubLevelRemovalReason reason) {
        SubLevelRemovalOps.removeSubLevel((SubLevelContainer) (Object) this, x, z, reason);
    }
}
