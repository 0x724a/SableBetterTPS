// Formal-Spec: formal/SableBetterTpsVerify/AllocationScope.lean sha256:b0e69a183e4d456f2b63ec1c71aa886407ac03dfa45f61bddd9e07687c65b73e
package com.moepus.sablebettertps.assembly;

import com.moepus.sablebettertps.SableBetterTps;
import com.moepus.sablebettertps.storage.SubLevelCodec;
import dev.ryanhcode.sable.api.schematic.SubLevelSchematicSerializationContext;
import dev.ryanhcode.sable.api.sublevel.SubLevelContainer;
import dev.ryanhcode.sable.companion.math.BoundingBox3i;
import dev.ryanhcode.sable.sublevel.SubLevel;
import dev.ryanhcode.sable.sublevel.storage.SubLevelRemovalReason;
import java.util.ArrayList;
import java.util.Collections;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.function.Supplier;
import org.slf4j.LoggerFactory;

public final class SubLevelAllocationTracker {
    private static final ThreadLocal<List<SubLevel>> current = new ThreadLocal<>();

    private SubLevelAllocationTracker() {}

    public static boolean placing() { return current.get() != null; }

    public static void recordAllocation(SubLevel subLevel) {
        var allocations = current.get();
        if (allocations != null && subLevel != null) allocations.add(subLevel);
    }

    public static void runSchematicPlacement(Runnable placement) {
        var previous = SubLevelSchematicSerializationContext.getCurrentContext();
        try {
            duringPlacement(() -> {
                try {
                    placement.run();
                    return null;
                } finally {
                    SubLevelSchematicSerializationContext.setCurrentContext(previous);
                }
            });
        } catch (Exception failure) {
            LoggerFactory.getLogger(SableBetterTps.class).error("Schematic placement failed", failure);
        }
    }

    private static boolean discardable(SubLevel subLevel) {
        if (subLevel.isRemoved()) return true;
        var plot = subLevel.getPlot();
        return plot.getBoundingBox() == BoundingBox3i.EMPTY && !SubLevelCodec.hasBlocks(plot);
    }

    private static void remove(SubLevel subLevel) {
        var container = SubLevelContainer.getContainer(subLevel.getLevel());
        if (container != null && container.getSubLevel(subLevel.getUniqueId()) == subLevel) {
            container.removeSubLevel(subLevel, SubLevelRemovalReason.REMOVED);
        }
    }

    public static <R> R duringPlacement(Supplier<R> placement) {
        var parent = current.get();
        var allocations = new ArrayList<SubLevel>();
        current.set(allocations);
        try {
            R result = placement.get();
            for (var sub : List.copyOf(allocations)) {
                if (discardable(sub)) remove(sub);
            }
            if (parent != null) {
                for (var sub : allocations) {
                    if (!sub.isRemoved()) parent.add(sub);
                }
            }
            return result;
        } catch (Throwable failure) {
            var visited = Collections.newSetFromMap(new IdentityHashMap<SubLevel, Boolean>());
            while (!allocations.isEmpty()) {
                var sub = allocations.removeLast();
                if (!visited.add(sub)) continue;
                try {
                    remove(sub);
                } catch (Throwable secondary) {
                    if (failure != secondary) failure.addSuppressed(secondary);
                }
            }
            throw failure;
        } finally {
            if (parent == null) current.remove();
            else current.set(parent);
        }
    }
}
