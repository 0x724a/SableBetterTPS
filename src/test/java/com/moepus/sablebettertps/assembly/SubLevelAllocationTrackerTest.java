package com.moepus.sablebettertps.assembly;

import dev.ryanhcode.sable.api.schematic.SubLevelSchematicSerializationContext;
import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.*;

class SubLevelAllocationTrackerTest {
    @Test
    void nestedSchematicRestoresOuterMappings() {
        var outer = new SubLevelSchematicSerializationContext(SubLevelSchematicSerializationContext.Type.PLACE, null);
        SubLevelAllocationTracker.runSchematicPlacement(() -> {
            SubLevelSchematicSerializationContext.setCurrentContext(outer);
            SubLevelAllocationTracker.runSchematicPlacement(() -> {
                SubLevelSchematicSerializationContext.setCurrentContext(null);
                throw new IllegalArgumentException("invalid mapping");
            });
            assertSame(outer, SubLevelSchematicSerializationContext.getCurrentContext());
        });
        assertNull(SubLevelSchematicSerializationContext.getCurrentContext());
    }

    @Test
    void successfulAndFatalSchematicExitsBothClearMappings() {
        var context = new SubLevelSchematicSerializationContext(SubLevelSchematicSerializationContext.Type.PLACE, null);
        SubLevelAllocationTracker.runSchematicPlacement(() -> SubLevelSchematicSerializationContext.setCurrentContext(context));
        assertNull(SubLevelSchematicSerializationContext.getCurrentContext());
        var error = new AssertionError("placement interrupted");
        assertSame(error, assertThrows(AssertionError.class, () -> SubLevelAllocationTracker.runSchematicPlacement(() -> {
            SubLevelSchematicSerializationContext.setCurrentContext(context);
            throw error;
        })));
        assertNull(SubLevelSchematicSerializationContext.getCurrentContext());
    }
}
