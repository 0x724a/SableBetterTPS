// Formal-Spec: formal/SableBetterTpsVerify/AllocationScope.lean sha256:b0e69a183e4d456f2b63ec1c71aa886407ac03dfa45f61bddd9e07687c65b73e
package com.moepus.sablebettertps.mixin.compat.create;

import com.llamalad7.mixinextras.injector.wrapmethod.WrapMethod;
import com.llamalad7.mixinextras.injector.wrapoperation.Operation;
import com.moepus.sablebettertps.assembly.SubLevelAllocationTracker;
import com.simibubi.create.content.schematics.packet.SchematicPlacePacket;
import net.minecraft.server.level.ServerPlayer;
import org.spongepowered.asm.mixin.Mixin;

@Mixin(value = SchematicPlacePacket.class, priority = 1500, remap = false)
abstract class SchematicPlacePacketMixin {
    @WrapMethod(method = "handle")
    private void sablebettertps$placeSchematic(ServerPlayer player, Operation<Void> original) {
        if (player == null) {
            original.call(player);
            return;
        }

        SubLevelAllocationTracker.runSchematicPlacement(() -> original.call(player));
    }
}
