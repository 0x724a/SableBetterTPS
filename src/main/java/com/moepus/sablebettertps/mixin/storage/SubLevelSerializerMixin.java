// Formal-Spec: formal/SableBetterTpsVerify/TwoPhaseStorage.lean sha256:2e776df03c02a85dcdde8f4a82556fa00770215f093e7ac86d5662f1953f4554
package com.moepus.sablebettertps.mixin.storage;

import com.moepus.sablebettertps.storage.SubLevelCodec;
import dev.ryanhcode.sable.sublevel.ServerSubLevel;
import dev.ryanhcode.sable.sublevel.storage.serialization.SubLevelSerializer;
import dev.ryanhcode.sable.sublevel.storage.serialization.SubLevelData;
import net.minecraft.server.level.ServerLevel;
import java.util.List;
import java.util.UUID;
import net.minecraft.nbt.*;
import org.spongepowered.asm.mixin.*;

@Mixin(value = SubLevelSerializer.class, priority = 900, remap = false)
abstract class SubLevelSerializerMixin {
    /**
     * @author MoePus
     * @reason Filter self-dependencies and serialize with a valid rotation center.
     */
    @Overwrite
    public static SubLevelData toData(ServerSubLevel sub, List<UUID> dependencies) {
        return SubLevelCodec.toData(sub, dependencies);
    }

    /**
     * @author MoePus
     * @reason Decode sub-level metadata into a mutable dependency list.
     */
    @Overwrite
    public static SubLevelData fromData(CompoundTag tag) {
        return SubLevelCodec.fromData(tag);
    }

    /**
     * @author MoePus
     * @reason Validate metadata and unwind incomplete registrations without losing saved slots.
     */
    @Overwrite
    public static ServerSubLevel fullyLoad(ServerLevel level, SubLevelData data) {
        return SubLevelCodec.decodeAndInstantiate(level, data).subLevelOrNull();
    }
}
