// Formal-Spec: formal/SableBetterTpsVerify/VoxelMaterialDedup.lean sha256:3a1d41d3c7a6b45acbbc093c8ff3b4c40707fb1fbf3790197a02f1779b3f8f29
package com.moepus.sablebettertps.mixin.rapier;

import dev.ryanhcode.sable.physics.impl.rapier.Rapier3D;
import org.spongepowered.asm.mixin.Mixin;
import org.spongepowered.asm.mixin.gen.Invoker;

@Mixin(value = Rapier3D.class, remap = false)
public interface RapierContraptionAccess {
    @Invoker("createKinematicContraption")
    static void create(long scene, int mount, int id, double[] pose) { throw new AssertionError(); }

    @Invoker("removeKinematicContraption")
    static void remove(long scene, int id) { throw new AssertionError(); }

    @Invoker("addKinematicContraptionChunkSection")
    static void upload(long scene, int id, int x, int y, int z, int[] blocks) { throw new AssertionError(); }

    @Invoker("setKinematicContraptionTransform")
    static void transform(long scene, int id, double[] com, double[] pose, double[] velocity) { throw new AssertionError(); }

    @Invoker("setLocalBounds")
    static void bounds(long scene, int id, int x, int y, int z, int maxX, int maxY, int maxZ) { throw new AssertionError(); }
}
