// Formal-Spec: formal/SableBetterTpsVerify/VoxelMaterialDedup.lean sha256:3a1d41d3c7a6b45acbbc093c8ff3b4c40707fb1fbf3790197a02f1779b3f8f29
package com.moepus.sablebettertps.mixin.rapier;

import com.llamalad7.mixinextras.injector.wrapoperation.Operation;
import com.llamalad7.mixinextras.injector.wrapoperation.WrapOperation;
import com.moepus.sablebettertps.MixinPlugin;
import com.moepus.sablebettertps.SableBetterTps;
import dev.ryanhcode.sable.physics.impl.rapier.Rapier3D;
import java.io.InputStream;
import org.spongepowered.asm.mixin.Mixin;
import org.spongepowered.asm.mixin.Overwrite;
import org.spongepowered.asm.mixin.injection.At;

@Mixin(value = Rapier3D.class, remap = false)
abstract class Rapier3DMixin {
    private static native boolean tryReadBodyMotion(long sceneHandle, int bodyID, double[] out);

    private static native void removeOwnedChunk(long sceneHandle, int x, int y, int z, int ownerId);
    private static native int readBodyStatesBatch(long sceneHandle, int[] ids, int count, double[] out);
    private static native int createVoxelMaterial(double friction, double volume, double restitution, boolean isFluid,
                                                  Object callback, double[] boxes);

    /**
     * @author MoePus
     * @reason Load the same architecture entry selected when enabling the native bridge.
     */
    @Overwrite
    private static String getNativeName() {
        return MixinPlugin.nativeEntry(System.getProperty("os.name"), System.getProperty("os.arch"));
    }

    @WrapOperation(method = "loadLibrary", at = @At(value = "INVOKE",
            target = "Ljava/lang/Class;getResourceAsStream(Ljava/lang/String;)Ljava/io/InputStream;"))
    private static InputStream sablebettertps$nativeArchive(Class<?> instance, String path, Operation<InputStream> original) {
        return SableBetterTps.class.getResourceAsStream(path);
    }
}
