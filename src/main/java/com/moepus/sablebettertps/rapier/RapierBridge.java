// Formal-Spec: formal/SableBetterTpsVerify/VoxelMaterialDedup.lean sha256:3a1d41d3c7a6b45acbbc093c8ff3b4c40707fb1fbf3790197a02f1779b3f8f29
package com.moepus.sablebettertps.rapier;

import dev.ryanhcode.sable.physics.impl.rapier.Rapier3D;
import java.lang.invoke.MethodHandle;
import java.lang.invoke.MethodHandles;
import java.lang.invoke.MethodType;

public final class RapierBridge {
    private static final MethodHandle MOTION = entry("tryReadBodyMotion", "(JI[D)Z");
    private static final MethodHandle REMOVE = entry("removeOwnedChunk", "(JIIII)V");
    private static final MethodHandle STATES = entry("readBodyStatesBatch", "(J[II[D)I");
    private static final MethodHandle MATERIAL = entry("createVoxelMaterial", "(DDDZLjava/lang/Object;[D)I");

    private RapierBridge() {}

    private static MethodHandle entry(String name, String descriptor) {
        try {
            return MethodHandles.publicLookup().findStatic(Rapier3D.class, name,
                    MethodType.fromMethodDescriptorString(descriptor, Rapier3D.class.getClassLoader()));
        } catch (ReflectiveOperationException ex) {
            throw new ExceptionInInitializerError(ex);
        }
    }

    public static boolean tryReadBodyMotion(long scene, int id, double[] out) {
        try {
            return (boolean) MOTION.invokeExact(scene, id, out);
        } catch (RuntimeException | Error ex) { throw ex; }
        catch (Throwable ex) { throw new AssertionError(ex); }
    }

    public static void removeOwnedChunk(long scene, int x, int y, int z, int owner) {
        try {
            REMOVE.invokeExact(scene, x, y, z, owner);
        } catch (RuntimeException | Error ex) { throw ex; }
        catch (Throwable ex) { throw new AssertionError(ex); }
    }

    public static int readBodyStatesBatch(long scene, int[] ids, int count, double[] out) {
        try {
            return (int) STATES.invokeExact(scene, ids, count, out);
        } catch (RuntimeException | Error ex) { throw ex; }
        catch (Throwable ex) { throw new AssertionError(ex); }
    }

    static int createVoxelMaterial(double friction, double volume, double restitution, boolean fluid,
                                   Object callback, double[] boxes) {
        try {
            return (int) MATERIAL.invokeExact(friction, volume, restitution, fluid, callback, boxes);
        } catch (RuntimeException | Error ex) { throw ex; }
        catch (Throwable ex) { throw new AssertionError(ex); }
    }
}
