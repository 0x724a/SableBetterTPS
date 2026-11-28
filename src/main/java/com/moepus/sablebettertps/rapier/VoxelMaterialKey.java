// Formal-Spec: formal/SableBetterTpsVerify/VoxelMaterialDedup.lean sha256:3a1d41d3c7a6b45acbbc093c8ff3b4c40707fb1fbf3790197a02f1779b3f8f29
package com.moepus.sablebettertps.rapier;

import dev.ryanhcode.sable.api.physics.callback.BlockSubLevelCollisionCallback;
import java.lang.ref.Reference;
import java.lang.ref.ReferenceQueue;
import java.lang.ref.WeakReference;
import java.lang.reflect.Field;
import java.lang.reflect.Modifier;
import java.util.*;
import net.minecraft.world.phys.AABB;
import net.minecraft.world.phys.shapes.VoxelShape;

public final class VoxelMaterialKey {
    private static final String LOCONAUTICS_PLATE_GRACE =
            "com.lycoris.loconautics.common.turntable.PlateGraceCallback";

    private static final Map<Signature, VoxelMaterialKey> STATIC = new HashMap<>();
    private static final ReferenceQueue<Object> DEAD_LEAVES = new ReferenceQueue<>();
    private static final Map<IdentityWeakKey, Map<Signature, RegisteredSlot>> BY_LEAF = new HashMap<>();

    private static final class IdentityWeakKey extends WeakReference<Object> {
        private final int hash;

        IdentityWeakKey(Object referent, ReferenceQueue<Object> queue) {
            super(referent, queue);
            this.hash = System.identityHashCode(referent);
        }

        @Override
        public int hashCode() {
            return hash;
        }

        @Override
        public boolean equals(Object obj) {
            if (this == obj) return true;
            if (!(obj instanceof IdentityWeakKey other) || hash != other.hash) return false;
            Object a = get();
            return a != null && a == other.get();
        }
    }

    private static void expungeStaleLeaves() {
        for (Reference<?> ref; (ref = DEAD_LEAVES.poll()) != null;) {
            BY_LEAF.remove(ref);
        }
    }

    private static final Comparator<AABB> ORDER = Comparator.comparingDouble((AABB b) -> b.minX)
            .thenComparingDouble(b -> b.minY).thenComparingDouble(b -> b.minZ)
            .thenComparingDouble(b -> b.maxX).thenComparingDouble(b -> b.maxY).thenComparingDouble(b -> b.maxZ);
    private static final AABB UNIT = new AABB(0, 0, 0, 1, 1, 1);
    public static final VoxelMaterialKey EMPTY = new VoxelMaterialKey(0, 0, 0, false, null, new double[0]);

    private record UnwrappedCallback(List<Class<?>> wrapperTypes, Object leafOwner) {}

    private record Signature(double friction, double volume, double restitution, boolean fluid,
                             List<Class<?>> wrapperTypes, double[] boxes) {
        @Override
        public boolean equals(Object obj) {
            return obj instanceof Signature s
                    && Double.compare(friction, s.friction) == 0
                    && Double.compare(volume, s.volume) == 0
                    && Double.compare(restitution, s.restitution) == 0
                    && fluid == s.fluid
                    && wrapperTypes.equals(s.wrapperTypes)
                    && Arrays.equals(boxes, s.boxes);
        }

        @Override
        public int hashCode() {
            int h = 31 * Double.hashCode(friction) + Double.hashCode(volume);
            h = 31 * h + Double.hashCode(restitution);
            h = 31 * h + Boolean.hashCode(fluid);
            return 31 * (31 * h + wrapperTypes.hashCode()) + Arrays.hashCode(boxes);
        }
    }

    private static final class RegisteredSlot {
        final int packedId;
        final Receiver receiver;
        WeakReference<VoxelMaterialKey> canonical;

        RegisteredSlot(int packedId, Receiver receiver, VoxelMaterialKey key) {
            this.packedId = packedId;
            this.receiver = receiver;
            this.canonical = new WeakReference<>(key);
        }
    }

    private static final ClassValue<Optional<Field>> TRANSPARENT_FIELD = new ClassValue<>() {
        @Override
        protected Optional<Field> computeValue(Class<?> type) {
            if (!LOCONAUTICS_PLATE_GRACE.equals(type.getName())) {
                return Optional.empty();
            }
            try {
                if (type.isSynthetic() || type.getMethod("equals", Object.class).getDeclaringClass() != Object.class) {
                    return Optional.empty();
                }
                Field field = null;
                for (var c = type; c != null; c = c.getSuperclass()) {
                    for (var f : c.getDeclaredFields()) {
                        if (Modifier.isStatic(f.getModifiers())) continue;
                        if (field != null || !Modifier.isFinal(f.getModifiers())
                                || f.getType() != BlockSubLevelCollisionCallback.class) {
                            return Optional.empty();
                        }
                        field = f;
                    }
                }
                return field != null && field.trySetAccessible() ? Optional.of(field) : Optional.empty();
            } catch (ReflectiveOperationException | SecurityException ex) {
                return Optional.empty();
            }
        }
    };

    private static UnwrappedCallback resolveCallback(BlockSubLevelCollisionCallback callback) {
        if (callback == null) {
            return new UnwrappedCallback(List.of(), null);
        }
        var types = new ArrayList<Class<?>>();
        var seen = new IdentityHashMap<Object, Boolean>();
        BlockSubLevelCollisionCallback cur = callback;
        while (cur != null) {
            if (cur instanceof TransparentCollisionCallback transparent) {
                if (seen.put(cur, Boolean.TRUE) != null) {
                    return new UnwrappedCallback(List.of(), callback);
                }
                types.add(cur.getClass());
                cur = transparent.sablebettertps$unwrapCallback();
                continue;
            }
            var field = TRANSPARENT_FIELD.get(cur.getClass());
            if (field.isPresent()) {
                if (seen.put(cur, Boolean.TRUE) != null) {
                    return new UnwrappedCallback(List.of(), callback);
                }
                types.add(cur.getClass());
                try {
                    cur = (BlockSubLevelCollisionCallback) field.get().get(cur);
                    continue;
                } catch (IllegalAccessException ex) {
                    return new UnwrappedCallback(List.of(), callback);
                }
            }
            break;
        }
        return new UnwrappedCallback(List.copyOf(types), cur);
    }

    // Native material slots live for the process; Receiver never strongly retains a stateful leaf callback.
    private static final class Receiver {
        private volatile WeakReference<BlockSubLevelCollisionCallback> target;

        Receiver(BlockSubLevelCollisionCallback callback) {
            this.target = new WeakReference<>(callback);
        }

        void bind(BlockSubLevelCollisionCallback callback) {
            this.target = new WeakReference<>(callback);
        }

        @SuppressWarnings("unused")
        public double[] onCollision(int x, int y, int z, int a, int b, int c, double u, double v, double w,
                                    double impact, boolean other) {
            var cb = target.get();
            return cb == null ? new double[4] : cb.onCollision(x, y, z, a, b, c, u, v, w, impact, other);
        }
    }

    private final Signature signature;
    private final BlockSubLevelCollisionCallback callback;
    private final Object leafOwner;
    private int packedId;

    private VoxelMaterialKey(double friction, double volume, double restitution, boolean fluid,
                             BlockSubLevelCollisionCallback callback, double[] boxes) {
        double rf = real(friction);
        double rv = real(volume);
        double rr = real(restitution);
        UnwrappedCallback unwrapped = resolveCallback(callback);
        this.signature = new Signature(rf, rv, rr, fluid, unwrapped.wrapperTypes(), boxes);
        this.callback = callback;
        this.leafOwner = unwrapped.leafOwner();
    }

    private static double real(double value) {
        float rounded = (float) value;
        if (!Float.isFinite(rounded)) throw new IllegalArgumentException("Non-finite voxel material value: " + value);
        return rounded == 0 ? 0 : rounded;
    }

    public static VoxelMaterialKey of(double friction, double volume, double restitution, boolean fluid,
                                      BlockSubLevelCollisionCallback callback, VoxelShape shape) {
        var boxes = shape.toAabbs().stream().filter(UNIT::intersects).map(UNIT::intersect)
                .map(b -> new AABB(real(b.minX), real(b.minY), real(b.minZ), real(b.maxX), real(b.maxY), real(b.maxZ)))
                .sorted(ORDER).toList();
        double[] flat = new double[6 * boxes.size()];
        int i = 0;
        for (var b : boxes) {
            flat[i++] = b.minX;
            flat[i++] = b.minY;
            flat[i++] = b.minZ;
            flat[i++] = b.maxX;
            flat[i++] = b.maxY;
            flat[i++] = b.maxZ;
        }
        return new VoxelMaterialKey(friction, volume, restitution, fluid, callback, flat);
    }

    public VoxelMaterialKey shared() {
        synchronized (STATIC) {
            expungeStaleLeaves();
            if (leafOwner == null) {
                var existing = STATIC.get(signature);
                if (existing != null) return existing;
                registerNewSlot();
                STATIC.put(signature, this);
                return this;
            }
            var probe = new IdentityWeakKey(leafOwner, null);
            var bySig = BY_LEAF.get(probe);
            if (bySig == null) {
                bySig = new HashMap<>();
                BY_LEAF.put(new IdentityWeakKey(leafOwner, DEAD_LEAVES), bySig);
            }
            var slot = bySig.get(signature);
            if (slot != null) {
                var liveKey = slot.canonical.get();
                if (liveKey != null) return liveKey;
                this.packedId = slot.packedId;
                if (slot.receiver != null) slot.receiver.bind(callback);
                slot.canonical = new WeakReference<>(this);
                return this;
            }
            Receiver receiver = registerNewSlot();
            bySig.put(signature, new RegisteredSlot(packedId, receiver, this));
            return this;
        }
    }

    public int packedId() { return packedId; }

    private Receiver registerNewSlot() {
        if (signature.boxes.length == 0) {
            return null;
        }
        Receiver receiver = callback == null ? null : new Receiver(callback);
        int handle = RapierBridge.createVoxelMaterial(
                signature.friction, signature.volume, signature.restitution, signature.fluid, receiver, signature.boxes);
        if (handle < 0 || handle >= 65535) {
            throw new IllegalStateException("Cannot register Rapier voxel material: " + handle);
        }
        packedId = handle + 1;
        return receiver;
    }

    @Override
    public boolean equals(Object obj) {
        return obj instanceof VoxelMaterialKey k
                && leafOwner == k.leafOwner
                && signature.equals(k.signature);
    }

    @Override
    public int hashCode() {
        return 31 * System.identityHashCode(leafOwner) + signature.hashCode();
    }
}
