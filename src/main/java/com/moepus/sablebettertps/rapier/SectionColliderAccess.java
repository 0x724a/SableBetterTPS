// Formal-Spec: formal/SableBetterTpsVerify/VoxelMaterialDedup.lean sha256:3a1d41d3c7a6b45acbbc093c8ff3b4c40707fb1fbf3790197a02f1779b3f8f29
package com.moepus.sablebettertps.rapier;

import dev.ryanhcode.sable.api.block.BlockWithSubLevelCollisionCallback;
import dev.ryanhcode.sable.mixinterface.block_properties.BlockStateExtension;
import dev.ryanhcode.sable.physics.chunk.VoxelNeighborhoodState;
import java.lang.invoke.MethodHandles;
import java.lang.invoke.VarHandle;
import net.minecraft.core.BlockPos;
import net.minecraft.world.level.BlockGetter;
import net.minecraft.world.level.block.state.BlockState;

public interface SectionColliderAccess {
    int NEIGHBOR_FULL_FLAG = 0x0000_0100;
    int CENTER_DYNAMIC_FLAG = 0x0000_0200;
    int CORNER_BYTE = 0x0000_0003;
    int STATIC_MASK = 0xFFFF_00FF;
    int COLLIDER_MASK = 0xFFFF_0000;
    int AXIS_STATES = 0x0401_0203;
    int MISS_SENTINEL = -1;

    final class DescriptorTable {
        private static final VarHandle KEYS = MethodHandles.arrayElementVarHandle(BlockState[].class);
        public static final DescriptorTable EMPTY = new DescriptorTable(new BlockState[1], new int[1], 0, 0);
        private static final int INITIAL_CAPACITY = 256;
        private static final int MAX_CAPACITY = 1 << 29;

        private final BlockState[] keys;
        private final int[] values;
        private final int mask;
        private volatile int size;

        private DescriptorTable(BlockState[] keys, int[] values, int mask, int size) {
            this.keys = keys;
            this.values = values;
            this.mask = mask;
            this.size = size;
        }

        private static int mix(int h) {
            h ^= h >>> 16;
            return h * 0x9E3779B9;
        }

        public int size() {
            return size;
        }

        public int capacity() {
            return keys.length;
        }

        public int find(BlockState state) {
            if (state == null) return MISS_SENTINEL;
            var ks = this.keys;
            int m = this.mask;
            int idx = mix(System.identityHashCode(state)) & m;
            while (true) {
                var k = (BlockState) KEYS.getAcquire(ks, idx);
                if (k == state) return this.values[idx];
                if (k == null) return MISS_SENTINEL;
                idx = (idx + 1) & m;
            }
        }

        public synchronized DescriptorTable withPut(BlockState state, int descriptor) {
            if (state == null || descriptor == MISS_SENTINEL || find(state) != MISS_SENTINEL) {
                return this;
            }
            if ((size + 1) * 2 <= keys.length) {
                int idx = mix(System.identityHashCode(state)) & mask;
                while (keys[idx] != null) {
                    idx = (idx + 1) & mask;
                }
                values[idx] = descriptor;
                KEYS.setRelease(keys, idx, state);
                size++;
                return this;
            }
            if (keys.length >= MAX_CAPACITY) {
                return this;
            }
            int nextCap = keys.length == 1 ? INITIAL_CAPACITY : keys.length << 1;
            int nextMask = nextCap - 1;
            var nextKeys = new BlockState[nextCap];
            var nextValues = new int[nextCap];
            for (int i = 0; i < keys.length; i++) {
                var k = keys[i];
                if (k != null) {
                    insertFresh(nextKeys, nextValues, nextMask, k, values[i]);
                }
            }
            insertFresh(nextKeys, nextValues, nextMask, state, descriptor);
            return new DescriptorTable(nextKeys, nextValues, nextMask, size + 1);
        }

        private static void insertFresh(BlockState[] ks, int[] vs, int m, BlockState state, int descriptor) {
            int idx = mix(System.identityHashCode(state)) & m;
            while (ks[idx] != null) {
                idx = (idx + 1) & m;
            }
            ks[idx] = state;
            vs[idx] = descriptor;
        }
    }

    int sablebettertps$packedId(BlockState state);

    default DescriptorTable sablebettertps$descriptorTable() {
        return DescriptorTable.EMPTY;
    }

    default int sablebettertps$descriptor(BlockGetter getter, BlockState state) {
        return computeDescriptor(getter, state, sablebettertps$packedId(state));
    }

    static int computeDescriptor(BlockGetter getter, BlockState state, int packedId) {
        int id = (packedId & 0xFFFF) << 16;
        boolean liquid = VoxelNeighborhoodState.isLiquid(state);
        boolean solid = !state.isAir() && VoxelNeighborhoodState.isSolid(getter, BlockPos.ZERO, state);
        boolean solidFull = solid && VoxelNeighborhoodState.isFullBlock(getter, BlockPos.ZERO, state);
        int flags = solidFull ? NEIGHBOR_FULL_FLAG : 0;
        if (liquid || (solid && !solidFull) || hasCollisionCallback(state)) {
            return id | flags | CORNER_BYTE;
        }
        if (!solid) {
            return id;
        }
        return id | flags | CENTER_DYNAMIC_FLAG;
    }

    static boolean hasCollisionCallback(BlockState state) {
        if (state.getBlock() instanceof BlockWithSubLevelCollisionCallback callback) {
            return callback.sable$getCallback() != null;
        }
        return state instanceof BlockStateExtension && BlockWithSubLevelCollisionCallback.hasCallback(state);
    }

    static int packVoxel(int centerDesc, int xn, int xp, int yn, int yp, int zn, int zp) {
        if ((centerDesc & CENTER_DYNAMIC_FLAG) == 0) {
            return centerDesc & STATIC_MASK;
        }
        int axes = (((xn & xp) >>> 8) & 1) + (((yn & yp) >>> 8) & 1) + (((zn & zp) >>> 8) & 1);
        return (centerDesc & COLLIDER_MASK) | ((AXIS_STATES >>> (axes << 3)) & 0xFF);
    }
}
