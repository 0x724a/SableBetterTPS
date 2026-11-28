// Formal-Spec: formal/SableBetterTpsVerify/EntityCollisionPrune.lean sha256:58c466b13dad64b32a6fd25b30bc78326b084be46844ba0b3cb352a102782a21
package com.moepus.sablebettertps.rapier;

import java.util.IdentityHashMap;
import java.util.function.Supplier;

public final class ScratchPool<T> {
    private final Object[] free;
    private final IdentityHashMap<T, Boolean> inUse = new IdentityHashMap<>();
    private final Supplier<T> factory;
    private int size;

    public ScratchPool(int capacity, Supplier<T> factory) {
        this.free = new Object[capacity];
        this.factory = factory;
    }

    @SuppressWarnings("unchecked")
    public synchronized T acquire() {
        T item;
        if (size > 0) {
            int idx = --size;
            item = (T) free[idx];
            free[idx] = null;
        } else {
            item = factory.get();
        }
        inUse.put(item, Boolean.TRUE);
        return item;
    }

    public synchronized void release(T item) {
        if (item == null || inUse.remove(item) == null) {
            return;
        }
        if (size < free.length) {
            free[size++] = item;
        }
    }
}
