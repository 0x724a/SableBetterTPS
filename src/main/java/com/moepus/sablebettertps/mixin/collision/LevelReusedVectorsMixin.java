// Formal-Spec: formal/SableBetterTpsVerify/EntityCollisionPrune.lean sha256:58c466b13dad64b32a6fd25b30bc78326b084be46844ba0b3cb352a102782a21
package com.moepus.sablebettertps.mixin.collision;

import com.moepus.sablebettertps.collision.CollisionFrameStack;
import com.moepus.sablebettertps.collision.CollisionScratchAccess;
import dev.ryanhcode.sable.api.math.LevelReusedVectors;
import org.spongepowered.asm.mixin.Mixin;
import org.spongepowered.asm.mixin.Unique;

@Mixin(value = LevelReusedVectors.class, priority = 900, remap = false)
abstract class LevelReusedVectorsMixin implements CollisionScratchAccess {
    @Unique
    private volatile Thread sablebettertps$ownerThread;

    @Unique
    private CollisionFrameStack sablebettertps$ownerStack;

    @Unique
    private volatile ThreadLocal<CollisionFrameStack> sablebettertps$foreignStacks;

    @Override
    public CollisionFrameStack sablebettertps$frameStack() {
        Thread current = Thread.currentThread();
        Thread owner = sablebettertps$ownerThread;
        if (owner == current) {
            return sablebettertps$ownerStack;
        }
        synchronized (this) {
            if (sablebettertps$ownerThread == null) {
                sablebettertps$ownerStack = new CollisionFrameStack();
                sablebettertps$ownerThread = current;
                return sablebettertps$ownerStack;
            }
            if (sablebettertps$ownerThread == current) {
                return sablebettertps$ownerStack;
            }
            ThreadLocal<CollisionFrameStack> tl = sablebettertps$foreignStacks;
            if (tl == null) {
                tl = ThreadLocal.withInitial(CollisionFrameStack::new);
                sablebettertps$foreignStacks = tl;
            }
            return tl.get();
        }
    }
}
