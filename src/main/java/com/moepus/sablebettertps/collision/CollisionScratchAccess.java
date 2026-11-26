// Formal-Spec: formal/SableBetterTpsVerify/EntityCollisionPrune.lean sha256:58c466b13dad64b32a6fd25b30bc78326b084be46844ba0b3cb352a102782a21
package com.moepus.sablebettertps.collision;

import dev.ryanhcode.sable.sublevel.SubLevel;
import org.joml.Quaterniondc;

public interface CollisionScratchAccess {
    CollisionFrameStack sablebettertps$frameStack();

    default void sablebettertps$enterScope() {
        sablebettertps$frameStack().enterScope();
    }

    default void sablebettertps$exitScope() {
        sablebettertps$frameStack().exitScope();
    }

    default void sablebettertps$setCustomOrientation(Quaterniondc orientation) {
        sablebettertps$frameStack().setCustomOrientation(orientation);
    }

    default Quaterniondc sablebettertps$customOrientation() {
        return sablebettertps$frameStack().customOrientation();
    }

    default void sablebettertps$setTrackingSubLevel(SubLevel tracking) {
        sablebettertps$frameStack().setTrackingSubLevel(tracking);
    }

    default SubLevel sablebettertps$trackingSubLevel() {
        return sablebettertps$frameStack().trackingSubLevel();
    }

    default void sablebettertps$setActiveSubLevel(SubLevel active) {
        sablebettertps$frameStack().setActiveSubLevel(active);
    }

    default SubLevel sablebettertps$activeSubLevel() {
        return sablebettertps$frameStack().activeSubLevel();
    }

    default SparseBlockPositions sablebettertps$currentPositions() {
        return sablebettertps$frameStack().currentPositions();
    }
}
