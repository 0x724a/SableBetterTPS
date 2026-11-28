// Formal-Spec: formal/SableBetterTpsVerify/VoxelMaterialDedup.lean sha256:3a1d41d3c7a6b45acbbc093c8ff3b4c40707fb1fbf3790197a02f1779b3f8f29
package com.moepus.sablebettertps.rapier;

import dev.ryanhcode.sable.api.physics.callback.BlockSubLevelCollisionCallback;

/**
 * Explicit contract for collision callback wrappers whose collision response depends solely on their
 * wrapper class sequence and unwrapped inner callback (never on wrapper instance identity).
 */
public interface TransparentCollisionCallback extends BlockSubLevelCollisionCallback {
    BlockSubLevelCollisionCallback sablebettertps$unwrapCallback();
}
