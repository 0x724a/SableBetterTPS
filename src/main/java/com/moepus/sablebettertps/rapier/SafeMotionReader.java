package com.moepus.sablebettertps.rapier;

import dev.ryanhcode.sable.api.physics.PhysicsPipelineBody;
import org.joml.Vector3d;

public interface SafeMotionReader {
    boolean sablebettertps$tryReadBodyMotion(PhysicsPipelineBody body, Vector3d linearOut, Vector3d angularOut);
}
