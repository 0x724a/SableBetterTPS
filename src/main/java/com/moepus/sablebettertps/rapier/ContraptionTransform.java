package com.moepus.sablebettertps.rapier;

import dev.ryanhcode.sable.api.sublevel.KinematicContraption;
import dev.ryanhcode.sable.sublevel.ServerSubLevel;
import dev.ryanhcode.sable.util.SableMathUtils;
import org.joml.Quaterniond;
import org.joml.Vector3d;

public final class ContraptionTransform {
    public final int id;
    public final double[] pose = new double[7], velocity = new double[6], center = new double[3];
    private final Vector3d pos = new Vector3d(), linear = new Vector3d(), angular = new Vector3d();
    private final Quaterniond rot = new Quaterniond(), relative = new Quaterniond();
    public Integer mountId;

    public ContraptionTransform(int id) { this.id = id; }

    public boolean update(KinematicContraption body, ServerSubLevel parent, double partial, boolean bind) {
        linear.set(body.sable$getPosition(partial - 1));
        relative.set(body.sable$getOrientation(partial - 1));
        pos.set(body.sable$getPosition(partial));
        rot.set(body.sable$getOrientation(partial));
        pos.sub(linear, linear).mul(20);
        SableMathUtils.getAngularVelocity(relative, rot, angular).mul(20);
        rot.transformInverse(linear);
        rot.transformInverse(angular);
        if (parent != null) pos.sub(parent.getMassTracker().getCenterOfMass());
        var com = body.sable$getMassTracker().getCenterOfMass();

        if (!bind && com.x() == center[0] && com.y() == center[1] && com.z() == center[2]
                && pos.distanceSquared(pose[0], pose[1], pose[2]) <= 1e-14
                && linear.distanceSquared(velocity[0], velocity[1], velocity[2]) <= 1e-14
                && angular.distanceSquared(velocity[3], velocity[4], velocity[5]) <= 1e-14
                && rot.div(relative.set(pose[3], pose[4], pose[5], pose[6]), relative).angle() <= 1e-14) return false;
        center[0] = com.x(); center[1] = com.y(); center[2] = com.z();
        pose[0] = pos.x; pose[1] = pos.y; pose[2] = pos.z;
        pose[3] = rot.x; pose[4] = rot.y; pose[5] = rot.z; pose[6] = rot.w;
        velocity[0] = linear.x; velocity[1] = linear.y; velocity[2] = linear.z;
        velocity[3] = angular.x; velocity[4] = angular.y; velocity[5] = angular.z;
        return true;
    }
}
