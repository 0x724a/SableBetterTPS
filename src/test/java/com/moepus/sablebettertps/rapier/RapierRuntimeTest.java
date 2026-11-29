package com.moepus.sablebettertps.rapier;

import com.moepus.sablebettertps.storage.HoldingFixture;
import com.moepus.sablebettertps.storage.WovenClasses;
import dev.ryanhcode.sable.api.block.BlockWithSubLevelCollisionCallback;
import dev.ryanhcode.sable.api.physics.PhysicsPipeline;
import dev.ryanhcode.sable.api.physics.callback.BlockSubLevelCollisionCallback;
import dev.ryanhcode.sable.api.physics.mass.MassTracker;
import dev.ryanhcode.sable.api.sublevel.KinematicContraption;
import dev.ryanhcode.sable.api.sublevel.ServerSubLevelContainer;
import dev.ryanhcode.sable.companion.math.Pose3d;
import dev.ryanhcode.sable.physics.chunk.VoxelNeighborhoodState;
import dev.ryanhcode.sable.physics.impl.rapier.*;
import dev.ryanhcode.sable.physics.impl.rapier.collider.*;
import dev.ryanhcode.sable.sublevel.ServerSubLevel;
import dev.ryanhcode.sable.sublevel.system.SubLevelPhysicsSystem;
import it.unimi.dsi.fastutil.ints.Int2ObjectOpenHashMap;
import java.lang.reflect.*;
import java.nio.file.Path;
import java.util.*;
import java.util.concurrent.*;
import java.util.concurrent.atomic.AtomicInteger;
import net.minecraft.core.BlockPos;
import net.minecraft.core.SectionPos;
import net.minecraft.world.level.EmptyBlockGetter;
import net.minecraft.world.level.block.Block;
import net.minecraft.world.level.block.Blocks;
import net.minecraft.world.level.block.state.BlockBehaviour;
import net.minecraft.world.level.block.state.BlockState;
import net.minecraft.world.level.chunk.LevelChunk;
import net.minecraft.world.level.chunk.LevelChunkSection;
import net.minecraft.world.phys.shapes.Shapes;
import org.joml.Quaterniond;
import org.joml.Vector3d;
import org.junit.jupiter.api.*;
import org.junit.jupiter.api.io.TempDir;
import org.objectweb.asm.tree.*;
import static org.junit.jupiter.api.Assertions.*;

public class RapierRuntimeTest {
    @Test void preservesNativeAndShapeCallSites(@TempDir Path dir) throws Throwable { WovenClasses.run(getClass(), "sites", dir); }
    @Test void registersUniqueMaterialsAcrossThreads(@TempDir Path dir) throws Throwable { WovenClasses.run(getClass(), "materials", dir); }
    @Test void readsBatchedPosesAndCurrentMotion(@TempDir Path dir) throws Throwable { WovenClasses.run(getClass(), "states", dir); }
    @Test void releasesFailedStep(@TempDir Path dir) throws Throwable { WovenClasses.run(getClass(), "guard", dir); }
    @Test void comparesCompleteContraptionTransforms(@TempDir Path dir) throws Throwable { WovenClasses.run(getClass(), "transforms", dir); }

    @Test void rebindsCollidersWhenTheMountChanges(@TempDir Path dir) throws Throwable { WovenClasses.run(getClass(), "mounts", dir); }
    @Test void nestedSectionUploadsKeepBothArrays(@TempDir Path dir) throws Throwable { WovenClasses.run(getClass(), "sections", dir); }

    static void mounts(Path dir) throws Throwable { NativeFixture.run("switchMount"); }
    static void sections(Path dir) throws Throwable { NativeFixture.run("packSections"); }

    static void materials(Path dir) throws Throwable { NativeFixture.run("bake"); }
    static void states(Path dir) throws Throwable { NativeFixture.run("readStates"); }

    static void sites(Path dir) throws Exception {
        var pipeline = WovenClasses.bytecode(RapierPhysicsPipeline.class);
        assertCall(pipeline, "handleChunkSectionAddition", Rapier3D.class, "addChunk", "(JIII[IZI)V");
        var ops = WovenClasses.bytecode(RapierPipelineOps.class);
        assertCall(ops, "handleBlockChange", Rapier3D.class, "changeBlock", "(JIIII)V");
        var bakery = WovenClasses.bytecode(VoxelMaterialBakery.class);
        assertCall(bakery, "buildPhysicsDataForBlock", dev.ryanhcode.sable.api.block.BlockSubLevelCollisionShape.class,
                "getSubLevelCollisionShape", "(Lnet/minecraft/world/level/BlockGetter;Lnet/minecraft/world/level/block/state/BlockState;)Lnet/minecraft/world/phys/shapes/VoxelShape;");
        assertCall(bakery, "buildPhysicsDataForBlock", BlockState.class, "getCollisionShape",
                "(Lnet/minecraft/world/level/BlockGetter;Lnet/minecraft/core/BlockPos;Lnet/minecraft/world/phys/shapes/CollisionContext;)Lnet/minecraft/world/phys/shapes/VoxelShape;");
        assertCall(bakery, "buildPhysicsDataForBlock", BlockWithSubLevelCollisionCallback.class,
                "sable$getCallback", "(Lnet/minecraft/world/level/block/state/BlockState;)Ldev/ryanhcode/sable/api/physics/callback/BlockSubLevelCollisionCallback;");
    }

    public static void assertCall(ClassNode node, String caller, Class<?> owner, String name, String desc) {
        assertTrue(node.methods.stream().filter(m -> m.name.equals(caller)).flatMap(m -> Arrays.stream(m.instructions.toArray()))
                .anyMatch(i -> i instanceof MethodInsnNode c && c.owner.equals(org.objectweb.asm.Type.getInternalName(owner))
                        && c.name.equals(name) && c.desc.equals(desc)), caller + " -> " + name + desc);
    }

    static final AtomicInteger registrations = new AtomicInteger();
    static double[] lastBoxes;
    static final Map<Integer, Object> registeredReceivers = new ConcurrentHashMap<>();
    public static int createVoxelMaterial(double friction, double volume, double restitution, boolean fluid, Object callback, double[] boxes) {
        lastBoxes = boxes.clone();
        if (friction < 0) return -1;
        int handle = registrations.getAndIncrement();
        if (callback != null) registeredReceivers.put(handle + 1, callback);
        return handle;
    }

    static void bake() throws Exception {
        var stone = Shapes.block();
        var bakery = new RapierVoxelColliderBakery(EmptyBlockGetter.INSTANCE);
        assertNull(bakery.getPhysicsDataForBlock(Blocks.AIR.defaultBlockState()));
        assertNull(new RapierVoxelColliderBakery(EmptyBlockGetter.INSTANCE).getPhysicsDataForBlock(Blocks.AIR.defaultBlockState()));
        assertEquals(0, registrations.get());
        try (var pool = Executors.newFixedThreadPool(8)) {
            var tasks = new ArrayList<Future<VoxelMaterialKey>>();
            for (int i = 0; i < 64; i++) tasks.add(pool.submit(() -> VoxelMaterialKey.of(1, 1, 0, false, null, stone).shared()));
            var material = tasks.getFirst().get();
            for (var task : tasks) assertSame(material, task.get());
            assertEquals(1, registrations.get());
            assertArrayEquals(new double[]{0, 0, 0, 1, 1, 1}, lastBoxes);
            assertSame(material, VoxelMaterialKey.of(Math.nextUp(1d), 1, -0.0, false, null,
                    Shapes.box(-0.5, 0, 0, 1.125, 1, 1)).shared());
            assertNotSame(material, VoxelMaterialKey.of(1, 1, 0, true, null, stone).shared());
            var compound = Shapes.or(Shapes.box(0, 0, 0, 0.25, 1, 1), Shapes.box(0.75, 0, 0, 1, 1, 1));
            var shape = VoxelMaterialKey.of(1, 1, 0, false, null, compound).shared();
            assertSame(shape, VoxelMaterialKey.of(1, 1, 0, false, null, Shapes.or(
                    Shapes.box(0, 0, 0, Math.nextUp(0.25), 1, 1), Shapes.box(0.75, 0, 0, 1, 1, 1))).shared());
            assertArrayEquals(new double[]{0, 0, 0, 0.25, 1, 1, 0.75, 0, 0, 1, 1, 1}, lastBoxes);

            var leaf = new Leaf();
            var first = VoxelMaterialKey.of(1, 1, 0, false, new DelegatingCallback(leaf), stone).shared();
            assertSame(first, VoxelMaterialKey.of(1, 1, 0, false, new DelegatingCallback(leaf), stone).shared());
            assertNotSame(first, VoxelMaterialKey.of(1, 1, 0, false, new DelegatingCallback(new Leaf()), stone).shared());

            // Non-transparent callback instances sharing the exact same inner field must NOT be merged
            var opaqueA = new OpaqueSameFieldCallback(leaf);
            var opaqueB = new OpaqueSameFieldCallback(leaf);
            assertNotSame(
                    VoxelMaterialKey.of(1, 1, 0, false, opaqueA, stone).shared(),
                    VoxelMaterialKey.of(1, 1, 0, false, opaqueB, stone).shared());

            // Distinct opaque callbacks overriding equals/hashCode to collide must NEVER share keys or native receivers
            var eqNone = new EqualHashOpaqueCallback(BlockSubLevelCollisionCallback.CollisionResult.NONE);
            var eqRemove = new EqualHashOpaqueCallback(new BlockSubLevelCollisionCallback.CollisionResult(new Vector3d(), true));
            assertEquals(eqNone, eqRemove);
            assertEquals(eqNone.hashCode(), eqRemove.hashCode());
            var emptyKeyA = VoxelMaterialKey.of(1, 1, 0, false, eqNone, Shapes.empty());
            var emptyKeyB = VoxelMaterialKey.of(1, 1, 0, false, eqRemove, Shapes.empty());
            assertNotEquals(emptyKeyA, emptyKeyB);
            assertNotSame(emptyKeyA.shared(), emptyKeyB.shared(),
                    "Distinct opaque callbacks with colliding equals/hashCode must not share empty VoxelMaterialKey");
            var solidKeyA = VoxelMaterialKey.of(1, 1, 0, false, eqNone, stone).shared();
            var solidKeyB = VoxelMaterialKey.of(1, 1, 0, false, eqRemove, stone).shared();
            assertNotSame(solidKeyA, solidKeyB);
            assertNotEquals(solidKeyA.packedId(), solidKeyB.packedId());
            var recvA = registeredReceivers.get(solidKeyA.packedId());
            var recvB = registeredReceivers.get(solidKeyB.packedId());
            var onCol = recvA.getClass().getMethod("onCollision",
                    int.class, int.class, int.class, int.class, int.class, int.class,
                    double.class, double.class, double.class, double.class, boolean.class);
            onCol.setAccessible(true);
            double[] outA = (double[]) onCol.invoke(recvA, 0, 0, 0, 1, 0, 0, 0d, 0d, 0d, 1d, false);
            double[] outB = (double[]) onCol.invoke(recvB, 0, 0, 0, 1, 0, 0, 0d, 0d, 0d, 1d, false);
            assertArrayEquals(eqNone.onCollision(0, 0, 0, 1, 0, 0, 0d, 0d, 0d, 1d, false), outA);
            assertArrayEquals(eqRemove.onCollision(0, 0, 0, 1, 0, 0, 0d, 0d, 0d, 1d, false), outB);
            assertFalse(Arrays.equals(outA, outB));

            // Stateless transparent wrapper (`inner == null`) and live-leaf callback survive bakery GC without re-registering
            var keptLeaf = new Leaf();
            int nullWrapPacked = VoxelMaterialKey.of(0.5, 1, 0, false, new DelegatingCallback(null), stone).shared().packedId();
            int liveLeafPacked = VoxelMaterialKey.of(0.5, 1, 0, false, new DelegatingCallback(keptLeaf), stone).shared().packedId();
            int regsBeforeGc = registrations.get();
            for (int g = 0; g < 3; g++) {
                System.gc();
                Thread.yield();
            }
            assertEquals(nullWrapPacked,
                    VoxelMaterialKey.of(0.5, 1, 0, false, new DelegatingCallback(null), stone).shared().packedId());
            assertEquals(liveLeafPacked,
                    VoxelMaterialKey.of(0.5, 1, 0, false, new DelegatingCallback(keptLeaf), stone).shared().packedId());
            assertEquals(regsBeforeGc, registrations.get(), "GC of transient keys must not re-register live/stateless native slots");

            var cycle = new DelegatingCallback(null);
            HoldingFixture.set(DelegatingCallback.class, cycle, "inner", cycle);
            assertSame(VoxelMaterialKey.of(1, 1, 0, false, cycle, stone).shared(), VoxelMaterialKey.of(1, 1, 0, false, cycle, stone).shared());
            var lasso = new DelegatingCallback(cycle);
            assertNotSame(first, VoxelMaterialKey.of(1, 1, 0, false, lasso, stone).shared());

            var field = RapierVoxelColliderBakery.class.getDeclaredField("sablebettertps$materials");
            field.setAccessible(true);
            @SuppressWarnings("unchecked")
            var entries = (Map<BlockState, VoxelMaterialKey>) field.get(bakery);
            assertSame(VoxelMaterialKey.EMPTY, entries.get(Blocks.AIR.defaultBlockState()));
            var access = (SectionColliderAccess) bakery;
            int before = registrations.get();
            assertEquals(0, access.sablebettertps$packedId(Blocks.AIR.defaultBlockState()));
            entries.put(Blocks.STONE.defaultBlockState(), material);
            entries.put(Blocks.DIRT.defaultBlockState(), material);
            HoldingFixture.set(RapierVoxelColliderBakery.class, bakery, "blockPhysicsDataBuilder",
                    (java.util.function.Function<BlockState, RapierVoxelColliderData>)
                            state -> new RapierVoxelColliderData(material.packedId() - 1));
            var shared = bakery.getPhysicsDataForBlock(Blocks.STONE.defaultBlockState());
            assertEquals(material.packedId() - 1, shared.handle());
            assertEquals(before, registrations.get());
            assertEquals(material.packedId(), access.sablebettertps$packedId(Blocks.STONE.defaultBlockState()));
            assertEquals(material.packedId(), access.sablebettertps$packedId(Blocks.DIRT.defaultBlockState()));

            // Open-addressed primitive DescriptorTable: EMPTY remains immutable, cold-cache insertion of 8,192 distinct
            // states allocates O(n) (< 1 MiB across doubling resizes, zero per-entry array cloning), and every existing
            // and newly inserted key remains reachable from its hash start slot.
            var tbl = SectionColliderAccess.DescriptorTable.EMPTY;
            assertEquals(SectionColliderAccess.MISS_SENTINEL, tbl.find(null));
            assertSame(tbl, tbl.withPut(null, 0));
            assertSame(tbl, tbl.withPut(Blocks.STONE.defaultBlockState(), SectionColliderAccess.MISS_SENTINEL));
            var synthStates = new BlockState[8192];
            for (int i = 0; i < synthStates.length; i++) {
                synthStates[i] = callbackFullState();
            }
            var threadBean = (com.sun.management.ThreadMXBean) java.lang.management.ManagementFactory.getThreadMXBean();
            long tid = Thread.currentThread().threadId();
            long allocBefore = threadBean.getThreadAllocatedBytes(tid);
            for (int i = 0; i < synthStates.length; i++) {
                int desc = (((i % 65535) + 1) << 16) | SectionColliderAccess.CORNER_BYTE;
                tbl = tbl.withPut(synthStates[i], desc);
            }
            long allocBytes = threadBean.getThreadAllocatedBytes(tid) - allocBefore;
            assertEquals(0, SectionColliderAccess.DescriptorTable.EMPTY.size(), "EMPTY singleton must never mutate in-place");
            assertEquals(SectionColliderAccess.MISS_SENTINEL, SectionColliderAccess.DescriptorTable.EMPTY.find(synthStates[0]));
            assertEquals(8192, tbl.size());
            assertEquals(16384, tbl.capacity());
            assertTrue(allocBytes < 1_048_576L, "8,192 cold-cache insertions must allocate < 1 MiB, got " + allocBytes + " bytes");
            for (int i = 0; i < synthStates.length; i++) {
                int expected = (((i % 65535) + 1) << 16) | SectionColliderAccess.CORNER_BYTE;
                assertEquals(expected, tbl.find(synthStates[i]));
            }
            int stoneDesc = access.sablebettertps$descriptor(EmptyBlockGetter.INSTANCE, Blocks.STONE.defaultBlockState());
            assertNotEquals(SectionColliderAccess.MISS_SENTINEL, stoneDesc);
            assertEquals(stoneDesc, access.sablebettertps$descriptorTable().find(Blocks.STONE.defaultBlockState()));
        }
        for (double bad : new double[]{Double.NaN, Double.POSITIVE_INFINITY, Double.NEGATIVE_INFINITY, 1e300}) {
            assertThrows(IllegalArgumentException.class, () -> VoxelMaterialKey.of(bad, 1, 0, false, null, stone));
            assertThrows(IllegalArgumentException.class, () -> VoxelMaterialKey.of(1, bad, 0, false, null, stone));
            assertThrows(IllegalArgumentException.class, () -> VoxelMaterialKey.of(1, 1, bad, false, null, stone));
        }
        assertThrows(IllegalStateException.class, () -> VoxelMaterialKey.of(-1, 1, 0, false, null, stone).shared());
        int saved = registrations.getAndSet(65535);
        try {
            assertThrows(IllegalStateException.class, () -> VoxelMaterialKey.of(2, 1, 0, false, null, stone).shared());
        } finally {
            registrations.set(saved);
        }
    }

    private static final class Leaf implements BlockSubLevelCollisionCallback {
        @Override public CollisionResult sable$onCollision(BlockPos a, BlockPos b, Vector3d hit, double impact) {
            return CollisionResult.NONE;
        }
    }

    private static final class DelegatingCallback implements TransparentCollisionCallback {
        private final BlockSubLevelCollisionCallback inner;
        DelegatingCallback(BlockSubLevelCollisionCallback inner) { this.inner = inner; }
        @Override public BlockSubLevelCollisionCallback sablebettertps$unwrapCallback() { return inner; }
        @Override public CollisionResult sable$onCollision(BlockPos a, BlockPos b, Vector3d hit, double impact) {
            return CollisionResult.NONE;
        }
    }

    private static final class OpaqueSameFieldCallback implements BlockSubLevelCollisionCallback {
        @SuppressWarnings("unused")
        private final BlockSubLevelCollisionCallback inner;
        OpaqueSameFieldCallback(BlockSubLevelCollisionCallback inner) { this.inner = inner; }
        @Override public CollisionResult sable$onCollision(BlockPos a, BlockPos b, Vector3d hit, double impact) {
            return CollisionResult.NONE;
        }
    }

    private static final class EqualHashOpaqueCallback implements BlockSubLevelCollisionCallback {
        private final CollisionResult decision;
        EqualHashOpaqueCallback(CollisionResult decision) { this.decision = decision; }
        @Override public CollisionResult sable$onCollision(BlockPos a, BlockPos b, Vector3d hit, double impact) {
            return decision;
        }
        @Override public boolean equals(Object obj) { return obj instanceof EqualHashOpaqueCallback; }
        @Override public int hashCode() { return 11; }
    }

    static final AtomicInteger reads = new AtomicInteger();
    static int poseMultiplier = 100;
    public static int readBodyStatesBatch(long scene, int[] ids, int count, double[] row) {
        reads.incrementAndGet();
        int found = 0;
        for (int i = 0; i < count; i++) {
            for (int j = 0; j < 13; j++) row[i * 13 + j] = ids[i] * poseMultiplier + j;
            if (ids[i] < 0) row[i * 13] = Double.NaN;
            else found++;
        }
        return found;
    }
    public static boolean tryReadBodyMotion(long scene, int id, double[] out) {
        if (id < 0) return false;
        for (int j = 0; j < 6; j++) out[j] = id * 10 + j;
        return true;
    }
    public static void teleportObject(long scene, int id, double x, double y, double z, double qx, double qy, double qz, double qw) {}
    static int lastRemovedOwner = Integer.MIN_VALUE;
    public static void removeOwnedChunk(long scene, int x, int y, int z, int ownerId) {
        lastRemovedOwner = ownerId;
    }

    static void readStates() throws Exception {
        reads.set(0);
        poseMultiplier = 100;
        var pipeline = HoldingFixture.bare(RapierPhysicsPipeline.class);
        var scene = HoldingFixture.bare(RapierPhysicsScene.class);
        HoldingFixture.set(RapierPhysicsScene.class, scene, "handle", 1L);
        var snapshot = new BodyStates();
        HoldingFixture.set(RapierPhysicsPipeline.class, pipeline, "scene", scene);
        HoldingFixture.set(RapierPhysicsPipeline.class, pipeline, "sablebettertps$states", snapshot);
        var bodies = new Int2ObjectOpenHashMap<ServerSubLevel>();
        for (int i : new int[]{2, 9, -1}) {
            var ship = HoldingFixture.bare(ServerSubLevel.class);
            HoldingFixture.set(ServerSubLevel.class, ship, "runtimeId", i);
            HoldingFixture.set(dev.ryanhcode.sable.sublevel.SubLevel.class, ship, "pose", new Pose3d());
            bodies.put(i, ship);
        }
        HoldingFixture.set(RapierPhysicsPipeline.class, pipeline, "activeSubLevels", bodies);
        var system = HoldingFixture.bare(SubLevelPhysicsSystem.class);
        HoldingFixture.set(SubLevelPhysicsSystem.class, system, "pipeline", pipeline);
        var harvest = SubLevelPhysicsSystem.class.getDeclaredMethod("updateAllPoses", ServerSubLevelContainer.class);
        harvest.setAccessible(true);

        var reentrantInner = new ServerSubLevelContainer(HoldingFixture.bare(HoldingFixture.Level.class), 2, 7, 0, 0) {
            @Override public List<ServerSubLevel> getAllSubLevels() { return List.of(); }
        };
        var containerWithFailure = new ServerSubLevelContainer(HoldingFixture.bare(HoldingFixture.Level.class), 2, 7, 0, 0) {
            @Override public List<ServerSubLevel> getAllSubLevels() {
                poseMultiplier = 500;
                try {
                    harvest.invoke(system, reentrantInner);
                    var foreign = new Thread(() -> {
                        try { harvest.invoke(system, reentrantInner); }
                        catch (Exception ex) { throw new AssertionError(ex); }
                    });
                    foreign.start();
                    foreign.join();
                } catch (Exception ex) {
                    throw new AssertionError(ex);
                }
                assertEquals(1, reads.get());
                assertEquals(200, pipeline.readPose(bodies.get(2), new Pose3d()).position().x);
                assertEquals(900, pipeline.readPose(bodies.get(9), new Pose3d()).position().x);
                pipeline.teleport(bodies.get(9), new Vector3d(1, 2, 3), new Quaterniond());
                assertEquals(4500, pipeline.readPose(bodies.get(9), new Pose3d()).position().x);
                assertEquals(2, reads.get());
                for (int id : new int[]{2, 9}) {
                    var ship = bodies.get(id);
                    assertEquals(id * 10, pipeline.getLinearVelocity(ship, new Vector3d()).x);
                    assertEquals(id * 10 + 5, pipeline.getAngularVelocity(ship, new Vector3d()).z);
                }
                throw new IllegalStateException("pose update interrupted");
            }
        };
        assertInstanceOf(IllegalStateException.class, assertThrows(InvocationTargetException.class,
                () -> harvest.invoke(system, containerWithFailure)).getCause());
        assertFalse(snapshot.pose(2, new Pose3d()));
        poseMultiplier = 100;
        assertEquals(200, pipeline.readPose(bodies.get(2), new Pose3d()).position().x);
        assertEquals(3, reads.get());

        // Interleaved mutation + refresh: while id=2 is mid-teleport (`beginMutation`), `refresh` must not cache stale 100*2=200
        snapshot.beginMutation(2);
        snapshot.refresh(1L, bodies);
        poseMultiplier = 300;
        snapshot.endMutation(2);
        assertEquals(600, pipeline.readPose(bodies.get(2), new Pose3d()).position().x);
        snapshot.clear();
        poseMultiplier = 100;
        var missing = bodies.get(-1);
        assertTrue(Double.isNaN(pipeline.readPose(missing, new Pose3d()).position().x));
        assertFalse(((SafeMotionReader) pipeline).sablebettertps$tryReadBodyMotion(missing, new Vector3d(), new Vector3d()));

        var level = HoldingFixture.bare(HoldingFixture.Level.class);
        var container = new ServerSubLevelContainer(level, 2, 7, 0, 0) {
            @Override public dev.ryanhcode.sable.sublevel.plot.LevelPlot getPlot(int x, int z) {
                if (x != 4) return null;
                var plot = HoldingFixture.bare(dev.ryanhcode.sable.sublevel.plot.ServerLevelPlot.class);
                try { HoldingFixture.set(dev.ryanhcode.sable.sublevel.plot.LevelPlot.class, plot, "subLevel", bodies.get(9)); }
                catch (Exception ex) { throw new AssertionError(ex); }
                return plot;
            }
        };
        level.container = container;
        HoldingFixture.set(RapierPhysicsPipeline.class, pipeline, "level", level);
        pipeline.handleChunkSectionRemoval(0, 1, 0);
        assertEquals(-1, lastRemovedOwner);
        pipeline.handleChunkSectionRemoval(4, 1, 0);
        assertEquals(9, lastRemovedOwner);
    }

    static void guard(Path dir) throws Exception {
        var system = HoldingFixture.bare(SubLevelPhysicsSystem.class);
        var error = new IllegalStateException("step failed");
        var queue = new ArrayList<>(List.of(new Object()));
        HoldingFixture.set(SubLevelPhysicsSystem.class, system, "queuedWakeUps", queue);
        var pipeline = Proxy.newProxyInstance(PhysicsPipeline.class.getClassLoader(), new Class[]{PhysicsPipeline.class},
                (proxy, method, args) -> { throw error; });
        HoldingFixture.set(SubLevelPhysicsSystem.class, system, "pipeline", pipeline);
        SubLevelPhysicsSystem.currentlySteppingSystem = system;
        SubLevelPhysicsSystem.IN_PHYSICS_STEP = true;
        var step = SubLevelPhysicsSystem.class.getDeclaredMethod("tickPipelinePhysics", ServerSubLevelContainer.class);
        step.setAccessible(true);
        assertSame(error, assertThrows(InvocationTargetException.class, () -> step.invoke(system, (Object) null)).getCause());
        assertFalse(SubLevelPhysicsSystem.IN_PHYSICS_STEP);
        assertNull(SubLevelPhysicsSystem.currentlySteppingSystem);
        assertTrue(queue.isEmpty());

        // Nested cross-dimension and same-system `tickPipelinePhysics` must preserve outer state & outer wake queue
        var outerSys = HoldingFixture.bare(SubLevelPhysicsSystem.class);
        var innerSys = HoldingFixture.bare(SubLevelPhysicsSystem.class);
        var outerWake = new ArrayList<>(List.of(new Object()));
        var innerWake = new ArrayList<>(List.of(new Object()));
        HoldingFixture.set(SubLevelPhysicsSystem.class, outerSys, "queuedWakeUps", outerWake);
        HoldingFixture.set(SubLevelPhysicsSystem.class, innerSys, "queuedWakeUps", innerWake);
        var innerRan = new AtomicInteger();
        var outerRuns = new AtomicInteger();
        var innerPipe = Proxy.newProxyInstance(PhysicsPipeline.class.getClassLoader(), new Class[]{PhysicsPipeline.class},
                (proxy, method, args) -> {
                    if (method.getName().equals("prePhysicsTicks")) {
                        innerRan.incrementAndGet();
                        throw new IllegalStateException("inner done");
                    }
                    return null;
                });
        var outerPipe = Proxy.newProxyInstance(PhysicsPipeline.class.getClassLoader(), new Class[]{PhysicsPipeline.class},
                (proxy, method, args) -> {
                    if (method.getName().equals("prePhysicsTicks")) {
                        outerRuns.incrementAndGet();
                        SubLevelPhysicsSystem.IN_PHYSICS_STEP = true;
                        // Same-system re-entry is a safe no-op
                        step.invoke(outerSys, (Object) null);
                        assertEquals(1, outerRuns.get());
                        assertTrue(SubLevelPhysicsSystem.IN_PHYSICS_STEP);
                        assertSame(outerSys, SubLevelPhysicsSystem.currentlySteppingSystem);
                        assertEquals(1, outerWake.size());
                        // Cross-dimension nested step clears innerWake but restores outerSys & outerWake!
                        assertThrows(InvocationTargetException.class, () -> step.invoke(innerSys, (Object) null));
                        assertEquals(1, innerRan.get());
                        assertTrue(innerWake.isEmpty());
                        assertTrue(SubLevelPhysicsSystem.IN_PHYSICS_STEP);
                        assertSame(outerSys, SubLevelPhysicsSystem.currentlySteppingSystem);
                        assertEquals(1, outerWake.size());

                        // Public `innerSys.tick(container)` invoked mid-step must also restore outerSys & IN_PHYSICS_STEP!
                        var pubInner = HoldingFixture.bare(SubLevelPhysicsSystem.class);
                        HoldingFixture.set(SubLevelPhysicsSystem.class, pubInner, "queuedWakeUps", new ArrayList<>());
                        HoldingFixture.set(SubLevelPhysicsSystem.class, pubInner, "punchCooldowns",
                                new it.unimi.dsi.fastutil.objects.Object2IntOpenHashMap<>());
                        HoldingFixture.set(SubLevelPhysicsSystem.class, pubInner, "ticketManager",
                                new dev.ryanhcode.sable.sublevel.system.ticket.PhysicsChunkTicketManager() {
                                    @Override public void update(net.minecraft.server.level.ServerLevel l, ServerSubLevelContainer c,
                                                                 SubLevelPhysicsSystem s, PhysicsPipeline p, double dt) {}
                                });
                        HoldingFixture.set(SubLevelPhysicsSystem.class, pubInner, "config",
                                new dev.ryanhcode.sable.physics.config.PhysicsConfigData());
                        HoldingFixture.set(SubLevelPhysicsSystem.class, pubInner, "pipeline",
                                Proxy.newProxyInstance(PhysicsPipeline.class.getClassLoader(), new Class[]{PhysicsPipeline.class},
                                        (p, m, a) -> null));
                        var pubContainer = new ServerSubLevelContainer(HoldingFixture.bare(HoldingFixture.Level.class), 2, 7, 0, 0) {
                            @Override public List<ServerSubLevel> getAllSubLevels() { return List.of(); }
                            @Override public void processSubLevelRemovals() {}
                        };
                        pubInner.tick(pubContainer);
                        assertTrue(SubLevelPhysicsSystem.IN_PHYSICS_STEP,
                                "Public cross-dimension tick must restore outer IN_PHYSICS_STEP");
                        assertSame(outerSys, SubLevelPhysicsSystem.currentlySteppingSystem,
                                "Public cross-dimension tick must not leave currentlySteppingSystem null");
                        throw error;
                    }
                    return null;
                });
        HoldingFixture.set(SubLevelPhysicsSystem.class, innerSys, "pipeline", innerPipe);
        HoldingFixture.set(SubLevelPhysicsSystem.class, outerSys, "pipeline", outerPipe);
        assertSame(error, assertThrows(InvocationTargetException.class, () -> step.invoke(outerSys, (Object) null)).getCause());
        assertFalse(SubLevelPhysicsSystem.IN_PHYSICS_STEP);
        assertNull(SubLevelPhysicsSystem.currentlySteppingSystem);
        assertTrue(outerWake.isEmpty());
    }

    static final List<String> bindings = new ArrayList<>();
    public static int nextBodyID() { return 42; }
    public static void createKinematicContraption(long scene, int mount, int id, double[] pose) { bindings.add("create " + mount); }
    public static void removeKinematicContraption(long scene, int id) { bindings.add("remove"); }
    public static void setKinematicContraptionTransform(long scene, int id, double[] com, double[] pose, double[] velocity) {
        bindings.add("pose " + pose[0]);
    }
    public static void setLocalBounds(long scene, int id, int x, int y, int z, int a, int b, int c) {}
    public static void addKinematicContraptionChunkSection(long scene, int id, int x, int y, int z, int[] blocks) {
        assertNotEquals(0, blocks[0]);
        bindings.add("upload");
    }

    private static RapierPhysicsPipeline pipeline(HoldingFixture.Level level) throws Exception {
        var pipeline = HoldingFixture.bare(RapierPhysicsPipeline.class);
        var scene = HoldingFixture.bare(RapierPhysicsScene.class);
        HoldingFixture.set(RapierPhysicsScene.class, scene, "handle", 1L);
        HoldingFixture.set(RapierPhysicsPipeline.class, pipeline, "scene", scene);
        HoldingFixture.set(RapierPhysicsPipeline.class, pipeline, "level", level);
        HoldingFixture.set(RapierPhysicsPipeline.class, pipeline, "colliderBakery", new RapierVoxelColliderBakery(EmptyBlockGetter.INSTANCE) {
            public int sablebettertps$packedId(BlockState state) { return state.isAir() ? 0 : 2; }
        });
        return pipeline;
    }

    static void switchMount() throws Exception {
        bindings.clear();
        var level = HoldingFixture.bare(HoldingFixture.Level.class);
        var plot = HoldingFixture.bare(dev.ryanhcode.sable.sublevel.plot.ServerLevelPlot.class);
        var pos = new Vector3d();
        level.container = new ServerSubLevelContainer(level, 2, 2, 0, 0) {
            @Override public dev.ryanhcode.sable.sublevel.plot.LevelPlot getPlot(int x, int z) { return x == 0 ? null : plot; }
        };
        var pipeline = pipeline(level);
        HoldingFixture.set(RapierPhysicsPipeline.class, pipeline, "activeContraptions", new it.unimi.dsi.fastutil.objects.Object2ObjectOpenHashMap<>());
        var mass = new MassTracker();
        var body = (KinematicContraption) Proxy.newProxyInstance(KinematicContraption.class.getClassLoader(),
                new Class[]{KinematicContraption.class}, (p, method, args) -> switch (method.getName()) {
                    case "sable$getPosition" -> pos;
                    case "sable$getOrientation" -> new Quaterniond();
                    case "sable$getMassTracker" -> mass;
                    case "sable$getLocalBounds" -> {
                        ((dev.ryanhcode.sable.companion.math.BoundingBox3i) args[0]).set(0, 0, 0, 0, 0, 0);
                        yield null;
                    }
                    case "sable$shouldCollide" -> true;
                    case "sable$blockGetter" -> new net.minecraft.world.level.BlockGetter() {
                        public BlockState getBlockState(BlockPos pos) { return Blocks.STONE.defaultBlockState(); }
                        public net.minecraft.world.level.material.FluidState getFluidState(BlockPos pos) { throw new AssertionError(); }
                        public net.minecraft.world.level.block.entity.BlockEntity getBlockEntity(BlockPos pos) { return null; }
                        public int getMinBuildHeight() { return 0; }
                        public int getHeight() { return 1; }
                    };
                    case "hashCode" -> System.identityHashCode(p);
                    case "equals" -> p == args[0];
                    default -> throw new AssertionError(method);
                });
        pipeline.add(body);
        assertTrue(bindings.isEmpty());
        var update = RapierPhysicsPipeline.class.getDeclaredMethod("updateContraptionPose", KinematicContraption.class, double.class);
        update.setAccessible(true);
        HoldingFixture.set(MassTracker.class, mass, "centerOfMass", new Vector3d());
        update.invoke(pipeline, body, 1d);
        for (int id : new int[]{7, 8}) {
            var parent = HoldingFixture.bare(ServerSubLevel.class);
            HoldingFixture.set(ServerSubLevel.class, parent, "runtimeId", id);
            var tracker = new dev.ryanhcode.sable.api.physics.mass.MergedMassTracker(parent, new MassTracker());
            HoldingFixture.set(tracker.getClass(), tracker, "centerOfMass", new Vector3d(id, 0, 0));
            HoldingFixture.set(ServerSubLevel.class, parent, "massTracker", tracker);
            HoldingFixture.set(dev.ryanhcode.sable.sublevel.plot.LevelPlot.class, plot, "subLevel", parent);
            pos.x = 32;
            update.invoke(pipeline, body, 1d);
            update.invoke(pipeline, body, 1d);
        }
        pos.x = 0;
        update.invoke(pipeline, body, 1d);
        pipeline.remove(body);
        assertEquals(List.of("create -1", "upload", "pose 0.0", "remove",
                "create 7", "upload", "pose 25.0", "remove", "create 8", "upload", "pose 24.0", "remove",
                "create -1", "upload", "pose 0.0", "remove"), bindings);
    }

    private static class Section extends LevelChunkSection {
        boolean empty;
        Runnable nested;
        Map<Long, BlockState> cells;
        BlockState fill = Blocks.WATER.defaultBlockState();
        private Section() { super(null, null); }
        @Override public boolean hasOnlyAir() { return empty; }
        @Override public BlockState getBlockState(int x, int y, int z) {
            if (nested != null && x == 8 && y == 0 && z == 0) nested.run();
            if (cells != null) return cells.getOrDefault(BlockPos.asLong(x, y, z), fill);
            return fill;
        }
    }

    private static class Water extends dev.ryanhcode.sable.util.LevelAccelerator {
        private Water() { super(null); }
        @Override public void clearCache() {}
        @Override public LevelChunk getChunk(int x, int z) { return null; }
        @Override public BlockState getBlockState(BlockPos pos) {
            return Blocks.WATER.defaultBlockState();
        }
    }

    private static final class CallbackFullBlock extends Block implements BlockWithSubLevelCollisionCallback {
        BlockSubLevelCollisionCallback cb;
        private CallbackFullBlock() { super(null); }
        @Override public BlockSubLevelCollisionCallback sable$getCallback() { return cb; }
    }

    private static final class CallbackFullState extends BlockState {
        Block ownerBlock;
        private CallbackFullState() { super(null, null, null); }
        @Override public Block getBlock() { return ownerBlock; }
        @Override public boolean isAir() { return false; }
        @Override public net.minecraft.world.level.material.FluidState getFluidState() {
            return net.minecraft.world.level.material.Fluids.EMPTY.defaultFluidState();
        }
        @Override public net.minecraft.world.phys.shapes.VoxelShape getCollisionShape(net.minecraft.world.level.BlockGetter g, BlockPos p) {
            return Shapes.block();
        }
        @Override public boolean isCollisionShapeFullBlock(net.minecraft.world.level.BlockGetter g, BlockPos p) {
            return true;
        }
    }

    private static BlockState callbackFullState() {
        var blk = HoldingFixture.bare(CallbackFullBlock.class);
        blk.cb = new Leaf();
        var st = HoldingFixture.bare(CallbackFullState.class);
        st.ownerBlock = blk;
        return st;
    }

    private static class GridWorld extends dev.ryanhcode.sable.util.LevelAccelerator {
        Map<Long, BlockState> world;
        Map<Long, LevelChunk> chunks;
        private GridWorld() { super(null); }
        @Override public void clearCache() {}
        @Override public LevelChunk getChunk(int x, int z) { return chunks.get(net.minecraft.world.level.ChunkPos.asLong(x, z)); }
        @Override public BlockState getBlockState(BlockPos pos) {
            return world.getOrDefault(pos.asLong(), Blocks.AIR.defaultBlockState());
        }
    }

    private static class MockChunk extends LevelChunk {
        int minSec;
        LevelChunkSection[] secs;
        private MockChunk() { super(null, null); }
        @Override public int getMinSection() { return minSec; }
        @Override public LevelChunkSection[] getSections() { return secs; }
    }

    static final List<int[]> chunks = new ArrayList<>();
    static final Map<Long, Integer> changedBlocks = new HashMap<>();
    public static void addChunk(long scene, int x, int y, int z, int[] blocks, boolean global, int owner) {
        chunks.add(blocks.clone());
    }
    public static void changeBlock(long scene, int x, int y, int z, int packed) {
        changedBlocks.put(BlockPos.asLong(x, y, z), packed);
    }

    private static int referencePack(GridWorld world, BlockPos pos, int id) {
        BlockState state = world.getBlockState(pos);
        if (VoxelNeighborhoodState.isLiquid(state) || SectionColliderAccess.hasCollisionCallback(state)) {
            return (id << 16) | VoxelNeighborhoodState.CORNER.byteRepresentation();
        }
        if (!VoxelNeighborhoodState.isSolid(world, pos, state)) {
            return id << 16;
        }
        if (!VoxelNeighborhoodState.isFullBlock(world, pos, state)) {
            return (id << 16) | VoxelNeighborhoodState.CORNER.byteRepresentation();
        }
        int fullAxes = 0;
        for (var axis : net.minecraft.core.Direction.Axis.VALUES) {
            var negPos = pos.relative(net.minecraft.core.Direction.get(net.minecraft.core.Direction.AxisDirection.NEGATIVE, axis));
            var posPos = pos.relative(net.minecraft.core.Direction.get(net.minecraft.core.Direction.AxisDirection.POSITIVE, axis));
            var neg = world.getBlockState(negPos);
            var posS = world.getBlockState(posPos);
            boolean nf = VoxelNeighborhoodState.isSolid(world, negPos, neg) && VoxelNeighborhoodState.isFullBlock(world, negPos, neg);
            boolean pf = VoxelNeighborhoodState.isSolid(world, posPos, posS) && VoxelNeighborhoodState.isFullBlock(world, posPos, posS);
            if (nf && pf) fullAxes++;
        }
        var nstate = switch (fullAxes) {
            case 3 -> VoxelNeighborhoodState.INTERIOR;
            case 1 -> VoxelNeighborhoodState.EDGE;
            case 0 -> VoxelNeighborhoodState.CORNER;
            default -> VoxelNeighborhoodState.FACE;
        };
        return (id << 16) | nstate.byteRepresentation();
    }

    static void packSections() throws Exception {
        chunks.clear();
        changedBlocks.clear();
        var level = HoldingFixture.bare(HoldingFixture.Level.class);
        level.container = new ServerSubLevelContainer(level, 2, 2, 0, 0);
        var pipeline = pipeline(level);
        HoldingFixture.set(RapierPhysicsPipeline.class, pipeline, "accelerator", HoldingFixture.bare(Water.class));
        var outer = HoldingFixture.bare(Section.class);
        outer.fill = Blocks.WATER.defaultBlockState();
        var inner = HoldingFixture.bare(Section.class);
        inner.empty = true;
        outer.nested = () -> pipeline.handleChunkSectionAddition(inner, 1, 0, 0, false);
        pipeline.handleChunkSectionAddition(outer, 0, 0, 0, false);
        assertEquals(2, chunks.size());
        assertArrayEquals(new int[4096], chunks.getFirst());
        int[] expectedWater = new int[4096];
        Arrays.fill(expectedWater, (2 << 16) | VoxelNeighborhoodState.CORNER.byteRepresentation());
        assertArrayEquals(expectedWater, chunks.getLast());

        // Verify negative section coordinates, all 5 neighborhood states, callback full-blocks, slabs, liquids, and cross-chunk faces
        chunks.clear();
        var grid = HoldingFixture.bare(GridWorld.class);
        grid.world = new HashMap<>();
        grid.chunks = new HashMap<>();
        HoldingFixture.set(RapierPhysicsPipeline.class, pipeline, "accelerator", grid);
        var callbackState = callbackFullState();
        var stone = Blocks.STONE.defaultBlockState();
        var slab = Blocks.OAK_SLAB.defaultBlockState();
        var water = Blocks.WATER.defaultBlockState();
        int sx = -2, sy = -3, sz = -1;
        int baseX = sx << 4, baseY = sy << 4, baseZ = sz << 4;

        // Interior 3x3x3 cube -> center (5, 5, 5) is INTERIOR, faces are CORNER/EDGE/FACE
        for (int dx = 4; dx <= 6; dx++)
            for (int dy = 4; dy <= 6; dy++)
                for (int dz = 4; dz <= 6; dz++)
                    grid.world.put(BlockPos.asLong(baseX + dx, baseY + dy, baseZ + dz), stone);

        // Callback full-block at (4, 5, 5): itself CORNER, while neighbor (5, 5, 5) still sees X-axis as full!
        grid.world.put(BlockPos.asLong(baseX + 4, baseY + 5, baseZ + 5), callbackState);
        // Non-full slab and liquid cells
        grid.world.put(BlockPos.asLong(baseX + 10, baseY + 2, baseZ + 2), slab);
        grid.world.put(BlockPos.asLong(baseX + 11, baseY + 2, baseZ + 2), water);
        // Boundary stone at bx=0, by=0, bz=15 with cross-section solid neighbors along X and Z, out-of-range air along -Y
        grid.world.put(BlockPos.asLong(baseX, baseY, baseZ + 15), stone);
        grid.world.put(BlockPos.asLong(baseX - 1, baseY, baseZ + 15), stone);
        grid.world.put(BlockPos.asLong(baseX + 1, baseY, baseZ + 15), stone);
        grid.world.put(BlockPos.asLong(baseX, baseY, baseZ + 14), stone);
        grid.world.put(BlockPos.asLong(baseX, baseY, baseZ + 16), callbackState);

        Section centerSec = sectionFromWorld(grid, sx, sy, sz);
        Section xNegSec = sectionFromWorld(grid, sx - 1, sy, sz);
        Section zPosSec = sectionFromWorld(grid, sx, sy, sz + 1);
        Section emptySec = HoldingFixture.bare(Section.class);
        emptySec.empty = true;

        grid.chunks.put(net.minecraft.world.level.ChunkPos.asLong(sx, sz), chunkWith(sy, new LevelChunkSection[]{centerSec, emptySec}));
        grid.chunks.put(net.minecraft.world.level.ChunkPos.asLong(sx - 1, sz), chunkWith(sy, new LevelChunkSection[]{xNegSec}));
        grid.chunks.put(net.minecraft.world.level.ChunkPos.asLong(sx + 1, sz), chunkWith(sy, new LevelChunkSection[]{emptySec}));
        grid.chunks.put(net.minecraft.world.level.ChunkPos.asLong(sx, sz - 1), chunkWith(sy, new LevelChunkSection[]{emptySec}));
        grid.chunks.put(net.minecraft.world.level.ChunkPos.asLong(sx, sz + 1), chunkWith(sy, new LevelChunkSection[]{zPosSec}));

        pipeline.handleChunkSectionAddition(centerSec, sx, sy, sz, false);
        int[] actual = chunks.getFirst();
        var pos = new BlockPos.MutableBlockPos();
        for (int by = 0; by < 16; by++) {
            for (int bz = 0; bz < 16; bz++) {
                for (int bx = 0; bx < 16; bx++) {
                    pos.set(baseX + bx, baseY + by, baseZ + bz);
                    BlockState s = grid.getBlockState(pos);
                    int exp = referencePack(grid, pos, s.isAir() ? 0 : 2);
                    assertEquals(exp, actual[bx + (bz << 4) + (by << 8)], "Mismatch at " + bx + "," + by + "," + bz);
                }
            }
        }
        // Verify interior (5,5,5) is INTERIOR despite callback full-block neighbor at (4,5,5), and (4,5,5) itself is CORNER
        assertEquals((2 << 16) | VoxelNeighborhoodState.INTERIOR.byteRepresentation(), actual[5 + (5 << 4) + (5 << 8)]);
        assertEquals((2 << 16) | VoxelNeighborhoodState.CORNER.byteRepresentation(), actual[4 + (5 << 4) + (5 << 8)]);
        // Verify boundary (0,0,15) has X and Z full axes (2 full axes -> FACE)
        assertEquals((2 << 16) | VoxelNeighborhoodState.FACE.byteRepresentation(), actual[(15 << 4)]);

        // Verify non-authoritative passed section is overridden by accelerator chunk's authoritative section
        chunks.clear();
        Section stalePassed = HoldingFixture.bare(Section.class);
        stalePassed.fill = Blocks.AIR.defaultBlockState();
        stalePassed.cells = new HashMap<>(Map.of(BlockPos.asLong(15, 15, 15), stone));
        stalePassed.empty = false;
        pipeline.handleChunkSectionAddition(stalePassed, sx, sy, sz, false);
        assertArrayEquals(actual, chunks.getFirst(),
                "Section packing must read authoritative chunk section from accelerator when available");

        // Verify 6-face asymmetric neighbor pattern catches any swapped face direction (+X/-X/+Y/-Y/+Z/-Z)
        chunks.clear();
        var asymGrid = HoldingFixture.bare(GridWorld.class);
        asymGrid.world = new HashMap<>();
        asymGrid.chunks = new HashMap<>();
        HoldingFixture.set(RapierPhysicsPipeline.class, pipeline, "accelerator", asymGrid);
        // Place stone on -X boundary (0,8,8) with X neighbors full -> EDGE, while +Z boundary (8,8,15) lacks +Z neighbor -> CORNER,
        // +X boundary (15,8,8) lacks +X neighbor -> CORNER, -Z boundary (8,8,0) has Z neighbors full -> EDGE,
        // -Y boundary (8,0,8) has Y neighbors full -> EDGE, +Y boundary (8,15,8) lacks +Y neighbor -> CORNER.
        asymGrid.world.put(BlockPos.asLong(baseX, baseY + 8, baseZ + 8), stone);
        asymGrid.world.put(BlockPos.asLong(baseX - 1, baseY + 8, baseZ + 8), stone);
        asymGrid.world.put(BlockPos.asLong(baseX + 1, baseY + 8, baseZ + 8), stone);
        asymGrid.world.put(BlockPos.asLong(baseX + 15, baseY + 8, baseZ + 8), stone);
        asymGrid.world.put(BlockPos.asLong(baseX + 14, baseY + 8, baseZ + 8), stone);
        asymGrid.world.put(BlockPos.asLong(baseX + 8, baseY + 8, baseZ), stone);
        asymGrid.world.put(BlockPos.asLong(baseX + 8, baseY + 8, baseZ - 1), stone);
        asymGrid.world.put(BlockPos.asLong(baseX + 8, baseY + 8, baseZ + 1), stone);
        asymGrid.world.put(BlockPos.asLong(baseX + 8, baseY + 8, baseZ + 15), stone);
        asymGrid.world.put(BlockPos.asLong(baseX + 8, baseY + 8, baseZ + 14), stone);
        asymGrid.world.put(BlockPos.asLong(baseX + 8, baseY, baseZ + 8), stone);
        asymGrid.world.put(BlockPos.asLong(baseX + 8, baseY - 1, baseZ + 8), stone);
        asymGrid.world.put(BlockPos.asLong(baseX + 8, baseY + 1, baseZ + 8), stone);
        asymGrid.world.put(BlockPos.asLong(baseX + 8, baseY + 15, baseZ + 8), stone);
        asymGrid.world.put(BlockPos.asLong(baseX + 8, baseY + 14, baseZ + 8), stone);
        Section asymCenter = sectionFromWorld(asymGrid, sx, sy, sz);
        Section asymYNeg = sectionFromWorld(asymGrid, sx, sy - 1, sz);
        Section asymYPos = sectionFromWorld(asymGrid, sx, sy + 1, sz);
        Section asymXNeg = sectionFromWorld(asymGrid, sx - 1, sy, sz);
        Section asymXPos = sectionFromWorld(asymGrid, sx + 1, sy, sz);
        Section asymZNeg = sectionFromWorld(asymGrid, sx, sy, sz - 1);
        Section asymZPos = sectionFromWorld(asymGrid, sx, sy, sz + 1);
        asymGrid.chunks.put(net.minecraft.world.level.ChunkPos.asLong(sx, sz),
                chunkWith(sy - 1, new LevelChunkSection[]{asymYNeg, asymCenter, asymYPos}));
        asymGrid.chunks.put(net.minecraft.world.level.ChunkPos.asLong(sx - 1, sz), chunkWith(sy, new LevelChunkSection[]{asymXNeg}));
        asymGrid.chunks.put(net.minecraft.world.level.ChunkPos.asLong(sx + 1, sz), chunkWith(sy, new LevelChunkSection[]{asymXPos}));
        asymGrid.chunks.put(net.minecraft.world.level.ChunkPos.asLong(sx, sz - 1), chunkWith(sy, new LevelChunkSection[]{asymZNeg}));
        asymGrid.chunks.put(net.minecraft.world.level.ChunkPos.asLong(sx, sz + 1), chunkWith(sy, new LevelChunkSection[]{asymZPos}));
        pipeline.handleChunkSectionAddition(asymCenter, sx, sy, sz, false);
        int[] asymActual = chunks.getFirst();
        for (int by = 0; by < 16; by++)
            for (int bz = 0; bz < 16; bz++)
                for (int bx = 0; bx < 16; bx++) {
                    pos.set(baseX + bx, baseY + by, baseZ + bz);
                    BlockState s = asymGrid.getBlockState(pos);
                    assertEquals(referencePack(asymGrid, pos, s.isAir() ? 0 : 2), asymActual[bx + (bz << 4) + (by << 8)]);
                }
        assertEquals((2 << 16) | VoxelNeighborhoodState.EDGE.byteRepresentation(), asymActual[0 + (8 << 4) + (8 << 8)]);
        assertEquals((2 << 16) | VoxelNeighborhoodState.CORNER.byteRepresentation(), asymActual[15 + (8 << 4) + (8 << 8)]);
        assertEquals((2 << 16) | VoxelNeighborhoodState.EDGE.byteRepresentation(), asymActual[8 + (0 << 4) + (8 << 8)]);
        assertEquals((2 << 16) | VoxelNeighborhoodState.CORNER.byteRepresentation(), asymActual[8 + (15 << 4) + (8 << 8)]);
        assertEquals((2 << 16) | VoxelNeighborhoodState.EDGE.byteRepresentation(), asymActual[8 + (8 << 4) + (0 << 8)]);
        assertEquals((2 << 16) | VoxelNeighborhoodState.CORNER.byteRepresentation(), asymActual[8 + (8 << 4) + (15 << 8)]);
        HoldingFixture.set(RapierPhysicsPipeline.class, pipeline, "accelerator", grid);

        // Verify handleBlockChange at negative coordinates updates center + 6 axial neighbors identically to reference
        grid.world.put(BlockPos.asLong(baseX + 5, baseY + 5, baseZ + 5), Blocks.AIR.defaultBlockState());
        centerSec.cells.put(BlockPos.asLong(5, 5, 5), Blocks.AIR.defaultBlockState());
        pipeline.handleBlockChange(SectionPos.of(sx, sy, sz), centerSec, 5, 5, 5, stone, Blocks.AIR.defaultBlockState());
        assertEquals(7, changedBlocks.size());
        for (var entry : changedBlocks.entrySet()) {
            BlockPos bp = BlockPos.of(entry.getKey());
            BlockState bs = grid.getBlockState(bp);
            assertEquals(referencePack(grid, bp, bs.isAir() ? 0 : 2), entry.getValue().intValue(), "Block change mismatch at " + bp);
        }
    }

    private static Section sectionFromWorld(GridWorld grid, int sx, int sy, int sz) throws Exception {
        var sec = HoldingFixture.bare(Section.class);
        sec.fill = Blocks.AIR.defaultBlockState();
        sec.cells = new HashMap<>();
        int bx0 = sx << 4, by0 = sy << 4, bz0 = sz << 4;
        var pos = new BlockPos.MutableBlockPos();
        for (int y = 0; y < 16; y++)
            for (int z = 0; z < 16; z++)
                for (int x = 0; x < 16; x++) {
                    var state = grid.getBlockState(pos.set(bx0 + x, by0 + y, bz0 + z));
                    if (!state.isAir()) sec.cells.put(BlockPos.asLong(x, y, z), state);
                }
        sec.empty = sec.cells.isEmpty();
        return sec;
    }

    private static MockChunk chunkWith(int minSec, LevelChunkSection[] secs) throws Exception {
        var c = HoldingFixture.bare(MockChunk.class);
        c.minSec = minSec;
        c.secs = secs;
        return c;
    }

    static void transforms(Path dir) throws Exception {
        var mass = new MassTracker();
        var com = new Vector3d();
        HoldingFixture.set(MassTracker.class, mass, "centerOfMass", com);
        var body = (KinematicContraption) Proxy.newProxyInstance(KinematicContraption.class.getClassLoader(),
                new Class[]{KinematicContraption.class}, (p, method, args) -> switch (method.getName()) {
                    case "sable$getPosition" -> new Vector3d();
                    case "sable$getOrientation" -> new Quaterniond();
                    case "sable$getMassTracker" -> mass;
                    default -> throw new AssertionError(method);
                });
        var state = new ContraptionTransform(3);
        assertTrue(state.update(body, null, 1, true));
        assertFalse(state.update(body, null, 1, false));
        com.set(1, 2, 3);
        assertTrue(state.update(body, null, 1, false));
        assertArrayEquals(new double[]{1, 2, 3}, state.center);
    }
}
