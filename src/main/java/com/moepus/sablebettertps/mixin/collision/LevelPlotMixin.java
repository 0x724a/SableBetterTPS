// Formal-Spec: formal/SableBetterTpsVerify/EntityCollisionPrune.lean sha256:58c466b13dad64b32a6fd25b30bc78326b084be46844ba0b3cb352a102782a21
package com.moepus.sablebettertps.mixin.collision;

import com.moepus.sablebettertps.collision.PlotChunkLookup;
import dev.ryanhcode.sable.companion.math.BoundingBox3ic;
import dev.ryanhcode.sable.sublevel.plot.LevelPlot;
import dev.ryanhcode.sable.sublevel.plot.PlotChunkHolder;
import net.minecraft.core.BlockPos;
import net.minecraft.world.level.ChunkPos;
import net.minecraft.world.level.block.state.BlockState;
import org.mixinlite.injector.InjectLite;
import org.spongepowered.asm.mixin.Final;
import org.spongepowered.asm.mixin.Mixin;
import org.spongepowered.asm.mixin.Shadow;
import org.spongepowered.asm.mixin.Unique;
import org.spongepowered.asm.mixin.injection.At;

@Mixin(value = LevelPlot.class, priority = 900, remap = false)
abstract class LevelPlotMixin implements PlotChunkLookup {
    @Shadow @Final public ChunkPos plotPos;
    @Shadow @Final protected int logSize;
    @Shadow @Final private PlotChunkHolder[] chunks;
    @Unique private int sablebettertps$mutationVersion;

    @Override
    public PlotChunkHolder sablebettertps$getChunkHolder(int globalChunkX, int globalChunkZ) {
        int lx = globalChunkX - (plotPos.x << logSize);
        int lz = globalChunkZ - (plotPos.z << logSize);
        int size = 1 << logSize;
        if (lx < 0 || lx >= size || lz < 0 || lz >= size) {
            return null;
        }
        return chunks[(lz << logSize) | lx];
    }

    @Override
    public int sablebettertps$mutationVersion() {
        return sablebettertps$mutationVersion;
    }

    @InjectLite(method = "onBlockChange", at = @At("HEAD"), remap = false)
    private void sablebettertps$onBlockChange(BlockPos pos, BlockState state) {
        sablebettertps$mutationVersion++;
    }

    @InjectLite(method = "addChunkHolder", at = @At("HEAD"), remap = false)
    private void sablebettertps$onAddChunkHolder(ChunkPos localChunkPos, PlotChunkHolder holder, boolean initializeLighting) {
        sablebettertps$mutationVersion++;
    }

    @InjectLite(method = "updateBoundingBox", at = @At("HEAD"), remap = false)
    private void sablebettertps$onUpdateBoundingBox() {
        sablebettertps$mutationVersion++;
    }

    @InjectLite(method = "setBoundingBox", at = @At("HEAD"), remap = false)
    private void sablebettertps$onSetBoundingBox(BoundingBox3ic bounds) {
        sablebettertps$mutationVersion++;
    }

    @InjectLite(method = "onRemove", at = @At("HEAD"), remap = false)
    private void sablebettertps$onRemove() {
        sablebettertps$mutationVersion++;
    }
}
