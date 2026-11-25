package com.moepus.sablebettertps.storage;

import com.moepus.sablebettertps.config.ConfigManager;
import java.io.IOException;
import java.nio.file.*;
import net.minecraft.core.registries.Registries;
import net.minecraft.resources.ResourceKey;
import net.minecraft.world.level.dimension.DimensionType;
import net.minecraft.world.level.storage.LevelResource;
import net.neoforged.bus.api.SubscribeEvent;
import net.neoforged.fml.common.EventBusSubscriber;
import net.neoforged.neoforge.event.server.ServerAboutToStartEvent;

@EventBusSubscriber(modid = "sablebettertps")
public final class StockStorageGuard {
    private StockStorageGuard() {}

    @SubscribeEvent
    public static void beforeWorldLoad(ServerAboutToStartEvent event) throws IOException {
        if (ConfigManager.get().storageEngine()) return;
        var server = event.getServer();
        var root = server.getWorldPath(LevelResource.ROOT);
        for (var id : server.registryAccess().registryOrThrow(Registries.LEVEL_STEM).keySet()) {
            var dimension = ResourceKey.create(Registries.DIMENSION, id);
            check(DimensionType.getStorageFolder(dimension, root).resolve("sublevels"));
        }
    }

    static void check(Path directory) throws IOException {
        if (Files.notExists(directory)) return;
        try (var files = Files.newDirectoryStream(directory, ".tx_*")) {
            for (var file : files) {
                if (!file.getFileName().toString().endsWith(".tmp"))
                    throw new IllegalStateException("Enable storageEngine to recover " + file + " before opening this world");
            }
        }
    }
}
