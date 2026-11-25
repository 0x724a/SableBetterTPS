package com.moepus.sablebettertps;

import com.moepus.sablebettertps.config.ConfigManager;
import com.mojang.logging.LogUtils;
import net.neoforged.fml.common.Mod;

@Mod(SableBetterTps.MODID)
public final class SableBetterTps {
    public static final String MODID = "sablebettertps";

    public SableBetterTps() {
        LogUtils.getLogger().info("Active features: {}", ConfigManager.get());
    }
}
