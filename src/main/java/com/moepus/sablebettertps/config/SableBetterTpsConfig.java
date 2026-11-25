package com.moepus.sablebettertps.config;

public record SableBetterTpsConfig(boolean nativeRapier, boolean storageEngine, boolean lifecycleGuard,
                                   boolean trackingSync, int dependencyTicketCap) {
    public SableBetterTpsConfig {
        dependencyTicketCap = Math.max(0, dependencyTicketCap);
    }

    public static SableBetterTpsConfig defaults() {
        return new SableBetterTpsConfig(true, true, true, true, 256);
    }
}
