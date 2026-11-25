// Formal-Spec: formal/SableBetterTpsVerify/TwoPhaseStorage.lean sha256:2e776df03c02a85dcdde8f4a82556fa00770215f093e7ac86d5662f1953f4554
// Formal-Spec: formal/tla/AsyncTwoPhaseStorage.cfg sha256:12e2b46b84b1b1aeb230ad786855c8992f540cf46bff0a5a1cc4ca3338d69bfe
// Formal-Spec: formal/tla/AsyncTwoPhaseStorage.tla sha256:09eee253798ee6be2667fff02dd475672f835b5362eac07984a33fade4f02cab
package com.moepus.sablebettertps.storage;

public final class AsyncSaveScope {
    private static final ThreadLocal<Boolean> async = new ThreadLocal<>();

    private AsyncSaveScope() {}

    public static boolean isAsync() {
        return Boolean.TRUE.equals(async.get());
    }

    public static Boolean enter(boolean enabled) {
        Boolean previous = async.get();
        async.set(enabled);
        return previous;
    }

    public static void exit(Boolean previous) {
        if (previous == null) async.remove();
        else async.set(previous);
    }
}
