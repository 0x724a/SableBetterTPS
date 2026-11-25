package com.moepus.sablebettertps.storage;

import org.jetbrains.annotations.Nullable;

public record StorageReadResult<T>(StorageReadStatus status, @Nullable T value) {
    public static <T> StorageReadResult<T> present(T value) {
        return new StorageReadResult<>(StorageReadStatus.PRESENT, value);
    }

    public static <T> StorageReadResult<T> absent() {
        return new StorageReadResult<>(StorageReadStatus.ABSENT, null);
    }

    public static <T> StorageReadResult<T> error() {
        return new StorageReadResult<>(StorageReadStatus.IO_ERROR, null);
    }
}
