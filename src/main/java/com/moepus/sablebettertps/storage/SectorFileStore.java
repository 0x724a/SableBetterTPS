// Formal-Spec: formal/SableBetterTpsVerify/TwoPhaseStorage.lean sha256:2e776df03c02a85dcdde8f4a82556fa00770215f093e7ac86d5662f1953f4554
// Formal-Spec: formal/tla/AsyncTwoPhaseStorage.cfg sha256:12e2b46b84b1b1aeb230ad786855c8992f540cf46bff0a5a1cc4ca3338d69bfe
// Formal-Spec: formal/tla/AsyncTwoPhaseStorage.tla sha256:09eee253798ee6be2667fff02dd475672f835b5362eac07984a33fade4f02cab
package com.moepus.sablebettertps.storage;

import dev.ryanhcode.sable.sublevel.storage.region.SubLevelStorageFile;
import java.io.*;
import java.nio.ByteBuffer;
import java.nio.channels.FileChannel;
import java.nio.file.*;
import java.util.*;
import java.util.zip.GZIPInputStream;
import net.minecraft.nbt.*;
import net.minecraft.nbt.visitors.CollectFields;
import net.minecraft.nbt.visitors.FieldSelector;
import net.minecraft.world.level.ChunkPos;
import static java.nio.file.StandardOpenOption.*;

final class SectorFileStore implements Closeable {
    record SlotMeta(boolean external, UUID owner) {}
    record Payload(CompoundTag tag, byte[] encoded) {}
    record Key(int x, int z, int shard) {
        Key(ChunkPos pos, int shard) { this(pos.getRegionX(), pos.getRegionZ(), shard); }
        String region() { return "r." + x + "." + z; }
        Path path(Path dir) { return dir.resolve(region() + (shard < 0 ? ".slvlr" : "." + shard + ".slvls")); }
        Path side(Path dir, int slot) {
            return shard < 0 ? legacy(dir, slot) : dir.resolve(region() + "." + shard + ".s").resolve(slot + ".slvl");
        }
        Path legacy(Path dir, int slot) { return dir.resolve(region() + ".r").resolve(slot + ".slvl"); }
        int sectorSize() { return shard < 0 ? 128 : 4096; }
    }

    static final int HEADER = 4096;
    final Key key;
    final Path folder;
    final FileChannel channel;
    final ByteBuffer header = ByteBuffer.allocate(HEADER);
    private final BitSet live = new BitSet();

    SectorFileStore(Path folder, Key key, boolean create) throws IOException {
        this.folder = folder;
        this.key = key;
        Path path = key.path(folder);
        if (create && Files.notExists(path)) RollbackJournal.replace(path, new byte[HEADER]);
        channel = FileChannel.open(path, READ, WRITE);
        try {
            long size = channel.size();
            if (size != 0) readFully(channel, header, 0);
            live.set(0, HEADER / key.sectorSize());
            for (int i = 0; i < 1024; i++) {
                int word = span(i);
                if (word == 0) continue;
                int start = word >>> 8, end = start + (word & 255);
                int next = live.nextSetBit(start);
                if (start == end || end > Math.ceilDiv(size, key.sectorSize()) || next >= 0 && next < end)
                    throw new IOException("Invalid sector span at " + key + "/" + i);
                live.set(start, end);
            }
        } catch (Throwable ex) {
            channel.close();
            throw ex;
        }
    }

    boolean empty() { return live.length() == HEADER / key.sectorSize(); }
    int span(int slot) { return header.getInt(Objects.checkIndex(slot, 1024) * 4); }
    long offset(int span) { return (long) (span >>> 8) * key.sectorSize(); }

    static void readFully(FileChannel channel, ByteBuffer bytes, long at) throws IOException {
        while (bytes.hasRemaining()) {
            int n = channel.read(bytes, at);
            if (n <= 0) throw new EOFException("Incomplete read at " + at);
            at += n;
        }
    }

    static void writeFully(FileChannel channel, ByteBuffer bytes, long at) throws IOException {
        while (bytes.hasRemaining()) {
            int n = channel.write(bytes, at);
            if (n <= 0) throw new IOException("Incomplete write at " + at);
            at += n;
        }
    }

    byte[] sectors(int span) throws IOException {
        long at = offset(span);
        int size = (int) Math.min((span & 255) * key.sectorSize(), channel.size() - at);
        var bytes = ByteBuffer.allocate(size);
        readFully(channel, bytes, at);
        return bytes.array();
    }

    boolean external(int slot) throws IOException {
        int span = span(slot);
        if (span == 0) return false;
        var prefix = ByteBuffer.allocate(5);
        readFully(channel, prefix, offset(span));
        return prefix.get(4) == 16 && prefix.getInt(0) == 1;
    }

    CompoundTag read(int slot) throws IOException {
        int span = span(slot);
        if (span == 0) return null;
        var bytes = ByteBuffer.wrap(sectors(span));
        if (bytes.remaining() < 5) throw new EOFException("Missing record prefix");
        int length = bytes.getInt();
        byte type = bytes.get();
        InputStream stream;
        if (type == 16 && length == 1) {
            Path side = key.side(folder, slot);
            stream = Files.newInputStream(Files.notExists(side) ? key.legacy(folder, slot) : side);
        } else {
            if (type != 0 || length <= 1 || length - 1 > bytes.remaining()) throw new IOException("Invalid record length or type");
            stream = new ByteArrayInputStream(bytes.array(), 5, length - 1);
        }
        try (var input = new BufferedInputStream(stream)) {
            input.mark(2);
            boolean gzip = input.read() == 31 && input.read() == 139;
            input.reset();
            try (var data = new DataInputStream(gzip ? new GZIPInputStream(input) : input)) {
                var tag = NbtIo.read(data);
                if (data.read() != -1) throw new IOException("Trailing record data");
                return tag;
            }
        }
    }

    SlotMeta inspect(int slot) throws IOException {
        int span = span(slot);
        if (span == 0) return null;
        long at = offset(span);
        long max = Math.min((long) (span & 255) * key.sectorSize(), channel.size() - at);
        if (max < 5) throw new EOFException("Missing record prefix");
        var prefix = ByteBuffer.allocate(5);
        readFully(channel, prefix, at);
        int length = prefix.getInt(0);
        byte type = prefix.get(4);
        boolean ext = type == 16 && length == 1;
        InputStream stream;
        if (ext) {
            Path side = key.side(folder, slot);
            stream = Files.newInputStream(Files.notExists(side) ? key.legacy(folder, slot) : side);
        } else {
            if (type != 0 || length <= 1 || length - 1 > max - 5) throw new IOException("Invalid record length or type");
            stream = boundedStream(channel, at + 5, length - 1);
        }
        try (var input = new BufferedInputStream(stream)) {
            input.mark(2);
            boolean gzip = input.read() == 31 && input.read() == 139;
            input.reset();
            try (var data = new DataInputStream(gzip ? new GZIPInputStream(input) : input)) {
                var selector = new CollectFields(new FieldSelector(IntArrayTag.TYPE, "uuid"));
                NbtIo.parse(data, selector, NbtAccounter.unlimitedHeap());
                UUID owner = selector.getResult() instanceof CompoundTag tag && tag.hasUUID("uuid") ? tag.getUUID("uuid") : null;
                return new SlotMeta(ext, owner);
            }
        }
    }

    private static InputStream boundedStream(FileChannel channel, long pos, int length) {
        return new InputStream() {
            long at = pos;
            int left = length;
            @Override public int read() throws IOException {
                byte[] b = new byte[1];
                return read(b, 0, 1) < 0 ? -1 : b[0] & 0xff;
            }
            @Override public int read(byte[] b, int off, int len) throws IOException {
                if (left <= 0) return -1;
                int want = Math.min(len, left);
                int n = channel.read(ByteBuffer.wrap(b, off, want), at);
                if (n <= 0) throw new EOFException("Incomplete read at " + at);
                at += n;
                left -= n;
                return n;
            }
        };
    }

    static byte[] encode(CompoundTag tag) throws IOException {
        var bytes = new ByteArrayOutputStream();
        if (SubLevelStorageFile.COMPRESS_DATA) NbtIo.writeCompressed(tag, bytes);
        else NbtIo.write(tag, new DataOutputStream(bytes));
        return bytes.toByteArray();
    }

    static boolean needsExternal(CompoundTag tag, int sectorSize) {
        if (tag.sizeInBytes() < sectorSize * 64) return false;
        try {
            return encode(tag).length + 5L > 255L * sectorSize;
        } catch (IOException ex) { throw new UncheckedIOException(ex); }
    }

    // The old spans stay occupied until both data and the entire replacement header are durable.
    BitSet write(Map<Integer, CompoundTag> changes) throws IOException {
        var wrapped = new LinkedHashMap<Integer, Payload>(changes.size());
        changes.forEach((slot, tag) -> wrapped.put(slot, tag == null ? null : new Payload(tag, null)));
        return write(wrapped, true);
    }

    BitSet write(Map<Integer, Payload> changes, boolean prepared) throws IOException {
        var external = new BitSet();
        for (var change : changes.entrySet()) {
            int slot = Objects.checkIndex(change.getKey(), 1024);
            var item = change.getValue();
            int word = 0;
            if (item != null && item.tag != null) {
                byte[] payload = item.encoded != null ? item.encoded : encode(item.tag);
                int count = Math.toIntExact(Math.ceilDiv(payload.length + 5L, key.sectorSize()));
                byte type = 0;
                if (count > 255) {
                    if (RollbackJournal.sharedReferenced(folder, key, slot, true))
                        throw new IOException("External slot in use: " + key + "/" + slot);
                    RollbackJournal.replace(key.legacy(folder, slot), payload);
                    payload = new byte[0];
                    count = 1;
                    type = 16;
                    external.set(slot);
                }
                int minSector = HEADER / key.sectorSize();
                int start = live.nextClearBit(minSector);
                for (int next; (next = live.nextSetBit(start)) >= 0 && next - start < count;)
                    start = live.nextClearBit(next);
                if (start < minSector || start > 0xffffff) throw new IOException("Sector address space exhausted");
                int clash = live.nextSetBit(start);
                if (clash >= 0 && clash < start + count)
                    throw new IOException("Copy-on-write sector overlap at " + key + "/" + slot);
                live.set(start, start + count);
                word = start << 8 | count;
                var prefix = ByteBuffer.allocate(5).putInt(payload.length + 1).put(type).flip();
                writeFully(channel, prefix, offset(word));
                writeFully(channel, ByteBuffer.wrap(payload), offset(word) + 5);
            }
            header.putInt(slot * 4, word);
        }
        channel.force(true);
        writeFully(channel, header.clear(), 0);
        channel.force(true);
        return external;
    }

    @Override public void close() throws IOException { channel.close(); }
}
