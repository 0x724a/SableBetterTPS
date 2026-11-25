// Formal-Spec: formal/SableBetterTpsVerify/TwoPhaseStorage.lean sha256:2e776df03c02a85dcdde8f4a82556fa00770215f093e7ac86d5662f1953f4554
// Formal-Spec: formal/tla/AsyncTwoPhaseStorage.cfg sha256:12e2b46b84b1b1aeb230ad786855c8992f540cf46bff0a5a1cc4ca3338d69bfe
// Formal-Spec: formal/tla/AsyncTwoPhaseStorage.tla sha256:09eee253798ee6be2667fff02dd475672f835b5362eac07984a33fade4f02cab
package com.moepus.sablebettertps.storage;

import com.mojang.logging.LogUtils;
import com.sun.jna.platform.win32.*;
import java.io.*;
import java.nio.ByteBuffer;
import java.nio.channels.Channels;
import java.nio.channels.FileChannel;
import java.nio.file.*;
import java.util.*;
import java.util.zip.CRC32C;
import java.util.zip.CheckedOutputStream;
import net.minecraft.nbt.CompoundTag;
import static com.moepus.sablebettertps.storage.SectorFileStore.*;
import static java.nio.file.StandardOpenOption.*;

final class RollbackJournal {
    private static final int MAGIC = 0x53425458, VERSION = 2, COMMIT_ACTIVE = 0x41435456;
    private static final String ACTIVE = ".tx_journal", RECLAIM = ".tx_reclaim";
    record Page(int slot, boolean allocated, boolean retire, byte[] sectors, byte[] side) {}
    record Image(Key key, boolean existed, long size, byte[] header, List<Page> pages, boolean shared) {}

    static Image capture(Path folder, Key key, Map<Integer, CompoundTag> changes) throws IOException {
        Path path = key.path(folder);
        boolean exists = !Files.notExists(path);
        try (var file = exists ? new SectorFileStore(folder, key, false) : null) {
            var pages = new ArrayList<Page>();
            for (var entry : changes.entrySet()) {
                int slot = entry.getKey();
                int span = exists ? file.span(slot) : 0;
                boolean retire = entry.getValue() == null && key.shard() >= 0;
                byte[] sectors = key.shard() < 0 && span != 0 ? file.sectors(span) : new byte[0];
                Path side = key.legacy(folder, slot);
                byte[] old = !retire && !Files.notExists(side) ? Files.readAllBytes(side) : null;
                pages.add(new Page(slot, !retire && key.shard() >= 0 && span == 0, retire, sectors, old));
            }
            return new Image(key, exists, exists ? file.channel.size() : 0,
                    exists ? file.header.array() : new byte[HEADER], pages, true);
        }
    }

    static void syncDirectory(Path dir) throws IOException {
        if (File.separatorChar != '\\') {
            try (var channel = FileChannel.open(dir, READ)) { channel.force(true); }
        }
    }

    static void install(Path from, Path to) throws IOException {
        if (File.separatorChar == '\\') {
            var flags = new WinDef.DWORD(WinBase.MOVEFILE_REPLACE_EXISTING | WinBase.MOVEFILE_WRITE_THROUGH);
            if (!Kernel32.INSTANCE.MoveFileEx(from.toAbsolutePath().toString(), to.toAbsolutePath().toString(), flags))
                throw new IOException("Cannot install " + to + " (Win32 error " + Kernel32.INSTANCE.GetLastError() + ")");
        } else {
            Files.move(from, to, StandardCopyOption.ATOMIC_MOVE, StandardCopyOption.REPLACE_EXISTING);
            syncDirectory(to.getParent());
        }
    }

    static void replace(Path path, byte[] data) throws IOException {
        Path dir = path.getParent();
        if (Files.notExists(dir)) {
            Files.createDirectory(dir);
            syncDirectory(dir.getParent());
        }
        Path temp = path.resolveSibling(path.getFileName() + ".tmp");
        try (var channel = FileChannel.open(temp, CREATE, TRUNCATE_EXISTING, WRITE)) {
            writeFully(channel, ByteBuffer.wrap(data), 0);
            channel.force(true);
        }
        install(temp, path);
    }

    static void begin(Path dir, List<Image> images) throws IOException {
        writeJournal(dir, ACTIVE, images);
    }

    private static void writeJournal(Path dir, String name, List<Image> images) throws IOException {
        Path temp = dir.resolve(name + ".tmp");
        try (var file = FileChannel.open(temp, CREATE, TRUNCATE_EXISTING, WRITE)) {
            var checksum = new CRC32C();
            var out = new DataOutputStream(new CheckedOutputStream(new BufferedOutputStream(Channels.newOutputStream(file)), checksum));
            out.writeInt(MAGIC);
            out.writeInt(VERSION);
            out.writeInt(images.size());
            for (var image : images) {
                out.writeInt(image.key.x());
                out.writeInt(image.key.z());
                out.writeInt(image.key.shard());
                out.writeBoolean(image.existed);
                out.writeLong(image.size);
                out.write(image.header);
                out.writeInt(image.pages.size());
                for (var page : image.pages) {
                    out.writeShort(page.slot);
                    out.writeBoolean(page.allocated);
                    out.writeBoolean(page.retire);
                    out.writeInt(page.sectors.length);
                    out.write(page.sectors);
                    out.writeInt(page.side == null ? -1 : page.side.length);
                    if (page.side != null) out.write(page.side);
                }
            }
            out.writeInt((int) checksum.getValue());
            out.writeInt(COMMIT_ACTIVE);
            out.flush();
            file.force(true);
        }
        install(temp, dir.resolve(name));
    }

    private static byte[] bytes(DataInputStream in, int size) throws IOException {
        if (size < 0 || size > in.available()) throw new EOFException("Invalid journal record length");
        return in.readNBytes(size);
    }

    private static List<Image> decode(Path path) throws IOException {
        try (var file = FileChannel.open(path, READ)) {
            long end = file.size() - 8;
            if (end < 12) throw new StreamCorruptedException("Truncated journal");
            var crc = new CRC32C();
            var page = ByteBuffer.allocate(8192);
            for (long pos = 0; pos < end;) {
                page.clear().limit((int) Math.min(page.capacity(), end - pos));
                readFully(file, page, pos);
                pos += page.position();
                crc.update(page.flip());
            }
            page.clear().limit(8);
            readFully(file, page, end);
            if (page.getInt(0) != (int) crc.getValue() || page.getInt(4) != COMMIT_ACTIVE)
                throw new StreamCorruptedException("Invalid journal checksum or trailer");
            var in = new DataInputStream(new BufferedInputStream(Channels.newInputStream(file)));
            return readImages(in, end);
        }
    }

    private static List<Image> readImages(DataInputStream in, long end) throws IOException {
        if (in.readInt() != MAGIC) throw new IOException("Invalid storage journal");
        int version = in.readInt();
        if (version != 1 && version != VERSION) throw new IOException("Unsupported journal format " + version);
        var images = new ArrayList<Image>();
        int count = in.readInt();
        if (count < 0 || count > end / HEADER) throw new IOException("Invalid journal file count");
        for (int i = 0; i < count; i++) {
            var key = new Key(in.readInt(), in.readInt(), in.readInt());
            boolean existed = in.readBoolean();
            long size = in.readLong();
            byte[] header = bytes(in, HEADER);
            var pages = new ArrayList<Page>();
            int n = in.readInt();
            if (key.shard() < -1 || key.shard() > Short.MAX_VALUE || size < 0 || n < 0 || n > 1024)
                throw new IOException("Invalid journal file record");
            for (int j = 0; j < n; j++) {
                int slot = in.readUnsignedShort();
                if (slot >= 1024) throw new IOException("Invalid journal slot");
                boolean allocated = in.readBoolean(), retire = in.readBoolean();
                var sectors = bytes(in, in.readInt());
                int length = in.readInt();
                pages.add(new Page(slot, allocated, retire, sectors, length == -1 ? null : bytes(in, length)));
            }
            images.add(new Image(key, existed, size, header, pages, version >= 2));
        }
        if (in.available() != 8) throw new IOException("Trailing journal data");
        return images;
    }

    static void recoverIfNeeded(Path dir) throws IOException {
        Files.deleteIfExists(dir.resolve(ACTIVE + ".tmp"));
        if (!Files.notExists(dir.resolve(".tx_corrupt"))) throw new IOException("Quarantined storage journal in " + dir);
        Files.deleteIfExists(dir.resolve(RECLAIM + ".tmp"));
        for (String name : List.of(RECLAIM, ACTIVE)) {
            Path path = dir.resolve(name);
            if (Files.notExists(path)) continue;
            List<Image> images;
            try {
                images = decode(path);
            } catch (StreamCorruptedException ex) {
                LogUtils.getLogger().error("Quarantining damaged storage journal {}", path, ex);
                install(path, dir.resolve(".tx_corrupt"));
                throw ex;
            }
            if (name.equals(ACTIVE)) {
                for (var image : images) restore(dir, image);
                syncDirectory(dir);
                // Removal must itself be durable before later transactions use the restored slots.
                install(path, dir.resolve(ACTIVE + ".tmp"));
                Files.delete(dir.resolve(ACTIVE + ".tmp"));
            } else {
                reclaim(dir, images);
            }
        }
    }

    private static void restore(Path dir, Image image) throws IOException {
        Key key = image.key;
        Path path = key.path(dir);
        Files.deleteIfExists(path.resolveSibling(path.getFileName() + ".tmp"));
        for (var page : image.pages) {
            if (page.retire) continue;
            Path side = image.shared ? key.legacy(dir, page.slot) : key.side(dir, page.slot);
            Files.deleteIfExists(side.resolveSibling(side.getFileName() + ".tmp"));
            if (page.side != null) replace(side, page.side);
            else if (Files.deleteIfExists(side)) syncDirectory(side.getParent());
        }
        if (!image.existed) {
            Files.deleteIfExists(path);
            return;
        }
        try (var file = FileChannel.open(path, CREATE, WRITE)) {
            var header = ByteBuffer.wrap(image.header);
            for (var page : image.pages) {
                int word = header.getInt(4 * page.slot);
                if (page.allocated) header.putInt(4 * page.slot, 0);
                if (page.sectors.length > 0)
                    writeFully(file, ByteBuffer.wrap(page.sectors), (long) (word >>> 8) * key.sectorSize());
            }
            writeFully(file, header, 0);
            file.truncate(image.size);
            file.force(true);
        }
    }

    static List<Image> commit(Path dir, List<Image> images) throws IOException {
        var committed = new ArrayList<Image>();
        for (var image : images) {
            var header = ByteBuffer.allocate(HEADER);
            if (image.pages.stream().anyMatch(Page::retire) && Files.exists(image.key.path(dir))) {
                try (var channel = FileChannel.open(image.key.path(dir), READ)) {
                    if (channel.size() != 0) readFully(channel, header, 0);
                }
                for (var page : image.pages) if (page.retire) header.putInt(4 * page.slot, 0);
            }
            var pages = image.pages.stream().map(p -> new Page(p.slot, false, p.retire, new byte[0], null)).toList();
            committed.add(new Image(image.key, true, 0, header.array(), pages, true));
        }
        writeJournal(dir, RECLAIM, committed);
        return committed;
    }

    static void reclaim(Path dir, List<Image> images) throws IOException {
        for (var image : images) {
            var key = image.key;
            Path path = key.path(dir);
            if (Files.notExists(path)) continue;
            if (image.pages.stream().anyMatch(Page::retire)) {
                // A previously interrupted clear may have torn a word. Repair it before parsing spans.
                try (var channel = FileChannel.open(path, READ, WRITE)) {
                    var header = ByteBuffer.allocate(HEADER);
                    if (image.shared) header.put(image.header);
                    else {
                        readFully(channel, header, 0);
                        for (var page : image.pages) if (page.retire) header.putInt(4 * page.slot, 0);
                    }
                    writeFully(channel, header.flip(), 0);
                    channel.force(true);
                }
            }
        }
        for (var image : images) {
            var key = image.key;
            if (Files.notExists(key.path(dir))) continue;
            try (var store = new SectorFileStore(dir, key, false)) {
                for (var page : image.pages) {
                    if (key.shard() >= 0 && (image.shared || !store.external(page.slot))) {
                        var side = key.side(dir, page.slot);
                        if (Files.deleteIfExists(side)) syncDirectory(side.getParent());
                    }
                    Path legacy = key.legacy(dir, page.slot);
                    if (!Files.notExists(legacy) && !sharedReferenced(dir, key, page.slot, false)) {
                        Files.delete(legacy);
                        syncDirectory(legacy.getParent());
                    }
                }
            }
        }
        if (!Files.notExists(dir.resolve(ACTIVE))) install(dir.resolve(ACTIVE), dir.resolve(ACTIVE + ".tmp"));
        install(dir.resolve(RECLAIM), dir.resolve(ACTIVE + ".tmp"));
        Files.delete(dir.resolve(ACTIVE + ".tmp"));
        syncDirectory(dir);
    }

    private static List<Key> regionFiles(Path dir, Key origin) throws IOException {
        var keys = new ArrayList<Key>();
        try (var paths = Files.newDirectoryStream(dir, origin.region() + ".*")) {
            for (var path : paths) {
                String tail = path.getFileName().toString().substring(origin.region().length() + 1);
                if (tail.equals("slvlr")) keys.add(new Key(origin.x(), origin.z(), -1));
                else if (tail.matches("[0-9]+\\.slvls"))
                    keys.add(new Key(origin.x(), origin.z(), Integer.parseInt(tail.substring(0, tail.indexOf('.')))));
            }
        }
        return keys;
    }

    static boolean sharedReferenced(Path dir, Key origin, int slot, boolean excludeOrigin) throws IOException {
        for (var key : regionFiles(dir, origin)) {
            if (excludeOrigin && origin.equals(key)) continue;
            if (key.shard() >= 0 && Files.exists(key.side(dir, slot))) continue;
            try (var store = new SectorFileStore(dir, key, false)) {
                if (store.external(slot)) return true;
            }
        }
        return false;
    }
}
