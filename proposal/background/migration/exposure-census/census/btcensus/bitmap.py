"""A file-backed bitmap with zero 64-bit words omitted. All integers are little-endian on disk."""
import heapq
import mmap
import struct
from contextlib import ExitStack

from .wire import Invalid

LEAF = struct.Struct("<IQ")  # first stored word, mask of the 64 words present
WORD = struct.Struct("<Q")
SALT = dict(zip(("p2pkh","p2wpkh","p2sh","p2wsh"),range(4)))


def bitpos(cls, digest, bits):
    return (int.from_bytes(digest[:5],"big") >> (40-bits)) ^ (SALT[cls] << (bits-2))


def sorted_positions(db, bits):
    # The salt only permutes the four quarters. Within each quarter and
    # class the snapshot primary key already orders the prefix positions.
    def stream(cls, tag, quarter):
        low = (tag ^ quarter) * 64
        start = bytes([tag,low])
        end = bytes([tag,low+64]) if low < 192 else bytes([tag+1])
        for (key,) in db.execute("SELECT DISTINCT k FROM coin WHERE k>=? AND k<? ORDER BY k",(start,end)):
            yield bitpos(cls,key[1:],bits)
    for quarter in range(4):
        yield from heapq.merge(*(stream(c,i,quarter) for c,i in SALT.items()))


def leaf_count(bits):
    return max(1,1 << max(bits-12,0))


def write_bitmap(dest, bits, positions):
    # Input is in increasing order (ties allowed). Write both streams in
    # bounded sequential pages, including empty directory entries.
    leaves = leaf_count(bits)
    with (dest/"prefix.idx").open("wb",buffering=1<<18) as idx, (dest/"prefix.words").open("wb",buffering=1<<18) as data:
        page_size = min(leaves,8192)
        page = bytearray(page_size * LEAF.size)
        base = offset = mask = value = 0
        prev = -1
        for pos in positions:
            word = pos >> 6
            if word != prev:
                if prev >= 0:
                    data.write(WORD.pack(value))
                    if word >> 6 != prev >> 6:
                        LEAF.pack_into(page,((prev >> 6)-base)*LEAF.size,offset,mask)
                        offset += mask.bit_count()
                        mask = 0
                leaf = word >> 6
                if leaf >= base + page_size:
                    idx.write(page)
                    page = bytearray(len(page))
                    base = leaf//page_size*page_size
                    idx.seek(base*LEAF.size)
                prev = word
                mask |= 1 << (word & 63)
                value = 0
            value |= 1 << (pos & 63)
        if prev >= 0:
            data.write(WORD.pack(value))
            LEAF.pack_into(page,((prev >> 6)-base)*LEAF.size,offset,mask)
        idx.write(page)
        idx.truncate(leaves*LEAF.size)


class Bitmap(ExitStack):
    def __init__(self, folder, bits):
        super().__init__()
        self.bits = bits
        try:
            def mapped(name):
                f = self.enter_context((folder/name).open("rb"))
                if not f.seek(0,2):
                    return b""
                return self.enter_context(mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ))
            self.index, self.words = mapped("prefix.idx"), mapped("prefix.words")
            if len(self.index) != leaf_count(bits)*LEAF.size or len(self.words)%8:
                raise Invalid("bitmap files disagree with stored parameters")
        except BaseException:
            self.close()
            raise

    def contains(self, cls, digest):
        pos = bitpos(cls,digest,self.bits)
        offset, mask = LEAF.unpack_from(self.index,(pos >> 12)*LEAF.size)
        bit = 1 << ((pos >> 6) & 63)
        if not mask & bit:
            return False
        word = offset + (mask & (bit-1)).bit_count()
        return self.words[word*8+((pos >> 3) & 7)] & (1 << (pos & 7))
