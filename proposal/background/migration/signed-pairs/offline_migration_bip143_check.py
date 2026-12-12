"""Run with python3. No dependencies, node, private keys or network.

Question: can independently authorized input/output pairs survive late assembly
of a SegWit v0 transaction, including an unrelated input becoming unavailable?
Checks legacy signature DIGEST semantics only. Does not sign transactions or
test new consensus rules, fee relay policy, post-quantum security or custody.
Source: https://bips.dev/143/ (the first 0x83 P2WSH example).
"""
from hashlib import sha256
from struct import pack
from decimal import Decimal


def h(data):
    return sha256(sha256(data).digest()).digest()


def short_script(script):
    if len(script) >= 253:
        raise ValueError("fixture only implements single-byte script lengths")
    return bytes([len(script)]) + script


def output(value, script):
    return pack("<Q", value) + short_script(script)


def digest(inputs, outputs, i, version=2, locktime=1000000):
    # Narrower than BIP 143: the migration format must reject a missing output.
    if not (0 <= i < min(len(inputs), len(outputs))):
        raise ValueError("missing matching input/output")
    outpoint, script_code, value, sequence = inputs[i]
    return h(pack("<I", version) + bytes(64) + outpoint + short_script(script_code)
             + pack("<QI", value, sequence) + h(outputs[i])
             + pack("<II", locktime, 0x83))


def fixture(i):
    b = pack("<I", i)
    amount = 200000 + i
    # Synthetic exposed-key-style scriptCode and an opaque fixed output script.
    # The latter stands only for bytes, not for an implemented PQ output type.
    inp = (h(b) + b, bytes.fromhex("76a914") + h(b"k" + b)[:20]
           + bytes.fromhex("88ac"), amount, 0xfffffffe)
    return inp, output(amount, bytes.fromhex("0020") + h(b"d" + b))


def check():
    if not __debug__:
        raise RuntimeError("Run without -O; the assertions are the checks.")
    ref = (bytes.fromhex("e9b542c5176808107ff1df906f46bb1f2583b16112b95ee5380665ba7fcfc00100000000"),
           bytes.fromhex("0063ab68210392972e2eb617b2388771abe27235fd5ac44af8e61693261550447a4c3e39da98ac"),
           16777215, 0xffffffff)
    refout = output(10000000, bytes.fromhex("76a914de4b231626ef508c9a74a8517e6783c0546d6b2888ac"))
    assert digest([ref], [refout], 0, 1, 0).hex() == "e9071e75e25b8a1e298a72f0d2e9f4f95a0f5cdf86a533cda597eb402ed13b3a"
    pairs = [fixture(i) for i in range(128)]
    prior = [digest([inp], [out], 0) for inp, out in pairs]
    keep = [i for i in reversed(range(128)) if i != 41]
    ins = [pairs[i][0] for i in keep] + [fixture(900)[0]]
    outs = [pairs[i][1] for i in keep] + [output(4000, bytes([0x51]))]
    def unchanged(outs):
        return sum(digest(ins, outs, j) == prior[i] for j, i in enumerate(keep))
    assert unchanged(outs) == 127
    outs[-1] = output(1000, bytes([0x51]))  # Change sponsor's own contribution
    assert unchanged(outs) == 127
    modified = list(outs)
    modified[0] = pack("<Q", ins[0][2] - 1) + outs[0][8:]
    assert unchanged(modified) == 126 and digest(ins, modified, 0) != prior[keep[0]]
    modified[0] = output(ins[0][2], bytes.fromhex("0020") + h(b"other"))
    assert unchanged(modified) == 126 and digest(ins, modified, 0) != prior[keep[0]]
    print("Matched BIP 143 digest; surviving pairs 127/127 after removal, reversal, sponsorship and fee change.")
    print("Changing the paired value by one satoshi or changing the destination changed that input's digest.")
    print("Illustrative all-or-nothing batch survival for 128 independent inputs, each 99% likely unspent:",
          Decimal(".99") ** 128)


if __name__ == "__main__":
    check()
