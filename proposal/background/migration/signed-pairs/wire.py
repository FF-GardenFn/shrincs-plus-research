"""Serialize just the study fixtures, following vnprc's sizes (topic 3489/1).

Only native witness inputs with empty scriptSig occur here. The single leaf is
a size proxy. The scripts and dummy inputs are not payments for broadcast.
"""
from dataclasses import dataclass
from hashlib import sha256
from struct import pack

MAX_STANDARD_TX_WEIGHT = 400_000
MAX_BLOCK_WEIGHT = 4_000_000


def compact_size(n):
    if not 0 <= n < 2**64:
        raise ValueError(n)
    if n < 253:
        return bytes([n])
    if n <= 0xffff:
        return b'\xfd' + pack('<H', n)
    if n <= 0xffffffff:
        return b'\xfe' + pack('<I', n)
    return b'\xff' + pack('<Q', n)


def var(data):
    return compact_size(len(data)) + data


def push_data(data):
    if len(data) > 255:
        raise ValueError('fixture push too long')
    return (b'\x4c' if len(data) > 75 else b'') + bytes([len(data)]) + data


def p2wpkh_spk(pkh=bytes(20)):
    return b'\x00\x14' + pkh


def p2pkh_spk(pkh):
    return b'\x76\xa9\x14' + pkh + b'\x88\xac'


def final_p2mr_spk(root=bytes(32)):
    return b'\x52\x20' + root


def p2mr_single_leaf(leaf):
    tag = sha256(b'TapLeaf').digest()
    root = sha256(tag + tag + b'\xc0' + var(leaf)).digest()
    return final_p2mr_spk(root), root


@dataclass
class TxIn:
    witness: list

    def base(self):
        return bytes(36) + var(b'') + pack('<I', 0xfffffffe)

    def stack(self):
        return compact_size(len(self.witness)) + b''.join(map(var, self.witness))

    @property
    def base_size(self):
        return len(self.base())

    @property
    def witness_size(self):
        return len(self.stack())


def make_input(kind):
    if kind != 'p2wpkh':
        raise ValueError(kind)
    return TxIn([bytes(72), bytes(33)])


@dataclass
class TxOut:
    value: int
    script: bytes

    def serialize(self):
        return pack('<Q', self.value) + var(self.script)

    @property
    def size(self):
        return len(self.serialize())


@dataclass
class Transaction:
    version: int
    inputs: list
    outputs: list
    locktime: int

    def serialize(self, witness):
        data = [pack('<I', self.version)]
        if witness:
            data.append(b'\x00\x01')
        data.append(compact_size(len(self.inputs)))
        data.extend(i.base() for i in self.inputs)
        data.append(compact_size(len(self.outputs)))
        data.extend(o.serialize() for o in self.outputs)
        if witness:
            data.extend(i.stack() for i in self.inputs)
        data.append(pack('<I', self.locktime))
        return b''.join(data)

    @property
    def weight(self):
        return 3 * len(self.serialize(False)) + len(self.serialize(True))

    @property
    def vsize(self):
        return (self.weight + 3) // 4
