"""Minimal RV64IM encoder and decoder for the Tail7 fragments (two passes, labels, no relaxation).

Every mnemonic below encodes to exactly one 32-bit word; there is no pseudo-instruction that expands
to two words, so word offsets are what the source says. `decode` is written independently of
`encode` (field extraction from the word) and is used to round-trip every emitted word.
"""

REG = {f"x{i}": i for i in range(32)}
REG.update(zero=0, ra=1, sp=2, gp=3, tp=4, t0=5, t1=6, t2=7, s0=8, fp=8, s1=9,
           a0=10, a1=11, a2=12, a3=13, a4=14, a5=15, a6=16, a7=17,
           s2=18, s3=19, s4=20, s5=21, s6=22, s7=23, s8=24, s9=25, s10=26, s11=27,
           t3=28, t4=29, t5=30, t6=31)
ABI = {v: k for k, v in REG.items() if not k.startswith("x") and k != "fp"}
ABI[8] = "s0"

OP_IMM, OP, LOAD, STORE, BRANCH, JAL, JALR, LUI, SYSTEM = 0x13, 0x33, 0x03, 0x23, 0x63, 0x6F, 0x67, 0x37, 0x73

R_TYPE = {  # name: (funct7, funct3)
    "add": (0, 0), "sub": (0x20, 0), "sll": (0, 1), "slt": (0, 2), "sltu": (0, 3), "xor": (0, 4),
    "srl": (0, 5), "sra": (0x20, 5), "or": (0, 6), "and": (0, 7),
    "mul": (1, 0), "mulh": (1, 1), "mulhsu": (1, 2), "mulhu": (1, 3), "div": (1, 4), "divu": (1, 5),
    "rem": (1, 6), "remu": (1, 7),
}
I_ALU = {"addi": 0, "slti": 2, "sltiu": 3, "xori": 4, "ori": 6, "andi": 7}
SHIFT_I = {"slli": (0, 1), "srli": (0, 5), "srai": (0x10, 5)}
LOADS = {"lb": 0, "lh": 1, "lw": 2, "ld": 3, "lbu": 4, "lhu": 5, "lwu": 6}
STORES = {"sb": 0, "sh": 1, "sw": 2, "sd": 3}
BRANCHES = {"beq": 0, "bne": 1, "blt": 4, "bge": 5, "bltu": 6, "bgeu": 7}


def _chk(v, lo, hi, what):
    if not lo <= v <= hi:
        raise ValueError(f"{what} {v} out of range [{lo},{hi}]")


def enc_r(f7, rs2, rs1, f3, rd, op=OP):
    return (f7 << 25) | (rs2 << 20) | (rs1 << 15) | (f3 << 12) | (rd << 7) | op


def enc_i(imm, rs1, f3, rd, op):
    _chk(imm, -2048, 2047, "I-imm")
    return ((imm & 0xFFF) << 20) | (rs1 << 15) | (f3 << 12) | (rd << 7) | op


def enc_s(imm, rs2, rs1, f3):
    _chk(imm, -2048, 2047, "S-imm")
    i = imm & 0xFFF
    return ((i >> 5) << 25) | (rs2 << 20) | (rs1 << 15) | (f3 << 12) | ((i & 31) << 7) | STORE


def enc_b(off, rs2, rs1, f3):
    _chk(off, -4096, 4094, "B-offset")
    if off & 1:
        raise ValueError("odd branch offset")
    i = off & 0x1FFF
    return (((i >> 12) & 1) << 31) | (((i >> 5) & 63) << 25) | (rs2 << 20) | (rs1 << 15) | (f3 << 12) \
        | (((i >> 1) & 15) << 8) | (((i >> 11) & 1) << 7) | BRANCH


def enc_u(imm20, rd, op=LUI):
    _chk(imm20, 0, 0xFFFFF, "U-imm")
    return (imm20 << 12) | (rd << 7) | op


def enc_j(off, rd):
    _chk(off, -(1 << 20), (1 << 20) - 2, "J-offset")
    if off & 1:
        raise ValueError("odd jump offset")
    i = off & 0x1FFFFF
    return (((i >> 20) & 1) << 31) | (((i >> 1) & 1023) << 21) | (((i >> 11) & 1) << 20) \
        | (((i >> 12) & 255) << 12) | (rd << 7) | JAL


def sext(v, bits):
    v &= (1 << bits) - 1
    return v - (1 << bits) if v >> (bits - 1) else v


def decode(w, pc=0):
    """Independent decoder: returns (mnemonic, operands-text, target-or-None). Raises on anything outside
    the RV64IM subset this package emits."""
    op, rd, f3, rs1, rs2, f7 = w & 127, (w >> 7) & 31, (w >> 12) & 7, (w >> 15) & 31, (w >> 20) & 31, w >> 25
    r = lambda i: ABI[i]
    if w == 0x00000073:
        return "ecall", "", None
    if op == LUI:
        return "lui", f"{r(rd)}, {hex(w >> 12)}", None
    if op == JAL:
        off = sext(((w >> 31) << 20) | (((w >> 12) & 255) << 12) | (((w >> 20) & 1) << 11) | (((w >> 21) & 1023) << 1), 21)
        return "jal", f"{r(rd)}, {off:+d}", pc + off
    if op == JALR and f3 == 0:
        return "jalr", f"{r(rd)}, {sext(w >> 20, 12)}({r(rs1)})", None
    if op == BRANCH and f3 in BRANCHES.values():
        off = sext(((w >> 31) << 12) | (((w >> 7) & 1) << 11) | (((w >> 25) & 63) << 5) | (((w >> 8) & 15) << 1), 13)
        name = {v: k for k, v in BRANCHES.items()}[f3]
        return name, f"{r(rs1)}, {r(rs2)}, {off:+d}", pc + off
    if op == LOAD and f3 in LOADS.values():
        name = {v: k for k, v in LOADS.items()}[f3]
        return name, f"{r(rd)}, {sext(w >> 20, 12)}({r(rs1)})", None
    if op == STORE and f3 in STORES.values():
        name = {v: k for k, v in STORES.items()}[f3]
        imm = sext(((w >> 25) << 5) | ((w >> 7) & 31), 12)
        return name, f"{r(rs2)}, {imm}({r(rs1)})", None
    if op == OP_IMM:
        if f3 == 1 and (w >> 26) == 0:
            return "slli", f"{r(rd)}, {r(rs1)}, {(w >> 20) & 63}", None
        if f3 == 5 and (w >> 26) in (0, 0x10):
            return ("srli" if (w >> 26) == 0 else "srai"), f"{r(rd)}, {r(rs1)}, {(w >> 20) & 63}", None
        name = {v: k for k, v in I_ALU.items()}.get(f3)
        if name:
            return name, f"{r(rd)}, {r(rs1)}, {sext(w >> 20, 12)}", None
    if op == OP:
        for name, (g7, g3) in R_TYPE.items():
            if (f7, f3) == (g7, g3):
                return name, f"{r(rd)}, {r(rs1)}, {r(rs2)}", None
    raise ValueError(f"word {w:08x} at {pc:#x} is outside the emitted subset")


class Asm:
    """Two-pass assembler. `ins` lines are tuples; labels are strings ending in ':'.
    `base` is the address of the first word. Branch/jump targets may be labels or absolute ints."""

    def __init__(self, base, labels=None):
        self.base = base
        self.items = []
        self.ext = dict(labels or {})

    def label(self, name):
        self.items.append(("label", name))

    def __call__(self, mnem, *ops, note=""):
        self.items.append((mnem, ops, note))

    def assemble(self):
        labels, pc = {}, self.base
        for it in self.items:
            if it[0] == "label":
                if it[1] in labels or it[1] in self.ext:
                    raise ValueError(f"duplicate label {it[1]}")
                labels[it[1]] = pc
            else:
                pc += 4
        self.labels = labels
        allk = dict(self.ext)
        allk.update(labels)
        words, lines, pc = [], [], self.base
        for it in self.items:
            if it[0] == "label":
                lines.append((None, None, it[1] + ":", ""))
                continue
            mnem, ops, note = it
            w = self._enc(mnem, ops, pc, allk)
            words.append(w)
            lines.append((pc, w, mnem + " " + ", ".join(str(o) if not isinstance(o, int) or abs(o) < 4096 else hex(o) for o in ops), note))
            pc += 4
        self.words, self.lines = words, lines
        return words

    @staticmethod
    def _tgt(t, allk):
        return allk[t] if isinstance(t, str) else t

    def _enc(self, m, ops, pc, allk):
        R = lambda x: REG[x]
        if m in R_TYPE:
            f7, f3 = R_TYPE[m]
            return enc_r(f7, R(ops[2]), R(ops[1]), f3, R(ops[0]))
        if m in I_ALU:
            return enc_i(ops[2], R(ops[1]), I_ALU[m], R(ops[0]), OP_IMM)
        if m in SHIFT_I:
            hi, f3 = SHIFT_I[m]
            _chk(ops[2], 0, 63, "shamt")
            return enc_i((hi << 6) | ops[2], R(ops[1]), f3, R(ops[0]), OP_IMM) if hi == 0 else \
                ((hi << 26) | (ops[2] << 20) | (R(ops[1]) << 15) | (f3 << 12) | (R(ops[0]) << 7) | OP_IMM)
        if m in LOADS:  # ld rd, imm, rs1
            return enc_i(ops[1], R(ops[2]), LOADS[m], R(ops[0]), LOAD)
        if m in STORES:  # sd rs2, imm, rs1
            return enc_s(ops[1], R(ops[0]), R(ops[2]), STORES[m])
        if m in BRANCHES:
            return enc_b(self._tgt(ops[2], allk) - pc, R(ops[1]), R(ops[0]), BRANCHES[m])
        if m == "lui":
            return enc_u(ops[1], R(ops[0]))
        if m == "jal":
            return enc_j(self._tgt(ops[1], allk) - pc, R(ops[0]))
        if m == "jalr":
            return enc_i(ops[1], R(ops[2]), 0, R(ops[0]), JALR)
        if m == "ecall":
            return 0x00000073
        # one-word pseudo-instructions
        if m == "li":
            return enc_i(ops[1], 0, 0, R(ops[0]), OP_IMM)
        if m == "mv":
            return enc_i(0, R(ops[1]), 0, R(ops[0]), OP_IMM)
        if m == "not":
            return enc_i(-1, R(ops[1]), 4, R(ops[0]), OP_IMM)
        if m == "j":
            return enc_j(self._tgt(ops[0], allk) - pc, 0)
        if m == "ret":
            return enc_i(0, 1, 0, 0, JALR)
        if m == "beqz":
            return enc_b(self._tgt(ops[1], allk) - pc, 0, R(ops[0]), 0)
        if m == "bnez":
            return enc_b(self._tgt(ops[1], allk) - pc, 0, R(ops[0]), 1)
        raise ValueError(f"unknown mnemonic {m}")


def reencode_target(w, pc, new_target):
    """Same JAL or branch instruction (same registers, same condition) with a new absolute target."""
    op = w & 127
    if op == JAL:
        return enc_j(new_target - pc, (w >> 7) & 31)
    if op == BRANCH:
        return enc_b(new_target - pc, (w >> 20) & 31, (w >> 15) & 31, (w >> 12) & 7)
    raise ValueError(f"{w:08x} is not a jump or branch")


def text(w, pc):
    m, o, _ = decode(w, pc)
    return (m + " " + o).strip()
