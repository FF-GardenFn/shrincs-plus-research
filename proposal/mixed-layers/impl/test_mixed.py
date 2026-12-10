"""Run from the repository root: python3 -B proposal/mixed-layers/impl/test_mixed.py

Reads proposal/shared-certificate/stateless.py (the independent DRAFT implementation)
and proposal/mixed-layers/model.py (the cost model), both read-only.
"""

import hashlib
import hmac
import importlib.util
import json
import math
import statistics
import sys
import unittest
from dataclasses import replace
from pathlib import Path

if __package__:
    from . import experiment as exp, mixed as m
else:
    import experiment as exp
    import mixed as m


PROPOSAL = Path(__file__).resolve().parents[2]   # proposal/


def read_module(name, relative):
    # Do not write .pyc to either read-only input directory, even without -B.
    path = PROPOSAL / relative
    previous = sys.dont_write_bytecode
    try:
        sys.dont_write_bytecode = True
        spec = importlib.util.spec_from_file_location(name, path)
        module = importlib.util.module_from_spec(spec)
        sys.modules[name] = module
        spec.loader.exec_module(module)
        return module
    finally:
        sys.dont_write_bytecode = previous


ref = read_module('shrincs_stateless_reference', 'shared-certificate/stateless.py')
model = read_module('mixed_cost_model', 'mixed-layers/model.py')
# reserve2 uses the geometry of REVIEW, but an 11-bit filter.
LAYERS, A, K, _ = model.REVIEW
G = 11
MODEL = model.score(LAYERS, A, K, G)
PS = [2.0 ** -G] + [c.p for _, c in LAYERS]
FIXED = model.basecost(LAYERS, A, K)[-1] - LAYERS[-1][1].v
MIXED_LABEL = b'SHRINCS stateless mixed-5131 v1'


def flip(data, loc, mask=1):
    return data[:loc] + bytes([data[loc] ^ mask]) + data[loc+1:]


def hkdf_sha256(ikm, info, length, salt=b''):
    """HKDF-SHA256 written here from RFC 5869 (checked against its test case 3)."""
    prk = hmac.digest(salt or bytes(32), ikm, 'sha256')
    okm, block = b'', b''
    for i in range(1, -(-length // 32) + 1):
        block = hmac.digest(prk, block + info + bytes([i]), 'sha256')
        okm += block
    return okm[:length]


def fields(p=m.MIXED):
    """Field name -> (offset, size) of the wire layout."""
    out, offset = {}, 0
    for name, size in p.layout():
        out[name] = (offset, size)
        offset += size
    return out


class DraftRegression(unittest.TestCase):
    def test_five_independent_keys_against_read_only_signer(self):
        for i, (length, ctx_len) in enumerate([(0, 0), (32, 0), (53, 1), (64, 255), (128, 7)]):
            c = exp.inputs(f'draft-{i:02d}', length, ctx_len, deterministic=i in (0, 3))
            with self.subTest(case=c.name):
                other = ref.Signer(c.seeds)
                key, kg = m.keygen(m.DRAFT, c.seeds)
                # DRAFT keeps the draft's split of the caller's seed: no derivation.
                self.assertEqual(m.derive_seeds(m.DRAFT, c.seeds), (c.seeds, 0))
                self.assertEqual(key.pub, other.pub)
                self.assertEqual((kg.stateless, kg.companion, kg.derivation), (292351, 521, 0))
                other.tweak.metered = True  # keygen was unmetered in the reference
                expected = other.sign(c.msg, c.ctx, c.opt)
                sig, work = m.sign(key, c.msg, c.ctx, c.opt)
                self.assertEqual(len(sig), 5777)
                self.assertEqual(sig, expected)
                self.assertEqual((work.filter_trials, work.layer_trials), (1, (0,) * 5))
                # Each verifier receives the other implementation's output.
                verdict = ref.verify(other.pub, c.msg, sig, c.ctx)
                self.assertTrue(verdict[0])
                self.assertEqual(m.verify(m.DRAFT, key.pub, c.msg, expected, c.ctx), verdict)
                # Cross-check the signing meter too: instrument the reference
                # tree calls; its trial() leaves the HMAC and digest unmetered.
                self.assertEqual(work.forest_blocks + sum(work.layer_blocks), other.tweak.work)
                self.assertEqual(work.prf_blocks, ref.blocks(34 + length + ctx_len) + 1)
                self.assertEqual(work.digest_blocks, ref.blocks(66 + length + ctx_len) + 2)
                self.assertEqual(work.total, work.prf_blocks + work.digest_blocks
                                 + work.forest_blocks + sum(work.layer_blocks))

    def test_supplied_draft_vectors(self):
        directory = Path(ref.__file__).parent / 'vectors'
        doc = json.loads((directory / 'manifest.json').read_text())
        for group in doc['groups']:
            for member in group['members']:
                filename = f"{group['label']}-i{member['input']}.sig"
                with self.subTest(file=filename):
                    sig = (directory / filename).read_bytes()
                    args = (bytes.fromhex(doc['public_key']), bytes.fromhex(member['message']),
                            sig, bytes.fromhex(doc['context']))
                    self.assertEqual(hashlib.sha256(sig).hexdigest(), member['sha256'])
                    verdict = m.verify(m.DRAFT, *args)
                    self.assertEqual(verdict, ref.verify(*args))
                    self.assertTrue(verdict[0])
                    # A DRAFT signature is never a MIXED one (today by its length).
                    self.assertEqual(m.verify(m.MIXED, *args), (False, 0))


class Encoding(unittest.TestCase):
    def test_uneven_route_and_eleven_disjoint_filter_bits(self):
        marks = [0, 1, 0x3fff, 0x1abc, 0x2000, 0x33, 0x2222, 0x1f, 0xf00]
        forest = sum(mark << (14 * (8-k)) for k, mark in enumerate(marks))
        tree = (0x1ab << 25) | (0x1c3 << 16) | (0x6b << 8) | 0xe3
        want = [(tree, 0xa6), (tree >> 8, 0xe3), (tree >> 16, 0x6b),
                (tree >> 25, 0x1c3), (0, 0x1ab)]
        # Set ALL discarded field-padding bits, including the low five tail bits.
        dig = ((forest * 4 + 3).to_bytes(16, 'big')
               + ((63 << 34) | tree).to_bytes(5, 'big') + bytes.fromhex('a6 00 1f')
               + b'\xff' * 8)
        self.assertEqual(m._route(m.MIXED, dig), (marks, want))
        self.assertTrue(m._gate(m.MIXED, dig))
        for i in range(11):
            bad = flip(dig, 22 + i // 8, 1 << (7 - i % 8))
            with self.subTest(filter_bit=i):
                self.assertFalse(m._gate(m.MIXED, bad))
                self.assertEqual(m._route(m.MIXED, bad), (marks, want))

    def test_target_words_and_full_grind_transcript(self):
        self.assertEqual(m._digits(b'\xff' * 16, 5, 26), [31] * 25 + [28])
        self.assertEqual(m._digits(b'\x80' + bytes(14) + b'\x01', 5, 26),
                         [16] + [0] * 24 + [4])
        seed, child = bytes(range(16)), bytes(range(16, 32))
        # Literal 22-byte address including a nonzero keypair and all 8 tree bytes.
        addr = bytes.fromhex('02 0123456789abcdef 07 00000123 00000000 00000000')
        # The draft's H_grind layout with the full address and a 16-byte child:
        # 22 + 16 + 8 zero bytes + 2 = 48 bytes after the cached block, so the
        # counter is the low half of message word 11 (high half zero), followed
        # by the padding word, and one compression covers each trial.
        self.assertEqual((len(addr + child + bytes(8)) + 2, m.blocks(48)), (48, 1))
        for layer, width, pad, target in [(m.MIXED.layers[0], 5, '00', 483),
                                         (m.MIXED.layers[3], 4, '', 293)]:
            with self.subTest(width=width):
                self.assertEqual(layer.target, target)
                for j in range(65536):
                    ctr = j.to_bytes(2, 'big')
                    h = hashlib.sha256(seed + bytes(48) + addr + child + bytes(8) + ctr).digest()[:16]
                    bits = ''.join(f'{b:08b}' for b in h) + pad
                    digits = [int(bits[k:k+width], 2) for k in range(0, len(bits), width)]
                    if sum(digits) == target:
                        break
                else:
                    self.fail('test fixture exhausted the counter')
                meter = m._Meter(hashlib.sha256(seed + bytes(48)))
                got = m._signing_word(meter, layer, 2, 0x0123456789abcdef, 0x123, child)
                self.assertEqual(got, (ctr, digits, j + 1))
                self.assertEqual(meter.work, j + 1)

    def test_counter_exhaustion_never_wraps(self):
        class NoHit:
            count = 0

            def tweak(self, addr, data):
                # Fails if signing skips zero, omits 65535, or retries on overflow.
                assert data[-10:] == bytes(8) + self.count.to_bytes(2, 'big')
                self.count += 1
                return bytes(16)

        hashes = NoHit()
        with self.assertRaises(m.SearchExhausted):
            m._signing_word(hashes, m.MIXED.layers[0], 0, 0, 0, bytes(16))
        self.assertEqual(hashes.count, 65536)

    def test_per_layer_format_dispatch(self):
        # A small round-trip with both modes under one key. Also exercises a
        # partial-byte bottom leaf and a checksummed top above a fixed-sum layer.
        p = m.Parameters('test only', (m.Layer(2, 4), m.Layer(3, 5, 483), m.Layer(1, 4)),
                         2, 2, 3)
        c = exp.inputs('dispatch', 7, 3)
        key, _ = m.keygen(p, c.seeds)
        sig, cost = m.sign(key, c.msg, c.ctx, c.opt)
        self.assertEqual(len(sig), 17 + 2*3*16 + (35+26+35+2+3+1)*16 + 2)
        self.assertEqual(cost.layer_trials[::2], (0, 0))
        self.assertGreaterEqual(cost.layer_trials[1], 1)
        self.assertTrue(m.verify(p, key.pub, c.msg, sig, c.ctx)[0])

    def test_suite_seed_derivation(self):
        # The test's HKDF against RFC 5869 A.3 (salt and info empty, L = 42).
        self.assertEqual(hkdf_sha256(bytes([11]) * 22, b'', 42).hex(),
                         '8da4e775a563c18f715f802a063c5a31b8a11f5c5ee1879ec3454e5f3c738d2d'
                         '9d201395faa4b61a96c8')
        self.assertEqual(m.MIXED.seed_label, MIXED_LABEL)
        self.assertIsNone(m.DRAFT.seed_label)
        for i in range(3):
            seeds = exp.inputs(f'derivation-{i}').seeds
            with self.subTest(case=i):
                material, work = m.derive_seeds(m.MIXED, seeds)
                self.assertEqual(material, hkdf_sha256(seeds, MIXED_LABEL, 48))
                # Extract 2+2, T(1) 2+2, T(2) 3+2: every HMAC pad block counted.
                self.assertEqual(work, 13)
                other = replace(m.MIXED, seed_label=MIXED_LABEL + b'x')
                self.assertNotEqual(m.derive_seeds(other, seeds)[0], material)
                key, kg = m.keygen(replace(m.MIXED, layers=(m.Layer(1, 4),) * 5), seeds)
                self.assertEqual((key.pub[:16], key._secret, kg.derivation),
                                 (material[32:], material[:16], 13))
        with self.assertRaises(ValueError):
            m.derive_seeds(m.MIXED, bytes(47))


class ToySumForgery(unittest.TestCase):
    def test_toy_forgery_is_complete_except_the_sum_and_rejected(self):
        """The review's attack, on a suite small enough to run: drop the sum check and
        one victim signature lets anyone sign a fresh message (grind a counter whose
        digits dominate the exposed ones, advance the opened chains)."""
        bits, target = 8, 1400
        toy = m.Parameters('toy', (m.Layer(1, 4), m.Layer(1, bits, target)), 2, 2, 0)
        top, bottom = toy.layers[1], toy.layers[0]
        victim = exp.inputs('toy-victim', 14, 0, deterministic=True)
        key, _ = m.keygen(toy, victim.seeds)
        sig, _ = m.sign(key, victim.msg, victim.ctx, victim.opt)
        pub = key.pub
        self.assertTrue(m.verify(toy, pub, victim.msg, sig)[0])
        ok, trace = exp.replay(toy, pub, victim.msg, sig)
        self.assertTrue(ok)
        exposed = trace['layers'][1]
        exposed_digits, leaf = exposed['word'], exposed['leaf']
        self.assertEqual((exposed['tree'], sum(exposed_digits)), (0, target))
        path = sig[exposed['path_at']:]
        # The forger knows only public values; its own FORS and bottom layer use
        # a secret of its choosing under the victim's public seed.
        meter = m._Meter(hashlib.sha256(pub[:16] + bytes(48)))
        address = m._grind_address(1, 0, leaf)
        forged = None
        for attempt in range(64):
            def draw(label, n):
                return hashlib.shake_256(f'toy forgery/{attempt}/{label}'.encode()).digest(n)
            msg, r, own = draw('message', 16), draw('R', 16), draw('secret', 16)
            dig = m._digest(meter, pub, r, m._bound(pub, msg, b''))
            marks, positions = m._route(toy, dig)
            if positions[1] != (0, leaf):
                continue
            proof, fors_pk = m._forest(meter, toy, own, *positions[0], marks)
            cert, node = m._xmss(meter, own, bottom, 0, *positions[0],
                                 m._tw_word(bottom, fors_pk), True)
            for c in range(1 << 16):
                ctr = c.to_bytes(2, 'big')
                word = m._grind_digits(meter, top, address, node, ctr)
                if all(a >= b for a, b in zip(word, exposed_digits)):
                    chains = b''.join(
                        m._advance(meter.tweak, m._address(1, 0, 0, leaf, j, 0)[:-4],
                                   exposed['values'][j], exposed_digits[j], word[j])
                        for j in range(top.chains))
                    forged = (msg, m.TAG + r + proof + cert + ctr + chains + path, word)
                    break
            if forged:
                break
        self.assertIsNotNone(forged, 'no forgery found within the fixed budget')
        msg, fake, word = forged
        self.assertNotEqual(msg, victim.msg)
        self.assertEqual(len(fake), toy.signature_bytes)
        self.assertGreater(sum(word), target)
        # Complete except for the sum: without that one check it reaches the
        # victim's root. The verifier must reject it.
        self.assertTrue(exp.replay(toy, pub, msg, fake, skip=('sum',))[0])
        self.assertFalse(exp.replay(toy, pub, msg, fake)[0])
        self.assertFalse(m.verify(toy, pub, msg, fake)[0])


def report(rows):
    print('\nMeasured cases (one independent key per row; trials include success):')
    print('case,bytes,verify,keygen_sl,keygen_full,sign,filter,L0,L1,L2,L3,L4')
    for r in rows:
        print(r.case.name, len(r.sig), r.verify, r.kg.stateless, r.kg.total, r.sign.total,
              r.sign.filter_trials, *r.sign.layer_trials, sep=',')

    n = len(rows)
    variances = [(1 - p) / p**2 for p in PS]
    sign_se = math.sqrt((16 * variances[0] + sum(variances[1:])) / n)
    print('\n| Quantity | Measured mean | Sample SD | Min–max | Model mean'
          ' | Acceptance p | Expected SE of mean |')
    print('|---|---:|---:|---:|---:|---:|---:|')

    def line(name, values, predicted, p=None, se=None):
        show = lambda x: '—' if x is None else f'{x:,.2f}'
        prob = '—' if p is None else f'{p:.12f}'
        print(f'| {name} | {show(statistics.mean(values))} | {show(statistics.stdev(values))} '
              f'| {min(values):,}–{max(values):,} | {show(predicted)} | {prob} | {show(se)} |')

    line('Signature bytes', [len(r.sig) for r in rows], MODEL['bytes'])
    line('Verify blocks, message + context ≤ 53 B', [r.verify for r in rows], MODEL['avg'])
    line('Keygen: stateless tree', [r.kg.stateless for r in rows], MODEL['kg'])
    line('Keygen: companion', [r.kg.companion for r in rows], None)
    line('Keygen: seed derivation', [r.kg.derivation for r in rows], None)
    line('Keygen: full public key', [r.kg.total for r in rows], None)
    line('Sign blocks', [r.sign.total for r in rows], MODEL['mean'], se=sign_se)
    for i, name in enumerate(['Filter', 'L0', 'L1', 'L2', 'L3', 'L4']):
        values = [r.sign.filter_trials if i == 0 else r.sign.layer_trials[i-1] for r in rows]
        line(name + ' trials', values, 1 / PS[i], PS[i], math.sqrt(variances[i] / n))
    print(f"Model signing P99: {MODEL['p99']:,}; no population P99 inferred from {n} draws.")


class MixedSignatures(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        # Always sign from scratch; no shared subtrees or vectors in these measurements.
        cls.rows = [exp.run_case(exp.sample(i)) for i in range(exp.SAMPLE_COUNT)]
        cls.padding = exp.run_case(exp.padding_case())

    def test_layout_and_all_signature_lengths(self):
        layout = list(m.MIXED.layout())
        expected = [1, 16] + [16, 224] * 9 + [2, 416, 128] * 3 + [2, 512, 144] * 2
        self.assertEqual([size for _, size in layout], expected)
        offset = 0
        print('\nMIXED field layout (zero-based, end exclusive):')
        for name, width in layout:
            print(f'  [{offset:4d}, {offset+width:4d})  {name:16s} {width:3d} B')
            offset += width
        print(f'  Message filter: 0 additional wire bytes. Total: {offset:,} B.')
        self.assertEqual(offset, 5131)
        self.assertEqual(offset, MODEL['bytes'])
        for row in [*self.rows, self.padding]:
            with self.subTest(case=row.case.name):
                self.assertEqual(len(row.sig), offset)
                cursor, i = 0, 0
                for name, width in layout:
                    if name.endswith('.counter'):
                        ctr = int.from_bytes(row.sig[cursor:cursor+width], 'big')
                        self.assertEqual(ctr + 1, row.sign.layer_trials[i])
                        i += 1
                    cursor += width
                self.assertEqual((i, cursor), (5, len(row.sig)))

    def test_verify_cost_and_padding_boundary(self):
        # 1,571 holds for message plus context of at most 53 bytes (all 20 rows: 32 + 0).
        self.assertEqual((MODEL['avg'], MODEL['max']), (1571, 1571))
        for row in self.rows:
            with self.subTest(case=row.case.name):
                self.assertTrue(row.accepted)
                self.assertLessEqual(len(row.case.msg) + len(row.case.ctx), 53)
                self.assertEqual(row.verify, MODEL['max'])
        # A real, valid signature at len(msg)+len(ctx)=54 takes one extra block.
        self.assertEqual(len(self.padding.case.msg) + len(self.padding.case.ctx), 54)
        self.assertTrue(self.padding.accepted)
        self.assertEqual(self.padding.verify, 1572)

    def test_keygen_cost_both_roots(self):
        self.assertEqual(MODEL['kg'], 267263)
        for row in [*self.rows, self.padding]:
            with self.subTest(case=row.case.name):
                self.assertEqual(row.kg.stateless, MODEL['kg'])
                self.assertEqual(row.kg.companion, 32 * (1+15) + 9)
                self.assertEqual(row.kg.derivation, 13)
                self.assertEqual(row.kg.total, 267263 + 521 + 13)

    def test_signing_cost_and_search_statistics(self):
        self.assertGreaterEqual(len(self.rows), 20)
        self.assertEqual(len({r.case.msg for r in self.rows}), len(self.rows))
        self.assertEqual(len({r.key.pub for r in self.rows}), len(self.rows))
        self.assertEqual(FIXED, 1621803)
        self.assertEqual(round(MODEL['mean']), 1632585)
        for r in [*self.rows, self.padding]:
            w = r.sign
            length = len(r.case.msg) + len(r.case.ctx)
            with self.subTest(case=r.case.name):
                self.assertEqual(w.prf_blocks, ref.blocks(34 + length) + 1)
                self.assertEqual(w.digest_blocks, (ref.blocks(66 + length) + 2) * w.filter_trials)
                self.assertEqual(w.forest_blocks, K * (3*(1 << A) - 1) + model.tip(K))
                for i, (h, c) in enumerate(LAYERS):
                    tree = model.tree(c.n, c.w, h)
                    if i == len(LAYERS) - 1:
                        tree -= c.v + h + model.tip(c.n)
                    self.assertEqual(w.layer_blocks[i], tree + w.layer_trials[i])
                self.assertEqual(w.total, w.prf_blocks + w.digest_blocks + w.forest_blocks
                                 + sum(w.layer_blocks))
                self.assertEqual(w.total, FIXED - 3 + w.prf_blocks + w.digest_blocks
                                 + sum(w.layer_trials))
        # Exact costs are assertions. The distance between two means is an
        # experimental observation, not a flaky pass/fail threshold.
        report(self.rows)

    def test_message_filter_search_from_hmac(self):
        for r in [*self.rows, self.padding]:
            c = r.case
            payload = ref.bound(r.key.pub, c.msg, c.ctx)
            opt = c.opt if c.opt is not None else r.key.pub[:16]
            # The PRF key is the suite-derived sk_prf, not the caller's seed bytes.
            prf_key = hkdf_sha256(c.seeds, MIXED_LABEL, 48)[16:32]
            self.assertNotEqual(prf_key, c.seeds[16:32])
            first = hmac.digest(prf_key, opt + payload, 'sha256')[:16]
            start = int.from_bytes(first, 'big')
            with self.subTest(case=c.name):
                self.assertGreaterEqual(r.sign.filter_trials, 1)
                for i in range(r.sign.filter_trials):
                    nonce = ((start + i) % 2**128).to_bytes(16, 'big')
                    dig = ref.digest(r.key.pub, nonce, payload)
                    passes = dig[22] == 0 and dig[23] < 32
                    self.assertEqual(passes, i == r.sign.filter_trials - 1)
                self.assertEqual(r.sig[1:17], nonce)

    def test_filter_alone_can_reject_an_otherwise_correct_opening(self):
        r = self.rows[0]   # the source of the stored filter vector
        self.assertGreater(r.sign.filter_trials, 1)
        plain = replace(m.MIXED, name='ungated control', filter_bits=0)
        # Identical tree geometry and real key. Authenticate the *first* R with
        # complete FORS/XMSS openings; only the verifier's gate can distinguish it.
        sig = exp.unfiltered_signature(r)
        self.assertEqual(sig, (exp.VECTORS / f'{r.case.name}-filter.sig').read_bytes())
        args = (r.key.pub, r.case.msg, sig, r.case.ctx)
        self.assertEqual(m.verify(plain, *args), (True, 1571))
        self.assertEqual(m.verify(m.MIXED, *args), (False, 4))

    def test_reject_bit_flip_in_every_field(self):
        r = self.rows[0]
        cursor = checked = 0
        for name, size in m.MIXED.layout():
            # One bit in each 16-byte value, and one in *each byte* of each counter.
            stride = 1 if name.endswith('.counter') else 16
            for j in range(0, size, stride):
                with self.subTest(field=name, offset=cursor+j):
                    bad = flip(r.sig, cursor + j)
                    self.assertFalse(m.verify(m.MIXED, r.key.pub, r.case.msg, bad)[0])
                    checked += 1
            cursor += size
        self.assertEqual((cursor, checked), (5131, 331))
        # The only transmitted filter input is R. Check all 128 one-bit changes
        # against an independent H_msg, including rejection at the filter itself.
        payload = ref.bound(r.key.pub, r.case.msg, r.case.ctx)
        early = 0
        for i in range(128):
            mutated = flip(r.sig, 1 + i // 8, 1 << (i % 8))
            dig = ref.digest(r.key.pub, mutated[1:17], payload)
            verdict, cost = m.verify(m.MIXED, r.key.pub, r.case.msg, mutated)
            self.assertFalse(verdict)
            self.assertEqual(cost == 4, bool(dig[22] or dig[23] >> 5))
            early += cost == 4
        self.assertGreater(early, 0)

    def test_reject_wrong_bindings_key_and_framing(self):
        r = self.padding
        pk, msg, ctx, sig = r.key.pub, r.case.msg, r.case.ctx, r.sig
        cases = {
            'message': (pk, flip(msg, 0), sig, ctx),
            'context': (pk, msg, sig, flip(ctx, 0)),
            'context/message boundary': (pk, msg[1:], sig, ctx + msg[:1]),
            'wrong full public key': (self.rows[1].key.pub, msg, sig, ctx),
            'pk_seed': (flip(pk, 0), msg, sig, ctx),
            'stateless root': (flip(pk, 16), msg, sig, ctx),
            'companion binding': (flip(pk, 32), msg, sig, ctx),
            'all-zero signature': (pk, msg, bytes(len(sig)), ctx),
        }
        for name, args in cases.items():
            with self.subTest(change=name):
                self.assertFalse(m.verify(m.MIXED, *args)[0])
        # Framing: rejected before any hash, with nothing raised.
        framing = {
            'short key': (pk[:-1], msg, sig, ctx),
            'long context': (pk, msg, sig, bytes(256)),
            'truncated': (pk, msg, sig[:-1], ctx),
            'extended': (pk, msg, sig + b'\0', ctx),
        }
        for name, args in framing.items():
            with self.subTest(change=name):
                self.assertEqual(m.verify(m.MIXED, *args), (False, 0))
        self.assertEqual(m.verify(m.DRAFT, pk, msg, sig, ctx), (False, 0))

    def test_public_key_length_shift_is_rejected(self):
        # The review's case: key pk || msg[0] with message msg[1:] binds the same bytes.
        r = self.rows[0]
        pk, msg, ctx = r.key.pub, r.case.msg, r.case.ctx
        args = (pk + msg[:1], msg[1:], r.sig, ctx)
        self.assertEqual(m._bound(pk + msg[:1], msg[1:], ctx), m._bound(pk, msg, ctx))
        self.assertTrue(exp.replay(m.MIXED, *args, skip=('public_key_length',))[0])
        self.assertEqual(m.verify(m.MIXED, *args), (False, 0))

    def test_stored_vectors_match_fresh_signatures_and_manifest(self):
        doc = json.loads((exp.VECTORS / 'manifest.json').read_text())
        expected = [*self.rows[:4], self.padding]
        self.assertEqual(len(doc['vectors']), len(expected))
        for entry, r in zip(doc['vectors'], expected):
            with self.subTest(file=entry['file']):
                self.assertEqual(exp.vector_entry(r), entry)
                self.assertEqual((exp.VECTORS / entry['file']).read_bytes(), r.sig)
                self.assertTrue(r.accepted)

    def test_negative_vectors_each_need_their_one_check(self):
        doc = json.loads((exp.VECTORS / 'manifest.json').read_text())
        r = self.rows[0]
        unfiltered = (exp.VECTORS / f'{r.case.name}-filter.sig').read_bytes()
        expected = exp.negative_cases(r, unfiltered)
        self.assertEqual(len(doc['negative_vectors']), len(expected))
        checks = []
        for stored, (entry, sig) in zip(doc['negative_vectors'], expected):
            with self.subTest(file=stored['file'], check=stored['rejected_by']):
                data = (exp.VECTORS / stored['file']).read_bytes()
                self.assertEqual(data, sig)
                self.assertEqual(hashlib.sha256(data).hexdigest(), stored['sha256'])
                args = (bytes.fromhex(stored['public_key_hex']), bytes.fromhex(stored['message_hex']),
                        data, bytes.fromhex(stored['context_hex']))
                verdict = m.verify(m.MIXED, *args)
                self.assertFalse(verdict[0])
                self.assertEqual({**entry, 'verify_blocks': verdict[1]}, stored)
                self.assertFalse(exp.replay(m.MIXED, *args)[0])
                # Without its one check, a verifier would accept it.
                self.assertTrue(exp.replay(m.MIXED, *args, skip=(stored['rejected_by'],))[0])
                checks.append(stored['rejected_by'])
        self.assertEqual(checks, ['sum', 'sum', 'filter', 'tag', 'public_key_length'])
        layers = [e['layer'] for e in doc['negative_vectors'] if e['rejected_by'] == 'sum']
        self.assertEqual(layers, [0, 4])   # one radix-32 and one radix-16 layer
        # The replay accepts what the verifier accepts.
        for row in [*self.rows, self.padding]:
            self.assertTrue(exp.replay(m.MIXED, row.key.pub, row.case.msg, row.sig,
                                       row.case.ctx)[0])

    def test_reject_swapped_certificates_counters_and_fors_records(self):
        r = self.rows[0]
        pk, msg, ctx, sig = r.key.pub, r.case.msg, r.case.ctx, r.sig
        at = fields()

        def span(first, last):
            return at[first][0], at[last][0] + at[last][1]

        def swap(s, a, b):
            (a0, a1), (b0, b1) = sorted([a, b])
            self.assertEqual(a1 - a0, b1 - b0)
            return s[:a0] + s[b0:b1] + s[a1:b0] + s[a0:a1] + s[b1:]

        cases = {}
        for a, b in [(0, 1), (1, 2), (0, 2), (3, 4)]:
            cases[f'certificates L{a}<->L{b}'] = swap(
                sig, span(f'L{a}.counter', f'L{a}.path'), span(f'L{b}.counter', f'L{b}.path'))
        for a, b in [(0, 1), (0, 3), (3, 4), (2, 3)]:
            cases[f'counters L{a}<->L{b}'] = swap(
                sig, span(f'L{a}.counter', f'L{a}.counter'), span(f'L{b}.counter', f'L{b}.counter'))
        for a, b in [(0, 1), (3, 8)]:
            cases[f'FORS records {a}<->{b}'] = swap(
                sig, span(f'FORS[{a}].secret', f'FORS[{a}].path'),
                span(f'FORS[{b}].secret', f'FORS[{b}].path'))
        for name, bad in cases.items():
            with self.subTest(change=name):
                self.assertNotEqual(bad, sig)
                self.assertEqual(len(bad), len(sig))
                self.assertFalse(m.verify(m.MIXED, pk, msg, bad, ctx)[0])

    def test_reject_second_valid_counter_kept_and_advanced(self):
        r = self.rows[0]
        pk, msg, ctx, sig = r.key.pub, r.case.msg, r.case.ctx, r.sig
        ok, trace = exp.replay(m.MIXED, pk, msg, sig, ctx)
        self.assertTrue(ok)
        meter = m._Meter(hashlib.sha256(pk[:16] + bytes(48)))
        for i, (layer, t) in enumerate(zip(m.MIXED.layers, trace['layers'])):
            at = t['counter_at']
            honest = int.from_bytes(sig[at:at+2], 'big')
            address = m._grind_address(i, t['tree'], t['leaf'])
            for c in range(honest + 1, 1 << 16):
                word = m._grind_digits(meter, layer, address, t['node'], c.to_bytes(2, 'big'))
                if sum(word) == layer.target:
                    break
            else:
                self.fail('no second valid counter')
            kept = sig[:at] + c.to_bytes(2, 'big') + sig[at+2:]
            advanced, short = kept, 0
            for j, (old, new) in enumerate(zip(t['word'], word)):
                if new > old:
                    value = m._advance(meter.tweak, m._address(i, t['tree'], 0, t['leaf'], j, 0)[:-4],
                                       t['values'][j], old, new)
                    loc = t['chains_at'] + 16 * j
                    advanced = advanced[:loc] + value + advanced[loc+16:]
                short += new < old
            with self.subTest(layer=i, honest=honest, second=c):
                # Equal sums: some chain would have to move backwards (a preimage).
                self.assertGreater(short, 0)
                self.assertFalse(m.verify(m.MIXED, pk, msg, kept, ctx)[0])
                self.assertFalse(m.verify(m.MIXED, pk, msg, advanced, ctx)[0])

    def test_reject_second_randomizer_passing_the_filter(self):
        r = self.rows[0]
        pk, msg, ctx, sig = r.key.pub, r.case.msg, r.case.ctx, r.sig
        payload = m._bound(pk, msg, ctx)
        meter = m._Meter(hashlib.sha256(pk[:16] + bytes(48)))
        start = int.from_bytes(sig[1:17], 'big')
        for i in range(1, 1 << 20):
            nonce = ((start + i) % 2**128).to_bytes(16, 'big')
            if m._gate(m.MIXED, m._digest(meter, pk, nonce, payload)):
                break
        else:
            self.fail('no second randomizer within 2**20')
        bad = sig[:1] + nonce + sig[17:]
        self.assertTrue(exp.replay(m.MIXED, pk, msg, bad, ctx, skip=('root',))[1]['gate'])
        self.assertFalse(m.verify(m.MIXED, pk, msg, bad, ctx)[0])

    def test_suites_share_nothing_under_one_seed(self):
        """One caller seed: the MIXED and DRAFT keys share no secret value, public seed
        or root, and no MIXED opening is a valid DRAFT opening (the review's part c)."""
        r = self.rows[0]
        seeds = r.case.seeds
        mixed_material, _ = m.derive_seeds(m.MIXED, seeds)
        draft = ref.Signer(seeds)   # the draft's key, from the read-only implementation

        def parts(b):
            return [b[i:i+16] for i in (0, 16, 32)]

        self.assertEqual(r.key.pub[:16], mixed_material[32:])
        self.assertFalse(set(parts(mixed_material)) & set(parts(seeds)))
        self.assertFalse(set(parts(r.key.pub)) & set(parts(draft.pub)))
        self.assertEqual(m.verify(m.DRAFT, r.key.pub, r.case.msg, r.sig, r.case.ctx), (False, 0))
        self.assertEqual(m.verify(m.DRAFT, draft.pub, r.case.msg, r.sig, r.case.ctx), (False, 0))
        ok, trace = exp.replay(m.MIXED, r.key.pub, r.case.msg, r.sig, r.case.ctx)
        self.assertTrue(ok)
        # Every opened chain value against all 16 positions of the DRAFT chain at
        # the same address (DRAFT digits are 0..15).
        compared = 0
        for i, t in enumerate(trace['layers']):
            for j, value in enumerate(t['values']):
                node = draft.tweak(ref.ADDRESS(i, t['tree'], 5, t['leaf'], j, 0), draft.secret)
                base = ref.ADDRESS(i, t['tree'], 0, t['leaf'], j, 0)[:-4]
                chain = [node]
                for step in range(15):
                    chain.append(draft.tweak(base + ref.STEPS[step], chain[-1]))
                self.assertNotIn(value, chain, f'layer {i} chain {j}')
                compared += 1
        self.assertEqual(compared, 3 * 26 + 2 * 32)
        # FORS records 0..4 lie inside the DRAFT key's ten height-13 trees.
        at = fields()
        marks, positions = m._route(m.MIXED, trace['digest'])
        tree, leaf = positions[0]

        def frame(h, pos):
            return ref.ADDRESS(0, tree, 3, leaf, h, pos)

        for k in range(5):
            pos = (k << 14) + marks[k]
            secret = r.sig[at[f'FORS[{k}].secret'][0]:][:16]
            path = r.sig[at[f'FORS[{k}].path'][0]:][:13 * 16]
            self.assertNotEqual(
                secret, draft.tweak(ref.ADDRESS(0, tree, 6, leaf, 0, pos), draft.secret))
            node, q = draft.tweak(frame(0, pos), secret), pos
            for h in range(1, 14):
                sibling = path[16 * (h-1):16 * h]
                node = draft.tweak(frame(h, q >> 1), sibling + node if q & 1 else node + sibling)
                q >>= 1
            group = pos >> 13
            row = [draft.tweak(frame(0, (group << 13) + x),
                               draft.tweak(ref.ADDRESS(0, tree, 6, leaf, 0, (group << 13) + x),
                                           draft.secret))
                   for x in range(1 << 13)]
            _, root = ref.climb(draft.tweak, frame, group << 13, row, None)
            with self.subTest(fors=k, draft_tree=group):
                self.assertNotEqual(node, root)


if __name__ == '__main__':
    unittest.main(verbosity=2)
