"""Render the default report from the same scenario objects as the TSVs."""
from dataclasses import replace
from fractions import Fraction
from model import (M, KINDS, OPS, CAP, BPD, Params, ceildiv, counts, depths, sigsize, sweep)
from phase import per_anchor, proof_path
from wire import INPUT, SIGSCRIPT, control, signed, stack, weight

NAMES = {'plain':'One per input (distinct keys)','plain-one-key':'One per input (eligible group reuses key)',
         'certificate':'Shared certificate','OP_CC':'OP_CC','OP_CIV':'OP_CIV',
         'conduition':'conduition: common public key','recovery':'gmaxwell: recovery key'}
SHORT = {'plain':'Independent','plain-one-key':'Repeated key','certificate':'Certificate',
         'OP_CC':'OP_CC','OP_CIV':'OP_CIV','conduition':'Common leaf','recovery':'Recovery'}
FULL = {'SL5777':'draft stateless','SL5131':'mixed stateless','SF0':'stateful, unused key',
        'SFk':'stateful, ten prior uses'}
def table(headers, body):
    line = lambda v: '| ' + ' | '.join(map(str,v)) + ' |'
    return '\n'.join([line(headers),line(['---']*len(headers)),*(line(r) for r in body)])
def i(n):
    return f'{n:,}'
def dec(n,d=2):
    return f'{float(n):,.{d}f}'


def report(p, rows, net, ph, rv):
    b=[]
    add=b.append
    R={(r['option'],r['signature'],r['m'],r['eligibility'],r['feerate_sat_vB']):r for r in rows}
    N={(r['option'],r['signature'],r['m'],r['cohort'],r['eligibility']):r for r in net}
    P={(r['method'],r['m'],r['cohort']):r for r in ph}
    def r(op,k,m,f='1',rate=10): return R[op,k,m,f,rate]
    def n(op,k,m,c,f='1'): return N[op,k,m,c,f]
    add("""# Spending a SHRINCS fallback after the ECC tripwire

CITED — `t3338.txt` post 1 proposes ECC and PQ leaf versions and a tripwire that can disable the ECC leaf. The calculations below assume that restriction and the particular sharing rule have taken effect; BIP 360 alone does not add SHRINCS or authorize signature sharing.

A holder with one coin cannot share its signature. A holder with several coins can avoid nearly all repeated signature payload **if their outputs were set up for the same authorization before the tripwire**. The certificate gives a smaller, different saving: each input still signs. A timestamp commitment addresses a different deadline; it does not make the eventual authorizations or historical proofs disappear.

**How to read the numbers.** CHECKED means a script was run; DERIVED means arithmetic on checked results; CITED identifies the supplied file and post or section; ESTIMATED identifies a choice the proposal does not specify. A table’s caption applies to every numeric cell, including its scenario labels. Conditional tables are CHECKED for the stated serialization, ESTIMATED as protocol or wallet outcomes. References below use paths relative to `inputs/`; the three BIPs are under `vnprc/sources/`, forum posts under `sources/forum/`. Monetary figures are satoshis. No plots or observations of address ownership are needed.

## Regression gates

CHECKED — `regress.py` copied the upstream archive under `out/`, ran its test suite, removed its numeric products, ran its analysis, and compared the regenerated files to the supplied copies. All 13 tests and all 8 numeric products passed. Matplotlib was absent on the recorded run; only the upstream plotting function was skipped. No fetch, Rust rebuild or new chain data was used.

CHECKED — independent wire-size checks against CITED `vnprc/docs/results.md`, “Network-wide sensitivity”; `t3446.txt` post 3; `t2749.txt` post 46; `t3338.txt` post 177:""")
    a=P['direct',1,'all']; cr=P['covenant_root',1,'all']
    tr=weight([stack(bytes(64))],2)
    pay=weight([signed(5777)],2)
    add(table(['Gate','Result','Comparison'],[
        ['All modeled legacy outputs, m=1',f"{dec(a['full_days'],6)} direct; {dec(cr['full_days'],6)} covenant full days",'149.3 / 101.0'],
        ['Depth-one PQ payment, one input, two P2MR outputs',f'{i(len(signed(5777)))} witness B; {i(pay)} WU; {ceildiv(pay,4)} vB',f'{pay/tr:.2f} × {tr} WU P2TR key path; {CAP//pay} payments/block'],
        ['Same shape, first stateful',f'{len(signed(548))} witness B; {i(weight([signed(548)],2))} WU',f'{CAP//weight([signed(548)],2):,} payments/block'],
        ['Marginal stateless input, mixed / draft', '5,385 / 6,031 WU = 1,346.25 / 1,507.75 marginal vB','1,347 / 1,508 sat if rounded separately at 1 sat/vB; ≈1,300–1,500']]))
    add("""DERIVED — the marginal figures exclude the output and transaction overhead; they need not equal the fee for a one-input sweep. Relative to post 177’s CITED approximate 75-sat ECC leaf, they are about 18–20×. A depth-one x-only Schnorr example with default hash type gives (164+135)/4=74.75 marginal vB; the post’s approximate comparator is not a sizing of the proposed P-521 or hybrid paths. This is a different denominator from the CHECKED two-output P2TR payment ratio. No fee-market prediction is involved.

## What a first or additional input transmits

CITED — BIP 141, “Transaction ID”, “Block size” and “Transaction size calculations”; BIP 341, “Script validation” and “Common signature message”; BIP 360, “Design”, “Script Validation” and “Transaction Size and Fees”. Write `F(x) = CompactSize(len(x)) || x`; a witness is its CompactSize item count followed by one F per item. There is no annex. The P2MR control is one version/parity byte plus a 32-byte sibling for every level; no internal key. The archived BIP 360 v0.13.0 (changelog and “Script Validation”) executes depth-zero scripts, unlike the benchmark’s earlier draft. Our ECC/PQ trees have at least two leaves regardless.

CHECKED — a stripped input is txid 32 + vout 4 + empty scriptSig length 1 + sequence 4 = **41 B / 164 WU**. A P2MR output is value 8 + length 1 + version/push/root (1+1+32) = **43 B / 172 WU**. Version and locktime are 4 B each; input/output counts each take 1 B in these sweeps. Marker/flag cost 2 WU once per transaction. Thus a sweep weighs **214 + 164m + Σwitness B** WU; the two-output regression has 137 stripped bytes, or 550 WU before the input witness. vB = ceil(WU/4) once per transaction. A witness byte is one WU, not one vB.

ESTIMATED wire convention, CHECKED against the benchmark — the signed PQ leaf is `PUSH48 <key> CHECKSIG` (50 B), in a new PQ-capable leaf version. With explicit one-byte ALL (CITED BIP 341’s non-default hash-type convention), witness = `[signature || ALL, script, control]`. At depth one and these signature lengths this is **1 + (3+S+1) + (1+50) + (1+33) = S+90**. With implicit ALL it is one byte smaller per actual signature (`hashflag=0`). Post 3 fixes the combined overhead, not the location of every byte of a future PQ encoding. The P2TR comparison instead uses the BIP 341 default 64-byte key-path signature (1+1+64). No tuning of weights, key sizes, or block capacity. The new leaves must support these stack items beyond today’s 520-byte limit; no hybrid, CPU repricing, or special PQ discount.

CITED — `sources/SHRINCS-head-b9464f9.md`, “Public key and signature sizes”, “Parameters”, `shrincs_sf_leaf_select`, `shrincs_sign` and `shrincs_verify`; `t2158.txt` post 1 (older construction) and `t3446.txt` post 3. The draft stateless signature is 5,777 B; `sources/our-proposal-README.md` §1 reports the separate 5,131 B mixed design. Stateful sizes use the current draft, not the earlier 324-byte headline. For an unbalanced tree of depth D and k previous signatures, leaf depth t=min(k+1,D) for 0≤k≤D. The last two leaves have the same depth. The exact byte count is **1+16+ceil(min(t,64)/8)+2+512+16t**. It starts at 548 B, rises by about 16 B per use (also index-width steps), and tops out at 4,619 B at D=255. A balanced tree has constant t for its usable leaves. Lost/uncertain state or exhaustion uses stateless signing; never reuse a one-time counter.

ESTIMATED wallet and tree layout — P2MR retains the disabled ECC leaf. A plain output has ordinary SHRINCS at depth one. A feature output is `(ordinary SHRINCS, (ECC, auxiliary subtree))`. Thus ordinary spends still have depth one and the auxiliary subtree starts at depth two. Unused slots in its fixed-height balanced tree are padded; an unpadded or frequency-weighted tree has leaf-specific depths. `layout=aux` puts the auxiliary subtree at depth one and ordinary signing at depth two; `layout=ecc` puts both at depth two. No tree is rewritten at the tripwire. Script/opcode bytes below are size placeholders, not deployable scripts.

**CHECKED witness and marginal input weight** under those ESTIMATED encodings. Each cell is **first witness B / follower witness B** (in parentheses: first / follower total input WU including the stripped input). The first two inputs of a five-input, fully eligible group are shown. The per-signer counter advances where a key must sign repeatedly. A singleton ordinarily uses the normal leaf; the recovery case actually exercises its recovery leaf.""")
    def witrow(op,kind):
        x=r(op,kind,5)
        h,t=x['first_witness_B'],x['next_witness_B']
        return f'{i(h)} / {i(t)} ({i(164+h)} / {i(164+t)})'
    add(table(['Path','Draft stateless','Mixed stateless','Stateful k=0','Stateful k=10'],
              [[NAMES[op],*(witrow(op,k) for k in KINDS)] for op in OPS]))
    add("""The rows have different authorization conditions:

- **One signature per input.** CHECKED — each witness is the signed leaf above. Every independent key starts at its specified k; if one key signs a group, its jth signature starts at k+j−1. ESTIMATED table settings: unbalanced D=255, k=0 and k=10 (first signature 548 and 709 B respectively). “Independent” and “Repeated key” give both counterfactuals.
- **Certificate.** CITED — `sources/our-proposal-README.md` §2 reports a common 704-byte top certificate and *net* savings of 693, 2,793 and 13,293 B at g=2,5,20. DERIVED — the residual overhead matches 3+4g bytes at all three points. ESTIMATED framing: allocate seven extra bytes to the first signature item and four to each later item; total is invariant to where that metadata sits as long as item prefixes stay the same width. Witnesses are signed(S+7) and signed(S−704+4); no group framing for g<2. The unseen format is not specified; header/reference widths are parameters. Signer fixes the group in advance, chooses randomizers, reserves key budget, releases signatures together; cap 20 here. It still verifies one signature per input. Without grouped-witness consensus the on-chain saving is zero. CITED — “Both together” gives a **658 B** top for mixed layers: applying the same framing is an ESTIMATED extrapolation, not a measured or security-validated combination. No such certificate is specified for stateful signatures; those cells explicitly price the ordinary same-key fallback.
- **OP_CC.** CITED — `t2177.txt` post 1: first input for an identical scriptPubKey signs ALL; later inputs reveal just the OP_CC leaf and its control. CHECKED — `[one-byte opcode, control(d)]` costs 1+(1+1)+F-length(control); at d=2, **69 B**. At d=1 it costs **37 B**, including the stack count omitted on both sides of the post’s difference. An ordinary distinct receiving address cannot borrow this signature. Posts 2, 7, 10 and 14 object that rewarding public address reuse harms other users’ privacy too.
- **Tadge’s OP_CIV.** CITED — `sources/OP_CIV-bitcoindev-2025-11-01.txt`, Dryja’s opening message, “Deterministic key wallets” and “Address re-use and replay attacks”. At address creation a wallet commits to selected already-known outpoints. A follower reveals a leaf for an outpoint actually present in this sweep. Its input position is supplied *at spend time*: here the oldest, normally signed ALL input is at position zero, encoded as an empty Script number with a one-byte witness length. ESTIMATED — the script pushes a 32-byte nonce, a 32-byte txid and a separate four-byte LE output number, then CIV and TRUE (VERIFY semantics). That is (1+32)+(1+32)+(1+4)+1+1 = **73 B**. No extra outpoint is added to the stripped input. With L candidates, d=2+ceil(log2 L); L=10 gives d=6. CHECKED — 1 count + 1 index field + (1+73) + (1+193) = **270 B**. If uint32 is a minimal Script number, small vout and/or a TRUE-returning opcode shorten this. Empty nonce is allowed but gives up hiding against guesses; deterministic secret nonces avoid separate entropy backup. Fresh addresses can qualify; pre-generated addresses, missing link metadata, or spent anchors may prevent it. Exact outpoints preclude signature-free cycles; the signed transaction binds all inputs and outputs.
- **conduition.** CITED — same mailing-list file, his Nov 1 reply and Nov 28 cost note. Commit each address to a deterministic neighborhood of **public keys**, e.g. the nearest 100 in the account. An eligible set has a **common intersection** and the owner can sign with that key. Reveal the very same public-key leaf on **every** covered input, with an ALL-covering signature only on the first. There is no prevout, nonce or required live UTXO set, and this is not Boris’s sliding-window variant. The proof paths can differ. ESTIMATED: explicit 48-byte SHRINCS key, L=100, d=9, implicit group reference. CHECKED — first uses signed(S,9); followers use `[50-byte key script, control]`: **1+51+(3+289)=344 B**. The November estimate of about (h+1)×32 B per follower is a rough path/reference count, not a framed P2MR witness. Common ownership becomes provable when spent, rather than publicly at receipt.
- **gmaxwell.** CITED — `t2158.txt` post 15 proposes distinct SHRINCS keys sharing a single recovery key and a consensus rule for **one recovery signature for one sweep**. It does not define a witness, leaf or index. ESTIMATED — one dedicated auxiliary leaf with the full recovery key on every covered input; first uses signed(S,2), followers reveal `[50-byte recovery-key script, control(2)]`, i.e. **1+51+66=118 B**. The consensus rule must authorize each input under the same recovery key and bind the whole sweep; a mere empty CHECKSIG witness does not work. Sharing a seed is insufficient. Linking outputs in the rare recovery event costs privacy; data and authority for every covered coin must survive restoration. Stateful recovery rows are conditional on an intact, independently state-managed recovery signer. A strictly never-used recovery key has k=0; a seed-only restore normally needs the stateless row. Ordinary unshared inputs must still have a valid unilateral path.

**CHECKED sensitivity to unspecified bytes** (draft stateless, fully matching five-input wallet); all alternate encodings are ESTIMATED, not recommendations. This exposes ranges rather than treating the post drafts as wire standards.""")
    variants=[('OP_CC','Shallow OP_CC; deeper signer',replace(p,layout='aux')),
              ('OP_CIV','One candidate; shallow aux; empty nonce; minimal vout; true-returning',replace(p,layout='aux',civ_leaves=1,nonce=0,vout_mode='minimal',civ_true=0)),
              ('OP_CIV','Ten candidates; 16-byte nonce; minimal vout',replace(p,nonce=16,vout_mode='minimal')),
              ('OP_CIV','256 candidates, full nonce',replace(p,civ_leaves=256)),
              ('conduition','One candidate, shallow key subtree',replace(p,layout='aux',key_leaves=1)),
              ('conduition','256 candidates, implicit selector',replace(p,key_leaves=256)),
              ('recovery','Shallow full-key leaf',replace(p,layout='aux')),
              ('recovery','32-byte key ID; first also supplies the public key',replace(p,recovery_form='hash')),
              ('recovery','Full key and optional one-byte follower selector',replace(p,ref_bytes=1))]
    sens=[]
    for op,note,par in variants:
        x=sweep(op,'SL5777',5,Fraction(1),par)
        sens.append([SHORT[op],note,x['first_witness_B'],x['next_witness_B'],i(x['weight_WU'])])
    add(table(['Option','Alternative assumption','First B','Follower B','Sweep WU'],sens))
    add("""DERIVED — every additional control sibling costs 32 B, plus a two-byte CompactSize step when depth crosses from seven to eight. The BIP limit is 128 levels. Padded candidate trees give a conservative path for their L; adjust L and layout or substitute actual depth. The helper `civ_witness(p, depth, input_position)` prices other input orders. A CIV target position j≠0 adds len(minimal positive ScriptNum(j)) bytes while the witness length prefix still fits in one byte. Further selector fields for common/recovery keys add a CompactSize length plus the selector on each referencing input; zero means the modeled rule locates it implicitly. There is no protocol-specified upper fee or one mandatory nonce, recovery encoding, or tree height.""")
    add("""## Holder costs and the boundary of the certificate result

ESTIMATED applicability — the owner makes **one sweep into one P2MR output**, no change. At target fraction f, at most g=floor(fm) coins form one compatible set, including its signer; the other m−g each sign independently. There are max(g−1,0) signature-free followers only for an actual one-signature rule. Several disjoint sets would each need a signer. f describes this wallet, not a measured population share. For plain-one-key, certificate and OP_CC the g keys coincide; a same-key counterfactual advances the stateful counter within that group. All other ordinary primary keys and the outside singletons are distinct and start at the stated k. Recovery uses a real recovery leaf even for one eligible coin; at g=0 only ordinary signing is available. If a unilateral key is also unavailable, a fee estimate cannot make its coin spendable.

**CHECKED applicability counts** under these ESTIMATED fractions. The group column includes the signer if present; a group of one gives no sharing. Certificate followers still sign. A certificate on a stateful group has zero beneficiaries.""")
    add(table(['m','Target share','Compatible coins / m','Potential followers / m','Required signatures: one-sig rule / certificate'],
              [[m,str(f),f'{(g:=int(f*m))}/{m}',f'{max(0,g-1)}/{m}',f'{m-max(0,g-1)} / {m}']
               for f in (Fraction(1),Fraction(1,2)) for m in M]))
    add(table(['Wallet feature','Condition for those g coins','Example that drives f to zero'],
              [['One per input','No common condition; each coin needs its own spend authority.','Key unavailable: cannot spend at all.'],
               ['Certificate','Same stateless key, same selected top certificate and grouped witness.','Fresh uncorrelated keys or no grouped witness rule.'],
               ['OP_CC','Exactly equal scriptPubKeys including the committed tree; first matching input signs ALL.','New unrelated address per receipt, even if one wallet owns them all.'],
               ['OP_CIV','Each follower has a path to a co-spent committed outpoint, here the same oldest signer.','Pre-generated address pool before any of those outpoints existed.'],
               ['Common leaf','The committed public-key sets intersect, and this wallet can sign with that key.','Separate accounts or neighborhoods with no common key.'],
               ['Recovery','Distinct ordinary keys explicitly give the same recovery key authority.','Separate recovery domains or no recoverable authorizing key.']]))
    cert=r('certificate','SL5777',20)
    sb=cert['net_sig_saved_B']; nbytes=cert['baseline_sig_B']
    add(f"""**Where “~12%” sits.** CITED — `t3338.txt` post 177 points to `sources/our-proposal-README.md` §2. DERIVED from the checked sweep: 19 × 704 = {i(cert['gross_sig_saved_B'])} duplicate payload bytes (704/5,777 = 12.19% of each further signature before framing); subtract {cert['group_framing_B']} framing bytes = **{i(sb)} B**. Relative to 20 × 5,777 = {i(nbytes)} signature bytes, this is **{dec(cert['net_sig_pct'])}% net** ({dec(cert['gross_sig_pct'])}% gross). Relative to {i(cert['baseline_WU'])} WU it is **{dec(cert['saved_tx_pct'])}% of this transaction**. It is neither a single-owner entitlement nor an upper bound on skipping whole signatures. At five inputs the certificate saves {dec(r('certificate','SL5777',5)['net_sig_pct'])}% net of signature bytes; at one it saves zero. With twenty fully compatible inputs a one-signature rule removes **95% of fixed-length signature payload**; outpoints, scripts, Merkle paths, and the destination remain.

**Reading the holder tables.** CHECKED serialized WU, BIP-rounded vB, fees in satoshis, and savings under the ESTIMATED wallet assumptions. “Tx %” = (one-per-input WU − modeled WU) / one-per-input WU. “ΔWU/sig %” uses that *same net wire saving*, including replacement proofs, divided by ordinary signature bytes (one witness B = one WU). “Sig %” isolates the signature format itself: (ordinary signature payload − transmitted signature payload − new group framing) / ordinary signature payload, with no key, proof or sighash bytes in the denominator. The TSV also gives gross signature savings, signing count, framing and the exact baseline. For stateful repeated keys the comparator is the same sequence of counters, not m copies of a first signature. Rates are fixed scenarios, not estimates of future fees. A negative saving means an extra leaf proof costs more than the byte reduction.""")
    for f,title in [('1','All inputs eligible'),('1/2','Half targeted, rounded down')]:
        add('### '+title)
        for k in KINDS:
            add('**CHECKED under the stated assumptions — '+FULL[k]+' ('+k+').**')
            hrows=[]
            for op in OPS:
                if op=='plain-one-key' and k.startswith('SL'):
                    continue
                for m in M:
                    x=r(op,k,m,f)
                    nm=SHORT[op]
                    if op=='certificate' and k.startswith('SF'): nm+=' (N/A; fallback)'
                    if op=='certificate' and k=='SL5131': nm+=' (extrapolated)'
                    hrows.append([nm,m,i(x['weight_WU']),i(x['vbytes']),
                                  *(i(x['vbytes']*rate) for rate in (1,10,50,100)),
                                  dec(x['saved_tx_pct']),dec(x['wire_saving_over_sig_pct']),dec(x['net_sig_pct'])])
            add(table(['Path','Inputs','WU','vB','1 sat/vB','10 sat/vB','50 sat/vB','100 sat/vB','Tx %','ΔWU/sig %','Sig %'],hrows))
    add("""## How long for the network to spend those outputs?

ESTIMATED premise — every modeled snapshot coin has first reached a P2MR output with a functioning SHRINCS fallback and, where applicable, the precommitted sharing paths. We retain original types **only** to select cohorts and partition holders. Every coin is moved exactly once into its owner’s one new output. This counts independent holder sweeps; there is no cross-wallet batching, and no later re-spending of a sweep output. It is not vnprc’s collaborative legacy-input migration, nor a prediction of who moves. Capacity is weight alone: no other bottleneck, block packing loss, block header, coinbase, fee bidding, orphan, or downtime allowance. Fractional full-block equivalents use unrounded WU, not sums of billed vB or a floor-payments-per-block calculation.

CITED — `vnprc/docs/assumptions.md` §§3–5 and `t3489.txt` post 1: 4,000,000 WU per block, 400,000 WU standard transaction ceiling (all modeled sweeps fit by weight), 144 blocks/day, original snapshot at block 978,959. Nonstandard, unknown-witness and anchor outputs excluded. “Visible” = P2PK + P2TR + bare multisig; address reuse can expose others. “All” includes lost, uneconomic and inactive coins. Coin counts do not identify owners. Within each source type independently, divide by m, make full m-input sweeps plus **one actual-size remainder** if needed, then sum across types. Full days = total WU / 576,000,000; at quarter capacity elapsed days = 4 × full days.

**CHECKED cohort sizes and participants** from the raw snapshot; participants are modeled, not counted wallets.""")
    add(table(['Cohort','UTXOs','Participants m=1','m=5','m=20'],
              [[c,i(n('plain','SL5777',1,c)['utxos']),*(i(n('plain','SL5777',m,c)['participants']) for m in M)]
               for c in COHORT_NAMES]))
    for m in M:
        add(f'**CHECKED days, m={m}, all eligible** (ESTIMATED ownership and adoption). Each cell is **full capacity / 25% capacity**. Both eligibility levels are in `network.tsv`.')
        nr=[]
        for op in OPS:
            for k in KINDS:
                if op=='plain-one-key' and k.startswith('SL'): continue
                cells=[]
                for c in COHORT_NAMES:
                    x=n(op,k,m,c)
                    cells.append(dec(x['full_days'])+' / '+dec(x['days_at_25pct']))
                tag=' (N/A; fallback)' if op=='certificate' and k.startswith('SF') else ''
                nr.append([SHORT[op]+tag,k,*cells])
        add(table(['Authorization','Signature','All: full / quarter days','Visible: full / quarter days'],nr))
    add("""## The deadline if commitments can precede spending

The network tables above start **after** the tripwire. Vnprc instead counts what has to confirm **before** a deadline while old keys still work: the direct collaborative batch spends every legacy input into one destination per participant; a covenant batch spends the same inputs into one shared root and postpones a fanout. Commit–reveal can defer the inputs themselves. Do not add the two phases as if all three mechanisms execute in sequence; for example PQOP can recover an original legacy UTXO directly. Nor does publishing a hash establish control in a design that never committed an authorization.

CITED — `t2419.txt` post 1 allows a multi-year window, an opening to PQ public key/signature material, and potentially redundant commitments; post 2 asks how to prove age. `t2467.txt` post 1 instead proposes an unrelated QR-funded OP_RETURN assertion, a HASH160 lookup prefix plus SIGHASH_ALL digest, an earliest-valid rule, a suggested 100-block wait and about a month’s expiry. It is voluntary if there is no anchor, **not an indefinite right to reveal after a global deadline**. `t3306.txt` post 1 §§2–6 uses a salted, historically **signed** per-outpoint delegation, suggests an OpenTimestamps-like aggregate, permits an illustrative 180-day campaign, requires a confirmed anchor on the recognized chain by the cutoff and allows indefinite recovery. Its current legacy authorization, historical evidence and current PQ authorization are distinct. Post 3 reiterates outpoint binding. One proof for a wallet must never accidentally authorize an unregistered coin.

ESTIMATED common accounting experiment — one opaque 32-byte root per active aggregator per occupied block, one aggregator, 180 × 144 block slots, balanced load. For C submitted leaves, R=min(C, A × blocks) anchors, h=ceil(log2 ceil(C/R)) for a padded outer path. Normally C=P (participants): each wallet commits its complete migration or a local Merkle root. For PQOP that local root must bind **one signed record per outpoint**; alternatively submit U individual leaves. For Rubin, allow q×P independent alternatives, q=1 here. A local subroot or aggregation is a modeled extension where the thread did not specify it. Opaque aggregate inclusion alone cannot enforce jsalser’s searchable earliest-claim rule; data availability, an index or other consensus mechanism would be needed. The literal individually searchable anchors are costed separately.

CHECKED pricing: just the 32 root bytes are 128 WU; a marginal tagged-by-opcode-only OP_RETURN output is 8+1+(1+1+32)=43 stripped B or 172 WU. No app tag or input fee overhead is included in that piggyback column. A separate funded transaction with one modeled draft SHRINCS input and one P2MR change output costs 6,417 WU with that OP_RETURN. The literal assertion example assumes eight packed hex digits of HASH160 in addition to its 32-byte digest (parameter `prefix_hex`); it is a 47 B output. For per-input SIGHASH_ALL semantics one digest per signature may be needed: the TSV prices both a wallet/transaction hash and one digest per outpoint. The alternative QR funding input is unrelated to the protected coin. Neither collaborator batching of legacy spends nor piggybacked roots guarantee free funding.

**CHECKED emergency-window block use**; main columns are equivalent full days, using vnprc’s re-run representative shape for direct and covenant. For the other columns entries are **marginal OP_RETURN / separate funded transaction**. Multiply by four for days at 25% capacity; `phase1.tsv` also gives WU, number of records, raw payload, funded totals and share of the window. These are three different carrier budgets, not three costs to sum.""")
    pr=[]
    for c in COHORT_NAMES:
        for m in M:
            def two(key):
                x=P[key,m,c]
                return dec(x['full_days'],5)+' / '+dec(x['funded_full_days'],5)
            pr.append([c,m,dec(P['direct',m,c]['full_days']),dec(P['covenant_root',m,c]['full_days']),
                       two('aggregate-wallet'),two('per-wallet'),two('per-wallet-jsalser')])
    add(table(['Cohort','m','Direct days','Covenant days','Aggregated','Unaggregated 32 B/wallet','Literal wallet assertion'],pr))
    def agg_line(label,roots,marginal,funded,claims):
        return [label,i(roots),i(32*roots),i(marginal),dec(marginal/CAP/BPD,6),dec(funded/CAP/BPD,6),
                (ceildiv(claims,roots)-1).bit_length()]
    people=P['direct',5,'all']['participants']; u=P['direct',5,'all']['utxos']
    _,mw,fw=per_anchor(32,p)
    ar=[]
    for label,ag,claims,days in [('Wallet roots',1,people,180),('Wallet roots',10,people,180),
                                 ('Per-outpoint PQOP leaves',1,u,180),('Wallet roots, rolling month',1,people,30)]:
        cnt=min(claims,ag*days*BPD)
        ar.append(agg_line(f'{label}; A={ag}, days={days}',cnt,cnt*mw,cnt*fw,claims))
    add('**CHECKED aggregator sensitivity, all-set m=5**; ESTIMATED even arrivals, candidate windows. Equivalent days measure space, not how quickly users obtain an anchor in a fixed-length campaign.')
    add(table(['Schedule','On-chain roots','Root payload B','Marginal WU','Marginal days','Funded days','Outer height'],ar))
    a=P['aggregate-wallet',5,'all']
    add(f"""DERIVED — the reference schedule has {i(a['onchain_records'])} roots. Counting *only* their payload would give {i(a['raw_payload_WU'])} WU = {dec(a['raw_payload_WU']/CAP/BPD,6)} days, versus {dec(a['full_days'],6)} including the outputs. Ten active aggregators per block multiply the on-chain cost by ten while shortening each proof. With no aggregation, putting one 32-byte record per **outpoint** on chain costs {dec(P['per-outpoint-PQOP',5,'all']['full_days'])} full days marginal ({dec(P['per-outpoint-PQOP',5,'all']['funded_full_days'])} funded); one per participant scales with P instead. For jsalser, an example 100-block maturity in a 30-day rolling life leaves roughly {30*BPD-100:,} blocks from maturity to expiry; commitments meant to be mature *at* a deadline must be placed early. A single 180-day registration campaign does not override that expiry.

### What the later reveal adds

**ESTIMATED per input**, not consensus sizes. The following separations matter: (a) the authorization already present in the ordinary transaction of that design, (b) extra delegation/opening material, and (c) proof of historical inclusion. `reveals.tsv` gives all components, for both cohorts, all holder sizes, individual/aggregated records, and alternative signatures. “Extra” below is B in one hypothetical length-prefixed witness extension; if nonempty add CompactSize(payload) bytes once, no stack-count-width change. A legacy input would need an agreed proof carrier (and possibly a 2-WU transaction marker/flag if it becomes SegWit); legacy scriptSig bytes are not automatically discounted. Payload lengths are not vbytes.

- **Age, with a recognized-chain root index.** ESTIMATED packed format: three u32s (height, tx index, output number) = 12 B, plus a binary outer path of 32h sibling bytes and ceil(h/8) direction bytes. For an individual PQOP record folded into its wallet root, add the same formula at w=ceil(log2 m); on a flat per-outpoint tree w=0 but h is larger. The ordered-path/locator encoding is ours; CITED `t3306.txt` post 1 §§3–4 specifies aggregate inclusion before the cutoff, not a proof format. A direct indexed assertion can have no explicit age bytes if validators already find its earliest anchor by digest, as in `t2467.txt` post 1. An opaque root alone does not supply a path.
- **Age, without a separate root index.** ESTIMATED example: add the stripped anchoring transaction (137 B with a root output and change) to recompute its txid, plus a txid-to-block Merkle branch (11 siblings × 32 B, illustrative 2,048-leaf block; directions from the locator’s transaction index). The node already knows the header and verifies active-chain membership/height. An optional 80-byte header does not by itself prove best-chain ancestry. Actual anchors, tree shape, OTS operation records, header availability and pruning can change this cost. Block lookup from full history is another data/CPU trade. There is **no finite protocol-specified upper proof size** here.
- **Rubin.** CITED `t2419.txt` posts 1–2. The revealed PQ key and signature plus the transaction open the commitment in the minimal reading. If they already authorize the spending transaction, do not count them twice. ESTIMATED SHRINCS authorization payload is 48+S+1 B, before script/witness wrapping; an additional detached opening/delegation has an unspecified size D (default zero), not a mandated legacy signature. One uncompressed textbook Lamport-256 illustration uses 2×256×32 public-key bytes and 256×32 signature bytes; the post offers Lamport only as an example. Both openings still need age evidence. Redundant commitments need not all be opened. Neither an unsigned registration nor a timestamp alone establishes historical control; the authorization and binding rule remain design work.
- **jsalser.** CITED `t2467.txt` post 1: expose the migration preimage, old ECDSA pubkey and signature; lock the destination/fee with ALL. ESTIMATED representative P2PKH uses a 33-byte compressed pubkey + 72-byte signature including its flag (CITED `vnprc/docs/assumptions.md` §5). The revealed transaction itself supplies the preimage and ordinary unlocking script. Additional detached delegation: zero on this reading. A node that already indexes the direct assertion can check maturity/expiry with zero additional input payload; the aggregate adaptation instead needs the opening path. A QR **destination** does not require a fresh PQ spending signature in this legacy move. This does not rescue an exposed key already compromised before anchoring.
- **PQOP.** CITED `t3306.txt` post 1 §§2, 5, 6, 8: the old key historically signs an outpoint, original conditions and amount, PQ policy, domain/chain and salt; the signed record is committed. Recovery needs legacy authorization *now*, the historical signature and a current PQ authorization binding this spend. ESTIMATED P2PKH example above the ordinary **legacy** transaction: historic signature 72 B, salt 32 B (source’s 256 bits), current recovery policy = one 48-byte SHRINCS key, fresh signature S+1 B. Recover version, genesis, outpoint, prior script/value and legacy pubkey from context; reuse the historical policy as the current key, not two copies. A literal explicit-record variant adds version 1 + genesis 32 + outpoint 36 + length-prefixed 25-byte P2PKH script 26 + amount 8 + legacy pubkey 33 = 136 B. Fixed-width/context parsers are illustrative, not a PQOP wire standard. The existing current P2PKH authorization is additional to the historical signature; if comparing with an **already doubly authorized** transaction, only historical record, salt, age and framing are extra. Original scripts, thresholds or other policies can be larger. The legacy signature, key and original-script lengths are parameters (CITED vnprc §5 observes 70–72 B signatures; ESTIMATED changing 72 to 70 subtracts two bytes from the historical opening). Per-outpoint history must hold even if a wallet subroot is used. Optional PQ-secure zero knowledge has no specified proof size: the TSV leaves it unpriced by default. With `zk_bytes=Z`, an example replacing historical and age evidence costs F(12+48+S+1+Z) extra above the current legacy spend, conditional on the proof verifying the same predicates and binding authenticated public inputs. The threads do not establish such a verifier.""")
    add('**ESTIMATED reveal budgets, CHECKED arithmetic** — full five-input wallet, all-set, draft stateless when relevant. The indexed and transaction-proof columns use the common aggregator schedule. These are *extra bytes above the specified ordinary spend*; the ordinary key/signature payload is shown separately and excludes script wrapping.')
    def rr(name,mode,kind,layout='wallet-root'):
        return next(x for x in rv if x['cohort']=='all' and x['m']==5 and x['claim_layout']==layout and x['design']==name and x['proof_mode']==mode and x['signature']==kind)
    rt=[]
    for name,kind in [('Rubin-SHRINCS','SL5777'),('Rubin-Lamport','Lamport256'),('jsalser','legacy'),
                      ('PQOP','SL5777'),('PQOP-explicit','SL5777'),('PQOP','SF0')]:
        x=rr(name,'aggregate-indexed',kind); y=rr(name,'aggregate-txproof',kind)
        rt.append([name+' '+kind,i(x['base_key_plus_sig_B']),i(x['extra_payload_B']-x['transparent_age_B']),
                   i(x['transparent_age_B'])+' / '+i(y['transparent_age_B']),
                   i(x['extra_witness_B_per_input'])+' / '+i(y['extra_witness_B_per_input']),
                   i(rr(name,'direct-indexed',kind)['extra_witness_B_per_input'])])
    add(table(['Design / signature','Ordinary auth B','Extra before age/framing B','Age B indexed / tx proof',
               'Extra B/input indexed / tx proof','Direct index extra B/input'],rt))
    core=rr('PQOP','aggregate-indexed','SL5777')
    core_tx=rr('PQOP','aggregate-txproof','SL5777')
    add(f"DERIVED — on an **already authorized** PQOP recovery transaction, the historical delegation alone contributes {core['historical_signature_and_salt_B']} unframed bytes (historic signature and salt). Delegation **plus age**, sent as its own framed witness item, adds **{i(core['delegation_and_age_only_framed_B'])} / {i(core_tx['delegation_and_age_only_framed_B'])} B/input** with the root index / tx proof. This isolates the two costs even when a different baseline already pays the current PQ and legacy signatures. Neither signature by itself dates the delegation.")
    price=rr('Rubin-SHRINCS','aggregate-indexed','SL5777')
    flat=rr('PQOP','aggregate-indexed','SL5777','flat-outpoint')
    add(f"""DERIVED — with m=5 the wallet root path in this cohort is {price['aggregator_depth']} levels; an individual historical record adds {rr('PQOP','aggregate-indexed','SL5777')['wallet_depth']} wallet levels. A flat PQOP aggregate instead has {flat['aggregator_depth']} outer levels, no inner path, and {i(flat['extra_witness_B_per_input'])} extra B/input in the indexed example. If one *wallet-wide* proof can be referenced once per transaction, the {price['extra_witness_B_per_input']}-byte indexed packet amortizes to {dec(price['extra_witness_B_per_input']/5,1)} B/input before any reference bytes. Otherwise repeat the packet. Never divide the per-outpoint historical authorization by m. An index, aggregators, retained openings, timely publication/reorg margin and a future enforcing rule are substantive assumptions. These space estimates say nothing about theft resistance of an unspecified commitment scheme.

## Reproduction and scope

`model.py` exposes the parameter choices; `parameters.json` records this run. `results.tsv` includes both eligibility levels and all feerates; `network.tsv` sums unrounded WU. `phase1.tsv` separates raw payload, marginal outputs and fully funded anchors; `reveals.tsv` separates current authorization, opening and age. See `RUNS.md` for commands and `verify.py` for the independent byte comparisons. This is size accounting for proposed rules, not signing software, a consensus implementation, a fee forecast, or evidence that a particular holder is economically able to move.""")
    return '\n\n'.join(b)+'\n'


COHORT_NAMES = ('all','visible')
