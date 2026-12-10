"""Conditional phase-one anchor ledgers and itemized size budgets for later openings."""
import csv
from model import (M, KINDS, VN, CAP, BPD, COHORTS, bnum, ceildiv, compact, counts,
                   field, groups, height, push, sigsize, signed, weight)


def return_size(n):
    return 8 + len(field(b'\x6a'+push(bytes(n))))


def per_anchor(n, p):
    # A funded QR anchor has one PQ input, an OP_RETURN and P2MR change.
    carrier = return_size(n)
    funded = weight([signed(5777,hashflag=p.hashflag)],2) + 4*(carrier-43)
    return n*4, carrier*4, funded


def proof_path(d):
    return 32*d + ceildiv(d,8)


def add_reveals(rv, p, cohort, m, people, a, mode, flat_claims=False):
    # d = worst occupied slot depth for a balanced, padded tree under even allocation.
    # Wallet-wide assertions have no inner path. UTXO-specific PQOP retains one.
    for design in ('Rubin-SHRINCS','Rubin-Lamport','jsalser','PQOP','PQOP-explicit','PQOP-ZK'):
        pqop = design.startswith('PQOP')
        kop = design.startswith('Rubin')
        # A literal jsalser anchor is individually visible and searchable; this is distinct
        # from an optional aggregate-root adaptation.
        for anchor in ('aggregate-indexed','aggregate-txproof','direct-indexed'):
            inner = height(m) if pqop and not flat_claims else 0
            outer = (a if not kop else height(ceildiv(people*p.redundancy,
                     min(people*p.redundancy,p.days*BPD*p.aggregators)))) if anchor.startswith('aggregate') else 0
            # A direct indexed PQOP wallet root still needs its UTXO's internal sibling path.
            loc = 0 if (anchor=='direct-indexed' and design=='jsalser') else p.locator_bytes
            age = loc + proof_path(outer) + proof_path(inner)
            chain_extra = 0
            if anchor=='aggregate-txproof':
                # tx_index is already carried by the locator, so no extra direction vector here.
                chain_extra = p.anchor_base_bytes + 32*p.block_tx_depth + p.header_bytes
            age += chain_extra
            for kind in (KINDS if design not in ('Rubin-Lamport','jsalser') else
                         (('Lamport256',) if design=='Rubin-Lamport' else ('legacy',))):
                s = sigsize(kind,p) if kind in KINDS else 0
                historic = policy = current_pq_sig = archive = optional = 0
                baseline_auth = ''
                if design == 'jsalser':
                    baseline_auth = 'legacy tx incl pubkey+signature; QR destination'
                elif kop:
                    baseline_auth = 'PQ opening (key and current signature already in ordinary spend)'
                    optional = p.detached_bytes
                else:
                    baseline_auth = 'current legacy authorization retained; add historical and PQ evidence'
                    historic = p.legacy_sig + 32        # historical ECDSA signature + PQOP salt
                    policy, current_pq_sig = 48, s+p.hashflag
                    if design=='PQOP-explicit':
                        # version, genesis, outpoint, ser_script(25-byte example), amount, legacy pk.
                        archive = 1 + 32 + 36 + len(compact(p.original_script)) + p.original_script + 8 + p.legacy_key
                extra = age + historic + policy + current_pq_sig + archive + optional
                if kind == 'Lamport256':
                    existing = 2*256*32 + 256*32
                elif kop:
                    existing = s+p.hashflag+48
                else:
                    existing = p.legacy_sig+p.legacy_key           # representative P2PKH sig(incl flag), compressed key
                if design == 'PQOP-ZK':
                    # Hypothetical single proof replaces private history AND age witness.
                    # Public recovery key + current PQ sig still transmitted in this variant.
                    historic, archive, age = 0, 0, 0
                    optional = p.zk_bytes
                    extra = p.locator_bytes + policy + current_pq_sig + optional if optional else None
                history_payload = None if design=='PQOP-ZK' else (age + historic + archive + (optional if kop else 0))
                history_only = (history_payload + len(compact(history_payload)) if history_payload else history_payload)
                framed = len(compact(extra))+extra if extra else extra
                # Wallet-wide openings can be encoded once only if a shared record rule exists.
                # Simple conservative accounting otherwise repeats the entire packet per input.
                if framed is None:
                    avg = ''
                elif pqop:
                    avg = ''                    # cannot divide per-UTXO delegation by m
                else:
                    avg = bnum(framed/m,3)
                rv.append(dict(cohort=cohort,m=m,claim_layout=mode,design=design,signature=kind,
                               proof_mode=anchor,base_authorization=baseline_auth,
                               base_key_plus_sig_B=existing,aggregator_depth=outer,wallet_depth=inner,
                               locator_B=loc,txproof_extra_B=chain_extra if design!='PQOP-ZK' else '',
                               transparent_age_B=age if design!='PQOP-ZK' else '',
                               historical_signature_and_salt_B=historic,pq_policy_B=policy,
                               added_current_pq_sig_B=current_pq_sig,redundant_context_B=archive,
                               detached_or_zk_B=optional if design!='PQOP-ZK' or optional else '',
                               delegation_and_age_only_framed_B=history_only if history_only is not None else '',
                               extra_payload_B=extra if extra is not None else '',
                               extra_witness_B_per_input=framed if framed is not None else '',
                               shared_wallet_extra_B_per_input=avg))


def phases(p):
    with (VN/'data/processed/network_sensitivity.csv').open() as f:
        upstream = {(r['cohort'],int(r['utxos_per_participant'])):r for r in csv.DictReader(f)
                    if r['scenario']=='representative'}
    ph, rv = [], []
    c=counts()
    for cohort, types in COHORTS.items():
        for m in M:
            h = groups(c,types,m)
            people, u = sum(h.values()), sum(i*n for i,n in h.items())
            source=upstream[('script-visible' if cohort=='visible' else 'all',m)]
            def row(name, leaves, roots, payload, marginal, funded, d='', w=''):
                ph.append(dict(cohort=cohort,m=m,participants=people,utxos=u,method=name,
                          commitments=leaves,onchain_records=roots,root_payload_B=payload,
                          max_outer_depth=d,max_wallet_depth=w,raw_payload_WU=4*payload,
                          weight_WU=marginal,funded_anchor_WU=funded,
                          full_days=bnum(marginal/(BPD*CAP),9),
                          days_at_25pct=bnum(4*marginal/(BPD*CAP),9),
                          funded_full_days=bnum(funded/(BPD*CAP),9),
                          window_weight_pct=bnum(100*marginal/(BPD*CAP*p.days),9),
                          funding_window_pct=bnum(100*funded/(BPD*CAP*p.days),9),
                          maturity_blocks=(p.delay if 'jsalser' in name else ''),
                          expiry_blocks=(p.expiry_days*BPD if 'jsalser' in name else ''),
                          usable_after_maturity_blocks=(max(0,p.expiry_days*BPD-p.delay) if 'jsalser' in name else '')))
            for name in ('direct','covenant_root'):
                upw=int(source[name+'_weight'])
                row(name,'','',0,upw,upw)
            wc=p.days*BPD*p.aggregators
            # Each wallet can submit one (possibly compound) commitment. PQOP's
            # historical signature is per outpoint even when wrapped in a wallet root.
            for name,claims,inner in [('aggregate-wallet',people,0),
                                       ('aggregate-wallet-PQOP',people,height(m)),
                                       ('aggregate-flat-PQOP',u,0),
                                       ('aggregate-Rubin-redundant',people*p.redundancy,0)]:
                roots=min(claims,wc)
                _,mw,fw = per_anchor(32,p)
                row(name,claims,roots,32*roots,roots*mw,roots*fw,height(ceildiv(claims,roots)),inner)
            for name, units,n in [('per-wallet',people,32),
                                  ('per-outpoint-PQOP',u,32),
                                  ('per-wallet-jsalser',people,32+ceildiv(p.prefix_hex,2)),
                                  ('per-sighash-jsalser',u,32+ceildiv(p.prefix_hex,2))]:
                _,mw,fw=per_anchor(n,p)
                row(name,units,units,n*units,units*mw,units*fw,0,height(m) if name=='per-wallet' else 0)
            add_reveals(rv,p,cohort,m,people,height(ceildiv(people,min(people,wc))),'wallet-root')
            # Flat per-UTXO timestamping: useful sensitivity for PQOP only.
            tmp=[]
            add_reveals(tmp,p,cohort,m,people,height(ceildiv(u,min(u,wc))),'flat-outpoint',True)
            rv.extend(r for r in tmp if r['design'].startswith('PQOP'))
    return ph,rv
