"""Small active-chain lookup fixture. A model of an additional rule, not a node."""
from dataclasses import replace
import pairs as p
from model import (CUTOFF, DEPTH_MARGIN, DEPTH, SLOTS, PROOF_TAG, PROOF_OUT,
                   ROOT_TAG, RECORD_TAG, opret)

def accepts(pair, slot, path, height, roots, records):
    # Called for a legacy-valid input with a matching output and actual witness
    # extracted at its *current* tx index. No declaration of being "ordinary"
    # bypasses this lookup. Pair fields other than the original UTXO come from tx.
    if pair.sig[-1:] != b'\x83' or pair.value != int.from_bytes(pair.output[:8],'little'):
        return False
    if pair.output[8:11] != b'\x22\x52\x20' or len(pair.output) != 43:
        return False
    leaf = pair.leaf()
    if (pair.point,leaf) in records and records[pair.point,leaf] <= CUTOFF-DEPTH_MARGIN:
        return True
    return (height in roots and height <= CUTOFF-DEPTH_MARGIN and 0 <= slot < SLOTS
            and len(path) == DEPTH and p.open_root(leaf,slot,path) == roots[height])

def check():
    a,b=p.make_pair(0),p.make_pair(1)
    levels=p.tree([a.leaf(),b.leaf()]); root=levels[-1][0]
    h=CUTOFF-DEPTH_MARGIN-2
    roots={h:root}; records={(a.point,a.leaf()):h}
    path=p.branch(levels,0)
    assert opret(PROOF_TAG+p.u32(h)+bytes([0])+b''.join(path)).size == PROOF_OUT.size
    assert accepts(a,0,path,h,roots,{}) and accepts(a,0,[],h,{},records)
    assert not accepts(a,0,[],h,{},{}), 'plain bypass'
    assert not accepts(a,1,path,h,roots,{}) and not accepts(b,0,path,h,roots,records)
    assert not accepts(replace(a, sig=a.sig[:-1]+b'\x01'),0,path,h,roots,records)
    # Even a valid new legacy signature paying a different PQ destination has no history.
    out=a.output[:8]+b.output[8:]
    msg=p.ref.digest([a.inp],[out],0,p.VERSION,p.LOCK)
    other=replace(a,output=out,sig=p.sign(a.i,msg,0x83))
    assert p.verify_sig(p.fixed(p.scalar(a.i)),msg,other.sig)
    assert not accepts(other,0,path,h,roots,records)
    del roots[h]; del records[a.point,a.leaf()]
    assert not accepts(a,0,path,h,roots,records), 'orphan is not active'
    roots[h+1]=p.tree([a.leaf(),b.leaf()])[-1][0]
    assert accepts(a,0,path,h+1,roots,records) and not accepts(a,0,path,h,roots,{})
    late=CUTOFF-DEPTH_MARGIN+1
    assert not accepts(a,0,path,late,{late:root},{(a.point,a.leaf()):late})


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    check()
    print('OK. Active records and roots, changed terms, missing history, rollback, repair and cutoff.')
