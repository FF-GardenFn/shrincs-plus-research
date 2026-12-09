"""Lossless witness examples, using the draft's own functions on public test inputs.

Requires Python 3.11+ for the draft's int.to_bytes defaults. No test keys are saved.
This is a wire round trip, not a security test or a proposed transaction parser.
"""
from dataclasses import dataclass
import hashlib
import re
from layout import A, N, SPEC, constant


@dataclass
class Err:
    error: object


def draft():
    # The markdown marks the executable algorithm definitions. Supply only their
    # notation/helpers, numeric tables and address declarations. The functions
    # themselves (including the unmodified verifier) come from the draft.
    env = dict(__name__=__name__, dataclass=dataclass, hashlib=hashlib, Err=Err,
               ceildiv=lambda a,b: -(-a//b), replicate=lambda b,n: bytes([b])*n,
               zeros=bytes, concat=b"".join)
    env.update({k: int(v) for k,v in re.findall(r"<!-- CONST START (\w+) -->(\d+)<!--", SPEC)})
    env.update({k:int(v) for k,v in re.findall(r"^\| `((?:SL_|SF_|FXMSS_SHAPE_)\w+)`\s*\| (\d+) ", SPEC, re.M)})
    addresses = re.search(r"<!-- ADDRESS TYPES START -->\s*```py\n(.*?)\n```", SPEC, re.S)[1]
    defs = re.findall(r"<!-- DOC START (\w+) -->.*?```py\n(.*?)\n```\s*<!-- DOC END \1 -->", SPEC, re.S)
    assert all(body.startswith(f"def {name}(") for name, body in defs)
    source = "from __future__ import annotations\n" + addresses + "\n" + "\n".join(v for _,v in defs)
    exec(compile(source, "draft SHRINCS.md", "exec"), env)
    return env


height = constant("FXMSS_HEIGHT")
sl = constant("SHRINCS_SL_SIGNATURE_SIZE")
sf_wots = constant("WOTS_C_CHAINS_SIZE")
tags = {N + (min(d,constant("FXMSS_INDEX_BITS"))+7)//8 + 2 + sf_wots + N*d:
        height-d for d in range(1, height+1)}
tags[sl-1] = height
assert len(tags) == height+1


def add_tag(body):
    if len(body) not in tags:
        raise ValueError("unknown body length")
    return bytes([tags[len(body)]]) + body


def route(env, msg, ctx, pk, r):
    seed, root, sf = pk[:N], pk[N:2*N], pk[2*N:]
    bound = bytes([0,len(ctx)]) + ctx + sf + msg
    digest, addr, key = env["slh_dsa_digest_message"](r,seed,root,bound)
    offset = env["base_2b"](digest,A,1)[0]  # first FORS tree
    return addr, key, offset


def agreement_byte(env, msg, ctx, pk, sig):
    addr, key, offset = route(env,msg,ctx,pk,sig[1:1+N])
    return env["F"](pk[:N],env["ForsTree"](0,addr,key,0,offset),sig[1+N:1+2*N])[-1]


slot = 3*N  # low byte of first FORS authentication node; indicator retained


def encode(env, msg, ctx, pk, sig):
    if len(sig) != sl or sig[0] != height:
        raise ValueError("expected full stateless signature")
    if sig[slot] == agreement_byte(env,msg,ctx,pk,sig):
        return sig[:slot] + sig[slot+1:]
    return sig


def expand(env, msg, ctx, pk, wire):
    if len(wire) not in (sl,sl-1) or wire[0] != height:
        raise ValueError("invalid agreement encoding")
    b = agreement_byte(env,msg,ctx,pk,wire)
    if len(wire) == sl-1:
        return wire[:slot] + bytes([b]) + wire[slot:]
    if wire[slot] == b:
        raise ValueError("noncanonical full representation")
    return wire


def main():
    env = draft()
    msg, ctx = bytes(range(32)), b""
    sk, pk = env["shrincs_keygen"](bytes(range(48)), bytes([0,3]))
    assert len(pk) == 48
    # A fixture can pre-screen with the secret key; a black-box caller cannot.
    # Keep one opt_rand with agreement and one without. Sign just those two.
    seen = {}
    for i in range(8192):
        rand = i.to_bytes(N, "big")
        r = env["PRF_msg_sl"](sk[N:2*N],rand,bytes(2)+pk[2*N:]+msg)
        addr, key, offset = route(env,msg,ctx,pk,r)
        leaf = lambda x: env["fors_node"](sk[:N],x,0,pk[:N],0,addr,key)
        match = leaf(offset)[-1] == leaf(offset^1)[-1]
        seen.setdefault(match,rand)
        if len(seen) == 2:
            break
    assert len(seen) == 2
    for match in (True,False):
        sig = env["shrincs_sign"](msg,ctx,sk,None,seen[match])
        wire = encode(env,msg,ctx,pk,sig)
        restored = expand(env,msg,ctx,pk,wire)
        assert restored == sig == add_tag(sig[1:])
        assert len(sig)-len(wire) == int(match)
        assert env["shrincs_verify"](msg,restored,ctx,pk)
        assert not env["shrincs_verify"](msg+b"!",restored,ctx,pk)
        if match:
            try:
                expand(env,msg,ctx,pk,sig)
            except ValueError:
                pass
            else:
                raise AssertionError("accepted noncanonical long form")
        print(f"FORS agreement={match}: {len(sig)} -> {len(wire)} -> identical, verified")
    sf_sig = env["shrincs_sign"](msg,ctx,sk,0,None)
    assert sf_sig == add_tag(sf_sig[1:]) and env["shrincs_verify"](msg,sf_sig,ctx,pk)
    print(f"indicator: {len(tags)} distinct body lengths; {sl} and {len(sf_sig)} B examples verified")


if __name__ == "__main__":
    main()
