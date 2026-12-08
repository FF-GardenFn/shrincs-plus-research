"""Static ledger for the handoff. Local instruction prices are checked in edges.py.
Stage maxima are proposed instantiations of the live SimRun/Steps bounds, not Lean proofs."""
R=32767
BL3=512*(3120+(462+22*130)*42+17*130)+510*(62+130)+120+130
ATTEMPT_EXTRA=198*(2*(680443-672396)+(2721772-2689581))+4*(1022*2+510)+2*(754*R+40)
assert ATTEMPT_EXTRA+2000<60_000_000
SIGN_BOUND=3+BL3+(60+373*R)+130160+(1<<26)*250+20*1740000000+58500+1


def verify_bound(mixed):
    # Full post-H_msg envelope retained, including the unused early reconstruction allowance.
    baseline=1+49000+1+22+130+495700+1
    return baseline+(2540 if mixed else 2539)+1+80+(14 if mixed else 16)+(24 if mixed else 0)


def sign_blocks(trace,mixed=False):
    """Exact for a completed run with a returned signature. Attempts and skipped draws
    are charged; lower ordinary builds exclude the already charged auth0 sibling."""
    a=trace["attempts"]
    total=392638+2*trace["top"]+1+a[-1][0]+1
    for (_,_,wins,fail),grinds in zip(a,trace["counter_draws"],strict=True):
        total+=573214
        for ly,draws in enumerate(grinds):
            total+=(941,941,1109,0)[ly]+draws
            if fail!=ly: total+=(933777,933777,567209,516 if mixed else 517)[ly]
        total+=sum(4*t for _,_,t in wins if t is not None)
    return total


if __name__=="__main__":
    print("live top builder:",BL3,"cycles")
    print("added cycles per attempt before rounding:",ATTEMPT_EXTRA)
    print("sign:",SIGN_BOUND,"headroom:",(1<<36)-SIGN_BOUND)
    for mixed in (False,True):
        size=2822+int(mixed);blocks=2314+int(mixed);c=verify_bound(mixed)
        print(size,"verify:",c,"margin:",200*size-c,"blocks:",blocks,
              "integer allowance slack:",4121*size-5024*blocks)
