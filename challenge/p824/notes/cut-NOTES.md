Working notes from the build of the chain-sum product bounds; kept for their technical detail.

# CUT build 4: false product statements

`Codec.smallRadList_prod_eq` was false with the CUT parameters. With the top radix 70 in this tree, the ten head factors multiply to **9571042170133714939966804148738539520**. The old statement used **9638902369386182098523387278110228480**. Both multiply the head by the same positive tail, `146^5 * 136^166`.

The corrected theorem and its verifier counterpart, `VfDivmodLimbsProof.smallHead_prod_val`, take the head from `smallRadHead_prod AUTH_TOP_HI_RADIX`. The unpacker's `hprod_all` can still rewrite with both names. The full product fits in 1,336 bits.
