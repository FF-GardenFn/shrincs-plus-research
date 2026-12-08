# Can #365’s counter encoding remove another byte?

No, under the frozen Gate16 assumptions: the original WOTS digit sets, 32,768 carried labels per layer, 94 salt bits, every declared field tuple, and the parent proof’s per-layer class-exhaustion budget of `2^-30`. Even granting infinitely many probes per class and ignoring signer fuel, **23,109 bits** are necessary. The target is **23,104 bits**. This is a bound for this splice, not for hash signatures.

In #365 the signer scans addresses `r+jR`. The verifier takes the first publicly decodable value in the transmitted residue. A wrong carried fragment ends that residue even if a later member would have hit the right one. For Enum15 let `N` be the number of valid vectors, `p=489N/2^136` the chance of one fixed target fragment, and `C=32768`. The public hit probability is `Cp`. For independent fresh answers and at most `k` probes, the chance of success in one residue is `[1−(1−Cp)^k]/C`. The miss for `R` residues is the corresponding one-residue miss raised to `R`. A total query cap can only increase failure.

Even if every residue hits some fragment, **681,382 residues per layer** are necessary. Splicing #365’s 278,528 residues into the Enum15 alphabet puts the optimistic miss strictly between `2^-13` and `2^-12`. This says nothing adverse about #365’s different decoder.

The original 2,356 verifier compressions leave 12 additional probe blocks at 2,888 bytes. Of 1,816 allocations meeting that budget and the 23-bit counter limit, four probes at each layer minimize the residue product. The necessary counts are 697,320 for each early layer and 696,145 for each late layer. The declared field product is **21.39 times** capacity. These counts ignore the signer-fuel failure term.

Run `python3 -B research/residue365.py`. The [receipt](residue365.json) pins the source revision, rates and best allocation. The [runner](residue365.py) brackets powers with outward-rounded integers, checks both neighboring integers for every minimum, and tests the first-public-hit formula against an exhaustive toy alphabet. No VM run or security transfer is inferred.

The joint salt and residue bound allows arbitrary equal carry alphabets and checks the whole 90–94-bit origin range. Its [native Lean receipt](residue-kernel.json) proves the finite-tape counting formula used here.
