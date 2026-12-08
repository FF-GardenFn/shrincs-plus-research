# Coverage losses and linking in the few-time forest

Produced by GPT 6.2 Astra; kept as produced, not compiled in Lean.

The search scripts are in `k2-work/`. `k2_run.py` uses a private per-user cache for compiled helpers and pickled tables.

**No tested linking passes below 2,800 bytes.** All 56,027 cost-feasible bank layouts fail on physical lower bounds. The six additional line and expander layouts also fail; the closest misses by at least **1.65879 bits**.

Calibration reproduced the exact numerator `1506744997644522711747396022709925` over \(2^{224}\) and the accepted **0.001150388-bit** allowance margin.

Of the **37.17248 bits** lost from pattern count to certificate, the largest charges are **16.43 bits** from different donors dominating different digits and **14.22 bits** from divergent paths in the same subtree supplying siblings. Switching whole-word donors between rounds costs only **0.53 bits**. Two donors following the entire target route already rule out recovering about **15.04 bits** by changing the linking alone.

On the accepted codes, memory-two De Bruijn is a proved local optimum: **4,094 of 4,096** bank schedules are physically worse; the other two are equivalent. Across the smaller bank layouts, the best certified rate was **2.11133 bits/value**, with a proved ceiling of **2.16770**, below the required **2.2311**. The best compression rate, **0.58334 bits/compression**, bought only **39.08 bits** in total.
