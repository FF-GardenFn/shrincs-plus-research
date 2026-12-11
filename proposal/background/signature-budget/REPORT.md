# How small is a stateless SHRINCS signature at a shorter key lifetime?

**CHECKED — No searched family cuts the signature in half at 2^20 signatures per key.** The shortest mixed signature is **3,527 bytes** with all five draft cost limits, or **3,397 bytes** with twice the signing and key-generation allowances. Both exceed **2,888 bytes**. At that half-size limit, even the more generous mixed search tops out at **106.21 reuse bits**.

**Labels.** CHECKED means a program in this directory computed the numbers and passed its checks. Costs are SHA-256 compressions, not elapsed device time. DERIVED identifies conversions from those results. CITED identifies inputs from the [question](https://delvingbitcoin.org/t/3454/3), [task](README.md#smallest-signatures), [specification](../../spec/SHRINCS.md) and [studies](../../mixed-layers/RUNS.md). The label above a table applies to every entry unless its caption specifies a derived column.

## Regression before the sweep

**CHECKED.** With the original lifetime the parameterized code reproduces the published witnesses, including every unrounded numeric field in the [candidate ledger](../../mixed-layers/candidates.tsv). At each of the two reuse floors, the byte search admits the published mixed size and rejects size minus one. The supplied independent closed form agrees. Any mismatch raises an exception before the sweep.

| 2^40 witness | Bytes | FORS a/k/g | Verify avg / max | Sign mean / P99 | Stateless keygen | Reuse margin (bits) |
| --- | --- | --- | --- | --- | --- | --- |
| Draft | 5,777 | 13/10/0 | 1,577.615 / 2,792 | 1,707,228.877 / 1,707,286 | 292,351 | +2.237718 |
| Mixed, 128 floor | 5,115 | 14/9/13 | 1,570.000 / 1,570 | 1,523,529.865 / 1,641,678 | 133,631 | +0.784195 |
| Mixed, draft floor | 5,131 | 14/9/11 | 1,571.000 / 1,571 | 1,632,584.865 / 1,662,197 | 267,263 | +2.338979 |

**CHECKED — exact comparisons.** Rule (i) uses the unrounded draft mean (1707228.877095319) and average verification (1577.614523404), and the integer caps above. Rule (ii) doubles mean signing, P99 signing and keygen only. The floor called **draft** is the unrounded draft reuse exponent, 130.237718224034 bits; **128** means 128 bits. The 128-bit lifetime union for honest failures is separate and identical at both reuse floors. The fixed-width primitive screen has zero extra margin in every row. The exact doubled keygen cap is 584,702. Increasing the draft-format top from height 9 to 10 would cost 584,703, one compression too many.

## Smallest signatures

**CITED definitions; CHECKED parameters and costs; DERIVED Bitcoin columns.** Stock uses ordinary FORS and one checksummed WOTS-TW radix across the key, with layer count and individual heights free as requested. The draft’s base_2b pads a partial final digit. Mixed permits independent T or fixed-sum C radix and offset at each layer, and ordinary or filtered FORS. A layer such as 8C5+31 means height 8, radix 2^5 and target 31 above the rounded central digit sum; T means checksum. Layers run bottom to top. In a/k/g, a is FORS height, k the number of trees and g the number of filter bits. All floors and lifetimes use the same draft cost reference.

**CHECKED table key.** Sign and verification means are rounded only for display. Abort is the exponent of the lifetime probability bound for any exhausted counter or filter; ∞ means neither can fail. Reuse margin is relative to 128. The last three columns and percentages are DERIVED; Schnorr equivalents are per payment at the stated **599 / 197 / 127** compressions per verification. [results.tsv](results.tsv) has nine-decimal means and exponents, raw reuse and both failure components, the cost caps, witness bytes, P2TR weight differences and full-block equivalents.

### CHECKED — lifetime 2^20 signatures per key

| Family, rule, floor | Layers | a/k/g | Bytes (% draft) | Verify avg / max | Sign mean / P99 | Keygen | Reuse margin / abort bits | Payment WU (× P2TR) | Pay/block | Max Schnorr eq. |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| stock (i) 128 | 2×9T5, 8T5 | 14/9/0 | 3,937 (68.15%) | 1,508.531 / 2,703 | 1,600,311 / 1,600,409 | 231,679 | +1.476086 / ∞ | 4,577 (7.43×) | 873 | 4.51 / 13.72 / 21.28 |
| stock (i) draft | 9T5, 2×8T5 | 13/10/0 | 4,001 (69.26%) | 1,512.531 / 2,707 | 1,172,022 / 1,172,120 | 231,679 | +2.237721 / ∞ | 4,641 (7.53×) | 861 | 4.52 / 13.74 / 21.31 |
| stock (ii) 128 | 11T5, 9T5 | 15/10/0 | 3,793 (65.66%) | 1,080.688 / 1,877 | 3,299,382 / 3,299,480 | 463,359 | +5.177627 / ∞ | 4,433 (7.20×) | 902 | 3.13 / 9.53 / 14.78 |
| stock (ii) draft | 11T5, 9T5 | 15/10/0 | 3,793 (65.66%) | 1,080.688 / 1,877 | 3,299,382 / 3,299,480 | 463,359 | +5.177627 / ∞ | 4,433 (7.20×) | 902 | 3.13 / 9.53 / 14.78 |
| mixed (i) 128 | 9C5+31, 8C6+57, 8C5+18 | 14/8/14 | 3,527 (61.05%) | 1,577.000 / 1,577 | 1,466,253 / 1,702,515 | 215,039 | +0.423839 / 329.75 | 4,167 (6.76×) | 959 | 2.63 / 8.01 / 12.42 |
| mixed (i) draft | 8C5+32, 8C6+59, 8C5+20 | 13/9/15 | 3,607 (62.44%) | 1,577.000 / 1,577 | 1,144,726 / 1,617,256 | 215,039 | +3.058270 / 324.44 | 4,247 (6.89×) | 941 | 2.63 / 8.01 / 12.42 |
| mixed (ii) 128 | 10C6+0, 9C5-18 | 15/9/13 | 3,397 (58.80%) | 1,307.000 / 1,307 | 2,796,446 / 2,914,574 | 430,079 | +0.782371 / 413.93 | 4,037 (6.55×) | 990 | 2.18 / 6.63 / 10.29 |
| mixed (ii) draft | 10C6+0, 9C5-18 | 15/9/15 | 3,397 (58.80%) | 1,307.000 / 1,307 | 2,894,750 / 3,367,280 | 430,079 | +2.782371 / 413.93 | 4,037 (6.55×) | 990 | 2.18 / 6.63 / 10.29 |

### CHECKED — lifetime 2^25 signatures per key

| Family, rule, floor | Layers | a/k/g | Bytes (% draft) | Verify avg / max | Sign mean / P99 | Keygen | Reuse margin / abort bits | Payment WU (× P2TR) | Pay/block | Max Schnorr eq. |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| stock (i) 128 | 2×9T5, 8T5 | 13/11/0 | 4,241 (73.41%) | 1,528.531 / 2,723 | 1,428,278 / 1,428,376 | 231,679 | +0.453586 / ∞ | 4,881 (7.92×) | 819 | 4.55 / 13.82 / 21.44 |
| stock (i) draft | 9T5, 2×8T5 | 14/11/0 | 4,401 (76.18%) | 1,538.531 / 2,733 | 1,466,934 / 1,467,032 | 231,679 | +6.630385 / ∞ | 5,041 (8.18×) | 793 | 4.56 / 13.87 / 21.52 |
| stock (ii) 128 | 3×9T5 | 15/9/0 | 4,097 (70.92%) | 1,518.531 / 2,713 | 2,274,358 / 2,274,456 | 463,359 | +0.338476 / ∞ | 4,737 (7.69×) | 844 | 4.53 / 13.77 / 21.36 |
| stock (ii) draft | 10T5, 2×9T5 | 15/9/0 | 4,113 (71.20%) | 1,519.531 / 2,714 | 2,737,718 / 2,737,816 | 463,359 | +3.399051 / ∞ | 4,753 (7.72×) | 841 | 4.53 / 13.78 / 21.37 |
| mixed (i) 128 | 2×9C5+0, 8C5-18 | 14/9/13 | 3,847 (66.59%) | 1,422.000 / 1,422 | 1,550,257 / 1,668,385 | 215,039 | +0.784195 / 722.65 | 4,487 (7.28×) | 891 | 2.37 / 7.22 / 11.20 |
| mixed (i) draft | 9C5+37, 9C6+68, 8C5+26 | 12/11/13 | 3,911 (67.70%) | 1,577.000 / 1,577 | 1,537,733 / 1,655,862 | 215,039 | +2.457417 / 294.45 | 4,551 (7.39×) | 878 | 2.63 / 8.01 / 12.42 |
| mixed (ii) 128 | 10C5+33, 9C6+61, 9C5+21 | 13/9/15 | 3,671 (63.55%) | 1,577.000 / 1,577 | 2,367,134 / 2,839,664 | 430,079 | +0.400222 / 314.04 | 4,311 (7.00×) | 927 | 2.63 / 8.01 / 12.42 |
| mixed (ii) draft | 10C5+33, 9C6+62, 9C5+22 | 15/8/13 | 3,703 (64.10%) | 1,577.000 / 1,577 | 2,834,083 / 2,952,212 | 430,079 | +2.848300 / 311.30 | 4,343 (7.05×) | 921 | 2.63 / 8.01 / 12.42 |

### CHECKED — lifetime 2^30 signatures per key

| Family, rule, floor | Layers | a/k/g | Bytes (% draft) | Verify avg / max | Sign mean / P99 | Keygen | Reuse margin / abort bits | Payment WU (× P2TR) | Pay/block | Max Schnorr eq. |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| stock (i) 128 | 4×9T4 | 14/9/0 | 4,993 (86.43%) | 1,286.492 / 2,258 | 1,611,487 / 1,611,544 | 292,351 | +1.476085 / ∞ | 5,633 (9.14×) | 710 | 3.77 / 11.46 / 17.78 |
| stock (i) draft | 2×9T4, 8T4, 9T4 | 13/10/0 | 5,057 (87.54%) | 1,290.492 / 2,262 | 1,268,702 / 1,268,759 | 292,351 | +2.237718 / ∞ | 5,697 (9.25×) | 702 | 3.78 / 11.48 / 17.81 |
| stock (ii) 128 | 2×10T5, 9T5 | 14/11/0 | 4,465 (77.29%) | 1,542.531 / 2,737 | 2,857,013 / 2,857,111 | 463,359 | +0.991720 / ∞ | 5,105 (8.29×) | 783 | 4.57 / 13.89 / 21.55 |
| stock (ii) draft | 11T5, 10T5, 9T5 | 12/13/0 | 4,545 (78.67%) | 1,547.531 / 2,742 | 3,402,803 / 3,402,901 | 463,359 | +3.293030 / ∞ | 5,185 (8.42×) | 771 | 4.58 / 13.92 / 21.59 |
| mixed (i) 128 | 9C5+61, 9C5+60, 8C5+60, 8C5+57 | 13/9/12 | 4,249 (73.55%) | 1,577.000 / 1,577 | 1,528,495 / 1,587,564 | 215,039 | +0.058267 / 314.78 | 4,889 (7.94×) | 818 | 2.63 / 8.01 / 12.42 |
| mixed (i) draft | 9C5+62, 9C5+61, 8C5+61, 8C5+58 | 12/10/13 | 4,313 (74.66%) | 1,577.000 / 1,577 | 1,446,604 / 1,564,736 | 215,039 | +2.710669 / 305.34 | 4,953 (8.04×) | 807 | 2.63 / 8.01 / 12.42 |
| mixed (ii) 128 | 2×10C5+0, 9C5-18 | 15/9/13 | 4,039 (69.92%) | 1,434.000 / 1,434 | 3,067,824 / 3,185,952 | 430,079 | +0.782355 / 717.65 | 4,679 (7.60×) | 854 | 2.39 / 7.28 / 11.29 |
| mixed (ii) draft | 10C5+39, 10C6+72, 9C5+29 | 14/10/13 | 4,071 (70.47%) | 1,577.000 / 1,577 | 3,263,709 / 3,381,838 | 430,079 | +2.929672 / 277.87 | 4,711 (7.65×) | 849 | 2.63 / 8.01 / 12.42 |

### CHECKED — lifetime 2^35 signatures per key

| Family, rule, floor | Layers | a/k/g | Bytes (% draft) | Verify avg / max | Sign mean / P99 | Keygen | Reuse margin / abort bits | Payment WU (× P2TR) | Pay/block | Max Schnorr eq. |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| stock (i) 128 | 4×9T4 | 13/11/0 | 5,297 (91.69%) | 1,306.492 / 2,278 | 1,439,454 / 1,439,511 | 292,351 | +0.453586 / ∞ | 5,937 (9.64×) | 673 | 3.80 / 11.56 / 17.94 |
| stock (i) draft | 10T4, 3×9T4 | 12/12/0 | 5,345 (92.52%) | 1,309.492 / 2,281 | 1,608,925 / 1,608,982 | 292,351 | +3.561045 / ∞ | 5,985 (9.72×) | 668 | 3.81 / 11.58 / 17.96 |
| stock (ii) 128 | 11T4, 2×10T4, 9T4 | 13/10/0 | 5,137 (88.92%) | 1,295.492 / 2,267 | 2,876,638 / 2,876,695 | 292,351 | +2.237718 / ∞ | 5,777 (9.38×) | 692 | 3.78 / 11.51 / 17.85 |
| stock (ii) draft | 11T4, 2×10T4, 9T4 | 13/10/0 | 5,137 (88.92%) | 1,295.492 / 2,267 | 2,876,638 / 2,876,695 | 292,351 | +2.237718 / ∞ | 5,777 (9.38×) | 692 | 3.78 / 11.51 / 17.85 |
| mixed (i) 128 | 9C5+68, 9C5+67, 8C5+67, 8C5+65 | 13/11/11 | 4,697 (81.31%) | 1,577.000 / 1,577 | 1,569,704 / 1,599,257 | 215,039 | +0.995152 / 246.16 | 5,337 (8.66×) | 749 | 2.63 / 8.01 / 12.42 |
| mixed (i) draft | 9C4+0, 2×9C5+0, 9C4-10 | 12/11/13 | 4,745 (82.14%) | 1,521.000 / 1,521 | 1,562,722 / 1,680,849 | 267,263 | +2.457416 / 764.09 | 5,385 (8.74×) | 742 | 2.54 / 7.72 / 11.98 |
| mixed (ii) 128 | 10C5+62, 10C5+61, 9C5+61, 9C5+58 | 13/9/15 | 4,313 (74.66%) | 1,577.000 / 1,577 | 2,933,452 / 3,405,983 | 430,079 | +0.400222 / 300.34 | 4,953 (8.04×) | 807 | 2.63 / 8.01 / 12.42 |
| mixed (ii) draft | 10C5+63, 2×10C5+62, 9C5+60 | 12/10/13 | 4,393 (76.04%) | 1,577.000 / 1,577 | 3,166,963 / 3,285,095 | 430,079 | +2.710669 / 291.01 | 5,033 (8.17×) | 794 | 2.63 / 8.01 / 12.42 |

### CHECKED — lifetime 2^40 signatures per key

| Family, rule, floor | Layers | a/k/g | Bytes (% draft) | Verify avg / max | Sign mean / P99 | Keygen | Reuse margin / abort bits | Payment WU (× P2TR) | Pay/block | Max Schnorr eq. |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| stock (i) 128 | 5×9T4 | 13/10/0 | 5,777 (100.00%) | 1,577.615 / 2,792 | 1,707,229 / 1,707,286 | 292,351 | +2.237718 / ∞ | 6,417 (10.42×) | 623 | 4.66 / 14.17 / 21.98 |
| stock (i) draft | 5×9T4 | 13/10/0 | 5,777 (100.00%) | 1,577.615 / 2,792 | 1,707,229 / 1,707,286 | 292,351 | +2.237718 / ∞ | 6,417 (10.42×) | 623 | 4.66 / 14.17 / 21.98 |
| stock (ii) 128 | 3×10T4, 9T4 | 14/11/0 | 5,521 (95.57%) | 1,320.492 / 2,292 | 2,586,846 / 2,586,903 | 292,351 | +0.991720 / ∞ | 6,161 (10.00×) | 649 | 3.83 / 11.63 / 18.05 |
| stock (ii) draft | 11T4, 2×10T4, 9T4 | 14/11/0 | 5,537 (95.85%) | 1,321.492 / 2,293 | 3,171,550 / 3,171,607 | 292,351 | +6.630385 / ∞ | 6,177 (10.03×) | 647 | 3.83 / 11.64 / 18.06 |
| mixed (i) 128 | 3×8C5+81, 9C4+53, 8C4+53 | 14/9/13 | 5,115 (88.54%) | 1,570.000 / 1,570 | 1,523,530 / 1,641,678 | 133,631 | +0.784195 / 139.60 | 5,755 (9.34×) | 695 | 2.62 / 7.97 / 12.36 |
| mixed (i) draft | 3×8C5+81, 2×9C4+53 | 14/9/11 | 5,131 (88.82%) | 1,571.000 / 1,571 | 1,632,585 / 1,662,197 | 267,263 | +2.338979 / 139.60 | 5,771 (9.37×) | 693 | 2.62 / 7.97 / 12.37 |
| mixed (ii) 128 | 2×10C5+69, 10C5+68, 9C5+66 | 13/11/11 | 4,777 (82.69%) | 1,577.000 / 1,577 | 3,290,074 / 3,319,629 | 430,079 | +0.995152 / 231.59 | 5,417 (8.79×) | 738 | 2.63 / 8.01 / 12.42 |
| mixed (ii) draft | 10C4+18, 2×10C5+33, 9C5+21 | 14/10/13 | 4,809 (83.24%) | 1,577.000 / 1,577 | 3,209,328 / 3,327,456 | 430,079 | +2.929672 / 582.84 | 5,449 (8.85×) | 734 | 2.63 / 8.01 / 12.42 |

## If the key keeps signing

**CHECKED — total reuse exponent in bits, including the filter.** Higher is better; subtract 128 to get the margin. Each row keeps the exact suite selected above fixed as actual use grows. The source closed form is evaluated at the actual number of signatures, independently checked against a positive binomial sum. The two rightmost scenarios coincide for a 2^30 key. Entries printed as zero or as exactly g may hide a residual below the display precision. [beyond.tsv](beyond.tsv) gives the actual counts, exponents, margins and bit losses.

| Budget | Family | Rule | Floor | Bytes | At budget | 2× | 4× | 32× | 1,024× | At 2^40 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 2^20 | stock | (i) | 128 | 3,937 | 129.476 | 127.396 | 125.058 | 115.784 | 87.469 | 5.954 |
| 2^20 | stock | (i) | draft | 4,001 | 130.238 | 127.709 | 124.830 | 113.181 | 78.295 | 0.267 |
| 2^20 | stock | (ii) | 128 | 3,793 | 133.178 | 127.928 | 121.819 | 98.268 | 50.164 | 0.000 |
| 2^20 | stock | (ii) | draft | 3,793 | 133.178 | 127.928 | 121.819 | 98.268 | 50.164 | 0.000 |
| 2^20 | mixed | (i) | 128 | 3,527 | 128.424 | 126.284 | 123.849 | 113.986 | 84.897 | 15.678 |
| 2^20 | mixed | (i) | draft | 3,607 | 131.058 | 128.400 | 125.340 | 112.786 | 77.303 | 15.004 |
| 2^20 | mixed | (ii) | 128 | 3,397 | 128.782 | 123.147 | 116.693 | 93.261 | 49.380 | 13.000 |
| 2^20 | mixed | (ii) | draft | 3,397 | 130.782 | 125.147 | 118.693 | 95.261 | 51.380 | 15.000 |
| 2^30 | stock | (i) | 128 | 4,993 | 129.476 | 127.396 | 125.058 | 115.784 | 87.469 | 87.469 |
| 2^30 | stock | (i) | draft | 5,057 | 130.238 | 127.709 | 124.830 | 113.181 | 78.295 | 78.295 |
| 2^30 | stock | (ii) | 128 | 4,465 | 128.992 | 122.421 | 114.853 | 86.904 | 33.947 | 33.947 |
| 2^30 | stock | (ii) | draft | 4,545 | 131.293 | 124.902 | 117.442 | 88.206 | 28.211 | 28.211 |
| 2^30 | mixed | (i) | 128 | 4,249 | 128.058 | 125.400 | 122.340 | 109.786 | 74.303 | 74.303 |
| 2^30 | mixed | (i) | draft | 4,313 | 130.711 | 127.832 | 124.518 | 110.938 | 72.194 | 72.194 |
| 2^30 | mixed | (ii) | 128 | 4,039 | 128.782 | 123.147 | 116.693 | 93.261 | 49.380 | 49.380 |
| 2^30 | mixed | (ii) | draft | 4,071 | 130.930 | 124.821 | 117.803 | 92.098 | 43.864 | 43.864 |

**CHECKED.** Just doubling a 2^20 key’s usage puts 7 of its 8 selected witnesses below 128 bits; all eight fall below at four times budget. Reusing the key still further can cover nearly every FORS selector at a target address; then nearly all that remains of this term is the filter. This describes a raw attempt under the model, not the probability that an individual payment is forged. A stateless signer does not enforce a usage limit. All signatures under the same key count, including those made by restored or concurrent copies or never broadcast.

## What prevents half at 2^20?

**CHECKED — hold the half-size wire and all five cost caps fixed, then maximize the reuse exponent.** Search for a witness under the wire cap, raise the security threshold, and finally exclude every value strictly above the incumbent in the search arithmetic. The exponents were independently checked by closed form. These diagnostic witnesses deliberately fail the requested security floor.

| Family | Rule | Witness bytes ≤ 2,888 | H; a/k/g | Best reuse bits | Shortfall from 128 (DERIVED bits) |
| --- | --- | --- | --- | --- | --- |
| stock | (i) | 2881 | 18; 14/7/0 | 79.562427 | 48.437573 |
| stock | (ii) | 2849 | 19; 16/6/0 | 84.753588 | 43.246412 |
| mixed | (i) | 2883 | 18; 14/7/14 | 93.562427 | 34.437573 |
| mixed | (ii) | 2885 | 19; 15/7/15 | 106.205806 | 21.794194 |

**CHECKED — sensitivity of the actual minima.** Each cell is one *strictly shorter witness size* after changing just the named condition. A dash means the search found none; these witnesses are not necessarily the optima under the relaxation. Verify×2 doubles both verification caps; Sign×2 raises both signing caps again, with keygen fixed in each test. Removing the reuse floor leaves every cost and the lifetime failure screen intact. The last column drops only the counter-failure screen (stock has no counter). [sensitivity.tsv](sensitivity.tsv) gives the witnesses, costs and failures.

| Family | Rule | Floor | Bytes | No Vavg | No Vmax | No Smean | No P99 | No KG | Verify×2 | Sign×2 | No reuse floor | No counter floor |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| stock | (i) | 128 | 3937 | — | — | — | — | — | 3825 | 3921 | 3809 | n/a |
| stock | (i) | draft | 4001 | — | — | — | — | — | 3921 | 3937 | 3809 | n/a |
| stock | (ii) | 128 | 3793 | — | — | — | — | 3713 | 3729 | 3681 | 2929 | n/a |
| stock | (ii) | draft | 3793 | — | — | — | — | — | 3745 | 3697 | 2929 | n/a |
| mixed | (i) | 128 | 3527 | 3525 | — | — | 3511 | — | 3525 | 3525 | 3495 | 3479 |
| mixed | (i) | draft | 3607 | 3605 | — | — | 3559 | — | 3605 | 3543 | 3591 | 3589 |
| mixed | (ii) | 128 | 3397 | 3383 | — | — | 3395 | 3381 | 3395 | 3377 | 3381 | 3383 |
| mixed | (ii) | draft | 3397 | 3367 | — | — | — | — | 3367 | 3379 | 3381 | — |

**CHECKED.** For mixed signatures, average verification excludes shorter rows in all four cells. P99 and the counter-failure bound each exclude shorter rows under rule (i) at both floors and under rule (ii) at the 128 floor. Keygen alone also binds in the latter cell. At the rule (ii) draft floor neither P99 nor keygen alone buys bytes; raising both signing caps does. Removing maximum verification alone or mean signing alone never buys bytes here. The counter ablations apply the study's cost formula even to unacceptable reliability: a negative failure exponent means the unclipped union bound exceeds one. Such rows are not recommendations.

**CHECKED.** At the stock minima removing either signing cap alone buys no bytes: the checksum makes the signing tail close to the mean, and one cap backs up the other. Raising both signing caps while fixing keygen buys bytes in all four stock cells. Removing keygen alone helps at rule (ii), 128 floor. The reuse screen excludes shorter rows in every stock and mixed cell. Equal byte sizes at the two floors can mask different parameters: for example, the 2^20 rule (ii) mixed rows spend two more filter bits to keep the draft margin.

**DERIVED — the forum claim.** The threshold is floor(5,777/2) = 2,888 signature bytes. The best 2^20 row misses by 509 bytes and retains 58.80% of the draft. Its payment weighs 4,037 WU versus 6,417 for the draft. Halving the *whole payment* would require at most 2,568 signature bytes under this payment model. Neither rule nor either family reaches half. No mixed lifetime in [2^20, 2^40] qualifies: increasing q stochastically increases visits to the same target address and increases the exhaustion union. Its feasible set can only shrink. We did not search below 2^20.

## What counts as a stock parameter?

**CITED and CHECKED.** The draft text names one XMSS height and one WOTS radix; the task explicitly frees layer heights. The main stock column uses that freedom but keeps the single WOTS radix. To make the distinction auditable we also searched (L) a literal single-height, single-radix suite, and (T) the most permissive checksummed-only subset, with both radix and height free at every layer. Each uses ordinary, unfiltered FORS. These are restrictions of the same supplied algorithms. In each pair below the first value is L, the second T; full rows and overuse results are in [stock-controls.tsv](stock-controls.tsv) and [stock-controls-beyond.tsv](stock-controls-beyond.tsv). The half-size verdict is the same.

| Log₂ lifetime | (i) 128: L / T | (i) draft: L / T | (ii) 128: L / T | (ii) draft: L / T |
| --- | --- | --- | --- | --- |
| 20 | 4,033 / 3,937 | 4,049 / 4,001 | 3,921 / 3,793 | 3,921 / 3,793 |
| 25 | 4,385 / 4,241 | 4,529 / 4,369 | 4,097 / 4,097 | 4,193 / 4,113 |
| 30 | 4,993 / 4,945 | 5,073 / 4,945 | 4,865 / 4,465 | 4,865 / 4,545 |
| 35 | 5,297 / 5,185 | 5,521 / 5,345 | 5,281 / 5,025 | 5,281 / 5,025 |
| 40 | 5,777 / 5,777 | 5,777 / 5,777 | 5,713 / 5,409 | 5,713 / 5,425 |

**CITED and CHECKED — byte-aligned control.** The older [family study](../stateless-costs/REPORT.md) also called its unpadded, common-radix grid stock, keeping 1-, 2-, 4- and 8-bit digits only. The same control files include this restriction with free heights (no-pad) and with a single height (source-TW). The fully literal unpadded control at 2^20 gives, in table column order, 4,241, 4,241, 4,145, 4,145 bytes.

## Accounting assumptions and search coverage

**CITED — work and encoding.** Fix 16-byte nodes, 128-bit uniform secrets, a 32-byte message, empty context, the other component’s root binding, cached SHA-256 prefix and HMAC pad states, no cached trees, and omission of the unused top suffix, tip and joins. Stateless keygen builds the top tree; work shared with the stateful path is excluded. The 17-byte wrapper is the path byte and randomizer. Each FORS tree reveals one secret and a full authentication path. Each checksum is computed from the actual padded digits. Mixed uses the proposal’s full stateless grind address (including keypair index), domain-separated roles and fixed suite per key; changing suites must not silently reuse seeds. No optional grinding to speed up ordinary stock verification.

**CITED model; CHECKED application.** For y chains the tip costs ceil((22+16y+9)/64); a radix-w tree of height h costs 2^h(wy+tip+1)−1. Verification includes four message compressions, forest and layer tips, remaining chains and joins; one extra test per counter. Signing includes three for the randomizer, four per message trial and one per counter trial, including successful trials. Geometric trials are independent in the honest-signing cost model; retain each winning digest. P99 is the least integer with survival ≤0.01 and includes the actual checksum suffix law on a T top. Means and P99 use uncapped geometric draws as in the study: for accepted suites the separately screened truncation probability is negligible at the displayed precision. These are honest-message costs, not timings or bounds for an adversarially chosen stream of messages.

**CITED security accounting; CHECKED at each q.** For independent uniform routes and FORS indices, R is Binomial(q,2^-H). Per fresh raw digest attempt, σ = 2^-g E[(1−(1−2^-a)^R)^k]. The filter tests disjoint unused digest bits and is charged once; it does not lower the honest address population. The exponent is −log₂ σ. The supplied closed form expands the kth power into k+1 terms; we evaluate it with high-precision Decimal, separately from the positive binomial sum used in the search. At high occupancy the latter starts at the mode to avoid underflow. No Poisson approximation or replacement of q by log₂ q. Re-signing an upper address authenticates the same child root.

**CITED reliability and fixed terms.** Sum (1−p)^65536 over all actual fixed-sum layers, counting multiplicity, add (1−2^-g)^(2^32) for a filter if present, then multiply by q. Require the negative base-two logarithm to be at least 128 bits. Fresh outputs *within* a grind are assumed; this union over signatures needs no independence between requests. Ideal addressed preimage/chain/FORS, tip and tree binding, uniform secret PRF seeds and randomizer keys, and matching an exposed fixed-sum word per raw hash retain the study’s 128-bit screen. The full digest has 256 bits, at least 256−log₂ q against any previous full digest; that is not extra credit on top of FORS. The minimum of these screens is not an exponent for a sum of forgery advantages.

**CITED Bitcoin inputs; DERIVED conversions.** One input and two outputs, a depth-one script path, 90 extra witness bytes at one WU each, 550 other WU, P2TR key path 616 WU, a 4,000,000-WU block (thus 6,493 P2TR payments). Payment weight = signature bytes + 640; block count uses integer floor with no coinbase, overhead reserve or transaction mix. Max Schnorr equivalents divide max signature verification, or the block total, by the supplied 599, 197 and 127 compression rates. These conversions are not independent hardware measurements or a fee forecast.

**CHECKED — wider grid.** Search every positive total height up to the 64-bit tree address plus a bottom height of at most 15 (1–79, instead of 32–77), 1–22 layers instead of 3–17, and layer heights 1–15 instead of 1–13. The 1-layer case treats the bottom as the top. Enumerate all positive FORS heights/counts that can still fit signing work, wire and the digest, without the old count cap. The selector, tree and leaf fields are separately rounded to bytes; these and g bits must fit 256. Integer C offsets extend in both directions to the actual lifetime-dependent counter bound, not the old 2^40 bound. Both algorithmic endpoints g=0 and height/count 1 are legal where the layout permits them. At a fixed forest the smallest feasible g dominates larger g.

**CHECKED — primary winners span** layer count 2–5; total H 19–45; layer height 8–11; chain bits 4–6; FORS height 12–15; tree count 8–13; mixed filter bits 11–15. 0 primary cells use a C offset at its single-counter admissibility limit. The byte and work bounds extend past the winners; stock g=0 is part of its definition. Widths 1–8 are considered at every layer. Checksummed widths 9–16 fail verification even for the full message digits alone; wider digits do not fit the format. For C, three full 9-bit digits bound peak target probability by 3/(4·512), and one full digit bounds it by 1/1024 at larger widths: even the loosest lifetime counter screen rejects them. The counter ablation reopens width 9 and all mean-feasible offsets; an exact-composition count rules out widths 10–16 under the remaining verification and signing-mean caps. Even g=18 misses the largest primary P99 on filter trials alone. No arbitrary high edge was used as evidence of optimality.

**CHECKED — search and ties.** The original feasible witnesses bound search wires. For low total heights a Chebyshev bound can reject a forest but never certify it. For other candidates use the binomial PMF, with a conservative omitted-tail allowance of 2^-340. Enumerate layer multisets, every distinct top and every possible bottom if a digest boundary requires it. At fixed top and forest, taking the cheapest height increments minimizes the deterministic part of both signing costs. AM–GM, wire/verification bounds and a dynamic program over integer offsets prune branches. Negative lower-layer offsets are dominated; both signs are allowed on top. Admit only fully scored witnesses. Each size is witnessed and one byte less is excluded. Except for the two published ties retained for regression, select a minimum-mean witness at the shortest size, with deterministic tie ordering. Overuse is reported for these particular winners; other byte ties need not have the same reuse.

**Scope.** These are sizes found in the two requested families under one classical cost-and-reuse accounting, not security proofs, universal size lower bounds, standardized parameters, measured implementations or quantum security claims. Mixed fixed sums, offsets, full-address stateless grinding and filter security require review. No PORS, ranked/dense encoding, linked forest, short nodes, subtree search, packed/shared certificate, stateful-path change, tree cache or change to the payment script was assumed. See [RUNS.md](RUNS.md) for reproduction and [half-wire.tsv](half-wire.tsv) for the half-wire witnesses.
