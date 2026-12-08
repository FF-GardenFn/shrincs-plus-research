"""Changed from submission ecd2db1d: generate the folded layout with a 256-byte stack room."""

# (L, w, target sum, label width), in wire order.
LAYERS = [dict(L=L, w=w, s=s, P=15) for L, w, s in
          [(23, 36, 444), (22, 43, 517), (21, 52, 610), (20, 69, 851)]]
LAYER_COUNT = [3535134770306161933811723357283680, 3800864655108282568197987214697380,
               3527723737377588651634916705773161, 4305270769137141355009978598234700]
DOMAIN = 35 << 122
SIG_BYTES = 2844
LEGACY_BASE, LEGACY_BYTES, STACK_ROOM, FOLD_STRIDE = 0xFFFB50, 1200, 256, 32
