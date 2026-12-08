commit:
    xor t5, t5, t4
    sd t5, 480(t3)              # slot 15: D.hi unchanged
    sd a5, 224(t3)              # slot 7: P_t
    sd a6, 232(t3)
    sd a0, 96(t3)               # slot 3: Y_t
    sd a1, 104(t3)
