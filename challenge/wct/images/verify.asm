473 00001fb7  lui x31,1
474 e4bfc303  lbu x6, sig[3579]
475 e4ffc383  lbu x7, sig[3583]
476 e47f8f23  sb x7, sig[3598]
477 00535393  srli x7, x6, 5
478 0013f393  andi x7, x7, 1
479 e47f87a3  sb x7, sig[3583]
480 0df37313  andi x6, x6, 223
481 e46f85a3  sb x6, sig[3579]
482 00000313  addi x6, x0, 0
483 00000393  addi x7, x0, 0
484 00000f93  addi x31, x0, 0
485 000012b7  replay original instruction 0: lui x5,1
486 86dff06f  j original word 1
