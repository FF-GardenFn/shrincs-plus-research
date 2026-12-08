579 00001fb7  lui x31,1
580 e4bfc303  lbu x6, sig[3579]
581 e4ffc383  lbu x7, sig[3583]
582 0df37313  andi x6, x6, 223
583 0013f393  andi x7, x7, 1
584 00539393  slli x7, x7, 5
585 00736333  or x6,x6,x7
586 e46f85a3  sb x6, sig[3579]
587 e5efc303  lbu x6, sig[3598]
588 e46f87a3  sb x6, sig[3583]
589 00000073  HALT (original successful x5=1,x10=0)
