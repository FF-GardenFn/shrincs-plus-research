 502 00001fb7  lui x31, 1
 503 dbafca03  lbu x20, sig[3434]
 504 00fa7a13  andi x20, x20, 15
 505 dbafc983  lbu x19, sig[3434]
 506 dbbfc303  lbu x6, sig[3435]
 507 00831313  slli x6, x6, 8
 508 0069e9b3  or x19, x19, x6
 509 dbcfc303  lbu x6, sig[3436]
 510 01031313  slli x6, x6, 16
 511 0069e9b3  or x19, x19, x6
 512 dbdfc303  lbu x6, sig[3437]
 513 01831313  slli x6, x6, 24
 514 0069e9b3  or x19, x19, x6
 515 dbefc303  lbu x6, sig[3438]
 516 02031313  slli x6, x6, 32
 517 0069e9b3  or x19, x19, x6
 518 dbffc303  lbu x6, sig[3439]
 519 02831313  slli x6, x6, 40
 520 0069e9b3  or x19, x19, x6
 521 dc0fc303  lbu x6, sig[3440]
 522 03031313  slli x6, x6, 48
 523 0069e9b3  or x19, x19, x6
 524 0049d993  srli x19, x19, 4
 525 01299993  slli x19, x19, 18
 526 0129d993  srli x19, x19, 18
 527 dc0fc683  lbu x13, sig[3440]
 528 dc1fc303  lbu x6, sig[3441]
 529 00831313  slli x6, x6, 8
 530 0066e6b3  or x13, x13, x6
 531 0026d693  srli x13, x13, 2
 532 03369693  slli x13, x13, 51
 533 0336d693  srli x13, x13, 51
 534 00369693  slli x13, x13, 3
 535 dc1fc703  lbu x14, sig[3441]
 536 dc2fc303  lbu x6, sig[3442]
 537 00831313  slli x6, x6, 8
 538 00676733  or x14, x14, x6
 539 dc3fc303  lbu x6, sig[3443]
 540 01031313  slli x6, x6, 16
 541 00676733  or x14, x14, x6
 542 00775713  srli x14, x14, 7
 543 03371713  slli x14, x14, 51
 544 03375713  srli x14, x14, 51
 545 00371713  slli x14, x14, 3
 546 dc3fc783  lbu x15, sig[3443]
 547 dc4fc303  lbu x6, sig[3444]
 548 00831313  slli x6, x6, 8
 549 0067e7b3  or x15, x15, x6
 550 dc5fc303  lbu x6, sig[3445]
 551 01031313  slli x6, x6, 16
 552 0067e7b3  or x15, x15, x6
 553 0047d793  srli x15, x15, 4
 554 03379793  slli x15, x15, 51
 555 0337d793  srli x15, x15, 51
 556 00379793  slli x15, x15, 3
 557 dc5fc803  lbu x16, sig[3445]
 558 dc6fc303  lbu x6, sig[3446]
 559 00831313  slli x6, x6, 8
 560 00686833  or x16, x16, x6
 561 00185813  srli x16, x16, 1
 562 03381813  slli x16, x16, 51
 563 03385813  srli x16, x16, 51
 564 00381813  slli x16, x16, 3
 565 dc6fc883  lbu x17, sig[3446]
 566 dc7fc303  lbu x6, sig[3447]
 567 00831313  slli x6, x6, 8
 568 0068e8b3  or x17, x17, x6
 569 dc8fc303  lbu x6, sig[3448]
 570 01031313  slli x6, x6, 16
 571 0068e8b3  or x17, x17, x6
 572 0068d893  srli x17, x17, 6
 573 03389893  slli x17, x17, 51
 574 0338d893  srli x17, x17, 51
 575 00389893  slli x17, x17, 3
 576 dc8fc903  lbu x18, sig[3448]
 577 dc9fc303  lbu x6, sig[3449]
 578 00831313  slli x6, x6, 8
 579 00696933  or x18, x18, x6
 580 00395913  srli x18, x18, 3
 581 00391913  slli x18, x18, 3
 582 09900e93  addi x29, x0, 153
 583 03d9f3b3  remu x7, x19, x29
 584 03d9d9b3  divu x19, x19, x29
 585 01039393  slli x7, x7, 16
 586 00796933  or x18, x18, x7
 587 03d9f3b3  remu x7, x19, x29
 588 03d9d9b3  divu x19, x19, x29
 589 01039393  slli x7, x7, 16
 590 0078e8b3  or x17, x17, x7
 591 03d9f3b3  remu x7, x19, x29
 592 03d9d9b3  divu x19, x19, x29
 593 01039393  slli x7, x7, 16
 594 00786833  or x16, x16, x7
 595 03d9f3b3  remu x7, x19, x29
 596 03d9d9b3  divu x19, x19, x29
 597 01039393  slli x7, x7, 16
 598 0077e7b3  or x15, x15, x7
 599 03d9f3b3  remu x7, x19, x29
 600 03d9d9b3  divu x19, x19, x29
 601 01039393  slli x7, x7, 16
 602 00776733  or x14, x14, x7
 603 2be00e93  addi x29, x0, 702
 604 0fd9f863  b7u x19, x29, bad
 605 01099393  slli x7, x19, 16
 606 0076e6b3  or x13, x13, x7
 607 000a0313  addi x6, x20, 0
 608 00f37313  andi x6, x6, 15
 609 00068393  addi x7, x13, 0
 610 00f3f393  andi x7, x7, 15
 611 00439393  slli x7, x7, 4
 612 00736333  or x6, x6, x7
 613 da6f8d23  sb x6, sig[3434]
 614 0046d313  srli x6, x13, 4
 615 da6f8da3  sb x6, sig[3435]
 616 00c6d313  srli x6, x13, 12
 617 da6f8e23  sb x6, sig[3436]
 618 0146d313  srli x6, x13, 20
 619 da6f8ea3  sb x6, sig[3437]
 620 00070313  addi x6, x14, 0
 621 da6f8f23  sb x6, sig[3438]
 622 00875313  srli x6, x14, 8
 623 da6f8fa3  sb x6, sig[3439]
 624 01075313  srli x6, x14, 16
 625 dc6f8023  sb x6, sig[3440]
 626 00078313  addi x6, x15, 0
 627 dc6f80a3  sb x6, sig[3441]
 628 0087d313  srli x6, x15, 8
 629 dc6f8123  sb x6, sig[3442]
 630 0107d313  srli x6, x15, 16
 631 dc6f81a3  sb x6, sig[3443]
 632 00080313  addi x6, x16, 0
 633 dc6f8223  sb x6, sig[3444]
 634 00885313  srli x6, x16, 8
 635 dc6f82a3  sb x6, sig[3445]
 636 01085313  srli x6, x16, 16
 637 dc6f8323  sb x6, sig[3446]
 638 00088313  addi x6, x17, 0
 639 dc6f83a3  sb x6, sig[3447]
 640 0088d313  srli x6, x17, 8
 641 dc6f8423  sb x6, sig[3448]
 642 0108d313  srli x6, x17, 16
 643 dc6f84a3  sb x6, sig[3449]
 644 00090313  addi x6, x18, 0
 645 dc6f8523  sb x6, sig[3450]
 646 00895313  srli x6, x18, 8
 647 dc6f85a3  sb x6, sig[3451]
 648 01095313  srli x6, x18, 16
 649 dc6f8623  sb x6, sig[3452]
 650 00000313  addi x6, x0, 0
 651 00000393  addi x7, x0, 0
 652 00000693  addi x13, x0, 0
 653 00000713  addi x14, x0, 0
 654 00000793  addi x15, x0, 0
 655 00000813  addi x16, x0, 0
 656 00000893  addi x17, x0, 0
 657 00000913  addi x18, x0, 0
 658 00000993  addi x19, x0, 0
 659 00000a13  addi x20, x0, 0
 660 00000e93  addi x29, x0, 0
 661 00000f93  addi x31, x0, 0
 662 000012b7  original LUI x5
 663 da8ff06f  j word 1
 664 00100293  addi x5, x0, 1
 665 00100513  addi x10, x0, 1
 666 00000073  HALT reject
 667 00050463  b0u x10, x0, ftsretry
 668 e08ff06f  j word 30
 669 000013b7  lui x7, 1
 670 0003be03  ld x28, 0(HBUF)
 671 020e5e93  srli x29, x28, 32
 672 007efe93  andi x29, x29, 7
 673 00700f13  addi x30, x0, 7
 674 85ee82e3  beq x29,x30,original reject
 675 00100f13  addi x30, x0, 1
 676 020f1f13  slli x30, x30, 32
 677 01ee0e33  add x28, x28, x30
 678 01c3b023  sd incremented header, 0(HBUF)
 679 dbcff06f  j word 22
 680 00050463  b0u x10, x0, htretry
 681 fe4ff06f  j word 162
 682 00001337  lui x6, 1
 683 00033e03  ld x28, 0(HBUF)
 684 018e5e93  srli x29, x28, 24
 685 007efe93  andi x29, x29, 7
 686 00700f13  addi x30, x0, 7
 687 81ee88e3  beq x29,x30,original reject
 688 00100f13  addi x30, x0, 1
 689 018f1f13  slli x30, x30, 24
 690 01ee0e33  add x28, x28, x30
 691 01c33023  sd incremented header, 0(HBUF)
 692 f98ff06f  j word 154
