 546 00001fb7  lui x31, 1
 547 e1bfca03  lbu x20, sig[3531]
 548 003a7a13  andi x20, x20, 3
 549 00000993  addi x19, x0, 0
 550 e1bfc683  lbu x13, sig[3531]
 551 e1cfc303  lbu x6, sig[3532]
 552 00831313  slli x6, x6, 8
 553 0066e6b3  or x13, x13, x6
 554 e1dfc303  lbu x6, sig[3533]
 555 01031313  slli x6, x6, 16
 556 0066e6b3  or x13, x13, x6
 557 e1efc303  lbu x6, sig[3534]
 558 01831313  slli x6, x6, 24
 559 0066e6b3  or x13, x13, x6
 560 0026d693  srli x13, x13, 2
 561 0146d393  srli x7, x13, 20
 562 01100e93  addi x29, x0, 17
 563 21d3f663  b7u x7, x29, fail
 564 007989b3  add x19, x19, x7
 565 02c69693  slli x13, x13, 44
 566 02c6d693  srli x13, x13, 44
 567 e1ffc703  lbu x14, sig[3535]
 568 e20fc303  lbu x6, sig[3536]
 569 00831313  slli x6, x6, 8
 570 00676733  or x14, x14, x6
 571 e21fc303  lbu x6, sig[3537]
 572 01031313  slli x6, x6, 16
 573 00676733  or x14, x14, x6
 574 01475393  srli x7, x14, 20
 575 00d00e93  addi x29, x0, 13
 576 1dd3fc63  b7u x7, x29, fail
 577 03d989b3  mul x19, x19, x29
 578 007989b3  add x19, x19, x7
 579 02c71713  slli x14, x14, 44
 580 02c75713  srli x14, x14, 44
 581 e22fc783  lbu x15, sig[3538]
 582 e23fc303  lbu x6, sig[3539]
 583 00831313  slli x6, x6, 8
 584 0067e7b3  or x15, x15, x6
 585 e24fc303  lbu x6, sig[3540]
 586 01031313  slli x6, x6, 16
 587 0067e7b3  or x15, x15, x6
 588 0147d393  srli x7, x15, 20
 589 00c00e93  addi x29, x0, 12
 590 1bd3f063  b7u x7, x29, fail
 591 03d989b3  mul x19, x19, x29
 592 007989b3  add x19, x19, x7
 593 02c79793  slli x15, x15, 44
 594 02c7d793  srli x15, x15, 44
 595 e25fc803  lbu x16, sig[3541]
 596 e26fc303  lbu x6, sig[3542]
 597 00831313  slli x6, x6, 8
 598 00686833  or x16, x16, x6
 599 e27fc303  lbu x6, sig[3543]
 600 01031313  slli x6, x6, 16
 601 00686833  or x16, x16, x6
 602 01485393  srli x7, x16, 20
 603 00c00e93  addi x29, x0, 12
 604 17d3f463  b7u x7, x29, fail
 605 03d989b3  mul x19, x19, x29
 606 007989b3  add x19, x19, x7
 607 02c81813  slli x16, x16, 44
 608 02c85813  srli x16, x16, 44
 609 e28fc883  lbu x17, sig[3544]
 610 e29fc303  lbu x6, sig[3545]
 611 00831313  slli x6, x6, 8
 612 0068e8b3  or x17, x17, x6
 613 e2afc303  lbu x6, sig[3546]
 614 01031313  slli x6, x6, 16
 615 0068e8b3  or x17, x17, x6
 616 0148d393  srli x7, x17, 20
 617 00c00e93  addi x29, x0, 12
 618 13d3f863  b7u x7, x29, fail
 619 03d989b3  mul x19, x19, x29
 620 007989b3  add x19, x19, x7
 621 02c89893  slli x17, x17, 44
 622 02c8d893  srli x17, x17, 44
 623 e2bfc903  lbu x18, sig[3547]
 624 e2cfc303  lbu x6, sig[3548]
 625 00831313  slli x6, x6, 8
 626 00696933  or x18, x18, x6
 627 e2dfc303  lbu x6, sig[3549]
 628 01031313  slli x6, x6, 16
 629 00696933  or x18, x18, x6
 630 01495393  srli x7, x18, 20
 631 00a00e93  addi x29, x0, 10
 632 0fd3fc63  b7u x7, x29, fail
 633 03d989b3  mul x19, x19, x29
 634 007989b3  add x19, x19, x7
 635 02c91913  slli x18, x18, 44
 636 02c95913  srli x18, x18, 44
 637 000a0313  addi x6, x20, 0
 638 00337313  andi x6, x6, 3
 639 00098393  addi x7, x19, 0
 640 03f3f393  andi x7, x7, 63
 641 00239393  slli x7, x7, 2
 642 00736333  or x6, x6, x7
 643 e06f8da3  sb x6, sig[3531]
 644 0069d313  srli x6, x19, 6
 645 e06f8e23  sb x6, sig[3532]
 646 00e9d313  srli x6, x19, 14
 647 e06f8ea3  sb x6, sig[3533]
 648 00068313  addi x6, x13, 0
 649 e06f8f23  sb x6, sig[3534]
 650 0086d313  srli x6, x13, 8
 651 e06f8fa3  sb x6, sig[3535]
 652 0106d313  srli x6, x13, 16
 653 00f37313  andi x6, x6, 15
 654 00070393  addi x7, x14, 0
 655 00f3f393  andi x7, x7, 15
 656 00439393  slli x7, x7, 4
 657 00736333  or x6, x6, x7
 658 e26f8023  sb x6, sig[3536]
 659 00475313  srli x6, x14, 4
 660 e26f80a3  sb x6, sig[3537]
 661 00c75313  srli x6, x14, 12
 662 e26f8123  sb x6, sig[3538]
 663 00078313  addi x6, x15, 0
 664 e26f81a3  sb x6, sig[3539]
 665 0087d313  srli x6, x15, 8
 666 e26f8223  sb x6, sig[3540]
 667 0107d313  srli x6, x15, 16
 668 00f37313  andi x6, x6, 15
 669 00080393  addi x7, x16, 0
 670 00f3f393  andi x7, x7, 15
 671 00439393  slli x7, x7, 4
 672 00736333  or x6, x6, x7
 673 e26f82a3  sb x6, sig[3541]
 674 00485313  srli x6, x16, 4
 675 e26f8323  sb x6, sig[3542]
 676 00c85313  srli x6, x16, 12
 677 e26f83a3  sb x6, sig[3543]
 678 00088313  addi x6, x17, 0
 679 e26f8423  sb x6, sig[3544]
 680 0088d313  srli x6, x17, 8
 681 e26f84a3  sb x6, sig[3545]
 682 0108d313  srli x6, x17, 16
 683 00f37313  andi x6, x6, 15
 684 00090393  addi x7, x18, 0
 685 00f3f393  andi x7, x7, 15
 686 00439393  slli x7, x7, 4
 687 00736333  or x6, x6, x7
 688 e26f8523  sb x6, sig[3546]
 689 00495313  srli x6, x18, 4
 690 e26f85a3  sb x6, sig[3547]
 691 00c95313  srli x6, x18, 12
 692 e26f8623  sb x6, sig[3548]
 693 00000073  HALT success
 694 00100293  addi x5, x0, 1
 695 00100513  addi x10, x0, 1
 696 00000073  HALT reject
