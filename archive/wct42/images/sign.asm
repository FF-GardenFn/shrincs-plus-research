 614 00001fb7  lui x31, 1
 615 dbafca03  lbu x20, sig[3434]
 616 00fa7a13  andi x20, x20, 15
 617 00000993  addi x19, x0, 0
 618 dbafc683  lbu x13, sig[3434]
 619 dbbfc303  lbu x6, sig[3435]
 620 00831313  slli x6, x6, 8
 621 0066e6b3  or x13, x13, x6
 622 dbcfc303  lbu x6, sig[3436]
 623 01031313  slli x6, x6, 16
 624 0066e6b3  or x13, x13, x6
 625 dbdfc303  lbu x6, sig[3437]
 626 01831313  slli x6, x6, 24
 627 0066e6b3  or x13, x13, x6
 628 0046d693  srli x13, x13, 4
 629 0146d393  srli x7, x13, 20
 630 02f00e93  addi x29, x0, 47
 631 21d3f663  b7u x7, x29, fail
 632 007989b3  add x19, x19, x7
 633 02c69693  slli x13, x13, 44
 634 02c6d693  srli x13, x13, 44
 635 dbefc703  lbu x14, sig[3438]
 636 dbffc303  lbu x6, sig[3439]
 637 00831313  slli x6, x6, 8
 638 00676733  or x14, x14, x6
 639 dc0fc303  lbu x6, sig[3440]
 640 01031313  slli x6, x6, 16
 641 00676733  or x14, x14, x6
 642 01475393  srli x7, x14, 20
 643 00800e93  addi x29, x0, 8
 644 1dd3fc63  b7u x7, x29, fail
 645 03d989b3  mul x19, x19, x29
 646 007989b3  add x19, x19, x7
 647 02c71713  slli x14, x14, 44
 648 02c75713  srli x14, x14, 44
 649 dc1fc783  lbu x15, sig[3441]
 650 dc2fc303  lbu x6, sig[3442]
 651 00831313  slli x6, x6, 8
 652 0067e7b3  or x15, x15, x6
 653 dc3fc303  lbu x6, sig[3443]
 654 01031313  slli x6, x6, 16
 655 0067e7b3  or x15, x15, x6
 656 0147d393  srli x7, x15, 20
 657 00800e93  addi x29, x0, 8
 658 1bd3f063  b7u x7, x29, fail
 659 03d989b3  mul x19, x19, x29
 660 007989b3  add x19, x19, x7
 661 02c79793  slli x15, x15, 44
 662 02c7d793  srli x15, x15, 44
 663 dc4fc803  lbu x16, sig[3444]
 664 dc5fc303  lbu x6, sig[3445]
 665 00831313  slli x6, x6, 8
 666 00686833  or x16, x16, x6
 667 dc6fc303  lbu x6, sig[3446]
 668 01031313  slli x6, x6, 16
 669 00686833  or x16, x16, x6
 670 01485393  srli x7, x16, 20
 671 00700e93  addi x29, x0, 7
 672 17d3f463  b7u x7, x29, fail
 673 03d989b3  mul x19, x19, x29
 674 007989b3  add x19, x19, x7
 675 02c81813  slli x16, x16, 44
 676 02c85813  srli x16, x16, 44
 677 dc7fc883  lbu x17, sig[3447]
 678 dc8fc303  lbu x6, sig[3448]
 679 00831313  slli x6, x6, 8
 680 0068e8b3  or x17, x17, x6
 681 dc9fc303  lbu x6, sig[3449]
 682 01031313  slli x6, x6, 16
 683 0068e8b3  or x17, x17, x6
 684 0148d393  srli x7, x17, 20
 685 00700e93  addi x29, x0, 7
 686 13d3f863  b7u x7, x29, fail
 687 03d989b3  mul x19, x19, x29
 688 007989b3  add x19, x19, x7
 689 02c89893  slli x17, x17, 44
 690 02c8d893  srli x17, x17, 44
 691 dcafc903  lbu x18, sig[3450]
 692 dcbfc303  lbu x6, sig[3451]
 693 00831313  slli x6, x6, 8
 694 00696933  or x18, x18, x6
 695 dccfc303  lbu x6, sig[3452]
 696 01031313  slli x6, x6, 16
 697 00696933  or x18, x18, x6
 698 01495393  srli x7, x18, 20
 699 00700e93  addi x29, x0, 7
 700 0fd3fc63  b7u x7, x29, fail
 701 03d989b3  mul x19, x19, x29
 702 007989b3  add x19, x19, x7
 703 02c91913  slli x18, x18, 44
 704 02c95913  srli x18, x18, 44
 705 000a0313  addi x6, x20, 0
 706 00f37313  andi x6, x6, 15
 707 00098393  addi x7, x19, 0
 708 00f3f393  andi x7, x7, 15
 709 00439393  slli x7, x7, 4
 710 00736333  or x6, x6, x7
 711 da6f8d23  sb x6, sig[3434]
 712 0049d313  srli x6, x19, 4
 713 da6f8da3  sb x6, sig[3435]
 714 00c9d313  srli x6, x19, 12
 715 da6f8e23  sb x6, sig[3436]
 716 00068313  addi x6, x13, 0
 717 da6f8ea3  sb x6, sig[3437]
 718 0086d313  srli x6, x13, 8
 719 da6f8f23  sb x6, sig[3438]
 720 0106d313  srli x6, x13, 16
 721 00f37313  andi x6, x6, 15
 722 00070393  addi x7, x14, 0
 723 00f3f393  andi x7, x7, 15
 724 00439393  slli x7, x7, 4
 725 00736333  or x6, x6, x7
 726 da6f8fa3  sb x6, sig[3439]
 727 00475313  srli x6, x14, 4
 728 dc6f8023  sb x6, sig[3440]
 729 00c75313  srli x6, x14, 12
 730 dc6f80a3  sb x6, sig[3441]
 731 00078313  addi x6, x15, 0
 732 dc6f8123  sb x6, sig[3442]
 733 0087d313  srli x6, x15, 8
 734 dc6f81a3  sb x6, sig[3443]
 735 0107d313  srli x6, x15, 16
 736 00f37313  andi x6, x6, 15
 737 00080393  addi x7, x16, 0
 738 00f3f393  andi x7, x7, 15
 739 00439393  slli x7, x7, 4
 740 00736333  or x6, x6, x7
 741 dc6f8223  sb x6, sig[3444]
 742 00485313  srli x6, x16, 4
 743 dc6f82a3  sb x6, sig[3445]
 744 00c85313  srli x6, x16, 12
 745 dc6f8323  sb x6, sig[3446]
 746 00088313  addi x6, x17, 0
 747 dc6f83a3  sb x6, sig[3447]
 748 0088d313  srli x6, x17, 8
 749 dc6f8423  sb x6, sig[3448]
 750 0108d313  srli x6, x17, 16
 751 00f37313  andi x6, x6, 15
 752 00090393  addi x7, x18, 0
 753 00f3f393  andi x7, x7, 15
 754 00439393  slli x7, x7, 4
 755 00736333  or x6, x6, x7
 756 dc6f84a3  sb x6, sig[3449]
 757 00495313  srli x6, x18, 4
 758 dc6f8523  sb x6, sig[3450]
 759 00c95313  srli x6, x18, 12
 760 dc6f85a3  sb x6, sig[3451]
 761 00000073  HALT success
 762 00100293  addi x5, x0, 1
 763 00100513  addi x10, x0, 1
 764 00000073  HALT reject
