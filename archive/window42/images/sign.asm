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
 629 0106d393  srli x7, x13, 16
 630 2be00e93  addi x29, x0, 702
 631 23d3fc63  b7u x7, x29, bad
 632 007989b3  add x19, x19, x7
 633 03069693  slli x13, x13, 48
 634 0336d693  srli x13, x13, 51
 635 dbefc703  lbu x14, sig[3438]
 636 dbffc303  lbu x6, sig[3439]
 637 00831313  slli x6, x6, 8
 638 00676733  or x14, x14, x6
 639 dc0fc303  lbu x6, sig[3440]
 640 01031313  slli x6, x6, 16
 641 00676733  or x14, x14, x6
 642 01075393  srli x7, x14, 16
 643 09900e93  addi x29, x0, 153
 644 21d3f263  b7u x7, x29, bad
 645 03d989b3  mul x19, x19, x29
 646 007989b3  add x19, x19, x7
 647 03071713  slli x14, x14, 48
 648 03375713  srli x14, x14, 51
 649 dc1fc783  lbu x15, sig[3441]
 650 dc2fc303  lbu x6, sig[3442]
 651 00831313  slli x6, x6, 8
 652 0067e7b3  or x15, x15, x6
 653 dc3fc303  lbu x6, sig[3443]
 654 01031313  slli x6, x6, 16
 655 0067e7b3  or x15, x15, x6
 656 0107d393  srli x7, x15, 16
 657 09900e93  addi x29, x0, 153
 658 1dd3f663  b7u x7, x29, bad
 659 03d989b3  mul x19, x19, x29
 660 007989b3  add x19, x19, x7
 661 03079793  slli x15, x15, 48
 662 0337d793  srli x15, x15, 51
 663 dc4fc803  lbu x16, sig[3444]
 664 dc5fc303  lbu x6, sig[3445]
 665 00831313  slli x6, x6, 8
 666 00686833  or x16, x16, x6
 667 dc6fc303  lbu x6, sig[3446]
 668 01031313  slli x6, x6, 16
 669 00686833  or x16, x16, x6
 670 01085393  srli x7, x16, 16
 671 09900e93  addi x29, x0, 153
 672 19d3fa63  b7u x7, x29, bad
 673 03d989b3  mul x19, x19, x29
 674 007989b3  add x19, x19, x7
 675 03081813  slli x16, x16, 48
 676 03385813  srli x16, x16, 51
 677 dc7fc883  lbu x17, sig[3447]
 678 dc8fc303  lbu x6, sig[3448]
 679 00831313  slli x6, x6, 8
 680 0068e8b3  or x17, x17, x6
 681 dc9fc303  lbu x6, sig[3449]
 682 01031313  slli x6, x6, 16
 683 0068e8b3  or x17, x17, x6
 684 0108d393  srli x7, x17, 16
 685 09900e93  addi x29, x0, 153
 686 15d3fe63  b7u x7, x29, bad
 687 03d989b3  mul x19, x19, x29
 688 007989b3  add x19, x19, x7
 689 03089893  slli x17, x17, 48
 690 0338d893  srli x17, x17, 51
 691 dcafc903  lbu x18, sig[3450]
 692 dcbfc303  lbu x6, sig[3451]
 693 00831313  slli x6, x6, 8
 694 00696933  or x18, x18, x6
 695 dccfc303  lbu x6, sig[3452]
 696 01031313  slli x6, x6, 16
 697 00696933  or x18, x18, x6
 698 01095393  srli x7, x18, 16
 699 09900e93  addi x29, x0, 153
 700 13d3f263  b7u x7, x29, bad
 701 03d989b3  mul x19, x19, x29
 702 007989b3  add x19, x19, x7
 703 03091913  slli x18, x18, 48
 704 03395913  srli x18, x18, 51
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
 716 0149d313  srli x6, x19, 20
 717 da6f8ea3  sb x6, sig[3437]
 718 01c9d313  srli x6, x19, 28
 719 da6f8f23  sb x6, sig[3438]
 720 0249d313  srli x6, x19, 36
 721 da6f8fa3  sb x6, sig[3439]
 722 02c9d313  srli x6, x19, 44
 723 00337313  andi x6, x6, 3
 724 00068393  addi x7, x13, 0
 725 03f3f393  andi x7, x7, 63
 726 00239393  slli x7, x7, 2
 727 00736333  or x6, x6, x7
 728 dc6f8023  sb x6, sig[3440]
 729 0066d313  srli x6, x13, 6
 730 07f37313  andi x6, x6, 127
 731 00070393  addi x7, x14, 0
 732 0013f393  andi x7, x7, 1
 733 00739393  slli x7, x7, 7
 734 00736333  or x6, x6, x7
 735 dc6f80a3  sb x6, sig[3441]
 736 00175313  srli x6, x14, 1
 737 dc6f8123  sb x6, sig[3442]
 738 00975313  srli x6, x14, 9
 739 00f37313  andi x6, x6, 15
 740 00078393  addi x7, x15, 0
 741 00f3f393  andi x7, x7, 15
 742 00439393  slli x7, x7, 4
 743 00736333  or x6, x6, x7
 744 dc6f81a3  sb x6, sig[3443]
 745 0047d313  srli x6, x15, 4
 746 dc6f8223  sb x6, sig[3444]
 747 00c7d313  srli x6, x15, 12
 748 00137313  andi x6, x6, 1
 749 00080393  addi x7, x16, 0
 750 07f3f393  andi x7, x7, 127
 751 00139393  slli x7, x7, 1
 752 00736333  or x6, x6, x7
 753 dc6f82a3  sb x6, sig[3445]
 754 00785313  srli x6, x16, 7
 755 03f37313  andi x6, x6, 63
 756 00088393  addi x7, x17, 0
 757 0033f393  andi x7, x7, 3
 758 00639393  slli x7, x7, 6
 759 00736333  or x6, x6, x7
 760 dc6f8323  sb x6, sig[3446]
 761 0028d313  srli x6, x17, 2
 762 dc6f83a3  sb x6, sig[3447]
 763 00a8d313  srli x6, x17, 10
 764 00737313  andi x6, x6, 7
 765 00090393  addi x7, x18, 0
 766 01f3f393  andi x7, x7, 31
 767 00339393  slli x7, x7, 3
 768 00736333  or x6, x6, x7
 769 dc6f8423  sb x6, sig[3448]
 770 00595313  srli x6, x18, 5
 771 dc6f84a3  sb x6, sig[3449]
 772 00000073  HALT success
 773 00100293  addi x5, x0, 1
 774 00100513  addi x10, x0, 1
 775 00000073  HALT reject
