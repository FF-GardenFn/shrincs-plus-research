 442 00001fb7  lui x31, 1
 443 e1bfca03  lbu x20, sig[3531]
 444 003a7a13  andi x20, x20, 3
 445 e1bfc983  lbu x19, sig[3531]
 446 e1cfc303  lbu x6, sig[3532]
 447 00831313  slli x6, x6, 8
 448 0069e9b3  or x19, x19, x6
 449 e1dfc303  lbu x6, sig[3533]
 450 01031313  slli x6, x6, 16
 451 0069e9b3  or x19, x19, x6
 452 0029d993  srli x19, x19, 2
 453 003a4eb7  lui x29, 932
 454 580e8e93  addi x29, x29, 1408
 455 37d9fe63  b7u x19, x29, fail
 456 e1efc683  lbu x13, sig[3534]
 457 e1ffc303  lbu x6, sig[3535]
 458 00831313  slli x6, x6, 8
 459 0066e6b3  or x13, x13, x6
 460 e20fc303  lbu x6, sig[3536]
 461 01031313  slli x6, x6, 16
 462 0066e6b3  or x13, x13, x6
 463 02c69693  slli x13, x13, 44
 464 02c6d693  srli x13, x13, 44
 465 e20fc703  lbu x14, sig[3536]
 466 e21fc303  lbu x6, sig[3537]
 467 00831313  slli x6, x6, 8
 468 00676733  or x14, x14, x6
 469 e22fc303  lbu x6, sig[3538]
 470 01031313  slli x6, x6, 16
 471 00676733  or x14, x14, x6
 472 00475713  srli x14, x14, 4
 473 e23fc783  lbu x15, sig[3539]
 474 e24fc303  lbu x6, sig[3540]
 475 00831313  slli x6, x6, 8
 476 0067e7b3  or x15, x15, x6
 477 e25fc303  lbu x6, sig[3541]
 478 01031313  slli x6, x6, 16
 479 0067e7b3  or x15, x15, x6
 480 02c79793  slli x15, x15, 44
 481 02c7d793  srli x15, x15, 44
 482 e25fc803  lbu x16, sig[3541]
 483 e26fc303  lbu x6, sig[3542]
 484 00831313  slli x6, x6, 8
 485 00686833  or x16, x16, x6
 486 e27fc303  lbu x6, sig[3543]
 487 01031313  slli x6, x6, 16
 488 00686833  or x16, x16, x6
 489 00485813  srli x16, x16, 4
 490 e28fc883  lbu x17, sig[3544]
 491 e29fc303  lbu x6, sig[3545]
 492 00831313  slli x6, x6, 8
 493 0068e8b3  or x17, x17, x6
 494 e2afc303  lbu x6, sig[3546]
 495 01031313  slli x6, x6, 16
 496 0068e8b3  or x17, x17, x6
 497 02c89893  slli x17, x17, 44
 498 02c8d893  srli x17, x17, 44
 499 e2afc903  lbu x18, sig[3546]
 500 e2bfc303  lbu x6, sig[3547]
 501 00831313  slli x6, x6, 8
 502 00696933  or x18, x18, x6
 503 e2cfc303  lbu x6, sig[3548]
 504 01031313  slli x6, x6, 16
 505 00696933  or x18, x18, x6
 506 00495913  srli x18, x18, 4
 507 00000393  addi x7, x0, 0
 508 0036ee37  lui x28, 878
 509 800e0e13  addi x28, x28, -2048
 510 01c9e663  b6u x19, x28, digit0_bit4
 511 41c989b3  sub x19, x19, x28
 512 01038393  addi x7, x7, 16
 513 001b7e37  lui x28, 439
 514 c00e0e13  addi x28, x28, -1024
 515 01c9e663  b6u x19, x28, digit0_bit3
 516 41c989b3  sub x19, x19, x28
 517 00838393  addi x7, x7, 8
 518 000dbe37  lui x28, 219
 519 600e0e13  addi x28, x28, 1536
 520 01c9e663  b6u x19, x28, digit0_bit2
 521 41c989b3  sub x19, x19, x28
 522 00438393  addi x7, x7, 4
 523 0006ee37  lui x28, 110
 524 b00e0e13  addi x28, x28, -1280
 525 01c9e663  b6u x19, x28, digit0_bit1
 526 41c989b3  sub x19, x19, x28
 527 00238393  addi x7, x7, 2
 528 00037e37  lui x28, 55
 529 d80e0e13  addi x28, x28, -640
 530 01c9e663  b6u x19, x28, digit0_bit0
 531 41c989b3  sub x19, x19, x28
 532 00138393  addi x7, x7, 1
 533 01439393  slli x7, x7, 20
 534 0076e6b3  or x13, x13, x7
 535 00000393  addi x7, x0, 0
 536 00022e37  lui x28, 34
 537 c00e0e13  addi x28, x28, -1024
 538 01c9e663  b6u x19, x28, digit1_bit3
 539 41c989b3  sub x19, x19, x28
 540 00838393  addi x7, x7, 8
 541 00011e37  lui x28, 17
 542 e00e0e13  addi x28, x28, -512
 543 01c9e663  b6u x19, x28, digit1_bit2
 544 41c989b3  sub x19, x19, x28
 545 00438393  addi x7, x7, 4
 546 00008e37  lui x28, 8
 547 700e0e13  addi x28, x28, 1792
 548 01c9e663  b6u x19, x28, digit1_bit1
 549 41c989b3  sub x19, x19, x28
 550 00238393  addi x7, x7, 2
 551 00004e37  lui x28, 4
 552 380e0e13  addi x28, x28, 896
 553 01c9e663  b6u x19, x28, digit1_bit0
 554 41c989b3  sub x19, x19, x28
 555 00138393  addi x7, x7, 1
 556 01439393  slli x7, x7, 20
 557 00776733  or x14, x14, x7
 558 00000393  addi x7, x0, 0
 559 00003e37  lui x28, 3
 560 d00e0e13  addi x28, x28, -768
 561 01c9e663  b6u x19, x28, digit2_bit3
 562 41c989b3  sub x19, x19, x28
 563 00838393  addi x7, x7, 8
 564 00001e37  lui x28, 1
 565 680e0e13  addi x28, x28, 1664
 566 01c9e663  b6u x19, x28, digit2_bit2
 567 41c989b3  sub x19, x19, x28
 568 00438393  addi x7, x7, 4
 569 00001e37  lui x28, 1
 570 b40e0e13  addi x28, x28, -1216
 571 01c9e663  b6u x19, x28, digit2_bit1
 572 41c989b3  sub x19, x19, x28
 573 00238393  addi x7, x7, 2
 574 5a000e13  addi x28, x0, 1440
 575 01c9e663  b6u x19, x28, digit2_bit0
 576 41c989b3  sub x19, x19, x28
 577 00138393  addi x7, x7, 1
 578 01439393  slli x7, x7, 20
 579 0077e7b3  or x15, x15, x7
 580 00000393  addi x7, x0, 0
 581 3c000e13  addi x28, x0, 960
 582 01c9e663  b6u x19, x28, digit3_bit3
 583 41c989b3  sub x19, x19, x28
 584 00838393  addi x7, x7, 8
 585 1e000e13  addi x28, x0, 480
 586 01c9e663  b6u x19, x28, digit3_bit2
 587 41c989b3  sub x19, x19, x28
 588 00438393  addi x7, x7, 4
 589 0f000e13  addi x28, x0, 240
 590 01c9e663  b6u x19, x28, digit3_bit1
 591 41c989b3  sub x19, x19, x28
 592 00238393  addi x7, x7, 2
 593 07800e13  addi x28, x0, 120
 594 01c9e663  b6u x19, x28, digit3_bit0
 595 41c989b3  sub x19, x19, x28
 596 00138393  addi x7, x7, 1
 597 01439393  slli x7, x7, 20
 598 00786833  or x16, x16, x7
 599 00000393  addi x7, x0, 0
 600 05000e13  addi x28, x0, 80
 601 01c9e663  b6u x19, x28, digit4_bit3
 602 41c989b3  sub x19, x19, x28
 603 00838393  addi x7, x7, 8
 604 02800e13  addi x28, x0, 40
 605 01c9e663  b6u x19, x28, digit4_bit2
 606 41c989b3  sub x19, x19, x28
 607 00438393  addi x7, x7, 4
 608 01400e13  addi x28, x0, 20
 609 01c9e663  b6u x19, x28, digit4_bit1
 610 41c989b3  sub x19, x19, x28
 611 00238393  addi x7, x7, 2
 612 00a00e13  addi x28, x0, 10
 613 01c9e663  b6u x19, x28, digit4_bit0
 614 41c989b3  sub x19, x19, x28
 615 00138393  addi x7, x7, 1
 616 01439393  slli x7, x7, 20
 617 0078e8b3  or x17, x17, x7
 618 01499393  slli x7, x19, 20
 619 00796933  or x18, x18, x7
 620 000a0313  addi x6, x20, 0
 621 00337313  andi x6, x6, 3
 622 00068393  addi x7, x13, 0
 623 03f3f393  andi x7, x7, 63
 624 00239393  slli x7, x7, 2
 625 00736333  or x6, x6, x7
 626 e06f8da3  sb x6, sig[3531]
 627 0066d313  srli x6, x13, 6
 628 e06f8e23  sb x6, sig[3532]
 629 00e6d313  srli x6, x13, 14
 630 e06f8ea3  sb x6, sig[3533]
 631 0166d313  srli x6, x13, 22
 632 e06f8f23  sb x6, sig[3534]
 633 00070313  addi x6, x14, 0
 634 e06f8fa3  sb x6, sig[3535]
 635 00875313  srli x6, x14, 8
 636 e26f8023  sb x6, sig[3536]
 637 01075313  srli x6, x14, 16
 638 e26f80a3  sb x6, sig[3537]
 639 00078313  addi x6, x15, 0
 640 e26f8123  sb x6, sig[3538]
 641 0087d313  srli x6, x15, 8
 642 e26f81a3  sb x6, sig[3539]
 643 0107d313  srli x6, x15, 16
 644 e26f8223  sb x6, sig[3540]
 645 00080313  addi x6, x16, 0
 646 e26f82a3  sb x6, sig[3541]
 647 00885313  srli x6, x16, 8
 648 e26f8323  sb x6, sig[3542]
 649 01085313  srli x6, x16, 16
 650 e26f83a3  sb x6, sig[3543]
 651 00088313  addi x6, x17, 0
 652 e26f8423  sb x6, sig[3544]
 653 0088d313  srli x6, x17, 8
 654 e26f84a3  sb x6, sig[3545]
 655 0108d313  srli x6, x17, 16
 656 e26f8523  sb x6, sig[3546]
 657 00090313  addi x6, x18, 0
 658 e26f85a3  sb x6, sig[3547]
 659 00895313  srli x6, x18, 8
 660 e26f8623  sb x6, sig[3548]
 661 01095313  srli x6, x18, 16
 662 e26f86a3  sb x6, sig[3549]
 663 00000313  addi x6, x0, 0
 664 00000393  addi x7, x0, 0
 665 00000693  addi x13, x0, 0
 666 00000713  addi x14, x0, 0
 667 00000793  addi x15, x0, 0
 668 00000813  addi x16, x0, 0
 669 00000893  addi x17, x0, 0
 670 00000913  addi x18, x0, 0
 671 00000993  addi x19, x0, 0
 672 00000a13  addi x20, x0, 0
 673 00000e13  addi x28, x0, 0
 674 00000e93  addi x29, x0, 0
 675 00000f93  addi x31, x0, 0
 676 000012b7  replay original word 0
 677 d70ff06f  j original word 1
 678 00100293  addi x5, x0, 1
 679 00100513  addi x10, x0, 1
 680 00000073  HALT reject
