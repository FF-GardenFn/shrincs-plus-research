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
 512 0049d993  srli x19, x19, 4
 513 000fceb7  lui x29, 252
 514 e40e8e93  addi x29, x29, -448
 515 21d9fc63  b7u x19, x29, fail
 516 dbdfc683  lbu x13, sig[3437]
 517 dbefc303  lbu x6, sig[3438]
 518 00831313  slli x6, x6, 8
 519 0066e6b3  or x13, x13, x6
 520 dbffc303  lbu x6, sig[3439]
 521 01031313  slli x6, x6, 16
 522 0066e6b3  or x13, x13, x6
 523 02c69693  slli x13, x13, 44
 524 02c6d693  srli x13, x13, 44
 525 dbffc703  lbu x14, sig[3439]
 526 dc0fc303  lbu x6, sig[3440]
 527 00831313  slli x6, x6, 8
 528 00676733  or x14, x14, x6
 529 dc1fc303  lbu x6, sig[3441]
 530 01031313  slli x6, x6, 16
 531 00676733  or x14, x14, x6
 532 00475713  srli x14, x14, 4
 533 dc2fc783  lbu x15, sig[3442]
 534 dc3fc303  lbu x6, sig[3443]
 535 00831313  slli x6, x6, 8
 536 0067e7b3  or x15, x15, x6
 537 dc4fc303  lbu x6, sig[3444]
 538 01031313  slli x6, x6, 16
 539 0067e7b3  or x15, x15, x6
 540 02c79793  slli x15, x15, 44
 541 02c7d793  srli x15, x15, 44
 542 dc4fc803  lbu x16, sig[3444]
 543 dc5fc303  lbu x6, sig[3445]
 544 00831313  slli x6, x6, 8
 545 00686833  or x16, x16, x6
 546 dc6fc303  lbu x6, sig[3446]
 547 01031313  slli x6, x6, 16
 548 00686833  or x16, x16, x6
 549 00485813  srli x16, x16, 4
 550 dc7fc883  lbu x17, sig[3447]
 551 dc8fc303  lbu x6, sig[3448]
 552 00831313  slli x6, x6, 8
 553 0068e8b3  or x17, x17, x6
 554 dc9fc303  lbu x6, sig[3449]
 555 01031313  slli x6, x6, 16
 556 0068e8b3  or x17, x17, x6
 557 02c89893  slli x17, x17, 44
 558 02c8d893  srli x17, x17, 44
 559 dc9fc903  lbu x18, sig[3449]
 560 dcafc303  lbu x6, sig[3450]
 561 00831313  slli x6, x6, 8
 562 00696933  or x18, x18, x6
 563 dcbfc303  lbu x6, sig[3451]
 564 01031313  slli x6, x6, 16
 565 00696933  or x18, x18, x6
 566 00495913  srli x18, x18, 4
 567 00700e93  addi x29, x0, 7
 568 03d9f3b3  remu x7, x19, x29
 569 03d9d9b3  divu x19, x19, x29
 570 01439393  slli x7, x7, 20
 571 00796933  or x18, x18, x7
 572 00700e93  addi x29, x0, 7
 573 03d9f3b3  remu x7, x19, x29
 574 03d9d9b3  divu x19, x19, x29
 575 01439393  slli x7, x7, 20
 576 0078e8b3  or x17, x17, x7
 577 00700e93  addi x29, x0, 7
 578 03d9f3b3  remu x7, x19, x29
 579 03d9d9b3  divu x19, x19, x29
 580 01439393  slli x7, x7, 20
 581 00786833  or x16, x16, x7
 582 0079f393  andi x7, x19, 7
 583 0039d993  srli x19, x19, 3
 584 01439393  slli x7, x7, 20
 585 0077e7b3  or x15, x15, x7
 586 0079f393  andi x7, x19, 7
 587 0039d993  srli x19, x19, 3
 588 01439393  slli x7, x7, 20
 589 00776733  or x14, x14, x7
 590 01499393  slli x7, x19, 20
 591 0076e6b3  or x13, x13, x7
 592 000a0313  addi x6, x20, 0
 593 00f37313  andi x6, x6, 15
 594 00068393  addi x7, x13, 0
 595 00f3f393  andi x7, x7, 15
 596 00439393  slli x7, x7, 4
 597 00736333  or x6, x6, x7
 598 da6f8d23  sb x6, sig[3434]
 599 0046d313  srli x6, x13, 4
 600 da6f8da3  sb x6, sig[3435]
 601 00c6d313  srli x6, x13, 12
 602 da6f8e23  sb x6, sig[3436]
 603 0146d313  srli x6, x13, 20
 604 da6f8ea3  sb x6, sig[3437]
 605 00070313  addi x6, x14, 0
 606 da6f8f23  sb x6, sig[3438]
 607 00875313  srli x6, x14, 8
 608 da6f8fa3  sb x6, sig[3439]
 609 01075313  srli x6, x14, 16
 610 dc6f8023  sb x6, sig[3440]
 611 00078313  addi x6, x15, 0
 612 dc6f80a3  sb x6, sig[3441]
 613 0087d313  srli x6, x15, 8
 614 dc6f8123  sb x6, sig[3442]
 615 0107d313  srli x6, x15, 16
 616 dc6f81a3  sb x6, sig[3443]
 617 00080313  addi x6, x16, 0
 618 dc6f8223  sb x6, sig[3444]
 619 00885313  srli x6, x16, 8
 620 dc6f82a3  sb x6, sig[3445]
 621 01085313  srli x6, x16, 16
 622 dc6f8323  sb x6, sig[3446]
 623 00088313  addi x6, x17, 0
 624 dc6f83a3  sb x6, sig[3447]
 625 0088d313  srli x6, x17, 8
 626 dc6f8423  sb x6, sig[3448]
 627 0108d313  srli x6, x17, 16
 628 dc6f84a3  sb x6, sig[3449]
 629 00090313  addi x6, x18, 0
 630 dc6f8523  sb x6, sig[3450]
 631 00895313  srli x6, x18, 8
 632 dc6f85a3  sb x6, sig[3451]
 633 01095313  srli x6, x18, 16
 634 dc6f8623  sb x6, sig[3452]
 635 00000313  addi x6, x0, 0
 636 00000393  addi x7, x0, 0
 637 00000693  addi x13, x0, 0
 638 00000713  addi x14, x0, 0
 639 00000793  addi x15, x0, 0
 640 00000813  addi x16, x0, 0
 641 00000893  addi x17, x0, 0
 642 00000913  addi x18, x0, 0
 643 00000993  addi x19, x0, 0
 644 00000a13  addi x20, x0, 0
 645 00000e93  addi x29, x0, 0
 646 00000f93  addi x31, x0, 0
 647 000012b7  replay original word 0
 648 de4ff06f  j original word 1
 649 00100293  addi x5, x0, 1
 650 00100513  addi x10, x0, 1
 651 00000073  HALT reject
