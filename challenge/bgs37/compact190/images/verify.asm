 826 00001fb7  lui x31, 1
 827 bf2fc983  lbu x19, sig[2978]
 828 bf3fc303  lbu x6, sig[2979]
 829 00831313  slli x6, x6, 8
 830 0069e9b3  or x19, x19, x6
 831 bf4fc303  lbu x6, sig[2980]
 832 01031313  slli x6, x6, 16
 833 0069e9b3  or x19, x19, x6
 834 0079d993  srli x19, x19, 7
 835 0001deb7  lui x29, 29
 836 6d0e8e93  addi x29, x29, 1744
 837 1fd9fe63  b7u x19, x29, fail
 838 be7fc683  lbu x13, sig[2967]
 839 be8fc303  lbu x6, sig[2968]
 840 00831313  slli x6, x6, 8
 841 0066e6b3  or x13, x13, x6
 842 be9fc303  lbu x6, sig[2969]
 843 01031313  slli x6, x6, 16
 844 0066e6b3  or x13, x13, x6
 845 02d69693  slli x13, x13, 45
 846 02d6d693  srli x13, x13, 45
 847 be9fc703  lbu x14, sig[2969]
 848 beafc303  lbu x6, sig[2970]
 849 00831313  slli x6, x6, 8
 850 00676733  or x14, x14, x6
 851 bebfc303  lbu x6, sig[2971]
 852 01031313  slli x6, x6, 16
 853 00676733  or x14, x14, x6
 854 00375713  srli x14, x14, 3
 855 02d71713  slli x14, x14, 45
 856 02d75713  srli x14, x14, 45
 857 bebfc783  lbu x15, sig[2971]
 858 becfc303  lbu x6, sig[2972]
 859 00831313  slli x6, x6, 8
 860 0067e7b3  or x15, x15, x6
 861 bedfc303  lbu x6, sig[2973]
 862 01031313  slli x6, x6, 16
 863 0067e7b3  or x15, x15, x6
 864 beefc303  lbu x6, sig[2974]
 865 01831313  slli x6, x6, 24
 866 0067e7b3  or x15, x15, x6
 867 0067d793  srli x15, x15, 6
 868 02d79793  slli x15, x15, 45
 869 02d7d793  srli x15, x15, 45
 870 beefc803  lbu x16, sig[2974]
 871 beffc303  lbu x6, sig[2975]
 872 00831313  slli x6, x6, 8
 873 00686833  or x16, x16, x6
 874 bf0fc303  lbu x6, sig[2976]
 875 01031313  slli x6, x6, 16
 876 00686833  or x16, x16, x6
 877 00185813  srli x16, x16, 1
 878 02d81813  slli x16, x16, 45
 879 02d85813  srli x16, x16, 45
 880 bf0fc883  lbu x17, sig[2976]
 881 bf1fc303  lbu x6, sig[2977]
 882 00831313  slli x6, x6, 8
 883 0068e8b3  or x17, x17, x6
 884 bf2fc303  lbu x6, sig[2978]
 885 01031313  slli x6, x6, 16
 886 0068e8b3  or x17, x17, x6
 887 0048d893  srli x17, x17, 4
 888 02d89893  slli x17, x17, 45
 889 02d8d893  srli x17, x17, 45
 890 00600e93  addi x29, x0, 6
 891 03d9f3b3  remu x7, x19, x29
 892 03d9d9b3  divu x19, x19, x29
 893 01339393  slli x7, x7, 19
 894 0078e8b3  or x17, x17, x7
 895 0079f393  andi x7, x19, 7
 896 0039d993  srli x19, x19, 3
 897 01339393  slli x7, x7, 19
 898 00786833  or x16, x16, x7
 899 00900e93  addi x29, x0, 9
 900 03d9f3b3  remu x7, x19, x29
 901 03d9d9b3  divu x19, x19, x29
 902 01339393  slli x7, x7, 19
 903 0077e7b3  or x15, x15, x7
 904 00900e93  addi x29, x0, 9
 905 03d9f3b3  remu x7, x19, x29
 906 03d9d9b3  divu x19, x19, x29
 907 01339393  slli x7, x7, 19
 908 00776733  or x14, x14, x7
 909 01399393  slli x7, x19, 19
 910 0076e6b3  or x13, x13, x7
 911 00068313  addi x6, x13, 0
 912 be6f83a3  sb x6, sig[2967]
 913 0086d313  srli x6, x13, 8
 914 be6f8423  sb x6, sig[2968]
 915 0106d313  srli x6, x13, 16
 916 be6f84a3  sb x6, sig[2969]
 917 0186d313  srli x6, x13, 24
 918 00337313  andi x6, x6, 3
 919 00070393  addi x7, x14, 0
 920 03f3f393  andi x7, x7, 63
 921 00239393  slli x7, x7, 2
 922 00736333  or x6, x6, x7
 923 be6f8523  sb x6, sig[2970]
 924 00675313  srli x6, x14, 6
 925 be6f85a3  sb x6, sig[2971]
 926 00e75313  srli x6, x14, 14
 927 be6f8623  sb x6, sig[2972]
 928 01675313  srli x6, x14, 22
 929 00137313  andi x6, x6, 1
 930 00078393  addi x7, x15, 0
 931 07f3f393  andi x7, x7, 127
 932 00139393  slli x7, x7, 1
 933 00736333  or x6, x6, x7
 934 be6f86a3  sb x6, sig[2973]
 935 0077d313  srli x6, x15, 7
 936 be6f8723  sb x6, sig[2974]
 937 00f7d313  srli x6, x15, 15
 938 be6f87a3  sb x6, sig[2975]
 939 00080313  addi x6, x16, 0
 940 be6f8823  sb x6, sig[2976]
 941 00885313  srli x6, x16, 8
 942 be6f88a3  sb x6, sig[2977]
 943 01085313  srli x6, x16, 16
 944 be6f8923  sb x6, sig[2978]
 945 00088313  addi x6, x17, 0
 946 be6f89a3  sb x6, sig[2979]
 947 0088d313  srli x6, x17, 8
 948 be6f8a23  sb x6, sig[2980]
 949 0108d313  srli x6, x17, 16
 950 be6f8aa3  sb x6, sig[2981]
 951 00000313  addi x6, x0, 0
 952 00000393  addi x7, x0, 0
 953 00000693  addi x13, x0, 0
 954 00000713  addi x14, x0, 0
 955 00000793  addi x15, x0, 0
 956 00000813  addi x16, x0, 0
 957 00000893  addi x17, x0, 0
 958 00000993  addi x19, x0, 0
 959 00000e93  addi x29, x0, 0
 960 00000f93  addi x31, x0, 0
 961 000010b7  lui x1, 1
 962 00408093  addi x1, x1, 4
 963 dcdff06f  enter original padding gate with link x1=0x1004
 964 00100293  addi x5, x0, 1
 965 00100513  addi x10, x0, 1
 966 00000073  HALT reject
