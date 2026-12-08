prelude
import Init.Data.Nat.Basic
namespace PackedSignerFuel
def ORACLE_QUERY_RISCV_CYCLES : Nat := 130

def C_SIGN_R : Nat := 40 + 2 * ORACLE_QUERY_RISCV_CYCLES + 30

def C_POW_ITER : Nat :=
  1 + 15 + ORACLE_QUERY_RISCV_CYCLES + 10 + 1 + 10

def C_POW_LOOP_MAX (rem : Nat) : Nat := rem * C_POW_ITER + 1

def T_POW : Nat := 41026688

def C_POW_MAX : Nat := 10 + C_POW_LOOP_MAX T_POW

def C_FORS_BASE_MAX : Nat :=
  1 + 30 + ORACLE_QUERY_RISCV_CYCLES + 35 +
  ORACLE_QUERY_RISCV_CYCLES + 25 + ORACLE_QUERY_RISCV_CYCLES +
  10 + 1 + 1 + 1 + 15 +
  30 + ORACLE_QUERY_RISCV_CYCLES + 10 + 1

def C_FORS_REC_MAX : Nat :=
  1 + 15 + 15 + 10 +
  1 + 10 + 1 + 10 +
  30 + ORACLE_QUERY_RISCV_CYCLES + 15 + 1

def C_FORS_MAX : Nat → Nat
  | 0 => C_FORS_BASE_MAX
  | h + 1 => 2 * C_FORS_MAX h + C_FORS_REC_MAX

def C_FORS_ITER : Nat :=
  1 + 2 + max 10 10 + 20 +
    C_FORS_MAX 13 + 15 + (7 * 240 + 2) + 10

def C_FORS_LOOP_MAX (rem : Nat) : Nat := rem * C_FORS_ITER + 1

def C_HALT_FAIL : Nat := 10 + 1

def C_SIGN_PRE_MAX : Nat :=
  C_SIGN_R + C_POW_MAX +
    (10 + (7 * 20 + 2) + 25 +
      C_FORS_LOOP_MAX 8 +
      15 + (7 * 16 + 2) + 20 +
      3 * ORACLE_QUERY_RISCV_CYCLES + 15) + C_HALT_FAIL

def C_GRIND_ITER_MAX : Nat :=
  1 + 10 + ORACLE_QUERY_RISCV_CYCLES + 10 + 1 +
  10 + 1 + 10 + 70 + 1 + 70 + 1 + 1 +
  10 + 1

def C_GRIND_EXIT : Nat := 1 + 10 + 1

def C_WOTS_GRIND_LOOP_MAX (rem : Nat) : Nat := rem * C_GRIND_ITER_MAX + C_GRIND_EXIT

def T_WOTS : Nat := 7000000

def C_WOTS_GRIND_MAX : Nat := 20 + C_WOTS_GRIND_LOOP_MAX T_WOTS

def WOTS_PAIRS : Nat := 10

def WOTS_MAX_STEP : Nat := 63

def C_CHAIN_S_ITER : Nat :=
  1 + 10 + 1 + 15 + ORACLE_QUERY_RISCV_CYCLES + 15

def C_CHAIN_S_EXIT : Nat :=
  1 + 10 + 1 + 10 + 1

def C_CHAIN_S_MAX : Nat :=
  25 + 1 + 10 + 10 +
    WOTS_MAX_STEP * C_CHAIN_S_ITER + C_CHAIN_S_EXIT

def C_LEAF_PAIR_S_ITER : Nat :=
  1 + 25 + ORACLE_QUERY_RISCV_CYCLES + 15 +
  C_CHAIN_S_MAX + 15 + C_CHAIN_S_MAX + 15

def C_LEAF_S_MAX : Nat :=
  15 + 2 + 10 +
  (WOTS_PAIRS * C_LEAF_PAIR_S_ITER + 1) +
  15 + (7 * 40 + 2) + 20 +
  ORACLE_QUERY_RISCV_CYCLES * 6 + 15 + 1

def C_XMSS_S_OVERHEAD : Nat :=
  1 + 15 + 15 +
  (10 + 1 + 10 + 1 + 10) +
  25 + ORACLE_QUERY_RISCV_CYCLES + 15 + 1

def C_XMSS_S_MAX : Nat → Nat
  | 0 => 2 + C_LEAF_S_MAX
  | h + 1 => 2 * C_XMSS_S_MAX h + C_XMSS_S_OVERHEAD

def S_HT_LAYER_POST (hp : Nat) : Nat :=
  10 + (7 * 3 + 2) +
  10 + (7 * 320 + 2) +
  10 + (7 * (16 * hp) + 2) +
  10

def C_HT_LAYER_MAX (hp : Nat) : Nat :=
  5 + 20 + C_WOTS_GRIND_MAX + 1 +
  10 + C_XMSS_S_MAX hp + S_HT_LAYER_POST hp

def C_HT_SIGN_MAX : Nat :=
  C_HT_LAYER_MAX 9 + C_HT_LAYER_MAX 9 + C_HT_LAYER_MAX 9 +
  C_HT_LAYER_MAX 8 + C_HT_LAYER_MAX 8 + 4

def C_SIGN_TOTAL : Nat := C_SIGN_PRE_MAX + C_HT_SIGN_MAX

#reduce C_SIGN_TOTAL
theorem sign_with_encoder_lt : C_SIGN_TOTAL + 55291 < 2^36 := by decide
end PackedSignerFuel
#print axioms PackedSignerFuel.sign_with_encoder_lt
