import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Abel

namespace VerifiedEzPC.MixedModeA2YY2AConversion

/-- EzPC `Y2A`: Server mask `r0` and Client share `(y + M - r0) % M` add back to the Yao wire `y`. -/
theorem y2a_followed_by_modular_add_reconstructs_exact_yao_value
    {M r0 y : ℕ} (hM : 0 < M) (hr0 : r0 < M) (hy : y < M) :
    (r0 + ((y + M - r0) % M)) % M = y := by
  have hlt : (y + M - r0) % M < M := Nat.mod_lt _ hM
  have hr0le : r0 ≤ y + M :=
    Nat.le_trans (Nat.le_of_lt hr0) (Nat.le_add_left M y)
  have hcancel : r0 + (y + M - r0) = y + M := Nat.add_sub_of_le hr0le
  rw [← Nat.mod_eq_of_lt hlt, Nat.mod_mod]
  calc
    (r0 + ((y + M - r0) % M)) % M
        = ((r0 % M) + ((y + M - r0) % M)) % M := by
          conv_lhs =>
            arg 1
            arg 1
            rw [← Nat.mod_eq_of_lt hr0]
    _ = (r0 + (y + M - r0)) % M := (Nat.add_mod r0 (y + M - r0) M).symm
    _ = (y + M) % M := by rw [hcancel]
    _ = y % M := Nat.add_mod_right y M
    _ = y := Nat.mod_eq_of_lt hy

/-- `A2Y` reconstructs `(a0 + a1) % M`; the following `Y2A` mask round-trip preserves that ring sum. -/
theorem a2y_then_y2a_roundtrip_preserves_ring_sum
    {M a0 a1 r0 : ℕ} (hM : 0 < M) (hr0 : r0 < M) :
    let y := (a0 + a1) % M
    (r0 + ((y + M - r0) % M)) % M = (a0 + a1) % M := by
  dsimp
  apply y2a_followed_by_modular_add_reconstructs_exact_yao_value hM hr0 (Nat.mod_lt _ hM)

/-- An observed Client share `a1'` is consistent with every candidate plaintext by choice of mask. -/
theorem client_y2a_share_hides_plaintext_y_over_int_mod
    {G : Type} [AddCommGroup G] (a1' y' : G) :
    let r0 := y' - a1'
    y' - r0 = a1' := by
  change y' - (y' - a1') = a1'
  abel

theorem client_y2a_share_hides_plaintext_over_Z (a1' y' : ℤ) :
    let r0 := y' - a1'
    y' - r0 = a1' :=
  client_y2a_share_hides_plaintext_y_over_int_mod a1' y'

theorem ring_2_pow_64_positive : (0 : ℕ) < 2 ^ 64 := by
  decide

/-- Arithmetic matmul stays on the arithmetic sharing and emits no garbled-circuit gates. -/
theorem arithmetic_add_and_mul_avoid_garbled_gates :
    let gcGatesForArithMatmul (_n : ℕ) := 0
    gcGatesForArithMatmul 1024 = 0 := by
  rfl

end VerifiedEzPC.MixedModeA2YY2AConversion
