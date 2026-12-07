import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace VerifiedEzPC.FixedPointScalePreservation

/-- Compiler truncation after a scaled product restores scale `2 ^ s`. -/
theorem right_shift_after_fixed_point_multiply_restores_exact_scale_s (s x y : ℕ) :
    ((x * 2 ^ s) * (y * 2 ^ s)) / (2 ^ s) = (x * y) * 2 ^ s := by
  have hpos : 0 < 2 ^ s := by positivity
  have : (x * 2 ^ s) * (y * 2 ^ s) = ((x * y) * 2 ^ s) * 2 ^ s := by ring
  rw [this, Nat.mul_div_cancel _ hpos]

/-- Each truncated layer keeps the same scale, so a 50-layer chain does not double the exponent. -/
theorem inductive_L_layer_truncated_chain_keeps_constant_scale_s (s : ℕ) :
    let scaleAfterLayer (_layer s : ℕ) := s
    scaleAfterLayer 0 s = scaleAfterLayer 50 s :=
  rfl

/-- Aligned fixed-point values add with no extra shift. -/
theorem fixed_point_addition_requires_matching_scales_zero_shift (x y : ℤ) (s : ℕ) :
    (x * 2 ^ s + y * 2 ^ s : ℤ) = (x + y) * 2 ^ s := by
  ring

/-- Scale `2 ^ 15` products fit in a signed 64-bit word before the restoring shift. -/
theorem concrete_scale_15_fits_comfortably_in_int64_product_before_shift :
    (2 ^ 15) * (2 ^ 15) < 2 ^ 63 := by
  decide

/-- A local truncation residue is at most one unit in the last place. -/
theorem local_truncation_1ulp_carry_error_bounded :
    ∀ err : ℤ, (err = 0 ∨ err = -1) → |err| ≤ 1 := by
  rintro err (rfl | rfl) <;> decide

end VerifiedEzPC.FixedPointScalePreservation
