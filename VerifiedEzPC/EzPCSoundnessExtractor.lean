import Mathlib.Data.Int.Basic

namespace VerifiedEzPC.EzPCSoundnessExtractor

/-- Real `1.0` at scale `16` is `2 ^ 16`. Four untruncated factors are `2 ^ 64`,
which is `0` in `ℤ` modulo `2 ^ 64`. -/
theorem missing_fixed_point_truncation_wraps_unit_product_to_zero_in_mod_2_pow_64 :
    let oneFP : ℕ := 2 ^ 16
    ((oneFP * oneFP) * (oneFP * oneFP)) % (2 ^ 64) = 0 ∧ 0 ≠ oneFP := by
  decide

/-- Post-multiply division by `2 ^ 16` keeps the four-factor unit product at scale `2 ^ 16`. -/
theorem ezpc_truncated_4_way_unit_product_equals_exact_oneFP :
    ((((2 ^ 16 * 2 ^ 16) / 2 ^ 16) * 2 ^ 16 / 2 ^ 16) * 2 ^ 16 / 2 ^ 16) % (2 ^ 64) =
      2 ^ 16 := by
  decide

/-- `Y2A` with server randomness `r0 = 0` returns the plaintext activation `y`. -/
theorem unmasked_y2a_with_zero_server_randomness_leaks_plaintext_relu_output
    (y M : ℕ) (hy : y < M) : (y + M - 0) % M = y := by
  rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hy]

/-- Adding values stored at scales `2 ^ 16` and `2 ^ 8` is not their integer sum at scale `2 ^ 16`. -/
theorem mismatched_scale_addition_corrupts_sum :
    (1 * 2 ^ 16 + 1 * 2 ^ 8 : ℕ) ≠ 2 * 2 ^ 16 := by
  decide

end VerifiedEzPC.EzPCSoundnessExtractor
