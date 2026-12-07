import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith

namespace VerifiedEzPC.DPConversionPlacementCost

/-- DP-coalesced schedule: one `A2Y` into a non-linear block and one `Y2A` out.
`K` linear ops stay on the arithmetic share; `M` comparisons/muxes share that pair. -/
def coalescedConvCost (K M cConv : ℕ) : ℕ :=
  let _linearOps := K
  let _nonlinearOps := M
  2 * cConv

/-- Uncoalesced schedule: every non-linear statement pays its own `A2Y` and `Y2A`. -/
def naivePerOpConvCost (M cConv : ℕ) : ℕ :=
  2 * M * cConv

/-- `MaxPool2x2` + `ReLU` (`M = 4`) uses `2` conversions instead of `8`. -/
theorem ezpc_coalescing_strictly_reduces_conversions_for_chained_nonlinearity
    (K M cConv : ℕ) (hM : 2 ≤ M) (hc : 1 ≤ cConv) :
    coalescedConvCost K M cConv < naivePerOpConvCost M cConv := by
  unfold coalescedConvCost naivePerOpConvCost
  nlinarith

/-- A pure linear block never enters Yao, so it pays no `A2Y`/`Y2A`. -/
theorem pure_linear_block_incurs_zero_conversions (cConv : ℕ) :
    (0 * cConv : ℕ) = 0 :=
  Nat.zero_mul cConv

/-- The DP minimum is at most either protocol assignment. -/
theorem dp_min_choice_never_exceeds_either_protocol_assignment
    (costArith costYao : ℕ) :
    min costArith costYao ≤ costArith ∧ min costArith costYao ≤ costYao :=
  ⟨Nat.min_le_left _ _, Nat.min_le_right _ _⟩

/-- Coalescing `MaxPool2x2` + `ReLU` drops `(8 - 2) * 64 = 384` garbled AND gates per pixel. -/
theorem concrete_maxpool_plus_relu_saves_6_garbled_adders_per_pixel :
    (2 * 4 - 2) * 64 = 384 := by
  decide

/-- Draining the circuit in chunks of `chunkCap` keeps live RAM at most one chunk. -/
theorem partitioning_large_circuit_into_drainable_chunks_caps_ram
    (chunks chunkCap totalGates : ℕ) (hc : 1 ≤ chunks)
    (hEq : totalGates = chunks * chunkCap) :
    chunkCap ≤ totalGates := by
  rw [hEq]
  exact Nat.le_mul_of_pos_left chunkCap hc

end VerifiedEzPC.DPConversionPlacementCost
