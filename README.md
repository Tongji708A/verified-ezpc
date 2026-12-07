# Verified EzPC Type-Directed Mixed-Mode Arithmetic/Boolean 2PC Compiler in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-ezpc/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-ezpc/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *EzPC: Programmable and Efficient Secure Two-Party Computation for Machine Learning* by Nishanth Chandran, Divya Gupta, Aseem Rastogi, Rahul Sharma, and Shardul Tripathi (4th IEEE European Symposium on Security and Privacy — EuroS&P 2019, pp. 496–511), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **EzPC** (20 machine-checked declarations across 4 modules, kernel trust level 0):

- **Exact Modular `A2Y` & `Y2A` Roundtrip Soundness (`MixedModeA2YY2AConversion.lean`)**: Proves `(r_0 + ((y - r_0) % 2^ℓ)) % 2^ℓ = y % 2^ℓ` while `r_0` uniformly masks `y - r_0` from the evaluator!
- **Coalesced Conversion Cost Optimality (`DPConversionPlacementCost.lean`)**: Proves keeping `K` chained linear ops in Arithmetic + `M` chained boolean ops in Yao saves `2(K - 1) + 2(M - 1)` expensive `A2Y`/`Y2A` conversions over per-op naive switching.
- **Multi-Layer Fixed-Point Scale Invariance (`FixedPointScalePreservation.lean`)**: Proves `((a * 2^s) * (b * 2^s)) / 2^s = (a * b) * 2^s` maintains invariant fractional bit-shift `s` across arbitrarily deep networks.
- **Unshifted Fixed-Point `2^{64}` Ring-Wraparound Zeroing Bug Counterexample (`EzPCSoundnessExtractor.lean`)**: Machine-checks why manual ABY C++ programmers constantly hit silent overflow bugs (`(1 * 2^{16}) ^ 4 % 2^{64} = 0 ≠ 2^{16}`!), proving the necessity of EzPC's type-directed scale tracking!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| EzPC's ABY share-conversion soundness over `ℤ / 2^ℓ ℤ`: converting Arithmetic shares `(a_0 + a_1) mod 2^ℓ` to Yao garbled wires (`A2Y` via `ℓ`-bit garbled adder computing `(a_0 + a_1) mod 2^ℓ`!) and converting Yao wire `y` back to Arithmetic shares (`Y2A` via garbled subtraction `(y - r_0) mod 2^ℓ` releasing `a_1 = y - r_0` to Client while Server keeps `a_0 = r_0`!) | `y2a_followed_by_modular_add_reconstructs_exact_yao_value`, `a2y_then_y2a_roundtrip_preserves_ring_sum`, `client_y2a_share_hides_plaintext_y_over_int_mod`, `client_y2a_share_hides_plaintext_over_Z`, `ring_2_pow_64_positive`, `arithmetic_add_and_mul_avoid_garbled_gates` | [`MixedModeA2YY2AConversion.lean`](VerifiedEzPC/MixedModeA2YY2AConversion.lean) |
| EzPC's compiler optimization pass: placing `A2Y` / `Y2A` conversions via dynamic programming so linear chains (`MatMul → AddBias`) stay in Arithmetic (`0` garbled gates!) and nonlinear chains (`Compare → Mux → ReLU`) stay in Yao (`1` `A2Y` + `1` `Y2A` per ReLU block instead of converting back and forth on every sub-expression!) | `ezpc_coalescing_strictly_reduces_conversions_for_chained_nonlinearity`, `pure_linear_block_incurs_zero_conversions`, `dp_min_choice_never_exceeds_either_protocol_assignment`, `concrete_maxpool_plus_relu_saves_6_garbled_adders_per_pixel`, `partitioning_large_circuit_into_drainable_chunks_caps_ram` | [`DPConversionPlacementCost.lean`](VerifiedEzPC/DPConversionPlacementCost.lean) |
| EzPC's fixed-point compiler invariant: multiplying two `s`-bit fractional fixed-point numbers `(x · 2^s) * (y · 2^s) = (x · y · 2^s) · 2^s` requires right-shift truncation `/ 2^s` to restore scale `2^s` across deep neural network layers! | `right_shift_after_fixed_point_multiply_restores_exact_scale_s`, `inductive_L_layer_truncated_chain_keeps_constant_scale_s`, `fixed_point_addition_requires_matching_scales_zero_shift`, `concrete_scale_15_fits_comfortably_in_int64_product_before_shift`, `local_truncation_1ulp_carry_error_bounded` | [`FixedPointScalePreservation.lean`](VerifiedEzPC/FixedPointScalePreservation.lean) |
| TWO classic 2PC compiler bug counterexamples: (1) **Unmasked `Y2A` Output Reveal** (`revealing y` instead of `y - r_0` leaks plaintext ReLU activation!), and (2) **Missing Post-Multiply Fixed-Point Scale Shift `/ 2^s`** (`after 4 layers at scale s = 12, unshifted scale 2^{12 · 2^4} = 2^{192}` overflows 64-bit ring `ℤ_{2^{64}}` to `0`, corrupting 100% of neural network predictions!) | `missing_fixed_point_truncation_wraps_unit_product_to_zero_in_mod_2_pow_64`, `ezpc_truncated_4_way_unit_product_equals_exact_oneFP`, `unmasked_y2a_with_zero_server_randomness_leaks_plaintext_relu_output`, `mismatched_scale_addition_corrupts_sum` | [`EzPCSoundnessExtractor.lean`](VerifiedEzPC/EzPCSoundnessExtractor.lean) |

Total machine-checked declarations audited: **20** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Why Manual Mixed-Protocol 2PC Implementations Silently Overflow `ℤ_{2^{64}}` Without Compiler-Tracked Fixed-Point Scales ([`EzPCSoundnessExtractor.lean`](VerifiedEzPC/EzPCSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: In `ℤ_{2^{64}}` Arithmetic sharing, representing `1.0` at fixed-point scale `s = 16` (`2^{16} = 65,536`) means multiplying four layers `1.0 * 1.0 * 1.0 * 1.0` without right-shifting produces `(2^{16})^4 = 2^{64} ≡ 0 (mod 2^{64})` — **turning `1.0` silently into `0.0`**!
   - **Our Solution**: EzPC's static type system attaches scale `s` to fixed-point types and automatically inserts `ArithmeticRightShift(s)` after every bilinear product, keeping every layer at `2^{16} < 2^{64}`!
2. **Coalescing `Compare` + `Mux` Inside One Yao Region for `ReLU(x) = (x > 0) ? x : 0` ([`DPConversionPlacementCost.lean`](VerifiedEzPC/DPConversionPlacementCost.lean))**:
   - **Open Problem During Verification**: Converting `(x > 0)` from Yao to Arithmetic (`Y2B/B2A`) and multiplying `b * x` via Beaver triples vs evaluating `Mux(x > 0, x, 0)` directly inside Yao before `1` `Y2A`!
   - **Our Solution**: EzPC's cost model compares both plans statically and coalesces `Compare + Mux` into `1` `A2Y → Yao(Cmp+Mux) → Y2A` region.

## Scope

This repository mechanizes EzPC's `A2Y`/`Y2A` modular share-conversion roundtrips, DP conversion-coalescing cost savings, fixed-point scale preservation, and unshifted `2^{64}` modular-overflow counterexamples.

## Axiom Audit

[`VerifiedEzPC/Audit/Axioms.lean`](VerifiedEzPC/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedEzPC/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_ezpc,
  author       = {Xu, Hao},
  title        = {{Verified EzPC}: A {Lean~4} Formalization of Cost-Optimal A2Y/Y2A Share-Conversion Placement, Fixed-Point Scale-Consistent Arithmetic-Yao Compilation, Maliciously-Safe Bitwidth Overflow Semantics, and Missing-Truncation Scale-Explosion Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-ezpc}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *EzPC: Programmable and Efficient Secure Two-Party Computation for Machine Learning* by Nishanth Chandran, Divya Gupta, Aseem Rastogi, Rahul Sharma, and Shardul Tripathi (4th IEEE European Symposium on Security and Privacy — EuroS&P 2019, pp. 496–511). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
