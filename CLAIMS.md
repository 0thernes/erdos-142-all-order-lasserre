# CLAIMS.md — Structured Claim Ledger

| ID | Mathematical Claim | Verification Level | Exact Evidence Artifact |
|---|---|---|---|
| C1 | Unconditional all-order group Lasserre barrier on injective `V ⊆ F_q^n` (`∀ r ≥ 1, prime q ≥ 3, n`) | Lean 4.35.0 Kernel (6 kernels, zero Mathlib) | `Solution.lean` (`solve_1_group_all_order`), `six_kernel_receipt.json` |
| C2 | Literal Erdős #142 interval hypergraph `H_k(N)` linear barrier (`∀ r ≥ 1, k ≥ 3, N`) | Lean 4.35.0 Kernel (6 kernels) | `Solution.lean` (`solve_2_interval_all_order`) |
| C3 | Cap-set hypergraph `F_3^n` linear barrier (`∀ r ≥ 1, n`) | Lean 4.35.0 Kernel (6 kernels) | `Solution.lean` (`solve_3_capset_all_order`) |
| C4 | Localizing 3-AP edge-constraint order-`r` PSD barrier with density `c_sharp(r+2)` | Lean 4.35.0 Kernel (6 kernels) | `Solution.lean` (`solve_4_localizing_all_order`) |
| C5 | Exact constants: `c_sharp 1 = 9/64`, `c_sharp 2 > 10^-26 > 10^36 c_base 2`, `c_sharp 3 > 10^-48 > 10^61 c_base 3`, `∀ r ≥ 1, c_sharp r > 0` | Lean 4.35.0 Kernel (6 kernels) + Exact Python Oracle | `Solution.lean` (`solve_5_sharpened_constants`), `verify_all_order_lasserre.py` |
| C6 | Non-vacuity of predicates & rejection of bogus witnesses (all-ones on 3-AP, zero functional) | Lean 4.35.0 Kernel (6 kernels) | `AdversarialTests.lean` (6 tests) |
| C7 | Exact-rational comparison table for `r = 4, 5` and exact `F_3^2` order-2 rank-46/46 `LDL^T` PD witness | Zero-Float Exact Rational Python | `verify_all_order_lasserre.py` |
