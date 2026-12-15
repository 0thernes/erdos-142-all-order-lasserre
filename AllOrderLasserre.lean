-- SPDX-License-Identifier: Apache-2.0
module
public import AllOrderLasserre.RealTrig
public import AllOrderLasserre.TrigRoot
public import AllOrderLasserre.PrimRoot
public import AllOrderLasserre.PrimeField
public import AllOrderLasserre.FrequencyDomination
public import AllOrderLasserre.LasserreModel
public import AllOrderLasserre.LagrangeOverlap
public import AllOrderLasserre.FourierExtraction
public import AllOrderLasserre.CrossingNBC
public import AllOrderLasserre.FourierBarrier

/-!
# Unconditional All-Order Lasserre / SoS Barrier for Erdős Problem #142 (Zero-Mathlib Lean 4.35.0)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington
License: Apache-2.0
Toolchain: leanprover/lean4:v4.35.0
Dependencies: NONE (100% zero-Mathlib Lean 4 Core prelude only)

Re-exports all 10 verified modules culminating in the 5 unconditional all-order Lasserre
barrier theorems for every hierarchy level `r >= 1`, odd prime `q >= 3`, progression length `k >= 3`,
dimension `n`, and interval size `N`.
-/
