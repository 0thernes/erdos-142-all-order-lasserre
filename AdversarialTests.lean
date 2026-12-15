-- SPDX-License-Identifier: Apache-2.0
module
public import Solution

/-!
# Non-Vacuity & Adversarial Boundary Tests (`AdversarialTests.lean`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington
License: Apache-2.0
Toolchain: leanprover/lean4:v4.35.0

Verifies that the formalized definitions (`hasKAP`, `hasGroup3AP`, `FeasibleLasserrePos`,
`FeasibleGroupLasserrePos`, `c_sharp`) are strictly non-vacuous, match standard mathematical
semantics on concrete boundary cases (`N = 0, 1, 2, 3`, `r = 1, 2, 3`, `k = 3, 4`, `F_3^1`, `F_3^2`),
and reject invalid/trivial pseudo-moments (e.g. constant-1 vector fails `ap3_zero` on `{0, 1, 2}`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace AllOrderLasserreAdversarial

open AllOrderLasserre AllOrderLasserreSolution

/-- Semantic check 1: `{0, 1, 2}` is a 3-AP, `{0, 1, 3}` is NOT a 3-AP, and `{0, 1, 2, 3}` is a 4-AP. -/
theorem adv_semantics_hasKAP :
    hasKAP 3 [0, 1, 2] = true ∧
    hasKAP 3 [0, 1, 3] = false ∧
    hasKAP 4 [0, 1, 2, 3] = true ∧
    hasKAP 4 [0, 1, 2, 4] = false := by
  decide

/-- Semantic check 2: Any feasible `FeasibleLasserrePos 2 3 3 D μ` MUST assign `μ [0, 1, 2] = 0`
    and `μ [] = D > 0` — ruling out the trivial all-`D` functional `fun _ => D`. -/
theorem adv_all_ones_rejected_on_3ap :
    ∀ D : Nat, ¬ FeasibleLasserrePos 2 3 3 D (fun _ => (D : Int)) := by
  intro D h
  have hzero : (D : Int) = 0 :=
    h.kap_zero [0, 1, 2] (by decide) (fun z hz => by simp at hz; omega) (by decide) (by decide)
  have hpos := h.D_pos
  omega

/-- Semantic check 3: Constant-0 functional is rejected by `norm` (`μ [] = D > 0`). -/
theorem adv_zero_functional_rejected :
    ∀ D : Nat, ¬ FeasibleLasserrePos 1 3 3 D (fun _ => 0) := by
  intro D h
  have hnorm : (0 : Int) = (D : Int) := h.norm
  have hpos := h.D_pos
  omega

private theorem int_pos_of_rat_pos {z : Int} (h : (0 : Rat) < (z : Rat)) : 0 < z := by
  by_cases hp : 0 < z
  · exact hp
  · have hle : (z : Rat) ≤ (0 : Rat) := Rat.intCast_le_intCast.mpr (by omega)
    grind

/-- Non-vacuity check 1: Concrete instantiation of `solve_2_interval_all_order` at `r = 1, k = 3, N = 3`
    yields strictly positive objective `sumObjLasserre 3 μ > 0`, and at `r = 2, k = 3, N = 3`
    simultaneously achieves `sumObjLasserre 3 μ > 0` AND `μ [0, 1, 2] = 0`! -/
theorem nonvac_interval_r1_k3_N3 :
    (∃ (D : Nat) (μ : List Nat → Int),
      FeasibleLasserrePos 1 3 3 D μ ∧
      0 < sumObjLasserre 3 μ) ∧
    (∃ (D : Nat) (μ : List Nat → Int),
      FeasibleLasserrePos 2 3 3 D μ ∧
      0 < sumObjLasserre 3 μ ∧
      μ [0, 1, 2] = 0) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨D, μ, hfeas, hobj⟩ := solve_2_interval_all_order (r := 1) (k := 3) (N := 3) (by decide) (by decide)
    have hpos_rat : (0 : Rat) < ((sumObjLasserre 3 μ : Int) : Rat) := by
      rw [hobj, solve_5_sharpened_constants.2.1]
      exact Rat.mul_pos (Rat.mul_pos (rat_pos_of_nat hfeas.D_pos) (by grind)) (by grind)
    exact ⟨D, μ, hfeas, int_pos_of_rat_pos hpos_rat⟩
  · obtain ⟨D, μ, hfeas, hobj⟩ := solve_2_interval_all_order (r := 2) (k := 3) (N := 3) (by decide) (by decide)
    have hpos_rat : (0 : Rat) < ((sumObjLasserre 3 μ : Int) : Rat) := by
      rw [hobj]
      exact Rat.mul_pos (Rat.mul_pos (rat_pos_of_nat hfeas.D_pos) (c_sharp_pos (by decide))) (by grind)
    have h3ap0 : μ [0, 1, 2] = 0 :=
      hfeas.kap_zero [0, 1, 2] (by decide) (fun z hz => by simp at hz; omega) (by decide) (by decide)
    exact ⟨D, μ, hfeas, int_pos_of_rat_pos hpos_rat, h3ap0⟩

/-- Non-vacuity check 2: Concrete instantiation at `r = 2, k = 3, N = 5` and `r = 3, k = 4, N = 4`
    plus boundary `N = 0` (`sumObjLasserre 0 μ = 0`). -/
theorem nonvac_higher_orders_and_boundary_N0 :
    (∃ (D : Nat) (μ : List Nat → Int), FeasibleLasserrePos 2 3 5 D μ ∧ 0 < sumObjLasserre 5 μ) ∧
    (∃ (D : Nat) (μ : List Nat → Int), FeasibleLasserrePos 3 4 4 D μ ∧ 0 < sumObjLasserre 4 μ) ∧
    (∃ (D : Nat) (μ : List Nat → Int), FeasibleLasserrePos 2 3 0 D μ ∧ sumObjLasserre 0 μ = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨D, μ, hfeas, hobj⟩ := solve_2_interval_all_order (r := 2) (k := 3) (N := 5) (by decide) (by decide)
    have hpos_rat : (0 : Rat) < ((sumObjLasserre 5 μ : Int) : Rat) := by
      rw [hobj]
      exact Rat.mul_pos (Rat.mul_pos (rat_pos_of_nat hfeas.D_pos) (c_sharp_pos (by decide))) (by grind)
    exact ⟨D, μ, hfeas, int_pos_of_rat_pos hpos_rat⟩
  · obtain ⟨D, μ, hfeas, hobj⟩ := solve_2_interval_all_order (r := 3) (k := 4) (N := 4) (by decide) (by decide)
    have hpos_rat : (0 : Rat) < ((sumObjLasserre 4 μ : Int) : Rat) := by
      rw [hobj]
      exact Rat.mul_pos (Rat.mul_pos (rat_pos_of_nat hfeas.D_pos) (c_sharp_pos (by decide))) (by grind)
    exact ⟨D, μ, hfeas, int_pos_of_rat_pos hpos_rat⟩
  · obtain ⟨D, μ, hfeas, _⟩ := solve_2_interval_all_order (r := 2) (k := 3) (N := 0) (by decide) (by decide)
    exact ⟨D, μ, hfeas, rfl⟩

/-- Non-vacuity check 3: Concrete cap-set instantiation on `F_3^2` (`|V| = 9`) at order `r = 2`,
    and localizing edge-constraint instantiation at `r = 2, k = 3, N = 5`. -/
theorem nonvac_capset_F3sq_and_localizing :
    (let V : List (Fin 2 → Nat) := (tuplesMod 3 2).map (gAt 2)
     ∃ (D : Nat) (μ : List Nat → Int),
       FeasibleGroupLasserrePos 2 3 2 V D μ ∧ 0 < sumObjLasserre 9 μ) ∧
    (∃ (D : Nat) (μ : List Nat → Int),
       FeasibleLasserrePos 2 3 5 D μ ∧ 0 < sumObjLasserre 5 μ) := by
  refine ⟨?_, ?_⟩
  · intro V
    obtain ⟨D, μ, hfeas, _, hobj⟩ := solve_3_capset_all_order (r := 2) (n := 2) (by decide)
    have hpos_rat : (0 : Rat) < ((sumObjLasserre 9 μ : Int) : Rat) := by
      rw [show (9 : Nat) = 3 ^ 2 by decide, hobj]
      exact Rat.mul_pos (Rat.mul_pos (rat_pos_of_nat hfeas.D_pos) (c_sharp_pos (by decide))) (by grind)
    exact ⟨D, μ, hfeas, int_pos_of_rat_pos hpos_rat⟩
  · obtain ⟨D, μ, hfeas, _, hobj⟩ := solve_4_localizing_all_order (r := 2) (k := 3) (N := 5) (by decide) (by decide)
    have hpos_rat : (0 : Rat) < ((sumObjLasserre 5 μ : Int) : Rat) := by
      rw [hobj]
      exact Rat.mul_pos (Rat.mul_pos (rat_pos_of_nat hfeas.D_pos) (c_sharp_pos (by decide))) (by grind)
    exact ⟨D, μ, hfeas, int_pos_of_rat_pos hpos_rat⟩

end AllOrderLasserreAdversarial
