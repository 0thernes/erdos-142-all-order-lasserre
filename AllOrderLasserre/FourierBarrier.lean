-- SPDX-License-Identifier: Apache-2.0
module

public import AllOrderLasserre.CrossingNBC

/-!
# Unconditional All-Order Lasserre / SoS Linear Barrier for Erdős Problem #142 & Cap Sets

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, Lean 4.35.0 (`Std` only).

Proves all 5 unconditional master theorems (ZERO `sorry`, ZERO custom axioms, ZERO Mathlib):
1. `lasserre_group_all_order_unconditional`: For ALL orders `r ≥ 1`, ALL odd primes `q ≥ 3`,
   ALL dimensions `n`, and ALL injective vertex sets `V ⊆ F_q^n`, there exists a nonnegative
   order-`r` Lasserre feasible witness `(D, μ)` with exact linear objective
   `∑_{v ∈ V} μ({v}) = D * c_sharp(r) * |V|`.
2. `lasserre_interval_all_order_unconditional`: For ALL `r ≥ 1`, ALL `k ≥ 3`, ALL `N`, literal
   Atlas `FeasibleLasserrePos r k N D μ` with exact objective `D * c_sharp(r) * N`.
3. `lasserre_capset_all_order_unconditional`: For ALL `r ≥ 1` and ALL `n`, order-`r` nonnegative
   Lasserre feasibility on the cap-set hypergraph `F_3^n` with exact objective `D * c_sharp(r) * 3^n`.
4. `lasserre_localizing_all_order_unconditional`: For ALL `r ≥ 1`, `k ≥ 3`, `N`, order-`r`
   Lasserre feasibility PLUS all localizing 3-AP edge PSD inequalities `L((2 - X_a - X_b - X_c) g^2) ≥ 0`
   with exact objective `D * c_sharp(r + 2) * N`.
5. `sharpened_constants_certified`: Exact kernel-verified bounds showing `c_sharp 1 = 9/64`,
   `c_sharp 2 > 10^{-26}` (`> 10^{36} * c_baseline 2`), and
   `c_sharp 3 > 10^{-48}` (`> 10^{61} * c_baseline 3`, beating `FourierLasserre.tex` by > 61 OOM!).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace AllOrderLasserre

/-! ## Section 1. Exact Sharpened Constants & Certified Benchmark Comparison -/

/-- Projected-subspace generator count `P_r = r + 3 * r*(r-1)/2` (`P_3 = 12`). -/
def P_sharp (r : Nat) : Nat := r + 3 * (r * (r - 1) / 2)

/-- Projected-subspace basis count `S_r = 1 + ∑_{d=0}^{r-1} C(P_r, d)` (`S_3 = 80`). -/
def S_sharp (r : Nat) : Nat := 1 + sumBinomLt (P_sharp r) r

/-- Total sharpened domination-kernel pool size `A_r = (2r + 1)^r * S_r` (`A_3 = 27,440`). -/
def A_sharp (r : Nat) : Nat := (2 * r + 1) ^ r * S_sharp r

theorem allShiftKernels_length_eq_A_sharp (q r n : Nat) :
    (allShiftKernels q r n).length = A_sharp r := by
  rw [allShiftKernels_length, projPool_length]; rfl

/-- Exact per-panel rational weight for `(s, m, l)` (`0 ≤ s < r`, `1 ≤ m, l ≤ r - s`). -/
def panelTerm (r s m l : Nat) : Rat :=
  ((fact m * fact l : Nat) : Rat)⁻¹ * ((4 : Rat) / 3) ^ (s + m + l) *
    ((4 ^ s : Nat) : Rat) * 2 * ((s + 1 : Nat) : Rat) * (((6 * r : Nat) : Rat) ^ (m + l - 1))

/-- Exact sum over all active crossing panels `(s, m, l)`. -/
def panelSum (r : Nat) : Rat :=
  sumRat (List.range r) (fun s =>
    sumRat ((List.range (r - s)).map (· + 1)) (fun m =>
      sumRat ((List.range (r - s)).map (· + 1)) (fun l =>
        panelTerm r s m l)))

/-- Master error constant `C_sharp(r) = U_sharp(r) * (2 * A_sharp(r)) * L_sq_bound(r) * panelSum(r)`. -/
def C_sharp (r : Nat) : Rat :=
  (U_sharp r : Rat) * ((2 * A_sharp r : Nat) : Rat) * L_sq_bound r * panelSum r

/-- Exact rational density parameter `p_sharp(r)` (`3/16` at `r = 1`, `1 / (4 C_sharp(r)^2)` for `r ≥ 2`). -/
def p_sharp (r : Nat) : Rat :=
  if r ≤ 1 then (3 : Rat) / 16 else (4 * C_sharp r * C_sharp r)⁻¹

/-- Exact certified linear density constant `c_sharp(r) = (3/4) * p_sharp(r)`. -/
def c_sharp (r : Nat) : Rat :=
  ((3 : Rat) / 4) * p_sharp r

/-- Exact baseline constant `c_baseline(r)` from `FourierLasserre.tex` lines 100–105. -/
def c_baseline (r : Nat) : Rat :=
  let B := (2 * r) ^ 3
  let U := (B + 1) ^ (2 * r)
  let A := (2 * r + 1) ^ r * U
  let L := (r + 1) * (4 * r) ^ r
  let D := fact r * 4 ^ r * L * L * (8 * r) ^ (2 * r)
  let C := (r + 1) ^ 3 * U * 2 ^ (3 * r) * (2 * A) * D
  ((3 : Rat) / 4) * ((4 * C * C : Nat) : Rat)⁻¹

private theorem rat_pow_pos {x : Rat} (hx : 0 < x) (k : Nat) : 0 < x ^ k := by
  induction k with
  | zero => rw [Rat.pow_zero]; decide
  | succ k ih => rw [Rat.pow_succ]; exact Rat.mul_pos ih hx

private theorem rat_pow_add (x : Rat) (a b : Nat) : x ^ (a + b) = x ^ a * x ^ b := by
  induction b with
  | zero => rw [Nat.add_zero, Rat.pow_zero, Rat.mul_one]
  | succ b ih => rw [Nat.add_succ, Rat.pow_succ, Rat.pow_succ, ih, Rat.mul_assoc]

theorem panelTerm_pos {r s m l : Nat} (hr : 1 ≤ r) : 0 < panelTerm r s m l := by
  unfold panelTerm
  have h1 : (0 : Rat) < ((fact m * fact l : Nat) : Rat)⁻¹ :=
    Rat.inv_pos.mpr (rat_pos_of_nat (Nat.mul_pos (fact_pos m) (fact_pos l)))
  have h2 : (0 : Rat) < ((4 : Rat) / 3) ^ (s + m + l) := rat_pow_pos (by grind) _
  have h3 : (0 : Rat) < ((4 ^ s : Nat) : Rat) := rat_pos_of_nat (Nat.pow_pos (by decide))
  have h4 : (0 : Rat) < ((s + 1 : Nat) : Rat) := rat_pos_of_nat (Nat.succ_pos s)
  have h5 : (0 : Rat) < (((6 * r : Nat) : Rat) ^ (m + l - 1)) := rat_pow_pos (rat_pos_of_nat (by omega)) _
  exact Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (Rat.mul_pos h1 h2) h3) (by grind)) h4) h5

theorem C_sharp_ge_two {r : Nat} (hr : 2 ≤ r) : (2 : Rat) ≤ C_sharp r := by
  unfold C_sharp
  have hU_ge : 2 ≤ U_sharp r := by
    have hU : U_sharp r = ((List.range (2 * r - 1)).map (fun k => binom (B_sharp r) (k + 1))).sum := by
      unfold U_sharp; simp [show ¬ r ≤ 1 by omega]
    rw [hU]
    have h0mem : 0 ∈ List.range (2 * r - 1) := List.mem_range.mpr (by omega)
    have hle_sum : ∀ {α : Type} (L : List α) (f : α → Nat) (a : α), a ∈ L → f a ≤ (L.map f).sum := by
      intro _ L f a; induction L with
      | nil => intro h; cases h
      | cons x xs ih =>
        intro hm; simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hm with rfl | hxs
        · omega
        · have := ih hxs; omega
    have h1 := hle_sum (List.range (2 * r - 1)) (fun k => binom (B_sharp r) (k + 1)) 0 h0mem
    have hb1 : ∀ n, binom n 1 = n := fun n => by
      induction n with | zero => rfl | succ j ih => change binom j 0 + binom j 1 = j + 1; rw [ih]; simp [binom]; omega
    rw [hb1] at h1
    have hB : 12 ≤ B_sharp r := by
      unfold B_sharp; simp only [show ¬ r ≤ 1 by omega, ite_false]
      have hrr : 4 ≤ r * r := Nat.mul_le_mul hr hr
      have hmul : 4 * 1 ≤ r * r * (r - 1) := Nat.mul_le_mul hrr (by omega)
      omega
    omega
  have hA_ge : 2 ≤ 2 * A_sharp r := by
    unfold A_sharp S_sharp
    have h1 : 1 ≤ (2 * r + 1) ^ r := Nat.one_le_pow r (2 * r + 1) (by omega)
    have h2 : 1 ≤ 1 + sumBinomLt (P_sharp r) r := by omega
    have h3 : 1 ≤ (2 * r + 1) ^ r * (1 + sumBinomLt (P_sharp r) r) := Nat.mul_pos h1 h2
    omega
  have hL_ge : (1 : Rat) ≤ L_sq_bound r := by
    unfold L_sq_bound
    have hsum_ge : (((fact r : Nat) : Rat) * ((fact r : Nat) : Rat))⁻¹ ≤
        sumRat (List.range (r + 1)) (fun k => (((fact k * fact (r - k) : Nat) : Rat) * ((fact k * fact (r - k) : Nat) : Rat))⁻¹) := by
      have h0mem : 0 ∈ List.range (r + 1) := List.mem_range.mpr (Nat.succ_pos r)
      have hle := sumRat_le_of_mem h0mem (fun k _ => Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos
        (rat_pos_of_nat (Nat.mul_pos (fact_pos k) (fact_pos (r - k))))
        (rat_pos_of_nat (Nat.mul_pos (fact_pos k) (fact_pos (r - k)))))))
      simpa [fact, Nat.sub_zero, Nat.one_mul] using hle
    have hfact_le : fact r ≤ (2 * r) ^ r := by
      have hgen : ∀ m, m ≤ r → fact m ≤ (2 * r) ^ m := by
        intro m; induction m with
        | zero => intro _; simp [fact]
        | succ m ih =>
          intro hm; change (m + 1) * fact m ≤ (2 * r) ^ (m + 1)
          rw [Nat.pow_succ, Nat.mul_comm _ (2 * r)]
          exact Nat.mul_le_mul (by omega) (ih (by omega))
      exact hgen r (Nat.le_refl r)
    have hmb : 1 ≤ maxBinom r := by
      unfold maxBinom
      have hbin_pos : ∀ n k, k ≤ n → 1 ≤ binom n k := by
        intro n; induction n with
        | zero => intro k hk; cases k with | zero => simp [binom] | succ _ => omega
        | succ n ih =>
          intro k hk; cases k with
          | zero => simp [binom]
          | succ k => change 1 ≤ binom n k + binom n (k + 1); have := ih k (by omega); omega
      exact hbin_pos r (r / 2) (by omega)
    have hfac_pos : (0 : Rat) < ((fact r : Nat) : Rat) := rat_pos_of_nat (fact_pos r)
    have h2r_ge : ((fact r : Nat) : Rat) ≤ (((2 * r : Nat) : Rat) ^ r) := by
      have hcast : (((2 * r) ^ r : Nat) : Rat) = ((2 * r : Nat) : Rat) ^ r := by
        have hgen : ∀ k, (((2 * r) ^ k : Nat) : Rat) = ((2 * r : Nat) : Rat) ^ k := fun k => by
          induction k with
          | zero => rw [Nat.pow_zero, Rat.pow_zero]; rfl
          | succ k ih => rw [Nat.pow_succ, Rat.natCast_mul, ih, Rat.pow_succ]
        exact hgen r
      rw [← hcast]; exact Rat.natCast_le_natCast.mpr hfact_le
    have hsq_ge : (((fact r : Nat) : Rat) * ((fact r : Nat) : Rat)) ≤ (((2 * r : Nat) : Rat) ^ r * ((2 * r : Nat) : Rat) ^ r) := by
      have h1 := Rat.mul_le_mul_of_nonneg_right h2r_ge (Rat.le_of_lt hfac_pos)
      have h2 := Rat.mul_le_mul_of_nonneg_left h2r_ge (Rat.le_trans (Rat.le_of_lt hfac_pos) h2r_ge)
      exact Rat.le_trans h1 h2
    have hpref_ge : (((fact r : Nat) : Rat) * ((fact r : Nat) : Rat)) ≤
        ((r + 1 : Nat) : Rat) * ((maxBinom r : Rat) * (maxBinom r : Rat)) *
          (((2 * r : Nat) : Rat) ^ r * ((2 * r : Nat) : Rat) ^ r) := by
      have hc1 : (1 : Rat) ≤ ((r + 1 : Nat) : Rat) * ((maxBinom r : Rat) * (maxBinom r : Rat)) := by
        have ha : (1 : Rat) ≤ ((r + 1 : Nat) : Rat) := by change ((1 : Nat) : Rat) ≤ _; exact Rat.natCast_le_natCast.mpr (by omega)
        have hb : (1 : Rat) ≤ (maxBinom r : Rat) := by change ((1 : Nat) : Rat) ≤ _; exact Rat.natCast_le_natCast.mpr hmb
        have hbb : (1 : Rat) ≤ (maxBinom r : Rat) * (maxBinom r : Rat) := by
          have := Rat.mul_le_mul_of_nonneg_right hb (by decide : (0 : Rat) ≤ 1)
          have h2 := Rat.mul_le_mul_of_nonneg_left hb (Rat.le_trans (by decide) hb)
          exact Rat.le_trans (by simpa [Rat.one_mul] using this) h2
        have h1 := Rat.mul_le_mul_of_nonneg_right ha (by decide : (0 : Rat) ≤ 1)
        have h2 := Rat.mul_le_mul_of_nonneg_left hbb (Rat.le_trans (by decide) ha)
        exact Rat.le_trans (by simpa [Rat.one_mul] using h1) h2
      have hm1 := Rat.mul_le_mul_of_nonneg_right hc1 (Rat.le_trans (Rat.le_of_lt (Rat.mul_pos hfac_pos hfac_pos)) hsq_ge)
      rw [Rat.one_mul] at hm1; exact Rat.le_trans hsq_ge hm1
    have hinv_pos : (0 : Rat) < (((fact r : Nat) : Rat) * ((fact r : Nat) : Rat))⁻¹ :=
      Rat.inv_pos.mpr (Rat.mul_pos hfac_pos hfac_pos)
    have h1 := Rat.mul_le_mul_of_nonneg_right hpref_ge (Rat.le_of_lt hinv_pos)
    have h2 := Rat.mul_le_mul_of_nonneg_left hsum_ge (Rat.le_trans (Rat.le_of_lt (Rat.mul_pos hfac_pos hfac_pos)) hpref_ge)
    have hcan : (((fact r : Nat) : Rat) * ((fact r : Nat) : Rat)) * (((fact r : Nat) : Rat) * ((fact r : Nat) : Rat))⁻¹ = 1 :=
      Rat.mul_inv_cancel _ (by intro e; have hpos := Rat.mul_pos hfac_pos hfac_pos; rw [e] at hpos; exact Rat.lt_irrefl hpos)
    rw [hcan] at h1; exact Rat.le_trans h1 h2
  have hP_ge : (1 : Rat) ≤ panelSum r := by
    unfold panelSum
    have h0s : 0 ∈ List.range r := List.mem_range.mpr (by omega)
    have h1m : 1 ∈ (List.range (r - 0)).map (· + 1) := List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩
    have hnn_l : ∀ s m, ∀ l ∈ (List.range (r - s)).map (· + 1), 0 ≤ panelTerm r s m l := fun _ _ _ _ =>
      Rat.le_of_lt (panelTerm_pos (by omega))
    have hnn_m : ∀ s, ∀ m ∈ (List.range (r - s)).map (· + 1), 0 ≤ sumRat ((List.range (r - s)).map (· + 1)) (fun l => panelTerm r s m l) :=
      fun s m _ => sumRat_nonneg (hnn_l s m)
    have hnn_s : ∀ s ∈ List.range r, 0 ≤ sumRat ((List.range (r - s)).map (· + 1)) (fun m => sumRat ((List.range (r - s)).map (· + 1)) (fun l => panelTerm r s m l)) :=
      fun s _ => sumRat_nonneg (hnn_m s)
    have hle1 := sumRat_le_of_mem h0s hnn_s
    have hle2 := sumRat_le_of_mem h1m (hnn_m 0)
    have hle3 := sumRat_le_of_mem h1m (hnn_l 0 1)
    have hterm : (1 : Rat) ≤ panelTerm r 0 1 1 := by
      unfold panelTerm
      have h1 : ((fact 1 * fact 1 : Nat) : Rat)⁻¹ = 1 := by simp [fact]; grind
      have h2 : ((4 ^ 0 : Nat) : Rat) = 1 := by simp
      have h4 : ((4 : Rat) / 3) ^ (0 + 1 + 1) = (16 : Rat) / 9 := by
        change ((4 : Rat) / 3) ^ 2 = (16 : Rat) / 9
        rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_zero]; grind
      have h5 : (((6 * r : Nat) : Rat) ^ (1 + 1 - 1)) = ((6 * r : Nat) : Rat) := by
        change (((6 * r : Nat) : Rat) ^ 1) = _; rw [Rat.pow_succ, Rat.pow_zero, Rat.one_mul]
      simp only [h1, h2, h4, h5]
      have h6r : (1 : Rat) ≤ ((6 * r : Nat) : Rat) := by
        change ((1 : Nat) : Rat) ≤ _; exact Rat.natCast_le_natCast.mpr (by omega)
      have hm := Rat.mul_le_mul_of_nonneg_left h6r (by grind : (0 : Rat) ≤ (1 : Rat) * ((16 : Rat) / 9) * 1 * 2 * 1)
      have hnum : (1 : Rat) ≤ (1 : Rat) * ((16 : Rat) / 9) * 1 * 2 * 1 * 1 := by grind
      exact Rat.le_trans hnum hm
    exact Rat.le_trans hterm (Rat.le_trans hle3 (Rat.le_trans hle2 hle1))
  have hUr : (2 : Rat) ≤ (U_sharp r : Rat) := by change ((2 : Nat) : Rat) ≤ _; exact Rat.natCast_le_natCast.mpr hU_ge
  have hAr : (1 : Rat) ≤ ((2 * A_sharp r : Nat) : Rat) := by change ((1 : Nat) : Rat) ≤ _; exact Rat.natCast_le_natCast.mpr (by omega)
  have hUA : (2 : Rat) ≤ (U_sharp r : Rat) * ((2 * A_sharp r : Nat) : Rat) := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hAr (by grind : (0 : Rat) ≤ (U_sharp r : Rat))
    rw [Rat.mul_one] at h1; exact Rat.le_trans hUr h1
  have hUAL : (2 : Rat) ≤ (U_sharp r : Rat) * ((2 * A_sharp r : Nat) : Rat) * L_sq_bound r := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hL_ge (by grind : (0 : Rat) ≤ (U_sharp r : Rat) * ((2 * A_sharp r : Nat) : Rat))
    rw [Rat.mul_one] at h1; exact Rat.le_trans hUA h1
  have hfin := Rat.mul_le_mul_of_nonneg_left hP_ge (by grind : (0 : Rat) ≤ (U_sharp r : Rat) * ((2 * A_sharp r : Nat) : Rat) * L_sq_bound r)
  rw [Rat.mul_one] at hfin; exact Rat.le_trans hUAL hfin

theorem p_sharp_pos {r : Nat} (_hr : 1 ≤ r) : 0 < p_sharp r := by
  unfold p_sharp
  by_cases h1 : r ≤ 1
  · simp only [h1, ite_true]; grind
  · simp only [h1, ite_false]
    have hC := C_sharp_ge_two (by omega : 2 ≤ r)
    have hCpos : (0 : Rat) < C_sharp r := by grind
    exact Rat.inv_pos.mpr (Rat.mul_pos (Rat.mul_pos (by grind) hCpos) hCpos)

theorem p_sharp_le_3_16 {r : Nat} (_hr : 1 ≤ r) : p_sharp r ≤ (3 : Rat) / 16 := by
  unfold p_sharp
  by_cases h1 : r ≤ 1
  · simp only [h1, ite_true]; exact Rat.le_refl
  · simp only [h1, ite_false]
    have hC := C_sharp_ge_two (by omega : 2 ≤ r)
    have hC2 : (4 : Rat) ≤ C_sharp r * C_sharp r := by
      have h1' := Rat.mul_le_mul_of_nonneg_right hC (by grind : (0 : Rat) ≤ 2)
      have h2' := Rat.mul_le_mul_of_nonneg_left hC (by grind : (0 : Rat) ≤ C_sharp r)
      exact Rat.le_trans (by grind : (4 : Rat) ≤ 2 * 2) (Rat.le_trans h1' h2')
    have hden : (16 : Rat) ≤ 4 * C_sharp r * C_sharp r := by
      rw [Rat.mul_assoc]; have hm := Rat.mul_le_mul_of_nonneg_left hC2 (by grind : (0 : Rat) ≤ 4)
      exact Rat.le_trans (by grind : (16 : Rat) ≤ 4 * 4) hm
    have hden_pos : (0 : Rat) < 4 * C_sharp r * C_sharp r := by grind
    have hinv : (4 * C_sharp r * C_sharp r)⁻¹ ≤ (16 : Rat)⁻¹ := by
      have h1' := Rat.mul_le_mul_of_nonneg_right hden (Rat.le_of_lt (Rat.inv_pos.mpr hden_pos))
      have h2' := Rat.mul_le_mul_of_nonneg_left h1' (by grind : (0 : Rat) ≤ (16 : Rat)⁻¹)
      have hc1 : (4 * C_sharp r * C_sharp r) * (4 * C_sharp r * C_sharp r)⁻¹ = 1 :=
        Rat.mul_inv_cancel _ (fun e => by rw [e] at hden_pos; exact Rat.lt_irrefl hden_pos)
      have hc2 : (16 : Rat)⁻¹ * 16 = 1 := by grind
      rw [hc1, Rat.mul_one, ← Rat.mul_assoc, hc2, Rat.one_mul] at h2'
      exact h2'
    exact Rat.le_trans hinv (by grind)

theorem c_sharp_pos {r : Nat} (hr : 1 ≤ r) : 0 < c_sharp r :=
  Rat.mul_pos (by grind) (p_sharp_pos hr)

/-- **Master Theorem 5 (`sharpened_constants_certified`)**:
    Pure kernel-checked exact rational comparison showing `c_sharp 1 = 9/64`,
    `c_sharp 2 > 10^{-26}` (`> 10^{36} * c_baseline 2`), and
    `c_sharp 3 > 10^{-48}` (`> 10^{61} * c_baseline 3`, beating `FourierLasserre.tex` by > 61 OOM)! -/
theorem sharpened_constants_certified :
    c_sharp 1 = (9 : Rat) / 64 ∧
    ((10 ^ 26 : Nat) : Rat)⁻¹ < c_sharp 2 ∧
    ((10 ^ 36 : Nat) : Rat) * c_baseline 2 < c_sharp 2 ∧
    ((10 ^ 48 : Nat) : Rat)⁻¹ < c_sharp 3 ∧
    ((10 ^ 61 : Nat) : Rat) * c_baseline 3 < c_sharp 3 := by
  have hinv_lt : ∀ (a b : Nat), 0 < a → a < b → (b : Rat)⁻¹ < (a : Rat)⁻¹ := by
    intro a b ha hab
    have haR : (0 : Rat) < (a : Rat) := rat_pos_of_nat ha
    have hbR : (0 : Rat) < (b : Rat) := rat_pos_of_nat (by omega)
    have hltR : (a : Rat) < (b : Rat) := Rat.natCast_lt_natCast.mpr hab
    have h1 := Rat.mul_lt_mul_of_pos_right hltR (Rat.inv_pos.mpr haR)
    have h2 := Rat.mul_lt_mul_of_pos_left h1 (Rat.inv_pos.mpr hbR)
    have hca : (a : Rat) * (a : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ (fun e => by rw [e] at haR; exact Rat.lt_irrefl haR)
    have hcb : (b : Rat)⁻¹ * (b : Rat) = 1 := Rat.inv_mul_cancel _ (fun e => by rw [e] at hbR; exact Rat.lt_irrefl hbR)
    rw [hca, Rat.mul_one, ← Rat.mul_assoc, hcb, Rat.one_mul] at h2
    exact h2
  have hU2 : U_sharp 2 = 298 := by decide
  have hA2 : A_sharp 2 = 175 := by decide
  have hU3 : U_sharp 3 = 3505050 := by decide
  have hA3 : A_sharp 3 = 27440 := by decide
  have hL2 : L_sq_bound 2 = ((4608 : Nat) : Rat) := by
    simp [L_sq_bound, invFactPairSqSum, maxBinom, binom, sumRat, fact, List.range, List.range.loop]; grind
  have hL3 : L_sq_bound 3 = ((933120 : Nat) : Rat) := by
    simp [L_sq_bound, invFactPairSqSum, maxBinom, binom, sumRat, fact, List.range, List.range.loop]; grind
  have hP2 : panelSum 2 = (35200 : Rat) / 9 := by
    simp [panelSum, panelTerm, sumRat, fact, List.range, List.range.loop]; grind
  have hP3 : panelSum 3 = ((881216 : Nat) : Rat) := by
    simp [panelSum, panelTerm, sumRat, fact, List.range, List.range.loop]; grind
  have hC2 : C_sharp 2 = ((1879736320000 : Nat) : Rat) := by
    unfold C_sharp; rw [hU2, hA2, hL2, hP2]; grind
  have hC3 : C_sharp 3 = ((158171485058788884480000 : Nat) : Rat) := by
    unfold C_sharp; rw [hU3, hA3, hL3, hP3]; grind
  have hcs1 : c_sharp 1 = (9 : Rat) / 64 := by unfold c_sharp p_sharp; simp; grind
  have hcs2_eq : c_sharp 2 = ((3 : Rat) / 4) * ((4 * 1879736320000 * 1879736320000 : Nat) : Rat)⁻¹ := by
    unfold c_sharp p_sharp; simp only [show ¬ (2 : Nat) ≤ 1 by decide, ite_false, hC2]
    congr 1; congr 1; simp only [Rat.natCast_mul]; grind
  have hcs3_eq : c_sharp 3 = ((3 : Rat) / 4) * ((4 * 158171485058788884480000 * 158171485058788884480000 : Nat) : Rat)⁻¹ := by
    unfold c_sharp p_sharp; simp only [show ¬ (3 : Nat) ≤ 1 by decide, ite_false, hC3]
    congr 1; congr 1; simp only [Rat.natCast_mul]; grind
  -- Helper: `(A : Rat)⁻¹ < (3/4) * (B : Rat)⁻¹` iff `4 * B < 3 * A`!
  have h34_lt : ∀ (A B : Nat), 0 < B → 4 * B < 3 * A → ((A : Nat) : Rat)⁻¹ < ((3 : Rat) / 4) * ((B : Nat) : Rat)⁻¹ := by
    intro A B hB hlt
    have h1 := hinv_lt (4 * B) (3 * A) (by omega) hlt
    have h4B : ((4 * B : Nat) : Rat)⁻¹ = (4 : Rat)⁻¹ * (B : Rat)⁻¹ := by
      rw [Rat.natCast_mul, rat_mul_inv (by grind) (fun e => by have := rat_pos_of_nat hB; rw [e] at this; exact Rat.lt_irrefl this)]; grind
    have h3A : ((3 * A : Nat) : Rat)⁻¹ = (3 : Rat)⁻¹ * (A : Rat)⁻¹ := by
      rw [Rat.natCast_mul, rat_mul_inv (by grind) (fun e => by have := rat_pos_of_nat (by omega : 0 < A); rw [e] at this; exact Rat.lt_irrefl this)]; grind
    rw [h4B, h3A] at h1
    have hmul := Rat.mul_lt_mul_of_pos_left h1 (by grind : (0 : Rat) < 3)
    have hL : 3 * ((3 : Rat)⁻¹ * (A : Rat)⁻¹) = (A : Rat)⁻¹ := by
      rw [← Rat.mul_assoc, Rat.mul_inv_cancel 3 (by grind), Rat.one_mul]
    have hR : 3 * ((4 : Rat)⁻¹ * (B : Rat)⁻¹) = ((3 : Rat) / 4) * (B : Rat)⁻¹ := by grind
    rwa [hL, hR] at hmul
  -- Helper: `K * ((3/4) * (B1 : Rat)⁻¹) < (3/4) * (B2 : Rat)⁻¹` iff `K * B2 < B1`!
  have hratio_lt : ∀ (K B1 B2 : Nat), 0 < K → 0 < B2 → K * B2 < B1 →
      ((K : Nat) : Rat) * (((3 : Rat) / 4) * ((B1 : Nat) : Rat)⁻¹) < ((3 : Rat) / 4) * ((B2 : Nat) : Rat)⁻¹ := by
    intro K B1 B2 hK hB2 hlt
    have h1 := hinv_lt (K * B2) B1 (Nat.mul_pos hK hB2) hlt
    have hKB : ((K * B2 : Nat) : Rat)⁻¹ = (K : Rat)⁻¹ * (B2 : Rat)⁻¹ := by
      rw [Rat.natCast_mul, rat_mul_inv
        (fun e => by have := rat_pos_of_nat hK; rw [e] at this; exact Rat.lt_irrefl this)
        (fun e => by have := rat_pos_of_nat hB2; rw [e] at this; exact Rat.lt_irrefl this), Rat.mul_comm]
    rw [hKB] at h1
    have hmul := Rat.mul_lt_mul_of_pos_left h1 (rat_pos_of_nat hK)
    rw [← Rat.mul_assoc, Rat.mul_inv_cancel (K : Rat) (fun e => by have := rat_pos_of_nat hK; rw [e] at this; exact Rat.lt_irrefl this),
        Rat.one_mul] at hmul
    have hmul2 := Rat.mul_lt_mul_of_pos_left hmul (by grind : (0 : Rat) < (3 : Rat) / 4)
    have hL : ((3 : Rat) / 4) * ((K : Rat) * (B1 : Rat)⁻¹) = (K : Rat) * (((3 : Rat) / 4) * (B1 : Rat)⁻¹) := by grind
    rwa [hL] at hmul2
  refine ⟨hcs1, ?_, ?_, ?_, ?_⟩
  · rw [hcs2_eq]
    exact h34_lt (10 ^ 26) (4 * 1879736320000 * 1879736320000) (by decide) (by decide)
  · rw [hcs2_eq]; unfold c_baseline
    exact hratio_lt (10 ^ 36) _ (4 * 1879736320000 * 1879736320000) (by decide) (by decide) (by decide)
  · rw [hcs3_eq]
    exact h34_lt (10 ^ 48) (4 * 158171485058788884480000 * 158171485058788884480000) (by decide) (by decide)
  · rw [hcs3_eq]; unfold c_baseline
    exact hratio_lt (10 ^ 61) _ (4 * 158171485058788884480000 * 158171485058788884480000) (by decide) (by decide) (by decide)

/-! ## Section 2. Exact Slot-Map & Equation-Product Fourier Expansions -/

/-- Pad a slot map `ms : List (SignedSlot r)` to length `r` with `SignedSlot.zero`. -/
def padSlotMap (r : Nat) (ms : List (SignedSlot r)) : List (SignedSlot r) :=
  (List.finRange r).map (fun j => ms.getD j.val SignedSlot.zero)

theorem padSlotMap_length (r : Nat) (ms : List (SignedSlot r)) : (padSlotMap r ms).length = r := by
  simp [padSlotMap]

/-- Number of active (nonzero) slots in a slot map `ms`. -/
def activeSlots {r : Nat} (ms : List (SignedSlot r)) : Nat :=
  (ms.filter (fun s => match s with | SignedSlot.zero => false | _ => true)).length

/-- Unit-modulus 4th-root phase factor of a slot map `ms`. -/
noncomputable def slotPhase (r : Nat) (ζ : List Nat) (ms : List (SignedSlot r)) : C :=
  prodC ms (fun s => match s with
    | SignedSlot.zero => 1
    | SignedSlot.pos j => phaseAt r ζ j
    | SignedSlot.neg j => (phaseAt r ζ j).conj)

theorem slotPhase_normSq (r : Nat) (ζ : List Nat) (ms : List (SignedSlot r)) :
    (slotPhase r ζ ms).normSq = 1 := by
  unfold slotPhase
  induction ms with
  | nil => unfold prodC C.normSq; change (1 : R) * 1 + 0 * 0 = 1; rw [R.one_mul, R.zero_mul, R.add_zero]
  | cons s ss ih =>
    rw [prodC_cons, C.normSq_mul, ih, R.mul_one]
    cases s with
    | zero => unfold C.normSq; change (1 : R) * 1 + 0 * 0 = 1; rw [R.one_mul, R.zero_mul, R.add_zero]
    | pos j => exact phase4_normSq _
    | neg j => rw [C.normSq_conj]; exact phase4_normSq _

/-- Exact sum of `(eps r)^(activeSlots ms)` over `allSlotMaps r m` equals `(4/3)^m`! -/
theorem sumRat_activeSlots_eq {r : Nat} (hr : 1 ≤ r) (m : Nat) :
    sumRat (allSlotMaps r m) (fun ms => (eps r) ^ activeSlots ms) = ((4 : Rat) / 3) ^ m := by
  have hstep1 : sumRat (allSignedSlots r) (fun s => (eps r) ^ (match s with | SignedSlot.zero => 0 | _ => 1)) = (4 : Rat) / 3 := by
    unfold allSignedSlots
    have hmap_const : ∀ (L : List (Fin r)) (f : Fin r → SignedSlot r) (v : Rat),
        (∀ i, (eps r) ^ (match f i with | SignedSlot.zero => 0 | _ => 1) = v) →
        sumRat (L.map f) (fun s => (eps r) ^ (match s with | SignedSlot.zero => 0 | _ => 1)) = (L.length : Rat) * v := by
      intro L f v hv; induction L with
      | nil => simp [sumRat]
      | cons a as ih =>
        simp only [List.map_cons, sumRat, hv a, ih, List.length_cons]
        have h1 : ((as.length + 1 : Nat) : Rat) = 1 + (as.length : Rat) := by rw [Rat.natCast_add]; grind
        rw [h1]; grind
    change sumRat (SignedSlot.zero :: ((List.finRange r).map SignedSlot.pos ++ (List.finRange r).map SignedSlot.neg)) _ = _
    rw [sumRat_cons, sumRat_append]
    rw [hmap_const (List.finRange r) SignedSlot.pos (eps r) (fun _ => by rw [Rat.pow_succ, Rat.pow_zero, Rat.one_mul]),
        hmap_const (List.finRange r) SignedSlot.neg (eps r) (fun _ => by rw [Rat.pow_succ, Rat.pow_zero, Rat.one_mul])]
    simp only [List.length_finRange, Rat.pow_zero]
    unfold eps
    have hr_ne : (r : Rat) ≠ 0 := by
      have hp := rat_pos_of_nat (by omega : 0 < r)
      intro e; rw [e] at hp; exact Rat.lt_irrefl hp
    have h6_ne : (6 : Rat) ≠ 0 := by decide
    have h6r : ((6 * r : Nat) : Rat) = 6 * (r : Rat) := by rw [Rat.natCast_mul]; rfl
    rw [h6r, rat_mul_inv h6_ne hr_ne]
    have hr_can : (r : Rat) * ((r : Rat)⁻¹ * (6 : Rat)⁻¹) = (6 : Rat)⁻¹ := by
      rw [← Rat.mul_assoc, Rat.mul_inv_cancel _ hr_ne, Rat.one_mul]
    rw [hr_can]; grind
  induction m with
  | zero => simp [allSlotMaps, sumRat, activeSlots]; grind
  | succ m ih =>
    unfold allSlotMaps
    have hflat : ∀ {α β : Type} (L : List α) (G : α → List β) (f : β → Rat),
        sumRat (L.flatMap G) f = sumRat L (fun a => sumRat (G a) f) := by
      intro _ _ L G f; induction L with | nil => rfl | cons _ _ ihL => simp [List.flatMap_cons, sumRat_append, sumRat_cons, ihL]
    have hmap : ∀ {α β : Type} (L : List α) (G : α → β) (f : β → Rat),
        sumRat (L.map G) f = sumRat L (fun a => f (G a)) := by
      intro _ _ L G f; induction L with | nil => rfl | cons _ _ ihL => simp [List.map_cons, sumRat_cons, ihL]
    rw [hflat]
    have hcon : sumRat (allSignedSlots r) (fun s => sumRat ((allSlotMaps r m).map (s :: ·)) (fun ms => (eps r) ^ activeSlots ms)) =
        sumRat (allSignedSlots r) (fun s => (eps r) ^ (match s with | SignedSlot.zero => 0 | _ => 1) *
          sumRat (allSlotMaps r m) (fun rest => (eps r) ^ activeSlots rest)) := by
      apply sumRat_congr; intro s _
      rw [hmap, ← sumRat_mul_left]
      apply sumRat_congr; intro rest _
      cases s with
      | zero => simp [activeSlots, Rat.pow_zero]
      | pos i =>
        have : activeSlots (SignedSlot.pos i :: rest) = activeSlots rest + 1 := by simp [activeSlots]
        rw [this, Rat.pow_succ, Rat.pow_succ, Rat.pow_zero, Rat.one_mul, Rat.mul_comm]
      | neg i =>
        have : activeSlots (SignedSlot.neg i :: rest) = activeSlots rest + 1 := by simp [activeSlots]
        rw [this, Rat.pow_succ, Rat.pow_succ, Rat.pow_zero, Rat.one_mul, Rat.mul_comm]
    rw [hcon, sumRat_mul_right, ih, hstep1, Rat.pow_succ, Rat.mul_comm]

/-- Exact complex expansion of `prodR (List.finRange m) (fVal t ω ζ (V[x[j]]))` via `prodC_fValC_expand`! -/
theorem prodR_fVal_expand_slotMaps {q r n : Nat} (hq : 3 ≤ q) (V : List (Fin n → Nat))
    (t : Rat) (ω : Fin r → Fin n → Nat) (ζ : List Nat) {m : Nat} (hmr : m ≤ r)
    {x : List Nat} (hx_len : x.length = m) :
    C.ofR (prodR (List.finRange m) (fun j => fVal q r n t ω ζ (V.getD (x.getD j.val 0) (fun _ => 0)))) =
      C.ofRat (t ^ m) * sumC (allSlotMaps r m) (fun ms =>
        C.ofRat ((eps r) ^ activeSlots ms) * slotPhase r ζ ms *
        prodC (List.finRange m) (fun j =>
          chiG q n (applySlotMap q r n (padSlotMap r ms) ω ⟨j.val, by omega⟩) (V.getD (x.getD j.val 0) (fun _ => 0)))) := by
  have hq_pos : 0 < q := by omega
  let U : List (Fin n → Nat) := x.map (fun idx => V.getD idx (fun _ => 0))
  have hU_len : U.length = m := by simp [U, hx_len]
  have hLHS : C.ofR (prodR (List.finRange m) (fun j => fVal q r n t ω ζ (V.getD (x.getD j.val 0) (fun _ => 0)))) =
      prodC U (fValC q r n t ω ζ) := by
    rw [← prodC_ofR]
    have hU_eq : U = (List.finRange m).map (fun j => V.getD (x.getD j.val 0) (fun _ => 0)) := by
      apply List.ext_getElem
      · simp [hU_len]
      · intro i hi1 hi2
        have him : i < m := by simp [hU_len] at hi1; exact hi1
        simp only [U, List.getElem_map, List.getElem_finRange, Fin.val_cast]
        rw [list_getD_eq_getElem x i 0 (by omega)]
    rw [hU_eq]
    have hmp : ∀ {α β : Type} (L : List α) (g : α → β) (f : β → C), prodC (L.map g) f = prodC L (fun a => f (g a)) := by
      intro _ _ L g f; induction L with | nil => rfl | cons _ _ ih => simp [prodC, ih]
    rw [hmp]
    exact prodC_congr (fun j _ => (fValC_eq_ofR q r n t ω ζ _).symm)
  rw [hLHS, prodC_fValC_expand hq_pos t ω ζ U, hU_len]
  apply congrArg (C.ofRat (t ^ m) * ·)
  apply sumC_congr; intro ms hms
  have hms_len : ms.length = m := by
    have hgen : ∀ k (L : List (SignedSlot r)), L ∈ allSlotMaps r k → L.length = k := by
      intro k; induction k with
      | zero => intro L hL; simp [allSlotMaps] at hL; subst hL; rfl
      | succ k ihk =>
        intro L hL; simp only [allSlotMaps, List.mem_flatMap, List.mem_map] at hL
        obtain ⟨_, _, rest, hrest, rfl⟩ := hL; simp [ihk rest hrest]
    exact hgen m ms hms
  -- Factor `prodC (List.zip U ms) slotFactorC` into `eps^(activeSlots ms) * slotPhase * prodC chiG`!
  have h0chi : ∀ v : Fin n → Nat, chiG q n (fun _ => 0) v = 1 := fun v => by
    unfold chiG vecDot
    have h0 : ∀ (L : List (Fin n)), L.foldl (fun acc c => (acc + 0 * v c) % q) 0 = 0 := by
      intro L; induction L with
      | nil => rfl
      | cons _ _ ih => rw [List.foldl_cons, Nat.zero_mul, Nat.add_zero, Nat.zero_mod]; exact ih
    rw [h0]; exact primRoot_zero q
  have hzip_eq : List.zip U ms = (List.finRange m).map (fun j => (V.getD (x.getD j.val 0) (fun _ => 0), ms.getD j.val SignedSlot.zero)) := by
    apply List.ext_getElem
    · simp [hU_len, hms_len]
    · intro i hi1 hi2
      have him : i < m := by simp [hU_len, hms_len] at hi1; exact hi1
      simp only [List.getElem_zip, U, List.getElem_map, List.getElem_finRange, Fin.val_cast]
      rw [list_getD_eq_getElem x i 0 (by omega), list_getD_eq_getElem ms i SignedSlot.zero (by omega)]
  have hslot_eq : ∀ j : Fin m,
      slotFactorC q r n ω ζ (V.getD (x.getD j.val 0) (fun _ => 0)) (ms.getD j.val SignedSlot.zero) =
      (C.ofRat ((eps r) ^ (match ms.getD j.val SignedSlot.zero with | SignedSlot.zero => 0 | _ => 1)) *
        (match ms.getD j.val SignedSlot.zero with | SignedSlot.zero => 1 | SignedSlot.pos i => phaseAt r ζ i | SignedSlot.neg i => (phaseAt r ζ i).conj)) *
      chiG q n (applySlotMap q r n (padSlotMap r ms) ω ⟨j.val, by omega⟩) (V.getD (x.getD j.val 0) (fun _ => 0)) := by
    intro j
    have hpad : (padSlotMap r ms).getD j.val SignedSlot.zero = ms.getD j.val SignedSlot.zero := by
      unfold padSlotMap
      rw [list_getD_eq_getElem _ _ _ (by simp; omega), List.getElem_map]
      have hfj : (List.finRange r)[j.val]'(by simp; omega) = ⟨j.val, by omega⟩ := by simp [List.getElem_finRange]
      rw [hfj]
    unfold applySlotMap; rw [hpad]
    cases ms.getD j.val SignedSlot.zero with
    | zero =>
      simp only [slotFactorC, Rat.pow_zero, h0chi, C.mul_one]; rfl
    | pos i =>
      simp only [slotFactorC, Rat.pow_succ, Rat.pow_zero, Rat.one_mul, C.mul_assoc]
      apply congrArg (C.ofRat (eps r) * ·); apply congrArg (phaseAt r ζ i * ·)
      exact chiG_congr_mod (fun c => (Nat.mod_mod _ _).symm) (fun _ => rfl)
    | neg i =>
      simp only [slotFactorC, Rat.pow_succ, Rat.pow_zero, Rat.one_mul, C.mul_assoc]
  have hmp : ∀ {α β : Type} (L : List α) (g : α → β) (f : β → C), prodC (L.map g) f = prodC L (fun a => f (g a)) := by
    intro _ _ L g f; induction L with | nil => rfl | cons _ _ ih => simp [prodC, ih]
  rw [hzip_eq, hmp, prodC_congr (fun j _ => hslot_eq j), prodC_mul, prodC_mul]
  have hms_eq : ms = (List.finRange m).map (fun j => ms.getD j.val SignedSlot.zero) := by
    apply List.ext_getElem
    · simp [hms_len]
    · intro i hi1 hi2; simp only [List.getElem_map, List.getElem_finRange]
      exact (list_getD_eq_getElem ms i SignedSlot.zero (by omega)).symm
  have heps_prod : prodC (List.finRange m) (fun j =>
        C.ofRat ((eps r) ^ (match ms.getD j.val SignedSlot.zero with | SignedSlot.zero => 0 | _ => 1))) =
      C.ofRat ((eps r) ^ activeSlots ms) := by
    have hgen : ∀ (L : List (SignedSlot r)),
        prodC L (fun s => C.ofRat ((eps r) ^ (match s with | SignedSlot.zero => 0 | _ => 1))) =
        C.ofRat ((eps r) ^ activeSlots L) := by
      intro L; induction L with
      | nil => simp [prodC, activeSlots, Rat.pow_zero]; rfl
      | cons s ss ih =>
        rw [prodC_cons, ih, ← C.ofRat_mul_eq]
        cases s with
        | zero => simp [activeSlots, Rat.pow_zero]
        | pos i =>
          have : activeSlots (SignedSlot.pos i :: ss) = activeSlots ss + 1 := by simp [activeSlots]
          rw [this, Rat.pow_succ, Rat.pow_succ, Rat.pow_zero, Rat.one_mul, Rat.mul_comm]
        | neg i =>
          have : activeSlots (SignedSlot.neg i :: ss) = activeSlots ss + 1 := by simp [activeSlots]
          rw [this, Rat.pow_succ, Rat.pow_succ, Rat.pow_zero, Rat.one_mul, Rat.mul_comm]
    rw [← hgen ms]; conv => rhs; rw [hms_eq, hmp]
  have hph_prod : prodC (List.finRange m) (fun j =>
        match ms.getD j.val SignedSlot.zero with
        | SignedSlot.zero => 1 | SignedSlot.pos i => phaseAt r ζ i | SignedSlot.neg i => (phaseAt r ζ i).conj) =
      slotPhase r ζ ms := by
    unfold slotPhase; conv => rhs; rw [hms_eq, hmp]
  rw [heps_prod, hph_prod]

/-- **Exact Character Orthogonality Expansion of `ws.all (fun w => eqZeroN q d n w Z)`**! -/
theorem prodEqIndN_fourier {q d n : Nat} (hq : 3 ≤ q)
    (ws : List (Fin d → Nat)) (U : Fin d → Fin n → Nat) :
    let Z : Fin n → Fin d → Nat := fun c i => U i c
    C.ofR (if ws.all (fun w => eqZeroN q d n w Z) then (1 : R) else 0) =
      C.ofRat ((((q ^ n) ^ ws.length : Nat) : Rat)⁻¹) *
        sumC (gTuples q n ws.length) (fun τs =>
          prodC (List.finRange d) (fun i =>
            chiG q n (fun c => vecLinComb q d ws (τs.map (fun τ => gAt n τ c)) i) (U i))) := by
  intro Z
  have hq_pos : 0 < q := by omega
  -- Single equation orthogonality:
  have hone : ∀ w : Fin d → Nat,
      C.ofR (if eqZeroN q d n w Z then (1 : R) else 0) =
        C.ofRat (((q ^ n : Nat) : Rat)⁻¹) *
          sumC (tuplesMod q n) (fun τ => prodC (List.finRange d) (fun i => chiG q n (fun c => w i * gAt n τ c) (U i))) := by
    intro w
    let ψ : Fin n → Nat := fun c => vecDot q d w (Z c)
    have hterm : ∀ τ : List Nat,
        prodC (List.finRange d) (fun i => chiG q n (fun c => w i * gAt n τ c) (U i)) =
        chiG q n ψ (gAt n τ) := by
      intro τ
      have hprod_chi : ∀ (L : List (Fin d)),
          prodC L (fun i => chiG q n (fun c => w i * gAt n τ c) (U i)) =
          primRoot q ((L.map (fun i => vecDot q n (fun c => w i * gAt n τ c) (U i))).sum) := by
        intro L; induction L with
        | nil => exact (primRoot_zero q).symm
        | cons i is ih =>
          rw [prodC_cons, ih]; unfold chiG
          rw [← primRoot_add]; rfl
      rw [hprod_chi]; unfold chiG
      rw [← primRoot_mod hq_pos, ← primRoot_mod hq_pos (vecDot q n ψ (gAt n τ))]
      congr 1
      have hms : ∀ {α : Type} (L : List α) (f1 f2 : α → Nat), (∀ a ∈ L, f1 a % q = f2 a % q) → (L.map f1).sum % q = (L.map f2).sum % q := by
        intro _ L f1 f2 hm; induction L with
        | nil => rfl
        | cons a as ih => simp only [List.map_cons, List.sum_cons]; rw [Nat.add_mod, hm a (List.mem_cons_self ..), ih (fun y hy => hm y (List.mem_cons_of_mem a hy)), ← Nat.add_mod]
      have hswap_nat : ∀ {α β : Type} (A : List α) (B : List β) (f : α → β → Nat),
          (A.map (fun a => (B.map (fun b => f a b)).sum)).sum = (B.map (fun b => (A.map (fun a => f a b)).sum)).sum := by
        intro _ β A B f; induction A with
        | nil =>
          have h0 : ∀ L : List β, (L.map (fun _ => 0)).sum = 0 := fun L => by induction L with | nil => rfl | cons _ _ ih => simp [ih]
          simp [h0]
        | cons a as ih =>
          simp only [List.map_cons, List.sum_cons, ih]
          have hadd : ∀ (L : List β) (g1 g2 : β → Nat), (L.map (fun b => g1 b + g2 b)).sum = (L.map g1).sum + (L.map g2).sum := by
            intro L g1 g2; induction L with | nil => simp | cons _ _ ihL => simp [ihL]; omega
          rw [hadd]
      have hL : ((List.finRange d).map (fun i => vecDot q n (fun c => w i * gAt n τ c) (U i))).sum % q =
          ((List.finRange d).map (fun i => ((List.finRange n).map (fun c => w i * gAt n τ c * U i c)).sum)).sum % q :=
        hms _ _ _ (fun i _ => foldl_add_mod_zero_eq_sum_mod q (List.finRange n) (fun c => w i * gAt n τ c * U i c))
      have hR : vecDot q n ψ (gAt n τ) % q =
          ((List.finRange n).map (fun c => ((List.finRange d).map (fun i => w i * U i c * gAt n τ c)).sum)).sum % q := by
        unfold vecDot
        rw [foldl_add_mod_zero_eq_sum_mod]
        apply hms; intro c _
        dsimp only [ψ]; unfold vecDot
        rw [Nat.mul_mod, foldl_add_mod_zero_eq_sum_mod, ← Nat.mul_mod]
        have hmul_sum : ∀ (L : List (Fin d)) (k : Nat), (L.map (fun i => w i * Z c i)).sum * k = (L.map (fun i => w i * U i c * k)).sum := by
          intro L k; induction L with | nil => simp | cons _ _ ih => simp [Nat.add_mul, ih, Z]
        rw [hmul_sum]
      rw [hL, hR, hswap_nat]
      congr 1; congr 1; apply List.map_congr_left; intro c _; congr 1
      apply List.map_congr_left; intro i _; ac_rfl
    rw [sumC_congr (fun τ _ => hterm τ), sumC_chiG_orthog hq_pos n ψ]
    have hall_eq : (List.finRange n).all (fun c => decide (ψ c % q = 0)) = eqZeroN q d n w Z := by
      apply Bool.eq_iff_iff.mpr; unfold eqZeroN eqZero
      simp only [List.all_eq_true, decide_eq_true_eq]
      have hlt : ∀ c, ψ c < q := fun c => by
        dsimp only [ψ]; unfold vecDot
        have hgen : ∀ (L : List (Fin d)) (acc : Nat), acc < q → L.foldl (fun a i => (a + w i * Z c i) % q) acc < q := by
          intro L; induction L with | nil => intro _ h; exact h | cons _ _ ih => intro _ _; exact ih _ (Nat.mod_lt _ hq_pos)
        exact hgen _ 0 hq_pos
      exact ⟨fun h c hc => by have hc' := h c hc; rwa [Nat.mod_eq_of_lt (hlt c)] at hc',
             fun h c hc => by rw [Nat.mod_eq_of_lt (hlt c)]; exact h c hc⟩
    rw [hall_eq]
    by_cases he : eqZeroN q d n w Z = true
    · simp only [he, ite_true, ← C.ofRat_mul_eq]
      have hqn_ne : ((q ^ n : Nat) : Rat) ≠ 0 := by
        have hp := rat_pos_of_nat (Nat.pow_pos (n := n) hq_pos); intro e; rw [e] at hp; exact Rat.lt_irrefl hp
      rw [Rat.inv_mul_cancel _ hqn_ne]; rfl
    · have hf := Bool.eq_false_iff.mpr he
      simp only [hf, Bool.false_eq_true, ite_false, C.mul_zero]; rfl
  -- Induction on `ws`!
  induction ws with
  | nil =>
    simp only [List.all_nil, ite_true, List.length_nil, Nat.pow_zero, gTuples, sumC, C.add_zero]
    have h1 : ((((1 : Nat) : Rat)⁻¹)) = 1 := by grind
    rw [h1]
    have hchi0 : ∀ i : Fin d, chiG q n (fun c => vecLinComb q d [] ([] : List Nat) i) (U i) = 1 := fun i => by
      unfold vecLinComb vecZero chiG vecDot
      have h0 : ∀ (L : List (Fin n)), L.foldl (fun acc c => (acc + 0 * U i c) % q) 0 = 0 := by
        intro L; induction L with
        | nil => rfl
        | cons _ _ ih => rw [List.foldl_cons, Nat.zero_mul, Nat.add_zero, Nat.zero_mod]; exact ih
      rw [h0]; exact primRoot_zero q
    have hp1 : prodC (List.finRange d) (fun i => chiG q n (fun c => vecLinComb q d [] (([] : List (List Nat)).map (fun τ => gAt n τ c)) i) (U i)) = 1 := by
      simp only [List.map_nil]
      rw [prodC_congr (fun i _ => hchi0 i)]
      have h1' : ∀ (L : List (Fin d)), prodC L (fun _ => (1 : C)) = 1 := fun L => by induction L with | nil => rfl | cons _ _ ih => simp [prodC, ih, C.one_mul]
      exact h1' _
    rw [hp1]; change C.ofR 1 = C.ofRat 1 * 1; rw [C.mul_one]; rfl
  | cons w ws' ih =>
    have hand : C.ofR (if (w :: ws').all (fun w' => eqZeroN q d n w' Z) then (1 : R) else 0) =
        C.ofR (if eqZeroN q d n w Z then (1 : R) else 0) * C.ofR (if ws'.all (fun w' => eqZeroN q d n w' Z) then (1 : R) else 0) := by
      rw [← C.ofR_mul]; apply congrArg C.ofR
      simp only [List.all_cons]
      by_cases h1 : eqZeroN q d n w Z = true <;> by_cases h2 : ws'.all (fun w' => eqZeroN q d n w' Z) = true
      · simp [h1, h2, R.one_mul]
      · have hf2 := Bool.eq_false_iff.mpr h2; simp [h1, hf2, R.mul_zero]
      · have hf1 := Bool.eq_false_iff.mpr h1; simp [hf1, R.zero_mul]
      · have hf1 := Bool.eq_false_iff.mpr h1; have hf2 := Bool.eq_false_iff.mpr h2; simp [hf1, hf2, R.zero_mul]
    rw [hand, hone w, ih]
    rw [C_mul_four_comm, ← C.ofRat_mul_eq]
    have hpow_inv : (((q ^ n : Nat) : Rat)⁻¹) * ((((q ^ n) ^ ws'.length : Nat) : Rat)⁻¹) =
        ((((q ^ n) ^ (w :: ws').length : Nat) : Rat)⁻¹) := by
      simp only [List.length_cons, Nat.pow_succ, Rat.natCast_mul]
      have ha : ((q ^ n : Nat) : Rat) ≠ 0 := by
        have hp := rat_pos_of_nat (Nat.pow_pos (n := n) hq_pos); intro e; rw [e] at hp; exact Rat.lt_irrefl hp
      have hb : (((q ^ n) ^ ws'.length : Nat) : Rat) ≠ 0 := by
        have hp := rat_pos_of_nat (Nat.pow_pos (n := ws'.length) (Nat.pow_pos (n := n) hq_pos)); intro e; rw [e] at hp; exact Rat.lt_irrefl hp
      exact (rat_mul_inv hb ha).symm
    rw [hpow_inv]
    apply congrArg (C.ofRat ((((q ^ n) ^ (w :: ws').length : Nat) : Rat)⁻¹) * ·)
    simp only [List.length_cons]
    change _ = sumC ((tuplesMod q n).flatMap (fun τ => (gTuples q n ws'.length).map (τ :: ·))) _
    have hflat : ∀ {α β : Type} (L : List α) (G : α → List β) (f : β → C), sumC (L.flatMap G) f = sumC L (fun a => sumC (G a) f) := by
      intro _ _ L G f; induction L with | nil => rfl | cons _ _ ihL => simp [List.flatMap_cons, sumC_append, sumC_cons, ihL]
    have hmap : ∀ {α β : Type} (L : List α) (G : α → β) (f : β → C), sumC (L.map G) f = sumC L (fun a => f (G a)) := by
      intro _ _ L G f; induction L with | nil => rfl | cons _ _ ihL => simp [List.map_cons, sumC_cons, ihL]
    rw [hflat, ← sumC_mul_right]
    apply sumC_congr; intro τ _
    rw [hmap, ← sumC_mul_left]
    apply sumC_congr; intro rest _
    rw [← prodC_mul]
    apply prodC_congr; intro i _
    rw [← chiG_add_left hq_pos]
    apply chiG_congr_mod _ (fun _ => rfl); intro c
    simp only [List.map_cons, vecLinComb, vecAdd, vecScale, Nat.mod_mod]
    rw [Nat.add_mod (gAt n τ c * w i % q), Nat.mod_mod, ← Nat.add_mod, Nat.mul_comm (w i) (gAt n τ c)]

/-! ## Section 3. Projected-Subspace Extraction & Single-Equation-Set Panel Bound -/

/-- For ANY `B : List (Fin r → Nat)` whose columns satisfy `InProjPoolRay q r`,
    the shift-averaged `L^2` norm of `fourierT` is bounded by `2 * A_sharp r * s! * (4p)^s * L_sq * (6r)^{2m} * Q`! -/
theorem gShiftAvg_extract_bound_of_ray {q r n : Nat} (hq_prime : IsPrime q) (hq : 3 ≤ q) (hr : 1 ≤ r)
    (V : List (Fin n → Nat)) {p : Rat} (hp : 0 < p) (hp_le : p ≤ (3 : Rat) / 16)
    (c : List Nat → R) {s m : Nat} (hsm : s + m ≤ r)
    {ms : List (SignedSlot r)} (hms : ms.length = r)
    (B : List (Fin r → Nat)) (hB : ∀ v ∈ B, InProjPoolRay q r v) :
    let N := V.length
    let b : List Nat → R := fun I => R.ofRat (p ^ I.length) * c I
    let Q : R := avgAll q r n (fun t ω ζ =>
      sumR (subsetsLe N r) (fun I => sumR (subsetsLe N r) (fun J =>
        c I * c J * prodR (unionSorted I J) (fun v => R.ofRat p * fVal q r n t ω ζ (V.getD v (fun _ => 0))))))
    avgW q r n (fun w =>
      gShiftAvg q r n (applySlotMap q r n ms (freqAt r n w)) B (fun lam =>
        sumR (tuplesMod N s) (fun h => (fourierT q r n N V b m h lam).normSq))) ≤
      R.ofRat (((2 * A_sharp r : Nat) : Rat) * (fact s : Rat) * (4 * p) ^ s * L_sq_bound r *
        (((6 * r : Nat) : Rat) ^ m * ((6 * r : Nat) : Rat) ^ m)) * Q := by
  intro N b Q
  have hq_pos : 0 < q := by omega
  obtain ⟨B0, hB0_mem, hspan_B0⟩ := reduce_to_basisList hq_prime B hB
  have havg_eq : avgW q r n (fun w =>
        gShiftAvg q r n (applySlotMap q r n ms (freqAt r n w)) B (fun lam =>
          sumR (tuplesMod N s) (fun h => (fourierT q r n N V b m h lam).normSq))) =
      avgW q r n (fun w =>
        gShiftAvg q r n (applySlotMap q r n ms (freqAt r n w)) B0 (fun lam =>
          sumR (tuplesMod N s) (fun h => (fourierT q r n N V b m h lam).normSq))) := by
    unfold avgW
    apply sumR_congr; intro w _
    apply congrArg (R.ofRat (domMeasure (tuplesMod q (r * n)) (allShiftKernels q r n) w) * ·)
    apply gShiftAvg_same_span hq_pos B B0 hspan_B0.1 hspan_B0.2 (applySlotMap q r n ms (freqAt r n w))
    intro u1 u2 hmod
    apply sumR_congr; intro h _
    apply congrArg C.normSq; unfold fourierT
    apply sumC_congr; intro x _; apply congrArg (C.ofR (bTuple N r b h x) * ·); apply prodC_congr; intro j _
    by_cases hlt : j.val < r
    · simp only [hlt, dite_true]; exact chiG_congr_mod (fun c' => hmod ⟨j.val, hlt⟩ c') (fun _ => rfl)
    · simp [hlt]
  rw [havg_eq]
  have hbd := extract_T_bound_kernel (N := N) hq hr V hp hp_le c hsm hms hB0_mem
  have hlen_eq : (2 * ((allShiftKernels q r n).length : Rat)) = ((2 * A_sharp r : Nat) : Rat) := by
    rw [allShiftKernels_length_eq_A_sharp, Rat.natCast_mul]; rfl
  rwa [hlen_eq] at hbd

/-- Mod-congruence wrapper around `gain_one_fixed_coord`: replacing head column `col0_mod`
    by `col0 = vecScale q r c0 (stdVec r ⟨j0, _⟩)` whenever `∀ k, col0_mod k % q = col0 k % q`. -/
theorem gShiftAvg_gain_bound_of_singleton {q r n : Nat} (hq_prime : IsPrime q) (hq : 3 ≤ q) (hr : 1 ≤ r)
    (V : List (Fin n → Nat))
    (hV_inj : ∀ i j, i < V.length → j < V.length → (∀ c : Fin n, (V.getD i (fun _ => 0)) c % q = (V.getD j (fun _ => 0)) c % q) → i = j)
    {p : Rat} (hp : 0 < p) (hp_le : p ≤ (3 : Rat) / 16)
    (c : List Nat → R) {s m : Nat} (hm : 1 ≤ m) (hsm : s + m ≤ r)
    {j0 : Nat} (hj0 : j0 < m) {c0 : Nat} (hc0 : c0 % q ≠ 0)
    {ms : List (SignedSlot r)} (hms : ms.length = r)
    (col0_mod : Fin r → Nat)
    (hcol0 : ∀ k : Fin r, col0_mod k % q = vecScale q r c0 (stdVec r ⟨j0, by omega⟩) k % q)
    (Brest : List (Fin r → Nat))
    (hBrest : ∀ v ∈ Brest, InProjPoolRay q r (dropSlotVec r j0 v)) :
    let N := V.length
    let b : List Nat → R := fun I => R.ofRat (p ^ I.length) * c I
    let Q : R := avgAll q r n (fun t ω ζ =>
      sumR (subsetsLe N r) (fun I => sumR (subsetsLe N r) (fun J =>
        c I * c J * prodR (unionSorted I J) (fun v => R.ofRat p * fVal q r n t ω ζ (V.getD v (fun _ => 0))))))
    avgW q r n (fun w =>
      gShiftAvg q r n (applySlotMap q r n ms (freqAt r n w)) (col0_mod :: Brest) (fun lam =>
        sumR (tuplesMod N s) (fun h => (fourierT q r n N V b m h lam).normSq))) ≤
      R.ofRat (((2 * A_sharp r : Nat) : Rat) * (fact (s + 1) : Rat) * (4 * p) ^ (s + 1) * L_sq_bound r *
        (((6 * r : Nat) : Rat) ^ (m - 1) * ((6 * r : Nat) : Rat) ^ (m - 1))) * Q := by
  intro N b Q
  let col0 : Fin r → Nat := vecScale q r c0 (stdVec r ⟨j0, by omega⟩)
  have havg_eq : avgW q r n (fun w =>
        gShiftAvg q r n (applySlotMap q r n ms (freqAt r n w)) (col0_mod :: Brest) (fun lam =>
          sumR (tuplesMod N s) (fun h => (fourierT q r n N V b m h lam).normSq))) =
      avgW q r n (fun w =>
        gShiftAvg q r n (applySlotMap q r n ms (freqAt r n w)) (col0 :: Brest) (fun lam =>
          sumR (tuplesMod N s) (fun h => (fourierT q r n N V b m h lam).normSq))) := by
    unfold avgW
    apply sumR_congr; intro w _
    apply congrArg (R.ofRat (domMeasure (tuplesMod q (r * n)) (allShiftKernels q r n) w) * ·)
    unfold gShiftAvg
    simp only [List.length_cons]
    apply congrArg (R.ofRat ((((q ^ n) ^ (Brest.length + 1) : Nat) : Rat)⁻¹) * ·)
    apply sumR_congr; intro ηs _
    apply sumR_congr; intro h _
    apply congrArg C.normSq; unfold fourierT
    apply sumC_congr; intro x _; apply congrArg (C.ofR (bTuple N r b h x) * ·); apply prodC_congr; intro j _
    by_cases hlt : j.val < r
    · simp only [hlt, dite_true]
      apply chiG_congr_mod _ (fun _ => rfl); intro c'
      unfold gLinShift
      cases ηs with
      | nil => rfl
      | cons η0 rest =>
        simp only [List.map_cons, vecLinComb, vecAdd, vecScale, Nat.mod_mod]
        rw [Nat.add_mod (applySlotMap q r n ms (freqAt r n w) ⟨j.val, hlt⟩ c'),
            Nat.add_mod (gAt n η0 c' * col0_mod ⟨j.val, hlt⟩ % q), Nat.mod_mod,
            Nat.mul_mod (gAt n η0 c') (col0_mod ⟨j.val, hlt⟩), hcol0 ⟨j.val, hlt⟩,
            ← Nat.mul_mod (gAt n η0 c') (col0 ⟨j.val, hlt⟩), ← Nat.add_mod (gAt n η0 c' * col0 ⟨j.val, hlt⟩ % q),
            ← Nat.add_mod (applySlotMap q r n ms (freqAt r n w) ⟨j.val, hlt⟩ c')]
        rw [Nat.add_mod (applySlotMap q r n ms (freqAt r n w) ⟨j.val, hlt⟩ c'),
            Nat.add_mod (applySlotMap q r n ms (freqAt r n w) ⟨j.val, hlt⟩ c') (_ % q),
            Nat.mod_mod]
    · simp [hlt]
  rw [havg_eq]
  have hbd := gain_one_fixed_coord hq_prime hq hr V hV_inj hp hp_le c hm hsm hj0 hc0 hms Brest hBrest
  have hlen_eq : (2 * ((allShiftKernels q r n).length : Rat)) = ((2 * A_sharp r : Nat) : Rat) := by
    rw [allShiftKernels_length_eq_A_sharp, Rat.natCast_mul]; rfl
  rwa [hlen_eq] at hbd

/-- **Master Single-Equation-Set `(s, m, l, ws)` Panel Error Bound** (Square-Root-Free AM-GM!):
    For `r ≥ 2`, `1 ≤ m, l`, `s + m ≤ r`, `s + l ≤ r`, `p = ρ * ρ` (`0 < ρ`, `p ≤ 3/16`),
    and ANY nonempty list `ws` of crossing equations from `crossEqs q s m l`, BOTH signs `±` satisfy:
    `(if sign then 1 else -1) * avgAll (∑_h w(h) ∑_{x,y} bTuple h x * bTuple h y * ∏_x f * ∏_y f * 1_{ws})`
    `≤ ((2 * A_sharp r) * L_sq_bound r * (s! * (s + 1)) * 2 * ρ * (4p)^s * (4/3)^(s+m+l) * (6r)^(m+l-1)) * Q`! -/
theorem single_ws_panel_bound {q r n : Nat} (hq_prime : IsPrime q) (hq : 3 ≤ q) (hr : 2 ≤ r)
    (V : List (Fin n → Nat))
    (hV_inj : ∀ i j, i < V.length → j < V.length → (∀ c : Fin n, (V.getD i (fun _ => 0)) c % q = (V.getD j (fun _ => 0)) c % q) → i = j)
    {ρ : Rat} (hρ : 0 < ρ) (hp_le : ρ * ρ ≤ (3 : Rat) / 16)
    (c : List Nat → R) {s m l : Nat} (hm : 1 ≤ m) (hl : 1 ≤ l) (hsm : s + m ≤ r) (hsl : s + l ≤ r)
    (ws : List (Fin (s + m + l) → Nat)) (hws_ne : ws ≠ []) (hws_mem : ∀ w ∈ ws, w ∈ crossEqs q s m l)
    (sgn : Bool) :
    let N := V.length
    let p := ρ * ρ
    let b : List Nat → R := fun I => R.ofRat (p ^ I.length) * c I
    let Q : R := avgAll q r n (fun t ω ζ =>
      sumR (subsetsLe N r) (fun I => sumR (subsetsLe N r) (fun J =>
        c I * c J * prodR (unionSorted I J) (fun v => R.ofRat p * fVal q r n t ω ζ (V.getD v (fun _ => 0))))))
    let wH (t : Rat) (ω : Fin r → Fin n → Nat) (ζ : List Nat) (h : List Nat) : R :=
      prodR h (fun v => fVal q r n t ω ζ (V.getD v (fun _ => 0)) * (1 - R.ofRat p * fVal q r n t ω ζ (V.getD v (fun _ => 0))))
    avgAll q r n (fun t ω ζ =>
      sumR (tuplesMod N s) (fun h => wH t ω ζ h *
        sumR (tuplesMod N m) (fun x => sumR (tuplesMod N l) (fun y =>
          bTuple N r b h x * bTuple N r b h y *
          prodR (List.finRange m) (fun j => fVal q r n t ω ζ (V.getD (x.getD j.val 0) (fun _ => 0))) *
          prodR (List.finRange l) (fun j => fVal q r n t ω ζ (V.getD (y.getD j.val 0) (fun _ => 0))) *
          ((if sgn then (1 : R) else -1) *
           (if ws.all (fun w => eqZeroN q (s + m + l) n w (fun c' i => (V.getD ((h ++ x ++ y).getD i.val 0) (fun _ => 0)) c')) then (1 : R) else 0)))))) ≤
      R.ofRat (((2 * A_sharp r : Nat) : Rat) * L_sq_bound r * ((fact s * (s + 1) : Nat) : Rat) *
        (2 * ρ) * (4 * p) ^ s * ((4 : Rat) / 3) ^ (s + m + l) * (((6 * r : Nat) : Rat) ^ (m + l - 1))) * Q := by
  intro N p b Q wH
  have hq_pos : 0 < q := by omega
  have hr1 : 1 ≤ r := by omega
  have hp : 0 < p := Rat.mul_pos hρ hρ
  have hp0 : 0 ≤ p := Rat.le_of_lt hp
  have hQ_nn : 0 ≤ Q := (unmasked_Q_nonneg_and_sum_G_sq_le hq hr1 V hp hp_le c).1
  -- Decompose `ws = w0 :: wrest`!
  cases ws with
  | nil => exact absurd rfl hws_ne
  | cons w0 wrest =>
    have hw0_mem : w0 ∈ crossEqs q s m l := hws_mem w0 (List.mem_cons_self ..)
    have hwrest_mem : ∀ w ∈ wrest, w ∈ crossEqs q s m l := fun w hw => hws_mem w (List.mem_cons_of_mem w0 hw)
    let Bx := (w0 :: wrest).map (projXVec r s m l)
    let By := (w0 :: wrest).map (projYVec r s m l)
    let Bh (h : List Nat) (τs : List (List Nat)) : C :=
      prodC (List.finRange s) (fun i =>
        chiG q n (fun c' => vecLinComb q (s + m + l) (w0 :: wrest) (τs.map (fun τ => gAt n τ c')) ⟨i.val, by omega⟩)
          (V.getD (h.getD i.val 0) (fun _ => 0)))
    have hBh_norm : ∀ h τs, (Bh h τs).normSq = 1 := fun h τs => by
      dsimp only [Bh]; rw [prodC_normSq]
      have h1 : ∀ L : List (Fin s), prodR L (fun i =>
          (chiG q n (fun c' => vecLinComb q (s + m + l) (w0 :: wrest) (τs.map (fun τ => gAt n τ c')) ⟨i.val, by omega⟩)
            (V.getD (h.getD i.val 0) (fun _ => 0))).normSq) = 1 := fun L => by
        induction L with | nil => rfl | cons _ _ ih => rw [prodR_cons, chiG_normSq, R.one_mul, ih]
      exact h1 _
    -- Step 1: Pointwise for every `(t ∈ tGrid r, ω, ζ)` and `h ∈ tuplesMod N s`,
    -- rewrite the inner `(x, y)` sum as `Re(t^{m+l} * ((q^n)^t)⁻¹ * ∑_{msX, msY, τs} eps^{act} * phase * T_X * T_Y)`!
    have hinner_id : ∀ (t : Rat) (ω : Fin r → Fin n → Nat) (ζ : List Nat),
        ∀ h ∈ tuplesMod N s,
        sumR (tuplesMod N m) (fun x => sumR (tuplesMod N l) (fun y =>
          bTuple N r b h x * bTuple N r b h y *
          prodR (List.finRange m) (fun j => fVal q r n t ω ζ (V.getD (x.getD j.val 0) (fun _ => 0))) *
          prodR (List.finRange l) (fun j => fVal q r n t ω ζ (V.getD (y.getD j.val 0) (fun _ => 0))) *
          ((if sgn then (1 : R) else -1) *
           (if (w0 :: wrest).all (fun w => eqZeroN q (s + m + l) n w (fun c' i => (V.getD ((h ++ x ++ y).getD i.val 0) (fun _ => 0)) c')) then (1 : R) else 0)))) =
        R.ofRat (t ^ (m + l)) *
          sumR (allSlotMaps r m) (fun msX => sumR (allSlotMaps r l) (fun msY =>
            R.ofRat ((eps r) ^ activeSlots msX * (eps r) ^ activeSlots msY) *
            R.ofRat ((((q ^ n) ^ (w0 :: wrest).length : Nat) : Rat)⁻¹) *
              sumR (gTuples q n (w0 :: wrest).length) (fun τs =>
                (if sgn then (1 : R) else -1) *
                ((slotPhase r ζ msX * slotPhase r ζ msY * Bh h τs *
                  fourierT q r n N V b m h (gLinShift q r n (applySlotMap q r n (padSlotMap r msX) ω) Bx τs)) *
                  fourierT q r n N V b l h (gLinShift q r n (applySlotMap q r n (padSlotMap r msY) ω) By τs)).re))) := by
      intro t ω ζ h hh
      have hh_len : h.length = s := (mem_tuplesMod_iff.mp hh).1
      -- Lift the inner `(x, y)` sum to `C` and take `.re`!
      let LHS_C : C := sumC (tuplesMod N m) (fun x => sumC (tuplesMod N l) (fun y =>
        C.ofR (bTuple N r b h x) * C.ofR (bTuple N r b h y) *
        C.ofR (prodR (List.finRange m) (fun j => fVal q r n t ω ζ (V.getD (x.getD j.val 0) (fun _ => 0)))) *
        C.ofR (prodR (List.finRange l) (fun j => fVal q r n t ω ζ (V.getD (y.getD j.val 0) (fun _ => 0)))) *
        (C.ofR (if sgn then (1 : R) else -1) *
         C.ofR (if (w0 :: wrest).all (fun w => eqZeroN q (s + m + l) n w (fun c' i => (V.getD ((h ++ x ++ y).getD i.val 0) (fun _ => 0)) c')) then (1 : R) else 0))))
      have hLHS_re : LHS_C.re = sumR (tuplesMod N m) (fun x => sumR (tuplesMod N l) (fun y =>
          bTuple N r b h x * bTuple N r b h y *
          prodR (List.finRange m) (fun j => fVal q r n t ω ζ (V.getD (x.getD j.val 0) (fun _ => 0))) *
          prodR (List.finRange l) (fun j => fVal q r n t ω ζ (V.getD (y.getD j.val 0) (fun _ => 0))) *
          ((if sgn then (1 : R) else -1) *
           (if (w0 :: wrest).all (fun w => eqZeroN q (s + m + l) n w (fun c' i => (V.getD ((h ++ x ++ y).getD i.val 0) (fun _ => 0)) c')) then (1 : R) else 0)))) := by
        dsimp only [LHS_C]; rw [sumC_re]; apply sumR_congr; intro x _
        rw [sumC_re]; apply sumR_congr; intro y _
        simp only [← C.ofR_mul]; rfl
      -- Compute `LHS_C` explicitly by expanding `prodR fVal` and `prodEqIndN` and swapping sums!
      let RHS_C : C :=
        C.ofRat (t ^ (m + l)) *
          sumC (allSlotMaps r m) (fun msX => sumC (allSlotMaps r l) (fun msY =>
            C.ofRat ((eps r) ^ activeSlots msX * (eps r) ^ activeSlots msY) *
            C.ofRat ((((q ^ n) ^ (w0 :: wrest).length : Nat) : Rat)⁻¹) *
              sumC (gTuples q n (w0 :: wrest).length) (fun τs =>
                C.ofR (if sgn then (1 : R) else -1) *
                ((slotPhase r ζ msX * slotPhase r ζ msY * Bh h τs *
                  fourierT q r n N V b m h (gLinShift q r n (applySlotMap q r n (padSlotMap r msX) ω) Bx τs)) *
                  fourierT q r n N V b l h (gLinShift q r n (applySlotMap q r n (padSlotMap r msY) ω) By τs)))))
      have hRHS_re : RHS_C.re = R.ofRat (t ^ (m + l)) *
          sumR (allSlotMaps r m) (fun msX => sumR (allSlotMaps r l) (fun msY =>
            R.ofRat ((eps r) ^ activeSlots msX * (eps r) ^ activeSlots msY) *
            R.ofRat ((((q ^ n) ^ (w0 :: wrest).length : Nat) : Rat)⁻¹) *
              sumR (gTuples q n (w0 :: wrest).length) (fun τs =>
                (if sgn then (1 : R) else -1) *
                ((slotPhase r ζ msX * slotPhase r ζ msY * Bh h τs *
                  fourierT q r n N V b m h (gLinShift q r n (applySlotMap q r n (padSlotMap r msX) ω) Bx τs)) *
                  fourierT q r n N V b l h (gLinShift q r n (applySlotMap q r n (padSlotMap r msY) ω) By τs)).re))) := by
        dsimp only [RHS_C]
        rw [C.ofRat_mul_re, sumC_re]; apply congrArg (R.ofRat (t ^ (m + l)) * ·)
        apply sumR_congr; intro msX _
        rw [sumC_re]; apply sumR_congr; intro msY _
        rw [C.mul_assoc, C.ofRat_mul_re, C.ofRat_mul_re, sumC_re, ← R.mul_assoc]
        congr 1; apply sumR_congr; intro τs _
        change ((if sgn then (1 : R) else -1) * _ - 0 * _) = _
        rw [R.zero_mul, R.sub_eq_add_neg, R_neg_zero, R.add_zero]
      -- Prove `LHS_C = RHS_C`!
      have hC_eq : LHS_C = RHS_C := by
        -- Split `finRange (s + m + l)` into `H`, `X`, `Y` blocks!
        have hsplit_fin : List.finRange (s + m + l) =
            (List.finRange s).map (fun i => ⟨i.val, by omega⟩) ++
            (List.finRange m).map (fun i => ⟨s + i.val, by omega⟩) ++
            (List.finRange l).map (fun i => ⟨s + m + i.val, by omega⟩) := by
          apply List.ext_getElem
          · simp; omega
          · intro i hi1 hi2
            simp only [List.getElem_finRange]
            by_cases h1 : i < s
            · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]; simp
            · by_cases h2 : i < s + m
              · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]; simp; omega
              · rw [List.getElem_append_right (by simp; omega)]; simp; simp at hi1; omega
        have hmp : ∀ {α β : Type} (L : List α) (g : α → β) (f : β → C), prodC (L.map g) f = prodC L (fun a => f (g a)) := by
          intro _ _ L g f; induction L with | nil => rfl | cons _ _ ih => simp [prodC, ih]
        -- Helper: `vecLinComb` on `Bx` / `By` agrees with `vecLinComb` on `w0 :: wrest`!
        have hlcX : ∀ (ws' : List (Fin (s + m + l) → Nat)) (cs : List Nat) (j : Fin m),
            vecLinComb q (s + m + l) ws' cs ⟨s + j.val, by omega⟩ % q =
            vecLinComb q r (ws'.map (projXVec r s m l)) cs ⟨j.val, by omega⟩ % q := by
          intro ws'; induction ws' with
          | nil => intro cs j; cases cs <;> simp [vecLinComb, vecZero]
          | cons v vs ih =>
            intro cs j; cases cs with
            | nil => simp [vecLinComb, vecZero]
            | cons a as =>
              simp only [List.map_cons, vecLinComb, vecAdd, vecScale, projXVec, j.isLt, dite_true, Nat.mod_mod]
              rw [Nat.add_mod, ih as j, ← Nat.add_mod]
        have hlcY : ∀ (ws' : List (Fin (s + m + l) → Nat)) (cs : List Nat) (j : Fin l),
            vecLinComb q (s + m + l) ws' cs ⟨s + m + j.val, by omega⟩ % q =
            vecLinComb q r (ws'.map (projYVec r s m l)) cs ⟨j.val, by omega⟩ % q := by
          intro ws'; induction ws' with
          | nil => intro cs j; cases cs <;> simp [vecLinComb, vecZero]
          | cons v vs ih =>
            intro cs j; cases cs with
            | nil => simp [vecLinComb, vecZero]
            | cons a as =>
              simp only [List.map_cons, vecLinComb, vecAdd, vecScale, projYVec, j.isLt, dite_true, Nat.mod_mod]
              rw [Nat.add_mod, ih as j, ← Nat.add_mod]
        -- Expand `RHS_C` into a nested 5-fold sum `(msX, msY, τs, x, y)` and match termwise with `LHS_C`!
        let T5 (msX msY : List (SignedSlot r)) (τs : List (List Nat)) (x y : List Nat) : C :=
          C.ofRat (t ^ (m + l)) *
          (C.ofRat ((eps r) ^ activeSlots msX * (eps r) ^ activeSlots msY) *
           C.ofRat ((((q ^ n) ^ (w0 :: wrest).length : Nat) : Rat)⁻¹) *
           (C.ofR (if sgn then (1 : R) else -1) *
            ((slotPhase r ζ msX * slotPhase r ζ msY * Bh h τs) *
             (C.ofR (bTuple N r b h x) * prodC (List.finRange m) (fun j =>
               chiG q n (gLinShift q r n (applySlotMap q r n (padSlotMap r msX) ω) Bx τs ⟨j.val, by omega⟩) (V.getD (x.getD j.val 0) (fun _ => 0)))) *
             (C.ofR (bTuple N r b h y) * prodC (List.finRange l) (fun j =>
               chiG q n (gLinShift q r n (applySlotMap q r n (padSlotMap r msY) ω) By τs ⟨j.val, by omega⟩) (V.getD (y.getD j.val 0) (fun _ => 0)))))))
        have hRHS_5 : RHS_C = sumC (allSlotMaps r m) (fun msX => sumC (allSlotMaps r l) (fun msY =>
            sumC (gTuples q n (w0 :: wrest).length) (fun τs =>
              sumC (tuplesMod N m) (fun x => sumC (tuplesMod N l) (fun y => T5 msX msY τs x y))))) := by
          dsimp only [RHS_C]
          rw [← sumC_mul_left]; apply sumC_congr; intro msX _
          rw [← sumC_mul_left]; apply sumC_congr; intro msY _
          rw [← sumC_mul_left, ← sumC_mul_left]; apply sumC_congr; intro τs _
          unfold fourierT
          have hx_clean : sumC (tuplesMod N m) (fun x => C.ofR (bTuple N r b h x) * prodC (List.finRange m) (fun j =>
                if hlt : j.val < r then chiG q n (gLinShift q r n (applySlotMap q r n (padSlotMap r msX) ω) Bx τs ⟨j.val, hlt⟩) (V.getD (x.getD j.val 0) (fun _ => 0)) else 1)) =
              sumC (tuplesMod N m) (fun x => C.ofR (bTuple N r b h x) * prodC (List.finRange m) (fun j =>
                chiG q n (gLinShift q r n (applySlotMap q r n (padSlotMap r msX) ω) Bx τs ⟨j.val, by omega⟩) (V.getD (x.getD j.val 0) (fun _ => 0)))) :=
            sumC_congr (fun x _ => congrArg (C.ofR (bTuple N r b h x) * ·) (prodC_congr (fun j _ => by simp [show j.val < r by omega])))
          have hy_clean : sumC (tuplesMod N l) (fun y => C.ofR (bTuple N r b h y) * prodC (List.finRange l) (fun j =>
                if hlt : j.val < r then chiG q n (gLinShift q r n (applySlotMap q r n (padSlotMap r msY) ω) By τs ⟨j.val, hlt⟩) (V.getD (y.getD j.val 0) (fun _ => 0)) else 1)) =
              sumC (tuplesMod N l) (fun y => C.ofR (bTuple N r b h y) * prodC (List.finRange l) (fun j =>
                chiG q n (gLinShift q r n (applySlotMap q r n (padSlotMap r msY) ω) By τs ⟨j.val, by omega⟩) (V.getD (y.getD j.val 0) (fun _ => 0)))) :=
            sumC_congr (fun y _ => congrArg (C.ofR (bTuple N r b h y) * ·) (prodC_congr (fun j _ => by simp [show j.val < r by omega])))
          rw [hx_clean, hy_clean]
          rw [← sumC_mul_left (slotPhase r ζ msX * slotPhase r ζ msY * Bh h τs),
              ← sumC_mul_right, ← sumC_mul_left, ← sumC_mul_left, ← sumC_mul_left]
          apply sumC_congr; intro x _
          rw [← sumC_mul_left, ← sumC_mul_left, ← sumC_mul_left, ← sumC_mul_left]
        have hLHS_5 : LHS_C = sumC (tuplesMod N m) (fun x => sumC (tuplesMod N l) (fun y =>
            sumC (allSlotMaps r m) (fun msX => sumC (allSlotMaps r l) (fun msY =>
              sumC (gTuples q n (w0 :: wrest).length) (fun τs => T5 msX msY τs x y))))) := by
          dsimp only [LHS_C]
          apply sumC_congr; intro x hx
          apply sumC_congr; intro y hy
          have hx_len : x.length = m := (mem_tuplesMod_iff.mp hx).1
          have hy_len : y.length = l := (mem_tuplesMod_iff.mp hy).1
          rw [prodR_fVal_expand_slotMaps hq V t ω ζ (by omega : m ≤ r) hx_len,
              prodR_fVal_expand_slotMaps hq V t ω ζ (by omega : l ≤ r) hy_len]
          let U : Fin (s + m + l) → Fin n → Nat := fun i => V.getD ((h ++ x ++ y).getD i.val 0) (fun _ => 0)
          rw [prodEqIndN_fourier hq (w0 :: wrest) U]
          -- Rewrite cleanly via `hpull1`!
          have hLHS_clean :
              C.ofR (bTuple N r b h x) * C.ofR (bTuple N r b h y) *
                (C.ofRat (t ^ m) * sumC (allSlotMaps r m) (fun ms =>
                  C.ofRat ((eps r) ^ activeSlots ms) * slotPhase r ζ ms *
                  prodC (List.finRange m) (fun j =>
                    chiG q n (applySlotMap q r n (padSlotMap r ms) ω ⟨j.val, by omega⟩) (V.getD (x.getD j.val 0) (fun _ => 0))))) *
                (C.ofRat (t ^ l) * sumC (allSlotMaps r l) (fun ms =>
                  C.ofRat ((eps r) ^ activeSlots ms) * slotPhase r ζ ms *
                  prodC (List.finRange l) (fun j =>
                    chiG q n (applySlotMap q r n (padSlotMap r ms) ω ⟨j.val, by omega⟩) (V.getD (y.getD j.val 0) (fun _ => 0))))) *
                (C.ofR (if sgn then (1 : R) else -1) *
                 (C.ofRat ((((q ^ n) ^ (w0 :: wrest).length : Nat) : Rat)⁻¹) *
                  sumC (gTuples q n (w0 :: wrest).length) (fun τs =>
                    prodC (List.finRange (s + m + l)) (fun i =>
                      chiG q n (fun c' => vecLinComb q (s + m + l) (w0 :: wrest) (τs.map (fun τ => gAt n τ c')) i) (U i))))) =
              sumC (allSlotMaps r m) (fun msX => sumC (allSlotMaps r l) (fun msY =>
                sumC (gTuples q n (w0 :: wrest).length) (fun τs => T5 msX msY τs x y))) := by
            have hpull1 : ∀ (a1 a2 a3 a4 : C) (Lx : List (List (SignedSlot r))) (Ly : List (List (SignedSlot r)))
                (Lτ : List (List (List Nat))) (fx : List (SignedSlot r) → C) (fy : List (SignedSlot r) → C) (fτ : List (List Nat) → C),
                a1 * (a2 * sumC Lx fx) * (a3 * sumC Ly fy) * (a4 * sumC Lτ fτ) =
                sumC Lx (fun mx => sumC Ly (fun my => sumC Lτ (fun τs =>
                  a1 * (a2 * fx mx) * (a3 * fy my) * (a4 * fτ τs)))) := by
              intro a1 a2 a3 a4 Lx Ly Lτ fx fy fτ
              rw [← sumC_mul_left a2, ← sumC_mul_left a1, ← sumC_mul_right, ← sumC_mul_right]
              apply sumC_congr; intro mx _
              rw [← sumC_mul_left a3, ← sumC_mul_left, ← sumC_mul_right]
              apply sumC_congr; intro my _
              rw [← sumC_mul_left a4, ← sumC_mul_left]
            rw [← C.mul_assoc (C.ofR (if sgn then (1 : R) else -1))]
            rw [hpull1]
            apply sumC_congr; intro msX _
            apply sumC_congr; intro msY _
            apply sumC_congr; intro τs _
            -- Split `prodC (finRange (s + m + l))` into `Bh h τs * prodX * prodY`!
            have hU_split : prodC (List.finRange (s + m + l)) (fun i =>
                  chiG q n (fun c' => vecLinComb q (s + m + l) (w0 :: wrest) (τs.map (fun τ => gAt n τ c')) i) (U i)) =
                Bh h τs *
                prodC (List.finRange m) (fun j =>
                  chiG q n (fun c' => vecLinComb q r Bx (τs.map (fun τ => gAt n τ c')) ⟨j.val, by omega⟩) (V.getD (x.getD j.val 0) (fun _ => 0))) *
                prodC (List.finRange l) (fun j =>
                  chiG q n (fun c' => vecLinComb q r By (τs.map (fun τ => gAt n τ c')) ⟨j.val, by omega⟩) (V.getD (y.getD j.val 0) (fun _ => 0))) := by
              rw [hsplit_fin, prodC_append, prodC_append, hmp, hmp, hmp]
              have hH_eq : prodC (List.finRange s) (fun i =>
                    chiG q n (fun c' => vecLinComb q (s + m + l) (w0 :: wrest) (τs.map (fun τ => gAt n τ c')) ⟨i.val, by omega⟩) (U ⟨i.val, by omega⟩)) =
                  Bh h τs := by
                apply prodC_congr; intro i _
                have hget : (h ++ x ++ y).getD i.val 0 = h.getD i.val 0 := by
                  rw [list_getD_eq_getElem _ _ _ (by simp [hh_len, hx_len, hy_len]; omega),
                      list_getD_eq_getElem _ _ _ (by omega)]
                  rw [List.getElem_append_left (as := h ++ x) (by simp [hh_len, hx_len]; omega),
                      List.getElem_append_left (as := h) (by omega)]
                dsimp only [U, Bh]; rw [hget]
              have hX_eq : prodC (List.finRange m) (fun j =>
                    chiG q n (fun c' => vecLinComb q (s + m + l) (w0 :: wrest) (τs.map (fun τ => gAt n τ c')) ⟨s + j.val, by omega⟩) (U ⟨s + j.val, by omega⟩)) =
                  prodC (List.finRange m) (fun j =>
                    chiG q n (fun c' => vecLinComb q r Bx (τs.map (fun τ => gAt n τ c')) ⟨j.val, by omega⟩) (V.getD (x.getD j.val 0) (fun _ => 0))) := by
                apply prodC_congr; intro j _
                have hget : (h ++ x ++ y).getD (s + j.val) 0 = x.getD j.val 0 := by
                  rw [list_getD_eq_getElem _ _ _ (by simp [hh_len, hx_len, hy_len]; omega),
                      list_getD_eq_getElem _ _ _ (by omega)]
                  rw [List.getElem_append_left (as := h ++ x) (by simp [hh_len, hx_len]),
                      List.getElem_append_right (by omega)]
                  have hidx : s + j.val - h.length = j.val := by omega
                  simp only [hidx]
                dsimp only [U]; rw [hget]
                exact chiG_congr_mod (fun c' => hlcX (w0 :: wrest) (τs.map (fun τ => gAt n τ c')) j) (fun _ => rfl)
              have hY_eq : prodC (List.finRange l) (fun j =>
                    chiG q n (fun c' => vecLinComb q (s + m + l) (w0 :: wrest) (τs.map (fun τ => gAt n τ c')) ⟨s + m + j.val, by omega⟩) (U ⟨s + m + j.val, by omega⟩)) =
                  prodC (List.finRange l) (fun j =>
                    chiG q n (fun c' => vecLinComb q r By (τs.map (fun τ => gAt n τ c')) ⟨j.val, by omega⟩) (V.getD (y.getD j.val 0) (fun _ => 0))) := by
                apply prodC_congr; intro j _
                have hget : (h ++ x ++ y).getD (s + m + j.val) 0 = y.getD j.val 0 := by
                  rw [list_getD_eq_getElem _ _ _ (by simp [hh_len, hx_len, hy_len]; omega),
                      list_getD_eq_getElem _ _ _ (by omega)]
                  rw [List.getElem_append_right (by simp [hh_len, hx_len])]
                  have hidx : s + m + j.val - (h ++ x).length = j.val := by simp [hh_len, hx_len]
                  simp only [hidx]
                dsimp only [U]; rw [hget]
                exact chiG_congr_mod (fun c' => hlcY (w0 :: wrest) (τs.map (fun τ => gAt n τ c')) j) (fun _ => rfl)
              rw [hH_eq, hX_eq, hY_eq]
            -- Merge `chiG (applySlotMap ...) * chiG (vecLinComb ...)` into `chiG (gLinShift ...)`!
            have hmergeX : prodC (List.finRange m) (fun j =>
                  chiG q n (applySlotMap q r n (padSlotMap r msX) ω ⟨j.val, by omega⟩) (V.getD (x.getD j.val 0) (fun _ => 0))) *
                prodC (List.finRange m) (fun j =>
                  chiG q n (fun c' => vecLinComb q r Bx (τs.map (fun τ => gAt n τ c')) ⟨j.val, by omega⟩) (V.getD (x.getD j.val 0) (fun _ => 0))) =
                prodC (List.finRange m) (fun j =>
                  chiG q n (gLinShift q r n (applySlotMap q r n (padSlotMap r msX) ω) Bx τs ⟨j.val, by omega⟩) (V.getD (x.getD j.val 0) (fun _ => 0))) := by
              rw [← prodC_mul]; apply prodC_congr; intro j _
              rw [← chiG_add_left hq_pos]
              exact chiG_congr_mod (fun c' => by simp [vecAdd, gLinShift]) (fun _ => rfl)
            have hmergeY : prodC (List.finRange l) (fun j =>
                  chiG q n (applySlotMap q r n (padSlotMap r msY) ω ⟨j.val, by omega⟩) (V.getD (y.getD j.val 0) (fun _ => 0))) *
                prodC (List.finRange l) (fun j =>
                  chiG q n (fun c' => vecLinComb q r By (τs.map (fun τ => gAt n τ c')) ⟨j.val, by omega⟩) (V.getD (y.getD j.val 0) (fun _ => 0))) =
                prodC (List.finRange l) (fun j =>
                  chiG q n (gLinShift q r n (applySlotMap q r n (padSlotMap r msY) ω) By τs ⟨j.val, by omega⟩) (V.getD (y.getD j.val 0) (fun _ => 0))) := by
              rw [← prodC_mul]; apply prodC_congr; intro j _
              rw [← chiG_add_left hq_pos]
              exact chiG_congr_mod (fun c' => by simp [vecAdd, gLinShift]) (fun _ => rfl)
            rw [hU_split]; dsimp only [T5]
            rw [rat_pow_add t m l, C.ofRat_mul_eq (t ^ m) (t ^ l), C.ofRat_mul_eq ((eps r) ^ activeSlots msX) ((eps r) ^ activeSlots msY)]
            rw [← hmergeX, ← hmergeY]
            -- Pure commutative-monoid rearrangement of 12 `C` factors!
            let bX := C.ofR (bTuple N r b h x)
            let bY := C.ofR (bTuple N r b h y)
            let tm := C.ofRat (t ^ m); let tl := C.ofRat (t ^ l)
            let eX := C.ofRat ((eps r) ^ activeSlots msX); let eY := C.ofRat ((eps r) ^ activeSlots msY)
            let pX := slotPhase r ζ msX; let pY := slotPhase r ζ msY
            let cX1 := prodC (List.finRange m) (fun j => chiG q n (applySlotMap q r n (padSlotMap r msX) ω ⟨j.val, by omega⟩) (V.getD (x.getD j.val 0) (fun _ => 0)))
            let cY1 := prodC (List.finRange l) (fun j => chiG q n (applySlotMap q r n (padSlotMap r msY) ω ⟨j.val, by omega⟩) (V.getD (y.getD j.val 0) (fun _ => 0)))
            let sg := C.ofR (if sgn then (1 : R) else -1)
            let qinv := C.ofRat ((((q ^ n) ^ (w0 :: wrest).length : Nat) : Rat)⁻¹)
            let bh := Bh h τs
            let cX2 := prodC (List.finRange m) (fun j => chiG q n (fun c' => vecLinComb q r Bx (τs.map (fun τ => gAt n τ c')) ⟨j.val, by omega⟩) (V.getD (x.getD j.val 0) (fun _ => 0)))
            let cY2 := prodC (List.finRange l) (fun j => chiG q n (fun c' => vecLinComb q r By (τs.map (fun τ => gAt n τ c')) ⟨j.val, by omega⟩) (V.getD (y.getD j.val 0) (fun _ => 0)))
            change bX * bY * (tm * (eX * pX * cX1)) * (tl * (eY * pY * cY1)) * (sg * qinv * (bh * cX2 * cY2)) =
              (tm * tl) * (eX * eY * qinv * (sg * (pX * pY * bh * (bX * (cX1 * cX2)) * (bY * (cY1 * cY2)))))
            have hC_ac : ∀ a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : C,
                a1 * a2 * (a3 * (a4 * a5 * a6)) * (a7 * (a8 * a9 * a10)) * (a11 * a12 * (a13 * a14 * a15)) =
                (a3 * a7) * (a4 * a8 * a12 * (a11 * (a5 * a9 * a13 * (a1 * (a6 * a14)) * (a2 * (a10 * a15))))) := by
              intro a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
              -- Reduce both sides to right-associated normal form using `C.mul_assoc` + `C.mul_comm` via `C.ext` & `R`!
              -- Even faster: 6 swaps using `C_mul_four_comm`!
              calc a1 * a2 * (a3 * (a4 * a5 * a6)) * (a7 * (a8 * a9 * a10)) * (a11 * a12 * (a13 * a14 * a15))
                  = ((a1 * a2) * (a3 * a7)) * (((a4 * a5 * a6) * (a8 * a9 * a10)) * ((a11 * a12) * (a13 * a14 * a15))) := by
                    rw [C.mul_assoc (a1 * a2), C_mul_four_comm a3 (a4 * a5 * a6) a7 (a8 * a9 * a10),
                        ← C.mul_assoc (a1 * a2) (a3 * a7), C.mul_assoc ((a1 * a2) * (a3 * a7))]
                _ = (a3 * a7) * ((a1 * a2) * (((a4 * a8) * ((a5 * a9) * (a6 * a10))) * ((a11 * a12) * (a13 * (a14 * a15))))) := by
                    rw [C.mul_comm (a1 * a2) (a3 * a7), C.mul_assoc (a3 * a7)]
                    apply congrArg ((a3 * a7) * ·); apply congrArg ((a1 * a2) * ·)
                    rw [C_mul_four_comm (a4 * a5) a6 (a8 * a9) a10, C_mul_four_comm a4 a5 a8 a9, C.mul_assoc (a4 * a8), C.mul_assoc a13]
                _ = (a3 * a7) * (a4 * a8 * a12 * (a11 * (a5 * a9 * a13 * (a1 * (a6 * a14)) * (a2 * (a10 * a15))))) := by
                    apply congrArg ((a3 * a7) * ·)
                    -- Swap `(a4 * a8)` and `a12` to front:
                    have hpart1 : ((a4 * a8) * ((a5 * a9) * (a6 * a10))) * ((a11 * a12) * (a13 * (a14 * a15))) =
                        ((a4 * a8) * (a11 * a12)) * (((a5 * a9) * a13) * ((a6 * a10) * (a14 * a15))) := by
                      rw [C_mul_four_comm (a4 * a8) ((a5 * a9) * (a6 * a10)) (a11 * a12) (a13 * (a14 * a15))]
                      apply congrArg (((a4 * a8) * (a11 * a12)) * ·)
                      exact C_mul_four_comm (a5 * a9) (a6 * a10) a13 (a14 * a15)
                    rw [hpart1, ← C.mul_assoc (a1 * a2), C.mul_comm (a1 * a2) ((a4 * a8) * (a11 * a12)), C.mul_assoc ((a4 * a8) * (a11 * a12))]
                    have hfront : (a4 * a8) * (a11 * a12) = (a4 * a8 * a12) * a11 := by
                      rw [C.mul_comm a11 a12, ← C.mul_assoc]
                    rw [hfront, C.mul_assoc (a4 * a8 * a12)]
                    apply congrArg ((a4 * a8 * a12) * ·); apply congrArg (a11 * ·)
                    rw [← C.mul_assoc (a1 * a2), C.mul_comm (a1 * a2) ((a5 * a9) * a13), C.mul_assoc ((a5 * a9) * a13)]
                    have htail : (a1 * a2) * ((a6 * a10) * (a14 * a15)) = (a1 * (a6 * a14)) * (a2 * (a10 * a15)) := by
                      rw [C_mul_four_comm a6 a10 a14 a15, C_mul_four_comm a1 a2 (a6 * a14) (a10 * a15)]
                    rw [htail, ← C.mul_assoc ((a5 * a9) * a13)]
            exact hC_ac bX bY tm eX pX cX1 tl eY pY cY1 sg qinv bh cX2 cY2
          exact hLHS_clean
        rw [hLHS_5, hRHS_5]
        -- Swap 2 outer sums `(x, y)` inside 3 inner sums `(msX, msY, τs)`!
        rw [sumC_congr (fun x _ => sumC_swap (tuplesMod N l) (allSlotMaps r m) _), sumC_swap (tuplesMod N m) (allSlotMaps r m)]
        apply sumC_congr; intro msX _
        rw [sumC_congr (fun x _ => sumC_swap (tuplesMod N l) (allSlotMaps r l) _), sumC_swap (tuplesMod N m) (allSlotMaps r l)]
        apply sumC_congr; intro msY _
        rw [sumC_congr (fun x _ => sumC_swap (tuplesMod N l) (gTuples q n (w0 :: wrest).length) _),
            sumC_swap (tuplesMod N m) (gTuples q n (w0 :: wrest).length)]
      rw [← hLHS_re, hC_eq, hRHS_re]
    -- Step 2: Pull `wH`, `t^{m+l}`, `(eps)^act` and bound pointwise by AM-GM with ZERO square roots!
    -- Choose AM-GM weight `α` depending on which side (`X` or `Y`) has the singleton gain coordinate of `w0`!
    have hsingleton := crossEq_has_singleton_side hq (by omega : m ≤ r) (by omega : l ≤ r) hw0_mem
    have h6r_pos : (0 : Rat) < ((6 * r : Nat) : Rat) := rat_pos_of_nat (by omega)
    have h6r_pow_pos : ∀ k, (0 : Rat) < ((6 * r : Nat) : Rat) ^ k := fun k => rat_pow_pos h6r_pos k
    have h6r_pow_ne : ∀ k, ((6 * r : Nat) : Rat) ^ k ≠ 0 := fun k e => by
      have hp' := h6r_pow_pos k; rw [e] at hp'; exact Rat.lt_irrefl hp'
    have h2ρ_pos : (0 : Rat) < 2 * ρ := Rat.mul_pos (by decide) hρ
    have h2ρ_ne : (2 * ρ) ≠ 0 := fun e => by rw [e] at h2ρ_pos; exact Rat.lt_irrefl h2ρ_pos
    -- Unified AM-GM bound for ANY positive `α, αinv : Rat` with `α * αinv = 1`:
    have hamgm_general : ∀ (α αinv : Rat), 0 < α → 0 < αinv → α * αinv = 1 →
        avgAll q r n (fun t ω ζ =>
          sumR (tuplesMod N s) (fun h => wH t ω ζ h *
            sumR (tuplesMod N m) (fun x => sumR (tuplesMod N l) (fun y =>
              bTuple N r b h x * bTuple N r b h y *
              prodR (List.finRange m) (fun j => fVal q r n t ω ζ (V.getD (x.getD j.val 0) (fun _ => 0))) *
              prodR (List.finRange l) (fun j => fVal q r n t ω ζ (V.getD (y.getD j.val 0) (fun _ => 0))) *
              ((if sgn then (1 : R) else -1) *
               (if (w0 :: wrest).all (fun w => eqZeroN q (s + m + l) n w (fun c' i => (V.getD ((h ++ x ++ y).getD i.val 0) (fun _ => 0)) c')) then (1 : R) else 0)))))) ≤
        R.ofRat (((4 : Rat) / 3) ^ s * ((1 : Rat) / 2)) *
          sumR (allSlotMaps r m) (fun msX => sumR (allSlotMaps r l) (fun msY =>
            R.ofRat ((eps r) ^ activeSlots msX * (eps r) ^ activeSlots msY) *
              (R.ofRat α * avgW q r n (fun w =>
                gShiftAvg q r n (applySlotMap q r n (padSlotMap r msX) (freqAt r n w)) Bx (fun lam =>
                  sumR (tuplesMod N s) (fun h => (fourierT q r n N V b m h lam).normSq))) +
               R.ofRat αinv * avgW q r n (fun w =>
                gShiftAvg q r n (applySlotMap q r n (padSlotMap r msY) (freqAt r n w)) By (fun lam =>
                  sumR (tuplesMod N s) (fun h => (fourierT q r n N V b l h lam).normSq)))))) := by
      intro α αinv hα hαinv hα_mul
      have hα_R : R.ofRat α * R.ofRat αinv = 1 := by rw [← R.ofRat_mul, hα_mul]; rfl
      have hαinv_nn : (0 : R) ≤ R.ofRat αinv := (R.ofRat_le_iff 0 αinv).mpr (Rat.le_of_lt hαinv)
      -- Pointwise bound inside `avgAll`:
      have hpt : ∀ t ∈ tGrid r, ∀ w ∈ tuplesMod q (r * n), ∀ ζ ∈ tuplesMod 4 r,
          sumR (tuplesMod N s) (fun h => wH t (freqAt r n w) ζ h *
            sumR (tuplesMod N m) (fun x => sumR (tuplesMod N l) (fun y =>
              bTuple N r b h x * bTuple N r b h y *
              prodR (List.finRange m) (fun j => fVal q r n t (freqAt r n w) ζ (V.getD (x.getD j.val 0) (fun _ => 0))) *
              prodR (List.finRange l) (fun j => fVal q r n t (freqAt r n w) ζ (V.getD (y.getD j.val 0) (fun _ => 0))) *
              ((if sgn then (1 : R) else -1) *
               (if (w0 :: wrest).all (fun w' => eqZeroN q (s + m + l) n w' (fun c' i => (V.getD ((h ++ x ++ y).getD i.val 0) (fun _ => 0)) c')) then (1 : R) else 0))))) ≤
          R.ofRat (((4 : Rat) / 3) ^ s * ((1 : Rat) / 2)) *
            sumR (allSlotMaps r m) (fun msX => sumR (allSlotMaps r l) (fun msY =>
              R.ofRat ((eps r) ^ activeSlots msX * (eps r) ^ activeSlots msY) *
                (R.ofRat α * gShiftAvg q r n (applySlotMap q r n (padSlotMap r msX) (freqAt r n w)) Bx (fun lam =>
                    sumR (tuplesMod N s) (fun h => (fourierT q r n N V b m h lam).normSq)) +
                 R.ofRat αinv * gShiftAvg q r n (applySlotMap q r n (padSlotMap r msY) (freqAt r n w)) By (fun lam =>
                    sumR (tuplesMod N s) (fun h => (fourierT q r n N V b l h lam).normSq))))) := by
        intro t ht w _ ζ _
        let ω := freqAt r n w
        have ht_ge0 : (0 : Rat) ≤ t := by
          have := tGrid_bounds hr1 ht; grind
        have ht_le1 : t ≤ 1 := (tGrid_bounds hr1 ht).2
        have htm_nn : (0 : Rat) ≤ t ^ (m + l) := by
          have hgen : ∀ (k : Nat), (0 : Rat) ≤ t ^ k := fun k => by
            induction k with | zero => rw [Rat.pow_zero]; decide | succ k ih => rw [Rat.pow_succ]; exact Rat.mul_nonneg ih ht_ge0
          exact hgen (m + l)
        have htm_le1 : t ^ (m + l) ≤ 1 := by
          have hgen : ∀ (k : Nat), t ^ k ≤ 1 := fun k => by
            induction k with
            | zero => rw [Rat.pow_zero]; exact Rat.le_refl
            | succ k ih =>
              rw [Rat.pow_succ]
              have hnn : (0 : Rat) ≤ t ^ k := by
                have hg : ∀ (j : Nat), (0 : Rat) ≤ t ^ j := fun j => by
                  induction j with | zero => rw [Rat.pow_zero]; decide | succ j ihj => rw [Rat.pow_succ]; exact Rat.mul_nonneg ihj ht_ge0
                exact hg k
              have h1 := Rat.mul_le_mul_of_nonneg_left ht_le1 hnn
              rw [Rat.mul_one] at h1; exact Rat.le_trans h1 ih
          exact hgen (m + l)
        -- Rewrite each `h`-term via `hinner_id`, bound `± Re(u * z1 * z2) ≤ (1/2) * (α |z1|^2 + αinv |z2|^2)`,
        -- and use `0 ≤ wH t ω ζ h * t^{m+l} ≤ (4/3)^s`!
        have hper_h : ∀ h ∈ tuplesMod N s,
            wH t ω ζ h *
              sumR (tuplesMod N m) (fun x => sumR (tuplesMod N l) (fun y =>
                bTuple N r b h x * bTuple N r b h y *
                prodR (List.finRange m) (fun j => fVal q r n t ω ζ (V.getD (x.getD j.val 0) (fun _ => 0))) *
                prodR (List.finRange l) (fun j => fVal q r n t ω ζ (V.getD (y.getD j.val 0) (fun _ => 0))) *
                ((if sgn then (1 : R) else -1) *
                 (if (w0 :: wrest).all (fun w' => eqZeroN q (s + m + l) n w' (fun c' i => (V.getD ((h ++ x ++ y).getD i.val 0) (fun _ => 0)) c')) then (1 : R) else 0)))) ≤
            R.ofRat (((4 : Rat) / 3) ^ s * ((1 : Rat) / 2)) *
              sumR (allSlotMaps r m) (fun msX => sumR (allSlotMaps r l) (fun msY =>
                R.ofRat ((eps r) ^ activeSlots msX * (eps r) ^ activeSlots msY) *
                R.ofRat ((((q ^ n) ^ (w0 :: wrest).length : Nat) : Rat)⁻¹) *
                  sumR (gTuples q n (w0 :: wrest).length) (fun τs =>
                    R.ofRat α * (fourierT q r n N V b m h (gLinShift q r n (applySlotMap q r n (padSlotMap r msX) ω) Bx τs)).normSq +
                    R.ofRat αinv * (fourierT q r n N V b l h (gLinShift q r n (applySlotMap q r n (padSlotMap r msY) ω) By τs)).normSq))) := by
          intro h hh
          have hh_len : h.length = s := (mem_tuplesMod_iff.mp hh).1
          rw [hinner_id t ω ζ h hh]
          -- First bound the inner `sumR` by `(1/2) * sumR (α |T_X|^2 + αinv |T_Y|^2)`!
          have hhalf_amgm : ∀ (u z1 z2 : C), u.normSq = 1 →
              (if sgn then (1 : R) else -1) * ((u * z1) * z2).re ≤
              R.ofRat ((1 : Rat) / 2) * (R.ofRat α * z1.normSq + R.ofRat αinv * z2.normSq) := by
            intro u z1 z2 hun
            have h2 := C_two_re_mul_le_amgm hαinv_nn hα_R (u * z1) z2
            have hun1 : (u * z1).normSq = z1.normSq := by rw [C.normSq_mul, hun, R.one_mul]
            rw [hun1] at h2
            have hbound2 : ((if sgn then (1 : R) else -1) * ((u * z1) * z2).re) +
                ((if sgn then (1 : R) else -1) * ((u * z1) * z2).re) ≤
                R.ofRat α * z1.normSq + R.ofRat αinv * z2.normSq := by
              cases sgn
              · simp only [Bool.false_eq_true, ite_false, R.neg_mul, R.one_mul]
                rw [← R.neg_add]; exact h2.2
              · simp only [ite_true, R.one_mul]; exact h2.1
            have hmul := R.mul_le_mul_of_nonneg_left hbound2 ((R.ofRat_le_iff 0 _).mpr (by grind : (0 : Rat) ≤ (1 : Rat) / 2))
            have hlhs : R.ofRat ((1 : Rat) / 2) * (((if sgn then (1 : R) else -1) * ((u * z1) * z2).re) +
                ((if sgn then (1 : R) else -1) * ((u * z1) * z2).re)) =
                (if sgn then (1 : R) else -1) * ((u * z1) * z2).re := by
              have h2eq : ∀ x : R, x + x = R.ofRat 2 * x := fun x => by
                have : (2 : Rat) = 1 + 1 := by grind
                rw [this, R.ofRat_add, R.add_mul, R_ofRat_one, R.one_mul]
              rw [h2eq, ← R.mul_assoc, ← R.ofRat_mul]
              have h12 : ((1 : Rat) / 2) * 2 = 1 := by grind
              rw [h12, R_ofRat_one, R.one_mul]
            rwa [hlhs] at hmul
          have hwt_nn : 0 ≤ wH t ω ζ h := prodR_nonneg (fun v _ =>
            R.le_trans ((R.ofRat_le_iff 0 ((1 : Rat) / 4)).mpr (by grind)) (fVal_var_bounds hr1 hp0 hp_le ht ω ζ _).1)
          have hwt_le : wH t ω ζ h ≤ R.ofRat (((4 : Rat) / 3) ^ s) := by
            have h1 : wH t ω ζ h ≤ prodR h (fun _ => R.ofRat ((4 : Rat) / 3)) :=
              prodR_le (fun v _ => R.le_trans ((R.ofRat_le_iff 0 ((1 : Rat) / 4)).mpr (by grind))
                (fVal_var_bounds hr1 hp0 hp_le ht ω ζ _).1)
                (fun v _ => (fVal_var_bounds hr1 hp0 hp_le ht ω ζ _).2)
            rw [prodR_const, hh_len] at h1
            have hpowR : ∀ k, R.pow (R.ofRat ((4 : Rat) / 3)) k = R.ofRat (((4 : Rat) / 3) ^ k) := fun k => by
              induction k with | zero => rw [Rat.pow_zero]; rfl | succ k ihk => rw [Rat.pow_succ]; change R.pow _ k * R.ofRat _ = R.ofRat (_ * _); rw [ihk, R.ofRat_mul]
            rwa [hpowR] at h1
          have hcoeff_le : wH t ω ζ h * R.ofRat (t ^ (m + l)) ≤ R.ofRat (((4 : Rat) / 3) ^ s) := by
            have h1 := R.mul_le_mul_of_nonneg_left ((R.ofRat_le_iff _ _).mpr htm_le1) hwt_nn
            rw [R_ofRat_one, R.mul_one] at h1
            exact R.le_trans h1 hwt_le
          have hcoeff_nn : 0 ≤ wH t ω ζ h * R.ofRat (t ^ (m + l)) :=
            R.mul_nonneg hwt_nn ((R.ofRat_le_iff 0 _).mpr htm_nn)
          -- Step A: bound `sumR msX ... ≤ R.ofRat (1/2) * sumR msX ... (α |T_X|^2 + αinv |T_Y|^2)`
          have hsum_le : sumR (allSlotMaps r m) (fun msX => sumR (allSlotMaps r l) (fun msY =>
                R.ofRat ((eps r) ^ activeSlots msX * (eps r) ^ activeSlots msY) *
                R.ofRat ((((q ^ n) ^ (w0 :: wrest).length : Nat) : Rat)⁻¹) *
                  sumR (gTuples q n (w0 :: wrest).length) (fun τs =>
                    (if sgn then (1 : R) else -1) *
                    ((slotPhase r ζ msX * slotPhase r ζ msY * Bh h τs *
                      fourierT q r n N V b m h (gLinShift q r n (applySlotMap q r n (padSlotMap r msX) ω) Bx τs)) *
                      fourierT q r n N V b l h (gLinShift q r n (applySlotMap q r n (padSlotMap r msY) ω) By τs)).re))) ≤
              R.ofRat ((1 : Rat) / 2) *
                sumR (allSlotMaps r m) (fun msX => sumR (allSlotMaps r l) (fun msY =>
                  R.ofRat ((eps r) ^ activeSlots msX * (eps r) ^ activeSlots msY) *
                  R.ofRat ((((q ^ n) ^ (w0 :: wrest).length : Nat) : Rat)⁻¹) *
                    sumR (gTuples q n (w0 :: wrest).length) (fun τs =>
                      R.ofRat α * (fourierT q r n N V b m h (gLinShift q r n (applySlotMap q r n (padSlotMap r msX) ω) Bx τs)).normSq +
                      R.ofRat αinv * (fourierT q r n N V b l h (gLinShift q r n (applySlotMap q r n (padSlotMap r msY) ω) By τs)).normSq))) := by
            rw [← sumR_mul_left]; apply sumR_le; intro msX _
            rw [← sumR_mul_left]; apply sumR_le; intro msY _
            have he_nn : (0 : R) ≤ R.ofRat ((eps r) ^ activeSlots msX * (eps r) ^ activeSlots msY) *
                R.ofRat ((((q ^ n) ^ (w0 :: wrest).length : Nat) : Rat)⁻¹) := by
              rw [← R.ofRat_mul]; apply (R.ofRat_le_iff 0 _).mpr
              have heps_p : (0 : Rat) < eps r := Rat.inv_pos.mpr (rat_pos_of_nat (by omega))
              exact Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt (rat_pow_pos heps_p _)) (Rat.le_of_lt (rat_pow_pos heps_p _)))
                (Rat.le_of_lt (Rat.inv_pos.mpr (rat_pos_of_nat (Nat.pow_pos (Nat.pow_pos hq_pos)))))
            rw [← R.mul_assoc (R.ofRat ((1 : Rat) / 2)), R.mul_comm (R.ofRat ((1 : Rat) / 2)), R.mul_assoc,
                ← R.mul_assoc (R.ofRat ((eps r) ^ activeSlots msX * (eps r) ^ activeSlots msY)),
                R.mul_assoc (R.ofRat ((eps r) ^ activeSlots msX * (eps r) ^ activeSlots msY) * R.ofRat ((((q ^ n) ^ (w0 :: wrest).length : Nat) : Rat)⁻¹))]
            apply R.mul_le_mul_of_nonneg_left _ he_nn
            rw [← sumR_mul_left]
            apply sumR_le; intro τs _
            apply hhalf_amgm (slotPhase r ζ msX * slotPhase r ζ msY * Bh h τs) _ _
            rw [C.normSq_mul, C.normSq_mul, slotPhase_normSq, slotPhase_normSq, hBh_norm, R.one_mul, R.one_mul]
          have hpos_rhs : 0 ≤ R.ofRat ((1 : Rat) / 2) *
              sumR (allSlotMaps r m) (fun msX => sumR (allSlotMaps r l) (fun msY =>
                R.ofRat ((eps r) ^ activeSlots msX * (eps r) ^ activeSlots msY) *
                R.ofRat ((((q ^ n) ^ (w0 :: wrest).length : Nat) : Rat)⁻¹) *
                  sumR (gTuples q n (w0 :: wrest).length) (fun τs =>
                    R.ofRat α * (fourierT q r n N V b m h (gLinShift q r n (applySlotMap q r n (padSlotMap r msX) ω) Bx τs)).normSq +
                    R.ofRat αinv * (fourierT q r n N V b l h (gLinShift q r n (applySlotMap q r n (padSlotMap r msY) ω) By τs)).normSq))) := by
            apply R.mul_nonneg ((R.ofRat_le_iff 0 _).mpr (by grind))
            apply sumR_nonneg; intro msX _; apply sumR_nonneg; intro msY _
            apply R.mul_nonneg
            · rw [← R.ofRat_mul]; apply (R.ofRat_le_iff 0 _).mpr
              have heps_p : (0 : Rat) < eps r := Rat.inv_pos.mpr (rat_pos_of_nat (by omega))
              exact Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt (rat_pow_pos heps_p _)) (Rat.le_of_lt (rat_pow_pos heps_p _)))
                (Rat.le_of_lt (Rat.inv_pos.mpr (rat_pos_of_nat (Nat.pow_pos (Nat.pow_pos hq_pos)))))
            · apply sumR_nonneg; intro τs _
              have h1 := R.mul_nonneg ((R.ofRat_le_iff 0 α).mpr (Rat.le_of_lt hα)) (C.normSq_nonneg (fourierT q r n N V b m h (gLinShift q r n (applySlotMap q r n (padSlotMap r msX) ω) Bx τs)))
              have h2 := R.mul_nonneg hαinv_nn (C.normSq_nonneg (fourierT q r n N V b l h (gLinShift q r n (applySlotMap q r n (padSlotMap r msY) ω) By τs)))
              have hs := R.add_le_add h1 h2; rwa [R.add_zero] at hs
          rw [← R.mul_assoc]
          have h1 := R.mul_le_mul_of_nonneg_left hsum_le hcoeff_nn
          have h2 := R.mul_le_mul_of_nonneg_right hcoeff_le hpos_rhs
          have hfin := R.le_trans h1 h2
          rwa [← R.mul_assoc, ← R.ofRat_mul] at hfin
        have hsum_h := sumR_le hper_h
        -- Push `sumR (tuplesMod N s)` inside `msX, msY, τs` to recover `gShiftAvg`!
        have hrhs_eq : sumR (tuplesMod N s) (fun h => R.ofRat (((4 : Rat) / 3) ^ s * ((1 : Rat) / 2)) *
              sumR (allSlotMaps r m) (fun msX => sumR (allSlotMaps r l) (fun msY =>
                R.ofRat ((eps r) ^ activeSlots msX * (eps r) ^ activeSlots msY) *
                R.ofRat ((((q ^ n) ^ (w0 :: wrest).length : Nat) : Rat)⁻¹) *
                  sumR (gTuples q n (w0 :: wrest).length) (fun τs =>
                    R.ofRat α * (fourierT q r n N V b m h (gLinShift q r n (applySlotMap q r n (padSlotMap r msX) ω) Bx τs)).normSq +
                    R.ofRat αinv * (fourierT q r n N V b l h (gLinShift q r n (applySlotMap q r n (padSlotMap r msY) ω) By τs)).normSq)))) =
            R.ofRat (((4 : Rat) / 3) ^ s * ((1 : Rat) / 2)) *
              sumR (allSlotMaps r m) (fun msX => sumR (allSlotMaps r l) (fun msY =>
                R.ofRat ((eps r) ^ activeSlots msX * (eps r) ^ activeSlots msY) *
                  (R.ofRat α * gShiftAvg q r n (applySlotMap q r n (padSlotMap r msX) ω) Bx (fun lam =>
                      sumR (tuplesMod N s) (fun h => (fourierT q r n N V b m h lam).normSq)) +
                   R.ofRat αinv * gShiftAvg q r n (applySlotMap q r n (padSlotMap r msY) ω) By (fun lam =>
                      sumR (tuplesMod N s) (fun h => (fourierT q r n N V b l h lam).normSq))))) := by
          rw [sumR_mul_left]; apply congrArg (R.ofRat (((4 : Rat) / 3) ^ s * ((1 : Rat) / 2)) * ·)
          rw [sumR_swap]; apply sumR_congr; intro msX _
          rw [sumR_swap]; apply sumR_congr; intro msY _
          have hBx_len : Bx.length = (w0 :: wrest).length := List.length_map ..
          have hBy_len : By.length = (w0 :: wrest).length := List.length_map ..
          rw [sumR_mul_left, R.mul_assoc]; apply congrArg (R.ofRat ((eps r) ^ activeSlots msX * (eps r) ^ activeSlots msY) * ·)
          unfold gShiftAvg; rw [hBx_len, hBy_len]
          rw [sumR_swap, sumR_congr (fun τs _ => sumR_add _ _ _), sumR_add, R.mul_add]
          congr 1
          · rw [sumR_congr (fun τs _ => sumR_mul_left _ _ _), sumR_mul_left, ← R.mul_assoc, R.mul_comm _ (R.ofRat α), R.mul_assoc]
          · rw [sumR_congr (fun τs _ => sumR_mul_left _ _ _), sumR_mul_left, ← R.mul_assoc, R.mul_comm _ (R.ofRat αinv), R.mul_assoc]
        rwa [hrhs_eq] at hsum_h
      -- Average `hpt` via `avgAll_le` and eliminate the `t, ζ`-independent RHS via `avgT_const, avgZ_const`!
      have havg := avgAll_le (r := r) (n := n)
        (F := fun t ω ζ =>
          sumR (tuplesMod N s) (fun h => wH t ω ζ h *
            sumR (tuplesMod N m) (fun x => sumR (tuplesMod N l) (fun y =>
              bTuple N r b h x * bTuple N r b h y *
              prodR (List.finRange m) (fun j => fVal q r n t ω ζ (V.getD (x.getD j.val 0) (fun _ => 0))) *
              prodR (List.finRange l) (fun j => fVal q r n t ω ζ (V.getD (y.getD j.val 0) (fun _ => 0))) *
              ((if sgn then (1 : R) else -1) *
               (if (w0 :: wrest).all (fun w' => eqZeroN q (s + m + l) n w' (fun c' i => (V.getD ((h ++ x ++ y).getD i.val 0) (fun _ => 0)) c')) then (1 : R) else 0))))))
        (G := fun _ ω _ =>
          R.ofRat (((4 : Rat) / 3) ^ s * ((1 : Rat) / 2)) *
            sumR (allSlotMaps r m) (fun msX => sumR (allSlotMaps r l) (fun msY =>
              R.ofRat ((eps r) ^ activeSlots msX * (eps r) ^ activeSlots msY) *
                (R.ofRat α * gShiftAvg q r n (applySlotMap q r n (padSlotMap r msX) ω) Bx (fun lam =>
                    sumR (tuplesMod N s) (fun h => (fourierT q r n N V b m h lam).normSq)) +
                 R.ofRat αinv * gShiftAvg q r n (applySlotMap q r n (padSlotMap r msY) ω) By (fun lam =>
                    sumR (tuplesMod N s) (fun h => (fourierT q r n N V b l h lam).normSq))))))
        hq hpt
      have hrhs_avg : avgAll q r n (fun _ ω _ =>
            R.ofRat (((4 : Rat) / 3) ^ s * ((1 : Rat) / 2)) *
              sumR (allSlotMaps r m) (fun msX => sumR (allSlotMaps r l) (fun msY =>
                R.ofRat ((eps r) ^ activeSlots msX * (eps r) ^ activeSlots msY) *
                  (R.ofRat α * gShiftAvg q r n (applySlotMap q r n (padSlotMap r msX) ω) Bx (fun lam =>
                      sumR (tuplesMod N s) (fun h => (fourierT q r n N V b m h lam).normSq)) +
                   R.ofRat αinv * gShiftAvg q r n (applySlotMap q r n (padSlotMap r msY) ω) By (fun lam =>
                      sumR (tuplesMod N s) (fun h => (fourierT q r n N V b l h lam).normSq)))))) =
          R.ofRat (((4 : Rat) / 3) ^ s * ((1 : Rat) / 2)) *
            sumR (allSlotMaps r m) (fun msX => sumR (allSlotMaps r l) (fun msY =>
              R.ofRat ((eps r) ^ activeSlots msX * (eps r) ^ activeSlots msY) *
                (R.ofRat α * avgW q r n (fun w =>
                  gShiftAvg q r n (applySlotMap q r n (padSlotMap r msX) (freqAt r n w)) Bx (fun lam =>
                    sumR (tuplesMod N s) (fun h => (fourierT q r n N V b m h lam).normSq))) +
                 R.ofRat αinv * avgW q r n (fun w =>
                  gShiftAvg q r n (applySlotMap q r n (padSlotMap r msY) (freqAt r n w)) By (fun lam =>
                    sumR (tuplesMod N s) (fun h => (fourierT q r n N V b l h lam).normSq)))))) := by
        unfold avgAll
        simp only [avgZ_const, avgT_const]
        unfold avgW
        have hpullW : ∀ (L : List (List Nat)) (F : List Nat → R) (c0 : R),
            sumR L (fun w => R.ofRat (domMeasure (tuplesMod q (r * n)) (allShiftKernels q r n) w) * (c0 * F w)) =
            c0 * sumR L (fun w => R.ofRat (domMeasure (tuplesMod q (r * n)) (allShiftKernels q r n) w) * F w) := by
          intro L F c0; rw [← sumR_mul_left]; apply sumR_congr; intro w _
          rw [← R.mul_assoc, R.mul_comm _ c0, R.mul_assoc]
        rw [hpullW]; apply congrArg (R.ofRat (((4 : Rat) / 3) ^ s * ((1 : Rat) / 2)) * ·)
        have hswapW : ∀ {β : Type} (A : List β) (F : List Nat → β → R),
            sumR (tuplesMod q (r * n)) (fun w => R.ofRat (domMeasure (tuplesMod q (r * n)) (allShiftKernels q r n) w) * sumR A (fun a => F w a)) =
            sumR A (fun a => sumR (tuplesMod q (r * n)) (fun w => R.ofRat (domMeasure (tuplesMod q (r * n)) (allShiftKernels q r n) w) * F w a)) := by
          intro _ A F
          rw [sumR_congr (fun w _ => (sumR_mul_left _ A _).symm), sumR_swap]
        rw [hswapW]; apply sumR_congr; intro msX _
        rw [hswapW]; apply sumR_congr; intro msY _
        rw [hpullW]; apply congrArg (R.ofRat ((eps r) ^ activeSlots msX * (eps r) ^ activeSlots msY) * ·)
        rw [sumR_congr (fun w _ => R.mul_add _ _ _), sumR_add, hpullW, hpullW]
      rwa [hrhs_avg] at havg
    -- Step 3: Split on which side (`X` or `Y`) has the singleton gain coordinate of `w0`!
    -- Both cases produce the EXACT SAME bound!
    have hBx_ray : ∀ v ∈ Bx, InProjPoolRay q r v := by
      intro v hv; dsimp only [Bx] at hv; rw [List.mem_map] at hv
      obtain ⟨w', hw', rfl⟩ := hv
      exact (projX_and_drop_inProjPoolRay hq (by omega) (hws_mem w' hw') 0).1
    have hBy_ray : ∀ v ∈ By, InProjPoolRay q r v := by
      intro v hv; dsimp only [By] at hv; rw [List.mem_map] at hv
      obtain ⟨w', hw', rfl⟩ := hv
      exact (projY_and_drop_inProjPoolRay hq (by omega) (hws_mem w' hw') 0).1
    -- Helper to sum `(eps)^act` over `(msX, msY)` and simplify `((4/3)^s * (1/2)) * ((4/3)^m * (4/3)^l) * (2 * B) = ((4/3)^(s+m+l)) * B`!
    have hcombine_slots : ∀ (B : Rat),
        (∀ msX ∈ allSlotMaps r m, ∀ msY ∈ allSlotMaps r l,
          ∀ (tX tY : R), tX + tY ≤ R.ofRat (2 * B) * Q → tX + tY ≤ R.ofRat (2 * B) * Q) → True := fun _ _ => trivial
    have hslot_sum : ∀ (M : Rat) (F : List (SignedSlot r) → List (SignedSlot r) → R),
        (∀ msX ∈ allSlotMaps r m, ∀ msY ∈ allSlotMaps r l, F msX msY ≤ R.ofRat (2 * M) * Q) →
        R.ofRat (((4 : Rat) / 3) ^ s * ((1 : Rat) / 2)) *
          sumR (allSlotMaps r m) (fun msX => sumR (allSlotMaps r l) (fun msY =>
            R.ofRat ((eps r) ^ activeSlots msX * (eps r) ^ activeSlots msY) * F msX msY)) ≤
        R.ofRat (M * ((4 : Rat) / 3) ^ (s + m + l)) * Q := by
      intro M F hF
      have heps_p : (0 : Rat) < eps r := Rat.inv_pos.mpr (rat_pos_of_nat (by omega))
      have h1 : sumR (allSlotMaps r m) (fun msX => sumR (allSlotMaps r l) (fun msY =>
            R.ofRat ((eps r) ^ activeSlots msX * (eps r) ^ activeSlots msY) * F msX msY)) ≤
          sumR (allSlotMaps r m) (fun msX => sumR (allSlotMaps r l) (fun msY =>
            R.ofRat ((eps r) ^ activeSlots msX * (eps r) ^ activeSlots msY) * (R.ofRat (2 * M) * Q))) :=
        sumR_le (fun msX hmsX => sumR_le (fun msY hmsY =>
          R.mul_le_mul_of_nonneg_left (hF msX hmsX msY hmsY)
            ((R.ofRat_le_iff 0 _).mpr (Rat.mul_nonneg (Rat.le_of_lt (rat_pow_pos heps_p _)) (Rat.le_of_lt (rat_pow_pos heps_p _))))))
      have h2 : sumR (allSlotMaps r m) (fun msX => sumR (allSlotMaps r l) (fun msY =>
            R.ofRat ((eps r) ^ activeSlots msX * (eps r) ^ activeSlots msY) * (R.ofRat (2 * M) * Q))) =
          R.ofRat (((4 : Rat) / 3) ^ m * ((4 : Rat) / 3) ^ l * (2 * M)) * Q := by
        have hpull : sumR (allSlotMaps r m) (fun msX => sumR (allSlotMaps r l) (fun msY =>
              R.ofRat ((eps r) ^ activeSlots msX * (eps r) ^ activeSlots msY) * (R.ofRat (2 * M) * Q))) =
            sumR (allSlotMaps r m) (fun msX => sumR (allSlotMaps r l) (fun msY =>
              R.ofRat ((eps r) ^ activeSlots msX * (eps r) ^ activeSlots msY))) * (R.ofRat (2 * M) * Q) := by
          rw [sumR_congr (fun msX _ => sumR_mul_right _ _ _), sumR_mul_right]
        rw [hpull]
        have hrat_sum : sumR (allSlotMaps r m) (fun msX => sumR (allSlotMaps r l) (fun msY =>
              R.ofRat ((eps r) ^ activeSlots msX * (eps r) ^ activeSlots msY))) =
            R.ofRat (((4 : Rat) / 3) ^ m * ((4 : Rat) / 3) ^ l) := by
          have hs1 : ∀ (msX : List (SignedSlot r)), sumR (allSlotMaps r l) (fun msY => R.ofRat ((eps r) ^ activeSlots msX * (eps r) ^ activeSlots msY)) =
              R.ofRat ((eps r) ^ activeSlots msX * ((4 : Rat) / 3) ^ l) := fun msX => by
            rw [sumR_ofRat, sumRat_mul_left, sumRat_activeSlots_eq hr1 l]
          rw [sumR_congr (fun msX _ => hs1 msX), sumR_ofRat, sumRat_mul_right, sumRat_activeSlots_eq hr1 m]
        rw [hrat_sum, ← R.mul_assoc, ← R.ofRat_mul]
      rw [h2] at h1
      have hmul := R.mul_le_mul_of_nonneg_left h1
        ((R.ofRat_le_iff 0 _).mpr (Rat.mul_nonneg (Rat.le_of_lt (rat_pow_pos (by grind : (0 : Rat) < (4 : Rat) / 3) s)) (by grind : (0 : Rat) ≤ (1 : Rat) / 2)))
      rw [← R.mul_assoc, ← R.ofRat_mul] at hmul
      have hrat_eq : (((4 : Rat) / 3) ^ s * ((1 : Rat) / 2)) * (((4 : Rat) / 3) ^ m * ((4 : Rat) / 3) ^ l * (2 * M)) =
          M * ((4 : Rat) / 3) ^ (s + m + l) := by
        rw [rat_pow_add ((4 : Rat) / 3) (s + m) l, rat_pow_add ((4 : Rat) / 3) s m]; grind
      rwa [hrat_eq] at hmul
    -- Target `M` factor:
    let M : Rat := ((2 * A_sharp r : Nat) : Rat) * L_sq_bound r * ((fact s * (s + 1) : Nat) : Rat) *
        (2 * ρ) * (4 * p) ^ s * (((6 * r : Nat) : Rat) ^ (m + l - 1))
    have htarget_eq : M * ((4 : Rat) / 3) ^ (s + m + l) =
        ((2 * A_sharp r : Nat) : Rat) * L_sq_bound r * ((fact s * (s + 1) : Nat) : Rat) *
        (2 * ρ) * (4 * p) ^ s * ((4 : Rat) / 3) ^ (s + m + l) * (((6 * r : Nat) : Rat) ^ (m + l - 1)) := by
      dsimp only [M]; grind
    rw [← htarget_eq]
    have hfact_succ : (fact (s + 1) : Rat) = ((fact s * (s + 1) : Nat) : Rat) := by
      change (((s + 1) * fact s : Nat) : Rat) = _; rw [Nat.mul_comm]
    have hfact_le : (fact s : Rat) ≤ ((fact s * (s + 1) : Nat) : Rat) := by
      have : fact s ≤ fact s * (s + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos s)
      exact Rat.natCast_le_natCast.mpr this
    have hAL_nn : (0 : Rat) ≤ ((2 * A_sharp r : Nat) : Rat) * L_sq_bound r :=
      Rat.mul_nonneg (rat_nonneg_nat _) (by
        have hL1 : (0 : Rat) ≤ L_sq_bound r := by
          unfold L_sq_bound
          exact Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (rat_nonneg_nat _) (Rat.mul_nonneg (rat_nonneg_nat _) (rat_nonneg_nat _)))
            (Rat.mul_nonneg (Rat.le_of_lt (rat_pow_pos (rat_pos_of_nat (by omega)) _)) (Rat.le_of_lt (rat_pow_pos (rat_pos_of_nat (by omega)) _))))
            (sumRat_nonneg (fun k _ => Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos
              (rat_pos_of_nat (Nat.mul_pos (fact_pos k) (fact_pos (r - k))))
              (rat_pos_of_nat (Nat.mul_pos (fact_pos k) (fact_pos (r - k))))))))
        exact hL1)
    rcases hsingleton with ⟨j0, hj0, c0, hc0, hcol0⟩ | ⟨j0, hj0, c0, hc0, hcol0⟩
    · -- **Case 1: `X` has the singleton gain coordinate `(j0, c0)`!**
      let α : Rat := ((6 * r : Nat) : Rat) ^ l * (((6 * r : Nat) : Rat) ^ (m - 1))⁻¹ * (2 * ρ)⁻¹
      let αinv : Rat := ((6 * r : Nat) : Rat) ^ (m - 1) * (((6 * r : Nat) : Rat) ^ l)⁻¹ * (2 * ρ)
      have hα_pos : 0 < α := Rat.mul_pos (Rat.mul_pos (h6r_pow_pos l) (Rat.inv_pos.mpr (h6r_pow_pos (m - 1)))) (Rat.inv_pos.mpr h2ρ_pos)
      have hαinv_pos : 0 < αinv := Rat.mul_pos (Rat.mul_pos (h6r_pow_pos (m - 1)) (Rat.inv_pos.mpr (h6r_pow_pos l))) h2ρ_pos
      have hα_mul : α * αinv = 1 := by
        dsimp only [α, αinv]
        have h1 := Rat.mul_inv_cancel (((6 * r : Nat) : Rat) ^ l) (h6r_pow_ne l)
        have h2 := Rat.inv_mul_cancel (((6 * r : Nat) : Rat) ^ (m - 1)) (h6r_pow_ne (m - 1))
        have h3 := Rat.inv_mul_cancel (2 * ρ) h2ρ_ne
        calc (((6 * r : Nat) : Rat) ^ l * (((6 * r : Nat) : Rat) ^ (m - 1))⁻¹ * (2 * ρ)⁻¹) *
              (((6 * r : Nat) : Rat) ^ (m - 1) * (((6 * r : Nat) : Rat) ^ l)⁻¹ * (2 * ρ))
            = (((6 * r : Nat) : Rat) ^ l * (((6 * r : Nat) : Rat) ^ l)⁻¹) *
              (((((6 * r : Nat) : Rat) ^ (m - 1))⁻¹ * ((6 * r : Nat) : Rat) ^ (m - 1)) * ((2 * ρ)⁻¹ * (2 * ρ))) := by grind
          _ = 1 * (1 * 1) := by rw [h1, h2, h3]
          _ = 1 := by grind
      refine R.le_trans (hamgm_general α αinv hα_pos hαinv_pos hα_mul) (hslot_sum M _ (fun msX _ msY _ => ?_))
      have hgainX := gShiftAvg_gain_bound_of_singleton hq_prime hq hr1 V hV_inj hp hp_le c hm hsm hj0 hc0
        (padSlotMap_length r msX) (projXVec r s m l w0) hcol0 (wrest.map (projXVec r s m l))
        (fun v hv => by rw [List.mem_map] at hv; obtain ⟨w', hw', rfl⟩ := hv; exact (projX_and_drop_inProjPoolRay hq (by omega) (hwrest_mem w' hw') j0).2)
      have hextrY := gShiftAvg_extract_bound_of_ray hq_prime hq hr1 V hp hp_le c hsl (padSlotMap_length r msY) By hBy_ray
      have hm1 := R.mul_le_mul_of_nonneg_left hgainX ((R.ofRat_le_iff 0 α).mpr (Rat.le_of_lt hα_pos))
      have hm2 := R.mul_le_mul_of_nonneg_left hextrY ((R.ofRat_le_iff 0 αinv).mpr (Rat.le_of_lt hαinv_pos))
      rw [← R.mul_assoc, ← R.ofRat_mul] at hm1 hm2
      have hX_rat : α * (((2 * A_sharp r : Nat) : Rat) * (fact (s + 1) : Rat) * (4 * p) ^ (s + 1) * L_sq_bound r *
            (((6 * r : Nat) : Rat) ^ (m - 1) * ((6 * r : Nat) : Rat) ^ (m - 1))) = M := by
        dsimp only [α, M, p]; rw [hfact_succ, Rat.pow_succ (4 * (ρ * ρ)) s]
        have hexp : ((6 * r : Nat) : Rat) ^ (m + l - 1) = ((6 * r : Nat) : Rat) ^ (m - 1) * ((6 * r : Nat) : Rat) ^ l := by
          have : m + l - 1 = (m - 1) + l := by omega
          rw [this, rat_pow_add]
        rw [hexp]
        have hc1 := Rat.inv_mul_cancel (((6 * r : Nat) : Rat) ^ (m - 1)) (h6r_pow_ne (m - 1))
        have hc2 := Rat.inv_mul_cancel (2 * ρ) h2ρ_ne
        have h4 : (4 * (ρ * ρ)) ^ s * (4 * (ρ * ρ)) = (4 * (ρ * ρ)) ^ s * ((2 * ρ) * (2 * ρ)) := by grind
        rw [h4]
        calc ((6 * r : Nat) : Rat) ^ l * (((6 * r : Nat) : Rat) ^ (m - 1))⁻¹ * (2 * ρ)⁻¹ *
              (((2 * A_sharp r : Nat) : Rat) * ((fact s * (s + 1) : Nat) : Rat) *
                ((4 * (ρ * ρ)) ^ s * ((2 * ρ) * (2 * ρ))) * L_sq_bound r *
                (((6 * r : Nat) : Rat) ^ (m - 1) * ((6 * r : Nat) : Rat) ^ (m - 1)))
            = ((2 * A_sharp r : Nat) : Rat) * L_sq_bound r * ((fact s * (s + 1) : Nat) : Rat) *
                ((2 * ρ)⁻¹ * (2 * ρ)) * (2 * ρ) * (4 * (ρ * ρ)) ^ s *
                (((((6 * r : Nat) : Rat) ^ (m - 1))⁻¹ * ((6 * r : Nat) : Rat) ^ (m - 1)) *
                 (((6 * r : Nat) : Rat) ^ (m - 1) * ((6 * r : Nat) : Rat) ^ l)) := by grind
          _ = ((2 * A_sharp r : Nat) : Rat) * L_sq_bound r * ((fact s * (s + 1) : Nat) : Rat) *
                1 * (2 * ρ) * (4 * (ρ * ρ)) ^ s * (1 * (((6 * r : Nat) : Rat) ^ (m - 1) * ((6 * r : Nat) : Rat) ^ l)) := by rw [hc1, hc2]
          _ = _ := by grind
      have hY_rat : αinv * (((2 * A_sharp r : Nat) : Rat) * (fact s : Rat) * (4 * p) ^ s * L_sq_bound r *
            (((6 * r : Nat) : Rat) ^ l * ((6 * r : Nat) : Rat) ^ l)) ≤ M := by
        have hsimpl : αinv * (((2 * A_sharp r : Nat) : Rat) * (fact s : Rat) * (4 * p) ^ s * L_sq_bound r *
              (((6 * r : Nat) : Rat) ^ l * ((6 * r : Nat) : Rat) ^ l)) =
            ((2 * A_sharp r : Nat) : Rat) * L_sq_bound r * (fact s : Rat) *
              (2 * ρ) * (4 * p) ^ s * (((6 * r : Nat) : Rat) ^ (m + l - 1)) := by
          dsimp only [αinv]
          have hexp : ((6 * r : Nat) : Rat) ^ (m + l - 1) = ((6 * r : Nat) : Rat) ^ (m - 1) * ((6 * r : Nat) : Rat) ^ l := by
            have : m + l - 1 = (m - 1) + l := by omega
            rw [this, rat_pow_add]
          rw [hexp]
          have hc1 := Rat.inv_mul_cancel (((6 * r : Nat) : Rat) ^ l) (h6r_pow_ne l)
          calc ((6 * r : Nat) : Rat) ^ (m - 1) * (((6 * r : Nat) : Rat) ^ l)⁻¹ * (2 * ρ) *
                (((2 * A_sharp r : Nat) : Rat) * (fact s : Rat) * (4 * p) ^ s * L_sq_bound r *
                  (((6 * r : Nat) : Rat) ^ l * ((6 * r : Nat) : Rat) ^ l))
              = ((2 * A_sharp r : Nat) : Rat) * L_sq_bound r * (fact s : Rat) * (2 * ρ) * (4 * p) ^ s *
                  (((((6 * r : Nat) : Rat) ^ l)⁻¹ * ((6 * r : Nat) : Rat) ^ l) *
                   (((6 * r : Nat) : Rat) ^ (m - 1) * ((6 * r : Nat) : Rat) ^ l)) := by grind
            _ = ((2 * A_sharp r : Nat) : Rat) * L_sq_bound r * (fact s : Rat) * (2 * ρ) * (4 * p) ^ s *
                  (1 * (((6 * r : Nat) : Rat) ^ (m - 1) * ((6 * r : Nat) : Rat) ^ l)) := by rw [hc1]
            _ = _ := by grind
        rw [hsimpl]; dsimp only [M]
        have hpos_tail : (0 : Rat) ≤ (2 * ρ) * (4 * p) ^ s * ((6 * r : Nat) : Rat) ^ (m + l - 1) :=
          Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt h2ρ_pos) (Rat.le_of_lt (rat_pow_pos (Rat.mul_pos (by decide) hp) s)))
            (Rat.le_of_lt (h6r_pow_pos _))
        have h1 := Rat.mul_le_mul_of_nonneg_left hfact_le hAL_nn
        have h2 := Rat.mul_le_mul_of_nonneg_right h1 hpos_tail
        have hre1 : ((2 * A_sharp r : Nat) : Rat) * L_sq_bound r * (fact s : Rat) *
            ((2 * ρ) * (4 * p) ^ s * ((6 * r : Nat) : Rat) ^ (m + l - 1)) =
            ((2 * A_sharp r : Nat) : Rat) * L_sq_bound r * (fact s : Rat) *
            (2 * ρ) * (4 * p) ^ s * ((6 * r : Nat) : Rat) ^ (m + l - 1) := by grind
        have hre2 : ((2 * A_sharp r : Nat) : Rat) * L_sq_bound r * ((fact s * (s + 1) : Nat) : Rat) *
            ((2 * ρ) * (4 * p) ^ s * ((6 * r : Nat) : Rat) ^ (m + l - 1)) =
            ((2 * A_sharp r : Nat) : Rat) * L_sq_bound r * ((fact s * (s + 1) : Nat) : Rat) *
            (2 * ρ) * (4 * p) ^ s * ((6 * r : Nat) : Rat) ^ (m + l - 1) := by grind
        rwa [hre1, hre2] at h2
      rw [hX_rat] at hm1
      have hm2' := R.le_trans hm2 (R.mul_le_mul_of_nonneg_right ((R.ofRat_le_iff _ _).mpr hY_rat) hQ_nn)
      have hsum := R.add_le_add hm1 hm2'
      have h2M : R.ofRat M * Q + R.ofRat M * Q = R.ofRat (2 * M) * Q := by
        rw [← R.add_mul, ← R.ofRat_add]; congr 1; congr 1; grind
      rwa [h2M] at hsum
    · -- **Case 2: `Y` has the singleton gain coordinate `(j0, c0)` (completely symmetric)!**
      let α : Rat := ((6 * r : Nat) : Rat) ^ (l - 1) * (((6 * r : Nat) : Rat) ^ m)⁻¹ * (2 * ρ)
      let αinv : Rat := ((6 * r : Nat) : Rat) ^ m * (((6 * r : Nat) : Rat) ^ (l - 1))⁻¹ * (2 * ρ)⁻¹
      have hα_pos : 0 < α := Rat.mul_pos (Rat.mul_pos (h6r_pow_pos (l - 1)) (Rat.inv_pos.mpr (h6r_pow_pos m))) h2ρ_pos
      have hαinv_pos : 0 < αinv := Rat.mul_pos (Rat.mul_pos (h6r_pow_pos m) (Rat.inv_pos.mpr (h6r_pow_pos (l - 1)))) (Rat.inv_pos.mpr h2ρ_pos)
      have hα_mul : α * αinv = 1 := by
        dsimp only [α, αinv]
        have h1 := Rat.mul_inv_cancel (((6 * r : Nat) : Rat) ^ (l - 1)) (h6r_pow_ne (l - 1))
        have h2 := Rat.inv_mul_cancel (((6 * r : Nat) : Rat) ^ m) (h6r_pow_ne m)
        have h3 := Rat.mul_inv_cancel (2 * ρ) h2ρ_ne
        calc (((6 * r : Nat) : Rat) ^ (l - 1) * (((6 * r : Nat) : Rat) ^ m)⁻¹ * (2 * ρ)) *
              (((6 * r : Nat) : Rat) ^ m * (((6 * r : Nat) : Rat) ^ (l - 1))⁻¹ * (2 * ρ)⁻¹)
            = (((6 * r : Nat) : Rat) ^ (l - 1) * (((6 * r : Nat) : Rat) ^ (l - 1))⁻¹) *
              (((((6 * r : Nat) : Rat) ^ m)⁻¹ * ((6 * r : Nat) : Rat) ^ m) * ((2 * ρ) * (2 * ρ)⁻¹)) := by grind
          _ = 1 * (1 * 1) := by rw [h1, h2, h3]
          _ = 1 := by grind
      refine R.le_trans (hamgm_general α αinv hα_pos hαinv_pos hα_mul) (hslot_sum M _ (fun msX _ msY _ => ?_))
      have hextrX := gShiftAvg_extract_bound_of_ray hq_prime hq hr1 V hp hp_le c hsm (padSlotMap_length r msX) Bx hBx_ray
      have hgainY := gShiftAvg_gain_bound_of_singleton hq_prime hq hr1 V hV_inj hp hp_le c hl hsl hj0 hc0
        (padSlotMap_length r msY) (projYVec r s m l w0) hcol0 (wrest.map (projYVec r s m l))
        (fun v hv => by rw [List.mem_map] at hv; obtain ⟨w', hw', rfl⟩ := hv; exact (projY_and_drop_inProjPoolRay hq (by omega) (hwrest_mem w' hw') j0).2)
      have hm1 := R.mul_le_mul_of_nonneg_left hextrX ((R.ofRat_le_iff 0 α).mpr (Rat.le_of_lt hα_pos))
      have hm2 := R.mul_le_mul_of_nonneg_left hgainY ((R.ofRat_le_iff 0 αinv).mpr (Rat.le_of_lt hαinv_pos))
      rw [← R.mul_assoc, ← R.ofRat_mul] at hm1 hm2
      have hX_rat : α * (((2 * A_sharp r : Nat) : Rat) * (fact s : Rat) * (4 * p) ^ s * L_sq_bound r *
            (((6 * r : Nat) : Rat) ^ m * ((6 * r : Nat) : Rat) ^ m)) ≤ M := by
        have hsimpl : α * (((2 * A_sharp r : Nat) : Rat) * (fact s : Rat) * (4 * p) ^ s * L_sq_bound r *
              (((6 * r : Nat) : Rat) ^ m * ((6 * r : Nat) : Rat) ^ m)) =
            ((2 * A_sharp r : Nat) : Rat) * L_sq_bound r * (fact s : Rat) *
              (2 * ρ) * (4 * p) ^ s * (((6 * r : Nat) : Rat) ^ (m + l - 1)) := by
          dsimp only [α]
          have hexp : ((6 * r : Nat) : Rat) ^ (m + l - 1) = ((6 * r : Nat) : Rat) ^ (l - 1) * ((6 * r : Nat) : Rat) ^ m := by
            have : m + l - 1 = (l - 1) + m := by omega
            rw [this, rat_pow_add]
          rw [hexp]
          have hc1 := Rat.inv_mul_cancel (((6 * r : Nat) : Rat) ^ m) (h6r_pow_ne m)
          calc ((6 * r : Nat) : Rat) ^ (l - 1) * (((6 * r : Nat) : Rat) ^ m)⁻¹ * (2 * ρ) *
                (((2 * A_sharp r : Nat) : Rat) * (fact s : Rat) * (4 * p) ^ s * L_sq_bound r *
                  (((6 * r : Nat) : Rat) ^ m * ((6 * r : Nat) : Rat) ^ m))
              = ((2 * A_sharp r : Nat) : Rat) * L_sq_bound r * (fact s : Rat) * (2 * ρ) * (4 * p) ^ s *
                  (((((6 * r : Nat) : Rat) ^ m)⁻¹ * ((6 * r : Nat) : Rat) ^ m) *
                   (((6 * r : Nat) : Rat) ^ (l - 1) * ((6 * r : Nat) : Rat) ^ m)) := by grind
            _ = ((2 * A_sharp r : Nat) : Rat) * L_sq_bound r * (fact s : Rat) * (2 * ρ) * (4 * p) ^ s *
                  (1 * (((6 * r : Nat) : Rat) ^ (l - 1) * ((6 * r : Nat) : Rat) ^ m)) := by rw [hc1]
            _ = _ := by grind
        rw [hsimpl]; dsimp only [M]
        have hpos_tail : (0 : Rat) ≤ (2 * ρ) * (4 * p) ^ s * ((6 * r : Nat) : Rat) ^ (m + l - 1) :=
          Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt h2ρ_pos) (Rat.le_of_lt (rat_pow_pos (Rat.mul_pos (by decide) hp) s)))
            (Rat.le_of_lt (h6r_pow_pos _))
        have h1 := Rat.mul_le_mul_of_nonneg_left hfact_le hAL_nn
        have h2 := Rat.mul_le_mul_of_nonneg_right h1 hpos_tail
        have hre1 : ((2 * A_sharp r : Nat) : Rat) * L_sq_bound r * (fact s : Rat) *
            ((2 * ρ) * (4 * p) ^ s * ((6 * r : Nat) : Rat) ^ (m + l - 1)) =
            ((2 * A_sharp r : Nat) : Rat) * L_sq_bound r * (fact s : Rat) *
            (2 * ρ) * (4 * p) ^ s * ((6 * r : Nat) : Rat) ^ (m + l - 1) := by grind
        have hre2 : ((2 * A_sharp r : Nat) : Rat) * L_sq_bound r * ((fact s * (s + 1) : Nat) : Rat) *
            ((2 * ρ) * (4 * p) ^ s * ((6 * r : Nat) : Rat) ^ (m + l - 1)) =
            ((2 * A_sharp r : Nat) : Rat) * L_sq_bound r * ((fact s * (s + 1) : Nat) : Rat) *
            (2 * ρ) * (4 * p) ^ s * ((6 * r : Nat) : Rat) ^ (m + l - 1) := by grind
        rwa [hre1, hre2] at h2
      have hY_rat : αinv * (((2 * A_sharp r : Nat) : Rat) * (fact (s + 1) : Rat) * (4 * p) ^ (s + 1) * L_sq_bound r *
            (((6 * r : Nat) : Rat) ^ (l - 1) * ((6 * r : Nat) : Rat) ^ (l - 1))) = M := by
        dsimp only [αinv, M, p]; rw [hfact_succ, Rat.pow_succ (4 * (ρ * ρ)) s]
        have hexp : ((6 * r : Nat) : Rat) ^ (m + l - 1) = ((6 * r : Nat) : Rat) ^ (l - 1) * ((6 * r : Nat) : Rat) ^ m := by
          have : m + l - 1 = (l - 1) + m := by omega
          rw [this, rat_pow_add]
        rw [hexp]
        have hc1 := Rat.inv_mul_cancel (((6 * r : Nat) : Rat) ^ (l - 1)) (h6r_pow_ne (l - 1))
        have hc2 := Rat.inv_mul_cancel (2 * ρ) h2ρ_ne
        have h4 : (4 * (ρ * ρ)) ^ s * (4 * (ρ * ρ)) = (4 * (ρ * ρ)) ^ s * ((2 * ρ) * (2 * ρ)) := by grind
        rw [h4]
        calc ((6 * r : Nat) : Rat) ^ m * (((6 * r : Nat) : Rat) ^ (l - 1))⁻¹ * (2 * ρ)⁻¹ *
              (((2 * A_sharp r : Nat) : Rat) * ((fact s * (s + 1) : Nat) : Rat) *
                ((4 * (ρ * ρ)) ^ s * ((2 * ρ) * (2 * ρ))) * L_sq_bound r *
                (((6 * r : Nat) : Rat) ^ (l - 1) * ((6 * r : Nat) : Rat) ^ (l - 1)))
            = ((2 * A_sharp r : Nat) : Rat) * L_sq_bound r * ((fact s * (s + 1) : Nat) : Rat) *
                ((2 * ρ)⁻¹ * (2 * ρ)) * (2 * ρ) * (4 * (ρ * ρ)) ^ s *
                (((((6 * r : Nat) : Rat) ^ (l - 1))⁻¹ * ((6 * r : Nat) : Rat) ^ (l - 1)) *
                 (((6 * r : Nat) : Rat) ^ (l - 1) * ((6 * r : Nat) : Rat) ^ m)) := by grind
          _ = ((2 * A_sharp r : Nat) : Rat) * L_sq_bound r * ((fact s * (s + 1) : Nat) : Rat) *
                1 * (2 * ρ) * (4 * (ρ * ρ)) ^ s * (1 * (((6 * r : Nat) : Rat) ^ (l - 1) * ((6 * r : Nat) : Rat) ^ m)) := by rw [hc1, hc2]
          _ = _ := by grind
      rw [hY_rat] at hm2
      have hm1' := R.le_trans hm1 (R.mul_le_mul_of_nonneg_right ((R.ofRat_le_iff _ _).mpr hX_rat) hQ_nn)
      have hsum := R.add_le_add hm1' hm2
      have h2M : R.ofRat M * Q + R.ofRat M * Q = R.ofRat (2 * M) * Q := by
        rw [← R.add_mul, ← R.ofRat_add]; congr 1; congr 1; grind
      rwa [h2M] at hsum

/-! ## Section 4. Masked Overlap Panel Decomposition & Master PSD Theorem -/

/-- Monotonicity of `hasGroup3AP` under subset inclusion. -/
theorem hasGroup3AP_mono {q n : Nat} {V : List (Fin n → Nat)} {A B : List Nat}
    (hsub : ∀ x ∈ A, x ∈ B) (h3 : hasGroup3AP q n V A = true) :
    hasGroup3AP q n V B = true := by
  unfold hasGroup3AP at h3 ⊢
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h3 ⊢
  obtain ⟨i, hi, j, hj, k, hk, hdist, hmatch⟩ := h3
  exact ⟨i, hsub i hi, j, hsub j hj, k, hsub k hk, hdist, hmatch⟩

/-- Helper: sum of a permutation-invariant function over sorted `subsetsOfSize N m` equals
    `(m!)⁻¹` times sum over ordered `tuplesMod N m` restricted to `x.Nodup`! -/
theorem sumR_subsetsOfSize_eq_inv_fact_tuplesMod {N m : Nat} (F : List Nat → R) :
    sumR (subsetsOfSize N m) F =
      R.ofRat ((fact m : Rat)⁻¹) * sumR (tuplesMod N m) (fun x => if x.Nodup then F (sortList x) else 0) := by
  have hfm_ne : (fact m : Rat) ≠ 0 := by
    have hp := rat_pos_of_nat (fact_pos m); intro e; rw [e] at hp; exact Rat.lt_irrefl hp
  -- Group `tuplesMod N m` by `H = sortList x ∈ subsetsOfSize N m`: each `H` occurs `fact m` times!
  have hgroup : sumR (tuplesMod N m) (fun x => if x.Nodup then F (sortList x) else 0) =
      R.ofRat (fact m : Rat) * sumR (subsetsOfSize N m) F := by
    have hsplit : sumR (tuplesMod N m) (fun x => if x.Nodup then F (sortList x) else 0) =
        sumR (tuplesMod N m) (fun x => sumR (subsetsOfSize N m) (fun H => if x.Nodup ∧ sortList x = H then F H else 0)) := by
      apply sumR_congr; intro x hx
      have hx_spec := mem_tuplesMod_iff.mp hx
      by_cases hnd : x.Nodup
      · simp only [hnd, ite_true, true_and]
        have hHmem : sortList x ∈ subsetsOfSize N m := mem_subsetsOfSize_iff.mpr
          ⟨by rw [sortList_length_of_nodup hnd, hx_spec.1], sortList_pairwise x, fun v hv => hx_spec.2 v ((mem_sortList_iff x v).mp hv)⟩
        have hpick : ∀ (L : List (List Nat)), L.Nodup → sortList x ∈ L →
            sumR L (fun H => if sortList x = H then F H else 0) = F (sortList x) := by
          intro L; induction L with
          | nil => intro _ hm; cases hm
          | cons y ys ih =>
            intro hndL hmL; rw [List.nodup_cons] at hndL
            by_cases hy : sortList x = y
            · subst hy
              have h0 : ∀ M : List (List Nat), sortList x ∉ M → sumR M (fun H => if sortList x = H then F H else 0) = 0 := by
                intro M; induction M with
                | nil => intro _; rfl
                | cons z zs ihz =>
                  intro hni; have hne : sortList x ≠ z := fun e => hni (e ▸ List.mem_cons_self ..)
                  simp [sumR, hne, R.zero_add, ihz (fun e => hni (List.mem_cons_of_mem z e))]
              simp [sumR, h0 ys hndL.1, R.add_zero]
            · have hm' : sortList x ∈ ys := by rcases List.mem_cons.mp hmL with rfl | h'; exact absurd rfl hy; exact h'
              simp [sumR, hy, R.zero_add, ih hndL.2 hm']
        exact (hpick (subsetsOfSize N m) (subsetsOfSize_nodup N m) hHmem).symm
      · simp only [hnd, ite_false, false_and]
        have h0 : ∀ L : List (List Nat), sumR L (fun _ => (0 : R)) = 0 := by
          intro L; induction L with | nil => rfl | cons _ _ ih => simp [sumR, R.zero_add, ih]
        exact (h0 _).symm
    rw [hsplit, sumR_swap, ← sumR_mul_left]
    apply sumR_congr; intro H hH
    have hHspec := mem_subsetsOfSize_iff.mp hH
    have hcnt : sumR (tuplesMod N m) (fun x => if x.Nodup ∧ sortList x = H then F H else 0) =
        R.ofRat ((((tuplesMod N m).filter (fun x => decide (x.Nodup ∧ sortList x = H))).length : Nat) : Rat) * F H := by
      have hgen : ∀ (L : List (List Nat)),
          sumR L (fun x => if x.Nodup ∧ sortList x = H then F H else 0) =
          R.ofRat (((L.filter (fun x => decide (x.Nodup ∧ sortList x = H))).length : Nat) : Rat) * F H := by
        intro L; induction L with
        | nil => simp [sumR, R_ofRat_zero, R.zero_mul]
        | cons x xs ih =>
          by_cases hc : x.Nodup ∧ sortList x = H
          · rw [sumR_cons, ite_eq_left hc, ih, List.filter_cons, decide_eq_true hc]
            simp only [ite_true, List.length_cons]
            have h1 : ((((xs.filter (fun x => decide (x.Nodup ∧ sortList x = H))).length + 1 : Nat) : Rat)) =
                1 + ((xs.filter (fun x => decide (x.Nodup ∧ sortList x = H))).length : Rat) := by rw [Rat.natCast_add]; grind
            rw [h1, R.ofRat_add, R.add_mul, R_ofRat_one, R.one_mul]
          · rw [sumR_cons, ite_eq_right hc, R.zero_add, ih, List.filter_cons, decide_eq_false hc]
            simp only [Bool.false_eq_true, ite_false]
      exact hgen (tuplesMod N m)
    rw [hcnt, count_ordered_perms_eq_fact N m H hHspec.1 hHspec.2.1 hHspec.2.2]
  rw [hgroup, ← R.mul_assoc, ← R.ofRat_mul, Rat.inv_mul_cancel _ hfm_ne, R_ofRat_one, R.one_mul]

/-- **Master PSD Theorem (`maskedMomentRat_psd`)**:
    For ALL `r ≥ 1`, ALL odd primes `q ≥ 3`, ALL dimensions `n`, ALL injective vertex lists `V ⊆ F_q^n`,
    and ALL integer test vectors `v : List Nat → Int`:
    `0 ≤ ∑_{I, J ∈ subsetsLe V.length r} v(I) v(J) * maskedMomentRat(r, q, V, p_sharp r, I ∪ J)`! -/
theorem maskedMomentRat_psd {q r n : Nat} (hq_prime : IsPrime q) (hq : 3 ≤ q) (hr : 1 ≤ r)
    (V : List (Fin n → Nat))
    (hV_inj : ∀ i j, i < V.length → j < V.length → (∀ c : Fin n, (V.getD i (fun _ => 0)) c % q = (V.getD j (fun _ => 0)) c % q) → i = j)
    (v : List Nat → Int) :
    0 ≤ sumR (subsetsLe V.length r) (fun I =>
          sumR (subsetsLe V.length r) (fun J =>
            R.ofInt (v I) * R.ofInt (v J) * R.ofRat (maskedMomentRat (r := r) hq V (p_sharp r) (unionSorted I J)))) := by
  let N := V.length
  let p := p_sharp r
  have hp : 0 < p := p_sharp_pos hr
  have hp_le : p ≤ (3 : Rat) / 16 := p_sharp_le_3_16 hr
  let c : List Nat → R := fun I => if hasGroup3AP q n V I then 0 else R.ofInt (v I)
  let b : List Nat → R := fun I => R.ofRat (p ^ I.length) * c I
  let fOf (t : Rat) (ω : Fin r → Fin n → Nat) (ζ : List Nat) (idx : Nat) : R :=
    fVal q r n t ω ζ (V.getD idx (fun _ => 0))
  let Q : R := avgAll q r n (fun t ω ζ =>
    sumR (subsetsLe N r) (fun I => sumR (subsetsLe N r) (fun J =>
      c I * c J * prodR (unionSorted I J) (fun idx => R.ofRat p * fOf t ω ζ idx))))
  let E : R := avgAll q r n (fun t ω ζ =>
    sumR (subsetsLe N r) (fun I => sumR (subsetsLe N r) (fun J =>
      if hasGroup3AP q n V (unionSorted I J) then
        c I * c J * prodR (unionSorted I J) (fun idx => R.ofRat p * fOf t ω ζ idx)
      else 0)))
  have hQ_nn : 0 ≤ Q := (unmasked_Q_nonneg_and_sum_G_sq_le hq hr V hp hp_le c).1
  -- Step 1: Show the masked quadratic form equals `Q - E` IDENTICALLY!
  have hQ_minus_E : sumR (subsetsLe N r) (fun I => sumR (subsetsLe N r) (fun J =>
        R.ofInt (v I) * R.ofInt (v J) * R.ofRat (maskedMomentRat (r := r) hq V p (unionSorted I J)))) = Q - E := by
    have hsum_avg : ∀ {α : Type} (L : List α) (F : α → Rat → (Fin r → Fin n → Nat) → List Nat → R),
        sumR L (fun a => avgAll q r n (F a)) = avgAll q r n (fun t ω ζ => sumR L (fun a => F a t ω ζ)) := by
      intro _ L F; induction L with
      | nil => exact (avgAll_const hq 0).symm
      | cons a as ih => rw [sumR_cons, ih, ← avgAll_add]; rfl
    have havg_sub : ∀ (F G : Rat → (Fin r → Fin n → Nat) → List Nat → R),
        avgAll q r n F - avgAll q r n G = avgAll q r n (fun t ω ζ => F t ω ζ - G t ω ζ) := by
      intro F G
      have hneg : -(avgAll q r n G) = avgAll q r n (fun t ω ζ => -(G t ω ζ)) := by
        have h1 := avgAll_mul_left q r n (-1) G
        simp only [R.neg_mul, R.one_mul] at h1; exact h1.symm
      rw [R.sub_eq_add_neg, hneg, ← avgAll_add]
      exact avgAll_congr q r n (fun _ _ _ _ _ _ => (R.sub_eq_add_neg _ _).symm)
    have hterm : ∀ I ∈ subsetsLe N r, ∀ J ∈ subsetsLe N r,
        R.ofInt (v I) * R.ofInt (v J) * R.ofRat (maskedMomentRat (r := r) hq V p (unionSorted I J)) =
        avgAll q r n (fun t ω ζ =>
          c I * c J * prodR (unionSorted I J) (fun idx => R.ofRat p * fOf t ω ζ idx) -
          if hasGroup3AP q n V (unionSorted I J) then
            c I * c J * prodR (unionSorted I J) (fun idx => R.ofRat p * fOf t ω ζ idx)
          else 0) := by
      intro I _ J _
      by_cases h3 : hasGroup3AP q n V (unionSorted I J) = true
      · unfold maskedMomentRat; simp only [h3, ite_true, R_ofRat_zero, R.mul_zero, R.sub_self]
        exact (avgAll_const hq 0).symm
      · have hf := Bool.eq_false_iff.mpr h3
        have hfI : hasGroup3AP q n V I = false := Bool.eq_false_iff.mpr (fun ht =>
          h3 (hasGroup3AP_mono (fun z hz => (mem_unionSorted_iff I J z).mpr (Or.inl hz)) ht))
        have hfJ : hasGroup3AP q n V J = false := Bool.eq_false_iff.mpr (fun ht =>
          h3 (hasGroup3AP_mono (fun z hz => (mem_unionSorted_iff I J z).mpr (Or.inr hz)) ht))
        unfold maskedMomentRat; simp only [hf, Bool.false_eq_true, ite_false]
        rw [rawMomentRat_spec (r := r)]
        dsimp only [c]; simp only [hfI, hfJ, Bool.false_eq_true, ite_false]
        rw [← avgAll_mul_left]
        exact avgAll_congr q r n (fun _ _ _ _ _ _ => by rw [R.sub_eq_add_neg, R_neg_zero, R.add_zero])
    rw [sumR_congr (fun I hI => sumR_congr (fun J hJ => hterm I hI J hJ))]
    rw [sumR_congr (fun I _ => hsum_avg (subsetsLe N r) _), hsum_avg (subsetsLe N r)]
    dsimp only [Q, E]; rw [havg_sub]
    apply avgAll_congr; intro t _ w _ ζ _
    have hsub_sum : ∀ {α : Type} (L : List α) (f1 f2 : α → R), sumR L (fun a => f1 a - f2 a) = sumR L f1 - sumR L f2 := by
      intro _ L f1 f2; induction L with
      | nil => simp [sumR, R.sub_self]
      | cons a as ih =>
        rw [sumR_cons, ih, sumR_cons, sumR_cons, R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add]
        rw [R.add_assoc, ← R.add_assoc (-(f2 a)) (sumR as f1), R.add_comm (-(f2 a)) (sumR as f1), R.add_assoc, ← R.add_assoc]
    rw [sumR_congr (fun I _ => hsub_sum (subsetsLe N r) _ _), hsub_sum (subsetsLe N r)]
  rw [hQ_minus_E]
  -- Case 1: `r = 1` ⇒ `|I ∪ J| ≤ 2 < 3`, so `E = 0` and `Q - E = Q ≥ 0`!
  by_cases hr1 : r ≤ 1
  · have hE0 : E = 0 := by
      dsimp only [E]
      have h0 : ∀ t ∈ tGrid r, ∀ w ∈ tuplesMod q (r * n), ∀ ζ ∈ tuplesMod 4 r,
          sumR (subsetsLe N r) (fun I => sumR (subsetsLe N r) (fun J =>
            if hasGroup3AP q n V (unionSorted I J) then
              c I * c J * prodR (unionSorted I J) (fun idx => R.ofRat p * fOf t (freqAt r n w) ζ idx)
            else 0)) = 0 := by
        intro t _ w _ ζ _
        have hz : ∀ (L : List (List Nat)) (g : List Nat → R), (∀ x ∈ L, g x = 0) → sumR L g = 0 := by
          intro L g hg; induction L with | nil => rfl | cons x xs ih => simp [sumR, hg x (List.mem_cons_self ..), ih (fun y hy => hg y (List.mem_cons_of_mem x hy)), R.zero_add]
        apply hz; intro I hI; apply hz; intro J hJ
        have hlen : (unionSorted I J).length ≤ 2 := by
          have := unionSorted_length_le I J
          have h1 := (mem_subsetsLe_iff.mp hI).1
          have h2 := (mem_subsetsLe_iff.mp hJ).1; omega
        have hno3 : hasGroup3AP q n V (unionSorted I J) = false := by
          apply Bool.eq_false_iff.mpr; intro ht
          unfold hasGroup3AP at ht; simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ht
          obtain ⟨i, hi, j, hj, k, hk, ⟨hij, hjk, hik⟩, _⟩ := ht
          have hnd : (unionSorted I J).Nodup := (unionSorted_pairwise (mem_subsetsLe_iff.mp hI).2.1 (mem_subsetsLe_iff.mp hJ).2.1).imp (fun h => Nat.ne_of_lt h)
          have h3 : [i, j, k].length ≤ (unionSorted I J).length := by
            apply nodup_length_le_of_subset
            · simp [hij, hjk, hik]
            · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl <;> assumption
          simp at h3; omega
        simp [hno3]
      rw [avgAll_congr q r n (G := fun _ _ _ => (0 : R)) (fun t ht w hw ζ hζ => h0 t ht w hw ζ hζ), avgAll_const hq 0]
    rw [hE0, R.sub_eq_add_neg, R_neg_zero, R.add_zero]; exact hQ_nn
  -- Case 2: `r ≥ 2` ⇒ prove `E ≤ (1/2) * Q`, so `Q - E ≥ (1/2) * Q ≥ 0`!
  · have hr2 : 2 ≤ r := by omega
    have hC2 : (2 : Rat) ≤ C_sharp r := C_sharp_ge_two hr2
    have hC_pos : (0 : Rat) < C_sharp r := by grind
    have hC_ne : C_sharp r ≠ 0 := fun e => by rw [e] at hC_pos; exact Rat.lt_irrefl hC_pos
    let ρ : Rat := (2 * C_sharp r)⁻¹
    have hρ_pos : 0 < ρ := Rat.inv_pos.mpr (Rat.mul_pos (by decide) hC_pos)
    have hp_eq_ρ2 : p = ρ * ρ := by
      dsimp only [p, p_sharp, ρ]
      simp only [hr1, ite_false]
      have h2ne : (2 : Rat) ≠ 0 := by decide
      have h2C_ne : 2 * C_sharp r ≠ 0 := fun e => by
        have hp' := Rat.mul_pos (by decide : (0 : Rat) < 2) hC_pos; rw [e] at hp'; exact Rat.lt_irrefl hp'
      have h4CC : 4 * C_sharp r * C_sharp r = (2 * C_sharp r) * (2 * C_sharp r) := by grind
      rw [h4CC, rat_mul_inv h2C_ne h2C_ne]
    -- Step 2a: Expand `E` over active crossing panels `(s ∈ range r, m ∈ 1..r-s, l ∈ 1..r-s)` and ordered tuples `(h, x, y)`!
    let wH (t : Rat) (ω : Fin r → Fin n → Nat) (ζ : List Nat) (h : List Nat) : R :=
      prodR h (fun v => fOf t ω ζ v * (1 - R.ofRat p * fOf t ω ζ v))
    have hE_panels : E =
        sumR (List.range r) (fun s =>
          sumR ((List.range (r - s)).map (· + 1)) (fun m =>
            sumR ((List.range (r - s)).map (· + 1)) (fun l =>
              R.ofRat (((fact s * fact m * fact l : Nat) : Rat)⁻¹ * (p ^ s)⁻¹) *
                avgAll q r n (fun t ω ζ =>
                  sumR (tuplesMod N s) (fun h => wH t ω ζ h *
                    sumR (tuplesMod N m) (fun x => sumR (tuplesMod N l) (fun y =>
                      bTuple N r b h x * bTuple N r b h y *
                      prodR (List.finRange m) (fun j => fOf t ω ζ (x.getD j.val 0)) *
                      prodR (List.finRange l) (fun j => fOf t ω ζ (y.getD j.val 0)) *
                      (if hasGroup3AP q n V (unionSorted (sortList (h ++ x)) (sortList (h ++ y))) then (1 : R) else 0)))))))) := by
      -- Prove pointwise inside `avgAll` for any `f : Nat → R`, then lift via `avgAll` linearity!
      have hpt_expand : ∀ (f : Nat → R),
          sumR (subsetsLe N r) (fun I => sumR (subsetsLe N r) (fun J =>
            if hasGroup3AP q n V (unionSorted I J) then c I * c J * prodR (unionSorted I J) (fun idx => R.ofRat p * f idx) else 0)) =
          sumR (List.range r) (fun s =>
            sumR ((List.range (r - s)).map (· + 1)) (fun m =>
              sumR ((List.range (r - s)).map (· + 1)) (fun l =>
                R.ofRat (((fact s * fact m * fact l : Nat) : Rat)⁻¹ * (p ^ s)⁻¹) *
                  sumR (tuplesMod N s) (fun h => prodR h (fun v => f v * (1 - R.ofRat p * f v)) *
                    sumR (tuplesMod N m) (fun x => sumR (tuplesMod N l) (fun y =>
                      bTuple N r b h x * bTuple N r b h y *
                      prodR (List.finRange m) (fun j => f (x.getD j.val 0)) *
                      prodR (List.finRange l) (fun j => f (y.getD j.val 0)) *
                      (if hasGroup3AP q n V (unionSorted (sortList (h ++ x)) (sortList (h ++ y))) then (1 : R) else 0))))))) := by
        intro f
        have hp_pow_ne : ∀ k, p ^ k ≠ 0 := fun k e => by
          have hp' := rat_pow_pos hp k; rw [e] at hp'; exact Rat.lt_irrefl hp'
        -- 1. Pointwise overlap expansion (identical to `unmasked_gram_identity`, keeping the `if hasGroup3AP` mask!)
        have hterm_IJ : ∀ I ∈ subsetsLe N r, ∀ J ∈ subsetsLe N r,
            (if hasGroup3AP q n V (unionSorted I J) then c I * c J * prodR (unionSorted I J) (fun idx => R.ofRat p * f idx) else 0) =
            sumR (subsetsLe N r) (fun H =>
              if subBool H I && subBool H J then
                R.ofRat ((p ^ H.length)⁻¹) * prodR H (fun v => f v * (1 - R.ofRat p * f v)) *
                  (b I * b J * prodR (diffSorted I H) f * prodR (diffSorted J H) f *
                   (if hasGroup3AP q n V (unionSorted I J) then (1 : R) else 0))
              else 0) := by
          intro I hI J hJ
          by_cases h3 : hasGroup3AP q n V (unionSorted I J) = true
          · simp only [h3, ite_true, R.mul_one]
            -- Use `prodR_union_overlap_expand` exactly as in `unmasked_gram_identity`!
            have hIspec := mem_subsetsLe_iff.mp hI
            have hJspec := mem_subsetsLe_iff.mp hJ
            rw [prodR_union_overlap_expand (fun v => R.ofRat p * f v) hIspec.2.1 hJspec.2.1, ← sumR_mul_left]
            have hsub_iff : ∀ H ∈ subsetsLe N r, (subBool H I && subBool H J) = true ↔ H ∈ powerSublists (interSorted I J) := by
              intro H hH
              have hHspec := mem_subsetsLe_iff.mp hH
              rw [Bool.and_eq_true, subBool_eq_true_iff, subBool_eq_true_iff, mem_powerSublists_iff]
              have hKpw := interSorted_pairwise hIspec.2.1 hJspec.2.1
              constructor
              · rintro ⟨hHI, hHJ⟩
                have hmemK : ∀ z ∈ H, z ∈ interSorted I J := fun z hz => (mem_interSorted_iff hIspec.2.1 hJspec.2.1).mpr ⟨hHI z hz, hHJ z hz⟩
                have hsub_of_pw : ∀ (A B : List Nat), A.Pairwise (· < ·) → B.Pairwise (· < ·) → (∀ z ∈ A, z ∈ B) → A.Sublist B := by
                  intro A; induction A with
                  | nil => intro B _ _ _; exact List.nil_sublist B
                  | cons x xs ihA =>
                    intro B; induction B with
                    | nil => intro _ _ h; exact absurd (h x (List.mem_cons_self ..)) List.not_mem_nil
                    | cons y ys ihB =>
                      intro hA hB h; rw [List.pairwise_cons] at hA hB
                      rcases List.mem_cons.mp (h x (List.mem_cons_self ..)) with rfl | hxys
                      · exact List.Sublist.cons_cons _ (ihA ys hA.2 hB.2 (fun z hz => by
                          rcases List.mem_cons.mp (h z (List.mem_cons_of_mem x hz)) with rfl | hzys
                          · exact absurd (hA.1 z hz) (Nat.lt_irrefl z)
                          · exact hzys))
                      · exact List.Sublist.cons _ (ihB (List.pairwise_cons.mpr hA) hB.2 (fun z hz => by
                          rcases List.mem_cons.mp (h z hz) with hzy | hzys
                          · subst hzy; have hzx : z < x := hB.1 x hxys
                            rcases List.mem_cons.mp hz with hzx' | hzxs; omega; have := hA.1 z hzxs; omega
                          · exact hzys))
                exact hsub_of_pw H (interSorted I J) hHspec.2.1 hKpw hmemK
              · intro hsub
                refine ⟨fun z hz => ((mem_interSorted_iff hIspec.2.1 hJspec.2.1).mp (hsub.subset hz)).1,
                        fun z hz => ((mem_interSorted_iff hIspec.2.1 hJspec.2.1).mp (hsub.subset hz)).2⟩
            have hnd1 : (powerSublists (interSorted I J)).Nodup :=
              powerSublists_nodup ((interSorted_pairwise hIspec.2.1 hJspec.2.1).imp (fun h => Nat.ne_of_lt h))
            have hsub12 : ∀ H ∈ powerSublists (interSorted I J), H ∈ subsetsLe N r := by
              intro H hH; rw [mem_powerSublists_iff] at hH
              have hHpw := (interSorted_pairwise hIspec.2.1 hJspec.2.1).sublist hH
              have hHsubI : ∀ z ∈ H, z ∈ I := fun z hz => ((mem_interSorted_iff hIspec.2.1 hJspec.2.1).mp (hH.subset hz)).1
              have hHlen : H.length ≤ I.length := by have := diffSorted_length_add hIspec.2.1 hHpw hHsubI; omega
              exact mem_subsetsLe_iff.mpr ⟨by omega, hHpw, fun z hz => hIspec.2.2 z (hHsubI z hz)⟩
            have hrestrict : ∀ (L1 L2 : List (List Nat)) (g : List Nat → R), L1.Nodup → L2.Nodup → (∀ x ∈ L1, x ∈ L2) →
                sumR L1 g = sumR L2 (fun x => if x ∈ L1 then g x else 0) := by
              intro L1; induction L1 with
              | nil => intro L2 g _ _ _; have h0 : ∀ L : List (List Nat), sumR L (fun _ => (0 : R)) = 0 := fun L => by induction L with | nil => rfl | cons _ _ ih => simp [sumR, ih, R.zero_add]
                       simp only [List.not_mem_nil, ite_false]; exact (h0 L2).symm
              | cons x xs ihL =>
                intro L2 g hnd1' hnd2' hsub'; rw [List.nodup_cons] at hnd1'
                rw [sumR_cons, ihL L2 g hnd1'.2 hnd2' (fun y hy => hsub' y (List.mem_cons_of_mem x hy))]
                have hsingle : ∀ (L : List (List Nat)), L.Nodup → x ∈ L → sumR L (fun y => if y = x then g x else 0) = g x := by
                  intro L; induction L with
                  | nil => intro _ hx; cases hx
                  | cons y ys ihy =>
                    intro hnd hx; rw [List.nodup_cons] at hnd
                    by_cases hyx : y = x
                    · subst hyx
                      have hz : ∀ M : List (List Nat), y ∉ M → sumR M (fun z => if z = y then g y else 0) = 0 := by
                        intro M; induction M with | nil => intro _; rfl | cons z zs ihz => intro hni; have hne : z ≠ y := fun h => hni (h ▸ List.mem_cons_self ..); simp [sumR, hne, R.zero_add, ihz (fun h => hni (List.mem_cons_of_mem z h))]
                      simp [sumR, hz ys hnd.1, R.add_zero]
                    · have hx' : x ∈ ys := by rcases List.mem_cons.mp hx with rfl | h; exact absurd rfl hyx; exact h
                      simp [sumR, hyx, R.zero_add, ihy hnd.2 hx']
                rw [← hsingle L2 hnd2' (hsub' x (List.mem_cons_self ..)), ← sumR_add]
                apply sumR_congr; intro y _; by_cases hyx : y = x <;> simp [hyx, hnd1'.1, R.add_zero, R.zero_add]
            rw [hrestrict _ (subsetsLe N r) _ hnd1 (subsetsLe_nodup N r) hsub12]
            apply sumR_congr; intro H hH
            by_cases hmem : H ∈ powerSublists (interSorted I J)
            · have hcond := (hsub_iff H hH).mpr hmem
              simp only [hmem, hcond, ite_true]
              have hHspec := mem_subsetsLe_iff.mp hH
              have hlenI := diffSorted_length_add hIspec.2.1 hHspec.2.1 (subBool_eq_true_iff.mp (Bool.and_eq_true _ _ |>.mp hcond).1)
              have hlenJ := diffSorted_length_add hJspec.2.1 hHspec.2.1 (subBool_eq_true_iff.mp (Bool.and_eq_true _ _ |>.mp hcond).2)
              have hpowR : ∀ k, R.pow (R.ofRat p) k = R.ofRat (p ^ k) := fun k => by
                induction k with | zero => rw [Rat.pow_zero]; rfl | succ k ihk => rw [Rat.pow_succ]; change R.pow _ k * _ = _; rw [ihk, R.ofRat_mul]
              have h1 : prodR H (fun v => R.ofRat p * f v * (1 - R.ofRat p * f v)) =
                  R.ofRat (p ^ H.length) * prodR H (fun v => f v * (1 - R.ofRat p * f v)) := by
                rw [prodR_congr (fun v _ => R.mul_assoc _ _ _), prodR_mul, prodR_const, hpowR]
              have h2 : prodR (diffSorted I H) (fun v => R.ofRat p * f v) = R.ofRat (p ^ (diffSorted I H).length) * prodR (diffSorted I H) f := by
                rw [prodR_mul, prodR_const, hpowR]
              have h3' : prodR (diffSorted J H) (fun v => R.ofRat p * f v) = R.ofRat (p ^ (diffSorted J H).length) * prodR (diffSorted J H) f := by
                rw [prodR_mul, prodR_const, hpowR]
              rw [h1, h2, h3']
              have hp_eq : p ^ H.length * p ^ (diffSorted I H).length * p ^ (diffSorted J H).length =
                  (p ^ H.length)⁻¹ * (p ^ I.length * p ^ J.length) := by
                rw [← hlenI, ← hlenJ, rat_pow_add p (diffSorted I H).length H.length, rat_pow_add p (diffSorted J H).length H.length]
                have hcan := Rat.inv_mul_cancel (p ^ H.length) (hp_pow_ne H.length)
                calc p ^ H.length * p ^ (diffSorted I H).length * p ^ (diffSorted J H).length
                    = 1 * (p ^ H.length * p ^ (diffSorted I H).length * p ^ (diffSorted J H).length) := (Rat.one_mul _).symm
                  _ = ((p ^ H.length)⁻¹ * p ^ H.length) * (p ^ H.length * p ^ (diffSorted I H).length * p ^ (diffSorted J H).length) := by rw [hcan]
                  _ = _ := by grind
              dsimp only [b]
              let pH := R.ofRat (p ^ H.length); let pHi := R.ofRat (p ^ H.length)⁻¹
              let pI := R.ofRat (p ^ I.length); let pJ := R.ofRat (p ^ J.length)
              let pIH := R.ofRat (p ^ (diffSorted I H).length); let pJH := R.ofRat (p ^ (diffSorted J H).length)
              let FH := prodR H (fun v => f v * (1 - R.ofRat p * f v))
              let FI := prodR (diffSorted I H) f; let FJ := prodR (diffSorted J H) f
              have hR_p : pH * pIH * pJH = pHi * (pI * pJ) := by
                dsimp only [pH, pHi, pI, pJ, pIH, pJH]; simp only [← R.ofRat_mul, hp_eq]
              change c I * c J * (pH * FH * (pIH * FI) * (pJH * FJ)) = pHi * FH * (pI * c I * (pJ * c J) * FI * FJ)
              have hL : c I * c J * (pH * FH * (pIH * FI) * (pJH * FJ)) = (pH * pIH * pJH) * (c I * c J * (FH * FI * FJ)) := by
                calc c I * c J * (pH * FH * (pIH * FI) * (pJH * FJ))
                    = c I * c J * ((pH * pIH * pJH) * (FH * FI * FJ)) := by
                      apply congrArg (c I * c J * ·)
                      calc pH * FH * (pIH * FI) * (pJH * FJ)
                          = ((pH * pIH) * (FH * FI)) * (pJH * FJ) := by
                            apply congrArg (· * (pJH * FJ))
                            rw [R.mul_assoc pH FH, ← R.mul_assoc FH pIH FI, R.mul_comm FH pIH, R.mul_assoc pIH FH FI, ← R.mul_assoc pH pIH]
                        _ = (pH * pIH * pJH) * (FH * FI * FJ) := by
                            rw [R.mul_assoc (pH * pIH), ← R.mul_assoc (FH * FI) pJH FJ, R.mul_comm (FH * FI) pJH, R.mul_assoc pJH (FH * FI) FJ, ← R.mul_assoc (pH * pIH) pJH, R.mul_assoc FH FI FJ]
                  _ = _ := by rw [← R.mul_assoc, R.mul_comm (c I * c J), R.mul_assoc]
              have hR : pHi * FH * (pI * c I * (pJ * c J) * FI * FJ) = (pHi * (pI * pJ)) * (c I * c J * (FH * FI * FJ)) := by
                calc pHi * FH * (pI * c I * (pJ * c J) * FI * FJ)
                    = pHi * FH * ((pI * pJ) * (c I * c J * (FI * FJ))) := by
                      apply congrArg (pHi * FH * ·)
                      rw [R.mul_assoc (pI * c I * (pJ * c J)) FI FJ]
                      have h1' : pI * c I * (pJ * c J) = (pI * pJ) * (c I * c J) := by
                        rw [R.mul_assoc pI (c I), ← R.mul_assoc (c I) pJ (c J), R.mul_comm (c I) pJ, R.mul_assoc pJ (c I) (c J), ← R.mul_assoc pI pJ]
                      rw [h1', R.mul_assoc (pI * pJ)]
                  _ = _ := by
                      rw [R.mul_assoc pHi FH, ← R.mul_assoc FH (pI * pJ), R.mul_comm FH (pI * pJ), R.mul_assoc (pI * pJ) FH, ← R.mul_assoc pHi (pI * pJ)]
                      congr 1
                      rw [← R.mul_assoc FH (c I * c J), R.mul_comm FH (c I * c J), R.mul_assoc (c I * c J), ← R.mul_assoc FH FI FJ]
              rw [hL, hR, hR_p]
            · have hcond : (subBool H I && subBool H J) = false := Bool.eq_false_iff.mpr (fun h => hmem ((hsub_iff H hH).mp h))
              simp [hmem, hcond]
          · have hf := Bool.eq_false_iff.mpr h3
            simp only [hf, Bool.false_eq_true, ite_false, R.mul_zero]
            have h0 : ∀ L : List (List Nat), sumR L (fun H => if subBool H I && subBool H J then (0 : R) else 0) = 0 := by
              intro L; induction L with | nil => rfl | cons _ _ ih => rw [sumR_cons, ite_self, R.zero_add]; exact ih
            exact (h0 _).symm
        rw [sumR_congr (fun I hI => sumR_congr (fun J hJ => hterm_IJ I hI J hJ))]
        rw [sumR_congr (fun I _ => sumR_swap (subsetsLe N r) (subsetsLe N r) _), sumR_swap]
        -- 2. Split `H ∈ subsetsLe N r` by `s = |H| ∈ 0..r-1` (the `s = r` term vanishes because `I = H = J` has no 3-AP on `c`'s support!),
        --    and split `I, J ⊇ H` by `m = |I \ H| ∈ 1..r-s` and `l = |J \ H| ∈ 1..r-s`!
        have hH_flat : ∀ (G : List Nat → R), sumR (subsetsLe N r) G = sumR (List.range (r + 1)) (fun s => sumR (subsetsOfSize N s) G) := by
          intro G; unfold subsetsLe
          have hfl : ∀ (L : List Nat), sumR (L.flatMap (fun s => subsetsOfSize N s)) G = sumR L (fun s => sumR (subsetsOfSize N s) G) := by
            intro L; induction L with | nil => rfl | cons _ _ ih => simp [List.flatMap_cons, sumR_append, sumR_cons, ih]
          exact hfl (List.range (r + 1))
        rw [hH_flat, List.range_succ, sumR_append, sumR_cons, sumR_nil, R.add_zero]
        -- The `s = r` term is 0!
        have hs_r_zero : sumR (subsetsOfSize N r) (fun H => sumR (subsetsLe N r) (fun I => sumR (subsetsLe N r) (fun J =>
              if subBool H I && subBool H J then
                R.ofRat ((p ^ H.length)⁻¹) * prodR H (fun v => f v * (1 - R.ofRat p * f v)) *
                  (b I * b J * prodR (diffSorted I H) f * prodR (diffSorted J H) f *
                   (if hasGroup3AP q n V (unionSorted I J) then (1 : R) else 0))
              else 0))) = 0 := by
          have hz : ∀ {α : Type} (L : List α) (g : α → R), (∀ x ∈ L, g x = 0) → sumR L g = 0 := by
            intro _ L g hg; induction L with | nil => rfl | cons x xs ih => simp [sumR, hg x (List.mem_cons_self ..), ih (fun y hy => hg y (List.mem_cons_of_mem x hy)), R.zero_add]
          apply hz; intro H hH; apply hz; intro I hI; apply hz; intro J hJ
          by_cases hc : (subBool H I && subBool H J) = true
          · simp only [hc, ite_true]
            have hHspec := mem_subsetsOfSize_iff.mp hH
            have hIspec := mem_subsetsLe_iff.mp hI
            have hJspec := mem_subsetsLe_iff.mp hJ
            have hHI := subBool_eq_true_iff.mp (Bool.and_eq_true _ _ |>.mp hc).1
            have hHJ := subBool_eq_true_iff.mp (Bool.and_eq_true _ _ |>.mp hc).2
            have hdI := diffSorted_length_add hIspec.2.1 hHspec.2.1 hHI
            have hdJ := diffSorted_length_add hJspec.2.1 hHspec.2.1 hHJ
            have hIeq : I = H := sortList_eq_of_mem_iff hIspec.2.1 hHspec.2.1 (fun z => ⟨(fun hz => by
              by_cases hzh : z ∈ H
              · exact hzh
              · have := (mem_diffSorted_iff hIspec.2.1 hHspec.2.1).mpr ⟨hz, hzh⟩
                have hemp : diffSorted I H = [] := List.eq_nil_of_length_eq_zero (by omega)
                rw [hemp] at this; cases this), fun hz => hHI z hz⟩)
            have hJeq : J = H := sortList_eq_of_mem_iff hJspec.2.1 hHspec.2.1 (fun z => ⟨(fun hz => by
              by_cases hzh : z ∈ H
              · exact hzh
              · have := (mem_diffSorted_iff hJspec.2.1 hHspec.2.1).mpr ⟨hz, hzh⟩
                have hemp : diffSorted J H = [] := List.eq_nil_of_length_eq_zero (by omega)
                rw [hemp] at this; cases this), fun hz => hHJ z hz⟩)
            have hu : unionSorted I J = H := sortList_eq_of_mem_iff (unionSorted_pairwise hIspec.2.1 hJspec.2.1) hHspec.2.1
              (fun z => by rw [mem_unionSorted_iff, hIeq, hJeq]; grind)
            rw [hu, hIeq]
            by_cases h3 : hasGroup3AP q n V H = true
            · dsimp only [b, c]; simp [h3, R.mul_zero, R.zero_mul]
            · simp [h3, R.mul_zero]
          · have hf := Bool.eq_false_iff.mpr hc; simp [hf]
        rw [hs_r_zero, R.add_zero]
        apply sumR_congr; intro s hs
        have hsr : s < r := List.mem_range.mp hs
        -- For each `H ∈ subsetsOfSize N s`, decompose `(I, J)` by `(m = |I \ H| ∈ 1..r-s, l = |J \ H| ∈ 1..r-s)`,
        -- then convert `H`, `I \ H`, `J \ H` to ordered tuples `(h, x, y)` via `sumR_subsetsOfSize_eq_inv_fact_tuplesMod`!
        have hper_s : sumR (subsetsOfSize N s) (fun H => sumR (subsetsLe N r) (fun I => sumR (subsetsLe N r) (fun J =>
              if subBool H I && subBool H J then
                R.ofRat ((p ^ H.length)⁻¹) * prodR H (fun v => f v * (1 - R.ofRat p * f v)) *
                  (b I * b J * prodR (diffSorted I H) f * prodR (diffSorted J H) f *
                   (if hasGroup3AP q n V (unionSorted I J) then (1 : R) else 0))
              else 0))) =
            sumR ((List.range (r - s)).map (· + 1)) (fun m =>
              sumR ((List.range (r - s)).map (· + 1)) (fun l =>
                R.ofRat (((fact s * fact m * fact l : Nat) : Rat)⁻¹ * (p ^ s)⁻¹) *
                  sumR (tuplesMod N s) (fun h => prodR h (fun v => f v * (1 - R.ofRat p * f v)) *
                    sumR (tuplesMod N m) (fun x => sumR (tuplesMod N l) (fun y =>
                      bTuple N r b h x * bTuple N r b h y *
                      prodR (List.finRange m) (fun j => f (x.getD j.val 0)) *
                      prodR (List.finRange l) (fun j => f (y.getD j.val 0)) *
                      (if hasGroup3AP q n V (unionSorted (sortList (h ++ x)) (sortList (h ++ y))) then (1 : R) else 0)))))) := by
          -- Step 1: For fixed `H ∈ subsetsOfSize N s`, split `(I, J)` over `m, l ∈ 1..r-s` and `D1 ∈ subsetsOfSize N m, D2 ∈ subsetsOfSize N l`!
          have hH_split : ∀ H ∈ subsetsOfSize N s,
              sumR (subsetsLe N r) (fun I => sumR (subsetsLe N r) (fun J =>
                if subBool H I && subBool H J then
                  R.ofRat ((p ^ H.length)⁻¹) * prodR H (fun v => f v * (1 - R.ofRat p * f v)) *
                    (b I * b J * prodR (diffSorted I H) f * prodR (diffSorted J H) f *
                     (if hasGroup3AP q n V (unionSorted I J) then (1 : R) else 0))
                else 0)) =
              R.ofRat ((p ^ s)⁻¹) * prodR H (fun v => f v * (1 - R.ofRat p * f v)) *
                sumR ((List.range (r - s)).map (· + 1)) (fun m =>
                  sumR ((List.range (r - s)).map (· + 1)) (fun l =>
                    R.ofRat (((fact m * fact l : Nat) : Rat)⁻¹) *
                      sumR (tuplesMod N m) (fun x => sumR (tuplesMod N l) (fun y =>
                        bTuple N r b H x * bTuple N r b H y *
                        prodR (List.finRange m) (fun j => f (x.getD j.val 0)) *
                        prodR (List.finRange l) (fun j => f (y.getD j.val 0)) *
                        (if hasGroup3AP q n V (unionSorted (sortList (H ++ x)) (sortList (H ++ y))) then (1 : R) else 0))))) := by
            intro H hH
            have hHspec := mem_subsetsOfSize_iff.mp hH
            have hHnd : H.Nodup := hHspec.2.1.imp (fun h => Nat.ne_of_lt h)
            -- Pull out `R.ofRat ((p ^ s)⁻¹) * prodR H (...)`!
            rw [hHspec.1]
            have hpullH : sumR (subsetsLe N r) (fun I => sumR (subsetsLe N r) (fun J =>
                  if subBool H I && subBool H J then
                    R.ofRat ((p ^ s)⁻¹) * prodR H (fun v => f v * (1 - R.ofRat p * f v)) *
                      (b I * b J * prodR (diffSorted I H) f * prodR (diffSorted J H) f *
                       (if hasGroup3AP q n V (unionSorted I J) then (1 : R) else 0))
                  else 0)) =
                R.ofRat ((p ^ s)⁻¹) * prodR H (fun v => f v * (1 - R.ofRat p * f v)) *
                  sumR (subsetsLe N r) (fun I => sumR (subsetsLe N r) (fun J =>
                    if subBool H I && subBool H J then
                      b I * b J * prodR (diffSorted I H) f * prodR (diffSorted J H) f *
                        (if hasGroup3AP q n V (unionSorted I J) then (1 : R) else 0)
                    else 0)) := by
              rw [← sumR_mul_left]; apply sumR_congr; intro I _
              rw [← sumR_mul_left]; apply sumR_congr; intro J _
              split <;> simp [R.mul_zero]
            rw [hpullH]; congr 1
            -- Helper: `prodR` is invariant under `sortList` on `Nodup` lists and equals `finRange` product!
            have hprod_sort : ∀ (L : List Nat), L.Nodup → prodR (sortList L) f = prodR L f := by
              have hins : ∀ (a : Nat) (S : List Nat), a ∉ S → prodR (insertSorted a S) f = f a * prodR S f := by
                intro a S; induction S with
                | nil => intro _; simp [insertSorted, prodR]
                | cons y ys ihS =>
                  intro hni
                  have hay : a ≠ y := fun e => hni (e ▸ List.mem_cons_self ..)
                  have hni' : a ∉ ys := fun h => hni (List.mem_cons_of_mem y h)
                  unfold insertSorted
                  by_cases hlt : a < y
                  · simp [hlt, prodR]
                  · have hya : y < a := by omega
                    simp only [hlt, hya, ite_false, ite_true, prodR_cons, ihS hni']
                    rw [← R.mul_assoc, R.mul_comm (f y) (f a), R.mul_assoc]
              intro L; induction L with
              | nil => intro _; rfl
              | cons a as ihL =>
                intro hnd; rw [List.nodup_cons] at hnd
                have hni : a ∉ sortList as := fun hm => hnd.1 ((mem_sortList_iff as a).mp hm)
                simp only [sortList, prodR_cons, hins a (sortList as) hni, ihL hnd.2]
            have hprod_fin : ∀ (m : Nat) (x : List Nat), x.length = m →
                prodR x f = prodR (List.finRange m) (fun j => f (x.getD j.val 0)) := by
              intro m; induction m with
              | zero =>
                intro x hx; cases x with | nil => rfl | cons _ _ => simp at hx
              | succ m ihm =>
                intro x hx; cases x with
                | nil => simp at hx
                | cons a as =>
                  simp only [List.length_cons] at hx
                  rw [prodR_cons, ihm as (by omega), List.finRange_succ, prodR_cons]
                  simp only [Fin.val_zero, List.getD_cons_zero]
                  apply congrArg (f a * ·)
                  have hmp : ∀ {α β : Type} (L : List α) (g : α → β) (h' : β → R), prodR (L.map g) h' = prodR L (fun z => h' (g z)) := by
                    intro _ _ L g h'; induction L with | nil => rfl | cons _ _ ih => simp [prodR, ih]
                  rw [hmp]
                  apply prodR_congr; intro j _; rfl
            -- Helper: sum over `I ∈ subsetsLe N r` with `H ⊆ I` and `G H = 0` equals sum over `m ∈ 1..r-s` of `(m!)⁻¹ * sumR (tuplesMod N m)`!
            have hcollapse : ∀ (G : List Nat → R), G H = 0 →
                sumR (subsetsLe N r) (fun I => if subBool H I then G I * prodR (diffSorted I H) f else 0) =
                sumR ((List.range (r - s)).map (· + 1)) (fun m =>
                  R.ofRat ((fact m : Rat)⁻¹) * sumR (tuplesMod N m) (fun x =>
                    if (H ++ x).Nodup then G (sortList (H ++ x)) * prodR (List.finRange m) (fun j => f (x.getD j.val 0)) else 0)) := by
              intro G hGH0
              have hpick : ∀ {α : Type} [DecidableEq α] (L : List α) (a : α) (F : α → R), L.Nodup → a ∈ L →
                  sumR L (fun u => if u = a then F u else 0) = F a := by
                intro α _ L a F; induction L with
                | nil => intro _ hm; cases hm
                | cons y ys ih =>
                  intro hndL hmL; rw [List.nodup_cons] at hndL
                  by_cases hya : y = a
                  · subst hya
                    have h0 : ∀ M : List α, y ∉ M → sumR M (fun u => if u = y then F u else 0) = 0 := by
                      intro M; induction M with
                      | nil => intro _; rfl
                      | cons z zs ihz =>
                        intro hni
                        have hne : z ≠ y := fun e => hni (by rw [e]; exact List.mem_cons_self ..)
                        rw [sumR_cons, ite_eq_right hne, R.zero_add, ihz (fun e => hni (List.mem_cons_of_mem z e))]
                    rw [sumR_cons, ite_eq_left rfl, h0 ys hndL.1, R.add_zero]
                  · have hm' : a ∈ ys := by rcases List.mem_cons.mp hmL with rfl | h'; exact absurd rfl hya; exact h'
                    rw [sumR_cons, ite_eq_right hya, R.zero_add, ih hndL.2 hm']
              have hzero : ∀ {α : Type} (L : List α) (F : α → R), (∀ u ∈ L, F u = 0) → sumR L F = 0 := by
                intro _ L F hF; induction L with
                | nil => rfl
                | cons y ys ih => simp [sumR, hF y (List.mem_cons_self ..), ih (fun z hz => hF z (List.mem_cons_of_mem y hz)), R.zero_add]
              -- Step A: group `I` by `m = |I \ H| ∈ 1..r-s` and `D = diffSorted I H ∈ subsetsOfSize N m`!
              have hsplit_m : sumR (subsetsLe N r) (fun I => if subBool H I then G I * prodR (diffSorted I H) f else 0) =
                  sumR ((List.range (r - s)).map (· + 1)) (fun m =>
                    sumR (subsetsOfSize N m) (fun D =>
                      if ∀ z ∈ D, z ∉ H then G (unionSorted H D) * prodR D f else 0)) := by
                have hR : sumR ((List.range (r - s)).map (· + 1)) (fun m =>
                      sumR (subsetsOfSize N m) (fun D => if ∀ z ∈ D, z ∉ H then G (unionSorted H D) * prodR D f else 0)) =
                    sumR (subsetsLe N r) (fun I => sumR ((List.range (r - s)).map (· + 1)) (fun m =>
                      sumR (subsetsOfSize N m) (fun D => if (∀ z ∈ D, z ∉ H) ∧ unionSorted H D = I then G I * prodR D f else 0))) := by
                  have hsw1 : ∀ m ∈ (List.range (r - s)).map (· + 1),
                      sumR (subsetsOfSize N m) (fun D => if ∀ z ∈ D, z ∉ H then G (unionSorted H D) * prodR D f else 0) =
                      sumR (subsetsLe N r) (fun I => sumR (subsetsOfSize N m) (fun D =>
                        if (∀ z ∈ D, z ∉ H) ∧ unionSorted H D = I then G I * prodR D f else 0)) := by
                    intro m hm
                    rw [List.mem_map] at hm; obtain ⟨k, hk, rfl⟩ := hm
                    have hkr : k < r - s := List.mem_range.mp hk
                    rw [sumR_swap]; apply sumR_congr; intro D hD
                    have hDspec := mem_subsetsOfSize_iff.mp hD
                    by_cases hdisj : ∀ z ∈ D, z ∉ H
                    · rw [ite_eq_left hdisj]
                      have hmemU : unionSorted H D ∈ subsetsLe N r := mem_subsetsLe_iff.mpr
                        ⟨by have := unionSorted_length_le H D; omega,
                         unionSorted_pairwise hHspec.2.1 hDspec.2.1,
                         fun z hz => by rcases (mem_unionSorted_iff H D z).mp hz with h1 | h2; exact hHspec.2.2 z h1; exact hDspec.2.2 z h2⟩
                      have hcon : sumR (subsetsLe N r) (fun I => if (∀ z ∈ D, z ∉ H) ∧ unionSorted H D = I then G I * prodR D f else 0) =
                          sumR (subsetsLe N r) (fun I => if I = unionSorted H D then G I * prodR D f else 0) :=
                        sumR_congr (fun I _ => by
                          by_cases e : I = unionSorted H D
                          · rw [ite_eq_left ⟨hdisj, e.symm⟩, ite_eq_left e]
                          · rw [ite_eq_right (fun hc => e hc.2.symm), ite_eq_right e])
                      rw [hcon, hpick (subsetsLe N r) (unionSorted H D) (fun I => G I * prodR D f) (subsetsLe_nodup N r) hmemU]
                    · rw [ite_eq_right hdisj]
                      exact (hzero _ _ (fun I _ => ite_eq_right (fun hc => hdisj hc.1))).symm
                  rw [sumR_congr hsw1, sumR_swap]
                rw [hR]; apply sumR_congr; intro I hI
                have hIspec := mem_subsetsLe_iff.mp hI
                by_cases hHI : subBool H I = true
                · simp only [hHI, ite_true]
                  have hHsubI : ∀ z ∈ H, z ∈ I := subBool_eq_true_iff.mp hHI
                  let D0 := diffSorted I H
                  have hD0pw : D0.Pairwise (· < ·) := diffSorted_pairwise hIspec.2.1 hHspec.2.1
                  have hD0len_add : D0.length + s = I.length := by
                    have hHlen := hHspec.1
                    have := diffSorted_length_add hIspec.2.1 hHspec.2.1 hHsubI
                    dsimp only [D0]; omega
                  by_cases hD0nil : D0.length = 0
                  · have hIeqH : I = H := sortList_eq_of_mem_iff hIspec.2.1 hHspec.2.1 (fun z =>
                      ⟨(fun hzI => by
                        by_cases hzH : z ∈ H
                        · exact hzH
                        · have hzD : z ∈ D0 := (mem_diffSorted_iff hIspec.2.1 hHspec.2.1).mpr ⟨hzI, hzH⟩
                          have hemp : D0 = [] := List.eq_nil_of_length_eq_zero hD0nil
                          rw [hemp] at hzD; cases hzD),
                       fun hzH => hHsubI z hzH⟩)
                    rw [hIeqH, hGH0, R.zero_mul]
                    symm; apply hzero; intro m hm; apply hzero; intro D hD
                    rw [List.mem_map] at hm; obtain ⟨k, _, rfl⟩ := hm
                    have hDspec := mem_subsetsOfSize_iff.mp hD
                    by_cases hcond : (∀ z ∈ D, z ∉ H) ∧ unionSorted H D = H
                    · exfalso
                      cases hDcons : D with
                      | nil => rw [hDcons] at hDspec; simp at hDspec
                      | cons z0 zs =>
                        have hz0D : z0 ∈ D := by rw [hDcons]; exact List.mem_cons_self ..
                        have hz0U : z0 ∈ unionSorted H D := (mem_unionSorted_iff H D z0).mpr (Or.inr hz0D)
                        rw [hcond.2] at hz0U
                        exact hcond.1 z0 hz0D hz0U
                    · simp [hcond]
                  · have hD0pos : 1 ≤ D0.length := by omega
                    have hm0_mem : D0.length ∈ (List.range (r - s)).map (· + 1) :=
                      List.mem_map.mpr ⟨D0.length - 1, List.mem_range.mpr (by omega), by omega⟩
                    have hD0_mem : D0 ∈ subsetsOfSize N D0.length := mem_subsetsOfSize_iff.mpr
                      ⟨rfl, hD0pw, fun z hz => hIspec.2.2 z ((mem_diffSorted_iff hIspec.2.1 hHspec.2.1).mp hz).1⟩
                    have hD0_disj : ∀ z ∈ D0, z ∉ H := fun z hz => ((mem_diffSorted_iff hIspec.2.1 hHspec.2.1).mp hz).2
                    have hD0_union : unionSorted H D0 = I := sortList_eq_of_mem_iff
                      (unionSorted_pairwise hHspec.2.1 hD0pw) hIspec.2.1 (fun z => by
                        rw [mem_unionSorted_iff, mem_diffSorted_iff hIspec.2.1 hHspec.2.1]
                        constructor
                        · rintro (h1 | ⟨h2, _⟩); exact hHsubI z h1; exact h2
                        · intro hzI; by_cases hzH : z ∈ H; exact Or.inl hzH; exact Or.inr ⟨hzI, hzH⟩)
                    -- Unique `(m, D) = (D0.length, D0)`!
                    have huniq_D : ∀ m D, D ∈ subsetsOfSize N m → ((∀ z ∈ D, z ∉ H) ∧ unionSorted H D = I) → D = D0 := by
                      intro m D hD ⟨hdisj, hun⟩
                      have hDspec := mem_subsetsOfSize_iff.mp hD
                      apply sortList_eq_of_mem_iff hDspec.2.1 hD0pw; intro z
                      rw [mem_diffSorted_iff hIspec.2.1 hHspec.2.1]
                      constructor
                      · intro hzD; exact ⟨hun ▸ (mem_unionSorted_iff H D z).mpr (Or.inr hzD), hdisj z hzD⟩
                      · rintro ⟨hzI, hnzH⟩
                        rw [← hun, mem_unionSorted_iff] at hzI
                        rcases hzI with h1 | h2; exact absurd h1 hnzH; exact h2
                    have hinner_m : ∀ m ∈ (List.range (r - s)).map (· + 1),
                        sumR (subsetsOfSize N m) (fun D => if (∀ z ∈ D, z ∉ H) ∧ unionSorted H D = I then G I * prodR D f else 0) =
                        if m = D0.length then G I * prodR D0 f else 0 := by
                      intro m _
                      by_cases hmeq : m = D0.length
                      · subst hmeq; simp only [ite_true]
                        have hcon : sumR (subsetsOfSize N D0.length) (fun D => if (∀ z ∈ D, z ∉ H) ∧ unionSorted H D = I then G I * prodR D f else 0) =
                            sumR (subsetsOfSize N D0.length) (fun D => if D = D0 then G I * prodR D f else 0) := by
                          apply sumR_congr; intro D hD
                          by_cases hDD0 : D = D0
                          · subst hDD0; rw [ite_eq_left ⟨hD0_disj, hD0_union⟩, ite_eq_left rfl]
                          · have hno : ¬ ((∀ z ∈ D, z ∉ H) ∧ unionSorted H D = I) := fun hc => hDD0 (huniq_D D0.length D hD hc)
                            rw [ite_eq_right hno, ite_eq_right hDD0]
                        rw [hcon, hpick (subsetsOfSize N D0.length) D0 (fun D => G I * prodR D f) (subsetsOfSize_nodup N D0.length) hD0_mem]
                      · simp only [hmeq, ite_false]
                        apply hzero; intro D hD
                        have hno : ¬ ((∀ z ∈ D, z ∉ H) ∧ unionSorted H D = I) := fun hc => by
                          have hDeq := huniq_D m D hD hc
                          have hml : m = D.length := (mem_subsetsOfSize_iff.mp hD).1.symm
                          rw [hDeq] at hml; exact hmeq hml
                        simp [hno]
                    rw [sumR_congr hinner_m]
                    have hnd_range : ((List.range (r - s)).map (· + 1)).Nodup :=
                      nodup_map_of_inj (fun a b h => by omega) List.nodup_range
                    exact (hpick _ D0.length (fun _ => G I * prodR D0 f) hnd_range hm0_mem).symm
                · have hf := Bool.eq_false_iff.mpr hHI
                  simp only [hf, Bool.false_eq_true, ite_false]
                  symm; apply hzero; intro m _; apply hzero; intro D _
                  by_cases hcond : (∀ z ∈ D, z ∉ H) ∧ unionSorted H D = I
                  · exfalso; apply hHI
                    exact subBool_eq_true_iff.mpr (fun z hz => hcond.2 ▸ (mem_unionSorted_iff H D z).mpr (Or.inl hz))
                  · simp [hcond]
              -- Step B: apply `sumR_subsetsOfSize_eq_inv_fact_tuplesMod` for each `m`!
              rw [hsplit_m]; apply sumR_congr; intro m _
              rw [sumR_subsetsOfSize_eq_inv_fact_tuplesMod]
              apply congrArg (_ * ·); apply sumR_congr; intro x hx
              have hx_len : x.length = m := (mem_tuplesMod_iff.mp hx).1
              have hnd_iff : (x.Nodup ∧ ∀ z ∈ sortList x, z ∉ H) ↔ (H ++ x).Nodup := by
                rw [List.nodup_append]; constructor
                · rintro ⟨hxnd, hdisj⟩
                  exact ⟨hHnd, hxnd, fun a ha b hb heq => hdisj b ((mem_sortList_iff x b).mpr hb) (heq ▸ ha)⟩
                · rintro ⟨_, hxnd, hdisj⟩
                  exact ⟨hxnd, fun z hz hzH => hdisj z hzH z ((mem_sortList_iff x z).mp hz) rfl⟩
              by_cases hnd : (H ++ x).Nodup
              · have h1 := hnd_iff.mpr hnd
                rw [ite_eq_left h1.1, ite_eq_left h1.2, ite_eq_left hnd]
                have hun_eq : unionSorted H (sortList x) = sortList (H ++ x) :=
                  sortList_eq_of_mem_iff (unionSorted_pairwise hHspec.2.1 (sortList_pairwise x)) (sortList_pairwise (H ++ x))
                    (fun z => by rw [mem_unionSorted_iff, mem_sortList_iff, mem_sortList_iff, List.mem_append])
                rw [hun_eq, hprod_sort x h1.1, hprod_fin m x hx_len]
              · rw [ite_eq_right hnd]
                by_cases hxnd : x.Nodup
                · have hndisj : ¬ (∀ z ∈ sortList x, z ∉ H) := fun h => hnd (hnd_iff.mp ⟨hxnd, h⟩)
                  rw [ite_eq_left hxnd, ite_eq_right hndisj]
                · rw [ite_eq_right hxnd]
            -- Apply `hcollapse` twice: first on `I`, then on `J`!
            let G1 (I : List Nat) : R := b I * sumR (subsetsLe N r) (fun J =>
              if subBool H J then b J * prodR (diffSorted J H) f * (if hasGroup3AP q n V (unionSorted I J) then (1 : R) else 0) else 0)
            have hG1H : G1 H = 0 := by
              dsimp only [G1]
              have h0 : sumR (subsetsLe N r) (fun J =>
                  if subBool H J then b J * prodR (diffSorted J H) f * (if hasGroup3AP q n V (unionSorted H J) then (1 : R) else 0) else 0) = 0 := by
                have hz : ∀ (L : List (List Nat)) (g : List Nat → R), (∀ u ∈ L, g u = 0) → sumR L g = 0 := by
                  intro L g hg; induction L with | nil => rfl | cons u us ih => simp [sumR, hg u (List.mem_cons_self ..), ih (fun z hz => hg z (List.mem_cons_of_mem u hz)), R.zero_add]
                apply hz; intro J hJ
                by_cases hHJ : subBool H J = true
                · simp only [hHJ, ite_true]
                  have hJspec := mem_subsetsLe_iff.mp hJ
                  have hun : unionSorted H J = J := sortList_eq_of_mem_iff (unionSorted_pairwise hHspec.2.1 hJspec.2.1) hJspec.2.1
                    (fun z => by rw [mem_unionSorted_iff]; exact ⟨fun h => by rcases h with h1 | h2; exact subBool_eq_true_iff.mp hHJ z h1; exact h2, Or.inr⟩)
                  rw [hun]
                  by_cases h3 : hasGroup3AP q n V J = true
                  · dsimp only [b, c]; simp [h3, R.mul_zero, R.zero_mul]
                  · simp [h3, R.mul_zero]
                · simp [hHJ]
              rw [h0, R.mul_zero]
            have hLHS_G1 : sumR (subsetsLe N r) (fun I => sumR (subsetsLe N r) (fun J =>
                  if subBool H I && subBool H J then
                    b I * b J * prodR (diffSorted I H) f * prodR (diffSorted J H) f *
                      (if hasGroup3AP q n V (unionSorted I J) then (1 : R) else 0)
                  else 0)) =
                sumR (subsetsLe N r) (fun I => if subBool H I then G1 I * prodR (diffSorted I H) f else 0) := by
              apply sumR_congr; intro I _
              by_cases hHI : subBool H I = true
              · simp only [hHI, Bool.true_and, ite_true]
                dsimp only [G1]; rw [R.mul_assoc, ← sumR_mul_right, ← sumR_mul_left]
                apply sumR_congr; intro J _
                by_cases hHJ : subBool H J = true
                · simp only [hHJ, ite_true]
                  -- Rearrange `b I * b J * fI * fJ * ind = b I * (b J * fJ * ind * fI)`
                  let x1 := b I; let x2 := b J; let x3 := prodR (diffSorted I H) f
                  let x4 := prodR (diffSorted J H) f; let x5 := if hasGroup3AP q n V (unionSorted I J) then (1 : R) else 0
                  change x1 * x2 * x3 * x4 * x5 = x1 * (x2 * x4 * x5 * x3)
                  rw [R.mul_assoc x1 x2, R.mul_assoc x1 (x2 * x3), R.mul_assoc x1 (x2 * x3 * x4)]
                  apply congrArg (x1 * ·)
                  rw [R.mul_assoc x2 x3 x4, R.mul_comm x3 x4, ← R.mul_assoc x2 x4 x3,
                      R.mul_assoc (x2 * x4) x3 x5, R.mul_comm x3 x5, ← R.mul_assoc (x2 * x4) x5 x3]
                · simp [hHJ, R.mul_zero, R.zero_mul]
              · simp only [hHI, Bool.false_and, Bool.false_eq_true, ite_false]
                have h0 : ∀ L : List (List Nat), sumR L (fun _ => (0 : R)) = 0 := by
                  intro L; induction L with | nil => rfl | cons _ _ ih => simp [sumR, R.zero_add, ih]
                exact h0 _
            rw [hLHS_G1, hcollapse G1 hG1H]
            apply sumR_congr; intro m hm
            rw [List.mem_map] at hm; obtain ⟨km, hkm, rfl⟩ := hm
            have hkm_lt : km < r - s := List.mem_range.mp hkm
            -- Now collapse `J` inside `G1 (sortList (H ++ x))` for each `x ∈ tuplesMod N (km + 1)`!
            have hinner_x : ∀ x ∈ tuplesMod N (km + 1),
                (if (H ++ x).Nodup then G1 (sortList (H ++ x)) * prodR (List.finRange (km + 1)) (fun j => f (x.getD j.val 0)) else 0) =
                sumR ((List.range (r - s)).map (· + 1)) (fun l =>
                  R.ofRat ((fact l : Rat)⁻¹) * sumR (tuplesMod N l) (fun y =>
                    bTuple N r b H x * bTuple N r b H y *
                    prodR (List.finRange (km + 1)) (fun j => f (x.getD j.val 0)) *
                    prodR (List.finRange l) (fun j => f (y.getD j.val 0)) *
                    (if hasGroup3AP q n V (unionSorted (sortList (H ++ x)) (sortList (H ++ y))) then (1 : R) else 0))) := by
              intro x hx
              have hx_spec := mem_tuplesMod_iff.mp hx
              have hlen_hx : (H ++ x).length ≤ r := by simp [hHspec.1, hx_spec.1]; omega
              have hlt_hx : ∀ z ∈ H ++ x, z < N := fun z hz => by
                rcases List.mem_append.mp hz with h1 | h2; exact hHspec.2.2 z h1; exact hx_spec.2 z h2
              by_cases hndX : (H ++ x).Nodup
              · simp only [hndX, ite_true]
                have hbX : bTuple N r b H x = b (sortList (H ++ x)) := by
                  unfold bTuple; exact ite_eq_left ⟨hndX, hlen_hx, hlt_hx⟩
                let G2 (J : List Nat) : R :=
                  b (sortList (H ++ x)) * b J * (if hasGroup3AP q n V (unionSorted (sortList (H ++ x)) J) then (1 : R) else 0)
                have hG2H : G2 H = 0 := by
                  dsimp only [G2]
                  have hun : unionSorted (sortList (H ++ x)) H = sortList (H ++ x) :=
                    sortList_eq_of_mem_iff (unionSorted_pairwise (sortList_pairwise _) hHspec.2.1) (sortList_pairwise _)
                      (fun z => by rw [mem_unionSorted_iff, mem_sortList_iff, List.mem_append]; exact ⟨fun h => by rcases h with (h1 | h2) | h3; exact Or.inl h1; exact Or.inr h2; exact Or.inl h3, fun h => Or.inl h⟩)
                  rw [hun]
                  by_cases h3 : hasGroup3AP q n V (sortList (H ++ x)) = true
                  · dsimp only [b, c]; simp [h3, R.mul_zero, R.zero_mul]
                  · simp [h3, R.mul_zero]
                have hG1_eq : G1 (sortList (H ++ x)) =
                    sumR (subsetsLe N r) (fun J => if subBool H J then G2 J * prodR (diffSorted J H) f else 0) := by
                  dsimp only [G1, G2]; rw [← sumR_mul_left]; apply sumR_congr; intro J _
                  by_cases hHJ : subBool H J = true
                  · simp only [hHJ, ite_true]
                    let a1 := b (sortList (H ++ x)); let a2 := b J; let a3 := prodR (diffSorted J H) f
                    let a4 := if hasGroup3AP q n V (unionSorted (sortList (H ++ x)) J) then (1 : R) else 0
                    change a1 * (a2 * a3 * a4) = a1 * a2 * a4 * a3
                    rw [← R.mul_assoc a1 (a2 * a3) a4, ← R.mul_assoc a1 a2 a3, R.mul_assoc (a1 * a2) a3 a4,
                        R.mul_comm a3 a4, ← R.mul_assoc (a1 * a2) a4 a3]
                  · simp [hHJ, R.mul_zero]
                rw [hG1_eq, hcollapse G2 hG2H, ← sumR_mul_right]
                apply sumR_congr; intro l hl
                rw [List.mem_map] at hl; obtain ⟨kl, hkl, rfl⟩ := hl
                have hkl_lt : kl < r - s := List.mem_range.mp hkl
                rw [R.mul_assoc, ← sumR_mul_right]
                apply congrArg (_ * ·); apply sumR_congr; intro y hy
                have hy_spec := mem_tuplesMod_iff.mp hy
                have hlen_hy : (H ++ y).length ≤ r := by simp [hHspec.1, hy_spec.1]; omega
                have hlt_hy : ∀ z ∈ H ++ y, z < N := fun z hz => by
                  rcases List.mem_append.mp hz with h1 | h2; exact hHspec.2.2 z h1; exact hy_spec.2 z h2
                by_cases hndY : (H ++ y).Nodup
                · have hbY : bTuple N r b H y = b (sortList (H ++ y)) := by
                    unfold bTuple; exact ite_eq_left ⟨hndY, hlen_hy, hlt_hy⟩
                  simp only [hndY, ite_true, hbX, hbY]; dsimp only [G2]
                  let a1 := b (sortList (H ++ x)); let a2 := b (sortList (H ++ y))
                  let a3 := if hasGroup3AP q n V (unionSorted (sortList (H ++ x)) (sortList (H ++ y))) then (1 : R) else 0
                  let a4 := prodR (List.finRange (kl + 1)) (fun j => f (y.getD j.val 0))
                  let a5 := prodR (List.finRange (km + 1)) (fun j => f (x.getD j.val 0))
                  change a1 * a2 * a3 * a4 * a5 = a1 * a2 * a5 * a4 * a3
                  rw [R.mul_assoc (a1 * a2) a3 a4, R.mul_assoc (a1 * a2) (a3 * a4) a5,
                      R.mul_assoc (a1 * a2) a5 a4, R.mul_assoc (a1 * a2) (a5 * a4) a3]
                  apply congrArg ((a1 * a2) * ·)
                  rw [R.mul_comm (a3 * a4) a5, ← R.mul_assoc a5 a3 a4, R.mul_assoc a5 a3 a4, R.mul_comm a3 a4, ← R.mul_assoc a5 a4 a3]
                · have hbY : bTuple N r b H y = 0 := by unfold bTuple; simp [hndY]
                  simp [hndY, hbY, R.mul_zero, R.zero_mul]
              · have hbX : bTuple N r b H x = 0 := by unfold bTuple; simp [hndX]
                simp only [hndX, ite_false, hbX, R.zero_mul]
                have h0 : ∀ {α : Type} (L : List α) (g : α → R), (∀ u ∈ L, g u = 0) → sumR L g = 0 := by
                  intro _ L g hg; induction L with | nil => rfl | cons u us ih => simp [sumR, hg u (List.mem_cons_self ..), ih (fun z hz => hg z (List.mem_cons_of_mem u hz)), R.zero_add]
                symm; apply h0; intro l _; rw [h0 _ _ (fun _ _ => rfl), R.mul_zero]
            rw [sumR_congr hinner_x, sumR_swap, ← sumR_mul_left]
            apply sumR_congr; intro l _
            rw [sumR_mul_left, ← R.mul_assoc, ← R.ofRat_mul]
            congr 1; congr 1
            have hfm_ne : (fact (km + 1) : Rat) ≠ 0 := fun e => by have := rat_pos_of_nat (fact_pos (km + 1)); rw [e] at this; exact Rat.lt_irrefl this
            have hfl_ne : (fact l : Rat) ≠ 0 := fun e => by have := rat_pos_of_nat (fact_pos l); rw [e] at this; exact Rat.lt_irrefl this
            rw [Rat.natCast_mul, rat_mul_inv hfm_ne hfl_ne, Rat.mul_comm]
          -- Apply `hH_split`, convert `H ∈ subsetsOfSize N s` to `h ∈ tuplesMod N s`, and swap `(m, l)` outside!
          rw [sumR_congr hH_split, sumR_subsetsOfSize_eq_inv_fact_tuplesMod]
          -- Show `if h.Nodup then ... (sortList h) ... else 0` equals `... h ...`!
          have hsort_h : ∀ h ∈ tuplesMod N s,
              (if h.Nodup then
                  R.ofRat ((p ^ s)⁻¹) * prodR (sortList h) (fun v => f v * (1 - R.ofRat p * f v)) *
                    sumR ((List.range (r - s)).map (· + 1)) (fun m =>
                      sumR ((List.range (r - s)).map (· + 1)) (fun l =>
                        R.ofRat (((fact m * fact l : Nat) : Rat)⁻¹) *
                          sumR (tuplesMod N m) (fun x => sumR (tuplesMod N l) (fun y =>
                            bTuple N r b (sortList h) x * bTuple N r b (sortList h) y *
                            prodR (List.finRange m) (fun j => f (x.getD j.val 0)) *
                            prodR (List.finRange l) (fun j => f (y.getD j.val 0)) *
                            (if hasGroup3AP q n V (unionSorted (sortList (sortList h ++ x)) (sortList (sortList h ++ y))) then (1 : R) else 0)))))
                else 0) =
              sumR ((List.range (r - s)).map (· + 1)) (fun m =>
                sumR ((List.range (r - s)).map (· + 1)) (fun l =>
                  R.ofRat (((fact m * fact l : Nat) : Rat)⁻¹ * (p ^ s)⁻¹) *
                    (prodR h (fun v => f v * (1 - R.ofRat p * f v)) *
                      sumR (tuplesMod N m) (fun x => sumR (tuplesMod N l) (fun y =>
                        bTuple N r b h x * bTuple N r b h y *
                        prodR (List.finRange m) (fun j => f (x.getD j.val 0)) *
                        prodR (List.finRange l) (fun j => f (y.getD j.val 0)) *
                        (if hasGroup3AP q n V (unionSorted (sortList (h ++ x)) (sortList (h ++ y))) then (1 : R) else 0)))))) := by
            intro h _
            by_cases hhnd : h.Nodup
            · simp only [hhnd, ite_true]
              have hprod_eq : prodR (sortList h) (fun v => f v * (1 - R.ofRat p * f v)) =
                  prodR h (fun v => f v * (1 - R.ofRat p * f v)) := by
                have hins : ∀ (a : Nat) (S : List Nat), a ∉ S →
                    prodR (insertSorted a S) (fun v => f v * (1 - R.ofRat p * f v)) =
                    (f a * (1 - R.ofRat p * f a)) * prodR S (fun v => f v * (1 - R.ofRat p * f v)) := by
                  intro a S; induction S with
                  | nil => intro _; simp [insertSorted, prodR]
                  | cons y ys ihS =>
                    intro hni
                    have hay : a ≠ y := fun e => hni (e ▸ List.mem_cons_self ..)
                    have hni' : a ∉ ys := fun e => hni (List.mem_cons_of_mem y e)
                    unfold insertSorted
                    by_cases hlt : a < y
                    · simp [hlt, prodR]
                    · have hya : y < a := by omega
                      simp only [hlt, hya, ite_false, ite_true, prodR_cons, ihS hni']
                      rw [← R.mul_assoc, R.mul_comm (f y * (1 - R.ofRat p * f y)), R.mul_assoc]
                have hgen : ∀ (L : List Nat), L.Nodup →
                    prodR (sortList L) (fun v => f v * (1 - R.ofRat p * f v)) =
                    prodR L (fun v => f v * (1 - R.ofRat p * f v)) := by
                  intro L; induction L with
                  | nil => intro _; rfl
                  | cons a as ihL =>
                    intro hnd; rw [List.nodup_cons] at hnd
                    simp only [sortList, prodR_cons, hins a (sortList as) (fun hm => hnd.1 ((mem_sortList_iff as a).mp hm)), ihL hnd.2]
                exact hgen h hhnd
              have hsh_len : (sortList h).length = h.length := sortList_length_of_nodup hhnd
              have hsh_nd : (sortList h).Nodup := (sortList_pairwise h).imp (fun h' => Nat.ne_of_lt h')
              have hsort_app : ∀ z : List Nat, sortList (sortList h ++ z) = sortList (h ++ z) := fun z =>
                sortList_eq_of_mem_iff (sortList_pairwise _) (sortList_pairwise _) (fun u => by
                  rw [mem_sortList_iff, mem_sortList_iff, List.mem_append, List.mem_append, mem_sortList_iff])
              have hb_eq : ∀ z : List Nat, bTuple N r b (sortList h) z = bTuple N r b h z := fun z => by
                unfold bTuple
                have hnd_iff : (sortList h ++ z).Nodup ↔ (h ++ z).Nodup := by
                  rw [List.nodup_append, List.nodup_append]; constructor
                  · rintro ⟨_, hznd, hdisj⟩; exact ⟨hhnd, hznd, fun a ha b' hb' => hdisj a ((mem_sortList_iff h a).mpr ha) b' hb'⟩
                  · rintro ⟨_, hznd, hdisj⟩; exact ⟨hsh_nd, hznd, fun a ha b' hb' => hdisj a ((mem_sortList_iff h a).mp ha) b' hb'⟩
                have hlen_iff : (sortList h ++ z).length ≤ r ↔ (h ++ z).length ≤ r := by simp [hsh_len]
                have hlt_iff : (∀ v ∈ sortList h ++ z, v < N) ↔ (∀ v ∈ h ++ z, v < N) := by
                  constructor <;> intro hlt v hv <;> apply hlt v <;> rw [List.mem_append] at hv ⊢
                  · rcases hv with h1 | h2; exact Or.inl ((mem_sortList_iff h v).mpr h1); exact Or.inr h2
                  · rcases hv with h1 | h2; exact Or.inl ((mem_sortList_iff h v).mp h1); exact Or.inr h2
                rw [hsort_app z]
                by_cases hc : (h ++ z).Nodup ∧ (h ++ z).length ≤ r ∧ (∀ v ∈ h ++ z, v < N)
                · have hc' : (sortList h ++ z).Nodup ∧ (sortList h ++ z).length ≤ r ∧ (∀ v ∈ sortList h ++ z, v < N) :=
                    ⟨hnd_iff.mpr hc.1, hlen_iff.mpr hc.2.1, hlt_iff.mpr hc.2.2⟩
                  rw [ite_eq_left hc', ite_eq_left hc]
                · have hc' : ¬ ((sortList h ++ z).Nodup ∧ (sortList h ++ z).length ≤ r ∧ (∀ v ∈ sortList h ++ z, v < N)) :=
                    fun h' => hc ⟨hnd_iff.mp h'.1, hlen_iff.mp h'.2.1, hlt_iff.mp h'.2.2⟩
                  rw [ite_eq_right hc', ite_eq_right hc]
              rw [hprod_eq, ← sumR_mul_left]; apply sumR_congr; intro m _
              rw [← sumR_mul_left]; apply sumR_congr; intro l _
              have hcon : sumR (tuplesMod N m) (fun x => sumR (tuplesMod N l) (fun y =>
                    bTuple N r b (sortList h) x * bTuple N r b (sortList h) y *
                    prodR (List.finRange m) (fun j => f (x.getD j.val 0)) *
                    prodR (List.finRange l) (fun j => f (y.getD j.val 0)) *
                    (if hasGroup3AP q n V (unionSorted (sortList (sortList h ++ x)) (sortList (sortList h ++ y))) then (1 : R) else 0))) =
                  sumR (tuplesMod N m) (fun x => sumR (tuplesMod N l) (fun y =>
                    bTuple N r b h x * bTuple N r b h y *
                    prodR (List.finRange m) (fun j => f (x.getD j.val 0)) *
                    prodR (List.finRange l) (fun j => f (y.getD j.val 0)) *
                    (if hasGroup3AP q n V (unionSorted (sortList (h ++ x)) (sortList (h ++ y))) then (1 : R) else 0))) :=
                sumR_congr (fun x _ => sumR_congr (fun y _ => by rw [hb_eq x, hb_eq y, hsort_app x, hsort_app y]))
              rw [hcon, R.ofRat_mul]
              let a1 := R.ofRat ((p ^ s)⁻¹); let a2 := prodR h (fun v => f v * (1 - R.ofRat p * f v))
              let a3 := R.ofRat (((fact m * fact l : Nat) : Rat)⁻¹); let a4 := sumR (tuplesMod N m) (fun x => sumR (tuplesMod N l) (fun y =>
                    bTuple N r b h x * bTuple N r b h y *
                    prodR (List.finRange m) (fun j => f (x.getD j.val 0)) *
                    prodR (List.finRange l) (fun j => f (y.getD j.val 0)) *
                    (if hasGroup3AP q n V (unionSorted (sortList (h ++ x)) (sortList (h ++ y))) then (1 : R) else 0)))
              change a1 * a2 * (a3 * a4) = a3 * a1 * (a2 * a4)
              rw [R.mul_assoc a1 a2, ← R.mul_assoc a2 a3 a4, R.mul_comm a2 a3, R.mul_assoc a3 a2 a4,
                  ← R.mul_assoc a1 a3, R.mul_comm a1 a3]
            · simp only [hhnd, ite_false]
              have hb0 : ∀ z : List Nat, bTuple N r b h z = 0 := fun z => by
                unfold bTuple
                have hno : ¬ (h ++ z).Nodup := fun h' => hhnd (List.nodup_append.mp h').1
                simp [hno]
              have h0 : ∀ {α : Type} (L : List α) (g : α → R), (∀ u ∈ L, g u = 0) → sumR L g = 0 := by
                intro _ L g hg; induction L with | nil => rfl | cons u us ih => simp [sumR, hg u (List.mem_cons_self ..), ih (fun z hz => hg z (List.mem_cons_of_mem u hz)), R.zero_add]
              symm; apply h0; intro m _; apply h0; intro l _
              rw [h0 (tuplesMod N m) _ (fun x _ => h0 (tuplesMod N l) _ (fun y _ => by rw [hb0 x]; simp [R.zero_mul])), R.mul_zero, R.mul_zero]
          rw [sumR_congr hsort_h, sumR_swap, ← sumR_mul_left]
          apply sumR_congr; intro m _
          rw [sumR_swap, ← sumR_mul_left]
          apply sumR_congr; intro l _
          rw [sumR_mul_left, ← R.mul_assoc, ← R.ofRat_mul]
          congr 1; congr 1
          have hfs_ne : (fact s : Rat) ≠ 0 := fun e => by have := rat_pos_of_nat (fact_pos s); rw [e] at this; exact Rat.lt_irrefl this
          have hfml_ne : ((fact m * fact l : Nat) : Rat) ≠ 0 := fun e => by
            have := rat_pos_of_nat (Nat.mul_pos (fact_pos m) (fact_pos l)); rw [e] at this; exact Rat.lt_irrefl this
          rw [← Rat.mul_assoc, Rat.mul_comm (fact s : Rat)⁻¹, ← rat_mul_inv hfs_ne hfml_ne, ← Rat.natCast_mul, ← Nat.mul_assoc]
        exact hper_s
      -- Lift `hpt_expand` across `avgAll`!
      have hsum_avg : ∀ {α : Type} (L : List α) (F : α → Rat → (Fin r → Fin n → Nat) → List Nat → R),
          avgAll q r n (fun t ω ζ => sumR L (fun a => F a t ω ζ)) = sumR L (fun a => avgAll q r n (F a)) := by
        intro _ L F; induction L with
        | nil => exact avgAll_const hq 0
        | cons a as ih => rw [sumR_cons, ← ih, ← avgAll_add]; rfl
      dsimp only [E]
      rw [avgAll_congr q r n
        (G := fun t ω ζ =>
          sumR (List.range r) (fun s =>
            sumR ((List.range (r - s)).map (· + 1)) (fun m =>
              sumR ((List.range (r - s)).map (· + 1)) (fun l =>
                R.ofRat (((fact s * fact m * fact l : Nat) : Rat)⁻¹ * (p ^ s)⁻¹) *
                sumR (tuplesMod N s) (fun h => wH t ω ζ h *
                  sumR (tuplesMod N m) (fun x => sumR (tuplesMod N l) (fun y =>
                    bTuple N r b h x * bTuple N r b h y *
                    prodR (List.finRange m) (fun j => fOf t ω ζ (x.getD j.val 0)) *
                    prodR (List.finRange l) (fun j => fOf t ω ζ (y.getD j.val 0)) *
                    (if hasGroup3AP q n V (unionSorted (sortList (h ++ x)) (sortList (h ++ y))) then (1 : R) else 0))))))))
        (fun t _ w _ ζ _ => hpt_expand (fOf t (freqAt r n w) ζ))]
      rw [hsum_avg]; apply sumR_congr; intro s _
      rw [hsum_avg]; apply sumR_congr; intro m _
      rw [hsum_avg]; apply sumR_congr; intro l _
      rw [avgAll_mul_left]
    -- Step 2b: Bound EACH `(s, m, l)` panel via `hasGroup3AP_iff_any_crossEq` + `rank_2r_sub_1_cross_nbc` + `single_ws_panel_bound`!
    have hpanel_bound : ∀ s ∈ List.range r, ∀ m ∈ (List.range (r - s)).map (· + 1),
        ∀ l ∈ (List.range (r - s)).map (· + 1),
        R.ofRat (((fact s * fact m * fact l : Nat) : Rat)⁻¹ * (p ^ s)⁻¹) *
          avgAll q r n (fun t ω ζ =>
            sumR (tuplesMod N s) (fun h => wH t ω ζ h *
              sumR (tuplesMod N m) (fun x => sumR (tuplesMod N l) (fun y =>
                bTuple N r b h x * bTuple N r b h y *
                prodR (List.finRange m) (fun j => fOf t ω ζ (x.getD j.val 0)) *
                prodR (List.finRange l) (fun j => fOf t ω ζ (y.getD j.val 0)) *
                (if hasGroup3AP q n V (unionSorted (sortList (h ++ x)) (sortList (h ++ y))) then (1 : R) else 0))))) ≤
        R.ofRat ((U_sharp r : Rat) * ((2 * A_sharp r : Nat) : Rat) * L_sq_bound r * panelTerm r s m l * ρ) * Q := by
      intro s hs m hm l hl
      have hsr : s < r := List.mem_range.mp hs
      rw [List.mem_map] at hm hl
      obtain ⟨km, hkm, rfl⟩ := hm; obtain ⟨kl, hkl, rfl⟩ := hl
      have hkm_lt : km < r - s := List.mem_range.mp hkm
      have hkl_lt : kl < r - s := List.mem_range.mp hkl
      have hm1 : 1 ≤ km + 1 := Nat.succ_pos km
      have hl1 : 1 ≤ kl + 1 := Nat.succ_pos kl
      have hsm : s + (km + 1) ≤ r := by omega
      have hsl : s + (kl + 1) ≤ r := by omega
      obtain ⟨surv, hsurv_spec, hsurv_len, hsurv_id⟩ := rank_2r_sub_1_cross_nbc (n := n) hq_prime hq hr2 hsm hsl
      -- Step i: Replace `if hasGroup3AP ...` by `sumR surv (fun S => (±1) * prodEqIndN ... S Z)` inside `avgAll`!
      have hrepl : avgAll q r n (fun t ω ζ =>
            sumR (tuplesMod N s) (fun h => wH t ω ζ h *
              sumR (tuplesMod N (km + 1)) (fun x => sumR (tuplesMod N (kl + 1)) (fun y =>
                bTuple N r b h x * bTuple N r b h y *
                prodR (List.finRange (km + 1)) (fun j => fOf t ω ζ (x.getD j.val 0)) *
                prodR (List.finRange (kl + 1)) (fun j => fOf t ω ζ (y.getD j.val 0)) *
                (if hasGroup3AP q n V (unionSorted (sortList (h ++ x)) (sortList (h ++ y))) then (1 : R) else 0))))) =
          sumR surv (fun S =>
            let ws := S.filterMap (fun i => (crossEqs q s (km + 1) (kl + 1))[i]?)
            avgAll q r n (fun t ω ζ =>
              sumR (tuplesMod N s) (fun h => wH t ω ζ h *
                sumR (tuplesMod N (km + 1)) (fun x => sumR (tuplesMod N (kl + 1)) (fun y =>
                  bTuple N r b h x * bTuple N r b h y *
                  prodR (List.finRange (km + 1)) (fun j => fOf t ω ζ (x.getD j.val 0)) *
                  prodR (List.finRange (kl + 1)) (fun j => fOf t ω ζ (y.getD j.val 0)) *
                  ((if decide (S.length % 2 = 1) then (1 : R) else -1) *
                   (if ws.all (fun w => eqZeroN q (s + (km + 1) + (kl + 1)) n w
                       (fun c' i => (V.getD ((h ++ x ++ y).getD i.val 0) (fun _ => 0)) c')) then (1 : R) else 0))))))) := by
        have hsum_avg : ∀ (L : List (List Nat)) (F : List Nat → Rat → (Fin r → Fin n → Nat) → List Nat → R),
            avgAll q r n (fun t ω ζ => sumR L (fun a => F a t ω ζ)) = sumR L (fun a => avgAll q r n (F a)) := by
          intro L F; induction L with
          | nil => exact avgAll_const hq 0
          | cons a as ih => rw [sumR_cons, ← ih, ← avgAll_add]; rfl
        rw [← hsum_avg]; apply avgAll_congr; intro t _ w _ ζ _
        -- Pointwise rewrite + swap `sumR surv` out of `h, x, y`!
        have hpt_hxy : ∀ h ∈ tuplesMod N s, ∀ x ∈ tuplesMod N (km + 1), ∀ y ∈ tuplesMod N (kl + 1),
            bTuple N r b h x * bTuple N r b h y *
            prodR (List.finRange (km + 1)) (fun j => fOf t (freqAt r n w) ζ (x.getD j.val 0)) *
            prodR (List.finRange (kl + 1)) (fun j => fOf t (freqAt r n w) ζ (y.getD j.val 0)) *
            (if hasGroup3AP q n V (unionSorted (sortList (h ++ x)) (sortList (h ++ y))) then (1 : R) else 0) =
            sumR surv (fun S =>
              let ws := S.filterMap (fun i => (crossEqs q s (km + 1) (kl + 1))[i]?)
              bTuple N r b h x * bTuple N r b h y *
              prodR (List.finRange (km + 1)) (fun j => fOf t (freqAt r n w) ζ (x.getD j.val 0)) *
              prodR (List.finRange (kl + 1)) (fun j => fOf t (freqAt r n w) ζ (y.getD j.val 0)) *
              ((if decide (S.length % 2 = 1) then (1 : R) else -1) *
               (if ws.all (fun w' => eqZeroN q (s + (km + 1) + (kl + 1)) n w'
                   (fun c' i => (V.getD ((h ++ x ++ y).getD i.val 0) (fun _ => 0)) c')) then (1 : R) else 0))) := by
          intro h hh x hx y hy
          rw [sumR_mul_left]
          by_cases hbx0 : bTuple N r b h x = 0
          · simp [hbx0, R.zero_mul]
          · by_cases hby0 : bTuple N r b h y = 0
            · simp [hby0, R.zero_mul, R.mul_zero]
            · congr 1
              have hh_spec := mem_tuplesMod_iff.mp hh
              have hx_spec := mem_tuplesMod_iff.mp hx
              have hy_spec := mem_tuplesMod_iff.mp hy
              have hhx_cond : (h ++ x).Nodup ∧ (h ++ x).length ≤ r ∧ ∀ v ∈ h ++ x, v < N := by
                apply Classical.byContradiction; intro hno; apply hbx0; unfold bTuple; exact ite_eq_right hno
              have hhy_cond : (h ++ y).Nodup ∧ (h ++ y).length ≤ r ∧ ∀ v ∈ h ++ y, v < N := by
                apply Classical.byContradiction; intro hno; apply hby0; unfold bTuple; exact ite_eq_right hno
              have hno_hx : hasGroup3AP q n V (sortList (h ++ x)) = false := by
                apply Bool.eq_false_iff.mpr; intro ht; apply hbx0
                unfold bTuple; rw [ite_eq_left hhx_cond]
                dsimp only [b, c]; simp [ht, R.mul_zero]
              have hno_hy : hasGroup3AP q n V (sortList (h ++ y)) = false := by
                apply Bool.eq_false_iff.mpr; intro ht; apply hby0
                unfold bTuple; rw [ite_eq_left hhy_cond]
                dsimp only [b, c]; simp [ht, R.mul_zero]
              have hiff := hasGroup3AP_iff_any_crossEq hq_prime hq V hV_inj
                hh_spec.1 hx_spec.1 hy_spec.1 hhx_cond.1 hhy_cond.1 hh_spec.2 hx_spec.2 hy_spec.2 hno_hx hno_hy
              dsimp only at hiff
              rw [hiff, hsurv_id]
              apply sumR_congr; intro S hS
              have hSlt := (hsurv_spec S hS).2.2.2
              have hsgn_eq : (if S.length % 2 = 1 then (1 : R) else -1) = (if decide (S.length % 2 = 1) then (1 : R) else -1) := by
                by_cases hodd : S.length % 2 = 1 <;> simp [hodd]
              rw [hsgn_eq]; congr 1
              -- Show `prodEqIndN ... S Z = if (S.filterMap ...).all ... then 1 else 0`!
              unfold prodEqIndN
              apply congrArg (fun b : Bool => if b = true then (1 : R) else 0)
              apply Bool.eq_iff_iff.mpr; simp only [List.all_eq_true, List.mem_filterMap]
              constructor
              · rintro h1 w' ⟨i, hi, hget⟩
                have hok := h1 i hi; rw [hget] at hok; exact hok
              · intro h2 i hi
                have hilt : i < (crossEqs q s (km + 1) (kl + 1)).length := hSlt i hi
                rw [List.getElem?_eq_getElem hilt]
                exact h2 _ ⟨i, hi, List.getElem?_eq_getElem hilt⟩
        -- Swap `sumR surv` outside `(h, x, y)`!
        rw [sumR_congr (fun h hh => congrArg (wH t (freqAt r n w) ζ h * ·)
          (sumR_congr (fun x hx => sumR_congr (fun y hy => hpt_hxy h hh x hx y hy))))]
        rw [sumR_congr (fun h _ => by rw [sumR_congr (fun x _ => sumR_swap (tuplesMod N (kl + 1)) surv _), sumR_swap (tuplesMod N (km + 1)) surv, ← sumR_mul_left])]
        exact sumR_swap (tuplesMod N s) surv _
      -- Step ii: Bound each `S ∈ surv` by `single_ws_panel_bound`!
      have hper_S : ∀ S ∈ surv,
          let ws := S.filterMap (fun i => (crossEqs q s (km + 1) (kl + 1))[i]?)
          avgAll q r n (fun t ω ζ =>
            sumR (tuplesMod N s) (fun h => wH t ω ζ h *
              sumR (tuplesMod N (km + 1)) (fun x => sumR (tuplesMod N (kl + 1)) (fun y =>
                bTuple N r b h x * bTuple N r b h y *
                prodR (List.finRange (km + 1)) (fun j => fOf t ω ζ (x.getD j.val 0)) *
                prodR (List.finRange (kl + 1)) (fun j => fOf t ω ζ (y.getD j.val 0)) *
                ((if decide (S.length % 2 = 1) then (1 : R) else -1) *
                 (if ws.all (fun w' => eqZeroN q (s + (km + 1) + (kl + 1)) n w'
                     (fun c' i => (V.getD ((h ++ x ++ y).getD i.val 0) (fun _ => 0)) c')) then (1 : R) else 0)))))) ≤
          R.ofRat (((2 * A_sharp r : Nat) : Rat) * L_sq_bound r * ((fact s * (s + 1) : Nat) : Rat) *
            (2 * ρ) * (4 * p) ^ s * ((4 : Rat) / 3) ^ (s + (km + 1) + (kl + 1)) *
            (((6 * r : Nat) : Rat) ^ ((km + 1) + (kl + 1) - 1))) * Q := by
        intro S hS ws
        obtain ⟨hS1, _, _, hSlt⟩ := hsurv_spec S hS
        have hws_ne : ws ≠ [] := by
          cases hSc : S with
          | nil => rw [hSc] at hS1; simp at hS1
          | cons i0 is =>
            have hi0_lt : i0 < (crossEqs q s (km + 1) (kl + 1)).length := hSlt i0 (by rw [hSc]; exact List.mem_cons_self ..)
            dsimp only [ws]; rw [hSc, List.filterMap_cons, List.getElem?_eq_getElem hi0_lt]
            exact List.cons_ne_nil _ _
        have hws_mem : ∀ w' ∈ ws, w' ∈ crossEqs q s (km + 1) (kl + 1) := by
          intro w' hw'; dsimp only [ws] at hw'; rw [List.mem_filterMap] at hw'
          obtain ⟨i, _, hget⟩ := hw'; exact List.mem_of_getElem? hget
        have hres := single_ws_panel_bound hq_prime hq hr2 V hV_inj hρ_pos (by rw [← hp_eq_ρ2]; exact hp_le)
          c hm1 hl1 hsm hsl ws hws_ne hws_mem (decide (S.length % 2 = 1))
        dsimp only at hres
        rw [← hp_eq_ρ2] at hres
        exact hres
      -- Step iii: Sum over `S ∈ surv` (`surv.length ≤ U_sharp r`) and multiply by `((s! * m! * l!)⁻¹ * (p^s)⁻¹)`!
      let B_S : Rat := ((2 * A_sharp r : Nat) : Rat) * L_sq_bound r * ((fact s * (s + 1) : Nat) : Rat) *
        (2 * ρ) * (4 * p) ^ s * ((4 : Rat) / 3) ^ (s + (km + 1) + (kl + 1)) *
        (((6 * r : Nat) : Rat) ^ ((km + 1) + (kl + 1) - 1))
      have hB_S_nn : (0 : Rat) ≤ B_S := by
        dsimp only [B_S]
        have hL_nn : (0 : Rat) ≤ L_sq_bound r := by
          unfold L_sq_bound
          exact Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (rat_nonneg_nat _) (Rat.mul_nonneg (rat_nonneg_nat _) (rat_nonneg_nat _)))
            (Rat.mul_nonneg (Rat.le_of_lt (rat_pow_pos (rat_pos_of_nat (by omega)) _)) (Rat.le_of_lt (rat_pow_pos (rat_pos_of_nat (by omega)) _))))
            (sumRat_nonneg (fun k _ => Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos
              (rat_pos_of_nat (Nat.mul_pos (fact_pos k) (fact_pos (r - k))))
              (rat_pos_of_nat (Nat.mul_pos (fact_pos k) (fact_pos (r - k))))))))
        exact Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
          (rat_nonneg_nat _) hL_nn) (rat_nonneg_nat _)) (Rat.mul_nonneg (by decide) (Rat.le_of_lt hρ_pos)))
          (Rat.le_of_lt (rat_pow_pos (Rat.mul_pos (by decide) hp) s)))
          (Rat.le_of_lt (rat_pow_pos (by grind : (0 : Rat) < (4 : Rat) / 3) _)))
          (Rat.le_of_lt (rat_pow_pos (rat_pos_of_nat (by omega)) _))
      have hsum_surv : sumR surv (fun S =>
            let ws := S.filterMap (fun i => (crossEqs q s (km + 1) (kl + 1))[i]?)
            avgAll q r n (fun t ω ζ =>
              sumR (tuplesMod N s) (fun h => wH t ω ζ h *
                sumR (tuplesMod N (km + 1)) (fun x => sumR (tuplesMod N (kl + 1)) (fun y =>
                  bTuple N r b h x * bTuple N r b h y *
                  prodR (List.finRange (km + 1)) (fun j => fOf t ω ζ (x.getD j.val 0)) *
                  prodR (List.finRange (kl + 1)) (fun j => fOf t ω ζ (y.getD j.val 0)) *
                  ((if decide (S.length % 2 = 1) then (1 : R) else -1) *
                   (if ws.all (fun w' => eqZeroN q (s + (km + 1) + (kl + 1)) n w'
                       (fun c' i => (V.getD ((h ++ x ++ y).getD i.val 0) (fun _ => 0)) c')) then (1 : R) else 0))))))) ≤
          R.ofRat ((U_sharp r : Rat) * B_S) * Q := by
        have h1 : sumR surv (fun S =>
              let ws := S.filterMap (fun i => (crossEqs q s (km + 1) (kl + 1))[i]?)
              avgAll q r n (fun t ω ζ =>
                sumR (tuplesMod N s) (fun h => wH t ω ζ h *
                  sumR (tuplesMod N (km + 1)) (fun x => sumR (tuplesMod N (kl + 1)) (fun y =>
                    bTuple N r b h x * bTuple N r b h y *
                    prodR (List.finRange (km + 1)) (fun j => fOf t ω ζ (x.getD j.val 0)) *
                    prodR (List.finRange (kl + 1)) (fun j => fOf t ω ζ (y.getD j.val 0)) *
                    ((if decide (S.length % 2 = 1) then (1 : R) else -1) *
                     (if ws.all (fun w' => eqZeroN q (s + (km + 1) + (kl + 1)) n w'
                         (fun c' i => (V.getD ((h ++ x ++ y).getD i.val 0) (fun _ => 0)) c')) then (1 : R) else 0))))))) ≤
            sumR surv (fun _ => R.ofRat B_S * Q) :=
          sumR_le (fun S hS => hper_S S hS)
        have hconst : ∀ (L : List (List Nat)) (x : R), sumR L (fun _ => x) = R.ofRat (L.length : Rat) * x := by
          intro L x; induction L with
          | nil => simp [sumR, R_ofRat_zero, R.zero_mul]
          | cons _ xs ih =>
            rw [sumR_cons, ih, List.length_cons]
            have h1' : ((xs.length + 1 : Nat) : Rat) = 1 + (xs.length : Rat) := by rw [Rat.natCast_add]; grind
            rw [h1', R.ofRat_add, R.add_mul, R_ofRat_one, R.one_mul]
        rw [hconst, ← R.mul_assoc, ← R.ofRat_mul] at h1
        have hle_U : (surv.length : Rat) * B_S ≤ (U_sharp r : Rat) * B_S :=
          Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hsurv_len) hB_S_nn
        exact R.le_trans h1 (R.mul_le_mul_of_nonneg_right ((R.ofRat_le_iff _ _).mpr hle_U) hQ_nn)
      rw [hrepl]
      have hcoeff_nn : (0 : Rat) ≤ ((fact s * fact (km + 1) * fact (kl + 1) : Nat) : Rat)⁻¹ * (p ^ s)⁻¹ :=
        Rat.mul_nonneg
          (Rat.le_of_lt (Rat.inv_pos.mpr (rat_pos_of_nat (Nat.mul_pos (Nat.mul_pos (fact_pos s) (fact_pos (km + 1))) (fact_pos (kl + 1))))))
          (Rat.le_of_lt (Rat.inv_pos.mpr (rat_pow_pos hp s)))
      have hmul := R.mul_le_mul_of_nonneg_left hsum_surv ((R.ofRat_le_iff 0 _).mpr hcoeff_nn)
      rw [← R.mul_assoc, ← R.ofRat_mul] at hmul
      -- Exact algebraic cancellation of `fact s` and `p ^ s`!
      have hrat_eq : (((fact s * fact (km + 1) * fact (kl + 1) : Nat) : Rat)⁻¹ * (p ^ s)⁻¹) * ((U_sharp r : Rat) * B_S) =
          (U_sharp r : Rat) * ((2 * A_sharp r : Nat) : Rat) * L_sq_bound r * panelTerm r s (km + 1) (kl + 1) * ρ := by
        dsimp only [B_S]; unfold panelTerm
        have hfs_ne : (fact s : Rat) ≠ 0 := fun e => by have := rat_pos_of_nat (fact_pos s); rw [e] at this; exact Rat.lt_irrefl this
        have hfml_ne : ((fact (km + 1) * fact (kl + 1) : Nat) : Rat) ≠ 0 := fun e => by
          have := rat_pos_of_nat (Nat.mul_pos (fact_pos (km + 1)) (fact_pos (kl + 1))); rw [e] at this; exact Rat.lt_irrefl this
        have hps_ne : p ^ s ≠ 0 := fun e => by have := rat_pow_pos hp s; rw [e] at this; exact Rat.lt_irrefl this
        have hinv_split : ((fact s * fact (km + 1) * fact (kl + 1) : Nat) : Rat)⁻¹ =
            (fact s : Rat)⁻¹ * ((fact (km + 1) * fact (kl + 1) : Nat) : Rat)⁻¹ := by
          rw [Nat.mul_assoc, Rat.natCast_mul, rat_mul_inv hfs_ne hfml_ne, Rat.mul_comm]
        have h4p_pow : ∀ k : Nat, (4 * p) ^ k = ((4 ^ k : Nat) : Rat) * p ^ k := fun k => by
          induction k with
          | zero => grind
          | succ j ihj =>
            rw [Rat.pow_succ, Nat.pow_succ, Rat.pow_succ, Rat.natCast_mul, ihj]; grind
        rw [hinv_split, h4p_pow s, Rat.natCast_mul (fact s) (s + 1)]
        have hc1 := Rat.inv_mul_cancel (fact s : Rat) hfs_ne
        have hc2 := Rat.inv_mul_cancel (p ^ s) hps_ne
        calc ((fact s : Rat)⁻¹ * ((fact (km + 1) * fact (kl + 1) : Nat) : Rat)⁻¹ * (p ^ s)⁻¹) *
              ((U_sharp r : Rat) *
                (((2 * A_sharp r : Nat) : Rat) * L_sq_bound r * ((fact s : Rat) * ((s + 1 : Nat) : Rat)) *
                  (2 * ρ) * (((4 ^ s : Nat) : Rat) * p ^ s) * ((4 : Rat) / 3) ^ (s + (km + 1) + (kl + 1)) *
                  (((6 * r : Nat) : Rat) ^ ((km + 1) + (kl + 1) - 1))))
            = ((fact s : Rat)⁻¹ * (fact s : Rat)) * ((p ^ s)⁻¹ * p ^ s) *
              ((U_sharp r : Rat) * ((2 * A_sharp r : Nat) : Rat) * L_sq_bound r *
                (((fact (km + 1) * fact (kl + 1) : Nat) : Rat)⁻¹ * ((4 : Rat) / 3) ^ (s + (km + 1) + (kl + 1)) *
                  ((4 ^ s : Nat) : Rat) * 2 * ((s + 1 : Nat) : Rat) * (((6 * r : Nat) : Rat) ^ ((km + 1) + (kl + 1) - 1))) * ρ) := by grind
          _ = 1 * 1 * _ := by rw [hc1, hc2]
          _ = _ := by grind
      rwa [hrat_eq] at hmul
    -- Step 2c: Sum `hpanel_bound` over `(s, m, l)` to obtain `E ≤ (1 / 2) * Q`, hence `Q - E ≥ 0`!
    have hE_le : E ≤ R.ofRat ((1 : Rat) / 2) * Q := by
      rw [hE_panels]
      have h1 : sumR (List.range r) (fun s =>
            sumR ((List.range (r - s)).map (· + 1)) (fun m =>
              sumR ((List.range (r - s)).map (· + 1)) (fun l =>
                R.ofRat (((fact s * fact m * fact l : Nat) : Rat)⁻¹ * (p ^ s)⁻¹) *
                  avgAll q r n (fun t ω ζ =>
                    sumR (tuplesMod N s) (fun h => wH t ω ζ h *
                      sumR (tuplesMod N m) (fun x => sumR (tuplesMod N l) (fun y =>
                        bTuple N r b h x * bTuple N r b h y *
                        prodR (List.finRange m) (fun j => fOf t ω ζ (x.getD j.val 0)) *
                        prodR (List.finRange l) (fun j => fOf t ω ζ (y.getD j.val 0)) *
                        (if hasGroup3AP q n V (unionSorted (sortList (h ++ x)) (sortList (h ++ y))) then (1 : R) else 0)))))))) ≤
          sumR (List.range r) (fun s =>
            sumR ((List.range (r - s)).map (· + 1)) (fun m =>
              sumR ((List.range (r - s)).map (· + 1)) (fun l =>
                R.ofRat ((U_sharp r : Rat) * ((2 * A_sharp r : Nat) : Rat) * L_sq_bound r * panelTerm r s m l * ρ) * Q))) :=
        sumR_le (fun s hs => sumR_le (fun m hm => sumR_le (fun l hl => hpanel_bound s hs m hm l hl)))
      have hfactor : sumR (List.range r) (fun s =>
            sumR ((List.range (r - s)).map (· + 1)) (fun m =>
              sumR ((List.range (r - s)).map (· + 1)) (fun l =>
                R.ofRat ((U_sharp r : Rat) * ((2 * A_sharp r : Nat) : Rat) * L_sq_bound r * panelTerm r s m l * ρ) * Q))) =
          R.ofRat (C_sharp r * ρ) * Q := by
        rw [sumR_congr (fun s _ => by
              rw [sumR_congr (fun m _ => by
                    rw [sumR_mul_right, sumR_ofRat, sumRat_mul_right, sumRat_mul_left]),
                  sumR_mul_right, sumR_ofRat, sumRat_mul_right, sumRat_mul_left]),
            sumR_mul_right, sumR_ofRat, sumRat_mul_right, sumRat_mul_left]
        rfl
      rw [hfactor] at h1
      have hCρ : C_sharp r * ρ = (1 : Rat) / 2 := by
        dsimp only [ρ]
        have h2ne : (2 : Rat) ≠ 0 := by decide
        rw [rat_mul_inv h2ne hC_ne, ← Rat.mul_assoc, Rat.mul_inv_cancel _ hC_ne, Rat.one_mul]
        grind
      rwa [hCρ] at h1
    -- Conclude `0 ≤ Q - E` from `E ≤ (1/2) * Q` and `0 ≤ Q`!
    have hhalf_Q : R.ofRat ((1 : Rat) / 2) * Q + R.ofRat ((1 : Rat) / 2) * Q = Q := by
      rw [← R.add_mul, ← R.ofRat_add]
      have h12 : ((1 : Rat) / 2) + ((1 : Rat) / 2) = 1 := by grind
      rw [h12, R_ofRat_one, R.one_mul]
    have hQhalf_nn : 0 ≤ R.ofRat ((1 : Rat) / 2) * Q :=
      R.mul_nonneg ((R.ofRat_le_iff 0 _).mpr (by grind)) hQ_nn
    have hE_le_Q : E ≤ Q := R.le_trans hE_le (by
      have := R.add_le_add_left hQhalf_nn (R.ofRat ((1 : Rat) / 2) * Q)
      rwa [R.add_zero, hhalf_Q] at this)
    have hsub := R.add_le_add hE_le_Q (R.le_refl (-E))
    rw [R.add_neg_cancel, ← R.sub_eq_add_neg] at hsub
    exact hsub

/-! ## Section 5. The 4 Unconditional All-Order Master Theorems -/

/-- **Master Theorem 1 (General Finite Abelian Group Hypergraphs `V ⊆ F_q^n`)**:
    For ALL orders `r ≥ 1`, ALL odd primes `q ≥ 3`, ALL dimensions `n`, and ALL finite
    vertex sets `V ⊆ F_q^n` whose elements are pairwise distinct mod `q`,
    there exists a positive common denominator `D > 0` and an EXACT integer-valued
    order-`r` nonnegative Lasserre feasible functional `μ : List Nat → Int` with
    **EXACT linear objective** `∑_{i < |V|} μ([i]) = D * c_sharp(r) * |V|`! -/
theorem lasserre_group_all_order_unconditional {r q n : Nat} (hq_prime : IsPrime q) (hq : 3 ≤ q)
    (hr : 1 ≤ r) (V : List (Fin n → Nat))
    (hV_inj : ∀ i j, i < V.length → j < V.length → (∀ c : Fin n, (V.getD i (fun _ => 0)) c % q = (V.getD j (fun _ => 0)) c % q) → i = j) :
    ∃ (D : Nat) (μ : List Nat → Int),
      FeasibleGroupLasserrePos r q n V D μ ∧
      ((sumObjLasserre V.length μ : Int) : Rat) = (D : Rat) * c_sharp r * (V.length : Rat) := by
  let y : List Nat → Rat := maskedMomentRat (r := r) hq V (p_sharp r)
  have hp0 : 0 ≤ p_sharp r := Rat.le_of_lt (p_sharp_pos hr)
  obtain ⟨D, μ, hfeas, hcast⟩ := rat_to_group_feasible (r := r) (q := q) (n := n) (V := V) y
    (maskedMomentRat_nil (r := r) hq V (p_sharp r))
    (maskedMomentRat_nonneg (r := r) hq hr V hp0)
    (fun U _ _ _ h3 => by unfold y maskedMomentRat; simp [h3])
    (maskedMomentRat_psd hq_prime hq hr V hV_inj)
  refine ⟨D, μ, hfeas, ?_⟩
  -- Compute exact objective `sumObjLasserre V.length μ = ∑_{i < V.length} μ([i]) = D * c_sharp r * V.length`!
  unfold sumObjLasserre
  have hsum_cast : ∀ (L : List Nat), (∀ i ∈ L, i < V.length) →
      ((sumList L (fun i => μ [i]) : Int) : Rat) = (D : Rat) * c_sharp r * (L.length : Rat) := by
    intro L; induction L with
    | nil => intro _; simp [sumList, Rat.mul_zero]
    | cons i is ih =>
      intro hlt
      have hi : i < V.length := hlt i (List.mem_cons_self ..)
      have hμi : ((μ [i] : Int) : Rat) = (D : Rat) * c_sharp r := by
        have h1 := hcast [i] (List.pairwise_singleton _ _) (fun z hz => by simp at hz; rwa [hz]) (by simp; omega)
        rw [h1]; unfold y c_sharp; rw [maskedMomentRat_singleton (r := r) hq hr V (p_sharp r) i]
      simp only [sumList, Rat.intCast_add, List.length_cons, hμi, ih (fun z hz => hlt z (List.mem_cons_of_mem i hz))]
      rw [Rat.natCast_add]; grind
  have hres := hsum_cast (List.range V.length) (fun i hi => List.mem_range.mp hi)
  rwa [List.length_range] at hres

/-- **Master Theorem 2 (Literal Erdős #142 Interval Hypergraphs `H_k(N)` — ALL `r ≥ 1, k ≥ 3, N`)**:
    For ALL orders `r ≥ 1`, ALL progression lengths `k ≥ 3`, and ALL interval sizes `N : Nat`,
    there exists a positive common denominator `D > 0` and an EXACT integer-valued
    literal Atlas `FeasibleLasserrePos r k N D μ` witness achieving
    `∑_{i < N} μ([i]) = D * c_sharp(r) * N`! -/
theorem lasserre_interval_all_order_unconditional {r k N : Nat} (hr : 1 ≤ r) (hk : 3 ≤ k) :
    ∃ (D : Nat) (μ : List Nat → Int),
      FeasibleLasserrePos r k N D μ ∧
      ((sumObjLasserre N μ : Int) : Rat) = (D : Rat) * c_sharp r * (N : Rat) := by
  obtain ⟨q, hq_gt, hq_prime⟩ := exists_prime_gt (max 2 (2 * N))
  have hq3 : 3 ≤ q := by omega
  have hq2N : 2 * N < q := by omega
  let V : List (Fin 1 → Nat) := (List.range N).map (fun x (_ : Fin 1) => x)
  have hVlen : V.length = N := by simp [V]
  have hV_inj : ∀ i j, i < V.length → j < V.length →
      (∀ c : Fin 1, (V.getD i (fun _ => 0)) c % q = (V.getD j (fun _ => 0)) c % q) → i = j := by
    intro i j hi hj heq
    have hiN : i < N := by omega
    have hjN : j < N := by omega
    have hgi : (V.getD i (fun _ => 0)) ⟨0, by decide⟩ = i := by
      rw [list_getD_eq_getElem _ _ _ hi]; simp [V]
    have hgj : (V.getD j (fun _ => 0)) ⟨0, by decide⟩ = j := by
      rw [list_getD_eq_getElem _ _ _ hj]; simp [V]
    have hmod := heq ⟨0, by decide⟩
    rw [hgi, hgj, Nat.mod_eq_of_lt (by omega : i < q), Nat.mod_eq_of_lt (by omega : j < q)] at hmod
    exact hmod
  obtain ⟨D, μ, hfeasG, hobjG⟩ := lasserre_group_all_order_unconditional hq_prime hq3 hr V hV_inj
  rw [hVlen] at hobjG
  refine ⟨D, μ, ⟨⟨hfeasG.D_pos, hfeasG.norm, ?_, ?_⟩, hfeasG.nonneg⟩, hobjG⟩
  · intro U hpw hlt hlen hkap
    exact hfeasG.ap3_zero U hpw (fun z hz => by rw [hVlen]; exact hlt z hz) hlen
      (hasGroup3AP_of_hasKAP hq2N hk hlt hkap)
  · intro v; have := hfeasG.psd v; rwa [hVlen] at this

/-- **Master Theorem 3 (Cap-Set Hypergraphs `F_3^n` — ALL `r ≥ 1, n`)**:
    For ALL orders `r ≥ 1` and ALL dimensions `n : Nat`, there exists a positive common
    denominator `D > 0` and an EXACT integer-valued order-`r` nonnegative Lasserre feasible
    functional `μ` on the cap-set hypergraph `V = F_3^n` (`|V| = 3^n`) achieving
    `∑_{v ∈ F_3^n} μ([v]) = D * c_sharp(r) * 3^n`! -/
theorem lasserre_capset_all_order_unconditional {r n : Nat} (hr : 1 ≤ r) :
    let V : List (Fin n → Nat) := (tuplesMod 3 n).map (gAt n)
    ∃ (D : Nat) (μ : List Nat → Int),
      FeasibleGroupLasserrePos r 3 n V D μ ∧
      V.length = 3 ^ n ∧
      ((sumObjLasserre (3 ^ n) μ : Int) : Rat) = (D : Rat) * c_sharp r * ((3 ^ n : Nat) : Rat) := by
  intro V
  have hVlen : V.length = 3 ^ n := by dsimp only [V]; rw [List.length_map, tuplesMod_length]
  have hV_inj : ∀ i j, i < V.length → j < V.length →
      (∀ c : Fin n, (V.getD i (fun _ => 0)) c % 3 = (V.getD j (fun _ => 0)) c % 3) → i = j := by
    intro i j hi hj heq
    have hi' : i < (tuplesMod 3 n).length := by dsimp only [V] at hi; rw [List.length_map] at hi; exact hi
    have hj' : j < (tuplesMod 3 n).length := by dsimp only [V] at hj; rw [List.length_map] at hj; exact hj
    have hti := mem_tuplesMod_iff.mp (List.getElem_mem hi')
    have htj := mem_tuplesMod_iff.mp (List.getElem_mem hj')
    have hlist_eq : (tuplesMod 3 n)[i]'hi' = (tuplesMod 3 n)[j]'hj' := by
      apply List.ext_getElem (by rw [hti.1, htj.1])
      intro k hk1 hk2
      have hk_n : k < n := by omega
      have hmod := heq ⟨k, hk_n⟩
      have hvi : (V.getD i (fun _ => 0)) ⟨k, hk_n⟩ = ((tuplesMod 3 n)[i]'hi')[k]'hk1 := by
        rw [list_getD_eq_getElem _ _ _ hi]; dsimp only [V]; rw [List.getElem_map]
        unfold gAt; exact list_getD_eq_getElem _ _ _ hk1
      have hvj : (V.getD j (fun _ => 0)) ⟨k, hk_n⟩ = ((tuplesMod 3 n)[j]'hj')[k]'hk2 := by
        rw [list_getD_eq_getElem _ _ _ hj]; dsimp only [V]; rw [List.getElem_map]
        unfold gAt; exact list_getD_eq_getElem _ _ _ hk2
      have hlt1 : ((tuplesMod 3 n)[i]'hi')[k]'hk1 < 3 := hti.2 _ (List.getElem_mem hk1)
      have hlt2 : ((tuplesMod 3 n)[j]'hj')[k]'hk2 < 3 := htj.2 _ (List.getElem_mem hk2)
      rw [hvi, hvj, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
      exact hmod
    exact nodup_getElem_inj (tuplesMod_nodup 3 n) hi' hj' hlist_eq
  obtain ⟨D, μ, hfeas, hobj⟩ := lasserre_group_all_order_unconditional isPrime_three (by decide) hr V hV_inj
  rw [hVlen] at hobj
  exact ⟨D, μ, hfeas, hVlen, hobj⟩

/-- **Master Theorem 4 (Localizing Edge-Constraint Order-`r` Lasserre Barrier — ALL `r ≥ 1, k ≥ 3, N`)**:
    For ALL orders `r ≥ 1`, ALL `k ≥ 3`, and ALL `N : Nat`, there exists a positive denominator
    `D > 0` and an EXACT integer-valued moment functional `μ` satisfying:
    (a) literal Atlas `FeasibleLasserrePos r k N D μ`,
    (b) EVERY localizing 3-AP edge PSD inequality `L((2 - X_a - X_b - X_c) g^2) ≥ 0`
        for every 3-AP `{a, b, c} ⊆ [0, N)` (`a < b < c`, `a + c = 2b`) and every degree-`(r - 1)` `g`,
    (c) EXACT linear objective `∑_{i < N} μ([i]) = D * c_sharp(r + 2) * N`! -/
theorem lasserre_localizing_all_order_unconditional {r k N : Nat} (hr : 1 ≤ r) (hk : 3 ≤ k) :
    ∃ (D : Nat) (μ : List Nat → Int),
      FeasibleLasserrePos r k N D μ ∧
      (∀ (a b c : Nat), a < b → b < c → c < N → a + c = 2 * b →
        ∀ (g : List Nat → Int),
          let quadWith (f : List Nat → Int) : Int :=
            sumList (subsetsLe N (r - 1)) (fun I =>
              sumList (subsetsLe N (r - 1)) (fun J => g I * g J * f (unionSorted I J)))
          0 ≤ 2 * quadWith μ
              - quadWith (fun U => μ (unionSorted [a] U))
              - quadWith (fun U => μ (unionSorted [b] U))
              - quadWith (fun U => μ (unionSorted [c] U))) ∧
      ((sumObjLasserre N μ : Int) : Rat) = (D : Rat) * c_sharp (r + 2) * (N : Rat) := by
  obtain ⟨q, hq_gt, hq_prime⟩ := exists_prime_gt (max 2 (2 * N))
  have hq3 : 3 ≤ q := by omega
  have hq2N : 2 * N < q := by omega
  let V : List (Fin 1 → Nat) := (List.range N).map (fun x (_ : Fin 1) => x)
  have hVlen : V.length = N := by simp [V]
  have hV_inj : ∀ i j, i < V.length → j < V.length →
      (∀ c : Fin 1, (V.getD i (fun _ => 0)) c % q = (V.getD j (fun _ => 0)) c % q) → i = j := by
    intro i j hi hj heq
    have hiN : i < N := by omega
    have hjN : j < N := by omega
    have hgi : (V.getD i (fun _ => 0)) ⟨0, by decide⟩ = i := by
      rw [list_getD_eq_getElem _ _ _ hi]; simp [V]
    have hgj : (V.getD j (fun _ => 0)) ⟨0, by decide⟩ = j := by
      rw [list_getD_eq_getElem _ _ _ hj]; simp [V]
    have hmod := heq ⟨0, by decide⟩
    rw [hgi, hgj, Nat.mod_eq_of_lt (by omega : i < q), Nat.mod_eq_of_lt (by omega : j < q)] at hmod
    exact hmod
  obtain ⟨D, μ, hfeasG, hobjG⟩ := lasserre_group_all_order_unconditional (r := r + 2) hq_prime hq3 (by omega) V hV_inj
  rw [hVlen] at hobjG
  have hfeas2 : FeasibleLasserre (r + 2) k N D μ :=
    ⟨hfeasG.D_pos, hfeasG.norm,
      fun U hpw hlt hlen hkap => hfeasG.ap3_zero U hpw (fun z hz => by rw [hVlen]; exact hlt z hz) hlen
        (hasGroup3AP_of_hasKAP hq2N hk hlt hkap),
      fun v => by have := hfeasG.psd v; rwa [hVlen] at this⟩
  -- Restrict order `r + 2` PSD to order `r` PSD!
  have hpsd_r : ∀ v : List Nat → Int, 0 ≤ quadLasserre r N μ v := by
    intro v
    let v' : List Nat → Int := fun I => if I.length ≤ r then v I else 0
    have hsplit : subsetsLe N (r + 2) = subsetsLe N r ++
        ((List.range (r + 3)).drop (r + 1)).flatMap (fun m => subsetsOfSize N m) := by
      unfold subsetsLe; rw [← List.flatMap_append]; congr 1
      have htake : (List.range (r + 3)).take (r + 1) = List.range (r + 1) := by
        apply List.ext_getElem (by simp) (fun i _ _ => by simp)
      have := List.take_append_drop (r + 1) (List.range (r + 3))
      rw [htake] at this; exact this.symm
    have hrest : ∀ (p : List Nat → Int), (∀ I, r < I.length → p I = 0) →
        sumList (subsetsLe N (r + 2)) p = sumList (subsetsLe N r) p := by
      intro p hp
      rw [hsplit, sumList_append]
      have hz : ∀ (L : List (List Nat)), (∀ I ∈ L, p I = 0) → sumList L p = 0 := by
        intro L hL; induction L with | nil => rfl | cons u us ih => simp [sumList, hL u (List.mem_cons_self ..), ih (fun z hz => hL z (List.mem_cons_of_mem u hz))]
      have hzero : sumList (((List.range (r + 3)).drop (r + 1)).flatMap (fun m => subsetsOfSize N m)) p = 0 := by
        apply hz; intro I hI; rw [List.mem_flatMap] at hI; obtain ⟨m, hm, hIm⟩ := hI
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hm
        rw [List.getElem_drop, List.getElem_range] at hIm
        exact hp I (by have := (mem_subsetsOfSize_iff.mp hIm).1; omega)
      rw [hzero, Int.add_zero]
    have hq_eq : quadLasserre (r + 2) N μ v' = quadLasserre r N μ v := by
      unfold quadLasserre
      rw [hrest _ (fun I hI => by
        have hv0 : v' I = 0 := by dsimp only [v']; simp [show ¬ I.length ≤ r by omega]
        have hz : ∀ L : List (List Nat), sumList L (fun J => v' I * v' J * μ (unionSorted I J)) = 0 := by
          intro L; induction L with | nil => rfl | cons _ _ ih => rw [sumList, ih, hv0, Int.zero_mul, Int.zero_mul, Int.zero_add]
        exact hz _)]
      apply sumList_congr; intro I hI
      have hIlen : I.length ≤ r := (mem_subsetsLe_iff.mp hI).1
      rw [hrest _ (fun J hJ => by
        have hv0 : v' J = 0 := by dsimp only [v']; simp [show ¬ J.length ≤ r by omega]
        simp [hv0])]
      apply sumList_congr; intro J hJ
      have hJlen : J.length ≤ r := (mem_subsetsLe_iff.mp hJ).1
      dsimp only [v']; simp [hIlen, hJlen]
    rw [← hq_eq]; exact hfeas2.psd v'
  refine ⟨D, μ, ⟨⟨hfeasG.D_pos, hfeasG.norm,
    fun U hpw hlt hlen hkap => hfeas2.kap_zero U hpw hlt (by omega) hkap, hpsd_r⟩, hfeasG.nonneg⟩, ?_, hobjG⟩
  intro a b c hab hbc hcN hsum g
  refine localizing_edge_psd_of_order_add_two hr hfeas2 (by omega) (by omega) hcN ?_ g
  intro U hUpw hUlt hUlen haU hbU hcU
  apply hfeasG.ap3_zero U hUpw (fun z hz => by rw [hVlen]; exact hUlt z hz) hUlen
  -- `{a, b, c} ⊆ U` with `a < b < c < N` and `a + c = 2 * b` implies `hasGroup3AP q 1 V U = true`!
  unfold hasGroup3AP; simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨a, haU, b, hbU, c, hcU, ⟨by omega, by omega, by omega⟩, ?_⟩
  have hga : V[a]? = some (fun _ => a) := by
    rw [List.getElem?_eq_getElem (by rw [hVlen]; omega)]; simp [V]
  have hgb : V[b]? = some (fun _ => b) := by
    rw [List.getElem?_eq_getElem (by rw [hVlen]; omega)]; simp [V]
  have hgc : V[c]? = some (fun _ => c) := by
    rw [List.getElem?_eq_getElem (by rw [hVlen]; omega)]; simp [V]
  rw [hga, hgb, hgc]; unfold isGroup3AP
  rw [List.all_eq_true]; intro _ _; simp [hsum]

end AllOrderLasserre

