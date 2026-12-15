-- SPDX-License-Identifier: Apache-2.0
module

public import AllOrderLasserre.PrimeField

/-!
# Exact Rational Frequency Domination Law & Projected-Subspace Fiber Uniformity

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, Lean 4.35.0 (`Std` only).

Provides:
1. `sumRat` finite rational sums and the **3-line exact rational Domination Law**
   (`exists_domination_law`): for any nonempty finite set `W` and nonempty list `Ks` of
   stochastic kernels on `W`, there exists an explicit exact rational probability measure
   `μ : α → Rat` (`μ ≥ 0`, `∑_W μ = 1`) such that for every `K ∈ Ks` and every `y ∈ W`,
   `∑_{x ∈ W} μ(x) K(x, y) ≤ 2 |Ks| μ(y)`.
2. Exact expectation domination over `R` (`domination_expectation`), AND exact rationality
   of character averages under linear-shift kernels (`domination_char_avg_rat`).
3. Ambient group `G = F_q^n` (`tuplesMod q n`), characters `chiG`, full group orthogonality
   (`sumC_chiG_orthog`), and `n`-coordinate Fiber Uniformity (`avgG_drop_dep`,
   `avgG_scale_head`, `avgG_same_span`).
4. **Sharpened Projected-Subspace Domination Pool (`projPool`, `basisList`)**:
   Every crossing 3-AP equation projected to one side (`≤ r` slots) lies in `projPool q r`
   of size `P_r = r + 3 * r*(r-1)/2`. By `steinitz_dim_bound` + `avgG_same_span`, ANY number
   of crossing shift columns reduces to a single canonical basis in `basisList q r` of size
   `S_r ≤ 1 + ∑_{d=0}^{r-1} C(P_r, d)` (`S_3 = 80`, vs `1.04e14` in `FourierLasserre.tex`!).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace AllOrderLasserre

/-! ## Section 1. Finite Rational Sums & Exact Rational Domination Law -/

private theorem rat_natCast_lt {a b : Nat} : (a : Rat) < (b : Rat) ↔ a < b := by
  constructor
  · intro h
    have hle : a ≤ b := rat_natCast_le.mp (Rat.le_of_lt h)
    have hne : a ≠ b := fun heq => by subst heq; exact Rat.lt_irrefl h
    omega
  · intro h
    have hle : (a : Rat) ≤ (b : Rat) := rat_natCast_le.mpr (Nat.le_of_lt h)
    have hne : (a : Rat) ≠ (b : Rat) := fun heq => by
      have : (a : Int) = (b : Int) := Rat.intCast_inj.mp heq; omega
    exact Rat.lt_of_le_of_ne hle hne

private theorem rat_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c := by grind

theorem list_getD_eq_getElem {α : Type} (L : List α) (i : Nat) (d : α) (h : i < L.length) :
    L.getD i d = L[i]'h := by
  simp [List.getD, List.getElem?_eq_getElem h]

theorem map_val_finRange (r : Nat) : (List.finRange r).map Fin.val = List.range r := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2; simp

theorem range_succ_eq_cons (m : Nat) : List.range (m + 1) = 0 :: (List.range m).map (· + 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    conv => lhs; rw [List.range_succ, ih]
    conv => rhs; rw [List.range_succ, List.map_append, List.map_singleton]
    rfl

theorem C.ofRat_add_eq (a b : Rat) : C.ofRat (a + b) = C.ofRat a + C.ofRat b :=
  C.ext (R.ofRat_add a b) (R.add_zero 0).symm

theorem C.ofRat_mul_eq (a b : Rat) : C.ofRat (a * b) = C.ofRat a * C.ofRat b := by
  apply C.ext
  · change R.ofRat (a * b) = R.ofRat a * R.ofRat b - 0 * 0
    rw [R.ofRat_mul, R.zero_mul, R.sub_eq_add_neg, R.neg_zero, R.add_zero]
  · change 0 = R.ofRat a * 0 + 0 * R.ofRat b
    rw [R.mul_zero, R.zero_mul, R.add_zero]

theorem C.ofRat_mul_re (a : Rat) (z : C) : (C.ofRat a * z).re = R.ofRat a * z.re := by
  change R.ofRat a * z.re - 0 * z.im = R.ofRat a * z.re
  rw [R.zero_mul, R.sub_eq_add_neg, R.neg_zero, R.add_zero]

theorem C.ofRat_mul_im (a : Rat) (z : C) : (C.ofRat a * z).im = R.ofRat a * z.im := by
  change R.ofRat a * z.im + 0 * z.re = R.ofRat a * z.im
  rw [R.zero_mul, R.add_zero]

theorem R.ofRat_inj_eq {a b : Rat} (h : R.ofRat a = R.ofRat b) : a = b :=
  Rat.le_antisymm ((R.ofRat_le_iff a b).mp (h ▸ R.le_refl _))
    ((R.ofRat_le_iff b a).mp (h ▸ R.le_refl _))

theorem sumRat_swap {α β : Type} (A : List α) (B : List β) (f : α → β → Rat) :
    sumRat A (fun a => sumRat B (fun b => f a b)) = sumRat B (fun b => sumRat A (fun a => f a b)) := by
  induction A with
  | nil =>
    have h0 : ∀ L : List β, sumRat L (fun _ => (0 : Rat)) = 0 := by
      intro L; induction L with | nil => rfl | cons _ _ ih => simp only [sumRat, ih]; grind
    simp [sumRat, h0]
  | cons a as ih =>
    simp only [sumRat, ih, ← sumRat_add]

theorem sumRat_const {α : Type} (L : List α) (c : Rat) :
    sumRat L (fun _ => c) = (L.length : Rat) * c := by
  induction L with
  | nil => simp [sumRat]
  | cons _ xs ih =>
    simp only [sumRat, ih, List.length_cons]
    have h1 : ((xs.length + 1 : Nat) : Rat) = (xs.length : Rat) + 1 := by rw [Rat.natCast_add]; rfl
    rw [h1]; grind

theorem sumRat_le_of_mem {α : Type} {L : List α} {f : α → Rat} {a : α}
    (ha : a ∈ L) (hnn : ∀ x ∈ L, 0 ≤ f x) : f a ≤ sumRat L f := by
  induction L with
  | nil => cases ha
  | cons x xs ih =>
    have hx := hnn x (List.mem_cons_self ..)
    have hxs_nn := fun y hy => hnn y (List.mem_cons_of_mem x hy)
    rcases List.mem_cons.mp ha with rfl | hmem
    · have hrest : 0 ≤ sumRat xs f := sumRat_nonneg hxs_nn
      simp only [sumRat]; grind
    · have hrec := ih hmem hxs_nn
      simp only [sumRat]; grind

/-- Elementary inequality `m ≤ 2^m` for all `m : Nat`. -/
theorem nat_le_two_pow (m : Nat) : m ≤ 2 ^ m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.pow_succ]
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega

/-- Rational geometric power `2^(-j)` as `((2^j : Nat) : Rat)⁻¹`. -/
def invTwoPow (j : Nat) : Rat := ((2 ^ j : Nat) : Rat)⁻¹

theorem invTwoPow_pos (j : Nat) : (0 : Rat) < invTwoPow j := by
  unfold invTwoPow
  have hpos : (0 : Rat) < ((2 ^ j : Nat) : Rat) := rat_natCast_lt.mpr Nat.one_le_two_pow
  exact Rat.inv_pos.mpr hpos

theorem invTwoPow_succ (j : Nat) : invTwoPow (j + 1) * 2 = invTwoPow j := by
  unfold invTwoPow
  have h1 : ((2 ^ (j + 1) : Nat) : Rat) = ((2 ^ j : Nat) : Rat) * 2 := by
    rw [Nat.pow_succ, Rat.natCast_mul]; rfl
  have hne1 : ((2 ^ j : Nat) : Rat) ≠ 0 := by
    have h := rat_natCast_lt.mpr (@Nat.one_le_two_pow j)
    intro h0; rw [h0] at h; exact Rat.lt_irrefl h
  have hne2 : (2 : Rat) ≠ 0 := by grind
  rw [h1, rat_mul_inv hne1 hne2]
  have h2 : (2 : Rat)⁻¹ * 2 = 1 := by grind
  rw [Rat.mul_comm (2 : Rat)⁻¹, Rat.mul_assoc, h2, Rat.mul_one]

/-- One step of kernel pushforward `ν ↦ ν K` on finite list `W`. -/
def pushKernel {α : Type} (W : List α) (K : α → α → Rat) (ν : α → Rat) : α → Rat :=
  fun y => sumRat W (fun x => ν x * K x y)

/-- Iterate kernel pushforward `j` times. -/
def iterPush {α : Type} (W : List α) (K : α → α → Rat) (ν : α → Rat) : Nat → α → Rat
  | 0 => ν
  | j + 1 => pushKernel W K (iterPush W K ν j)

/-- Average of a list of kernels `Ks`. -/
def avgKernel {α : Type} (Ks : List (α → α → Rat)) (x y : α) : Rat :=
  (Ks.length : Rat)⁻¹ * sumRat Ks (fun K => K x y)

/-- Exact rational geometric sum `ν_M(y) = ∑_{j=0}^{M} 2^{-j} (π K^j)(y)`. -/
def domUnnorm {α : Type} (W : List α) (Ks : List (α → α → Rat)) (y : α) : Rat :=
  let π : α → Rat := fun _ => (W.length : Rat)⁻¹
  let K := avgKernel Ks
  sumRat (List.range (W.length + 1)) (fun j => invTwoPow j * iterPush W K π j y)

/-- Exact rational normalization constant `Z_M = ∑_{j=0}^{M} 2^{-j}`. -/
def domNorm (M : Nat) : Rat :=
  sumRat (List.range (M + 1)) invTwoPow

/-- Normalized exact rational dominating measure `μ(y) = ν_M(y) / Z_M`. -/
def domMeasure {α : Type} (W : List α) (Ks : List (α → α → Rat)) (y : α) : Rat :=
  (domNorm W.length)⁻¹ * domUnnorm W Ks y

theorem domNorm_pos (M : Nat) : (0 : Rat) < domNorm M := by
  unfold domNorm
  have h0 : invTwoPow 0 ≤ sumRat (List.range (M + 1)) invTwoPow :=
    sumRat_le_of_mem (List.mem_range.mpr (Nat.zero_lt_succ M))
      (fun j _ => Rat.le_of_lt (invTwoPow_pos j))
  have hpos : (0 : Rat) < invTwoPow 0 := invTwoPow_pos 0
  exact rat_lt_of_lt_of_le hpos h0

theorem pushKernel_nonneg {α : Type} {W : List α} {K : α → α → Rat} {ν : α → Rat}
    (hK : ∀ x ∈ W, ∀ y ∈ W, 0 ≤ K x y) (hν : ∀ x ∈ W, 0 ≤ ν x) :
    ∀ y ∈ W, 0 ≤ pushKernel W K ν y := by
  intro y hy
  apply sumRat_nonneg; intro x hx
  exact Rat.mul_nonneg (hν x hx) (hK x hx y hy)

theorem pushKernel_sum {α : Type} {W : List α} {K : α → α → Rat} {ν : α → Rat}
    (hK1 : ∀ x ∈ W, sumRat W (fun y => K x y) = 1) :
    sumRat W (pushKernel W K ν) = sumRat W ν := by
  unfold pushKernel
  rw [sumRat_swap]
  apply sumRat_congr; intro x hx
  rw [sumRat_mul_left, hK1 x hx, Rat.mul_one]

theorem avgKernel_nonneg {α : Type} {W : List α} {Ks : List (α → α → Rat)}
    (hK : ∀ K ∈ Ks, ∀ x ∈ W, ∀ y ∈ W, 0 ≤ K x y) :
    ∀ x ∈ W, ∀ y ∈ W, 0 ≤ avgKernel Ks x y := by
  intro x hx y hy; unfold avgKernel
  have hinv : (0 : Rat) ≤ (Ks.length : Rat)⁻¹ := by
    by_cases h0 : Ks.length = 0
    · simp [h0]
    · exact Rat.le_of_lt (Rat.inv_pos.mpr (rat_natCast_lt.mpr (Nat.pos_of_ne_zero h0)))
  exact Rat.mul_nonneg hinv (sumRat_nonneg (fun K hKm => hK K hKm x hx y hy))

theorem avgKernel_sum {α : Type} {W : List α} {Ks : List (α → α → Rat)} (hKs : Ks ≠ [])
    (hK1 : ∀ K ∈ Ks, ∀ x ∈ W, sumRat W (fun y => K x y) = 1) :
    ∀ x ∈ W, sumRat W (fun y => avgKernel Ks x y) = 1 := by
  intro x hx; unfold avgKernel
  rw [sumRat_mul_left, sumRat_swap]
  have hsum : sumRat Ks (fun K => sumRat W (fun y => K x y)) = (Ks.length : Rat) := by
    rw [sumRat_congr (fun K hKm => hK1 K hKm x hx), sumRat_const, Rat.mul_one]
  rw [hsum]
  have hpos : 0 < Ks.length := by cases Ks with | nil => exact absurd rfl hKs | cons _ _ => exact Nat.succ_pos _
  have hne : (Ks.length : Rat) ≠ 0 := by
    have hlt := rat_natCast_lt.mpr hpos
    intro h; rw [h] at hlt; exact Rat.lt_irrefl hlt
  exact Rat.inv_mul_cancel _ hne

/-- **Exact Rational Finite Domination Law (Lemma 2 of `FourierLasserre.tex`, fully constructive over `Rat`).** -/
theorem exists_domination_law {α : Type} {W : List α} (hW : W ≠ [])
    {Ks : List (α → α → Rat)} (hKs : Ks ≠ [])
    (hKnn : ∀ K ∈ Ks, ∀ x ∈ W, ∀ y ∈ W, 0 ≤ K x y)
    (hK1 : ∀ K ∈ Ks, ∀ x ∈ W, sumRat W (fun y => K x y) = 1) :
    (∀ y ∈ W, 0 ≤ domMeasure W Ks y) ∧
    sumRat W (domMeasure W Ks) = 1 ∧
    (∀ K ∈ Ks, ∀ y ∈ W,
      sumRat W (fun x => domMeasure W Ks x * K x y) ≤
        (2 * (Ks.length : Rat)) * domMeasure W Ks y) := by
  have hW_pos : 0 < W.length := by cases W with | nil => exact absurd rfl hW | cons _ _ => exact Nat.succ_pos _
  have hW_gt : (0 : Rat) < (W.length : Rat) := rat_natCast_lt.mpr hW_pos
  have hW_ne : (W.length : Rat) ≠ 0 := fun h => by rw [h] at hW_gt; exact Rat.lt_irrefl hW_gt
  have hKs_pos : 0 < Ks.length := by cases Ks with | nil => exact absurd rfl hKs | cons _ _ => exact Nat.succ_pos _
  have hKs_gt : (0 : Rat) < (Ks.length : Rat) := rat_natCast_lt.mpr hKs_pos
  have hKs_ne : (Ks.length : Rat) ≠ 0 := fun h => by rw [h] at hKs_gt; exact Rat.lt_irrefl hKs_gt
  let π : α → Rat := fun _ => (W.length : Rat)⁻¹
  let Kavg := avgKernel Ks
  have hKavg_nn := avgKernel_nonneg hKnn
  have hKavg_1 := avgKernel_sum hKs hK1
  have hπ_nn : ∀ x ∈ W, 0 ≤ π x := fun _ _ => Rat.le_of_lt (Rat.inv_pos.mpr hW_gt)
  have hπ_sum : sumRat W π = 1 := by
    unfold π; rw [sumRat_const, Rat.mul_inv_cancel _ hW_ne]
  have hiter_nn : ∀ j, ∀ x ∈ W, 0 ≤ iterPush W Kavg π j x := by
    intro j; induction j with
    | zero => exact hπ_nn
    | succ j ih => exact pushKernel_nonneg hKavg_nn ih
  have hiter_sum : ∀ j, sumRat W (iterPush W Kavg π j) = 1 := by
    intro j; induction j with
    | zero => exact hπ_sum
    | succ j ih => rw [iterPush, pushKernel_sum hKavg_1, ih]
  have hZ_pos : (0 : Rat) < domNorm W.length := domNorm_pos W.length
  have hZ_ne : domNorm W.length ≠ 0 := fun h => by rw [h] at hZ_pos; exact Rat.lt_irrefl hZ_pos
  -- Part 1: nonnegativity of `domMeasure`
  have hμ_nn : ∀ y ∈ W, 0 ≤ domMeasure W Ks y := by
    intro y hy; unfold domMeasure domUnnorm
    apply Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr hZ_pos))
    apply sumRat_nonneg; intro j _
    exact Rat.mul_nonneg (Rat.le_of_lt (invTwoPow_pos j)) (hiter_nn j y hy)
  -- Part 2: total mass = 1
  have hμ_sum : sumRat W (domMeasure W Ks) = 1 := by
    unfold domMeasure domUnnorm
    rw [sumRat_mul_left, sumRat_swap]
    have hinner : sumRat (List.range (W.length + 1)) (fun j => sumRat W (fun y => invTwoPow j * iterPush W Kavg π j y)) =
        domNorm W.length := by
      unfold domNorm
      apply sumRat_congr; intro j _
      rw [sumRat_mul_left, hiter_sum j, Rat.mul_one]
    rw [hinner, Rat.inv_mul_cancel _ hZ_ne]
  -- Part 3: pointwise domination `ν Kavg ≤ 2 ν`
  have hν_dom : ∀ y ∈ W, pushKernel W Kavg (domUnnorm W Ks) y ≤ 2 * domUnnorm W Ks y := by
    intro y hy
    have hpush_lin : pushKernel W Kavg (domUnnorm W Ks) y =
        sumRat (List.range (W.length + 1)) (fun j => invTwoPow j * iterPush W Kavg π (j + 1) y) := by
      unfold pushKernel domUnnorm
      have hre : sumRat W (fun x => sumRat (List.range (W.length + 1)) (fun j => invTwoPow j * iterPush W Kavg π j x) * Kavg x y) =
          sumRat W (fun x => sumRat (List.range (W.length + 1)) (fun j => invTwoPow j * (iterPush W Kavg π j x * Kavg x y))) := by
        apply sumRat_congr; intro x _
        rw [← sumRat_mul_right]
        apply sumRat_congr; intro j _; grind
      rw [hre, sumRat_swap]
      apply sumRat_congr; intro j _
      rw [sumRat_mul_left]; rfl
    rw [hpush_lin]
    have hsum_map : ∀ {β γ : Type} (L : List β) (g : β → γ) (h : γ → Rat),
        sumRat (L.map g) h = sumRat L (fun x => h (g x)) := by
      intro _ _ L g h; induction L with | nil => rfl | cons x xs ih => simp [sumRat, ih]
    have hLHS : sumRat (List.range (W.length + 1)) (fun j => invTwoPow j * iterPush W Kavg π (j + 1) y) =
        sumRat (List.range W.length) (fun j => invTwoPow j * iterPush W Kavg π (j + 1) y) +
        invTwoPow W.length * iterPush W Kavg π (W.length + 1) y := by
      rw [List.range_succ, sumRat_append]; simp only [sumRat]; grind
    have hRHS : 2 * domUnnorm W Ks y =
        2 * π y + sumRat (List.range W.length) (fun j => invTwoPow j * iterPush W Kavg π (j + 1) y) := by
      unfold domUnnorm
      rw [range_succ_eq_cons W.length, sumRat_cons, hsum_map, Rat.mul_add]
      have h0 : invTwoPow 0 = 1 := by unfold invTwoPow; grind
      rw [h0, Rat.one_mul, ← sumRat_mul_left]
      congr 1
      apply sumRat_congr; intro j _
      have hs := invTwoPow_succ j
      have : 2 * (invTwoPow (j + 1) * iterPush W Kavg π (j + 1) y) =
          (invTwoPow (j + 1) * 2) * iterPush W Kavg π (j + 1) y := by grind
      rw [this, hs]
    rw [hLHS, hRHS]
    -- Bound the tail term: `invTwoPow M * iterPush (M+1) y ≤ invTwoPow M * 1 ≤ 1/M = π y ≤ 2 * π y`!
    have htail_le1 : iterPush W Kavg π (W.length + 1) y ≤ 1 := by
      have hmem := sumRat_le_of_mem hy (hiter_nn (W.length + 1))
      rwa [hiter_sum (W.length + 1)] at hmem
    have h2M : invTwoPow W.length ≤ π y := by
      unfold invTwoPow π
      have hle : (W.length : Rat) ≤ ((2 ^ W.length : Nat) : Rat) :=
        rat_natCast_le.mpr (nat_le_two_pow W.length)
      have h2pos : (0 : Rat) < ((2 ^ W.length : Nat) : Rat) :=
        rat_natCast_lt.mpr Nat.one_le_two_pow
      have hne2 : ((2 ^ W.length : Nat) : Rat) ≠ 0 := fun h => by rw [h] at h2pos; exact Rat.lt_irrefl h2pos
      have hmul : ((2 ^ W.length : Nat) : Rat)⁻¹ * ((2 ^ W.length : Nat) : Rat) ≤
                  (W.length : Rat)⁻¹ * ((2 ^ W.length : Nat) : Rat) := by
        rw [Rat.inv_mul_cancel _ hne2]
        have h1 : (1 : Rat) = (W.length : Rat)⁻¹ * (W.length : Rat) := (Rat.inv_mul_cancel _ hW_ne).symm
        rw [h1]
        exact Rat.mul_le_mul_of_nonneg_left hle (Rat.le_of_lt (Rat.inv_pos.mpr hW_gt))
      have hinv2pos := Rat.inv_pos.mpr h2pos
      have hmul2 := Rat.mul_le_mul_of_nonneg_right hmul (Rat.le_of_lt hinv2pos)
      have hL : ((2 ^ W.length : Nat) : Rat)⁻¹ * ((2 ^ W.length : Nat) : Rat) * ((2 ^ W.length : Nat) : Rat)⁻¹ =
                ((2 ^ W.length : Nat) : Rat)⁻¹ := by
        rw [Rat.inv_mul_cancel _ hne2, Rat.one_mul]
      have hR : (W.length : Rat)⁻¹ * ((2 ^ W.length : Nat) : Rat) * ((2 ^ W.length : Nat) : Rat)⁻¹ =
                (W.length : Rat)⁻¹ := by
        rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hne2, Rat.mul_one]
      rwa [hL, hR] at hmul2
    have htail_le : invTwoPow W.length * iterPush W Kavg π (W.length + 1) y ≤ 2 * π y := by
      have h1 : invTwoPow W.length * iterPush W Kavg π (W.length + 1) y ≤ invTwoPow W.length * 1 :=
        Rat.mul_le_mul_of_nonneg_left htail_le1 (Rat.le_of_lt (invTwoPow_pos W.length))
      rw [Rat.mul_one] at h1
      have hπ0 : 0 ≤ π y := hπ_nn y hy
      grind
    grind
  refine ⟨hμ_nn, hμ_sum, fun K hKm y hy => ?_⟩
  -- Compare `K x y ≤ |Ks| * Kavg x y`
  have hK_le : ∀ x ∈ W, K x y ≤ (Ks.length : Rat) * Kavg x y := by
    intro x hx; unfold Kavg avgKernel
    rw [← Rat.mul_assoc, Rat.mul_inv_cancel _ hKs_ne, Rat.one_mul]
    exact sumRat_le_of_mem hKm (fun K' hK'm => hKnn K' hK'm x hx y hy)
  have hstep1 : sumRat W (fun x => domMeasure W Ks x * K x y) ≤
      (Ks.length : Rat) * sumRat W (fun x => domMeasure W Ks x * Kavg x y) := by
    rw [← sumRat_mul_left]
    apply sumRat_le; intro x hx
    have h1 := Rat.mul_le_mul_of_nonneg_left (hK_le x hx) (hμ_nn x hx)
    have heq : domMeasure W Ks x * ((Ks.length : Rat) * Kavg x y) =
        (Ks.length : Rat) * (domMeasure W Ks x * Kavg x y) := by grind
    rwa [heq] at h1
  have hstep2 : sumRat W (fun x => domMeasure W Ks x * Kavg x y) ≤ 2 * domMeasure W Ks y := by
    unfold domMeasure
    have hl : sumRat W (fun x => (domNorm W.length)⁻¹ * domUnnorm W Ks x * Kavg x y) =
        (domNorm W.length)⁻¹ * pushKernel W Kavg (domUnnorm W Ks) y := by
      unfold pushKernel; rw [← sumRat_mul_left]
      apply sumRat_congr; intro x _; grind
    rw [hl]
    have h1 := Rat.mul_le_mul_of_nonneg_left (hν_dom y hy) (Rat.le_of_lt (Rat.inv_pos.mpr hZ_pos))
    have heq : (domNorm W.length)⁻¹ * (2 * domUnnorm W Ks y) = 2 * ((domNorm W.length)⁻¹ * domUnnorm W Ks y) := by grind
    rwa [heq] at h1
  have hcomb := Rat.mul_le_mul_of_nonneg_left hstep2 (Rat.le_of_lt hKs_gt)
  have hfin := Rat.le_trans hstep1 hcomb
  have heq : (Ks.length : Rat) * (2 * domMeasure W Ks y) = (2 * (Ks.length : Rat)) * domMeasure W Ks y := by grind
  rwa [heq] at hfin

/-- Expectation form of domination over `R` for any nonnegative function `g : α → R`. -/
theorem domination_expectation {α : Type} {W : List α} {μ : α → Rat} {K : α → α → Rat} {A : Nat}
    (hdom : ∀ y ∈ W, sumRat W (fun x => μ x * K x y) ≤ (2 * (A : Rat)) * μ y)
    {g : α → R} (hg : ∀ y ∈ W, 0 ≤ g y) :
    sumR W (fun x => R.ofRat (μ x) * sumR W (fun y => R.ofRat (K x y) * g y)) ≤
      R.ofNat (2 * A) * sumR W (fun y => R.ofRat (μ y) * g y) := by
  have hlhs : sumR W (fun x => R.ofRat (μ x) * sumR W (fun y => R.ofRat (K x y) * g y)) =
      sumR W (fun y => R.ofRat (sumRat W (fun x => μ x * K x y)) * g y) := by
    have h1 : sumR W (fun x => R.ofRat (μ x) * sumR W (fun y => R.ofRat (K x y) * g y)) =
        sumR W (fun x => sumR W (fun y => (R.ofRat (μ x) * R.ofRat (K x y)) * g y)) := by
      apply sumR_congr; intro x _
      rw [← sumR_mul_left]
      apply sumR_congr; intro y _; rw [R.mul_assoc]
    rw [h1, sumR_swap]
    apply sumR_congr; intro y _
    rw [sumR_mul_right]
    congr 1
    rw [← sumR_ofRat]
    apply sumR_congr; intro x _; rw [R.ofRat_mul]
  rw [hlhs, ← sumR_mul_left]
  apply sumR_le; intro y hy
  have hcoeff : R.ofRat (sumRat W (fun x => μ x * K x y)) ≤ R.ofNat (2 * A) * R.ofRat (μ y) := by
    unfold R.ofNat
    rw [← R.ofRat_mul]
    have h2A : ((2 * A : Nat) : Rat) = 2 * (A : Rat) := by rw [Rat.natCast_mul]; rfl
    rw [h2A]
    exact (R.ofRat_le_iff _ _).mpr (hdom y hy)
  have hmul := R.mul_le_mul_of_nonneg_right hcoeff (hg y hy)
  rwa [R.mul_assoc] at hmul

/-! ## Section 2. Ambient Group `G = F_q^n`, Characters, and Orthogonality -/

/-- Access the `c`-th coordinate of a canonical `List Nat` element of `G = F_q^n`. -/
def gAt (n : Nat) (x : List Nat) (c : Fin n) : Nat := x.getD c.val 0

/-- Canonical encoding of a vector `Fin n → Nat` into `tuplesMod q n`. -/
def gEnc (q n : Nat) (v : Fin n → Nat) : List Nat :=
  (List.finRange n).map (fun c => v c % q)

theorem gEnc_mem {q n : Nat} (hq : 0 < q) (v : Fin n → Nat) : gEnc q n v ∈ tuplesMod q n := by
  rw [mem_tuplesMod_iff]
  refine ⟨by simp [gEnc], fun a ha => ?_⟩
  simp only [gEnc, List.mem_map, List.mem_finRange, true_and] at ha
  obtain ⟨c, rfl⟩ := ha
  exact Nat.mod_lt _ hq

theorem gAt_gEnc (q n : Nat) (v : Fin n → Nat) (c : Fin n) :
    gAt n (gEnc q n v) c = v c % q := by
  unfold gAt gEnc
  have hlt : c.val < ((List.finRange n).map (fun j => v j % q)).length := by simp
  rw [list_getD_eq_getElem _ _ _ hlt, List.getElem_map]
  have hfc : (List.finRange n)[c.val]'(by simp) = c := Fin.ext (by simp)
  rw [hfc]

theorem gEnc_gAt {q n : Nat} {x : List Nat} (hx : x ∈ tuplesMod q n) :
    gEnc q n (gAt n x) = x := by
  obtain ⟨hlen, hlt⟩ := mem_tuplesMod_iff.mp hx
  apply List.ext_getElem
  · simp [gEnc, hlen]
  · intro i hi1 hi2
    simp only [gEnc, List.getElem_map]
    have hfi : ((List.finRange n)[i]'(by simpa [gEnc] using hi1)).val = i := by simp
    unfold gAt
    rw [hfi, list_getD_eq_getElem _ _ _ hi2]
    exact Nat.mod_eq_of_lt (hlt _ (List.getElem_mem hi2))

/-- Group character `χ_λ(x) = ω_q^{⟨λ, x⟩}` for `λ, x : Fin n → Nat`. -/
noncomputable def chiG (q n : Nat) (lam x : Fin n → Nat) : C :=
  primRoot q (vecDot q n lam x)

theorem chiG_zero_left {q n : Nat} (x : Fin n → Nat) :
    chiG q n (vecZero n) x = 1 := by
  unfold chiG
  rw [vecDot_mod q n (vecZero n) x (fun _ => Nat.zero_mod q)]
  exact primRoot_zero q

theorem chiG_zero_right {q n : Nat} (lam : Fin n → Nat) :
    chiG q n lam (vecZero n) = 1 := by
  unfold chiG
  have h0 : vecDot q n lam (vecZero n) = 0 := by
    unfold vecDot vecZero
    have hgen : ∀ (L : List (Fin n)) (acc : Nat), acc = 0 →
        L.foldl (fun acc i => (acc + lam i * 0) % q) acc = 0 := by
      intro L; induction L with
      | nil => intro acc ha; exact ha
      | cons i is ih => intro acc ha; subst ha; simp only [List.foldl_cons, Nat.mul_zero, Nat.add_zero, Nat.zero_mod]; exact ih 0 rfl
    exact hgen _ 0 rfl
  rw [h0]; exact primRoot_zero q

theorem chiG_congr_mod {q n : Nat} {u1 u2 v1 v2 : Fin n → Nat}
    (hu : ∀ c, u1 c % q = u2 c % q) (hv : ∀ c, v1 c % q = v2 c % q) :
    chiG q n u1 v1 = chiG q n u2 v2 := by
  unfold chiG
  have hdot : vecDot q n u1 v1 = vecDot q n u2 v2 := by
    unfold vecDot
    have hgen : ∀ (L : List (Fin n)) (acc : Nat),
        L.foldl (fun acc c => (acc + u1 c * v1 c) % q) acc =
        L.foldl (fun acc c => (acc + u2 c * v2 c) % q) acc := by
      intro L; induction L with
      | nil => intro _; rfl
      | cons c cs ih =>
        intro acc; simp only [List.foldl_cons]
        have hstep : (acc + u1 c * v1 c) % q = (acc + u2 c * v2 c) % q := by
          rw [Nat.add_mod, Nat.mul_mod (u1 c), hu c, hv c, ← Nat.mul_mod, ← Nat.add_mod]
        rw [hstep]; exact ih _
    exact hgen _ 0
  rw [hdot]

theorem chiG_add_left {q n : Nat} (hq : 0 < q) (u1 u2 x : Fin n → Nat) :
    chiG q n (vecAdd q n u1 u2) x = chiG q n u1 x * chiG q n u2 x := by
  unfold chiG
  have hdot : vecDot q n (vecAdd q n u1 u2) x = (vecDot q n u1 x + vecDot q n u2 x) % q := by
    unfold vecDot vecAdd
    have hgen : ∀ (L : List (Fin n)) (a1 a2 : Nat),
        L.foldl (fun acc c => (acc + (u1 c + u2 c) % q * x c) % q) ((a1 + a2) % q) =
        (L.foldl (fun acc c => (acc + u1 c * x c) % q) a1 +
         L.foldl (fun acc c => (acc + u2 c * x c) % q) a2) % q := by
      intro L; induction L with
      | nil => intro _ _; rfl
      | cons c cs ih =>
        intro a1 a2; simp only [List.foldl_cons]
        have hstep : ((a1 + a2) % q + (u1 c + u2 c) % q * x c) % q =
            (((a1 + u1 c * x c) % q) + ((a2 + u2 c * x c) % q)) % q := by
          rw [mod_add_left, mod_add_right, mod_add_left, ← mod_add_right q (a1 + a2),
              mod_mul_left, mod_add_right, Nat.add_mul]
          congr 1; omega
        rw [hstep]; exact ih _ _
    have h0 : (0 : Nat) = (0 + 0) % q := (Nat.zero_mod q).symm
    conv => lhs; rw [h0]
    exact hgen _ 0 0
  rw [hdot, primRoot_mod hq, primRoot_add]

theorem chiG_add_right {q n : Nat} (hq : 0 < q) (u x1 x2 : Fin n → Nat) :
    chiG q n u (vecAdd q n x1 x2) = chiG q n u x1 * chiG q n u x2 := by
  have hsym : ∀ a b, vecDot q n a b = vecDot q n b a := by
    intro a b; unfold vecDot
    have hgen : ∀ (L : List (Fin n)) (acc : Nat),
        L.foldl (fun acc c => (acc + a c * b c) % q) acc =
        L.foldl (fun acc c => (acc + b c * a c) % q) acc := by
      intro L; induction L with
      | nil => intro _; rfl
      | cons c cs ih => intro acc; simp only [List.foldl_cons, Nat.mul_comm (a c) (b c)]; exact ih _
    exact hgen _ 0
  have h1 : chiG q n u (vecAdd q n x1 x2) = chiG q n (vecAdd q n x1 x2) u := by
    unfold chiG; rw [hsym]
  have h2 : chiG q n u x1 = chiG q n x1 u := by unfold chiG; rw [hsym]
  have h3 : chiG q n u x2 = chiG q n x2 u := by unfold chiG; rw [hsym]
  rw [h1, h2, h3]; exact chiG_add_left hq x1 x2 u

theorem chiG_scale_left {q n : Nat} (hq : 0 < q) (c : Nat) (u x : Fin n → Nat) :
    chiG q n (vecScale q n c u) x = primRoot q (c * vecDot q n u x) := by
  unfold chiG
  have hdot : vecDot q n (vecScale q n c u) x = (c * vecDot q n u x) % q := by
    unfold vecDot vecScale
    have hgen : ∀ (L : List (Fin n)) (a : Nat),
        L.foldl (fun acc i => (acc + (c * u i) % q * x i) % q) ((c * a) % q) =
        (c * L.foldl (fun acc i => (acc + u i * x i) % q) a) % q := by
      intro L; induction L with
      | nil => intro _; rfl
      | cons i is ih =>
        intro a; simp only [List.foldl_cons]
        have hstep : ((c * a) % q + (c * u i) % q * x i) % q = (c * ((a + u i * x i) % q)) % q := by
          rw [mod_mul_right, Nat.mul_add, mod_add_left, ← mod_add_right q (c * a),
              mod_mul_left, mod_add_right, Nat.mul_assoc]
        rw [hstep]; exact ih _
    have h0 : (0 : Nat) = (c * 0) % q := by rw [Nat.mul_zero, Nat.zero_mod]
    conv => lhs; rw [h0]
    exact hgen _ 0
  rw [hdot, primRoot_mod hq]

theorem chiG_conj {q n : Nat} (hq : 0 < q) (u x : Fin n → Nat) :
    C.conj (chiG q n u x) = chiG q n (vecScale q n (q - 1) u) x := by
  rw [chiG_scale_left hq]
  unfold chiG
  have h1 : (primRoot q (vecDot q n u x)) * primRoot q ((q - 1) * vecDot q n u x) = 1 := by
    rw [← primRoot_add]
    have hsum : vecDot q n u x + (q - 1) * vecDot q n u x = q * vecDot q n u x := by
      have hq1 : 1 + (q - 1) = q := by omega
      calc vecDot q n u x + (q - 1) * vecDot q n u x
          = 1 * vecDot q n u x + (q - 1) * vecDot q n u x := by rw [Nat.one_mul]
        _ = (1 + (q - 1)) * vecDot q n u x := (Nat.add_mul ..).symm
        _ = q * vecDot q n u x := by rw [hq1]
    rw [hsum, ← primRoot_mod hq, Nat.mul_mod_right, primRoot_zero]
  have hns : C.conj (primRoot q (vecDot q n u x)) * primRoot q (vecDot q n u x) = 1 := by
    rw [C.mul_comm, C.mul_conj, primRoot_normSq]; rfl
  calc C.conj (primRoot q (vecDot q n u x))
      = C.conj (primRoot q (vecDot q n u x)) * 1 := (C.mul_one _).symm
    _ = C.conj (primRoot q (vecDot q n u x)) *
        (primRoot q (vecDot q n u x) * primRoot q ((q - 1) * vecDot q n u x)) := by rw [h1]
    _ = (C.conj (primRoot q (vecDot q n u x)) * primRoot q (vecDot q n u x)) *
        primRoot q ((q - 1) * vecDot q n u x) := (C.mul_assoc ..).symm
    _ = 1 * primRoot q ((q - 1) * vecDot q n u x) := by rw [hns]
    _ = primRoot q ((q - 1) * vecDot q n u x) := C.one_mul _

theorem chiG_normSq (q n : Nat) (u x : Fin n → Nat) :
    C.normSq (chiG q n u x) = 1 := primRoot_normSq q _

/-- **Full Character Orthogonality on `G = F_q^n`**:
    `∑_{x ∈ F_q^n} χ_λ(x) = q^n` if `λ ≡ 0 (mod q)`, else `0`. -/
theorem sumC_chiG_orthog {q : Nat} (hq : 0 < q) :
    ∀ (n : Nat) (lam : Fin n → Nat),
      sumC (tuplesMod q n) (fun x => chiG q n lam (gAt n x)) =
        if (List.finRange n).all (fun c => decide (lam c % q = 0)) then C.ofRat ((q ^ n : Nat) : Rat) else 0 := by
  intro n; induction n with
  | zero =>
    intro lam
    simp only [tuplesMod, sumC, List.finRange_zero, List.all_nil, ite_true, Nat.pow_zero, C.add_zero]
    unfold chiG vecDot; simp only [List.finRange_zero, List.foldl_nil]; rw [primRoot_zero]; rfl
  | succ n ih =>
    intro lam
    have hflatC : ∀ {α γ : Type} (L : List α) (f : α → List γ) (h : γ → C),
        sumC (L.flatMap f) h = sumC L (fun a => sumC (f a) h) := by
      intro α γ L f h; induction L with
      | nil => rfl
      | cons x xs ihL =>
        have happ : ∀ (A B : List γ) (g : γ → C), sumC (A ++ B) g = sumC A g + sumC B g := by
          intro A B g; induction A with | nil => simp [sumC, C.zero_add] | cons a as iha => simp [sumC, iha, C.add_assoc]
        simp [sumC, happ, ihL]
    have hmapC : ∀ {α γ : Type} (L : List α) (f : α → γ) (h : γ → C),
        sumC (L.map f) h = sumC L (fun a => h (f a)) := by
      intro _ _ L f h; induction L with | nil => rfl | cons x xs ihL => simp [sumC, ihL]
    let lam' : Fin n → Nat := fun i => lam i.succ
    have hsplit_chi : ∀ (a : Nat) (rest : List Nat),
        chiG q (n + 1) lam (gAt (n + 1) (a :: rest)) =
          primRoot q (lam ⟨0, Nat.zero_lt_succ n⟩ * a) * chiG q n lam' (gAt n rest) := by
      intro a rest
      unfold chiG
      rw [← primRoot_add]
      have hdot : vecDot q (n + 1) lam (gAt (n + 1) (a :: rest)) =
          (lam ⟨0, Nat.zero_lt_succ n⟩ * a + vecDot q n lam' (gAt n rest)) % q := by
        unfold vecDot
        rw [List.finRange_succ, List.foldl_cons, Nat.zero_add]
        have h0 : gAt (n + 1) (a :: rest) 0 = a := rfl
        rw [h0]
        have hfold_map : ∀ (L : List (Fin n)) (acc : Nat),
            (L.map Fin.succ).foldl (fun acc i => (acc + lam i * gAt (n + 1) (a :: rest) i) % q) (acc % q) =
            (acc + L.foldl (fun acc' j => (acc' + lam' j * gAt n rest j) % q) 0) % q := by
          intro L; induction L with
          | nil => intro acc; simp [Nat.add_zero]
          | cons j js ihL =>
            intro acc
            simp only [List.map_cons, List.foldl_cons, Nat.zero_add]
            have hstep : gAt (n + 1) (a :: rest) j.succ = gAt n rest j := rfl
            rw [hstep]
            have hmod : (acc % q + lam j.succ * gAt n rest j) % q = (acc + lam' j * gAt n rest j) % q := by
              exact mod_add_left q acc _
            rw [hmod, ihL]
            have hshift : ∀ (M : List (Fin n)) (b : Nat),
                M.foldl (fun acc' k => (acc' + lam' k * gAt n rest k) % q) (b % q) =
                (b + M.foldl (fun acc' k => (acc' + lam' k * gAt n rest k) % q) 0) % q := by
              intro M; induction M with
              | nil => intro b; simp [Nat.add_zero]
              | cons k ks ihM =>
                intro b; simp only [List.foldl_cons, Nat.zero_add]
                rw [mod_add_left, ihM, ihM (lam' k * gAt n rest k), mod_add_right, Nat.add_assoc]
            rw [hshift js (lam' j * gAt n rest j), mod_add_right, Nat.add_assoc]
        exact hfold_map (List.finRange n) (lam ⟨0, Nat.zero_lt_succ n⟩ * a)
      rw [hdot, primRoot_mod hq]
    change sumC ((List.range q).flatMap (fun a => (tuplesMod q n).map (a :: ·))) _ = _
    rw [hflatC]
    have hfactor : sumC (List.range q) (fun a => sumC ((tuplesMod q n).map (a :: ·)) (fun x => chiG q (n + 1) lam (gAt (n + 1) x))) =
        sumC (List.range q) (fun a => primRoot q (lam ⟨0, Nat.zero_lt_succ n⟩ * a)) *
        sumC (tuplesMod q n) (fun rest => chiG q n lam' (gAt n rest)) := by
      rw [← sumC_mul_right]
      apply sumC_congr; intro a _
      rw [hmapC, ← sumC_mul_left]
      apply sumC_congr; intro rest _
      exact hsplit_chi a rest
    rw [hfactor, ih lam']
    have hfirst : sumC (List.range q) (fun a => primRoot q (lam ⟨0, Nat.zero_lt_succ n⟩ * a)) =
        if lam ⟨0, Nat.zero_lt_succ n⟩ % q = 0 then C.ofRat (q : Rat) else 0 := by
      have hcomm : sumC (List.range q) (fun a => primRoot q (lam ⟨0, Nat.zero_lt_succ n⟩ * a)) =
          sumC (List.range q) (fun a => primRoot q (a * lam ⟨0, Nat.zero_lt_succ n⟩)) :=
        sumC_congr (fun a _ => by rw [Nat.mul_comm])
      rw [hcomm]
      exact primRoot_orthog hq (lam ⟨0, Nat.zero_lt_succ n⟩)
    rw [hfirst]
    rw [List.finRange_succ, List.all_cons, List.all_map]
    have hcomp : ((fun c => decide (lam c % q = 0)) ∘ Fin.succ) = (fun c => decide (lam' c % q = 0)) := rfl
    rw [hcomp]
    by_cases h0 : lam ⟨0, Nat.zero_lt_succ n⟩ % q = 0
    · have h0' : decide (lam 0 % q = 0) = true := decide_eq_true h0
      simp only [h0, ite_true, h0', Bool.true_and]
      by_cases hrest : (List.finRange n).all (fun c => decide (lam' c % q = 0)) = true
      · simp only [hrest, ite_true]
        rw [← C.ofRat_mul_eq, ← Rat.natCast_mul, Nat.pow_succ, Nat.mul_comm]
      · have hrestf : (List.finRange n).all (fun c => decide (lam' c % q = 0)) = false :=
          Bool.eq_false_iff.mpr hrest
        simp only [hrestf, Bool.false_eq_true, ite_false, C.mul_zero]
    · have h0f : decide (lam 0 % q = 0) = false := decide_eq_false h0
      simp only [h0, ite_false, h0f, Bool.false_and, Bool.false_eq_true, C.zero_mul]

/-! ## Section 3. `G^r` Frequency Space, `n`-Coordinate Fiber Uniformity, & Projected Subspace Pool -/

/-- Access the `(j, c)` entry of a flattened `w ∈ tuplesMod q (r * n)`. -/
def freqAt (r n : Nat) (w : List Nat) (j : Fin r) (c : Fin n) : Nat :=
  w.getD (j.val * n + c.val) 0

/-- Canonical flattening of `f : Fin r → Fin n → Nat` into `tuplesMod q (r * n)`. -/
def freqEnc (q r n : Nat) (f : Fin r → Fin n → Nat) : List Nat :=
  (List.finRange r).flatMap (fun j => (List.finRange n).map (fun c => f j c % q))

theorem freqEnc_length (q r n : Nat) (f : Fin r → Fin n → Nat) :
    (freqEnc q r n f).length = r * n := by
  unfold freqEnc
  rw [List.length_flatMap]
  have h1 : ((List.finRange r).map (fun j => ((List.finRange n).map (fun c => f j c % q)).length)) =
      (List.finRange r).map (fun _ => n) := by
    apply List.map_congr_left; intro _ _; simp
  rw [h1]
  have hconst : ∀ (L : List (Fin r)) (k : Nat), (L.map (fun _ => k)).sum = L.length * k := by
    intro L k; induction L with
    | nil => simp
    | cons _ xs ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
  rw [hconst, List.length_finRange]

theorem freqEnc_mem {q r n : Nat} (hq : 0 < q) (f : Fin r → Fin n → Nat) :
    freqEnc q r n f ∈ tuplesMod q (r * n) := by
  rw [mem_tuplesMod_iff]
  refine ⟨freqEnc_length q r n f, fun a ha => ?_⟩
  simp only [freqEnc, List.mem_flatMap, List.mem_finRange, List.mem_map, true_and] at ha
  obtain ⟨_, _, rfl⟩ := ha
  exact Nat.mod_lt _ hq

theorem freqAt_freqEnc (q r n : Nat) (f : Fin r → Fin n → Nat) (j : Fin r) (c : Fin n) :
    freqAt r n (freqEnc q r n f) j c = f j c % q := by
  unfold freqAt freqEnc
  have hidx_lt : j.val * n + c.val < r * n := by
    have hj : j.val + 1 ≤ r := j.isLt
    have hc : c.val < n := c.isLt
    have hmul : (j.val + 1) * n ≤ r * n := Nat.mul_le_mul_right n hj
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega
  have hlen : ((List.finRange r).flatMap (fun j' => (List.finRange n).map (fun c' => f j' c' % q))).length = r * n :=
    freqEnc_length q r n f
  rw [list_getD_eq_getElem _ _ _ (by omega)]
  -- General lemma for indexing into `flatMap` of constant-length `n` lists!
  have hflat_get : ∀ (L : List (Fin r)) (g : Fin r → List Nat)
      (hglen : ∀ x ∈ L, (g x).length = n)
      (a b : Nat) (ha : a < L.length) (hb : b < n) (hab : a * n + b < (L.flatMap g).length),
        (L.flatMap g)[a * n + b]'hab = (g (L[a]'ha))[b]'(by rw [hglen _ (List.getElem_mem ha)]; exact hb) := by
    intro L g hglen; induction L with
    | nil => intro a _ ha; simp at ha
    | cons x xs ih =>
      intro a b ha hb hab
      have hxlen : (g x).length = n := hglen x (List.mem_cons_self ..)
      cases a with
      | zero =>
        simp only [Nat.zero_mul, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero]
        rw [List.getElem_append_left (by omega)]
      | succ a' =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        simp only [List.flatMap_cons, List.length_append, hxlen] at hab
        have hge : (g x).length ≤ (a' + 1) * n + b := by rw [hxlen, Nat.add_mul, Nat.one_mul]; omega
        rw [List.getElem_append_right hge]
        have hsub : (a' + 1) * n + b - (g x).length = a' * n + b := by rw [hxlen, Nat.add_mul, Nat.one_mul]; omega
        have hab' : a' * n + b < (xs.flatMap g).length := by rw [Nat.add_mul, Nat.one_mul] at hab; omega
        have hget_eq : ∀ {u v : Nat} (hu : u < (xs.flatMap g).length) (hv : v < (xs.flatMap g).length),
            u = v → (xs.flatMap g)[u]'hu = (xs.flatMap g)[v]'hv := by rintro u _ hu _ rfl; rfl
        rw [hget_eq _ hab' hsub]
        exact ih (fun y hy => hglen y (List.mem_cons_of_mem x hy)) a' b (by simpa using ha) hb hab'
  rw [hflat_get (List.finRange r) (fun j' => (List.finRange n).map (fun c' => f j' c' % q))
        (fun _ _ => by simp) j.val c.val (by simp) c.isLt (by omega)]
  simp only [List.getElem_map]
  have hfj : (List.finRange r)[j.val]'(by simp) = j := Fin.ext (by simp)
  have hfc : (List.finRange n)[c.val]'(by simp) = c := Fin.ext (by simp)
  congr 1; exact congr (congrArg f hfj) hfc

/-- Add a group-valued linear combination `∑_{k} η_k * v_k` to `ω : Fin r → Fin n → Nat`,
    where `v_k : Fin r → Nat` and `η : List (List Nat)` (a list of elements of `G = F_q^n`). -/
def gLinShift (q r n : Nat) (ω : Fin r → Fin n → Nat)
    (vs : List (Fin r → Nat)) (ηs : List (List Nat)) : Fin r → Fin n → Nat :=
  fun j c => (ω j c + vecLinComb q r vs (ηs.map (fun η => gAt n η c)) j) % q

/-- All `m`-tuples of elements of `G = F_q^n`. -/
def gTuples (q n : Nat) : Nat → List (List (List Nat))
  | 0 => [[]]
  | m + 1 => (tuplesMod q n).flatMap (fun g => (gTuples q n m).map (g :: ·))

theorem gTuples_length (q n m : Nat) : (gTuples q n m).length = (q ^ n) ^ m := by
  induction m with
  | zero => simp [gTuples]
  | succ m ih =>
    simp only [gTuples, List.length_flatMap]
    have hconst : ∀ (L : List (List Nat)) (k : Nat), (L.map (fun _ => k)).sum = L.length * k := by
      intro L k; induction L with | nil => simp | cons _ _ ihL => simp [ihL, Nat.add_mul]; omega
    have hmap : (tuplesMod q n).map (fun g => ((gTuples q n m).map (g :: ·)).length) =
        (tuplesMod q n).map (fun _ => (q ^ n) ^ m) :=
      List.map_congr_left (fun _ _ => by simp [ih])
    rw [hmap, hconst, tuplesMod_length, Nat.pow_succ, Nat.mul_comm]

/-- Group average of `h(ω + ∑ η_k v_k)` over `η ∈ G^{|vs|}`. -/
def gShiftAvg (q r n : Nat) (ω : Fin r → Fin n → Nat) (vs : List (Fin r → Nat))
    (h : (Fin r → Fin n → Nat) → R) : R :=
  R.ofRat ((((q ^ n) ^ vs.length : Nat) : Rat)⁻¹) *
    sumR (gTuples q n vs.length) (fun ηs => h (gLinShift q r n ω vs ηs))

/-- **Multi-coordinate Fiber Uniformity Lemma (`gShiftAvg_drop_dep`)**:
    Dropping any generator `v ∈ InSpan q r vs` leaves `gShiftAvg` identically unchanged! -/
theorem gShiftAvg_drop_dep {q r n : Nat} (hq : 0 < q) (v : Fin r → Nat) (vs : List (Fin r → Nat))
    (hdep : InSpan q r vs v) (ω : Fin r → Fin n → Nat)
    (h : (Fin r → Fin n → Nat) → R)
    (hh_mod : ∀ u1 u2 : Fin r → Fin n → Nat, (∀ j c, u1 j c % q = u2 j c % q) → h u1 = h u2) :
    gShiftAvg q r n ω (v :: vs) h = gShiftAvg q r n ω vs h := by
  -- Prove the sum identity `sumR (gTuples q n (vs.length + 1)) ... = q^n * sumR (gTuples q n vs.length) ...`
  -- by factoring the sum over `gTuples q n m` into `n` nested sums over `tuplesMod q m`!
  have hsum_drop : sumR (gTuples q n (vs.length + 1)) (fun ηs => h (gLinShift q r n ω (v :: vs) ηs)) =
      R.ofNat (q ^ n) * sumR (gTuples q n vs.length) (fun ηs => h (gLinShift q r n ω vs ηs)) := by
    -- Induction on `n`!
    have hgen : ∀ (k : Nat) (ω0 : Fin r → Fin k → Nat) (F : (Fin r → Fin k → Nat) → R),
        (∀ u1 u2, (∀ j c, u1 j c % q = u2 j c % q) → F u1 = F u2) →
        sumR (gTuples q k (vs.length + 1)) (fun ηs => F (gLinShift q r k ω0 (v :: vs) ηs)) =
        R.ofNat (q ^ k) * sumR (gTuples q k vs.length) (fun ηs => F (gLinShift q r k ω0 vs ηs)) := by
      intro k; induction k with
      | zero =>
        intro ω0 F hF_mod
        have huniq : ∀ (m : Nat), gTuples q 0 m = [List.replicate m []] := by
          intro m; induction m with
          | zero => rfl
          | succ m ihm => simp [gTuples, tuplesMod, ihm, List.replicate_succ]
        rw [huniq, huniq]
        simp only [sumR, R.add_zero, Nat.pow_zero]
        have h1 : R.ofNat 1 = 1 := rfl
        rw [h1, R.one_mul]
        exact hF_mod _ _ (fun _ c => Fin.elim0 c)
      | succ k ihk =>
        intro ω0 F hF_mod
        -- Split each element of `gTuples q (k+1) m` into its 0-th coordinate `cs ∈ tuplesMod q m`
        -- and its tail `ηs' ∈ gTuples q k m`!
        have hzip_bi : ∀ (m : Nat) (G : List (List Nat) → R),
            sumR (gTuples q (k + 1) m) G =
            sumR (tuplesMod q m) (fun cs =>
              sumR (gTuples q k m) (fun ηs' => G (List.zipWith (· :: ·) cs ηs'))) := by
          intro m; induction m with
          | zero => intro G; simp [gTuples, tuplesMod, sumR, R.add_zero]
          | succ m ihm =>
            intro G
            have hflat : ∀ {α β : Type} (L : List α) (f : α → List β) (g : β → R),
                sumR (L.flatMap f) g = sumR L (fun a => sumR (f a) g) := by
              intro _ _ L f g; induction L with | nil => rfl | cons x xs ih => simp [sumR, sumR_append, ih]
            have hmap : ∀ {α β : Type} (L : List α) (f : α → β) (g : β → R),
                sumR (L.map f) g = sumR L (fun a => g (f a)) := by
              intro _ _ L f g; induction L with | nil => rfl | cons x xs ih => simp [sumR, ih]
            change sumR ((tuplesMod q (k + 1)).flatMap (fun g => (gTuples q (k + 1) m).map (g :: ·))) G = _
            rw [hflat]
            change sumR ((List.range q).flatMap (fun a => (tuplesMod q k).map (a :: ·))) _ = _
            rw [hflat]
            have hL1 : ∀ a ∈ List.range q,
                sumR ((tuplesMod q k).map (a :: ·)) (fun g => sumR ((gTuples q (k + 1) m).map (g :: ·)) G) =
                sumR (tuplesMod q m) (fun rest_cs =>
                  sumR (tuplesMod q k) (fun g_tail =>
                    sumR (gTuples q k m) (fun rest_η =>
                      G ((a :: g_tail) :: List.zipWith (· :: ·) rest_cs rest_η)))) := by
              intro a _
              rw [hmap]
              have hstep : ∀ g_tail ∈ tuplesMod q k,
                  sumR ((gTuples q (k + 1) m).map ((a :: g_tail) :: ·)) G =
                  sumR (tuplesMod q m) (fun rest_cs =>
                    sumR (gTuples q k m) (fun rest_η =>
                      G ((a :: g_tail) :: List.zipWith (· :: ·) rest_cs rest_η))) := by
                intro g_tail _
                rw [hmap, ihm (fun L => G ((a :: g_tail) :: L))]
              rw [sumR_congr hstep, sumR_swap]
            rw [sumR_congr hL1]
            change _ = sumR ((List.range q).flatMap (fun a => (tuplesMod q m).map (a :: ·))) _
            rw [hflat]
            apply sumR_congr; intro a _
            rw [hmap]
            apply sumR_congr; intro rest_cs _
            change _ = sumR ((tuplesMod q k).flatMap (fun g_tail => (gTuples q k m).map (g_tail :: ·))) _
            rw [hflat]
            apply sumR_congr; intro g_tail _
            rw [hmap]; rfl
        rw [hzip_bi (vs.length + 1), hzip_bi vs.length]
        -- Helper: `gLinShift` on `List.zipWith (· :: ·) cs ηs'` separates coordinate `0` (depends only on `cs`)
        -- and coordinates `Fin.succ c` (depend only on `ηs'`)!
        let combine (u0 : Fin r → Nat) (uRest : Fin r → Fin k → Nat) : Fin r → Fin (k + 1) → Nat :=
          fun j c => match c with
            | ⟨0, _⟩ => u0 j
            | ⟨c' + 1, hc⟩ => uRest j ⟨c', Nat.lt_of_succ_lt_succ hc⟩
        have hsep : ∀ (L : List (Fin r → Nat)) (cs : List Nat) (ηs' : List (List Nat)),
            cs.length = L.length → ηs'.length = L.length →
            F (gLinShift q r (k + 1) ω0 L (List.zipWith (· :: ·) cs ηs')) =
            F (combine (vecAdd q r (fun j => ω0 j 0) (vecLinComb q r L cs))
                       (gLinShift q r k (fun j c => ω0 j c.succ) L ηs')) := by
          intro L cs ηs' hcs hηs
          apply hF_mod; intro j c
          have hmap0 : ∀ (cs1 : List Nat) (ηs1 : List (List Nat)), cs1.length = ηs1.length →
              (List.zipWith (· :: ·) cs1 ηs1).map (fun η => gAt (k + 1) η 0) = cs1 := by
            intro cs1; induction cs1 with
            | nil => intro ηs1 h; cases ηs1 with | nil => rfl | cons _ _ => simp at h
            | cons a as ihc =>
              intro ηs1 h; cases ηs1 with | nil => simp at h | cons b bs =>
              simp only [List.length_cons] at h
              simp only [List.zipWith_cons_cons, List.map_cons]
              congr 1; exact ihc bs (by omega)
          have hmapS : ∀ (c' : Fin k) (cs1 : List Nat) (ηs1 : List (List Nat)), cs1.length = ηs1.length →
              (List.zipWith (· :: ·) cs1 ηs1).map (fun η => gAt (k + 1) η c'.succ) =
              ηs1.map (fun η => gAt k η c') := by
            intro c' cs1; induction cs1 with
            | nil => intro ηs1 h; cases ηs1 with | nil => rfl | cons _ _ => simp at h
            | cons a as ihc =>
              intro ηs1 h; cases ηs1 with | nil => simp at h | cons b bs =>
              simp only [List.length_cons] at h
              simp only [List.zipWith_cons_cons, List.map_cons]
              congr 1; exact ihc bs (by omega)
          cases c with | mk cv hcv =>
          cases cv with
          | zero =>
            change (ω0 j 0 + vecLinComb q r L ((List.zipWith (· :: ·) cs ηs').map (fun η => gAt (k + 1) η 0)) j) % q % q =
              (ω0 j 0 + vecLinComb q r L cs j) % q % q
            rw [hmap0 cs ηs' (by omega)]
          | succ c' =>
            let cf : Fin k := ⟨c', Nat.lt_of_succ_lt_succ hcv⟩
            change (ω0 j cf.succ + vecLinComb q r L ((List.zipWith (· :: ·) cs ηs').map (fun η => gAt (k + 1) η cf.succ)) j) % q % q =
              (ω0 j cf.succ + vecLinComb q r L (ηs'.map (fun η => gAt k η cf)) j) % q % q
            rw [hmapS cf cs ηs' (by omega)]
        have hlen_gTuples : ∀ (m : Nat) (ηs' : List (List Nat)), ηs' ∈ gTuples q k m → ηs'.length = m := by
          intro m; induction m with
          | zero => intro ηs' h'; simp [gTuples] at h'; rw [h']; rfl
          | succ m ihm =>
            intro ηs' h'; simp only [gTuples, List.mem_flatMap, List.mem_map] at h'
            obtain ⟨_, _, rest, hrest, rfl⟩ := h'; simp [ihm rest hrest]
        -- Rewrite inner sum using `hsep`, then apply `ihk` to the inner `gTuples q k` sum,
        -- then apply `sumR_tuplesMod_drop_dep` to the outer `tuplesMod q` sum!
        have hLHS_eq : sumR (tuplesMod q (vs.length + 1)) (fun cs =>
              sumR (gTuples q k (vs.length + 1)) (fun ηs' =>
                F (gLinShift q r (k + 1) ω0 (v :: vs) (List.zipWith (· :: ·) cs ηs')))) =
            sumR (tuplesMod q (vs.length + 1)) (fun cs =>
              R.ofNat (q ^ k) * sumR (gTuples q k vs.length) (fun ηs' =>
                F (combine (vecAdd q r (fun j => ω0 j 0) (vecLinComb q r (v :: vs) cs))
                           (gLinShift q r k (fun j c => ω0 j c.succ) vs ηs')))) := by
          apply sumR_congr; intro cs hcs
          have hcs_len : cs.length = (v :: vs).length := (mem_tuplesMod_iff.mp hcs).1
          rw [sumR_congr (fun ηs' hηs' => hsep (v :: vs) cs ηs' hcs_len (by simp [hlen_gTuples _ ηs' hηs']))]
          exact ihk (fun j c => ω0 j c.succ)
            (fun uRest => F (combine (vecAdd q r (fun j => ω0 j 0) (vecLinComb q r (v :: vs) cs)) uRest))
            (fun u1 u2 hu => hF_mod _ _ (fun j c => by
              cases c with | mk cv hcv => cases cv with
              | zero => rfl
              | succ c' => exact hu j ⟨c', Nat.lt_of_succ_lt_succ hcv⟩))
        rw [hLHS_eq, sumR_mul_left]
        have hdrop0 := sumR_tuplesMod_drop_dep hq v vs hdep (fun j => ω0 j 0)
          (fun u0 => sumR (gTuples q k vs.length) (fun ηs' =>
            F (combine u0 (gLinShift q r k (fun j c => ω0 j c.succ) vs ηs'))))
          (fun u1 u2 hu => sumR_congr (fun ηs' _ => hF_mod _ _ (fun j c => by
            cases c with | mk cv hcv => cases cv with
            | zero => exact hu j
            | succ c' => rfl)))
        rw [hdrop0, ← R.mul_assoc]
        have hpow : R.ofNat (q ^ k) * R.ofNat q = R.ofNat (q ^ (k + 1)) := by
          unfold R.ofNat; rw [← R.ofRat_mul, ← Rat.natCast_mul, Nat.pow_succ]
        rw [hpow]
        congr 1
        apply sumR_congr; intro cs hcs
        have hcs_len : cs.length = vs.length := (mem_tuplesMod_iff.mp hcs).1
        apply sumR_congr; intro ηs' hηs'
        exact (hsep vs cs ηs' hcs_len (hlen_gTuples _ ηs' hηs')).symm
    exact hgen n ω h hh_mod
  unfold gShiftAvg
  simp only [List.length_cons]
  rw [hsum_drop, ← R.mul_assoc]
  congr 1
  unfold R.ofNat
  rw [← R.ofRat_mul]
  congr 1
  have hqn_pos : 0 < q ^ n := Nat.pow_pos hq
  have hqn_ne : ((q ^ n : Nat) : Rat) ≠ 0 := by
    have hlt := rat_natCast_lt.mpr hqn_pos
    intro heq; rw [heq] at hlt; exact Rat.lt_irrefl hlt
  have hqnm_ne : (((q ^ n) ^ vs.length : Nat) : Rat) ≠ 0 := by
    have hlt : (0 : Rat) < (((q ^ n) ^ vs.length : Nat) : Rat) := rat_natCast_lt.mpr (Nat.pow_pos hqn_pos)
    intro heq; rw [heq] at hlt; exact Rat.lt_irrefl hlt
  rw [Nat.pow_succ, Rat.natCast_mul, rat_mul_inv hqnm_ne hqn_ne, Rat.mul_comm (((q ^ n : Nat) : Rat)⁻¹),
      Rat.mul_assoc, Rat.inv_mul_cancel _ hqn_ne, Rat.mul_one]

/-- Swapping/permuting generators or replacing a generator by an invertible scalar multiple preserves `gShiftAvg`. -/
theorem gShiftAvg_perm_swap {q r n : Nat} (u v : Fin r → Nat) (vs : List (Fin r → Nat))
    (ω : Fin r → Fin n → Nat) (h : (Fin r → Fin n → Nat) → R)
    (hh_mod : ∀ u1 u2 : Fin r → Fin n → Nat, (∀ j c, u1 j c % q = u2 j c % q) → h u1 = h u2) :
    gShiftAvg q r n ω (u :: v :: vs) h = gShiftAvg q r n ω (v :: u :: vs) h := by
  unfold gShiftAvg
  simp only [List.length_cons]
  congr 1
  have hflat : ∀ {α β : Type} (L : List α) (f : α → List β) (g : β → R),
      sumR (L.flatMap f) g = sumR L (fun a => sumR (f a) g) := by
    intro _ _ L f g; induction L with | nil => rfl | cons x xs ih => simp [sumR, sumR_append, ih]
  have hmap : ∀ {α β : Type} (L : List α) (f : α → β) (g : β → R),
      sumR (L.map f) g = sumR L (fun a => g (f a)) := by
    intro _ _ L f g; induction L with | nil => rfl | cons x xs ih => simp [sumR, ih]
  change sumR ((tuplesMod q n).flatMap (fun g1 => ((tuplesMod q n).flatMap (fun g2 => (gTuples q n vs.length).map (g2 :: ·))).map (g1 :: ·))) _ =
         sumR ((tuplesMod q n).flatMap (fun g2 => ((tuplesMod q n).flatMap (fun g1 => (gTuples q n vs.length).map (g1 :: ·))).map (g2 :: ·))) _
  simp only [hflat, hmap]
  rw [sumR_swap]
  apply sumR_congr; intro g2 _
  apply sumR_congr; intro g1 _
  apply sumR_congr; intro rest _
  apply hh_mod; intro j c
  simp only [gLinShift, List.map_cons, vecLinComb, vecAdd, vecScale, Nat.mod_mod]
  have hsym : ∀ a b c d : Nat, (a + (b % q + (c % q + d) % q) % q) % q = (a + b + c + d) % q := by
    intro a b c d
    rw [mod_add_left q c d, mod_add_right q (b % q), mod_add_left q b, mod_add_right q a]
    congr 1; omega
  rw [hsym, hsym]; congr 1; omega

/-- Appending a redundant list of vectors `ws` all in `InSpan q r vs` preserves `gShiftAvg`. -/
theorem gShiftAvg_append_inSpan {q r n : Nat} (hq : 0 < q) (ws vs : List (Fin r → Nat))
    (hws : ∀ w ∈ ws, InSpan q r vs w) (ω : Fin r → Fin n → Nat)
    (h : (Fin r → Fin n → Nat) → R)
    (hh_mod : ∀ u1 u2 : Fin r → Fin n → Nat, (∀ j c, u1 j c % q = u2 j c % q) → h u1 = h u2) :
    gShiftAvg q r n ω (ws ++ vs) h = gShiftAvg q r n ω vs h := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.cons_append]
    have hw_span : InSpan q r (ws ++ vs) w :=
      inSpan_mono q r (fun u hu => List.mem_append_right ws hu) (hws w (List.mem_cons_self ..))
    rw [gShiftAvg_drop_dep hq w (ws ++ vs) hw_span ω h hh_mod]
    exact ih (fun u hu => hws u (List.mem_cons_of_mem w hu))

/-- Helper on raw sums: rotating the head generator to the tail preserves the `gTuples` sum. -/
theorem sumR_gShift_rotate {q r n : Nat} (v : Fin r → Nat) (vs : List (Fin r → Nat))
    (ω : Fin r → Fin n → Nat) (h : (Fin r → Fin n → Nat) → R)
    (hh_mod : ∀ u1 u2 : Fin r → Fin n → Nat, (∀ j c, u1 j c % q = u2 j c % q) → h u1 = h u2) :
    sumR (gTuples q n (v :: vs).length) (fun ηs => h (gLinShift q r n ω (v :: vs) ηs)) =
      sumR (gTuples q n (vs ++ [v]).length) (fun ηs => h (gLinShift q r n ω (vs ++ [v]) ηs)) := by
  have hflat : ∀ {α β : Type} (L : List α) (f : α → List β) (g : β → R),
      sumR (L.flatMap f) g = sumR L (fun a => sumR (f a) g) := by
    intro _ _ L f g; induction L with | nil => rfl | cons x xs ihL => simp [sumR, sumR_append, ihL]
  have hmap : ∀ {α β : Type} (L : List α) (f : α → β) (g : β → R),
      sumR (L.map f) g = sumR L (fun a => g (f a)) := by
    intro _ _ L f g; induction L with | nil => rfl | cons x xs ihL => simp [sumR, ihL]
  induction vs generalizing ω with
  | nil => rfl
  | cons u us ih =>
    -- Swap `v` and `u` at the front, then peel `u` off both sides and apply `ih`!
    have hswap : sumR (gTuples q n (v :: u :: us).length) (fun ηs => h (gLinShift q r n ω (v :: u :: us) ηs)) =
        sumR (gTuples q n (u :: v :: us).length) (fun ηs => h (gLinShift q r n ω (u :: v :: us) ηs)) := by
      simp only [List.length_cons]
      change sumR ((tuplesMod q n).flatMap (fun g1 => ((tuplesMod q n).flatMap (fun g2 => (gTuples q n us.length).map (g2 :: ·))).map (g1 :: ·))) _ =
             sumR ((tuplesMod q n).flatMap (fun g2 => ((tuplesMod q n).flatMap (fun g1 => (gTuples q n us.length).map (g1 :: ·))).map (g2 :: ·))) _
      simp only [hflat, hmap]
      rw [sumR_swap]
      apply sumR_congr; intro g2 _
      apply sumR_congr; intro g1 _
      apply sumR_congr; intro rest _
      apply hh_mod; intro j c
      simp only [gLinShift, List.map_cons, vecLinComb, vecAdd, vecScale, Nat.mod_mod]
      have hsym : ∀ a b c d : Nat, (a + (b % q + (c % q + d) % q) % q) % q = (a + b + c + d) % q := by
        intro a b c d
        rw [mod_add_left q c d, mod_add_right q (b % q), mod_add_left q b, mod_add_right q a]
        congr 1; omega
      rw [hsym, hsym]; congr 1; omega
    rw [hswap]
    simp only [List.cons_append, List.length_cons]
    change sumR ((tuplesMod q n).flatMap (fun g => (gTuples q n (v :: us).length).map (g :: ·))) _ =
           sumR ((tuplesMod q n).flatMap (fun g => (gTuples q n (us ++ [v]).length).map (g :: ·))) _
    rw [hflat, hflat]
    apply sumR_congr; intro g _
    rw [hmap, hmap]
    let ω' : Fin r → Fin n → Nat := fun j c => (ω j c + gAt n g c * u j) % q
    have hpeel : ∀ (L : List (Fin r → Nat)) (rest : List (List Nat)),
        h (gLinShift q r n ω (u :: L) (g :: rest)) = h (gLinShift q r n ω' L rest) := by
      intro L rest; apply hh_mod; intro j c
      simp only [gLinShift, ω', List.map_cons, vecLinComb, vecAdd, vecScale, Nat.mod_mod]
      rw [mod_add_right, mod_add_left, ← mod_add_right q (ω j c), mod_add_left, mod_add_right, Nat.add_assoc]
    rw [sumR_congr (fun rest _ => hpeel (v :: us) rest),
        sumR_congr (fun rest _ => hpeel (us ++ [v]) rest)]
    exact ih ω'

theorem gShiftAvg_append_comm {q r n : Nat} (ws vs : List (Fin r → Nat))
    (ω : Fin r → Fin n → Nat) (h : (Fin r → Fin n → Nat) → R)
    (hh_mod : ∀ u1 u2 : Fin r → Fin n → Nat, (∀ j c, u1 j c % q = u2 j c % q) → h u1 = h u2) :
    gShiftAvg q r n ω (ws ++ vs) h = gShiftAvg q r n ω (vs ++ ws) h := by
  induction ws generalizing vs with
  | nil => simp
  | cons w ws ih =>
    have h1 : gShiftAvg q r n ω ((w :: ws) ++ vs) h = gShiftAvg q r n ω ((ws ++ vs) ++ [w]) h := by
      unfold gShiftAvg
      have hlen : ((w :: ws) ++ vs).length = ((ws ++ vs) ++ [w]).length := by simp; omega
      have hrot := sumR_gShift_rotate w (ws ++ vs) ω h hh_mod
      change R.ofRat ((((q ^ n) ^ ((w :: ws) ++ vs).length : Nat) : Rat)⁻¹) *
        sumR (gTuples q n (w :: (ws ++ vs)).length) (fun ηs => h (gLinShift q r n ω (w :: (ws ++ vs)) ηs)) = _
      rw [hlen, hrot]
    rw [h1, List.append_assoc, ih (vs ++ [w]), List.append_assoc]; rfl

/-- **Same-Span Invariance (`gShiftAvg_same_span`)**:
    Any two lists `vs1, vs2` with the same `F_q`-span produce the IDENTICAL group shift average! -/
theorem gShiftAvg_same_span {q r n : Nat} (hq : 0 < q) (vs1 vs2 : List (Fin r → Nat))
    (h12 : ∀ v ∈ vs1, InSpan q r vs2 v) (h21 : ∀ v ∈ vs2, InSpan q r vs1 v)
    (ω : Fin r → Fin n → Nat) (h : (Fin r → Fin n → Nat) → R)
    (hh_mod : ∀ u1 u2 : Fin r → Fin n → Nat, (∀ j c, u1 j c % q = u2 j c % q) → h u1 = h u2) :
    gShiftAvg q r n ω vs1 h = gShiftAvg q r n ω vs2 h := by
  calc gShiftAvg q r n ω vs1 h
      = gShiftAvg q r n ω (vs2 ++ vs1) h := (gShiftAvg_append_inSpan hq vs2 vs1 h21 ω h hh_mod).symm
    _ = gShiftAvg q r n ω (vs1 ++ vs2) h := gShiftAvg_append_comm vs2 vs1 ω h hh_mod
    _ = gShiftAvg q r n ω vs2 h := gShiftAvg_append_inSpan hq vs1 vs2 h12 ω h hh_mod

/-! ## Section 4. Sharpened Projected-Subspace Pool `projPool` and Canonical `basisList` -/

/-- Standard basis vector `e_i` in `F_q^r`. -/
def stdVec (r : Nat) (i : Fin r) : Fin r → Nat :=
  fun j => if j = i then 1 else 0

/-- Standard basis list `[e_0, ..., e_{r-1}]`. -/
def stdBasis (r : Nat) : List (Fin r → Nat) :=
  (List.finRange r).map (stdVec r)

/-- Every vector `w : Fin r → Nat` lies in `InSpan q r (stdBasis r)`. -/
theorem inSpan_stdBasis (q r : Nat) (w : Fin r → Nat) : InSpan q r (stdBasis r) w := by
  refine ⟨(List.finRange r).map w, by simp [stdBasis], fun i => ?_⟩
  have hgen : ∀ (L : List (Fin r)), L.Nodup →
      vecLinComb q r (L.map (stdVec r)) (L.map w) i % q = (if i ∈ L then w i else 0) % q := by
    intro L; induction L with
    | nil => intro _; simp [vecLinComb, vecZero]
    | cons a as ih =>
      intro hnod; rw [List.nodup_cons] at hnod
      simp only [List.map_cons, vecLinComb, vecAdd, vecScale, stdVec]
      by_cases hia : i = a
      · subst hia
        have hnot : i ∉ as := hnod.1
        have hrec := ih hnod.2
        simp only [hnot, ite_false] at hrec
        simp only [ite_true, Nat.mul_one, List.mem_cons_self]
        rw [Nat.mod_mod, mod_add_left, ← mod_add_right, hrec, Nat.zero_mod, Nat.add_zero]
      · have hmem : (i ∈ a :: as) ↔ (i ∈ as) := by simp [hia]
        simp only [hia, ite_false, Nat.mul_zero, Nat.zero_mod, Nat.zero_add, Nat.mod_mod, hmem]
        exact ih hnod.2
  unfold stdBasis
  rw [hgen (List.finRange r) (List.nodup_finRange r)]
  simp [List.mem_finRange]

/-- All canonical nonzero projected crossing-equation directions in `F_q^r`:
    - weight-1: `e_i` (`r` vectors)
    - weight-2 equal-sign: `e_i + e_j` for `i < j` (`C(r, 2)` vectors)
    - weight-2 asymmetric: `e_i + (q - 2) * e_j` for `i ≠ j` (`2 * C(r, 2)` vectors)
    Total count: `P_r = r + 3 * r*(r-1)/2` (`P_3 = 12`). -/
def projPool (q r : Nat) : List (Fin r → Nat) :=
  let w1 := (List.finRange r).map (stdVec r)
  let w2sum := (List.finRange r).flatMap (fun i =>
    ((List.finRange r).filter (fun j => decide (i.val < j.val))).map (fun j =>
      vecAdd q r (stdVec r i) (stdVec r j)))
  let w2asym := (List.finRange r).flatMap (fun i =>
    ((List.finRange r).filter (fun j => decide (i ≠ j))).map (fun j =>
      vecAdd q r (stdVec r i) (vecScale q r (q - 2) (stdVec r j))))
  w1 ++ w2sum ++ w2asym

/-- All sublists of `L` of length strictly less than `r` (or `≤ r - 1`). -/
def sublistsLenLt {α : Type} : Nat → List α → List (List α)
  | 0, _ => []
  | _ + 1, [] => [[]]
  | d + 1, x :: xs => sublistsLenLt (d + 1) xs ++ (sublistsLenLt d xs).map (x :: ·)

/-- Canonical list of shift-subspace bases of dimension `≤ r`:
    every sublist of `projPool q r` of length `< r`, plus `stdBasis r` for the unique full-rank subspace! -/
def basisList (q r : Nat) : List (List (Fin r → Nat)) :=
  stdBasis r :: sublistsLenLt r (projPool q r)

theorem sublistsLenLt_complete {α : Type} :
    ∀ (d : Nat) (L S : List α), S.Sublist L → S.length < d → S ∈ sublistsLenLt d L := by
  intro d; induction d with
  | zero => intro _ _ _ h; omega
  | succ d ihd =>
    intro L; induction L with
    | nil =>
      intro S hsub _
      cases hsub; simp [sublistsLenLt]
    | cons x xs ihL =>
      intro S hsub hlt
      cases hsub with
      | cons _ hsub' =>
        simp only [sublistsLenLt, List.mem_append]
        exact Or.inl (ihL S hsub' hlt)
      | cons_cons _ hsub' =>
        simp only [sublistsLenLt, List.mem_append, List.mem_map]
        simp only [List.length_cons] at hlt
        exact Or.inr ⟨_, ihd xs _ hsub' (by omega), rfl⟩

/-- Exact cardinality formula for `sublistsLenLt`: `|(sublistsLenLt d L)| = ∑_{k < d} C(|L|, k)`. -/
def sumBinomLt (n : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => sumBinomLt n d + binom n d

theorem sublistsLenLt_length {α : Type} :
    ∀ (d : Nat) (L : List α), (sublistsLenLt d L).length = sumBinomLt L.length d := by
  intro d; induction d with
  | zero => intro _; simp [sublistsLenLt, sumBinomLt]
  | succ d ihd =>
    intro L; induction L with
    | nil =>
      simp only [sublistsLenLt, List.length_singleton, List.length_nil]
      have h0 : ∀ m, sumBinomLt 0 (m + 1) = 1 := by
        intro m; induction m with
        | zero => rfl
        | succ m ihm =>
          change sumBinomLt 0 (m + 1) + binom 0 (m + 1) = 1
          rw [ihm]; rfl
      exact (h0 d).symm
    | cons x xs ihL =>
      simp only [sublistsLenLt, List.length_append, List.length_map, ihL, ihd xs, List.length_cons]
      have hpascal : ∀ (n m : Nat), sumBinomLt n (m + 1) + sumBinomLt n m = sumBinomLt (n + 1) (m + 1) := by
        intro n m; induction m with
        | zero => simp [sumBinomLt, binom]
        | succ m ihm =>
          change (sumBinomLt n (m + 1) + binom n (m + 1)) + (sumBinomLt n m + binom n m) =
            sumBinomLt (n + 1) (m + 1) + binom (n + 1) (m + 1)
          have hbin : binom (n + 1) (m + 1) = binom n m + binom n (m + 1) := rfl
          omega
      exact hpascal xs.length d

theorem basisList_length (q r : Nat) :
    (basisList q r).length = 1 + sumBinomLt (projPool q r).length r := by
  simp only [basisList, List.length_cons, sublistsLenLt_length]; omega

/-- Exact cardinality of `projPool q r`: `r + 3 * (r * (r - 1) / 2)`. -/
theorem projPool_length (q r : Nat) :
    (projPool q r).length = r + 3 * (r * (r - 1) / 2) := by
  unfold projPool
  simp only [List.length_append, List.length_map, List.length_finRange, List.length_flatMap]
  -- Count `w2sum`: `∑_{i < r} (r - 1 - i) = r * (r - 1) / 2`
  -- Count `w2asym`: `∑_{i < r} (r - 1) = r * (r - 1)`
  have hlt_cnt : ∀ (i : Fin r), ((List.finRange r).filter (fun j => decide (i.val < j.val))).length = r - 1 - i.val := by
    intro i
    have hgen : ∀ (m k : Nat), k ≤ m → ((List.range m).filter (fun j => decide (k < j))).length = m - 1 - k := by
      intro m; induction m with
      | zero => intro k hk; simp
      | succ m ih =>
        intro k hk
        rw [List.range_succ, List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
        by_cases hkm : k < m
        · have h1 := ih k (by omega)
          simp only [hkm, decide_true, ite_true, List.length_singleton, h1, Nat.add_sub_cancel]; omega
        · have hmk : m ≤ k := by omega
          have h0 : ((List.range m).filter (fun j => decide (k < j))).length = 0 := by
            have hemp : (List.range m).filter (fun j => decide (k < j)) = [] := by
              rw [List.filter_eq_nil_iff]; intro x hx; rw [List.mem_range] at hx; simp [show ¬ k < x by omega]
            rw [hemp]; rfl
          have hnot : ¬ k < m := by omega
          simp only [hnot, decide_false, Bool.false_eq_true, ite_false, List.length_nil, h0, Nat.add_sub_cancel]; omega
    have hmap : ((List.finRange r).filter (fun j => decide (i.val < j.val))).length =
        ((List.range r).filter (fun j => decide (i.val < j))).length := by
      have hfr := map_val_finRange r
      rw [← hfr, List.filter_map, List.length_map]; rfl
    rw [hmap, hgen r i.val (Nat.le_of_lt i.isLt)]
  have hne_cnt : ∀ (i : Fin r), ((List.finRange r).filter (fun j => decide (i ≠ j))).length = r - 1 := by
    intro i
    have hpart : ∀ (L : List (Fin r)), L.Nodup → i ∈ L →
        (L.filter (fun j => decide (i ≠ j))).length + 1 = L.length := by
      intro L; induction L with
      | nil => intro _ hi; cases hi
      | cons x xs ih =>
        intro hnod hi; rw [List.nodup_cons] at hnod
        by_cases hix : i = x
        · subst hix
          have hall : xs.filter (fun j => decide (i ≠ j)) = xs := by
            apply List.filter_eq_self.mpr; intro y hy
            exact decide_eq_true (fun h => hnod.1 (h ▸ hy))
          simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
            ite_false, hall, List.length_cons]
        · have hi' : i ∈ xs := by rcases List.mem_cons.mp hi with rfl | h; exact absurd rfl hix; exact h
          have hrec := ih hnod.2 hi'
          simp [hix]; omega
    have h1 := hpart (List.finRange r) (List.nodup_finRange r) (List.mem_finRange i)
    rw [List.length_finRange] at h1; omega
  have hsum_lt : ((List.finRange r).map (fun i => ((List.finRange r).filter (fun j => decide (i.val < j.val))).length)).sum =
      r * (r - 1) / 2 := by
    have h1 : (List.finRange r).map (fun i => ((List.finRange r).filter (fun j => decide (i.val < j.val))).length) =
        (List.range r).map (fun i => r - 1 - i) := by
      have hfr := map_val_finRange r
      rw [← hfr, List.map_map]
      apply List.map_congr_left; intro i _; exact hlt_cnt i
    rw [h1]
    have htri : ∀ m, ((List.range m).map (fun i => m - 1 - i)).sum = m * (m - 1) / 2 := by
      intro m; induction m with
      | zero => rfl
      | succ m ih =>
        have hshift : (List.range (m + 1)).map (fun i => m - i) =
            m :: (List.range m).map (fun i => m - 1 - i) := by
          rw [range_succ_eq_cons m, List.map_cons, List.map_map, Nat.sub_zero]
          congr 1; apply List.map_congr_left; intro x _; simp only [Function.comp_apply]; omega
        have hsimp : (List.range (m + 1)).map (fun i => m + 1 - 1 - i) = (List.range (m + 1)).map (fun i => m - i) := rfl
        rw [hsimp, hshift, List.sum_cons, ih]
        have hstep : 2 * (m + m * (m - 1) / 2) = (m + 1) * m := by
          have hev : 2 ∣ m * (m - 1) := by
            cases m with
            | zero => simp
            | succ k =>
              have hpar : (k + 1) % 2 = 0 ∨ k % 2 = 0 := by omega
              rcases hpar with h | h
              · obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h
                exact ⟨t * k, by rw [Nat.add_sub_cancel, ht]; grind⟩
              · obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h
                exact ⟨(k + 1) * t, by rw [Nat.add_sub_cancel, ht]; grind⟩
          have hdiv : 2 * (m * (m - 1) / 2) = m * (m - 1) := Nat.mul_div_cancel' hev
          rw [Nat.mul_add, hdiv]
          cases m with
          | zero => simp
          | succ k => rw [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul]; grind
        have hdiv2 : (m + 1) * m / 2 = m + m * (m - 1) / 2 := by
          rw [← hstep, Nat.mul_div_right _ (by decide : 0 < 2)]
        simpa [Nat.add_sub_cancel] using hdiv2.symm
    exact htri r
  have hsum_ne : ((List.finRange r).map (fun i => ((List.finRange r).filter (fun j => decide (i ≠ j))).length)).sum =
      2 * (r * (r - 1) / 2) := by
    have h1 : (List.finRange r).map (fun i => ((List.finRange r).filter (fun j => decide (i ≠ j))).length) =
        (List.finRange r).map (fun _ => r - 1) :=
      List.map_congr_left (fun i _ => hne_cnt i)
    rw [h1]
    have hconst : ∀ (L : List (Fin r)) (k : Nat), (L.map (fun _ => k)).sum = L.length * k := by
      intro L k; induction L with | nil => simp | cons _ _ ih => simp [ih, Nat.add_mul]; omega
    rw [hconst, List.length_finRange]
    have hev : 2 ∣ r * (r - 1) := by
      cases r with
      | zero => simp
      | succ k =>
        have hpar : (k + 1) % 2 = 0 ∨ k % 2 = 0 := by omega
        rcases hpar with h | h
        · obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h
          exact ⟨t * k, by rw [Nat.add_sub_cancel, ht]; grind⟩
        · obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h
          exact ⟨(k + 1) * t, by rw [Nat.add_sub_cancel, ht]; grind⟩
    exact (Nat.mul_div_cancel' hev).symm
  rw [hsum_lt, hsum_ne]; omega

/-- **Projected-Subspace Basis Reduction Theorem (`reduce_to_basisList`)**:
    Given ANY list `vs` of vectors in `F_q^r` such that every `v ∈ vs` is either `0 mod q`
    or an invertible scalar multiple of some vector in `projPool q r`, there exists a canonical
    basis `B ∈ basisList q r` having the EXACT SAME `F_q`-span as `vs` (and hence the identical
    `gShiftAvg`)! -/
theorem reduce_to_basisList {q r : Nat} (hq : IsPrime q) (vs : List (Fin r → Nat))
    (hvs : ∀ v ∈ vs, (∀ i, v i % q = 0) ∨ ∃ u ∈ projPool q r, ∃ c : Nat, 0 < c % q ∧ ∀ i, v i % q = (c * u i) % q) :
    ∃ B ∈ basisList q r,
      (∀ v ∈ vs, InSpan q r B v) ∧ (∀ b ∈ B, InSpan q r vs b) := by
  have hq_pos : 0 < q := by have := hq.1; omega
  -- Step 1: Filter `projPool q r` to the sublist `U` of elements that lie in `InSpan q r vs`!
  letI : ∀ w : Fin r → Nat, Decidable (InSpan q r vs w) := fun _ => Classical.propDecidable _
  let U : List (Fin r → Nat) := (projPool q r).filter (fun u => decide (InSpan q r vs u))
  have hU_sub : U.Sublist (projPool q r) := List.filter_sublist
  have hU_in_vs : ∀ u ∈ U, InSpan q r vs u := fun u hu => of_decide_eq_true (List.mem_filter.mp hu).2
  have hvs_in_U : ∀ v ∈ vs, InSpan q r U v := by
    intro v hv
    rcases hvs v hv with h0 | ⟨u, hu_pool, c, hc_pos, hvc⟩
    · obtain ⟨cs, hl, he⟩ := inSpan_zero q r U
      exact ⟨cs, hl, fun i => by rw [he i, h0 i]; rfl⟩
    · -- Since `0 < c % q`, `c` has a modular inverse `invC`, so `u = invC * v ∈ InSpan q r vs`, hence `u ∈ U`!
      obtain ⟨invC, _, hinvC⟩ := prime_exists_inv hq hc_pos (Nat.mod_lt c hq_pos)
      have hu_in_vs : InSpan q r vs u := by
        obtain ⟨cs, hl, he⟩ := inSpan_mem q r hv
        refine ⟨cs.map (invC * ·), by simp [hl], fun i => ?_⟩
        have hmap_comb : ∀ (L : List (Fin r → Nat)) (a : List Nat), a.length = L.length →
            vecLinComb q r L (a.map (invC * ·)) i % q = (invC * vecLinComb q r L a i) % q := by
          intro L; induction L with
          | nil => intro a ha; cases a with | nil => simp [vecLinComb, vecZero] | cons _ _ => simp at ha
          | cons x xs ihL =>
            intro a ha; cases a with | nil => simp at ha | cons ca as =>
            simp only [List.length_cons] at ha
            simp only [List.map_cons, vecLinComb, vecAdd, vecScale]
            have hrec := ihL as (by omega)
            rw [Nat.mod_mod, mod_add_left, ← mod_add_right q (invC * ca * x i), hrec, mod_add_right]
            rw [mod_add_left q (ca * x i), mod_mul_right, Nat.mul_add, ← Nat.mul_assoc]
        rw [hmap_comb vs cs hl, ← mod_mul_right q invC, he i, hvc i, mod_mul_right,
            ← Nat.mul_assoc, ← mod_mul_left q (invC * c), Nat.mul_comm invC c,
            ← mod_mul_left q c, hinvC, Nat.one_mul]
      have hu_in_U : u ∈ U := List.mem_filter.mpr ⟨hu_pool, decide_eq_true hu_in_vs⟩
      obtain ⟨cs, hl, he⟩ := inSpan_mem q r hu_in_U
      refine ⟨cs.map (c * ·), by simp [hl], fun i => ?_⟩
      have hmap_comb : ∀ (L : List (Fin r → Nat)) (a : List Nat), a.length = L.length →
          vecLinComb q r L (a.map (c * ·)) i % q = (c * vecLinComb q r L a i) % q := by
        intro L; induction L with
        | nil => intro a ha; cases a with | nil => simp [vecLinComb, vecZero] | cons _ _ => simp at ha
        | cons x xs ihL =>
          intro a ha; cases a with | nil => simp at ha | cons ca as =>
          simp only [List.length_cons] at ha
          simp only [List.map_cons, vecLinComb, vecAdd, vecScale]
          have hrec := ihL as (by omega)
          rw [Nat.mod_mod, mod_add_left, ← mod_add_right q (c * ca * x i), hrec, mod_add_right]
          rw [mod_add_left q (ca * x i), mod_mul_right, Nat.mul_add, ← Nat.mul_assoc]
      rw [hmap_comb U cs hl, ← mod_mul_right q c, he i, mod_mul_right, ← hvc i]
  -- Step 2: Shrink `U` to a sublist `B` of length `≤ r` with the EXACT SAME span by strong induction on `U.length`!
  have hshrink : ∀ (M : Nat) (L : List (Fin r → Nat)), L.length ≤ M →
      ∃ B : List (Fin r → Nat), B.Sublist L ∧ B.length ≤ r ∧
        (∀ u ∈ L, InSpan q r B u) ∧ (∀ b ∈ B, InSpan q r L b) := by
    intro M; induction M with
    | zero =>
      intro L hL; cases L with
      | nil => exact ⟨[], List.Sublist.slnil, Nat.zero_le r, (fun _ h => by cases h), (fun _ h => by cases h)⟩
      | cons _ _ => simp at hL
    | succ M ihM =>
      intro L hL
      by_cases hle : L.length ≤ r
      · exact ⟨L, List.Sublist.refl L, hle, fun u hu => inSpan_mem q r hu, fun u hu => inSpan_mem q r hu⟩
      · have hgt : r < L.length := by omega
        obtain ⟨idx, hidx, hspan_idx⟩ := steinitz_dim_bound hq r L hgt
        let L' := L.take idx ++ L.drop (idx + 1)
        have hL'_sub : L'.Sublist L := by
          have hsp : L = L.take idx ++ L[idx]'hidx :: L.drop (idx + 1) := by
            have h1 := List.take_append_drop idx L
            have h2 : L.drop idx = L[idx]'hidx :: L.drop (idx + 1) := List.drop_eq_getElem_cons hidx
            rw [← h2]; exact h1.symm
          conv => rhs; rw [hsp]
          exact List.Sublist.append (List.Sublist.refl _) (List.Sublist.cons _ (List.Sublist.refl _))
        have hL'_len : L'.length ≤ M := by
          simp only [L', List.length_append, List.length_take, List.length_drop]
          omega
        obtain ⟨B, hB_sub, hB_len, hL'_in_B, hB_in_L'⟩ := ihM L' hL'_len
        refine ⟨B, hB_sub.trans hL'_sub, hB_len, ?_, fun b hb => inSpan_mono q r (fun x hx => hL'_sub.subset hx) (hB_in_L' b hb)⟩
        intro u hu
        have hsp : L = L.take idx ++ L[idx]'hidx :: L.drop (idx + 1) := by
          have h1 := List.take_append_drop idx L
          have h2 : L.drop idx = L[idx]'hidx :: L.drop (idx + 1) := List.drop_eq_getElem_cons hidx
          rw [← h2]; exact h1.symm
        rw [hsp] at hu
        rcases List.mem_append.mp hu with h1 | h2
        · exact hL'_in_B u (List.mem_append_left _ h1)
        · rcases List.mem_cons.mp h2 with rfl | h3
          · -- `L[idx]` is in `InSpan q r (L.take idx)`, and every element of `L.take idx` is in `InSpan q r B`!
            have htake_in_L' : ∀ x ∈ L.take idx, x ∈ L' := fun x hx => List.mem_append_left _ hx
            have hidx_in_L' : InSpan q r L' (L[idx]'hidx) := inSpan_mono q r htake_in_L' hspan_idx
            -- Transitivity of `InSpan`: since every `x ∈ L'` is in `InSpan q r B`, so is `L[idx]`!
            -- Wait: let's prove `inSpan_trans` cleanly via `hL'_in_B`!
            have haddB : ∀ {u1 u2 : Fin r → Nat}, InSpan q r B u1 → InSpan q r B u2 →
                InSpan q r B (vecAdd q r u1 u2) := by
              intro u1 u2 ⟨c1, hl1, he1⟩ ⟨c2, hl2, he2⟩
              refine ⟨List.zipWith (· + ·) c1 c2, by simp [hl1, hl2], fun i => ?_⟩
              have hzip : ∀ (K : List (Fin r → Nat)) (a b : List Nat), a.length = K.length → b.length = K.length →
                  vecLinComb q r K (List.zipWith (· + ·) a b) i % q =
                  (vecLinComb q r K a i + vecLinComb q r K b i) % q := by
                intro K; induction K with
                | nil => intro a b ha hb; cases a with | nil => (cases b with | nil => rfl | cons _ _ => simp at hb) | cons _ _ => simp at ha
                | cons x xs ihK =>
                  intro a b ha hb; cases a with | nil => simp at ha | cons ca as =>
                  cases b with | nil => simp at hb | cons cb bs =>
                  simp only [List.length_cons] at ha hb
                  simp only [List.zipWith_cons_cons, vecLinComb, vecAdd, vecScale]
                  have hrec := ihK as bs (by omega) (by omega)
                  rw [Nat.mod_mod, mod_add_left, ← mod_add_right q ((ca + cb) * x i), hrec, mod_add_right]
                  rw [mod_add_left q (ca * x i), mod_add_left q (cb * x i), mod_add_left, mod_add_right]
                  congr 1; rw [Nat.add_mul]; omega
              rw [hzip B c1 c2 hl1 hl2, Nat.add_mod, he1 i, he2 i, ← Nat.add_mod]
              simp only [vecAdd, Nat.mod_mod]
            have hscaleB : ∀ (c : Nat) {u : Fin r → Nat}, InSpan q r B u → InSpan q r B (vecScale q r c u) := by
              intro c u ⟨cs, hl, he⟩
              refine ⟨cs.map (c * ·), by simp [hl], fun i => ?_⟩
              have hmap : ∀ (K : List (Fin r → Nat)) (a : List Nat), a.length = K.length →
                  vecLinComb q r K (a.map (c * ·)) i % q = (c * vecLinComb q r K a i) % q := by
                intro K; induction K with
                | nil => intro a ha; cases a with | nil => simp [vecLinComb, vecZero] | cons _ _ => simp at ha
                | cons x xs ihK =>
                  intro a ha; cases a with | nil => simp at ha | cons ca as =>
                  simp only [List.length_cons] at ha
                  simp only [List.map_cons, vecLinComb, vecAdd, vecScale]
                  have hrec := ihK as (by omega)
                  rw [Nat.mod_mod, mod_add_left, ← mod_add_right q (c * ca * x i), hrec, mod_add_right]
                  rw [mod_add_left q (ca * x i), mod_mul_right, Nat.mul_add, ← Nat.mul_assoc]
              rw [hmap B cs hl, Nat.mul_mod, he i, ← Nat.mul_mod]
              simp only [vecScale, Nat.mod_mod]
            obtain ⟨cs, hcs_len, hcs_eq⟩ := hidx_in_L'
            have hcomb_in_B : ∀ (K : List (Fin r → Nat)) (a : List Nat), (∀ x ∈ K, InSpan q r B x) →
                InSpan q r B (vecLinComb q r K a) := by
              intro K; induction K with
              | nil => intro a _; cases a <;> exact inSpan_zero q r B
              | cons x xs ihK =>
                intro a hK; cases a with
                | nil => exact inSpan_zero q r B
                | cons ca as =>
                  exact haddB (hscaleB ca (hK x (List.mem_cons_self ..)))
                    (ihK as (fun y hy => hK y (List.mem_cons_of_mem x hy)))
            obtain ⟨csB, hcsB_len, hcsB_eq⟩ := hcomb_in_B L' cs hL'_in_B
            exact ⟨csB, hcsB_len, fun i => (hcsB_eq i).trans (hcs_eq i)⟩
          · exact hL'_in_B u (List.mem_append_right _ h3)
  obtain ⟨B, hB_sub_U, hB_len, hU_in_B, hB_in_U⟩ := hshrink U.length U (Nat.le_refl _)
  -- Helper: transitivity of `InSpan`!
  have htrans : ∀ (L1 L2 : List (Fin r → Nat)) (w : Fin r → Nat),
      (∀ u ∈ L1, InSpan q r L2 u) → InSpan q r L1 w → InSpan q r L2 w := by
    intro L1 L2 w h12 hw
    have hadd2 : ∀ {u1 u2 : Fin r → Nat}, InSpan q r L2 u1 → InSpan q r L2 u2 → InSpan q r L2 (vecAdd q r u1 u2) := by
      intro u1 u2 ⟨c1, hl1, he1⟩ ⟨c2, hl2, he2⟩
      refine ⟨List.zipWith (· + ·) c1 c2, by simp [hl1, hl2], fun i => ?_⟩
      have hzip : ∀ (K : List (Fin r → Nat)) (a b : List Nat), a.length = K.length → b.length = K.length →
          vecLinComb q r K (List.zipWith (· + ·) a b) i % q = (vecLinComb q r K a i + vecLinComb q r K b i) % q := by
        intro K; induction K with
        | nil => intro a b ha hb; cases a with | nil => (cases b with | nil => rfl | cons _ _ => simp at hb) | cons _ _ => simp at ha
        | cons x xs ihK =>
          intro a b ha hb; cases a with | nil => simp at ha | cons ca as =>
          cases b with | nil => simp at hb | cons cb bs =>
          simp only [List.length_cons] at ha hb; simp only [List.zipWith_cons_cons, vecLinComb, vecAdd, vecScale]
          have hrec := ihK as bs (by omega) (by omega)
          rw [Nat.mod_mod, mod_add_left, ← mod_add_right q ((ca + cb) * x i), hrec, mod_add_right]
          rw [mod_add_left q (ca * x i), mod_add_left q (cb * x i), mod_add_left, mod_add_right]
          congr 1; rw [Nat.add_mul]; omega
      rw [hzip L2 c1 c2 hl1 hl2, Nat.add_mod, he1 i, he2 i, ← Nat.add_mod]; simp only [vecAdd, Nat.mod_mod]
    have hscale2 : ∀ (c : Nat) {u : Fin r → Nat}, InSpan q r L2 u → InSpan q r L2 (vecScale q r c u) := by
      intro c u ⟨cs, hl, he⟩
      refine ⟨cs.map (c * ·), by simp [hl], fun i => ?_⟩
      have hmap : ∀ (K : List (Fin r → Nat)) (a : List Nat), a.length = K.length →
          vecLinComb q r K (a.map (c * ·)) i % q = (c * vecLinComb q r K a i) % q := by
        intro K; induction K with
        | nil => intro a ha; cases a with | nil => simp [vecLinComb, vecZero] | cons _ _ => simp at ha
        | cons x xs ihK =>
          intro a ha; cases a with | nil => simp at ha | cons ca as =>
          simp only [List.length_cons] at ha; simp only [List.map_cons, vecLinComb, vecAdd, vecScale]
          have hrec := ihK as (by omega)
          rw [Nat.mod_mod, mod_add_left, ← mod_add_right q (c * ca * x i), hrec, mod_add_right]
          rw [mod_add_left q (ca * x i), mod_mul_right, Nat.mul_add, ← Nat.mul_assoc]
      rw [hmap L2 cs hl, Nat.mul_mod, he i, ← Nat.mul_mod]; simp only [vecScale, Nat.mod_mod]
    obtain ⟨cs, _, he⟩ := hw
    have hcomb : ∀ (K : List (Fin r → Nat)) (a : List Nat), (∀ x ∈ K, InSpan q r L2 x) →
        InSpan q r L2 (vecLinComb q r K a) := by
      intro K; induction K with
      | nil => intro a _; cases a <;> exact inSpan_zero q r L2
      | cons x xs ihK =>
        intro a hK; cases a with
        | nil => exact inSpan_zero q r L2
        | cons ca as => exact hadd2 (hscale2 ca (hK x (List.mem_cons_self ..))) (ihK as (fun y hy => hK y (List.mem_cons_of_mem x hy)))
    obtain ⟨cs2, hl2, he2⟩ := hcomb L1 cs h12
    exact ⟨cs2, hl2, fun i => (he2 i).trans (he i)⟩
  -- Step 3: Further shrink `B` while any element of `B` is in the span of earlier elements of `B`!
  -- Then if `|B| < r`, `B ∈ sublistsLenLt r (projPool q r) ⊆ basisList q r`;
  -- if `|B| = r` and `B` is linearly independent, then EVERY `e_j` lies in `InSpan q r B` (by `steinitz_dim_bound` on `B ++ [e_j]`),
  -- so `stdBasis r` has the exact same span as `B` (and hence `vs`)!
  have hshrink_indep : ∀ (M : Nat) (L : List (Fin r → Nat)), L.length ≤ M → L.length ≤ r →
      ∃ B' : List (Fin r → Nat), B'.Sublist L ∧ B'.length ≤ r ∧
        (∀ idx (hidx : idx < B'.length), ¬ InSpan q r (B'.take idx) (B'[idx]'hidx)) ∧
        (∀ u ∈ L, InSpan q r B' u) ∧ (∀ b ∈ B', InSpan q r L b) := by
    intro M; induction M with
    | zero =>
      intro L hL _
      cases L with
      | nil => exact ⟨[], List.Sublist.slnil, Nat.zero_le r, (fun _ h => by simp at h), (fun _ h => by cases h), (fun _ h => by cases h)⟩
      | cons _ _ => simp at hL
    | succ M ihM =>
      intro L hL hLr
      by_cases hind : ∀ idx (hidx : idx < L.length), ¬ InSpan q r (L.take idx) (L[idx]'hidx)
      · exact ⟨L, List.Sublist.refl L, hLr, hind, fun u hu => inSpan_mem q r hu, fun u hu => inSpan_mem q r hu⟩
      · have hex : ∃ idx, ∃ hidx : idx < L.length, InSpan q r (L.take idx) (L[idx]'hidx) := by
          apply Classical.byContradiction; intro hno
          apply hind; intro idx hidx hsp; exact hno ⟨idx, hidx, hsp⟩
        obtain ⟨idx, hidx, hspan_idx⟩ := hex
        let L' := L.take idx ++ L.drop (idx + 1)
        have hsp : L = L.take idx ++ L[idx]'hidx :: L.drop (idx + 1) := by
          have h1 := List.take_append_drop idx L
          have h2 : L.drop idx = L[idx]'hidx :: L.drop (idx + 1) := List.drop_eq_getElem_cons hidx
          rw [← h2]; exact h1.symm
        have hL'_sub : L'.Sublist L := by
          conv => rhs; rw [hsp]
          exact List.Sublist.append (List.Sublist.refl _) (List.Sublist.cons _ (List.Sublist.refl _))
        have hL'_len : L'.length ≤ M := by simp [L', List.length_take, List.length_drop]; omega
        have hL'_r : L'.length ≤ r := by simp [L', List.length_take, List.length_drop]; omega
        obtain ⟨B', hB'_sub, hB'_r, hB'_ind, hL'_in_B', hB'_in_L'⟩ := ihM L' hL'_len hL'_r
        refine ⟨B', hB'_sub.trans hL'_sub, hB'_r, hB'_ind, ?_, fun b hb => inSpan_mono q r (fun x hx => hL'_sub.subset hx) (hB'_in_L' b hb)⟩
        intro u hu; rw [hsp] at hu
        rcases List.mem_append.mp hu with h1 | h2
        · exact hL'_in_B' u (List.mem_append_left _ h1)
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact htrans L' B' _ hL'_in_B' (inSpan_mono q r (fun x hx => List.mem_append_left _ hx) hspan_idx)
          · exact hL'_in_B' u (List.mem_append_right _ h3)
  obtain ⟨B', hB'_sub, hB'_r, hB'_ind, hB_in_B', hB'_in_B⟩ := hshrink_indep B.length B (Nat.le_refl _) hB_len
  have hvs_in_B' : ∀ v ∈ vs, InSpan q r B' v := fun v hv => htrans U B' v (fun u hu => htrans B B' u hB_in_B' (hU_in_B u hu)) (hvs_in_U v hv)
  have hB'_in_vs : ∀ b ∈ B', InSpan q r vs b := fun b hb => htrans U vs b hU_in_vs (htrans B U b hB_in_U (hB'_in_B b hb))
  by_cases hlt : B'.length < r
  · refine ⟨B', List.mem_cons_of_mem _ (sublistsLenLt_complete r (projPool q r) B' (hB'_sub.trans (hB_sub_U.trans hU_sub)) hlt),
      hvs_in_B', hB'_in_vs⟩
  · have heq_r : B'.length = r := by omega
    -- Full rank! Show EVERY `w : Fin r → Nat` lies in `InSpan q r B'` using `steinitz_dim_bound` on `B' ++ [w]`!
    have hall_in_B' : ∀ w : Fin r → Nat, InSpan q r B' w := by
      intro w
      have hlen_gt : r < (B' ++ [w]).length := by simp [heq_r]
      obtain ⟨idx, hidx, hspan_idx⟩ := steinitz_dim_bound hq r (B' ++ [w]) hlen_gt
      by_cases hidx_lt : idx < B'.length
      · exfalso
        have htake : (B' ++ [w]).take idx = B'.take idx := by rw [List.take_append_of_le_length (by omega)]
        have hget : (B' ++ [w])[idx]'hidx = B'[idx]'hidx_lt := List.getElem_append_left hidx_lt
        rw [htake, hget] at hspan_idx
        exact hB'_ind idx hidx_lt hspan_idx
      · have hidx_eq : idx = B'.length := by simp at hidx; omega
        have htake : (B' ++ [w]).take idx = B' := by rw [hidx_eq, List.take_left]
        have hget : (B' ++ [w])[idx]'hidx = w := by
          have hge : B'.length ≤ idx := by omega
          rw [List.getElem_append_right hge]; simp [hidx_eq]
        rw [htake, hget] at hspan_idx
        exact hspan_idx
    refine ⟨stdBasis r, List.mem_cons_self .., fun v _ => inSpan_stdBasis q r v,
      fun b _ => htrans B' vs b hB'_in_vs (hall_in_B' b)⟩

/-! ## Section 5. Linear-Shift Kernels, Character Rationality, and the Sharpened Frequency Law -/

/-- A signed coordinate selector for one output slot of `ω ∈ G^r`:
    `0` (constant zero), `+ω_i`, or `-ω_i` (`2r + 1` choices per slot). -/
inductive SignedSlot (r : Nat) where
  | zero : SignedSlot r
  | pos : Fin r → SignedSlot r
  | neg : Fin r → SignedSlot r
  deriving DecidableEq

def allSignedSlots (r : Nat) : List (SignedSlot r) :=
  SignedSlot.zero :: (List.finRange r).map SignedSlot.pos ++ (List.finRange r).map SignedSlot.neg

theorem allSignedSlots_length (r : Nat) : (allSignedSlots r).length = 2 * r + 1 := by
  unfold allSignedSlots; simp; omega

theorem mem_allSignedSlots {r : Nat} (s : SignedSlot r) : s ∈ allSignedSlots r := by
  unfold allSignedSlots
  cases s with
  | zero => exact List.mem_cons_self ..
  | pos i => exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
  | neg i => exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))

/-- All `r`-tuples of `SignedSlot r` (encoded as `List (SignedSlot r)` of length `r`). -/
def allSlotMaps (r : Nat) : Nat → List (List (SignedSlot r))
  | 0 => [[]]
  | m + 1 => (allSignedSlots r).flatMap (fun s => (allSlotMaps r m).map (s :: ·))

theorem allSlotMaps_length (r m : Nat) : (allSlotMaps r m).length = (2 * r + 1) ^ m := by
  induction m with
  | zero => simp [allSlotMaps]
  | succ m ih =>
    simp only [allSlotMaps, List.length_flatMap]
    have hconst : ∀ (L : List (SignedSlot r)) (k : Nat), (L.map (fun _ => k)).sum = L.length * k := by
      intro L k; induction L with | nil => simp | cons _ _ ihL => simp [ihL, Nat.add_mul]; omega
    have hmap : (allSignedSlots r).map (fun s => ((allSlotMaps r m).map (s :: ·)).length) =
        (allSignedSlots r).map (fun _ => (2 * r + 1) ^ m) :=
      List.map_congr_left (fun _ _ => by simp [ih])
    rw [hmap, hconst, allSignedSlots_length, Nat.pow_succ, Nat.mul_comm]

theorem mem_allSlotMaps {r m : Nat} {ms : List (SignedSlot r)} (hlen : ms.length = m) :
    ms ∈ allSlotMaps r m := by
  induction m generalizing ms with
  | zero => cases ms with | nil => exact List.mem_singleton_self _ | cons _ _ => simp at hlen
  | succ m ih =>
    cases ms with
    | nil => simp at hlen
    | cons s rest =>
      simp only [List.length_cons] at hlen
      simp only [allSlotMaps, List.mem_flatMap, List.mem_map]
      exact ⟨s, mem_allSignedSlots s, rest, ih (by omega), rfl⟩

/-- Apply a signed slot selector list `ms` to `ω : Fin r → Fin n → Nat`. -/
def applySlotMap (q r n : Nat) (ms : List (SignedSlot r)) (ω : Fin r → Fin n → Nat) : Fin r → Fin n → Nat :=
  fun j c =>
    match ms.getD j.val SignedSlot.zero with
    | SignedSlot.zero => 0
    | SignedSlot.pos i => ω i c % q
    | SignedSlot.neg i => (q - ω i c % q) % q

/-- Exact stochastic transition kernel `K_{(ms, B)}(x, y)` on `W = tuplesMod q (r * n)`:
    probability over `η ∈ gTuples q n B.length` that `freqEnc (applySlotMap ms ω + ∑ η_k B_k) = y`. -/
def shiftKernel (q r n : Nat) (ms : List (SignedSlot r)) (B : List (Fin r → Nat))
    (x y : List Nat) : Rat :=
  let ω := freqAt r n x
  let cnt := ((gTuples q n B.length).filter (fun ηs =>
    decide (freqEnc q r n (gLinShift q r n (applySlotMap q r n ms ω) B ηs) = y))).length
  (cnt : Rat) * ((((q ^ n) ^ B.length : Nat) : Rat)⁻¹)

theorem shiftKernel_nonneg (q r n : Nat) (ms : List (SignedSlot r)) (B : List (Fin r → Nat))
    (x y : List Nat) : 0 ≤ shiftKernel q r n ms B x y := by
  unfold shiftKernel
  dsimp only
  have h1 : (0 : Rat) ≤ (((gTuples q n B.length).filter (fun ηs =>
      decide (freqEnc q r n (gLinShift q r n (applySlotMap q r n ms (freqAt r n x)) B ηs) = y))).length : Rat) :=
    rat_natCast_le.mpr (Nat.zero_le _)
  have h2 : (0 : Rat) ≤ ((((q ^ n) ^ B.length : Nat) : Rat)⁻¹) := by
    by_cases h0 : (q ^ n) ^ B.length = 0
    · simp [h0]
    · exact Rat.le_of_lt (Rat.inv_pos.mpr (rat_natCast_lt.mpr (Nat.pos_of_ne_zero h0)))
  exact Rat.mul_nonneg h1 h2

/-- Applying `shiftKernel` to ANY function `g : List Nat → R` equals `gShiftAvg`! -/
theorem sumR_shiftKernel_eq_gShiftAvg {q r n : Nat} (hq : 0 < q)
    (ms : List (SignedSlot r)) (B : List (Fin r → Nat)) (x : List Nat) (g : List Nat → R) :
    sumR (tuplesMod q (r * n)) (fun y => R.ofRat (shiftKernel q r n ms B x y) * g y) =
      gShiftAvg q r n (applySlotMap q r n ms (freqAt r n x)) B (fun f => g (freqEnc q r n f)) := by
  -- Helper: `tuplesMod q m` is `Nodup`!
  have hnod : ∀ m, (tuplesMod q m).Nodup := by
    intro m; induction m with
    | zero => simp [tuplesMod]
    | succ m ih =>
      -- `flatMap` of disjoint `Nodup` lists is `Nodup`!
      have hflat_nod : ∀ (A : List Nat), A.Nodup →
          (A.flatMap (fun a => (tuplesMod q m).map (a :: ·))).Nodup := by
        intro A; induction A with
        | nil => intro _; exact List.nodup_nil
        | cons a as ihA =>
          intro hA; rw [List.nodup_cons] at hA
          simp only [List.flatMap_cons, List.nodup_append]
          refine ⟨?_, ihA hA.2, ?_⟩
          · have hcons_nod : ∀ (L : List (List Nat)), L.Nodup → (L.map (a :: ·)).Nodup := by
              intro L; induction L with
              | nil => intro _; exact List.nodup_nil
              | cons u us ihL =>
                intro hL; rw [List.nodup_cons] at hL; rw [List.map_cons, List.nodup_cons]
                refine ⟨fun hm => ?_, ihL hL.2⟩
                rw [List.mem_map] at hm; obtain ⟨v, hv, heq⟩ := hm
                injection heq with _ huv; subst huv; exact hL.1 hv
            exact hcons_nod _ ih
          · intro u hu v hv heq
            rw [List.mem_map] at hu; obtain ⟨u', _, rfl⟩ := hu
            rw [List.mem_flatMap] at hv; obtain ⟨b, hb, hv'⟩ := hv
            rw [List.mem_map] at hv'; obtain ⟨v', _, rfl⟩ := hv'
            injection heq with hab _; subst hab; exact hA.1 hb
      exact hflat_nod (List.range q) List.nodup_range
  let W := tuplesMod q (r * n)
  let enc (ηs : List (List Nat)) : List Nat :=
    freqEnc q r n (gLinShift q r n (applySlotMap q r n ms (freqAt r n x)) B ηs)
  have hW_nod : W.Nodup := hnod (r * n)
  -- For any `ηs`, `enc ηs ∈ W`, so `∑_{y ∈ W} 1_{enc ηs = y} * g y = g (enc ηs)`!
  have hind_sum : ∀ (L : List (List Nat)) (a : List Nat), L.Nodup → a ∈ L →
      sumR L (fun y => (if a = y then (1 : R) else 0) * g y) = g a := by
    intro L a; induction L with
    | nil => intro _ ha; cases ha
    | cons z zs ih =>
      intro hL ha; rw [List.nodup_cons] at hL
      by_cases haz : a = z
      · subst haz
        have hzero : sumR zs (fun y => (if a = y then (1 : R) else 0) * g y) = 0 := by
          have hz : ∀ (M : List (List Nat)), a ∉ M → sumR M (fun y => (if a = y then (1 : R) else 0) * g y) = 0 := by
            intro M; induction M with
            | nil => intro _; rfl
            | cons u us ihM =>
              intro hni
              have hne : a ≠ u := fun h => hni (h ▸ List.mem_cons_self ..)
              simp only [sumR, hne, ite_false, R.zero_mul, R.zero_add]
              exact ihM (fun h => hni (List.mem_cons_of_mem u h))
          exact hz zs hL.1
        simp only [sumR, ite_true, R.one_mul, hzero, R.add_zero]
      · have ha' : a ∈ zs := by rcases List.mem_cons.mp ha with rfl | h; exact absurd rfl haz; exact h
        simp only [sumR, haz, ite_false, R.zero_mul, R.zero_add]
        exact ih hL.2 ha'
  have hcnt_sum : ∀ y : List Nat,
      R.ofRat ((((gTuples q n B.length).filter (fun ηs => decide (enc ηs = y))).length : Rat)) =
      sumR (gTuples q n B.length) (fun ηs => if enc ηs = y then (1 : R) else 0) := by
    intro y
    have hgen : ∀ (L : List (List (List Nat))),
        R.ofRat (((L.filter (fun ηs => decide (enc ηs = y))).length : Rat)) =
        sumR L (fun ηs => if enc ηs = y then (1 : R) else 0) := by
      intro L; induction L with
      | nil => rfl
      | cons e es ih =>
        by_cases he : enc e = y
        · simp only [List.filter_cons, he, decide_true, ite_true, List.length_cons, sumR]
          have h1 : (((es.filter (fun ηs => decide (enc ηs = y))).length + 1 : Nat) : Rat) =
              1 + ((es.filter (fun ηs => decide (enc ηs = y))).length : Rat) := by
            rw [Rat.natCast_add]; grind
          rw [h1, R.ofRat_add, R.ofRat_one, ih]
        · simp only [List.filter_cons, he, decide_false, Bool.false_eq_true, ite_false, sumR, R.zero_add]
          exact ih
    exact hgen (gTuples q n B.length)
  unfold shiftKernel gShiftAvg
  let invC : R := R.ofRat ((((q ^ n) ^ B.length : Nat) : Rat)⁻¹)
  have hre : sumR W (fun y => R.ofRat ((((gTuples q n B.length).filter (fun ηs => decide (enc ηs = y))).length : Rat) *
        ((((q ^ n) ^ B.length : Nat) : Rat)⁻¹)) * g y) =
      invC * sumR W (fun y => sumR (gTuples q n B.length) (fun ηs => (if enc ηs = y then (1 : R) else 0) * g y)) := by
    rw [← sumR_mul_left]
    apply sumR_congr; intro y _
    rw [R.ofRat_mul, R.mul_comm _ invC, R.mul_assoc, hcnt_sum y, sumR_mul_right]
  rw [hre, sumR_swap]
  congr 1
  apply sumR_congr; intro ηs _
  exact hind_sum W (enc ηs) hW_nod (freqEnc_mem hq _)

theorem shiftKernel_sum_one {q r n : Nat} (hq : 0 < q)
    (ms : List (SignedSlot r)) (B : List (Fin r → Nat)) (x : List Nat) :
    sumRat (tuplesMod q (r * n)) (fun y => shiftKernel q r n ms B x y) = 1 := by
  have hR : R.ofRat (sumRat (tuplesMod q (r * n)) (fun y => shiftKernel q r n ms B x y)) = R.ofRat 1 := by
    rw [← sumR_ofRat]
    have h1 := sumR_shiftKernel_eq_gShiftAvg (n := n) hq ms B x (fun _ => (1 : R))
    have h1' : sumR (tuplesMod q (r * n)) (fun y => R.ofRat (shiftKernel q r n ms B x y)) =
        sumR (tuplesMod q (r * n)) (fun y => R.ofRat (shiftKernel q r n ms B x y) * 1) :=
      sumR_congr (fun _ _ => (R.mul_one _).symm)
    rw [h1', h1]
    unfold gShiftAvg
    have hconst : ∀ (L : List (List (List Nat))), sumR L (fun _ => (1 : R)) = R.ofRat (L.length : Rat) := by
      intro L; induction L with
      | nil => rfl
      | cons _ xs ih =>
        simp only [sumR, ih, List.length_cons]
        have : ((xs.length + 1 : Nat) : Rat) = 1 + (xs.length : Rat) := by rw [Rat.natCast_add]; grind
        rw [this, R.ofRat_add, R.ofRat_one]
    rw [hconst, gTuples_length, ← R.ofRat_mul]
    have hpos : 0 < (q ^ n) ^ B.length := Nat.pow_pos (Nat.pow_pos hq)
    have hne : (((q ^ n) ^ B.length : Nat) : Rat) ≠ 0 := by
      have hlt := rat_natCast_lt.mpr hpos
      intro h; rw [h] at hlt; exact Rat.lt_irrefl hlt
    rw [Rat.inv_mul_cancel _ hne]
  exact R.ofRat_inj_eq hR

/-- The complete sharpened kernel list `allShiftKernels q r n`:
    all pairs `(ms, B)` with `ms ∈ allSlotMaps r r` and `B ∈ basisList q r`.
    Cardinality: `A_sharp(r) = (2r + 1)^r * (1 + ∑_{d=0}^{r-1} C(P_r, d))`!
    At `r = 3`: `A_sharp(3) = 7^3 * 80 = 27,440` (vs `3.58 × 10^{16}` in `FourierLasserre.tex`!). -/
def allShiftKernels (q r n : Nat) : List (List Nat → List Nat → Rat) :=
  (allSlotMaps r r).flatMap (fun ms => (basisList q r).map (fun B => shiftKernel q r n ms B))

theorem allShiftKernels_length (q r n : Nat) :
    (allShiftKernels q r n).length = (2 * r + 1) ^ r * (1 + sumBinomLt (projPool q r).length r) := by
  unfold allShiftKernels
  rw [List.length_flatMap]
  have hconst : ∀ (L : List (List (SignedSlot r))) (k : Nat), (L.map (fun _ => k)).sum = L.length * k := by
    intro L k; induction L with | nil => simp | cons _ _ ih => simp [ih, Nat.add_mul]; omega
  have hmap : (allSlotMaps r r).map (fun ms => ((basisList q r).map (fun B => shiftKernel q r n ms B)).length) =
      (allSlotMaps r r).map (fun _ => (basisList q r).length) :=
    List.map_congr_left (fun _ _ => List.length_map ..)
  rw [hmap, hconst, allSlotMaps_length, basisList_length]

/-- Bilinear inner product `⟨ω, φ⟩ = ∑_{j < r} ⟨ω_j, φ_j⟩ mod q` on `G^r`. -/
def freqDot (q r n : Nat) (ω φ : Fin r → Fin n → Nat) : Nat :=
  (List.finRange r).foldl (fun acc j => (acc + vecDot q n (ω j) (φ j)) % q) 0

/-- Adjoint of `applySlotMap` on a dual functional `φ : Fin r → Fin n → Nat`. -/
def dualSlotMap (q r n : Nat) (ms : List (SignedSlot r)) (φ : Fin r → Fin n → Nat) : Fin r → Fin n → Nat :=
  fun i c =>
    (List.finRange r).foldl (fun acc j =>
      let contrib :=
        match ms.getD j.val SignedSlot.zero with
        | SignedSlot.zero => 0
        | SignedSlot.pos i' => if i' = i then φ j c else 0
        | SignedSlot.neg i' => if i' = i then (q - 1) * φ j c else 0
      (acc + contrib) % q) 0

theorem freqDot_congr_mod {q r n : Nat} {ω1 ω2 φ1 φ2 : Fin r → Fin n → Nat}
    (hω : ∀ j c, ω1 j c % q = ω2 j c % q) (hφ : ∀ j c, φ1 j c % q = φ2 j c % q) :
    freqDot q r n ω1 φ1 = freqDot q r n ω2 φ2 := by
  unfold freqDot
  have hdot : ∀ j, vecDot q n (ω1 j) (φ1 j) = vecDot q n (ω2 j) (φ2 j) := by
    intro j; unfold vecDot
    have hgen : ∀ (L : List (Fin n)) (acc : Nat),
        L.foldl (fun acc c => (acc + ω1 j c * φ1 j c) % q) acc =
        L.foldl (fun acc c => (acc + ω2 j c * φ2 j c) % q) acc := by
      intro L; induction L with
      | nil => intro _; rfl
      | cons c cs ih =>
        intro acc; simp only [List.foldl_cons]
        have hs : (acc + ω1 j c * φ1 j c) % q = (acc + ω2 j c * φ2 j c) % q := by
          rw [Nat.add_mod, Nat.mul_mod (ω1 j c), hω j c, hφ j c, ← Nat.mul_mod, ← Nat.add_mod]
        rw [hs]; exact ih _
    exact hgen _ 0
  have hgen2 : ∀ (L : List (Fin r)) (acc : Nat),
      L.foldl (fun acc j => (acc + vecDot q n (ω1 j) (φ1 j)) % q) acc =
      L.foldl (fun acc j => (acc + vecDot q n (ω2 j) (φ2 j)) % q) acc := by
    intro L; induction L with
    | nil => intro _; rfl
    | cons j js ih => intro acc; simp only [List.foldl_cons, hdot j]; exact ih _
  exact hgen2 _ 0

theorem freqDot_add_left (q r n : Nat) (ω1 ω2 φ : Fin r → Fin n → Nat) :
    freqDot q r n (fun j c => (ω1 j c + ω2 j c) % q) φ =
      (freqDot q r n ω1 φ + freqDot q r n ω2 φ) % q := by
  have hdot_add : ∀ j, vecDot q n (fun c => (ω1 j c + ω2 j c) % q) (φ j) =
      (vecDot q n (ω1 j) (φ j) + vecDot q n (ω2 j) (φ j)) % q := by
    intro j; unfold vecDot
    have hgen : ∀ (L : List (Fin n)) (a1 a2 : Nat),
        L.foldl (fun acc c => (acc + (ω1 j c + ω2 j c) % q * φ j c) % q) ((a1 + a2) % q) =
        (L.foldl (fun acc c => (acc + ω1 j c * φ j c) % q) a1 +
         L.foldl (fun acc c => (acc + ω2 j c * φ j c) % q) a2) % q := by
      intro L; induction L with
      | nil => intro _ _; rfl
      | cons c cs ih =>
        intro a1 a2; simp only [List.foldl_cons]
        have hs : ((a1 + a2) % q + (ω1 j c + ω2 j c) % q * φ j c) % q =
            (((a1 + ω1 j c * φ j c) % q) + ((a2 + ω2 j c * φ j c) % q)) % q := by
          rw [mod_add_left, mod_add_right, mod_add_left, ← mod_add_right q (a1 + a2),
              mod_mul_left, mod_add_right, Nat.add_mul]; congr 1; omega
        rw [hs]; exact ih _ _
    have h0 : (0 : Nat) = (0 + 0) % q := (Nat.zero_mod q).symm
    conv => lhs; rw [h0]
    exact hgen _ 0 0
  unfold freqDot
  have hgen2 : ∀ (L : List (Fin r)) (a1 a2 : Nat),
      L.foldl (fun acc j => (acc + vecDot q n (fun c => (ω1 j c + ω2 j c) % q) (φ j)) % q) ((a1 + a2) % q) =
      (L.foldl (fun acc j => (acc + vecDot q n (ω1 j) (φ j)) % q) a1 +
       L.foldl (fun acc j => (acc + vecDot q n (ω2 j) (φ j)) % q) a2) % q := by
    intro L; induction L with
    | nil => intro _ _; rfl
    | cons j js ih =>
      intro a1 a2; simp only [List.foldl_cons, hdot_add j]
      have hs : ((a1 + a2) % q + (vecDot q n (ω1 j) (φ j) + vecDot q n (ω2 j) (φ j)) % q) % q =
          (((a1 + vecDot q n (ω1 j) (φ j)) % q) + ((a2 + vecDot q n (ω2 j) (φ j)) % q)) % q := by
        rw [mod_add_left, mod_add_right, mod_add_left, mod_add_right]; congr 1; omega
      rw [hs]; exact ih _ _
  have h0 : (0 : Nat) = (0 + 0) % q := (Nat.zero_mod q).symm
  conv => lhs; rw [h0]
  exact hgen2 _ 0 0

/-- Helper: `foldl (fun acc x => (acc + f x) % q)` equals `(List.map f L).sum % q`. -/
theorem foldl_add_mod_eq_sum_mod {α : Type} (q : Nat) (L : List α) (f : α → Nat) (a : Nat) :
    L.foldl (fun acc x => (acc + f x) % q) (a % q) = (a + (L.map f).sum) % q := by
  induction L generalizing a with
  | nil => simp [Nat.add_zero]
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [mod_add_left, ih (a + f x), Nat.add_assoc]

theorem foldl_add_mod_zero_eq_sum_mod {α : Type} (q : Nat) (L : List α) (f : α → Nat) :
    L.foldl (fun acc x => (acc + f x) % q) 0 % q = (L.map f).sum % q := by
  have h := foldl_add_mod_eq_sum_mod q L f 0
  rw [Nat.zero_mod, Nat.zero_add] at h
  rw [h, Nat.mod_mod]

/-- Adjoint identity: `⟨applySlotMap ms ω, φ⟩ ≡ ⟨ω, dualSlotMap ms φ⟩ (mod q)`. -/
theorem freqDot_applySlotMap {q r n : Nat} (hq : 0 < q)
    (ms : List (SignedSlot r)) (ω φ : Fin r → Fin n → Nat) :
    freqDot q r n (applySlotMap q r n ms ω) φ % q =
      freqDot q r n ω (dualSlotMap q r n ms φ) % q := by
  have hfd_sum : ∀ (u v : Fin r → Fin n → Nat),
      freqDot q r n u v % q =
      ((List.finRange r).map (fun j => ((List.finRange n).map (fun c => u j c * v j c)).sum)).sum % q := by
    intro u v
    unfold freqDot vecDot
    rw [foldl_add_mod_zero_eq_sum_mod]
    have hsum_mod : ∀ (L : List (Fin r)) (f g : Fin r → Nat),
        (∀ x ∈ L, f x % q = g x % q) → (L.map f).sum % q = (L.map g).sum % q := by
      intro L f g hfg; induction L with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [Nat.add_mod, hfg x (List.mem_cons_self ..), ih (fun y hy => hfg y (List.mem_cons_of_mem x hy)), ← Nat.add_mod]
    apply hsum_mod; intro j _
    exact foldl_add_mod_zero_eq_sum_mod q (List.finRange n) (fun c => u j c * v j c)
  rw [hfd_sum, hfd_sum]
  have hsum_swap : ∀ {α β : Type} (A : List α) (B : List β) (f : α → β → Nat),
      (A.map (fun a => (B.map (fun b => f a b)).sum)).sum =
      (B.map (fun b => (A.map (fun a => f a b)).sum)).sum := by
    intro α β A B f; induction A with
    | nil =>
      have h0 : ∀ L : List β, (L.map (fun _ => 0)).sum = 0 := by
        intro L; induction L with | nil => rfl | cons _ _ ih => simp [ih]
      simp [h0]
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      have hadd : ∀ (L : List β) (g1 g2 : β → Nat),
          (L.map (fun b => g1 b + g2 b)).sum = (L.map g1).sum + (L.map g2).sum := by
        intro L g1 g2; induction L with | nil => simp | cons _ _ ihL => simp [ihL]; omega
      rw [hadd]
  have hsum_mod_eq : ∀ {α : Type} (L : List α) (f g : α → Nat),
      (∀ x ∈ L, f x % q = g x % q) → (L.map f).sum % q = (L.map g).sum % q := by
    intro _ L f g hfg; induction L with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [Nat.add_mod, hfg x (List.mem_cons_self ..), ih (fun y hy => hfg y (List.mem_cons_of_mem x hy)), ← Nat.add_mod]
  rw [hsum_swap (List.finRange r) (List.finRange n), hsum_swap (List.finRange r) (List.finRange n)]
  apply hsum_mod_eq; intro c _
  -- Now compare two sums over `Fin r` for fixed `c`!
  let term (j i : Fin r) : Nat :=
    match ms.getD j.val SignedSlot.zero with
    | SignedSlot.zero => 0
    | SignedSlot.pos i' => if i' = i then ω i c * φ j c else 0
    | SignedSlot.neg i' => if i' = i then ω i c * ((q - 1) * φ j c) else 0
  have hLHS_j : ∀ j ∈ List.finRange r,
      (applySlotMap q r n ms ω j c * φ j c) % q =
      ((List.finRange r).map (fun i => term j i)).sum % q := by
    intro j _
    unfold applySlotMap term
    have hdelta : ∀ (i0 : Fin r) (v : Fin r → Nat),
        ((List.finRange r).map (fun i => if i0 = i then v i else 0)).sum = v i0 := by
      intro i0 v
      have hgen : ∀ (L : List (Fin r)), L.Nodup →
          (L.map (fun i => if i0 = i then v i else 0)).sum = if i0 ∈ L then v i0 else 0 := by
        intro L; induction L with
        | nil => intro _; rfl
        | cons x xs ih =>
          intro hnod; rw [List.nodup_cons] at hnod
          simp only [List.map_cons, List.sum_cons, ih hnod.2]
          by_cases hx : i0 = x
          · subst hx; simp [hnod.1]
          · simp [hx]
      rw [hgen (List.finRange r) (List.nodup_finRange r)]; simp [List.mem_finRange]
    cases hslot : ms.getD j.val SignedSlot.zero with
    | zero =>
      have h0 : ((List.finRange r).map (fun _ => 0)).sum = 0 := by
        induction (List.finRange r) with | nil => rfl | cons _ _ ih => simp [ih]
      simp [h0]
    | pos i0 =>
      rw [hdelta i0 (fun i => ω i c * φ j c), mod_mul_left]
    | neg i0 =>
      rw [hdelta i0 (fun i => ω i c * ((q - 1) * φ j c))]
      rw [mod_mul_left]
      have hlt : ω i0 c % q < q := Nat.mod_lt _ hq
      have hneg : ((q - 1) * (ω i0 c % q)) % q = (q - ω i0 c % q) % q := by
        by_cases hz : ω i0 c % q = 0
        · rw [hz, Nat.mul_zero, Nat.sub_zero, Nat.mod_self, Nat.zero_mod]
        · have hsp : (q - 1) * (ω i0 c % q) = (q - ω i0 c % q) + q * (ω i0 c % q - 1) := by
            have h1 : (q - 1) * (ω i0 c % q) + ω i0 c % q = q * (ω i0 c % q) := by
              have hq1 : (q - 1) + 1 = q := by omega
              calc (q - 1) * (ω i0 c % q) + ω i0 c % q
                  = (q - 1) * (ω i0 c % q) + 1 * (ω i0 c % q) := by rw [Nat.one_mul]
                _ = ((q - 1) + 1) * (ω i0 c % q) := (Nat.add_mul ..).symm
                _ = q * (ω i0 c % q) := by rw [hq1]
            have h2 : q * (ω i0 c % q - 1) + q = q * (ω i0 c % q) := by
              rw [← Nat.mul_succ]; congr 1; omega
            omega
          rw [hsp, Nat.add_mul_mod_self_left]
      rw [← mod_mul_left q (q - ω i0 c % q), ← hneg, mod_mul_left,
          Nat.mul_comm (q - 1) (ω i0 c % q), Nat.mul_assoc, mod_mul_left]
  have hRHS_i : ∀ i ∈ List.finRange r,
      (ω i c * dualSlotMap q r n ms φ i c) % q =
      ((List.finRange r).map (fun j => term j i)).sum % q := by
    intro i _
    unfold dualSlotMap term
    rw [← mod_mul_right, foldl_add_mod_zero_eq_sum_mod, mod_mul_right]
    have hmul_sum : ∀ (L : List (Fin r)) (f : Fin r → Nat),
        ω i c * (L.map f).sum = (L.map (fun j => ω i c * f j)).sum := by
      intro L f; induction L with | nil => simp | cons _ _ ih => simp [Nat.mul_add, ih]
    rw [hmul_sum]
    congr 1; congr 1
    apply List.map_congr_left; intro j _
    cases ms.getD j.val SignedSlot.zero with
    | zero => simp
    | pos i' => by_cases h : i' = i <;> simp [h]
    | neg i' => by_cases h : i' = i <;> simp [h]
  rw [hsum_mod_eq _ _ _ hLHS_j, hsum_mod_eq _ _ _ hRHS_i, hsum_swap]

/-- Character average of a single `shiftKernel` maps every character to `0` or another character,
    with scalar coefficient `coeff` independent of `x`! -/
theorem shiftKernel_char_action {q r n : Nat} (hq : 3 ≤ q)
    (ms : List (SignedSlot r)) (B : List (Fin r → Nat)) (φ : Fin r → Fin n → Nat) :
    ∃ coeff : Rat, ∀ x : List Nat,
      sumC (tuplesMod q (r * n)) (fun y => C.ofRat (shiftKernel q r n ms B x y) *
          primRoot q (freqDot q r n (freqAt r n y) φ)) =
        C.ofRat coeff * primRoot q (freqDot q r n (freqAt r n x) (dualSlotMap q r n ms φ)) := by
  have hq_pos : 0 < q := by omega
  have hfactor : ∀ (L : List (Fin r → Nat)),
      ∃ cL : Rat, ∀ (ω0 : Fin r → Fin n → Nat),
        sumC (gTuples q n L.length) (fun ηs => primRoot q (freqDot q r n (gLinShift q r n ω0 L ηs) φ)) =
        C.ofRat cL * primRoot q (freqDot q r n ω0 φ) := by
    intro L; induction L with
    | nil =>
      refine ⟨1, fun ω0 => ?_⟩
      simp only [List.length_nil, gTuples, sumC, C.add_zero]
      have h0 : C.ofRat 1 = 1 := rfl
      rw [h0, C.one_mul]
      congr 1
      apply freqDot_congr_mod _ (fun _ _ => rfl)
      intro j c; simp [gLinShift, vecLinComb, vecZero]
    | cons b bs ih =>
      obtain ⟨cbs, hcbs⟩ := ih
      have hflatC : ∀ {α β : Type} (A : List α) (f : α → List β) (g : β → C),
          sumC (A.flatMap f) g = sumC A (fun a => sumC (f a) g) := by
        intro α β A f g; induction A with
        | nil => rfl
        | cons a as iha =>
          have happ : ∀ (X Y : List β), sumC (X ++ Y) g = sumC X g + sumC Y g := by
            intro X Y; induction X with | nil => simp [sumC, C.zero_add] | cons _ _ ihX => simp [sumC, ihX, C.add_assoc]
          simp [sumC, happ, iha]
      have hmapC : ∀ {α β : Type} (A : List α) (f : α → β) (g : β → C),
          sumC (A.map f) g = sumC A (fun a => g (f a)) := by
        intro _ _ A f g; induction A with | nil => rfl | cons _ _ iha => simp [sumC, iha]
      let ψb : Fin n → Nat := fun c =>
        (List.finRange r).foldl (fun acc j => (acc + b j * φ j c) % q) 0
      have hsplit : ∀ (ω0 : Fin r → Fin n → Nat) (g : List Nat) (rest : List (List Nat)),
          primRoot q (freqDot q r n (gLinShift q r n ω0 (b :: bs) (g :: rest)) φ) =
          chiG q n ψb (gAt n g) * primRoot q (freqDot q r n (gLinShift q r n ω0 bs rest) φ) := by
        intro ω0 g rest
        unfold chiG; rw [← primRoot_add]
        rw [← primRoot_mod hq_pos, ← primRoot_mod hq_pos (vecDot q n ψb (gAt n g) + _)]
        congr 1
        have hstep1 : gLinShift q r n ω0 (b :: bs) (g :: rest) =
            fun j c => ((gAt n g c * b j) % q + gLinShift q r n ω0 bs rest j c) % q := by
          funext j c
          simp only [gLinShift, List.map_cons, vecLinComb, vecAdd, vecScale]
          rw [mod_add_right, ← mod_add_right q (ω0 j c), mod_add_left, mod_add_right]
          rw [mod_add_left, mod_add_right]; congr 1; omega
        rw [hstep1, freqDot_add_left, Nat.mod_mod]
        have hb_dot : freqDot q r n (fun j c => (gAt n g c * b j) % q) φ % q = vecDot q n ψb (gAt n g) % q := by
          have hfd_s : freqDot q r n (fun j c => (gAt n g c * b j) % q) φ % q =
              ((List.finRange r).map (fun j => ((List.finRange n).map (fun c => (gAt n g c * b j) % q * φ j c)).sum)).sum % q := by
            unfold freqDot vecDot
            rw [foldl_add_mod_zero_eq_sum_mod]
            have hm : ∀ (A : List (Fin r)) (f1 f2 : Fin r → Nat),
                (∀ j ∈ A, f1 j % q = f2 j % q) → (A.map f1).sum % q = (A.map f2).sum % q := by
              intro A f1 f2 h; induction A with
              | nil => rfl
              | cons a as iha => simp only [List.map_cons, List.sum_cons]; rw [Nat.add_mod, h a (List.mem_cons_self ..), iha (fun y hy => h y (List.mem_cons_of_mem a hy)), ← Nat.add_mod]
            apply hm; intro j _
            exact foldl_add_mod_zero_eq_sum_mod q (List.finRange n) (fun c => (gAt n g c * b j) % q * φ j c)
          rw [hfd_s]
          unfold vecDot
          rw [foldl_add_mod_zero_eq_sum_mod]
          have hswap : ∀ {α β : Type} (A : List α) (B : List β) (f : α → β → Nat),
              (A.map (fun a => (B.map (fun b => f a b)).sum)).sum = (B.map (fun b => (A.map (fun a => f a b)).sum)).sum := by
            intro α β A B f; induction A with
            | nil => have hz : ∀ L : List β, (L.map (fun _ => 0)).sum = 0 := by intro L; induction L with | nil => rfl | cons _ _ ihL => simp [ihL]
                     simp [hz]
            | cons a as ihA =>
              simp only [List.map_cons, List.sum_cons, ihA]
              have ha : ∀ (L : List β) (g1 g2 : β → Nat), (L.map (fun y => g1 y + g2 y)).sum = (L.map g1).sum + (L.map g2).sum := by
                intro L g1 g2; induction L with | nil => simp | cons _ _ ihL => simp [ihL]; omega
              rw [ha]
          rw [hswap]
          have hm : ∀ (A : List (Fin n)) (f1 f2 : Fin n → Nat),
              (∀ c ∈ A, f1 c % q = f2 c % q) → (A.map f1).sum % q = (A.map f2).sum % q := by
            intro A f1 f2 h; induction A with
            | nil => rfl
            | cons a as iha => simp only [List.map_cons, List.sum_cons]; rw [Nat.add_mod, h a (List.mem_cons_self ..), iha (fun y hy => h y (List.mem_cons_of_mem a hy)), ← Nat.add_mod]
          apply hm; intro c _
          unfold ψb
          rw [← mod_mul_left, foldl_add_mod_zero_eq_sum_mod, mod_mul_left]
          have hmul : ∀ (A : List (Fin r)) (f : Fin r → Nat),
              (A.map f).sum * gAt n g c = (A.map (fun j => f j * gAt n g c)).sum := by
            intro A f; induction A with | nil => simp | cons _ _ iha => simp [Nat.add_mul, iha]
          rw [hmul]
          have hm2 : ∀ (A : List (Fin r)) (f1 f2 : Fin r → Nat),
              (∀ j ∈ A, f1 j % q = f2 j % q) → (A.map f1).sum % q = (A.map f2).sum % q := by
            intro A f1 f2 h; induction A with
            | nil => rfl
            | cons a as iha => simp only [List.map_cons, List.sum_cons]; rw [Nat.add_mod, h a (List.mem_cons_self ..), iha (fun y hy => h y (List.mem_cons_of_mem a hy)), ← Nat.add_mod]
          apply hm2; intro j _
          rw [mod_mul_left]; congr 1; ac_rfl
        rw [Nat.add_mod, hb_dot, ← Nat.add_mod]
      by_cases hall : (List.finRange n).all (fun c => decide (ψb c % q = 0)) = true
      · refine ⟨((q ^ n : Nat) : Rat) * cbs, fun ω0 => ?_⟩
        simp only [List.length_cons]
        change sumC ((tuplesMod q n).flatMap (fun g => (gTuples q n bs.length).map (g :: ·))) _ = _
        rw [hflatC]
        have hfac : sumC (tuplesMod q n) (fun g => sumC ((gTuples q n bs.length).map (g :: ·)) (fun ηs =>
              primRoot q (freqDot q r n (gLinShift q r n ω0 (b :: bs) ηs) φ))) =
            sumC (tuplesMod q n) (fun g => chiG q n ψb (gAt n g)) *
            sumC (gTuples q n bs.length) (fun rest => primRoot q (freqDot q r n (gLinShift q r n ω0 bs rest) φ)) := by
          rw [← sumC_mul_right]
          apply sumC_congr; intro g _
          rw [hmapC, ← sumC_mul_left]
          exact sumC_congr (fun rest _ => hsplit ω0 g rest)
        rw [hfac, sumC_chiG_orthog hq_pos n ψb, hcbs ω0]
        simp only [hall, ite_true, ← C.mul_assoc, ← C.ofRat_mul_eq]
      · refine ⟨0, fun ω0 => ?_⟩
        simp only [List.length_cons]
        change sumC ((tuplesMod q n).flatMap (fun g => (gTuples q n bs.length).map (g :: ·))) _ = _
        rw [hflatC]
        have hfac : sumC (tuplesMod q n) (fun g => sumC ((gTuples q n bs.length).map (g :: ·)) (fun ηs =>
              primRoot q (freqDot q r n (gLinShift q r n ω0 (b :: bs) ηs) φ))) =
            sumC (tuplesMod q n) (fun g => chiG q n ψb (gAt n g)) *
            sumC (gTuples q n bs.length) (fun rest => primRoot q (freqDot q r n (gLinShift q r n ω0 bs rest) φ)) := by
          rw [← sumC_mul_right]
          apply sumC_congr; intro g _
          rw [hmapC, ← sumC_mul_left]
          exact sumC_congr (fun rest _ => hsplit ω0 g rest)
        have hf : (List.finRange n).all (fun c => decide (ψb c % q = 0)) = false := Bool.eq_false_iff.mpr hall
        rw [hfac, sumC_chiG_orthog hq_pos n ψb]
        simp only [hf, Bool.false_eq_true, ite_false, C.zero_mul]
        change 0 = 0 * _; rw [C.zero_mul]
  obtain ⟨cB, hcB⟩ := hfactor B
  refine ⟨((((q ^ n) ^ B.length : Nat) : Rat)⁻¹) * cB, fun x => ?_⟩
  have hC_eq : sumC (tuplesMod q (r * n)) (fun y => C.ofRat (shiftKernel q r n ms B x y) *
      primRoot q (freqDot q r n (freqAt r n y) φ)) =
      C.ofRat ((((q ^ n) ^ B.length : Nat) : Rat)⁻¹) *
        sumC (gTuples q n B.length) (fun ηs =>
          primRoot q (freqDot q r n (gLinShift q r n (applySlotMap q r n ms (freqAt r n x)) B ηs) φ)) := by
    let fRe : List Nat → R := fun y => (primRoot q (freqDot q r n (freqAt r n y) φ)).re
    let fIm : List Nat → R := fun y => (primRoot q (freqDot q r n (freqAt r n y) φ)).im
    apply C.ext
    · rw [sumC_re, sumR_congr (fun y _ => C.ofRat_mul_re _ _)]
      change sumR (tuplesMod q (r * n)) (fun y => R.ofRat (shiftKernel q r n ms B x y) * fRe y) = _
      rw [sumR_shiftKernel_eq_gShiftAvg (n := n) hq_pos ms B x fRe]
      rw [C.ofRat_mul_re, sumC_re]; unfold gShiftAvg
      congr 1; apply sumR_congr; intro ηs _
      exact congrArg (fun k => (primRoot q k).re)
        (freqDot_congr_mod (fun j c => by rw [freqAt_freqEnc, Nat.mod_mod]) (fun _ _ => rfl))
    · rw [sumC_im, sumR_congr (fun y _ => C.ofRat_mul_im _ _)]
      change sumR (tuplesMod q (r * n)) (fun y => R.ofRat (shiftKernel q r n ms B x y) * fIm y) = _
      rw [sumR_shiftKernel_eq_gShiftAvg (n := n) hq_pos ms B x fIm]
      rw [C.ofRat_mul_im, sumC_im]; unfold gShiftAvg
      congr 1; apply sumR_congr; intro ηs _
      exact congrArg (fun k => (primRoot q k).im)
        (freqDot_congr_mod (fun j c => by rw [freqAt_freqEnc, Nat.mod_mod]) (fun _ _ => rfl))
  rw [hC_eq, hcB (applySlotMap q r n ms (freqAt r n x)), ← C.mul_assoc, ← C.ofRat_mul_eq]
  congr 1
  rw [← primRoot_mod hq_pos, freqDot_applySlotMap hq_pos ms (freqAt r n x) φ, primRoot_mod hq_pos]

/-- **Exact Character Rationality Theorem (`domMeasure_char_rat`)**:
    Under the dominating measure `μ = domMeasure (tuplesMod q (r*n)) (allShiftKernels q r n)`,
    for EVERY linear functional `φ : Fin r → Fin n → Nat`, the complex character average
    `∑_{w ∈ W} μ(w) * primRoot q (freqDot q r n (freqAt r n w) φ)` is an EXACT RATIONAL NUMBER! -/
theorem domMeasure_char_rat {q r n : Nat} (hq : 3 ≤ q) :
    ∀ (φ : Fin r → Fin n → Nat),
      ∃ qval : Rat,
        sumC (tuplesMod q (r * n))
          (fun w => C.ofRat (domMeasure (tuplesMod q (r * n)) (allShiftKernels q r n) w) *
            primRoot q (freqDot q r n (freqAt r n w) φ)) =
        C.ofRat qval := by
  have hq_pos : 0 < q := by omega
  let W := tuplesMod q (r * n)
  let Ks := allShiftKernels q r n
  let π : List Nat → Rat := fun _ => (W.length : Rat)⁻¹
  let Kavg := avgKernel Ks
  -- Prove by induction on `j` that `∑_{w ∈ W} (iterPush W Kavg π j w) * primRoot q (freqDot w φ)` is rational for ALL `φ`!
  have hiter_rat : ∀ (j : Nat) (φ : Fin r → Fin n → Nat),
      ∃ qval : Rat,
        sumC W (fun w => C.ofRat (iterPush W Kavg π j w) * primRoot q (freqDot q r n (freqAt r n w) φ)) =
        C.ofRat qval := by
    intro j; induction j with
    | zero =>
      intro φ
      -- Base case `π` uniform on `tuplesMod q (r*n)`: express `freqDot (freqAt w) φ` as `vecDot (flatφ) (gAt w)`!
      let flatφList : List Nat := (List.finRange r).flatMap (fun j => (List.finRange n).map (fun c => φ j c))
      have hflat_len : flatφList.length = r * n := by
        unfold flatφList; rw [List.length_flatMap]
        have h1 : (List.finRange r).map (fun j => ((List.finRange n).map (fun c => φ j c)).length) =
            (List.finRange r).map (fun _ => n) := List.map_congr_left (fun _ _ => by simp)
        rw [h1]
        have hc : ∀ (L : List (Fin r)) (k : Nat), (L.map (fun _ => k)).sum = L.length * k := by
          intro L k; induction L with | nil => simp | cons _ _ ih => simp [ih, Nat.add_mul]; omega
        rw [hc, List.length_finRange]
      let ψ : Fin (r * n) → Nat := fun idx => flatφList.getD idx.val 0
      -- Show `freqDot q r n (freqAt r n w) φ % q = vecDot q (r*n) ψ (gAt (r*n) w) % q`!
      have hdot_eq : ∀ w : List Nat,
          freqDot q r n (freqAt r n w) φ % q = vecDot q (r * n) ψ (gAt (r * n) w) % q := by
        intro w
        have h0 : (0 : Nat) = 0 % q := (Nat.zero_mod q).symm
        -- LHS = `(∑_{j < r} ∑_{c < n} w.getD (j*n+c) 0 * φ j c) % q`
        have hL : freqDot q r n (freqAt r n w) φ % q =
            ((List.finRange r).map (fun j => ((List.finRange n).map (fun c => φ j c * w.getD (j.val * n + c.val) 0)).sum)).sum % q := by
          unfold freqDot vecDot freqAt
          rw [foldl_add_mod_zero_eq_sum_mod]
          have hm : ∀ (A : List (Fin r)) (f1 f2 : Fin r → Nat),
              (∀ j ∈ A, f1 j % q = f2 j % q) → (A.map f1).sum % q = (A.map f2).sum % q := by
            intro A f1 f2 h; induction A with
            | nil => rfl
            | cons a as iha => simp only [List.map_cons, List.sum_cons]; rw [Nat.add_mod, h a (List.mem_cons_self ..), iha (fun y hy => h y (List.mem_cons_of_mem a hy)), ← Nat.add_mod]
          apply hm; intro j _
          rw [foldl_add_mod_zero_eq_sum_mod]
          congr 1; congr 1; apply List.map_congr_left; intro c _; exact Nat.mul_comm _ _
        have hR : vecDot q (r * n) ψ (gAt (r * n) w) % q =
            ((List.finRange (r * n)).map (fun idx => flatφList.getD idx.val 0 * w.getD idx.val 0)).sum % q := by
          unfold vecDot ψ gAt
          exact foldl_add_mod_zero_eq_sum_mod q (List.finRange (r * n)) (fun idx => flatφList.getD idx.val 0 * w.getD idx.val 0)
        rw [hL, hR]
        congr 1
        have hsum_flatMap : ∀ (L : List (Fin r)) (F : Fin r → List Nat),
            (L.map (fun j => (F j).sum)).sum = (L.flatMap F).sum := by
          intro L F; induction L with | nil => rfl | cons _ _ ih => simp [List.sum_append, ih]
        rw [hsum_flatMap]
        let L1 := (List.finRange r).flatMap (fun j => (List.finRange n).map (fun c => φ j c * w.getD (j.val * n + c.val) 0))
        let L2 := (List.finRange (r * n)).map (fun idx => flatφList.getD idx.val 0 * w.getD idx.val 0)
        suffices hlists : L1 = L2 by exact congrArg List.sum hlists
        have hL1_len : L1.length = r * n := by
          unfold L1; rw [List.length_flatMap]
          have h1 : (List.finRange r).map (fun j => ((List.finRange n).map (fun c => φ j c * w.getD (j.val * n + c.val) 0)).length) =
              (List.finRange r).map (fun _ => n) := List.map_congr_left (fun _ _ => by simp)
          rw [h1]
          have hc : ∀ (L : List (Fin r)) (k : Nat), (L.map (fun _ => k)).sum = L.length * k := by
            intro L k; induction L with | nil => simp | cons _ _ ih => simp [ih, Nat.add_mul]; omega
          rw [hc, List.length_finRange]
        apply List.ext_getElem
        · rw [hL1_len]; simp [L2]
        · intro t ht1 ht2
          have ht_rn : t < r * n := by rwa [hL1_len] at ht1
          have hn_pos : 0 < n := by
            by_cases hn0 : n = 0
            · subst hn0; simp at ht_rn
            · exact Nat.pos_of_ne_zero hn0
          let a := t / n
          let b := t % n
          have ha : a < r := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ht_rn)
          have hb : b < n := Nat.mod_lt t hn_pos
          have hab : a * n + b = t := by
            have := Nat.div_add_mod t n
            rw [Nat.mul_comm] at this; exact this
          have hflat_get : ∀ (F : Fin r → List Nat) (hFlen : ∀ j, (F j).length = n)
              (u : Nat) (hu : u < ((List.finRange r).flatMap F).length),
                u = a * n + b →
                ((List.finRange r).flatMap F)[u]'hu = (F ⟨a, ha⟩)[b]'(by rw [hFlen]; exact hb) := by
            intro F hFlen u hu heq
            have hgen : ∀ (L : List (Fin r)) (k : Nat) (hk : k < L.length) (v : Nat) (hv : v < (L.flatMap F).length),
                v = k * n + b →
                (L.flatMap F)[v]'hv = (F (L[k]'hk))[b]'(by rw [hFlen]; exact hb) := by
              intro L; induction L with
              | nil => intro k hk; simp at hk
              | cons x xs ihL =>
                intro k hk v hv hv_eq
                cases k with
                | zero =>
                  have hv_b : v = b := by omega
                  simp only [List.flatMap_cons, List.getElem_cons_zero]
                  rw [List.getElem_append_left (by rw [hFlen]; omega)]
                  have hge : ∀ {p1 p2 : Nat} (h1 : p1 < (F x).length) (h2 : p2 < (F x).length), p1 = p2 → (F x)[p1]'h1 = (F x)[p2]'h2 := by
                    rintro p1 _ h1 _ rfl; rfl
                  exact hge _ _ hv_b
                | succ k' =>
                  simp only [List.flatMap_cons, List.getElem_cons_succ]
                  have hv' : v < n + (xs.flatMap F).length := by
                    simpa [List.flatMap_cons, hFlen x] using hv
                  have hge : (F x).length ≤ v := by rw [hFlen x, hv_eq, Nat.add_mul, Nat.one_mul]; omega
                  have hvn : n ≤ v := by rw [← hFlen x]; exact hge
                  rw [List.getElem_append_right hge]
                  exact ihL k' (by simpa using hk) (v - (F x).length) (by rw [hFlen x]; omega) (by rw [hFlen x, hv_eq, Nat.add_mul, Nat.one_mul]; omega)
            have hres := hgen (List.finRange r) a (by simp [ha]) u hu heq
            have hfa : (List.finRange r)[a]'(by simp [ha]) = ⟨a, ha⟩ := Fin.ext (by simp)
            rwa [hfa] at hres
          have hL1_t : L1[t]'ht1 = φ ⟨a, ha⟩ ⟨b, hb⟩ * w.getD t 0 := by
            unfold L1
            rw [hflat_get (fun j => (List.finRange n).map (fun c => φ j c * w.getD (j.val * n + c.val) 0))
                  (fun _ => by simp) t ht1 hab.symm]
            simp only [List.getElem_map]
            have hfb : (List.finRange n)[b]'(by simp [hb]) = ⟨b, hb⟩ := Fin.ext (by simp)
            rw [hfb, hab]
          have hflat_t : flatφList.getD t 0 = φ ⟨a, ha⟩ ⟨b, hb⟩ := by
            rw [list_getD_eq_getElem _ _ _ (by rw [hflat_len]; exact ht_rn)]
            unfold flatφList
            rw [hflat_get (fun j => (List.finRange n).map (fun c => φ j c)) (fun _ => by simp) t (by rw [hflat_len]; exact ht_rn) hab.symm]
            simp only [List.getElem_map]
            have hfb : (List.finRange n)[b]'(by simp [hb]) = ⟨b, hb⟩ := Fin.ext (by simp)
            rw [hfb]
          have hL2_t : L2[t]'ht2 = flatφList.getD t 0 * w.getD t 0 := by
            simp only [L2, List.getElem_map]
            have hft : ((List.finRange (r * n))[t]'(by simp [ht_rn])).val = t := by simp
            rw [hft]
          rw [hL1_t, hL2_t, hflat_t]
      -- Now evaluate `sumC W (fun w => C.ofRat π(w) * chiG q (r*n) ψ (gAt w))` using `sumC_chiG_orthog`!
      have hsum_eq : sumC W (fun w => C.ofRat (iterPush W Kavg π 0 w) * primRoot q (freqDot q r n (freqAt r n w) φ)) =
          C.ofRat ((W.length : Rat)⁻¹) * sumC W (fun w => chiG q (r * n) ψ (gAt (r * n) w)) := by
        rw [← sumC_mul_left]
        apply sumC_congr; intro w _
        congr 1
        unfold chiG
        rw [← primRoot_mod hq_pos, hdot_eq w, primRoot_mod hq_pos]
      rw [hsum_eq, sumC_chiG_orthog hq_pos (r * n) ψ]
      by_cases hall : (List.finRange (r * n)).all (fun c => decide (ψ c % q = 0)) = true
      · simp only [hall, ite_true]
        refine ⟨(W.length : Rat)⁻¹ * ((q ^ (r * n) : Nat) : Rat), ?_⟩
        exact (C.ofRat_mul_eq _ _).symm
      · have hf : (List.finRange (r * n)).all (fun c => decide (ψ c % q = 0)) = false := Bool.eq_false_iff.mpr hall
        simp only [hf, Bool.false_eq_true, ite_false, C.mul_zero]
        exact ⟨0, rfl⟩
    | succ j ih =>
      intro φ
      have hexp : sumC W (fun y => C.ofRat (iterPush W Kavg π (j + 1) y) * primRoot q (freqDot q r n (freqAt r n y) φ)) =
          C.ofRat ((Ks.length : Rat)⁻¹) *
          sumC Ks (fun K =>
            sumC W (fun x => C.ofRat (iterPush W Kavg π j x) *
              sumC W (fun y => C.ofRat (K x y) * primRoot q (freqDot q r n (freqAt r n y) φ)))) := by
        have hC_ofRat_sum : ∀ {α : Type} (L : List α) (f : α → Rat),
            C.ofRat (sumRat L f) = sumC L (fun a => C.ofRat (f a)) := by
          intro _ L f; induction L with
          | nil => rfl
          | cons a as iha => simp only [sumRat, sumC, ← iha, C.ofRat_add_eq]
        have h1 : sumC W (fun y => C.ofRat (iterPush W Kavg π (j + 1) y) * primRoot q (freqDot q r n (freqAt r n y) φ)) =
            sumC W (fun y => sumC W (fun x =>
              C.ofRat (iterPush W Kavg π j x) * (C.ofRat (Kavg x y) * primRoot q (freqDot q r n (freqAt r n y) φ)))) := by
          apply sumC_congr; intro y _
          change C.ofRat (sumRat W (fun x => iterPush W Kavg π j x * Kavg x y)) * _ = _
          rw [hC_ofRat_sum, ← sumC_mul_right]
          apply sumC_congr; intro x _; rw [C.ofRat_mul_eq, C.mul_assoc]
        rw [h1, sumC_swap]
        have h2 : sumC W (fun x => sumC W (fun y =>
              C.ofRat (iterPush W Kavg π j x) * (C.ofRat (Kavg x y) * primRoot q (freqDot q r n (freqAt r n y) φ)))) =
            sumC W (fun x => C.ofRat ((Ks.length : Rat)⁻¹) * sumC Ks (fun K =>
              C.ofRat (iterPush W Kavg π j x) * sumC W (fun y => C.ofRat (K x y) * primRoot q (freqDot q r n (freqAt r n y) φ)))) := by
          apply sumC_congr; intro x _
          rw [sumC_mul_left]
          have h3 : sumC W (fun y => C.ofRat (Kavg x y) * primRoot q (freqDot q r n (freqAt r n y) φ)) =
              C.ofRat ((Ks.length : Rat)⁻¹) *
                sumC Ks (fun K => sumC W (fun y => C.ofRat (K x y) * primRoot q (freqDot q r n (freqAt r n y) φ))) := by
            have h4 : sumC W (fun y => C.ofRat (Kavg x y) * primRoot q (freqDot q r n (freqAt r n y) φ)) =
                sumC W (fun y => C.ofRat ((Ks.length : Rat)⁻¹) *
                  sumC Ks (fun K => C.ofRat (K x y) * primRoot q (freqDot q r n (freqAt r n y) φ))) := by
              apply sumC_congr; intro y _
              unfold Kavg avgKernel
              rw [C.ofRat_mul_eq, C.mul_assoc, hC_ofRat_sum, ← sumC_mul_right]
            rw [h4, sumC_mul_left, sumC_swap]
          rw [h3, ← C.mul_assoc, C.mul_comm (C.ofRat (iterPush W Kavg π j x)), C.mul_assoc, sumC_mul_left]
        rw [h2, sumC_mul_left, sumC_swap]
      rw [hexp]
      have hK_rat : ∀ K ∈ Ks, ∃ qK : Rat,
          sumC W (fun x => C.ofRat (iterPush W Kavg π j x) *
            sumC W (fun y => C.ofRat (K x y) * primRoot q (freqDot q r n (freqAt r n y) φ))) = C.ofRat qK := by
        intro K hKm
        simp only [Ks, allShiftKernels, List.mem_flatMap, List.mem_map] at hKm
        obtain ⟨ms, _, B, _, rfl⟩ := hKm
        obtain ⟨coeff, hcoeff⟩ := shiftKernel_char_action hq ms B φ
        obtain ⟨q_ih, hq_ih⟩ := ih (dualSlotMap q r n ms φ)
        refine ⟨coeff * q_ih, ?_⟩
        have hstep : sumC W (fun x => C.ofRat (iterPush W Kavg π j x) *
              sumC W (fun y => C.ofRat (shiftKernel q r n ms B x y) * primRoot q (freqDot q r n (freqAt r n y) φ))) =
            C.ofRat coeff * sumC W (fun x => C.ofRat (iterPush W Kavg π j x) *
              primRoot q (freqDot q r n (freqAt r n x) (dualSlotMap q r n ms φ))) := by
          rw [← sumC_mul_left]
          apply sumC_congr; intro x _
          rw [hcoeff x, ← C.mul_assoc, C.mul_comm (C.ofRat (iterPush W Kavg π j x)), C.mul_assoc]
        rw [hstep, hq_ih, ← C.ofRat_mul_eq]
      have hsum_rat : ∀ (L : List (List Nat → List Nat → Rat)) (F : (List Nat → List Nat → Rat) → C),
          (∀ K ∈ L, ∃ qK : Rat, F K = C.ofRat qK) → ∃ qtot : Rat, sumC L F = C.ofRat qtot := by
        intro L F; induction L with
        | nil => intro _; exact ⟨0, rfl⟩
        | cons K Ks' ihL =>
          intro hL
          obtain ⟨q1, hq1⟩ := hL K (List.mem_cons_self ..)
          obtain ⟨q2, hq2⟩ := ihL (fun K' hK' => hL K' (List.mem_cons_of_mem K hK'))
          refine ⟨q1 + q2, ?_⟩
          simp only [sumC, hq1, hq2, ← C.ofRat_add_eq]
      obtain ⟨qtot, hqtot⟩ := hsum_rat Ks _ hK_rat
      refine ⟨(Ks.length : Rat)⁻¹ * qtot, ?_⟩
      rw [hqtot, ← C.ofRat_mul_eq]
  -- Combine over `j ∈ List.range (W.length + 1)` using `domMeasure`!
  intro φ
  have hC_ofRat_sum : ∀ {α : Type} (L : List α) (f : α → Rat),
      C.ofRat (sumRat L f) = sumC L (fun a => C.ofRat (f a)) := by
    intro _ L f; induction L with
    | nil => rfl
    | cons a as iha => simp only [sumRat, sumC, ← iha, C.ofRat_add_eq]
  have hdom_exp : sumC W (fun w => C.ofRat (domMeasure W Ks w) * primRoot q (freqDot q r n (freqAt r n w) φ)) =
      C.ofRat ((domNorm W.length)⁻¹) *
        sumC (List.range (W.length + 1)) (fun j =>
          C.ofRat (invTwoPow j) * sumC W (fun w => C.ofRat (iterPush W Kavg π j w) * primRoot q (freqDot q r n (freqAt r n w) φ))) := by
    have h1 : sumC W (fun w => C.ofRat (domMeasure W Ks w) * primRoot q (freqDot q r n (freqAt r n w) φ)) =
        C.ofRat ((domNorm W.length)⁻¹) *
          sumC W (fun w => sumC (List.range (W.length + 1)) (fun j =>
            C.ofRat (invTwoPow j) * (C.ofRat (iterPush W Kavg π j w) * primRoot q (freqDot q r n (freqAt r n w) φ)))) := by
      rw [← sumC_mul_left]
      apply sumC_congr; intro w _
      unfold domMeasure domUnnorm
      rw [C.ofRat_mul_eq, C.mul_assoc]
      congr 1
      rw [hC_ofRat_sum, ← sumC_mul_right]
      apply sumC_congr; intro j _
      rw [C.ofRat_mul_eq, C.mul_assoc]
    rw [h1, sumC_swap]
    congr 1; apply sumC_congr; intro j _; rw [sumC_mul_left]
  rw [hdom_exp]
  have hsum_j : ∀ (L : List Nat), ∃ qL : Rat,
      sumC L (fun j => C.ofRat (invTwoPow j) * sumC W (fun w => C.ofRat (iterPush W Kavg π j w) * primRoot q (freqDot q r n (freqAt r n w) φ))) =
      C.ofRat qL := by
    intro L; induction L with
    | nil => exact ⟨0, rfl⟩
    | cons j js ihL =>
      obtain ⟨qj, hqj⟩ := hiter_rat j φ
      obtain ⟨qrest, hqrest⟩ := ihL
      refine ⟨invTwoPow j * qj + qrest, ?_⟩
      simp only [sumC, hqj, hqrest, ← C.ofRat_mul_eq, ← C.ofRat_add_eq]
  obtain ⟨qL, hqL⟩ := hsum_j (List.range (W.length + 1))
  refine ⟨(domNorm W.length)⁻¹ * qL, ?_⟩
  rw [hqL, ← C.ofRat_mul_eq]

end AllOrderLasserre

