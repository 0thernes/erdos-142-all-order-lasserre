-- SPDX-License-Identifier: Apache-2.0
module

public import AllOrderLasserre.TrigRoot

/-!
# Bisection Root `π/2`, Primitive `q`-th Roots of Unity, and Character Orthogonality

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, Lean 4.35.0 (`Std` only).

Proves:
1. Alternating-series bounds for `cos` and `sin` on `[0, 2]`:
   `cos 1 ≥ 1/2`, `cos 2 ≤ -1/3`, and `sin x ≥ x - x^3/6 > 0` for `x ∈ (0, 2]`.
2. Lipschitz continuity of `cos`: `|cos x - cos y| ≤ 4 b` whenever `|x - y| ≤ b ≤ 1`.
3. Rational bisection root `halfPi ∈ [1, 2]` with `cos halfPi = 0`, `sin halfPi = 1`,
   `expI halfPi = C.I`, and `expI (4 * halfPi) = 1`.
4. Primitive `q`-th roots of unity `primRoot q k = expI ((k / q) * 4 * halfPi)` for all `q ≥ 3`
   and exact character orthogonality over `Z / q Z`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace AllOrderLasserre

/-! ## Section 1. Explicit Even/Odd Formula for `expISum` -/

theorem R.ofRat_neg_one : R.ofRat (-1) = -1 := by
  rw [R.ofRat_neg, R.ofRat_one]

private theorem I_pow_two_mul (k : Nat) :
    C.I ^ (2 * k) = C.ofRat ((-1 : Rat) ^ k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hstep : 2 * (k + 1) = (2 * k) + 2 := by omega
    rw [hstep, C.pow_succ, C.pow_succ, ih, Rat.pow_succ]
    have hI2 : C.I * C.I = C.ofRat (-1) := by
      apply C.ext
      · change 0 * 0 - 1 * 1 = R.ofRat (-1)
        rw [R.zero_mul, R.one_mul, R.sub_eq_add_neg, R.zero_add]; rfl
      · change 0 * 1 + 1 * 0 = 0
        rw [R.zero_mul, R.mul_zero, R.add_zero]
    rw [C.mul_assoc, hI2, ← C.ofRat_mul_ofRat]

private theorem I_pow_two_mul_add_one (k : Nat) :
    C.I ^ (2 * k + 1) = C.ofRat ((-1 : Rat) ^ k) * C.I := by
  rw [C.pow_succ, I_pow_two_mul]

theorem expITerm_even (x : R) (k : Nat) :
    (expITerm x (2 * k)).re = R.ofRat ((-1 : Rat) ^ k / (fact (2 * k) : Rat)) * x ^ (2 * k) ∧
    (expITerm x (2 * k)).im = 0 := by
  unfold expITerm
  rw [C.mul_pow, I_pow_two_mul, C.ofR_pow, ← C.mul_assoc, ← C.ofRat_mul_ofRat]
  have hrat : ((1 : Rat) / (fact (2 * k) : Rat)) * (-1 : Rat) ^ k =
      (-1 : Rat) ^ k / (fact (2 * k) : Rat) := by grind
  rw [hrat, C.ofRat_mul_C]
  exact ⟨rfl, R.mul_zero _⟩

theorem expITerm_odd (x : R) (k : Nat) :
    (expITerm x (2 * k + 1)).re = 0 ∧
    (expITerm x (2 * k + 1)).im = R.ofRat ((-1 : Rat) ^ k / (fact (2 * k + 1) : Rat)) * x ^ (2 * k + 1) := by
  unfold expITerm
  rw [C.mul_pow, I_pow_two_mul_add_one, C.ofR_pow]
  have h1 : C.ofRat ((1 : Rat) / (fact (2 * k + 1) : Rat)) * (C.ofRat ((-1 : Rat) ^ k) * C.I * C.ofR (x ^ (2 * k + 1))) =
      C.ofRat ((-1 : Rat) ^ k / (fact (2 * k + 1) : Rat)) * (C.I * C.ofR (x ^ (2 * k + 1))) := by
    rw [C.mul_assoc (C.ofRat ((-1 : Rat) ^ k)) C.I _, ← C.mul_assoc, ← C.ofRat_mul_ofRat]
    congr 2; grind
  rw [h1, C.ofRat_mul_C]
  constructor
  · change R.ofRat _ * (0 * x ^ (2 * k + 1) - 1 * 0) = 0
    rw [R.zero_mul, R.mul_zero, R.sub_self, R.mul_zero]
  · change R.ofRat _ * (0 * 0 + 1 * x ^ (2 * k + 1)) = _
    rw [R.zero_mul, R.one_mul, R.zero_add]

theorem expISum_two_mul (x : R) (M : Nat) :
    (expISum x (2 * M)).re =
      sumR (List.range M) (fun k => R.ofRat ((-1 : Rat) ^ k / (fact (2 * k) : Rat)) * x ^ (2 * k)) ∧
    (expISum x (2 * M)).im =
      sumR (List.range M) (fun k => R.ofRat ((-1 : Rat) ^ k / (fact (2 * k + 1) : Rat)) * x ^ (2 * k + 1)) := by
  induction M with
  | zero => exact ⟨rfl, rfl⟩
  | succ M ih =>
    have hstep : 2 * (M + 1) = (2 * M + 1) + 1 := by omega
    unfold expISum at ih ⊢
    rw [hstep, sumC_range_succ (2 * M + 1), sumC_range_succ (2 * M)]
    have hsumR_succ : ∀ (N : Nat) (f : Nat → R),
        sumR (List.range (N + 1)) f = sumR (List.range N) f + f N := by
      intro N f; rw [List.range_succ, sumR_append]; simp [sumR, R.add_zero]
    rw [hsumR_succ M, hsumR_succ M]
    have hev := expITerm_even x M
    have hod := expITerm_odd x M
    constructor
    · change (sumC (List.range (2 * M)) (expITerm x)).re + (expITerm x (2 * M)).re + (expITerm x (2 * M + 1)).re = _
      rw [ih.1, hev.1, hod.1, R.add_zero]
    · change (sumC (List.range (2 * M)) (expITerm x)).im + (expITerm x (2 * M)).im + (expITerm x (2 * M + 1)).im = _
      rw [ih.2, hev.2, hod.2, R.add_zero]

/-! ## Section 2. Alternating-Series Pairwise Sign Bounds on `[0, 2]` -/

/-- For `0 ≤ x ≤ 2` and `m ≥ 1`, consecutive even terms decrease: `x^{2m+2}/(2m+2)! ≤ x^{2m}/(2m)!`. -/
private theorem even_term_decr {x : R} (hx0 : 0 ≤ x) (hx2 : x ≤ R.ofRat 2) (m : Nat) (hm : 1 ≤ m) :
    R.ofRat ((1 : Rat) / (fact (2 * m + 2) : Rat)) * x ^ (2 * m + 2) ≤
      R.ofRat ((1 : Rat) / (fact (2 * m) : Rat)) * x ^ (2 * m) := by
  have hxsq : x * x ≤ R.ofRat 4 := by
    have h4 : R.ofRat 4 = R.ofRat 2 * R.ofRat 2 := by rw [← R.ofRat_mul]; congr 1; grind
    rw [h4]
    calc x * x ≤ R.ofRat 2 * x := R.mul_le_mul_of_nonneg_right hx2 hx0
      _ ≤ R.ofRat 2 * R.ofRat 2 := R.mul_le_mul_of_nonneg_left hx2 ((R.ofRat_le_iff 0 2).mpr (by grind))
  have hfact : fact (2 * m + 2) = (2 * m + 2) * ((2 * m + 1) * fact (2 * m)) := rfl
  have hge4 : (4 : Nat) ≤ (2 * m + 2) * (2 * m + 1) := by
    have h1 : 4 ≤ 2 * m + 2 := by omega
    have h2 : 1 ≤ 2 * m + 1 := by omega
    calc 4 = 4 * 1 := by omega
      _ ≤ (2 * m + 2) * (2 * m + 1) := Nat.mul_le_mul h1 h2
  have hrat : ((1 : Rat) / (fact (2 * m + 2) : Rat)) * 4 ≤ (1 : Rat) / (fact (2 * m) : Rat) := by
    rw [hfact, Rat.natCast_mul, Rat.natCast_mul]
    have hp1 : (0 : Rat) < ((2 * m + 2 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos _)
    have hp2 : (0 : Rat) < ((2 * m + 1 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos _)
    have hp3 : (0 : Rat) < (fact (2 * m) : Rat) := rat_natCast_pos (fact_pos _)
    have hne1 := Rat.ne_of_gt hp1
    have hne2 := Rat.ne_of_gt hp2
    have hne3 := Rat.ne_of_gt hp3
    have hne12 : ((2 * m + 2 : Nat) : Rat) * ((2 * m + 1 : Nat) : Rat) ≠ 0 := by intro h; exact hne1 (by grind)
    have hle : (4 : Rat) ≤ ((2 * m + 2 : Nat) : Rat) * ((2 * m + 1 : Nat) : Rat) := by
      have h' := rat_natCast_le.mpr hge4
      simpa [Rat.natCast_mul] using h'
    rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul, ← Rat.mul_assoc, rat_mul_inv hne12 hne3]
    have hm1 := Rat.mul_le_mul_of_nonneg_left hle (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos hp1 hp2)))
    rw [Rat.inv_mul_cancel _ hne12] at hm1
    have hm2 := Rat.mul_le_mul_of_nonneg_left hm1 (Rat.le_of_lt (Rat.inv_pos.mpr hp3))
    rw [Rat.mul_one] at hm2
    grind
  have hxp : 0 ≤ x ^ (2 * m) := R.pow_nonneg hx0 (2 * m)
  have hinv_nn : (0 : R) ≤ R.ofRat ((1 : Rat) / (fact (2 * m + 2) : Rat)) :=
    (R.ofRat_le_iff 0 _).mpr (Rat.le_of_lt (rat_div_pos (by decide) (rat_natCast_pos (fact_pos _))))
  have hpow_step : x ^ (2 * m + 2) = x ^ (2 * m) * (x * x) := by
    rw [R.pow_succ, R.pow_succ, R.mul_assoc]
  rw [hpow_step]
  calc R.ofRat ((1 : Rat) / (fact (2 * m + 2) : Rat)) * (x ^ (2 * m) * (x * x))
      ≤ R.ofRat ((1 : Rat) / (fact (2 * m + 2) : Rat)) * (x ^ (2 * m) * R.ofRat 4) :=
        R.mul_le_mul_of_nonneg_left (R.mul_le_mul_of_nonneg_left hxsq hxp) hinv_nn
    _ = (R.ofRat ((1 : Rat) / (fact (2 * m + 2) : Rat)) * R.ofRat 4) * x ^ (2 * m) := by
        rw [R.mul_comm (x ^ (2 * m)) (R.ofRat 4), ← R.mul_assoc]
    _ ≤ R.ofRat ((1 : Rat) / (fact (2 * m) : Rat)) * x ^ (2 * m) := by
        rw [← R.ofRat_mul]
        exact R.mul_le_mul_of_nonneg_right ((R.ofRat_le_iff _ _).mpr hrat) hxp

/-- For `0 ≤ x ≤ 2` and any `m`, consecutive odd terms decrease: `x^{2m+3}/(2m+3)! ≤ x^{2m+1}/(2m+1)!`. -/
private theorem odd_term_decr {x : R} (hx0 : 0 ≤ x) (hx2 : x ≤ R.ofRat 2) (m : Nat) :
    R.ofRat ((1 : Rat) / (fact (2 * m + 3) : Rat)) * x ^ (2 * m + 3) ≤
      R.ofRat ((1 : Rat) / (fact (2 * m + 1) : Rat)) * x ^ (2 * m + 1) := by
  have hxsq : x * x ≤ R.ofRat 4 := by
    have h4 : R.ofRat 4 = R.ofRat 2 * R.ofRat 2 := by rw [← R.ofRat_mul]; congr 1; grind
    rw [h4]
    calc x * x ≤ R.ofRat 2 * x := R.mul_le_mul_of_nonneg_right hx2 hx0
      _ ≤ R.ofRat 2 * R.ofRat 2 := R.mul_le_mul_of_nonneg_left hx2 ((R.ofRat_le_iff 0 2).mpr (by grind))
  have hfact : fact (2 * m + 3) = (2 * m + 3) * ((2 * m + 2) * fact (2 * m + 1)) := rfl
  have hge4 : (4 : Nat) ≤ (2 * m + 3) * (2 * m + 2) := by
    have h1 : 3 ≤ 2 * m + 3 := by omega
    have h2 : 2 ≤ 2 * m + 2 := by omega
    have := Nat.mul_le_mul h1 h2; omega
  have hrat : ((1 : Rat) / (fact (2 * m + 3) : Rat)) * 4 ≤ (1 : Rat) / (fact (2 * m + 1) : Rat) := by
    rw [hfact, Rat.natCast_mul, Rat.natCast_mul]
    have hp1 : (0 : Rat) < ((2 * m + 3 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos _)
    have hp2 : (0 : Rat) < ((2 * m + 2 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos _)
    have hp3 : (0 : Rat) < (fact (2 * m + 1) : Rat) := rat_natCast_pos (fact_pos _)
    have hne1 := Rat.ne_of_gt hp1
    have hne2 := Rat.ne_of_gt hp2
    have hne3 := Rat.ne_of_gt hp3
    have hne12 : ((2 * m + 3 : Nat) : Rat) * ((2 * m + 2 : Nat) : Rat) ≠ 0 := by intro h; exact hne1 (by grind)
    have hle : (4 : Rat) ≤ ((2 * m + 3 : Nat) : Rat) * ((2 * m + 2 : Nat) : Rat) := by
      have h' := rat_natCast_le.mpr hge4
      simpa [Rat.natCast_mul] using h'
    rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul, ← Rat.mul_assoc, rat_mul_inv hne12 hne3]
    have hm1 := Rat.mul_le_mul_of_nonneg_left hle (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos hp1 hp2)))
    rw [Rat.inv_mul_cancel _ hne12] at hm1
    have hm2 := Rat.mul_le_mul_of_nonneg_left hm1 (Rat.le_of_lt (Rat.inv_pos.mpr hp3))
    rw [Rat.mul_one] at hm2
    grind
  have hxp : 0 ≤ x ^ (2 * m + 1) := R.pow_nonneg hx0 (2 * m + 1)
  have hinv_nn : (0 : R) ≤ R.ofRat ((1 : Rat) / (fact (2 * m + 3) : Rat)) :=
    (R.ofRat_le_iff 0 _).mpr (Rat.le_of_lt (rat_div_pos (by decide) (rat_natCast_pos (fact_pos _))))
  have hpow_step : x ^ (2 * m + 3) = x ^ (2 * m + 1) * (x * x) := by
    rw [R.pow_succ, R.pow_succ, R.mul_assoc]
  rw [hpow_step]
  calc R.ofRat ((1 : Rat) / (fact (2 * m + 3) : Rat)) * (x ^ (2 * m + 1) * (x * x))
      ≤ R.ofRat ((1 : Rat) / (fact (2 * m + 3) : Rat)) * (x ^ (2 * m + 1) * R.ofRat 4) :=
        R.mul_le_mul_of_nonneg_left (R.mul_le_mul_of_nonneg_left hxsq hxp) hinv_nn
    _ = (R.ofRat ((1 : Rat) / (fact (2 * m + 3) : Rat)) * R.ofRat 4) * x ^ (2 * m + 1) := by
        rw [R.mul_comm (x ^ (2 * m + 1)) (R.ofRat 4), ← R.mul_assoc]
    _ ≤ R.ofRat ((1 : Rat) / (fact (2 * m + 1) : Rat)) * x ^ (2 * m + 1) := by
        rw [← R.ofRat_mul]
        exact R.mul_le_mul_of_nonneg_right ((R.ofRat_le_iff _ _).mpr hrat) hxp

private theorem alt_tail_nonneg (a : Nat → R) (hdecr : ∀ k, a (2 * k + 1) ≤ a (2 * k)) (K : Nat) :
    0 ≤ sumR (List.range (2 * K)) (fun k => R.ofRat ((-1 : Rat) ^ k) * a k) := by
  induction K with
  | zero => exact R.le_refl 0
  | succ K ih =>
    have hstep : 2 * (K + 1) = (2 * K + 1) + 1 := by omega
    have hsum_succ : ∀ (N : Nat) (f : Nat → R),
        sumR (List.range (N + 1)) f = sumR (List.range N) f + f N := by
      intro N f; rw [List.range_succ, sumR_append]; simp [sumR, R.add_zero]
    rw [hstep, hsum_succ (2 * K + 1), hsum_succ (2 * K), R.add_assoc]
    have hpow_even : (-1 : Rat) ^ (2 * K) = 1 := by
      clear hdecr ih hstep hsum_succ
      induction K with
      | zero => simp [Rat.pow_zero]
      | succ k ihk =>
        have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        rw [h1, Rat.pow_succ, Rat.pow_succ, ihk]; grind
    have hpow_odd : (-1 : Rat) ^ (2 * K + 1) = -1 := by
      rw [Rat.pow_succ, hpow_even]; grind
    rw [hpow_even, hpow_odd, R.ofRat_one, R.one_mul, R.ofRat_neg_one, R.neg_mul, R.one_mul]
    have hpair : 0 ≤ a (2 * K) + -(a (2 * K + 1)) :=
      (R.le_iff_sub_nonneg _ _).mp (hdecr K)
    have htot := R.add_le_add ih hpair
    rwa [R.add_zero] at htot

private theorem alt_tail_nonpos (a : Nat → R) (hdecr : ∀ k, a (2 * k + 1) ≤ a (2 * k)) (K : Nat) :
    sumR (List.range (2 * K)) (fun k => R.ofRat ((-1 : Rat) ^ (k + 1)) * a k) ≤ 0 := by
  have h1 := alt_tail_nonneg a hdecr K
  have hneg := R.neg_le_neg h1
  rw [R.neg_zero] at hneg
  have heq : -(sumR (List.range (2 * K)) (fun k => R.ofRat ((-1 : Rat) ^ k) * a k)) =
      sumR (List.range (2 * K)) (fun k => R.ofRat ((-1 : Rat) ^ (k + 1)) * a k) := by
    have hmul : ∀ (L : List Nat) (f : Nat → R), -(sumR L f) = sumR L (fun k => -(f k)) := by
      intro L f; induction L with
      | nil => exact R.neg_zero
      | cons x xs ih => simp only [sumR, R.neg_add, ih]
    rw [hmul]
    apply sumR_congr; intro k _
    rw [Rat.pow_succ, R.ofRat_mul, ← R.neg_mul]
    congr 1
    rw [← R.ofRat_neg, ← R.ofRat_mul]; congr 1; grind
  rwa [heq] at hneg

/-- `sin x ≥ x - x^3 / 6` for `0 ≤ x ≤ 2`, hence `sin x > 0` on `(0, 2]`. -/
theorem sin_ge_cubic {x : R} (hx0 : 0 ≤ x) (hx2 : x ≤ R.ofRat 2) :
    x - R.ofRat ((1 : Rat) / 6) * x ^ 3 ≤ sin x := by
  -- Use `u(K) = (expISum x (2 * (2 + 2 * K))).im` which converges to `sin x`
  let u : Nat → R := fun K => (expISum x (2 * (2 + 2 * K))).im
  have hlim : ∀ k, ∃ N, ∀ n, N ≤ n → R.abs_le (u n - sin x) (R.ofRat (invNat k)) := by
    intro k
    obtain ⟨N, hN⟩ := R.lim_spec (fun M => (expISum x M).im) (expISum_cauchy_both x).2 k
    exact ⟨N, fun n hn => hN (2 * (2 + 2 * n)) (by omega)⟩
  apply R.ge_lim hlim
  refine ⟨0, fun K _ => ?_⟩
  unfold u
  rw [(expISum_two_mul x (2 + 2 * K)).2]
  have hsplit : sumR (List.range (2 + 2 * K)) (fun k =>
      R.ofRat ((-1 : Rat) ^ k / (fact (2 * k + 1) : Rat)) * x ^ (2 * k + 1)) =
      (x - R.ofRat ((1 : Rat) / 6) * x ^ 3) +
      sumR (List.range (2 * K)) (fun j =>
        R.ofRat ((-1 : Rat) ^ j) *
          (R.ofRat ((1 : Rat) / (fact (2 * (j + 2) + 1) : Rat)) * x ^ (2 * (j + 2) + 1))) := by
    have hshift : ∀ (M : Nat) (f : Nat → R),
        sumR (List.range (2 + M)) f = (f 0 + f 1) + sumR (List.range M) (fun j => f (j + 2)) := by
      intro M f
      have h1 : ∀ (T : Nat) (g : Nat → R),
          sumR (List.range (T + 1)) g = g 0 + sumR (List.range T) (fun j => g (j + 1)) := by
        intro T g; induction T with
        | zero => simp [sumR, R.add_zero]
        | succ t iht =>
          have hs : ∀ (N : Nat) (h : Nat → R), sumR (List.range (N + 1)) h = sumR (List.range N) h + h N := by
            intro N h; rw [List.range_succ, sumR_append]; simp [sumR, R.add_zero]
          rw [hs (t + 1) g, iht, hs t (fun j => g (j + 1)), R.add_assoc]
      have h2 : 2 + M = (M + 1) + 1 := by omega
      rw [h2, h1 (M + 1) f, h1 M (fun j => f (j + 1)), R.add_assoc]
    rw [hshift (2 * K)]
    congr 1
    · have ht0 : R.ofRat ((-1 : Rat) ^ 0 / (fact 1 : Rat)) * x ^ 1 = x := by
        have hr : ((-1 : Rat) ^ 0 / (fact 1 : Rat)) = 1 := by simp [fact, Rat.pow_zero]; grind
        rw [hr, R.ofRat_one, R.one_mul, R.pow_succ, R.pow_zero, R.one_mul]
      have ht1 : R.ofRat ((-1 : Rat) ^ 1 / (fact 3 : Rat)) * x ^ 3 = -(R.ofRat ((1 : Rat) / 6) * x ^ 3) := by
        have hr : ((-1 : Rat) ^ 1 / (fact 3 : Rat)) = -((1 : Rat) / 6) := by
          simp [fact, Rat.pow_succ, Rat.pow_zero]; grind
        rw [hr, R.ofRat_neg, R.neg_mul]
      rw [ht0, ht1, R.sub_eq_add_neg]
    · apply sumR_congr; intro j _
      rw [← R.mul_assoc, ← R.ofRat_mul]
      congr 2
      have hpow : (-1 : Rat) ^ (j + 2) = (-1 : Rat) ^ j := by
        rw [Rat.pow_succ, Rat.pow_succ]; grind
      rw [hpow]; grind
  rw [hsplit]
  have htail := alt_tail_nonneg
    (fun j => R.ofRat ((1 : Rat) / (fact (2 * (j + 2) + 1) : Rat)) * x ^ (2 * (j + 2) + 1))
    (fun k => by
      have h1 : 2 * (2 * k + 1 + 2) + 1 = 2 * (2 * k + 2) + 3 := by omega
      rw [h1]; exact odd_term_decr hx0 hx2 (2 * k + 2)) K
  have := R.add_le_add_left htail (x - R.ofRat ((1 : Rat) / 6) * x ^ 3)
  rwa [R.add_zero] at this

theorem sin_pos_on_Ioc {x : R} (hx0 : 0 < x) (hx2 : x ≤ R.ofRat 2) : 0 < sin x := by
  have hge := sin_ge_cubic hx0.1 hx2
  have hfac : x - R.ofRat ((1 : Rat) / 6) * x ^ 3 = x * (1 - R.ofRat ((1 : Rat) / 6) * (x * x)) := by
    rw [R.mul_sub, R.mul_one, R.pow_succ, R.pow_succ, R.pow_succ, R.pow_zero, R.one_mul]
    congr 1
    calc R.ofRat ((1 : Rat) / 6) * (x * x * x)
        = R.ofRat ((1 : Rat) / 6) * (x * (x * x)) := by rw [R.mul_assoc]
      _ = (R.ofRat ((1 : Rat) / 6) * x) * (x * x) := (R.mul_assoc _ _ _).symm
      _ = (x * R.ofRat ((1 : Rat) / 6)) * (x * x) := by rw [R.mul_comm (R.ofRat _) x]
      _ = x * (R.ofRat ((1 : Rat) / 6) * (x * x)) := R.mul_assoc _ _ _
  have hxsq : x * x ≤ R.ofRat 4 := by
    have h4 : R.ofRat 4 = R.ofRat 2 * R.ofRat 2 := by rw [← R.ofRat_mul]; congr 1; grind
    rw [h4]
    calc x * x ≤ R.ofRat 2 * x := R.mul_le_mul_of_nonneg_right hx2 hx0.1
      _ ≤ R.ofRat 2 * R.ofRat 2 := R.mul_le_mul_of_nonneg_left hx2 ((R.ofRat_le_iff 0 2).mpr (by grind))
  have hthird : R.ofRat ((1 : Rat) / 3) ≤ 1 - R.ofRat ((1 : Rat) / 6) * (x * x) := by
    have h1 := R.mul_le_mul_of_nonneg_left hxsq ((R.ofRat_le_iff 0 ((1 : Rat) / 6)).mpr (by grind))
    rw [← R.ofRat_mul] at h1
    have h2 := R.add_le_add_left (R.neg_le_neg h1) 1
    rw [← R.sub_eq_add_neg, ← R.ofRat_one, ← R.ofRat_sub] at h2
    have hrat : (1 : Rat) / 3 ≤ 1 - (1 : Rat) / 6 * 4 := by grind
    exact R.le_trans ((R.ofRat_le_iff _ _).mpr hrat) h2
  have hpos3 : (0 : R) < R.ofRat ((1 : Rat) / 3) := (R.ofRat_lt_iff 0 _).mpr (by grind)
  have hprod_pos : 0 < x * R.ofRat ((1 : Rat) / 3) := R.mul_pos hx0 hpos3
  have hle : x * R.ofRat ((1 : Rat) / 3) ≤ sin x :=
    R.le_trans (R.mul_le_mul_of_nonneg_left hthird hx0.1) (hfac ▸ hge)
  exact R.lt_of_lt_of_le hprod_pos hle

theorem cos_one_ge_half : R.ofRat ((1 : Rat) / 2) ≤ cos 1 := by
  let u : Nat → R := fun K => (expISum 1 (2 * (2 + 2 * K))).re
  have hlim : ∀ k, ∃ N, ∀ n, N ≤ n → R.abs_le (u n - cos 1) (R.ofRat (invNat k)) := by
    intro k
    obtain ⟨N, hN⟩ := R.lim_spec (fun M => (expISum 1 M).re) (expISum_cauchy_both 1).1 k
    exact ⟨N, fun n hn => hN (2 * (2 + 2 * n)) (by omega)⟩
  apply R.ge_lim hlim
  refine ⟨0, fun K _ => ?_⟩
  unfold u; rw [(expISum_two_mul 1 (2 + 2 * K)).1]
  have hshift : ∀ (M : Nat) (f : Nat → R),
      sumR (List.range (2 + M)) f = (f 0 + f 1) + sumR (List.range M) (fun j => f (j + 2)) := by
    intro M f
    have h1 : ∀ (T : Nat) (g : Nat → R),
        sumR (List.range (T + 1)) g = g 0 + sumR (List.range T) (fun j => g (j + 1)) := by
      intro T g; induction T with
      | zero => simp [sumR, R.add_zero]
      | succ t iht =>
        have hs : ∀ (N : Nat) (h : Nat → R), sumR (List.range (N + 1)) h = sumR (List.range N) h + h N := by
          intro N h; rw [List.range_succ, sumR_append]; simp [sumR, R.add_zero]
        rw [hs (t + 1) g, iht, hs t (fun j => g (j + 1)), R.add_assoc]
    have h2 : 2 + M = (M + 1) + 1 := by omega
    rw [h2, h1 (M + 1) f, h1 M (fun j => f (j + 1)), R.add_assoc]
  rw [hshift (2 * K)]
  have hpow1 : ∀ n : Nat, (1 : R) ^ n = 1 := by
    intro n; induction n with | zero => rfl | succ n ih => rw [R.pow_succ, ih, R.one_mul]
  have hhead : R.ofRat ((-1 : Rat) ^ 0 / (fact 0 : Rat)) * (1 : R) ^ 0 +
      R.ofRat ((-1 : Rat) ^ 1 / (fact 2 : Rat)) * (1 : R) ^ 2 = R.ofRat ((1 : Rat) / 2) := by
    rw [hpow1, hpow1, R.mul_one, R.mul_one, ← R.ofRat_add]
    congr 1; simp [fact, Rat.pow_zero, Rat.pow_succ]; grind
  have htail_eq : sumR (List.range (2 * K)) (fun j =>
      R.ofRat ((-1 : Rat) ^ (j + 2) / (fact (2 * (j + 2)) : Rat)) * (1 : R) ^ (2 * (j + 2))) =
      sumR (List.range (2 * K)) (fun j =>
        R.ofRat ((-1 : Rat) ^ j) *
          (R.ofRat ((1 : Rat) / (fact (2 * (j + 2)) : Rat)) * (1 : R) ^ (2 * (j + 2)))) := by
    apply sumR_congr; intro j _
    rw [← R.mul_assoc, ← R.ofRat_mul]; congr 2
    have hp : (-1 : Rat) ^ (j + 2) = (-1 : Rat) ^ j := by rw [Rat.pow_succ, Rat.pow_succ]; grind
    rw [hp]; grind
  rw [hhead, htail_eq]
  have h01 : (0 : R) ≤ 1 := (R.ofRat_le_iff 0 1).mpr (by grind)
  have h12 : (1 : R) ≤ R.ofRat 2 := (R.ofRat_le_iff 1 2).mpr (by grind)
  have htail := alt_tail_nonneg
    (fun j => R.ofRat ((1 : Rat) / (fact (2 * (j + 2)) : Rat)) * (1 : R) ^ (2 * (j + 2)))
    (fun k => by
      have h1 : 2 * (2 * k + 1 + 2) = 2 * (2 * k + 2) + 2 := by omega
      rw [h1]; exact even_term_decr h01 h12 (2 * k + 2) (by omega)) K
  have := R.add_le_add_left htail (R.ofRat ((1 : Rat) / 2))
  rwa [R.add_zero] at this

theorem cos_two_le_neg_third : cos (R.ofRat 2) ≤ R.ofRat (-((1 : Rat) / 3)) := by
  let u : Nat → R := fun K => (expISum (R.ofRat 2) (2 * (3 + 2 * K))).re
  have hlim : ∀ k, ∃ N, ∀ n, N ≤ n → R.abs_le (u n - cos (R.ofRat 2)) (R.ofRat (invNat k)) := by
    intro k
    obtain ⟨N, hN⟩ := R.lim_spec (fun M => (expISum (R.ofRat 2) M).re) (expISum_cauchy_both (R.ofRat 2)).1 k
    exact ⟨N, fun n hn => hN (2 * (3 + 2 * n)) (by omega)⟩
  apply R.lim_le hlim
  refine ⟨0, fun K _ => ?_⟩
  unfold u; rw [(expISum_two_mul (R.ofRat 2) (3 + 2 * K)).1]
  have hshift3 : ∀ (M : Nat) (f : Nat → R),
      sumR (List.range (3 + M)) f = (f 0 + f 1 + f 2) + sumR (List.range M) (fun j => f (j + 3)) := by
    intro M f
    have h1 : ∀ (T : Nat) (g : Nat → R),
        sumR (List.range (T + 1)) g = g 0 + sumR (List.range T) (fun j => g (j + 1)) := by
      intro T g; induction T with
      | zero => simp [sumR, R.add_zero]
      | succ t iht =>
        have hs : ∀ (N : Nat) (h : Nat → R), sumR (List.range (N + 1)) h = sumR (List.range N) h + h N := by
          intro N h; rw [List.range_succ, sumR_append]; simp [sumR, R.add_zero]
        rw [hs (t + 1) g, iht, hs t (fun j => g (j + 1)), R.add_assoc]
    have h3 : 3 + M = (M + 2) + 1 := by omega
    rw [h3, h1 (M + 2) f, h1 (M + 1) (fun j => f (j + 1)), h1 M (fun j => f (j + 2)),
        R.add_assoc, R.add_assoc]
  rw [hshift3 (2 * K)]
  have hhead : R.ofRat ((-1 : Rat) ^ 0 / (fact 0 : Rat)) * R.ofRat 2 ^ 0 +
      R.ofRat ((-1 : Rat) ^ 1 / (fact 2 : Rat)) * R.ofRat 2 ^ 2 +
      R.ofRat ((-1 : Rat) ^ 2 / (fact 4 : Rat)) * R.ofRat 2 ^ 4 = R.ofRat (-((1 : Rat) / 3)) := by
    simp only [R.pow_ofRat, ← R.ofRat_mul, ← R.ofRat_add]
    congr 1; simp [fact, Rat.pow_zero, Rat.pow_succ]; grind
  have htail_eq : sumR (List.range (2 * K)) (fun j =>
      R.ofRat ((-1 : Rat) ^ (j + 3) / (fact (2 * (j + 3)) : Rat)) * R.ofRat 2 ^ (2 * (j + 3))) =
      sumR (List.range (2 * K)) (fun j =>
        R.ofRat ((-1 : Rat) ^ (j + 1)) *
          (R.ofRat ((1 : Rat) / (fact (2 * (j + 3)) : Rat)) * R.ofRat 2 ^ (2 * (j + 3)))) := by
    apply sumR_congr; intro j _
    rw [← R.mul_assoc, ← R.ofRat_mul]; congr 2
    have hp : (-1 : Rat) ^ (j + 3) = (-1 : Rat) ^ (j + 1) := by rw [Rat.pow_succ, Rat.pow_succ]; grind
    rw [hp]; grind
  rw [hhead, htail_eq]
  have h02 : (0 : R) ≤ R.ofRat 2 := (R.ofRat_le_iff 0 2).mpr (by grind)
  have htail := alt_tail_nonpos
    (fun j => R.ofRat ((1 : Rat) / (fact (2 * (j + 3)) : Rat)) * R.ofRat 2 ^ (2 * (j + 3)))
    (fun k => by
      have h1 : 2 * (2 * k + 1 + 3) = 2 * (2 * k + 3) + 2 := by omega
      rw [h1]; exact even_term_decr h02 (R.le_refl _) (2 * k + 3) (by omega)) K
  have := R.add_le_add_left htail (R.ofRat (-((1 : Rat) / 3)))
  rwa [R.add_zero] at this

/-! ## Section 3. Lipschitz Continuity of `cos` and Rational Bisection for `halfPi` -/

theorem cos_lip {x y : R} {b : Rat} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hxy : R.abs_le (x - y) (R.ofRat b)) :
    R.abs_le (cos x - cos y) (R.ofRat (4 * b)) := by
  -- `cos x - cos y = Re(expI y * (expI (x - y) - 1))`
  let h := x - y
  have hx : x = y + h := by
    unfold h; rw [R.sub_eq_add_neg, R.add_comm y _, R.add_assoc, R.neg_add_cancel, R.add_zero]
  have hcos_diff : cos x - cos y =
      cos y * (cos h - 1) - sin y * sin h := by
    unfold cos sin
    rw [hx, expI_add]
    change ((expI y).re * (expI h).re - (expI y).im * (expI h).im) - (expI y).re =
      (expI y).re * ((expI h).re - 1) - (expI y).im * (expI h).im
    rw [R.mul_sub, R.mul_one, R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg]
    rw [R.add_assoc, R.add_comm (-((expI y).im * (expI h).im)) (-(expI y).re), ← R.add_assoc]
  -- Bound `|cos h - 1| ≤ 2 * b` and `|sin h| ≤ 2 * b` directly from `expISum h N - 1`!
  have hbR : 0 ≤ R.ofRat b := (R.ofRat_le_iff 0 b).mpr hb0
  have hpow_h : ∀ n : Nat, 1 ≤ n → R.abs_le (h ^ n) (R.ofRat b) := by
    intro n hn
    cases n with
    | zero => omega
    | succ m =>
      induction m with
      | zero => rw [R.pow_succ, R.pow_zero, R.one_mul]; exact hxy
      | succ m ihm =>
        rw [R.pow_succ]
        have h1 := R.abs_le_mul (ihm (Nat.succ_pos m)) hxy hbR hbR
        have hbb : R.ofRat b * R.ofRat b ≤ R.ofRat b := by
          rw [← R.ofRat_mul, R.ofRat_le_iff]
          calc b * b ≤ b * 1 := Rat.mul_le_mul_of_nonneg_left hb1 hb0
            _ = b := Rat.mul_one b
        exact R.abs_le_mono h1 hbb
  have hterm_h : ∀ n : Nat, 1 ≤ n →
      R.abs_le (expITerm h n).re (R.ofRat (b * ((1 : Rat) / 2) ^ (n - 1))) ∧
      R.abs_le (expITerm h n).im (R.ofRat (b * ((1 : Rat) / 2) ^ (n - 1))) := by
    intro n hn
    have h1_le_fact : ∀ m : Nat, 2 ^ m ≤ fact (m + 1) := by
      intro m; induction m with
      | zero => decide
      | succ m ihm =>
        rw [Nat.pow_succ]
        have hf : fact (m + 2) = (m + 2) * fact (m + 1) := rfl
        rw [hf]
        calc 2 ^ m * 2 = 2 * 2 ^ m := Nat.mul_comm _ _
          _ ≤ (m + 2) * fact (m + 1) := Nat.mul_le_mul (by omega) ihm
    have hinv_le : (1 : Rat) / (fact n : Rat) ≤ ((1 : Rat) / 2) ^ (n - 1) := by
      have hn1 : (n - 1) + 1 = n := by omega
      have h2f := h1_le_fact (n - 1); rw [hn1] at h2f
      have hpow2 : ((1 : Rat) / 2) ^ (n - 1) = ((2 ^ (n - 1) : Nat) : Rat)⁻¹ := by
        clear h1_le_fact hn1 h2f
        induction (n - 1) with
        | zero => rw [Rat.pow_zero, Nat.pow_zero]; exact (Rat.inv_mul_cancel 1 (by decide) |> fun h => by grind)
        | succ t iht =>
          rw [Rat.pow_succ, iht, Nat.pow_succ, Rat.natCast_mul]
          have hne1 : ((2 ^ t : Nat) : Rat) ≠ 0 := Rat.ne_of_gt (rat_natCast_pos (Nat.pow_pos (by decide)))
          have hne2 : ((2 : Nat) : Rat) ≠ 0 := Rat.ne_of_gt (rat_natCast_pos (by decide))
          rw [rat_mul_inv hne1 hne2]
          have h2 : ((1 : Rat) / 2) = ((2 : Nat) : Rat)⁻¹ := by rw [Rat.div_def, Rat.one_mul]; rfl
          rw [h2, Rat.mul_comm]
      rw [hpow2, Rat.div_def, Rat.one_mul]
      have hp1 : (0 : Rat) < ((2 ^ (n - 1) : Nat) : Rat) := rat_natCast_pos (Nat.pow_pos (by decide))
      have hp2 : (0 : Rat) < (fact n : Rat) := rat_natCast_pos (fact_pos n)
      have hc : ((2 ^ (n - 1) : Nat) : Rat) ≤ (fact n : Rat) := rat_natCast_le.mpr h2f
      have hm := Rat.mul_le_mul_of_nonneg_left hc (Rat.le_of_lt (Rat.inv_pos.mpr hp2))
      rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt hp2)] at hm
      have hm2 := Rat.mul_le_mul_of_nonneg_right hm (Rat.le_of_lt (Rat.inv_pos.mpr hp1))
      rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt hp1), Rat.mul_one, Rat.one_mul] at hm2
      exact hm2
    have hIabs : ∀ k : Nat, R.abs_le (C.I ^ k).re 1 ∧ R.abs_le (C.I ^ k).im 1 := by
      intro k; induction k with
      | zero =>
        exact ⟨⟨by change -(1 : R) ≤ 1; rw [← R.ofRat_one, ← R.ofRat_neg, R.ofRat_le_iff]; grind, R.le_refl 1⟩,
               ⟨by change -(1 : R) ≤ 0; rw [← R.ofRat_one, ← R.ofRat_neg, ← R.ofRat_zero, R.ofRat_le_iff]; grind,
                by change (0 : R) ≤ 1; rw [← R.ofRat_zero, ← R.ofRat_one, R.ofRat_le_iff]; grind⟩⟩
      | succ k ih =>
        constructor
        · change R.abs_le ((C.I ^ k).re * 0 - (C.I ^ k).im * 1) 1
          rw [R.mul_zero, R.mul_one, R.sub_eq_add_neg, R.zero_add]
          exact ⟨R.neg_le_neg ih.2.2, by have := R.neg_le_neg ih.2.1; rwa [R.neg_neg] at this⟩
        · change R.abs_le ((C.I ^ k).re * 1 + (C.I ^ k).im * 0) 1
          rw [R.mul_one, R.mul_zero, R.add_zero]; exact ih.1
    have hterm : expITerm h n =
        ⟨R.ofRat ((1 : Rat) / (fact n : Rat)) * ((C.I ^ n).re * h ^ n),
         R.ofRat ((1 : Rat) / (fact n : Rat)) * ((C.I ^ n).im * h ^ n)⟩ := by
      unfold expITerm; rw [C.mul_pow, C.ofR_pow, C.ofRat_mul_C]
      apply C.ext
      · change R.ofRat _ * ((C.I ^ n).re * h ^ n - (C.I ^ n).im * 0) = _
        rw [R.mul_zero, R.sub_eq_add_neg, R.neg_zero, R.add_zero]
      · change R.ofRat _ * ((C.I ^ n).re * 0 + (C.I ^ n).im * h ^ n) = _
        rw [R.mul_zero, R.zero_add]
    have hinv_nn : (0 : R) ≤ R.ofRat ((1 : Rat) / (fact n : Rat)) :=
      (R.ofRat_le_iff 0 _).mpr (Rat.le_of_lt (rat_div_pos (by decide) (rat_natCast_pos (fact_pos n))))
    have h1_nn : (0 : R) ≤ 1 := (R.ofRat_le_iff 0 1).mpr (by grind)
    have hle_b : R.ofRat ((1 : Rat) / (fact n : Rat)) * (1 * R.ofRat b) ≤
        R.ofRat (b * ((1 : Rat) / 2) ^ (n - 1)) := by
      rw [R.one_mul, ← R.ofRat_mul, R.ofRat_le_iff, Rat.mul_comm]
      exact Rat.mul_le_mul_of_nonneg_left hinv_le hb0
    rw [hterm]
    exact ⟨R.abs_le_mono ⟨by have := R.mul_le_mul_of_nonneg_left (R.abs_le_mul (hIabs n).1 (hpow_h n hn) h1_nn hbR).1 hinv_nn; rwa [R.mul_neg] at this,
                          R.mul_le_mul_of_nonneg_left (R.abs_le_mul (hIabs n).1 (hpow_h n hn) h1_nn hbR).2 hinv_nn⟩ hle_b,
           R.abs_le_mono ⟨by have := R.mul_le_mul_of_nonneg_left (R.abs_le_mul (hIabs n).2 (hpow_h n hn) h1_nn hbR).1 hinv_nn; rwa [R.mul_neg] at this,
                          R.mul_le_mul_of_nonneg_left (R.abs_le_mul (hIabs n).2 (hpow_h n hn) h1_nn hbR).2 hinv_nn⟩ hle_b⟩
  have hsum_h : ∀ N : Nat,
      R.abs_le ((expISum h (N + 1)).re - 1) (R.ofRat (2 * b)) ∧
      R.abs_le (expISum h (N + 1)).im (R.ofRat (2 * b)) := by
    intro N
    have hshift : expISum h (N + 1) = 1 + sumC (List.range N) (fun j => expITerm h (j + 1)) := by
      unfold expISum; rw [sumC_range_succ_shift]
      congr 1; unfold expITerm; rw [C.pow_zero, C.mul_one]
      apply C.ext
      · change R.ofRat ((1 : Rat) / (fact 0 : Rat)) = R.ofRat 1; congr 1; simp [fact]; grind
      · rfl
    have hgeo : R.ofRat (sumRat (List.range N) (fun j => b * ((1 : Rat) / 2) ^ j)) ≤ R.ofRat (2 * b) := by
      rw [sumRat_mul_left, R.ofRat_le_iff]
      calc b * sumRat (List.range N) (fun j => ((1 : Rat) / 2) ^ j)
          ≤ b * 2 := Rat.mul_le_mul_of_nonneg_left (sumRat_half_pow N) hb0
        _ = 2 * b := Rat.mul_comm _ _
    constructor
    · have hre : (expISum h (N + 1)).re - 1 = sumR (List.range N) (fun j => (expITerm h (j + 1)).re) := by
        rw [hshift]; change (1 + (sumC _ _).re) - 1 = _
        rw [R.sub_eq_add_neg, R.add_comm 1 _, R.add_assoc, R.add_neg_cancel, R.add_zero, sumC_re]
      rw [hre]
      apply R.abs_le_mono _ hgeo
      rw [← sumR_ofRat]
      exact sumR_abs_le _ _ _ (fun j _ => by
        have h := (hterm_h (j + 1) (Nat.succ_pos j)).1
        simpa [Nat.add_sub_cancel] using h)
    · have him : (expISum h (N + 1)).im = sumR (List.range N) (fun j => (expITerm h (j + 1)).im) := by
        rw [hshift]; change 0 + (sumC _ _).im = _
        rw [R.zero_add, sumC_im]
      rw [him]
      apply R.abs_le_mono _ hgeo
      rw [← sumR_ofRat]
      exact sumR_abs_le _ _ _ (fun j _ => by
        have h := (hterm_h (j + 1) (Nat.succ_pos j)).2
        simpa [Nat.add_sub_cancel] using h)
  -- Pass `N → ∞` for `cos h - 1` and `sin h`
  have hcos_h : R.abs_le (cos h - 1) (R.ofRat (2 * b)) := by
    have hlim_c : ∀ k, ∃ N, ∀ n, N ≤ n → R.abs_le (((expISum h (n + 1)).re - 1) - (cos h - 1)) (R.ofRat (invNat k)) := by
      intro k; obtain ⟨N, hN⟩ := R.lim_spec (fun M => (expISum h M).re) (expISum_cauchy_both h).1 k
      refine ⟨N, fun n hn => ?_⟩
      have hid : ((expISum h (n + 1)).re - 1) - (cos h - 1) = (expISum h (n + 1)).re - cos h := by
        simp only [R.sub_eq_add_neg, R.neg_add, R.neg_neg]
        rw [R.add_assoc, ← R.add_assoc (-1) (-cos h) 1, R.add_comm (-1) (-cos h),
            R.add_assoc (-cos h) (-1) 1, R.neg_add_cancel, R.add_zero]
      rw [hid]; exact hN (n + 1) (by omega)
    exact ⟨R.ge_lim hlim_c ⟨0, fun n _ => (hsum_h n).1.1⟩,
           R.lim_le hlim_c ⟨0, fun n _ => (hsum_h n).1.2⟩⟩
  have hsin_h : R.abs_le (sin h) (R.ofRat (2 * b)) := by
    have hlim_s : ∀ k, ∃ N, ∀ n, N ≤ n → R.abs_le ((expISum h (n + 1)).im - sin h) (R.ofRat (invNat k)) := by
      intro k; obtain ⟨N, hN⟩ := R.lim_spec (fun M => (expISum h M).im) (expISum_cauchy_both h).2 k
      exact ⟨N, fun n hn => hN (n + 1) (by omega)⟩
    exact ⟨R.ge_lim hlim_s ⟨0, fun n _ => (hsum_h n).2.1⟩,
           R.lim_le hlim_s ⟨0, fun n _ => (hsum_h n).2.2⟩⟩
  have h1_nn : (0 : R) ≤ 1 := (R.ofRat_le_iff 0 1).mpr (by grind)
  have h2b_nn : (0 : R) ≤ R.ofRat (2 * b) := (R.ofRat_le_iff 0 _).mpr (by grind)
  have p1 := R.abs_le_mul (abs_cos_le_one y) hcos_h h1_nn h2b_nn
  have p2 := R.abs_le_mul (abs_sin_le_one y) hsin_h h1_nn h2b_nn
  rw [R.one_mul] at p1 p2
  have h4b : R.ofRat (4 * b) = R.ofRat (2 * b) + R.ofRat (2 * b) := by
    rw [← R.ofRat_add]; congr 1; grind
  rw [hcos_diff, h4b, R.sub_eq_add_neg]
  exact ⟨by rw [R.neg_add]; exact R.add_le_add p1.1 (R.neg_le_neg p2.2),
         R.add_le_add p1.2 (by have := R.neg_le_neg p2.1; rwa [R.neg_neg] at this)⟩

/-- Rational bisection on `[1, 2]` locating the unique zero `halfPi` of `cos` in `[1, 2]`. -/
noncomputable def bisectCos : Nat → Rat × Rat
  | 0 => (1, 2)
  | n + 1 =>
    let (a, b) := bisectCos n
    let m := (a + b) / 2
    letI := Classical.propDecidable ((0 : R) ≤ cos (R.ofRat m))
    if (0 : R) ≤ cos (R.ofRat m) then (m, b) else (a, m)

theorem bisectCos_inv (n : Nat) :
    let (a, b) := bisectCos n
    1 ≤ a ∧ a ≤ b ∧ b ≤ 2 ∧ b - a = ((1 : Rat) / 2) ^ n ∧
    0 ≤ cos (R.ofRat a) ∧ cos (R.ofRat b) ≤ 0 := by
  induction n with
  | zero =>
    simp only [bisectCos, Rat.pow_zero]
    refine ⟨Rat.le_refl, by grind, Rat.le_refl, by grind, ?_, ?_⟩
    · exact R.le_trans ((R.ofRat_le_iff 0 _).mpr (by grind)) cos_one_ge_half
    · exact R.le_trans cos_two_le_neg_third ((R.ofRat_le_iff _ 0).mpr (by grind))
  | succ n ih =>
    simp only [bisectCos]
    cases hpair : bisectCos n with
    | mk a b =>
      rw [hpair] at ih
      dsimp only at ih ⊢
      obtain ⟨h1a, hab, hb2, hdiff, hca, hcb⟩ := ih
      let m := (a + b) / 2
      split
      · next hm =>
        refine ⟨by grind, by grind, hb2, ?_, hm, hcb⟩
        rw [Rat.pow_succ, ← hdiff]; grind
      · next hm =>
        have hcm : cos (R.ofRat m) ≤ 0 := (R.le_total (cos (R.ofRat m)) 0).resolve_right hm
        refine ⟨h1a, by grind, by grind, ?_, hca, hcm⟩
        rw [Rat.pow_succ, ← hdiff]; grind

theorem bisectCos_nested (m n : Nat) (h : m ≤ n) :
    (bisectCos m).1 ≤ (bisectCos n).1 ∧ (bisectCos n).2 ≤ (bisectCos m).2 := by
  have hd : n = m + (n - m) := by omega
  rw [hd]; clear h hd
  induction (n - m) with
  | zero => simp
  | succ t iht =>
    have hstep : m + (t + 1) = (m + t) + 1 := by omega
    rw [hstep]
    have hinv := bisectCos_inv (m + t)
    dsimp only [bisectCos]
    cases hpair : bisectCos (m + t) with
    | mk a b =>
      rw [hpair] at hinv iht
      dsimp only at hinv iht ⊢
      obtain ⟨_, hab, _, _, _, _⟩ := hinv
      split
      · exact ⟨by grind, iht.2⟩
      · exact ⟨iht.1, by grind⟩

noncomputable def halfPiSeq : CSeq where
  seq := fun n => (bisectCos n).1
  cauchy := fun k => by
    refine ⟨k + 1, fun m n hm hn => ?_⟩
    have hinv_k := bisectCos_inv (k + 1)
    have h1 := bisectCos_nested (k + 1) m hm
    have h2 := bisectCos_nested (k + 1) n hn
    have hinvm := bisectCos_inv m
    have hinvn := bisectCos_inv n
    have hhalf := half_pow_le_invNat k
    rw [rat_abs_le_iff]
    grind

noncomputable def halfPi : R := Quotient.mk instSetoidCSeq halfPiSeq

theorem halfPi_bounds : 1 ≤ halfPi ∧ halfPi ≤ R.ofRat 2 := by
  constructor
  · change CSeq.le (CSeq.ofRat 1) halfPiSeq
    intro k; refine ⟨0, fun n _ => ?_⟩
    change (1 : Rat) ≤ (bisectCos n).1 + invNat k
    have hinv := bisectCos_inv n; have hnn := invNat_nonneg k; grind
  · change CSeq.le halfPiSeq (CSeq.ofRat 2)
    intro k; refine ⟨0, fun n _ => ?_⟩
    change (bisectCos n).1 ≤ 2 + invNat k
    have hinv := bisectCos_inv n; have hnn := invNat_nonneg k; grind

theorem cos_halfPi : cos halfPi = 0 := by
  have hdist : ∀ n : Nat,
      R.abs_le (halfPi - R.ofRat (bisectCos n).1) (R.ofRat (((1 : Rat) / 2) ^ n)) ∧
      R.abs_le (halfPi - R.ofRat (bisectCos n).2) (R.ofRat (((1 : Rat) / 2) ^ n)) := by
    intro n
    have hinv := bisectCos_inv n
    have hge_a : R.ofRat (bisectCos n).1 ≤ halfPi := by
      change CSeq.le (CSeq.ofRat (bisectCos n).1) halfPiSeq
      intro k; refine ⟨n, fun m hm => ?_⟩
      change (bisectCos n).1 ≤ (bisectCos m).1 + invNat k
      have hn := bisectCos_nested n m hm; have hnn := invNat_nonneg k; grind
    have hle_b : halfPi ≤ R.ofRat (bisectCos n).2 := by
      change CSeq.le halfPiSeq (CSeq.ofRat (bisectCos n).2)
      intro k; refine ⟨n, fun m hm => ?_⟩
      change (bisectCos m).1 ≤ (bisectCos n).2 + invNat k
      have hn := bisectCos_nested n m hm; have hm_inv := bisectCos_inv m
      have hnn := invNat_nonneg k; grind
    have hba : R.ofRat (bisectCos n).2 - R.ofRat (bisectCos n).1 = R.ofRat (((1 : Rat) / 2) ^ n) := by
      rw [← R.ofRat_sub, hinv.2.2.2.1]
    have h0_le : 0 ≤ halfPi - R.ofRat (bisectCos n).1 := (R.le_iff_sub_nonneg _ _).mp hge_a
    have h_le_ba : halfPi - R.ofRat (bisectCos n).1 ≤ R.ofRat (((1 : Rat) / 2) ^ n) := by
      rw [← hba, R.sub_eq_add_neg, R.sub_eq_add_neg, R.add_comm halfPi _, R.add_comm (R.ofRat (bisectCos n).2) _]
      exact R.add_le_add_left hle_b _
    have h_le_0 : halfPi - R.ofRat (bisectCos n).2 ≤ 0 := by
      have := R.add_le_add_left hle_b (-R.ofRat (bisectCos n).2)
      rwa [R.neg_add_cancel, R.add_comm (-R.ofRat (bisectCos n).2)] at this
    have h_ge_neg : -R.ofRat (((1 : Rat) / 2) ^ n) ≤ halfPi - R.ofRat (bisectCos n).2 := by
      have hneg_ba : -R.ofRat (((1 : Rat) / 2) ^ n) = R.ofRat (bisectCos n).1 - R.ofRat (bisectCos n).2 := by
        rw [← hba, R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm, ← R.sub_eq_add_neg]
      rw [hneg_ba, R.sub_eq_add_neg, R.sub_eq_add_neg, R.add_comm (R.ofRat (bisectCos n).1) _,
          R.add_comm halfPi _]
      exact R.add_le_add_left hge_a _
    have hpow_nn : (0 : R) ≤ R.ofRat (((1 : Rat) / 2) ^ n) :=
      (R.ofRat_le_iff 0 _).mpr (half_pow_nonneg n)
    exact ⟨⟨R.le_trans (by have := R.neg_le_neg hpow_nn; rwa [R.neg_zero] at this) h0_le, h_le_ba⟩,
           ⟨h_ge_neg, R.le_trans h_le_0 hpow_nn⟩⟩
  apply R.le_antisymm
  · apply R.le_of_forall_sub_le_invNat; intro k
    rw [R.sub_eq_add_neg, R.neg_zero, R.add_zero]
    obtain ⟨n, hn⟩ := coeff_half_pow_le_invNat 4 k
    have hinv := bisectCos_inv n
    have hle1 : ((1 : Rat) / 2) ^ n ≤ 1 := by
      have := half_pow_mono (Nat.zero_le n); rwa [Rat.pow_zero] at this
    have hlip := cos_lip (half_pow_nonneg n) hle1 (hdist n).2
    have hstep : cos halfPi ≤ cos (R.ofRat (bisectCos n).2) + R.ofRat (4 * ((1 : Rat) / 2) ^ n) := by
      have hid : cos halfPi = cos (R.ofRat (bisectCos n).2) + (cos halfPi - cos (R.ofRat (bisectCos n).2)) := by
        rw [R.sub_eq_add_neg, R.add_comm (cos halfPi) _, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
      rw [hid]; exact R.add_le_add_left hlip.2 _
    have hcb : cos (R.ofRat (bisectCos n).2) ≤ 0 := hinv.2.2.2.2.2
    have h0 := R.add_le_add hcb ((R.ofRat_le_iff _ _).mpr hn)
    rw [R.zero_add] at h0
    exact R.le_trans hstep h0
  · apply R.le_of_forall_sub_le_invNat; intro k
    rw [R.sub_eq_add_neg, R.zero_add]
    obtain ⟨n, hn⟩ := coeff_half_pow_le_invNat 4 k
    have hinv := bisectCos_inv n
    have hle1 : ((1 : Rat) / 2) ^ n ≤ 1 := by
      have := half_pow_mono (Nat.zero_le n); rwa [Rat.pow_zero] at this
    have hlip := cos_lip (half_pow_nonneg n) hle1 (hdist n).1
    have hca : 0 ≤ cos (R.ofRat (bisectCos n).1) := hinv.2.2.2.2.1
    have h1 : -cos halfPi ≤ -cos (R.ofRat (bisectCos n).1) + R.ofRat (4 * ((1 : Rat) / 2) ^ n) := by
      have hneg := R.neg_le_neg hlip.1
      rw [R.neg_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg] at hneg
      have h2 := R.add_le_add_left hneg (-cos (R.ofRat (bisectCos n).1))
      have hlhs : -cos (R.ofRat (bisectCos n).1) + (-cos halfPi + cos (R.ofRat (bisectCos n).1)) = -cos halfPi := by
        rw [R.add_comm (-cos halfPi) _, ← R.add_assoc, R.neg_add_cancel, R.zero_add]
      rwa [hlhs] at h2
    have hnca : -cos (R.ofRat (bisectCos n).1) ≤ 0 := by
      have := R.neg_le_neg hca; rwa [R.neg_zero] at this
    have h0 := R.add_le_add hnca ((R.ofRat_le_iff _ _).mpr hn)
    rw [R.zero_add] at h0
    exact R.le_trans h1 h0

theorem sin_halfPi : sin halfPi = 1 := by
  have hsq : sin halfPi * sin halfPi = 1 := by
    have h := cos_sq_add_sin_sq halfPi
    rwa [cos_halfPi, R.zero_mul, R.zero_add] at h
  have hpos : 0 < sin halfPi :=
    sin_pos_on_Ioc (R.lt_of_lt_of_le ((R.ofRat_lt_iff 0 1).mpr (by grind)) halfPi_bounds.1) halfPi_bounds.2
  have hfac : (sin halfPi - 1) * (sin halfPi + 1) = 0 := by
    rw [R.sub_mul, R.mul_add, R.mul_add, R.mul_one, R.one_mul, R.one_mul, hsq]
    rw [R.sub_eq_add_neg, R.neg_add, R.add_assoc, ← R.add_assoc (sin halfPi) (-sin halfPi) (-1),
        R.add_neg_cancel, R.zero_add, R.add_neg_cancel]
  have hp1 : 0 < sin halfPi + 1 := by
    have h1 : (0 : R) < 1 := (R.ofRat_lt_iff 0 1).mpr (by grind)
    refine ⟨by have := R.add_le_add hpos.1 h1.1; rwa [R.add_zero] at this, fun hle => h1.2 ?_⟩
    have := R.add_le_add hpos.1 (R.le_refl 1)
    rw [R.zero_add] at this
    exact R.le_trans this hle
  rcases R.le_total (sin halfPi) 1 with hle | hge
  · by_cases heq : sin halfPi = 1
    · exact heq
    · exfalso
      have hpos_d : 0 < 1 - sin halfPi := by
        refine ⟨(R.le_iff_sub_nonneg _ _).mp hle, fun h0 => heq ?_⟩
        have hz := R.le_antisymm h0 ((R.le_iff_sub_nonneg _ _).mp hle)
        have : 1 = (1 - sin halfPi) + sin halfPi := by
          rw [R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero]
        rw [this, hz, R.zero_add]
      have hprod := R.mul_pos hpos_d hp1
      have hzero : (1 - sin halfPi) * (sin halfPi + 1) = 0 := by
        have : 1 - sin halfPi = -(sin halfPi - 1) := by
          rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm]
        rw [this, R.neg_mul, hfac, R.neg_zero]
      exact R.ne_of_lt hprod hzero.symm
  · by_cases heq : sin halfPi = 1
    · exact heq
    · exfalso
      have hpos_d : 0 < sin halfPi - 1 := by
        refine ⟨(R.le_iff_sub_nonneg _ _).mp hge, fun h0 => heq ?_⟩
        have hz := R.le_antisymm h0 ((R.le_iff_sub_nonneg _ _).mp hge)
        have : sin halfPi = (sin halfPi - 1) + 1 := by
          rw [R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero]
        rw [this, hz, R.zero_add]
      have hprod := R.mul_pos hpos_d hp1
      exact R.ne_of_lt hprod hfac.symm

theorem expI_halfPi : expI halfPi = C.I := C.ext cos_halfPi sin_halfPi

theorem expI_two_halfPi : expI (R.ofRat 2 * halfPi) = C.ofRat (-1) := by
  have h2 : R.ofRat 2 * halfPi = halfPi + halfPi := by
    have : R.ofRat 2 = (1 : R) + 1 := by rw [← R.ofRat_one, ← R.ofRat_add]; congr 1; grind
    rw [this, R.add_mul, R.one_mul]
  rw [h2, expI_add, expI_halfPi]
  apply C.ext
  · change 0 * 0 - 1 * 1 = R.ofRat (-1)
    rw [R.zero_mul, R.one_mul, R.sub_eq_add_neg, R.zero_add]; rfl
  · change 0 * 1 + 1 * 0 = 0; rw [R.zero_mul, R.mul_zero, R.add_zero]

theorem expI_four_halfPi : expI (R.ofRat 4 * halfPi) = 1 := by
  have h4 : R.ofRat 4 * halfPi = R.ofRat 2 * halfPi + R.ofRat 2 * halfPi := by
    rw [← R.add_mul, ← R.ofRat_add]; congr 2; grind
  rw [h4, expI_add, expI_two_halfPi, ← C.ofRat_mul_ofRat]
  have : (-1 : Rat) * (-1 : Rat) = 1 := by grind
  rw [this]; rfl

/-! ## Section 4. Primitive `q`-th Roots of Unity & Character Orthogonality -/

noncomputable def primRoot (q : Nat) (k : Nat) : C :=
  expI (R.ofRat ((k : Rat) / (q : Rat)) * (R.ofRat 4 * halfPi))

theorem primRoot_zero (q : Nat) : primRoot q 0 = 1 := by
  unfold primRoot
  have h0 : ((0 : Nat) : Rat) / (q : Rat) = 0 := by rw [Rat.div_def]; exact Rat.zero_mul _
  rw [h0, R.ofRat_zero, R.zero_mul, expI_zero]

theorem primRoot_add (q a b : Nat) : primRoot q (a + b) = primRoot q a * primRoot q b := by
  unfold primRoot
  have h : ((a + b : Nat) : Rat) / (q : Rat) = (a : Rat) / (q : Rat) + (b : Rat) / (q : Rat) := by
    rw [Rat.natCast_add, Rat.div_def, Rat.div_def, Rat.div_def, Rat.add_mul]
  rw [h, R.ofRat_add, R.add_mul, expI_add]

theorem primRoot_q {q : Nat} (hq : 0 < q) : primRoot q q = 1 := by
  unfold primRoot
  have hqne : (q : Rat) ≠ 0 := Rat.ne_of_gt (rat_natCast_pos hq)
  have h1 : (q : Rat) / (q : Rat) = 1 := by rw [Rat.div_def]; exact Rat.mul_inv_cancel _ hqne
  rw [h1, R.ofRat_one, R.one_mul, expI_four_halfPi]

theorem primRoot_mul (q a n : Nat) : primRoot q (a * n) = primRoot q a ^ n := by
  induction n with
  | zero => rw [Nat.mul_zero, primRoot_zero, C.pow_zero]
  | succ n ih => rw [Nat.mul_succ, primRoot_add, ih, C.pow_succ]

theorem primRoot_mod {q : Nat} (hq : 0 < q) (a : Nat) : primRoot q (a % q) = primRoot q a := by
  have hdiv : q * (a / q) + a % q = a := Nat.div_add_mod a q
  have h1 : primRoot q (q * (a / q)) = 1 := by
    rw [primRoot_mul, primRoot_q hq]
    clear hdiv
    induction (a / q) with
    | zero => rfl
    | succ n ih => rw [C.pow_succ, ih, C.one_mul]
  calc primRoot q (a % q)
      = 1 * primRoot q (a % q) := (C.one_mul _).symm
    _ = primRoot q (q * (a / q)) * primRoot q (a % q) := by rw [h1]
    _ = primRoot q (q * (a / q) + a % q) := (primRoot_add q _ _).symm
    _ = primRoot q a := by rw [hdiv]

theorem primRoot_normSq (q a : Nat) : C.normSq (primRoot q a) = 1 := normSq_expI _

theorem primRoot_conj {q : Nat} (hq : 0 < q) (a : Nat) :
    C.conj (primRoot q a) = primRoot q ((q - a % q) % q) := by
  rw [primRoot_mod hq, ← primRoot_mod hq a]
  have hlt : a % q < q := Nat.mod_lt a hq
  have hsum : (a % q) + (q - a % q) = q := by omega
  have hprod : primRoot q (a % q) * primRoot q (q - a % q) = 1 := by
    rw [← primRoot_add, hsum, primRoot_q hq]
  have hconj := congrArg (C.conj (primRoot q (a % q)) * ·) hprod
  rw [← C.mul_assoc, C.mul_comm (C.conj _) (primRoot q (a % q)), C.mul_conj,
      primRoot_normSq, C.mul_one] at hconj
  have hof1 : C.ofR 1 = 1 := rfl
  rw [hof1, C.one_mul] at hconj
  exact hconj.symm

/-- For `0 < t < 4 * halfPi`, `expI t ≠ 1`. -/
theorem expI_ne_one_of_Ioo {t : R} (ht0 : 0 < t) (ht4 : t < R.ofRat 4 * halfPi) : expI t ≠ 1 := by
  have hhp_pos : 0 < halfPi := R.lt_of_lt_of_le ((R.ofRat_lt_iff 0 1).mpr (by grind)) halfPi_bounds.1
  have h2hp : R.ofRat 2 * halfPi = halfPi + halfPi := by
    have : R.ofRat 2 = (1 : R) + 1 := by rw [← R.ofRat_one, ← R.ofRat_add]; congr 1; grind
    rw [this, R.add_mul, R.one_mul]
  have h4hp : R.ofRat 4 * halfPi = R.ofRat 2 * halfPi + R.ofRat 2 * halfPi := by
    rw [← R.add_mul, ← R.ofRat_add]; congr 2; grind
  -- Split into `t ≤ halfPi`, `halfPi < t < 2*halfPi`, `t = 2*halfPi`, `2*halfPi < t < 4*halfPi`
  rcases R.le_total t halfPi with h1 | h1
  · -- `0 < t ≤ halfPi ≤ 2` ⇒ `sin t > 0`
    have hsin : 0 < sin t := sin_pos_on_Ioc ht0 (R.le_trans h1 halfPi_bounds.2)
    intro heq; have him : sin t = 0 := congrArg C.im heq
    exact R.ne_of_gt hsin him
  · rcases R.le_total t (R.ofRat 2 * halfPi) with h2 | h2
    · by_cases heq2 : t = R.ofRat 2 * halfPi
      · rw [heq2, expI_two_halfPi]
        intro h1eq
        have hre : R.ofRat (-1) = R.ofRat 1 := congrArg C.re h1eq
        have hle : (1 : Rat) ≤ -1 := (R.ofRat_le_iff 1 (-1)).mp (hre ▸ R.le_refl _)
        grind
      · -- `halfPi ≤ t < 2*halfPi` ⇒ `0 < 2*halfPi - t ≤ halfPi ≤ 2`, and `sin t = sin (2*halfPi - t) > 0`
        let u := R.ofRat 2 * halfPi - t
        have hu0 : 0 < u := by
          refine ⟨(R.le_iff_sub_nonneg _ _).mp h2, fun h0 => heq2 ?_⟩
          have hz := R.le_antisymm h0 ((R.le_iff_sub_nonneg _ _).mp h2)
          have : R.ofRat 2 * halfPi = u + t := by
            unfold u; rw [R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero]
          rw [this, hz, R.zero_add]
        have hu_le : u ≤ halfPi := by
          unfold u; rw [h2hp]
          have hstep := R.add_le_add_left (R.neg_le_neg h1) (halfPi + halfPi)
          rw [R.add_assoc halfPi halfPi (-halfPi), R.add_neg_cancel, R.add_zero] at hstep
          rw [R.sub_eq_add_neg]; exact hstep
        have hsin_u : 0 < sin u := sin_pos_on_Ioc hu0 (R.le_trans hu_le halfPi_bounds.2)
        have hsin_eq : sin t = sin u := by
          have ht_eq : t = R.ofRat 2 * halfPi + (-u) := by
            unfold u; rw [R.sub_eq_add_neg, R.neg_add, R.neg_neg, ← R.add_assoc,
                          R.add_neg_cancel, R.zero_add]
          have hexp : expI t = C.ofRat (-1) * C.conj (expI u) := by
            rw [ht_eq, expI_add, expI_two_halfPi, expI_neg]
          unfold sin; rw [hexp, C.ofRat_mul_C]
          change R.ofRat (-1) * (-sin u) = sin u
          rw [R.ofRat_neg_one, R.neg_mul, R.mul_neg, R.neg_neg, R.one_mul]
        intro heq; have him : sin t = 0 := congrArg C.im heq
        rw [hsin_eq] at him; exact R.ne_of_gt hsin_u him
    · -- `2*halfPi ≤ t < 4*halfPi`
      by_cases heq2 : t = R.ofRat 2 * halfPi
      · rw [heq2, expI_two_halfPi]
        intro h1eq
        have hre : R.ofRat (-1) = R.ofRat 1 := congrArg C.re h1eq
        have hle : (1 : Rat) ≤ -1 := (R.ofRat_le_iff 1 (-1)).mp (hre ▸ R.le_refl _)
        grind
      · -- `2*halfPi < t < 4*halfPi` ⇒ `v = t - 2*halfPi ∈ (0, 2*halfPi)` and `expI t = -expI v`, so `sin t = -sin v < 0`!
        let v := t - R.ofRat 2 * halfPi
        have hv0 : 0 < v := by
          refine ⟨(R.le_iff_sub_nonneg _ _).mp h2, fun h0 => heq2 ?_⟩
          have hz := R.le_antisymm h0 ((R.le_iff_sub_nonneg _ _).mp h2)
          have : t = v + R.ofRat 2 * halfPi := by
            unfold v; rw [R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero]
          rw [this, hz, R.zero_add]
        have hv2 : v < R.ofRat 2 * halfPi := by
          unfold v
          refine ⟨?_, fun hge => ht4.2 ?_⟩
          · have := R.add_le_add_left ht4.1 (-(R.ofRat 2 * halfPi))
            rw [h4hp, ← R.add_assoc, R.neg_add_cancel, R.zero_add, R.add_comm (-(R.ofRat 2 * halfPi)) t] at this
            exact this
          · have := R.add_le_add_left hge (R.ofRat 2 * halfPi)
            rw [R.sub_eq_add_neg, R.add_comm t _, ← R.add_assoc, R.add_neg_cancel, R.zero_add, ← h4hp] at this
            exact this
        have hsin_v : 0 < sin v := by
          rcases R.le_total v halfPi with hvh | hvh
          · exact sin_pos_on_Ioc hv0 (R.le_trans hvh halfPi_bounds.2)
          · let u := R.ofRat 2 * halfPi - v
            have hu0 : 0 < u := by
              refine ⟨(R.le_iff_sub_nonneg _ _).mp hv2.1, fun h0 => hv2.2 ?_⟩
              have hz := R.le_antisymm h0 ((R.le_iff_sub_nonneg _ _).mp hv2.1)
              have : R.ofRat 2 * halfPi = u + v := by
                unfold u; rw [R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero]
              rw [this, hz, R.zero_add]; exact R.le_refl _
            have hu_le : u ≤ halfPi := by
              unfold u; rw [h2hp]
              have hstep := R.add_le_add_left (R.neg_le_neg hvh) (halfPi + halfPi)
              rw [R.add_assoc halfPi halfPi (-halfPi), R.add_neg_cancel, R.add_zero] at hstep
              rw [R.sub_eq_add_neg]; exact hstep
            have hsu := sin_pos_on_Ioc hu0 (R.le_trans hu_le halfPi_bounds.2)
            have hv_eq : v = R.ofRat 2 * halfPi + (-u) := by
              unfold u; rw [R.sub_eq_add_neg, R.neg_add, R.neg_neg, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
            have hexp : expI v = C.ofRat (-1) * C.conj (expI u) := by
              rw [hv_eq, expI_add, expI_two_halfPi, expI_neg]
            have hseq : sin v = sin u := by
              unfold sin; rw [hexp, C.ofRat_mul_C]
              change R.ofRat (-1) * (-sin u) = sin u
              rw [R.ofRat_neg_one, R.neg_mul, R.mul_neg, R.neg_neg, R.one_mul]
            rwa [hseq]
        have ht_eq : t = R.ofRat 2 * halfPi + v := by
          unfold v; rw [R.sub_eq_add_neg, R.add_comm t _, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
        have hsin_t : sin t = -sin v := by
          unfold sin; rw [ht_eq, expI_add, expI_two_halfPi, C.ofRat_mul_C]
          change R.ofRat (-1) * sin v = -sin v
          rw [R.ofRat_neg_one, R.neg_mul, R.one_mul]
        intro heq; have him : sin t = 0 := congrArg C.im heq
        rw [hsin_t] at him
        have hvz : sin v = 0 := by have := congrArg (- ·) him; rwa [R.neg_neg, R.neg_zero] at this
        exact R.ne_of_gt hsin_v hvz

theorem primRoot_ne_one {q a : Nat} (hq : 0 < q) (ha0 : 0 < a) (haq : a < q) :
    primRoot q a ≠ 1 := by
  unfold primRoot
  have h4hp_pos : (0 : R) < R.ofRat 4 * halfPi :=
    R.mul_pos ((R.ofRat_lt_iff 0 4).mpr (by grind))
      (R.lt_of_lt_of_le ((R.ofRat_lt_iff 0 1).mpr (by grind)) halfPi_bounds.1)
  have hrat_pos : (0 : Rat) < (a : Rat) / (q : Rat) :=
    rat_div_pos (rat_natCast_pos ha0) (rat_natCast_pos hq)
  have hrat_lt1 : (a : Rat) / (q : Rat) < 1 := by
    have hqpos := rat_natCast_pos hq
    have hlt : (a : Rat) < (q : Rat) := by
      have hle := rat_natCast_le.mpr (Nat.le_of_lt haq)
      have hne : (a : Rat) ≠ (q : Rat) := by
        intro h; have : (a : Int) = (q : Int) := Rat.intCast_inj.mp h; omega
      exact Rat.lt_of_le_of_ne hle hne
    rw [Rat.div_def]
    have hmul : (a : Rat) * (q : Rat)⁻¹ < (q : Rat) * (q : Rat)⁻¹ := by
      have hsub : 0 < ((q : Rat) - (a : Rat)) * (q : Rat)⁻¹ :=
        Rat.mul_pos (by grind) (Rat.inv_pos.mpr hqpos)
      grind
    rwa [Rat.mul_inv_cancel _ (Rat.ne_of_gt hqpos)] at hmul
  have ht0 : 0 < R.ofRat ((a : Rat) / (q : Rat)) * (R.ofRat 4 * halfPi) :=
    R.mul_pos ((R.ofRat_lt_iff 0 _).mpr hrat_pos) h4hp_pos
  have ht4 : R.ofRat ((a : Rat) / (q : Rat)) * (R.ofRat 4 * halfPi) < R.ofRat 4 * halfPi := by
    have hdiff : 0 < R.ofRat (1 - (a : Rat) / (q : Rat)) * (R.ofRat 4 * halfPi) :=
      R.mul_pos ((R.ofRat_lt_iff 0 _).mpr (by grind)) h4hp_pos
    rw [R.ofRat_sub, R.ofRat_one, R.sub_mul, R.one_mul] at hdiff
    refine ⟨(R.le_iff_sub_nonneg _ _).mpr hdiff.1, fun hge => hdiff.2 ?_⟩
    have := R.add_le_add_left hge (-(R.ofRat ((a : Rat) / (q : Rat)) * (R.ofRat 4 * halfPi)))
    rwa [R.neg_add_cancel, R.add_comm (-(R.ofRat _ * _))] at this
  exact expI_ne_one_of_Ioo ht0 ht4

/-- Exact character orthogonality over `Z / q Z`:
    `∑_{t < q} primRoot q (t * a) = q` if `q ∣ a`, else `0`. -/
theorem primRoot_orthog {q : Nat} (hq : 0 < q) (a : Nat) :
    sumC (List.range q) (fun t => primRoot q (t * a)) =
      if a % q = 0 then C.ofRat (q : Rat) else 0 := by
  by_cases hdvd : a % q = 0
  · simp only [hdvd, ite_true]
    have hconst : ∀ t ∈ List.range q, primRoot q (t * a) = 1 := by
      intro t _
      rw [← primRoot_mod hq (t * a), Nat.mul_mod, hdvd, Nat.mul_zero, Nat.zero_mod, primRoot_zero]
    rw [sumC_congr hconst]
    have hsum1 : ∀ M : Nat, sumC (List.range M) (fun _ => (1 : C)) = C.ofRat (M : Rat) := by
      intro M; induction M with
      | zero => rfl
      | succ m ihm =>
        rw [sumC_range_succ, ihm, Rat.natCast_add, C.ofRat_add_ofRat]; rfl
    exact hsum1 q
  · simp only [hdvd, ite_false]
    let z := primRoot q a
    have hzne : z ≠ 1 := by
      unfold z; rw [← primRoot_mod hq a]
      exact primRoot_ne_one hq (Nat.pos_of_ne_zero hdvd) (Nat.mod_lt a hq)
    -- Telescoping sum `(z - 1) * ∑_{t<q} z^t = z^q - 1 = 0`
    have hpow_sum : sumC (List.range q) (fun t => primRoot q (t * a)) =
        sumC (List.range q) (fun t => z ^ t) := by
      apply sumC_congr; intro t _
      rw [Nat.mul_comm, primRoot_mul]
    have htele : ∀ M : Nat, (z - 1) * sumC (List.range M) (fun t => z ^ t) = z ^ M - 1 := by
      intro M; induction M with
      | zero =>
        simp only [List.range_zero, sumC, C.mul_zero, C.pow_zero, C.sub_eq_add_neg, C.add_neg_cancel]
      | succ m ihm =>
        rw [sumC_range_succ, C.mul_add, ihm]
        have hstep : (z - 1) * z ^ m = z ^ (m + 1) - z ^ m := by
          rw [C.sub_eq_add_neg, C.add_mul, C.pow_succ, C.mul_comm (z ^ m) z]
          have hn1 : (-1 : C) * z ^ m = -(z ^ m) := by
            apply C.ext
            · change (-1 : R) * (z ^ m).re - (-0) * (z ^ m).im = -(z ^ m).re
              rw [R.neg_zero, R.zero_mul, R.sub_eq_add_neg, R.neg_zero, R.add_zero, R.neg_mul, R.one_mul]
            · change (-1 : R) * (z ^ m).im + (-0) * (z ^ m).re = -(z ^ m).im
              rw [R.neg_zero, R.zero_mul, R.add_zero, R.neg_mul, R.one_mul]
          rw [hn1, C.sub_eq_add_neg]
        rw [hstep, C.sub_eq_add_neg, C.sub_eq_add_neg, C.sub_eq_add_neg]
        rw [C.add_comm (z ^ m) (-1), C.add_assoc, ← C.add_assoc (z ^ m) (z ^ (m + 1)) _,
            C.add_comm (z ^ m) (z ^ (m + 1)), C.add_assoc (z ^ (m + 1)), C.add_neg_cancel,
            C.add_zero, C.add_comm (-1)]
    have hz_q : z ^ q = 1 := by
      unfold z; rw [← primRoot_mul, Nat.mul_comm, primRoot_mul, primRoot_q hq]
      have h1pow : ∀ m : Nat, (1 : C) ^ m = 1 := by
        intro m; induction m with | zero => rfl | succ n ih => rw [C.pow_succ, ih, C.one_mul]
      exact h1pow a
    have hmul0 : (z - 1) * sumC (List.range q) (fun t => primRoot q (t * a)) = 0 := by
      rw [hpow_sum, htele q, hz_q, C.sub_eq_add_neg, C.add_neg_cancel]
    -- `z - 1 ≠ 0` ⇒ `normSq (z - 1) > 0` ⇒ `sum = 0`!
    have hnorm_pos : 0 < C.normSq (z - 1) := by
      have hnn := C.normSq_nonneg (z - 1)
      refine ⟨hnn, fun hle => hzne ?_⟩
      have hz0 : C.normSq (z - 1) = 0 := R.le_antisymm hle hnn
      have hre0 : (z - 1).re * (z - 1).re = 0 := by
        have h1 : (z - 1).re * (z - 1).re ≤ C.normSq (z - 1) := by
          unfold C.normSq
          have := R.add_le_add_left (R.sq_nonneg (z - 1).im) ((z - 1).re * (z - 1).re)
          rwa [R.add_zero] at this
        rw [hz0] at h1; exact R.le_antisymm h1 (R.sq_nonneg _)
      have him0 : (z - 1).im * (z - 1).im = 0 := by
        have h1 : (z - 1).im * (z - 1).im ≤ C.normSq (z - 1) := by
          unfold C.normSq
          have := R.add_le_add_left (R.sq_nonneg (z - 1).re) ((z - 1).im * (z - 1).im)
          rwa [R.add_zero, R.add_comm] at this
        rw [hz0] at h1; exact R.le_antisymm h1 (R.sq_nonneg _)
      have hsq0 : ∀ u : R, u * u = 0 → u = 0 := fun u hu => by
        rcases R.le_total 0 u with h | h
        · by_cases h0 : u = 0
          · exact h0
          · exfalso
            have hlt : 0 < u := ⟨h, fun h' => h0 (R.le_antisymm h' h)⟩
            exact R.ne_of_lt (R.mul_pos hlt hlt) hu.symm
        · by_cases h0 : u = 0
          · exact h0
          · exfalso
            have hnu : 0 < -u := by
              refine ⟨by have := R.neg_le_neg h; rwa [R.neg_zero] at this, fun h' => h0 ?_⟩
              have hz' := R.le_antisymm h' (by have := R.neg_le_neg h; rwa [R.neg_zero] at this)
              have := congrArg (- ·) hz'; rwa [R.neg_neg, R.neg_zero] at this
            have hu' : (-u) * (-u) = 0 := by rwa [R.neg_mul, R.mul_neg, R.neg_neg]
            exact R.ne_of_lt (R.mul_pos hnu hnu) hu'.symm
      have hr := hsq0 _ hre0
      have hi := hsq0 _ him0
      apply C.ext
      · change z.re = 1
        have hr' : z.re - 1 = 0 := hr
        have hrec : z.re = (z.re - 1) + 1 := by rw [R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero]
        rw [hrec, hr', R.zero_add]
      · change z.im = 0
        have hi' : z.im - 0 = 0 := hi
        have hrec : z.im = z.im - 0 := by rw [R.sub_eq_add_neg, R.neg_zero, R.add_zero]
        rw [hrec, hi']
    have hns0 : C.normSq (z - 1) * C.normSq (sumC (List.range q) (fun t => primRoot q (t * a))) = 0 := by
      rw [← C.normSq_mul, hmul0]; unfold C.normSq
      change 0 * 0 + 0 * 0 = 0; rw [R.zero_mul, R.add_zero]
    have hns_sum : C.normSq (sumC (List.range q) (fun t => primRoot q (t * a))) = 0 := by
      let S := sumC (List.range q) (fun t => primRoot q (t * a))
      by_cases h0 : C.normSq S = 0
      · exact h0
      · exfalso
        have hpos : 0 < C.normSq S := ⟨C.normSq_nonneg S, fun hle => h0 (R.le_antisymm hle (C.normSq_nonneg S))⟩
        exact R.ne_of_lt (R.mul_pos hnorm_pos hpos) hns0.symm
    let S := sumC (List.range q) (fun t => primRoot q (t * a))
    have hsq0 : ∀ u : R, u * u = 0 → u = 0 := fun u hu => by
      rcases R.le_total 0 u with h | h
      · by_cases h0 : u = 0; exact h0
        exfalso; exact R.ne_of_lt (R.mul_pos ⟨h, fun h' => h0 (R.le_antisymm h' h)⟩
          ⟨h, fun h' => h0 (R.le_antisymm h' h)⟩) hu.symm
      · by_cases h0 : u = 0; exact h0
        exfalso
        have hnu : 0 < -u := ⟨by have := R.neg_le_neg h; rwa [R.neg_zero] at this, fun h' => h0 (by
          have hz' := R.le_antisymm h' (by have := R.neg_le_neg h; rwa [R.neg_zero] at this)
          have := congrArg (- ·) hz'; rwa [R.neg_neg, R.neg_zero] at this)⟩
        exact R.ne_of_lt (R.mul_pos hnu hnu) (by rwa [R.neg_mul, R.mul_neg, R.neg_neg] : (-u) * (-u) = 0).symm
    have hre0 : S.re * S.re = 0 := by
      have h1 : S.re * S.re ≤ C.normSq S := by
        unfold C.normSq; have := R.add_le_add_left (R.sq_nonneg S.im) (S.re * S.re); rwa [R.add_zero] at this
      rw [hns_sum] at h1; exact R.le_antisymm h1 (R.sq_nonneg _)
    have him0 : S.im * S.im = 0 := by
      have h1 : S.im * S.im ≤ C.normSq S := by
        unfold C.normSq; have := R.add_le_add_left (R.sq_nonneg S.re) (S.im * S.im); rwa [R.add_zero, R.add_comm] at this
      rw [hns_sum] at h1; exact R.le_antisymm h1 (R.sq_nonneg _)
    exact C.ext (hsq0 _ hre0) (hsq0 _ him0)

end AllOrderLasserre
