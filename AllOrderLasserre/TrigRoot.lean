-- SPDX-License-Identifier: Apache-2.0
module

public import AllOrderLasserre.RealTrig

/-!
# Self-Contained `exp(ix)`, `π/2` via Bisection, and Primitive `q`-th Roots of Unity

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, Lean 4.35.0 (`Std` only).

Proves:
- `expI (x : R) : C` with `expI 0 = 1`, `expI (x + y) = expI x * expI y`,
  `expI (-x) = C.conj (expI x)`, and `C.normSq (expI x) = 1`.
- Bisection root `halfPi ∈ [1, 2]` with `cos halfPi = 0`, `sin halfPi = 1`, `expI (4 * halfPi) = 1`.
- Primitive `q`-th root of unity `primRoot q : Nat → C` for every `q ≥ 3` with full
  character orthogonality `sumC (List.range q) (fun t => primRoot q (t * a)) = if a % q = 0 then q else 0`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace AllOrderLasserre

/-! ## Section 1. Clean Reusable Helpers (`Rat`, `R`, `C`, `fact`, `binom`) -/

theorem R.neg_zero : -(0 : R) = 0 := by
  have := R.add_neg_cancel (0 : R); rwa [R.zero_add] at this

theorem rat_mul_inv {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : (a * b)⁻¹ = b⁻¹ * a⁻¹ := by
  have hab : a * b ≠ 0 := by intro h; exact ha (by grind)
  have h1 : (a * b)⁻¹ * (a * b) = 1 := Rat.inv_mul_cancel _ hab
  have h2 : (b⁻¹ * a⁻¹) * (a * b) = 1 := by
    have ha1 := Rat.inv_mul_cancel a ha
    have hb1 := Rat.inv_mul_cancel b hb
    grind
  have h3 : (a * b)⁻¹ * (a * b) = (b⁻¹ * a⁻¹) * (a * b) := h1.trans h2.symm
  have h4 := congrArg (· * (a * b)⁻¹) h3
  have hr := Rat.mul_inv_cancel (a * b) hab
  grind

def sumRat {α : Type} : List α → (α → Rat) → Rat
  | [], _ => 0
  | x :: xs, f => f x + sumRat xs f

theorem sumRat_nil {α : Type} (f : α → Rat) : sumRat [] f = 0 := rfl
theorem sumRat_cons {α : Type} (x : α) (xs : List α) (f : α → Rat) :
    sumRat (x :: xs) f = f x + sumRat xs f := rfl

theorem sumRat_append {α : Type} (L1 L2 : List α) (f : α → Rat) :
    sumRat (L1 ++ L2) f = sumRat L1 f + sumRat L2 f := by
  induction L1 with
  | nil => simp [sumRat]; grind
  | cons x xs ih => simp only [List.cons_append, sumRat, ih]; grind

theorem sumRat_zero {α : Type} (L : List α) : sumRat L (fun _ => (0 : Rat)) = 0 := by
  induction L with
  | nil => rfl
  | cons _ _ ih => simp only [sumRat, ih]; grind

theorem sumRat_congr {α : Type} {L : List α} {f g : α → Rat} (h : ∀ x ∈ L, f x = g x) :
    sumRat L f = sumRat L g := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumRat, h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem sumRat_add {α : Type} (L : List α) (f g : α → Rat) :
    sumRat L (fun x => f x + g x) = sumRat L f + sumRat L g := by
  induction L with
  | nil => simp [sumRat]; grind
  | cons x xs ih => simp only [sumRat, ih]; grind

theorem sumRat_mul_left {α : Type} (c : Rat) (L : List α) (f : α → Rat) :
    sumRat L (fun x => c * f x) = c * sumRat L f := by
  induction L with
  | nil => simp [sumRat]
  | cons x xs ih => simp only [sumRat, ih]; grind

theorem sumRat_mul_right {α : Type} (c : Rat) (L : List α) (f : α → Rat) :
    sumRat L (fun x => f x * c) = sumRat L f * c := by
  induction L with
  | nil => simp [sumRat]
  | cons x xs ih => simp only [sumRat, ih]; grind

theorem sumRat_le {α : Type} {L : List α} {f g : α → Rat} (h : ∀ x ∈ L, f x ≤ g x) :
    sumRat L f ≤ sumRat L g := by
  induction L with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    simp only [sumRat]
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    grind

theorem sumRat_nonneg {α : Type} {L : List α} {f : α → Rat} (h : ∀ x ∈ L, 0 ≤ f x) :
    0 ≤ sumRat L f := by
  have := sumRat_le (L := L) (f := fun _ => (0 : Rat)) (g := f) h
  rwa [sumRat_zero] at this

theorem sumC_append {α : Type} (L1 L2 : List α) (f : α → C) :
    sumC (L1 ++ L2) f = sumC L1 f + sumC L2 f := by
  induction L1 with
  | nil => simp [sumC, C.zero_add]
  | cons x xs ih => simp only [List.cons_append, sumC, ih, C.add_assoc]

theorem sumC_range_succ (M : Nat) (f : Nat → C) :
    sumC (List.range (M + 1)) f = sumC (List.range M) f + f M := by
  rw [List.range_succ, sumC_append]; simp [sumC, C.add_zero]

theorem sumC_range_succ_shift (M : Nat) (f : Nat → C) :
    sumC (List.range (M + 1)) f = f 0 + sumC (List.range M) (fun k => f (k + 1)) := by
  induction M with
  | zero => simp [sumC, C.add_zero]
  | succ m ih => rw [sumC_range_succ (m + 1) f, ih, sumC_range_succ m (fun k => f (k + 1)), C.add_assoc]

theorem sumR_abs_le {α : Type} (L : List α) (f b : α → R)
    (h : ∀ x ∈ L, R.abs_le (f x) (b x)) :
    R.abs_le (sumR L f) (sumR L b) := by
  induction L with
  | nil =>
    simp only [sumR]; unfold R.abs_le; rw [R.neg_zero]; exact ⟨R.le_refl 0, R.le_refl 0⟩
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [sumR]
    exact ⟨by rw [R.neg_add]; exact R.add_le_add hx.1 hxs.1, R.add_le_add hx.2 hxs.2⟩

theorem sumR_ofRat {α : Type} (L : List α) (f : α → Rat) :
    sumR L (fun x => R.ofRat (f x)) = R.ofRat (sumRat L f) := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [sumR, sumRat, ih, R.ofRat_add]

theorem R.abs_le_mul {a b ba bb : R} (ha : R.abs_le a ba) (hb : R.abs_le b bb)
    (_hba : 0 ≤ ba) (hbb : 0 ≤ bb) : R.abs_le (a * b) (ba * bb) := by
  rcases R.le_total 0 a with hap | han
  · exact ⟨by
      have h1 := R.mul_le_mul_of_nonneg_left hb.1 hap; rw [R.mul_neg] at h1
      exact R.le_trans (R.neg_le_neg (R.mul_le_mul_of_nonneg_right ha.2 hbb)) h1,
      R.le_trans (R.mul_le_mul_of_nonneg_left hb.2 hap) (R.mul_le_mul_of_nonneg_right ha.2 hbb)⟩
  · have hna : 0 ≤ -a := by have := R.neg_le_neg han; rwa [R.neg_zero] at this
    have hna_le : -a ≤ ba := by have := R.neg_le_neg ha.1; rwa [R.neg_neg] at this
    constructor
    · have h3 := R.neg_le_neg (R.le_trans (R.mul_le_mul_of_nonneg_left hb.2 hna)
        (R.mul_le_mul_of_nonneg_right hna_le hbb))
      rwa [R.neg_mul, R.neg_neg] at h3
    · have h1 := R.mul_le_mul_of_nonneg_left hb.1 hna
      have h2 := R.neg_le_neg h1
      rw [R.neg_mul, R.neg_neg] at h2
      have h3 : -((-a) * (-bb)) = (-a) * bb := by rw [R.mul_neg, R.neg_neg]
      rw [h3] at h2
      exact R.le_trans h2 (R.mul_le_mul_of_nonneg_right hna_le hbb)

theorem R.abs_le_mono {x a b : R} (hx : R.abs_le x a) (hab : a ≤ b) : R.abs_le x b :=
  ⟨R.le_trans (R.neg_le_neg hab) hx.1, R.le_trans hx.2 hab⟩

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_eq_zero_of_lt {n k : Nat} (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ k' => rfl
  | succ n ih => cases k with
    | zero => omega
    | succ k' => simp [binom, ih (by omega : n < k'), ih (by omega : n < k' + 1)]

theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [binom, ih, binom_eq_zero_of_lt (Nat.lt_succ_self n)]

theorem binom_fact (n k : Nat) (hk : k ≤ n) :
    binom n k * (fact k * fact (n - k)) = fact n := by
  induction n generalizing k with
  | zero => have hk0 : k = 0 := by omega
            subst hk0; decide
  | succ n ih =>
    cases k with
    | zero => simp [binom, fact]
    | succ k =>
      by_cases hkn : k + 1 ≤ n
      · have h1 := ih k (by omega)
        have h2 := ih (k + 1) hkn
        have hsub1 : n + 1 - (k + 1) = n - k := by omega
        have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
        have hf1 : fact (k + 1) = (k + 1) * fact k := rfl
        have hf2 : fact (n - k) = (n - k) * fact (n - (k + 1)) := by
          rw [hsub2]; rfl
        have hrhs : fact (n + 1) = (n + 1) * fact n := rfl
        rw [binom, hsub1, Nat.add_mul, hrhs]
        have t1 : binom n k * (fact (k + 1) * fact (n - k)) = (k + 1) * fact n := by
          rw [hf1]
          calc binom n k * ((k + 1) * fact k * fact (n - k))
              = (k + 1) * (binom n k * (fact k * fact (n - k))) := by grind
            _ = (k + 1) * fact n := by rw [h1]
        have t2 : binom n (k + 1) * (fact (k + 1) * fact (n - k)) = (n - k) * fact n := by
          rw [hf2]
          calc binom n (k + 1) * (fact (k + 1) * ((n - k) * fact (n - (k + 1))))
              = (n - k) * (binom n (k + 1) * (fact (k + 1) * fact (n - (k + 1)))) := by grind
            _ = (n - k) * fact n := by rw [h2]
        rw [t1, t2, ← Nat.add_mul]
        have : (k + 1) + (n - k) = n + 1 := by omega
        rw [this]
      · have heq : k = n := by omega
        subst heq
        simp [binom_self, Nat.sub_self, fact]

theorem R.pow_zero (x : R) : x ^ 0 = 1 := rfl
theorem R.pow_succ (x : R) (n : Nat) : x ^ (n + 1) = x ^ n * x := rfl

theorem R.pow_nonneg {x : R} (hx : 0 ≤ x) (n : Nat) : 0 ≤ x ^ n := by
  induction n with
  | zero => exact (R.ofRat_le_iff 0 1).mpr (by grind)
  | succ n ih => exact R.mul_nonneg ih hx

theorem R.pow_ofRat (q : Rat) (n : Nat) : R.ofRat q ^ n = R.ofRat (q ^ n) := by
  induction n with
  | zero => rw [R.pow_zero, Rat.pow_zero]; rfl
  | succ n ih => rw [R.pow_succ, ih, ← R.ofRat_mul, Rat.pow_succ]

theorem C.pow_zero (z : C) : z ^ 0 = 1 := rfl
theorem C.pow_succ (z : C) (n : Nat) : z ^ (n + 1) = z ^ n * z := rfl

theorem C.pow_add (z : C) (a b : Nat) : z ^ (a + b) = z ^ a * z ^ b := by
  induction b with
  | zero => simp [C.pow_zero, C.mul_one]
  | succ b ih => rw [Nat.add_succ, C.pow_succ, C.pow_succ, ih, C.mul_assoc]

theorem C.mul_pow (a b : C) (n : Nat) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => simp [C.pow_zero, C.one_mul]
  | succ n ih =>
    rw [C.pow_succ, C.pow_succ, C.pow_succ, ih]
    rw [C.mul_assoc, ← C.mul_assoc (b ^ n) a b, C.mul_comm (b ^ n) a,
        C.mul_assoc a (b ^ n) b, ← C.mul_assoc]

theorem C.conj_pow (z : C) (n : Nat) : C.conj (z ^ n) = C.conj z ^ n := by
  induction n with
  | zero => apply C.ext; rfl; exact R.neg_zero
  | succ n ih => rw [C.pow_succ, C.pow_succ, C.conj_mul, ih]

theorem C.ofR_pow (x : R) (n : Nat) : C.ofR x ^ n = C.ofR (x ^ n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [C.pow_succ, R.pow_succ, ih, C.ofR_mul]

theorem C.ofRat_mul_C (q : Rat) (z : C) :
    C.ofRat q * z = ⟨R.ofRat q * z.re, R.ofRat q * z.im⟩ := by
  apply C.ext
  · change R.ofRat q * z.re - 0 * z.im = R.ofRat q * z.re
    rw [R.zero_mul, R.sub_eq_add_neg, R.neg_zero, R.add_zero]
  · change R.ofRat q * z.im + 0 * z.re = R.ofRat q * z.im
    rw [R.zero_mul, R.add_zero]

theorem C.ofRat_mul_ofRat (p q : Rat) : C.ofRat (p * q) = C.ofRat p * C.ofRat q := by
  change C.ofR (R.ofRat (p * q)) = C.ofR (R.ofRat p) * C.ofR (R.ofRat q)
  rw [R.ofRat_mul, C.ofR_mul]

theorem C.ofRat_add_ofRat (p q : Rat) : C.ofRat (p + q) = C.ofRat p + C.ofRat q := by
  change C.ofR (R.ofRat (p + q)) = C.ofR (R.ofRat p) + C.ofR (R.ofRat q)
  rw [R.ofRat_add, C.ofR_add]

theorem C.ofRat_one : C.ofRat 1 = 1 := rfl

theorem C.binom_pow (a b : C) (n : Nat) :
    (a + b) ^ n = sumC (List.range (n + 1)) (fun k =>
      C.ofRat (binom n k : Rat) * (a ^ k * b ^ (n - k))) := by
  have hcast1 : ((1 : Nat) : Rat) = 1 := rfl
  induction n with
  | zero =>
    simp only [List.range_succ, List.range_zero, List.nil_append, sumC, C.pow_zero,
      binom, Nat.sub_self, C.mul_one, C.add_zero, hcast1, C.ofRat_one]
  | succ n ih =>
    rw [C.pow_succ, ih, C.mul_add, ← sumC_mul_right a, ← sumC_mul_right b]
    have hSa : sumC (List.range (n + 1)) (fun k => C.ofRat (binom n k : Rat) * (a ^ k * b ^ (n - k)) * a) =
        sumC (List.range n) (fun k => C.ofRat (binom n k : Rat) * (a ^ (k + 1) * b ^ (n - k))) +
        C.ofRat 1 * (a ^ (n + 1) * b ^ 0) := by
      rw [sumC_range_succ]
      congr 1
      · apply sumC_congr; intro k _
        rw [C.mul_assoc, C.pow_succ a k]
        congr 1
        rw [C.mul_assoc, C.mul_comm (b ^ (n - k)) a, ← C.mul_assoc]
      · simp only [binom_self, hcast1, Nat.sub_self, C.pow_zero, C.mul_one, C.pow_succ a n]
        rw [C.mul_assoc]
    have hSb : sumC (List.range (n + 1)) (fun k => C.ofRat (binom n k : Rat) * (a ^ k * b ^ (n - k)) * b) =
        C.ofRat 1 * (a ^ 0 * b ^ (n + 1)) +
        sumC (List.range n) (fun k => C.ofRat (binom n (k + 1) : Rat) * (a ^ (k + 1) * b ^ (n - k))) := by
      rw [sumC_range_succ_shift]
      congr 1
      · simp only [binom, hcast1, Nat.sub_zero, C.pow_zero, C.one_mul, C.pow_succ b n]
        rw [C.mul_assoc]
      · apply sumC_congr; intro k hk
        have hkn : k < n := List.mem_range.mp hk
        have hsub : n - (k + 1) + 1 = n - k := by omega
        rw [C.mul_assoc, C.mul_assoc (a ^ (k + 1)), ← C.pow_succ b (n - (k + 1)), hsub]
    rw [hSa, hSb]
    have hmid : sumC (List.range n) (fun k => C.ofRat (binom n k : Rat) * (a ^ (k + 1) * b ^ (n - k))) +
        sumC (List.range n) (fun k => C.ofRat (binom n (k + 1) : Rat) * (a ^ (k + 1) * b ^ (n - k))) =
        sumC (List.range n) (fun k => C.ofRat (binom (n + 1) (k + 1) : Rat) * (a ^ (k + 1) * b ^ (n + 1 - (k + 1)))) := by
      rw [← sumC_add]
      apply sumC_congr; intro k _
      rw [← C.add_mul, ← C.ofRat_add_ofRat, ← Rat.natCast_add]
      have hsub : n + 1 - (k + 1) = n - k := by omega
      rw [hsub]; rfl
    have hRHS : sumC (List.range (n + 2)) (fun k => C.ofRat (binom (n + 1) k : Rat) * (a ^ k * b ^ (n + 1 - k))) =
        (C.ofRat 1 * (a ^ 0 * b ^ (n + 1)) +
        sumC (List.range n) (fun k => C.ofRat (binom (n + 1) (k + 1) : Rat) * (a ^ (k + 1) * b ^ (n + 1 - (k + 1))))) +
        C.ofRat 1 * (a ^ (n + 1) * b ^ 0) := by
      rw [sumC_range_succ_shift (n + 1), sumC_range_succ n]
      have hnn1 : binom (n + 1) (n + 1) = 1 := binom_self (n + 1)
      have hn0 : binom (n + 1) 0 = 1 := rfl
      rw [hn0, hnn1, Nat.sub_zero, Nat.sub_self, hcast1, C.add_assoc]
    rw [hRHS, ← hmid]
    have hrearr : ∀ u v w t : C, (u + v) + (w + t) = (w + (u + t)) + v := by
      intro u v w t
      rw [C.add_assoc, C.add_comm v (w + t), ← C.add_assoc u (w + t) v,
          ← C.add_assoc u w t, C.add_comm u w, C.add_assoc w u t]
    exact hrearr _ _ _ _

/-! ## Section 2. `expI (x) = cos(x) + i sin(x)` Power Series -/

def expITerm (x : R) (n : Nat) : C :=
  C.ofRat ((1 : Rat) / (fact n : Rat)) * (C.I * C.ofR x) ^ n

def expISum (x : R) (N : Nat) : C :=
  sumC (List.range N) (expITerm x)

theorem expITerm_bound {x : R} {B : Nat} (hx : R.abs_le x (R.ofNat B)) (n : Nat) :
    R.abs_le (expITerm x n).re (R.ofRat ((B : Rat) ^ n / (fact n : Rat))) ∧
    R.abs_le (expITerm x n).im (R.ofRat ((B : Rat) ^ n / (fact n : Rat))) := by
  have hBnn : 0 ≤ R.ofNat B := (R.ofRat_le_iff 0 _).mpr Rat.natCast_nonneg
  have hneg1_le_1 : (-1 : R) ≤ 1 := by
    rw [← R.ofRat_one, ← R.ofRat_neg, R.ofRat_le_iff]; grind
  have hneg1_le_0 : (-1 : R) ≤ 0 := by
    rw [← R.ofRat_one, ← R.ofRat_neg, ← R.ofRat_zero, R.ofRat_le_iff]; grind
  have h0_le_1 : (0 : R) ≤ 1 := by
    rw [← R.ofRat_zero, ← R.ofRat_one, R.ofRat_le_iff]; grind
  have hpow : ∀ k : Nat, R.abs_le (x ^ k) (R.ofNat B ^ k) := by
    intro k; induction k with
    | zero =>
      rw [R.pow_zero, R.pow_zero]
      exact ⟨hneg1_le_1, R.le_refl 1⟩
    | succ k ih =>
      rw [R.pow_succ, R.pow_succ]
      exact R.abs_le_mul ih hx (R.pow_nonneg hBnn k) hBnn
  have hIabs : ∀ k : Nat, R.abs_le (C.I ^ k).re 1 ∧ R.abs_le (C.I ^ k).im 1 := by
    intro k; induction k with
    | zero =>
      exact ⟨⟨hneg1_le_1, R.le_refl 1⟩, ⟨hneg1_le_0, h0_le_1⟩⟩
    | succ k ih =>
      constructor
      · change R.abs_le ((C.I ^ k).re * 0 - (C.I ^ k).im * 1) 1
        have heq : (C.I ^ k).re * 0 - (C.I ^ k).im * 1 = -(C.I ^ k).im := by
          rw [R.mul_zero, R.mul_one, R.sub_eq_add_neg, R.zero_add]
        rw [heq]
        exact ⟨R.neg_le_neg ih.2.2, by have := R.neg_le_neg ih.2.1; rwa [R.neg_neg] at this⟩
      · change R.abs_le ((C.I ^ k).re * 1 + (C.I ^ k).im * 0) 1
        have heq : (C.I ^ k).re * 1 + (C.I ^ k).im * 0 = (C.I ^ k).re := by
          rw [R.mul_one, R.mul_zero, R.add_zero]
        rw [heq]; exact ih.1
  have hterm : expITerm x n =
      ⟨R.ofRat ((1 : Rat) / (fact n : Rat)) * ((C.I ^ n).re * (x ^ n)),
       R.ofRat ((1 : Rat) / (fact n : Rat)) * ((C.I ^ n).im * (x ^ n))⟩ := by
    unfold expITerm
    rw [C.mul_pow, C.ofR_pow, C.ofRat_mul_C]
    apply C.ext
    · change R.ofRat _ * ((C.I ^ n).re * x ^ n - (C.I ^ n).im * 0) = _
      rw [R.mul_zero, R.sub_eq_add_neg, R.neg_zero, R.add_zero]
    · change R.ofRat _ * ((C.I ^ n).re * 0 + (C.I ^ n).im * x ^ n) = _
      rw [R.mul_zero, R.zero_add]
  have hinv_nn : (0 : R) ≤ R.ofRat ((1 : Rat) / (fact n : Rat)) := by
    rw [← R.ofRat_zero, R.ofRat_le_iff]
    exact Rat.le_of_lt (rat_div_pos (by decide) (rat_natCast_pos (fact_pos n)))
  have hbound_eq : R.ofRat ((1 : Rat) / (fact n : Rat)) * (1 * R.ofNat B ^ n) =
      R.ofRat ((B : Rat) ^ n / (fact n : Rat)) := by
    rw [R.one_mul]; unfold R.ofNat
    rw [R.pow_ofRat, ← R.ofRat_mul]
    congr 1; grind
  have h1_nn : (0 : R) ≤ 1 := (R.ofRat_le_iff 0 1).mpr (by grind)
  have hBn_nn : 0 ≤ R.ofNat B ^ n := R.pow_nonneg hBnn n
  have hscale : ∀ {u b : R}, R.abs_le u b →
      R.abs_le (R.ofRat ((1 : Rat) / (fact n : Rat)) * u)
               (R.ofRat ((1 : Rat) / (fact n : Rat)) * b) := fun hu =>
    ⟨by have := R.mul_le_mul_of_nonneg_left hu.1 hinv_nn; rwa [R.mul_neg] at this,
     R.mul_le_mul_of_nonneg_left hu.2 hinv_nn⟩
  rw [hterm, ← hbound_eq]
  exact ⟨hscale (R.abs_le_mul (hIabs n).1 (hpow n) h1_nn hBn_nn),
         hscale (R.abs_le_mul (hIabs n).2 (hpow n) h1_nn hBn_nn)⟩

theorem half_nonneg : (0 : Rat) ≤ (1 : Rat) / 2 := by grind
theorem half_pow_nonneg (m : Nat) : (0 : Rat) ≤ ((1 : Rat) / 2) ^ m := Rat.pow_nonneg half_nonneg

theorem half_pow_add (a b : Nat) :
    ((1 : Rat) / 2) ^ (a + b) = ((1 : Rat) / 2) ^ a * ((1 : Rat) / 2) ^ b := by
  induction b with
  | zero => simp [Rat.pow_zero, Rat.mul_one]
  | succ b ih => rw [Nat.add_succ, Rat.pow_succ, Rat.pow_succ, ih, Rat.mul_assoc]

theorem half_pow_mono {a b : Nat} (h : a ≤ b) : ((1 : Rat) / 2) ^ b ≤ ((1 : Rat) / 2) ^ a := by
  have hd : b = a + (b - a) := by omega
  rw [hd]; clear h hd
  induction (b - a) with
  | zero => simp
  | succ t iht =>
    rw [Nat.add_succ, Rat.pow_succ]
    calc ((1 : Rat) / 2) ^ (a + t) * ((1 : Rat) / 2)
        ≤ ((1 : Rat) / 2) ^ (a + t) * 1 := Rat.mul_le_mul_of_nonneg_left (by grind) (half_pow_nonneg _)
      _ = ((1 : Rat) / 2) ^ (a + t) := Rat.mul_one _
      _ ≤ ((1 : Rat) / 2) ^ a := iht

theorem pow_div_fact_nonneg (B i : Nat) : (0 : Rat) ≤ (B : Rat) ^ i / (fact i : Rat) := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg (Rat.pow_nonneg Rat.natCast_nonneg)
    (Rat.le_of_lt (Rat.inv_pos.mpr (rat_natCast_pos (fact_pos i))))

theorem pow_div_fact_geo (B m : Nat) :
    ((B : Rat) ^ (2 * B + m) / (fact (2 * B + m) : Rat)) ≤
      ((B : Rat) ^ (2 * B) / (fact (2 * B) : Rat)) * ((1 : Rat) / 2) ^ m := by
  induction m with
  | zero => simp only [Nat.add_zero, Rat.pow_zero, Rat.mul_one]; exact Rat.le_refl
  | succ m ih =>
    have hstep : 2 * B + (m + 1) = (2 * B + m) + 1 := by omega
    rw [hstep, Rat.pow_succ, Rat.pow_succ]
    have hf : fact ((2 * B + m) + 1) = ((2 * B + m) + 1) * fact (2 * B + m) := rfl
    rw [hf, Rat.natCast_mul]
    have hpos : (0 : Rat) < (((2 * B + m) + 1 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos _)
    have hratio : (B : Rat) / (((2 * B + m) + 1 : Nat) : Rat) ≤ (1 : Rat) / 2 := by
      have hcast : (2 : Rat) * (B : Rat) ≤ (((2 * B + m) + 1 : Nat) : Rat) := by
        have h' : ((2 * B : Nat) : Rat) ≤ (((2 * B + m) + 1 : Nat) : Rat) := rat_natCast_le.mpr (by omega)
        simpa [Rat.natCast_mul] using h'
      rw [Rat.div_def, Rat.div_def, Rat.one_mul]
      have hm1 := Rat.mul_le_mul_of_nonneg_right hcast (Rat.le_of_lt (Rat.inv_pos.mpr hpos))
      rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt hpos)] at hm1
      have h2inv : (0 : Rat) ≤ (2 : Rat)⁻¹ := by grind
      have hm2 := Rat.mul_le_mul_of_nonneg_left hm1 h2inv
      have h2cancel : (2 : Rat)⁻¹ * (2 : Rat) = 1 := Rat.inv_mul_cancel 2 (by decide)
      have hlhs : (2 : Rat)⁻¹ * ((2 : Rat) * (B : Rat) * (((2 * B + m) + 1 : Nat) : Rat)⁻¹) =
          (B : Rat) * (((2 * B + m) + 1 : Nat) : Rat)⁻¹ := by grind
      rw [hlhs, Rat.mul_one] at hm2
      exact hm2
    have hsplit : ((B : Rat) ^ (2 * B + m) * (B : Rat)) /
        ((((2 * B + m) + 1 : Nat) : Rat) * (fact (2 * B + m) : Rat)) =
        ((B : Rat) ^ (2 * B + m) / (fact (2 * B + m) : Rat)) *
        ((B : Rat) / (((2 * B + m) + 1 : Nat) : Rat)) := by
      have hfne : (fact (2 * B + m) : Rat) ≠ 0 := Rat.ne_of_gt (rat_natCast_pos (fact_pos _))
      have hdne : (((2 * B + m) + 1 : Nat) : Rat) ≠ 0 := Rat.ne_of_gt hpos
      rw [Rat.div_def, Rat.div_def, Rat.div_def, rat_mul_inv hdne hfne]
      grind
    rw [hsplit]
    calc ((B : Rat) ^ (2 * B + m) / (fact (2 * B + m) : Rat)) * ((B : Rat) / (((2 * B + m) + 1 : Nat) : Rat))
        ≤ ((B : Rat) ^ (2 * B + m) / (fact (2 * B + m) : Rat)) * ((1 : Rat) / 2) :=
          Rat.mul_le_mul_of_nonneg_left hratio (pow_div_fact_nonneg B _)
      _ ≤ ((B : Rat) ^ (2 * B) / (fact (2 * B) : Rat)) * ((1 : Rat) / 2) ^ m * ((1 : Rat) / 2) :=
          Rat.mul_le_mul_of_nonneg_right ih half_nonneg
      _ = ((B : Rat) ^ (2 * B) / (fact (2 * B) : Rat)) * (((1 : Rat) / 2) ^ m * ((1 : Rat) / 2)) :=
          Rat.mul_assoc _ _ _

theorem sumRat_half_pow (k : Nat) :
    sumRat (List.range k) (fun i => ((1 : Rat) / 2) ^ i) ≤ 2 := by
  have hexact : sumRat (List.range k) (fun i => ((1 : Rat) / 2) ^ i) =
      2 - 2 * ((1 : Rat) / 2) ^ k := by
    induction k with
    | zero => simp [sumRat]; grind
    | succ k ih =>
      rw [List.range_succ, sumRat_append, ih]; simp only [sumRat, Rat.pow_succ]; grind
  rw [hexact]
  have hnn := half_pow_nonneg k
  grind

theorem two_pow_ge (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih => have : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
                 omega

theorem half_pow_le_invNat (k : Nat) : ((1 : Rat) / 2) ^ (k + 1) ≤ invNat k := by
  have hpos1 : (0 : Rat) < ((k + 1 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos k)
  have hpos2 : (0 : Rat) < ((2 ^ (k + 1) : Nat) : Rat) := rat_natCast_pos (Nat.pow_pos (by decide))
  have hcast : ((k + 1 : Nat) : Rat) ≤ ((2 ^ (k + 1) : Nat) : Rat) :=
    rat_natCast_le.mpr (Nat.le_of_lt (two_pow_ge (k + 1)))
  have hpow : ∀ m : Nat, ((1 : Rat) / 2) ^ m = ((2 ^ m : Nat) : Rat)⁻¹ := by
    intro m; induction m with
    | zero => rw [Rat.pow_zero, Nat.pow_zero]; exact (Rat.inv_mul_cancel 1 (by decide) |> fun h => by grind)
    | succ m ih =>
      rw [Rat.pow_succ, ih, Nat.pow_succ, Rat.natCast_mul]
      have hne1 : ((2 ^ m : Nat) : Rat) ≠ 0 := Rat.ne_of_gt (rat_natCast_pos (Nat.pow_pos (by decide)))
      have hne2 : ((2 : Nat) : Rat) ≠ 0 := Rat.ne_of_gt (rat_natCast_pos (by decide))
      rw [rat_mul_inv hne1 hne2]
      have h2 : ((1 : Rat) / 2) = ((2 : Nat) : Rat)⁻¹ := by rw [Rat.div_def, Rat.one_mul]; rfl
      rw [h2, Rat.mul_comm]
  rw [hpow (k + 1)]; unfold invNat; rw [Rat.div_def, Rat.one_mul]
  have hm := Rat.mul_le_mul_of_nonneg_left hcast (Rat.le_of_lt (Rat.inv_pos.mpr hpos2))
  rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt hpos2)] at hm
  have hm2 := Rat.mul_le_mul_of_nonneg_right hm (Rat.le_of_lt (Rat.inv_pos.mpr hpos1))
  rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt hpos1), Rat.mul_one, Rat.one_mul] at hm2
  exact hm2

theorem coeff_half_pow_le_invNat (C0 : Rat) (k : Nat) :
    ∃ m0 : Nat, C0 * ((1 : Rat) / 2) ^ m0 ≤ invNat k := by
  obtain ⟨M, hM⟩ := rat_nat_bound C0
  let m0 := (M + 1) * (k + 1)
  refine ⟨m0, ?_⟩
  have h1 := (rat_abs_le_iff _ _).mp hM
  have h2 : C0 ≤ ((M + 1 : Nat) : Rat) := by
    have h3 : (M : Rat) ≤ ((M + 1 : Nat) : Rat) := rat_natCast_le.mpr (Nat.le_succ M); grind
  have hm0_pos : 0 < m0 := Nat.mul_pos (Nat.succ_pos M) (Nat.succ_pos k)
  have hhalf : ((1 : Rat) / 2) ^ m0 ≤ invNat (m0 - 1) := by
    have heq : (m0 - 1) + 1 = m0 := by omega
    have h := half_pow_le_invNat (m0 - 1); rwa [heq] at h
  have hprod : ((M + 1 : Nat) : Rat) * invNat (m0 - 1) = invNat k := by
    have heq : (m0 - 1) + 1 = (M + 1) * (k + 1) := by omega
    unfold invNat
    rw [heq, Rat.natCast_mul, Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul]
    have hne1 : ((M + 1 : Nat) : Rat) ≠ 0 := Rat.ne_of_gt (rat_natCast_pos (Nat.succ_pos M))
    have hne2 : ((k + 1 : Nat) : Rat) ≠ 0 := Rat.ne_of_gt (rat_natCast_pos (Nat.succ_pos k))
    rw [rat_mul_inv hne1 hne2]
    have hmul : ((M + 1 : Nat) : Rat) * (((k + 1 : Nat) : Rat)⁻¹ * ((M + 1 : Nat) : Rat)⁻¹) =
        (((M + 1 : Nat) : Rat) * ((M + 1 : Nat) : Rat)⁻¹) * ((k + 1 : Nat) : Rat)⁻¹ := by grind
    rw [hmul, Rat.mul_inv_cancel _ hne1, Rat.one_mul]
  calc C0 * ((1 : Rat) / 2) ^ m0
      ≤ ((M + 1 : Nat) : Rat) * ((1 : Rat) / 2) ^ m0 :=
        Rat.mul_le_mul_of_nonneg_right h2 (half_pow_nonneg m0)
    _ ≤ ((M + 1 : Nat) : Rat) * invNat (m0 - 1) :=
        Rat.mul_le_mul_of_nonneg_left hhalf Rat.natCast_nonneg
    _ = invNat k := hprod

theorem R.exists_nat_bound (x : R) : ∃ B : Nat, R.abs_le x (R.ofNat B) := by
  induction x using Quotient.ind with | _ x =>
  obtain ⟨B, _, hB⟩ := x.bounded
  refine ⟨B, ?_, ?_⟩
  · change CSeq.le (CSeq.neg (CSeq.ofRat (B : Rat))) x
    intro k; refine ⟨0, fun n _ => ?_⟩
    change -(B : Rat) ≤ x.seq n + invNat k
    have h1 := (rat_abs_le_iff _ _).mp (hB n); have h2 := invNat_nonneg k; grind
  · change CSeq.le x (CSeq.ofRat (B : Rat))
    intro k; refine ⟨0, fun n _ => ?_⟩
    change x.seq n ≤ (B : Rat) + invNat k
    have h1 := (rat_abs_le_iff _ _).mp (hB n); have h2 := invNat_nonneg k; grind

theorem expISum_tail_bound {x : R} {B : Nat} (hx : R.abs_le x (R.ofNat B)) (m d : Nat) :
    let K := (B : Rat) ^ (2 * B) / (fact (2 * B) : Rat)
    let diff := expISum x (2 * B + m + d) - expISum x (2 * B + m)
    R.abs_le diff.re (R.ofRat (2 * K * ((1 : Rat) / 2) ^ m)) ∧
    R.abs_le diff.im (R.ofRat (2 * K * ((1 : Rat) / 2) ^ m)) := by
  intro K diff
  have hsplit : expISum x (2 * B + m + d) - expISum x (2 * B + m) =
      sumC (List.range d) (fun i => expITerm x (2 * B + m + i)) := by
    clear hx K diff
    induction d with
    | zero => simp only [Nat.add_zero, List.range_zero, sumC, C.sub_eq_add_neg, C.add_neg_cancel]
    | succ d ih =>
      have h1 : 2 * B + m + (d + 1) = (2 * B + m + d) + 1 := by omega
      unfold expISum at ih ⊢
      rw [h1, sumC_range_succ, sumC_range_succ d, C.sub_eq_add_neg, C.add_assoc,
          C.add_comm (expITerm x _) (-sumC _ _), ← C.add_assoc, ← C.sub_eq_add_neg, ih]
  have hsum_le : sumRat (List.range d) (fun i => (B : Rat) ^ (2 * B + m + i) / (fact (2 * B + m + i) : Rat)) ≤
      2 * K * ((1 : Rat) / 2) ^ m := by
    have hKnn : (0 : Rat) ≤ K * ((1 : Rat) / 2) ^ m :=
      Rat.mul_nonneg (pow_div_fact_nonneg B (2 * B)) (half_pow_nonneg m)
    calc sumRat (List.range d) (fun i => (B : Rat) ^ (2 * B + m + i) / (fact (2 * B + m + i) : Rat))
        ≤ sumRat (List.range d) (fun i => (K * ((1 : Rat) / 2) ^ m) * ((1 : Rat) / 2) ^ i) :=
          sumRat_le (fun i _ => by
            have h1 := pow_div_fact_geo B (m + i)
            have heq : 2 * B + (m + i) = 2 * B + m + i := by omega
            rw [heq, half_pow_add, ← Rat.mul_assoc] at h1; exact h1)
      _ = (K * ((1 : Rat) / 2) ^ m) * sumRat (List.range d) (fun i => ((1 : Rat) / 2) ^ i) :=
          sumRat_mul_left _ _ _
      _ ≤ (K * ((1 : Rat) / 2) ^ m) * 2 := Rat.mul_le_mul_of_nonneg_left (sumRat_half_pow d) hKnn
      _ = 2 * K * ((1 : Rat) / 2) ^ m := by grind
  have hRle := (R.ofRat_le_iff _ _).mpr hsum_le
  have hre_abs : R.abs_le diff.re (R.ofRat (sumRat (List.range d) (fun i =>
      (B : Rat) ^ (2 * B + m + i) / (fact (2 * B + m + i) : Rat)))) := by
    change R.abs_le (expISum x (2 * B + m + d) - expISum x (2 * B + m)).re _
    rw [hsplit, sumC_re, ← sumR_ofRat]
    exact sumR_abs_le _ _ _ (fun i _ => (expITerm_bound hx (2 * B + m + i)).1)
  have him_abs : R.abs_le diff.im (R.ofRat (sumRat (List.range d) (fun i =>
      (B : Rat) ^ (2 * B + m + i) / (fact (2 * B + m + i) : Rat)))) := by
    change R.abs_le (expISum x (2 * B + m + d) - expISum x (2 * B + m)).im _
    rw [hsplit, sumC_im, ← sumR_ofRat]
    exact sumR_abs_le _ _ _ (fun i _ => (expITerm_bound hx (2 * B + m + i)).2)
  exact ⟨R.abs_le_mono hre_abs hRle, R.abs_le_mono him_abs hRle⟩

theorem expISum_cauchy_both (x : R) :
    IsCauchyR (fun N => (expISum x N).re) ∧ IsCauchyR (fun N => (expISum x N).im) := by
  obtain ⟨B, hB⟩ := R.exists_nat_bound x
  let K := (B : Rat) ^ (2 * B) / (fact (2 * B) : Rat)
  have hKnn : (0 : Rat) ≤ 2 * K := Rat.mul_nonneg (by grind) (pow_div_fact_nonneg B (2 * B))
  have hboth : ∀ k : Nat, ∃ N0 : Nat, ∀ a b : Nat, N0 ≤ a → N0 ≤ b →
      R.abs_le ((expISum x a).re - (expISum x b).re) (R.ofRat (invNat k)) ∧
      R.abs_le ((expISum x a).im - (expISum x b).im) (R.ofRat (invNat k)) := by
    intro k
    obtain ⟨m0, hm0⟩ := coeff_half_pow_le_invNat (2 * K) k
    refine ⟨2 * B + m0, fun a b ha hb => ?_⟩
    by_cases hab : b ≤ a
    · have h1 := expISum_tail_bound hB (b - 2 * B) (a - b)
      have h1a : 2 * B + (b - 2 * B) = b := by omega
      have h1b : b + (a - b) = a := by omega
      rw [h1a, h1b] at h1
      have hle : R.ofRat (2 * K * ((1 : Rat) / 2) ^ (b - 2 * B)) ≤ R.ofRat (invNat k) :=
        (R.ofRat_le_iff _ _).mpr (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left
          (half_pow_mono (by omega : m0 ≤ b - 2 * B)) hKnn) hm0)
      exact ⟨R.abs_le_mono h1.1 hle, R.abs_le_mono h1.2 hle⟩
    · have h1 := expISum_tail_bound hB (a - 2 * B) (b - a)
      have h1a : 2 * B + (a - 2 * B) = a := by omega
      have h1b : a + (b - a) = b := by omega
      rw [h1a, h1b] at h1
      have hle : R.ofRat (2 * K * ((1 : Rat) / 2) ^ (a - 2 * B)) ≤ R.ofRat (invNat k) :=
        (R.ofRat_le_iff _ _).mpr (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left
          (half_pow_mono (by omega : m0 ≤ a - 2 * B)) hKnn) hm0)
      have hre_neg : (expISum x a).re - (expISum x b).re = -((expISum x b - expISum x a).re) := by
        change (expISum x a).re - (expISum x b).re = -((expISum x b).re - (expISum x a).re)
        rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm]
      have him_neg : (expISum x a).im - (expISum x b).im = -((expISum x b - expISum x a).im) := by
        change (expISum x a).im - (expISum x b).im = -((expISum x b).im - (expISum x a).im)
        rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm]
      have hneg_abs : ∀ {u bound : R}, R.abs_le u bound → R.abs_le (-u) bound := fun h =>
        ⟨R.neg_le_neg h.2, by have := R.neg_le_neg h.1; rwa [R.neg_neg] at this⟩
      rw [hre_neg, him_neg]
      exact ⟨hneg_abs (R.abs_le_mono h1.1 hle), hneg_abs (R.abs_le_mono h1.2 hle)⟩
  exact ⟨fun k => let ⟨N0, hN0⟩ := hboth k; ⟨N0, fun a b ha hb => (hN0 a b ha hb).1⟩,
         fun k => let ⟨N0, hN0⟩ := hboth k; ⟨N0, fun a b ha hb => (hN0 a b ha hb).2⟩⟩

noncomputable def expI (x : R) : C :=
  ⟨R.lim (fun N => (expISum x N).re) (expISum_cauchy_both x).1,
   R.lim (fun N => (expISum x N).im) (expISum_cauchy_both x).2⟩

noncomputable def cos (x : R) : R := (expI x).re
noncomputable def sin (x : R) : R := (expI x).im

theorem expI_zero : expI 0 = 1 := by
  have hsum : ∀ N : Nat, 1 ≤ N → expISum 0 N = 1 := by
    intro N hN
    cases N with
    | zero => omega
    | succ N =>
      induction N with
      | zero =>
        simp only [expISum, List.range_succ, List.range_zero, List.nil_append, sumC, expITerm,
          fact, C.pow_zero, C.mul_one, C.add_zero]
        apply C.ext
        · change R.ofRat ((1 : Rat) / ((1 : Nat) : Rat)) = R.ofRat 1
          congr 1; grind
        · rfl
      | succ m ih =>
        unfold expISum at ih ⊢
        rw [sumC_range_succ, ih (by omega)]
        have hzero : expITerm 0 (m + 1) = 0 := by
          unfold expITerm; rw [C.pow_succ]
          have h0 : C.I * C.ofR 0 = 0 := C.mul_zero C.I
          rw [h0, C.mul_zero, C.mul_zero]
        rw [hzero, C.add_zero]
  have hconst : ∀ (a : R) (k : Nat), R.abs_le (a - a) (R.ofRat (invNat k)) := fun a k => by
    rw [R.sub_self]
    have hnn : (0 : R) ≤ R.ofRat (invNat k) := (R.ofRat_le_iff 0 _).mpr (invNat_nonneg k)
    exact ⟨by have := R.neg_le_neg hnn; rwa [R.neg_zero] at this, hnn⟩
  apply C.ext
  · change R.lim (fun N => (expISum 0 N).re) (expISum_cauchy_both 0).1 = 1
    exact R.lim_unique (R.lim_spec _ _) (fun k => ⟨1, fun n hn => by rw [hsum n hn]; exact hconst 1 k⟩)
  · change R.lim (fun N => (expISum 0 N).im) (expISum_cauchy_both 0).2 = 0
    exact R.lim_unique (R.lim_spec _ _) (fun k => ⟨1, fun n hn => by rw [hsum n hn]; exact hconst 0 k⟩)

theorem expI_neg (x : R) : expI (-x) = C.conj (expI x) := by
  have hsum : ∀ N : Nat, expISum (-x) N = C.conj (expISum x N) := by
    intro N; unfold expISum; rw [sumC_conj]
    apply sumC_congr; intro n _
    unfold expITerm; rw [C.conj_mul, C.conj_pow]
    have hcrat : C.conj (C.ofRat ((1 : Rat) / (fact n : Rat))) = C.ofRat ((1 : Rat) / (fact n : Rat)) :=
      C.conj_ofR _
    have hcix : C.conj (C.I * C.ofR x) = C.I * C.ofR (-x) := by
      apply C.ext
      · change 0 * x - 1 * 0 = 0 * (-x) - 1 * 0; rw [R.zero_mul, R.zero_mul]
      · change -(0 * 0 + 1 * x) = 0 * 0 + 1 * (-x)
        rw [R.zero_mul, R.zero_add, R.zero_add, R.one_mul, R.one_mul]
    rw [hcrat, hcix]
  apply C.ext
  · change R.lim (fun N => (expISum (-x) N).re) (expISum_cauchy_both (-x)).1 = (expI x).re
    apply R.lim_unique (R.lim_spec _ _)
    intro k; obtain ⟨N, hN⟩ := R.lim_spec (fun n => (expISum x n).re) (expISum_cauchy_both x).1 k
    exact ⟨N, fun n hn => by rw [hsum n]; exact hN n hn⟩
  · change R.lim (fun N => (expISum (-x) N).im) (expISum_cauchy_both (-x)).2 = -(expI x).im
    apply R.lim_unique (R.lim_spec _ _)
    intro k; obtain ⟨N, hN⟩ := R.lim_spec (fun n => (expISum x n).im) (expISum_cauchy_both x).2 k
    refine ⟨N, fun n hn => ?_⟩
    rw [hsum n]
    change R.abs_le (-(expISum x n).im - -(expI x).im) (R.ofRat (invNat k))
    have heq : -(expISum x n).im - -(expI x).im = -((expISum x n).im - (expI x).im) := by
      rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg]
    rw [heq]; have h := hN n hn
    exact ⟨R.neg_le_neg h.2, by have := R.neg_le_neg h.1; rwa [R.neg_neg] at this⟩

theorem R.lim_mul {u v : Nat → R} {Lu Lv : R}
    (hu : ∀ k, ∃ N, ∀ n, N ≤ n → R.abs_le (u n - Lu) (R.ofRat (invNat k)))
    (hv : ∀ k, ∃ N, ∀ n, N ≤ n → R.abs_le (v n - Lv) (R.ofRat (invNat k))) :
    ∀ k, ∃ N, ∀ n, N ≤ n → R.abs_le (u n * v n - Lu * Lv) (R.ofRat (invNat k)) := by
  obtain ⟨Bu, hBu⟩ := R.exists_nat_bound Lu
  obtain ⟨Bv, hBv⟩ := R.exists_nat_bound Lv
  let M := max (Bu + 1) (Bv + 1)
  intro k
  let k' := 2 * M * (k + 1)
  obtain ⟨N1, h1⟩ := hu k'
  obtain ⟨N2, h2⟩ := hv k'
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have hdu := h1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hdv := h2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hvn_abs : R.abs_le (v n) (R.ofNat M) := by
    have hinv1 : R.ofRat (invNat k') ≤ 1 := (R.ofRat_le_iff _ _).mpr (by
      have := invNat_le_invNat (Nat.zero_le k'); rwa [invNat_zero] at this)
    have hBvM : R.ofNat Bv + 1 ≤ R.ofNat M := by
      unfold R.ofNat
      rw [← R.ofRat_one, ← R.ofRat_add, R.ofRat_le_iff]
      have : ((Bv : Rat) + 1) = ((Bv + 1 : Nat) : Rat) := by rw [Rat.natCast_add]; rfl
      rw [this]; exact rat_natCast_le.mpr (Nat.le_max_right _ _)
    have hid : v n = (v n - Lv) + Lv := by
      rw [R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero]
    rw [hid]
    exact ⟨by have h_lo := R.add_le_add (R.le_trans (R.neg_le_neg hinv1) hdv.1) hBv.1
              rw [← R.neg_add, R.add_comm 1 (R.ofNat Bv)] at h_lo
              exact R.le_trans (R.neg_le_neg hBvM) h_lo,
           by have h_hi := R.add_le_add (R.le_trans hdv.2 hinv1) hBv.2
              rw [R.add_comm 1 (R.ofNat Bv)] at h_hi
              exact R.le_trans h_hi hBvM⟩
  have hLu_abs : R.abs_le Lu (R.ofNat M) :=
    R.abs_le_mono hBu ((R.ofRat_le_iff _ _).mpr (rat_natCast_le.mpr (by omega)))
  have hinv_nn : (0 : R) ≤ R.ofRat (invNat k') := (R.ofRat_le_iff 0 _).mpr (invNat_nonneg k')
  have hM_nn : (0 : R) ≤ R.ofNat M := (R.ofRat_le_iff 0 _).mpr Rat.natCast_nonneg
  have ht1 := R.abs_le_mul hdu hvn_abs hinv_nn hM_nn
  have ht2 := R.abs_le_mul hLu_abs hdv hM_nn hinv_nn
  have hid : u n * v n - Lu * Lv = (u n - Lu) * v n + Lu * (v n - Lv) := by
    rw [R.sub_mul, R.mul_sub, R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg,
        R.add_assoc, ← R.add_assoc (-(Lu * v n)) (Lu * v n) _, R.neg_add_cancel, R.zero_add]
  have hstep : R.ofRat (invNat k') * R.ofNat M + R.ofNat M * R.ofRat (invNat k') ≤ R.ofRat (invNat k) := by
    unfold R.ofNat
    rw [← R.ofRat_mul, ← R.ofRat_mul, ← R.ofRat_add, R.ofRat_le_iff]
    exact invNat_mul_bound M k
  rw [hid]
  exact R.abs_le_mono ⟨by rw [R.neg_add]; exact R.add_le_add ht1.1 ht2.1, R.add_le_add ht1.2 ht2.2⟩ hstep

theorem R.lim_add {u v : Nat → R} {Lu Lv : R}
    (hu : ∀ k, ∃ N, ∀ n, N ≤ n → R.abs_le (u n - Lu) (R.ofRat (invNat k)))
    (hv : ∀ k, ∃ N, ∀ n, N ≤ n → R.abs_le (v n - Lv) (R.ofRat (invNat k))) :
    ∀ k, ∃ N, ∀ n, N ≤ n → R.abs_le ((u n + v n) - (Lu + Lv)) (R.ofRat (invNat k)) := by
  intro k
  obtain ⟨N1, h1⟩ := hu (2 * k + 1)
  obtain ⟨N2, h2⟩ := hv (2 * k + 1)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have ha := h1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hb := h2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hid : (u n + v n) - (Lu + Lv) = (u n - Lu) + (v n - Lv) := by
    simp only [R.sub_eq_add_neg, R.neg_add]
    rw [R.add_assoc, ← R.add_assoc (v n) (-Lu) _, R.add_comm (v n) (-Lu), R.add_assoc, R.add_assoc]
  have hs : R.ofRat (invNat (2 * k + 1)) + R.ofRat (invNat (2 * k + 1)) = R.ofRat (invNat k) := by
    rw [← R.ofRat_add, invNat_add_self]
  rw [hid]
  exact ⟨by have := R.add_le_add ha.1 hb.1; rwa [← R.neg_add, hs] at this,
         by have := R.add_le_add ha.2 hb.2; rwa [hs] at this⟩

theorem R.lim_sub {u v : Nat → R} {Lu Lv : R}
    (hu : ∀ k, ∃ N, ∀ n, N ≤ n → R.abs_le (u n - Lu) (R.ofRat (invNat k)))
    (hv : ∀ k, ∃ N, ∀ n, N ≤ n → R.abs_le (v n - Lv) (R.ofRat (invNat k))) :
    ∀ k, ∃ N, ∀ n, N ≤ n → R.abs_le ((u n - v n) - (Lu - Lv)) (R.ofRat (invNat k)) := by
  have hnv : ∀ k, ∃ N, ∀ n, N ≤ n → R.abs_le ((-v n) - (-Lv)) (R.ofRat (invNat k)) := by
    intro k; obtain ⟨N, hN⟩ := hv k
    refine ⟨N, fun n hn => ?_⟩
    have h := hN n hn
    have heq : (-v n) - (-Lv) = -(v n - Lv) := by
      rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg]
    rw [heq]
    exact ⟨R.neg_le_neg h.2, by have := R.neg_le_neg h.1; rwa [R.neg_neg] at this⟩
  exact R.lim_add hu hnv

theorem expI_add (x y : R) : expI (x + y) = expI x * expI y := by
  have hbinom_term : ∀ n : Nat,
      expITerm (x + y) n = sumC (List.range (n + 1)) (fun j => expITerm x j * expITerm y (n - j)) := by
    intro n; unfold expITerm
    have harg : C.I * C.ofR (x + y) = C.I * C.ofR x + C.I * C.ofR y := by
      rw [C.ofR_add, C.mul_add]
    rw [harg, C.binom_pow, ← sumC_mul_left]
    apply sumC_congr; intro j hj
    have hjn : j ≤ n := by have := List.mem_range.mp hj; omega
    have hrat : ((1 : Rat) / (fact n : Rat)) * (binom n j : Rat) =
        ((1 : Rat) / (fact j : Rat)) * ((1 : Rat) / (fact (n - j) : Rat)) := by
      have hbf : ((binom n j : Rat) * ((fact j : Rat) * (fact (n - j) : Rat))) = (fact n : Rat) := by
        have hcast := congrArg (fun t : Nat => (t : Rat)) (binom_fact n j hjn)
        simpa [Rat.natCast_mul] using hcast
      have hf1 : (fact n : Rat) ≠ 0 := Rat.ne_of_gt (rat_natCast_pos (fact_pos n))
      have hf2 : (fact j : Rat) ≠ 0 := Rat.ne_of_gt (rat_natCast_pos (fact_pos j))
      have hf3 : (fact (n - j) : Rat) ≠ 0 := Rat.ne_of_gt (rat_natCast_pos (fact_pos (n - j)))
      rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul, Rat.one_mul]
      have hmul : ((fact n : Rat)⁻¹ * (binom n j : Rat)) * ((fact j : Rat) * (fact (n - j) : Rat)) =
          ((fact j : Rat)⁻¹ * (fact (n - j) : Rat)⁻¹) * ((fact j : Rat) * (fact (n - j) : Rat)) := by
        rw [Rat.mul_assoc, hbf, Rat.inv_mul_cancel _ hf1]
        have hi2 := Rat.inv_mul_cancel _ hf2
        have hi3 := Rat.inv_mul_cancel _ hf3
        grind
      have hunit : ((fact j : Rat) * (fact (n - j) : Rat)) *
          ((fact j : Rat)⁻¹ * (fact (n - j) : Rat)⁻¹) = 1 := by
        have hi2 := Rat.mul_inv_cancel _ hf2
        have hi3 := Rat.mul_inv_cancel _ hf3
        grind
      have hcancel := congrArg (· * ((fact j : Rat)⁻¹ * (fact (n - j) : Rat)⁻¹)) hmul
      grind
    rw [← C.mul_assoc, ← C.ofRat_mul_ofRat, hrat, C.ofRat_mul_ofRat]
    rw [C.mul_assoc, ← C.mul_assoc (C.ofRat _) ((C.I * C.ofR x) ^ j) _,
        C.mul_comm (C.ofRat _) ((C.I * C.ofR x) ^ j), C.mul_assoc ((C.I * C.ofR x) ^ j), ← C.mul_assoc]
  have hdiff_id : ∀ N : Nat,
      expISum x N * expISum y N - expISum (x + y) N =
      sumC (List.range N) (fun j => sumC (List.range N) (fun k =>
        if N ≤ j + k then expITerm x j * expITerm y k else 0)) := by
    intro N
    have htri_eq : expISum (x + y) N =
        sumC (List.range N) (fun j => sumC (List.range N) (fun k =>
          if j + k < N then expITerm x j * expITerm y k else 0)) := by
      unfold expISum
      have h1 : sumC (List.range N) (expITerm (x + y)) =
          sumC (List.range N) (fun n => sumC (List.range N) (fun j =>
            if j ≤ n then expITerm x j * expITerm y (n - j) else 0)) := by
        apply sumC_congr; intro n hn
        have hnN : n < N := List.mem_range.mp hn
        rw [hbinom_term n]
        have hpad : ∀ M : Nat, n + 1 ≤ M →
            sumC (List.range (n + 1)) (fun j => expITerm x j * expITerm y (n - j)) =
            sumC (List.range M) (fun j => if j ≤ n then expITerm x j * expITerm y (n - j) else 0) := by
          intro M hM; induction M with
          | zero => omega
          | succ m ihm =>
            by_cases hmn : m = n
            · subst hmn; apply sumC_congr; intro j hj
              have hjn : j ≤ m := by have := List.mem_range.mp hj; omega
              simp [hjn]
            · rw [sumC_range_succ m (fun j => if j ≤ n then expITerm x j * expITerm y (n - j) else 0),
                  ← ihm (by omega)]
              have hnot : ¬ m ≤ n := by omega
              simp [hnot, C.add_zero]
        exact hpad N (by omega)
      rw [h1, sumC_swap]
      apply sumC_congr; intro j hj
      have hjN : j < N := List.mem_range.mp hj
      have hL : ∀ M : Nat, sumC (List.range M) (fun n => if j ≤ n then expITerm x j * expITerm y (n - j) else 0) =
          sumC (List.range (M - j)) (fun k => expITerm x j * expITerm y k) := by
        intro M; induction M with
        | zero => simp [sumC]
        | succ m ihm =>
          rw [sumC_range_succ, ihm]
          by_cases hjm : j ≤ m
          · have hsub : m + 1 - j = (m - j) + 1 := by omega
            rw [hsub, sumC_range_succ]; simp [hjm]
          · have h1' : m + 1 - j = 0 := by omega
            have h2' : m - j = 0 := by omega
            rw [h1', h2']; simp [hjm, C.add_zero]
      have hR : ∀ K : Nat, N - j ≤ K →
          sumC (List.range K) (fun k => if j + k < N then expITerm x j * expITerm y k else 0) =
          sumC (List.range (N - j)) (fun k => expITerm x j * expITerm y k) := by
        intro K hK; induction K with
        | zero =>
          have h0 : N - j = 0 := by omega
          rw [h0]; rfl
        | succ t iht =>
          by_cases ht : t + 1 = N - j
          · rw [ht]
            apply sumC_congr; intro k hk
            have hklt : k < N - j := List.mem_range.mp hk
            have hok : j + k < N := by omega
            simp [hok]
          · rw [sumC_range_succ, iht (by omega)]
            have hnot : ¬ j + t < N := by omega
            simp [hnot, C.add_zero]
      rw [hL N, hR N (Nat.sub_le N j)]
    have hprod : expISum x N * expISum y N =
        sumC (List.range N) (fun j => sumC (List.range N) (fun k => expITerm x j * expITerm y k)) := by
      unfold expISum; rw [← sumC_mul_right]; apply sumC_congr; intro j _; rw [← sumC_mul_left]
    have hadd_split : expISum (x + y) N +
        sumC (List.range N) (fun j => sumC (List.range N) (fun k =>
          if N ≤ j + k then expITerm x j * expITerm y k else 0)) =
        expISum x N * expISum y N := by
      rw [htri_eq, hprod, ← sumC_add]
      apply sumC_congr; intro j _; rw [← sumC_add]; apply sumC_congr; intro k _
      by_cases hlt : j + k < N
      · have hge : ¬ N ≤ j + k := by omega
        simp [hlt, hge, C.add_zero]
      · have hge : N ≤ j + k := by omega
        simp [hlt, hge, C.zero_add]
    rw [← hadd_split, C.sub_eq_add_neg, C.add_comm (expISum (x + y) N) _,
        C.add_assoc, C.add_neg_cancel, C.add_zero]
  obtain ⟨Bx, hBx⟩ := R.exists_nat_bound x
  obtain ⟨By, hBy⟩ := R.exists_nat_bound y
  let B := max Bx By + 1
  have hBx' : R.abs_le x (R.ofNat B) :=
    R.abs_le_mono hBx ((R.ofRat_le_iff _ _).mpr (rat_natCast_le.mpr (by omega)))
  have hBy' : R.abs_le y (R.ofNat B) :=
    R.abs_le_mono hBy ((R.ofRat_le_iff _ _).mpr (rat_natCast_le.mpr (by omega)))
  have hprod_term_bound : ∀ j k : Nat,
      let Mjk := 2 * ((B : Rat) ^ j / (fact j : Rat)) * ((B : Rat) ^ k / (fact k : Rat))
      R.abs_le (expITerm x j * expITerm y k).re (R.ofRat Mjk) ∧
      R.abs_le (expITerm x j * expITerm y k).im (R.ofRat Mjk) := by
    intro j k Mjk
    have hx := expITerm_bound hBx' j
    have hy := expITerm_bound hBy' k
    let Bj := R.ofRat ((B : Rat) ^ j / (fact j : Rat))
    let Bk := R.ofRat ((B : Rat) ^ k / (fact k : Rat))
    have hBj : 0 ≤ Bj := (R.ofRat_le_iff 0 _).mpr (pow_div_fact_nonneg B j)
    have hBk : 0 ≤ Bk := (R.ofRat_le_iff 0 _).mpr (pow_div_fact_nonneg B k)
    have hM : R.ofRat Mjk = Bj * Bk + Bj * Bk := by
      unfold Mjk Bj Bk; rw [← R.ofRat_mul, ← R.ofRat_add]; congr 1; grind
    rw [hM]
    constructor
    · change R.abs_le ((expITerm x j).re * (expITerm y k).re - (expITerm x j).im * (expITerm y k).im) _
      have p1 := R.abs_le_mul hx.1 hy.1 hBj hBk
      have p2 := R.abs_le_mul hx.2 hy.2 hBj hBk
      rw [R.sub_eq_add_neg]
      exact ⟨by rw [R.neg_add]; exact R.add_le_add p1.1 (R.neg_le_neg p2.2),
             R.add_le_add p1.2 (by have := R.neg_le_neg p2.1; rwa [R.neg_neg] at this)⟩
    · change R.abs_le ((expITerm x j).re * (expITerm y k).im + (expITerm x j).im * (expITerm y k).re) _
      have p1 := R.abs_le_mul hx.1 hy.2 hBj hBk
      have p2 := R.abs_le_mul hx.2 hy.1 hBj hBk
      exact ⟨by rw [R.neg_add]; exact R.add_le_add p1.1 p2.1, R.add_le_add p1.2 p2.2⟩
  let K := (B : Rat) ^ (2 * B) / (fact (2 * B) : Rat)
  let SB := sumRat (List.range (2 * B)) (fun j => (B : Rat) ^ j / (fact j : Rat)) + 2 * K
  have hK0 : (0 : Rat) ≤ K := pow_div_fact_nonneg B (2 * B)
  have hSB_nn : (0 : Rat) ≤ SB := by
    have h1 := sumRat_nonneg (L := List.range (2 * B)) (f := fun j => (B : Rat) ^ j / (fact j : Rat))
      (fun j _ => pow_div_fact_nonneg B j)
    unfold SB; grind
  have hsum_all_le : ∀ N : Nat, sumRat (List.range N) (fun j => (B : Rat) ^ j / (fact j : Rat)) ≤ SB := by
    intro N
    have hmono : ∀ a b : Nat, a ≤ b →
        sumRat (List.range a) (fun i => (B : Rat) ^ i / (fact i : Rat)) ≤
        sumRat (List.range b) (fun i => (B : Rat) ^ i / (fact i : Rat)) := by
      intro a b hab; induction b with
      | zero => have ha0 : a = 0 := by omega
                subst ha0; exact Rat.le_refl
      | succ b ihb =>
        by_cases h : a = b + 1
        · subst h; exact Rat.le_refl
        · rw [List.range_succ, sumRat_append]; simp only [sumRat]
          have h1 := ihb (by omega); have h2 := pow_div_fact_nonneg B b; grind
    by_cases hN : N ≤ 2 * B
    · have h1 := hmono N (2 * B) hN; unfold SB; grind
    · have hsplit : ∀ D : Nat,
          sumRat (List.range (2 * B + D)) (fun i => (B : Rat) ^ i / (fact i : Rat)) =
          sumRat (List.range (2 * B)) (fun i => (B : Rat) ^ i / (fact i : Rat)) +
          sumRat (List.range D) (fun i => (B : Rat) ^ (2 * B + i) / (fact (2 * B + i) : Rat)) := by
        intro D; induction D with
        | zero => simp [sumRat]; grind
        | succ d ihd =>
          have h1 : 2 * B + (d + 1) = (2 * B + d) + 1 := by omega
          rw [h1, List.range_succ, sumRat_append, List.range_succ, sumRat_append, ihd]
          simp only [sumRat]; grind
      have hlen : 2 * B + (N - 2 * B) = N := by omega
      rw [← hlen, hsplit (N - 2 * B)]; unfold SB
      have htail : sumRat (List.range (N - 2 * B)) (fun i => (B : Rat) ^ (2 * B + i) / (fact (2 * B + i) : Rat)) ≤ 2 * K :=
        calc sumRat (List.range (N - 2 * B)) (fun i => (B : Rat) ^ (2 * B + i) / (fact (2 * B + i) : Rat))
            ≤ sumRat (List.range (N - 2 * B)) (fun i => K * ((1 : Rat) / 2) ^ i) :=
              sumRat_le (fun i _ => pow_div_fact_geo B i)
          _ = K * sumRat (List.range (N - 2 * B)) (fun i => ((1 : Rat) / 2) ^ i) := sumRat_mul_left _ _ _
          _ ≤ K * 2 := Rat.mul_le_mul_of_nonneg_left (sumRat_half_pow _) hK0
          _ = 2 * K := Rat.mul_comm _ _
      grind
  have hdiff_zero : ∀ k : Nat, ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N →
      R.abs_le (expISum x N * expISum y N - expISum (x + y) N).re (R.ofRat (invNat k)) ∧
      R.abs_le (expISum x N * expISum y N - expISum (x + y) N).im (R.ofRat (invNat k)) := by
    let C0 := 8 * SB * K
    intro k
    obtain ⟨m0, hm0⟩ := coeff_half_pow_le_invNat C0 k
    refine ⟨2 * (2 * B + m0), fun N hN => ?_⟩
    let halfN := N / 2
    have hhalf_ge : 2 * B + m0 ≤ halfN := by omega
    have htail_half : sumRat (List.range N) (fun j =>
        if halfN ≤ j then (B : Rat) ^ j / (fact j : Rat) else 0) ≤ 2 * K * ((1 : Rat) / 2) ^ m0 := by
      have hpref0 : ∀ t : Nat, t ≤ halfN →
          sumRat (List.range t) (fun j => if halfN ≤ j then (B : Rat) ^ j / (fact j : Rat) else 0) = 0 := by
        intro t ht; induction t with
        | zero => rfl
        | succ t iht =>
          rw [List.range_succ, sumRat_append, iht (by omega)]
          have hnot : ¬ halfN ≤ t := by omega
          simp [sumRat, hnot]; grind
      have hsplit : ∀ D : Nat,
          sumRat (List.range (halfN + D)) (fun j => if halfN ≤ j then (B : Rat) ^ j / (fact j : Rat) else 0) =
          sumRat (List.range D) (fun i => (B : Rat) ^ (halfN + i) / (fact (halfN + i) : Rat)) := by
        intro D; induction D with
        | zero => simp [sumRat, hpref0 halfN (Nat.le_refl _)]
        | succ d ihd =>
          have h1 : halfN + (d + 1) = (halfN + d) + 1 := by omega
          rw [h1, List.range_succ, sumRat_append, List.range_succ, sumRat_append, ihd]
          have hge : halfN ≤ halfN + d := by omega
          simp [sumRat, hge]
      have hlen : halfN + (N - halfN) = N := by omega
      rw [← hlen, hsplit (N - halfN)]
      have hKnn : (0 : Rat) ≤ K * ((1 : Rat) / 2) ^ m0 := Rat.mul_nonneg hK0 (half_pow_nonneg m0)
      calc sumRat (List.range (N - halfN)) (fun i => (B : Rat) ^ (halfN + i) / (fact (halfN + i) : Rat))
          ≤ sumRat (List.range (N - halfN)) (fun i => (K * ((1 : Rat) / 2) ^ m0) * ((1 : Rat) / 2) ^ i) :=
            sumRat_le (fun i _ => by
              have h1 := pow_div_fact_geo B ((halfN - 2 * B) + i)
              have heq : 2 * B + ((halfN - 2 * B) + i) = halfN + i := by omega
              rw [heq, half_pow_add, ← Rat.mul_assoc] at h1
              exact Rat.le_trans h1 (Rat.mul_le_mul_of_nonneg_right
                (Rat.mul_le_mul_of_nonneg_left (half_pow_mono (by omega : m0 ≤ halfN - 2 * B)) hK0)
                (half_pow_nonneg i)))
        _ = (K * ((1 : Rat) / 2) ^ m0) * sumRat (List.range (N - halfN)) (fun i => ((1 : Rat) / 2) ^ i) :=
            sumRat_mul_left _ _ _
        _ ≤ (K * ((1 : Rat) / 2) ^ m0) * 2 := Rat.mul_le_mul_of_nonneg_left (sumRat_half_pow _) hKnn
        _ = 2 * K * ((1 : Rat) / 2) ^ m0 := by grind
    have htail_nn : (0 : Rat) ≤ sumRat (List.range N) (fun j => if halfN ≤ j then (B : Rat) ^ j / (fact j : Rat) else 0) :=
      sumRat_nonneg (fun j _ => by by_cases h : halfN ≤ j; simp [h, pow_div_fact_nonneg]; simp [h])
    have hsum_nn : (0 : Rat) ≤ sumRat (List.range N) (fun j => (B : Rat) ^ j / (fact j : Rat)) :=
      sumRat_nonneg (fun j _ => pow_div_fact_nonneg B j)
    have hsplit_jk : ∀ j k,
        (if N ≤ j + k then 2 * ((B : Rat) ^ j / (fact j : Rat)) * ((B : Rat) ^ k / (fact k : Rat)) else 0) ≤
        2 * (if halfN ≤ j then (B : Rat) ^ j / (fact j : Rat) else 0) * ((B : Rat) ^ k / (fact k : Rat)) +
        2 * ((B : Rat) ^ j / (fact j : Rat)) * (if halfN ≤ k then (B : Rat) ^ k / (fact k : Rat) else 0) := by
      intro j k
      have hp := Rat.mul_nonneg (pow_div_fact_nonneg B j) (pow_div_fact_nonneg B k)
      by_cases hjk : N ≤ j + k
      · by_cases hj : halfN ≤ j
        · by_cases hk : halfN ≤ k <;> simp [hjk, hj, hk] <;> grind
        · have hk : halfN ≤ k := by omega
          simp [hjk, hj, hk]; grind
      · by_cases hj : halfN ≤ j <;> by_cases hk : halfN ≤ k <;> simp [hjk, hj, hk] <;> grind
    have hdbl_bound : sumRat (List.range N) (fun j => sumRat (List.range N) (fun k =>
        if N ≤ j + k then 2 * ((B : Rat) ^ j / (fact j : Rat)) * ((B : Rat) ^ k / (fact k : Rat)) else 0)) ≤
        C0 * ((1 : Rat) / 2) ^ m0 := by
      have h1 := sumRat_le (L := List.range N) (fun j _ => sumRat_le (L := List.range N) (fun k _ => hsplit_jk j k))
      have hcongr_add : sumRat (List.range N) (fun j => sumRat (List.range N) (fun k =>
          2 * (if halfN ≤ j then (B : Rat) ^ j / (fact j : Rat) else 0) * ((B : Rat) ^ k / (fact k : Rat)) +
          2 * ((B : Rat) ^ j / (fact j : Rat)) * (if halfN ≤ k then (B : Rat) ^ k / (fact k : Rat) else 0))) =
          sumRat (List.range N) (fun j => sumRat (List.range N) (fun k =>
            2 * (if halfN ≤ j then (B : Rat) ^ j / (fact j : Rat) else 0) * ((B : Rat) ^ k / (fact k : Rat)))) +
          sumRat (List.range N) (fun j => sumRat (List.range N) (fun k =>
            2 * ((B : Rat) ^ j / (fact j : Rat)) * (if halfN ≤ k then (B : Rat) ^ k / (fact k : Rat) else 0))) := by
        rw [sumRat_congr (fun j _ => sumRat_add _ _ _), sumRat_add]
      have hpart1 : sumRat (List.range N) (fun j => sumRat (List.range N) (fun k =>
          2 * (if halfN ≤ j then (B : Rat) ^ j / (fact j : Rat) else 0) * ((B : Rat) ^ k / (fact k : Rat)))) ≤
          4 * SB * K * ((1 : Rat) / 2) ^ m0 := by
        rw [sumRat_congr (fun j _ => sumRat_mul_left _ _ _), sumRat_mul_right, sumRat_mul_left]
        calc 2 * sumRat (List.range N) (fun j => if halfN ≤ j then (B : Rat) ^ j / (fact j : Rat) else 0) *
              sumRat (List.range N) (fun k => (B : Rat) ^ k / (fact k : Rat))
            ≤ 2 * (2 * K * ((1 : Rat) / 2) ^ m0) * sumRat (List.range N) (fun k => (B : Rat) ^ k / (fact k : Rat)) :=
              Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left htail_half (by grind)) hsum_nn
          _ ≤ 2 * (2 * K * ((1 : Rat) / 2) ^ m0) * SB :=
              Rat.mul_le_mul_of_nonneg_left (hsum_all_le N)
                (Rat.mul_nonneg (by grind) (Rat.mul_nonneg (Rat.mul_nonneg (by grind) hK0) (half_pow_nonneg m0)))
          _ = 4 * SB * K * ((1 : Rat) / 2) ^ m0 := by grind
      have hpart2 : sumRat (List.range N) (fun j => sumRat (List.range N) (fun k =>
          2 * ((B : Rat) ^ j / (fact j : Rat)) * (if halfN ≤ k then (B : Rat) ^ k / (fact k : Rat) else 0))) ≤
          4 * SB * K * ((1 : Rat) / 2) ^ m0 := by
        rw [sumRat_congr (fun j _ => sumRat_mul_left _ _ _), sumRat_mul_right, sumRat_mul_left]
        calc 2 * sumRat (List.range N) (fun j => (B : Rat) ^ j / (fact j : Rat)) *
              sumRat (List.range N) (fun k => if halfN ≤ k then (B : Rat) ^ k / (fact k : Rat) else 0)
            ≤ 2 * SB * sumRat (List.range N) (fun k => if halfN ≤ k then (B : Rat) ^ k / (fact k : Rat) else 0) :=
              Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left (hsum_all_le N) (by grind)) htail_nn
          _ ≤ 2 * SB * (2 * K * ((1 : Rat) / 2) ^ m0) :=
              Rat.mul_le_mul_of_nonneg_left htail_half (Rat.mul_nonneg (by grind) hSB_nn)
          _ = 4 * SB * K * ((1 : Rat) / 2) ^ m0 := by grind
      rw [hcongr_add] at h1; unfold C0; grind
    have htotR : R.ofRat (sumRat (List.range N) (fun j => sumRat (List.range N) (fun k =>
        if N ≤ j + k then 2 * ((B : Rat) ^ j / (fact j : Rat)) * ((B : Rat) ^ k / (fact k : Rat)) else 0))) ≤
        R.ofRat (invNat k) := (R.ofRat_le_iff _ _).mpr (Rat.le_trans hdbl_bound hm0)
    rw [hdiff_id N]
    constructor
    · apply R.abs_le_mono _ htotR
      rw [sumC_re, ← sumR_ofRat]; apply sumR_abs_le; intro j _
      rw [sumC_re, ← sumR_ofRat]; apply sumR_abs_le; intro k _
      by_cases hjk : N ≤ j + k
      · simp only [hjk, ite_true]; exact (hprod_term_bound j k).1
      · simp only [hjk, ite_false]; change R.abs_le 0 0
        unfold R.abs_le; rw [R.neg_zero]; exact ⟨R.le_refl 0, R.le_refl 0⟩
    · apply R.abs_le_mono _ htotR
      rw [sumC_im, ← sumR_ofRat]; apply sumR_abs_le; intro j _
      rw [sumC_im, ← sumR_ofRat]; apply sumR_abs_le; intro k _
      by_cases hjk : N ≤ j + k
      · simp only [hjk, ite_true]; exact (hprod_term_bound j k).2
      · simp only [hjk, ite_false]; change R.abs_le 0 0
        unfold R.abs_le; rw [R.neg_zero]; exact ⟨R.le_refl 0, R.le_refl 0⟩
  have hprod_re := R.lim_sub
    (R.lim_mul (R.lim_spec (fun N => (expISum x N).re) (expISum_cauchy_both x).1)
               (R.lim_spec (fun N => (expISum y N).re) (expISum_cauchy_both y).1))
    (R.lim_mul (R.lim_spec (fun N => (expISum x N).im) (expISum_cauchy_both x).2)
               (R.lim_spec (fun N => (expISum y N).im) (expISum_cauchy_both y).2))
  have hprod_im := R.lim_add
    (R.lim_mul (R.lim_spec (fun N => (expISum x N).re) (expISum_cauchy_both x).1)
               (R.lim_spec (fun N => (expISum y N).im) (expISum_cauchy_both y).2))
    (R.lim_mul (R.lim_spec (fun N => (expISum x N).im) (expISum_cauchy_both x).2)
               (R.lim_spec (fun N => (expISum y N).re) (expISum_cauchy_both y).1))
  apply C.ext
  · apply R.lim_unique (R.lim_spec (fun N => (expISum (x + y) N).re) (expISum_cauchy_both (x + y)).1)
    intro k
    obtain ⟨N1, h1⟩ := hprod_re (2 * k + 1)
    obtain ⟨N2, h2⟩ := hdiff_zero (2 * k + 1)
    refine ⟨max N1 N2, fun N hN => ?_⟩
    have ha := h1 N (Nat.le_trans (Nat.le_max_left _ _) hN)
    have hb := (h2 N (Nat.le_trans (Nat.le_max_right _ _) hN)).1
    have hid : (expISum (x + y) N).re - (expI x * expI y).re =
        -((expISum x N * expISum y N - expISum (x + y) N).re) +
        ((expISum x N * expISum y N).re - (expI x * expI y).re) := by
      change (expISum (x + y) N).re - _ =
        -((expISum x N * expISum y N).re - (expISum (x + y) N).re) + ((expISum x N * expISum y N).re - _)
      simp only [R.sub_eq_add_neg, R.neg_add, R.neg_neg]
      rw [R.add_comm (-(expISum x N * expISum y N).re) _, R.add_assoc,
          ← R.add_assoc (-(expISum x N * expISum y N).re) (expISum x N * expISum y N).re _,
          R.neg_add_cancel, R.zero_add]
    have hs : R.ofRat (invNat (2 * k + 1)) + R.ofRat (invNat (2 * k + 1)) = R.ofRat (invNat k) := by
      rw [← R.ofRat_add, invNat_add_self]
    rw [hid]
    exact ⟨by have := R.add_le_add (R.neg_le_neg hb.2) ha.1; rwa [← R.neg_add, hs] at this,
           by have hb' : -((expISum x N * expISum y N - expISum (x + y) N).re) ≤ R.ofRat (invNat (2 * k + 1)) := by
                have := R.neg_le_neg hb.1; rwa [R.neg_neg] at this
              have := R.add_le_add hb' ha.2; rwa [hs] at this⟩
  · apply R.lim_unique (R.lim_spec (fun N => (expISum (x + y) N).im) (expISum_cauchy_both (x + y)).2)
    intro k
    obtain ⟨N1, h1⟩ := hprod_im (2 * k + 1)
    obtain ⟨N2, h2⟩ := hdiff_zero (2 * k + 1)
    refine ⟨max N1 N2, fun N hN => ?_⟩
    have ha := h1 N (Nat.le_trans (Nat.le_max_left _ _) hN)
    have hb := (h2 N (Nat.le_trans (Nat.le_max_right _ _) hN)).2
    have hid : (expISum (x + y) N).im - (expI x * expI y).im =
        -((expISum x N * expISum y N - expISum (x + y) N).im) +
        ((expISum x N * expISum y N).im - (expI x * expI y).im) := by
      change (expISum (x + y) N).im - _ =
        -((expISum x N * expISum y N).im - (expISum (x + y) N).im) + ((expISum x N * expISum y N).im - _)
      simp only [R.sub_eq_add_neg, R.neg_add, R.neg_neg]
      rw [R.add_comm (-(expISum x N * expISum y N).im) _, R.add_assoc,
          ← R.add_assoc (-(expISum x N * expISum y N).im) (expISum x N * expISum y N).im _,
          R.neg_add_cancel, R.zero_add]
    have hs : R.ofRat (invNat (2 * k + 1)) + R.ofRat (invNat (2 * k + 1)) = R.ofRat (invNat k) := by
      rw [← R.ofRat_add, invNat_add_self]
    rw [hid]
    exact ⟨by have := R.add_le_add (R.neg_le_neg hb.2) ha.1; rwa [← R.neg_add, hs] at this,
           by have hb' : -((expISum x N * expISum y N - expISum (x + y) N).im) ≤ R.ofRat (invNat (2 * k + 1)) := by
                have := R.neg_le_neg hb.1; rwa [R.neg_neg] at this
              have := R.add_le_add hb' ha.2; rwa [hs] at this⟩

theorem normSq_expI (x : R) : C.normSq (expI x) = 1 := by
  apply C.ofR_inj
  rw [← C.mul_conj, ← expI_neg, ← expI_add, R.add_neg_cancel, expI_zero]; rfl

theorem cos_sq_add_sin_sq (x : R) : cos x * cos x + sin x * sin x = 1 := normSq_expI x

private theorem R.le_one_of_sq_le_one {u : R} (hu : u * u ≤ 1) : u ≤ 1 := by
  rcases R.le_total u 1 with h | h
  · exact h
  · by_cases heq : u = 1
    · rw [heq]; exact R.le_refl 1
    · exfalso
      have hlt : 1 < u := ⟨h, fun h' => heq (R.le_antisymm h' h)⟩
      have h01 : (0 : R) < 1 := (R.ofRat_lt_iff 0 1).mpr (by grind)
      have h0u : 0 < u := R.lt_of_lt_of_le h01 h
      have hd : 0 < u - 1 := by
        refine ⟨(R.le_iff_sub_nonneg 1 u).mp h, fun h0 => hlt.2 ?_⟩
        have hze := R.le_antisymm h0 ((R.le_iff_sub_nonneg 1 u).mp h)
        have : u = (u - 1) + 1 := by rw [R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero]
        rw [this, hze, R.zero_add]; exact R.le_refl 1
      have hp := R.mul_pos hd h0u
      rw [R.sub_mul, R.one_mul] at hp
      have hle2 : u * u - u ≤ 0 := by
        have := R.add_le_add_left (R.le_trans hu h) (-u)
        rwa [R.neg_add_cancel, R.add_comm (-u)] at this
      exact hp.2 hle2

theorem abs_cos_le_one (x : R) : R.abs_le (cos x) 1 := by
  have hsq : cos x * cos x ≤ 1 := by
    have h2 := R.add_le_add_left (R.sq_nonneg (sin x)) (cos x * cos x)
    rwa [R.add_zero, cos_sq_add_sin_sq] at h2
  exact ⟨by have h := R.le_one_of_sq_le_one (u := -cos x) (by rwa [R.neg_mul, R.mul_neg, R.neg_neg])
            have := R.neg_le_neg h; rwa [R.neg_neg] at this,
         R.le_one_of_sq_le_one hsq⟩

theorem abs_sin_le_one (x : R) : R.abs_le (sin x) 1 := by
  have hsq : sin x * sin x ≤ 1 := by
    have h2 := R.add_le_add_left (R.sq_nonneg (cos x)) (sin x * sin x)
    rwa [R.add_zero, R.add_comm, cos_sq_add_sin_sq] at h2
  exact ⟨by have h := R.le_one_of_sq_le_one (u := -sin x) (by rwa [R.neg_mul, R.mul_neg, R.neg_neg])
            have := R.neg_le_neg h; rwa [R.neg_neg] at this,
         R.le_one_of_sq_le_one hsq⟩

end AllOrderLasserre
