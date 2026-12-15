-- SPDX-License-Identifier: Apache-2.0
module

public import AllOrderLasserre.FourierExtraction

/-!
# Exact Crossing 3-AP Equations, Rank-`(2r-1)` Vector Whitney NBC, and Projected Pool Reduction

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, Lean 4.35.0 (`Std` only).

Provides:
1. Explicit crossing 3-AP triple list `crossTriples s m l` and equation list `crossEqs q s m l`
   with exact cardinality bound `(crossEqs q s m l).length ≤ B_sharp r = 3 * r^2 * (r - 1)`.
2. Exact crossing 3-AP equivalence (`hasGroup3AP_iff_any_crossEq`) EVEN when `x` and `y` share
   elements from `(I ∩ J) \ H` (using `q ≥ 3` prime + `V` injective mod `q` + each vertex
   appearing at most twice in `h ++ x ++ y`).
3. General `InSpan`-closed Boolean predicate Whitney NBC (`whitney_nbc_indicator_pred`),
   specialized to `n`-coordinate vector equations `eqZeroN` and projected from `Fin d` to
   `Fin (d - 1)` via `∑ w_i ≡ 0 (mod q)` so EVERY surviving independent equation set `S`
   satisfies `1 ≤ S.length ≤ 2 * r - 1` and `surv.length ≤ U_sharp r`!
4. Projected-subspace ray membership (`projX_inProjPoolRay`, `projY_inProjPoolRay`,
   `dropSlot_inProjPoolRay`) and the **Singleton Gain-Side Lemma** (`crossEq_has_singleton_side`):
   every crossing equation `w0 ∈ crossEqs q s m l` has EITHER a single nonzero entry on `X`
   or a single nonzero entry on `Y` (with coefficient `c0 ∈ {1, q - 2}`, `c0 % q ≠ 0`).
5. Constructive Euclid prime existence (`exists_prime_gt`) and `isPrime_three`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace AllOrderLasserre

/-! ## Section 1. Sharpened Combinatorial Bounds `B_sharp`, `U_sharp` & Sublist Counting -/

/-- Exact maximum number of crossing 3-AP equations for order `r`:
    `B_sharp(1) = 0`, and for `r ≥ 2`: `3 * (C(2r, 3) - 2 C(r, 3)) = 3 * r^2 * (r - 1)`.
    At `r = 2`: `12`. At `r = 3`: `54`. At `r = 4`: `144`. -/
def B_sharp (r : Nat) : Nat :=
  if r ≤ 1 then 0 else 3 * (r * r * (r - 1))

/-- Exact Rank-`(2r-1)` Whitney NBC survivor upper bound:
    `U_sharp(1) = 0`, and for `r ≥ 2`: `∑_{t=1}^{2r-1} C(B_sharp(r), t)`.
    At `r = 2`: `298`. At `r = 3`: `3,505,050`. -/
def U_sharp (r : Nat) : Nat :=
  if r ≤ 1 then 0 else ((List.range (2 * r - 1)).map (fun k => binom (B_sharp r) (k + 1))).sum

theorem subsetsOfSize_length (N m : Nat) : (subsetsOfSize N m).length = binom N m := by
  induction N generalizing m with
  | zero => cases m <;> simp [subsetsOfSize, binom]
  | succ N ih =>
    cases m with
    | zero => simp [subsetsOfSize, binom]
    | succ m =>
      simp only [subsetsOfSize, List.length_append, List.length_map, ih (m + 1), ih m]
      change binom N (m + 1) + binom N m = binom N m + binom N (m + 1)
      omega

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] {A B : List α}
    (hnd : A.Nodup) (hsub : ∀ x ∈ A, x ∈ B) : A.length ≤ B.length := by
  induction A generalizing B with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    have haB : a ∈ B := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ as, x ∈ B.erase a := by
      intro x hx
      have hne : x ≠ a := fun e => hnd.1 (e ▸ hx)
      have hmem_erase : ∀ (L : List α), x ∈ L → x ≠ a → x ∈ L.erase a := by
        intro L; induction L with
        | nil => intro h; cases h
        | cons y ys ihL =>
          intro hL hxa
          by_cases hya : y = a
          · subst hya
            rcases List.mem_cons.mp hL with rfl | hys
            · exact absurd rfl hxa
            · simp [List.erase_cons_head, hys]
          · have hbf : (y == a) = false := beq_false_of_ne hya
            simp only [List.erase_cons, hbf, Bool.false_eq_true, ite_false, List.mem_cons]
            rcases List.mem_cons.mp hL with rfl | hys
            · exact Or.inl rfl
            · exact Or.inr (ihL hys hxa)
      exact hmem_erase B (hsub x (List.mem_cons_of_mem a hx)) hne
    have hrec := ih hnd.2 hsub'
    have her : (B.erase a).length = B.length - 1 := List.length_erase_of_mem haB
    have hBpos : 0 < B.length := by cases B with | nil => cases haB | cons _ _ => exact Nat.succ_pos _
    simp only [List.length_cons]; omega

/-! ## Section 2. Explicit Crossing 3-AP Triples & Equations -/

/-- All 3 midpoint choices for an unordered 3-subset `{a, b, c}` (`a < b < c`),
    producing `(p1, p2, p3)` with `p1 < p3`, `p2 ≠ p1`, `p2 ≠ p3`, `{p1, p2, p3} = {a, b, c}`. -/
def threeMidpoints (a b c : Nat) : List (Nat × Nat × Nat) :=
  [(a, b, c), (a, c, b), (b, a, c)]

/-- Unordered crossing 3-sets `(a, b, c)` with `a < b < c < s + m + l` meeting BOTH
    `X = [s, s + m)` AND `Y = [s + m, s + m + l)`. -/
def unorderedCrossTriples (s m l : Nat) : List (Nat × Nat × Nat) :=
  let sxy := (List.range s).flatMap (fun a =>
    (List.range m).flatMap (fun b =>
      (List.range l).map (fun c => (a, s + b, s + m + c))))
  let xxy := (List.range m).flatMap (fun a =>
    ((List.range m).filter (fun b => decide (a < b))).flatMap (fun b =>
      (List.range l).map (fun c => (s + a, s + b, s + m + c))))
  let xyy := (List.range m).flatMap (fun a =>
    (List.range l).flatMap (fun b =>
      ((List.range l).filter (fun c => decide (b < c))).map (fun c => (s + a, s + m + b, s + m + c))))
  sxy ++ xxy ++ xyy

/-- All ordered crossing 3-AP triples `(p1, p2, p3)` (midpoint `p2`, endpoints `p1 < p3`). -/
def crossTriples (s m l : Nat) : List (Nat × Nat × Nat) :=
  (unorderedCrossTriples s m l).flatMap (fun t => threeMidpoints t.1 t.2.1 t.2.2)

/-- Linear 3-AP equation vector `e_{p1} + e_{p3} + (q - 2) e_{p2}` on `Fin d`. -/
def apEqVec (q d p1 p2 p3 : Nat) : Fin d → Nat :=
  fun i => if i.val = p1 then 1 else if i.val = p3 then 1 else if i.val = p2 then q - 2 else 0

/-- Full list of crossing 3-AP linear equations on `Fin (s + m + l)`. -/
def crossEqs (q s m l : Nat) : List (Fin (s + m + l) → Nat) :=
  (crossTriples s m l).map (fun tr => apEqVec q (s + m + l) tr.1 tr.2.1 tr.2.2)

/-- Every `(a, b, c) ∈ unorderedCrossTriples s m l` has `a < b < c < s + m + l` and meets `X` and `Y`. -/
theorem mem_unorderedCrossTriples_spec {s m l a b c : Nat}
    (h : (a, b, c) ∈ unorderedCrossTriples s m l) :
    a < b ∧ b < c ∧ c < s + m + l ∧
    ((a < s ∧ s ≤ b ∧ b < s + m ∧ s + m ≤ c) ∨
     (s ≤ a ∧ a < b ∧ b < s + m ∧ s + m ≤ c) ∨
     (s ≤ a ∧ a < s + m ∧ s + m ≤ b ∧ b < c)) := by
  unfold unorderedCrossTriples at h
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_range, decide_eq_true_eq] at h
  rcases h with (⟨a', ha', b', hb', c', hc', heq⟩ | ⟨a', ha', b', ⟨hb', hab⟩, c', hc', heq⟩) |
      ⟨a', ha', b', hb', c', ⟨hc', hbc⟩, heq⟩
  · injection heq with h1 h2; injection h2 with h2 h3; subst h1 h2 h3
    exact ⟨by omega, by omega, by omega, Or.inl ⟨by omega, by omega, by omega, by omega⟩⟩
  · injection heq with h1 h2; injection h2 with h2 h3; subst h1 h2 h3
    exact ⟨by omega, by omega, by omega, Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)⟩
  · injection heq with h1 h2; injection h2 with h2 h3; subst h1 h2 h3
    exact ⟨by omega, by omega, by omega, Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega⟩)⟩

/-- Completeness of `unorderedCrossTriples`: ANY `a < b < c < s + m + l` meeting `[s, s+m)` and `[s+m, s+m+l)` is in it! -/
theorem mem_unorderedCrossTriples_of_spec {s m l a b c : Nat}
    (hab : a < b) (hbc : b < c) (hc : c < s + m + l)
    (hx : (s ≤ a ∧ a < s + m) ∨ (s ≤ b ∧ b < s + m) ∨ (s ≤ c ∧ c < s + m))
    (hy : (s + m ≤ a) ∨ (s + m ≤ b) ∨ (s + m ≤ c)) :
    (a, b, c) ∈ unorderedCrossTriples s m l := by
  have hcY : s + m ≤ c := by omega
  unfold unorderedCrossTriples
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_range, decide_eq_true_eq]
  by_cases ha : a < s
  · left; left
    have hbX : s ≤ b ∧ b < s + m := by omega
    refine ⟨a, ha, b - s, by omega, c - (s + m), by omega, ?_⟩
    have h1 : s + (b - s) = b := by omega
    have h2 : s + m + (c - (s + m)) = c := by omega
    rw [h1, h2]
  · by_cases hb : b < s + m
    · left; right
      refine ⟨a - s, by omega, b - s, ⟨by omega, by omega⟩, c - (s + m), by omega, ?_⟩
      have h1 : s + (a - s) = a := by omega
      have h2 : s + (b - s) = b := by omega
      have h3 : s + m + (c - (s + m)) = c := by omega
      rw [h1, h2, h3]
    · right
      have haX : s ≤ a ∧ a < s + m := by omega
      refine ⟨a - s, by omega, b - (s + m), by omega, c - (s + m), ⟨by omega, by omega⟩, ?_⟩
      have h1 : s + (a - s) = a := by omega
      have h2 : s + m + (b - (s + m)) = b := by omega
      have h3 : s + m + (c - (s + m)) = c := by omega
      rw [h1, h2, h3]

/-- Every `(p1, p2, p3) ∈ crossTriples s m l` has pairwise distinct indices `< s + m + l`, `p1 < p3`,
    and meets BOTH `[s, s+m)` and `[s+m, s+m+l)`. -/
theorem mem_crossTriples_spec {s m l p1 p2 p3 : Nat}
    (h : (p1, p2, p3) ∈ crossTriples s m l) :
    p1 < p3 ∧ p2 ≠ p1 ∧ p2 ≠ p3 ∧
    p1 < s + m + l ∧ p2 < s + m + l ∧ p3 < s + m + l ∧
    ((s ≤ p1 ∧ p1 < s + m) ∨ (s ≤ p2 ∧ p2 < s + m) ∨ (s ≤ p3 ∧ p3 < s + m)) ∧
    ((s + m ≤ p1) ∨ (s + m ≤ p2) ∨ (s + m ≤ p3)) ∧
    (¬ ((s ≤ p1 ∧ p1 < s + m) ∧ (s ≤ p2 ∧ p2 < s + m) ∧ (s ≤ p3 ∧ p3 < s + m))) ∧
    (¬ ((s + m ≤ p1) ∧ (s + m ≤ p2) ∧ (s + m ≤ p3))) := by
  unfold crossTriples at h
  rw [List.mem_flatMap] at h
  obtain ⟨⟨a, b, c⟩, habc, hm⟩ := h
  have hs := mem_unorderedCrossTriples_spec habc
  unfold threeMidpoints at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with heq | heq | heq
  · injection heq with h1 h2; injection h2 with h2 h3; subst h1 h2 h3; omega
  · injection heq with h1 h2; injection h2 with h2 h3; subst h1 h2 h3; omega
  · injection heq with h1 h2; injection h2 with h2 h3; subst h1 h2 h3; omega

/-- Helper: count of pairs `(a, b)` with `a < b < n` is `n * (n - 1) / 2`. -/
theorem pair_count_range (n : Nat) :
    ((List.range n).map (fun a => ((List.range n).filter (fun b => decide (a < b))).length)).sum =
      n * (n - 1) / 2 := by
  have hlt : ∀ (m k : Nat), k ≤ m → ((List.range m).filter (fun j => decide (k < j))).length = m - 1 - k := by
    intro m; induction m with
    | zero => intro _ _; simp
    | succ m ih =>
      intro k hk
      rw [List.range_succ, List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
      by_cases hkm : k < m
      · have h1 := ih k (by omega)
        simp only [hkm, decide_true, ite_true, List.length_singleton, h1, Nat.add_sub_cancel]; omega
      · have hemp : (List.range m).filter (fun j => decide (k < j)) = [] := by
          rw [List.filter_eq_nil_iff]; intro x hx; rw [List.mem_range] at hx; simp [show ¬ k < x by omega]
        have hnot : ¬ k < m := by omega
        simp only [hnot, decide_false, Bool.false_eq_true, ite_false, List.length_nil, hemp, Nat.add_sub_cancel]; omega
  have hcon : (List.range n).map (fun a => ((List.range n).filter (fun b => decide (a < b))).length) =
      (List.range n).map (fun a => n - 1 - a) :=
    List.map_congr_left (fun a ha => hlt n a (Nat.le_of_lt (List.mem_range.mp ha)))
  rw [hcon]
  have htri : ∀ k, ((List.range k).map (fun i => k - 1 - i)).sum = k * (k - 1) / 2 := by
    intro k; induction k with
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
          | succ k' =>
            have hpar : (k' + 1) % 2 = 0 ∨ k' % 2 = 0 := by omega
            rcases hpar with h | h
            · obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h
              exact ⟨t * k', by rw [Nat.add_sub_cancel, ht]; grind⟩
            · obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h
              exact ⟨(k' + 1) * t, by rw [Nat.add_sub_cancel, ht]; grind⟩
        have hdiv : 2 * (m * (m - 1) / 2) = m * (m - 1) := Nat.mul_div_cancel' hev
        rw [Nat.mul_add, hdiv]
        cases m with
        | zero => simp
        | succ k' => rw [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul]; grind
      have hdiv2 : (m + 1) * m / 2 = m + m * (m - 1) / 2 := by
        rw [← hstep, Nat.mul_div_right _ (by decide : 0 < 2)]
      simpa [Nat.add_sub_cancel] using hdiv2.symm
  exact htri n

/-- Exact length bound `(crossEqs q s m l).length ≤ B_sharp r` whenever `2 ≤ r`, `s + m ≤ r`, `s + l ≤ r`! -/
theorem crossEqs_length_le_B_sharp {q r s m l : Nat} (hr : 2 ≤ r) (hsm : s + m ≤ r) (hsl : s + l ≤ r) :
    (crossEqs q s m l).length ≤ B_sharp r := by
  have hconst : ∀ {α : Type} (L : List α) (k : Nat), (L.map (fun _ => k)).sum = L.length * k := by
    intro _ L k; induction L with | nil => simp | cons _ _ ih => simp [ih, Nat.add_mul]; omega
  have hmul_sum : ∀ {α : Type} (L : List α) (f : α → Nat) (k : Nat),
      (L.map (fun a => f a * k)).sum = (L.map f).sum * k := by
    intro _ L f k; induction L with | nil => simp | cons _ _ ih => simp [ih, Nat.add_mul]
  have hu_len : (unorderedCrossTriples s m l).length =
      s * m * l + (m * (m - 1) / 2) * l + m * (l * (l - 1) / 2) := by
    unfold unorderedCrossTriples
    simp only [List.length_append, List.length_flatMap]
    have h1 : ((List.range s).map (fun a =>
          ((List.range m).map (fun b => ((List.range l).map (fun c => (a, s + b, s + m + c))).length)).sum)).sum =
        s * m * l := by
      have hm1 : ∀ a : Nat, ((List.range m).map (fun b => ((List.range l).map (fun c => (a, s + b, s + m + c))).length)).sum = m * l := fun a => by
        have hcon : (List.range m).map (fun b => ((List.range l).map (fun c => (a, s + b, s + m + c))).length) =
            (List.range m).map (fun _ => l) := List.map_congr_left (fun _ _ => by simp)
        rw [hcon, hconst, List.length_range]
      rw [List.map_congr_left (fun a _ => hm1 a), hconst, List.length_range, Nat.mul_assoc]
    have h2 : ((List.range m).map (fun a =>
          (((List.range m).filter (fun b => decide (a < b))).map (fun b =>
            ((List.range l).map (fun c => (s + a, s + b, s + m + c))).length)).sum)).sum =
        (m * (m - 1) / 2) * l := by
      have hm2 : ∀ a, (((List.range m).filter (fun b => decide (a < b))).map (fun b =>
            ((List.range l).map (fun c => (s + a, s + b, s + m + c))).length)).sum =
          ((List.range m).filter (fun b => decide (a < b))).length * l := fun a => by
        have hcon : ((List.range m).filter (fun b => decide (a < b))).map (fun b =>
              ((List.range l).map (fun c => (s + a, s + b, s + m + c))).length) =
            ((List.range m).filter (fun b => decide (a < b))).map (fun _ => l) :=
          List.map_congr_left (fun _ _ => by simp)
        rw [hcon, hconst]
      rw [List.map_congr_left (fun a _ => hm2 a), hmul_sum, pair_count_range]
    have h3 : ((List.range m).map (fun a =>
          ((List.range l).map (fun b =>
            (((List.range l).filter (fun c => decide (b < c))).map (fun c => (s + a, s + m + b, s + m + c))).length)).sum)).sum =
        m * (l * (l - 1) / 2) := by
      have hm3 : ∀ a, ((List.range l).map (fun b =>
            (((List.range l).filter (fun c => decide (b < c))).map (fun c => (s + a, s + m + b, s + m + c))).length)).sum =
          l * (l - 1) / 2 := fun a => by
        have hcon : (List.range l).map (fun b =>
              (((List.range l).filter (fun c => decide (b < c))).map (fun c => (s + a, s + m + b, s + m + c))).length) =
            (List.range l).map (fun b => ((List.range l).filter (fun c => decide (b < c))).length) :=
          List.map_congr_left (fun _ _ => by simp)
        rw [hcon, pair_count_range]
      rw [List.map_congr_left (fun a _ => hm3 a), hconst, List.length_range]
    rw [h1, h2, h3]
  have hc_len : (crossEqs q s m l).length = 3 * (unorderedCrossTriples s m l).length := by
    unfold crossEqs crossTriples
    rw [List.length_map, List.length_flatMap]
    have h3 : (unorderedCrossTriples s m l).map (fun t => (threeMidpoints t.1 t.2.1 t.2.2).length) =
        (unorderedCrossTriples s m l).map (fun _ => 3) :=
      List.map_congr_left (fun _ _ => rfl)
    rw [h3, hconst, Nat.mul_comm]
  rw [hc_len, hu_len]
  have hB : B_sharp r = 3 * (r * r * (r - 1)) := by unfold B_sharp; simp [show ¬ r ≤ 1 by omega]
  rw [hB]
  by_cases hm0 : m = 0
  · subst hm0; simp
  by_cases hl0 : l = 0
  · subst hl0; simp
  -- Prove `2 * (s*m*l + (m*(m-1)/2)*l + m*(l*(l-1)/2)) ≤ 2 * (r*r*(r-1))`!
  have h2m : 2 * (m * (m - 1) / 2) ≤ m * (m - 1) := Nat.mul_div_le (m * (m - 1)) 2
  have h2l : 2 * (l * (l - 1) / 2) ≤ l * (l - 1) := Nat.mul_div_le (l * (l - 1)) 2
  have hbound : 2 * (s * m * l + (m * (m - 1) / 2) * l + m * (l * (l - 1) / 2)) ≤
      m * l * (2 * s + (m - 1) + (l - 1)) := by
    have h1 : 2 * ((m * (m - 1) / 2) * l) ≤ m * (m - 1) * l := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right l h2m
    have h2 : 2 * (m * (l * (l - 1) / 2)) ≤ m * (l * (l - 1)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm 2 m, Nat.mul_assoc]; exact Nat.mul_le_mul_left m h2l
    have h3 : 2 * (s * m * l) + m * (m - 1) * l + m * (l * (l - 1)) =
        m * l * (2 * s + (m - 1) + (l - 1)) := by grind
    rw [Nat.mul_add, Nat.mul_add, ← h3]
    exact Nat.add_le_add (Nat.add_le_add_left h1 _) h2
  have hml : m * l ≤ r * r := Nat.mul_le_mul (by omega) (by omega)
  have hsum : 2 * s + (m - 1) + (l - 1) ≤ 2 * (r - 1) := by omega
  have hprod : m * l * (2 * s + (m - 1) + (l - 1)) ≤ r * r * (2 * (r - 1)) :=
    Nat.mul_le_mul hml hsum
  have hfinal : r * r * (2 * (r - 1)) = 2 * (r * r * (r - 1)) := by grind
  have htot : 2 * (s * m * l + (m * (m - 1) / 2) * l + m * (l * (l - 1) / 2)) ≤ 2 * (r * r * (r - 1)) :=
    Nat.le_trans hbound (Nat.le_trans hprod (Nat.le_of_eq hfinal))
  omega

/-! ## Section 3. Exact Crossing 3-AP Equivalence (Even with Shared Vertices in `(I ∩ J) \ H`) -/

/-- `n`-coordinate vector equation satisfaction `∀ c : Fin n, w · Z_c ≡ 0 (mod q)`. -/
def eqZeroN (q d n : Nat) (w : Fin d → Nat) (Z : Fin n → Fin d → Nat) : Bool :=
  (List.finRange n).all (fun c => eqZero q d w (Z c))

/-- Product indicator of a subset `S` of equations on `Z : Fin n → Fin d → Nat`. -/
def prodEqIndN (q d n : Nat) (eqs : List (Fin d → Nat)) (S : List Nat) (Z : Fin n → Fin d → Nat) : R :=
  if S.all (fun i => match eqs[i]? with | some w => eqZeroN q d n w Z | none => false) then 1 else 0

/-- Single-coordinate evaluation of `apEqVec q d p1 p2 p3` against `z : Fin d → Nat`! -/
theorem eqZero_apEqVec_iff {q d p1 p2 p3 : Nat} (hq : 3 ≤ q)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (hp1 : p1 < d) (hp2 : p2 < d) (hp3 : p3 < d) (z : Fin d → Nat) :
    eqZero q d (apEqVec q d p1 p2 p3) z = true ↔
      (z ⟨p1, hp1⟩ + z ⟨p3, hp3⟩) % q = (2 * z ⟨p2, hp2⟩) % q := by
  have hq_pos : 0 < q := by omega
  unfold eqZero vecDot
  rw [decide_eq_true_eq]
  have hdot : (List.finRange d).foldl (fun acc i => (acc + apEqVec q d p1 p2 p3 i * z i) % q) 0 % q =
      (z ⟨p1, hp1⟩ + z ⟨p3, hp3⟩ + (q - 2) * z ⟨p2, hp2⟩) % q := by
    rw [foldl_add_mod_zero_eq_sum_mod]
    have hsplit : ∀ (L : List (Fin d)) (f : Fin d → Nat),
        L.Nodup → (∀ i ∈ L, i.val ≠ p1 → i.val ≠ p2 → i.val ≠ p3 → f i = 0) →
        ⟨p1, hp1⟩ ∈ L → ⟨p2, hp2⟩ ∈ L → ⟨p3, hp3⟩ ∈ L →
        (L.map f).sum = f ⟨p1, hp1⟩ + f ⟨p2, hp2⟩ + f ⟨p3, hp3⟩ := by
      intro L f hnd h0 hm1 hm2 hm3
      have hgen : ∀ (M : List (Fin d)), M.Nodup →
          (∀ i ∈ M, i.val ≠ p1 → i.val ≠ p2 → i.val ≠ p3 → f i = 0) →
          (M.map f).sum =
            (if ⟨p1, hp1⟩ ∈ M then f ⟨p1, hp1⟩ else 0) +
            (if ⟨p2, hp2⟩ ∈ M then f ⟨p2, hp2⟩ else 0) +
            (if ⟨p3, hp3⟩ ∈ M then f ⟨p3, hp3⟩ else 0) := by
        intro M; induction M with
        | nil => intro _ _; simp
        | cons x xs ihM =>
          intro hndM h0M; rw [List.nodup_cons] at hndM
          simp only [List.map_cons, List.sum_cons, ihM hndM.2 (fun y hy => h0M y (List.mem_cons_of_mem x hy)), List.mem_cons]
          by_cases hx1 : x = ⟨p1, hp1⟩
          · subst hx1
            have hn2 : (⟨p2, hp2⟩ : Fin d) ≠ ⟨p1, hp1⟩ := fun e => h12 (congrArg Fin.val e).symm
            have hn3 : (⟨p3, hp3⟩ : Fin d) ≠ ⟨p1, hp1⟩ := fun e => h13 (congrArg Fin.val e).symm
            simp [hndM.1, hn2, hn3]; omega
          · by_cases hx2 : x = ⟨p2, hp2⟩
            · subst hx2
              have hn1 : (⟨p1, hp1⟩ : Fin d) ≠ ⟨p2, hp2⟩ := fun e => h12 (congrArg Fin.val e)
              have hn3 : (⟨p3, hp3⟩ : Fin d) ≠ ⟨p2, hp2⟩ := fun e => h23 (congrArg Fin.val e).symm
              simp [hndM.1, hn1, hn3]; omega
            · by_cases hx3 : x = ⟨p3, hp3⟩
              · subst hx3
                have hn1 : (⟨p1, hp1⟩ : Fin d) ≠ ⟨p3, hp3⟩ := fun e => h13 (congrArg Fin.val e)
                have hn2 : (⟨p2, hp2⟩ : Fin d) ≠ ⟨p3, hp3⟩ := fun e => h23 (congrArg Fin.val e)
                simp [hndM.1, hn1, hn2]; omega
              · have hne1 : x.val ≠ p1 := fun e => hx1 (Fin.ext e)
                have hne2 : x.val ≠ p2 := fun e => hx2 (Fin.ext e)
                have hne3 : x.val ≠ p3 := fun e => hx3 (Fin.ext e)
                have hfx : f x = 0 := h0M x (List.mem_cons_self ..) hne1 hne2 hne3
                have hn1 : (⟨p1, hp1⟩ : Fin d) ≠ x := fun e => hx1 e.symm
                have hn2 : (⟨p2, hp2⟩ : Fin d) ≠ x := fun e => hx2 e.symm
                have hn3 : (⟨p3, hp3⟩ : Fin d) ≠ x := fun e => hx3 e.symm
                simp [hfx, hn1, hn2, hn3]
      rw [hgen L hnd h0, ite_eq_left hm1, ite_eq_left hm2, ite_eq_left hm3]
    rw [hsplit (List.finRange d) (fun i => apEqVec q d p1 p2 p3 i * z i) (List.nodup_finRange d)
          (fun i _ h1 h2 h3 => by simp [apEqVec, h1, h2, h3])
          (List.mem_finRange _) (List.mem_finRange _) (List.mem_finRange _)]
    have hne21 : p2 ≠ p1 := fun e => h12 e.symm
    have hne31 : p3 ≠ p1 := fun e => h13 e.symm
    simp only [apEqVec, ite_true, hne21, h23, hne31, ite_false, Nat.one_mul]
    congr 1; omega
  have hmod : (List.finRange d).foldl (fun acc i => (acc + apEqVec q d p1 p2 p3 i * z i) % q) 0 % q =
      (List.finRange d).foldl (fun acc i => (acc + apEqVec q d p1 p2 p3 i * z i) % q) 0 := by
    have hlt : (List.finRange d).foldl (fun acc i => (acc + apEqVec q d p1 p2 p3 i * z i) % q) 0 < q := by
      have hgen : ∀ (L : List (Fin d)) (acc : Nat), acc < q →
          L.foldl (fun a i => (a + apEqVec q d p1 p2 p3 i * z i) % q) acc < q := by
        intro L; induction L with
        | nil => intro _ h; exact h
        | cons _ _ ih => intro acc _; exact ih _ (Nat.mod_lt _ hq_pos)
      exact hgen _ 0 hq_pos
    exact Nat.mod_eq_of_lt hlt
  rw [← hmod, hdot]
  let a := z ⟨p1, hp1⟩ + z ⟨p3, hp3⟩
  let b := z ⟨p2, hp2⟩
  change (a + (q - 2) * b) % q = 0 ↔ a % q = (2 * b) % q
  have hsum_q : (q - 2) * b + 2 * b = q * b := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 2 ≤ q)]
  constructor
  · intro h0
    have hadd : (a + (q - 2) * b + 2 * b) % q = (2 * b) % q := by
      rw [Nat.add_mod, h0, Nat.zero_add, Nat.mod_mod]
    rw [Nat.add_assoc, hsum_q, Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod] at hadd
    exact hadd
  · intro heq
    rw [Nat.add_mod, heq, ← Nat.add_mod, Nat.add_comm (2 * b), hsum_q, Nat.mul_mod_right]

/-- Vector equivalence: `eqZeroN q d n (apEqVec q d p1 p2 p3) Z = isGroup3AP q n (fun c => Z c p1) (fun c => Z c p2) (fun c => Z c p3)`! -/
theorem eqZeroN_apEqVec_eq_isGroup3AP {q d n p1 p2 p3 : Nat} (hq : 3 ≤ q)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (hp1 : p1 < d) (hp2 : p2 < d) (hp3 : p3 < d) (Z : Fin n → Fin d → Nat) :
    eqZeroN q d n (apEqVec q d p1 p2 p3) Z =
      isGroup3AP q n (fun c => Z c ⟨p1, hp1⟩) (fun c => Z c ⟨p2, hp2⟩) (fun c => Z c ⟨p3, hp3⟩) := by
  apply Bool.eq_iff_iff.mpr
  unfold eqZeroN isGroup3AP
  simp only [List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun h c hc => (eqZero_apEqVec_iff hq h12 h13 h23 hp1 hp2 hp3 (Z c)).mp (h c hc),
         fun h c hc => (eqZero_apEqVec_iff hq h12 h13 h23 hp1 hp2 hp3 (Z c)).mpr (h c hc)⟩

private theorem sort_three_cross {s m l p1 p2 p3 : Nat}
    (hp12 : p1 ≠ p2) (hp23 : p2 ≠ p3) (hp13 : p1 ≠ p3)
    (hp1 : p1 < s + m + l) (hp2 : p2 < s + m + l) (hp3 : p3 < s + m + l)
    (hmeetX : (s ≤ p1 ∧ p1 < s + m) ∨ (s ≤ p2 ∧ p2 < s + m) ∨ (s ≤ p3 ∧ p3 < s + m))
    (hmeetY : s + m ≤ p1 ∨ s + m ≤ p2 ∨ s + m ≤ p3) :
    ∃ a b c, a < b ∧ b < c ∧ c < s + m + l ∧
      ((s ≤ a ∧ a < s + m) ∨ (s ≤ b ∧ b < s + m) ∨ (s ≤ c ∧ c < s + m)) ∧
      (s + m ≤ a ∨ s + m ≤ b ∨ s + m ≤ c) ∧
      ((p1, p2, p3) ∈ threeMidpoints a b c ∨ (p3, p2, p1) ∈ threeMidpoints a b c) := by
  unfold threeMidpoints
  have hor3 : ∀ {P1 P2 P3 : Prop}, P1 ∨ P2 ∨ P3 →
      (P1 ∨ P3 ∨ P2) ∧ (P2 ∨ P1 ∨ P3) ∧ (P3 ∨ P2 ∨ P1) ∧ (P3 ∨ P1 ∨ P2) ∧ (P2 ∨ P3 ∨ P1) := by
    intro P1 P2 P3 h
    rcases h with h1 | h2 | h3
    · exact ⟨Or.inl h1, Or.inr (Or.inl h1), Or.inr (Or.inr h1), Or.inr (Or.inl h1), Or.inr (Or.inr h1)⟩
    · exact ⟨Or.inr (Or.inr h2), Or.inl h2, Or.inr (Or.inl h2), Or.inr (Or.inr h2), Or.inl h2⟩
    · exact ⟨Or.inr (Or.inl h3), Or.inr (Or.inr h3), Or.inl h3, Or.inl h3, Or.inr (Or.inl h3)⟩
  have hX := hor3 hmeetX
  have hY := hor3 hmeetY
  by_cases h13lt : p1 < p3
  · by_cases h12lt : p1 < p2
    · by_cases h23lt : p2 < p3
      · exact ⟨p1, p2, p3, h12lt, h23lt, hp3, hmeetX, hmeetY, Or.inl (List.mem_cons_self ..)⟩
      · exact ⟨p1, p3, p2, h13lt, by omega, hp2, hX.1, hY.1, Or.inl (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩
    · exact ⟨p2, p1, p3, by omega, h13lt, hp3, hX.2.1, hY.2.1, Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))⟩
  · by_cases h32lt : p3 < p2
    · by_cases h21lt : p2 < p1
      · exact ⟨p3, p2, p1, h32lt, h21lt, hp1, hX.2.2.1, hY.2.2.1, Or.inr (List.mem_cons_self ..)⟩
      · exact ⟨p3, p1, p2, by omega, by omega, hp2, hX.2.2.2.1, hY.2.2.2.1, Or.inr (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩
    · exact ⟨p2, p3, p1, by omega, by omega, hp1, hX.2.2.2.2, hY.2.2.2.2, Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))⟩

/-- **EXACT Crossing 3-AP Equivalence**:
    Even when `x` and `y` share elements from `(I ∩ J) \ H`, for odd prime `q ≥ 3` and `V` injective mod `q`,
    if `(h ++ x).Nodup`, `(h ++ y).Nodup`, and neither `h ++ x` nor `h ++ y` has a group 3-AP, then:
    `hasGroup3AP q n V (unionSorted (sortList (h ++ x)) (sortList (h ++ y))) = (crossEqs q s m l).any (fun w => eqZeroN q (s+m+l) n w Z)`! -/
theorem hasGroup3AP_iff_any_crossEq {q n s m l : Nat} (hq_prime : IsPrime q) (hq : 3 ≤ q)
    (V : List (Fin n → Nat))
    (hV_inj : ∀ i j, i < V.length → j < V.length → (∀ c : Fin n, (V.getD i (fun _ => 0)) c % q = (V.getD j (fun _ => 0)) c % q) → i = j)
    {h x y : List Nat}
    (hh_len : h.length = s) (hx_len : x.length = m) (hy_len : y.length = l)
    (hhx_nd : (h ++ x).Nodup) (hhy_nd : (h ++ y).Nodup)
    (hh_lt : ∀ v ∈ h, v < V.length) (hx_lt : ∀ v ∈ x, v < V.length) (hy_lt : ∀ v ∈ y, v < V.length)
    (hno_hx : hasGroup3AP q n V (sortList (h ++ x)) = false)
    (hno_hy : hasGroup3AP q n V (sortList (h ++ y)) = false) :
    let u := h ++ x ++ y
    let Z : Fin n → Fin (s + m + l) → Nat := fun c i => (V.getD (u.getD i.val 0) (fun _ => 0)) c
    hasGroup3AP q n V (unionSorted (sortList (h ++ x)) (sortList (h ++ y))) =
      (crossEqs q s m l).any (fun w => eqZeroN q (s + m + l) n w Z) := by
  intro u Z
  have hq_pos : 0 < q := by omega
  have hu_len : u.length = s + m + l := by simp [u, hh_len, hx_len, hy_len]; omega
  have hu_lt : ∀ v ∈ u, v < V.length := fun v hv => by
    simp only [u, List.mem_append] at hv
    rcases hv with (h1 | h2) | h3
    · exact hh_lt v h1
    · exact hx_lt v h2
    · exact hy_lt v h3
  have hu_mem_iff : ∀ v, v ∈ unionSorted (sortList (h ++ x)) (sortList (h ++ y)) ↔ v ∈ u := fun v => by
    rw [mem_unionSorted_iff, mem_sortList_iff, mem_sortList_iff]
    simp only [u, List.mem_append]
    constructor
    · rintro ((h1 | h2) | (h3 | h4))
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h2)
      · exact Or.inl (Or.inl h3)
      · exact Or.inr h4
    · rintro ((h1 | h2) | h3)
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr (Or.inr h3)
  have hgetV : ∀ v, v < V.length → V[v]? = some (V.getD v (fun _ => 0)) := fun v hv => by
    rw [list_getD_eq_getElem _ _ _ hv, List.getElem?_eq_getElem hv]
  apply Bool.eq_iff_iff.mpr
  constructor
  · -- Forward `(→)`: 3-AP in `U` must meet `x \ (h ++ y)` and `y \ (h ++ x)`!
    intro h3
    unfold hasGroup3AP at h3
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h3
    obtain ⟨v1, hv1U, v2, hv2U, v3, hv3U, ⟨h12, h23, h13⟩, hmatch⟩ := h3
    have hv1_lt : v1 < V.length := hu_lt v1 ((hu_mem_iff v1).mp hv1U)
    have hv2_lt : v2 < V.length := hu_lt v2 ((hu_mem_iff v2).mp hv2U)
    have hv3_lt : v3 < V.length := hu_lt v3 ((hu_mem_iff v3).mp hv3U)
    rw [hgetV v1 hv1_lt, hgetV v2 hv2_lt, hgetV v3 hv3_lt] at hmatch
    -- Not all three in `h ++ x`, and not all three in `h ++ y`!
    have hnot_all_hx : ¬ (v1 ∈ h ++ x ∧ v2 ∈ h ++ x ∧ v3 ∈ h ++ x) := by
      rintro ⟨m1, m2, m3⟩
      have htrue : hasGroup3AP q n V (sortList (h ++ x)) = true := by
        unfold hasGroup3AP; simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨v1, (mem_sortList_iff _ _).mpr m1, v2, (mem_sortList_iff _ _).mpr m2,
          v3, (mem_sortList_iff _ _).mpr m3, ⟨h12, h23, h13⟩, ?_⟩
        rw [hgetV v1 hv1_lt, hgetV v2 hv2_lt, hgetV v3 hv3_lt]; exact hmatch
      rw [htrue] at hno_hx; cases hno_hx
    have hnot_all_hy : ¬ (v1 ∈ h ++ y ∧ v2 ∈ h ++ y ∧ v3 ∈ h ++ y) := by
      rintro ⟨m1, m2, m3⟩
      have htrue : hasGroup3AP q n V (sortList (h ++ y)) = true := by
        unfold hasGroup3AP; simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨v1, (mem_sortList_iff _ _).mpr m1, v2, (mem_sortList_iff _ _).mpr m2,
          v3, (mem_sortList_iff _ _).mpr m3, ⟨h12, h23, h13⟩, ?_⟩
        rw [hgetV v1 hv1_lt, hgetV v2 hv2_lt, hgetV v3 hv3_lt]; exact hmatch
      rw [htrue] at hno_hy; cases hno_hy
    -- Pick an index in `u = h ++ x ++ y` for each vertex `v`:
    -- if `v ∈ h` pick in `[0, s)`, else if `v ∈ x` pick in `[s, s+m)`, else `v ∈ y` pick in `[s+m, s+m+l)`!
    -- Wait: what if `v ∈ x ∩ y`? If `v ∉ h ++ x`, it's ONLY in `y` -> `[s+m, s+m+l)`.
    -- If `v ∉ h ++ y`, it's ONLY in `x` -> `[s, s+m)`.
    -- So choosing: `v ∈ y ∧ v ∉ h ++ x` -> `[s+m, s+m+l)`, `v ∈ x` -> `[s, s+m)`, `v ∈ h` -> `[0, s)` ALWAYS hits both blocks!
    have hpick : ∀ v, v ∈ u →
        ∃ p : Nat, p < s + m + l ∧ u.getD p 0 = v ∧
          (v ∉ h ++ y → s ≤ p ∧ p < s + m) ∧
          (v ∉ h ++ x → s + m ≤ p) := by
      intro v hv
      simp only [u, List.mem_append] at hv
      by_cases hvy : v ∉ h ++ x
      · have hmemy : v ∈ y := by rcases hv with (h1 | h2) | h3; exact absurd (List.mem_append_left _ h1) hvy; exact absurd (List.mem_append_right _ h2) hvy; exact h3
        obtain ⟨k, hk, hkget⟩ := List.getElem_of_mem hmemy
        refine ⟨s + m + k, by omega, ?_, fun hny => absurd (List.mem_append_right _ hmemy) hny, fun _ => by omega⟩
        rw [list_getD_eq_getElem _ _ _ (by omega)]
        dsimp only [u]; rw [List.getElem_append_right (by simp [hh_len, hx_len])]
        have hidx : s + m + k - (h ++ x).length = k := by simp [hh_len, hx_len]
        simp only [hidx]; exact hkget
      · have hmemhx : v ∈ h ++ x := Classical.byContradiction (fun hno => hvy hno)
        rcases List.mem_append.mp hmemhx with hmh | hmx
        · obtain ⟨k, hk, hkget⟩ := List.getElem_of_mem hmh
          refine ⟨k, by omega, ?_, fun hny => absurd (List.mem_append_left _ hmh) hny, fun hnx => absurd hmemhx hnx⟩
          rw [list_getD_eq_getElem _ _ _ (by omega)]
          dsimp only [u]; rw [List.getElem_append_left (by simp [hh_len, hx_len]; omega), List.getElem_append_left (by omega)]
          exact hkget
        · obtain ⟨k, hk, hkget⟩ := List.getElem_of_mem hmx
          refine ⟨s + k, by omega, ?_, fun _ => by omega, fun hnx => absurd hmemhx hnx⟩
          rw [list_getD_eq_getElem _ _ _ (by omega)]
          dsimp only [u]; rw [List.getElem_append_left (by simp [hh_len, hx_len]; omega), List.getElem_append_right (by omega)]
          have hidx : s + k - h.length = k := by omega
          simp only [hidx]; exact hkget
    obtain ⟨p1, hp1, hu1, hx1, hy1⟩ := hpick v1 ((hu_mem_iff v1).mp hv1U)
    obtain ⟨p2, hp2, hu2, hx2, hy2⟩ := hpick v2 ((hu_mem_iff v2).mp hv2U)
    obtain ⟨p3, hp3, hu3, hx3, hy3⟩ := hpick v3 ((hu_mem_iff v3).mp hv3U)
    have hp12 : p1 ≠ p2 := fun e => h12 (by rw [← hu1, ← hu2, e])
    have hp23 : p2 ≠ p3 := fun e => h23 (by rw [← hu2, ← hu3, e])
    have hp13 : p1 ≠ p3 := fun e => h13 (by rw [← hu1, ← hu3, e])
    have hmeetX : (s ≤ p1 ∧ p1 < s + m) ∨ (s ≤ p2 ∧ p2 < s + m) ∨ (s ≤ p3 ∧ p3 < s + m) := by
      by_cases m1 : v1 ∈ h ++ y
      · by_cases m2 : v2 ∈ h ++ y
        · have m3 : v3 ∉ h ++ y := fun h3' => hnot_all_hy ⟨m1, m2, h3'⟩
          exact Or.inr (Or.inr (hx3 m3))
        · exact Or.inr (Or.inl (hx2 m2))
      · exact Or.inl (hx1 m1)
    have hmeetY : s + m ≤ p1 ∨ s + m ≤ p2 ∨ s + m ≤ p3 := by
      by_cases m1 : v1 ∈ h ++ x
      · by_cases m2 : v2 ∈ h ++ x
        · have m3 : v3 ∉ h ++ x := fun h3' => hnot_all_hx ⟨m1, m2, h3'⟩
          exact Or.inr (Or.inr (hy3 m3))
        · exact Or.inr (Or.inl (hy2 m2))
      · exact Or.inl (hy1 m1)
    -- Either `(p1, p2, p3)` or `(p3, p2, p1)` has endpoints ordered `<` and lies in `crossTriples s m l`!
    have hex_tr : ∃ tr ∈ crossTriples s m l,
        (tr = (p1, p2, p3) ∨ tr = (p3, p2, p1)) := by
      obtain ⟨a, b, c, hab, hbc, hc, hX', hY', hor⟩ := sort_three_cross hp12 hp23 hp13 hp1 hp2 hp3 hmeetX hmeetY
      have habc : (a, b, c) ∈ unorderedCrossTriples s m l := mem_unorderedCrossTriples_of_spec hab hbc hc hX' hY'
      rcases hor with hm1 | hm2
      · exact ⟨(p1, p2, p3), List.mem_flatMap.mpr ⟨(a, b, c), habc, hm1⟩, Or.inl rfl⟩
      · exact ⟨(p3, p2, p1), List.mem_flatMap.mpr ⟨(a, b, c), habc, hm2⟩, Or.inr rfl⟩
    obtain ⟨tr, htr, hcase⟩ := hex_tr
    rw [List.any_eq_true]
    refine ⟨apEqVec q (s + m + l) tr.1 tr.2.1 tr.2.2, List.mem_map.mpr ⟨tr, htr, rfl⟩, ?_⟩
    rcases hcase with rfl | rfl
    · rw [eqZeroN_apEqVec_eq_isGroup3AP hq hp12 hp13 hp23 hp1 hp2 hp3 Z]
      dsimp only [Z]; simp only [hu1, hu2, hu3]; exact hmatch
    · rw [eqZeroN_apEqVec_eq_isGroup3AP hq hp23.symm hp13.symm hp12.symm hp3 hp2 hp1 Z]
      dsimp only [Z]; simp only [hu1, hu2, hu3]
      unfold isGroup3AP at hmatch ⊢
      rw [List.all_eq_true] at hmatch ⊢
      intro c hc; have := hmatch c hc; simp only [decide_eq_true_eq] at this ⊢; rwa [Nat.add_comm]
  · -- Backward `(←)`: any satisfied crossing equation yields 3 PAIRWISE DISTINCT vertices in `U`!
    intro hany
    rw [List.any_eq_true] at hany
    obtain ⟨w, hw, hsat⟩ := hany
    unfold crossEqs at hw
    rw [List.mem_map] at hw
    obtain ⟨⟨p1, p2, p3⟩, htr, rfl⟩ := hw
    obtain ⟨hp13lt, hp21, hp23, hp1, hp2, hp3, _, _, _, _⟩ := mem_crossTriples_spec htr
    have hp12 : p1 ≠ p2 := fun e => hp21 e.symm
    have hp13 : p1 ≠ p3 := by omega
    rw [eqZeroN_apEqVec_eq_isGroup3AP hq hp12 hp13 hp23 hp1 hp2 hp3 Z] at hsat
    let v1 := u.getD p1 0
    let v2 := u.getD p2 0
    let v3 := u.getD p3 0
    have hv1u : v1 ∈ u := by dsimp only [v1]; rw [list_getD_eq_getElem _ _ _ (by omega)]; exact List.getElem_mem _
    have hv2u : v2 ∈ u := by dsimp only [v2]; rw [list_getD_eq_getElem _ _ _ (by omega)]; exact List.getElem_mem _
    have hv3u : v3 ∈ u := by dsimp only [v3]; rw [list_getD_eq_getElem _ _ _ (by omega)]; exact List.getElem_mem _
    have hv1_lt : v1 < V.length := hu_lt v1 hv1u
    have hv2_lt : v2 < V.length := hu_lt v2 hv2u
    have hv3_lt : v3 < V.length := hu_lt v3 hv3u
    -- Key fact: no vertex appears 3 times in `u = (h ++ x) ++ y` since `(h ++ x).Nodup` and `y.Nodup`!
    have hy_nd : y.Nodup := (List.nodup_append.mp hhy_nd).2.1
    have hnot_all_eq : ¬ (v1 = v2 ∧ v2 = v3) := by
      rintro ⟨h12, h23⟩
      -- Every index `< s + m` is in `h ++ x` (Nodup) and every index `≥ s + m` is in `y` (Nodup).
      -- Among 3 pairwise distinct indices `p1, p2, p3`, at least 2 lie in the SAME block!
      have hsame_hx : ∀ i j, i < s + m → j < s + m → u.getD i 0 = u.getD j 0 → i = j := by
        intro i j hi hj heq
        have hlen_hx : (h ++ x).length = s + m := by simp [hh_len, hx_len]
        rw [list_getD_eq_getElem _ _ _ (by omega), list_getD_eq_getElem _ _ _ (by omega)] at heq
        dsimp only [u] at heq
        rw [List.getElem_append_left (as := h ++ x) (by omega),
            List.getElem_append_left (as := h ++ x) (by omega)] at heq
        exact nodup_getElem_inj hhx_nd (by omega) (by omega) heq
      have hsame_y : ∀ i j, s + m ≤ i → i < s + m + l → s + m ≤ j → j < s + m + l → u.getD i 0 = u.getD j 0 → i = j := by
        intro i j hi1 hi2 hj1 hj2 heq
        rw [list_getD_eq_getElem _ _ _ (by omega), list_getD_eq_getElem _ _ _ (by omega)] at heq
        dsimp only [u] at heq
        rw [List.getElem_append_right (by simp [hh_len, hx_len]; omega),
            List.getElem_append_right (by simp [hh_len, hx_len]; omega)] at heq
        have hlen_hx : (h ++ x).length = s + m := by simp [hh_len, hx_len]
        have hsub := nodup_getElem_inj hy_nd (by omega) (by omega) heq
        omega
      by_cases b1 : p1 < s + m <;> by_cases b2 : p2 < s + m <;> by_cases b3 : p3 < s + m
      · exact hp12 (hsame_hx p1 p2 b1 b2 h12)
      · exact hp12 (hsame_hx p1 p2 b1 b2 h12)
      · exact hp13 (hsame_hx p1 p3 b1 b3 (h12.trans h23))
      · exact hp23 (hsame_y p2 p3 (by omega) hp2 (by omega) hp3 h23)
      · exact hp23 (hsame_hx p2 p3 b2 b3 h23)
      · exact hp13 (hsame_y p1 p3 (by omega) hp1 (by omega) hp3 (h12.trans h23))
      · exact hp12 (hsame_y p1 p2 (by omega) hp1 (by omega) hp2 h12)
      · exact hp12 (hsame_y p1 p2 (by omega) hp1 (by omega) hp2 h12)
    -- Modular 3-AP implies if any 2 vertices are equal, all 3 are equal (since `q ≥ 3` is prime and `V` is injective mod `q`)!
    have hsat_c : ∀ c : Fin n, ((V.getD v1 (fun _ => 0)) c + (V.getD v3 (fun _ => 0)) c) % q =
        (2 * (V.getD v2 (fun _ => 0)) c) % q := by
      intro c; unfold isGroup3AP at hsat
      exact of_decide_eq_true (List.all_eq_true.mp hsat c (List.mem_finRange c))
    have hmod_cancel : ∀ a b : Nat, (a + b) % q = (2 * a) % q → a % q = b % q := by
      intro a b hmod
      have ha : a % q < q := Nat.mod_lt a hq_pos
      have hb : b % q < q := Nat.mod_lt b hq_pos
      have h2 : (2 * a) % q = (a + a) % q := by congr 1; omega
      rw [h2, Nat.add_mod a b, Nat.add_mod a a] at hmod
      let x1 := a % q; let y1 := b % q
      change x1 = y1
      have hm : (x1 + y1) % q = (x1 + x1) % q := hmod
      by_cases h1 : x1 + y1 < q <;> by_cases h2' : x1 + x1 < q
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2'] at hm; omega
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega : q ≤ x1 + x1),
            Nat.mod_eq_of_lt (by omega : x1 + x1 - q < q)] at hm; omega
      · rw [Nat.mod_eq_sub_mod (by omega : q ≤ x1 + y1),
            Nat.mod_eq_of_lt (by omega : x1 + y1 - q < q), Nat.mod_eq_of_lt h2'] at hm; omega
      · rw [Nat.mod_eq_sub_mod (by omega : q ≤ x1 + y1),
            Nat.mod_eq_of_lt (by omega : x1 + y1 - q < q),
            Nat.mod_eq_sub_mod (by omega : q ≤ x1 + x1),
            Nat.mod_eq_of_lt (by omega : x1 + x1 - q < q)] at hm; omega
    have h2_cancel : ∀ a b : Nat, (2 * a) % q = (2 * b) % q → a % q = b % q := by
      intro a b hmod
      obtain ⟨inv2, hinv2_lt, hinv2⟩ := prime_exists_inv hq_prime (by rw [Nat.mod_eq_of_lt (by omega : 2 < q)]; decide) (Nat.mod_lt 2 hq_pos)
      rw [Nat.mod_eq_of_lt (by omega : 2 < q)] at hinv2
      have h1 : (inv2 * (2 * a)) % q = (inv2 * (2 * b)) % q := by
        rw [Nat.mul_mod inv2 (2 * a), hmod, ← Nat.mul_mod inv2 (2 * b)]
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_mod (inv2 * 2) a, Nat.mul_mod (inv2 * 2) b,
          Nat.mul_comm inv2 2, hinv2, Nat.one_mul, Nat.one_mul, Nat.mod_mod, Nat.mod_mod] at h1
      exact h1
    have hv12 : v1 ≠ v2 := by
      intro e; apply hnot_all_eq; refine ⟨e, ?_⟩
      apply hV_inj v2 v3 hv2_lt hv3_lt; intro c
      have hc := hsat_c c; rw [e] at hc; exact hmod_cancel _ _ hc
    have hv23 : v2 ≠ v3 := by
      intro e; apply hnot_all_eq; refine ⟨?_, e⟩
      apply hV_inj v1 v2 hv1_lt hv2_lt; intro c
      have hc := hsat_c c; rw [← e, Nat.add_comm] at hc; exact (hmod_cancel _ _ hc).symm
    have hv13 : v1 ≠ v3 := by
      intro e; apply hnot_all_eq; refine ⟨?_, ?_⟩
      · apply hV_inj v1 v2 hv1_lt hv2_lt; intro c
        have hc := hsat_c c; rw [← e] at hc
        have h2a : (V.getD v1 (fun _ => 0)) c + (V.getD v1 (fun _ => 0)) c = 2 * (V.getD v1 (fun _ => 0)) c := by omega
        rw [h2a] at hc; exact h2_cancel _ _ hc
      · apply hV_inj v2 v3 hv2_lt hv3_lt; intro c
        have hc := hsat_c c; rw [e] at hc
        have h2a : (V.getD v3 (fun _ => 0)) c + (V.getD v3 (fun _ => 0)) c = 2 * (V.getD v3 (fun _ => 0)) c := by omega
        rw [h2a] at hc; exact (h2_cancel _ _ hc).symm
    unfold hasGroup3AP; simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨v1, (hu_mem_iff v1).mpr hv1u, v2, (hu_mem_iff v2).mpr hv2u, v3, (hu_mem_iff v3).mpr hv3u,
      ⟨hv12, hv23, hv13⟩, ?_⟩
    rw [hgetV v1 hv1_lt, hgetV v2 hv2_lt, hgetV v3 hv3_lt]; exact hsat

/-! ## Section 4. General Predicate Whitney NBC & Rank-`(2r-1)` Crossing Equation Projection -/

/-- **General `InSpan`-Closed Predicate Whitney NBC**:
    Works identically for 1-coordinate `eqZero` AND `n`-coordinate vector `eqZeroN` (and projected equations!).
    Returns a canonical `Nodup` list `surv` of strictly increasing equation index lists `S` with
    `1 ≤ S.length ≤ d` and `∀ i ∈ S, i < eqs.length`, independent of `P`! -/
theorem whitney_nbc_indicator_pred {q d : Nat} (hq : IsPrime q) (eqs : List (Fin d → Nat))
    (hnz : ∀ w ∈ eqs, ∃ i : Fin d, w i % q ≠ 0) :
    ∃ surv : List (List Nat),
      (∀ S ∈ surv, 1 ≤ S.length ∧ S.length ≤ d ∧ S.Pairwise (· < ·) ∧ ∀ i ∈ S, i < eqs.length) ∧
      surv.Nodup ∧
      ∀ (P : (Fin d → Nat) → Bool),
        (∀ vs w, InSpan q d vs w → (∀ v ∈ vs, P v = true) → P w = true) →
        (if eqs.any P then (1 : R) else 0) =
          sumR surv (fun S =>
            (if S.length % 2 = 1 then (1 : R) else -1) *
            (if S.all (fun i => match eqs[i]? with | some w => P w | none => false) then (1 : R) else 0)) := by
  letI : ∀ (vs : List (Fin d → Nat)) (w : Fin d → Nat), Decidable (InSpan q d vs w) :=
    fun _ _ => Classical.propDecidable _
  let vecsBefore (S : List Nat) (i : Nat) : List (Fin d → Nat) :=
    (S.filter (· < i)).filterMap (fun j => eqs[j]?)
  let isDepAt (S : List Nat) (i : Nat) : Bool :=
    match eqs[i]? with
    | some w => decide (InSpan q d (vecsBefore S i) w)
    | none => false
  let firstDep (S : List Nat) : Option Nat :=
    (List.range eqs.length).find? (isDepAt S)
  let nonEmpty := (allSublists eqs.length).filter (fun S => !S.isEmpty)
  let surv := nonEmpty.filter (fun S => (firstDep S).isNone)
  have hall_spec : ∀ n, (allSublists n).Nodup ∧
      ∀ S ∈ allSublists n, S.Pairwise (· < ·) ∧ ∀ i ∈ S, i < n := by
    intro n; induction n with
    | zero =>
      refine ⟨by simp [allSublists, allSublists.go], fun S hS => ?_⟩
      simp only [allSublists, allSublists.go, List.mem_singleton] at hS; subst hS
      exact ⟨List.Pairwise.nil, fun _ h => by cases h⟩
    | succ n ih =>
      obtain ⟨hnod, hspec⟩ := ih
      change (allSublists n ++ (allSublists n).map (fun s => s ++ [n])).Nodup ∧ _
      refine ⟨?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨hnod, nodup_map_of_inj (fun a b h => List.append_inj_left' h rfl) hnod, ?_⟩
        intro a ha b hb heq
        rw [List.mem_map] at hb; obtain ⟨t, _, rfl⟩ := hb
        have hn_in : n ∈ a := by rw [heq]; simp
        have := (hspec a ha).2 n hn_in; omega
      · intro S hS
        change S ∈ allSublists n ++ (allSublists n).map (fun s => s ++ [n]) at hS
        rw [List.mem_append] at hS
        rcases hS with h1 | h2
        · obtain ⟨hpw, hlt⟩ := hspec S h1
          exact ⟨hpw, fun i hi => Nat.lt_succ_of_lt (hlt i hi)⟩
        · rw [List.mem_map] at h2; obtain ⟨t, ht, rfl⟩ := h2
          obtain ⟨hpw, hlt⟩ := hspec t ht
          refine ⟨?_, fun i hi => ?_⟩
          · rw [List.pairwise_append]
            exact ⟨hpw, List.pairwise_singleton _ _, fun a ha b hb => by
              rw [List.mem_singleton] at hb; subst hb; exact hlt a ha⟩
          · rw [List.mem_append, List.mem_singleton] at hi
            rcases hi with h1 | h2
            · exact Nat.lt_succ_of_lt (hlt i h1)
            · rw [h2]; exact Nat.lt_succ_self n
  have hdropLast : ∀ (s : List Nat) (h : s ≠ []), s.dropLast ++ [s.getLast h] = s := by
    intro s; induction s with
    | nil => intro h; exact absurd rfl h
    | cons a rest ih =>
      intro _; cases rest with
      | nil => rfl
      | cons b rest' =>
        have hne : b :: rest' ≠ [] := List.cons_ne_nil _ _
        simp only [List.dropLast_cons_of_ne_nil hne, List.getLast_cons hne, List.cons_append]
        congr 1; exact ih hne
  have hall_complete : ∀ n (S : List Nat), S.Pairwise (· < ·) → (∀ i ∈ S, i < n) → S ∈ allSublists n := by
    intro n; induction n with
    | zero =>
      intro S _ hlt; cases S with
      | nil => simp [allSublists, allSublists.go]
      | cons a _ => have := hlt a (List.mem_cons_self ..); omega
    | succ n ih =>
      intro S hpw hlt
      by_cases hn : n ∈ S
      · have hne : S ≠ [] := fun h => by subst h; cases hn
        have hdrop : S.dropLast ++ [S.getLast hne] = S := hdropLast S hne
        have hlast_eq : S.getLast hne = n := by
          have hlt_l := hlt _ (List.getLast_mem hne)
          rw [← hdrop] at hpw hn; rw [List.pairwise_append] at hpw
          rcases List.mem_append.mp hn with h1 | h2
          · have := hpw.2.2 n h1 (S.getLast hne) (List.mem_singleton_self _); omega
          · rw [List.mem_singleton] at h2; exact h2.symm
        rw [hlast_eq] at hdrop; rw [← hdrop] at hpw; rw [List.pairwise_append] at hpw
        have ht_in : S.dropLast ∈ allSublists n := ih S.dropLast hpw.1 (fun x hx =>
          hpw.2.2 x hx n (List.mem_singleton_self _))
        rw [← hdrop]
        change S.dropLast ++ [n] ∈ allSublists n ++ (allSublists n).map (fun s => s ++ [n])
        exact List.mem_append_right _ (List.mem_map.mpr ⟨_, ht_in, rfl⟩)
      · have hlt' : ∀ i ∈ S, i < n := fun i hi => by
          have h1 := hlt i hi; have h2 : i ≠ n := fun h => hn (h ▸ hi); omega
        change S ∈ allSublists n ++ (allSublists n).map (fun s => s ++ [n])
        exact List.mem_append_left _ (ih S hpw hlt')
  have hsurv_spec : ∀ S ∈ surv, 1 ≤ S.length ∧ S.length ≤ d ∧ S.Pairwise (· < ·) ∧ ∀ i ∈ S, i < eqs.length := by
    intro S hS
    simp only [surv, nonEmpty, List.mem_filter] at hS
    obtain ⟨⟨hS_all, hS_ne⟩, hS_none⟩ := hS
    obtain ⟨hpw, hlt⟩ := (hall_spec eqs.length).2 S hS_all
    have hlen1 : 1 ≤ S.length := by cases S with | nil => simp at hS_ne | cons _ _ => simp
    have hlen_le : S.length ≤ d := by
      by_cases hgt : d < S.length
      · exfalso
        let vs : List (Fin d → Nat) := S.filterMap (fun j => eqs[j]?)
        have hvs_eq : vs = S.map (fun j => eqs[j]?.getD (vecZero d)) := by
          have hgen : ∀ (L : List Nat), (∀ j ∈ L, j < eqs.length) →
              L.filterMap (fun j => eqs[j]?) = L.map (fun j => eqs[j]?.getD (vecZero d)) := by
            intro L; induction L with
            | nil => intro _; rfl
            | cons a as iha =>
              intro hL; have ha := hL a (List.mem_cons_self ..)
              have hget : eqs[a]? = some (eqs[a]'ha) := List.getElem?_eq_getElem ha
              simp only [List.filterMap_cons, hget, List.map_cons, Option.getD_some]
              congr 1; exact iha (fun x hx => hL x (List.mem_cons_of_mem a hx))
          exact hgen S hlt
        have hvs_len : vs.length = S.length := by rw [hvs_eq, List.length_map]
        obtain ⟨idx, hidx_vs, hspan⟩ := steinitz_dim_bound hq d vs (by omega)
        have hidx_S : idx < S.length := by omega
        let i := S[idx]'hidx_S
        have hi_lt : i < eqs.length := hlt i (List.getElem_mem hidx_S)
        have hget_i : eqs[i]? = some (eqs[i]'hi_lt) := List.getElem?_eq_getElem hi_lt
        have hvs_idx : vs[idx]'hidx_vs = eqs[i]'hi_lt := by
          have h1 : vs[idx]'hidx_vs = (S.map (fun j => eqs[j]?.getD (vecZero d)))[idx]'(by rw [← hvs_eq]; exact hidx_vs) := by
            simp [hvs_eq]
          rw [h1, List.getElem_map]
          change eqs[i]?.getD (vecZero d) = eqs[i]'hi_lt
          rw [hget_i]; rfl
        have hsub_before : ∀ u ∈ vs.take idx, u ∈ vecsBefore S i := by
          intro u hu; obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hu
          have ht_lt : t < idx ∧ t < vs.length := by rw [List.length_take] at ht; omega
          have ht_S : t < S.length := by omega
          have htake_eq : (vs.take idx)[t]'ht = vs[t]'ht_lt.2 := List.getElem_take
          have hvs_t : vs[t]'ht_lt.2 = (S.map (fun j => eqs[j]?.getD (vecZero d)))[t]'(by rw [← hvs_eq]; exact ht_lt.2) := by
            simp [hvs_eq]
          rw [htake_eq, hvs_t, List.getElem_map]
          have hSt_lt : S[t]'ht_S < eqs.length := hlt _ (List.getElem_mem ht_S)
          have hget_t : eqs[S[t]'ht_S]? = some (eqs[S[t]'ht_S]'hSt_lt) := List.getElem?_eq_getElem hSt_lt
          rw [hget_t, Option.getD_some]
          have hSt_lt_i : S[t]'ht_S < i := List.pairwise_iff_getElem.mp hpw t idx ht_S hidx_S ht_lt.1
          unfold vecsBefore; rw [List.mem_filterMap]
          exact ⟨S[t]'ht_S, List.mem_filter.mpr ⟨List.getElem_mem ht_S, decide_eq_true hSt_lt_i⟩, hget_t⟩
        have hdep_i : isDepAt S i = true := by
          unfold isDepAt; rw [hget_i]
          exact decide_eq_true (inSpan_mono q d hsub_before (hvs_idx ▸ hspan))
        have hsome : (firstDep S).isSome = true := by
          unfold firstDep; rw [List.find?_isSome]
          exact ⟨i, List.mem_range.mpr hi_lt, hdep_i⟩
        cases hf : firstDep S <;> simp [hf] at hS_none hsome
      · omega
    exact ⟨hlen1, hlen_le, hpw, hlt⟩
  refine ⟨surv, hsurv_spec, ((hall_spec eqs.length).1.filter _).filter _, ?_⟩
  intro P hP_span
  let prodP (S : List Nat) : R :=
    if S.all (fun i => match eqs[i]? with | some w => P w | none => false) then 1 else 0
  -- Step 1: Inclusion–Exclusion on `P`!
  have hie : (if eqs.any P then (1 : R) else 0) =
      sumR nonEmpty (fun S => (if S.length % 2 = 1 then (1 : R) else -1) * prodP S) := by
    have hprod_id : ∀ (m : Nat), m ≤ eqs.length →
        sumR (allSublists m) (fun S => (if S.length % 2 = 0 then (1 : R) else -1) * prodP S) =
        if (eqs.take m).any P then 0 else 1 := by
      intro m; induction m with
      | zero =>
        intro _
        simp only [allSublists, allSublists.go, List.take_zero, List.any_nil, Bool.false_eq_true,
          ite_false, sumR, List.length_nil, Nat.zero_mod, ite_true, prodP, List.all_nil, R.one_mul, R.add_zero]
      | succ m ih =>
        intro hle
        have hmap : ∀ {α β : Type} (L : List α) (f : α → β) (h : β → R),
            sumR (L.map f) h = sumR L (fun a => h (f a)) := by
          intro _ _ L f h; induction L with | nil => rfl | cons x xs ihL => simp [sumR, ihL]
        change sumR (allSublists m ++ (allSublists m).map (fun s => s ++ [m])) _ = _
        rw [sumR_append, hmap]
        have hget : eqs[m]? = some (eqs[m]'(by omega)) := List.getElem?_eq_getElem (by omega)
        have htake : eqs.take (m + 1) = eqs.take m ++ [eqs[m]'(by omega)] := List.take_succ_eq_append_getElem (by omega)
        rw [htake, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
        by_cases hzn : P (eqs[m]'(by omega)) = true
        · have hflip : sumR (allSublists m) (fun s =>
              (if (s ++ [m]).length % 2 = 0 then (1 : R) else -1) * prodP (s ++ [m])) =
              -(sumR (allSublists m) (fun s => (if s.length % 2 = 0 then (1 : R) else -1) * prodP s)) := by
            have hneg_sum : ∀ (L : List (List Nat)) (f : List Nat → R), -(sumR L f) = sumR L (fun s => -(f s)) := by
              intro L f; induction L with | nil => exact R.neg_zero | cons _ _ ihL => simp only [sumR, R.neg_add, ihL]
            rw [hneg_sum]; apply sumR_congr; intro s _
            have hlen : (s ++ [m]).length = s.length + 1 := by simp
            have hind : prodP (s ++ [m]) = prodP s := by
              unfold prodP; simp only [List.all_append, List.all_cons, List.all_nil, hget, hzn, Bool.and_true]
            rw [hlen, hind]
            by_cases hev : s.length % 2 = 0
            · have hodd : ¬ (s.length + 1) % 2 = 0 := by omega
              simp only [hev, hodd, ite_true, ite_false, R.one_mul, R.neg_mul]
            · have hev' : (s.length + 1) % 2 = 0 := by omega
              simp only [hev, hev', ite_true, ite_false, R.one_mul, R.neg_mul, R.neg_neg]
          rw [hflip, R.add_neg_cancel, hzn, Bool.or_true]; rfl
        · have hznf : P (eqs[m]'(by omega)) = false := Bool.eq_false_iff.mpr hzn
          have hzero_add : sumR (allSublists m) (fun s =>
              (if (s ++ [m]).length % 2 = 0 then (1 : R) else -1) * prodP (s ++ [m])) = 0 := by
            have hz : ∀ (L : List (List Nat)) (f : List Nat → R), (∀ s ∈ L, f s = 0) → sumR L f = 0 := by
              intro L f hf; induction L with | nil => rfl | cons x xs ihL => simp only [sumR, hf x (List.mem_cons_self ..), ihL (fun y hy => hf y (List.mem_cons_of_mem x hy)), R.add_zero]
            apply hz; intro s _
            have hind : prodP (s ++ [m]) = 0 := by
              unfold prodP
              have hall : (s ++ [m]).all (fun i => match eqs[i]? with | some w => P w | none => false) = false := by
                simp only [List.all_append, List.all_cons, List.all_nil, hget, hznf, Bool.false_and, Bool.and_false]
              simp [hall]
            rw [hind, R.mul_zero]
          rw [hzero_add, R.add_zero, ih (by omega), hznf, Bool.or_false]
    have hfull := hprod_id eqs.length (Nat.le_refl _)
    rw [List.take_length] at hfull
    have hsplit_empty : ∀ (m : Nat), allSublists m = [] :: (allSublists m).filter (fun S => !S.isEmpty) := by
      intro m; induction m with
      | zero => rfl
      | succ m ih =>
        change allSublists m ++ (allSublists m).map (fun s => s ++ [m]) =
          [] :: (allSublists m ++ (allSublists m).map (fun s => s ++ [m])).filter (fun S => !S.isEmpty)
        rw [List.filter_append]
        conv => lhs; rw [ih]
        rw [List.cons_append]; congr 1
        conv => rhs; rw [ih]
        simp only [List.filter_cons, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ite_false]
        have h1 : (List.filter (fun S => !S.isEmpty) (allSublists m)).filter (fun S => !S.isEmpty) =
            List.filter (fun S => !S.isEmpty) (allSublists m) :=
          List.filter_eq_self.mpr (fun s hs => (List.mem_filter.mp hs).2)
        have h2 : (List.map (fun s => s ++ [m]) ([] :: List.filter (fun S => !S.isEmpty) (allSublists m))).filter (fun S => !S.isEmpty) =
            List.map (fun s => s ++ [m]) ([] :: List.filter (fun S => !S.isEmpty) (allSublists m)) :=
          List.filter_eq_self.mpr (fun s hs => by rw [List.mem_map] at hs; obtain ⟨t, _, rfl⟩ := hs; cases t <;> rfl)
        rw [h1, h2]
    rw [hsplit_empty eqs.length, sumR_cons] at hfull
    have hempty : (if ([] : List Nat).length % 2 = 0 then (1 : R) else -1) * prodP [] = 1 := by
      simp [prodP, R.one_mul]
    rw [hempty] at hfull
    have hneg_sum : sumR nonEmpty (fun S => (if S.length % 2 = 1 then (1 : R) else -1) * prodP S) =
        -(sumR nonEmpty (fun S => (if S.length % 2 = 0 then (1 : R) else -1) * prodP S)) := by
      have hn : ∀ (L : List (List Nat)) (f : List Nat → R), -(sumR L f) = sumR L (fun s => -(f s)) := by
        intro L f; induction L with | nil => exact R.neg_zero | cons _ _ ihL => simp only [sumR, R.neg_add, ihL]
      rw [hn]; apply sumR_congr; intro S _
      by_cases hev : S.length % 2 = 0
      · simp [hev, R.one_mul, R.neg_mul]
      · have h1 : S.length % 2 = 1 := by omega
        simp [h1, R.one_mul, R.neg_mul, R.neg_neg]
    rw [hneg_sum]
    by_cases hany : eqs.any P = true
    · simp only [hany, ite_true] at hfull ⊢
      have hsub := congrArg (fun t => t - 1) hfull
      rw [R.sub_eq_add_neg, R.add_comm 1 _, R.add_assoc, R.add_neg_cancel, R.add_zero,
          R.sub_eq_add_neg, R.zero_add] at hsub
      rw [hsub, R.neg_neg]
    · have hf : eqs.any P = false := Bool.eq_false_iff.mpr hany
      simp only [hf, Bool.false_eq_true, ite_false] at hfull ⊢
      have hsub := congrArg (fun t => t - 1) hfull
      rw [R.sub_eq_add_neg, R.add_comm 1 _, R.add_assoc, R.add_neg_cancel, R.add_zero, R.sub_self] at hsub
      rw [hsub, R.neg_zero]
  rw [hie]
  -- Step 2: Partition `nonEmpty` into `surv` and `depList`, and cancel `depList` via exact Whitney toggle involution!
  let depList := nonEmpty.filter (fun S => (firstDep S).isSome)
  have hpart : ∀ (L : List (List Nat)) (f : List Nat → R) (p : List Nat → Bool),
      sumR L f = sumR (L.filter p) f + sumR (L.filter (fun x => !p x)) f := by
    intro L f p; induction L with
    | nil => simp [sumR, R.add_zero]
    | cons x xs ih =>
      simp only [List.filter_cons, sumR]
      cases hpx : p x
      · simp only [Bool.false_eq_true, ite_false, Bool.not_false, ite_true, sumR, ih]
        rw [← R.add_assoc, R.add_comm (f x) (sumR (xs.filter p) f), R.add_assoc]
      · simp only [ite_true, Bool.not_true, Bool.false_eq_true, ite_false, sumR, ih, R.add_assoc]
  have hspl := hpart nonEmpty (fun S => (if S.length % 2 = 1 then (1 : R) else -1) * prodP S) (fun S => (firstDep S).isNone)
  have hnot_none : nonEmpty.filter (fun S => !(firstDep S).isNone) = depList := by
    apply List.filter_congr; intro S _; cases firstDep S <;> rfl
  rw [hspl, hnot_none]
  suffices hdep0 : sumR depList (fun S => (if S.length % 2 = 1 then (1 : R) else -1) * prodP S) = 0 by
    rw [hdep0, R.add_zero]
  let toggle (S : List Nat) : List Nat :=
    match firstDep S with
    | none => S
    | some i => if i ∈ S then S.erase i else insertSorted i S
  have hmem_insert : ∀ (i : Nat) (S : List Nat), S.Pairwise (· < ·) →
      ∀ x, x ∈ insertSorted i S ↔ x = i ∨ x ∈ S :=
    fun i S _ x => mem_insertSorted_iff i S x
  have hpw_insert : ∀ (i : Nat) (S : List Nat), S.Pairwise (· < ·) → (insertSorted i S).Pairwise (· < ·) :=
    fun i S hpw => insertSorted_pairwise i hpw
  have mem_erase_nodup : ∀ {a : Nat} {L : List Nat}, L.Nodup → ∀ {x}, x ∈ L.erase a ↔ x ∈ L ∧ x ≠ a := by
    intro a L; induction L with
    | nil => intro _; simp
    | cons z zs ih =>
      intro hnod; rw [List.nodup_cons] at hnod
      by_cases hza : z = a
      · subst hza; simp only [List.erase_cons_head, List.mem_cons]
        exact ⟨fun hx => ⟨Or.inr hx, fun h => hnod.1 (h ▸ hx)⟩, fun ⟨h, hne⟩ => h.resolve_left hne⟩
      · have hne : (z == a) = false := beq_false_of_ne hza
        simp only [List.erase_cons, hne, Bool.false_eq_true, ite_false, List.mem_cons, ih hnod.2]
        constructor
        · rintro (rfl | ⟨hx, hxa⟩); exact ⟨Or.inl rfl, hza⟩; exact ⟨Or.inr hx, hxa⟩
        · rintro ⟨rfl | hx, hxa⟩; exact Or.inl rfl; exact Or.inr ⟨hx, hxa⟩
  have hmem_erase : ∀ (i : Nat) (S : List Nat), S.Pairwise (· < ·) →
      ∀ x, x ∈ S.erase i ↔ x ∈ S ∧ x ≠ i := fun i S hpw _ =>
    mem_erase_nodup (hpw.imp (fun h => Nat.ne_of_lt h))
  have hpw_erase : ∀ (i : Nat) (S : List Nat), S.Pairwise (· < ·) → (S.erase i).Pairwise (· < ·) :=
    fun _ _ hpw => hpw.sublist List.erase_sublist
  have htoggle_props : ∀ S ∈ depList,
      toggle S ∈ depList ∧ toggle (toggle S) = S ∧ toggle S ≠ S ∧
      ((if (toggle S).length % 2 = 1 then (1 : R) else -1) * prodP (toggle S)) =
      -((if S.length % 2 = 1 then (1 : R) else -1) * prodP S) := by
    intro S hS
    simp only [depList, nonEmpty, List.mem_filter] at hS
    obtain ⟨⟨hS_all, _⟩, hS_some⟩ := hS
    obtain ⟨hpwS, hltS⟩ := (hall_spec eqs.length).2 S hS_all
    cases hfd : firstDep S with
    | none => simp [hfd] at hS_some
    | some i =>
      have hi_lt : i < eqs.length := List.mem_range.mp (List.mem_of_find?_eq_some hfd)
      have hi_dep : isDepAt S i = true := List.find?_some hfd
      have hget_i : eqs[i]? = some (eqs[i]'hi_lt) := List.getElem?_eq_getElem hi_lt
      have hi_span : InSpan q d (vecsBefore S i) (eqs[i]'hi_lt) := by
        unfold isDepAt at hi_dep; rw [hget_i] at hi_dep; exact of_decide_eq_true hi_dep
      have hbefore_ne : (S.filter (· < i)) ≠ [] := by
        intro hemp
        have hvb : vecsBefore S i = [] := by unfold vecsBefore; rw [hemp]; rfl
        rw [hvb] at hi_span; obtain ⟨_, _, hcomb⟩ := hi_span
        obtain ⟨coord, hcoord_nz⟩ := hnz (eqs[i]'hi_lt) (List.getElem_mem hi_lt)
        have h0 := hcomb coord; simp only [vecLinComb, vecZero, Nat.zero_mod] at h0
        exact hcoord_nz h0.symm
      let T := toggle S
      have hT_def : T = if i ∈ S then S.erase i else insertSorted i S := by unfold T toggle; rw [hfd]
      have hT_mem_iff : ∀ x, x ∈ T ↔ (x ≠ i ∧ x ∈ S) ∨ (x = i ∧ i ∉ S) := by
        intro x; rw [hT_def]
        by_cases hiS : i ∈ S
        · simp only [hiS, ite_true, hmem_erase i S hpwS x, not_true_eq_false, and_false, or_false]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
        · simp only [hiS, ite_false, hmem_insert i S hpwS x, not_false_eq_true, and_true]
          constructor
          · rintro (rfl | hx); exact Or.inr rfl; exact Or.inl ⟨fun h => hiS (h ▸ hx), hx⟩
          · rintro (⟨_, hx⟩ | rfl); exact Or.inr hx; exact Or.inl rfl
      have hT_pw : T.Pairwise (· < ·) := by
        rw [hT_def]; by_cases hiS : i ∈ S <;> simp [hiS, hpw_erase, hpw_insert, hpwS]
      have hT_lt : ∀ x ∈ T, x < eqs.length := fun x hx => by
        rcases (hT_mem_iff x).mp hx with ⟨_, h⟩ | ⟨rfl, _⟩; exact hltS x h; exact hi_lt
      have hT_ne : (!T.isEmpty) = true := by
        cases hf : S.filter (· < i) with
        | nil => exact absurd hf hbefore_ne
        | cons j _ =>
          have hj : j ∈ S.filter (· < i) := by rw [hf]; exact List.mem_cons_self ..
          have hjT : j ∈ T := (hT_mem_iff j).mpr (Or.inl ⟨by have := of_decide_eq_true (List.mem_filter.mp hj).2; omega, (List.mem_filter.mp hj).1⟩)
          cases hTe : T with | nil => rw [hTe] at hjT; cases hjT | cons _ _ => rfl
      have hT_all : T ∈ allSublists eqs.length := hall_complete eqs.length T hT_pw hT_lt
      have hdep_same : ∀ k, k ≤ i → isDepAt T k = isDepAt S k := by
        intro k hk; unfold isDepAt
        cases hgk : eqs[k]? with
        | none => rfl
        | some w =>
          have hsub1 : ∀ u ∈ vecsBefore T k, u ∈ vecsBefore S k := by
            intro u hu; unfold vecsBefore at hu ⊢; rw [List.mem_filterMap] at hu ⊢
            obtain ⟨j, hj, hju⟩ := hu; obtain ⟨hjT, hjk⟩ := List.mem_filter.mp hj
            have hjk' : j < k := of_decide_eq_true hjk
            have hjS : j ∈ S := by rcases (hT_mem_iff j).mp hjT with ⟨_, h⟩ | ⟨rfl, _⟩; exact h; omega
            exact ⟨j, List.mem_filter.mpr ⟨hjS, hjk⟩, hju⟩
          have hsub2 : ∀ u ∈ vecsBefore S k, u ∈ vecsBefore T k := by
            intro u hu; unfold vecsBefore at hu ⊢; rw [List.mem_filterMap] at hu ⊢
            obtain ⟨j, hj, hju⟩ := hu; obtain ⟨hjS, hjk⟩ := List.mem_filter.mp hj
            have hjk' : j < k := of_decide_eq_true hjk
            exact ⟨j, List.mem_filter.mpr ⟨(hT_mem_iff j).mpr (Or.inl ⟨by omega, hjS⟩), hjk⟩, hju⟩
          apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
          exact ⟨inSpan_mono q d hsub1, inSpan_mono q d hsub2⟩
      have hfdT : firstDep T = some i := by
        unfold firstDep
        have hfind_range : ∀ (n : Nat) (p1 p2 : Nat → Bool),
            (List.range n).find? p1 = some i → (∀ k ≤ i, p2 k = p1 k) → (List.range n).find? p2 = some i := by
          intro n p1 p2
          have hgen : ∀ (L : List Nat), L.Pairwise (· < ·) → L.find? p1 = some i →
              (∀ k ≤ i, p2 k = p1 k) → L.find? p2 = some i := by
            intro L; induction L with
            | nil => intro _ h; cases h
            | cons x xs ihL =>
              intro hpw hf heq; rw [List.pairwise_cons] at hpw
              simp only [List.find?_cons] at hf ⊢
              cases h1 : p1 x with
              | true =>
                rw [h1] at hf; injection hf with hxi; subst hxi
                rw [heq x (Nat.le_refl _), h1]
              | false =>
                rw [h1] at hf
                have hi_xs : i ∈ xs := List.mem_of_find?_eq_some hf
                have hxi : x < i := hpw.1 i hi_xs
                rw [heq x (Nat.le_of_lt hxi), h1]
                exact ihL hpw.2 hf heq
          exact hgen (List.range n) List.pairwise_lt_range
        exact hfind_range eqs.length (isDepAt S) (isDepAt T) hfd hdep_same
      have hT_dep : T ∈ depList := by
        simp only [depList, nonEmpty, List.mem_filter]; exact ⟨⟨hT_all, hT_ne⟩, by simp [hfdT]⟩
      have hTT_pw : (toggle T).Pairwise (· < ·) := by
        unfold toggle; rw [hfdT]; by_cases hiT : i ∈ T <;> simp [hiT, hpw_erase, hpw_insert, hT_pw]
      have hTT : toggle T = S := by
        apply sortList_eq_of_mem_iff hTT_pw hpwS; intro x
        have hmemTT : x ∈ toggle T ↔ (x ≠ i ∧ x ∈ T) ∨ (x = i ∧ i ∉ T) := by
          unfold toggle; rw [hfdT]
          by_cases hiT : i ∈ T
          · simp only [hiT, ite_true, hmem_erase i T hT_pw x, not_true_eq_false, and_false, or_false]
            exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
          · simp only [hiT, ite_false, hmem_insert i T hT_pw x, not_false_eq_true, and_true]
            constructor
            · rintro (rfl | hx); exact Or.inr rfl; exact Or.inl ⟨fun h => hiT (h ▸ hx), hx⟩
            · rintro (⟨_, hx⟩ | rfl); exact Or.inr hx; exact Or.inl rfl
        rw [hmemTT, hT_mem_iff x, hT_mem_iff i]
        by_cases hxi : x = i
        · rw [hxi]; by_cases hiS : i ∈ S <;> simp [hiS]
        · simp [hxi]
      have hT_ne_S : T ≠ S := by
        intro heq; have h := hT_mem_iff i; rw [heq] at h; by_cases hiS : i ∈ S <;> simp [hiS] at h
      have hind_eq : prodP T = prodP S := by
        unfold prodP
        have hall_iff : T.all (fun j => match eqs[j]? with | some w => P w | none => false) =
            S.all (fun j => match eqs[j]? with | some w => P w | none => false) := by
          apply Bool.eq_iff_iff.mpr; simp only [List.all_eq_true]
          constructor
          · intro hT_ok j hjS
            by_cases hji : j = i
            · rw [hji, hget_i]
              apply hP_span (vecsBefore S i) (eqs[i]'hi_lt) hi_span
              intro v hv; unfold vecsBefore at hv; rw [List.mem_filterMap] at hv
              obtain ⟨k, hk, hkv⟩ := hv; obtain ⟨hkS, hki⟩ := List.mem_filter.mp hk
              have hki' : k < i := of_decide_eq_true hki
              have hok := hT_ok k ((hT_mem_iff k).mpr (Or.inl ⟨by omega, hkS⟩))
              rwa [hkv] at hok
            · exact hT_ok j ((hT_mem_iff j).mpr (Or.inl ⟨hji, hjS⟩))
          · intro hS_ok j hjT
            rcases (hT_mem_iff j).mp hjT with ⟨_, hjS⟩ | ⟨hji, _⟩
            · exact hS_ok j hjS
            · rw [hji, hget_i]
              apply hP_span (vecsBefore S i) (eqs[i]'hi_lt) hi_span
              intro v hv; unfold vecsBefore at hv; rw [List.mem_filterMap] at hv
              obtain ⟨k, hk, hkv⟩ := hv; have hkS := (List.mem_filter.mp hk).1
              have hok := hS_ok k hkS; rwa [hkv] at hok
        rw [hall_iff]
      have hlen_flip : (T.length % 2 = 1) ↔ ¬ (S.length % 2 = 1) := by
        rw [hT_def]
        by_cases hiS : i ∈ S
        · simp only [hiS, ite_true]
          have hle : (S.erase i).length + 1 = S.length := by
            have := List.length_erase_of_mem hiS
            have hpos : 0 < S.length := by cases S with | nil => cases hiS | cons _ _ => exact Nat.succ_pos _
            omega
          omega
        · simp only [hiS, ite_false]
          have hlen_ins : (insertSorted i S).length = S.length + 1 := by
            have hgen : ∀ (L : List Nat), i ∉ L → (insertSorted i L).length = L.length + 1 := by
              intro L; induction L with
              | nil => intro _; rfl
              | cons y ys ihL =>
                intro hni; have hne : i ≠ y := fun h => hni (h ▸ List.mem_cons_self ..)
                unfold insertSorted
                by_cases h1 : i < y
                · simp [h1]
                · have h2 : y < i := by omega
                  simp only [h1, h2, ite_false, ite_true, List.length_cons, ihL (fun h => hni (List.mem_cons_of_mem y h))]
            exact hgen S hiS
          omega
      refine ⟨hT_dep, hTT, hT_ne_S, ?_⟩
      change (if T.length % 2 = 1 then (1 : R) else -1) * prodP T = _
      rw [hind_eq]
      by_cases hodd : S.length % 2 = 1
      · have hTev : ¬ T.length % 2 = 1 := fun hT => (hlen_flip.mp hT) hodd
        simp only [hodd, hTev, ite_true, ite_false, R.one_mul, R.neg_mul]
      · have hTodd : T.length % 2 = 1 := hlen_flip.mpr hodd
        simp only [hodd, hTodd, ite_true, ite_false, R.one_mul, R.neg_mul, R.neg_neg]
  have hinv_cancel : ∀ (L : List (List Nat)) (f : List Nat → R) (τ : List Nat → List Nat),
      L.Nodup → (∀ x ∈ L, τ x ∈ L ∧ τ (τ x) = x ∧ τ x ≠ x ∧ f (τ x) = -f x) → sumR L f = 0 := by
    intro L f τ
    have mem_erase_nodup_gen : ∀ {a : List Nat} {K : List (List Nat)}, K.Nodup → ∀ {x : List Nat},
        x ∈ K.erase a ↔ x ∈ K ∧ x ≠ a := by
      intro a K; induction K with
      | nil => intro _; simp
      | cons z zs ih =>
        intro hnod; rw [List.nodup_cons] at hnod
        by_cases hza : z = a
        · subst hza; simp only [List.erase_cons_head, List.mem_cons]
          exact ⟨fun hx => ⟨Or.inr hx, fun h => hnod.1 (h ▸ hx)⟩, fun ⟨h, hne⟩ => h.resolve_left hne⟩
        · have hne : (z == a) = false := beq_false_of_ne hza
          simp only [List.erase_cons, hne, Bool.false_eq_true, ite_false, List.mem_cons, ih hnod.2]
          constructor
          · rintro (rfl | ⟨hx, hxa⟩); exact ⟨Or.inl rfl, hza⟩; exact ⟨Or.inr hx, hxa⟩
          · rintro ⟨rfl | hx, hxa⟩; exact Or.inl rfl; exact Or.inr ⟨hx, hxa⟩
    have hgen : ∀ n (M : List (List Nat)), M.length ≤ n → M.Nodup →
        (∀ x ∈ M, τ x ∈ M ∧ τ (τ x) = x ∧ τ x ≠ x ∧ f (τ x) = -f x) → sumR M f = 0 := by
      intro n; induction n with
      | zero => intro M hlen _ _; cases M with | nil => rfl | cons _ _ => simp at hlen
      | succ n ihn =>
        intro M hlen hnod hτ; cases M with
        | nil => rfl
        | cons x xs =>
          rw [List.nodup_cons] at hnod
          obtain ⟨hτx_in, hττx, hτx_ne, hf_neg⟩ := hτ x (List.mem_cons_self ..)
          have hτx_xs : τ x ∈ xs := by rcases List.mem_cons.mp hτx_in with h | h; exact absurd h hτx_ne; exact h
          have herase : ∀ (A : List (List Nat)) (a : List Nat), a ∈ A → sumR A f = f a + sumR (A.erase a) f := by
            intro A a; induction A with
            | nil => intro h; cases h
            | cons y ys ihA =>
              intro ha; by_cases hya : y = a
              · subst hya; simp [List.erase_cons_head, sumR]
              · have hne : (y == a) = false := beq_false_of_ne hya
                have ha' : a ∈ ys := by rcases List.mem_cons.mp ha with rfl | h; exact absurd rfl hya; exact h
                simp only [List.erase_cons, hne, Bool.false_eq_true, ite_false, sumR, ihA ha']
                rw [← R.add_assoc, R.add_comm (f y) (f a), R.add_assoc]
          rw [sumR_cons, herase xs (τ x) hτx_xs, ← R.add_assoc, hf_neg, R.add_neg_cancel, R.zero_add]
          let M' := xs.erase (τ x)
          have hM'_len : M'.length ≤ n := by
            dsimp only [M']
            have := List.length_erase_of_mem hτx_xs; simp only [List.length_cons] at hlen; omega
          have hM'_nod : M'.Nodup := hnod.2.erase (τ x)
          have hM'_τ : ∀ y ∈ M', τ y ∈ M' ∧ τ (τ y) = y ∧ τ y ≠ y ∧ f (τ y) = -f y := by
            intro y hy
            have hy_mem := (mem_erase_nodup_gen hnod.2).mp (show y ∈ xs.erase (τ x) from hy)
            obtain ⟨hτy_in, hττy, hτy_ne, hfy⟩ := hτ y (List.mem_cons_of_mem x hy_mem.1)
            refine ⟨(mem_erase_nodup_gen hnod.2).mpr ⟨?_, ?_⟩, hττy, hτy_ne, hfy⟩
            · rcases List.mem_cons.mp hτy_in with h | h
              · exfalso; apply hy_mem.2; rw [← h, hττy]
              · exact h
            · intro heq; apply hnod.1
              have hyx : y = x := by rw [← hττy, heq, hττx]
              exact hyx ▸ hy_mem.1
          exact ihn M' hM'_len hM'_nod hM'_τ
    exact fun hnod hτ => hgen L.length L (Nat.le_refl _) hnod hτ
  exact hinv_cancel depList _ toggle (((hall_spec eqs.length).1.filter _).filter _) htoggle_props

/-- **Rank-`(2r-1)` Crossing Equation Whitney NBC**:
    Because every `w ∈ crossEqs q s m l` satisfies `∑_i w_i ≡ 0 (mod q)`, projecting off the last
    coordinate `d - 1` drops the ambient dimension to `d - 1 ≤ 2r - 1` while preserving `eqZeroN`
    identically! Hence EVERY surviving equation subset `S ∈ surv` satisfies `1 ≤ S.length ≤ 2r - 1`
    and `surv.length ≤ U_sharp r`! -/
theorem rank_2r_sub_1_cross_nbc {q r n s m l : Nat} (hq_prime : IsPrime q) (hq : 3 ≤ q)
    (hr : 2 ≤ r) (hsm : s + m ≤ r) (hsl : s + l ≤ r) :
    let d := s + m + l
    ∃ surv : List (List Nat),
      (∀ S ∈ surv, 1 ≤ S.length ∧ S.length ≤ 2 * r - 1 ∧ S.Pairwise (· < ·) ∧ ∀ i ∈ S, i < (crossEqs q s m l).length) ∧
      surv.length ≤ U_sharp r ∧
      ∀ Z : Fin n → Fin d → Nat,
        (if (crossEqs q s m l).any (fun w => eqZeroN q d n w Z) then (1 : R) else 0) =
          sumR surv (fun S => (if S.length % 2 = 1 then (1 : R) else -1) * prodEqIndN q d n (crossEqs q s m l) S Z) := by
  intro d
  have hq_pos : 0 < q := by omega
  by_cases hd3 : d < 3
  · -- If `s + m + l < 3`, NO crossing triple exists, so `crossEqs = []`, `surv = []`!
    have hemp : crossEqs q s m l = [] := by
      cases hc : crossEqs q s m l with
      | nil => rfl
      | cons w _ =>
        exfalso
        have hw : w ∈ crossEqs q s m l := by rw [hc]; exact List.mem_cons_self ..
        unfold crossEqs at hw; rw [List.mem_map] at hw
        obtain ⟨⟨p1, p2, p3⟩, htr, _⟩ := hw
        have hs := mem_crossTriples_spec htr; omega
    refine ⟨[], (fun _ h => by cases h), Nat.zero_le _, (fun Z => by simp [hemp, sumR])⟩
  · -- `d ≥ 3` and `d ≤ 2r`, so `d - 1 ≤ 2r - 1`!
    have hd_pos : 1 ≤ d := by omega
    let dropLast (w : Fin d → Nat) : Fin (d - 1) → Nat := fun i => w ⟨i.val, by omega⟩
    let eqs' := (crossEqs q s m l).map dropLast
    -- Every `w' ∈ eqs'` is nonzero mod `q` (since `w` has 3 distinct nonzero coordinates `< d`, at least 2 are `< d - 1`!)
    have hnz : ∀ w' ∈ eqs', ∃ i : Fin (d - 1), w' i % q ≠ 0 := by
      intro w' hw'
      rw [List.mem_map] at hw'; obtain ⟨w, hw, rfl⟩ := hw'
      unfold crossEqs at hw; rw [List.mem_map] at hw
      obtain ⟨⟨p1, p2, p3⟩, htr, rfl⟩ := hw
      obtain ⟨hp13lt, hp21, hp23, hp1, hp2, hp3, _, _, _, _⟩ := mem_crossTriples_spec htr
      have hp1_lt : p1 < d - 1 := by omega
      refine ⟨⟨p1, hp1_lt⟩, ?_⟩
      dsimp only [dropLast, apEqVec]
      simp only [ite_true]; rw [Nat.mod_eq_of_lt (by omega : 1 < q)]; decide
    obtain ⟨surv, hsurv_spec, hsurv_nd, hsurv_id⟩ := whitney_nbc_indicator_pred hq_prime eqs' hnz
    have hsurv_spec' : ∀ S ∈ surv, 1 ≤ S.length ∧ S.length ≤ 2 * r - 1 ∧ S.Pairwise (· < ·) ∧
        ∀ i ∈ S, i < (crossEqs q s m l).length := by
      intro S hS
      obtain ⟨h1, h2, hpw, hlt⟩ := hsurv_spec S hS
      rw [List.length_map] at hlt
      exact ⟨h1, by omega, hpw, hlt⟩
    -- Prove `surv.length ≤ U_sharp r`!
    have hsurv_len : surv.length ≤ U_sharp r := by
      have hB := crossEqs_length_le_B_sharp (q := q) hr hsm hsl
      let allValid := (List.range (2 * r - 1)).flatMap (fun k => subsetsOfSize (B_sharp r) (k + 1))
      have hsub : ∀ S ∈ surv, S ∈ allValid := by
        intro S hS
        obtain ⟨h1, h2, hpw, hlt⟩ := hsurv_spec' S hS
        rw [List.mem_flatMap]
        refine ⟨S.length - 1, List.mem_range.mpr (by omega), mem_subsetsOfSize_iff.mpr ⟨by omega, hpw, fun i hi => Nat.lt_of_lt_of_le (hlt i hi) hB⟩⟩
      have hle := nodup_length_le_of_subset hsurv_nd hsub
      have hall_len : allValid.length = U_sharp r := by
        have hU : U_sharp r = ((List.range (2 * r - 1)).map (fun k => binom (B_sharp r) (k + 1))).sum := by
          unfold U_sharp; simp [show ¬ r ≤ 1 by omega]
        rw [hU]; unfold allValid
        rw [List.length_flatMap]
        congr 1; apply List.map_congr_left; intro k _; exact subsetsOfSize_length (B_sharp r) (k + 1)
      omega
    refine ⟨surv, hsurv_spec', hsurv_len, ?_⟩
    intro Z
    -- Define shifted coordinates `Z' c i = (Z c i + (q - Z c (d - 1) % q)) % q` on `Fin (d - 1)`!
    let Z' : Fin n → Fin (d - 1) → Nat := fun c i => (Z c ⟨i.val, by omega⟩ + (q - Z c ⟨d - 1, by omega⟩ % q)) % q
    let P : (Fin (d - 1) → Nat) → Bool := fun w' => eqZeroN q (d - 1) n w' Z'
    have hP_span : ∀ vs w', InSpan q (d - 1) vs w' → (∀ v ∈ vs, P v = true) → P w' = true := by
      intro vs w' hspan hall
      unfold P eqZeroN at hall ⊢
      rw [List.all_eq_true]; intro c hc
      unfold eqZero; rw [decide_eq_true_eq]
      exact vecDot_eq_zero_of_inSpan hspan (fun v hv => of_decide_eq_true (List.all_eq_true.mp (hall v hv) c hc))
    -- Crucial key: for EVERY `w ∈ crossEqs q s m l`, `P (dropLast w) = eqZeroN q d n w Z`!
    have hP_eq : ∀ w ∈ crossEqs q s m l, P (dropLast w) = eqZeroN q d n w Z := by
      intro w hw
      unfold crossEqs at hw; rw [List.mem_map] at hw
      obtain ⟨⟨p1, p2, p3⟩, htr, rfl⟩ := hw
      obtain ⟨hp13lt, hp21, hp23, hp1, hp2, hp3, _, _, _, _⟩ := mem_crossTriples_spec htr
      have hp12 : p1 ≠ p2 := fun e => hp21 e.symm
      have hp13 : p1 ≠ p3 := by omega
      -- Show `∀ c : Fin n, vecDot q (d - 1) (dropLast w) (Z' c) % q = vecDot q d w (Z c) % q`!
      apply Bool.eq_iff_iff.mpr
      unfold P eqZeroN
      simp only [List.all_eq_true]
      -- Equivalently, prove `eqZero q (d - 1) (dropLast w) (Z' c) = eqZero q d w (Z c)` for every `c`!
      have hcoord : ∀ c : Fin n, eqZero q (d - 1) (dropLast (apEqVec q d p1 p2 p3)) (Z' c) =
          eqZero q d (apEqVec q d p1 p2 p3) (Z c) := by
        intro c
        let z := Z c
        let zL := z ⟨d - 1, by omega⟩
        -- Since `w` has `∑_{i < d} w_i = 1 + 1 + (q - 2) = q`, `∑_{i < d-1} w_i (z_i - zL) ≡ ∑_{i < d} w_i z_i (mod q)`!
        have hdot_eq : vecDot q (d - 1) (dropLast (apEqVec q d p1 p2 p3)) (Z' c) =
            vecDot q d (apEqVec q d p1 p2 p3) z := by
          have hlt1 : vecDot q (d - 1) (dropLast (apEqVec q d p1 p2 p3)) (Z' c) < q := by
            unfold vecDot; have hgen : ∀ (L : List (Fin (d - 1))) (acc : Nat), acc < q →
                L.foldl (fun a i => (a + dropLast (apEqVec q d p1 p2 p3) i * Z' c i) % q) acc < q := by
              intro L; induction L with | nil => intro _ h; exact h | cons _ _ ih => intro _ _; exact ih _ (Nat.mod_lt _ hq_pos)
            exact hgen _ 0 hq_pos
          have hlt2 : vecDot q d (apEqVec q d p1 p2 p3) z < q := by
            unfold vecDot; have hgen : ∀ (L : List (Fin d)) (acc : Nat), acc < q →
                L.foldl (fun a i => (a + apEqVec q d p1 p2 p3 i * z i) % q) acc < q := by
              intro L; induction L with | nil => intro _ h; exact h | cons _ _ ih => intro _ _; exact ih _ (Nat.mod_lt _ hq_pos)
            exact hgen _ 0 hq_pos
          rw [← Nat.mod_eq_of_lt hlt1, ← Nat.mod_eq_of_lt hlt2]
          unfold vecDot
          rw [foldl_add_mod_zero_eq_sum_mod, foldl_add_mod_zero_eq_sum_mod]
          -- Express `finRange d = (finRange (d - 1)).map (⟨·.val, _⟩) ++ [⟨d - 1, _⟩]`!
          have hfin : List.finRange d =
              (List.finRange (d - 1)).map (fun i => ⟨i.val, by omega⟩) ++ [⟨d - 1, by omega⟩] := by
            apply List.ext_getElem
            · simp; omega
            · intro i hi1 hi2
              simp only [List.getElem_finRange]
              by_cases h1 : i < d - 1
              · rw [List.getElem_append_left (by simp; omega)]; simp
              · rw [List.getElem_append_right (by simp; omega)]; simp; simp at hi1; omega
          -- Sum of `apEqVec` over `finRange d` is `q`!
          have hsum_w : ((List.finRange d).map (apEqVec q d p1 p2 p3)).sum = q := by
            have hgen : ∀ (M : List (Fin d)), M.Nodup →
                (M.map (apEqVec q d p1 p2 p3)).sum =
                  (if ⟨p1, hp1⟩ ∈ M then 1 else 0) +
                  (if ⟨p3, hp3⟩ ∈ M then 1 else 0) +
                  (if ⟨p2, hp2⟩ ∈ M then q - 2 else 0) := by
              intro M; induction M with
              | nil => intro _; simp
              | cons x xs ihM =>
                intro hndM; rw [List.nodup_cons] at hndM
                simp only [List.map_cons, List.sum_cons, ihM hndM.2, List.mem_cons]
                by_cases hx1 : x = ⟨p1, hp1⟩
                · subst hx1
                  have hn2 : (⟨p2, hp2⟩ : Fin d) ≠ ⟨p1, hp1⟩ := fun e => hp12 (congrArg Fin.val e).symm
                  have hn3 : (⟨p3, hp3⟩ : Fin d) ≠ ⟨p1, hp1⟩ := fun e => hp13 (congrArg Fin.val e).symm
                  simp [apEqVec, hndM.1, hn2, hn3]; omega
                · by_cases hx3 : x = ⟨p3, hp3⟩
                  · subst hx3
                    have hn1 : (⟨p1, hp1⟩ : Fin d) ≠ ⟨p3, hp3⟩ := fun e => hp13 (congrArg Fin.val e)
                    have hn2 : (⟨p2, hp2⟩ : Fin d) ≠ ⟨p3, hp3⟩ := fun e => hp23 (congrArg Fin.val e)
                    have hne31 : p3 ≠ p1 := fun e => hp13 e.symm
                    simp [apEqVec, hndM.1, hn1, hn2, hne31]; omega
                  · by_cases hx2 : x = ⟨p2, hp2⟩
                    · subst hx2
                      have hn1 : (⟨p1, hp1⟩ : Fin d) ≠ ⟨p2, hp2⟩ := fun e => hp12 (congrArg Fin.val e)
                      have hn3 : (⟨p3, hp3⟩ : Fin d) ≠ ⟨p2, hp2⟩ := fun e => hp23 (congrArg Fin.val e).symm
                      simp [apEqVec, hndM.1, hn1, hn3, hp21, hp23]; omega
                    · have hne1 : x.val ≠ p1 := fun e => hx1 (Fin.ext e)
                      have hne2 : x.val ≠ p2 := fun e => hx2 (Fin.ext e)
                      have hne3 : x.val ≠ p3 := fun e => hx3 (Fin.ext e)
                      have hn1 : (⟨p1, hp1⟩ : Fin d) ≠ x := fun e => hx1 e.symm
                      have hn2 : (⟨p2, hp2⟩ : Fin d) ≠ x := fun e => hx2 e.symm
                      have hn3 : (⟨p3, hp3⟩ : Fin d) ≠ x := fun e => hx3 e.symm
                      simp [apEqVec, hne1, hne2, hne3, hn1, hn2, hn3]
            rw [hgen (List.finRange d) (List.nodup_finRange d), ite_eq_left (List.mem_finRange _),
                ite_eq_left (List.mem_finRange _), ite_eq_left (List.mem_finRange _)]
            omega
          let w := apEqVec q d p1 p2 p3
          have hsum_w_split : ((List.finRange (d - 1)).map (dropLast w)).sum + w ⟨d - 1, by omega⟩ = q := by
            have h1 := hsum_w
            rw [hfin, List.map_append, List.sum_append, List.map_map, List.map_singleton, List.sum_singleton] at h1
            exact h1
          -- Now expand LHS mod `q` using `Z' c i ≡ z i + (q - zL % q) (mod q)`!
          have hL_mod : ((List.finRange (d - 1)).map (fun i => dropLast w i * Z' c i)).sum % q =
              (((List.finRange (d - 1)).map (fun i => dropLast w i * z ⟨i.val, by omega⟩)).sum +
               ((List.finRange (d - 1)).map (dropLast w)).sum * (q - zL % q)) % q := by
            have hstep : ∀ (L : List (Fin (d - 1))),
                (L.map (fun i => dropLast w i * Z' c i)).sum % q =
                ((L.map (fun i => dropLast w i * z ⟨i.val, by omega⟩)).sum +
                 (L.map (dropLast w)).sum * (q - zL % q)) % q := by
              intro L; induction L with
              | nil => simp
              | cons i is ihL =>
                simp only [List.map_cons, List.sum_cons, Nat.add_mul]
                rw [Nat.add_mod (dropLast w i * Z' c i), ihL, ← Nat.add_mod]
                dsimp only [Z']
                rw [Nat.add_mod (dropLast w i * ((z ⟨i.val, by omega⟩ + (q - zL % q)) % q)),
                    Nat.mul_mod (dropLast w i), Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod, Nat.mul_add]
                congr 1; omega
            exact hstep (List.finRange (d - 1))
          have hR_split : ((List.finRange d).map (fun i => w i * z i)).sum =
              ((List.finRange (d - 1)).map (fun i => dropLast w i * z ⟨i.val, by omega⟩)).sum +
              w ⟨d - 1, by omega⟩ * zL := by
            rw [hfin, List.map_append, List.sum_append, List.map_map, List.map_singleton, List.sum_singleton]
            rfl
          rw [hL_mod, hR_split]
          -- Show `A * (q - zL % q) ≡ w_last * zL (mod q)` where `A + w_last = q`!
          let A := ((List.finRange (d - 1)).map (dropLast w)).sum
          let wL := w ⟨d - 1, by omega⟩
          have hAw : A + wL = q := hsum_w_split
          have hkey : (A * (q - zL % q)) % q = (wL * zL) % q := by
            have hzL_lt : zL % q < q := Nat.mod_lt zL hq_pos
            have h1 : A * (q - zL % q) + A * (zL % q) = A * q := by
              rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hzL_lt)]
            have h2 : wL * (zL % q) + A * (zL % q) = q * (zL % q) := by
              rw [← Nat.add_mul, Nat.add_comm wL A, hAw]
            have hm1 : (A * (q - zL % q) + A * (zL % q)) % q = 0 := by rw [h1, Nat.mul_mod_left]
            have hm2 : (wL * (zL % q) + A * (zL % q)) % q = 0 := by rw [h2, Nat.mul_mod_right]
            rw [Nat.add_mod] at hm1 hm2
            have hwl_eq : (wL * zL) % q = (wL * (zL % q)) % q := by
              rw [Nat.mul_mod wL zL, Nat.mul_mod wL (zL % q), Nat.mod_mod]
            rw [hwl_eq]
            let x1 := (A * (q - zL % q)) % q
            let y1 := (wL * (zL % q)) % q
            let t1 := (A * (zL % q)) % q
            have hx1 : x1 < q := Nat.mod_lt _ hq_pos
            have hy1 : y1 < q := Nat.mod_lt _ hq_pos
            have ht1 : t1 < q := Nat.mod_lt _ hq_pos
            change x1 = y1
            have hx0 : (x1 + t1) % q = 0 := hm1
            have hy0 : (y1 + t1) % q = 0 := hm2
            by_cases ht0 : t1 = 0
            · rw [ht0, Nat.add_zero, Nat.mod_eq_of_lt hx1] at hx0
              rw [ht0, Nat.add_zero, Nat.mod_eq_of_lt hy1] at hy0; omega
            · have hxq : x1 + t1 = q := by
                by_cases hlt : x1 + t1 < q
                · rw [Nat.mod_eq_of_lt hlt] at hx0; omega
                · have hs := Nat.mod_eq_sub_mod (by omega : q ≤ x1 + t1)
                  rw [hx0, Nat.mod_eq_of_lt (by omega : x1 + t1 - q < q)] at hs; omega
              have hyq : y1 + t1 = q := by
                by_cases hlt : y1 + t1 < q
                · rw [Nat.mod_eq_of_lt hlt] at hy0; omega
                · have hs := Nat.mod_eq_sub_mod (by omega : q ≤ y1 + t1)
                  rw [hy0, Nat.mod_eq_of_lt (by omega : y1 + t1 - q < q)] at hs; omega
              omega
          rw [Nat.add_mod _ (A * (q - zL % q)), hkey, ← Nat.add_mod]
        unfold eqZero; rw [hdot_eq]
      exact ⟨fun h c hc => by rw [← hcoord c]; exact h c hc, fun h c hc => by rw [hcoord c]; exact h c hc⟩
    -- Substitute `hP_eq` into `hsurv_id P hP_span`!
    have hres := hsurv_id P hP_span
    have hany_eq : eqs'.any P = (crossEqs q s m l).any (fun w => eqZeroN q d n w Z) := by
      unfold eqs'
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_map]
      constructor
      · rintro ⟨w', ⟨w, hw, rfl⟩, hPw⟩; exact ⟨w, hw, by rw [← hP_eq w hw]; exact hPw⟩
      · rintro ⟨w, hw, hZw⟩; exact ⟨dropLast w, ⟨w, hw, rfl⟩, by rw [hP_eq w hw]; exact hZw⟩
    rw [hany_eq] at hres
    rw [hres]
    apply sumR_congr; intro S hS
    congr 1
    unfold prodEqIndN
    split <;> split
    · rfl
    · rename_i ht hf
      exfalso; apply hf
      rw [List.all_eq_true] at ht ⊢; intro i hi
      have hilt : i < (crossEqs q s m l).length := (hsurv_spec' S hS).2.2.2 i hi
      have h1 : eqs'[i]? = some (dropLast ((crossEqs q s m l)[i]'hilt)) := by
        unfold eqs'; rw [List.getElem?_map, List.getElem?_eq_getElem hilt]; rfl
      have h2 : (crossEqs q s m l)[i]? = some ((crossEqs q s m l)[i]'hilt) := List.getElem?_eq_getElem hilt
      have hok := ht i hi
      rw [h1] at hok; rw [h2]; dsimp only at hok ⊢
      rw [hP_eq _ (List.getElem_mem hilt)] at hok; exact hok
    · rename_i hf ht
      exfalso; apply hf
      rw [List.all_eq_true] at ht ⊢; intro i hi
      have hilt : i < (crossEqs q s m l).length := (hsurv_spec' S hS).2.2.2 i hi
      have h1 : eqs'[i]? = some (dropLast ((crossEqs q s m l)[i]'hilt)) := by
        unfold eqs'; rw [List.getElem?_map, List.getElem?_eq_getElem hilt]; rfl
      have h2 : (crossEqs q s m l)[i]? = some ((crossEqs q s m l)[i]'hilt) := List.getElem?_eq_getElem hilt
      have hok := ht i hi
      rw [h2] at hok; rw [h1]; dsimp only at hok ⊢
      rw [hP_eq _ (List.getElem_mem hilt)]; exact hok
    · rfl

/-! ## Section 5. Projected-Subspace Ray Membership & Singleton Gain-Side Lemma -/

/-- Project an equation vector `w : Fin (s + m + l) → Nat` onto the `X`-slots (`[s, s+m)` embedded in `Fin r`). -/
def projXVec (r s m l : Nat) (w : Fin (s + m + l) → Nat) : Fin r → Nat :=
  fun j => if h : j.val < m then w ⟨s + j.val, by omega⟩ else 0

/-- Project an equation vector `w : Fin (s + m + l) → Nat` onto the `Y`-slots (`[s+m, s+m+l)` embedded in `Fin r`). -/
def projYVec (r s m l : Nat) (w : Fin (s + m + l) → Nat) : Fin r → Nat :=
  fun j => if h : j.val < l then w ⟨s + m + j.val, by omega⟩ else 0

/-- Any vector `v : Fin r → Nat` supported on AT MOST 2 coordinates with values in `{1, q - 2}`
    (i.e. at most two 1s and one `(q - 2)`, total weight ≤ 2) satisfies `InProjPoolRay q r v`! -/
theorem inProjPoolRay_of_two_entries {q r : Nat} (hq : 3 ≤ q) {v : Fin r → Nat}
    (hpat : (∀ i, v i % q = 0) ∨
      (∃ i : Fin r, ∃ a : Nat, 0 < a % q ∧ ∀ k, v k % q = (if k = i then a else 0) % q) ∨
      (∃ i j : Fin r, i ≠ j ∧ ∀ k, v k % q = (if k = i then 1 else if k = j then 1 else 0) % q) ∨
      (∃ i j : Fin r, i ≠ j ∧ ∀ k, v k % q = (if k = i then 1 else if k = j then q - 2 else 0) % q)) :
    InProjPoolRay q r v := by
  rcases hpat with h0 | ⟨i, a, ha, hv⟩ | ⟨i, j, hij, hv⟩ | ⟨i, j, hij, hv⟩
  · exact Or.inl h0
  · right
    refine ⟨stdVec r i, ?_, a, ha, fun k => ?_⟩
    · unfold projPool
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
    · rw [hv k]; unfold stdVec; by_cases hki : k = i <;> simp [hki]
  · right
    -- Ensure `i < j` by swapping if `j < i`!
    have hlt : ∃ i' j' : Fin r, i'.val < j'.val ∧
        ∀ k, v k % q = vecAdd q r (stdVec r i') (stdVec r j') k % q := by
      have hsub : ∀ i' j' : Fin r, i' ≠ j' →
          (∀ k, v k % q = (if k = i' then 1 else if k = j' then 1 else 0) % q) →
          ∀ k, v k % q = vecAdd q r (stdVec r i') (stdVec r j') k % q := by
        intro i' j' hne hvk k; rw [hvk k]; unfold vecAdd stdVec
        rw [Nat.mod_mod]
        by_cases h1 : k = i'
        · subst h1; simp [hne]
        · by_cases h2 : k = j' <;> simp [h1, h2, hne.symm]
      by_cases h : i.val < j.val
      · exact ⟨i, j, h, hsub i j hij hv⟩
      · have hji : j.val < i.val := by have : i.val ≠ j.val := fun e => hij (Fin.ext e); omega
        exact ⟨j, i, hji, hsub j i hij.symm (fun k => by rw [hv k]; by_cases h1 : k = i <;> by_cases h2 : k = j <;> simp [h1, h2])⟩
    obtain ⟨i', j', hlt', heq⟩ := hlt
    refine ⟨vecAdd q r (stdVec r i') (stdVec r j'), ?_, 1, by rw [Nat.mod_eq_of_lt (by omega : 1 < q)]; decide,
      fun k => by rw [Nat.one_mul]; exact heq k⟩
    unfold projPool
    refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i', List.mem_finRange i',
      List.mem_map.mpr ⟨j', List.mem_filter.mpr ⟨List.mem_finRange j', decide_eq_true hlt'⟩, rfl⟩⟩))
  · right
    refine ⟨vecAdd q r (stdVec r i) (vecScale q r (q - 2) (stdVec r j)), ?_, 1,
      by rw [Nat.mod_eq_of_lt (by omega : 1 < q)]; decide, fun k => ?_⟩
    · unfold projPool
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
        List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hij⟩, rfl⟩⟩)
    · rw [hv k, Nat.one_mul]; unfold vecAdd vecScale stdVec; rw [Nat.mod_mod]
      by_cases h1 : k = i
      · subst h1; simp [hij]
      · by_cases h2 : k = j
        · subst h2; simp [h1]
        · simp [h1, h2]

/-- General helper: a function `v : Fin r → Nat` obtained by taking `apEqVec q d p1 p2 p3`
    on a slice of size `≤ r` where AT MOST 2 of `{p1, p2, p3}` land inside the slice
    satisfies `InProjPoolRay q r v`! -/
theorem slice_apEqVec_inProjPoolRay {q r _d p1 p2 p3 : Nat} (hq : 3 ≤ q)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (idxMap : Fin r → Option Nat)
    (hinj : ∀ k1 k2 a, idxMap k1 = some a → idxMap k2 = some a → k1 = k2)
    (hnot_all : ¬ (∃ k1 k2 k3 : Fin r, idxMap k1 = some p1 ∧ idxMap k2 = some p2 ∧ idxMap k3 = some p3)) :
    InProjPoolRay q r (fun k => match idxMap k with
      | some a => if a = p1 then 1 else if a = p3 then 1 else if a = p2 then q - 2 else 0
      | none => 0) := by
  let v : Fin r → Nat := fun k => match idxMap k with
    | some a => if a = p1 then 1 else if a = p3 then 1 else if a = p2 then q - 2 else 0
    | none => 0
  apply inProjPoolRay_of_two_entries hq
  by_cases e1 : ∃ k1 : Fin r, idxMap k1 = some p1
  · obtain ⟨k1, hk1⟩ := e1
    by_cases e3 : ∃ k3 : Fin r, idxMap k3 = some p3
    · obtain ⟨k3, hk3⟩ := e3
      have hne2 : ∀ k, idxMap k ≠ some p2 := fun k hk2 => hnot_all ⟨k1, k, k3, hk1, hk2, hk3⟩
      have hk13 : k1 ≠ k3 := fun e => h13 (Option.some.inj (hk1.symm.trans (e ▸ hk3)))
      right; right; left; refine ⟨k1, k3, hk13, fun k => ?_⟩
      by_cases hkk1 : k = k1
      · subst hkk1; simp [hk1]
      · by_cases hkk3 : k = k3
        · subst hkk3; simp [hk3, h13.symm]
        · cases hm : idxMap k with
          | none => simp [hkk1, hkk3]
          | some a =>
            have ha1 : a ≠ p1 := fun e => hkk1 (hinj k k1 p1 (e ▸ hm) hk1)
            have ha3 : a ≠ p3 := fun e => hkk3 (hinj k k3 p3 (e ▸ hm) hk3)
            have ha2 : a ≠ p2 := fun e => hne2 k (e ▸ hm)
            simp [hkk1, hkk3, ha1, ha2, ha3]
    · by_cases e2 : ∃ k2 : Fin r, idxMap k2 = some p2
      · obtain ⟨k2, hk2⟩ := e2
        have hk12 : k1 ≠ k2 := fun e => h12 (Option.some.inj (hk1.symm.trans (e ▸ hk2)))
        right; right; right; refine ⟨k1, k2, hk12, fun k => ?_⟩
        by_cases hkk1 : k = k1
        · subst hkk1; simp [hk1]
        · by_cases hkk2 : k = k2
          · subst hkk2; simp [hk2, hkk1, h12.symm, h23]
          · cases hm : idxMap k with
            | none => simp [hkk1, hkk2]
            | some a =>
              have ha1 : a ≠ p1 := fun e => hkk1 (hinj k k1 p1 (e ▸ hm) hk1)
              have ha2 : a ≠ p2 := fun e => hkk2 (hinj k k2 p2 (e ▸ hm) hk2)
              have ha3 : a ≠ p3 := fun e => e3 ⟨k, e ▸ hm⟩
              simp [hkk1, hkk2, ha1, ha2, ha3]
      · right; left; refine ⟨k1, 1, by rw [Nat.mod_eq_of_lt (by omega : 1 < q)]; decide, fun k => ?_⟩
        by_cases hkk1 : k = k1
        · subst hkk1; simp [hk1]
        · cases hm : idxMap k with
          | none => simp [hkk1]
          | some a =>
            have ha1 : a ≠ p1 := fun e => hkk1 (hinj k k1 p1 (e ▸ hm) hk1)
            have ha2 : a ≠ p2 := fun e => e2 ⟨k, e ▸ hm⟩
            have ha3 : a ≠ p3 := fun e => e3 ⟨k, e ▸ hm⟩
            simp [hkk1, ha1, ha2, ha3]
  · by_cases e3 : ∃ k3 : Fin r, idxMap k3 = some p3
    · obtain ⟨k3, hk3⟩ := e3
      by_cases e2 : ∃ k2 : Fin r, idxMap k2 = some p2
      · obtain ⟨k2, hk2⟩ := e2
        have hk32 : k3 ≠ k2 := fun e => h23 (Option.some.inj (hk2.symm.trans (e.symm ▸ hk3)))
        right; right; right; refine ⟨k3, k2, hk32, fun k => ?_⟩
        by_cases hkk3 : k = k3
        · subst hkk3; simp [hk3, h13.symm]
        · by_cases hkk2 : k = k2
          · subst hkk2; simp [hk2, hkk3, h12.symm, h23]
          · cases hm : idxMap k with
            | none => simp [hkk3, hkk2]
            | some a =>
              have ha1 : a ≠ p1 := fun e => e1 ⟨k, e ▸ hm⟩
              have ha2 : a ≠ p2 := fun e => hkk2 (hinj k k2 p2 (e ▸ hm) hk2)
              have ha3 : a ≠ p3 := fun e => hkk3 (hinj k k3 p3 (e ▸ hm) hk3)
              simp [hkk3, hkk2, ha1, ha2, ha3]
      · right; left; refine ⟨k3, 1, by rw [Nat.mod_eq_of_lt (by omega : 1 < q)]; decide, fun k => ?_⟩
        by_cases hkk3 : k = k3
        · subst hkk3; simp [hk3, h13.symm]
        · cases hm : idxMap k with
          | none => simp [hkk3]
          | some a =>
            have ha1 : a ≠ p1 := fun e => e1 ⟨k, e ▸ hm⟩
            have ha2 : a ≠ p2 := fun e => e2 ⟨k, e ▸ hm⟩
            have ha3 : a ≠ p3 := fun e => hkk3 (hinj k k3 p3 (e ▸ hm) hk3)
            simp [hkk3, ha1, ha2, ha3]
    · by_cases e2 : ∃ k2 : Fin r, idxMap k2 = some p2
      · obtain ⟨k2, hk2⟩ := e2
        right; left; refine ⟨k2, q - 2, by rw [Nat.mod_eq_of_lt (by omega : q - 2 < q)]; omega, fun k => ?_⟩
        by_cases hkk2 : k = k2
        · subst hkk2; simp [hk2, h12.symm, h23]
        · cases hm : idxMap k with
          | none => simp [hkk2]
          | some a =>
            have ha1 : a ≠ p1 := fun e => e1 ⟨k, e ▸ hm⟩
            have ha2 : a ≠ p2 := fun e => hkk2 (hinj k k2 p2 (e ▸ hm) hk2)
            have ha3 : a ≠ p3 := fun e => e3 ⟨k, e ▸ hm⟩
            simp [hkk2, ha1, ha2, ha3]
      · left; intro k
        cases hm : idxMap k with
        | none => simp
        | some a =>
          have ha1 : a ≠ p1 := fun e => e1 ⟨k, e ▸ hm⟩
          have ha2 : a ≠ p2 := fun e => e2 ⟨k, e ▸ hm⟩
          have ha3 : a ≠ p3 := fun e => e3 ⟨k, e ▸ hm⟩
          simp [ha1, ha2, ha3]

/-- Every `w ∈ crossEqs q s m l` projects to `InProjPoolRay q r` on `X` AND after `dropSlotVec r j0`! -/
theorem projX_and_drop_inProjPoolRay {q r s m l : Nat} (hq : 3 ≤ q) (_hmr : m ≤ r)
    {w : Fin (s + m + l) → Nat} (hw : w ∈ crossEqs q s m l) (j0 : Nat) :
    InProjPoolRay q r (projXVec r s m l w) ∧
    InProjPoolRay q r (dropSlotVec r j0 (projXVec r s m l w)) := by
  unfold crossEqs at hw; rw [List.mem_map] at hw
  obtain ⟨⟨p1, p2, p3⟩, htr, rfl⟩ := hw
  obtain ⟨hp13lt, hp21, hp23, _, _, _, _, _, hnotX, _⟩ := mem_crossTriples_spec htr
  have hp12 : p1 ≠ p2 := fun e => hp21 e.symm
  have hp13 : p1 ≠ p3 := by omega
  constructor
  · let mp : Fin r → Option Nat := fun k => if k.val < m then some (s + k.val) else none
    have hEq : projXVec r s m l (apEqVec q (s + m + l) p1 p2 p3) =
        fun k => match mp k with | some a => if a = p1 then 1 else if a = p3 then 1 else if a = p2 then q - 2 else 0 | none => 0 := by
      funext k; dsimp only [projXVec, apEqVec, mp]; by_cases h : k.val < m <;> simp [h]
    rw [hEq]
    apply slice_apEqVec_inProjPoolRay (_d := s + m + l) hq hp12 hp13 hp23 mp
    · intro k1 k2 a h1 h2; dsimp only [mp] at h1 h2
      by_cases c1 : k1.val < m <;> by_cases c2 : k2.val < m <;> simp [c1, c2] at h1 h2
      exact Fin.ext (by omega)
    · rintro ⟨k1, k2, k3, h1, h2, h3⟩; dsimp only [mp] at h1 h2 h3
      by_cases c1 : k1.val < m <;> by_cases c2 : k2.val < m <;> by_cases c3 : k3.val < m <;> simp [c1, c2, c3] at h1 h2 h3
      exact hnotX ⟨by omega, by omega, by omega⟩
  · let mp : Fin r → Option Nat := fun k =>
      if k.val < j0 then (if k.val < m then some (s + k.val) else none)
      else if k.val + 1 < r then (if k.val + 1 < m then some (s + (k.val + 1)) else none)
      else none
    have hEq : dropSlotVec r j0 (projXVec r s m l (apEqVec q (s + m + l) p1 p2 p3)) =
        fun k => match mp k with | some a => if a = p1 then 1 else if a = p3 then 1 else if a = p2 then q - 2 else 0 | none => 0 := by
      funext k; dsimp only [dropSlotVec, projXVec, apEqVec, mp]
      by_cases h1 : k.val < j0
      · by_cases h2 : k.val < m <;> simp [h1, h2]
      · by_cases h3 : k.val + 1 < r
        · by_cases h4 : k.val + 1 < m <;> simp [h1, h3, h4]
        · simp [h1, h3]
    rw [hEq]
    apply slice_apEqVec_inProjPoolRay (_d := s + m + l) hq hp12 hp13 hp23 mp
    · intro k1 k2 a h1 h2; dsimp only [mp] at h1 h2
      split at h1 <;> split at h2
      all_goals try split at h1
      all_goals try split at h2
      all_goals simp at h1 h2
      all_goals exact Fin.ext (by omega)
    · rintro ⟨k1, k2, k3, h1, h2, h3⟩
      have hbd : ∀ k p, mp k = some p → s ≤ p ∧ p < s + m := by
        intro k p hp; dsimp only [mp] at hp
        by_cases c1 : k.val < j0
        · simp only [c1, ite_true] at hp; by_cases c2 : k.val < m <;> simp [c2] at hp; omega
        · simp only [c1, ite_false] at hp
          by_cases c3 : k.val + 1 < r
          · simp only [c3, ite_true] at hp; by_cases c4 : k.val + 1 < m <;> simp [c4] at hp; omega
          · simp [c3] at hp
      exact hnotX ⟨hbd k1 p1 h1, hbd k2 p2 h2, hbd k3 p3 h3⟩

/-- Every `w ∈ crossEqs q s m l` projects to `InProjPoolRay q r` on `Y` AND after `dropSlotVec r j0`! -/
theorem projY_and_drop_inProjPoolRay {q r s m l : Nat} (hq : 3 ≤ q) (_hlr : l ≤ r)
    {w : Fin (s + m + l) → Nat} (hw : w ∈ crossEqs q s m l) (j0 : Nat) :
    InProjPoolRay q r (projYVec r s m l w) ∧
    InProjPoolRay q r (dropSlotVec r j0 (projYVec r s m l w)) := by
  unfold crossEqs at hw; rw [List.mem_map] at hw
  obtain ⟨⟨p1, p2, p3⟩, htr, rfl⟩ := hw
  obtain ⟨hp13lt, hp21, hp23, _, _, _, _, _, _, hnotY⟩ := mem_crossTriples_spec htr
  have hp12 : p1 ≠ p2 := fun e => hp21 e.symm
  have hp13 : p1 ≠ p3 := by omega
  constructor
  · let mp : Fin r → Option Nat := fun k => if k.val < l then some (s + m + k.val) else none
    have hEq : projYVec r s m l (apEqVec q (s + m + l) p1 p2 p3) =
        fun k => match mp k with | some a => if a = p1 then 1 else if a = p3 then 1 else if a = p2 then q - 2 else 0 | none => 0 := by
      funext k; dsimp only [projYVec, apEqVec, mp]; by_cases h : k.val < l <;> simp [h]
    rw [hEq]
    apply slice_apEqVec_inProjPoolRay (_d := s + m + l) hq hp12 hp13 hp23 mp
    · intro k1 k2 a h1 h2; dsimp only [mp] at h1 h2
      by_cases c1 : k1.val < l <;> by_cases c2 : k2.val < l <;> simp [c1, c2] at h1 h2
      exact Fin.ext (by omega)
    · rintro ⟨k1, k2, k3, h1, h2, h3⟩; dsimp only [mp] at h1 h2 h3
      by_cases c1 : k1.val < l <;> by_cases c2 : k2.val < l <;> by_cases c3 : k3.val < l <;> simp [c1, c2, c3] at h1 h2 h3
      exact hnotY ⟨by omega, by omega, by omega⟩
  · let mp : Fin r → Option Nat := fun k =>
      if k.val < j0 then (if k.val < l then some (s + m + k.val) else none)
      else if k.val + 1 < r then (if k.val + 1 < l then some (s + m + (k.val + 1)) else none)
      else none
    have hEq : dropSlotVec r j0 (projYVec r s m l (apEqVec q (s + m + l) p1 p2 p3)) =
        fun k => match mp k with | some a => if a = p1 then 1 else if a = p3 then 1 else if a = p2 then q - 2 else 0 | none => 0 := by
      funext k; dsimp only [dropSlotVec, projYVec, apEqVec, mp]
      by_cases h1 : k.val < j0
      · by_cases h2 : k.val < l <;> simp [h1, h2]
      · by_cases h3 : k.val + 1 < r
        · by_cases h4 : k.val + 1 < l <;> simp [h1, h3, h4]
        · simp [h1, h3]
    rw [hEq]
    apply slice_apEqVec_inProjPoolRay (_d := s + m + l) hq hp12 hp13 hp23 mp
    · intro k1 k2 a h1 h2; dsimp only [mp] at h1 h2
      split at h1 <;> split at h2
      all_goals try split at h1
      all_goals try split at h2
      all_goals simp at h1 h2
      all_goals exact Fin.ext (by omega)
    · rintro ⟨k1, k2, k3, h1, h2, h3⟩
      have hbd : ∀ k p, mp k = some p → s + m ≤ p := by
        intro k p hp; dsimp only [mp] at hp
        by_cases c1 : k.val < j0
        · simp only [c1, ite_true] at hp; by_cases c2 : k.val < l <;> simp [c2] at hp; omega
        · simp only [c1, ite_false] at hp
          by_cases c3 : k.val + 1 < r
          · simp only [c3, ite_true] at hp; by_cases c4 : k.val + 1 < l <;> simp [c4] at hp; omega
          · simp [c3] at hp
      exact hnotY ⟨hbd k1 p1 h1, hbd k2 p2 h2, hbd k3 p3 h3⟩

/-- **Singleton Gain-Side Lemma**:
    For EVERY crossing equation `w ∈ crossEqs q s m l` (`q ≥ 3`, `m ≤ r`, `l ≤ r`),
    EITHER `projXVec r s m l w` equals `vecScale q r c0 (stdVec r ⟨j0, _⟩)` (mod `q`) for some `j0 < m`, `c0 % q ≠ 0`,
    OR `projYVec r s m l w` equals `vecScale q r c0 (stdVec r ⟨j0, _⟩)` (mod `q`) for some `j0 < l`, `c0 % q ≠ 0`! -/
theorem crossEq_has_singleton_side {q r s m l : Nat} (hq : 3 ≤ q) (hmr : m ≤ r) (hlr : l ≤ r)
    {w : Fin (s + m + l) → Nat} (hw : w ∈ crossEqs q s m l) :
    (∃ (j0 : Nat) (hj0 : j0 < m) (c0 : Nat), c0 % q ≠ 0 ∧
      ∀ k : Fin r, projXVec r s m l w k % q = vecScale q r c0 (stdVec r ⟨j0, by omega⟩) k % q) ∨
    (∃ (j0 : Nat) (hj0 : j0 < l) (c0 : Nat), c0 % q ≠ 0 ∧
      ∀ k : Fin r, projYVec r s m l w k % q = vecScale q r c0 (stdVec r ⟨j0, by omega⟩) k % q) := by
  unfold crossEqs at hw; rw [List.mem_map] at hw
  obtain ⟨⟨p1, p2, p3⟩, htr, rfl⟩ := hw
  unfold crossTriples at htr; rw [List.mem_flatMap] at htr
  obtain ⟨⟨a, b, c⟩, habc, hmid⟩ := htr
  obtain ⟨hab, hbc, hc, hcases⟩ := mem_unorderedCrossTriples_spec habc
  have h1_nz : 1 % q ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega : 1 < q)]; decide
  have hq2_nz : (q - 2) % q ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega : q - 2 < q)]; omega
  -- Helper: if a unique `p ∈ {p1, p2, p3}` falls in `[base, base + len)`, its projection is `c0 * e_{p - base}`!
  have hmkX : ∀ (p0 : Nat) (hp0 : s ≤ p0 ∧ p0 < s + m) (c0 : Nat) (hc0 : c0 % q ≠ 0),
      (∀ k : Fin r, projXVec r s m l (apEqVec q (s + m + l) p1 p2 p3) k = if k.val = p0 - s then c0 else 0) →
      ∃ (j0 : Nat) (hj0 : j0 < m) (c0 : Nat), c0 % q ≠ 0 ∧
        ∀ k : Fin r, projXVec r s m l (apEqVec q (s + m + l) p1 p2 p3) k % q =
          vecScale q r c0 (stdVec r ⟨j0, by omega⟩) k % q := by
    intro p0 hp0 c0 hc0 hval
    refine ⟨p0 - s, by omega, c0, hc0, fun k => ?_⟩
    rw [hval k]; unfold vecScale stdVec; rw [Nat.mod_mod]
    by_cases hk : k.val = p0 - s
    · have hfe : k = ⟨p0 - s, by omega⟩ := Fin.ext hk
      simp [hfe]
    · have hfe : k ≠ ⟨p0 - s, by omega⟩ := fun e => hk (congrArg Fin.val e)
      simp [hk, hfe]
  have hmkY : ∀ (p0 : Nat) (hp0 : s + m ≤ p0 ∧ p0 < s + m + l) (c0 : Nat) (hc0 : c0 % q ≠ 0),
      (∀ k : Fin r, projYVec r s m l (apEqVec q (s + m + l) p1 p2 p3) k = if k.val = p0 - (s + m) then c0 else 0) →
      ∃ (j0 : Nat) (hj0 : j0 < l) (c0 : Nat), c0 % q ≠ 0 ∧
        ∀ k : Fin r, projYVec r s m l (apEqVec q (s + m + l) p1 p2 p3) k % q =
          vecScale q r c0 (stdVec r ⟨j0, by omega⟩) k % q := by
    intro p0 hp0 c0 hc0 hval
    refine ⟨p0 - (s + m), by omega, c0, hc0, fun k => ?_⟩
    rw [hval k]; unfold vecScale stdVec; rw [Nat.mod_mod]
    by_cases hk : k.val = p0 - (s + m)
    · have hfe : k = ⟨p0 - (s + m), by omega⟩ := Fin.ext hk
      simp [hfe]
    · have hfe : k ≠ ⟨p0 - (s + m), by omega⟩ := fun e => hk (congrArg Fin.val e)
      simp [hk, hfe]
  unfold threeMidpoints at hmid
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmid
  -- Analyze the 3 block cases (`S-X-Y`, `X-X-Y`, `X-Y-Y`) × 3 midpoint orientations!
  rcases hcases with ⟨ha, hb1, hb2, hc1⟩ | ⟨ha1, hab', hb2, hc1⟩ | ⟨ha1, ha2, hb1, hbc'⟩
  · -- Case S-X-Y: `c` is unique in `Y`!
    right
    have hYval : ∀ (u1 u2 u3 : Nat), (u1 = a ∧ u2 = b ∧ u3 = c) ∨ (u1 = a ∧ u2 = c ∧ u3 = b) ∨ (u1 = b ∧ u2 = a ∧ u3 = c) →
        ∀ k : Fin r, projYVec r s m l (apEqVec q (s + m + l) u1 u2 u3) k =
          if k.val = c - (s + m) then (if u2 = c then q - 2 else 1) else 0 := by
      intro u1 u2 u3 hor k
      dsimp only [projYVec, apEqVec]
      by_cases hkl : k.val < l
      · simp only [hkl, dite_true]
        have hna : s + m + k.val ≠ a := by omega
        have hnb : s + m + k.val ≠ b := by omega
        by_cases hkc : k.val = c - (s + m)
        · have heqc : s + m + k.val = c := by omega
          rcases hor with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
          · rw [h1, h2, h3, ite_eq_right hna, ite_eq_left heqc, ite_eq_left hkc, ite_eq_right (by omega : b ≠ c)]
          · rw [h1, h2, h3, ite_eq_right hna, ite_eq_right hnb, ite_eq_left heqc, ite_eq_left hkc, ite_eq_left rfl]
          · rw [h1, h2, h3, ite_eq_right hnb, ite_eq_left heqc, ite_eq_left hkc, ite_eq_right (by omega : a ≠ c)]
        · have hnc : s + m + k.val ≠ c := by omega
          rcases hor with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> (rw [h1, h2, h3]; simp [hkc, hna, hnb, hnc])
      · have hnc : k.val ≠ c - (s + m) := by omega
        simp [hkl, hnc]
    rcases hmid with heq | heq | heq
    · injection heq with h1 h2; injection h2 with h2 h3
      exact hmkY c ⟨hc1, hc⟩ 1 h1_nz (fun k => by
        rw [hYval p1 p2 p3 (Or.inl ⟨h1, h2, h3⟩) k]; simp [show p2 ≠ c by omega])
    · injection heq with h1 h2; injection h2 with h2 h3
      exact hmkY c ⟨hc1, hc⟩ (q - 2) hq2_nz (fun k => by
        rw [hYval p1 p2 p3 (Or.inr (Or.inl ⟨h1, h2, h3⟩)) k, h2]; simp)
    · injection heq with h1 h2; injection h2 with h2 h3
      exact hmkY c ⟨hc1, hc⟩ 1 h1_nz (fun k => by
        rw [hYval p1 p2 p3 (Or.inr (Or.inr ⟨h1, h2, h3⟩)) k]; simp [show p2 ≠ c by omega])
  · -- Case X-X-Y: `c` is unique in `Y`!
    right
    have hYval : ∀ (u1 u2 u3 : Nat), (u1 = a ∧ u2 = b ∧ u3 = c) ∨ (u1 = a ∧ u2 = c ∧ u3 = b) ∨ (u1 = b ∧ u2 = a ∧ u3 = c) →
        ∀ k : Fin r, projYVec r s m l (apEqVec q (s + m + l) u1 u2 u3) k =
          if k.val = c - (s + m) then (if u2 = c then q - 2 else 1) else 0 := by
      intro u1 u2 u3 hor k
      dsimp only [projYVec, apEqVec]
      by_cases hkl : k.val < l
      · simp only [hkl, dite_true]
        have hna : s + m + k.val ≠ a := by omega
        have hnb : s + m + k.val ≠ b := by omega
        by_cases hkc : k.val = c - (s + m)
        · have heqc : s + m + k.val = c := by omega
          rcases hor with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
          · rw [h1, h2, h3, ite_eq_right hna, ite_eq_left heqc, ite_eq_left hkc, ite_eq_right (by omega : b ≠ c)]
          · rw [h1, h2, h3, ite_eq_right hna, ite_eq_right hnb, ite_eq_left heqc, ite_eq_left hkc, ite_eq_left rfl]
          · rw [h1, h2, h3, ite_eq_right hnb, ite_eq_left heqc, ite_eq_left hkc, ite_eq_right (by omega : a ≠ c)]
        · have hnc : s + m + k.val ≠ c := by omega
          rcases hor with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> (rw [h1, h2, h3]; simp [hkc, hna, hnb, hnc])
      · have hnc : k.val ≠ c - (s + m) := by omega
        simp [hkl, hnc]
    rcases hmid with heq | heq | heq
    · injection heq with h1 h2; injection h2 with h2 h3
      exact hmkY c ⟨hc1, hc⟩ 1 h1_nz (fun k => by
        rw [hYval p1 p2 p3 (Or.inl ⟨h1, h2, h3⟩) k]; simp [show p2 ≠ c by omega])
    · injection heq with h1 h2; injection h2 with h2 h3
      exact hmkY c ⟨hc1, hc⟩ (q - 2) hq2_nz (fun k => by
        rw [hYval p1 p2 p3 (Or.inr (Or.inl ⟨h1, h2, h3⟩)) k, h2]; simp)
    · injection heq with h1 h2; injection h2 with h2 h3
      exact hmkY c ⟨hc1, hc⟩ 1 h1_nz (fun k => by
        rw [hYval p1 p2 p3 (Or.inr (Or.inr ⟨h1, h2, h3⟩)) k]; simp [show p2 ≠ c by omega])
  · -- Case X-Y-Y: `a` is unique in `X`!
    left
    have hXval : ∀ (u1 u2 u3 : Nat), (u1 = a ∧ u2 = b ∧ u3 = c) ∨ (u1 = a ∧ u2 = c ∧ u3 = b) ∨ (u1 = b ∧ u2 = a ∧ u3 = c) →
        ∀ k : Fin r, projXVec r s m l (apEqVec q (s + m + l) u1 u2 u3) k =
          if k.val = a - s then (if u2 = a then q - 2 else 1) else 0 := by
      intro u1 u2 u3 hor k
      dsimp only [projXVec, apEqVec]
      by_cases hkm : k.val < m
      · simp only [hkm, dite_true]
        have hnb : s + k.val ≠ b := by omega
        have hnc : s + k.val ≠ c := by omega
        by_cases hka : k.val = a - s
        · have heqa : s + k.val = a := by omega
          rcases hor with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
          · rw [h1, h2, h3, ite_eq_left heqa, ite_eq_left hka, ite_eq_right (by omega : b ≠ a)]
          · rw [h1, h2, h3, ite_eq_left heqa, ite_eq_left hka, ite_eq_right (by omega : c ≠ a)]
          · rw [h1, h2, h3, ite_eq_right hnb, ite_eq_right hnc, ite_eq_left heqa, ite_eq_left hka, ite_eq_left rfl]
        · have hna : s + k.val ≠ a := by omega
          rcases hor with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> (rw [h1, h2, h3]; simp [hka, hna, hnb, hnc])
      · have hna : k.val ≠ a - s := by omega
        simp [hkm, hna]
    rcases hmid with heq | heq | heq
    · injection heq with h1 h2; injection h2 with h2 h3
      exact hmkX a ⟨ha1, ha2⟩ 1 h1_nz (fun k => by
        rw [hXval p1 p2 p3 (Or.inl ⟨h1, h2, h3⟩) k]; simp [show p2 ≠ a by omega])
    · injection heq with h1 h2; injection h2 with h2 h3
      exact hmkX a ⟨ha1, ha2⟩ 1 h1_nz (fun k => by
        rw [hXval p1 p2 p3 (Or.inr (Or.inl ⟨h1, h2, h3⟩)) k]; simp [show p2 ≠ a by omega])
    · injection heq with h1 h2; injection h2 with h2 h3
      exact hmkX a ⟨ha1, ha2⟩ (q - 2) hq2_nz (fun k => by
        rw [hXval p1 p2 p3 (Or.inr (Or.inr ⟨h1, h2, h3⟩)) k, h2]; simp)

/-! ## Section 6. Elementary Prime Existence (`exists_prime_gt`) & `isPrime_three` -/

theorem isPrime_three : IsPrime 3 := by
  refine ⟨by decide, fun d hdvd => ?_⟩
  have hle : d ≤ 3 := Nat.le_of_dvd (by decide) hdvd
  have hpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by decide)
  by_cases h1 : d = 1
  · exact Or.inl h1
  · by_cases h2 : d = 2
    · subst h2; exact absurd hdvd (by decide)
    · exact Or.inr (by omega)

/-- Constructive smallest divisor `≥ 2` of any `n ≥ 2` is prime! -/
theorem exists_prime_dvd {n : Nat} (hn : 2 ≤ n) : ∃ p, IsPrime p ∧ p ∣ n := by
  -- Strong induction on `n`!
  have hstrong : ∀ m, 2 ≤ m → ∀ k, 2 ≤ k → k ≤ m → ∃ p, IsPrime p ∧ p ∣ k := by
    intro m; induction m with
    | zero => intro h; omega
    | succ m ih =>
      intro _ k hk2 hkm
      by_cases hp : IsPrime k
      · exact ⟨k, hp, Nat.dvd_refl k⟩
      · have hcomp : ∃ d, 2 ≤ d ∧ d < k ∧ d ∣ k := by
          apply Classical.byContradiction; intro hno
          apply hp; refine ⟨hk2, fun d hdvd => ?_⟩
          have hle : d ≤ k := Nat.le_of_dvd (by omega) hdvd
          have hpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
          by_cases h1 : d = 1
          · exact Or.inl h1
          · by_cases h2 : d = k
            · exact Or.inr h2
            · exact absurd ⟨d, by omega, by omega, hdvd⟩ hno
        obtain ⟨d, hd2, hdk, hdvd⟩ := hcomp
        obtain ⟨p, hp_pr, hpd⟩ := ih (by omega) d hd2 (by omega)
        exact ⟨p, hp_pr, Nat.dvd_trans hpd hdvd⟩
  exact hstrong n hn n hn (Nat.le_refl n)

/-- **Euclid's Theorem**: for every `M : Nat`, there exists a prime `q > M`! -/
theorem exists_prime_gt (M : Nat) : ∃ q, M < q ∧ IsPrime q := by
  have hfact_pos : 0 < fact M := by
    have hgen : ∀ k, 0 < fact k := fun k => by
      induction k with | zero => decide | succ k ih => exact Nat.mul_pos (Nat.succ_pos k) ih
    exact hgen M
  have hge2 : 2 ≤ fact M + 1 := by omega
  obtain ⟨q, hq_pr, hqdvd⟩ := exists_prime_dvd hge2
  refine ⟨q, ?_, hq_pr⟩
  by_cases hgt : M < q
  · exact hgt
  · exfalso
    have hq_le : q ≤ M := by omega
    have hq_pos : 1 ≤ q := by have := hq_pr.1; omega
    -- `q ∣ fact M` since `1 ≤ q ≤ M`!
    have hq_dvd_fact : ∀ k, 1 ≤ q → q ≤ k → q ∣ fact k := by
      intro k; induction k with
      | zero => intro _ h; omega
      | succ k ih =>
        intro h1 h2
        change q ∣ (k + 1) * fact k
        by_cases heq : q = k + 1
        · subst heq; exact Nat.dvd_mul_right _ _
        · exact Nat.dvd_trans (ih h1 (by omega)) (Nat.dvd_mul_left _ _)
    have h1 := hq_dvd_fact M hq_pos hq_le
    have hsub : q ∣ (fact M + 1) - fact M := Nat.dvd_sub hqdvd h1
    rw [Nat.add_sub_cancel_left] at hsub
    have := Nat.le_of_dvd (by decide) hsub
    have := hq_pr.1
    omega

end AllOrderLasserre
