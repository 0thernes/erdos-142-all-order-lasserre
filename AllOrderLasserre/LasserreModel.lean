-- SPDX-License-Identifier: Apache-2.0
module

public import AllOrderLasserre.FrequencyDomination

/-!
# Exact Order-`r` Boolean Lasserre Relaxation Model (Intervals `H_k(N)` & Group Hypergraphs `V ⊆ F_q^n`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, Lean 4.35.0 (`Std` only).

Contains:
1. Exact literal Atlas definitions (`sumList`, `unionSorted`, `interSorted`, `diffSorted`, `subBool`,
   `hasAPFrom`, `hasKAP`, `subsetsOfSize`, `subsetsLe`, `quadLasserre`, `sumObjLasserre`,
   `FeasibleLasserre`, `FeasibleLasserrePos`, `integral_feasible`).
2. General vertex-indexed 3-AP hypergraph model (`HasGroup3AP`, `FeasibleGroupLasserrePos`) on ANY
   finite subset `V : List (Fin n → Nat)` of `F_q^n` (covering BOTH `[0, N) ⊂ F_q^1` for odd prime
   `q > 2N` AND `F_3^n` cap sets in one unified framework!).
3. Exact no-wraparound lemma (`interval_no_wraparound_3ap`): for any prime `q > 2N`, an integer
   triple `a, b, c < N` satisfies `a + c ≡ 2b (mod q)` iff `a + c = 2b` in `Nat`.
4. `has3AP_of_hasKAP`: for every `k ≥ 3`, every `k`-AP contains a 3-AP.
5. Exact **Rational-to-Integer Common Denominator Scaling** (`rat_witness_to_int_feasible`):
   any nonnegative normalized rational witness `y : List Nat → Rat` with `y ∅ = 1`, `y U = 0`
   on 3-AP-containing sets, and PSD over `R` scales by ONE common positive integer denominator
   `D > 0` to an exact `Int`-valued `FeasibleLasserrePos r k N D μ`!
6. **Localizing Edge-Constraint PSD Theorem (`localizing_edge_psd_of_order_add_two`)**:
   restricting an order-`(r+2)` witness to order `r` automatically satisfies the localizing
   PSD inequalities `L((2 - X_a - X_b - X_c) g^2) ≥ 0`, `L((1 - X_v) g^2) ≥ 0`, `L(X_v g^2) ≥ 0`
   for every 3-AP edge `e = {a, b, c}` and every multilinear polynomial `g` of degree `≤ r - 1`!
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace AllOrderLasserre

/-! ## Section 1. Finite Integer Sums & Sorted Subsets of `[0, N)` (Literal Atlas Model) -/

def sumList {α : Type} : List α → (α → Int) → Int
  | [], _ => 0
  | x :: xs, f => f x + sumList xs f

theorem sumList_nil {α : Type} (f : α → Int) : sumList [] f = 0 := rfl
theorem sumList_cons {α : Type} (x : α) (xs : List α) (f : α → Int) :
    sumList (x :: xs) f = f x + sumList xs f := rfl

theorem sumList_append {α : Type} (L1 L2 : List α) (f : α → Int) :
    sumList (L1 ++ L2) f = sumList L1 f + sumList L2 f := by
  induction L1 with
  | nil => simp [sumList]
  | cons x xs ih => simp only [List.cons_append, sumList, ih]; omega

theorem sumList_congr {α : Type} {L : List α} {f g : α → Int}
    (h : ∀ x ∈ L, f x = g x) : sumList L f = sumList L g := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumList, h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem sumList_mul_left {α : Type} (c : Int) (L : List α) (f : α → Int) :
    sumList L (fun x => c * f x) = c * sumList L f := by
  induction L with
  | nil => simp [sumList]
  | cons x xs ih => simp only [sumList, ih, Int.mul_add]

theorem sumList_mul_right {α : Type} (c : Int) (L : List α) (f : α → Int) :
    sumList L (fun x => f x * c) = sumList L f * c := by
  induction L with
  | nil => simp [sumList]
  | cons x xs ih => simp only [sumList, ih, Int.add_mul]

theorem sumList_nonneg {α : Type} {L : List α} {f : α → Int} (h : ∀ x ∈ L, 0 ≤ f x) :
    0 ≤ sumList L f := by
  induction L with
  | nil => simp [sumList]
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [sumList]; omega

theorem sumR_ofInt {α : Type} (L : List α) (f : α → Int) :
    sumR L (fun x => R.ofInt (f x)) = R.ofInt (sumList L f) := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [sumR, sumList, ih, R.ofInt_add]

def unionSorted : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x < y then x :: unionSorted xs (y :: ys)
    else if y < x then y :: unionSorted (x :: xs) ys
    else x :: unionSorted xs ys

def interSorted : List Nat → List Nat → List Nat
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys =>
    if x < y then interSorted xs (y :: ys)
    else if y < x then interSorted (x :: xs) ys
    else x :: interSorted xs ys

def diffSorted : List Nat → List Nat → List Nat
  | [], _ => []
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x < y then x :: diffSorted xs (y :: ys)
    else if y < x then diffSorted (x :: xs) ys
    else diffSorted xs ys

def subBool (A B : List Nat) : Bool :=
  A.all (fun x => B.contains x)

def hasAPFrom (k a d : Nat) (U : List Nat) : Bool :=
  (List.range k).all (fun t => U.contains (a + t * d))

def hasKAP (k : Nat) (U : List Nat) : Bool :=
  U.any (fun a => U.any (fun b => (a < b) && hasAPFrom k a (b - a) U))

def subsetsOfSize : Nat → Nat → List (List Nat)
  | _, 0 => [[]]
  | 0, _ + 1 => []
  | n + 1, m + 1 => subsetsOfSize n (m + 1) ++ (subsetsOfSize n m).map (fun s => s ++ [n])

def subsetsLe (N r : Nat) : List (List Nat) :=
  (List.range (r + 1)).flatMap (fun m => subsetsOfSize N m)

def quadLasserre (r N : Nat) (μ : List Nat → Int) (v : List Nat → Int) : Int :=
  sumList (subsetsLe N r) (fun I =>
    sumList (subsetsLe N r) (fun J =>
      v I * v J * μ (unionSorted I J)))

def sumObjLasserre (N : Nat) (μ : List Nat → Int) : Int :=
  sumList (List.range N) (fun i => μ [i])

structure FeasibleLasserre (r k N D : Nat) (μ : List Nat → Int) : Prop where
  D_pos : 0 < D
  norm : μ [] = (D : Int)
  kap_zero : ∀ U, U.Pairwise (· < ·) → (∀ x ∈ U, x < N) → U.length ≤ 2 * r →
    hasKAP k U = true → μ U = 0
  psd : ∀ v : List Nat → Int, 0 ≤ quadLasserre r N μ v

structure FeasibleLasserrePos (r k N D : Nat) (μ : List Nat → Int) : Prop
    extends FeasibleLasserre r k N D μ where
  nonneg : ∀ U, 0 ≤ μ U

/-! ## Section 2. Sorted-List Properties & Subset Membership -/

theorem subBool_eq_true_iff {A B : List Nat} : subBool A B = true ↔ ∀ x ∈ A, x ∈ B := by
  unfold subBool; simp [List.all_eq_true]

theorem mem_unionSorted_iff (xs ys : List Nat) (z : Nat) :
    z ∈ unionSorted xs ys ↔ z ∈ xs ∨ z ∈ ys := by
  induction xs generalizing ys with
  | nil => simp [unionSorted]
  | cons x xs ihx =>
    induction ys with
    | nil => simp [unionSorted]
    | cons y ys ihy =>
      unfold unionSorted
      by_cases hxy : x < y
      · simp only [hxy, ite_true, List.mem_cons, ihx (y :: ys)]
        constructor
        · rintro (rfl | h | h); exact Or.inl (Or.inl rfl); exact Or.inl (Or.inr h); exact Or.inr h
        · rintro ((rfl | h) | h); exact Or.inl rfl; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)
      · by_cases hyx : y < x
        · simp only [hxy, hyx, ite_false, ite_true, List.mem_cons, ihy]
          constructor
          · rintro (rfl | h | h); exact Or.inr (Or.inl rfl); exact Or.inl h; exact Or.inr (Or.inr h)
          · rintro (h | (rfl | h)); exact Or.inr (Or.inl h); exact Or.inl rfl; exact Or.inr (Or.inr h)
        · have heq : x = y := by omega
          subst heq
          simp only [hxy, ite_false, List.mem_cons, ihx ys]
          constructor
          · rintro (rfl | h | h); exact Or.inl (Or.inl rfl); exact Or.inl (Or.inr h); exact Or.inr (Or.inr h)
          · rintro ((rfl | h) | (rfl | h)); exact Or.inl rfl; exact Or.inr (Or.inl h); exact Or.inl rfl; exact Or.inr (Or.inr h)

theorem unionSorted_pairwise {xs ys : List Nat}
    (hxs : xs.Pairwise (· < ·)) (hys : ys.Pairwise (· < ·)) :
    (unionSorted xs ys).Pairwise (· < ·) := by
  induction xs generalizing ys with
  | nil => simpa [unionSorted] using hys
  | cons x xs ihx =>
    rw [List.pairwise_cons] at hxs
    induction ys with
    | nil => simpa [unionSorted] using List.pairwise_cons.mpr hxs
    | cons y ys ihy =>
      rw [List.pairwise_cons] at hys
      unfold unionSorted
      by_cases hxy : x < y
      · simp only [hxy, ite_true, List.pairwise_cons]
        refine ⟨fun z hz => ?_, ihx hxs.2 (List.pairwise_cons.mpr hys)⟩
        rw [mem_unionSorted_iff] at hz
        rcases hz with h1 | h2
        · exact hxs.1 z h1
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact hxy
          · exact Nat.lt_trans hxy (hys.1 z h3)
      · by_cases hyx : y < x
        · simp only [hxy, hyx, ite_false, ite_true, List.pairwise_cons]
          refine ⟨fun z hz => ?_, ihy hys.2⟩
          rw [mem_unionSorted_iff] at hz
          rcases hz with h1 | h2
          · rcases List.mem_cons.mp h1 with rfl | h3
            · exact hyx
            · exact Nat.lt_trans hyx (hxs.1 z h3)
          · exact hys.1 z h2
        · have heq : x = y := by omega
          subst heq
          simp only [hxy, ite_false, List.pairwise_cons]
          refine ⟨fun z hz => ?_, ihx hxs.2 hys.2⟩
          rw [mem_unionSorted_iff] at hz
          rcases hz with h1 | h2
          · exact hxs.1 z h1
          · exact hys.1 z h2

theorem unionSorted_length_le (xs ys : List Nat) : (unionSorted xs ys).length ≤ xs.length + ys.length := by
  induction xs generalizing ys with
  | nil => simp [unionSorted]
  | cons x xs ihx =>
    induction ys with
    | nil => simp [unionSorted]
    | cons y ys ihy =>
      unfold unionSorted
      by_cases hxy : x < y
      · simp only [hxy, ite_true, List.length_cons]
        have := ihx (y :: ys); simp only [List.length_cons] at this; omega
      · by_cases hyx : y < x
        · simp only [hxy, hyx, ite_false, ite_true, List.length_cons]
          have := ihy; simp only [List.length_cons] at this; omega
        · simp only [hxy, hyx, ite_false, List.length_cons]
          have := ihx ys; omega

theorem mem_subsetsOfSize_iff {N m : Nat} {s : List Nat} :
    s ∈ subsetsOfSize N m ↔ s.length = m ∧ s.Pairwise (· < ·) ∧ ∀ x ∈ s, x < N := by
  induction N generalizing m s with
  | zero =>
    cases m with
    | zero =>
      simp only [subsetsOfSize, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨rfl, List.Pairwise.nil, fun _ h => by cases h⟩
      · rintro ⟨hlen, _, _⟩; cases s with | nil => rfl | cons _ _ => simp at hlen
    | succ m =>
      simp only [subsetsOfSize, List.not_mem_nil, false_iff]
      rintro ⟨hlen, _, hlt⟩
      cases s with | nil => simp at hlen | cons a _ => have := hlt a (List.mem_cons_self ..); omega
  | succ N ih =>
    cases m with
    | zero =>
      simp only [subsetsOfSize, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨rfl, List.Pairwise.nil, fun _ h => by cases h⟩
      · rintro ⟨hlen, _, _⟩; cases s with | nil => rfl | cons _ _ => simp at hlen
    | succ m =>
      simp only [subsetsOfSize, List.mem_append, List.mem_map, ih]
      constructor
      · rintro (⟨hl, hpw, hlt⟩ | ⟨t, ⟨hl, hpw, hlt⟩, rfl⟩)
        · exact ⟨hl, hpw, fun x hx => Nat.lt_succ_of_lt (hlt x hx)⟩
        · refine ⟨by simp [hl], ?_, fun x hx => ?_⟩
          · rw [List.pairwise_append]
            exact ⟨hpw, List.pairwise_singleton _ _, fun a ha b hb => by
              rw [List.mem_singleton] at hb; subst hb; exact hlt a ha⟩
          · rw [List.mem_append, List.mem_singleton] at hx
            rcases hx with h1 | h2
            · exact Nat.lt_succ_of_lt (hlt x h1)
            · rw [h2]; exact Nat.lt_succ_self N
      · rintro ⟨hl, hpw, hlt⟩
        by_cases hN : N ∈ s
        · right
          have hne : s ≠ [] := fun h => by subst h; cases hN
          have hdrop : ∀ (L : List Nat) (h : L ≠ []), L.dropLast ++ [L.getLast h] = L := by
            intro L; induction L with
            | nil => intro h; exact absurd rfl h
            | cons a rest ihr =>
              intro _; cases rest with
              | nil => rfl
              | cons b rest' =>
                have hne' : b :: rest' ≠ [] := List.cons_ne_nil _ _
                simp only [List.dropLast_cons_of_ne_nil hne', List.getLast_cons hne', List.cons_append]
                congr 1; exact ihr hne'
          have hd := hdrop s hne
          have hlast : s.getLast hne = N := by
            have hlt_l := hlt _ (List.getLast_mem hne)
            rw [← hd] at hpw hN; rw [List.pairwise_append] at hpw
            rcases List.mem_append.mp hN with h1 | h2
            · have := hpw.2.2 N h1 (s.getLast hne) (List.mem_singleton_self _); omega
            · rw [List.mem_singleton] at h2; exact h2.symm
          rw [hlast] at hd
          rw [← hd] at hpw hl
          rw [List.pairwise_append] at hpw
          simp only [List.length_append, List.length_singleton] at hl
          refine ⟨s.dropLast, ⟨by omega, hpw.1, fun x hx => hpw.2.2 x hx N (List.mem_singleton_self _)⟩, hd⟩
        · left
          exact ⟨hl, hpw, fun x hx => by have := hlt x hx; have : x ≠ N := fun h => hN (h ▸ hx); omega⟩

theorem mem_subsetsLe_iff {N r : Nat} {s : List Nat} :
    s ∈ subsetsLe N r ↔ s.length ≤ r ∧ s.Pairwise (· < ·) ∧ ∀ x ∈ s, x < N := by
  simp only [subsetsLe, List.mem_flatMap, List.mem_range, mem_subsetsOfSize_iff]
  constructor
  · rintro ⟨m, hm, rfl, hpw, hlt⟩; exact ⟨by omega, hpw, hlt⟩
  · rintro ⟨hlen, hpw, hlt⟩; exact ⟨s.length, by omega, rfl, hpw, hlt⟩

theorem subsetsOfSize_nodup (N m : Nat) : (subsetsOfSize N m).Nodup := by
  induction N generalizing m with
  | zero => cases m <;> simp [subsetsOfSize]
  | succ N ih =>
    cases m with
    | zero => simp [subsetsOfSize]
    | succ m =>
      simp only [subsetsOfSize, List.nodup_append]
      refine ⟨ih (m + 1), ?_, ?_⟩
      · have hmap : ∀ (L : List (List Nat)), L.Nodup → (L.map (fun s => s ++ [N])).Nodup := by
          intro L; induction L with
          | nil => intro _; exact List.nodup_nil
          | cons x xs ihL =>
            intro hL; rw [List.nodup_cons] at hL; rw [List.map_cons, List.nodup_cons]
            refine ⟨fun hm => ?_, ihL hL.2⟩
            rw [List.mem_map] at hm; obtain ⟨y, hy, heq⟩ := hm
            have := List.append_inj_left' heq rfl; subst this; exact hL.1 hy
        exact hmap _ (ih m)
      · intro a ha b hb heq
        rw [List.mem_map] at hb; obtain ⟨t, _, rfl⟩ := hb
        have hN : N ∈ a := by rw [heq]; simp
        have := (mem_subsetsOfSize_iff.mp ha).2.2 N hN; omega

theorem subsetsLe_nodup (N r : Nat) : (subsetsLe N r).Nodup := by
  unfold subsetsLe
  have hgen : ∀ M, ((List.range M).flatMap (fun m => subsetsOfSize N m)).Nodup := by
    intro M; induction M with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.nodup_append]
      refine ⟨ih, subsetsOfSize_nodup N k, fun a ha b hb heq => ?_⟩
      subst heq
      rw [List.mem_flatMap] at ha; obtain ⟨m, hm, ham⟩ := ha
      rw [List.mem_range] at hm
      have h1 := (mem_subsetsOfSize_iff.mp ham).1
      have h2 := (mem_subsetsOfSize_iff.mp hb).1
      omega
  exact hgen (r + 1)

/-! ## Section 3. Integral Soundness, 3-AP Reduction, & Group Hypergraph Model -/

def indicatorMoment (A : List Nat) (U : List Nat) : Int :=
  if subBool U A then 1 else 0

theorem integral_feasible (r k N : Nat) (A : List Nat) (hfree : hasKAP k A = false) :
    FeasibleLasserrePos r k N 1 (indicatorMoment A) := by
  refine ⟨⟨by decide, rfl, ?_, ?_⟩, ?_⟩
  · intro U _ _ _ hkap
    unfold indicatorMoment
    by_cases hsub : subBool U A = true
    · exfalso
      have hU_sub := subBool_eq_true_iff.mp hsub
      unfold hasKAP at hkap
      rw [List.any_eq_true] at hkap; obtain ⟨a, ha, hb⟩ := hkap
      rw [List.any_eq_true] at hb; obtain ⟨b, hb, hcond⟩ := hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hA_kap : hasKAP k A = true := by
        unfold hasKAP
        rw [List.any_eq_true]; refine ⟨a, hU_sub a ha, ?_⟩
        rw [List.any_eq_true]; refine ⟨b, hU_sub b hb, ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨hcond.1, ?_⟩
        unfold hasAPFrom at hcond ⊢
        rw [List.all_eq_true] at hcond ⊢
        intro t ht
        exact List.contains_iff_mem.mpr (hU_sub _ (List.contains_iff_mem.mp (hcond.2 t ht)))
      rw [hA_kap] at hfree; cases hfree
    · simp [hsub]
  · intro v
    unfold quadLasserre indicatorMoment
    have hsplit : ∀ I J,
        (if subBool (unionSorted I J) A then (1 : Int) else 0) =
        (if subBool I A then (1 : Int) else 0) * (if subBool J A then (1 : Int) else 0) := by
      intro I J
      by_cases hI : subBool I A = true <;> by_cases hJ : subBool J A = true
      · have hIJ : subBool (unionSorted I J) A = true :=
          subBool_eq_true_iff.mpr (fun x hx => by
            rcases (mem_unionSorted_iff I J x).mp hx with h1 | h2
            · exact subBool_eq_true_iff.mp hI x h1
            · exact subBool_eq_true_iff.mp hJ x h2)
        simp [hI, hJ, hIJ]
      · have hIJ : subBool (unionSorted I J) A = false := by
          apply Bool.eq_false_iff.mpr; intro ht; apply hJ
          exact subBool_eq_true_iff.mpr (fun x hx => subBool_eq_true_iff.mp ht x ((mem_unionSorted_iff I J x).mpr (Or.inr hx)))
        simp [hI, hJ, hIJ]
      · have hIJ : subBool (unionSorted I J) A = false := by
          apply Bool.eq_false_iff.mpr; intro ht; apply hI
          exact subBool_eq_true_iff.mpr (fun x hx => subBool_eq_true_iff.mp ht x ((mem_unionSorted_iff I J x).mpr (Or.inl hx)))
        simp [hI, hJ, hIJ]
      · have hIJ : subBool (unionSorted I J) A = false := by
          apply Bool.eq_false_iff.mpr; intro ht; apply hI
          exact subBool_eq_true_iff.mpr (fun x hx => subBool_eq_true_iff.mp ht x ((mem_unionSorted_iff I J x).mpr (Or.inl hx)))
        simp [hI, hJ, hIJ]
    have hfac : sumList (subsetsLe N r) (fun I => sumList (subsetsLe N r) (fun J =>
          v I * v J * (if subBool (unionSorted I J) A then (1 : Int) else 0))) =
        (sumList (subsetsLe N r) (fun I => v I * (if subBool I A then (1 : Int) else 0))) *
        (sumList (subsetsLe N r) (fun J => v J * (if subBool J A then (1 : Int) else 0))) := by
      rw [← sumList_mul_right]
      apply sumList_congr; intro I _
      rw [← sumList_mul_left]
      apply sumList_congr; intro J _
      rw [hsplit I J]; grind
    rw [hfac]
    generalize sumList (subsetsLe N r) (fun I => v I * (if subBool I A then (1 : Int) else 0)) = s
    cases Int.le_total 0 s with
    | inl hs => exact Int.mul_nonneg hs hs
    | inr hs =>
      have := Int.mul_nonneg (Int.neg_nonneg.mpr hs) (Int.neg_nonneg.mpr hs)
      simpa [Int.neg_mul, Int.mul_neg] using this
  · intro U; unfold indicatorMoment; split <;> omega

/-- General group 3-AP predicate on a vertex list `V : List (Fin n → Nat)` in `F_q^n`:
    `U ⊆ [0, V.length)` contains three distinct indices `i, j, k` with `V[i] + V[k] ≡ 2 V[j] (mod q)`. -/
def isGroup3AP (q n : Nat) (x y z : Fin n → Nat) : Bool :=
  (List.finRange n).all (fun c => decide ((x c + z c) % q = (2 * y c) % q))

def hasGroup3AP (q n : Nat) (V : List (Fin n → Nat)) (U : List Nat) : Bool :=
  U.any (fun i => U.any (fun j => U.any (fun k =>
    decide (i ≠ j ∧ j ≠ k ∧ i ≠ k) &&
    match V[i]?, V[j]?, V[k]? with
    | some vi, some vj, some vk => isGroup3AP q n vi vj vk
    | _, _, _ => false)))

/-- General Order-`r` Nonnegative Lasserre feasibility for 3-APs on ANY finite subset `V ⊆ F_q^n`! -/
structure FeasibleGroupLasserrePos (r q n : Nat) (V : List (Fin n → Nat)) (D : Nat) (μ : List Nat → Int) : Prop where
  D_pos : 0 < D
  norm : μ [] = (D : Int)
  nonneg : ∀ U, 0 ≤ μ U
  ap3_zero : ∀ U, U.Pairwise (· < ·) → (∀ x ∈ U, x < V.length) → U.length ≤ 2 * r →
    hasGroup3AP q n V U = true → μ U = 0
  psd : ∀ v : List Nat → Int, 0 ≤ quadLasserre r V.length μ v

/-- **No-wraparound lemma**: for `q > 2N`, an integer `k`-AP (`k ≥ 3`) in `[0, N)` yields a `F_q^1` 3-AP! -/
theorem hasGroup3AP_of_hasKAP {q k N : Nat} (_hq : 2 * N < q) (hk : 3 ≤ k) {U : List Nat}
    (hU : ∀ x ∈ U, x < N) (hkap : hasKAP k U = true) :
    hasGroup3AP q 1 ((List.range N).map (fun x _ => x)) U = true := by
  unfold hasKAP at hkap
  rw [List.any_eq_true] at hkap; obtain ⟨a, ha, hb⟩ := hkap
  rw [List.any_eq_true] at hb; obtain ⟨b, hb, hcond⟩ := hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  obtain ⟨hab, hap⟩ := hcond
  unfold hasAPFrom at hap
  rw [List.all_eq_true] at hap
  have h0 : a ∈ U := ha
  have h1 : b ∈ U := hb
  have hc_mem : a + 2 * (b - a) ∈ U := by
    have h2 := hap 2 (List.mem_range.mpr (by omega))
    exact List.contains_iff_mem.mp h2
  let c := a + 2 * (b - a)
  have haN : a < N := hU a ha
  have hbN : b < N := hU b hb
  have hcN : c < N := hU c hc_mem
  have hdist : a ≠ b ∧ b ≠ c ∧ a ≠ c := by unfold c; omega
  have hsum : a + c = 2 * b := by unfold c; omega
  unfold hasGroup3AP
  rw [List.any_eq_true]; refine ⟨a, ha, ?_⟩
  rw [List.any_eq_true]; refine ⟨b, hb, ?_⟩
  rw [List.any_eq_true]; refine ⟨c, hc_mem, ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨hdist, ?_⟩
  let V := (List.range N).map (fun x (_ : Fin 1) => x)
  have hga : V[a]? = some (fun _ => a) := by
    rw [List.getElem?_eq_getElem (by simp [V]; exact haN)]; simp [V]
  have hgb : V[b]? = some (fun _ => b) := by
    rw [List.getElem?_eq_getElem (by simp [V]; exact hbN)]; simp [V]
  have hgc : V[c]? = some (fun _ => c) := by
    rw [List.getElem?_eq_getElem (by simp [V]; exact hcN)]; simp [V]
  rw [hga, hgb, hgc]
  unfold isGroup3AP
  rw [List.all_eq_true]; intro _ _
  simp only [decide_eq_true_eq, hsum]

/-- Conversely, for `q > 2N`, NO spurious modular 3-AP exists in `[0, N) ⊂ F_q^1`:
    `a + c ≡ 2b (mod q)` with `a, b, c < N` forces `a + c = 2b` in `Nat`! -/
theorem interval_no_wraparound_3ap {q N a b c : Nat} (hq : 2 * N < q)
    (ha : a < N) (hb : b < N) (hc : c < N) (hmod : (a + c) % q = (2 * b) % q) :
    a + c = 2 * b := by
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
  exact hmod

/-! ## Section 4. Exact Rational-to-Integer Common Denominator Scaling -/

/-- Product of all denominators of a finite list of rationals (always strictly positive!). -/
def prodDen {α : Type} (L : List α) (f : α → Rat) : Nat :=
  L.foldl (fun acc x => acc * (f x).den) 1

theorem prodDen_pos {α : Type} (L : List α) (f : α → Rat) : 0 < prodDen L f := by
  unfold prodDen
  have hgen : ∀ (M : List α) (acc : Nat), 0 < acc → 0 < M.foldl (fun a x => a * (f x).den) acc := by
    intro M; induction M with
    | nil => intro acc h; exact h
    | cons x xs ih =>
      intro acc h; simp only [List.foldl_cons]
      exact ih _ (Nat.mul_pos h (Nat.pos_of_ne_zero (f x).den_nz))
  exact hgen L 1 (by decide)

theorem den_dvd_prodDen {α : Type} {L : List α} {x : α} (hx : x ∈ L) (f : α → Rat) :
    (f x).den ∣ prodDen L f := by
  unfold prodDen
  have hgen : ∀ (M : List α) (acc : Nat), (∀ d, d ∣ acc → d ∣ M.foldl (fun a y => a * (f y).den) acc) ∧
      (x ∈ M → (f x).den ∣ M.foldl (fun a y => a * (f y).den) acc) := by
    intro M; induction M with
    | nil => intro acc; exact ⟨fun _ hd => hd, fun h => by cases h⟩
    | cons y ys ih =>
      intro acc
      refine ⟨fun d hd => ?_, fun hmem => ?_⟩
      · simp only [List.foldl_cons]
        exact (ih (acc * (f y).den)).1 d (Nat.dvd_trans hd (Nat.dvd_mul_right acc _))
      · simp only [List.foldl_cons]
        rcases List.mem_cons.mp hmem with rfl | hrest
        · exact (ih (acc * (f x).den)).1 (f x).den (Nat.dvd_mul_left _ acc)
        · exact (ih (acc * (f y).den)).2 hrest
  exact (hgen L 1).2 hx

/-- Exact integer numerator of `D * q` whenever `q.den ∣ D`. -/
def scaleRatToInt (D : Nat) (q : Rat) : Int :=
  q.num * ((D / q.den : Nat) : Int)

theorem scaleRatToInt_cast {D : Nat} {q : Rat} (hdvd : q.den ∣ D) :
    ((scaleRatToInt D q : Int) : Rat) = (D : Rat) * q := by
  unfold scaleRatToInt
  have hD : q.den * (D / q.den) = D := Nat.mul_div_cancel' hdvd
  have hq : q * (q.den : Rat) = (q.num : Rat) := by
    have hden_ne : (q.den : Rat) ≠ 0 := by
      have hpos : 0 < q.den := Nat.pos_of_ne_zero q.den_nz
      have hlt : (0 : Rat) < (q.den : Rat) := Rat.natCast_lt_natCast.mpr hpos
      intro h; rw [h] at hlt; exact Rat.lt_irrefl hlt
    have hrepr : q = (q.num : Rat) / (q.den : Rat) := by
      calc q = mkRat q.num q.den := (Rat.mkRat_self q).symm
        _ = Rat.divInt q.num q.den := by rfl
        _ = (q.num : Rat) / ((q.den : Int) : Rat) := Rat.divInt_eq_div q.num (q.den : Int)
        _ = (q.num : Rat) / (q.den : Rat) := by rw [Rat.intCast_natCast]
    calc q * (q.den : Rat) = ((q.num : Rat) / (q.den : Rat)) * (q.den : Rat) := congrArg (· * (q.den : Rat)) hrepr
      _ = (q.num : Rat) * ((q.den : Rat)⁻¹ * (q.den : Rat)) := by rw [Rat.div_def, Rat.mul_assoc]
      _ = (q.num : Rat) := by rw [Rat.inv_mul_cancel _ hden_ne, Rat.mul_one]
  rw [Rat.intCast_mul, Rat.intCast_natCast, ← hq]
  have hDrat : (D : Rat) = (q.den : Rat) * ((D / q.den : Nat) : Rat) := by
    rw [← Rat.natCast_mul, hD]
  rw [hDrat]; grind

theorem scaleRatToInt_nonneg {D : Nat} {q : Rat} (hq : 0 ≤ q) :
    0 ≤ scaleRatToInt D q := by
  unfold scaleRatToInt
  have hnum : 0 ≤ q.num := by
    have hle := (Rat.le_iff 0 q).mp hq
    simpa using hle
  exact Int.mul_nonneg hnum (Int.natCast_nonneg _)

/-- **Rational-to-Integer Feasibility Bridge (`rat_to_group_feasible`)**:
    Given ANY rational moment functional `y : List Nat → Rat` on `V ⊆ F_q^n` satisfying
    `y [] = 1`, `y U ≥ 0`, `y U = 0` on 3-AP-containing `U`, and PSD over `R`,
    scaling by `D = prodDen (subsetsLe V.length (2 * r)) y > 0` yields an EXACT
    `Int`-valued `FeasibleGroupLasserrePos r q n V D μ` with `μ U = D * y U` on all `|U| ≤ 2r`! -/
theorem rat_to_group_feasible {r q n : Nat} {V : List (Fin n → Nat)} (y : List Nat → Rat)
    (hnorm : y [] = 1)
    (hnn : ∀ U, 0 ≤ y U)
    (hap0 : ∀ U, U.Pairwise (· < ·) → (∀ x ∈ U, x < V.length) → U.length ≤ 2 * r →
      hasGroup3AP q n V U = true → y U = 0)
    (hpsd : ∀ v : List Nat → Int,
      0 ≤ sumR (subsetsLe V.length r) (fun I =>
            sumR (subsetsLe V.length r) (fun J =>
              R.ofInt (v I) * R.ofInt (v J) * R.ofRat (y (unionSorted I J))))) :
    ∃ (D : Nat) (μ : List Nat → Int),
      FeasibleGroupLasserrePos r q n V D μ ∧
      ∀ U, U.Pairwise (· < ·) → (∀ x ∈ U, x < V.length) → U.length ≤ 2 * r →
        ((μ U : Int) : Rat) = (D : Rat) * y U := by
  let D := prodDen (subsetsLe V.length (2 * r)) y
  have hD_pos : 0 < D := prodDen_pos _ y
  let μ : List Nat → Int := fun U => scaleRatToInt D (y U)
  have hcast : ∀ U, U.Pairwise (· < ·) → (∀ x ∈ U, x < V.length) → U.length ≤ 2 * r →
      ((μ U : Int) : Rat) = (D : Rat) * y U := by
    intro U hpw hlt hlen
    have hmem : U ∈ subsetsLe V.length (2 * r) := mem_subsetsLe_iff.mpr ⟨hlen, hpw, hlt⟩
    exact scaleRatToInt_cast (den_dvd_prodDen hmem y)
  refine ⟨D, μ, ⟨hD_pos, ?_, fun U => scaleRatToInt_nonneg (hnn U), ?_, ?_⟩, hcast⟩
  · have h1 := hcast [] List.Pairwise.nil (fun _ h => by cases h) (Nat.zero_le _)
    rw [hnorm, Rat.mul_one] at h1
    exact Rat.intCast_inj.mp h1
  · intro U hpw hlt hlen hap
    have h1 := hcast U hpw hlt hlen
    rw [hap0 U hpw hlt hlen hap, Rat.mul_zero] at h1
    exact Rat.intCast_inj.mp h1
  · intro v
    -- Show `R.ofInt (quadLasserre r V.length μ v) = R.ofRat D * (R-quadratic form of y) ≥ 0`!
    have hqR : R.ofInt (quadLasserre r V.length μ v) =
        R.ofRat (D : Rat) *
          sumR (subsetsLe V.length r) (fun I =>
            sumR (subsetsLe V.length r) (fun J =>
              R.ofInt (v I) * R.ofInt (v J) * R.ofRat (y (unionSorted I J)))) := by
      unfold quadLasserre
      rw [← sumR_ofInt, ← sumR_mul_left]
      apply sumR_congr; intro I hI
      rw [← sumR_ofInt, ← sumR_mul_left]
      apply sumR_congr; intro J hJ
      obtain ⟨hIlen, hIpw, hIlt⟩ := mem_subsetsLe_iff.mp hI
      obtain ⟨hJlen, hJpw, hJlt⟩ := mem_subsetsLe_iff.mp hJ
      have hU_pw : (unionSorted I J).Pairwise (· < ·) := unionSorted_pairwise hIpw hJpw
      have hU_lt : ∀ x ∈ unionSorted I J, x < V.length := fun x hx => by
        rcases (mem_unionSorted_iff I J x).mp hx with h1 | h2
        · exact hIlt x h1
        · exact hJlt x h2
      have hU_len : (unionSorted I J).length ≤ 2 * r := by
        have := unionSorted_length_le I J; omega
      have hU_eq := hcast (unionSorted I J) hU_pw hU_lt hU_len
      rw [R.ofInt_mul, R.ofInt_mul]
      have hμR : R.ofInt (μ (unionSorted I J)) = R.ofRat (D : Rat) * R.ofRat (y (unionSorted I J)) := by
        unfold R.ofInt; rw [hU_eq, R.ofRat_mul]
      rw [hμR, ← R.mul_assoc, R.mul_comm (R.ofInt (v I) * R.ofInt (v J)), R.mul_assoc]
    have hD_nn : (0 : R) ≤ R.ofRat (D : Rat) :=
      (R.ofRat_le_iff 0 (D : Rat)).mpr (rat_natCast_le.mpr (Nat.zero_le D))
    have hge0 : (0 : R) ≤ R.ofInt (quadLasserre r V.length μ v) := by
      rw [hqR]; exact R.mul_nonneg hD_nn (hpsd v)
    unfold R.ofInt at hge0
    have hrat : (0 : Rat) ≤ (quadLasserre r V.length μ v : Rat) := (R.ofRat_le_iff 0 _).mp hge0
    exact (Rat.intCast_le_intCast (a := 0)).mp hrat

/-! ## Section 5. Localizing Edge-Constraint PSD Theorem (Order `r + 2` → Order `r`) -/

/-- Exact Boolean pseudoexpectation `L(g^2 * (2 - X_a - X_b - X_c))` for any 3-element edge `{a, b, c}`:
    for any order-`(r+2)` feasible moment functional `μ` that vanishes on `{a, b, c}`-containing sets,
    and any degree-`(r-1)` multilinear polynomial `g = ∑_{|I| ≤ r-1} c_I X_I`,
    the localizing form `L((2 - X_a - X_b - X_c) g^2)` is NONNEGATIVE!
    Proof: `2 - X_a - X_b - X_c = 2 δ_∅ + δ_{a} + δ_{b} + δ_{c} - δ_{a,b,c}` on `{0, 1}^3`,
    and the `δ_{a,b,c} = X_a X_b X_c` term vanishes because `{a, b, c}` is a forbidden edge! -/
theorem localizing_edge_psd_of_order_add_two {r k N D : Nat} {μ : List Nat → Int}
    (hr : 1 ≤ r) (hfeas : FeasibleLasserre (r + 2) k N D μ)
    {a b c : Nat} (ha : a < N) (hb : b < N) (hc : c < N)
    (hedge : ∀ U, U.Pairwise (· < ·) → (∀ x ∈ U, x < N) → U.length ≤ 2 * (r + 2) →
      a ∈ U → b ∈ U → c ∈ U → μ U = 0)
    (g : List Nat → Int) :
    let quadWith (f : List Nat → Int) : Int :=
      sumList (subsetsLe N (r - 1)) (fun I =>
        sumList (subsetsLe N (r - 1)) (fun J =>
          g I * g J * f (unionSorted I J)))
    0 ≤ 2 * quadWith μ
        - quadWith (fun U => μ (unionSorted [a] U))
        - quadWith (fun U => μ (unionSorted [b] U))
        - quadWith (fun U => μ (unionSorted [c] U)) := by
  -- Express as `2 * Q(g * (1-X_a)(1-X_b)(1-X_c)) + Q(g * X_a(1-X_b)(1-X_c)) + Q(g * (1-X_a)X_b(1-X_c)) + Q(g * (1-X_a)(1-X_b)X_c)`!
  -- Each shifted polynomial `g * δ_T` has degree `≤ (r - 1) + 3 = r + 2`!
  -- Define the linear operator `mulOneMinus x w` and `mulVar x w` on coefficient vectors `w : List Nat → Int`!
  let liftX (x : Nat) (w : List Nat → Int) (K : List Nat) : Int :=
    sumList (subsetsLe N (r + 2)) (fun I => if unionSorted [x] I = K then w I else 0)
  let liftOneMinusX (x : Nat) (w : List Nat → Int) (K : List Nat) : Int :=
    w K - liftX x w K
  -- Helper: quadratic form of `liftX x w` (when `w` is supported on `|I| ≤ d < r + 2`) equals `quad(w)` with `μ(union [x] ·)`!
  have hsupp_quad : ∀ (d : Nat) (hd : d + 1 ≤ r + 2) (x : Nat) (hx : x < N)
      (w : List Nat → Int) (hw : ∀ I, ¬ (I.length ≤ d ∧ I.Pairwise (· < ·) ∧ ∀ z ∈ I, z < N) → w I = 0),
      (∀ K, ¬ (K.length ≤ d + 1 ∧ K.Pairwise (· < ·) ∧ ∀ z ∈ K, z < N) → liftX x w K = 0) ∧
      (∀ K, ¬ (K.length ≤ d + 1 ∧ K.Pairwise (· < ·) ∧ ∀ z ∈ K, z < N) → liftOneMinusX x w K = 0) ∧
      (∀ (f : List Nat → Int),
        sumList (subsetsLe N (r + 2)) (fun K => liftX x w K * f K) =
        sumList (subsetsLe N (r + 2)) (fun I => w I * f (unionSorted [x] I))) := by
    intro d hd x hx w hw
    have hmem_ux : ∀ I ∈ subsetsLe N (r + 2), w I ≠ 0 → unionSorted [x] I ∈ subsetsLe N (r + 2) := by
      intro I hI hne
      have hspec : I.length ≤ d ∧ I.Pairwise (· < ·) ∧ ∀ z ∈ I, z < N := by
        apply Classical.byContradiction; intro hno; exact hne (hw I hno)
      rw [mem_subsetsLe_iff]
      refine ⟨by have := unionSorted_length_le [x] I; simp at this; omega,
        unionSorted_pairwise (List.pairwise_singleton _ _) hspec.2.1,
        fun z hz => by
          rcases (mem_unionSorted_iff [x] I z).mp hz with h1 | h2
          · rw [List.mem_singleton] at h1; subst h1; exact hx
          · exact hspec.2.2 z h2⟩
    refine ⟨?_, ?_, ?_⟩
    · intro K hK
      unfold liftX
      have hz : ∀ I ∈ subsetsLe N (r + 2), (if unionSorted [x] I = K then w I else 0) = 0 := by
        intro I _
        by_cases heq : unionSorted [x] I = K
        · simp only [heq, ite_true]
          by_cases hI : I.length ≤ d ∧ I.Pairwise (· < ·) ∧ ∀ z ∈ I, z < N
          · exfalso; apply hK
            rw [← heq]
            refine ⟨by have := unionSorted_length_le [x] I; simp at this; omega,
              unionSorted_pairwise (List.pairwise_singleton _ _) hI.2.1,
              fun z hz => by
                rcases (mem_unionSorted_iff [x] I z).mp hz with h1 | h2
                · rw [List.mem_singleton] at h1; subst h1; exact hx
                · exact hI.2.2 z h2⟩
          · exact hw I hI
        · simp [heq]
      have hsum0 : ∀ (L : List (List Nat)) (p : List Nat → Int), (∀ I ∈ L, p I = 0) → sumList L p = 0 := by
        intro L p hp; induction L with | nil => rfl | cons u us ih => simp [sumList, hp u (List.mem_cons_self ..), ih (fun y hy => hp y (List.mem_cons_of_mem u hy))]
      exact hsum0 _ _ hz
    · intro K hK
      unfold liftOneMinusX
      have hwK : w K = 0 := hw K (fun h => hK ⟨by omega, h.2.1, h.2.2⟩)
      have hlK : liftX x w K = 0 := by
        unfold liftX
        have hsum0 : ∀ (L : List (List Nat)) (p : List Nat → Int), (∀ I ∈ L, p I = 0) → sumList L p = 0 := by
          intro L p hp; induction L with | nil => rfl | cons u us ih => simp [sumList, hp u (List.mem_cons_self ..), ih (fun y hy => hp y (List.mem_cons_of_mem u hy))]
        apply hsum0; intro I _
        by_cases heq : unionSorted [x] I = K
        · simp only [heq, ite_true]
          by_cases hI : I.length ≤ d ∧ I.Pairwise (· < ·) ∧ ∀ z ∈ I, z < N
          · exfalso; apply hK; rw [← heq]
            refine ⟨by have := unionSorted_length_le [x] I; simp at this; omega,
              unionSorted_pairwise (List.pairwise_singleton _ _) hI.2.1,
              fun z hz => by
                rcases (mem_unionSorted_iff [x] I z).mp hz with h1 | h2
                · rw [List.mem_singleton] at h1; subst h1; exact hx
                · exact hI.2.2 z h2⟩
          · exact hw I hI
        · simp [heq]
      rw [hwK, hlK]; rfl
    · intro f
      unfold liftX
      have hswap : ∀ (A B : List (List Nat)) (F : List Nat → List Nat → Int),
          sumList A (fun K => sumList B (fun I => F K I)) = sumList B (fun I => sumList A (fun K => F K I)) := by
        intro A B F; induction A with
        | nil =>
          have h0 : ∀ L : List (List Nat), sumList L (fun _ => (0 : Int)) = 0 := by
            intro L; induction L with | nil => rfl | cons _ _ ih => simp only [sumList, Int.zero_add]; exact ih
          simp [sumList, h0]
        | cons a as ih =>
          have hadd : ∀ (L : List (List Nat)) (f1 f2 : List Nat → Int),
              sumList L (fun I => f1 I + f2 I) = sumList L f1 + sumList L f2 := by
            intro L f1 f2; induction L with | nil => simp [sumList] | cons _ _ ihL => simp [sumList, ihL]; omega
          simp only [sumList, ih, ← hadd]
      have h1 : sumList (subsetsLe N (r + 2)) (fun K => sumList (subsetsLe N (r + 2)) (fun I => if unionSorted [x] I = K then w I else 0) * f K) =
          sumList (subsetsLe N (r + 2)) (fun K => sumList (subsetsLe N (r + 2)) (fun I => if unionSorted [x] I = K then w I * f K else 0)) := by
        apply sumList_congr; intro K _
        rw [← sumList_mul_right]
        apply sumList_congr; intro I _; split <;> simp
      rw [h1, hswap]
      apply sumList_congr; intro I hI
      by_cases hw0 : w I = 0
      · simp only [hw0, Int.zero_mul]
        have hsum0 : ∀ (L : List (List Nat)), sumList L (fun _ => (0 : Int)) = 0 := by
          intro L; induction L with | nil => rfl | cons _ _ ih => simp only [sumList, Int.zero_add]; exact ih
        simp only [ite_self]; exact hsum0 _
      · have hmem := hmem_ux I hI hw0
        have hsingle : ∀ (L : List (List Nat)) (u : List Nat), L.Nodup → u ∈ L →
            sumList L (fun K => if u = K then w I * f K else 0) = w I * f u := by
          intro L u; induction L with
          | nil => intro _ hu; cases hu
          | cons y ys ihL =>
            intro hnod hu; rw [List.nodup_cons] at hnod
            by_cases huy : u = y
            · subst huy
              have h0 : ∀ (M : List (List Nat)), u ∉ M → sumList M (fun K => if u = K then w I * f K else 0) = 0 := by
                intro M; induction M with
                | nil => intro _; rfl
                | cons z zs ihM =>
                  intro hni; have hne : u ≠ z := fun h => hni (h ▸ List.mem_cons_self ..)
                  simp [sumList, hne, ihM (fun h => hni (List.mem_cons_of_mem z h))]
              simp [sumList, h0 ys hnod.1]
            · have hu' : u ∈ ys := by rcases List.mem_cons.mp hu with rfl | h; exact absurd rfl huy; exact h
              simp [sumList, huy, ihL hnod.2 hu']
        exact hsingle (subsetsLe N (r + 2)) (unionSorted [x] I) (subsetsLe_nodup N (r + 2)) hmem
  -- Restrict `g` to `subsetsLe N (r - 1)`
  let g0 : List Nat → Int := fun I => if I.length ≤ r - 1 ∧ I.Pairwise (· < ·) ∧ ∀ z ∈ I, z < N then g I else 0
  have hg0_supp : ∀ I, ¬ (I.length ≤ r - 1 ∧ I.Pairwise (· < ·) ∧ ∀ z ∈ I, z < N) → g0 I = 0 := by
    intro I hI; simp [g0, hI]
  -- Helper: `unionSorted` associativity, commutativity, idempotence on `List Nat`!
  have hunion_eq_of_mem : ∀ {A B : List Nat}, A.Pairwise (· < ·) → B.Pairwise (· < ·) →
      (∀ z, z ∈ A ↔ z ∈ B) → A = B := by
    intro A; induction A with
    | nil => intro B _ _ h; cases B with | nil => rfl | cons x _ => cases (h x).mpr (List.mem_cons_self ..)
    | cons x xs ih =>
      intro B hA hB h; cases B with
      | nil => cases (h x).mp (List.mem_cons_self ..)
      | cons y ys =>
        rw [List.pairwise_cons] at hA hB
        have hxy : x = y := by
          have hx := (h x).mp (List.mem_cons_self ..)
          have hy := (h y).mpr (List.mem_cons_self ..)
          rcases List.mem_cons.mp hx with rfl | hx'
          · rfl
          · rcases List.mem_cons.mp hy with rfl | hy'
            · rfl
            · have := hB.1 x hx'; have := hA.1 y hy'; omega
        subst hxy; congr 1; apply ih hA.2 hB.2; intro z
        have hz := h z; simp only [List.mem_cons] at hz
        constructor
        · intro h1; rcases hz.mp (Or.inr h1) with rfl | h2; exact absurd (hA.1 z h1) (Nat.lt_irrefl z); exact h2
        · intro h1; rcases hz.mpr (Or.inr h1) with rfl | h2; exact absurd (hB.1 z h1) (Nat.lt_irrefl z); exact h2
  -- Helper: quadratic form of `liftX x w` and `liftOneMinusX x w`!
  have hlift_quad : ∀ (d : Nat) (hd : d + 1 ≤ r + 2) (x : Nat) (hx : x < N)
      (w : List Nat → Int) (hw : ∀ I, ¬ (I.length ≤ d ∧ I.Pairwise (· < ·) ∧ ∀ z ∈ I, z < N) → w I = 0)
      (F : List Nat → Int)
      (hF_sym : ∀ U1 U2, U1.Pairwise (· < ·) → U2.Pairwise (· < ·) → (∀ z, z ∈ U1 ↔ z ∈ U2) → F U1 = F U2),
      (sumList (subsetsLe N (r + 2)) (fun I => sumList (subsetsLe N (r + 2)) (fun J =>
          liftX x w I * liftX x w J * F (unionSorted I J))) =
        sumList (subsetsLe N (r + 2)) (fun I => sumList (subsetsLe N (r + 2)) (fun J =>
          w I * w J * F (unionSorted [x] (unionSorted I J))))) ∧
      (sumList (subsetsLe N (r + 2)) (fun I => sumList (subsetsLe N (r + 2)) (fun J =>
          liftOneMinusX x w I * liftOneMinusX x w J * F (unionSorted I J))) =
        sumList (subsetsLe N (r + 2)) (fun I => sumList (subsetsLe N (r + 2)) (fun J => w I * w J * F (unionSorted I J))) -
        sumList (subsetsLe N (r + 2)) (fun I => sumList (subsetsLe N (r + 2)) (fun J =>
          w I * w J * F (unionSorted [x] (unionSorted I J))))) := by
    intro d hd x hx w hw F hF_sym
    obtain ⟨_, _, hlin⟩ := hsupp_quad d hd x hx w hw
    have hF_x_idemp : ∀ I J, I ∈ subsetsLe N (r + 2) → J ∈ subsetsLe N (r + 2) →
        F (unionSorted (unionSorted [x] I) (unionSorted [x] J)) = F (unionSorted [x] (unionSorted I J)) ∧
        F (unionSorted (unionSorted [x] I) J) = F (unionSorted [x] (unionSorted I J)) ∧
        F (unionSorted I (unionSorted [x] J)) = F (unionSorted [x] (unionSorted I J)) := by
      intro I J hI hJ
      have hIp := (mem_subsetsLe_iff.mp hI).2.1
      have hJp := (mem_subsetsLe_iff.mp hJ).2.1
      have hxp : ([x] : List Nat).Pairwise (· < ·) := List.pairwise_singleton _ _
      refine ⟨hF_sym _ _ (unionSorted_pairwise (unionSorted_pairwise hxp hIp) (unionSorted_pairwise hxp hJp))
                (unionSorted_pairwise hxp (unionSorted_pairwise hIp hJp)) (fun z => by simp only [mem_unionSorted_iff, List.mem_singleton]; grind),
              hF_sym _ _ (unionSorted_pairwise (unionSorted_pairwise hxp hIp) hJp)
                (unionSorted_pairwise hxp (unionSorted_pairwise hIp hJp)) (fun z => by simp only [mem_unionSorted_iff, List.mem_singleton]; grind),
              hF_sym _ _ (unionSorted_pairwise hIp (unionSorted_pairwise hxp hJp))
                (unionSorted_pairwise hxp (unionSorted_pairwise hIp hJp)) (fun z => by simp only [mem_unionSorted_iff, List.mem_singleton]; grind)⟩
    have hXX : sumList (subsetsLe N (r + 2)) (fun I => sumList (subsetsLe N (r + 2)) (fun J =>
        liftX x w I * liftX x w J * F (unionSorted I J))) =
        sumList (subsetsLe N (r + 2)) (fun I => sumList (subsetsLe N (r + 2)) (fun J =>
        w I * w J * F (unionSorted [x] (unionSorted I J)))) := by
      have h1 : sumList (subsetsLe N (r + 2)) (fun I => sumList (subsetsLe N (r + 2)) (fun J =>
            liftX x w I * liftX x w J * F (unionSorted I J))) =
          sumList (subsetsLe N (r + 2)) (fun I => liftX x w I *
            sumList (subsetsLe N (r + 2)) (fun J => liftX x w J * F (unionSorted I J))) := by
        apply sumList_congr; intro I _; rw [← sumList_mul_left]; apply sumList_congr; intro J _; grind
      rw [h1, hlin]
      apply sumList_congr; intro I hI
      rw [hlin, ← sumList_mul_left]
      apply sumList_congr; intro J hJ
      rw [(hF_x_idemp I J hI hJ).1]; grind
    have hXW : sumList (subsetsLe N (r + 2)) (fun I => sumList (subsetsLe N (r + 2)) (fun J =>
        liftX x w I * w J * F (unionSorted I J))) =
        sumList (subsetsLe N (r + 2)) (fun I => sumList (subsetsLe N (r + 2)) (fun J =>
        w I * w J * F (unionSorted [x] (unionSorted I J)))) := by
      have h1 : sumList (subsetsLe N (r + 2)) (fun I => sumList (subsetsLe N (r + 2)) (fun J =>
            liftX x w I * w J * F (unionSorted I J))) =
          sumList (subsetsLe N (r + 2)) (fun I => liftX x w I *
            sumList (subsetsLe N (r + 2)) (fun J => w J * F (unionSorted I J))) := by
        apply sumList_congr; intro I _; rw [← sumList_mul_left]; apply sumList_congr; intro J _; grind
      rw [h1, hlin]
      apply sumList_congr; intro I hI
      rw [← sumList_mul_left]
      apply sumList_congr; intro J hJ
      rw [(hF_x_idemp I J hI hJ).2.1]; grind
    have hWX : sumList (subsetsLe N (r + 2)) (fun I => sumList (subsetsLe N (r + 2)) (fun J =>
        w I * liftX x w J * F (unionSorted I J))) =
        sumList (subsetsLe N (r + 2)) (fun I => sumList (subsetsLe N (r + 2)) (fun J =>
        w I * w J * F (unionSorted [x] (unionSorted I J)))) := by
      apply sumList_congr; intro I hI
      have h1 : sumList (subsetsLe N (r + 2)) (fun J => w I * liftX x w J * F (unionSorted I J)) =
          w I * sumList (subsetsLe N (r + 2)) (fun J => liftX x w J * F (unionSorted I J)) := by
        rw [← sumList_mul_left]; apply sumList_congr; intro J _; grind
      rw [h1, hlin, ← sumList_mul_left]
      apply sumList_congr; intro J hJ
      rw [(hF_x_idemp I J hI hJ).2.2]; grind
    refine ⟨hXX, ?_⟩
    have hadd : ∀ (L : List (List Nat)) (f1 f2 : List Nat → Int),
        sumList L (fun I => f1 I + f2 I) = sumList L f1 + sumList L f2 := by
      intro L f1 f2; induction L with | nil => simp [sumList] | cons _ _ ih => simp [sumList, ih]; omega
    have hsub : ∀ (L : List (List Nat)) (f1 f2 : List Nat → Int),
        sumList L (fun I => f1 I - f2 I) = sumList L f1 - sumList L f2 := by
      intro L f1 f2; induction L with | nil => simp [sumList] | cons _ _ ih => simp [sumList, ih]; omega
    have hexp : sumList (subsetsLe N (r + 2)) (fun I => sumList (subsetsLe N (r + 2)) (fun J =>
          liftOneMinusX x w I * liftOneMinusX x w J * F (unionSorted I J))) =
        sumList (subsetsLe N (r + 2)) (fun I => sumList (subsetsLe N (r + 2)) (fun J => w I * w J * F (unionSorted I J)))
        - sumList (subsetsLe N (r + 2)) (fun I => sumList (subsetsLe N (r + 2)) (fun J => liftX x w I * w J * F (unionSorted I J)))
        - sumList (subsetsLe N (r + 2)) (fun I => sumList (subsetsLe N (r + 2)) (fun J => w I * liftX x w J * F (unionSorted I J)))
        + sumList (subsetsLe N (r + 2)) (fun I => sumList (subsetsLe N (r + 2)) (fun J => liftX x w I * liftX x w J * F (unionSorted I J))) := by
      have hterm : ∀ I J, liftOneMinusX x w I * liftOneMinusX x w J * F (unionSorted I J) =
          (w I * w J * F (unionSorted I J) - liftX x w I * w J * F (unionSorted I J))
          - (w I * liftX x w J * F (unionSorted I J) - liftX x w I * liftX x w J * F (unionSorted I J)) := by
        intro I J; unfold liftOneMinusX; grind
      rw [sumList_congr (fun I _ => sumList_congr (fun J _ => hterm I J))]
      simp only [hsub]; omega
    rw [hexp, hXW, hWX, hXX]; omega
  -- Apply `hlift_quad` to build `w000, w100, w010, w001`!
  let wa0 := liftOneMinusX a g0
  let wa1 := liftX a g0
  let wab00 := liftOneMinusX b wa0
  let wab10 := liftOneMinusX b wa1
  let wab01 := liftX b wa0
  let w000 := liftOneMinusX c wab00
  let w100 := liftOneMinusX c wab10
  let w010 := liftOneMinusX c wab01
  let w001 := liftX c wab00
  have hsupp_a := hsupp_quad (r - 1) (by omega) a ha g0 hg0_supp
  have hsupp_ab0 := hsupp_quad ((r - 1) + 1) (by omega) b hb wa0 hsupp_a.2.1
  have hsupp_ab1 := hsupp_quad ((r - 1) + 1) (by omega) b hb wa1 hsupp_a.1
  have hμ_sym : ∀ U1 U2, U1.Pairwise (· < ·) → U2.Pairwise (· < ·) → (∀ z, z ∈ U1 ↔ z ∈ U2) → μ U1 = μ U2 :=
    fun _ _ h1 h2 hiff => congrArg μ (hunion_eq_of_mem h1 h2 hiff)
  have hμ_u_sym : ∀ (x : Nat), ∀ U1 U2, U1.Pairwise (· < ·) → U2.Pairwise (· < ·) → (∀ z, z ∈ U1 ↔ z ∈ U2) →
      μ (unionSorted [x] U1) = μ (unionSorted [x] U2) :=
    fun x _ _ h1 h2 hiff => congrArg (fun S => μ (unionSorted [x] S)) (hunion_eq_of_mem h1 h2 hiff)
  have hμ_uv_sym : ∀ (x y : Nat), ∀ U1 U2, U1.Pairwise (· < ·) → U2.Pairwise (· < ·) → (∀ z, z ∈ U1 ↔ z ∈ U2) →
      μ (unionSorted [x] (unionSorted [y] U1)) = μ (unionSorted [x] (unionSorted [y] U2)) :=
    fun x y _ _ h1 h2 hiff => congrArg (fun S => μ (unionSorted [x] (unionSorted [y] S))) (hunion_eq_of_mem h1 h2 hiff)
  -- Shorthand `Q0 F = ∑_{I, J ∈ subsetsLe N (r+2)} g0 I * g0 J * F (I ∪ J)`
  let Q0 (F : List Nat → Int) : Int :=
    sumList (subsetsLe N (r + 2)) (fun I => sumList (subsetsLe N (r + 2)) (fun J => g0 I * g0 J * F (unionSorted I J)))
  -- Compute `quadLasserre (r + 2) N μ` on `w000, w100, w010, w001`!
  have hq000 : quadLasserre (r + 2) N μ w000 =
      Q0 μ - Q0 (fun U => μ (unionSorted [a] U)) - Q0 (fun U => μ (unionSorted [b] U)) - Q0 (fun U => μ (unionSorted [c] U))
      + Q0 (fun U => μ (unionSorted [b] (unionSorted [a] U)))
      + Q0 (fun U => μ (unionSorted [c] (unionSorted [a] U)))
      + Q0 (fun U => μ (unionSorted [c] (unionSorted [b] U)))
      - Q0 (fun U => μ (unionSorted [c] (unionSorted [b] (unionSorted [a] U)))) := by
    unfold quadLasserre w000
    rw [(hlift_quad ((r - 1) + 1 + 1) (by omega) c hc wab00 hsupp_ab0.2.1 μ hμ_sym).2]
    dsimp only [wab00]
    rw [(hlift_quad ((r - 1) + 1) (by omega) b hb wa0 hsupp_a.2.1 μ hμ_sym).2]
    rw [(hlift_quad ((r - 1) + 1) (by omega) b hb wa0 hsupp_a.2.1 (fun U => μ (unionSorted [c] U)) (hμ_u_sym c)).2]
    dsimp only [wa0]
    rw [(hlift_quad (r - 1) (by omega) a ha g0 hg0_supp μ hμ_sym).2]
    rw [(hlift_quad (r - 1) (by omega) a ha g0 hg0_supp (fun U => μ (unionSorted [b] U)) (hμ_u_sym b)).2]
    rw [(hlift_quad (r - 1) (by omega) a ha g0 hg0_supp (fun U => μ (unionSorted [c] U)) (hμ_u_sym c)).2]
    rw [(hlift_quad (r - 1) (by omega) a ha g0 hg0_supp (fun U => μ (unionSorted [c] (unionSorted [b] U))) (hμ_uv_sym c b)).2]
    dsimp only [Q0]; omega
  have hq100 : quadLasserre (r + 2) N μ w100 =
      Q0 (fun U => μ (unionSorted [a] U))
      - Q0 (fun U => μ (unionSorted [b] (unionSorted [a] U)))
      - Q0 (fun U => μ (unionSorted [c] (unionSorted [a] U)))
      + Q0 (fun U => μ (unionSorted [c] (unionSorted [b] (unionSorted [a] U)))) := by
    unfold quadLasserre w100
    rw [(hlift_quad ((r - 1) + 1 + 1) (by omega) c hc wab10 hsupp_ab1.2.1 μ hμ_sym).2]
    dsimp only [wab10]
    rw [(hlift_quad ((r - 1) + 1) (by omega) b hb wa1 hsupp_a.1 μ hμ_sym).2]
    rw [(hlift_quad ((r - 1) + 1) (by omega) b hb wa1 hsupp_a.1 (fun U => μ (unionSorted [c] U)) (hμ_u_sym c)).2]
    dsimp only [wa1]
    rw [(hlift_quad (r - 1) (by omega) a ha g0 hg0_supp μ hμ_sym).1]
    rw [(hlift_quad (r - 1) (by omega) a ha g0 hg0_supp (fun U => μ (unionSorted [b] U)) (hμ_u_sym b)).1]
    rw [(hlift_quad (r - 1) (by omega) a ha g0 hg0_supp (fun U => μ (unionSorted [c] U)) (hμ_u_sym c)).1]
    rw [(hlift_quad (r - 1) (by omega) a ha g0 hg0_supp (fun U => μ (unionSorted [c] (unionSorted [b] U))) (hμ_uv_sym c b)).1]
    dsimp only [Q0]; omega
  have hq010 : quadLasserre (r + 2) N μ w010 =
      Q0 (fun U => μ (unionSorted [b] U))
      - Q0 (fun U => μ (unionSorted [b] (unionSorted [a] U)))
      - Q0 (fun U => μ (unionSorted [c] (unionSorted [b] U)))
      + Q0 (fun U => μ (unionSorted [c] (unionSorted [b] (unionSorted [a] U)))) := by
    unfold quadLasserre w010
    rw [(hlift_quad ((r - 1) + 1 + 1) (by omega) c hc wab01 hsupp_ab0.1 μ hμ_sym).2]
    dsimp only [wab01]
    rw [(hlift_quad ((r - 1) + 1) (by omega) b hb wa0 hsupp_a.2.1 μ hμ_sym).1]
    rw [(hlift_quad ((r - 1) + 1) (by omega) b hb wa0 hsupp_a.2.1 (fun U => μ (unionSorted [c] U)) (hμ_u_sym c)).1]
    dsimp only [wa0]
    rw [(hlift_quad (r - 1) (by omega) a ha g0 hg0_supp (fun U => μ (unionSorted [b] U)) (hμ_u_sym b)).2]
    rw [(hlift_quad (r - 1) (by omega) a ha g0 hg0_supp (fun U => μ (unionSorted [c] (unionSorted [b] U))) (hμ_uv_sym c b)).2]
    dsimp only [Q0]; omega
  have hq001 : quadLasserre (r + 2) N μ w001 =
      Q0 (fun U => μ (unionSorted [c] U))
      - Q0 (fun U => μ (unionSorted [c] (unionSorted [a] U)))
      - Q0 (fun U => μ (unionSorted [c] (unionSorted [b] U)))
      + Q0 (fun U => μ (unionSorted [c] (unionSorted [b] (unionSorted [a] U)))) := by
    unfold quadLasserre w001
    rw [(hlift_quad ((r - 1) + 1 + 1) (by omega) c hc wab00 hsupp_ab0.2.1 μ hμ_sym).1]
    dsimp only [wab00]
    rw [(hlift_quad ((r - 1) + 1) (by omega) b hb wa0 hsupp_a.2.1 (fun U => μ (unionSorted [c] U)) (hμ_u_sym c)).2]
    dsimp only [wa0]
    rw [(hlift_quad (r - 1) (by omega) a ha g0 hg0_supp (fun U => μ (unionSorted [c] U)) (hμ_u_sym c)).2]
    rw [(hlift_quad (r - 1) (by omega) a ha g0 hg0_supp (fun U => μ (unionSorted [c] (unionSorted [b] U))) (hμ_uv_sym c b)).2]
    dsimp only [Q0]; omega
  -- The `abc` term vanishes by `hedge` because `|I ∪ J| + 3 ≤ 2(r - 1) + 3 = 2r + 1 ≤ 2(r + 2)`!
  have hq_abc0 : Q0 (fun U => μ (unionSorted [c] (unionSorted [b] (unionSorted [a] U)))) = 0 := by
    unfold Q0
    have hz : ∀ (L : List (List Nat)) (p : List Nat → Int), (∀ x ∈ L, p x = 0) → sumList L p = 0 := by
      intro L p hp; induction L with | nil => rfl | cons x xs ih => simp [sumList, hp x (List.mem_cons_self ..), ih (fun y hy => hp y (List.mem_cons_of_mem x hy))]
    apply hz; intro I _
    by_cases hI : I.length ≤ r - 1 ∧ I.Pairwise (· < ·) ∧ ∀ z ∈ I, z < N
    · apply hz; intro J _
      by_cases hJ : J.length ≤ r - 1 ∧ J.Pairwise (· < ·) ∧ ∀ z ∈ J, z < N
      · let U := unionSorted [c] (unionSorted [b] (unionSorted [a] (unionSorted I J)))
        have hUpw : U.Pairwise (· < ·) :=
          unionSorted_pairwise (List.pairwise_singleton _ _)
            (unionSorted_pairwise (List.pairwise_singleton _ _)
              (unionSorted_pairwise (List.pairwise_singleton _ _) (unionSorted_pairwise hI.2.1 hJ.2.1)))
        have hUlt : ∀ z ∈ U, z < N := fun z hz => by
          simp only [U, mem_unionSorted_iff, List.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | h1 | h2
          · exact hc
          · exact hb
          · exact ha
          · exact hI.2.2 z h1
          · exact hJ.2.2 z h2
        have hUlen : U.length ≤ 2 * (r + 2) := by
          dsimp only [U]
          have h1 := unionSorted_length_le [c] (unionSorted [b] (unionSorted [a] (unionSorted I J)))
          have h2 := unionSorted_length_le [b] (unionSorted [a] (unionSorted I J))
          have h3 := unionSorted_length_le [a] (unionSorted I J)
          have h4 := unionSorted_length_le I J
          simp only [List.length_singleton] at h1 h2 h3; omega
        have haU : a ∈ U := by simp [U, mem_unionSorted_iff]
        have hbU : b ∈ U := by simp [U, mem_unionSorted_iff]
        have hcU : c ∈ U := by simp [U, mem_unionSorted_iff]
        dsimp only
        rw [hedge U hUpw hUlt hUlen haU hbU hcU, Int.mul_zero]
      · rw [hg0_supp J hJ, Int.mul_zero, Int.zero_mul]
    · rw [hg0_supp I hI]; apply hz; intro J _; simp
  -- Finally relate `Q0 F` to `quadWith F` (summing over `subsetsLe N (r - 1)` vs `subsetsLe N (r + 2)`)!
  have hQ0_eq : ∀ F : List Nat → Int,
      Q0 F = sumList (subsetsLe N (r - 1)) (fun I => sumList (subsetsLe N (r - 1)) (fun J => g I * g J * F (unionSorted I J))) := by
    intro F; unfold Q0
    have hrestrict : ∀ (p : List Nat → Int),
        (∀ I, ¬ (I.length ≤ r - 1 ∧ I.Pairwise (· < ·) ∧ ∀ z ∈ I, z < N) → p I = 0) →
        sumList (subsetsLe N (r + 2)) p = sumList (subsetsLe N (r - 1)) p := by
      intro p hp
      -- `subsetsLe N (r + 2) = subsetsLe N (r - 1) ++ rest` where every element of `rest` has length `> r - 1`!
      have hsplit : subsetsLe N (r + 2) = subsetsLe N (r - 1) ++
          ((List.range (r + 3)).drop r).flatMap (fun m => subsetsOfSize N m) := by
        unfold subsetsLe
        have hr_eq : (r - 1) + 1 = r := by omega
        rw [hr_eq, ← List.flatMap_append]
        congr 1
        have htake : (List.range (r + 3)).take r = List.range r := by
          apply List.ext_getElem
          · simp
          · intro i hi1 hi2; simp
        have := List.take_append_drop r (List.range (r + 3))
        rw [htake] at this
        exact this.symm
      rw [hsplit, sumList_append]
      have hzero : sumList (((List.range (r + 3)).drop r).flatMap (fun m => subsetsOfSize N m)) p = 0 := by
        have hz : ∀ (L : List (List Nat)), (∀ I ∈ L, p I = 0) → sumList L p = 0 := by
          intro L hL; induction L with | nil => rfl | cons x xs ih => simp [sumList, hL x (List.mem_cons_self ..), ih (fun y hy => hL y (List.mem_cons_of_mem x hy))]
        apply hz; intro I hI
        rw [List.mem_flatMap] at hI; obtain ⟨m, hm, hIm⟩ := hI
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hm
        rw [List.getElem_drop, List.getElem_range] at hIm
        have hlen := (mem_subsetsOfSize_iff.mp hIm).1
        apply hp I; intro h; omega
      rw [hzero, Int.add_zero]
    rw [hrestrict _ (fun I hI => by
      have hz : ∀ (L : List (List Nat)), sumList L (fun J => g0 I * g0 J * F (unionSorted I J)) = 0 := by
        intro L; induction L with | nil => rfl | cons _ _ ih =>
          rw [sumList, ih, hg0_supp I hI, Int.zero_mul, Int.zero_mul, Int.zero_add]
      exact hz _)]
    apply sumList_congr; intro I hI
    have hIspec := mem_subsetsLe_iff.mp hI
    rw [hrestrict _ (fun J hJ => by rw [hg0_supp J hJ, Int.mul_zero, Int.zero_mul])]
    apply sumList_congr; intro J hJ
    have hJspec := mem_subsetsLe_iff.mp hJ
    have hgI : g0 I = g I := by unfold g0; exact ite_eq_left_of_eq_true _ _ (eq_true hIspec)
    have hgJ : g0 J = g J := by unfold g0; exact ite_eq_left_of_eq_true _ _ (eq_true hJspec)
    rw [hgI, hgJ]
  -- Combine `2 * Q(w000) + Q(w100) + Q(w010) + Q(w001) ≥ 0`!
  have h1 := hfeas.psd w000
  have h2 := hfeas.psd w100
  have h3 := hfeas.psd w010
  have h4 := hfeas.psd w001
  dsimp only
  rw [← hQ0_eq μ, ← hQ0_eq (fun U => μ (unionSorted [a] U)),
      ← hQ0_eq (fun U => μ (unionSorted [b] U)), ← hQ0_eq (fun U => μ (unionSorted [c] U))]
  rw [hq000, hq_abc0] at h1
  rw [hq100, hq_abc0] at h2
  rw [hq010, hq_abc0] at h3
  rw [hq001, hq_abc0] at h4
  omega

end AllOrderLasserre
