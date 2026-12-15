-- SPDX-License-Identifier: Apache-2.0
module

public import Std
import AllOrderLasserre

/-!
# Palomar Verified Solution — Unconditional All-Order Lasserre / SoS Linear Barrier for Erdős Problem #142

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington, USA
License: Apache-2.0
Toolchain: leanprover/lean4:v4.35.0 (zero Mathlib)

Zero-`sorry` proofs of all 5 theorems stated in `PalomarChallenge.lean`, strictly within
`[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace AllOrderLasserre.Palomar

/-! ## 1. Identical Public Specification Definitions (matching `PalomarChallenge.lean`) -/

def IsPrime (q : Nat) : Prop :=
  2 ≤ q ∧ ∀ d : Nat, d ∣ q → d = 1 ∨ d = q

def sumList {α : Type} : List α → (α → Int) → Int
  | [], _ => 0
  | x :: xs, f => f x + sumList xs f

def sumRat {α : Type} : List α → (α → Rat) → Rat
  | [], _ => 0
  | x :: xs, f => f x + sumRat xs f

def unionSorted : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x < y then x :: unionSorted xs (y :: ys)
    else if y < x then y :: unionSorted (x :: xs) ys
    else x :: unionSorted xs ys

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

def isGroup3AP (q n : Nat) (x y z : Fin n → Nat) : Bool :=
  (List.finRange n).all (fun c => decide ((x c + z c) % q = (2 * y c) % q))

def hasGroup3AP (q n : Nat) (V : List (Fin n → Nat)) (U : List Nat) : Bool :=
  U.any (fun i => U.any (fun j => U.any (fun k =>
    decide (i ≠ j ∧ j ≠ k ∧ i ≠ k) &&
    match V[i]?, V[j]?, V[k]? with
    | some vi, some vj, some vk => isGroup3AP q n vi vj vk
    | _, _, _ => false)))

structure FeasibleGroupLasserrePos (r q n : Nat) (V : List (Fin n → Nat)) (D : Nat) (μ : List Nat → Int) : Prop where
  D_pos : 0 < D
  norm : μ [] = (D : Int)
  nonneg : ∀ U, 0 ≤ μ U
  ap3_zero : ∀ U, U.Pairwise (· < ·) → (∀ x ∈ U, x < V.length) → U.length ≤ 2 * r →
    hasGroup3AP q n V U = true → μ U = 0
  psd : ∀ v : List Nat → Int, 0 ≤ quadLasserre r V.length μ v

def tuplesMod (q : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | m + 1 => (List.range q).flatMap (fun a => (tuplesMod q m).map (a :: ·))

def gAt (n : Nat) (x : List Nat) (c : Fin n) : Nat := x.getD c.val 0

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

def sumBinomLt (n : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => sumBinomLt n d + binom n d

def maxBinom (r : Nat) : Nat := binom r (r / 2)

def invFactPairSqSum (r : Nat) : Rat :=
  sumRat (List.range (r + 1)) (fun k =>
    (((fact k * fact (r - k) : Nat) : Rat) * ((fact k * fact (r - k) : Nat) : Rat))⁻¹)

def L_sq_bound (r : Nat) : Rat :=
  ((r + 1 : Nat) : Rat) *
    (((maxBinom r : Nat) : Rat) * ((maxBinom r : Nat) : Rat)) *
    (((2 * r : Nat) : Rat) ^ r * ((2 * r : Nat) : Rat) ^ r) *
    invFactPairSqSum r

def B_sharp (r : Nat) : Nat :=
  if r ≤ 1 then 0 else 3 * (r * r * (r - 1))

def U_sharp (r : Nat) : Nat :=
  if r ≤ 1 then 0 else ((List.range (2 * r - 1)).map (fun k => binom (B_sharp r) (k + 1))).sum

def P_sharp (r : Nat) : Nat := r + 3 * (r * (r - 1) / 2)

def S_sharp (r : Nat) : Nat := 1 + sumBinomLt (P_sharp r) r

def A_sharp (r : Nat) : Nat := (2 * r + 1) ^ r * S_sharp r

def panelTerm (r s m l : Nat) : Rat :=
  ((fact m * fact l : Nat) : Rat)⁻¹ * ((4 : Rat) / 3) ^ (s + m + l) *
    ((4 ^ s : Nat) : Rat) * 2 * ((s + 1 : Nat) : Rat) * (((6 * r : Nat) : Rat) ^ (m + l - 1))

def panelSum (r : Nat) : Rat :=
  sumRat (List.range r) (fun s =>
    sumRat ((List.range (r - s)).map (· + 1)) (fun m =>
      sumRat ((List.range (r - s)).map (· + 1)) (fun l =>
        panelTerm r s m l)))

def C_sharp (r : Nat) : Rat :=
  (U_sharp r : Rat) * ((2 * A_sharp r : Nat) : Rat) * L_sq_bound r * panelSum r

def p_sharp (r : Nat) : Rat :=
  if r ≤ 1 then (3 : Rat) / 16 else (4 * C_sharp r * C_sharp r)⁻¹

def c_sharp (r : Nat) : Rat :=
  ((3 : Rat) / 4) * p_sharp r

def c_baseline (r : Nat) : Rat :=
  let B := (2 * r) ^ 3
  let U := (B + 1) ^ (2 * r)
  let A := (2 * r + 1) ^ r * U
  let L := (r + 1) * (4 * r) ^ r
  let D := fact r * 4 ^ r * L * L * (8 * r) ^ (2 * r)
  let C := (r + 1) ^ 3 * U * 2 ^ (3 * r) * (2 * A) * D
  ((3 : Rat) / 4) * ((4 * C * C : Nat) : Rat)⁻¹

/-! ## 2. Exact Definitional Equivalence Bridges to Core `AllOrderLasserre` -/

private theorem sumList_eq {α : Type} (L : List α) (f : α → Int) :
    sumList L f = AllOrderLasserre.sumList L f := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [sumList, AllOrderLasserre.sumList, ih]

private theorem sumRat_eq {α : Type} (L : List α) (f : α → Rat) :
    sumRat L f = AllOrderLasserre.sumRat L f := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [sumRat, AllOrderLasserre.sumRat, ih]

private theorem unionSorted_eq (xs ys : List Nat) :
    unionSorted xs ys = AllOrderLasserre.unionSorted xs ys := by
  induction xs generalizing ys with
  | nil => rw [unionSorted.eq_1, AllOrderLasserre.unionSorted.eq_1]
  | cons x xs ihx =>
    induction ys with
    | nil => rw [unionSorted.eq_2 _ (by simp), AllOrderLasserre.unionSorted.eq_2 _ (by simp)]
    | cons y ys ihy =>
      rw [unionSorted.eq_3, AllOrderLasserre.unionSorted.eq_3]
      split
      · rw [ihx (y :: ys)]
      · split
        · rw [ihy]
        · rw [ihx ys]

private theorem subsetsOfSize_eq (n m : Nat) :
    subsetsOfSize n m = AllOrderLasserre.subsetsOfSize n m := by
  induction n generalizing m with
  | zero => cases m <;> rfl
  | succ n ih =>
    cases m with
    | zero => rfl
    | succ m => simp only [subsetsOfSize, AllOrderLasserre.subsetsOfSize, ih (m + 1), ih m]

private theorem subsetsLe_eq (N r : Nat) :
    subsetsLe N r = AllOrderLasserre.subsetsLe N r := by
  unfold subsetsLe AllOrderLasserre.subsetsLe
  congr 1; funext m; exact subsetsOfSize_eq N m

private theorem quadLasserre_eq (r N : Nat) (μ v : List Nat → Int) :
    quadLasserre r N μ v = AllOrderLasserre.quadLasserre r N μ v := by
  unfold quadLasserre AllOrderLasserre.quadLasserre
  rw [subsetsLe_eq, sumList_eq]
  congr 1; funext I
  rw [sumList_eq]
  congr 1; funext J
  rw [unionSorted_eq]

private theorem sumObjLasserre_eq (N : Nat) (μ : List Nat → Int) :
    sumObjLasserre N μ = AllOrderLasserre.sumObjLasserre N μ :=
  sumList_eq (List.range N) (fun i => μ [i])

private theorem tuplesMod_eq (q m : Nat) :
    tuplesMod q m = AllOrderLasserre.tuplesMod q m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [tuplesMod, AllOrderLasserre.tuplesMod, ih]

private theorem fact_eq (n : Nat) : fact n = AllOrderLasserre.fact n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [fact, AllOrderLasserre.fact, ih]

private theorem binom_eq (n k : Nat) : binom n k = AllOrderLasserre.binom n k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => simp only [binom, AllOrderLasserre.binom, ih k, ih (k + 1)]

private theorem sumBinomLt_eq (n d : Nat) : sumBinomLt n d = AllOrderLasserre.sumBinomLt n d := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [sumBinomLt, AllOrderLasserre.sumBinomLt, ih, binom_eq]

private theorem invFactPairSqSum_eq (r : Nat) :
    invFactPairSqSum r = AllOrderLasserre.invFactPairSqSum r := by
  unfold invFactPairSqSum AllOrderLasserre.invFactPairSqSum
  rw [sumRat_eq]
  congr 1; funext k; rw [fact_eq, fact_eq]

private theorem L_sq_bound_eq (r : Nat) : L_sq_bound r = AllOrderLasserre.L_sq_bound r := by
  unfold L_sq_bound AllOrderLasserre.L_sq_bound maxBinom AllOrderLasserre.maxBinom
  rw [binom_eq, invFactPairSqSum_eq]

private theorem U_sharp_eq (r : Nat) : U_sharp r = AllOrderLasserre.U_sharp r := by
  unfold U_sharp AllOrderLasserre.U_sharp B_sharp AllOrderLasserre.B_sharp
  split
  · rfl
  · congr 1; congr 1; funext k; exact binom_eq _ _

private theorem A_sharp_eq (r : Nat) : A_sharp r = AllOrderLasserre.A_sharp r := by
  unfold A_sharp AllOrderLasserre.A_sharp S_sharp AllOrderLasserre.S_sharp P_sharp AllOrderLasserre.P_sharp
  rw [sumBinomLt_eq]

private theorem panelTerm_eq (r s m l : Nat) : panelTerm r s m l = AllOrderLasserre.panelTerm r s m l := by
  unfold panelTerm AllOrderLasserre.panelTerm
  rw [fact_eq, fact_eq]

private theorem panelSum_eq (r : Nat) : panelSum r = AllOrderLasserre.panelSum r := by
  unfold panelSum AllOrderLasserre.panelSum
  rw [sumRat_eq]; congr 1; funext s
  rw [sumRat_eq]; congr 1; funext m
  rw [sumRat_eq]; congr 1; funext l
  exact panelTerm_eq r s m l

private theorem C_sharp_eq (r : Nat) : C_sharp r = AllOrderLasserre.C_sharp r := by
  unfold C_sharp AllOrderLasserre.C_sharp
  rw [U_sharp_eq, A_sharp_eq, L_sq_bound_eq, panelSum_eq]

private theorem c_sharp_eq (r : Nat) : c_sharp r = AllOrderLasserre.c_sharp r := by
  unfold c_sharp AllOrderLasserre.c_sharp p_sharp AllOrderLasserre.p_sharp
  rw [C_sharp_eq]

private theorem c_baseline_eq (r : Nat) : c_baseline r = AllOrderLasserre.c_baseline r := by
  unfold c_baseline AllOrderLasserre.c_baseline
  rw [fact_eq]

private theorem feasibleGroup_of_core {r q n : Nat} {V : List (Fin n → Nat)} {D : Nat} {μ : List Nat → Int}
    (h : AllOrderLasserre.FeasibleGroupLasserrePos r q n V D μ) :
    FeasibleGroupLasserrePos r q n V D μ :=
  { D_pos := h.D_pos
    norm := h.norm
    nonneg := h.nonneg
    ap3_zero := fun U hpw hlt hlen h3 => h.ap3_zero U hpw hlt hlen h3
    psd := fun v => by rw [quadLasserre_eq]; exact h.psd v }

private theorem feasiblePos_of_core {r k N D : Nat} {μ : List Nat → Int}
    (h : AllOrderLasserre.FeasibleLasserrePos r k N D μ) :
    FeasibleLasserrePos r k N D μ :=
  { D_pos := h.D_pos
    norm := h.norm
    kap_zero := fun U hpw hlt hlen hk => h.kap_zero U hpw hlt hlen hk
    psd := fun v => by rw [quadLasserre_eq]; exact h.psd v
    nonneg := h.nonneg }

/-! ## 3. Discharging All Five Palomar Challenge Theorems -/

theorem group_all_order {r q n : Nat} (hqp : IsPrime q) (hq : 3 ≤ q) (hr : 1 ≤ r)
    (V : List (Fin n → Nat))
    (hV : ∀ i j, i < V.length → j < V.length →
      (∀ c : Fin n, (V.getD i (fun _ => 0)) c % q = (V.getD j (fun _ => 0)) c % q) → i = j) :
    ∃ (D : Nat) (μ : List Nat → Int),
      FeasibleGroupLasserrePos r q n V D μ ∧
      ((sumObjLasserre V.length μ : Int) : Rat) = (D : Rat) * c_sharp r * (V.length : Rat) := by
  obtain ⟨D, μ, hfeas, hobj⟩ := AllOrderLasserre.lasserre_group_all_order_unconditional hqp hq hr V hV
  exact ⟨D, μ, feasibleGroup_of_core hfeas, by rw [sumObjLasserre_eq, c_sharp_eq]; exact hobj⟩

theorem interval_all_order {r k N : Nat} (hr : 1 ≤ r) (hk : 3 ≤ k) :
    ∃ (D : Nat) (μ : List Nat → Int),
      FeasibleLasserrePos r k N D μ ∧
      ((sumObjLasserre N μ : Int) : Rat) = (D : Rat) * c_sharp r * (N : Rat) := by
  obtain ⟨D, μ, hfeas, hobj⟩ := AllOrderLasserre.lasserre_interval_all_order_unconditional hr hk (N := N)
  exact ⟨D, μ, feasiblePos_of_core hfeas, by rw [sumObjLasserre_eq, c_sharp_eq]; exact hobj⟩

theorem capset_all_order {r n : Nat} (hr : 1 ≤ r) :
    let V : List (Fin n → Nat) := (tuplesMod 3 n).map (gAt n)
    ∃ (D : Nat) (μ : List Nat → Int),
      FeasibleGroupLasserrePos r 3 n V D μ ∧
      V.length = 3 ^ n ∧
      ((sumObjLasserre (3 ^ n) μ : Int) : Rat) = (D : Rat) * c_sharp r * ((3 ^ n : Nat) : Rat) := by
  dsimp only
  obtain ⟨D, μ, hfeas, hlen, hobj⟩ := AllOrderLasserre.lasserre_capset_all_order_unconditional hr (n := n)
  have hVeq : (tuplesMod 3 n).map (gAt n) = (AllOrderLasserre.tuplesMod 3 n).map (AllOrderLasserre.gAt n) := by
    rw [tuplesMod_eq]; rfl
  refine ⟨D, μ, ?_, ?_, ?_⟩
  · rw [hVeq]; exact feasibleGroup_of_core hfeas
  · rw [hVeq]; exact hlen
  · rw [sumObjLasserre_eq, c_sharp_eq]; exact hobj

theorem localizing_all_order {r k N : Nat} (hr : 1 ≤ r) (hk : 3 ≤ k) :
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
  obtain ⟨D, μ, hfeas, hloc, hobj⟩ :=
    AllOrderLasserre.lasserre_localizing_all_order_unconditional hr hk (N := N)
  refine ⟨D, μ, feasiblePos_of_core hfeas, ?_, ?_⟩
  · intro a b c hab hbc hcN hap g
    have h1 := hloc a b c hab hbc hcN hap g
    dsimp only at h1 ⊢
    simp only [subsetsLe_eq, sumList_eq, unionSorted_eq]
    exact h1
  · rw [sumObjLasserre_eq, c_sharp_eq]; exact hobj

theorem sharpened_constants :
    (∀ r : Nat, 1 ≤ r → 0 < c_sharp r) ∧
    c_sharp 1 = (9 : Rat) / 64 ∧
    ((10 ^ 26 : Nat) : Rat)⁻¹ < c_sharp 2 ∧
    ((10 ^ 36 : Nat) : Rat) * c_baseline 2 < c_sharp 2 ∧
    ((10 ^ 48 : Nat) : Rat)⁻¹ < c_sharp 3 ∧
    ((10 ^ 61 : Nat) : Rat) * c_baseline 3 < c_sharp 3 := by
  have hpos : ∀ r : Nat, 1 ≤ r → 0 < c_sharp r := fun r hr => by
    rw [c_sharp_eq]; exact AllOrderLasserre.c_sharp_pos hr
  have hcert := AllOrderLasserre.sharpened_constants_certified
  rw [← c_sharp_eq 1, ← c_sharp_eq 2, ← c_sharp_eq 3, ← c_baseline_eq 2, ← c_baseline_eq 3] at hcert
  exact ⟨hpos, hcert⟩

end AllOrderLasserre.Palomar
