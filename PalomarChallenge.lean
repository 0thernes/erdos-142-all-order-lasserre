-- SPDX-License-Identifier: Apache-2.0
module

public import Std

/-!
# Palomar Challenge Surface — Unconditional All-Order Lasserre / SoS Linear Barrier for Erdős Problem #142

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington, USA
License: Apache-2.0
Toolchain: leanprover/lean4:v4.35.0 (zero Mathlib, zero project imports)

Self-contained statement file for Palomar Comparator verification of the five unconditional
all-order Lasserre / Sum-of-Squares linear barrier theorems for Erdős Problem #142:
1. `group_all_order`: For every order `r >= 1`, odd prime `q >= 3`, dimension `n`, and injective
   vertex list `V ⊆ F_q^n`, there exists an exact integer-scaled nonnegative order-`r` Lasserre
   feasible pseudomoment `(D, μ)` with exact linear objective `D * c_sharp(r) * |V|`.
2. `interval_all_order`: For every order `r >= 1`, progression length `k >= 3`, and horizon `N`,
   there exists a nonnegative order-`r` Lasserre witness `(D, μ)` for the literal interval
   `k`-AP hypergraph `H_k(N)` with exact objective `D * c_sharp(r) * N`.
3. `capset_all_order`: For every `r >= 1` and dimension `n`, order-`r` nonnegative Lasserre
   feasibility on the cap-set hypergraph `F_3^n` with exact objective `D * c_sharp(r) * 3^n`.
4. `localizing_all_order`: For every `r >= 1`, `k >= 3`, and `N`, order-`r` Lasserre feasibility
   augmented with all order-`r` localizing 3-AP edge PSD inequalities `L((2 - X_a - X_b - X_c) g^2) >= 0`
   attaining exact objective `D * c_sharp(r + 2) * N`.
5. `sharpened_constants`: Exact kernel-certified positivity `c_sharp(r) > 0` (`∀ r >= 1`) and
   sharpened rational constants `c_sharp 1 = 9/64`, `c_sharp 2 > 10^{-26}` (`> 10^{36} c_baseline 2`),
   and `c_sharp 3 > 10^{-48}` (`> 10^{61} c_baseline 3`).

All five theorem declarations end in intentional `by sorry` proof placeholders (zero `sorry`
in definitions), discharged with zero `sorry` by `PalomarSolution.lean`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace AllOrderLasserre.Palomar

/-! ## 1. Arithmetic, Sorted Subsets, and Boolean Lasserre Model -/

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

/-! ## 2. Exact Closed-Form Sharpened and Baseline Density Constants -/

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

/-! ## 3. Five Main Theorem Statements (Discharged in `PalomarSolution.lean`) -/

/-- Theorem 1: Unconditional All-Order Lasserre Barrier on arbitrary finite subsets `V ⊆ F_q^n`
    for every order `r >= 1`, odd prime `q >= 3`, and dimension `n`. -/
theorem group_all_order {r q n : Nat} (hqp : IsPrime q) (hq : 3 ≤ q) (hr : 1 ≤ r)
    (V : List (Fin n → Nat))
    (hV : ∀ i j, i < V.length → j < V.length →
      (∀ c : Fin n, (V.getD i (fun _ => 0)) c % q = (V.getD j (fun _ => 0)) c % q) → i = j) :
    ∃ (D : Nat) (μ : List Nat → Int),
      FeasibleGroupLasserrePos r q n V D μ ∧
      ((sumObjLasserre V.length μ : Int) : Rat) = (D : Rat) * c_sharp r * (V.length : Rat) := by
  sorry

/-- Theorem 2: Literal Erdős #142 Interval Hypergraph `H_k(N)` All-Order Lasserre Barrier
    for every `r >= 1`, `k >= 3`, and `N : Nat`. -/
theorem interval_all_order {r k N : Nat} (hr : 1 ≤ r) (hk : 3 ≤ k) :
    ∃ (D : Nat) (μ : List Nat → Int),
      FeasibleLasserrePos r k N D μ ∧
      ((sumObjLasserre N μ : Int) : Rat) = (D : Rat) * c_sharp r * (N : Rat) := by
  sorry

/-- Theorem 3: Cap-Set Hypergraph `F_3^n` All-Order Lasserre Barrier for every `r >= 1` and `n : Nat`. -/
theorem capset_all_order {r n : Nat} (hr : 1 ≤ r) :
    let V : List (Fin n → Nat) := (tuplesMod 3 n).map (gAt n)
    ∃ (D : Nat) (μ : List Nat → Int),
      FeasibleGroupLasserrePos r 3 n V D μ ∧
      V.length = 3 ^ n ∧
      ((sumObjLasserre (3 ^ n) μ : Int) : Rat) = (D : Rat) * c_sharp r * ((3 ^ n : Nat) : Rat) := by
  sorry

/-- Theorem 4: Localizing Edge-Constraint Order-`r` Lasserre Barrier (`L((2 - X_a - X_b - X_c) g^2) >= 0`)
    for every `r >= 1`, `k >= 3`, and `N : Nat`. -/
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
  sorry

/-- Theorem 5: Exact Kernel-Certified Sharpened Constants (`c_sharp 1 = 9/64`,
    `c_sharp 2 > 10^{-26}` and `> 10^{36} c_baseline 2`,
    `c_sharp 3 > 10^{-48}` and `> 10^{61} c_baseline 3`, plus positivity `c_sharp r > 0` for all `r >= 1`). -/
theorem sharpened_constants :
    (∀ r : Nat, 1 ≤ r → 0 < c_sharp r) ∧
    c_sharp 1 = (9 : Rat) / 64 ∧
    ((10 ^ 26 : Nat) : Rat)⁻¹ < c_sharp 2 ∧
    ((10 ^ 36 : Nat) : Rat) * c_baseline 2 < c_sharp 2 ∧
    ((10 ^ 48 : Nat) : Rat)⁻¹ < c_sharp 3 ∧
    ((10 ^ 61 : Nat) : Rat) * c_baseline 3 < c_sharp 3 := by
  sorry

end AllOrderLasserre.Palomar
