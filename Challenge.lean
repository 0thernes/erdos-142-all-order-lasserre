-- SPDX-License-Identifier: Apache-2.0
module
public import AllOrderLasserre.PrimeField
public import AllOrderLasserre.LasserreModel
public import AllOrderLasserre.FourierBarrier

/-!
# Palomar Challenge Specification (`Challenge.lean`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington
License: Apache-2.0
Toolchain: leanprover/lean4:v4.35.0

Declares the 5 exact target propositions for the Unconditional All-Order Lasserre / SoS
Barrier for Erdős Problem #142 (zero `sorry`, zero custom axioms).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace AllOrderLasserreChallenge

open AllOrderLasserre

/-- Target 1: Unconditional All-Order Lasserre Barrier on arbitrary finite subsets `V ⊆ F_q^n`
    for every order `r >= 1`, odd prime `q >= 3`, and dimension `n`. -/
def Target_1_GroupAllOrder : Prop :=
  ∀ {r q n : Nat}, IsPrime q → 3 ≤ q → 1 ≤ r →
    ∀ (V : List (Fin n → Nat)),
      (∀ i j, i < V.length → j < V.length →
        (∀ c : Fin n, (V.getD i (fun _ => 0)) c % q = (V.getD j (fun _ => 0)) c % q) → i = j) →
      ∃ (D : Nat) (μ : List Nat → Int),
        FeasibleGroupLasserrePos r q n V D μ ∧
        ((sumObjLasserre V.length μ : Int) : Rat) = (D : Rat) * c_sharp r * (V.length : Rat)

/-- Target 2: Literal Erdős #142 Interval Hypergraph `H_k(N)` All-Order Lasserre Barrier
    for every `r >= 1`, `k >= 3`, and `N : Nat`. -/
def Target_2_IntervalAllOrder : Prop :=
  ∀ {r k N : Nat}, 1 ≤ r → 3 ≤ k →
    ∃ (D : Nat) (μ : List Nat → Int),
      FeasibleLasserrePos r k N D μ ∧
      ((sumObjLasserre N μ : Int) : Rat) = (D : Rat) * c_sharp r * (N : Rat)

/-- Target 3: Cap-Set Hypergraph `F_3^n` All-Order Lasserre Barrier for every `r >= 1` and `n : Nat`. -/
def Target_3_CapSetAllOrder : Prop :=
  ∀ {r n : Nat}, 1 ≤ r →
    let V : List (Fin n → Nat) := (tuplesMod 3 n).map (gAt n)
    ∃ (D : Nat) (μ : List Nat → Int),
      FeasibleGroupLasserrePos r 3 n V D μ ∧
      V.length = 3 ^ n ∧
      ((sumObjLasserre (3 ^ n) μ : Int) : Rat) = (D : Rat) * c_sharp r * ((3 ^ n : Nat) : Rat)

/-- Target 4: Localizing Edge-Constraint Order-`r` Lasserre Barrier (`L((2 - X_a - X_b - X_c) g^2) >= 0`)
    for every `r >= 1`, `k >= 3`, and `N : Nat`. -/
def Target_4_LocalizingAllOrder : Prop :=
  ∀ {r k N : Nat}, 1 ≤ r → 3 ≤ k →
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
      ((sumObjLasserre N μ : Int) : Rat) = (D : Rat) * c_sharp (r + 2) * (N : Rat)

/-- Target 5: Exact Kernel-Certified Sharpened Constants (`c_sharp 1 = 9/64`,
    `c_sharp 2 > 10^{-26}` and `> 10^{36} c_baseline 2`,
    `c_sharp 3 > 10^{-48}` and `> 10^{61} c_baseline 3`, plus positivity `c_sharp r > 0` for all `r >= 1`). -/
def Target_5_SharpenedConstants : Prop :=
  (∀ r : Nat, 1 ≤ r → 0 < c_sharp r) ∧
  c_sharp 1 = (9 : Rat) / 64 ∧
  ((10 ^ 26 : Nat) : Rat)⁻¹ < c_sharp 2 ∧
  ((10 ^ 36 : Nat) : Rat) * c_baseline 2 < c_sharp 2 ∧
  ((10 ^ 48 : Nat) : Rat)⁻¹ < c_sharp 3 ∧
  ((10 ^ 61 : Nat) : Rat) * c_baseline 3 < c_sharp 3

end AllOrderLasserreChallenge
