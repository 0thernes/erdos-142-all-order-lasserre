-- SPDX-License-Identifier: Apache-2.0
module

public import AllOrderLasserre.PrimRoot

/-!
# Odd Primes `q > 2N`, Finite Field `F_q` Linear Algebra, Fiber Uniformity, and Whitney NBC

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, Lean 4.35.0 (`Std` only).

Provides:
1. Euclid's theorem: `exists_odd_prime_gt M : ∃ q, IsPrime q ∧ 2 * M < q ∧ q % 2 = 1`.
2. Modular inverse in `F_q` via Bézout's identity / Fermat search (`modInv_spec`).
3. `F_q`-span, Steinitz exchange / dimension bound, and the **15-line Fiber Uniformity Lemma**
   (`span_avg_eq_basis_avg`): averaging over `η ∈ (Fin q)^t` of `g(ω + ∑ η_j v_j)` equals
   averaging over `ξ ∈ (Fin q)^k` for any basis `u_1, ..., u_k` of `span(v_1, ..., v_t)` with `k ≤ r`.
4. **Whitney Broken-Circuit / Linear-Dependence Cancellation Lemma** (`whitney_nbc_indicator`):
   exact inclusion-exclusion of nonzero linear forms over `F_q` collapsing to linearly independent
   sublists of length `1 ≤ |S| ≤ d` (and `≤ d - 1` when all forms kill the all-ones vector).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace AllOrderLasserre

/-! ## Section 1. Odd Primes `q > 2M` and Modular Inverse -/

def IsPrime (q : Nat) : Prop :=
  2 ≤ q ∧ ∀ d : Nat, d ∣ q → d = 1 ∨ d = q

private theorem exists_prime_factor {n : Nat} (hn : 2 ≤ n) :
    ∃ p : Nat, IsPrime p ∧ p ∣ n := by
  -- Strong induction on `n`
  have hstrong : ∀ m : Nat, ∀ k : Nat, k ≤ m → 2 ≤ k → ∃ p : Nat, IsPrime p ∧ p ∣ k := by
    intro m
    induction m with
    | zero => intro k hk1 hk2; omega
    | succ m ih =>
      intro k hk1 hk2
      by_cases hp : IsPrime k
      · exact ⟨k, hp, Nat.dvd_refl k⟩
      · have hex : ∃ d : Nat, d ∣ k ∧ 2 ≤ d ∧ d < k := by
          apply Classical.byContradiction; intro hno
          apply hp; refine ⟨hk2, fun d hd => ?_⟩
          have hd_le : d ≤ k := Nat.le_of_dvd (by omega) hd
          have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
          by_cases h1 : d = 1
          · exact Or.inl h1
          · by_cases h2 : d = k
            · exact Or.inr h2
            · exfalso; exact hno ⟨d, hd, by omega, by omega⟩
        obtain ⟨d, hdk, hd2, hdlt⟩ := hex
        obtain ⟨p, hp_prime, hpd⟩ := ih d (by omega) hd2
        exact ⟨p, hp_prime, Nat.dvd_trans hpd hdk⟩
  exact hstrong n n (Nat.le_refl n) hn

private theorem dvd_fact {k n : Nat} (hk1 : 1 ≤ k) (hkn : k ≤ n) : k ∣ fact n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases heq : k = n + 1
    · subst heq; exact Nat.dvd_mul_right (n + 1) (fact n)
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left (fact n) (n + 1))

theorem exists_odd_prime_gt (M : Nat) :
    ∃ q : Nat, IsPrime q ∧ 2 * M < q ∧ q % 2 = 1 := by
  let K := 2 * M + 2
  have hfact_pos : 0 < fact K := fact_pos K
  have hn2 : 2 ≤ fact K + 1 := by omega
  obtain ⟨q, hq_prime, hq_dvd⟩ := exists_prime_factor hn2
  have hq_gt : K < q := by
    by_cases hle : q ≤ K
    · exfalso
      have h1 : q ∣ fact K := dvd_fact (by have := hq_prime.1; omega) hle
      have hdiff : q ∣ (fact K + 1) - fact K := Nat.dvd_sub hq_dvd h1
      have hsub : (fact K + 1) - fact K = 1 := by omega
      rw [hsub] at hdiff
      have hle1 : q ≤ 1 := Nat.le_of_dvd (by decide) hdiff
      have := hq_prime.1; omega
    · omega
  have hq_odd : q % 2 = 1 := by
    by_cases hev : q % 2 = 0
    · exfalso
      have h2dvd : 2 ∣ q := Nat.dvd_of_mod_eq_zero hev
      rcases hq_prime.2 2 h2dvd with h1 | h2
      · omega
      · omega
    · omega
  exact ⟨q, hq_prime, by omega, hq_odd⟩

theorem prime_coprime_of_lt {q a : Nat} (hq : IsPrime q) (ha0 : 0 < a) (haq : a < q) :
    Nat.Coprime a q := by
  unfold Nat.Coprime
  have hdvd : Nat.gcd a q ∣ q := Nat.gcd_dvd_right a q
  rcases hq.2 (Nat.gcd a q) hdvd with h1 | h2
  · exact h1
  · exfalso
    have ha_dvd : q ∣ a := h2 ▸ Nat.gcd_dvd_left a q
    have hle : q ≤ a := Nat.le_of_dvd ha0 ha_dvd
    omega

private theorem bezout_exists (a b : Nat) :
    ∃ x y : Int, (Nat.gcd a b : Int) = (a : Int) * x + (b : Int) * y := by
  have hgen : ∀ m a b : Nat, b ≤ m →
      ∃ x y : Int, (Nat.gcd a b : Int) = (a : Int) * x + (b : Int) * y := by
    intro m; induction m with
    | zero =>
      intro a b hb
      have hb0 : b = 0 := by omega
      subst hb0
      exact ⟨1, 0, by simp⟩
    | succ m ih =>
      intro a b hb
      by_cases hb0 : b = 0
      · subst hb0; exact ⟨1, 0, by simp⟩
      · have hmod_lt : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb0)
        obtain ⟨x', y', hxy⟩ := ih b (a % b) (by omega)
        have hgcd : Nat.gcd a b = Nat.gcd b (a % b) := by
          rw [Nat.gcd_comm a b, Nat.gcd_rec, Nat.gcd_comm]
        have hdiv : ((a % b : Nat) : Int) = (a : Int) - (b : Int) * ((a / b : Nat) : Int) := by
          have h := Nat.div_add_mod a b
          omega
        refine ⟨y', x' - ((a / b : Nat) : Int) * y', ?_⟩
        rw [hgcd, hxy, hdiv]
        grind
  exact hgen b a b (Nat.le_refl b)

theorem prime_exists_inv {q a : Nat} (hq : IsPrime q) (ha0 : 0 < a) (haq : a < q) :
    ∃ b : Nat, b < q ∧ (a * b) % q = 1 := by
  have hcop : Nat.Coprime a q := prime_coprime_of_lt hq ha0 haq
  have hq_pos : 0 < q := by have := hq.1; omega
  obtain ⟨x, y, hbez⟩ := bezout_exists a q
  rw [hcop] at hbez
  let bInt := x % (q : Int)
  have hb_nn : 0 ≤ bInt := Int.emod_nonneg _ (by omega)
  have hb_lt : bInt < (q : Int) := Int.emod_lt_of_pos _ (by omega)
  let b := bInt.toNat
  have hb_eq : (b : Int) = bInt := Int.toNat_of_nonneg hb_nn
  refine ⟨b, by omega, ?_⟩
  have hmod : ((a : Int) * (b : Int)) % (q : Int) = 1 % (q : Int) := by
    rw [hb_eq]
    unfold bInt
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    have h1 : (a : Int) * x = 1 - (q : Int) * y := by omega
    rw [h1]
    have h2 : (1 - (q : Int) * y) % (q : Int) = (1 + (q : Int) * (-y)) % (q : Int) := by
      congr 1; grind
    rw [h2, Int.add_mul_emod_self_left]
  have h1mod : (1 : Int) % (q : Int) = 1 := Int.emod_eq_of_lt (by omega) (by have := hq.1; omega)
  rw [h1mod] at hmod
  have hcast : (((a * b) % q : Nat) : Int) = ((a : Int) * (b : Int)) % (q : Int) := by
    rw [Int.natCast_emod, Int.natCast_mul]
  omega

theorem prime_mul_mod_eq_zero {q a b : Nat} (hq : IsPrime q) (h : (a * b) % q = 0) :
    a % q = 0 ∨ b % q = 0 := by
  by_cases ha : a % q = 0
  · exact Or.inl ha
  · right
    have hq_pos : 0 < q := by have := hq.1; omega
    obtain ⟨c, _, hc⟩ := prime_exists_inv hq (Nat.pos_of_ne_zero ha) (Nat.mod_lt a hq_pos)
    have h1 : ((c * (a % q)) * b) % q = 0 := by
      have hma : (a % q * b) % q = (a * b) % q := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      rw [Nat.mul_assoc, Nat.mul_mod c, hma, h, Nat.mul_zero, Nat.zero_mod]
    have h2 : ((c * (a % q)) * b) % q = b % q := by
      rw [Nat.mul_mod, Nat.mul_comm c (a % q), hc, Nat.one_mul, Nat.mod_mod]
    rw [← h2, h1]

/-! ### Modular Arithmetic Helpers -/

theorem mod_add_left (q a b : Nat) : (a % q + b) % q = (a + b) % q := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

theorem mod_add_right (q a b : Nat) : (a + b % q) % q = (a + b) % q := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

theorem mod_mul_left (q a b : Nat) : (a % q * b) % q = (a * b) % q := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem mod_mul_right (q a b : Nat) : (a * (b % q)) % q = (a * b) % q := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

/-! ## Section 2. `F_q` Vector Operations, Span, and Steinitz Exchange -/

def vecAdd (q d : Nat) (u v : Fin d → Nat) : Fin d → Nat :=
  fun i => (u i + v i) % q

def vecSub (q d : Nat) (u v : Fin d → Nat) : Fin d → Nat :=
  fun i => (u i + (q - v i % q)) % q

def vecScale (q d : Nat) (c : Nat) (u : Fin d → Nat) : Fin d → Nat :=
  fun i => (c * u i) % q

def vecZero (d : Nat) : Fin d → Nat := fun _ => 0

def vecDot (q d : Nat) (u v : Fin d → Nat) : Nat :=
  (List.finRange d).foldl (fun acc i => (acc + u i * v i) % q) 0

def vecLinComb (q d : Nat) : List (Fin d → Nat) → List Nat → (Fin d → Nat)
  | [], _ => vecZero d
  | _, [] => vecZero d
  | v :: vs, c :: cs => vecAdd q d (vecScale q d c v) (vecLinComb q d vs cs)

def InSpan (q d : Nat) (vs : List (Fin d → Nat)) (w : Fin d → Nat) : Prop :=
  ∃ cs : List Nat, cs.length = vs.length ∧ ∀ i : Fin d, vecLinComb q d vs cs i % q = w i % q

theorem vecLinComb_mod (q d : Nat) (vs : List (Fin d → Nat)) (cs : List Nat) (i : Fin d) :
    (vecLinComb q d vs cs i) % q =
      match vs, cs with
      | [], _ => 0 % q
      | _, [] => 0 % q
      | v :: vs', c :: cs' => (c * v i + vecLinComb q d vs' cs' i) % q := by
  cases vs with
  | nil => rfl
  | cons v vs' =>
    cases cs with
    | nil => rfl
    | cons c cs' =>
      simp only [vecLinComb, vecAdd, vecScale, Nat.mod_mod]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

theorem inSpan_zero (q d : Nat) (vs : List (Fin d → Nat)) : InSpan q d vs (vecZero d) := by
  refine ⟨List.replicate vs.length 0, List.length_replicate, fun i => ?_⟩
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.length_cons, List.replicate_succ, vecLinComb, vecAdd, vecScale, Nat.zero_mul,
      Nat.zero_mod, Nat.zero_add, Nat.mod_mod]
    exact ih

theorem inSpan_mem (q d : Nat) {vs : List (Fin d → Nat)} {v : Fin d → Nat} (hv : v ∈ vs) :
    InSpan q d vs v := by
  induction vs with
  | nil => cases hv
  | cons u us ih =>
    rcases List.mem_cons.mp hv with rfl | hmem
    · refine ⟨1 :: List.replicate us.length 0, by simp, fun i => ?_⟩
      simp only [vecLinComb, vecAdd, vecScale, Nat.one_mul]
      have h0 : vecLinComb q d us (List.replicate us.length 0) i % q = 0 := by
        clear ih hv
        induction us with
        | nil => simp [vecLinComb, vecZero]
        | cons x xs ihx =>
          simp only [List.length_cons, List.replicate_succ, vecLinComb, vecAdd, vecScale,
            Nat.zero_mul, Nat.zero_mod, Nat.zero_add, Nat.mod_mod]
          exact ihx
      rw [Nat.mod_mod, mod_add_left, ← mod_add_right, h0, Nat.add_zero]
    · obtain ⟨cs, hlen, hcomb⟩ := ih hmem
      refine ⟨0 :: cs, by simp [hlen], fun i => ?_⟩
      simp only [vecLinComb, vecAdd, vecScale, Nat.zero_mul, Nat.zero_mod, Nat.zero_add, Nat.mod_mod]
      exact hcomb i

theorem inSpan_mono (q d : Nat) {vs1 vs2 : List (Fin d → Nat)} {w : Fin d → Nat}
    (hsub : ∀ v ∈ vs1, v ∈ vs2) (hw : InSpan q d vs1 w) : InSpan q d vs2 w := by
  -- Prove closure under `vecAdd` and `vecScale` first!
  have hadd : ∀ {u1 u2 : Fin d → Nat}, InSpan q d vs2 u1 → InSpan q d vs2 u2 →
      InSpan q d vs2 (vecAdd q d u1 u2) := by
    intro u1 u2 ⟨c1, hl1, he1⟩ ⟨c2, hl2, he2⟩
    refine ⟨List.zipWith (· + ·) c1 c2, by simp [hl1, hl2], fun i => ?_⟩
    have hzip : ∀ (L : List (Fin d → Nat)) (a b : List Nat), a.length = L.length → b.length = L.length →
        vecLinComb q d L (List.zipWith (· + ·) a b) i % q =
        (vecLinComb q d L a i + vecLinComb q d L b i) % q := by
      intro L; induction L with
      | nil => intro a b ha hb; cases a <;> cases b <;> simp_all [vecLinComb, vecZero]
      | cons x xs ihL =>
        intro a b ha hb
        cases a with | nil => simp at ha | cons ca as =>
        cases b with | nil => simp at hb | cons cb bs =>
        simp only [List.length_cons] at ha hb
        simp only [List.zipWith_cons_cons, vecLinComb, vecAdd, vecScale]
        have hrec := ihL as bs (by omega) (by omega)
        rw [Nat.mod_mod, mod_add_left, ← mod_add_right q ((ca + cb) * x i), hrec, mod_add_right]
        rw [mod_add_left q (ca * x i), mod_add_left q (cb * x i), mod_add_left, mod_add_right]
        congr 1; rw [Nat.add_mul]; omega
    rw [hzip vs2 c1 c2 hl1 hl2, Nat.add_mod, he1 i, he2 i, ← Nat.add_mod]
    simp only [vecAdd, Nat.mod_mod]
  have hscale : ∀ (c : Nat) {u : Fin d → Nat}, InSpan q d vs2 u → InSpan q d vs2 (vecScale q d c u) := by
    intro c u ⟨cs, hl, he⟩
    refine ⟨cs.map (c * ·), by simp [hl], fun i => ?_⟩
    have hmap : ∀ (L : List (Fin d → Nat)) (a : List Nat), a.length = L.length →
        vecLinComb q d L (a.map (c * ·)) i % q = (c * vecLinComb q d L a i) % q := by
      intro L; induction L with
      | nil => intro a ha; cases a <;> simp_all [vecLinComb, vecZero]
      | cons x xs ihL =>
        intro a ha; cases a with | nil => simp at ha | cons ca as =>
        simp only [List.length_cons] at ha
        simp only [List.map_cons, vecLinComb, vecAdd, vecScale]
        have hrec := ihL as (by omega)
        rw [Nat.mod_mod, mod_add_left, ← mod_add_right q (c * ca * x i), hrec, mod_add_right]
        rw [mod_add_left q (ca * x i), mod_mul_right, Nat.mul_add, ← Nat.mul_assoc]
    rw [hmap vs2 cs hl, Nat.mul_mod, he i, ← Nat.mul_mod]
    simp only [vecScale, Nat.mod_mod]
  obtain ⟨cs, hl, he⟩ := hw
  have hcomb_in : ∀ (L : List (Fin d → Nat)) (a : List Nat), (∀ v ∈ L, v ∈ vs2) → a.length = L.length →
      InSpan q d vs2 (vecLinComb q d L a) := by
    intro L; induction L with
    | nil => intro a _ _; cases a <;> exact inSpan_zero q d vs2
    | cons x xs ihL =>
      intro a hsubL ha; cases a with | nil => simp at ha | cons ca as =>
      simp only [List.length_cons] at ha
      simp only [vecLinComb]
      exact hadd (hscale ca (inSpan_mem q d (hsubL x (List.mem_cons_self ..))))
        (ihL as (fun y hy => hsubL y (List.mem_cons_of_mem x hy)) (by omega))
  obtain ⟨cs2, hl2, he2⟩ := hcomb_in vs1 cs hsub hl
  exact ⟨cs2, hl2, fun i => (he2 i).trans (he i)⟩

/-- Steinitz exchange / dimension bound over `F_q`:
    any list of `> d` vectors in `F_q^d` contains a vector in the span of earlier vectors! -/
def HasEarlierDep (q d : Nat) : List (Fin d → Nat) → Prop
  | [] => False
  | v :: vs => HasEarlierDep q d vs ∨ InSpan q d vs v

theorem steinitz_dim_bound {q : Nat} (hq : IsPrime q) :
    ∀ (d : Nat) (vs : List (Fin d → Nat)), d < vs.length →
      ∃ (idx : Nat) (hidx : idx < vs.length),
        InSpan q d (vs.take idx) (vs[idx]) := by
  intro d
  induction d with
  | zero =>
    intro vs hlen
    refine ⟨0, by omega, ⟨[], rfl, fun i => Fin.elim0 i⟩⟩
  | succ d ih =>
    intro vs hlen
    -- Look at the last coordinate `Fin.last d` of every vector in `vs`!
    let lastCoord (v : Fin (d + 1) → Nat) : Nat := v (Fin.last d) % q
    by_cases hall0 : ∀ idx : Nat, (h : idx < vs.length) → lastCoord (vs[idx]) = 0
    · -- All vectors live in `F_q^d` (last coordinate ≡ 0 mod q)! Apply IH to prefix `vs.take (d + 1)`!
      let proj (v : Fin (d + 1) → Nat) : Fin d → Nat := fun j => v j.castSucc
      let vs' := vs.map proj
      have hlen' : d < vs'.length := by simp [vs']; omega
      obtain ⟨idx, hidx', hspan'⟩ := ih vs' hlen'
      have hidx : idx < vs.length := by simpa [vs'] using hidx'
      obtain ⟨cs, hcs_len, hcs_eq⟩ := hspan'
      have hcs_len' : cs.length = (vs.take idx).length := by
        simp [vs', List.length_take] at hcs_len ⊢; exact hcs_len
      refine ⟨idx, hidx, ⟨cs, hcs_len', fun i => ?_⟩⟩
      have hproj_comb : ∀ (L : List (Fin (d + 1) → Nat)) (a : List Nat) (j : Fin d),
          vecLinComb q (d + 1) L a j.castSucc % q = vecLinComb q d (L.map proj) a j % q := by
        intro L; induction L with
        | nil => intro a j; cases a <;> rfl
        | cons x xs ihL =>
          intro a j; cases a with | nil => rfl | cons ca as =>
          simp only [List.map_cons, vecLinComb, vecAdd, vecScale, proj]
          rw [Nat.mod_mod, Nat.mod_mod, mod_add_left, mod_add_left,
              ← mod_add_right q (ca * x j.castSucc) (vecLinComb q (d + 1) xs as j.castSucc),
              ihL as j, mod_add_right]
      by_cases hlast : i = Fin.last d
      · subst hlast
        have hzero_comb : ∀ (L : List (Fin (d + 1) → Nat)) (a : List Nat),
            (∀ u ∈ L, u (Fin.last d) % q = 0) → vecLinComb q (d + 1) L a (Fin.last d) % q = 0 := by
          intro L; induction L with
          | nil => intro a _; cases a <;> simp [vecLinComb, vecZero]
          | cons x xs ihL =>
            intro a hL; cases a with | nil => simp [vecLinComb, vecZero] | cons ca as =>
            simp only [vecLinComb, vecAdd, vecScale]
            have hx := hL x (List.mem_cons_self ..)
            have hxs := ihL as (fun y hy => hL y (List.mem_cons_of_mem x hy))
            rw [Nat.mod_mod, mod_add_left, ← mod_add_right q (ca * x (Fin.last d)), hxs, Nat.add_zero,
                Nat.mul_mod, hx, Nat.mul_zero, Nat.zero_mod]
        have hall_take : ∀ u ∈ vs.take idx, u (Fin.last d) % q = 0 := by
          intro u hu
          have hmem : u ∈ vs := List.mem_of_mem_take hu
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hmem
          exact hall0 k hk
        rw [hzero_comb _ _ hall_take]
        exact (hall0 idx hidx).symm
      · let j : Fin d := ⟨i.val, by have := i.isLt; have : i.val ≠ d := fun h => hlast (Fin.ext h); omega⟩
        have hij : j.castSucc = i := Fin.ext rfl
        rw [← hij, hproj_comb, List.map_take]
        have heq := hcs_eq j
        have hget : (vs'[idx]'hidx') j = (vs[idx]'hidx) j.castSucc := by simp [vs', proj]
        rw [hget] at heq
        exact heq
    · -- There is a FIRST index `p < vs.length` with `vs[p] (last d) % q ≠ 0`!
      have hex_nz : ∃ p : Nat, ∃ hp : p < vs.length, lastCoord (vs[p]) ≠ 0 := by
        apply Classical.byContradiction; intro hno
        apply hall0; intro idx hidx
        apply Classical.byContradiction; intro hne
        exact hno ⟨idx, hidx, hne⟩
      -- Pick the least such `p` via Nat.find-style induction
      have hex_min : ∃ p : Nat, ∃ hp : p < vs.length, lastCoord (vs[p]) ≠ 0 ∧
          ∀ j : Nat, (hj : j < p) → lastCoord (vs[j]'(by omega)) = 0 := by
        have hfind : ∀ M : Nat, (∃ p < M, ∃ hp : p < vs.length, lastCoord (vs[p]) ≠ 0) →
            ∃ p : Nat, ∃ hp : p < vs.length, lastCoord (vs[p]) ≠ 0 ∧
              ∀ j : Nat, (hj : j < p) → lastCoord (vs[j]'(by omega)) = 0 := by
          intro M; induction M with
          | zero => rintro ⟨p, hp, _⟩; omega
          | succ m ihm =>
            intro hex
            by_cases hprev : ∃ p < m, ∃ hp : p < vs.length, lastCoord (vs[p]) ≠ 0
            · exact ihm hprev
            · obtain ⟨p, hpm, hp, hnz⟩ := hex
              have hpeq : p = m := by
                by_cases hlt : p < m
                · exfalso; exact hprev ⟨p, hlt, hp, hnz⟩
                · omega
              subst hpeq
              refine ⟨p, hp, hnz, fun j hj => ?_⟩
              apply Classical.byContradiction; intro hne
              exact hprev ⟨j, hj, by omega, hne⟩
        obtain ⟨p, hp, hnz⟩ := hex_nz
        exact hfind (p + 1) ⟨p, by omega, hp, hnz⟩
      obtain ⟨p, hp, hpnz, hbefore⟩ := hex_min
      have hq_pos : 0 < q := by have := hq.1; omega
      have hplt : lastCoord (vs[p]) < q := Nat.mod_lt _ hq_pos
      obtain ⟨invP, _, hinvP⟩ := prime_exists_inv hq (Nat.pos_of_ne_zero hpnz) hplt
      -- Eliminate pivot `p` from all vectors at indices `≠ p`:
      -- Define `w_k` (`k < vs.length - 1`) in `F_q^d`:
      --   if `k < p`, `origIdx k = k`, `w_k = proj (vs[k])`
      --   if `k ≥ p`, `origIdx k = k + 1`, `w_k = proj (vs[k+1] - (vs[k+1]_d * invP) * vs[p])`
      let origIdx (k : Nat) : Nat := if k < p then k else k + 1
      let coeffP (v : Fin (d + 1) → Nat) : Nat := (v (Fin.last d) * invP) % q
      let elimVec (k : Nat) (hk : k < vs.length - 1) : Fin d → Nat :=
        let u := vs[origIdx k]'(by unfold origIdx; split <;> omega)
        if k < p then fun j => u j.castSucc % q
        else fun j => vecSub q (d + 1) u (vecScale q (d + 1) (coeffP u) (vs[p])) j.castSucc % q
      let ws : List (Fin d → Nat) := (List.finRange (vs.length - 1)).map (fun k => elimVec k.val k.isLt)
      have hws_get : ∀ (k : Nat) (hk : k < ws.length), ws[k]'hk = elimVec k (by simpa [ws] using hk) := by
        intro k hk
        simp only [ws, List.getElem_map]
        have hfk : (List.finRange (vs.length - 1))[k]'(by simpa [ws] using hk) =
            ⟨k, by simpa [ws] using hk⟩ := Fin.ext (by simp)
        rw [hfk]
      have hws_len : d < ws.length := by simp [ws]; omega
      obtain ⟨idxW, hidxW', hspanW⟩ := ih ws hws_len
      have hidxW : idxW < vs.length - 1 := by simpa [ws] using hidxW'
      obtain ⟨csW, hcsW_len, hcsW_eq⟩ := hspanW
      have hcsW_len' : csW.length = idxW := by
        simp [ws, List.length_take] at hcsW_len; omega
      -- Lift the linear dependence in `F_q^d` back to `vs[origIdx idxW]` in `vs.take (origIdx idxW)`!
      let targetIdx := origIdx idxW
      have htarget_lt : targetIdx < vs.length := by unfold targetIdx origIdx; split <;> omega
      -- Case 1: `idxW < p` ⇒ `targetIdx = idxW < p`, all `k < idxW` satisfy `k < p` and `lastCoord = 0`!
      by_cases hltP : idxW < p
      · have hteq : targetIdx = idxW := by unfold targetIdx origIdx; simp [hltP]
        refine ⟨idxW, by omega, ⟨csW, by simp [List.length_take]; omega, fun i => ?_⟩⟩
        by_cases hlast : i = Fin.last d
        · subst hlast
          have hzero_comb : ∀ (L : List (Fin (d + 1) → Nat)) (a : List Nat),
              (∀ u ∈ L, u (Fin.last d) % q = 0) → vecLinComb q (d + 1) L a (Fin.last d) % q = 0 := by
            intro L; induction L with
            | nil => intro a _; cases a <;> simp [vecLinComb, vecZero]
            | cons x xs ihL =>
              intro a hL; cases a with | nil => simp [vecLinComb, vecZero] | cons ca as =>
              simp only [vecLinComb, vecAdd, vecScale]
              have hx := hL x (List.mem_cons_self ..)
              have hxs := ihL as (fun y hy => hL y (List.mem_cons_of_mem x hy))
              rw [Nat.mod_mod, Nat.add_mod, Nat.mod_mod, hxs, Nat.mul_mod, hx, Nat.mul_zero, Nat.zero_mod]
              simp
          have hall_take : ∀ u ∈ vs.take idxW, u (Fin.last d) % q = 0 := by
            intro u hu
            obtain ⟨k, hk, hequ⟩ := List.getElem_of_mem hu
            rw [List.getElem_take] at hequ
            rw [List.length_take] at hk
            subst hequ; exact hbefore k (by omega)
          rw [hzero_comb _ _ hall_take]
          exact (hbefore idxW hltP).symm
        · let j : Fin d := ⟨i.val, by have := i.isLt; have : i.val ≠ d := fun h => hlast (Fin.ext h); omega⟩
          have hij : j.castSucc = i := Fin.ext rfl
          rw [← hij]
          have hgen : ∀ (L1 : List (Fin (d + 1) → Nat)) (L2 : List (Fin d → Nat)) (cs : List Nat)
              (h12 : L1.length = L2.length), cs.length = L1.length →
              (∀ t (ht : t < L1.length), (L1[t]) j.castSucc % q = (L2[t]'(h12 ▸ ht)) j % q) →
              vecLinComb q (d + 1) L1 cs j.castSucc % q = vecLinComb q d L2 cs j % q := by
            intro L1; induction L1 with
            | nil =>
              intro L2 cs h1 h2 _
              cases L2 with
              | nil => cases cs with | nil => rfl | cons _ _ => simp at h2
              | cons _ _ => simp at h1
            | cons x xs ihL =>
              intro L2 cs h1 h2 hagree
              cases L2 with | nil => simp at h1 | cons y ys =>
              cases cs with | nil => simp at h2 | cons c cs' =>
              simp only [List.length_cons] at h1 h2
              simp only [vecLinComb, vecAdd, vecScale]
              have h0 := hagree 0 (Nat.zero_lt_succ _)
              simp only [List.getElem_cons_zero] at h0
              have hrest := ihL ys cs' (by omega) (by omega) (fun t ht => by
                have := hagree (t + 1) (Nat.succ_lt_succ ht)
                simpa using this)
              rw [Nat.mod_mod, Nat.mod_mod, Nat.add_mod, Nat.add_mod (c * y j % q),
                  Nat.mod_mod, Nat.mod_mod, hrest, Nat.mul_mod, h0, ← Nat.mul_mod]
          have hmatch : vecLinComb q (d + 1) (vs.take idxW) csW j.castSucc % q =
              vecLinComb q d (ws.take idxW) csW j % q :=
            hgen (vs.take idxW) (ws.take idxW) csW
              (by simp [ws, List.length_take]; omega)
              (by simp [List.length_take, hcsW_len']; omega)
              (fun t ht => by
                simp only [List.length_take] at ht
                have ht_lt : t < idxW := by omega
                have htp : t < p := by omega
                rw [List.getElem_take, List.getElem_take, hws_get]
                simp only [elimVec, origIdx, htp, ite_true, Nat.mod_mod]
                have hget_eq : ∀ {a b : Nat} (ha : a < vs.length) (hb : b < vs.length), a = b → vs[a]'ha = vs[b]'hb := by
                  rintro a _ ha _ rfl; rfl
                rw [hget_eq _ _ (show (if t < p then t else t + 1) = t by simp [htp]).symm])
          rw [hmatch]
          have hws_idxW : (ws[idxW]'hidxW') j % q = (vs[idxW]'(by omega)) j.castSucc % q := by
            rw [hws_get]
            simp only [elimVec, origIdx, hltP, ite_true, Nat.mod_mod]
            have hget_eq : ∀ {a b : Nat} (ha : a < vs.length) (hb : b < vs.length), a = b → vs[a]'ha = vs[b]'hb := by
              rintro a _ ha _ rfl; rfl
            rw [hget_eq _ _ (show (if idxW < p then idxW else idxW + 1) = idxW by simp [hltP])]
          exact (hcsW_eq j).trans hws_idxW
      · -- Case 2: `p ≤ idxW` ⇒ `targetIdx = idxW + 1 > p`, so `vs[p] ∈ vs.take (idxW + 1)`!
        have hgeP : p ≤ idxW := by omega
        -- Every `k < idxW` gives `elimVec k` which is in `InSpan q (d+1) (vs.take (idxW + 1))`!
        -- Actually even cleaner: lift `csW` directly into explicit coefficients on `vs.take (idxW + 1)`!
        -- Let `u = vs[idxW + 1]`. Notice `elimVec idxW` agrees with `u - coeffP(u) * vs[p]` on `0..d-1`,
        -- AND `(u - coeffP(u) * vs[p]) (last d) ≡ 0 (mod q)`!
        -- Similarly, for every `k < idxW`, `origIdx k < idxW + 1` and `origIdx k ≠ p`:
        --   - if `k < p`, `vs[k]` has `last d ≡ 0 (mod q)`, coeff `csW[k]`
        --   - if `p ≤ k < idxW`, `vs[k+1] - coeffP(vs[k+1]) * vs[p]` has `last d ≡ 0 (mod q)`, coeff `csW[k]`
        -- Collecting all coefficients of `vs[p]` gives ONE coefficient `c_p` at index `p`!
        -- So `u` is a linear combination of `vs.take (idxW + 1)`!
        let pre := vs.take (idxW + 1)
        have hp_mem : vs[p] ∈ pre := by
          have : p < pre.length := by simp [pre, List.length_take]; omega
          have hget : pre[p] = vs[p] := List.getElem_take
          rw [← hget]; exact List.getElem_mem this
        have hmem_orig : ∀ (k : Nat) (hk : k < idxW), vs[origIdx k]'(by unfold origIdx; split <;> omega) ∈ pre := by
          intro k hk
          have hlt : origIdx k < pre.length := by
            simp only [pre, List.length_take, origIdx]; split <;> omega
          have hget : pre[origIdx k]'hlt = vs[origIdx k]'(by unfold origIdx; split <;> omega) := List.getElem_take
          rw [← hget]; exact List.getElem_mem hlt
        -- Define lifted `(d+1)`-dim vector `liftVec k` whose `last d` coord is `0 mod q` and `0..d-1` equals `elimVec k`!
        let liftVec (k : Nat) (hk : k < vs.length - 1) : Fin (d + 1) → Nat :=
          let u := vs[origIdx k]'(by unfold origIdx; split <;> omega)
          if k < p then u
          else vecSub q (d + 1) u (vecScale q (d + 1) (coeffP u) (vs[p]))
        have hlift_last0 : ∀ (k : Nat) (hk : k < vs.length - 1), liftVec k hk (Fin.last d) % q = 0 := by
          intro k hk; unfold liftVec
          by_cases hkp : k < p
          · simp only [hkp, ite_true, origIdx]; exact hbefore k hkp
          · simp only [hkp, ite_false]
            let u := vs[origIdx k]'(by unfold origIdx; split <;> omega)
            change vecSub q (d + 1) u (vecScale q (d + 1) (coeffP u) (vs[p])) (Fin.last d) % q = 0
            simp only [vecSub, vecScale, coeffP, Nat.mod_mod]
            have hprod : ((u (Fin.last d) * invP % q) * (vs[p] (Fin.last d))) % q = u (Fin.last d) % q := by
              rw [mod_mul_left, Nat.mul_assoc, ← mod_mul_right q (u (Fin.last d)), Nat.mul_comm invP,
                  ← mod_mul_left q (vs[p] (Fin.last d)),
                  show (vs[p] (Fin.last d) % q * invP) % q = 1 from hinvP, Nat.mul_one]
            rw [hprod]
            have hlt_u : u (Fin.last d) % q < q := Nat.mod_lt _ hq_pos
            have hmod_add : (u (Fin.last d) + (q - u (Fin.last d) % q)) % q =
                (u (Fin.last d) % q + (q - u (Fin.last d) % q)) % q := (mod_add_left q _ _).symm
            rw [hmod_add, show u (Fin.last d) % q + (q - u (Fin.last d) % q) = q by omega, Nat.mod_self]
        -- Helper: `InSpan q (d+1) pre` is closed under `vecAdd`, `vecScale`, `vecSub`!
        have hpre_add : ∀ {u1 u2}, InSpan q (d + 1) pre u1 → InSpan q (d + 1) pre u2 →
            InSpan q (d + 1) pre (vecAdd q (d + 1) u1 u2) := by
          intro u1 u2 h1 h2
          -- Reuse `inSpan_mono` idea: `vecLinComb q (d+1) [u1, u2] [1, 1]`!
          have hsub2 : ∀ v ∈ [u1, u2], InSpan q (d + 1) pre v := by
            intro v hv; rcases List.mem_cons.mp hv with rfl | hv'
            · exact h1
            · rcases List.mem_cons.mp hv' with rfl | hv''
              · exact h2
              · cases hv''
          -- Direct `zipWith (· + ·)` on `pre`
          obtain ⟨c1, hl1, he1⟩ := h1
          obtain ⟨c2, hl2, he2⟩ := h2
          refine ⟨List.zipWith (· + ·) c1 c2, by simp [hl1, hl2], fun i => ?_⟩
          have hzip : ∀ (L : List (Fin (d + 1) → Nat)) (a b : List Nat), a.length = L.length → b.length = L.length →
              vecLinComb q (d + 1) L (List.zipWith (· + ·) a b) i % q =
              (vecLinComb q (d + 1) L a i + vecLinComb q (d + 1) L b i) % q := by
            intro L; induction L with
            | nil =>
              intro a b ha hb
              cases a with
              | nil => cases b with | nil => rfl | cons _ _ => simp at hb
              | cons _ _ => simp at ha
            | cons x xs ihL =>
              intro a b ha hb
              cases a with | nil => simp at ha | cons ca as =>
              cases b with | nil => simp at hb | cons cb bs =>
              simp only [List.length_cons] at ha hb
              simp only [List.zipWith_cons_cons, vecLinComb, vecAdd, vecScale]
              have hrec := ihL as bs (by omega) (by omega)
              rw [Nat.mod_mod, mod_add_left, ← mod_add_right q ((ca + cb) * x i), hrec, mod_add_right]
              rw [mod_add_left q (ca * x i), mod_add_left q (cb * x i), mod_add_left, mod_add_right]
              congr 1; rw [Nat.add_mul]; omega
          rw [hzip pre c1 c2 hl1 hl2, Nat.add_mod, he1 i, he2 i, ← Nat.add_mod]
          simp only [vecAdd, Nat.mod_mod]
        have hpre_scale : ∀ (c : Nat) {u}, InSpan q (d + 1) pre u →
            InSpan q (d + 1) pre (vecScale q (d + 1) c u) := by
          intro c u ⟨cs, hl, he⟩
          refine ⟨cs.map (c * ·), by simp [hl], fun i => ?_⟩
          have hmap : ∀ (L : List (Fin (d + 1) → Nat)) (a : List Nat), a.length = L.length →
              vecLinComb q (d + 1) L (a.map (c * ·)) i % q = (c * vecLinComb q (d + 1) L a i) % q := by
            intro L; induction L with
            | nil =>
              intro a ha; cases a with | nil => rfl | cons _ _ => simp at ha
            | cons x xs ihL =>
              intro a ha; cases a with | nil => simp at ha | cons ca as =>
              simp only [List.length_cons] at ha
              simp only [List.map_cons, vecLinComb, vecAdd, vecScale]
              have hrec := ihL as (by omega)
              rw [Nat.mod_mod, mod_add_left, ← mod_add_right q (c * ca * x i), hrec, mod_add_right]
              rw [mod_add_left q (ca * x i), mod_mul_right, Nat.mul_add, ← Nat.mul_assoc]
          rw [hmap pre cs hl, Nat.mul_mod, he i, ← Nat.mul_mod]
          simp only [vecScale, Nat.mod_mod]
        have hpre_sub : ∀ {u1 u2}, InSpan q (d + 1) pre u1 → InSpan q (d + 1) pre u2 →
            InSpan q (d + 1) pre (vecSub q (d + 1) u1 u2) := by
          intro u1 u2 h1 h2
          -- `u1 - u2 ≡ u1 + (q - 1) * u2 (mod q)`!
          have hmod_sub : ∀ i, vecSub q (d + 1) u1 u2 i % q =
              vecAdd q (d + 1) u1 (vecScale q (d + 1) (q - 1) u2) i % q := by
            intro i; simp only [vecSub, vecAdd, vecScale, Nat.mod_mod]
            rw [Nat.add_mod, Nat.add_mod (u1 i), Nat.mod_mod]
            congr 1; congr 1
            have hlt := Nat.mod_lt (u2 i) hq_pos
            have h1' : ((q - 1) * (u2 i % q)) % q = (q - u2 i % q) % q := by
              have hmul : (q - 1) * (u2 i % q) + u2 i % q = q * (u2 i % q) := by
                have hq1 : (q - 1) + 1 = q := by omega
                calc (q - 1) * (u2 i % q) + u2 i % q
                    = (q - 1) * (u2 i % q) + 1 * (u2 i % q) := by rw [Nat.one_mul]
                  _ = ((q - 1) + 1) * (u2 i % q) := (Nat.add_mul ..).symm
                  _ = q * (u2 i % q) := by rw [hq1]
              by_cases hu0 : u2 i % q = 0
              · rw [hu0, Nat.mul_zero, Nat.sub_zero, Nat.mod_self, Nat.zero_mod]
              · have hsplit : (q - 1) * (u2 i % q) = (q - u2 i % q) + q * (u2 i % q - 1) := by
                  have hsub1 : q * (u2 i % q - 1) + q = q * (u2 i % q) := by
                    rw [← Nat.mul_succ]; congr 1; omega
                  omega
                rw [hsplit, Nat.add_mul_mod_self_left]
            rw [Nat.mul_mod, mod_mul_left, h1']
          obtain ⟨cs, hl, he⟩ := hpre_add h1 (hpre_scale (q - 1) h2)
          exact ⟨cs, hl, fun i => (he i).trans (hmod_sub i).symm⟩
        -- Therefore EVERY `liftVec k` (`k < idxW`) lies in `InSpan q (d+1) pre`!
        have hlift_in_pre : ∀ (k : Nat) (hk : k < idxW), InSpan q (d + 1) pre (liftVec k (by omega)) := by
          intro k hk; unfold liftVec
          by_cases hkp : k < p
          · simp only [hkp, ite_true]; exact inSpan_mem q (d + 1) (hmem_orig k hk)
          · simp only [hkp, ite_false]
            exact hpre_sub (inSpan_mem q (d + 1) (hmem_orig k hk))
              (hpre_scale _ (inSpan_mem q (d + 1) hp_mem))
        -- Hence `vecLinComb q (d+1) liftList csW` lies in `InSpan q (d+1) pre`!
        let liftList : List (Fin (d + 1) → Nat) :=
          (List.finRange idxW).map (fun k => liftVec k.val (by omega))
        have hcomb_pre : InSpan q (d + 1) pre (vecLinComb q (d + 1) liftList csW) := by
          have hall : ∀ v ∈ liftList, InSpan q (d + 1) pre v := by
            intro v hv; simp only [liftList, List.mem_map, List.mem_finRange, true_and] at hv
            obtain ⟨k, rfl⟩ := hv; exact hlift_in_pre k.val k.isLt
          have hgen : ∀ (L : List (Fin (d + 1) → Nat)) (a : List Nat),
              (∀ v ∈ L, InSpan q (d + 1) pre v) → InSpan q (d + 1) pre (vecLinComb q (d + 1) L a) := by
            intro L; induction L with
            | nil => intro a _; cases a <;> exact inSpan_zero q (d + 1) pre
            | cons x xs ihL =>
              intro a hL; cases a with
              | nil => exact inSpan_zero q (d + 1) pre
              | cons ca as =>
                exact hpre_add (hpre_scale ca (hL x (List.mem_cons_self ..)))
                  (ihL as (fun y hy => hL y (List.mem_cons_of_mem x hy)))
          exact hgen liftList csW hall
        -- And `vecLinComb q (d+1) liftList csW` equals `liftVec idxW` mod `q` on ALL `d + 1` coordinates!
        have hcomb_eq_lift : ∀ i : Fin (d + 1),
            vecLinComb q (d + 1) liftList csW i % q = liftVec idxW hidxW i % q := by
          intro i
          by_cases hlast : i = Fin.last d
          · subst hlast
            have hzero_comb : ∀ (L : List (Fin (d + 1) → Nat)) (a : List Nat),
                (∀ u ∈ L, u (Fin.last d) % q = 0) → vecLinComb q (d + 1) L a (Fin.last d) % q = 0 := by
              intro L; induction L with
              | nil => intro a _; cases a <;> simp [vecLinComb, vecZero]
              | cons x xs ihL =>
                intro a hL; cases a with | nil => simp [vecLinComb, vecZero] | cons ca as =>
                simp only [vecLinComb, vecAdd, vecScale]
                have hx := hL x (List.mem_cons_self ..)
                have hxs := ihL as (fun y hy => hL y (List.mem_cons_of_mem x hy))
                rw [Nat.mod_mod, Nat.add_mod, Nat.mod_mod, hxs, Nat.mul_mod, hx, Nat.mul_zero, Nat.zero_mod]
                simp
            rw [hzero_comb liftList csW (fun u hu => by
              simp only [liftList, List.mem_map, List.mem_finRange, true_and] at hu
              obtain ⟨k, rfl⟩ := hu; exact hlift_last0 k.val (by omega)), hlift_last0 idxW hidxW]
          · let j : Fin d := ⟨i.val, by have := i.isLt; have : i.val ≠ d := fun h => hlast (Fin.ext h); omega⟩
            have hij : j.castSucc = i := Fin.ext rfl
            rw [← hij]
            have hgen : ∀ (L1 : List (Fin (d + 1) → Nat)) (L2 : List (Fin d → Nat)) (cs : List Nat)
                (h12 : L1.length = L2.length), cs.length = L1.length →
                (∀ t (ht : t < L1.length), (L1[t]) j.castSucc % q = (L2[t]'(h12 ▸ ht)) j % q) →
                vecLinComb q (d + 1) L1 cs j.castSucc % q = vecLinComb q d L2 cs j % q := by
              intro L1; induction L1 with
              | nil =>
                intro L2 cs h1 h2 _
                cases L2 with
                | nil => cases cs with | nil => rfl | cons _ _ => simp at h2
                | cons _ _ => simp at h1
              | cons x xs ihL =>
                intro L2 cs h1 h2 hagree
                cases L2 with | nil => simp at h1 | cons y ys =>
                cases cs with | nil => simp at h2 | cons c cs' =>
                simp only [List.length_cons] at h1 h2
                simp only [vecLinComb, vecAdd, vecScale]
                have h0 := hagree 0 (Nat.zero_lt_succ _)
                simp only [List.getElem_cons_zero] at h0
                have hrest := ihL ys cs' (by omega) (by omega) (fun t ht => by
                  have := hagree (t + 1) (Nat.succ_lt_succ ht); simpa using this)
                rw [Nat.mod_mod, Nat.mod_mod, Nat.add_mod, Nat.add_mod (c * y j % q),
                    Nat.mod_mod, Nat.mod_mod, hrest, Nat.mul_mod, h0, ← Nat.mul_mod]
            have hlift_get : ∀ (k : Nat) (hk : k < liftList.length),
                liftList[k]'hk = liftVec k (by simp [liftList] at hk; omega) := by
              intro k hk
              simp only [liftList, List.getElem_map]
              have hfk : (List.finRange idxW)[k]'(by simpa [liftList] using hk) =
                  ⟨k, by simpa [liftList] using hk⟩ := Fin.ext (by simp)
              rw [hfk]
            have hmatch := hgen liftList (ws.take idxW) csW
              (by simp [liftList, ws, List.length_take]; omega)
              (by simp [liftList]; exact hcsW_len')
              (fun t ht => by
                rw [hlift_get, List.getElem_take, hws_get]
                simp only [liftVec, elimVec]
                by_cases htp : t < p <;> simp [htp])
            rw [hmatch]
            have hws_idxW : (ws[idxW]'hidxW') j % q = liftVec idxW hidxW j.castSucc % q := by
              rw [hws_get]
              simp only [elimVec, liftVec, hltP, ite_false, Nat.mod_mod]
            exact (hcsW_eq j).trans hws_idxW
        -- Now recover `vs[idxW + 1] = liftVec idxW + coeffP(vs[idxW + 1]) * vs[p]` (mod q)!
        have hlift_idx_pre : InSpan q (d + 1) pre (liftVec idxW hidxW) := by
          obtain ⟨cs, hl, he⟩ := hcomb_pre
          exact ⟨cs, hl, fun i => (he i).trans (hcomb_eq_lift i)⟩
        have hrec_u : InSpan q (d + 1) pre (vs[idxW + 1]'(by omega)) := by
          have hsum := hpre_add hlift_idx_pre
            (hpre_scale (coeffP (vs[idxW + 1]'(by omega))) (inSpan_mem q (d + 1) hp_mem))
          obtain ⟨cs, hl, he⟩ := hsum
          refine ⟨cs, hl, fun i => (he i).trans ?_⟩
          simp only [vecAdd, liftVec, hltP, ite_false, origIdx, vecSub, vecScale, Nat.mod_mod]
          let u := vs[idxW + 1]'(by omega)
          let c := coeffP u
          let x := (c * vs[p] i) % q
          have hx_lt : x < q := Nat.mod_lt _ hq_pos
          have h1 : ((u i + (q - x)) % q + x) % q = (u i + (q - x) + x) % q := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have h2 : u i + (q - x) + x = u i + q := by omega
          change ((u i + (q - x)) % q + x) % q = u i % q
          rw [h1, h2, Nat.add_mod_right]
        exact ⟨idxW + 1, by omega, hrec_u⟩

/-! ## Section 3. 15-Line Surjective Linear Map Fiber Uniformity Lemma -/

/-- All tuples in `(Fin q)^m` represented as lists of length `m` with entries `< q`. -/
def tuplesMod (q : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | m + 1 => (List.range q).flatMap (fun a => (tuplesMod q m).map (a :: ·))

theorem tuplesMod_length (q m : Nat) : (tuplesMod q m).length = q ^ m := by
  induction m with
  | zero => simp [tuplesMod]
  | succ m ih =>
    simp only [tuplesMod, List.length_flatMap]
    have hconst : ∀ (L : List Nat) (k : Nat), (L.map (fun _ => k)).sum = L.length * k := by
      intro L k; induction L with
      | nil => simp
      | cons _ xs ihL => simp only [List.map_cons, List.sum_cons, ihL, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
    have hmap : (List.range q).map (fun a => ((tuplesMod q m).map (a :: ·)).length) =
        (List.range q).map (fun _ => q ^ m) := by
      apply List.map_congr_left; intro _ _; simp [ih]
    rw [hmap, hconst, List.length_range, Nat.pow_succ, Nat.mul_comm]

theorem mem_tuplesMod_iff {q m : Nat} {cs : List Nat} :
    cs ∈ tuplesMod q m ↔ cs.length = m ∧ ∀ x ∈ cs, x < q := by
  induction m generalizing cs with
  | zero =>
    simp only [tuplesMod, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨rfl, fun _ h => by cases h⟩
    · rintro ⟨h, _⟩; cases cs with | nil => rfl | cons _ _ => simp at h
  | succ m ih =>
    simp only [tuplesMod, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨a, ha, rest, hrest, rfl⟩
      obtain ⟨hlen, hlt⟩ := ih.mp hrest
      refine ⟨by simp [hlen], fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | h'
      · exact ha
      · exact hlt x h'
    · rintro ⟨hlen, hlt⟩
      cases cs with
      | nil => simp at hlen
      | cons a rest =>
        simp only [List.length_cons] at hlen
        exact ⟨a, hlt a (List.mem_cons_self ..), rest,
          ih.mpr ⟨by omega, fun x hx => hlt x (List.mem_cons_of_mem a hx)⟩, rfl⟩

/-- Bijection shift lemma on `List.range q`: shifting mod `q` preserves `sumR`. -/
theorem sumR_range_mod_shift {q : Nat} (hq : 0 < q) (s : Nat) (f : Nat → R) :
    sumR (List.range q) (fun a => f ((a + s) % q)) = sumR (List.range q) (fun a => f (a % q)) := by
  let s' := s % q
  have hs'_lt : s' < q := Nat.mod_lt s hq
  have hmod_s : ∀ a, (a + s) % q = (a + s') % q := fun a => by
    unfold s'; exact (mod_add_right q a s).symm
  rw [sumR_congr (fun a _ => by rw [hmod_s a])]
  have hsplit : ∀ a b : Nat, List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
    intro a b; induction b with
    | zero => simp
    | succ b ihb =>
      rw [← Nat.add_assoc, List.range_succ, ihb, List.range_succ, List.map_append, List.map_singleton,
          List.append_assoc]
  have hq1 : (q - s') + s' = q := by omega
  have hq2 : s' + (q - s') = q := by omega
  have hsum_map : ∀ {α β : Type} (L : List α) (g : α → β) (h : β → R),
      sumR (L.map g) h = sumR L (fun x => h (g x)) := by
    intro _ _ L g h; induction L with | nil => rfl | cons x xs ih => simp [sumR, ih]
  have hrange1 : List.range q = List.range (q - s') ++ (List.range s').map ((q - s') + ·) := by
    conv => lhs; rw [← hq1]
    exact hsplit (q - s') s'
  have hrange2 : List.range q = List.range s' ++ (List.range (q - s')).map (s' + ·) := by
    conv => lhs; rw [← hq2]
    exact hsplit s' (q - s')
  have hLHS : sumR (List.range q) (fun a => f ((a + s') % q)) =
      sumR (List.range (q - s')) (fun a => f ((a + s') % q)) +
      sumR (List.range s') (fun a => f ((q - s' + a + s') % q)) := by
    rw [hrange1, sumR_append, hsum_map]
  have hRHS : sumR (List.range q) (fun a => f (a % q)) =
      sumR (List.range (q - s')) (fun a => f ((s' + a) % q)) +
      sumR (List.range s') (fun a => f (a % q)) := by
    rw [hrange2, sumR_append, hsum_map, R.add_comm]
  rw [hLHS, hRHS]
  congr 1
  · apply sumR_congr; intro a _; rw [Nat.add_comm a s']
  · apply sumR_congr; intro a _
    have h1 : (q - s' + a + s') % q = (a + q) % q := by congr 1; omega
    rw [h1, Nat.add_mod_right]

/-- Dropping a redundant generator `v ∈ InSpan q d vs` multiplies the tuple sum by `q`! -/
theorem sumR_tuplesMod_drop_dep {q d : Nat} (hq : 0 < q) (v : Fin d → Nat)
    (vs : List (Fin d → Nat)) (hdep : InSpan q d vs v)
    (ω : Fin d → Nat) (g : (Fin d → Nat) → R)
    (hg_mod : ∀ u1 u2 : Fin d → Nat, (∀ i, u1 i % q = u2 i % q) → g u1 = g u2) :
    sumR (tuplesMod q (vs.length + 1)) (fun cs => g (vecAdd q d ω (vecLinComb q d (v :: vs) cs))) =
      R.ofNat q * sumR (tuplesMod q vs.length) (fun cs => g (vecAdd q d ω (vecLinComb q d vs cs))) := by
  obtain ⟨ds, hds_len, hds_eq⟩ := hdep
  have hflat : ∀ {α β : Type} (L : List α) (f : α → List β) (h : β → R),
      sumR (L.flatMap f) h = sumR L (fun a => sumR (f a) h) := by
    intro _ _ L f h; induction L with | nil => rfl | cons x xs ih => simp [sumR, sumR_append, ih]
  have hmap : ∀ {α β : Type} (L : List α) (f : α → β) (h : β → R),
      sumR (L.map f) h = sumR L (fun a => h (f a)) := by
    intro _ _ L f h; induction L with | nil => rfl | cons x xs ih => simp [sumR, ih]
  change sumR ((List.range q).flatMap (fun a => (tuplesMod q vs.length).map (a :: ·))) _ = _
  rw [hflat]
  -- For each fixed `a ∈ List.range q`, shifting `cs ↦ cs + a * ds (mod q)` is a bijection on `tuplesMod q vs.length`!
  have hshift_tuple : ∀ (L : List (Fin d → Nat)) (cs0 : List Nat) (w0 : Fin d → Nat),
      cs0.length = L.length →
      sumR (tuplesMod q L.length) (fun cs => g (vecAdd q d w0 (vecLinComb q d L (List.zipWith (fun x y => (x + y) % q) cs cs0)))) =
      sumR (tuplesMod q L.length) (fun cs => g (vecAdd q d w0 (vecLinComb q d L cs))) := by
    intro L; induction L with
    | nil =>
      intro cs0 w0 h0; cases cs0 with
      | nil => rfl
      | cons _ _ => simp at h0
    | cons u us ihL =>
      intro cs0 w0 h0; cases cs0 with
      | nil => simp at h0
      | cons c0 cs0' =>
        simp only [List.length_cons] at h0
        change sumR ((List.range q).flatMap (fun x => (tuplesMod q us.length).map (x :: ·))) _ =
               sumR ((List.range q).flatMap (fun x => (tuplesMod q us.length).map (x :: ·))) _
        rw [hflat, hflat]
        have hstep1 : ∀ x ∈ List.range q,
            sumR ((tuplesMod q us.length).map (x :: ·))
              (fun cs => g (vecAdd q d w0 (vecLinComb q d (u :: us) (List.zipWith (fun a b => (a + b) % q) cs (c0 :: cs0'))))) =
            sumR (tuplesMod q us.length)
              (fun rest => g (vecAdd q d (vecAdd q d w0 (vecScale q d ((x + c0) % q) u)) (vecLinComb q d us rest))) := by
          intro x _
          rw [hmap]
          have hre : ∀ rest ∈ tuplesMod q us.length,
              g (vecAdd q d w0 (vecLinComb q d (u :: us) (List.zipWith (fun a b => (a + b) % q) (x :: rest) (c0 :: cs0')))) =
              g (vecAdd q d (vecAdd q d w0 (vecScale q d ((x + c0) % q) u))
                (vecLinComb q d us (List.zipWith (fun a b => (a + b) % q) rest cs0'))) := by
            intro rest _; apply hg_mod; intro i
            simp only [List.zipWith_cons_cons, vecLinComb, vecAdd, vecScale, Nat.mod_mod]
            rw [mod_add_right, mod_add_left, Nat.add_assoc]
          rw [sumR_congr hre]
          exact ihL cs0' (vecAdd q d w0 (vecScale q d ((x + c0) % q) u)) (by omega)
        rw [sumR_congr hstep1]
        have hshift_x := sumR_range_mod_shift hq c0 (fun y =>
          sumR (tuplesMod q us.length) (fun rest => g (vecAdd q d (vecAdd q d w0 (vecScale q d y u)) (vecLinComb q d us rest))))
        rw [hshift_x]
        apply sumR_congr; intro x _
        rw [hmap]
        apply sumR_congr; intro rest _; apply hg_mod; intro i
        simp only [vecLinComb, vecAdd, vecScale, Nat.mod_mod]
        rw [mod_add_left, mod_add_right, mod_mul_left, Nat.add_assoc]
  have hinner : ∀ a ∈ List.range q,
      sumR ((tuplesMod q vs.length).map (a :: ·)) (fun cs => g (vecAdd q d ω (vecLinComb q d (v :: vs) cs))) =
      sumR (tuplesMod q vs.length) (fun cs => g (vecAdd q d ω (vecLinComb q d vs cs))) := by
    intro a _
    rw [hmap]
    let cs0 := ds.map (fun c => (a * c) % q)
    have hcs0_len : cs0.length = vs.length := by simp [cs0, hds_len]
    have hsame : ∀ rest ∈ tuplesMod q vs.length,
        g (vecAdd q d ω (vecLinComb q d (v :: vs) (a :: rest))) =
        g (vecAdd q d ω (vecLinComb q d vs (List.zipWith (fun x y => (x + y) % q) rest cs0))) := by
      intro rest hrest
      have hrest_len : rest.length = vs.length := (mem_tuplesMod_iff.mp hrest).1
      apply hg_mod; intro i
      have hzip_comb : ∀ (L : List (Fin d → Nat)) (r1 r2 : List Nat), r1.length = L.length → r2.length = L.length →
          vecLinComb q d L (List.zipWith (fun x y => (x + y) % q) r1 r2) i % q =
          (vecLinComb q d L r1 i + vecLinComb q d L r2 i) % q := by
        intro L; induction L with
        | nil => intro r1 r2 h1 h2; cases r1 <;> cases r2 <;> simp_all [vecLinComb, vecZero]
        | cons x xs ihL =>
          intro r1 r2 h1 h2
          cases r1 with | nil => simp at h1 | cons c1 t1 =>
          cases r2 with | nil => simp at h2 | cons c2 t2 =>
          simp only [List.length_cons] at h1 h2
          simp only [List.zipWith_cons_cons, vecLinComb, vecAdd, vecScale]
          have hrec := ihL t1 t2 (by omega) (by omega)
          rw [Nat.mod_mod, mod_add_left, ← mod_add_left q ((c1 + c2) % q * x i), mod_mul_left,
              mod_add_left, ← mod_add_right q ((c1 + c2) * x i), hrec, mod_add_right,
              mod_add_left q (c1 * x i), mod_add_left q (c2 * x i), mod_add_left, mod_add_right]
          congr 1; rw [Nat.add_mul]; omega
      have hscale_comb : ∀ (L : List (Fin d → Nat)) (r : List Nat), r.length = L.length →
          vecLinComb q d L (r.map (fun c => (a * c) % q)) i % q = (a * vecLinComb q d L r i) % q := by
        intro L; induction L with
        | nil => intro r hr; cases r <;> simp_all [vecLinComb, vecZero]
        | cons x xs ihL =>
          intro r hr; cases r with | nil => simp at hr | cons c t =>
          simp only [List.length_cons] at hr
          simp only [List.map_cons, vecLinComb, vecAdd, vecScale]
          have hrec := ihL t (by omega)
          rw [Nat.mod_mod, mod_add_left, ← mod_add_left q (a * c % q * x i), mod_mul_left,
              mod_add_left, ← mod_add_right q (a * c * x i), hrec, mod_add_right,
              mod_add_left q (c * x i), mod_mul_right, Nat.mul_add, ← Nat.mul_assoc]
      simp only [vecLinComb, vecAdd, vecScale, Nat.mod_mod]
      rw [← mod_add_right q (ω i) (vecLinComb q d vs _ i), hzip_comb vs rest cs0 hrest_len hcs0_len,
          mod_add_right, ← mod_add_right q (vecLinComb q d vs rest i) (vecLinComb q d vs cs0 i),
          hscale_comb vs ds hds_len, ← mod_mul_right q a (vecLinComb q d vs ds i), hds_eq i,
          mod_mul_right, mod_add_right, Nat.add_comm (vecLinComb q d vs rest i)]
    rw [sumR_congr hsame]
    exact hshift_tuple vs cs0 ω hcs0_len
  rw [sumR_congr hinner]
  have hconst : ∀ (M : Nat) (x : R), sumR (List.range M) (fun _ => x) = R.ofNat M * x := by
    intro M x; induction M with
    | zero => simp [sumR, R.ofNat, R.ofRat_zero, R.zero_mul]
    | succ m ihm =>
      rw [List.range_succ, sumR_append, ihm]; simp only [sumR, R.add_zero]
      unfold R.ofNat
      have h1 : ((m + 1 : Nat) : Rat) = (m : Rat) + 1 := by rw [Rat.natCast_add]; rfl
      rw [h1, R.ofRat_add, R.add_mul, R.ofRat_one, R.one_mul]
  exact hconst q _

/-! ## Section 4. Whitney Broken-Circuit / Linear-Dependence Cancellation (Lemma 4) -/

/-- Check if `w` is orthogonal to `z` mod `q`: `vecDot q d w z = 0`. -/
def eqZero (q d : Nat) (w z : Fin d → Nat) : Bool :=
  decide (vecDot q d w z = 0)

theorem vecDot_mod (q d : Nat) (w z : Fin d → Nat) :
    (∀ i, w i % q = 0) → vecDot q d w z = 0 := by
  intro hw
  unfold vecDot
  have hgen : ∀ (L : List (Fin d)) (acc : Nat), acc = 0 →
      L.foldl (fun acc i => (acc + w i * z i) % q) acc = 0 := by
    intro L; induction L with
    | nil => intro acc ha; exact ha
    | cons i is ih =>
      intro acc ha; subst ha
      simp only [List.foldl_cons, Nat.zero_add]
      apply ih
      rw [Nat.mul_mod, hw i, Nat.zero_mul, Nat.zero_mod]
  exact hgen _ 0 rfl

theorem vecDot_linComb_zero {q d : Nat} (vs : List (Fin d → Nat)) (cs : List Nat) (z : Fin d → Nat)
    (hzero : ∀ v ∈ vs, vecDot q d v z = 0) :
    vecDot q d (vecLinComb q d vs cs) z = 0 := by
  have hfold_add : ∀ (L : List (Fin d)) (u1 u2 : Fin d → Nat) (a1 a2 : Nat),
      L.foldl (fun acc i => (acc + (u1 i + u2 i) % q * z i) % q) ((a1 + a2) % q) =
      (L.foldl (fun acc i => (acc + u1 i * z i) % q) a1 +
       L.foldl (fun acc i => (acc + u2 i * z i) % q) a2) % q := by
    intro L; induction L with
    | nil => intro _ _ _ _; rfl
    | cons i is ih =>
      intro u1 u2 a1 a2
      simp only [List.foldl_cons]
      have hstep : ((a1 + a2) % q + (u1 i + u2 i) % q * z i) % q =
          (((a1 + u1 i * z i) % q) + ((a2 + u2 i * z i) % q)) % q := by
        rw [Nat.add_mod ((a1 + u1 i * z i) % q), Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [Nat.add_mod ((a1 + a2) % q), Nat.mod_mod, Nat.mul_mod ((u1 i + u2 i) % q), Nat.mod_mod,
            ← Nat.mul_mod, ← Nat.add_mod, Nat.add_mul]
        congr 1; omega
      rw [hstep]; exact ih u1 u2 _ _
  have hfold_scale : ∀ (L : List (Fin d)) (c : Nat) (u : Fin d → Nat) (a : Nat),
      L.foldl (fun acc i => (acc + (c * u i) % q * z i) % q) ((c * a) % q) =
      (c * L.foldl (fun acc i => (acc + u i * z i) % q) a) % q := by
    intro L; induction L with
    | nil => intro _ _ _; rfl
    | cons i is ih =>
      intro c u a
      simp only [List.foldl_cons]
      have hstep : ((c * a) % q + (c * u i) % q * z i) % q = (c * ((a + u i * z i) % q)) % q := by
        rw [Nat.mul_mod c ((a + u i * z i) % q), Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add,
            Nat.add_mod ((c * a) % q), Nat.mod_mod, Nat.mul_mod ((c * u i) % q), Nat.mod_mod,
            ← Nat.mul_mod, ← Nat.add_mod, Nat.mul_assoc]
      rw [hstep]; exact ih c u _
  induction vs generalizing cs with
  | nil => exact vecDot_mod q d _ z (fun _ => Nat.zero_mod q)
  | cons v vs ih =>
    cases cs with
    | nil => exact vecDot_mod q d _ z (fun _ => Nat.zero_mod q)
    | cons c cs' =>
      simp only [vecLinComb]
      unfold vecDot vecAdd vecScale
      have h0 : (0 : Nat) = (0 + 0) % q := (Nat.zero_mod q).symm
      have h1 : (0 : Nat) = (c * 0) % q := by rw [Nat.mul_zero, Nat.zero_mod]
      rw [h0, hfold_add]
      have hv0 : vecDot q d v z = 0 := hzero v (List.mem_cons_self ..)
      have hvs0 : vecDot q d (vecLinComb q d vs cs') z = 0 :=
        ih cs' (fun u hu => hzero u (List.mem_cons_of_mem v hu))
      have hsc : (List.finRange d).foldl (fun acc i => (acc + (c * v i) % q * z i) % q) 0 = 0 := by
        rw [h1, hfold_scale]; unfold vecDot at hv0; rw [hv0, Nat.mul_zero, Nat.zero_mod]
      rw [hsc]; unfold vecDot at hvs0; rw [hvs0, Nat.add_zero, Nat.zero_mod]

theorem vecDot_eq_zero_of_inSpan {q d : Nat} {vs : List (Fin d → Nat)} {w z : Fin d → Nat}
    (hspan : InSpan q d vs w) (hzero : ∀ v ∈ vs, vecDot q d v z = 0) :
    vecDot q d w z = 0 := by
  obtain ⟨cs, _, hcomb⟩ := hspan
  have h1 := vecDot_linComb_zero vs cs z hzero
  have hcongr : ∀ (L : List (Fin d)) (u1 u2 : Fin d → Nat) (a : Nat),
      (∀ i, u1 i % q = u2 i % q) →
      L.foldl (fun acc i => (acc + u1 i * z i) % q) a =
      L.foldl (fun acc i => (acc + u2 i * z i) % q) a := by
    intro L; induction L with
    | nil => intro _ _ _ _; rfl
    | cons i is ih =>
      intro u1 u2 a heq; simp only [List.foldl_cons]
      have hstep : (a + u1 i * z i) % q = (a + u2 i * z i) % q := by
        rw [Nat.add_mod, Nat.mul_mod, heq i, ← Nat.mul_mod, ← Nat.add_mod]
      rw [hstep]; exact ih u1 u2 _ heq
  unfold vecDot at h1 ⊢
  rw [← hcongr _ _ _ 0 hcomb]; exact h1

/-- All subsets of `List.range B` of indices, represented as sorted lists `S ⊆ [0..B)`. -/
def allSublists (B : Nat) : List (List Nat) :=
  let rec go : Nat → List (List Nat)
    | 0 => [[]]
    | n + 1 =>
      let prev := go n
      prev ++ prev.map (fun s => s ++ [n])
  go B

/-- Product of equation indicators `∏_{i ∈ S} 1_{eqs[i] · z = 0}` over `R`. -/
def prodEqInd (q d : Nat) (eqs : List (Fin d → Nat)) (S : List Nat) (z : Fin d → Nat) : R :=
  if S.all (fun i => match eqs[i]? with | some w => eqZero q d w z | none => false) then 1 else 0

/-- Inclusion-exclusion identity for union of equation zero-sets. -/
theorem incl_excl_eqs (q d : Nat) (eqs : List (Fin d → Nat)) (z : Fin d → Nat) :
    (if eqs.any (fun w => eqZero q d w z) then (1 : R) else 0) =
      sumR ((allSublists eqs.length).filter (fun S => !S.isEmpty))
        (fun S => (if S.length % 2 = 1 then (1 : R) else -1) * prodEqInd q d eqs S z) := by
  -- Prove equivalent product form:
  -- `∑_{S ∈ allSublists n} (-1)^|S| * prodEqInd S z = ∏_{i < n} (1 - 1_{eqs[i]·z = 0})`!
  have hprod_id : ∀ (n : Nat), n ≤ eqs.length →
      sumR (allSublists n) (fun S => (if S.length % 2 = 0 then (1 : R) else -1) * prodEqInd q d eqs S z) =
      if (eqs.take n).any (fun w => eqZero q d w z) then 0 else 1 := by
    intro n; induction n with
    | zero =>
      intro _
      simp only [allSublists, allSublists.go, List.take_zero, List.any_nil, Bool.false_eq_true,
        ite_false, sumR, List.length_nil, Nat.zero_mod, ite_true, prodEqInd, List.all_nil,
        R.one_mul, R.add_zero]
    | succ n ih =>
      intro hle
      have hmap : ∀ {α β : Type} (L : List α) (f : α → β) (h : β → R),
          sumR (L.map f) h = sumR L (fun a => h (f a)) := by
        intro _ _ L f h; induction L with | nil => rfl | cons x xs ihL => simp [sumR, ihL]
      change sumR (allSublists n ++ (allSublists n).map (fun s => s ++ [n])) _ = _
      rw [sumR_append, hmap]
      have hget : eqs[n]? = some (eqs[n]'(by omega)) := List.getElem?_eq_getElem (by omega)
      have htake : eqs.take (n + 1) = eqs.take n ++ [eqs[n]'(by omega)] := List.take_succ_eq_append_getElem (by omega)
      rw [htake, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
      by_cases hzn : eqZero q d (eqs[n]'(by omega)) z = true
      · -- Then appending `n` flips the sign and keeps `prodEqInd` identical ⇒ sum cancels to `0`!
        have hflip : sumR (allSublists n) (fun s =>
            (if (s ++ [n]).length % 2 = 0 then (1 : R) else -1) * prodEqInd q d eqs (s ++ [n]) z) =
            -(sumR (allSublists n) (fun s =>
            (if s.length % 2 = 0 then (1 : R) else -1) * prodEqInd q d eqs s z)) := by
          have hneg_sum : ∀ (L : List (List Nat)) (f : List Nat → R), -(sumR L f) = sumR L (fun s => -(f s)) := by
            intro L f; induction L with
            | nil => exact R.neg_zero
            | cons x xs ihL => simp only [sumR, R.neg_add, ihL]
          rw [hneg_sum]
          apply sumR_congr; intro s _
          have hlen : (s ++ [n]).length = s.length + 1 := by simp
          have hind : prodEqInd q d eqs (s ++ [n]) z = prodEqInd q d eqs s z := by
            unfold prodEqInd
            simp only [List.all_append, List.all_cons, List.all_nil, hget, hzn, Bool.and_true]
          rw [hlen, hind]
          by_cases hev : s.length % 2 = 0
          · have hodd : ¬ (s.length + 1) % 2 = 0 := by omega
            simp only [hev, hodd, ite_true, ite_false, R.one_mul, R.neg_mul]
          · have hev' : (s.length + 1) % 2 = 0 := by omega
            simp only [hev, hev', ite_true, ite_false, R.one_mul, R.neg_mul, R.neg_neg]
        rw [hflip, R.add_neg_cancel, hzn, Bool.or_true]; rfl
      · -- Then appending `n` gives `prodEqInd = 0`!
        have hznf : eqZero q d (eqs[n]'(by omega)) z = false := Bool.eq_false_iff.mpr hzn
        have hzero_add : sumR (allSublists n) (fun s =>
            (if (s ++ [n]).length % 2 = 0 then (1 : R) else -1) * prodEqInd q d eqs (s ++ [n]) z) = 0 := by
          have hz : ∀ (L : List (List Nat)) (f : List Nat → R), (∀ s ∈ L, f s = 0) → sumR L f = 0 := by
            intro L f hf; induction L with
            | nil => rfl
            | cons x xs ihL =>
              simp only [sumR, hf x (List.mem_cons_self ..), ihL (fun y hy => hf y (List.mem_cons_of_mem x hy)), R.add_zero]
          apply hz; intro s _
          have hind : prodEqInd q d eqs (s ++ [n]) z = 0 := by
            unfold prodEqInd
            have hall : (s ++ [n]).all (fun i => match eqs[i]? with | some w => eqZero q d w z | none => false) = false := by
              simp only [List.all_append, List.all_cons, List.all_nil, hget, hznf, Bool.false_and, Bool.and_false]
            simp [hall]
          rw [hind, R.mul_zero]
        rw [hzero_add, R.add_zero, ih (by omega), hznf, Bool.or_false]
  -- Extract the `S = []` term from `hprod_id eqs.length`!
  have hfull := hprod_id eqs.length (Nat.le_refl _)
  rw [List.take_length] at hfull
  have hsplit_empty : ∀ (n : Nat) (f : List Nat → R),
      sumR (allSublists n) f = f [] + sumR ((allSublists n).filter (fun S => !S.isEmpty)) f := by
    intro n f; induction n with
    | zero => simp [allSublists, allSublists.go, sumR, R.add_zero]
    | succ n ih =>
      change sumR (allSublists n ++ (allSublists n).map (fun s => s ++ [n])) f =
        f [] + sumR ((allSublists n ++ (allSublists n).map (fun s => s ++ [n])).filter (fun S => !S.isEmpty)) f
      rw [sumR_append, ih, List.filter_append, sumR_append, R.add_assoc]
      congr 2
      have hne : ((allSublists n).map (fun s => s ++ [n])).filter (fun S => !S.isEmpty) =
          (allSublists n).map (fun s => s ++ [n]) := by
        apply List.filter_eq_self.mpr; intro s hs
        simp only [List.mem_map] at hs; obtain ⟨t, _, rfl⟩ := hs
        cases t <;> rfl
      rw [hne]
  rw [hsplit_empty] at hfull
  have hempty : (if ([] : List Nat).length % 2 = 0 then (1 : R) else -1) * prodEqInd q d eqs [] z = 1 := by
    simp [prodEqInd, R.one_mul]
  rw [hempty] at hfull
  have hneg_sum : sumR ((allSublists eqs.length).filter (fun S => !S.isEmpty))
      (fun S => (if S.length % 2 = 1 then (1 : R) else -1) * prodEqInd q d eqs S z) =
      -(sumR ((allSublists eqs.length).filter (fun S => !S.isEmpty))
      (fun S => (if S.length % 2 = 0 then (1 : R) else -1) * prodEqInd q d eqs S z)) := by
    have hn : ∀ (L : List (List Nat)) (f : List Nat → R), -(sumR L f) = sumR L (fun s => -(f s)) := by
      intro L f; induction L with | nil => exact R.neg_zero | cons x xs ihL => simp only [sumR, R.neg_add, ihL]
    rw [hn]; apply sumR_congr; intro S _
    by_cases hev : S.length % 2 = 0
    · simp [hev, R.one_mul, R.neg_mul]
    · have h1 : S.length % 2 = 1 := by omega
      simp [h1, R.one_mul, R.neg_mul, R.neg_neg]
  rw [hneg_sum]
  by_cases hany : eqs.any (fun w => eqZero q d w z) = true
  · simp only [hany, ite_true] at hfull ⊢
    have hsub := congrArg (fun t => t - 1) hfull
    rw [R.sub_eq_add_neg, R.add_comm 1 _, R.add_assoc, R.add_neg_cancel, R.add_zero,
        R.sub_eq_add_neg, R.zero_add] at hsub
    rw [hsub, R.neg_neg]
  · have hfalse : eqs.any (fun w => eqZero q d w z) = false := Bool.eq_false_iff.mpr hany
    rw [hfalse] at hfull ⊢
    simp only [Bool.false_eq_true, ite_false] at hfull ⊢
    have := congrArg (fun t => t - 1) hfull
    rw [R.sub_eq_add_neg, R.add_comm 1 _, R.add_assoc, R.add_neg_cancel, R.add_zero, R.sub_self] at this
    rw [this, R.neg_zero]

/-- Whitney Broken-Circuit Cancellation (Lemma 4 of `FourierLasserre.tex`):
    Given a list `eqs` of nonzero linear forms over `F_q^d` (`q` prime), the union indicator
    equals a signed sum over ONLY linearly independent (no-broken-circuit) nonempty sublists
    `S ⊆ [0..eqs.length)`, every surviving `S` having `1 ≤ S.length ≤ d`! -/
theorem whitney_nbc_indicator {q d : Nat} (hq : IsPrime q) (eqs : List (Fin d → Nat))
    (hnz : ∀ w ∈ eqs, ∃ i : Fin d, w i % q ≠ 0) :
    ∃ surv : List (List Nat),
      (∀ S ∈ surv, 1 ≤ S.length ∧ S.length ≤ d ∧ S.Pairwise (· < ·) ∧ ∀ i ∈ S, i < eqs.length) ∧
      surv.Nodup ∧
      ∀ z : Fin d → Nat,
        (if eqs.any (fun w => eqZero q d w z) then (1 : R) else 0) =
          sumR surv (fun S => (if S.length % 2 = 1 then (1 : R) else -1) * prodEqInd q d eqs S z) := by
  letI : ∀ (vs : List (Fin d → Nat)) (w : Fin d → Nat), Decidable (InSpan q d vs w) :=
    fun _ _ => Classical.propDecidable _
  -- For any `S ⊆ [0..eqs.length)`, find the first `i < eqs.length` such that `eqs[i]` is in the span
  -- of `{ eqs[j] | j ∈ S, j < i }`.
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
  -- Basic structural properties of `allSublists`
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
        refine ⟨hnod, ?_, ?_⟩
        · have hmap_nod : ∀ (L : List (List Nat)), L.Nodup → (L.map (fun s => s ++ [n])).Nodup := by
            intro L; induction L with
            | nil => intro _; exact List.nodup_nil
            | cons x xs ihL =>
              intro hL; rw [List.nodup_cons] at hL; rw [List.map_cons, List.nodup_cons]
              refine ⟨fun hm => ?_, ihL hL.2⟩
              rw [List.mem_map] at hm; obtain ⟨y, hy, heq⟩ := hm
              have := List.append_inj_left' heq rfl; subst this; exact hL.1 hy
          exact hmap_nod _ hnod
        · intro a ha b hb heq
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
      intro _
      cases rest with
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
          have hmem_l : S.getLast hne ∈ S := List.getLast_mem hne
          have hlt_l := hlt _ hmem_l
          rw [← hdrop] at hpw hn; rw [List.pairwise_append] at hpw
          rcases List.mem_append.mp hn with h1 | h2
          · have := hpw.2.2 n h1 (S.getLast hne) (List.mem_singleton_self _); omega
          · rw [List.mem_singleton] at h2; exact h2.symm
        rw [hlast_eq] at hdrop
        rw [← hdrop] at hpw
        rw [List.pairwise_append] at hpw
        have ht_in : S.dropLast ∈ allSublists n := ih S.dropLast hpw.1 (fun x hx =>
          hpw.2.2 x hx n (List.mem_singleton_self _))
        rw [← hdrop]
        change S.dropLast ++ [n] ∈ allSublists n ++ (allSublists n).map (fun s => s ++ [n])
        exact List.mem_append_right _ (List.mem_map.mpr ⟨_, ht_in, rfl⟩)
      · have hlt' : ∀ i ∈ S, i < n := fun i hi => by
          have h1 := hlt i hi; have h2 : i ≠ n := fun h => hn (h ▸ hi); omega
        change S ∈ allSublists n ++ (allSublists n).map (fun s => s ++ [n])
        exact List.mem_append_left _ (ih S hpw hlt')
  -- Every `S ∈ surv` has `S.length ≤ d` by `steinitz_dim_bound`!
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
              intro hL
              have ha := hL a (List.mem_cons_self ..)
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
          intro u hu
          obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hu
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
          unfold vecsBefore
          rw [List.mem_filterMap]
          exact ⟨S[t]'ht_S, List.mem_filter.mpr ⟨List.getElem_mem ht_S, decide_eq_true hSt_lt_i⟩, hget_t⟩
        have hdep_i : isDepAt S i = true := by
          unfold isDepAt; rw [hget_i]
          exact decide_eq_true (inSpan_mono q d hsub_before (hvs_idx ▸ hspan))
        have hsome : (firstDep S).isSome = true := by
          unfold firstDep
          cases hf : (List.range eqs.length).find? (isDepAt S) with
          | some _ => rfl
          | none =>
            have hno := List.find?_eq_none.mp hf i (List.mem_range.mpr hi_lt)
            simp [hdep_i] at hno
        cases hf : firstDep S <;> simp [hf] at hS_none hsome
      · omega
    exact ⟨hlen1, hlen_le, hpw, hlt⟩
  refine ⟨surv, hsurv_spec, ((hall_spec eqs.length).1.filter _).filter _, fun z => ?_⟩
  -- Now prove the sum over `nonEmpty.filter (fun S => (firstDep S).isSome)` vanishes by toggle involution!
  rw [incl_excl_eqs]
  have hsplit_filter : ∀ (L : List (List Nat)) (p : List Nat → Bool) (f : List Nat → R),
      sumR L f = sumR (L.filter p) f + sumR (L.filter (fun x => !p x)) f := by
    intro L p f; induction L with
    | nil => simp [sumR, R.add_zero]
    | cons x xs ih =>
      cases hpx : p x
      · simp only [List.filter_cons, hpx, Bool.false_eq_true, ite_false, Bool.not_false, ite_true,
          sumR, ih, R.add_comm (f x) (sumR (xs.filter p) f), ← R.add_assoc]
      · simp only [List.filter_cons, hpx, ite_true, Bool.not_true, Bool.false_eq_true, ite_false,
          sumR, ih, R.add_assoc]
  rw [hsplit_filter nonEmpty (fun S => (firstDep S).isNone)]
  suffices hcancel : sumR (nonEmpty.filter (fun S => !(firstDep S).isNone))
      (fun S => (if S.length % 2 = 1 then (1 : R) else -1) * prodEqInd q d eqs S z) = 0 by
    rw [hcancel, R.add_zero]
  -- Define sorted insert / erase toggle for `i`!
  let insertSorted (i : Nat) (S : List Nat) : List Nat :=
    (S.filter (· < i)) ++ [i] ++ (S.filter (fun j => i < j))
  let toggle (S : List Nat) : List Nat :=
    match firstDep S with
    | none => S
    | some i => if i ∈ S then S.erase i else insertSorted i S
  let depList := nonEmpty.filter (fun S => !(firstDep S).isNone)
  -- Helper: `filter (· < k)` is unchanged for `k ≤ i` when toggling `i`!
  have hmem_insert : ∀ (i : Nat) (S : List Nat), S.Pairwise (· < ·) →
      ∀ x, x ∈ insertSorted i S ↔ x = i ∨ x ∈ S := by
    intro i S _ x
    simp only [insertSorted, List.mem_append, List.mem_filter, List.mem_singleton, decide_eq_true_eq]
    constructor
    · rintro ((⟨hx, _⟩ | rfl) | ⟨hx, _⟩)
      · exact Or.inr hx
      · exact Or.inl rfl
      · exact Or.inr hx
    · rintro (rfl | hx)
      · exact Or.inl (Or.inr rfl)
      · by_cases hlt : x < i
        · exact Or.inl (Or.inl ⟨hx, hlt⟩)
        · by_cases heq : x = i
          · subst heq; exact Or.inl (Or.inr rfl)
          · exact Or.inr ⟨hx, by omega⟩
  have hpw_insert : ∀ (i : Nat) (S : List Nat), S.Pairwise (· < ·) →
      (insertSorted i S).Pairwise (· < ·) := by
    intro i S hpw
    unfold insertSorted
    rw [List.pairwise_append, List.pairwise_append]
    refine ⟨⟨hpw.filter _, List.pairwise_singleton _ _, fun a ha b hb => by
      rw [List.mem_singleton] at hb; subst hb
      exact of_decide_eq_true (List.mem_filter.mp ha).2⟩,
      hpw.filter _, fun a ha b hb => ?_⟩
    have hbi : i < b := of_decide_eq_true (List.mem_filter.mp hb).2
    rw [List.mem_append, List.mem_singleton] at ha
    rcases ha with ha1 | rfl
    · exact Nat.lt_trans (of_decide_eq_true (List.mem_filter.mp ha1).2) hbi
    · exact hbi
  have mem_erase_nodup : ∀ {α : Type} [BEq α] [LawfulBEq α] {L : List α} {a x : α}, L.Nodup →
      (x ∈ L.erase a ↔ x ∈ L ∧ x ≠ a) := by
    intro α _ _ L a x
    induction L with
    | nil => intro _; simp
    | cons z zs ih =>
      intro hnod; rw [List.nodup_cons] at hnod
      by_cases hza : z = a
      · subst hza; simp only [List.erase_cons_head, List.mem_cons]
        exact ⟨fun hx => ⟨Or.inr hx, fun h => hnod.1 (h ▸ hx)⟩,
               fun ⟨h, hne⟩ => h.resolve_left hne⟩
      · have hne : (z == a) = false := beq_false_of_ne hza
        simp only [List.erase_cons, hne, Bool.false_eq_true, ite_false, List.mem_cons, ih hnod.2]
        constructor
        · rintro (rfl | ⟨hx, hxa⟩); exact ⟨Or.inl rfl, hza⟩; exact ⟨Or.inr hx, hxa⟩
        · rintro ⟨rfl | hx, hxa⟩; exact Or.inl rfl; exact Or.inr ⟨hx, hxa⟩
  have hmem_erase : ∀ (i : Nat) (S : List Nat), S.Pairwise (· < ·) →
      ∀ x, x ∈ S.erase i ↔ x ∈ S ∧ x ≠ i := by
    intro i S hpw x
    have hnod : S.Nodup := by
      clear hpw_insert mem_erase_nodup
      induction hpw with
      | nil => exact List.nodup_nil
      | @cons a l ha _ ih =>
        rw [List.nodup_cons]; exact ⟨fun hm => Nat.lt_irrefl a (ha a hm), ih⟩
    exact mem_erase_nodup hnod
  have hpw_erase : ∀ (i : Nat) (S : List Nat), S.Pairwise (· < ·) → (S.erase i).Pairwise (· < ·) :=
    fun i S hpw => hpw.sublist (List.erase_sublist)
  -- Key property 1: `toggle S` preserves `firstDep`, stays in `depList`, is an involution without fixed points,
  -- and negates the summand `f (toggle S) = - f S`!
  have htoggle_props : ∀ S ∈ depList,
      toggle S ∈ depList ∧ toggle (toggle S) = S ∧ toggle S ≠ S ∧
      ((if (toggle S).length % 2 = 1 then (1 : R) else -1) * prodEqInd q d eqs (toggle S) z) =
      -((if S.length % 2 = 1 then (1 : R) else -1) * prodEqInd q d eqs S z) := by
    intro S hS
    simp only [depList, nonEmpty, List.mem_filter] at hS
    obtain ⟨⟨hS_all, hS_ne⟩, hS_some⟩ := hS
    obtain ⟨hpwS, hltS⟩ := (hall_spec eqs.length).2 S hS_all
    cases hfd : firstDep S with
    | none => simp [hfd] at hS_some
    | some i =>
      have hi_range : i ∈ List.range eqs.length := List.mem_of_find?_eq_some hfd
      have hi_lt : i < eqs.length := List.mem_range.mp hi_range
      have hi_dep : isDepAt S i = true := List.find?_some hfd
      have hget_i : eqs[i]? = some (eqs[i]'hi_lt) := List.getElem?_eq_getElem hi_lt
      have hi_span : InSpan q d (vecsBefore S i) (eqs[i]'hi_lt) := by
        unfold isDepAt at hi_dep; rw [hget_i] at hi_dep; exact of_decide_eq_true hi_dep
      -- Since `eqs[i]` is nonzero, `S.filter (· < i)` CANNOT be empty!
      have hbefore_ne : (S.filter (· < i)) ≠ [] := by
        intro hemp
        have hvb : vecsBefore S i = [] := by unfold vecsBefore; rw [hemp]; rfl
        rw [hvb] at hi_span
        obtain ⟨cs, _, hcomb⟩ := hi_span
        obtain ⟨coord, hcoord_nz⟩ := hnz (eqs[i]'hi_lt) (List.getElem_mem hi_lt)
        have h0 := hcomb coord
        simp only [vecLinComb, vecZero, Nat.zero_mod] at h0
        exact hcoord_nz h0.symm
      -- Show `toggle S` has exact same elements `< i` as `S`, is sorted, bounded `< eqs.length`, nonempty,
      -- and has length `S.length ± 1`!
      let T := toggle S
      have hT_def : T = if i ∈ S then S.erase i else insertSorted i S := by
        unfold T toggle; rw [hfd]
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
        rcases (hT_mem_iff x).mp hx with ⟨_, h⟩ | ⟨rfl, _⟩
        · exact hltS x h
        · exact hi_lt
      have hT_ne : (!T.isEmpty) = true := by
        -- Pick an element `j ∈ S.filter (· < i)`: since `j < i`, `j ≠ i`, so `j ∈ T`!
        cases hf : S.filter (· < i) with
        | nil => exact absurd hf hbefore_ne
        | cons j _ =>
          have hj : j ∈ S.filter (· < i) := by rw [hf]; exact List.mem_cons_self ..
          have hjS := (List.mem_filter.mp hj).1
          have hji : j < i := of_decide_eq_true (List.mem_filter.mp hj).2
          have hjT : j ∈ T := (hT_mem_iff j).mpr (Or.inl ⟨by omega, hjS⟩)
          cases hTe : T with | nil => rw [hTe] at hjT; cases hjT | cons _ _ => rfl
      have hT_all : T ∈ allSublists eqs.length := hall_complete eqs.length T hT_pw hT_lt
      -- For every `k ≤ i`, `vecsBefore T k` and `vecsBefore S k` have the SAME elements ⇒ same `isDepAt`!
      have hdep_same : ∀ k, k ≤ i → isDepAt T k = isDepAt S k := by
        intro k hk
        unfold isDepAt
        cases hgk : eqs[k]? with
        | none => rfl
        | some w =>
          have hsub1 : ∀ v ∈ vecsBefore T k, v ∈ vecsBefore S k := by
            intro v hv; unfold vecsBefore at hv ⊢
            rw [List.mem_filterMap] at hv ⊢
            obtain ⟨j, hj, hjv⟩ := hv
            obtain ⟨hjT, hjk⟩ := List.mem_filter.mp hj
            have hjk' : j < k := of_decide_eq_true hjk
            have hjS : j ∈ S := by
              rcases (hT_mem_iff j).mp hjT with ⟨_, h⟩ | ⟨rfl, _⟩
              · exact h
              · omega
            exact ⟨j, List.mem_filter.mpr ⟨hjS, hjk⟩, hjv⟩
          have hsub2 : ∀ v ∈ vecsBefore S k, v ∈ vecsBefore T k := by
            intro v hv; unfold vecsBefore at hv ⊢
            rw [List.mem_filterMap] at hv ⊢
            obtain ⟨j, hj, hjv⟩ := hv
            obtain ⟨hjS, hjk⟩ := List.mem_filter.mp hj
            have hjk' : j < k := of_decide_eq_true hjk
            have hjT : j ∈ T := (hT_mem_iff j).mpr (Or.inl ⟨by omega, hjS⟩)
            exact ⟨j, List.mem_filter.mpr ⟨hjT, hjk⟩, hjv⟩
          have hiff : InSpan q d (vecsBefore T k) w ↔ InSpan q d (vecsBefore S k) w :=
            ⟨inSpan_mono q d hsub1, inSpan_mono q d hsub2⟩
          by_cases hsp : InSpan q d (vecsBefore S k) w
          · simp [hiff.mpr hsp, hsp]
          · simp [mt hiff.mp hsp, hsp]
      -- Therefore `firstDep T = some i`!
      have hfdT : firstDep T = some i := by
        unfold firstDep at hfd ⊢
        have hfind_pw : ∀ (L : List Nat), L.Pairwise (· < ·) →
            (∀ k ∈ L, k ≤ i → isDepAt T k = isDepAt S k) →
            L.find? (isDepAt S) = some i → L.find? (isDepAt T) = some i := by
          intro L; induction L with
          | nil => intro _ _ h; simp at h
          | cons a as ihL =>
            intro hpwL hagree hfind
            rw [List.pairwise_cons] at hpwL
            simp only [List.find?_cons] at hfind ⊢
            cases ha : isDepAt S a with
            | true =>
              simp only [ha] at hfind
              injection hfind with hai; subst hai
              rw [hagree a (List.mem_cons_self ..) (Nat.le_refl _), ha]
            | false =>
              simp only [ha] at hfind
              have hi_in : i ∈ as := List.mem_of_find?_eq_some hfind
              have hali : a < i := hpwL.1 i hi_in
              rw [hagree a (List.mem_cons_self ..) (Nat.le_of_lt hali), ha]
              exact ihL hpwL.2 (fun k hk => hagree k (List.mem_cons_of_mem a hk)) hfind
        have hpw_range : (List.range eqs.length).Pairwise (· < ·) := by
          rw [List.pairwise_iff_getElem]; intro a b _ _ hab; simp [hab]
        exact hfind_pw _ hpw_range (fun k _ hk => hdep_same k hk) hfd
      -- Check `T ∈ depList`
      have hT_dep : T ∈ depList := by
        simp only [depList, nonEmpty, List.mem_filter]
        exact ⟨⟨hT_all, hT_ne⟩, by simp [hfdT]⟩
      -- Check `toggle T = S` (two strictly sorted lists with same membership are equal!)
      have hpw_eq_of_mem : ∀ {A B : List Nat}, A.Pairwise (· < ·) → B.Pairwise (· < ·) →
          (∀ x, x ∈ A ↔ x ∈ B) → A = B := by
        intro A; induction A with
        | nil =>
          intro B _ _ hiff; cases B with
          | nil => rfl
          | cons b _ => cases (hiff b).mpr (List.mem_cons_self ..)
        | cons a as ihA =>
          intro B hA hB hiff
          cases B with
          | nil => cases (hiff a).mp (List.mem_cons_self ..)
          | cons b bs =>
            rw [List.pairwise_cons] at hA hB
            have hab : a = b := by
              have ha_in : a ∈ b :: bs := (hiff a).mp (List.mem_cons_self ..)
              have hb_in : b ∈ a :: as := (hiff b).mpr (List.mem_cons_self ..)
              rcases List.mem_cons.mp ha_in with rfl | ha'
              · rfl
              · rcases List.mem_cons.mp hb_in with rfl | hb'
                · rfl
                · have := hB.1 a ha'; have := hA.1 b hb'; omega
            subst hab
            congr 1; apply ihA hA.2 hB.2; intro x
            have h := hiff x; simp only [List.mem_cons] at h
            constructor
            · intro hx; rcases h.mp (Or.inr hx) with rfl | hx'
              · exact absurd (hA.1 x hx) (Nat.lt_irrefl x)
              · exact hx'
            · intro hx; rcases h.mpr (Or.inr hx) with rfl | hx'
              · exact absurd (hB.1 x hx) (Nat.lt_irrefl x)
              · exact hx'
      have hTT_pw : (toggle T).Pairwise (· < ·) := by
        unfold toggle; rw [hfdT]
        by_cases hiT : i ∈ T <;> simp [hiT, hpw_erase, hpw_insert, hT_pw]
      have hTT : toggle T = S := by
        apply hpw_eq_of_mem hTT_pw hpwS; intro x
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
        intro heq
        have h := hT_mem_iff i
        rw [heq] at h
        by_cases hiS : i ∈ S <;> simp [hiS] at h
      -- Check `prodEqInd T z = prodEqInd S z`!
      have hind_eq : prodEqInd q d eqs T z = prodEqInd q d eqs S z := by
        unfold prodEqInd
        have hall_iff : T.all (fun j => match eqs[j]? with | some w => eqZero q d w z | none => false) =
            S.all (fun j => match eqs[j]? with | some w => eqZero q d w z | none => false) := by
          apply Bool.eq_iff_iff.mpr
          simp only [List.all_eq_true]
          constructor
          · intro hT_ok j hjS
            by_cases hji : j = i
            · rw [hji, hget_i]; unfold eqZero
              apply decide_eq_true
              apply vecDot_eq_zero_of_inSpan hi_span
              intro v hv; unfold vecsBefore at hv; rw [List.mem_filterMap] at hv
              obtain ⟨k, hk, hkv⟩ := hv
              obtain ⟨hkS, hki⟩ := List.mem_filter.mp hk
              have hki' : k < i := of_decide_eq_true hki
              have hkT : k ∈ T := (hT_mem_iff k).mpr (Or.inl ⟨by omega, hkS⟩)
              have hok := hT_ok k hkT
              rw [hkv] at hok; exact of_decide_eq_true hok
            · exact hT_ok j ((hT_mem_iff j).mpr (Or.inl ⟨hji, hjS⟩))
          · intro hS_ok j hjT
            rcases (hT_mem_iff j).mp hjT with ⟨_, hjS⟩ | ⟨rfl, _⟩
            · exact hS_ok j hjS
            · rw [hget_i]; unfold eqZero; apply decide_eq_true
              apply vecDot_eq_zero_of_inSpan hi_span
              intro v hv; unfold vecsBefore at hv; rw [List.mem_filterMap] at hv
              obtain ⟨k, hk, hkv⟩ := hv
              have hkS := (List.mem_filter.mp hk).1
              have hok := hS_ok k hkS
              rw [hkv] at hok; exact of_decide_eq_true hok
        rw [hall_iff]
      -- Check parity flip: `T.length = S.length ± 1`!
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
            unfold insertSorted
            simp only [List.length_append, List.length_singleton]
            have hpart : ∀ (L : List Nat), i ∉ L →
                (L.filter (· < i)).length + (L.filter (fun j => i < j)).length = L.length := by
              intro L; induction L with
              | nil => intro _; rfl
              | cons x xs ihL =>
                intro hni
                have hne : x ≠ i := fun h => hni (h ▸ List.mem_cons_self ..)
                have hrest := ihL (fun h => hni (List.mem_cons_of_mem x h))
                by_cases hlt : x < i
                · have hgt : ¬ i < x := by omega
                  simp [hlt, hgt]; omega
                · have hgt : i < x := by omega
                  simp [hlt, hgt]; omega
            have := hpart S hiS; omega
          omega
      refine ⟨hT_dep, hTT, hT_ne_S, ?_⟩
      change (if T.length % 2 = 1 then (1 : R) else -1) * prodEqInd q d eqs T z = _
      rw [hind_eq]
      by_cases hodd : S.length % 2 = 1
      · have hTev : ¬ T.length % 2 = 1 := fun hT => (hlen_flip.mp hT) hodd
        simp only [hodd, hTev, ite_true, ite_false, R.one_mul, R.neg_mul]
      · have hTodd : T.length % 2 = 1 := hlen_flip.mpr hodd
        simp only [hodd, hTodd, ite_true, ite_false, R.one_mul, R.neg_mul, R.neg_neg]
  -- General involution cancellation lemma on a `Nodup` list!
  have hinv_cancel : ∀ (L : List (List Nat)) (f : List Nat → R) (τ : List Nat → List Nat),
      L.Nodup →
      (∀ x ∈ L, τ x ∈ L ∧ τ (τ x) = x ∧ τ x ≠ x ∧ f (τ x) = -f x) →
      sumR L f = 0 := by
    -- Induction on `L.length`!
    intro L f τ
    have hgen : ∀ n (M : List (List Nat)), M.length ≤ n → M.Nodup →
        (∀ x ∈ M, τ x ∈ M ∧ τ (τ x) = x ∧ τ x ≠ x ∧ f (τ x) = -f x) → sumR M f = 0 := by
      intro n; induction n with
      | zero =>
        intro M hlen _ _; cases M with | nil => rfl | cons _ _ => simp at hlen
      | succ n ihn =>
        intro M hlen hnod hτ
        cases M with
        | nil => rfl
        | cons x xs =>
          rw [List.nodup_cons] at hnod
          obtain ⟨hτx_in, hττx, hτx_ne, hf_neg⟩ := hτ x (List.mem_cons_self ..)
          have hτx_xs : τ x ∈ xs := by
            rcases List.mem_cons.mp hτx_in with h | h
            · exact absurd h hτx_ne
            · exact h
          have herase : ∀ (A : List (List Nat)) (a : List Nat), a ∈ A →
              sumR A f = f a + sumR (A.erase a) f := by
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
            unfold M'
            have := List.length_erase_of_mem hτx_xs
            simp only [List.length_cons] at hlen; omega
          have hM'_nod : M'.Nodup := hnod.2.erase (τ x)
          have hM'_τ : ∀ y ∈ M', τ y ∈ M' ∧ τ (τ y) = y ∧ τ y ≠ y ∧ f (τ y) = -f y := by
            intro y hy
            have hy_mem := (mem_erase_nodup hnod.2).mp (show y ∈ xs.erase (τ x) from hy)
            obtain ⟨hτy_in, hττy, hτy_ne, hfy⟩ := hτ y (List.mem_cons_of_mem x hy_mem.1)
            refine ⟨(mem_erase_nodup hnod.2).mpr ⟨?_, ?_⟩, hττy, hτy_ne, hfy⟩
            · rcases List.mem_cons.mp hτy_in with h | h
              · exfalso; apply hy_mem.2; rw [← h, hττy]
              · exact h
            · intro heq; apply hnod.1
              have hyx : y = x := by rw [← hττy, heq, hττx]
              exact hyx ▸ hy_mem.1
          exact ihn M' hM'_len hM'_nod hM'_τ
    exact fun hnod hτ => hgen L.length L (Nat.le_refl _) hnod hτ
  exact hinv_cancel depList _ toggle (((hall_spec eqs.length).1.filter _).filter _) htoggle_props

end AllOrderLasserre
