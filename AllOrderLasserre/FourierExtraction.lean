module
public import AllOrderLasserre.RealTrig
public import AllOrderLasserre.TrigRoot
public import AllOrderLasserre.PrimRoot
public import AllOrderLasserre.PrimeField
public import AllOrderLasserre.FrequencyDomination
public import AllOrderLasserre.LasserreModel
public import AllOrderLasserre.LagrangeOverlap

/-!
# Exact Rational Lagrange Extraction, 4th-Root Phase Isolation, and Slice Parseval Gain

Part 2 of the unconditional all-order Lasserre / SoS linear barrier:
1. Exact rational polynomial ring helpers over `List Rat`, the exact polynomial remainder
   theorem on coefficients, and Lagrange interpolation `∑_{k=0}^r ℓ_{k, m} t_k^d = δ_{m, d}`
   on the uniform grid `t_k = 1/2 + k / (2r)`.
2. Exact closed-form Lagrange squared-norm bound `L_sq_bound r` using the exact
   `k! (r - k)!` denominator and central binomial bound `binom r m ≤ binom r (r / 2)`.
3. Ordered-tuple Fourier sums `T_{s, m}(h; λ)`, 4th-root phase isolation extracting `ε^m T_{s,m}`,
   and exact `s!` factorial counting of ordered permutations of a sorted `s`-set `H`.
4. `extract_T_bound`: `E_ω ∑_{h ∈ [0, N)^s} |T_{s, m}(h; ω)|^2 ≤ s! (4p)^s L_sq_bound(r) (6r)^{2m} Q`.
5. `extract_T_bound_kernel`: dominated shift-kernel bound multiplying by `2 A_r`.
6. `gain_one_fixed_coord`: Slice Parseval Gain Lemma saving one factor of `p` when an independent
   uniform multiplier `τ ∈ F_q^n` acts on a single coordinate of `x` (with coefficient `c % q ≠ 0`).

Zero `sorry`, zero custom axioms, zero Mathlib.
-/

@[expose] public section

namespace AllOrderLasserre

/-! ## Section 1. Exact Rational Polynomials, Lagrange Interpolation, and `L_sq_bound` -/

theorem nodup_map_of_inj {α β : Type} {f : α → β} (hf : ∀ a b, f a = f b → a = b) :
    ∀ {L : List α}, L.Nodup → (L.map f).Nodup := by
  intro L; induction L with
  | nil => intro _; exact List.nodup_nil
  | cons a as ih =>
    intro hnd; rw [List.nodup_cons] at hnd; simp only [List.map_cons, List.nodup_cons]
    exact ⟨fun hm => by rw [List.mem_map] at hm; obtain ⟨b, hb, heq⟩ := hm; exact hnd.1 (hf b a heq ▸ hb), ih hnd.2⟩

theorem nodup_flatMap_of_disj {α β : Type} {L : List α} {F : α → List β}
    (h1 : ∀ a ∈ L, (F a).Nodup)
    (h2 : L.Pairwise (fun a b => ∀ x, x ∈ F a → x ∉ F b)) :
    (L.flatMap F).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    rw [List.pairwise_cons] at h2
    simp only [List.flatMap_cons, List.nodup_append]
    refine ⟨h1 a (List.mem_cons_self ..), ih (fun b hb => h1 b (List.mem_cons_of_mem a hb)) h2.2, ?_⟩
    intro x hx y hy heq; subst heq
    rw [List.mem_flatMap] at hy; obtain ⟨b, hb, hxb⟩ := hy
    exact h2.1 b hb x hx hxb

theorem tuplesMod_nodup (q m : Nat) : (tuplesMod q m).Nodup := by
  induction m with
  | zero => simp [tuplesMod]
  | succ m ih =>
    change ((List.range q).flatMap (fun a => (tuplesMod q m).map (a :: ·))).Nodup
    apply nodup_flatMap_of_disj
    · intro a _; exact nodup_map_of_inj (fun _ _ h => (List.cons.inj h).2) ih
    · exact List.nodup_range.imp (fun {a b} hne x hx1 hx2 => by
        rw [List.mem_map] at hx1 hx2; obtain ⟨_, _, rfl⟩ := hx1; obtain ⟨_, _, heq⟩ := hx2
        exact hne (List.cons.inj heq).1.symm)

theorem nodup_getElem_inj {α : Type} : ∀ {L : List α}, L.Nodup →
    ∀ {i j : Nat} (hi : i < L.length) (hj : j < L.length), L[i]'hi = L[j]'hj → i = j := by
  intro L; induction L with
  | nil => intro _ i _ hi; simp at hi
  | cons a as ih =>
    intro hnd i j hi hj heq
    rw [List.nodup_cons] at hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq ▸ List.getElem_mem (l := as) (n := j') (by simpa using hj)) hnd.1
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq.symm ▸ List.getElem_mem (l := as) (n := i') (by simpa using hi)) hnd.1
      | succ j' =>
        simp only [List.getElem_cons_succ] at heq
        exact congrArg Nat.succ (ih hnd.2 (by simpa using hi) (by simpa using hj) heq)

theorem nodup_of_getElem_inj {α : Type} : ∀ {L : List α},
    (∀ i j (hi : i < L.length) (hj : j < L.length), L[i]'hi = L[j]'hj → i = j) → L.Nodup := by
  intro L; induction L with
  | nil => intro _; exact List.nodup_nil
  | cons a as ih =>
    intro hinj; rw [List.nodup_cons]
    refine ⟨fun ha => ?_, ih (fun i j hi hj heq => ?_)⟩
    · obtain ⟨k, hk, hget⟩ := List.getElem_of_mem ha
      have := hinj 0 (k + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hk) (by simpa using hget.symm)
      omega
    · have := hinj (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (by simpa using heq)
      omega

def tVal (r k : Nat) : Rat :=
  ((1 : Rat) / 2) + (k : Rat) / ((2 * r : Nat) : Rat)

theorem tGrid_eq_map_tVal (r : Nat) : tGrid r = (List.range (r + 1)).map (tVal r) := rfl

theorem tVal_bounds {r k : Nat} (hr : 1 ≤ r) (hk : k ≤ r) :
    (0 : Rat) ≤ tVal r k ∧ tVal r k ≤ 1 := by
  have hmem : tVal r k ∈ tGrid r :=
    List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩
  have hb := tGrid_bounds hr hmem
  exact ⟨by grind, hb.2⟩

theorem tVal_inj {r i j : Nat} (hr : 1 ≤ r) (h : tVal r i = tVal r j) : i = j := by
  unfold tVal at h
  have h2r_pos : (0 : Rat) < ((2 * r : Nat) : Rat) := rat_pos_of_nat (by omega)
  have h2r_ne : ((2 * r : Nat) : Rat) ≠ 0 := fun hz => by rw [hz] at h2r_pos; exact Rat.lt_irrefl h2r_pos
  have hdiv : (i : Rat) / ((2 * r : Nat) : Rat) = (j : Rat) / ((2 * r : Nat) : Rat) := by grind
  have hmul := congrArg (· * ((2 * r : Nat) : Rat)) hdiv
  rw [Rat.div_def, Rat.div_def, Rat.mul_assoc, Rat.mul_assoc,
      Rat.inv_mul_cancel _ h2r_ne, Rat.mul_one, Rat.mul_one] at hmul
  by_cases hij : i = j
  · exact hij
  · exfalso
    rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
    · have := Rat.natCast_lt_natCast.mpr hlt; rw [hmul] at this; exact Rat.lt_irrefl this
    · have := Rat.natCast_lt_natCast.mpr hgt; rw [hmul] at this; exact Rat.lt_irrefl this

def polyEval : List Rat → Rat → Rat
  | [], _ => 0
  | c :: cs, x => c + x * polyEval cs x

def polyAdd : List Rat → List Rat → List Rat
  | [], Q => Q
  | P, [] => P
  | p :: ps, q :: qs => (p + q) :: polyAdd ps qs

def polyScale (c : Rat) (P : List Rat) : List Rat := P.map (c * ·)

def polyMulLin (P : List Rat) (a : Rat) : List Rat :=
  polyAdd (0 :: P) (polyScale (-a) P)

def polyMonom (d : Nat) : List Rat :=
  match d with
  | 0 => [1]
  | d' + 1 => 0 :: polyMonom d'

theorem polyAdd_length_le : ∀ (P Q : List Rat), (polyAdd P Q).length ≤ max P.length Q.length := by
  intro P; induction P with
  | nil => intro Q; simp [polyAdd]
  | cons p ps ih =>
    intro Q; cases Q with
    | nil => simp [polyAdd]
    | cons q qs =>
      simp only [polyAdd, List.length_cons]
      have := ih qs; omega

theorem polyScale_length (c : Rat) (P : List Rat) : (polyScale c P).length = P.length := by
  simp [polyScale]

theorem polyMulLin_length_le (P : List Rat) (a : Rat) : (polyMulLin P a).length ≤ P.length + 1 := by
  unfold polyMulLin
  have h := polyAdd_length_le (0 :: P) (polyScale (-a) P)
  simp only [List.length_cons, polyScale_length] at h; omega

theorem polyAdd_getD : ∀ (P Q : List Rat) (m : Nat),
    (polyAdd P Q).getD m 0 = P.getD m 0 + Q.getD m 0 := by
  intro P; induction P with
  | nil => intro Q m; simp only [polyAdd, List.getD_nil, Rat.zero_add]
  | cons p ps ih =>
    intro Q m; cases Q with
    | nil => simp only [polyAdd, List.getD_nil, Rat.add_zero]
    | cons q qs =>
      cases m with
      | zero => simp only [polyAdd, List.getD_cons_zero]
      | succ m' => simp only [polyAdd, List.getD_cons_succ]; exact ih qs m'

theorem polyScale_getD (c : Rat) (P : List Rat) (m : Nat) :
    (polyScale c P).getD m 0 = c * P.getD m 0 := by
  induction P generalizing m with
  | nil => simp only [polyScale, List.map_nil, List.getD_nil, Rat.mul_zero]
  | cons p ps ih =>
    cases m with
    | zero => simp only [polyScale, List.map_cons, List.getD_cons_zero]
    | succ m' =>
      change (polyScale c ps).getD m' 0 = c * ps.getD m' 0
      exact ih m'

theorem polyMulLin_getD_zero (P : List Rat) (a : Rat) :
    (polyMulLin P a).getD 0 0 = -a * P.getD 0 0 := by
  unfold polyMulLin; rw [polyAdd_getD, polyScale_getD]; simp only [List.getD_cons_zero, Rat.zero_add]

theorem polyMulLin_getD_succ (P : List Rat) (a : Rat) (m : Nat) :
    (polyMulLin P a).getD (m + 1) 0 = P.getD m 0 + (-a) * P.getD (m + 1) 0 := by
  unfold polyMulLin; rw [polyAdd_getD, polyScale_getD]; simp only [List.getD_cons_succ]

theorem polyMonom_length (d : Nat) : (polyMonom d).length = d + 1 := by
  induction d with | zero => rfl | succ d ih => simp [polyMonom, ih]

theorem polyMonom_eval (d : Nat) (x : Rat) : polyEval (polyMonom d) x = x ^ d := by
  induction d with
  | zero => simp only [polyMonom, polyEval, Rat.mul_zero, Rat.add_zero, Rat.pow_zero]
  | succ d ih =>
    simp only [polyMonom, polyEval, ih, Rat.zero_add, Rat.pow_succ]; grind

theorem polyMonom_getD (d m : Nat) : (polyMonom d).getD m 0 = if m = d then 1 else 0 := by
  induction d generalizing m with
  | zero => cases m <;> simp [polyMonom]
  | succ d ih =>
    cases m with
    | zero => simp [polyMonom]
    | succ m' =>
      change (polyMonom d).getD m' 0 = if m' + 1 = d + 1 then 1 else 0
      rw [ih m']; simp

theorem polyEval_add : ∀ (P Q : List Rat) (x : Rat),
    polyEval (polyAdd P Q) x = polyEval P x + polyEval Q x := by
  intro P; induction P with
  | nil => intro Q x; simp only [polyAdd, polyEval, Rat.zero_add]
  | cons p ps ih =>
    intro Q x; cases Q with
    | nil => simp only [polyAdd, polyEval, Rat.add_zero]
    | cons q qs => simp only [polyAdd, polyEval, ih]; grind

theorem polyEval_scale (c : Rat) (P : List Rat) (x : Rat) :
    polyEval (polyScale c P) x = c * polyEval P x := by
  induction P with
  | nil => simp only [polyScale, List.map_nil, polyEval, Rat.mul_zero]
  | cons p ps ih =>
    change c * p + x * polyEval (polyScale c ps) x = c * (p + x * polyEval ps x)
    rw [ih]; grind

theorem polyEval_mulLin (P : List Rat) (a x : Rat) :
    polyEval (polyMulLin P a) x = (x - a) * polyEval P x := by
  unfold polyMulLin
  rw [polyEval_add, polyEval_scale]
  simp only [polyEval, Rat.zero_add]; grind

theorem polyEval_of_all_getD_zero : ∀ (P : List Rat) (x : Rat),
    (∀ m, P.getD m 0 = 0) → polyEval P x = 0 := by
  intro P; induction P with
  | nil => intro _ _; rfl
  | cons p ps ih =>
    intro x h
    have hp0 : p = 0 := h 0
    have hps : ∀ m, ps.getD m 0 = 0 := fun m => h (m + 1)
    simp only [polyEval, hp0, ih x hps, Rat.mul_zero, Rat.add_zero]

/-- **Exact Coefficient-Level Remainder Theorem**:
    For any polynomial `P : List Rat` and any `a : Rat`, there exists `Q : List Rat`
    with `Q.length ≤ P.length - 1` such that:
    1. `∀ x, polyEval P x = (x - a) * polyEval Q x + polyEval P a`, and
    2. `∀ m, P.getD m 0 = (polyMulLin Q a).getD m 0 + (if m = 0 then polyEval P a else 0)`! -/
theorem poly_div_lin : ∀ (P : List Rat) (a : Rat),
    ∃ Q : List Rat, Q.length ≤ P.length - 1 ∧
      (∀ x, polyEval P x = (x - a) * polyEval Q x + polyEval P a) ∧
      (∀ m, P.getD m 0 = (polyMulLin Q a).getD m 0 + (if m = 0 then polyEval P a else 0)) := by
  intro P; induction P with
  | nil =>
    intro a; refine ⟨[], by simp, fun x => by simp only [polyEval, Rat.mul_zero, Rat.add_zero], fun m => ?_⟩
    cases m <;> simp only [polyMulLin, polyAdd, polyScale, List.map_nil, polyEval, List.getD_nil, List.getD_cons_zero, List.getD_cons_succ, ite_self, Rat.add_zero]
  | cons c ps ih =>
    intro a
    cases ps with
    | nil =>
      refine ⟨[], by simp, fun x => by simp only [polyEval, Rat.mul_zero, Rat.add_zero, Rat.zero_add], fun m => ?_⟩
      cases m with
      | zero => simp only [polyMulLin, polyAdd, polyScale, List.map_nil, polyEval, List.getD_cons_zero, ite_true, Rat.mul_zero, Rat.add_zero]; exact (Rat.zero_add c).symm
      | succ m' => simp only [polyMulLin, polyAdd, polyScale, List.map_nil, List.getD_cons_succ, List.getD_nil, show m' + 1 ≠ 0 by omega, ite_false, Rat.add_zero]
    | cons p1 ps' =>
      obtain ⟨Q', hQlen, hQeval, hQget⟩ := ih a
      let r0 := polyEval (p1 :: ps') a
      refine ⟨r0 :: Q', ?_, ?_, ?_⟩
      · simp only [List.length_cons] at hQlen ⊢; omega
      · intro x
        have hx := hQeval x
        change c + x * polyEval (p1 :: ps') x = (x - a) * (r0 + x * polyEval Q' x) + (c + a * polyEval (p1 :: ps') a)
        rw [hx]; dsimp only [r0]; grind
      · intro m
        cases m with
        | zero =>
          rw [polyMulLin_getD_zero]
          change c = -a * r0 + (c + a * r0)
          grind
        | succ m' =>
          rw [polyMulLin_getD_succ]
          simp only [List.getD_cons_succ, show m' + 1 ≠ 0 by omega, ite_false, Rat.add_zero]
          cases m' with
          | zero =>
            have h0 := hQget 0
            rw [polyMulLin_getD_zero] at h0
            simp only [List.getD_cons_zero, ite_true] at h0 ⊢
            dsimp only [r0]; grind
          | succ m'' =>
            have hs := hQget (m'' + 1)
            rw [polyMulLin_getD_succ] at hs
            simp only [List.getD_cons_succ, show m'' + 1 ≠ 0 by omega, ite_false, Rat.add_zero] at hs ⊢
            exact hs

/-- **Root-Count Vanishing Theorem**:
    If `P.length ≤ xs.length`, `xs.Nodup`, and `∀ x ∈ xs, polyEval P x = 0`,
    then EVERY coefficient of `P` is zero! -/
theorem poly_zero_of_roots : ∀ (xs P : List Rat),
    xs.Nodup → P.length ≤ xs.length → (∀ x ∈ xs, polyEval P x = 0) →
    ∀ m, P.getD m 0 = 0 := by
  intro xs; induction xs with
  | nil =>
    intro P _ hlen _ m
    cases P with | nil => rfl | cons _ _ => simp at hlen
  | cons a as ih =>
    intro P hnd hlen hroots
    rw [List.nodup_cons] at hnd
    have ha0 : polyEval P a = 0 := hroots a (List.mem_cons_self ..)
    obtain ⟨Q, hQlen, hQeval, hQget⟩ := poly_div_lin P a
    have hQroots : ∀ x ∈ as, polyEval Q x = 0 := by
      intro x hx
      have hPx := hroots x (List.mem_cons_of_mem a hx)
      have hxe := hQeval x
      rw [hPx, ha0, Rat.add_zero] at hxe
      have hne : x - a ≠ 0 := by
        intro hsub; apply hnd.1
        have hxa : x = a := by grind
        rwa [← hxa]
      by_cases hq0 : polyEval Q x = 0
      · exact hq0
      · exfalso
        have hmul := congrArg ((x - a)⁻¹ * ·) hxe.symm
        rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hne, Rat.one_mul, Rat.mul_zero] at hmul
        exact hq0 hmul
    have hQlen' : Q.length ≤ as.length := by simp only [List.length_cons] at hlen; omega
    have hQ0 : ∀ m, Q.getD m 0 = 0 := ih Q hnd.2 hQlen' hQroots
    intro m
    rw [hQget m, ha0]
    cases m with
    | zero => rw [polyMulLin_getD_zero, hQ0 0]; grind
    | succ m' => rw [polyMulLin_getD_succ, hQ0 m', hQ0 (m' + 1)]; grind

/-- Product of linear factors `∏_{a ∈ as} (x - a)`. -/
def prodLinPoly : List Rat → List Rat
  | [] => [1]
  | a :: as => polyMulLin (prodLinPoly as) a

theorem prodLinPoly_length_le (as : List Rat) : (prodLinPoly as).length ≤ as.length + 1 := by
  induction as with
  | nil => simp [prodLinPoly]
  | cons a as ih =>
    simp only [prodLinPoly, List.length_cons]
    have := polyMulLin_length_le (prodLinPoly as) a; omega

theorem prodLinPoly_eval (as : List Rat) (x : Rat) :
    polyEval (prodLinPoly as) x = prodRat as (fun a => x - a) := by
  induction as with
  | nil => simp only [prodLinPoly, polyEval, prodRat, Rat.mul_zero, Rat.add_zero]
  | cons a as ih => simp only [prodLinPoly, polyEval_mulLin, prodRat, ih]

/-- **Exact Coefficient Bound for `∏_{a ∈ as} (x - a)` when `a ∈ [0, 1]`**:
    Every coefficient `c_m` satisfies `|c_m| ≤ binom as.length m`! -/
theorem prodLinPoly_coeff_bound : ∀ (as : List Rat), (∀ a ∈ as, (0 : Rat) ≤ a ∧ a ≤ 1) →
    ∀ m, -((binom as.length m : Nat) : Rat) ≤ (prodLinPoly as).getD m 0 ∧
         (prodLinPoly as).getD m 0 ≤ ((binom as.length m : Nat) : Rat) := by
  intro as; induction as with
  | nil =>
    intro _ m; cases m with
    | zero => simp [prodLinPoly, binom]; grind
    | succ m' => simp [prodLinPoly, binom]
  | cons a as ih =>
    intro has m
    have ha := has a (List.mem_cons_self ..)
    have hrest := ih (fun x hx => has x (List.mem_cons_of_mem a hx))
    simp only [prodLinPoly, List.length_cons]
    have hmul_le : ∀ (v B : Rat), 0 ≤ B → -B ≤ v → v ≤ B → -B ≤ (-a) * v ∧ (-a) * v ≤ B := by
      intro v B hB hlo hhi
      have h1 := Rat.mul_le_mul_of_nonneg_left hlo ha.1
      have h2 := Rat.mul_le_mul_of_nonneg_left hhi ha.1
      have haB : a * B ≤ B := by
        have := Rat.mul_le_mul_of_nonneg_right ha.2 hB; rwa [Rat.one_mul] at this
      constructor <;> grind
    cases m with
    | zero =>
      rw [polyMulLin_getD_zero]
      have h0 := hrest 0
      have hbin : binom (as.length + 1) 0 = binom as.length 0 := by simp [binom]
      rw [hbin]
      exact hmul_le _ _ (Rat.natCast_le_natCast.mpr (Nat.zero_le _)) h0.1 h0.2
    | succ m' =>
      rw [polyMulLin_getD_succ]
      have h1 := hrest m'
      have h2 := hrest (m' + 1)
      have h2' := hmul_le _ _ (Rat.natCast_le_natCast.mpr (Nat.zero_le _)) h2.1 h2.2
      have hbin : ((binom (as.length + 1) (m' + 1) : Nat) : Rat) =
          ((binom as.length m' : Nat) : Rat) + ((binom as.length (m' + 1) : Nat) : Rat) := by
        change ((binom as.length m' + binom as.length (m' + 1) : Nat) : Rat) = _
        rw [Rat.natCast_add]
      rw [hbin]
      exact ⟨by grind, by grind⟩

/-- Exact Lagrange basis polynomial `ℓ_k(t)` on `t_0, ..., t_r` (`t_i = 1/2 + i/(2r)`). -/
def lagOthers (r k : Nat) : List Nat := (List.range (r + 1)).filter (fun i => decide (i ≠ k))

def lagNumPoly (r k : Nat) : List Rat :=
  prodLinPoly ((lagOthers r k).map (tVal r))

def lagDen (r k : Nat) : Rat :=
  prodRat (lagOthers r k) (fun i => tVal r k - tVal r i)

def lagPoly (r k : Nat) : List Rat :=
  polyScale (lagDen r k)⁻¹ (lagNumPoly r k)

def lagPolyCoeff (r k m : Nat) : Rat := (lagPoly r k).getD m 0

theorem lagOthers_length {r k : Nat} (hk : k ≤ r) : (lagOthers r k).length = r := by
  unfold lagOthers
  have hgen : ∀ (n : Nat), k < n → ((List.range n).filter (fun i => decide (i ≠ k))).length = n - 1 := by
    intro n; induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro hkn
      rw [List.range_succ, List.filter_append, List.length_append]
      by_cases hkn' : k = n
      · subst hkn'
        have h1 : ((List.range k).filter (fun i => decide (i ≠ k))).length = k := by
          have hall : (List.range k).filter (fun i => decide (i ≠ k)) = List.range k := by
            apply List.filter_eq_self.mpr; intro i hi
            rw [List.mem_range] at hi; simp [Nat.ne_of_lt hi]
          rw [hall, List.length_range]
        have h2 : ([k].filter (fun i => decide (i ≠ k))).length = 0 := by simp
        rw [h1, h2]; omega
      · have hlt : k < n := by omega
        have hne : n ≠ k := fun h => hkn' h.symm
        have h2 : ([n].filter (fun i => decide (i ≠ k))).length = 1 := by simp [hne]
        rw [ih hlt, h2]; omega
  exact hgen (r + 1) (by omega)

/-- Exact squared denominator identity: `(lagDen r k)^2 = ((fact k * fact (r - k))^2) / (2r)^{2r}`! -/
theorem lagDen_sq_eq {r k : Nat} (hr : 1 ≤ r) (hk : k ≤ r) :
    lagDen r k * lagDen r k =
      (((fact k * fact (r - k) : Nat) : Rat) * ((fact k * fact (r - k) : Nat) : Rat)) /
        (((2 * r : Nat) : Rat) ^ r * ((2 * r : Nat) : Rat) ^ r) := by
  have h2r_pos : (0 : Rat) < ((2 * r : Nat) : Rat) := rat_pos_of_nat (by omega)
  have h2r_ne : ((2 * r : Nat) : Rat) ≠ 0 := fun h => by rw [h] at h2r_pos; exact Rat.lt_irrefl h2r_pos
  -- Split `lagOthers r k` into `[0..k-1]` (`i < k`) and `[k+1..r]` (`i > k`)!
  have hsplit_range : List.range (r + 1) = List.range k ++ [k] ++ ((List.range (r - k)).map (fun j => k + 1 + j)) := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      rw [List.getElem_range]
      by_cases h1 : i < k
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega), List.getElem_range]
      · by_cases h2 : i = k
        · subst h2
          rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
          simp
        · rw [List.getElem_append_right (by simp; omega)]
          simp [List.getElem_map]; omega
  have hothers : lagOthers r k = List.range k ++ ((List.range (r - k)).map (fun j => k + 1 + j)) := by
    unfold lagOthers
    rw [hsplit_range, List.filter_append, List.filter_append]
    have hL : (List.range k).filter (fun i => decide (i ≠ k)) = List.range k :=
      List.filter_eq_self.mpr (fun i hi => by rw [List.mem_range] at hi; simp [Nat.ne_of_lt hi])
    have hM : ([k] : List Nat).filter (fun i => decide (i ≠ k)) = [] := by simp
    have hR : ((List.range (r - k)).map (fun j => k + 1 + j)).filter (fun i => decide (i ≠ k)) =
        (List.range (r - k)).map (fun j => k + 1 + j) :=
      List.filter_eq_self.mpr (fun i hi => by
        rw [List.mem_map] at hi; obtain ⟨j, _, rfl⟩ := hi; simp; omega)
    rw [hL, hM, hR, List.append_nil]
  have hprod_app : ∀ (A B : List Nat) (f : Nat → Rat), prodRat (A ++ B) f = prodRat A f * prodRat B f := by
    intro A B f; induction A with | nil => simp [prodRat] | cons _ _ ih => simp only [List.cons_append, prodRat, ih]; grind
  have hprod_mul : ∀ (A : List Nat) (f g : Nat → Rat), prodRat A (fun i => f i * g i) = prodRat A f * prodRat A g := by
    intro A f g; induction A with | nil => simp [prodRat] | cons _ _ ih => simp only [prodRat, ih]; grind
  have hprod_const : ∀ (A : List Nat) (c : Rat), prodRat A (fun _ => c) = c ^ A.length := by
    intro A c; induction A with | nil => rw [List.length_nil, Rat.pow_zero]; rfl | cons _ _ ih => simp only [prodRat, List.length_cons, ih, Rat.pow_succ]; grind
  have hprod_congr : ∀ (A : List Nat) (f g : Nat → Rat), (∀ x ∈ A, f x = g x) → prodRat A f = prodRat A g := by
    intro A f g h; induction A with | nil => rfl | cons x xs ih => simp only [prodRat, h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]
  have hdiff : ∀ i : Nat, tVal r k - tVal r i = ((k : Rat) - (i : Rat)) * ((2 * r : Nat) : Rat)⁻¹ := by
    intro i; unfold tVal; rw [Rat.div_def, Rat.div_def]; grind
  have hden_eq : lagDen r k = prodRat (lagOthers r k) (fun i => (k : Rat) - (i : Rat)) * (((2 * r : Nat) : Rat)⁻¹) ^ r := by
    unfold lagDen
    rw [hprod_congr _ _ _ (fun i _ => hdiff i), hprod_mul, hprod_const, lagOthers_length hk]
  -- Evaluate left factor `∏_{i < k} (k - i) = k!` and right factor `∏_{j < r - k} (-(j + 1)) = (-1)^{r - k} (r - k)!`!
  have hleft : prodRat (List.range k) (fun i => (k : Rat) - (i : Rat)) = (fact k : Rat) := by
    have hgen : ∀ m : Nat, prodRat (List.range m) (fun i => (m : Rat) - (i : Rat)) = (fact m : Rat) := by
      intro m; induction m with
      | zero => rfl
      | succ m ih =>
        rw [range_succ_eq_cons m, prodRat]
        have hmap : ∀ (L : List Nat) (g : Nat → Nat) (f : Nat → Rat), prodRat (L.map g) f = prodRat L (fun x => f (g x)) := by
          intro L g f; induction L with | nil => rfl | cons _ _ ihl => simp [prodRat, ihl]
        rw [hmap]
        have hcon : prodRat (List.range m) (fun x => ((m + 1 : Nat) : Rat) - ((x + 1 : Nat) : Rat)) =
            prodRat (List.range m) (fun x => (m : Rat) - (x : Rat)) := by
          apply hprod_congr; intro x _; rw [Rat.natCast_add, Rat.natCast_add]; grind
        rw [hcon, ih]
        have hsub0 : ((m + 1 : Nat) : Rat) - ((0 : Nat) : Rat) = ((m + 1 : Nat) : Rat) := by grind
        rw [hsub0]
        change ((m + 1 : Nat) : Rat) * (fact m : Rat) = (((m + 1) * fact m : Nat) : Rat)
        rw [Rat.natCast_mul]
    exact hgen k
  have hright_sq : prodRat ((List.range (r - k)).map (fun j => k + 1 + j)) (fun i => (k : Rat) - (i : Rat)) *
      prodRat ((List.range (r - k)).map (fun j => k + 1 + j)) (fun i => (k : Rat) - (i : Rat)) =
      ((fact (r - k) : Nat) : Rat) * ((fact (r - k) : Nat) : Rat) := by
    have hmap : ∀ (L : List Nat) (g : Nat → Nat) (f : Nat → Rat), prodRat (L.map g) f = prodRat L (fun x => f (g x)) := by
      intro L g f; induction L with | nil => rfl | cons _ _ ihl => simp [prodRat, ihl]
    rw [hmap]
    have hgen : ∀ m : Nat, prodRat (List.range m) (fun j => (k : Rat) - ((k + 1 + j : Nat) : Rat)) *
        prodRat (List.range m) (fun j => (k : Rat) - ((k + 1 + j : Nat) : Rat)) =
        (fact m : Rat) * (fact m : Rat) := by
      intro m; induction m with
      | zero => simp [prodRat, fact]
      | succ m ih =>
        rw [List.range_succ, hprod_app]
        simp only [prodRat, Rat.mul_one]
        have hterm : (k : Rat) - ((k + 1 + m : Nat) : Rat) = -((m + 1 : Nat) : Rat) := by
          have : k + 1 + m = k + (m + 1) := by omega
          rw [this, Rat.natCast_add]; grind
        rw [hterm]
        have hf : ((fact (m + 1) : Nat) : Rat) = ((m + 1 : Nat) : Rat) * (fact m : Rat) := by
          change (((m + 1) * fact m : Nat) : Rat) = _; rw [Rat.natCast_mul]
        rw [hf]
        have hsq : (-((m + 1 : Nat) : Rat)) * (-((m + 1 : Nat) : Rat)) = ((m + 1 : Nat) : Rat) * ((m + 1 : Nat) : Rat) := by grind
        have hre : (prodRat (List.range m) (fun j => (k : Rat) - ((k + 1 + j : Nat) : Rat)) * -((m + 1 : Nat) : Rat)) *
            (prodRat (List.range m) (fun j => (k : Rat) - ((k + 1 + j : Nat) : Rat)) * -((m + 1 : Nat) : Rat)) =
            (prodRat (List.range m) (fun j => (k : Rat) - ((k + 1 + j : Nat) : Rat)) *
             prodRat (List.range m) (fun j => (k : Rat) - ((k + 1 + j : Nat) : Rat))) *
            (-((m + 1 : Nat) : Rat) * -((m + 1 : Nat) : Rat)) := by grind
        rw [hre, ih, hsq]; grind
    exact hgen (r - k)
  have hinv_pow : (((2 * r : Nat) : Rat)⁻¹) ^ r = (((2 * r : Nat) : Rat) ^ r)⁻¹ := by
    have hgen : ∀ m : Nat, (((2 * r : Nat) : Rat)⁻¹) ^ m = (((2 * r : Nat) : Rat) ^ m)⁻¹ := by
      intro m; induction m with
      | zero => rw [Rat.pow_zero, Rat.pow_zero]; grind
      | succ m ih =>
        rw [Rat.pow_succ, Rat.pow_succ, ih]
        have hne1 : ((2 * r : Nat) : Rat) ^ m ≠ 0 := by
          clear ih
          induction m with
          | zero => rw [Rat.pow_zero]; decide
          | succ j ihj => rw [Rat.pow_succ]; intro h; apply ihj; have := congrArg (· * ((2 * r : Nat) : Rat)⁻¹) h; rw [Rat.mul_assoc, Rat.mul_inv_cancel _ h2r_ne, Rat.mul_one, Rat.zero_mul] at this; exact this
        have hmul : ((((2 * r : Nat) : Rat) ^ m)⁻¹ * ((2 * r : Nat) : Rat)⁻¹) * (((2 * r : Nat) : Rat) ^ m * ((2 * r : Nat) : Rat)) = 1 := by
          calc ((((2 * r : Nat) : Rat) ^ m)⁻¹ * ((2 * r : Nat) : Rat)⁻¹) * (((2 * r : Nat) : Rat) ^ m * ((2 * r : Nat) : Rat))
              = ((((2 * r : Nat) : Rat) ^ m)⁻¹ * ((2 * r : Nat) : Rat) ^ m) * (((2 * r : Nat) : Rat)⁻¹ * ((2 * r : Nat) : Rat)) := by grind
            _ = 1 * 1 := by rw [Rat.inv_mul_cancel _ hne1, Rat.inv_mul_cancel _ h2r_ne]
            _ = 1 := by grind
        have hne_prod : ((2 * r : Nat) : Rat) ^ m * ((2 * r : Nat) : Rat) ≠ 0 := by
          intro h; apply hne1
          have := congrArg (· * ((2 * r : Nat) : Rat)⁻¹) h
          rw [Rat.mul_assoc, Rat.mul_inv_cancel _ h2r_ne, Rat.mul_one, Rat.zero_mul] at this; exact this
        have := congrArg (· * (((2 * r : Nat) : Rat) ^ m * ((2 * r : Nat) : Rat))⁻¹) hmul
        rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hne_prod, Rat.mul_one, Rat.one_mul] at this
        exact this
    exact hgen r
  rw [hden_eq, hothers, hprod_app, hleft, hinv_pow]
  have hcast : ((fact k * fact (r - k) : Nat) : Rat) = (fact k : Rat) * (fact (r - k) : Rat) :=
    Rat.natCast_mul _ _
  rw [hcast, Rat.div_def]
  have hne_pow : ((2 * r : Nat) : Rat) ^ r ≠ 0 := by
    have hpos : (0 : Rat) < ((2 * r : Nat) : Rat) ^ r := by
      have hgen : ∀ j : Nat, (0 : Rat) < ((2 * r : Nat) : Rat) ^ j := fun j => by
        induction j with | zero => rw [Rat.pow_zero]; decide | succ j ihj => rw [Rat.pow_succ]; exact Rat.mul_pos ihj h2r_pos
      exact hgen r
    intro h; rw [h] at hpos; exact Rat.lt_irrefl hpos
  have hinv_sq : (((2 * r : Nat) : Rat) ^ r)⁻¹ * (((2 * r : Nat) : Rat) ^ r)⁻¹ =
      (((2 * r : Nat) : Rat) ^ r * ((2 * r : Nat) : Rat) ^ r)⁻¹ := by
    have hne_sq : ((2 * r : Nat) : Rat) ^ r * ((2 * r : Nat) : Rat) ^ r ≠ 0 := by
      intro h; apply hne_pow
      have := congrArg (· * (((2 * r : Nat) : Rat) ^ r)⁻¹) h
      rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hne_pow, Rat.mul_one, Rat.zero_mul] at this; exact this
    have h1 : ((((2 * r : Nat) : Rat) ^ r)⁻¹ * (((2 * r : Nat) : Rat) ^ r)⁻¹) *
        (((2 * r : Nat) : Rat) ^ r * ((2 * r : Nat) : Rat) ^ r) = 1 := by
      calc ((((2 * r : Nat) : Rat) ^ r)⁻¹ * (((2 * r : Nat) : Rat) ^ r)⁻¹) * (((2 * r : Nat) : Rat) ^ r * ((2 * r : Nat) : Rat) ^ r)
          = ((((2 * r : Nat) : Rat) ^ r)⁻¹ * ((2 * r : Nat) : Rat) ^ r) * ((((2 * r : Nat) : Rat) ^ r)⁻¹ * ((2 * r : Nat) : Rat) ^ r) := by grind
        _ = 1 * 1 := by rw [Rat.inv_mul_cancel _ hne_pow]
        _ = 1 := by grind
    have := congrArg (· * (((2 * r : Nat) : Rat) ^ r * ((2 * r : Nat) : Rat) ^ r)⁻¹) h1
    rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hne_sq, Rat.mul_one, Rat.one_mul] at this
    exact this
  let Rprod := prodRat ((List.range (r - k)).map (fun j => k + 1 + j)) (fun i => (k : Rat) - (i : Rat))
  have hRsq : Rprod * Rprod = (fact (r - k) : Rat) * (fact (r - k) : Rat) := hright_sq
  calc ((fact k : Rat) * Rprod * (((2 * r : Nat) : Rat) ^ r)⁻¹) * ((fact k : Rat) * Rprod * (((2 * r : Nat) : Rat) ^ r)⁻¹)
      = ((fact k : Rat) * (fact k : Rat)) * (Rprod * Rprod) * ((((2 * r : Nat) : Rat) ^ r)⁻¹ * (((2 * r : Nat) : Rat) ^ r)⁻¹) := by grind
    _ = ((fact k : Rat) * (fact k : Rat)) * ((fact (r - k) : Rat) * (fact (r - k) : Rat)) * (((2 * r : Nat) : Rat) ^ r * ((2 * r : Nat) : Rat) ^ r)⁻¹ := by rw [hRsq, hinv_sq]
    _ = ((fact k : Rat) * (fact (r - k) : Rat) * ((fact k : Rat) * (fact (r - k) : Rat))) * (((2 * r : Nat) : Rat) ^ r * ((2 * r : Nat) : Rat) ^ r)⁻¹ := by grind

theorem lagDen_ne_zero {r k : Nat} (hr : 1 ≤ r) (hk : k ≤ r) : lagDen r k ≠ 0 := by
  intro h0
  have hsq := lagDen_sq_eq hr hk
  rw [h0, Rat.zero_mul] at hsq
  have hfact_pos : ∀ m, 0 < fact m := fun m => by
    induction m with | zero => decide | succ m ih => exact Nat.mul_pos (Nat.succ_pos m) ih
  have hnum_pos : (0 : Rat) < ((fact k * fact (r - k) : Nat) : Rat) * ((fact k * fact (r - k) : Nat) : Rat) := by
    have hf : (0 : Rat) < ((fact k * fact (r - k) : Nat) : Rat) :=
      rat_pos_of_nat (Nat.mul_pos (hfact_pos k) (hfact_pos (r - k)))
    exact Rat.mul_pos hf hf
  have hden_pos : (0 : Rat) < ((2 * r : Nat) : Rat) ^ r * ((2 * r : Nat) : Rat) ^ r := by
    have h2r : (0 : Rat) < ((2 * r : Nat) : Rat) := rat_pos_of_nat (by omega)
    have hpow : (0 : Rat) < ((2 * r : Nat) : Rat) ^ r := by
      have hgen : ∀ j : Nat, (0 : Rat) < ((2 * r : Nat) : Rat) ^ j := fun j => by
        induction j with | zero => rw [Rat.pow_zero]; decide | succ j ihj => rw [Rat.pow_succ]; exact Rat.mul_pos ihj h2r
      exact hgen r
    exact Rat.mul_pos hpow hpow
  rw [Rat.div_def] at hsq
  have hpos : (0 : Rat) < (((fact k * fact (r - k) : Nat) : Rat) * ((fact k * fact (r - k) : Nat) : Rat)) *
      (((2 * r : Nat) : Rat) ^ r * ((2 * r : Nat) : Rat) ^ r)⁻¹ :=
    Rat.mul_pos hnum_pos (Rat.inv_pos.mpr hden_pos)
  rw [← hsq] at hpos; exact Rat.lt_irrefl hpos

theorem lagPoly_eval_delta {r k j : Nat} (hr : 1 ≤ r) (hk : k ≤ r) (hj : j ≤ r) :
    polyEval (lagPoly r k) (tVal r j) = if j = k then 1 else 0 := by
  unfold lagPoly lagNumPoly
  rw [polyEval_scale, prodLinPoly_eval]
  have hmap : ∀ (L : List Nat) (g : Nat → Rat) (f : Rat → Rat), prodRat (L.map g) f = prodRat L (fun x => f (g x)) := by
    intro L g f; induction L with | nil => rfl | cons _ _ ih => simp [prodRat, ih]
  rw [hmap]
  by_cases hjk : j = k
  · subst hjk; simp only [ite_true]
    exact Rat.inv_mul_cancel _ (lagDen_ne_zero hr hk)
  · simp only [hjk, ite_false]
    have hj_mem : j ∈ lagOthers r k := by
      unfold lagOthers; rw [List.mem_filter]
      exact ⟨List.mem_range.mpr (by omega), by simp [hjk]⟩
    have hzero : prodRat (lagOthers r k) (fun i => tVal r j - tVal r i) = 0 := by
      have hgen : ∀ (L : List Nat), j ∈ L → prodRat L (fun i => tVal r j - tVal r i) = 0 := by
        intro L; induction L with
        | nil => intro h; cases h
        | cons x xs ih =>
          intro hmem; rcases List.mem_cons.mp hmem with rfl | hxs
          · simp only [prodRat]; grind
          · simp [prodRat, ih hxs]
      exact hgen _ hj_mem
    rw [hzero, Rat.mul_zero]

/-- **Exact Lagrange Delta Matrix Identity**:
    For all `r ≥ 1` and `m, d ≤ r`, `∑_{k=0}^r ℓ_{k, m} * t_k^d = δ_{m, d}`! -/
theorem lagrange_delta_sum {r m d : Nat} (hr : 1 ≤ r) (_hm : m ≤ r) (hd : d ≤ r) :
    sumRat (List.range (r + 1)) (fun k => lagPolyCoeff r k m * (tVal r k) ^ d) =
      if m = d then 1 else 0 := by
  -- Build polynomial `P(t) = t^d - ∑_{k=0}^r t_k^d * ℓ_k(t)` (length `≤ r + 1`), vanishing at all `r + 1` grid points!
  let sumLag (L : List Nat) : List Rat :=
    L.foldl (fun acc k => polyAdd acc (polyScale ((tVal r k) ^ d) (lagPoly r k))) []
  have hsumLag_props : ∀ (L : List Nat), (∀ k ∈ L, k ≤ r) →
      (sumLag L).length ≤ r + 1 ∧
      (∀ x, polyEval (sumLag L) x = sumRat L (fun k => (tVal r k) ^ d * polyEval (lagPoly r k) x)) ∧
      (∀ idx, (sumLag L).getD idx 0 = sumRat L (fun k => (tVal r k) ^ d * lagPolyCoeff r k idx)) := by
    intro L hL
    have hgen : ∀ (M : List Nat) (acc : List Rat), (∀ k ∈ M, k ≤ r) → acc.length ≤ r + 1 →
        (M.foldl (fun a k => polyAdd a (polyScale ((tVal r k) ^ d) (lagPoly r k))) acc).length ≤ r + 1 ∧
        (∀ x, polyEval (M.foldl (fun a k => polyAdd a (polyScale ((tVal r k) ^ d) (lagPoly r k))) acc) x =
          polyEval acc x + sumRat M (fun k => (tVal r k) ^ d * polyEval (lagPoly r k) x)) ∧
        (∀ idx, (M.foldl (fun a k => polyAdd a (polyScale ((tVal r k) ^ d) (lagPoly r k))) acc).getD idx 0 =
          acc.getD idx 0 + sumRat M (fun k => (tVal r k) ^ d * lagPolyCoeff r k idx)) := by
      intro M; induction M with
      | nil => intro acc _ hlen; exact ⟨hlen, fun x => by simp only [List.foldl_nil, sumRat, Rat.add_zero], fun idx => by simp only [List.foldl_nil, sumRat, Rat.add_zero]⟩
      | cons k ks ih =>
        intro acc hM hlen
        have hk : k ≤ r := hM k (List.mem_cons_self ..)
        have hlag_len : (polyScale ((tVal r k) ^ d) (lagPoly r k)).length ≤ r + 1 := by
          unfold lagPoly lagNumPoly
          rw [polyScale_length, polyScale_length]
          have h1 := prodLinPoly_length_le ((lagOthers r k).map (tVal r))
          rw [List.length_map, lagOthers_length hk] at h1; exact h1
        have hnext_len : (polyAdd acc (polyScale ((tVal r k) ^ d) (lagPoly r k))).length ≤ r + 1 := by
          have := polyAdd_length_le acc (polyScale ((tVal r k) ^ d) (lagPoly r k)); omega
        obtain ⟨hl, hev, hget⟩ := ih (polyAdd acc (polyScale ((tVal r k) ^ d) (lagPoly r k)))
          (fun y hy => hM y (List.mem_cons_of_mem k hy)) hnext_len
        refine ⟨hl, fun x => ?_, fun idx => ?_⟩
        · simp only [List.foldl_cons, hev x, polyEval_add, polyEval_scale, sumRat]; grind
        · simp only [List.foldl_cons, hget idx, polyAdd_getD, polyScale_getD, sumRat, lagPolyCoeff]; grind
    obtain ⟨hl, hev, hget⟩ := hgen L [] hL (by simp)
    exact ⟨hl, fun x => by have h := hev x; simp only [polyEval, Rat.zero_add] at h; exact h,
           fun idx => by have h := hget idx; simp only [List.getD_nil, Rat.zero_add] at h; exact h⟩
  have hL := hsumLag_props (List.range (r + 1)) (fun k hk => by rw [List.mem_range] at hk; omega)
  let P := polyAdd (polyMonom d) (polyScale (-1) (sumLag (List.range (r + 1))))
  have hPlen : P.length ≤ r + 1 := by
    have h1 := polyAdd_length_le (polyMonom d) (polyScale (-1) (sumLag (List.range (r + 1))))
    rw [polyMonom_length, polyScale_length] at h1
    have h2 := hL.1
    dsimp only [P]; omega
  have hnd : (tGrid r).Nodup := by
    rw [tGrid_eq_map_tVal]
    exact nodup_map_of_inj (fun _ _ h => tVal_inj hr h) List.nodup_range
  have hroots : ∀ x ∈ tGrid r, polyEval P x = 0 := by
    intro x hx
    rw [tGrid_eq_map_tVal, List.mem_map] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    rw [List.mem_range] at hj
    dsimp only [P]
    rw [polyEval_add, polyMonom_eval, polyEval_scale, hL.2.1]
    have hsingle : sumRat (List.range (r + 1)) (fun k => (tVal r k) ^ d * polyEval (lagPoly r k) (tVal r j)) =
        (tVal r j) ^ d := by
      have hcon : sumRat (List.range (r + 1)) (fun k => (tVal r k) ^ d * polyEval (lagPoly r k) (tVal r j)) =
          sumRat (List.range (r + 1)) (fun k => if k = j then (tVal r j) ^ d else 0) := by
        apply sumRat_congr; intro k hk
        rw [List.mem_range] at hk
        rw [lagPoly_eval_delta hr (by omega) (by omega)]
        by_cases hkj : k = j
        · subst hkj; simp
        · have hjk : j ≠ k := fun h => hkj h.symm
          simp [hkj, hjk]
      rw [hcon]
      have hpick : ∀ (L : List Nat), L.Nodup → j ∈ L → sumRat L (fun k => if k = j then (tVal r j) ^ d else 0) = (tVal r j) ^ d := by
        intro L; induction L with
        | nil => intro _ h; cases h
        | cons x xs ihL =>
          intro hnd' hm'; rw [List.nodup_cons] at hnd'
          by_cases hxj : x = j
          · subst hxj
            have h0 : ∀ M : List Nat, x ∉ M → sumRat M (fun k => if k = x then (tVal r x) ^ d else 0) = 0 := by
              intro M; induction M with
              | nil => intro _; rfl
              | cons y ys ihy =>
                intro hni; have hne : y ≠ x := fun h => hni (h ▸ List.mem_cons_self ..)
                simp only [sumRat, hne, ite_false, Rat.zero_add, ihy (fun h => hni (List.mem_cons_of_mem y h))]
            simp only [sumRat, ite_true, h0 xs hnd'.1, Rat.add_zero]
          · have hm'' : j ∈ xs := by rcases List.mem_cons.mp hm' with rfl | h; exact absurd rfl hxj; exact h
            simp only [sumRat, hxj, ite_false, Rat.zero_add, ihL hnd'.2 hm'']
      exact hpick (List.range (r + 1)) List.nodup_range (List.mem_range.mpr hj)
    rw [hsingle]; grind
  have hP0 := poly_zero_of_roots (tGrid r) P hnd (by rw [tGrid_length]; exact hPlen) hroots m
  dsimp only [P] at hP0
  rw [polyAdd_getD, polyMonom_getD, polyScale_getD, hL.2.2 m] at hP0
  have hswap : sumRat (List.range (r + 1)) (fun k => lagPolyCoeff r k m * (tVal r k) ^ d) =
      sumRat (List.range (r + 1)) (fun k => (tVal r k) ^ d * lagPolyCoeff r k m) :=
    sumRat_congr (fun k _ => Rat.mul_comm _ _)
  rw [hswap]; grind

/-- Exact Lagrange coefficient extraction for any `C`-valued polynomial of degree `≤ r`! -/
theorem lagrange_coeff_extract_C {r m : Nat} (hr : 1 ≤ r) (hm : m ≤ r) (a : Nat → C) :
    sumC (List.range (r + 1)) (fun k =>
      C.ofRat (lagPolyCoeff r k m) *
        sumC (List.range (r + 1)) (fun d => C.ofRat ((tVal r k) ^ d) * a d)) = a m := by
  have h1 : sumC (List.range (r + 1)) (fun k =>
        C.ofRat (lagPolyCoeff r k m) *
          sumC (List.range (r + 1)) (fun d => C.ofRat ((tVal r k) ^ d) * a d)) =
      sumC (List.range (r + 1)) (fun d =>
        C.ofRat (sumRat (List.range (r + 1)) (fun k => lagPolyCoeff r k m * (tVal r k) ^ d)) * a d) := by
    have hpush : sumC (List.range (r + 1)) (fun k =>
          C.ofRat (lagPolyCoeff r k m) *
            sumC (List.range (r + 1)) (fun d => C.ofRat ((tVal r k) ^ d) * a d)) =
        sumC (List.range (r + 1)) (fun k => sumC (List.range (r + 1)) (fun d =>
          C.ofRat (lagPolyCoeff r k m * (tVal r k) ^ d) * a d)) := by
      apply sumC_congr; intro k _
      rw [← sumC_mul_left]
      apply sumC_congr; intro d _
      rw [← C.mul_assoc, C.ofRat_mul_eq]
    rw [hpush, sumC_swap]
    apply sumC_congr; intro d _
    have hsumC_rat : ∀ (L : List Nat) (f : Nat → Rat),
        sumC L (fun k => C.ofRat (f k) * a d) = C.ofRat (sumRat L f) * a d := by
      intro L f; induction L with
      | nil => change 0 = 0 * a d; rw [C.zero_mul]
      | cons _ _ ih => simp only [sumC, sumRat, ih, C.ofRat_add_eq, C.add_mul]
    exact hsumC_rat (List.range (r + 1)) (fun k => lagPolyCoeff r k m * (tVal r k) ^ d)
  rw [h1]
  have hcon : sumC (List.range (r + 1)) (fun d =>
        C.ofRat (sumRat (List.range (r + 1)) (fun k => lagPolyCoeff r k m * (tVal r k) ^ d)) * a d) =
      sumC (List.range (r + 1)) (fun d => if d = m then a m else 0) := by
    apply sumC_congr; intro d hd
    rw [List.mem_range] at hd
    rw [lagrange_delta_sum hr hm (by omega)]
    by_cases hdm : d = m
    · subst hdm; simp only [ite_true]; exact C.one_mul (a d)
    · have hmd : m ≠ d := fun h => hdm h.symm
      simp only [hdm, hmd, ite_false]; exact C.zero_mul (a d)
  rw [hcon]
  have hpick : ∀ (L : List Nat), L.Nodup → m ∈ L → sumC L (fun d => if d = m then a m else 0) = a m := by
    intro L; induction L with
    | nil => intro _ h; cases h
    | cons x xs ihL =>
      intro hnd' hm'; rw [List.nodup_cons] at hnd'
      by_cases hxm : x = m
      · subst hxm
        have h0 : ∀ M : List Nat, x ∉ M → sumC M (fun d => if d = x then a x else 0) = 0 := by
          intro M; induction M with
          | nil => intro _; rfl
          | cons y ys ihy =>
            intro hni; have hne : y ≠ x := fun h => hni (h ▸ List.mem_cons_self ..)
            simp [sumC, hne, C.zero_add, ihy (fun h => hni (List.mem_cons_of_mem y h))]
        simp [sumC, h0 xs hnd'.1, C.add_zero]
      · have hm'' : m ∈ xs := by rcases List.mem_cons.mp hm' with rfl | h; exact absurd rfl hxm; exact h
        simp [sumC, hxm, C.zero_add, ihL hnd'.2 hm'']
  exact hpick (List.range (r + 1)) List.nodup_range (List.mem_range.mpr (by omega))

/-- Central binomial coefficient `binom r (r / 2)` and closed-form Lagrange bound `L_sq_bound r`. -/
def maxBinom (r : Nat) : Nat := binom r (r / 2)

theorem binom_mul_succ (n k : Nat) : binom n (k + 1) * (k + 1) = binom n k * (n - k) := by
  induction n generalizing k with
  | zero => simp [binom]
  | succ n ih =>
    cases k with
    | zero =>
      have h1 : ∀ m : Nat, binom (m + 1) 1 = m + 1 := by
        intro m; induction m with
        | zero => rfl
        | succ j ihj =>
          change binom (j + 1) 0 + binom (j + 1) 1 = j + 2
          rw [ihj]; simp [binom]; omega
      rw [h1 n]; simp [binom]
    | succ k' =>
      rw [Nat.succ_sub_succ_eq_sub]
      change (binom n (k' + 1) + binom n (k' + 2)) * (k' + 2) = (binom n k' + binom n (k' + 1)) * (n - k')
      have h1 := ih k'
      have h2 := ih (k' + 1)
      by_cases hkn : k' + 1 ≤ n
      · have hsub : n - k' = (n - (k' + 1)) + 1 := by omega
        have hk2 : k' + 2 = (k' + 1) + 1 := rfl
        have hstep : binom n (k' + 1) * (k' + 2) = binom n (k' + 1) * (k' + 1) + binom n (k' + 1) := by
          rw [hk2, Nat.mul_add, Nat.mul_one]
        rw [Nat.add_mul, h2, hstep, h1, Nat.add_mul, hsub, Nat.mul_add (binom n k'), Nat.mul_one, Nat.mul_add (binom n (k' + 1)), Nat.mul_one]
        omega
      · have hb1 : binom n (k' + 1) = 0 := by
          have hgt : ∀ a b, a < b → binom a b = 0 := by
            intro a; induction a with
            | zero => intro b hb; cases b with | zero => omega | succ _ => rfl
            | succ a iha => intro b hb; cases b with | zero => omega | succ b' => change binom a b' + binom a (b' + 1) = 0; rw [iha b' (by omega), iha (b' + 1) (by omega)]
          exact hgt n (k' + 1) (by omega)
        have hb2 : binom n (k' + 2) = 0 := by
          have hgt : ∀ a b, a < b → binom a b = 0 := by
            intro a; induction a with
            | zero => intro b hb; cases b with | zero => omega | succ _ => rfl
            | succ a iha => intro b hb; cases b with | zero => omega | succ b' => change binom a b' + binom a (b' + 1) = 0; rw [iha b' (by omega), iha (b' + 1) (by omega)]
          exact hgt n (k' + 2) (by omega)
        have hz : n - k' = 0 := by omega
        simp [hb1, hb2, hz]

theorem binom_le_maxBinom (r m : Nat) : binom r m ≤ maxBinom r := by
  unfold maxBinom
  by_cases hle : m ≤ r / 2
  · have hinc : ∀ d : Nat, m + d ≤ r / 2 → binom r m ≤ binom r (m + d) := by
      intro d; induction d with
      | zero => intro _; exact Nat.le_refl _
      | succ d ih =>
        intro hd
        have hstep : binom r (m + d) ≤ binom r (m + d + 1) := by
          have heq := binom_mul_succ r (m + d)
          have hcmp : (m + d) + 1 ≤ r - (m + d) := by omega
          have h1 : binom r (m + d) * ((m + d) + 1) ≤ binom r (m + d) * (r - (m + d)) :=
            Nat.mul_le_mul_left _ hcmp
          rw [← heq] at h1
          exact Nat.le_of_mul_le_mul_right h1 (Nat.succ_pos _)
        exact Nat.le_trans (ih (by omega)) hstep
    have := hinc (r / 2 - m) (by omega)
    rwa [Nat.add_sub_of_le hle] at this
  · have hge : r / 2 ≤ m := by omega
    have hdec : ∀ d : Nat, binom r (r / 2 + d) ≤ binom r (r / 2) := by
      intro d; induction d with
      | zero => exact Nat.le_refl _
      | succ d ih =>
        have hstep : binom r (r / 2 + d + 1) ≤ binom r (r / 2 + d) := by
          have heq := binom_mul_succ r (r / 2 + d)
          have hcmp : r - (r / 2 + d) ≤ (r / 2 + d) + 1 := by omega
          have h1 : binom r (r / 2 + d) * (r - (r / 2 + d)) ≤ binom r (r / 2 + d) * ((r / 2 + d) + 1) :=
            Nat.mul_le_mul_left _ hcmp
          rw [← heq] at h1
          exact Nat.le_of_mul_le_mul_right h1 (Nat.succ_pos _)
        exact Nat.le_trans hstep ih
    have := hdec (m - r / 2)
    rwa [Nat.add_sub_of_le hge] at this

/-- Exact closed-form rational Lagrange constant `L_sq_bound r`, identical to `verify_all_order_lasserre.py`! -/
def invFactPairSqSum (r : Nat) : Rat :=
  sumRat (List.range (r + 1)) (fun k =>
    (((fact k * fact (r - k) : Nat) : Rat) * ((fact k * fact (r - k) : Nat) : Rat))⁻¹)

def L_sq_bound (r : Nat) : Rat :=
  ((r + 1 : Nat) : Rat) *
    (((maxBinom r : Nat) : Rat) * ((maxBinom r : Nat) : Rat)) *
    (((2 * r : Nat) : Rat) ^ r * ((2 * r : Nat) : Rat) ^ r) *
    invFactPairSqSum r

theorem L_sq_bound_pos {r : Nat} (hr : 1 ≤ r) : (0 : Rat) < L_sq_bound r := by
  unfold L_sq_bound invFactPairSqSum
  have hr1 : (0 : Rat) < ((r + 1 : Nat) : Rat) := rat_pos_of_nat (by omega)
  have hmb : (0 : Rat) < (maxBinom r : Rat) := by
    have h1 : 1 ≤ maxBinom r := by
      have := binom_le_maxBinom r 0; simpa [binom] using this
    exact rat_pos_of_nat (by omega)
  have h2r : (0 : Rat) < ((2 * r : Nat) : Rat) := rat_pos_of_nat (by omega)
  have hpow : (0 : Rat) < ((2 * r : Nat) : Rat) ^ r := by
    have hgen : ∀ j : Nat, (0 : Rat) < ((2 * r : Nat) : Rat) ^ j := fun j => by
      induction j with | zero => rw [Rat.pow_zero]; decide | succ j ih => rw [Rat.pow_succ]; exact Rat.mul_pos ih h2r
    exact hgen r
  have hsum : (0 : Rat) < sumRat (List.range (r + 1)) (fun k =>
      (((fact k * fact (r - k) : Nat) : Rat) * ((fact k * fact (r - k) : Nat) : Rat))⁻¹) := by
    have hfact_pos : ∀ m, 0 < fact m := fun m => by
      induction m with | zero => decide | succ m ih => exact Nat.mul_pos (Nat.succ_pos m) ih
    have h0mem : 0 ∈ List.range (r + 1) := List.mem_range.mpr (Nat.succ_pos r)
    have hterm_pos : ∀ k, (0 : Rat) < (((fact k * fact (r - k) : Nat) : Rat) * ((fact k * fact (r - k) : Nat) : Rat))⁻¹ := fun k => by
      have hf : (0 : Rat) < ((fact k * fact (r - k) : Nat) : Rat) :=
        rat_pos_of_nat (Nat.mul_pos (hfact_pos k) (hfact_pos (r - k)))
      exact Rat.inv_pos.mpr (Rat.mul_pos hf hf)
    have hle := sumRat_le_of_mem (f := fun k => (((fact k * fact (r - k) : Nat) : Rat) * ((fact k * fact (r - k) : Nat) : Rat))⁻¹)
      h0mem (fun k _ => Rat.le_of_lt (hterm_pos k))
    have ht0 := hterm_pos 0; grind
  exact Rat.mul_pos (Rat.mul_pos (Rat.mul_pos hr1 (Rat.mul_pos hmb hmb)) (Rat.mul_pos hpow hpow)) hsum

/-- **Exact Lagrange Squared-Sum Bound**:
    `((r + 1) : Rat) * ∑_{k=0}^r (lagPolyCoeff r k m)^2 ≤ L_sq_bound r` for all `r ≥ 1`, `m`! -/
theorem sumRat_lagPolyCoeff_sq_le {r : Nat} (hr : 1 ≤ r) (m : Nat) :
    ((r + 1 : Nat) : Rat) * sumRat (List.range (r + 1)) (fun k => lagPolyCoeff r k m * lagPolyCoeff r k m) ≤
      L_sq_bound r := by
  unfold L_sq_bound invFactPairSqSum
  have h1 : sumRat (List.range (r + 1)) (fun k => lagPolyCoeff r k m * lagPolyCoeff r k m) ≤
      (((maxBinom r : Nat) : Rat) * ((maxBinom r : Nat) : Rat)) *
      (((2 * r : Nat) : Rat) ^ r * ((2 * r : Nat) : Rat) ^ r) *
      sumRat (List.range (r + 1)) (fun k =>
        (((fact k * fact (r - k) : Nat) : Rat) * ((fact k * fact (r - k) : Nat) : Rat))⁻¹) := by
    rw [← sumRat_mul_left]
    apply sumRat_le; intro k hk
    rw [List.mem_range] at hk
    have hk_le : k ≤ r := by omega
    unfold lagPolyCoeff lagPoly
    rw [polyScale_getD]
    have hnum_b := prodLinPoly_coeff_bound ((lagOthers r k).map (tVal r)) (fun t ht => by
      rw [List.mem_map] at ht; obtain ⟨i, hi, rfl⟩ := ht
      unfold lagOthers at hi; rw [List.mem_filter, List.mem_range] at hi
      exact tVal_bounds hr (by omega)) m
    rw [List.length_map, lagOthers_length hk_le] at hnum_b
    have hbin_le : ((binom r m : Nat) : Rat) ≤ (maxBinom r : Rat) :=
      Rat.natCast_le_natCast.mpr (binom_le_maxBinom r m)
    have hnum_sq : (lagNumPoly r k).getD m 0 * (lagNumPoly r k).getD m 0 ≤
        (maxBinom r : Rat) * (maxBinom r : Rat) := by
      have hv_lo : -(maxBinom r : Rat) ≤ (lagNumPoly r k).getD m 0 := by
        have h1 := hnum_b.1; change -(binom r m : Rat) ≤ (lagNumPoly r k).getD m 0 at h1; grind
      have hv_hi : (lagNumPoly r k).getD m 0 ≤ (maxBinom r : Rat) := by
        have h2 := hnum_b.2; change (lagNumPoly r k).getD m 0 ≤ (binom r m : Rat) at h2; grind
      have hdiff : 0 ≤ ((maxBinom r : Rat) - (lagNumPoly r k).getD m 0) * ((maxBinom r : Rat) + (lagNumPoly r k).getD m 0) :=
        Rat.mul_nonneg (by grind) (by grind)
      grind
    have hden_sq := lagDen_sq_eq hr hk_le
    have hden_ne := lagDen_ne_zero hr hk_le
    have hden_inv_sq : (lagDen r k)⁻¹ * (lagDen r k)⁻¹ =
        (((2 * r : Nat) : Rat) ^ r * ((2 * r : Nat) : Rat) ^ r) *
        (((fact k * fact (r - k) : Nat) : Rat) * ((fact k * fact (r - k) : Nat) : Rat))⁻¹ := by
      have hfact_pos : ∀ j, 0 < fact j := fun j => by
        induction j with | zero => decide | succ j ih => exact Nat.mul_pos (Nat.succ_pos j) ih
      have hA_pos : (0 : Rat) < ((fact k * fact (r - k) : Nat) : Rat) * ((fact k * fact (r - k) : Nat) : Rat) := by
        have hf : (0 : Rat) < ((fact k * fact (r - k) : Nat) : Rat) :=
          rat_pos_of_nat (Nat.mul_pos (hfact_pos k) (hfact_pos (r - k)))
        exact Rat.mul_pos hf hf
      have h2r : (0 : Rat) < ((2 * r : Nat) : Rat) := rat_pos_of_nat (by omega)
      have hB_pos : (0 : Rat) < ((2 * r : Nat) : Rat) ^ r * ((2 * r : Nat) : Rat) ^ r := by
        have hpow : (0 : Rat) < ((2 * r : Nat) : Rat) ^ r := by
          have hgen : ∀ j : Nat, (0 : Rat) < ((2 * r : Nat) : Rat) ^ j := fun j => by
            induction j with | zero => rw [Rat.pow_zero]; decide | succ j ihj => rw [Rat.pow_succ]; exact Rat.mul_pos ihj h2r
          exact hgen r
        exact Rat.mul_pos hpow hpow
      have hA_ne : ((fact k * fact (r - k) : Nat) : Rat) * ((fact k * fact (r - k) : Nat) : Rat) ≠ 0 :=
        fun h => by rw [h] at hA_pos; exact Rat.lt_irrefl hA_pos
      have hB_ne : ((2 * r : Nat) : Rat) ^ r * ((2 * r : Nat) : Rat) ^ r ≠ 0 :=
        fun h => by rw [h] at hB_pos; exact Rat.lt_irrefl hB_pos
      have hprod_one : ((lagDen r k)⁻¹ * (lagDen r k)⁻¹) * (lagDen r k * lagDen r k) = 1 := by
        calc ((lagDen r k)⁻¹ * (lagDen r k)⁻¹) * (lagDen r k * lagDen r k)
            = ((lagDen r k)⁻¹ * lagDen r k) * ((lagDen r k)⁻¹ * lagDen r k) := by grind
          _ = 1 * 1 := by rw [Rat.inv_mul_cancel _ hden_ne]
          _ = 1 := by grind
      have hprod_one2 : ((((2 * r : Nat) : Rat) ^ r * ((2 * r : Nat) : Rat) ^ r) *
          (((fact k * fact (r - k) : Nat) : Rat) * ((fact k * fact (r - k) : Nat) : Rat))⁻¹) *
          (lagDen r k * lagDen r k) = 1 := by
        rw [hden_sq, Rat.div_def]
        calc ((((2 * r : Nat) : Rat) ^ r * ((2 * r : Nat) : Rat) ^ r) *
              (((fact k * fact (r - k) : Nat) : Rat) * ((fact k * fact (r - k) : Nat) : Rat))⁻¹) *
            ((((fact k * fact (r - k) : Nat) : Rat) * ((fact k * fact (r - k) : Nat) : Rat)) *
              (((2 * r : Nat) : Rat) ^ r * ((2 * r : Nat) : Rat) ^ r)⁻¹)
            = ((((2 * r : Nat) : Rat) ^ r * ((2 * r : Nat) : Rat) ^ r) * (((2 * r : Nat) : Rat) ^ r * ((2 * r : Nat) : Rat) ^ r)⁻¹) *
              ((((fact k * fact (r - k) : Nat) : Rat) * ((fact k * fact (r - k) : Nat) : Rat))⁻¹ *
                (((fact k * fact (r - k) : Nat) : Rat) * ((fact k * fact (r - k) : Nat) : Rat))) := by grind
          _ = 1 * 1 := by rw [Rat.mul_inv_cancel _ hB_ne, Rat.inv_mul_cancel _ hA_ne]
          _ = 1 := by grind
      have hdd_ne : lagDen r k * lagDen r k ≠ 0 := by
        intro h; apply hden_ne
        have := congrArg (· * (lagDen r k)⁻¹) h
        rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hden_ne, Rat.mul_one, Rat.zero_mul] at this; exact this
      have heq := hprod_one.trans hprod_one2.symm
      have hmul_eq := congrArg (· * (lagDen r k * lagDen r k)⁻¹) heq
      rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hdd_ne, Rat.mul_one,
          Rat.mul_assoc, Rat.mul_inv_cancel _ hdd_ne, Rat.mul_one] at hmul_eq
      exact hmul_eq
    have hnn_inv : 0 ≤ (lagDen r k)⁻¹ * (lagDen r k)⁻¹ := by
      by_cases h : (0 : Rat) ≤ (lagDen r k)⁻¹
      · exact Rat.mul_nonneg h h
      · have hneg : (0 : Rat) ≤ -((lagDen r k)⁻¹) := by grind
        have hmul := Rat.mul_nonneg hneg hneg; grind
    have hmul := Rat.mul_le_mul_of_nonneg_left hnum_sq hnn_inv
    have hlhs : ((lagDen r k)⁻¹ * (lagNumPoly r k).getD m 0) * ((lagDen r k)⁻¹ * (lagNumPoly r k).getD m 0) =
        ((lagDen r k)⁻¹ * (lagDen r k)⁻¹) * ((lagNumPoly r k).getD m 0 * (lagNumPoly r k).getD m 0) := by grind
    rw [hlhs]
    refine Rat.le_trans hmul ?_
    rw [hden_inv_sq]; grind
  have h2 := Rat.mul_le_mul_of_nonneg_left h1 (Rat.natCast_le_natCast.mpr (Nat.zero_le (r + 1)))
  have hrhs : ((r + 1 : Nat) : Rat) *
      (((maxBinom r : Nat) : Rat) * ((maxBinom r : Nat) : Rat) *
        (((2 * r : Nat) : Rat) ^ r * ((2 * r : Nat) : Rat) ^ r) *
        sumRat (List.range (r + 1)) (fun k => (((fact k * fact (r - k) : Nat) : Rat) * ((fact k * fact (r - k) : Nat) : Rat))⁻¹)) =
      ((r + 1 : Nat) : Rat) * (((maxBinom r : Nat) : Rat) * ((maxBinom r : Nat) : Rat)) *
        (((2 * r : Nat) : Rat) ^ r * ((2 * r : Nat) : Rat) ^ r) *
        sumRat (List.range (r + 1)) (fun k => (((fact k * fact (r - k) : Nat) : Rat) * ((fact k * fact (r - k) : Nat) : Rat))⁻¹) := by grind
  rwa [hrhs] at h2

/-! ## Section 2. Sorting, Permutation Counting (`s!`), and Ordered Fourier Sums `T_{s, m}(h; λ)` -/

def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else if y < x then y :: insertSorted x ys else y :: ys

def sortList : List Nat → List Nat
  | [] => []
  | x :: xs => insertSorted x (sortList xs)

theorem mem_insertSorted_iff (x : Nat) : ∀ (L : List Nat) (z : Nat),
    z ∈ insertSorted x L ↔ z = x ∨ z ∈ L := by
  intro L; induction L with
  | nil => intro z; simp [insertSorted]
  | cons y ys ih =>
    intro z; unfold insertSorted
    by_cases hxy : x < y
    · simp [hxy]
    · by_cases hyx : y < x
      · simp only [hxy, hyx, ite_false, ite_true, List.mem_cons, ih z]
        constructor
        · rintro (rfl | rfl | hys); exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr hys)
        · rintro (rfl | rfl | hys); exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr hys)
      · have heq : x = y := by omega
        subst heq; simp [hxy]

theorem insertSorted_pairwise (x : Nat) : ∀ {L : List Nat},
    L.Pairwise (· < ·) → (insertSorted x L).Pairwise (· < ·) := by
  intro L; induction L with
  | nil => intro _; exact List.pairwise_singleton _ _
  | cons y ys ih =>
    intro hL; rw [List.pairwise_cons] at hL
    unfold insertSorted
    by_cases hxy : x < y
    · simp only [hxy, ite_true, List.pairwise_cons]
      refine ⟨fun z hz => ?_, hL.1, hL.2⟩
      rcases List.mem_cons.mp hz with rfl | hys
      · exact hxy
      · exact Nat.lt_trans hxy (hL.1 z hys)
    · by_cases hyx : y < x
      · simp only [hxy, hyx, ite_false, ite_true, List.pairwise_cons]
        refine ⟨fun z hz => ?_, ih hL.2⟩
        rcases (mem_insertSorted_iff x ys z).mp hz with rfl | hys
        · exact hyx
        · exact hL.1 z hys
      · simp only [hxy, hyx, ite_false, List.pairwise_cons]; exact hL

theorem insertSorted_length_of_not_mem (x : Nat) : ∀ {L : List Nat},
    x ∉ L → (insertSorted x L).length = L.length + 1 := by
  intro L; induction L with
  | nil => intro _; rfl
  | cons y ys ih =>
    intro hni; unfold insertSorted
    have hne : x ≠ y := fun h => hni (h ▸ List.mem_cons_self ..)
    have hni' : x ∉ ys := fun h => hni (List.mem_cons_of_mem y h)
    by_cases hxy : x < y
    · simp [hxy]
    · have hyx : y < x := by omega
      simp [hxy, hyx, ih hni']

theorem mem_sortList_iff (L : List Nat) (z : Nat) : z ∈ sortList L ↔ z ∈ L := by
  induction L with
  | nil => simp [sortList]
  | cons x xs ih => simp [sortList, mem_insertSorted_iff, ih]

theorem sortList_pairwise (L : List Nat) : (sortList L).Pairwise (· < ·) := by
  induction L with
  | nil => simp [sortList]
  | cons x xs ih => exact insertSorted_pairwise x ih

theorem sortList_length_of_nodup {L : List Nat} (hnd : L.Nodup) : (sortList L).length = L.length := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [sortList, List.length_cons]
    rw [insertSorted_length_of_not_mem x (fun h => hnd.1 ((mem_sortList_iff xs x).mp h)), ih hnd.2]

theorem sortList_eq_of_mem_iff {A B : List Nat} (hA : A.Pairwise (· < ·)) (hB : B.Pairwise (· < ·))
    (h : ∀ z, z ∈ A ↔ z ∈ B) : A = B := by
  induction A generalizing B with
  | nil => cases B with | nil => rfl | cons b _ => exact absurd ((h b).mpr (List.mem_cons_self ..)) (List.not_mem_nil)
  | cons a as ih =>
    cases B with
    | nil => exact absurd ((h a).mp (List.mem_cons_self ..)) (List.not_mem_nil)
    | cons b bs =>
      rw [List.pairwise_cons] at hA hB
      have hab : a = b := by
        rcases List.mem_cons.mp ((h a).mp (List.mem_cons_self ..)) with rfl | hbs
        · rfl
        · rcases List.mem_cons.mp ((h b).mpr (List.mem_cons_self ..)) with rfl | has
          · rfl
          · have := hA.1 b has; have := hB.1 a hbs; omega
      subst hab; congr 1; apply ih hA.2 hB.2; intro z
      have hz := h z; simp only [List.mem_cons] at hz
      constructor
      · intro h1; rcases hz.mp (Or.inr h1) with rfl | h2; exact absurd (hA.1 z h1) (Nat.lt_irrefl z); exact h2
      · intro h1; rcases hz.mpr (Or.inr h1) with rfl | h2; exact absurd (hB.1 z h1) (Nat.lt_irrefl z); exact h2

theorem sortList_eq_self {H : List Nat} (hH : H.Pairwise (· < ·)) : sortList H = H :=
  sortList_eq_of_mem_iff (sortList_pairwise H) hH (mem_sortList_iff H)

/-- Exact permutation count: for any strictly sorted `H ⊆ [0, N)` of size `s`,
    the number of distinct ordered `s`-tuples `h ∈ tuplesMod N s` with `sortList h = H`
    is **EXACTLY `fact s`**! -/
theorem count_ordered_perms_eq_fact (N : Nat) :
    ∀ (s : Nat) (H : List Nat), H.length = s → H.Pairwise (· < ·) → (∀ v ∈ H, v < N) →
      ((tuplesMod N s).filter (fun h => decide (h.Nodup ∧ sortList h = H))).length = fact s := by
  intro s; induction s with
  | zero =>
    intro H hlen _ _
    cases H with
    | nil => simp [tuplesMod, sortList, fact]
    | cons _ _ => simp at hlen
  | succ s ih =>
    intro H hlen hHpw hHlt
    -- Split `tuplesMod N (s + 1)` by head `v ∈ List.range N`!
    -- Only `v ∈ H` can contribute, and for each `v ∈ H`, the tail must be a distinct `s`-tuple sorting to `diffSorted H [v]`!
    change (((List.range N).flatMap (fun v => (tuplesMod N s).map (v :: ·))).filter
      (fun h => decide (h.Nodup ∧ sortList h = H))).length = (s + 1) * fact s
    rw [List.filter_flatMap, List.length_flatMap]
    have hper_v : ∀ v ∈ List.range N,
        (((tuplesMod N s).map (v :: ·)).filter (fun h => decide (h.Nodup ∧ sortList h = H))).length =
        if v ∈ H then fact s else 0 := by
      intro v hv
      rw [List.filter_map, List.length_map]
      by_cases hvH : v ∈ H
      · simp only [hvH, ite_true]
        let H' := diffSorted H [v]
        have hvpw : ([v] : List Nat).Pairwise (· < ·) := List.pairwise_singleton _ _
        have hH'pw : H'.Pairwise (· < ·) := diffSorted_pairwise hHpw hvpw
        have hH'len : H'.length = s := by
          have h1 := diffSorted_length_add hHpw hvpw (fun z hz => by simp at hz; rwa [hz])
          dsimp only [H']; simp only [List.length_singleton] at h1; omega
        have hH'lt : ∀ u ∈ H', u < N := fun u hu => hHlt u ((mem_diffSorted_iff hHpw hvpw).mp hu).1
        have hfil : (tuplesMod N s).filter (fun rest => decide ((v :: rest).Nodup ∧ sortList (v :: rest) = H)) =
            (tuplesMod N s).filter (fun rest => decide (rest.Nodup ∧ sortList rest = H')) := by
          apply List.filter_congr; intro rest _
          simp only [decide_eq_decide, List.nodup_cons]
          constructor
          · rintro ⟨⟨hvni, hnd⟩, hsort⟩
            refine ⟨hnd, sortList_eq_of_mem_iff (sortList_pairwise rest) hH'pw (fun z => ?_)⟩
            rw [mem_sortList_iff, mem_diffSorted_iff hHpw hvpw, List.mem_singleton]
            constructor
            · intro hzr
              have hne : z ≠ v := fun h => hvni (h ▸ hzr)
              have hzH : z ∈ H := by
                rw [← hsort, mem_sortList_iff]; exact List.mem_cons_of_mem v hzr
              exact ⟨hzH, hne⟩
            · rintro ⟨hzH, hne⟩
              rw [← hsort, mem_sortList_iff, List.mem_cons] at hzH
              rcases hzH with rfl | hzr
              · exact absurd rfl hne
              · exact hzr
          · rintro ⟨hnd, hsort⟩
            have hvni : v ∉ rest := fun h => by
              have hv' : v ∈ H' := by rw [← hsort, mem_sortList_iff]; exact h
              exact ((mem_diffSorted_iff hHpw hvpw).mp hv').2 (List.mem_singleton_self v)
            refine ⟨⟨hvni, hnd⟩, sortList_eq_of_mem_iff (sortList_pairwise (v :: rest)) hHpw (fun z => ?_)⟩
            rw [mem_sortList_iff, List.mem_cons]
            constructor
            · rintro (rfl | hzr)
              · exact hvH
              · have : z ∈ H' := by rw [← hsort, mem_sortList_iff]; exact hzr
                exact ((mem_diffSorted_iff hHpw hvpw).mp this).1
            · intro hzH
              by_cases hzv : z = v
              · exact Or.inl hzv
              · right; rw [← mem_sortList_iff, hsort, mem_diffSorted_iff hHpw hvpw]
                exact ⟨hzH, by simp [hzv]⟩
        change ((tuplesMod N s).filter (fun rest => decide ((v :: rest).Nodup ∧ sortList (v :: rest) = H))).length = fact s
        rw [hfil]
        exact ih H' hH'len hH'pw hH'lt
      · simp only [hvH, ite_false]
        have hempty : (tuplesMod N s).filter (fun rest => decide ((v :: rest).Nodup ∧ sortList (v :: rest) = H)) = [] := by
          apply List.filter_eq_nil_iff.mpr; intro rest _ h
          simp only [decide_eq_true_eq] at h
          apply hvH; rw [← h.2, mem_sortList_iff]; exact List.mem_cons_self ..
        change ((tuplesMod N s).filter (fun rest => decide ((v :: rest).Nodup ∧ sortList (v :: rest) = H))).length = 0
        rw [hempty]; rfl
    have hmap_eq : ((List.range N).map (fun v =>
        (((tuplesMod N s).map (v :: ·)).filter (fun h => decide (h.Nodup ∧ sortList h = H))).length)) =
        (List.range N).map (fun v => if v ∈ H then fact s else 0) :=
      List.map_congr_left hper_v
    rw [hmap_eq]
    have hsum_ind : ∀ (L : List Nat), L.Nodup → (∀ v ∈ H, v ∈ L) →
        (L.map (fun v => if v ∈ H then fact s else 0)).sum = H.length * fact s := by
      intro L hndL hsub
      have hcnt : (L.filter (fun v => decide (v ∈ H))).length = H.length := by
        have hndF : (L.filter (fun v => decide (v ∈ H))).Nodup := hndL.filter _
        have hndH : H.Nodup := hHpw.imp (fun h => Nat.ne_of_lt h)
        -- Equal sets of Nodup lists have equal length!
        have hlen_eq : ∀ (A B : List Nat), A.Nodup → B.Nodup → (∀ z, z ∈ A ↔ z ∈ B) → A.length = B.length := by
          intro A; induction A with
          | nil => intro B _ _ h; cases B with | nil => rfl | cons b _ => exact absurd ((h b).mpr (List.mem_cons_self ..)) (List.not_mem_nil)
          | cons a as iha =>
            intro B hndA hndB h
            rw [List.nodup_cons] at hndA
            have haB : a ∈ B := (h a).mp (List.mem_cons_self ..)
            obtain ⟨B1, B2, rfl⟩ := List.append_of_mem haB
            have hnd12 : (B1 ++ B2).Nodup := by
              have h1 := List.nodup_append.mp hndB; rw [List.nodup_cons] at h1
              exact List.nodup_append.mpr ⟨h1.1, h1.2.1.2, fun u hu v hv => h1.2.2 u hu v (List.mem_cons_of_mem a hv)⟩
            have hani : a ∉ B1 ++ B2 := by
              have h1 := List.nodup_append.mp hndB; rw [List.nodup_cons] at h1
              intro hm; rcases List.mem_append.mp hm with hB1 | hB2
              · exact h1.2.2 a hB1 a (List.mem_cons_self ..) rfl
              · exact h1.2.1.1 hB2
            have heq := iha (B1 ++ B2) hndA.2 hnd12 (fun z => by
              have hz := h z; simp only [List.mem_cons, List.mem_append] at hz ⊢
              constructor
              · intro hzas
                have hne : z ≠ a := fun e => hndA.1 (e ▸ hzas)
                rcases hz.mp (Or.inr hzas) with h1 | rfl | h2
                · exact Or.inl h1
                · exact absurd rfl hne
                · exact Or.inr h2
              · intro hz12
                have hne : z ≠ a := fun e => hani (e ▸ List.mem_append.mpr hz12)
                have hin : z ∈ B1 ∨ z = a ∨ z ∈ B2 := by rcases hz12 with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inr h2)
                rcases hz.mpr hin with rfl | hzas; exact absurd rfl hne; exact hzas)
            simp only [List.length_cons, List.length_append] at heq ⊢; omega
        exact hlen_eq _ _ hndF hndH (fun z => by
          rw [List.mem_filter, decide_eq_true_eq]
          exact ⟨fun h => h.2, fun h => ⟨hsub z h, h⟩⟩)
      have hsum_fil : ∀ (M : List Nat), (M.map (fun v => if v ∈ H then fact s else 0)).sum =
          (M.filter (fun v => decide (v ∈ H))).length * fact s := by
        intro M; induction M with
        | nil => simp
        | cons x xs ihM =>
          by_cases hx : x ∈ H
          · simp [hx, ihM, Nat.add_mul]; omega
          · simp [hx, ihM]
      rw [hsum_fil L, hcnt]
    rw [hsum_ind (List.range N) List.nodup_range (fun v hv => List.mem_range.mpr (hHlt v hv)), hlen]

/-- Ordered-tuple coefficient `b(h, x)`: equals `b (sortList (h ++ x))` if `h ++ x` is Nodup,
    length `≤ r`, and all coordinates `< N`; otherwise `0`. -/
noncomputable def bTuple (N r : Nat) (b : List Nat → R) (h x : List Nat) : R :=
  if (h ++ x).Nodup ∧ (h ++ x).length ≤ r ∧ (∀ v ∈ h ++ x, v < N) then
    b (sortList (h ++ x))
  else 0

/-- Unnormalized ordered Fourier sum `T_{s, m}(h; λ) = ∑_{x ∈ [0, N)^m} b(h, x) ∏_{j < m} χ_{λ_j}(V[x_j])`. -/
noncomputable def fourierT (q r n N : Nat) (V : List (Fin n → Nat)) (b : List Nat → R)
    (m : Nat) (h : List Nat) (lam : Fin r → Fin n → Nat) : C :=
  sumC (tuplesMod N m) (fun x =>
    C.ofR (bTuple N r b h x) *
      prodC (List.finRange m) (fun j =>
        if hlt : j.val < r then chiG q n (lam ⟨j.val, hlt⟩) (V.getD (x.getD j.val 0) (fun _ => 0)) else 1))

/-! ## Section 3. 4th-Root Phase Isolation & Energy Extraction (`extract_T_bound`) -/

/-- Pure combinatorics lemma: if a list `ms ∈ allSlotMaps r m` has length `m ≤ r`,
    and for EVERY `j < m` the phase exponent `phaseExp ms j ≡ 1 (mod 4)` (where `pos j` adds `1`,
    `neg j` adds `3`, `zero` adds `0`), then `ms` is a **permutation** of `[pos 0, ..., pos (m - 1)]`! -/
theorem phase_isolation_perm {r m : Nat} (hm : m ≤ r) {ms : List (SignedSlot r)} (hlen : ms.length = m) :
    let pe (j : Fin r) : Nat :=
      (ms.map (fun s => match s with
        | SignedSlot.zero => 0
        | SignedSlot.pos i => if i = j then 1 else 0
        | SignedSlot.neg i => if i = j then 3 else 0)).sum
    (∀ j : Fin r, (pe j + (if j.val < m then 3 else 0)) % 4 = 0) ↔
    (∀ j : Fin m, SignedSlot.pos ⟨j.val, by omega⟩ ∈ ms) ∧
    (∀ s ∈ ms, ∃ j : Fin m, s = SignedSlot.pos ⟨j.val, by omega⟩) ∧
    ms.Nodup := by
  intro pe
  -- Count `cntPos j` and `cntNeg j` in `ms`!
  let cntPos (j : Fin r) : Nat := (ms.filter (fun s => decide (s = SignedSlot.pos j))).length
  let cntNeg (j : Fin r) : Nat := (ms.filter (fun s => decide (s = SignedSlot.neg j))).length
  have hpe_eq : ∀ j : Fin r, pe j = cntPos j + 3 * cntNeg j := by
    intro j
    have hgen : ∀ (L : List (SignedSlot r)),
        (L.map (fun s => match s with
          | SignedSlot.zero => 0
          | SignedSlot.pos i => if i = j then 1 else 0
          | SignedSlot.neg i => if i = j then 3 else 0)).sum =
        (L.filter (fun s => decide (s = SignedSlot.pos j))).length +
        3 * (L.filter (fun s => decide (s = SignedSlot.neg j))).length := by
      intro L; induction L with
      | nil => simp
      | cons s ss ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        cases s with
        | zero =>
          have h1 : decide (SignedSlot.zero = SignedSlot.pos j) = false := rfl
          have h2 : decide (SignedSlot.zero = SignedSlot.neg j) = false := rfl
          simp only [h1, h2, Bool.false_eq_true, ite_false, Nat.zero_add]; exact ih
        | pos i =>
          have h2 : decide (SignedSlot.pos i = SignedSlot.neg j) = false := rfl
          simp only [h2, Bool.false_eq_true, ite_false]
          by_cases hij : i = j
          · subst hij; simp only [ite_true, decide_true, List.length_cons, ih]; omega
          · have hne : decide (SignedSlot.pos i = SignedSlot.pos j) = false :=
              decide_eq_false (fun h => hij (SignedSlot.pos.inj h))
            simp only [hij, ite_false, hne, Bool.false_eq_true, Nat.zero_add]; exact ih
        | neg i =>
          have h1 : decide (SignedSlot.neg i = SignedSlot.pos j) = false := rfl
          simp only [h1, Bool.false_eq_true, ite_false]
          by_cases hij : i = j
          · subst hij; simp only [ite_true, decide_true, List.length_cons, ih]; omega
          · have hne : decide (SignedSlot.neg i = SignedSlot.neg j) = false :=
              decide_eq_false (fun h => hij (SignedSlot.neg.inj h))
            simp only [hij, ite_false, hne, Bool.false_eq_true, Nat.zero_add]; exact ih
    exact hgen ms
  have hsum_cnt : ((List.finRange r).map (fun j => cntPos j + cntNeg j)).sum ≤ ms.length := by
    have hgen : ∀ (L : List (SignedSlot r)),
        ((List.finRange r).map (fun j =>
          (L.filter (fun s => decide (s = SignedSlot.pos j))).length +
          (L.filter (fun s => decide (s = SignedSlot.neg j))).length)).sum ≤ L.length := by
      intro L; induction L with
      | nil =>
        have h0 : ∀ (A : List (Fin r)), (A.map (fun _ => 0)).sum = 0 := by
          intro A; induction A with | nil => rfl | cons _ _ ihA => simp [ihA]
        simp [h0]
      | cons s ss ih =>
        have hadd : ∀ (A : List (Fin r)) (f1 f2 : Fin r → Nat),
            (A.map (fun j => f1 j + f2 j)).sum = (A.map f1).sum + (A.map f2).sum := by
          intro A f1 f2; induction A with | nil => simp | cons _ _ ihA => simp [ihA]; omega
        have hsingle : ∀ (A : List (Fin r)) (i : Fin r), A.Nodup →
            (A.map (fun j => if i = j then 1 else 0)).sum ≤ 1 := by
          intro A i; induction A with
          | nil => intro _; simp
          | cons a as ihA =>
            intro hnd; rw [List.nodup_cons] at hnd
            simp only [List.map_cons, List.sum_cons]
            by_cases hia : i = a
            · subst hia
              have h0 : ∀ B : List (Fin r), i ∉ B → (B.map (fun j => if i = j then 1 else 0)).sum = 0 := by
                intro B; induction B with
                | nil => intro _; simp
                | cons b bs ihB =>
                  intro hni; have hne : i ≠ b := fun h => hni (h ▸ List.mem_cons_self ..)
                  simp [hne, ihB (fun h => hni (List.mem_cons_of_mem b h))]
              simp [h0 as hnd.1]
            · simp [hia, ihA hnd.2]
        simp only [List.length_cons]
        cases s with
        | zero =>
          have hcon : (List.finRange r).map (fun j =>
                ((SignedSlot.zero :: ss).filter (fun s => decide (s = SignedSlot.pos j))).length +
                ((SignedSlot.zero :: ss).filter (fun s => decide (s = SignedSlot.neg j))).length) =
              (List.finRange r).map (fun j =>
                (ss.filter (fun s => decide (s = SignedSlot.pos j))).length +
                (ss.filter (fun s => decide (s = SignedSlot.neg j))).length) :=
            List.map_congr_left (fun j _ => by simp)
          rw [hcon]; omega
        | pos i =>
          have hcon : (List.finRange r).map (fun j =>
                ((SignedSlot.pos i :: ss).filter (fun s => decide (s = SignedSlot.pos j))).length +
                ((SignedSlot.pos i :: ss).filter (fun s => decide (s = SignedSlot.neg j))).length) =
              (List.finRange r).map (fun j =>
                (if i = j then 1 else 0) +
                ((ss.filter (fun s => decide (s = SignedSlot.pos j))).length +
                 (ss.filter (fun s => decide (s = SignedSlot.neg j))).length)) :=
            List.map_congr_left (fun j _ => by by_cases hij : i = j <;> simp [hij] <;> omega)
          rw [hcon, hadd]
          have h1 := hsingle (List.finRange r) i (List.nodup_finRange r)
          omega
        | neg i =>
          have hcon : (List.finRange r).map (fun j =>
                ((SignedSlot.neg i :: ss).filter (fun s => decide (s = SignedSlot.pos j))).length +
                ((SignedSlot.neg i :: ss).filter (fun s => decide (s = SignedSlot.neg j))).length) =
              (List.finRange r).map (fun j =>
                (if i = j then 1 else 0) +
                ((ss.filter (fun s => decide (s = SignedSlot.pos j))).length +
                 (ss.filter (fun s => decide (s = SignedSlot.neg j))).length)) :=
            List.map_congr_left (fun j _ => by by_cases hij : i = j <;> simp [hij] <;> omega)
          rw [hcon, hadd]
          have h1 := hsingle (List.finRange r) i (List.nodup_finRange r)
          omega
    exact hgen ms
  constructor
  · intro hall
    -- For every `j` with `j.val < m`, `cntPos j + 3 * cntNeg j + 3 ≡ 0 (mod 4)`, so `cntPos j + cntNeg j ≥ 1`!
    have hge1 : ∀ j : Fin r, j.val < m → 1 ≤ cntPos j + cntNeg j := by
      intro j hj
      have h := hall j; rw [hpe_eq j] at h; simp only [hj, ite_true] at h; omega
    -- Sum of `1` over `j.val < m` is ALREADY `m = ms.length`!
    -- Hence EVERY `j < m` has `cntPos j + cntNeg j = 1` (and since `cntPos j + 3 * cntNeg j ≡ 1 (mod 4)`, `cntPos j = 1, cntNeg j = 0`),
    -- and EVERY `j ≥ m` has `cntPos j + cntNeg j = 0`!
    have hsum_ge : ((List.finRange r).map (fun j => if j.val < m then 1 else 0)).sum = m := by
      have hgen : ∀ (n m' : Nat), m' ≤ n → ((List.finRange n).map (fun j => if j.val < m' then 1 else 0)).sum = m' := by
        intro n; induction n with
        | zero => intro m' h; have hm0 : m' = 0 := (by omega); subst hm0; rfl
        | succ n ih =>
          intro m' hmn
          have hfin : List.finRange (n + 1) = (List.finRange n).map Fin.castSucc ++ [⟨n, Nat.lt_succ_self n⟩] := by
            apply List.ext_getElem
            · simp
            · intro i hi1 hi2
              by_cases hin : i < n
              · rw [List.getElem_append_left (by simp; exact hin)]; simp
              · have hie : i = n := by simp at hi1; omega
                subst hie; rw [List.getElem_append_right (by simp)]; simp
          rw [hfin, List.map_append, List.sum_append, List.map_map]
          by_cases hmn' : m' ≤ n
          · have hlast : ¬ (n < m') := by omega
            simp only [List.map_singleton, List.sum_singleton, hlast, ite_false, Nat.add_zero]
            exact ih m' hmn'
          · have hme : m' = n + 1 := by omega
            subst hme
            have hall1 : ∀ (k : Nat) (A : List (Fin k)), (A.map (fun _ => 1)).sum = A.length := by
              intro k A; induction A with | nil => simp | cons _ _ ihA => simp [ihA]; omega
            have hcon : (List.finRange n).map ((fun j : Fin (n + 1) => if j.val < n + 1 then 1 else 0) ∘ Fin.castSucc) =
                (List.finRange n).map (fun _ => 1) :=
              List.map_congr_left (fun j _ => by simp only [Function.comp_def, Fin.val_castSucc]; exact ite_eq_left (by omega))
            rw [hcon, hall1, List.length_finRange]; simp
      exact hgen r m hm
    have htight : ∀ j : Fin r, cntPos j + cntNeg j = if j.val < m then 1 else 0 := by
      have hpoint_ge : ∀ j ∈ List.finRange r, (if j.val < m then 1 else 0) ≤ cntPos j + cntNeg j := by
        intro j _
        by_cases hj : j.val < m
        · simp only [hj, ite_true]; exact hge1 j hj
        · simp [hj]
      have hsum_eq : ((List.finRange r).map (fun j => cntPos j + cntNeg j)).sum =
          ((List.finRange r).map (fun j => if j.val < m then 1 else 0)).sum := by
        have hle_sum : ∀ (A : List (Fin r)) (f g : Fin r → Nat), (∀ x ∈ A, f x ≤ g x) →
            (A.map f).sum ≤ (A.map g).sum := by
          intro A f g hfg; induction A with
          | nil => simp
          | cons x xs ihA => simp only [List.map_cons, List.sum_cons]; have := hfg x (List.mem_cons_self ..); have := ihA (fun y hy => hfg y (List.mem_cons_of_mem x hy)); omega
        have h1 := hle_sum (List.finRange r) _ _ hpoint_ge
        omega
      -- If `∀ x ∈ A, f x ≤ g x` and `∑ f = ∑ g`, then `∀ x ∈ A, g x = f x`!
      have heq_all : ∀ (A : List (Fin r)) (f g : Fin r → Nat),
          (∀ x ∈ A, f x ≤ g x) → (A.map g).sum = (A.map f).sum → ∀ x ∈ A, g x = f x := by
        intro A f g; induction A with
        | nil => intro _ _ _ hx; cases hx
        | cons a as ihA =>
          intro hle hsum x hx
          have hle_sum : ∀ (B : List (Fin r)), (∀ y ∈ B, f y ≤ g y) → (B.map f).sum ≤ (B.map g).sum := by
            intro B hB; induction B with | nil => simp | cons _ _ ihB => simp only [List.map_cons, List.sum_cons]; have := hB _ (List.mem_cons_self ..); have := ihB (fun y hy => hB y (List.mem_cons_of_mem _ hy)); omega
          have h1 := hle a (List.mem_cons_self ..)
          have h2 := hle_sum as (fun y hy => hle y (List.mem_cons_of_mem a hy))
          simp only [List.map_cons, List.sum_cons] at hsum
          rcases List.mem_cons.mp hx with rfl | hxs
          · omega
          · exact ihA (fun y hy => hle y (List.mem_cons_of_mem a hy)) (by omega) x hxs
      intro j; exact heq_all (List.finRange r) _ _ hpoint_ge hsum_eq j (List.mem_finRange j)
    have hpos_exact : ∀ j : Fin r, cntPos j = (if j.val < m then 1 else 0) ∧ cntNeg j = 0 := by
      intro j
      have ht := htight j
      have h := hall j; rw [hpe_eq j] at h
      by_cases hj : j.val < m
      · simp only [hj, ite_true] at ht h ⊢; omega
      · simp only [hj, ite_false] at ht h ⊢; omega
    have hmem_of_cnt : ∀ (s : SignedSlot r), 0 < (ms.filter (fun x => decide (x = s))).length → s ∈ ms := by
      intro s hpos
      have hne : ms.filter (fun x => decide (x = s)) ≠ [] := by
        intro h; rw [h] at hpos; simp at hpos
      obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hne
      rw [List.mem_filter, decide_eq_true_eq] at hy
      exact hy.2 ▸ hy.1
    have hzero_cnt : (ms.filter (fun s => decide (s = SignedSlot.zero))).length = 0 := by
      have hpart : ∀ (L : List (SignedSlot r)),
          L.length = (L.filter (fun s => decide (s = SignedSlot.zero))).length +
            ((List.finRange r).map (fun j =>
              (L.filter (fun s => decide (s = SignedSlot.pos j))).length +
              (L.filter (fun s => decide (s = SignedSlot.neg j))).length)).sum := by
        intro L; induction L with
        | nil =>
          have h0 : ∀ (A : List (Fin r)), (A.map (fun _ => 0)).sum = 0 := by
            intro A; induction A with | nil => rfl | cons _ _ ihA => simp [ihA]
          simp [h0]
        | cons s ss ih =>
          have hadd : ∀ (A : List (Fin r)) (f1 f2 : Fin r → Nat),
              (A.map (fun j => f1 j + f2 j)).sum = (A.map f1).sum + (A.map f2).sum := by
            intro A f1 f2; induction A with | nil => simp | cons _ _ ihA => simp [ihA]; omega
          have hsingle1 : ∀ (A : List (Fin r)) (i : Fin r), A.Nodup → i ∈ A →
              (A.map (fun j => if i = j then 1 else 0)).sum = 1 := by
            intro A i; induction A with
            | nil => intro _ h; cases h
            | cons a as ihA =>
              intro hnd hmA; rw [List.nodup_cons] at hnd; simp only [List.map_cons, List.sum_cons]
              by_cases hia : i = a
              · subst hia
                have h0 : ∀ B : List (Fin r), i ∉ B → (B.map (fun j => if i = j then 1 else 0)).sum = 0 := by
                  intro B; induction B with | nil => intro _; simp | cons b bs ihB => intro hni; have hne : i ≠ b := fun h => hni (h ▸ List.mem_cons_self ..); simp [hne, ihB (fun h => hni (List.mem_cons_of_mem b h))]
                simp [h0 as hnd.1]
              · have hm' : i ∈ as := by rcases List.mem_cons.mp hmA with rfl | h; exact absurd rfl hia; exact h
                simp [hia, ihA hnd.2 hm']
          cases s with
          | zero =>
            have hcon : (List.finRange r).map (fun j =>
                  ((SignedSlot.zero :: ss).filter (fun s => decide (s = SignedSlot.pos j))).length +
                  ((SignedSlot.zero :: ss).filter (fun s => decide (s = SignedSlot.neg j))).length) =
                (List.finRange r).map (fun j =>
                  (ss.filter (fun s => decide (s = SignedSlot.pos j))).length +
                  (ss.filter (fun s => decide (s = SignedSlot.neg j))).length) :=
              List.map_congr_left (fun j _ => by simp)
            rw [List.length_cons, hcon]
            simp only [List.filter_cons, decide_true, ite_true, List.length_cons]; omega
          | pos i =>
            have hcon : (List.finRange r).map (fun j =>
                  ((SignedSlot.pos i :: ss).filter (fun s => decide (s = SignedSlot.pos j))).length +
                  ((SignedSlot.pos i :: ss).filter (fun s => decide (s = SignedSlot.neg j))).length) =
                (List.finRange r).map (fun j =>
                  (if i = j then 1 else 0) +
                  ((ss.filter (fun s => decide (s = SignedSlot.pos j))).length +
                   (ss.filter (fun s => decide (s = SignedSlot.neg j))).length)) :=
              List.map_congr_left (fun j _ => by
                have h2 : decide (SignedSlot.pos i = SignedSlot.neg j) = false := rfl
                simp only [List.filter_cons, h2, Bool.false_eq_true, ite_false]
                by_cases hij : i = j
                · subst hij; simp only [ite_true, decide_true, List.length_cons]; omega
                · have hne : decide (SignedSlot.pos i = SignedSlot.pos j) = false :=
                    decide_eq_false (fun h => hij (SignedSlot.pos.inj h))
                  simp only [hij, ite_false, hne, Bool.false_eq_true, Nat.zero_add])
            have hfz : decide (SignedSlot.pos i = SignedSlot.zero) = false := rfl
            rw [List.length_cons, hcon, hadd, hsingle1 (List.finRange r) i (List.nodup_finRange r) (List.mem_finRange i)]
            simp only [List.filter_cons, hfz, Bool.false_eq_true, ite_false]; omega
          | neg i =>
            have hcon : (List.finRange r).map (fun j =>
                  ((SignedSlot.neg i :: ss).filter (fun s => decide (s = SignedSlot.pos j))).length +
                  ((SignedSlot.neg i :: ss).filter (fun s => decide (s = SignedSlot.neg j))).length) =
                (List.finRange r).map (fun j =>
                  (if i = j then 1 else 0) +
                  ((ss.filter (fun s => decide (s = SignedSlot.pos j))).length +
                   (ss.filter (fun s => decide (s = SignedSlot.neg j))).length)) :=
              List.map_congr_left (fun j _ => by
                have h1 : decide (SignedSlot.neg i = SignedSlot.pos j) = false := rfl
                simp only [List.filter_cons, h1, Bool.false_eq_true, ite_false]
                by_cases hij : i = j
                · subst hij; simp only [ite_true, decide_true, List.length_cons]; omega
                · have hne : decide (SignedSlot.neg i = SignedSlot.neg j) = false :=
                    decide_eq_false (fun h => hij (SignedSlot.neg.inj h))
                  simp only [hij, ite_false, hne, Bool.false_eq_true, Nat.zero_add])
            have hfz : decide (SignedSlot.neg i = SignedSlot.zero) = false := rfl
            rw [List.length_cons, hcon, hadd, hsingle1 (List.finRange r) i (List.nodup_finRange r) (List.mem_finRange i)]
            simp only [List.filter_cons, hfz, Bool.false_eq_true, ite_false]; omega
      have hp := hpart ms
      have hcon : ((List.finRange r).map (fun j => cntPos j + cntNeg j)).sum = m := by
        rw [List.map_congr_left (fun j _ => htight j)]; exact hsum_ge
      change ms.length = (ms.filter (fun s => decide (s = SignedSlot.zero))).length + ((List.finRange r).map (fun j => cntPos j + cntNeg j)).sum at hp
      omega
    have hcount_le1 : ∀ s : SignedSlot r, (ms.filter (fun x => decide (x = s))).length ≤ 1 := by
      intro s; cases s with
      | zero => omega
      | pos j => have := (hpos_exact j).1; change cntPos j ≤ 1; by_cases hj : j.val < m <;> simp [hj] at this <;> omega
      | neg j => have := (hpos_exact j).2; change cntNeg j ≤ 1; omega
    have hnodup_of_cnt : ∀ (L : List (SignedSlot r)), (∀ s, (L.filter (fun x => decide (x = s))).length ≤ 1) → L.Nodup := by
      intro L; induction L with
      | nil => intro _; exact List.nodup_nil
      | cons a as ihL =>
        intro hc; rw [List.nodup_cons]
        refine ⟨fun ha => ?_, ihL (fun s => by
          have h1 := hc s; simp only [List.filter_cons] at h1
          by_cases h : a = s
          · subst h; simp only [decide_true, ite_true, List.length_cons] at h1; omega
          · have hf : decide (a = s) = false := decide_eq_false h
            simp only [hf, Bool.false_eq_true, ite_false] at h1; exact h1)⟩
        have h1 := hc a; simp only [List.filter_cons, decide_true, ite_true, List.length_cons] at h1
        have hpos : 0 < (as.filter (fun x => decide (x = a))).length := by
          have hmem : a ∈ as.filter (fun x => decide (x = a)) := List.mem_filter.mpr ⟨ha, by simp⟩
          cases hf : as.filter (fun x => decide (x = a)) with
          | nil => rw [hf] at hmem; cases hmem
          | cons _ _ => exact Nat.succ_pos _
        omega
    refine ⟨fun j => hmem_of_cnt _ (by
      have := (hpos_exact ⟨j.val, by omega⟩).1
      simp only [j.isLt, ite_true] at this; change 0 < cntPos ⟨j.val, by omega⟩; omega),
      fun s hs => ?_, hnodup_of_cnt ms hcount_le1⟩
    have hpos : 0 < (ms.filter (fun x => decide (x = s))).length := by
      have hm1 : s ∈ ms.filter (fun x => decide (x = s)) := List.mem_filter.mpr ⟨hs, by simp⟩
      cases hf : ms.filter (fun x => decide (x = s)) with
      | nil => rw [hf] at hm1; cases hm1
      | cons _ _ => exact Nat.succ_pos _
    cases s with
    | zero => omega
    | neg j => have := (hpos_exact j).2; change cntNeg j = 0 at this; dsimp only [cntNeg] at this; omega
    | pos j =>
      have := (hpos_exact j).1
      by_cases hj : j.val < m
      · exact ⟨⟨j.val, hj⟩, rfl⟩
      · simp only [hj, ite_false] at this; dsimp only [cntPos] at this; omega
  · rintro ⟨hall_mem, hall_pos, hnd⟩ j
    -- Converse: every `pos i` (`i < m`) appears exactly once, nothing else appears!
    have hcnt_elem : ∀ s : SignedSlot r, (ms.filter (fun x => decide (x = s))).length = if s ∈ ms then 1 else 0 := by
      intro s
      have hgen : ∀ (L : List (SignedSlot r)), L.Nodup → (L.filter (fun x => decide (x = s))).length = if s ∈ L then 1 else 0 := by
        intro L; induction L with
        | nil => intro _; simp
        | cons a as ihL =>
          intro hndL; rw [List.nodup_cons] at hndL
          by_cases has : a = s
          · subst has
            have h0 : (as.filter (fun x => decide (x = a))).length = 0 := by
              rw [ihL hndL.2]; simp [hndL.1]
            simp [h0]
          · have hne : decide (a = s) = false := decide_eq_false has
            simp only [List.filter_cons, hne, Bool.false_eq_true, ite_false, List.mem_cons, show s ≠ a from fun h => has h.symm, false_or]
            exact ihL hndL.2
      exact hgen ms hnd
    rw [hpe_eq j]
    have hneg0 : cntNeg j = 0 := by
      dsimp only [cntNeg]; rw [hcnt_elem]
      have hni : SignedSlot.neg j ∉ ms := fun h => by
        obtain ⟨k, hk⟩ := hall_pos _ h; cases hk
      simp [hni]
    by_cases hj : j.val < m
    · have hmem : SignedSlot.pos j ∈ ms := hall_mem ⟨j.val, hj⟩
      have hpos1 : cntPos j = 1 := by dsimp only [cntPos]; rw [hcnt_elem]; simp [hmem]
      simp [hj, hpos1, hneg0]
    · have hni : SignedSlot.pos j ∉ ms := fun h => by
        obtain ⟨k, hk⟩ := hall_pos _ h
        have hfin : j = ⟨k.val, by omega⟩ := SignedSlot.pos.inj hk
        have : j.val = k.val := congrArg Fin.val hfin
        omega
      have hpos0 : cntPos j = 0 := by dsimp only [cntPos]; rw [hcnt_elem]; simp [hni]
      simp [hj, hpos0, hneg0]

/-- **Exact Extraction of `ε^m T_{s,m}(h; ω)` from `G_H(t, ω, ζ)`**!
    For any `r ≥ 1`, `s + m ≤ r`, distinct `s`-tuple `h ∈ [0, N)^s` with `H = sortList h`,
    averaging `lagPolyCoeff r k m * G_H(t_k, ω, ζ) * ∏_{j<m} conj(ζ_j)` over `k, ζ`
    yields **EXACTLY `ε^m * T_{s, m}(h; ω)`**! -/
theorem extract_fourierT_pointwise {q r n N : Nat} (hq : 3 ≤ q) (hr : 1 ≤ r)
    (V : List (Fin n → Nat)) (b : List Nat → R) {s m : Nat} (hsm : s + m ≤ r)
    {h : List Nat} (hh_len : h.length = s) (hh_nd : h.Nodup) (hh_lt : ∀ v ∈ h, v < N)
    (ω : Fin r → Fin n → Nat) :
    let H := sortList h
    let fOf (t : Rat) (ζ : List Nat) (idx : Nat) : R := fVal q r n t ω ζ (V.getD idx (fun _ => 0))
    (C.ofRat ((eps r) ^ m) * fourierT q r n N V b m h ω).normSq ≤
      R.ofRat (L_sq_bound r) *
        avgT r (fun t => avgZ r (fun ζ =>
          gramPoly N r b (fOf t ζ) H * gramPoly N r b (fOf t ζ) H)) := by
  intro H fOf
  have hq_pos : 0 < q := by omega
  have hHpw : H.Pairwise (· < ·) := sortList_pairwise h
  have hHlen : H.length = s := sortList_length_of_nodup hh_nd |>.trans hh_len
  -- Write `C.ofR (gramPoly N r b (fOf t_k ζ) H)` as a degree-`≤ r` polynomial in `t_k`:
  -- `∑_{d=0}^r (t_k)^d * a_d(ζ)` where `a_d(ζ) = ∑_{I ⊇ H, |I\H| = d} b_I * ∏_{u ∈ I\H} (∑_{slot} slotFactorC(u, slot))`!
  let aPoly (d : Nat) (ζ : List Nat) : C :=
    sumC (subsetsLe N r) (fun I =>
      if subBool H I && decide ((diffSorted I H).length = d) then
        C.ofR (b I) * sumC (allSlotMaps r d) (fun ms =>
          prodC (List.zip ((diffSorted I H).map (fun idx => V.getD idx (fun _ => 0))) ms)
            (fun pair => slotFactorC q r n ω ζ pair.1 pair.2))
      else 0)
  have hG_poly : ∀ (k : Nat) (ζ : List Nat),
      C.ofR (gramPoly N r b (fOf (tVal r k) ζ) H) =
        sumC (List.range (r + 1)) (fun d => C.ofRat ((tVal r k) ^ d) * aPoly d ζ) := by
    intro k ζ
    unfold gramPoly
    have hsumC_ofR : ∀ {α : Type} (L : List α) (g : α → R),
        C.ofR (sumR L g) = sumC L (fun x => C.ofR (g x)) := by
      intro _ L g; induction L with | nil => rfl | cons _ _ ih => simp only [sumR, sumC, C.ofR_add, ih]
    rw [hsumC_ofR]
    -- Push `sumC (List.range (r + 1))` inside `sumC (subsetsLe N r)`!
    have hswap : sumC (List.range (r + 1)) (fun d => C.ofRat ((tVal r k) ^ d) * aPoly d ζ) =
        sumC (subsetsLe N r) (fun I =>
          sumC (List.range (r + 1)) (fun d =>
            if subBool H I && decide ((diffSorted I H).length = d) then
              C.ofRat ((tVal r k) ^ d) * (C.ofR (b I) * sumC (allSlotMaps r d) (fun ms =>
                prodC (List.zip ((diffSorted I H).map (fun idx => V.getD idx (fun _ => 0))) ms)
                  (fun pair => slotFactorC q r n ω ζ pair.1 pair.2)))
            else 0)) := by
      dsimp only [aPoly]
      have h1 : sumC (List.range (r + 1)) (fun d => C.ofRat ((tVal r k) ^ d) *
            sumC (subsetsLe N r) (fun I =>
              if subBool H I && decide ((diffSorted I H).length = d) then
                C.ofR (b I) * sumC (allSlotMaps r d) (fun ms =>
                  prodC (List.zip ((diffSorted I H).map (fun idx => V.getD idx (fun _ => 0))) ms)
                    (fun pair => slotFactorC q r n ω ζ pair.1 pair.2))
              else 0)) =
          sumC (List.range (r + 1)) (fun d => sumC (subsetsLe N r) (fun I =>
            if subBool H I && decide ((diffSorted I H).length = d) then
              C.ofRat ((tVal r k) ^ d) * (C.ofR (b I) * sumC (allSlotMaps r d) (fun ms =>
                prodC (List.zip ((diffSorted I H).map (fun idx => V.getD idx (fun _ => 0))) ms)
                  (fun pair => slotFactorC q r n ω ζ pair.1 pair.2)))
            else 0)) := by
        apply sumC_congr; intro d _
        rw [← sumC_mul_left]
        apply sumC_congr; intro I _; split <;> simp [C.mul_zero]
      rw [h1, sumC_swap]
    rw [hswap]
    apply sumC_congr; intro I hI
    have hIspec := mem_subsetsLe_iff.mp hI
    by_cases hHI : subBool H I = true
    · simp only [hHI, Bool.true_and, ite_true]
      let d0 := (diffSorted I H).length
      have hd0_le : d0 ≤ r := by
        have hlen := diffSorted_length_add hIspec.2.1 hHpw (subBool_eq_true_iff.mp hHI)
        dsimp only [d0]; omega
      let termD (d : Nat) : C :=
        C.ofRat ((tVal r k) ^ d) * (C.ofR (b I) * sumC (allSlotMaps r d) (fun ms =>
          prodC (List.zip ((diffSorted I H).map (fun idx => V.getD idx (fun _ => 0))) ms)
            (fun pair => slotFactorC q r n ω ζ pair.1 pair.2)))
      have hpick : ∀ (L : List Nat), L.Nodup → d0 ∈ L →
          sumC L (fun d => if decide (d0 = d) = true then termD d else 0) = termD d0 := by
        intro L; induction L with
        | nil => intro _ hm; cases hm
        | cons x xs ihL =>
          intro hnd hm; rw [List.nodup_cons] at hnd
          by_cases hdx : d0 = x
          · subst hdx
            have h0 : ∀ M : List Nat, d0 ∉ M → sumC M (fun d => if decide (d0 = d) = true then termD d else 0) = 0 := by
              intro M; induction M with
              | nil => intro _; rfl
              | cons y ys ihy =>
                intro hni; have hne : d0 ≠ y := fun e => hni (e ▸ List.mem_cons_self ..)
                simp only [sumC, decide_eq_false hne, Bool.false_eq_true, ite_false, C.zero_add]
                exact ihy (fun e => hni (List.mem_cons_of_mem y e))
            simp only [sumC, decide_true, ite_true, h0 xs hnd.1, C.add_zero]
          · have hm' : d0 ∈ xs := by rcases List.mem_cons.mp hm with rfl | h; exact absurd rfl hdx; exact h
            simp only [sumC, decide_eq_false hdx, Bool.false_eq_true, ite_false, C.zero_add, ihL hnd.2 hm']
      change _ = sumC (List.range (r + 1)) (fun d => if decide (d0 = d) = true then termD d else 0)
      rw [hpick (List.range (r + 1)) List.nodup_range (List.mem_range.mpr (by omega))]
      dsimp only [termD]
      rw [C.ofR_mul, ← C.mul_assoc, C.mul_comm (C.ofRat ((tVal r k) ^ d0)) (C.ofR (b I)), C.mul_assoc]
      congr 1
      have hprodC : C.ofR (prodR (diffSorted I H) (fOf (tVal r k) ζ)) =
          prodC ((diffSorted I H).map (fun idx => V.getD idx (fun _ => 0))) (fun v => fValC q r n (tVal r k) ω ζ v) := by
        rw [← prodC_ofR]
        have hmp : ∀ (L : List Nat), prodC (L.map (fun idx => V.getD idx (fun _ => 0))) (fun v => fValC q r n (tVal r k) ω ζ v) =
            prodC L (fun idx => fValC q r n (tVal r k) ω ζ (V.getD idx (fun _ => 0))) := by
          intro L; induction L with | nil => rfl | cons _ _ ihl => simp only [List.map_cons, prodC, ihl]
        rw [hmp]
        exact prodC_congr (fun idx _ => (fValC_eq_ofR q r n (tVal r k) ω ζ _).symm)
      rw [hprodC, prodC_fValC_expand hq_pos (tVal r k) ω ζ]
      simp only [List.length_map]; rfl
    · have hf := Bool.eq_false_iff.mpr hHI
      simp only [hf, Bool.false_eq_true, Bool.false_and, ite_false]
      have h0 : ∀ L : List Nat, sumC L (fun _ => (0 : C)) = 0 := by
        intro L; induction L with | nil => rfl | cons _ _ ihL => simp [sumC, C.zero_add, ihL]
      exact (h0 _).symm
  -- Step 1: Lagrange extraction recovers `aPoly m ζ` for every `ζ`!
  have hlag_am : ∀ ζ, sumC (List.range (r + 1)) (fun k =>
      C.ofRat (lagPolyCoeff r k m) * C.ofR (gramPoly N r b (fOf (tVal r k) ζ) H)) = aPoly m ζ := by
    intro ζ
    rw [sumC_congr (fun k _ => congrArg _ (hG_poly k ζ))]
    exact lagrange_coeff_extract_C hr (by omega) (fun d => aPoly d ζ)
  -- Step 2: 4th-root phase extraction recovers `C.ofRat ((eps r) ^ m) * fourierT q r n N V b m h ω`!
  let phaseBar (ζ : List Nat) : C :=
    prodC (List.finRange m) (fun j => (phaseAt r ζ ⟨j.val, by omega⟩).conj)
  have hphaseBar_normSq : ∀ ζ, (phaseBar ζ).normSq = 1 := by
    intro ζ; dsimp only [phaseBar]; rw [prodC_normSq]
    have h1 : ∀ L : List (Fin m), prodR L (fun j => ((phaseAt r ζ ⟨j.val, by omega⟩).conj).normSq) = 1 := by
      intro L; induction L with
      | nil => rfl
      | cons j js ihL => rw [prodR_cons, C.normSq_conj, phaseAt, phase4_normSq, R.one_mul, ihL]
    exact h1 _
  have hphase_extract : C.ofRat (((4 ^ r : Nat) : Rat)⁻¹) *
      sumC (tuplesMod 4 r) (fun ζ => phaseBar ζ * aPoly m ζ) =
      C.ofRat ((eps r) ^ m) * fourierT q r n N V b m h ω := by
    -- Expand `aPoly m ζ`, push `sumC (tuplesMod 4 r)` inside `I` and `ms`, and apply `phase_isolation_perm`!
    have hpush : sumC (tuplesMod 4 r) (fun ζ => phaseBar ζ * aPoly m ζ) =
        sumC (subsetsLe N r) (fun I =>
          if subBool H I && decide ((diffSorted I H).length = m) then
            C.ofR (b I) * sumC (allSlotMaps r m) (fun ms =>
              sumC (tuplesMod 4 r) (fun ζ =>
                phaseBar ζ * prodC (List.zip ((diffSorted I H).map (fun idx => V.getD idx (fun _ => 0))) ms)
                  (fun pair => slotFactorC q r n ω ζ pair.1 pair.2)))
          else 0) := by
      dsimp only [aPoly]
      have h1 : sumC (tuplesMod 4 r) (fun ζ => phaseBar ζ * sumC (subsetsLe N r) (fun I =>
            if subBool H I && decide ((diffSorted I H).length = m) then
              C.ofR (b I) * sumC (allSlotMaps r m) (fun ms =>
                prodC (List.zip ((diffSorted I H).map (fun idx => V.getD idx (fun _ => 0))) ms)
                  (fun pair => slotFactorC q r n ω ζ pair.1 pair.2))
            else 0)) =
          sumC (tuplesMod 4 r) (fun ζ => sumC (subsetsLe N r) (fun I =>
            if subBool H I && decide ((diffSorted I H).length = m) then
              C.ofR (b I) * sumC (allSlotMaps r m) (fun ms =>
                phaseBar ζ * prodC (List.zip ((diffSorted I H).map (fun idx => V.getD idx (fun _ => 0))) ms)
                  (fun pair => slotFactorC q r n ω ζ pair.1 pair.2))
            else 0)) := by
        apply sumC_congr; intro ζ _
        rw [← sumC_mul_left]
        apply sumC_congr; intro I _
        by_cases hc : (subBool H I && decide ((diffSorted I H).length = m)) = true
        · simp only [hc, ite_true]
          rw [← C.mul_assoc, C.mul_comm (phaseBar ζ) (C.ofR (b I)), C.mul_assoc, ← sumC_mul_left]
        · have hf := Bool.eq_false_iff.mpr hc; simp [hf, C.mul_zero]
      rw [h1, sumC_swap]
      apply sumC_congr; intro I _
      by_cases hc : (subBool H I && decide ((diffSorted I H).length = m)) = true
      · simp only [hc, ite_true, sumC_mul_left, sumC_swap]
      · have hf := Bool.eq_false_iff.mpr hc
        simp only [hf, Bool.false_eq_true, ite_false]
        have h0 : ∀ L : List (List Nat), sumC L (fun _ => (0 : C)) = 0 := by
          intro L; induction L with | nil => rfl | cons _ _ ihL => simp [sumC, C.zero_add, ihL]
        exact h0 _
    -- For a fixed `U : List (Fin n → Nat)` of length `m` and `ms : List (SignedSlot r)` of length `m`,
    -- evaluate `∑_{ζ ∈ tuplesMod 4 r} phaseBar ζ * prodC (zip U ms) slotFactorC`!
    have hms_eval : ∀ (U : List (Fin n → Nat)) (hUlen : U.length = m)
        (ms : List (SignedSlot r)) (hms_len : ms.length = m),
        sumC (tuplesMod 4 r) (fun ζ => phaseBar ζ * prodC (List.zip U ms) (fun pair => slotFactorC q r n ω ζ pair.1 pair.2)) =
        if (∀ j : Fin m, SignedSlot.pos ⟨j.val, by omega⟩ ∈ ms) ∧
           (∀ s ∈ ms, ∃ j : Fin m, s = SignedSlot.pos ⟨j.val, by omega⟩) ∧ ms.Nodup then
          C.ofRat (((4 ^ r : Nat) : Rat) * (eps r) ^ m) *
            prodC (List.zip U ms) (fun pair => match pair.2 with
              | SignedSlot.pos j => chiG q n (ω j) pair.1
              | _ => 1)
        else 0 := by
      intro U hUlen ms hms_len
      -- Separate the `ζ`-dependent part from the `ζ`-independent part of `prodC (zip U ms) slotFactorC`!
      let epsPow (L : List (SignedSlot r)) : Nat :=
        (L.filter (fun s => match s with | SignedSlot.zero => false | _ => true)).length
      let pe (L : List (SignedSlot r)) (j : Fin r) : Nat :=
        (L.map (fun s => match s with
          | SignedSlot.zero => 0
          | SignedSlot.pos i => if i = j then 1 else 0
          | SignedSlot.neg i => if i = j then 3 else 0)).sum
      let chiProd (P : List ((Fin n → Nat) × SignedSlot r)) : C :=
        prodC P (fun pair => match pair.2 with
          | SignedSlot.zero => 1
          | SignedSlot.pos j => chiG q n (ω j) pair.1
          | SignedSlot.neg j => chiG q n (fun c => (q - ω j c % q) % q) pair.1)
      have hfac : ∀ (A : List (Fin n → Nat)) (B : List (SignedSlot r)) (hab : A.length = B.length) (ζ : List Nat),
          prodC (List.zip A B) (fun pair => slotFactorC q r n ω ζ pair.1 pair.2) =
          C.ofRat ((eps r) ^ epsPow B) *
            (prodC (List.finRange r) (fun j => phase4 (pe B j * ζ.getD j.val 0)) * chiProd (List.zip A B)) := by
        intro A; induction A with
        | nil =>
          intro B hab ζ; cases B with
          | nil =>
            have hp1 : prodC (List.finRange r) (fun j => phase4 (pe [] j * ζ.getD j.val 0)) = 1 := by
              have h1 : ∀ L : List (Fin r), prodC L (fun _ => (1 : C)) = 1 := by
                intro L; induction L with | nil => rfl | cons _ _ ih => simp [prodC, ih, C.one_mul]
              rw [prodC_congr (fun j _ => by simp [pe]; rfl)]; exact h1 _
            simp only [List.zip_nil_left, prodC, epsPow, List.filter_nil, List.length_nil, Rat.pow_zero, hp1, chiProd, C.one_mul]
            exact (C.one_mul 1).symm
          | cons _ _ => simp at hab
        | cons v vs ihA =>
          intro B hab ζ; cases B with
          | nil => simp at hab
          | cons s ss =>
            simp only [List.length_cons] at hab
            rw [List.zip_cons_cons, prodC_cons, ihA ss (by omega) ζ]
            cases s with
            | zero =>
              have hpe : ∀ j, pe (SignedSlot.zero :: ss) j = pe ss j := fun j => by simp [pe]
              simp only [slotFactorC, epsPow, List.filter_cons, chiProd, prodC_cons, C.one_mul]
              congr 1; congr 1; exact prodC_congr (fun j _ => by rw [hpe j])
            | pos i =>
              have hep : epsPow (SignedSlot.pos i :: ss) = epsPow ss + 1 := by simp [epsPow]
              have hpe : ∀ j, pe (SignedSlot.pos i :: ss) j = (if i = j then 1 else 0) + pe ss j := fun j => by simp [pe]
              have hps : prodC (List.finRange r) (fun j => phase4 (pe (SignedSlot.pos i :: ss) j * ζ.getD j.val 0)) =
                  phaseAt r ζ i * prodC (List.finRange r) (fun j => phase4 (pe ss j * ζ.getD j.val 0)) := by
                rw [prodC_congr (fun j _ => by rw [hpe j, Nat.add_mul, phase4_add]), prodC_mul]
                congr 1
                have hsg : ∀ (L : List (Fin r)), L.Nodup →
                    prodC L (fun j => phase4 ((if i = j then 1 else 0) * ζ.getD j.val 0)) = if i ∈ L then phaseAt r ζ i else 1 := by
                  intro L; induction L with
                  | nil => intro _; rfl
                  | cons x xs ihL =>
                    intro hnd; rw [List.nodup_cons] at hnd; rw [prodC_cons, ihL hnd.2]
                    by_cases hix : i = x
                    · subst hix; simp only [ite_true, Nat.one_mul, List.mem_cons_self, hnd.1, ite_false, C.mul_one]; rfl
                    · simp only [hix, ite_false, Nat.zero_mul, phase4_zero, C.one_mul, List.mem_cons, false_or]
                rw [hsg (List.finRange r) (List.nodup_finRange r), ite_eq_left_of_eq_true _ _ (eq_true (List.mem_finRange i))]
              simp only [slotFactorC, hep, Rat.pow_succ, C.ofRat_mul_eq, chiProd, prodC_cons]
              rw [hps, C.mul_comm (C.ofRat (eps r ^ epsPow ss)) (C.ofRat (eps r))]
              rw [C_mul_four_comm (C.ofRat (eps r)) (phaseAt r ζ i * chiG q n (ω i) v)
                (C.ofRat (eps r ^ epsPow ss)) (prodC (List.finRange r) (fun j => phase4 (pe ss j * ζ.getD j.val 0)) * chiProd (List.zip vs ss))]
              congr 1; exact C_mul_four_comm _ _ _ _
            | neg i =>
              have hep : epsPow (SignedSlot.neg i :: ss) = epsPow ss + 1 := by simp [epsPow]
              have hpe : ∀ j, pe (SignedSlot.neg i :: ss) j = (if i = j then 3 else 0) + pe ss j := fun j => by simp [pe]
              have hps : prodC (List.finRange r) (fun j => phase4 (pe (SignedSlot.neg i :: ss) j * ζ.getD j.val 0)) =
                  (phaseAt r ζ i).conj * prodC (List.finRange r) (fun j => phase4 (pe ss j * ζ.getD j.val 0)) := by
                rw [prodC_congr (fun j _ => by rw [hpe j, Nat.add_mul, phase4_add]), prodC_mul]
                congr 1
                have h3c : phase4 (3 * ζ.getD i.val 0) = (phaseAt r ζ i).conj := by
                  unfold phaseAt; rw [phase4_conj, ← phase4_mod (3 * ζ.getD i.val 0), ← phase4_mod (4 - ζ.getD i.val 0 % 4)]
                  congr 1; omega
                have hsg : ∀ (L : List (Fin r)), L.Nodup →
                    prodC L (fun j => phase4 ((if i = j then 3 else 0) * ζ.getD j.val 0)) = if i ∈ L then (phaseAt r ζ i).conj else 1 := by
                  intro L; induction L with
                  | nil => intro _; rfl
                  | cons x xs ihL =>
                    intro hnd; rw [List.nodup_cons] at hnd; rw [prodC_cons, ihL hnd.2]
                    by_cases hix : i = x
                    · subst hix; simp only [ite_true, h3c, List.mem_cons_self, hnd.1, ite_false, C.mul_one]
                    · simp only [hix, ite_false, Nat.zero_mul, phase4_zero, C.one_mul, List.mem_cons, false_or]
                rw [hsg (List.finRange r) (List.nodup_finRange r), ite_eq_left_of_eq_true _ _ (eq_true (List.mem_finRange i))]
              simp only [slotFactorC, hep, Rat.pow_succ, C.ofRat_mul_eq, chiProd, prodC_cons]
              rw [hps, C.mul_comm (C.ofRat (eps r ^ epsPow ss)) (C.ofRat (eps r))]
              rw [C_mul_four_comm (C.ofRat (eps r)) ((phaseAt r ζ i).conj * chiG q n (fun c => (q - ω i c % q) % q) v)
                (C.ofRat (eps r ^ epsPow ss)) (prodC (List.finRange r) (fun j => phase4 (pe ss j * ζ.getD j.val 0)) * chiProd (List.zip vs ss))]
              congr 1; exact C_mul_four_comm _ _ _ _
      -- Express `phaseBar ζ = prodC (List.finRange r) (fun j => phase4 ((if j.val < m then 3 else 0) * ζ.getD j.val 0))`!
      have hpbar : ∀ ζ, phaseBar ζ = prodC (List.finRange r) (fun j => phase4 ((if j.val < m then 3 else 0) * ζ.getD j.val 0)) := by
        intro ζ; dsimp only [phaseBar]
        have hsplit_fin : List.finRange r =
            (List.finRange m).map (fun j => ⟨j.val, by omega⟩) ++
            ((List.finRange (r - m)).map (fun k => ⟨m + k.val, by omega⟩)) := by
          apply List.ext_getElem
          · simp; omega
          · intro i hi1 hi2
            simp only [List.getElem_finRange]
            by_cases him : i < m
            · rw [List.getElem_append_left (by simp; exact him)]; simp
            · rw [List.getElem_append_right (by simp; omega)]; simp; omega
        rw [hsplit_fin, prodC_append]
        have hmp : ∀ {α β : Type} (L : List α) (g : α → β) (f : β → C), prodC (L.map g) f = prodC L (fun x => f (g x)) := by
          intro _ _ L g f; induction L with | nil => rfl | cons _ _ ih => simp [prodC, ih]
        rw [hmp, hmp]
        have hR1 : prodC (List.finRange (r - m)) (fun k => phase4 ((if m + k.val < m then 3 else 0) * ζ.getD (m + k.val) 0)) = 1 := by
          have h1 : ∀ L : List (Fin (r - m)), prodC L (fun _ => (1 : C)) = 1 := by
            intro L; induction L with | nil => rfl | cons _ _ ih => simp [prodC, ih, C.one_mul]
          rw [prodC_congr (fun k _ => by simp [show ¬(m + k.val < m) by omega]; rfl)]; exact h1 _
        rw [hR1, C.mul_one]
        apply prodC_congr; intro j _
        simp only [j.isLt, ite_true]
        unfold phaseAt; rw [phase4_conj, ← phase4_mod (3 * ζ.getD j.val 0), ← phase4_mod (4 - ζ.getD j.val 0 % 4)]
        congr 1; omega
      have hsum_eq : sumC (tuplesMod 4 r) (fun ζ => phaseBar ζ * prodC (List.zip U ms) (fun pair => slotFactorC q r n ω ζ pair.1 pair.2)) =
          C.ofRat ((eps r) ^ epsPow ms) *
            (sumC (tuplesMod 4 r) (fun ζ => prodC (List.finRange r) (fun j => phase4 ((pe ms j + (if j.val < m then 3 else 0)) * ζ.getD j.val 0))) *
             chiProd (List.zip U ms)) := by
        rw [← sumC_mul_right, ← sumC_mul_left]
        apply sumC_congr; intro ζ _
        rw [hfac U ms (by omega) ζ, hpbar ζ]
        rw [← C.mul_assoc (prodC (List.finRange r) _), C.mul_comm (prodC (List.finRange r) _) (C.ofRat _), C.mul_assoc]
        congr 1; rw [← C.mul_assoc]; congr 1
        rw [← prodC_mul]
        apply prodC_congr; intro j _
        rw [← phase4_add, ← Nat.add_mul, Nat.add_comm]
      rw [hsum_eq, sumC_phaseTuples_orthog r (fun j => pe ms j + (if j.val < m then 3 else 0))]
      have hiff := phase_isolation_perm (r := r) (m := m) (by omega) hms_len
      by_cases hcond : (∀ j : Fin m, SignedSlot.pos ⟨j.val, by omega⟩ ∈ ms) ∧
          (∀ s ∈ ms, ∃ j : Fin m, s = SignedSlot.pos ⟨j.val, by omega⟩) ∧ ms.Nodup
      · have hall := hiff.mpr hcond
        have hall_b : (List.finRange r).all (fun j => decide ((pe ms j + (if j.val < m then 3 else 0)) % 4 = 0)) = true :=
          List.all_eq_true.mpr (fun j _ => decide_eq_true (hall j))
        rw [ite_eq_left hall_b, ite_eq_left hcond]
        have hep_m : epsPow ms = m := by
          have hall_f : ms.filter (fun s => match s with | SignedSlot.zero => false | _ => true) = ms :=
            List.filter_eq_self.mpr (fun s hs => by obtain ⟨j, rfl⟩ := hcond.2.1 s hs; rfl)
          dsimp only [epsPow]; rw [hall_f, hms_len]
        rw [hep_m, ← C.mul_assoc, ← C.ofRat_mul_eq, Rat.mul_comm]
        congr 1
        apply prodC_congr; intro pair hpair
        have hs : pair.2 ∈ ms := (List.of_mem_zip hpair).2
        obtain ⟨j, hj⟩ := hcond.2.1 pair.2 hs
        rw [hj]
      · have hnot : ¬ (∀ j : Fin r, (pe ms j + (if j.val < m then 3 else 0)) % 4 = 0) := fun h => hcond (hiff.mp h)
        have hf : (List.finRange r).all (fun j => decide ((pe ms j + (if j.val < m then 3 else 0)) % 4 = 0)) = false := by
          rw [Bool.eq_false_iff]; intro hall; apply hnot
          intro j; exact of_decide_eq_true (List.all_eq_true.mp hall j (List.mem_finRange j))
        rw [ite_eq_right hcond, hf]; simp only [Bool.false_eq_true, ite_false, C.zero_mul, C.mul_zero]
    -- Now assemble the sum over `(I, ms)` and show it equals `((4^r) * eps^m) * fourierT`!
    -- For each `I` with `H ⊆ I` and `|I \ H| = m`, the valid `ms` are in EXACT bijection with ordered tuples `x ∈ tuplesMod N m`
    -- whose underlying set is `diffSorted I H` (assigning `x_j` = the unique element of `I \ H` paired with `pos j`)!
    rw [hpush]
    have h4r_ne : ((4 ^ r : Nat) : Rat) ≠ 0 := by
      have hpos : (0 : Rat) < ((4 ^ r : Nat) : Rat) := rat_pos_of_nat (Nat.pow_pos (by decide))
      intro e; rw [e] at hpos; exact Rat.lt_irrefl hpos
    -- Pull `4^r * eps^m` out of the sum over `I, ms`!
    have hpull : sumC (subsetsLe N r) (fun I =>
          if subBool H I && decide ((diffSorted I H).length = m) then
            C.ofR (b I) * sumC (allSlotMaps r m) (fun ms =>
              sumC (tuplesMod 4 r) (fun ζ =>
                phaseBar ζ * prodC (List.zip ((diffSorted I H).map (fun idx => V.getD idx (fun _ => 0))) ms)
                  (fun pair => slotFactorC q r n ω ζ pair.1 pair.2)))
          else 0) =
        C.ofRat (((4 ^ r : Nat) : Rat) * (eps r) ^ m) *
          sumC (subsetsLe N r) (fun I =>
            if subBool H I && decide ((diffSorted I H).length = m) then
              C.ofR (b I) * sumC (allSlotMaps r m) (fun ms =>
                if (∀ j : Fin m, SignedSlot.pos ⟨j.val, by omega⟩ ∈ ms) ∧
                   (∀ s ∈ ms, ∃ j : Fin m, s = SignedSlot.pos ⟨j.val, by omega⟩) ∧ ms.Nodup then
                  prodC (List.zip ((diffSorted I H).map (fun idx => V.getD idx (fun _ => 0))) ms)
                    (fun pair => match pair.2 with | SignedSlot.pos j => chiG q n (ω j) pair.1 | _ => 1)
                else 0)
            else 0) := by
      rw [← sumC_mul_left]
      apply sumC_congr; intro I _
      by_cases hc : (subBool H I && decide ((diffSorted I H).length = m)) = true
      · simp only [hc, ite_true]
        have hdlen : (diffSorted I H).length = m := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hc).2
        have hms_len : ∀ ms ∈ allSlotMaps r m, ms.length = m := by
          intro ms hms
          have hgen : ∀ (k : Nat) (L : List (SignedSlot r)), L ∈ allSlotMaps r k → L.length = k := by
            intro k; induction k with
            | zero => intro L hL; simp [allSlotMaps] at hL; subst hL; rfl
            | succ k ihk =>
              intro L hL; simp only [allSlotMaps, List.mem_flatMap, List.mem_map] at hL
              obtain ⟨_, _, rest, hrest, rfl⟩ := hL; simp [ihk rest hrest]
          exact hgen m ms hms
        have hcon_ms : sumC (allSlotMaps r m) (fun ms =>
              sumC (tuplesMod 4 r) (fun ζ =>
                phaseBar ζ * prodC (List.zip ((diffSorted I H).map (fun idx => V.getD idx (fun _ => 0))) ms)
                  (fun pair => slotFactorC q r n ω ζ pair.1 pair.2))) =
            sumC (allSlotMaps r m) (fun ms =>
              if (∀ j : Fin m, SignedSlot.pos ⟨j.val, by omega⟩ ∈ ms) ∧
                 (∀ s ∈ ms, ∃ j : Fin m, s = SignedSlot.pos ⟨j.val, by omega⟩) ∧ ms.Nodup then
                C.ofRat (((4 ^ r : Nat) : Rat) * (eps r) ^ m) *
                  prodC (List.zip ((diffSorted I H).map (fun idx => V.getD idx (fun _ => 0))) ms)
                    (fun pair => match pair.2 with | SignedSlot.pos j => chiG q n (ω j) pair.1 | _ => 1)
              else 0) :=
          sumC_congr (fun ms hms => hms_eval ((diffSorted I H).map (fun idx => V.getD idx (fun _ => 0))) (by rw [List.length_map, hdlen]) ms (hms_len ms hms))
        rw [hcon_ms]
        have hpull_ms : sumC (allSlotMaps r m) (fun ms =>
              if (∀ j : Fin m, SignedSlot.pos ⟨j.val, by omega⟩ ∈ ms) ∧
                 (∀ s ∈ ms, ∃ j : Fin m, s = SignedSlot.pos ⟨j.val, by omega⟩) ∧ ms.Nodup then
                C.ofRat (((4 ^ r : Nat) : Rat) * (eps r) ^ m) *
                  prodC (List.zip ((diffSorted I H).map (fun idx => V.getD idx (fun _ => 0))) ms)
                    (fun pair => match pair.2 with | SignedSlot.pos j => chiG q n (ω j) pair.1 | _ => 1)
              else 0) =
            C.ofRat (((4 ^ r : Nat) : Rat) * (eps r) ^ m) *
              sumC (allSlotMaps r m) (fun ms =>
                if (∀ j : Fin m, SignedSlot.pos ⟨j.val, by omega⟩ ∈ ms) ∧
                   (∀ s ∈ ms, ∃ j : Fin m, s = SignedSlot.pos ⟨j.val, by omega⟩) ∧ ms.Nodup then
                  prodC (List.zip ((diffSorted I H).map (fun idx => V.getD idx (fun _ => 0))) ms)
                    (fun pair => match pair.2 with | SignedSlot.pos j => chiG q n (ω j) pair.1 | _ => 1)
                else 0) := by
          rw [← sumC_mul_left]
          apply sumC_congr; intro ms _; split <;> simp [C.mul_zero]
        rw [hpull_ms, ← C.mul_assoc, C.mul_comm (C.ofR (b I)), C.mul_assoc]
      · have hf := Bool.eq_false_iff.mpr hc; simp [hf, C.mul_zero]
    rw [hpull, ← C.mul_assoc, ← C.ofRat_mul_eq]
    have hcancel : (((4 ^ r : Nat) : Rat)⁻¹) * (((4 ^ r : Nat) : Rat) * (eps r) ^ m) = (eps r) ^ m := by
      rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ h4r_ne, Rat.one_mul]
    rw [hcancel]; congr 1
    -- Finally, establish the EXACT BIJECTION between:
    --   LHS: pairs `(I ∈ subsetsLe N r with H ⊆ I, |I \ H| = m)` × valid permutation `ms ∈ allSlotMaps r m`
    --   RHS: ordered tuples `x ∈ tuplesMod N m` with `(h ++ x).Nodup`!
    -- Look how clean the bijection is:
    -- Given `x ∈ tuplesMod N m` with `(h ++ x).Nodup`:
    --   `I = sortList (h ++ x)` has `H ⊆ I`, `diffSorted I H = sortList x` (length `m`),
    --   and `ms` assigns to each element `u` of `sortList x` the unique `SignedSlot.pos ⟨j, _⟩` where `x[j] = u`!
    -- Conversely, given `(I, ms)` with `D = diffSorted I H` of length `m` and `ms` a permutation of `pos 0..pos (m-1)`:
    --   `x` has `x[j] =` the unique element `u ∈ D` paired with `pos j` in `zip D ms`!
    -- And the character products are IDENTICAL because `prodC` is commutative over finite lists!
    have hbij : sumC (subsetsLe N r) (fun I =>
          if subBool H I && decide ((diffSorted I H).length = m) then
            C.ofR (b I) * sumC (allSlotMaps r m) (fun ms =>
              if (∀ j : Fin m, SignedSlot.pos ⟨j.val, by omega⟩ ∈ ms) ∧
                 (∀ s ∈ ms, ∃ j : Fin m, s = SignedSlot.pos ⟨j.val, by omega⟩) ∧ ms.Nodup then
                prodC (List.zip ((diffSorted I H).map (fun idx => V.getD idx (fun _ => 0))) ms)
                  (fun pair => match pair.2 with | SignedSlot.pos j => chiG q n (ω j) pair.1 | _ => 1)
              else 0)
          else 0) = fourierT q r n N V b m h ω := by
      -- Group RHS `fourierT` by `I = sortList (h ++ x) ∈ subsetsLe N r`!
      unfold fourierT
      have hgroup : sumC (tuplesMod N m) (fun x =>
            C.ofR (bTuple N r b h x) *
              prodC (List.finRange m) (fun j =>
                if hlt : j.val < r then chiG q n (ω ⟨j.val, hlt⟩) (V.getD (x.getD j.val 0) (fun _ => 0)) else 1)) =
          sumC (subsetsLe N r) (fun I =>
            if subBool H I && decide ((diffSorted I H).length = m) then
              C.ofR (b I) * sumC (tuplesMod N m) (fun x =>
                if x.Nodup ∧ sortList x = diffSorted I H then
                  prodC (List.finRange m) (fun j => chiG q n (ω ⟨j.val, by omega⟩) (V.getD (x.getD j.val 0) (fun _ => 0)))
                else 0)
            else 0) := by
        -- Swap `sumC (subsetsLe N r)` inside `sumC (tuplesMod N m)`!
        have hrhs_swap : sumC (subsetsLe N r) (fun I =>
              if subBool H I && decide ((diffSorted I H).length = m) then
                C.ofR (b I) * sumC (tuplesMod N m) (fun x =>
                  if x.Nodup ∧ sortList x = diffSorted I H then
                    prodC (List.finRange m) (fun j => chiG q n (ω ⟨j.val, by omega⟩) (V.getD (x.getD j.val 0) (fun _ => 0)))
                  else 0)
              else 0) =
            sumC (tuplesMod N m) (fun x =>
              sumC (subsetsLe N r) (fun I =>
                if (subBool H I && decide ((diffSorted I H).length = m)) = true ∧ x.Nodup ∧ sortList x = diffSorted I H then
                  C.ofR (b I) * prodC (List.finRange m) (fun j => chiG q n (ω ⟨j.val, by omega⟩) (V.getD (x.getD j.val 0) (fun _ => 0)))
                else 0)) := by
          rw [sumC_swap]
          apply sumC_congr; intro I _
          by_cases hc : (subBool H I && decide ((diffSorted I H).length = m)) = true
          · simp only [hc, ite_true, true_and, ← sumC_mul_left]
            apply sumC_congr; intro x _; split <;> simp [C.mul_zero]
          · have hf := Bool.eq_false_iff.mpr hc
            simp only [hf, Bool.false_eq_true, ite_false, false_and]
            have h0 : ∀ L : List (List Nat), sumC L (fun _ => (0 : C)) = 0 := by
              intro L; induction L with | nil => rfl | cons _ _ ihL => simp [sumC, C.zero_add, ihL]
            exact (h0 _).symm
        rw [hrhs_swap]
        apply sumC_congr; intro x hx
        have hx_spec := mem_tuplesMod_iff.mp hx
        by_cases hnd : (h ++ x).Nodup
        · have hx_nd : x.Nodup := (List.nodup_append.mp hnd).2.1
          have hdisj : ∀ a ∈ h, ∀ b ∈ x, a ≠ b := (List.nodup_append.mp hnd).2.2
          have hlen_hx : (h ++ x).length ≤ r := by simp [hh_len, hx_spec.1]; omega
          have hlt_hx : ∀ v ∈ h ++ x, v < N := fun v hv => by
            rcases List.mem_append.mp hv with hv1 | hv2
            · exact hh_lt v hv1
            · exact hx_spec.2 v hv2
          let I0 := sortList (h ++ x)
          have hI0_mem : I0 ∈ subsetsLe N r := mem_subsetsLe_iff.mpr
            ⟨by rw [sortList_length_of_nodup hnd]; exact hlen_hx, sortList_pairwise _, fun v hv => hlt_hx v ((mem_sortList_iff _ v).mp hv)⟩
          have hI0_cond : (subBool H I0 && decide ((diffSorted I0 H).length = m)) = true ∧
              x.Nodup ∧ sortList x = diffSorted I0 H := by
            have hHI0 : subBool H I0 = true := subBool_eq_true_iff.mpr (fun z hz =>
              (mem_sortList_iff _ z).mpr (List.mem_append_left x ((mem_sortList_iff h z).mp hz)))
            have hdiff_eq : sortList x = diffSorted I0 H := by
              apply sortList_eq_of_mem_iff (sortList_pairwise x) (diffSorted_pairwise (sortList_pairwise _) hHpw)
              intro z; rw [mem_sortList_iff, mem_diffSorted_iff (sortList_pairwise _) hHpw, mem_sortList_iff, List.mem_append, mem_sortList_iff]
              constructor
              · intro hzx; exact ⟨Or.inr hzx, fun hzh => hdisj z hzh z hzx rfl⟩
              · rintro ⟨hzh | hzx, hnz⟩; exact absurd hzh hnz; exact hzx
            have hdiff_len : (diffSorted I0 H).length = m := by
              rw [← hdiff_eq, sortList_length_of_nodup hx_nd, hx_spec.1]
            exact ⟨by simp [hHI0, hdiff_len], hx_nd, hdiff_eq⟩
          have huniq : ∀ I ∈ subsetsLe N r,
              ((subBool H I && decide ((diffSorted I H).length = m)) = true ∧ x.Nodup ∧ sortList x = diffSorted I H) ↔
              I = I0 := by
            intro I hI; constructor
            · rintro ⟨hc, _, hdiff⟩
              have hIspec := mem_subsetsLe_iff.mp hI
              have hHI := subBool_eq_true_iff.mp (Bool.and_eq_true _ _ |>.mp hc).1
              apply sortList_eq_of_mem_iff hIspec.2.1 (sortList_pairwise _)
              intro z; rw [mem_sortList_iff, List.mem_append]
              constructor
              · intro hzI
                by_cases hzH : z ∈ H
                · exact Or.inl ((mem_sortList_iff h z).mp hzH)
                · right; rw [← mem_sortList_iff, hdiff, mem_diffSorted_iff hIspec.2.1 hHpw]; exact ⟨hzI, hzH⟩
              · rintro (hzh | hzx)
                · exact hHI z ((mem_sortList_iff h z).mpr hzh)
                · have : z ∈ diffSorted I H := by rw [← hdiff, mem_sortList_iff]; exact hzx
                  exact ((mem_diffSorted_iff hIspec.2.1 hHpw).mp this).1
            · rintro rfl; exact hI0_cond
          have hsum_I0 : sumC (subsetsLe N r) (fun I =>
                if (subBool H I && decide ((diffSorted I H).length = m)) = true ∧ x.Nodup ∧ sortList x = diffSorted I H then
                  C.ofR (b I) * prodC (List.finRange m) (fun j => chiG q n (ω ⟨j.val, by omega⟩) (V.getD (x.getD j.val 0) (fun _ => 0)))
                else 0) =
              C.ofR (b I0) * prodC (List.finRange m) (fun j => chiG q n (ω ⟨j.val, by omega⟩) (V.getD (x.getD j.val 0) (fun _ => 0))) := by
            let termI (I : List Nat) : C :=
              C.ofR (b I) * prodC (List.finRange m) (fun j => chiG q n (ω ⟨j.val, by omega⟩) (V.getD (x.getD j.val 0) (fun _ => 0)))
            have hcon : sumC (subsetsLe N r) (fun I =>
                  if (subBool H I && decide ((diffSorted I H).length = m)) = true ∧ x.Nodup ∧ sortList x = diffSorted I H then termI I else 0) =
                sumC (subsetsLe N r) (fun I => if I = I0 then termI I else 0) := by
              apply sumC_congr; intro I hI
              by_cases hII0 : I = I0
              · have hc := (huniq I hI).mpr hII0; rw [ite_eq_left hc, ite_eq_left hII0]
              · have hnc : ¬ ((subBool H I && decide ((diffSorted I H).length = m)) = true ∧ x.Nodup ∧ sortList x = diffSorted I H) :=
                  fun h => hII0 ((huniq I hI).mp h)
                rw [ite_eq_right hnc, ite_eq_right hII0]
            change sumC (subsetsLe N r) (fun I =>
              if (subBool H I && decide ((diffSorted I H).length = m)) = true ∧ x.Nodup ∧ sortList x = diffSorted I H then termI I else 0) = termI I0
            rw [hcon]
            have hpick : ∀ (L : List (List Nat)), L.Nodup → I0 ∈ L →
                sumC L (fun I => if I = I0 then termI I else 0) = termI I0 := by
              intro L; induction L with
              | nil => intro _ hm; cases hm
              | cons y ys ihL =>
                intro hndL hmL; rw [List.nodup_cons] at hndL
                by_cases hy : y = I0
                · subst hy
                  have h0 : ∀ M : List (List Nat), I0 ∉ M → sumC M (fun I => if I = I0 then termI I else 0) = 0 := by
                    intro M; induction M with
                    | nil => intro _; rfl
                    | cons z zs ihz =>
                      intro hni; have hne : z ≠ I0 := fun e => hni (e ▸ List.mem_cons_self ..)
                      rw [sumC_cons, ite_eq_right hne, C.zero_add]
                      exact ihz (fun e => hni (List.mem_cons_of_mem z e))
                  rw [sumC_cons, ite_eq_left rfl, h0 ys hndL.1, C.add_zero]
                · have hm' : I0 ∈ ys := by rcases List.mem_cons.mp hmL with rfl | h'; exact absurd rfl hy; exact h'
                  rw [sumC_cons, ite_eq_right hy, C.zero_add, ihL hndL.2 hm']
            exact hpick (subsetsLe N r) (subsetsLe_nodup N r) hI0_mem
          rw [hsum_I0]
          have hb_eq : bTuple N r b h x = b I0 := by
            unfold bTuple; rw [ite_eq_left ⟨hnd, hlen_hx, hlt_hx⟩]
          rw [hb_eq]; congr 1
          apply prodC_congr; intro j _
          have hjr : j.val < r := by omega
          simp [hjr]
        · -- Not `(h ++ x).Nodup`: LHS = 0 (`bTuple = 0`), and RHS = 0 (no `I` can satisfy `x.Nodup ∧ sortList x = diffSorted I H` because `x` either isn't Nodup or meets `H`!)
          have hb0 : bTuple N r b h x = 0 := by unfold bTuple; simp [hnd]
          rw [hb0]; change 0 * _ = _; rw [C.zero_mul]
          have h0 : ∀ (L : List (List Nat)) (f : List Nat → C),
              (∀ I ∈ L, ¬ ((subBool H I && decide ((diffSorted I H).length = m)) = true ∧ x.Nodup ∧ sortList x = diffSorted I H)) →
              sumC L (fun I => if (subBool H I && decide ((diffSorted I H).length = m)) = true ∧ x.Nodup ∧ sortList x = diffSorted I H then f I else 0) = 0 := by
            intro L f; induction L with
            | nil => intro _; rfl
            | cons I Is ihL =>
              intro hL; have h1 := hL I (List.mem_cons_self ..)
              simp only [sumC, h1, ite_false, C.zero_add]
              exact ihL (fun y hy => hL y (List.mem_cons_of_mem I hy))
          symm; apply h0; intro I hI ⟨_, hxnd, hdiff⟩
          apply hnd; rw [List.nodup_append]
          refine ⟨hh_nd, hxnd, fun a ha b' hb' heq => ?_⟩
          subst heq
          have haH : a ∈ H := (mem_sortList_iff h a).mpr ha
          have haD : a ∈ diffSorted I H := by rw [← hdiff, mem_sortList_iff]; exact hb'
          exact ((mem_diffSorted_iff (mem_subsetsLe_iff.mp hI).2.1 hHpw).mp haD).2 haH
      rw [hgroup]
      apply sumC_congr; intro I hI
      by_cases hc : (subBool H I && decide ((diffSorted I H).length = m)) = true
      · simp only [hc, ite_true]; congr 1
        -- Bijection for FIXED `D = diffSorted I H` (length `m`, strictly sorted, `< N`):
        -- `∑_{ms valid perm} ∏_{(u, pos j) ∈ zip D ms} χ_{ω_j}(V[u]) = ∑_{x ∈ tuplesMod N m, x.Nodup ∧ sortList x = D} ∏_{j<m} χ_{ω_j}(V[x_j])`!
        let D := diffSorted I H
        have hIspec := mem_subsetsLe_iff.mp hI
        have hDpw : D.Pairwise (· < ·) := diffSorted_pairwise hIspec.2.1 hHpw
        have hDlen : D.length = m := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hc).2
        have hDlt : ∀ u ∈ D, u < N := fun u hu => hIspec.2.2 u ((mem_diffSorted_iff hIspec.2.1 hHpw).mp hu).1
        -- Define explicit inverse maps `msToX` and `xToMs` between valid `ms` and valid `x`!
        let msToX (ms : List (SignedSlot r)) : List Nat :=
          (List.finRange m).map (fun j =>
            match (List.zip D ms).find? (fun p => decide (p.2 = SignedSlot.pos ⟨j.val, by omega⟩)) with
            | some p => p.1
            | none => 0)
        let xToMs (x : List Nat) : List (SignedSlot r) :=
          D.map (fun u =>
            match (List.finRange m).find? (fun j => decide (x.getD j.val 0 = u)) with
            | some j => SignedSlot.pos ⟨j.val, by omega⟩
            | none => SignedSlot.zero)
        -- Helper: bijection between two Nodup lists preserves `sumC`!
        have hsum_bij : ∀ {α β : Type} [DecidableEq α] [DecidableEq β]
            (A : List α) (B : List β) (f : α → β) (g : β → α) (FA : α → C) (FB : β → C),
            A.Nodup → B.Nodup →
            (∀ a ∈ A, f a ∈ B ∧ g (f a) = a ∧ FA a = FB (f a)) →
            (∀ b ∈ B, g b ∈ A ∧ f (g b) = b) →
            sumC A FA = sumC B FB := by
          intro α β _ _ A B f g FA FB hndA hndB hf hg
          have hgen : ∀ (L : List α) (M : List β), L.Nodup → M.Nodup →
              (∀ a ∈ L, f a ∈ M ∧ g (f a) = a ∧ FA a = FB (f a)) →
              (∀ b ∈ M, g b ∈ L ∧ f (g b) = b) →
              sumC L FA = sumC M FB := by
            intro L; induction L with
            | nil =>
              intro M _ _ _ hM
              cases M with
              | nil => rfl
              | cons b _ => exact absurd (hM b (List.mem_cons_self ..)).1 List.not_mem_nil
            | cons a as ihL =>
              intro M hndL hndM hL hM
              rw [List.nodup_cons] at hndL
              have hfa := hL a (List.mem_cons_self ..)
              obtain ⟨M1, M2, rfl⟩ := List.append_of_mem hfa.1
              rw [sumC_cons, sumC_append, sumC_cons, ← C.add_assoc, C.add_comm (sumC M1 FB) (FB (f a)),
                  C.add_assoc, ← sumC_append, hfa.2.2]
              congr 1
              have hndM' : (M1 ++ M2).Nodup := by
                have h1 := List.nodup_append.mp hndM; rw [List.nodup_cons] at h1
                exact List.nodup_append.mpr ⟨h1.1, h1.2.1.2, fun u hu v hv => h1.2.2 u hu v (List.mem_cons_of_mem (f a) hv)⟩
              have hfani : f a ∉ M1 ++ M2 := by
                have h1 := List.nodup_append.mp hndM; rw [List.nodup_cons] at h1
                intro hm; rcases List.mem_append.mp hm with h1' | h2'
                · exact h1.2.2 (f a) h1' (f a) (List.mem_cons_self ..) rfl
                · exact h1.2.1.1 h2'
              apply ihL (M1 ++ M2) hndL.2 hndM'
              · intro x hx
                have hfx := hL x (List.mem_cons_of_mem a hx)
                have hne : f x ≠ f a := fun e => hndL.1 (by
                  have hxa : x = a := by rw [← hfx.2.1, e, hfa.2.1]
                  exact hxa ▸ hx)
                have hmem' : f x ∈ M1 ++ M2 := by
                  have h1 := hfx.1
                  simp only [List.mem_append, List.mem_cons] at h1 ⊢
                  rcases h1 with h1' | heq | h2'
                  · exact Or.inl h1'
                  · exact absurd heq hne
                  · exact Or.inr h2'
                exact ⟨hmem', hfx.2.1, hfx.2.2⟩
              · intro b hb
                have hgb := hM b (by
                  simp only [List.mem_append, List.mem_cons] at hb ⊢
                  rcases hb with h1' | h2'; exact Or.inl h1'; exact Or.inr (Or.inr h2'))
                have hne : g b ≠ a := fun e => hfani (by
                  have hbf : b = f a := by rw [← hgb.2, e]
                  exact hbf ▸ hb)
                have hmem' : g b ∈ as := by
                  rcases List.mem_cons.mp hgb.1 with heq | h'
                  · exact absurd heq hne
                  · exact h'
                exact ⟨hmem', hgb.2⟩
          exact hgen A B hndA hndB hf hg
        -- Filter both sides to their active Nodup lists and apply `hsum_bij`!
        let validMs (ms : List (SignedSlot r)) : Prop :=
          (∀ j : Fin m, SignedSlot.pos ⟨j.val, by omega⟩ ∈ ms) ∧
          (∀ s ∈ ms, ∃ j : Fin m, s = SignedSlot.pos ⟨j.val, by omega⟩) ∧ ms.Nodup
        let validX (x : List Nat) : Prop := x.Nodup ∧ sortList x = D
        have hsum_fil : ∀ {α : Type} (L : List α) (P : α → Prop) [DecidablePred P] (F : α → C),
            sumC L (fun a => if P a then F a else 0) = sumC (L.filter (fun a => decide (P a))) F := by
          intro _ L P _ F; induction L with
          | nil => rfl
          | cons a as ih =>
            by_cases hP : P a
            · simp [sumC, hP, ih]
            · simp [sumC, hP, C.zero_add, ih]
        rw [hsum_fil (allSlotMaps r m) validMs, hsum_fil (tuplesMod N m) validX]
        -- Helper: `allSlotMaps r k` is Nodup!
        have hall_nd : ∀ k, (allSlotMaps r k).Nodup := by
          have hsl_nd : (allSignedSlots r).Nodup := by
            unfold allSignedSlots
            rw [List.nodup_append, List.nodup_cons]
            refine ⟨⟨by simp, nodup_map_of_inj (fun _ _ h => SignedSlot.pos.inj h) (List.nodup_finRange r)⟩,
                    nodup_map_of_inj (fun _ _ h => SignedSlot.neg.inj h) (List.nodup_finRange r),
                    fun a ha b hb => by
                      rw [List.mem_map] at hb; obtain ⟨_, _, rfl⟩ := hb
                      rcases List.mem_cons.mp ha with rfl | ha'
                      · intro h; cases h
                      · rw [List.mem_map] at ha'; obtain ⟨_, _, rfl⟩ := ha'; intro h; cases h⟩
          intro k; induction k with
          | zero => simp [allSlotMaps]
          | succ k ihk =>
            unfold allSlotMaps
            apply nodup_flatMap_of_disj
            · intro s _; exact nodup_map_of_inj (fun _ _ h => (List.cons.inj h).2) ihk
            · exact hsl_nd.imp (fun {s1 s2} hne u hu1 hu2 => by
                rw [List.mem_map] at hu1 hu2; obtain ⟨_, _, rfl⟩ := hu1; obtain ⟨_, _, heq⟩ := hu2
                exact hne (List.cons.inj heq).1.symm)
        have hndA : ((allSlotMaps r m).filter (fun ms => decide (validMs ms))).Nodup := (hall_nd m).filter _
        have hndB : ((tuplesMod N m).filter (fun x => decide (validX x))).Nodup := (tuplesMod_nodup N m).filter _
        -- Helper: `ms` in `allSlotMaps r m` has length `m`!
        have hms_len_of_mem : ∀ ms ∈ allSlotMaps r m, ms.length = m := by
          have hgen : ∀ k (L : List (SignedSlot r)), L ∈ allSlotMaps r k → L.length = k := by
            intro k; induction k with
            | zero => intro L hL; simp [allSlotMaps] at hL; subst hL; rfl
            | succ k ihk =>
              intro L hL; simp only [allSlotMaps, List.mem_flatMap, List.mem_map] at hL
              obtain ⟨_, _, rest, hrest, rfl⟩ := hL; simp [ihk rest hrest]
          exact hgen m
        -- Verify the bijection laws on `msToX` and `xToMs`!
        have hms_find : ∀ (ms : List (SignedSlot r)) (hmlen : ms.length = m), validMs ms →
            ∀ j : Fin m, ∃ idx : Nat, ∃ hidx : idx < m,
              ms[idx]'(by rw [hmlen]; exact hidx) = SignedSlot.pos ⟨j.val, by omega⟩ ∧
              (msToX ms).getD j.val 0 = D[idx]'(by rw [hDlen]; exact hidx) := by
          intro ms hmlen hvm j
          have hmem := hvm.1 j
          obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
          have hidxm : idx < m := by omega
          refine ⟨idx, hidxm, hget, ?_⟩
          have hzip_find : (List.zip D ms).find? (fun p => decide (p.2 = SignedSlot.pos ⟨j.val, by omega⟩)) =
              some (D[idx]'(by omega), SignedSlot.pos ⟨j.val, by omega⟩) := by
            have hgen : ∀ (L : List (Nat × SignedSlot r)) (t : Nat × SignedSlot r),
                (L.map Prod.snd).Nodup → t ∈ L →
                L.find? (fun p => decide (p.2 = t.2)) = some t := by
              intro L t; induction L with
              | nil => intro _ hm; cases hm
              | cons p ps ihL =>
                intro hndP hmP; simp only [List.map_cons, List.nodup_cons] at hndP
                rcases List.mem_cons.mp hmP with rfl | hps
                · simp
                · have hne : p.2 ≠ t.2 := fun e => hndP.1 (e ▸ List.mem_map.mpr ⟨t, hps, rfl⟩)
                  simp [hne, ihL hndP.2 hps]
            have hmap2 : (List.zip D ms).map Prod.snd = ms := by
              apply List.ext_getElem
              · simp [hDlen, hmlen]
              · intro i hi1 hi2; simp
            have htmem : (D[idx]'(by omega), SignedSlot.pos ⟨j.val, by omega⟩) ∈ List.zip D ms := by
              have hlenz : (List.zip D ms).length = m := by simp [hDlen, hmlen]
              have hgi := List.getElem_mem (l := List.zip D ms) (n := idx) (by omega)
              simp only [List.getElem_zip, hget] at hgi; exact hgi
            exact hgen (List.zip D ms) _ (by rw [hmap2]; exact hvm.2.2) htmem
          dsimp only [msToX]
          rw [list_getD_eq_getElem _ _ _ (by simp [j.isLt]), List.getElem_map]
          have hfj : (List.finRange m)[j.val]'(by simp [j.isLt]) = j := Fin.ext (by simp)
          rw [hfj, hzip_find]
        have hx_find : ∀ (x : List Nat), x.length = m → validX x →
            ∀ (idx : Nat) (hidx : idx < m),
              ∃ j : Fin m, x.getD j.val 0 = D[idx]'(by omega) ∧
              (xToMs x)[idx]'(by simp [xToMs, hDlen]; exact hidx) = SignedSlot.pos ⟨j.val, by omega⟩ := by
          intro x hxlen hvx idx hidx
          have hmemx : D[idx]'(by omega) ∈ x := by
            rw [← mem_sortList_iff, hvx.2]; exact List.getElem_mem _
          obtain ⟨jval, hjval, hjget⟩ := List.getElem_of_mem hmemx
          have hjm : jval < m := by omega
          let j : Fin m := ⟨jval, hjm⟩
          have hgetD : x.getD j.val 0 = D[idx]'(by omega) := by
            rw [list_getD_eq_getElem _ _ _ (by omega)]; exact hjget
          have hfin_find : (List.finRange m).find? (fun k => decide (x.getD k.val 0 = D[idx]'(by omega))) = some j := by
            have hgen : ∀ (L : List (Fin m)), j ∈ L →
                (∀ k ∈ L, x.getD k.val 0 = D[idx]'(by omega) → k = j) →
                L.find? (fun k => decide (x.getD k.val 0 = D[idx]'(by omega))) = some j := by
              intro L; induction L with
              | nil => intro hm; cases hm
              | cons k ks ihL =>
                intro hm huniq'
                by_cases hkj : k = j
                · subst hkj; simp only [List.find?_cons, decide_eq_true hgetD]
                · have hne : x.getD k.val 0 ≠ D[idx]'(by omega) := fun e => hkj (huniq' k (List.mem_cons_self ..) e)
                  have hm' : j ∈ ks := by rcases List.mem_cons.mp hm with rfl | h'; exact absurd rfl hkj; exact h'
                  simp only [List.find?_cons, decide_eq_false hne, ihL hm' (fun y hy => huniq' y (List.mem_cons_of_mem k hy))]
            apply hgen (List.finRange m) (List.mem_finRange j)
            intro k _ hk
            rw [list_getD_eq_getElem _ _ _ (by omega)] at hk
            have heq := nodup_getElem_inj hvx.1 (by omega) (by omega) (hk.trans hjget.symm)
            exact Fin.ext heq
          refine ⟨j, hgetD, ?_⟩
          simp only [xToMs, List.getElem_map, hfin_find]
        apply hsum_bij _ _ msToX xToMs _ _ hndA hndB
        · -- Forward map: `ms ↦ x = msToX ms`
          intro ms hms
          rw [List.mem_filter, decide_eq_true_eq] at hms
          have hmlen := hms_len_of_mem ms hms.1
          have hvm := hms.2
          have hxlen : (msToX ms).length = m := by simp [msToX]
          have hx_nodup : (msToX ms).Nodup := by
            apply nodup_of_getElem_inj
            intro i1 i2 hi1 hi2 heq
            have h1 := hms_find ms hmlen hvm ⟨i1, by omega⟩
            have h2 := hms_find ms hmlen hvm ⟨i2, by omega⟩
            obtain ⟨idx1, hidx1, hms1, hx1⟩ := h1
            obtain ⟨idx2, hidx2, hms2, hx2⟩ := h2
            rw [list_getD_eq_getElem _ _ _ hi1] at hx1
            rw [list_getD_eq_getElem _ _ _ hi2] at hx2
            have hDeq : D[idx1]'(by omega) = D[idx2]'(by omega) := by rw [← hx1, ← hx2, heq]
            have hDnd : D.Nodup := hDpw.imp (fun h => Nat.ne_of_lt h)
            have hidx_eq : idx1 = idx2 := nodup_getElem_inj hDnd (by omega) (by omega) hDeq
            subst hidx_eq
            exact congrArg Fin.val (SignedSlot.pos.inj (hms1.symm.trans hms2))
          have hx_sort : sortList (msToX ms) = D := by
            apply sortList_eq_of_mem_iff (sortList_pairwise _) hDpw
            intro z; rw [mem_sortList_iff]
            constructor
            · intro hz
              obtain ⟨jval, hjval, rfl⟩ := List.getElem_of_mem hz
              obtain ⟨idx, hidx, _, hx1⟩ := hms_find ms hmlen hvm ⟨jval, by omega⟩
              rw [list_getD_eq_getElem _ _ _ hjval] at hx1
              rw [hx1]; exact List.getElem_mem _
            · intro hz
              obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hz
              have hms_mem : ms[idx]'(by omega) ∈ ms := List.getElem_mem _
              obtain ⟨j, hj⟩ := hvm.2.1 _ hms_mem
              obtain ⟨idx', hidx', hms', hx'⟩ := hms_find ms hmlen hvm j
              have hidx_eq : idx' = idx := nodup_getElem_inj hvm.2.2 (by omega) (by omega) (hms'.trans hj.symm)
              subst hidx_eq
              rw [list_getD_eq_getElem _ _ _ (by omega)] at hx'
              rw [← hx']; exact List.getElem_mem _
          have hx_mem : msToX ms ∈ (tuplesMod N m).filter (fun x => decide (validX x)) := by
            rw [List.mem_filter, decide_eq_true_eq, mem_tuplesMod_iff]
            refine ⟨⟨hxlen, fun v hv => hDlt v (by rw [← hx_sort, mem_sortList_iff]; exact hv)⟩, hx_nodup, hx_sort⟩
          have hround : xToMs (msToX ms) = ms := by
            apply List.ext_getElem
            · simp [xToMs, hDlen, hmlen]
            · intro idx hi1 hi2
              have hidx : idx < m := by omega
              obtain ⟨j, hgetD, hxm⟩ := hx_find (msToX ms) hxlen ⟨hx_nodup, hx_sort⟩ idx hidx
              obtain ⟨idx', hidx', hms', hx'⟩ := hms_find ms hmlen hvm j
              have hDnd : D.Nodup := hDpw.imp (fun h => Nat.ne_of_lt h)
              have hidx_eq : idx' = idx := nodup_getElem_inj hDnd (by omega) (by omega) (hx'.symm.trans hgetD)
              subst hidx_eq
              rw [hxm, hms']
          -- Product equality: `prodC (zip (V[D]) ms) = prodC (finRange m) (fun j => χ_{ω_j}(V[(msToX ms)_j]))`!
          have hprod_eq : prodC (List.zip (D.map (fun idx => V.getD idx (fun _ => 0))) ms)
                (fun pair => match pair.2 with | SignedSlot.pos j => chiG q n (ω j) pair.1 | _ => 1) =
              prodC (List.finRange m) (fun j => chiG q n (ω ⟨j.val, by omega⟩) (V.getD ((msToX ms).getD j.val 0) (fun _ => 0))) := by
            -- Map both products to `prodC` over `List.finRange m` via the permutation `idx ↦ j`!
            have hL : prodC (List.zip (D.map (fun idx => V.getD idx (fun _ => 0))) ms)
                  (fun pair => match pair.2 with | SignedSlot.pos j => chiG q n (ω j) pair.1 | _ => 1) =
                prodC (List.finRange m) (fun i =>
                  match ms[i.val]'(by omega) with
                  | SignedSlot.pos j => chiG q n (ω j) (V.getD (D[i.val]'(by omega)) (fun _ => 0))
                  | _ => 1) := by
              have hzip_eq : List.zip (D.map (fun idx => V.getD idx (fun _ => 0))) ms =
                  (List.finRange m).map (fun i => (V.getD (D[i.val]'(by omega)) (fun _ => 0), ms[i.val]'(by omega))) := by
                apply List.ext_getElem
                · simp [hDlen, hmlen]
                · intro i hi1 hi2; simp
              rw [hzip_eq]
              have hmp : ∀ {α β : Type} (L : List α) (g : α → β) (f : β → C), prodC (L.map g) f = prodC L (fun x => f (g x)) := by
                intro _ _ L g f; induction L with | nil => rfl | cons _ _ ih => simp [prodC, ih]
              exact hmp _ _ _
            rw [hL]
            -- Prove `prodC` over a bijection of `Fin m` is invariant!
            have hprod_bij : ∀ (A B : List (Fin m)) (f : Fin m → Fin m) (g : Fin m → Fin m) (FA FB : Fin m → C),
                A.Nodup → B.Nodup →
                (∀ a ∈ A, f a ∈ B ∧ g (f a) = a ∧ FA a = FB (f a)) →
                (∀ b ∈ B, g b ∈ A ∧ f (g b) = b) →
                prodC A FA = prodC B FB := by
              intro A; induction A with
              | nil => intro B _ _ _ _ _ _ _ hB; cases B with | nil => rfl | cons b _ => exact absurd (hB b (List.mem_cons_self ..)).1 List.not_mem_nil
              | cons a as ihA =>
                intro B f g FA FB hnd1 hnd2 hf1 hg1
                rw [List.nodup_cons] at hnd1
                have hfa := hf1 a (List.mem_cons_self ..)
                obtain ⟨B1, B2, rfl⟩ := List.append_of_mem hfa.1
                rw [prodC_cons, prodC_append, prodC_cons, ← C.mul_assoc, C.mul_comm (prodC B1 FB) (FB (f a)),
                    C.mul_assoc, ← prodC_append, hfa.2.2]
                congr 1
                have hndB' : (B1 ++ B2).Nodup := by
                  have h1 := List.nodup_append.mp hnd2; rw [List.nodup_cons] at h1
                  exact List.nodup_append.mpr ⟨h1.1, h1.2.1.2, fun u hu v hv => h1.2.2 u hu v (List.mem_cons_of_mem (f a) hv)⟩
                have hfani : f a ∉ B1 ++ B2 := by
                  have h1 := List.nodup_append.mp hnd2; rw [List.nodup_cons] at h1
                  intro hm; rcases List.mem_append.mp hm with h1' | h2'
                  · exact h1.2.2 (f a) h1' (f a) (List.mem_cons_self ..) rfl
                  · exact h1.2.1.1 h2'
                apply ihA (B1 ++ B2) f g FA FB hnd1.2 hndB'
                · intro x hx
                  have hfx := hf1 x (List.mem_cons_of_mem a hx)
                  have hne : f x ≠ f a := fun e => hnd1.1 (by
                    have hxa : x = a := by rw [← hfx.2.1, e, hfa.2.1]
                    exact hxa ▸ hx)
                  have hmem' : f x ∈ B1 ++ B2 := by
                    have h1 := hfx.1
                    simp only [List.mem_append, List.mem_cons] at h1 ⊢
                    rcases h1 with h1' | heq | h2'
                    · exact Or.inl h1'
                    · exact absurd heq hne
                    · exact Or.inr h2'
                  exact ⟨hmem', hfx.2.1, hfx.2.2⟩
                · intro b hb
                  have hgb := hg1 b (by simp only [List.mem_append, List.mem_cons] at hb ⊢; rcases hb with h1' | h2'; exact Or.inl h1'; exact Or.inr (Or.inr h2'))
                  have hne : g b ≠ a := fun e => hfani (by
                    have hbf : b = f a := by rw [← hgb.2, e]
                    exact hbf ▸ hb)
                  have hmem' : g b ∈ as := by rcases List.mem_cons.mp hgb.1 with heq | h'; exact absurd heq hne; exact h'
                  exact ⟨hmem', hgb.2⟩
            -- Permutation: `i ↦ j` where `ms[i] = pos j`, inverse `j ↦ idx` from `hms_find`!
            let permF (i : Fin m) : Fin m :=
              match ms[i.val]'(by omega) with
              | SignedSlot.pos j => if hjm : j.val < m then ⟨j.val, hjm⟩ else i
              | _ => i
            let permG (j : Fin m) : Fin m :=
              match (List.finRange m).find? (fun i => decide (ms[i.val]'(by omega) = SignedSlot.pos ⟨j.val, by omega⟩)) with
              | some i => i
              | none => j
            have hpermG_spec : ∀ j : Fin m, ms[(permG j).val]'(by omega) = SignedSlot.pos ⟨j.val, by omega⟩ := by
              intro j
              obtain ⟨idx, hidx, hms_idx, _⟩ := hms_find ms hmlen hvm j
              have hfind_some : ∃ i, (List.finRange m).find? (fun i => decide (ms[i.val]'(by omega) = SignedSlot.pos ⟨j.val, by omega⟩)) = some i := by
                cases hf : (List.finRange m).find? (fun i => decide (ms[i.val]'(by omega) = SignedSlot.pos ⟨j.val, by omega⟩)) with
                | some i => exact ⟨i, rfl⟩
                | none =>
                  have hall := List.find?_eq_none.mp hf ⟨idx, hidx⟩ (List.mem_finRange _)
                  simp [hms_idx] at hall
              obtain ⟨i0, hi0⟩ := hfind_some
              have hpred := List.find?_some hi0
              have hpg_eq : permG j = i0 := by dsimp only [permG]; rw [hi0]
              have hval_eq : (permG j).val = i0.val := congrArg Fin.val hpg_eq
              simp only [hval_eq]
              exact of_decide_eq_true hpred
            apply hprod_bij (List.finRange m) (List.finRange m) permF permG _ _ (List.nodup_finRange m) (List.nodup_finRange m)
            · intro i _
              have hms_mem : ms[i.val]'(by omega) ∈ ms := List.getElem_mem _
              obtain ⟨j, hj⟩ := hvm.2.1 _ hms_mem
              have hFi : permF i = j := by dsimp only [permF]; rw [hj]; simp [j.isLt]
              have hGi : permG (permF i) = i := by
                rw [hFi]
                have h1 := hpermG_spec j
                exact Fin.ext (nodup_getElem_inj hvm.2.2 (by omega) (by omega) (h1.trans hj.symm))
              obtain ⟨idx, hidx, hms_idx, hx_idx⟩ := hms_find ms hmlen hvm j
              have hi_idx : idx = i.val := nodup_getElem_inj hvm.2.2 (by omega) (by omega) (hms_idx.trans hj.symm)
              refine ⟨List.mem_finRange _, hGi, ?_⟩
              rw [hFi, hj, hx_idx]; simp only [hi_idx]
            · intro j _
              refine ⟨List.mem_finRange _, ?_⟩
              have h1 := hpermG_spec j
              dsimp only [permF]; rw [h1]; simp [j.isLt]
          exact ⟨hx_mem, hround, hprod_eq⟩
        · -- Backward map: `x ↦ ms = xToMs x`
          intro x hx
          rw [List.mem_filter, decide_eq_true_eq, mem_tuplesMod_iff] at hx
          have hxlen := hx.1.1
          have hvx := hx.2
          have hmlen : (xToMs x).length = m := by simp [xToMs, hDlen]
          have hvm : validMs (xToMs x) := by
            have hall_pos : ∀ s ∈ xToMs x, ∃ j : Fin m, s = SignedSlot.pos ⟨j.val, by omega⟩ := by
              intro s hs
              obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hs
              have hidxm : idx < m := by simp [xToMs, hDlen] at hidx; exact hidx
              obtain ⟨j, _, hxm⟩ := hx_find x hxlen hvx idx hidxm
              exact ⟨j, hxm⟩
            have hnd_ms : (xToMs x).Nodup := by
              apply nodup_of_getElem_inj
              intro i1 i2 hi1 hi2 heq
              have h1m : i1 < m := by simp [xToMs, hDlen] at hi1; exact hi1
              have h2m : i2 < m := by simp [xToMs, hDlen] at hi2; exact hi2
              obtain ⟨j1, hgd1, hxm1⟩ := hx_find x hxlen hvx i1 h1m
              obtain ⟨j2, hgd2, hxm2⟩ := hx_find x hxlen hvx i2 h2m
              have hpos : (⟨j1.val, by omega⟩ : Fin r) = ⟨j2.val, by omega⟩ := SignedSlot.pos.inj (hxm1.symm.trans (heq.trans hxm2))
              have hjeq : j1.val = j2.val := congrArg (fun x : Fin r => x.val) hpos
              have hDeq : D[i1]'(by omega) = D[i2]'(by omega) := by rw [← hgd1, ← hgd2, hjeq]
              exact nodup_getElem_inj (hDpw.imp (fun h => Nat.ne_of_lt h)) (by omega) (by omega) hDeq
            have hall_mem : ∀ j : Fin m, SignedSlot.pos ⟨j.val, by omega⟩ ∈ xToMs x := by
              intro j
              have hxj_mem : x.getD j.val 0 ∈ D := by
                rw [← hvx.2, mem_sortList_iff, list_getD_eq_getElem _ _ _ (by omega)]
                exact List.getElem_mem _
              obtain ⟨idx, hidx, hDget⟩ := List.getElem_of_mem hxj_mem
              have hidxm : idx < m := by omega
              obtain ⟨j', hgd', hxm'⟩ := hx_find x hxlen hvx idx hidxm
              rw [list_getD_eq_getElem _ _ _ (by omega)] at hgd'
              rw [list_getD_eq_getElem _ _ _ (by omega)] at hDget
              have hjeq : j' = j := Fin.ext (nodup_getElem_inj hvx.1 (by omega) (by omega) (hgd'.trans hDget))
              subst hjeq
              rw [← hxm']; exact List.getElem_mem _
            exact ⟨hall_mem, hall_pos, hnd_ms⟩
          have hms_mem : xToMs x ∈ (allSlotMaps r m).filter (fun ms => decide (validMs ms)) := by
            rw [List.mem_filter, decide_eq_true_eq]
            exact ⟨mem_allSlotMaps hmlen, hvm⟩
          have hround : msToX (xToMs x) = x := by
            apply List.ext_getElem
            · simp [msToX, hxlen]
            · intro jval hj1 hj2
              have hjm : jval < m := by omega
              obtain ⟨idx, hidx, hms_idx, hx_idx⟩ := hms_find (xToMs x) hmlen hvm ⟨jval, hjm⟩
              obtain ⟨j', hgd', hxm'⟩ := hx_find x hxlen hvx idx hidx
              have hjeq : j'.val = jval := congrArg Fin.val (SignedSlot.pos.inj (hxm'.symm.trans hms_idx))
              rw [list_getD_eq_getElem _ _ _ hj1] at hx_idx
              rw [list_getD_eq_getElem _ _ _ (by omega)] at hgd'
              rw [hx_idx, ← hgd']; simp only [hjeq]
          exact ⟨hms_mem, hround⟩
      · have hf := Bool.eq_false_iff.mpr hc; simp [hf]
    exact hbij
  -- Step 3: Apply Cauchy–Schwarz over `ζ` and `k ∈ List.range (r + 1)`!
  rw [← hphase_extract]
  -- Pull `1/4^r` out of `normSq` and apply `sumC_uniform_cauchy_schwarz` on `tuplesMod 4 r`!
  have h1 : (C.ofRat (((4 ^ r : Nat) : Rat)⁻¹) * sumC (tuplesMod 4 r) (fun ζ => phaseBar ζ * aPoly m ζ)).normSq ≤
      avgZ r (fun ζ => (aPoly m ζ).normSq) := by
    rw [C.normSq_mul]
    have hcs := sumC_uniform_cauchy_schwarz (tuplesMod 4 r) (fun ζ => phaseBar ζ * aPoly m ζ)
    have hnorm_pb : ∀ ζ, (phaseBar ζ * aPoly m ζ).normSq = (aPoly m ζ).normSq := fun ζ => by
      rw [C.normSq_mul, hphaseBar_normSq ζ, R.one_mul]
    rw [sumR_congr (fun ζ _ => hnorm_pb ζ), tuplesMod_length] at hcs
    have hcr : (C.ofRat (((4 ^ r : Nat) : Rat)⁻¹)).normSq = R.ofRat ((((4 ^ r : Nat) : Rat)⁻¹) * (((4 ^ r : Nat) : Rat)⁻¹)) := by
      unfold C.ofRat C.normSq; rw [R.zero_mul, R.add_zero, R.ofRat_mul]
    rw [hcr]
    have hnn : (0 : R) ≤ R.ofRat ((((4 ^ r : Nat) : Rat)⁻¹) * (((4 ^ r : Nat) : Rat)⁻¹)) :=
      (R.ofRat_le_iff 0 _).mpr (by
        have hpos : (0 : Rat) < (((4 ^ r : Nat) : Rat)⁻¹) := Rat.inv_pos.mpr (rat_pos_of_nat (Nat.pow_pos (by decide)))
        exact Rat.le_of_lt (Rat.mul_pos hpos hpos))
    have hmul := R.mul_le_mul_of_nonneg_left hcs hnn
    rw [← R.mul_assoc] at hmul
    unfold avgZ; unfold R.ofNat at hmul
    rw [← R.ofRat_mul] at hmul
    have h4r_ne : ((4 ^ r : Nat) : Rat) ≠ 0 := by
      have hpos : (0 : Rat) < ((4 ^ r : Nat) : Rat) := rat_pos_of_nat (Nat.pow_pos (by decide))
      intro e; rw [e] at hpos; exact Rat.lt_irrefl hpos
    have hcan : (((4 ^ r : Nat) : Rat)⁻¹ * ((4 ^ r : Nat) : Rat)⁻¹) * ((4 ^ r : Nat) : Rat) = ((4 ^ r : Nat) : Rat)⁻¹ := by
      rw [Rat.mul_assoc, Rat.inv_mul_cancel _ h4r_ne, Rat.mul_one]
    rwa [hcan] at hmul
  -- For each `ζ`, bound `(aPoly m ζ).normSq ≤ L_sq_bound r * avgT r (fun t => G_H^2)` via `sumC_real_cauchy_schwarz`!
  have h2 : ∀ ζ, (aPoly m ζ).normSq ≤ R.ofRat (L_sq_bound r) * avgT r (fun t => gramPoly N r b (fOf t ζ) H * gramPoly N r b (fOf t ζ) H) := by
    intro ζ
    rw [← hlag_am ζ]
    have hcs := sumC_real_cauchy_schwarz (List.range (r + 1)) (fun k => R.ofRat (lagPolyCoeff r k m))
      (fun k => C.ofR (gramPoly N r b (fOf (tVal r k) ζ) H))
    have hnorm_G : ∀ k, (C.ofR (gramPoly N r b (fOf (tVal r k) ζ) H)).normSq =
        gramPoly N r b (fOf (tVal r k) ζ) H * gramPoly N r b (fOf (tVal r k) ζ) H := fun k => by
      unfold C.ofR C.normSq; rw [R.zero_mul, R.add_zero]
    rw [sumR_congr (fun k _ => hnorm_G k)] at hcs
    have hsum_t : sumR (List.range (r + 1)) (fun k => gramPoly N r b (fOf (tVal r k) ζ) H * gramPoly N r b (fOf (tVal r k) ζ) H) =
        sumR (tGrid r) (fun t => gramPoly N r b (fOf t ζ) H * gramPoly N r b (fOf t ζ) H) := by
      rw [tGrid_eq_map_tVal]
      have hmp : ∀ (L : List Nat) (g : Nat → Rat) (f : Rat → R), sumR (L.map g) f = sumR L (fun x => f (g x)) := by
        intro L g f; induction L with | nil => rfl | cons _ _ ih => simp [sumR, ih]
      exact (hmp (List.range (r + 1)) (tVal r) (fun t => gramPoly N r b (fOf t ζ) H * gramPoly N r b (fOf t ζ) H)).symm
    have hsum_lag : sumR (List.range (r + 1)) (fun k => R.ofRat (lagPolyCoeff r k m) * R.ofRat (lagPolyCoeff r k m)) =
        R.ofRat (sumRat (List.range (r + 1)) (fun k => lagPolyCoeff r k m * lagPolyCoeff r k m)) := by
      rw [← sumR_ofRat]; exact sumR_congr (fun k _ => R.ofRat_mul _ _)
    rw [hsum_t, hsum_lag] at hcs
    have hbound := sumRat_lagPolyCoeff_sq_le hr m
    have hr1_pos : (0 : Rat) < ((r + 1 : Nat) : Rat) := rat_pos_of_nat (Nat.succ_pos r)
    have hr1_ne : ((r + 1 : Nat) : Rat) ≠ 0 := fun e => by rw [e] at hr1_pos; exact Rat.lt_irrefl hr1_pos
    have hle_rat : sumRat (List.range (r + 1)) (fun k => lagPolyCoeff r k m * lagPolyCoeff r k m) ≤
        L_sq_bound r * ((r + 1 : Nat) : Rat)⁻¹ := by
      have hm1 := Rat.mul_le_mul_of_nonneg_left hbound (Rat.le_of_lt (Rat.inv_pos.mpr hr1_pos))
      rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hr1_ne, Rat.one_mul, Rat.mul_comm] at hm1
      exact hm1
    have hle_R : R.ofRat (sumRat (List.range (r + 1)) (fun k => lagPolyCoeff r k m * lagPolyCoeff r k m)) ≤
        R.ofRat (L_sq_bound r) * R.ofRat (((r + 1 : Nat) : Rat)⁻¹) := by
      rw [← R.ofRat_mul]; exact (R.ofRat_le_iff _ _).mpr hle_rat
    have hsum_nn : 0 ≤ sumR (tGrid r) (fun t => gramPoly N r b (fOf t ζ) H * gramPoly N r b (fOf t ζ) H) :=
      sumR_nonneg (fun t _ => R.sq_nonneg _)
    have hfin := R.le_trans hcs (R.mul_le_mul_of_nonneg_right hle_R hsum_nn)
    unfold avgT; rwa [R.mul_assoc] at hfin
  -- Swap `avgZ` and `avgT`!
  have havgZ_le : avgZ r (fun ζ => (aPoly m ζ).normSq) ≤
      R.ofRat (L_sq_bound r) * avgT r (fun t => avgZ r (fun ζ => gramPoly N r b (fOf t ζ) H * gramPoly N r b (fOf t ζ) H)) := by
    have hle1 : avgZ r (fun ζ => (aPoly m ζ).normSq) ≤
        avgZ r (fun ζ => R.ofRat (L_sq_bound r) * avgT r (fun t => gramPoly N r b (fOf t ζ) H * gramPoly N r b (fOf t ζ) H)) := by
      unfold avgZ
      apply R.mul_le_mul_of_nonneg_left (sumR_le (fun ζ _ => h2 ζ))
      exact (R.ofRat_le_iff 0 _).mpr (Rat.le_of_lt (Rat.inv_pos.mpr (rat_pos_of_nat (Nat.pow_pos (by decide)))))
    have hswap_tz : avgZ r (fun ζ => R.ofRat (L_sq_bound r) * avgT r (fun t => gramPoly N r b (fOf t ζ) H * gramPoly N r b (fOf t ζ) H)) =
        R.ofRat (L_sq_bound r) * avgT r (fun t => avgZ r (fun ζ => gramPoly N r b (fOf t ζ) H * gramPoly N r b (fOf t ζ) H)) := by
      unfold avgZ avgT
      rw [sumR_mul_left, ← R.mul_assoc, R.mul_comm _ (R.ofRat (L_sq_bound r)), R.mul_assoc]
      congr 1
      rw [sumR_mul_left, sumR_swap, ← R.mul_assoc, R.mul_comm (R.ofRat (((4 ^ r : Nat) : Rat)⁻¹)), R.mul_assoc]
      congr 1
      rw [← sumR_mul_left]
    rwa [hswap_tz] at hle1
  exact R.le_trans h1 havgZ_le

/-- **Master Energy-Extraction Lemma (`extract_T_bound`)**:
    For all `q ≥ 3`, `r ≥ 1`, `s + m ≤ r`, `0 < p ≤ 3/16`:
    `E_ω ∑_{h ∈ [0, N)^s} |T_{s, m}(h; ω)|^2 ≤ s! * (4p)^s * L_sq_bound(r) * (6r)^{2m} * Q`! -/
theorem extract_T_bound {q r n N : Nat} (hq : 3 ≤ q) (hr : 1 ≤ r)
    (V : List (Fin n → Nat)) {p : Rat} (hp : 0 < p) (hp_le : p ≤ (3 : Rat) / 16)
    (c : List Nat → R) {s m : Nat} (hsm : s + m ≤ r) :
    let b : List Nat → R := fun I => R.ofRat (p ^ I.length) * c I
    let Q : R := avgAll q r n (fun t ω ζ =>
      sumR (subsetsLe N r) (fun I => sumR (subsetsLe N r) (fun J =>
        c I * c J * prodR (unionSorted I J) (fun v => R.ofRat p * fVal q r n t ω ζ (V.getD v (fun _ => 0))))))
    avgW q r n (fun w => sumR (tuplesMod N s) (fun h => (fourierT q r n N V b m h (freqAt r n w)).normSq)) ≤
      R.ofRat ((fact s : Rat) * (4 * p) ^ s * L_sq_bound r * (((6 * r : Nat) : Rat) ^ m * ((6 * r : Nat) : Rat) ^ m)) * Q := by
  intro b Q
  have h6r_ne : ((6 * r : Nat) : Rat) ≠ 0 := by
    have hpos : (0 : Rat) < ((6 * r : Nat) : Rat) := rat_pos_of_nat (by omega)
    intro e; rw [e] at hpos; exact Rat.lt_irrefl hpos
  have heps_inv : (eps r) ^ m * ((6 * r : Nat) : Rat) ^ m = 1 := by
    have hgen : ∀ k : Nat, (eps r) ^ k * ((6 * r : Nat) : Rat) ^ k = 1 := by
      intro k; unfold eps
      induction k with
      | zero => rw [Rat.pow_zero, Rat.pow_zero]; grind
      | succ k ih =>
        rw [Rat.pow_succ, Rat.pow_succ]
        calc (((6 * r : Nat) : Rat)⁻¹ ^ k * ((6 * r : Nat) : Rat)⁻¹) * (((6 * r : Nat) : Rat) ^ k * ((6 * r : Nat) : Rat))
            = (((6 * r : Nat) : Rat)⁻¹ ^ k * ((6 * r : Nat) : Rat) ^ k) * (((6 * r : Nat) : Rat)⁻¹ * ((6 * r : Nat) : Rat)) := by grind
          _ = 1 * 1 := by rw [ih, Rat.inv_mul_cancel _ h6r_ne]
          _ = 1 := by grind
    exact hgen m
  have h6r_sq_nn : (0 : R) ≤ R.ofRat (((6 * r : Nat) : Rat) ^ m * ((6 * r : Nat) : Rat) ^ m) :=
    (R.ofRat_le_iff 0 _).mpr (by
      have hpos : (0 : Rat) < ((6 * r : Nat) : Rat) := rat_pos_of_nat (by omega)
      have hpow : (0 : Rat) < ((6 * r : Nat) : Rat) ^ m := by
        have hgen : ∀ j : Nat, (0 : Rat) < ((6 * r : Nat) : Rat) ^ j := fun j => by
          induction j with | zero => rw [Rat.pow_zero]; decide | succ j ihj => rw [Rat.pow_succ]; exact Rat.mul_pos ihj hpos
        exact hgen m
      exact Rat.le_of_lt (Rat.mul_pos hpow hpow))
  -- For any `h ∈ tuplesMod N s` and `ω`:
  -- If `h.Nodup`, `|T_{s,m}(h; ω)|^2 ≤ (6r)^{2m} * L_sq_bound r * avgT avgZ (G_{sortList h}^2)`;
  -- if `¬ h.Nodup`, `T_{s,m}(h; ω) = 0`!
  have hpoint : ∀ w ∈ tuplesMod q (r * n),
      sumR (tuplesMod N s) (fun h => (fourierT q r n N V b m h (freqAt r n w)).normSq) ≤
      R.ofRat ((fact s : Rat) * L_sq_bound r * (((6 * r : Nat) : Rat) ^ m * ((6 * r : Nat) : Rat) ^ m)) *
        sumR (subsetsOfSize N s) (fun H =>
          avgT r (fun t => avgZ r (fun ζ =>
            gramPoly N r b (fun idx => fVal q r n t (freqAt r n w) ζ (V.getD idx (fun _ => 0))) H *
            gramPoly N r b (fun idx => fVal q r n t (freqAt r n w) ζ (V.getD idx (fun _ => 0))) H))) := by
    intro w _
    let ω := freqAt r n w
    let E_G (H : List Nat) : R :=
      avgT r (fun t => avgZ r (fun ζ =>
        gramPoly N r b (fun idx => fVal q r n t ω ζ (V.getD idx (fun _ => 0))) H *
        gramPoly N r b (fun idx => fVal q r n t ω ζ (V.getD idx (fun _ => 0))) H))
    have hper_h : ∀ h ∈ tuplesMod N s,
        (fourierT q r n N V b m h ω).normSq ≤
        if h.Nodup then
          R.ofRat (L_sq_bound r * (((6 * r : Nat) : Rat) ^ m * ((6 * r : Nat) : Rat) ^ m)) * E_G (sortList h)
        else 0 := by
      intro h hh
      have hh_spec := mem_tuplesMod_iff.mp hh
      by_cases hnd : h.Nodup
      · simp only [hnd, ite_true]
        have hex := extract_fourierT_pointwise hq hr V b hsm hh_spec.1 hnd hh_spec.2 ω
        have hmul := R.mul_le_mul_of_nonneg_left hex h6r_sq_nn
        have hlhs : R.ofRat (((6 * r : Nat) : Rat) ^ m * ((6 * r : Nat) : Rat) ^ m) *
              (C.ofRat ((eps r) ^ m) * fourierT q r n N V b m h ω).normSq =
            (fourierT q r n N V b m h ω).normSq := by
          rw [C.normSq_mul]
          have hc : (C.ofRat ((eps r) ^ m)).normSq = R.ofRat ((eps r) ^ m * (eps r) ^ m) := by
            unfold C.ofRat C.normSq; rw [R.zero_mul, R.add_zero, R.ofRat_mul]
          rw [hc, ← R.mul_assoc, ← R.ofRat_mul]
          have h1 : (((6 * r : Nat) : Rat) ^ m * ((6 * r : Nat) : Rat) ^ m) * ((eps r) ^ m * (eps r) ^ m) = 1 := by
            calc (((6 * r : Nat) : Rat) ^ m * ((6 * r : Nat) : Rat) ^ m) * ((eps r) ^ m * (eps r) ^ m)
                = ((eps r) ^ m * ((6 * r : Nat) : Rat) ^ m) * ((eps r) ^ m * ((6 * r : Nat) : Rat) ^ m) := by grind
              _ = 1 * 1 := by rw [heps_inv]
              _ = 1 := by grind
          rw [h1]; exact R.one_mul _
        rw [hlhs, ← R.mul_assoc, ← R.ofRat_mul, Rat.mul_comm] at hmul
        exact hmul
      · simp only [hnd, ite_false]
        have hT0 : fourierT q r n N V b m h ω = 0 := by
          unfold fourierT
          have h0 : ∀ (L : List (List Nat)) (g : List Nat → C), sumC L (fun x => C.ofR (bTuple N r b h x) * g x) = 0 := by
            intro L g; induction L with
            | nil => rfl
            | cons x xs ih =>
              have hb0 : bTuple N r b h x = 0 := by
                unfold bTuple; have : ¬ (h ++ x).Nodup := fun h' => hnd (List.nodup_append.mp h').1
                simp [this]
              rw [sumC_cons, hb0]; change 0 * g x + _ = 0; rw [C.zero_mul, C.zero_add]; exact ih
          exact h0 _ _
        rw [hT0]; unfold C.normSq; change (0 : R) * 0 + 0 * 0 ≤ 0; rw [R.zero_mul, R.add_zero]; exact R.le_refl 0
    have hsum1 := sumR_le hper_h
    -- Group `∑_{h ∈ tuplesMod N s, h.Nodup} E_G (sortList h)` by `H ∈ subsetsOfSize N s`: each `H` occurs `fact s` times!
    have hgroup : sumR (tuplesMod N s) (fun h =>
          if h.Nodup then
            R.ofRat (L_sq_bound r * (((6 * r : Nat) : Rat) ^ m * ((6 * r : Nat) : Rat) ^ m)) * E_G (sortList h)
          else 0) =
        R.ofRat ((fact s : Rat) * L_sq_bound r * (((6 * r : Nat) : Rat) ^ m * ((6 * r : Nat) : Rat) ^ m)) *
          sumR (subsetsOfSize N s) E_G := by
      let C0 := R.ofRat (L_sq_bound r * (((6 * r : Nat) : Rat) ^ m * ((6 * r : Nat) : Rat) ^ m))
      have hC0 : R.ofRat ((fact s : Rat) * L_sq_bound r * (((6 * r : Nat) : Rat) ^ m * ((6 * r : Nat) : Rat) ^ m)) =
          C0 * R.ofNat (fact s) := by
        dsimp only [C0]; unfold R.ofNat; rw [← R.ofRat_mul]; congr 1; grind
      rw [hC0, R.mul_assoc]
      have hpull : sumR (tuplesMod N s) (fun h => if h.Nodup then C0 * E_G (sortList h) else 0) =
          C0 * sumR (tuplesMod N s) (fun h => if h.Nodup then E_G (sortList h) else 0) := by
        rw [← sumR_mul_left]; apply sumR_congr; intro h _; split <;> simp [R.mul_zero]
      rw [hpull]; congr 1
      -- Partition `tuplesMod N s` by `H ∈ subsetsOfSize N s`:
      have hpart : sumR (tuplesMod N s) (fun h => if h.Nodup then E_G (sortList h) else 0) =
          sumR (subsetsOfSize N s) (fun H =>
            sumR (tuplesMod N s) (fun h => if h.Nodup ∧ sortList h = H then E_G H else 0)) := by
        rw [sumR_swap]
        apply sumR_congr; intro h hh
        have hh_spec := mem_tuplesMod_iff.mp hh
        by_cases hnd : h.Nodup
        · simp only [hnd, ite_true, true_and]
          have hHmem : sortList h ∈ subsetsOfSize N s := mem_subsetsOfSize_iff.mpr
            ⟨by rw [sortList_length_of_nodup hnd, hh_spec.1], sortList_pairwise h,
             fun v hv => hh_spec.2 v ((mem_sortList_iff h v).mp hv)⟩
          have hpick : ∀ (L : List (List Nat)), L.Nodup → sortList h ∈ L →
              sumR L (fun H => if sortList h = H then E_G H else 0) = E_G (sortList h) := by
            intro L; induction L with
            | nil => intro _ hm; cases hm
            | cons y ys ihL =>
              intro hndL hmL; rw [List.nodup_cons] at hndL
              by_cases hy : sortList h = y
              · subst hy
                have h0 : ∀ M : List (List Nat), sortList h ∉ M → sumR M (fun H => if sortList h = H then E_G H else 0) = 0 := by
                  intro M; induction M with
                  | nil => intro _; rfl
                  | cons z zs ihz => intro hni; have hne : sortList h ≠ z := fun e => hni (e ▸ List.mem_cons_self ..); simp [sumR, hne, R.zero_add, ihz (fun e => hni (List.mem_cons_of_mem z e))]
                simp [sumR, h0 ys hndL.1, R.add_zero]
              · have hm' : sortList h ∈ ys := by rcases List.mem_cons.mp hmL with rfl | h'; exact absurd rfl hy; exact h'
                simp [sumR, hy, R.zero_add, ihL hndL.2 hm']
          exact (hpick (subsetsOfSize N s) (subsetsOfSize_nodup N s) hHmem).symm
        · simp only [hnd, ite_false, false_and]
          have h0 : ∀ L : List (List Nat), sumR L (fun _ => (0 : R)) = 0 := by
            intro L; induction L with | nil => rfl | cons _ _ ih => simp [sumR, R.zero_add, ih]
          exact (h0 _).symm
      rw [hpart, ← sumR_mul_left]
      apply sumR_congr; intro H hH
      have hHspec := mem_subsetsOfSize_iff.mp hH
      have hsum_cnt : ∀ (L : List (List Nat)) (P : List Nat → Prop) [DecidablePred P] (val : R),
          sumR L (fun h => if P h then val else 0) = R.ofNat (L.filter (fun h => decide (P h))).length * val := by
        intro L P _ val; induction L with
        | nil => simp [sumR]; exact (R.zero_mul val).symm
        | cons x xs ih =>
          by_cases hP : P x
          · simp only [sumR, hP, ite_true, List.filter_cons, decide_true, List.length_cons, ih]
            change val + R.ofRat ((xs.filter _).length : Rat) * val = R.ofRat (((xs.filter _).length + 1 : Nat) : Rat) * val
            have h1 : (((xs.filter (fun h => decide (P h))).length + 1 : Nat) : Rat) =
                1 + ((xs.filter (fun h => decide (P h))).length : Rat) := by rw [Rat.natCast_add]; grind
            rw [h1, R.ofRat_add, R.add_mul, R_ofRat_one, R.one_mul]
          · simp [sumR, hP, R.zero_add, ih]
      rw [hsum_cnt, count_ordered_perms_eq_fact N s H hHspec.1 hHspec.2.1 hHspec.2.2]
    exact R.le_trans hsum1 (by rw [hgroup]; exact R.le_refl _)
  -- Average over `ω ~ domMeasure` and apply `unmasked_Q_nonneg_and_sum_G_sq_le`!
  have hdom := (domMeasure_allShiftKernels_props (r := r) (n := n) hq).1
  have havg1 : avgW q r n (fun w => sumR (tuplesMod N s) (fun h => (fourierT q r n N V b m h (freqAt r n w)).normSq)) ≤
      R.ofRat ((fact s : Rat) * L_sq_bound r * (((6 * r : Nat) : Rat) ^ m * ((6 * r : Nat) : Rat) ^ m)) *
        sumR (subsetsOfSize N s) (fun H =>
          avgAll q r n (fun t ω ζ =>
            gramPoly N r b (fun idx => fVal q r n t ω ζ (V.getD idx (fun _ => 0))) H *
            gramPoly N r b (fun idx => fVal q r n t ω ζ (V.getD idx (fun _ => 0))) H)) := by
    have hswap_w : avgW q r n (fun w =>
          R.ofRat ((fact s : Rat) * L_sq_bound r * (((6 * r : Nat) : Rat) ^ m * ((6 * r : Nat) : Rat) ^ m)) *
          sumR (subsetsOfSize N s) (fun H =>
            avgT r (fun t => avgZ r (fun ζ =>
              gramPoly N r b (fun idx => fVal q r n t (freqAt r n w) ζ (V.getD idx (fun _ => 0))) H *
              gramPoly N r b (fun idx => fVal q r n t (freqAt r n w) ζ (V.getD idx (fun _ => 0))) H)))) =
        R.ofRat ((fact s : Rat) * L_sq_bound r * (((6 * r : Nat) : Rat) ^ m * ((6 * r : Nat) : Rat) ^ m)) *
          sumR (subsetsOfSize N s) (fun H =>
            avgAll q r n (fun t ω ζ =>
              gramPoly N r b (fun idx => fVal q r n t ω ζ (V.getD idx (fun _ => 0))) H *
              gramPoly N r b (fun idx => fVal q r n t ω ζ (V.getD idx (fun _ => 0))) H)) := by
      unfold avgAll avgW
      have h1 : ∀ w, R.ofRat (domMeasure (tuplesMod q (r * n)) (allShiftKernels q r n) w) *
            (R.ofRat ((fact s : Rat) * L_sq_bound r * (((6 * r : Nat) : Rat) ^ m * ((6 * r : Nat) : Rat) ^ m)) *
              sumR (subsetsOfSize N s) (fun H => avgT r (fun t => avgZ r (fun ζ =>
                gramPoly N r b (fun idx => fVal q r n t (freqAt r n w) ζ (V.getD idx (fun _ => 0))) H *
                gramPoly N r b (fun idx => fVal q r n t (freqAt r n w) ζ (V.getD idx (fun _ => 0))) H)))) =
          R.ofRat ((fact s : Rat) * L_sq_bound r * (((6 * r : Nat) : Rat) ^ m * ((6 * r : Nat) : Rat) ^ m)) *
            sumR (subsetsOfSize N s) (fun H =>
              R.ofRat (domMeasure (tuplesMod q (r * n)) (allShiftKernels q r n) w) *
              avgT r (fun t => avgZ r (fun ζ =>
                gramPoly N r b (fun idx => fVal q r n t (freqAt r n w) ζ (V.getD idx (fun _ => 0))) H *
                gramPoly N r b (fun idx => fVal q r n t (freqAt r n w) ζ (V.getD idx (fun _ => 0))) H))) := by
        intro w
        rw [← R.mul_assoc, R.mul_comm (R.ofRat (domMeasure _ _ w)), R.mul_assoc, sumR_mul_left]
      rw [sumR_congr (fun w _ => h1 w), sumR_mul_left, sumR_swap]
    rw [← hswap_w]
    unfold avgW
    exact sumR_le (fun w hw => R.mul_le_mul_of_nonneg_left (hpoint w hw) ((R.ofRat_le_iff 0 _).mpr (hdom w hw)))
  have hQ_bound := (unmasked_Q_nonneg_and_sum_G_sq_le (N := N) hq hr V hp hp_le c).2 s (by omega)
  have hfac_nn : (0 : R) ≤ R.ofRat ((fact s : Rat) * L_sq_bound r * (((6 * r : Nat) : Rat) ^ m * ((6 * r : Nat) : Rat) ^ m)) :=
    (R.ofRat_le_iff 0 _).mpr (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le _))
      (Rat.le_of_lt (L_sq_bound_pos hr))) ((R.ofRat_le_iff 0 _).mp h6r_sq_nn))
  have hfin := R.le_trans havg1 (R.mul_le_mul_of_nonneg_left hQ_bound hfac_nn)
  rw [← R.mul_assoc, ← R.ofRat_mul] at hfin
  have hre : ((fact s : Rat) * L_sq_bound r * (((6 * r : Nat) : Rat) ^ m * ((6 * r : Nat) : Rat) ^ m)) * (4 * p) ^ s =
      (fact s : Rat) * (4 * p) ^ s * L_sq_bound r * (((6 * r : Nat) : Rat) ^ m * ((6 * r : Nat) : Rat) ^ m) := by grind
  rwa [hre] at hfin

/-! ## Section 4. Kernel-Dominated Bound & Slice Parseval Gain Lemma (`gain_one_fixed_coord`) -/

/-- **Kernel-Dominated Energy Bound (`extract_T_bound_kernel`)**:
    For ANY `ms ∈ allSlotMaps r r` and ANY shift basis `B ∈ basisList q r`,
    replacing `ω` by `applySlotMap ms ω + B · η` multiplies `extract_T_bound` by at most `2 * A_r`! -/
theorem extract_T_bound_kernel {q r n N : Nat} (hq : 3 ≤ q) (hr : 1 ≤ r)
    (V : List (Fin n → Nat)) {p : Rat} (hp : 0 < p) (hp_le : p ≤ (3 : Rat) / 16)
    (c : List Nat → R) {s m : Nat} (hsm : s + m ≤ r)
    {ms : List (SignedSlot r)} (hms : ms.length = r)
    {B : List (Fin r → Nat)} (hB : B ∈ basisList q r) :
    let b : List Nat → R := fun I => R.ofRat (p ^ I.length) * c I
    let Q : R := avgAll q r n (fun t ω ζ =>
      sumR (subsetsLe N r) (fun I => sumR (subsetsLe N r) (fun J =>
        c I * c J * prodR (unionSorted I J) (fun v => R.ofRat p * fVal q r n t ω ζ (V.getD v (fun _ => 0))))))
    avgW q r n (fun w =>
      gShiftAvg q r n (applySlotMap q r n ms (freqAt r n w)) B (fun lam =>
        sumR (tuplesMod N s) (fun h => (fourierT q r n N V b m h lam).normSq))) ≤
      R.ofRat ((2 * ((allShiftKernels q r n).length : Rat)) *
        (fact s : Rat) * (4 * p) ^ s * L_sq_bound r * (((6 * r : Nat) : Rat) ^ m * ((6 * r : Nat) : Rat) ^ m)) * Q := by
  intro b Q
  have hq_pos : 0 < q := by omega
  let g : List Nat → R := fun y =>
    sumR (tuplesMod N s) (fun h => (fourierT q r n N V b m h (freqAt r n y)).normSq)
  have hg_nn : ∀ y ∈ tuplesMod q (r * n), 0 ≤ g y := fun y _ => sumR_nonneg (fun h _ => C.normSq_nonneg _)
  have hK_mem : shiftKernel q r n ms B ∈ allShiftKernels q r n := by
    unfold allShiftKernels
    rw [List.mem_flatMap]
    exact ⟨ms, mem_allSlotMaps hms, List.mem_map.mpr ⟨B, hB, rfl⟩⟩
  have hdom := (domMeasure_allShiftKernels_props (r := r) (n := n) hq).2.2 _ hK_mem
  have hdom_exp := domination_expectation hdom hg_nn
  -- Match `gShiftAvg ... (fun lam => ...)` with `sumR W (fun y => shiftKernel ms B w y * g y)`!
  have hmatch : avgW q r n (fun w =>
        gShiftAvg q r n (applySlotMap q r n ms (freqAt r n w)) B (fun lam =>
          sumR (tuplesMod N s) (fun h => (fourierT q r n N V b m h lam).normSq))) =
      sumR (tuplesMod q (r * n)) (fun w =>
        R.ofRat (domMeasure (tuplesMod q (r * n)) (allShiftKernels q r n) w) *
        sumR (tuplesMod q (r * n)) (fun y => R.ofRat (shiftKernel q r n ms B w y) * g y)) := by
    unfold avgW
    apply sumR_congr; intro w _
    apply congrArg (R.ofRat (domMeasure (tuplesMod q (r * n)) (allShiftKernels q r n) w) * ·)
    rw [sumR_shiftKernel_eq_gShiftAvg hq_pos ms B w g]
    unfold gShiftAvg
    apply congrArg (R.ofRat ((((q ^ n) ^ B.length : Nat) : Rat)⁻¹) * ·)
    apply sumR_congr; intro ηs _
    dsimp only [g]
    apply sumR_congr; intro h _
    apply congrArg C.normSq
    unfold fourierT
    apply sumC_congr; intro x _
    apply congrArg (C.ofR (bTuple N r b h x) * ·)
    apply prodC_congr; intro j _
    by_cases hlt : j.val < r
    · simp only [hlt, dite_true]
      exact chiG_congr_mod (fun c => by rw [freqAt_freqEnc, Nat.mod_mod]) (fun _ => rfl)
    · simp [hlt]
  rw [hmatch]
  have hstep1 := R.le_trans hdom_exp
    (R.mul_le_mul_of_nonneg_left (extract_T_bound hq hr V hp hp_le c hsm)
      ((R.ofRat_le_iff 0 _).mpr (Rat.natCast_le_natCast.mpr (Nat.zero_le _))))
  rw [← R.mul_assoc] at hstep1
  unfold R.ofNat at hstep1
  rw [← R.ofRat_mul] at hstep1
  have hcast : ((2 * (allShiftKernels q r n).length : Nat) : Rat) =
      2 * ((allShiftKernels q r n).length : Rat) := by rw [Rat.natCast_mul]; rfl
  rw [hcast] at hstep1
  have hre : (2 * ((allShiftKernels q r n).length : Rat)) *
      ((fact s : Rat) * (4 * p) ^ s * L_sq_bound r * (((6 * r : Nat) : Rat) ^ m * ((6 * r : Nat) : Rat) ^ m)) =
      (2 * ((allShiftKernels q r n).length : Rat)) * (fact s : Rat) * (4 * p) ^ s * L_sq_bound r *
      (((6 * r : Nat) : Rat) ^ m * ((6 * r : Nat) : Rat) ^ m) := by grind
  rwa [hre] at hstep1

/-- Drop coordinate `j0 < m` from a frequency tuple `lam : Fin r → Fin n → Nat`,
    shifting slots `> j0` left by 1 and padding slot `r - 1` with `0`. -/
def dropSlotFreq (r n : Nat) (j0 : Nat) (lam : Fin r → Fin n → Nat) : Fin r → Fin n → Nat :=
  fun i c =>
    if i.val < j0 then lam i c
    else if h2 : i.val + 1 < r then lam ⟨i.val + 1, h2⟩ c
    else 0

def dropSlotMap (r : Nat) (j0 : Nat) (ms : List (SignedSlot r)) : List (SignedSlot r) :=
  (List.finRange r).map (fun i =>
    if i.val < j0 then ms.getD i.val SignedSlot.zero
    else if i.val + 1 < r then ms.getD (i.val + 1) SignedSlot.zero
    else SignedSlot.zero)

def dropSlotVec (r : Nat) (j0 : Nat) (v : Fin r → Nat) : Fin r → Nat :=
  fun i =>
    if i.val < j0 then v i
    else if h2 : i.val + 1 < r then v ⟨i.val + 1, h2⟩
    else 0

theorem dropSlotMap_length (r j0 : Nat) (ms : List (SignedSlot r)) :
    (dropSlotMap r j0 ms).length = r := by simp [dropSlotMap]

/-- **Slice Parseval Identity (Exact Orthogonality on Coordinate `j0`)**:
    When `IsPrime q`, `V` is injective mod `q` on `[0, V.length)`, `N = V.length`, `1 ≤ m`,
    `s + m ≤ r`, `j0 < m`, `c0 % q ≠ 0`, averaging `|T_{s, m}(h; λ + c0 * τ * e_{j0})|^2`
    uniformly over `τ ∈ F_q^n` equals **EXACTLY**
    `∑_{u < N} |T_{s+1, m-1}(h ++ [u]; dropSlotFreq r n j0 λ)|^2`! -/
theorem slice_parseval_exact {q r n : Nat} (hq : IsPrime q)
    (V : List (Fin n → Nat))
    (hV_inj : ∀ i j, i < V.length → j < V.length → (∀ c : Fin n, (V.getD i (fun _ => 0)) c % q = (V.getD j (fun _ => 0)) c % q) → i = j)
    (b : List Nat → R) {s m : Nat} (hm : 1 ≤ m) (hsm : s + m ≤ r)
    {j0 : Nat} (hj0 : j0 < m) {c0 : Nat} (hc0 : c0 % q ≠ 0)
    (h : List Nat) (lam : Fin r → Fin n → Nat) :
    let N := V.length
    let lamShift (τ : List Nat) : Fin r → Fin n → Nat := fun j c =>
      (lam j c + if j.val = j0 then c0 * gAt n τ c else 0) % q
    R.ofRat (((q ^ n : Nat) : Rat)⁻¹) *
      sumR (tuplesMod q n) (fun τ => (fourierT q r n N V b m h (lamShift τ)).normSq) =
    sumR (List.range N) (fun u => (fourierT q r n N V b (m - 1) (h ++ [u]) (dropSlotFreq r n j0 lam)).normSq) := by
  intro N lamShift
  have hq_pos : 0 < q := by have := hq.1; omega
  have hqn_pos : (0 : Rat) < ((q ^ n : Nat) : Rat) := rat_pos_of_nat (Nat.pow_pos hq_pos)
  have hqn_ne : ((q ^ n : Nat) : Rat) ≠ 0 := fun e => by rw [e] at hqn_pos; exact Rat.lt_irrefl hqn_pos
  -- Step 1: Decompose `fourierT ... m h (lamShift τ)` by value `u = x[j0]` at slot `j0`:
  -- `T_{s, m}(h; lamShift τ) = ∑_{u < N} χ_{lam_{j0} + c0 τ}(V[u]) * T_{s+1, m-1}(h ++ [u]; dropSlotFreq j0 lam)`!
  have hdecomp : ∀ τ : List Nat,
      fourierT q r n N V b m h (lamShift τ) =
      sumC (List.range N) (fun u =>
        chiG q n (lamShift τ ⟨j0, by omega⟩) (V.getD u (fun _ => 0)) *
        fourierT q r n N V b (m - 1) (h ++ [u]) (dropSlotFreq r n j0 lam)) := by
    intro τ
    -- Bijection between `x ∈ tuplesMod N m` and `(u ∈ range N, x' ∈ tuplesMod N (m - 1))`
    -- via splitting `x` at index `j0`: `x = x'.take j0 ++ [u] ++ x'.drop j0`!
    unfold fourierT
    have hsplit_tuples : ∀ (k : Nat) (F : List Nat → C), k < m →
        sumC (tuplesMod N m) F =
        sumC (List.range N) (fun u =>
          sumC (tuplesMod N (m - 1)) (fun x' => F (x'.take k ++ u :: x'.drop k))) := by
      -- Prove by induction on `m` (with `k < m`)!
      have hgen : ∀ (d k : Nat) (F : List Nat → C), k < d →
          sumC (tuplesMod N d) F =
          sumC (List.range N) (fun u =>
            sumC (tuplesMod N (d - 1)) (fun x' => F (x'.take k ++ u :: x'.drop k))) := by
        intro d; induction d with
        | zero => intro k _ hk; omega
        | succ d ihd =>
          intro k F hk
          have hflat : ∀ {α β : Type} (L : List α) (G : α → List β) (g : β → C),
              sumC (L.flatMap G) g = sumC L (fun a => sumC (G a) g) := by
            intro _ _ L G g; induction L with | nil => rfl | cons _ _ ih => simp only [List.flatMap_cons, sumC_append, sumC_cons, ih]
          have hmap : ∀ {α β : Type} (L : List α) (G : α → β) (g : β → C),
              sumC (L.map G) g = sumC L (fun a => g (G a)) := by
            intro _ _ L G g; induction L with | nil => rfl | cons _ _ ih => simp only [List.map_cons, sumC_cons, ih]
          cases k with
          | zero =>
            change sumC ((List.range N).flatMap (fun u => (tuplesMod N d).map (u :: ·))) F = _
            rw [hflat]
            apply sumC_congr; intro u _
            rw [hmap]
            apply sumC_congr; intro x' _; simp
          | succ k' =>
            cases d with
            | zero => omega
            | succ d' =>
              change sumC ((List.range N).flatMap (fun a => (tuplesMod N (d' + 1)).map (a :: ·))) F = _
              rw [hflat]
              have h1 : sumC (List.range N) (fun a => sumC ((tuplesMod N (d' + 1)).map (a :: ·)) F) =
                  sumC (List.range N) (fun a => sumC (List.range N) (fun u =>
                    sumC (tuplesMod N d') (fun rest => F (a :: (rest.take k' ++ u :: rest.drop k'))))) := by
                apply sumC_congr; intro a _
                rw [hmap]
                exact ihd k' (fun t => F (a :: t)) (by omega)
              rw [h1, sumC_swap]
              apply sumC_congr; intro u _
              change _ = sumC ((List.range N).flatMap (fun a => (tuplesMod N d').map (a :: ·))) _
              rw [hflat]
              apply sumC_congr; intro a _
              rw [hmap]
              apply sumC_congr; intro rest _
              have htk : (a :: rest).take (k' + 1) = a :: rest.take k' := rfl
              have hdr : (a :: rest).drop (k' + 1) = rest.drop k' := rfl
              rw [htk, hdr, List.cons_append]
      exact fun k F hk => hgen m k F hk
    rw [hsplit_tuples j0 _ hj0]
    apply sumC_congr; intro u hu
    rw [← sumC_mul_left]
    apply sumC_congr; intro x' hx'
    have hx'_spec := mem_tuplesMod_iff.mp hx'
    have huN : u < N := List.mem_range.mp hu
    let x := x'.take j0 ++ u :: x'.drop j0
    have htake_len : (x'.take j0).length = j0 := by simp [hx'_spec.1]; omega
    have hb_eq : bTuple N r b h x = bTuple N r b (h ++ [u]) x' := by
      unfold bTuple
      have hlen_eq : (h ++ x).length = ((h ++ [u]) ++ x').length := by
        dsimp only [x]; simp [hx'_spec.1]; omega
      have hmem_iff : ∀ z, z ∈ h ++ x ↔ z ∈ (h ++ [u]) ++ x' := fun z => by
        dsimp only [x]
        have hpart : x' = x'.take j0 ++ x'.drop j0 := (List.take_append_drop j0 x').symm
        simp only [List.mem_append, List.mem_cons]
        constructor
        · rintro (hh | h1 | hzu | h2)
          · exact Or.inl (Or.inl hh)
          · exact Or.inr (by rw [hpart]; exact List.mem_append_left _ h1)
          · exact Or.inl (Or.inr (Or.inl hzu))
          · exact Or.inr (by rw [hpart]; exact List.mem_append_right _ h2)
        · rintro ((hh | hzu | hnil) | hx'm)
          · exact Or.inl hh
          · exact Or.inr (Or.inr (Or.inl hzu))
          · cases hnil
          · rw [hpart] at hx'm
            rcases List.mem_append.mp hx'm with h1 | h2
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Or.inr h2))
      have hnd_iff : (h ++ x).Nodup ↔ ((h ++ [u]) ++ x').Nodup := by
        have hpart : x' = x'.take j0 ++ x'.drop j0 := (List.take_append_drop j0 x').symm
        have hnd_x : x.Nodup ↔ u ∉ x' ∧ x'.Nodup := by
          dsimp only [x]
          rw [List.nodup_append, List.nodup_cons]
          have hnd_x' : x'.Nodup ↔ (x'.take j0).Nodup ∧ (x'.drop j0).Nodup ∧
              ∀ a ∈ x'.take j0, ∀ b ∈ x'.drop j0, a ≠ b := by
            conv => lhs; rw [hpart]
            exact List.nodup_append
          rw [hnd_x']
          constructor
          · rintro ⟨h1, ⟨huni2, h2⟩, hdisj⟩
            refine ⟨fun hu' => ?_, h1, h2, fun a ha b hb => hdisj a ha b (List.mem_cons_of_mem u hb)⟩
            rw [hpart] at hu'
            rcases List.mem_append.mp hu' with hu1 | hu2
            · exact hdisj u hu1 u (List.mem_cons_self ..) rfl
            · exact huni2 hu2
          · rintro ⟨huni, h1, h2, hdisj⟩
            refine ⟨h1, ⟨fun hu2 => huni (by rw [hpart]; exact List.mem_append_right _ hu2), h2⟩,
                    fun a ha b hb => ?_⟩
            rcases List.mem_cons.mp hb with rfl | hb2
            · intro e; subst e; exact huni (by rw [hpart]; exact List.mem_append_left _ ha)
            · exact hdisj a ha b hb2
        rw [List.nodup_append, hnd_x, List.nodup_append, List.nodup_append]
        have hnd_u : ([u] : List Nat).Nodup := by simp
        simp only [hnd_u, List.mem_singleton]
        constructor
        · rintro ⟨hndh, ⟨huni, hndx'⟩, hdisj⟩
          refine ⟨⟨hndh, trivial, fun a ha v hv => by rw [hv]; exact hdisj a ha u (by dsimp only [x]; simp)⟩,
                  hndx', fun a ha v hv => ?_⟩
          rcases List.mem_append.mp ha with hah | hau
          · exact hdisj a hah v (by
              dsimp only [x]; rw [hpart] at hv
              rcases List.mem_append.mp hv with hb1 | hb2
              · simp [hb1]
              · simp [hb2])
          · simp only [List.mem_singleton] at hau; rw [hau]
            intro e; rw [← e] at hv; exact huni hv
        · rintro ⟨⟨hndh, _, hdisj_hu⟩, hndx', hdisj_all⟩
          refine ⟨hndh, ⟨fun hu' => hdisj_all u (List.mem_append_right _ (List.mem_singleton_self u)) u hu' rfl, hndx'⟩,
                  fun a ha v hv => ?_⟩
          dsimp only [x] at hv; simp only [List.mem_append, List.mem_cons] at hv
          rcases hv with hb1 | hvu | hb2
          · exact hdisj_all a (List.mem_append_left _ ha) v (by rw [hpart]; exact List.mem_append_left _ hb1)
          · rw [hvu]; exact hdisj_hu a ha u rfl
          · exact hdisj_all a (List.mem_append_left _ ha) v (by rw [hpart]; exact List.mem_append_right _ hb2)
      have hsort_eq : sortList (h ++ x) = sortList ((h ++ [u]) ++ x') :=
        sortList_eq_of_mem_iff (sortList_pairwise _) (sortList_pairwise _)
          (fun z => by rw [mem_sortList_iff, mem_sortList_iff]; exact hmem_iff z)
      have hlt_iff : (∀ v ∈ h ++ x, v < N) ↔ (∀ v ∈ (h ++ [u]) ++ x', v < N) :=
        ⟨fun f v hv => f v ((hmem_iff v).mpr hv), fun f v hv => f v ((hmem_iff v).mp hv)⟩
      by_cases hc : (h ++ x).Nodup ∧ (h ++ x).length ≤ r ∧ ∀ v ∈ h ++ x, v < N
      · have hc' : ((h ++ [u]) ++ x').Nodup ∧ ((h ++ [u]) ++ x').length ≤ r ∧ ∀ v ∈ (h ++ [u]) ++ x', v < N :=
          ⟨hnd_iff.mp hc.1, hlen_eq ▸ hc.2.1, hlt_iff.mp hc.2.2⟩
        rw [ite_eq_left hc, ite_eq_left hc', hsort_eq]
      · have hnc' : ¬ (((h ++ [u]) ++ x').Nodup ∧ ((h ++ [u]) ++ x').length ≤ r ∧ ∀ v ∈ (h ++ [u]) ++ x', v < N) :=
          fun h' => hc ⟨hnd_iff.mpr h'.1, hlen_eq.symm ▸ h'.2.1, hlt_iff.mpr h'.2.2⟩
        rw [ite_eq_right hc, ite_eq_right hnc']
    -- Product splitting across index `j0`!
    have hprod_split : prodC (List.finRange m) (fun j =>
          if hlt : j.val < r then chiG q n (lamShift τ ⟨j.val, hlt⟩) (V.getD (x.getD j.val 0) (fun _ => 0)) else 1) =
        chiG q n (lamShift τ ⟨j0, by omega⟩) (V.getD u (fun _ => 0)) *
        prodC (List.finRange (m - 1)) (fun j =>
          if hlt : j.val < r then chiG q n (dropSlotFreq r n j0 lam ⟨j.val, hlt⟩) (V.getD (x'.getD j.val 0) (fun _ => 0)) else 1) := by
      -- Split `List.finRange m = left ++ [⟨j0, hj0⟩] ++ right`, and `List.finRange (m - 1) = left' ++ right'`!
      have hfin_m : List.finRange m =
          (List.finRange j0).map (fun i => ⟨i.val, by omega⟩) ++ [⟨j0, hj0⟩] ++
          (List.finRange (m - 1 - j0)).map (fun i => ⟨j0 + 1 + i.val, by omega⟩) := by
        apply List.ext_getElem
        · simp; omega
        · intro i hi1 hi2
          simp only [List.getElem_finRange]
          by_cases h1 : i < j0
          · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]; simp
          · by_cases h2 : i = j0
            · subst h2
              rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]; simp
            · rw [List.getElem_append_right (by simp; omega)]
              simp [Fin.ext_iff]; omega
      have hfin_m1 : List.finRange (m - 1) =
          (List.finRange j0).map (fun i => ⟨i.val, by omega⟩) ++
          (List.finRange (m - 1 - j0)).map (fun i => ⟨j0 + i.val, by omega⟩) := by
        apply List.ext_getElem
        · simp; omega
        · intro i hi1 hi2
          simp only [List.getElem_finRange]
          by_cases h1 : i < j0
          · rw [List.getElem_append_left (by simp; omega)]; simp
          · rw [List.getElem_append_right (by simp; omega)]; simp [Fin.ext_iff]; omega
      have hmp : ∀ {α β : Type} (L : List α) (g : α → β) (f : β → C), prodC (L.map g) f = prodC L (fun a => f (g a)) := by
        intro _ _ L g f; induction L with | nil => rfl | cons _ _ ih => simp [prodC, ih]
      rw [hfin_m, hfin_m1, prodC_append, prodC_append, prodC_append, hmp, hmp, hmp, hmp]
      simp only [prodC_cons, prodC_nil, C.mul_one]
      have hmid_x : x.getD j0 0 = u := by
        dsimp only [x]
        rw [list_getD_eq_getElem _ _ _ (by simp [htake_len]), List.getElem_append_right (by omega)]
        simp [htake_len]
      have hmid : (if hlt : j0 < r then chiG q n (lamShift τ ⟨j0, hlt⟩) (V.getD (x.getD j0 0) (fun _ => 0)) else 1) =
          chiG q n (lamShift τ ⟨j0, by omega⟩) (V.getD u (fun _ => 0)) := by
        have hlt : j0 < r := by omega
        simp only [hlt, dite_true, hmid_x]
      have hleft_eq : prodC (List.finRange j0) (fun i =>
            if hlt : i.val < r then chiG q n (lamShift τ ⟨i.val, hlt⟩) (V.getD (x.getD i.val 0) (fun _ => 0)) else 1) =
          prodC (List.finRange j0) (fun i =>
            if hlt : i.val < r then chiG q n (dropSlotFreq r n j0 lam ⟨i.val, hlt⟩) (V.getD (x'.getD i.val 0) (fun _ => 0)) else 1) := by
        apply prodC_congr; intro i _
        have hi : i.val < j0 := i.isLt
        have hlt : i.val < r := by omega
        have hne : i.val ≠ j0 := by omega
        have hx_i : x.getD i.val 0 = x'.getD i.val 0 := by
          dsimp only [x]
          rw [list_getD_eq_getElem _ _ _ (by simp [htake_len]; omega),
              list_getD_eq_getElem _ _ _ (by omega),
              List.getElem_append_left (by omega), List.getElem_take]
        simp only [hlt, dite_true, hx_i]
        apply chiG_congr_mod _ (fun _ => rfl)
        intro c; dsimp only [lamShift, dropSlotFreq]; simp [hne, hi]
      have hright_eq : prodC (List.finRange (m - 1 - j0)) (fun i =>
            if hlt : j0 + 1 + i.val < r then chiG q n (lamShift τ ⟨j0 + 1 + i.val, hlt⟩) (V.getD (x.getD (j0 + 1 + i.val) 0) (fun _ => 0)) else 1) =
          prodC (List.finRange (m - 1 - j0)) (fun i =>
            if hlt : j0 + i.val < r then chiG q n (dropSlotFreq r n j0 lam ⟨j0 + i.val, hlt⟩) (V.getD (x'.getD (j0 + i.val) 0) (fun _ => 0)) else 1) := by
        apply prodC_congr; intro i _
        have hi : i.val < m - 1 - j0 := i.isLt
        have hlt1 : j0 + 1 + i.val < r := by omega
        have hlt2 : j0 + i.val < r := by omega
        have hne : j0 + 1 + i.val ≠ j0 := by omega
        have hge : ¬ (j0 + i.val < j0) := by omega
        have hlt3 : j0 + i.val + 1 < r := by omega
        have hx_i : x.getD (j0 + 1 + i.val) 0 = x'.getD (j0 + i.val) 0 := by
          dsimp only [x]
          rw [list_getD_eq_getElem _ _ _ (by simp [htake_len, hx'_spec.1]; omega),
              list_getD_eq_getElem _ _ _ (by omega),
              List.getElem_append_right (by omega)]
          have hidx : j0 + 1 + i.val - (x'.take j0).length = i.val + 1 := by omega
          simp only [hidx, List.getElem_cons_succ, List.getElem_drop]
        simp only [hlt1, hlt2, dite_true, hx_i]
        apply chiG_congr_mod _ (fun _ => rfl)
        intro c; dsimp only [lamShift, dropSlotFreq]
        have hfin : (⟨j0 + 1 + i.val, hlt1⟩ : Fin r) = ⟨j0 + i.val + 1, hlt3⟩ := Fin.ext (by dsimp only; omega)
        simp only [hne, ite_false, Nat.add_zero, hge, hlt3, dite_true, Nat.mod_mod, hfin]
      rw [hmid, hleft_eq, hright_eq]
      rw [C.mul_comm _ (chiG q n (lamShift τ ⟨j0, by omega⟩) (V.getD u (fun _ => 0))), C.mul_assoc]
    rw [hb_eq, hprod_split, ← C.mul_assoc, C.mul_comm (C.ofR _), C.mul_assoc]
  -- Step 2: Expand `|∑_{u < N} χ(u) * A_u|^2 = (∑_u χ(u) A_u) * conj(∑_v χ(v) A_v)`,
  -- average over `τ ∈ tuplesMod q n` using `sumC_chiG_orthog` + `hq` prime + `hV_inj`!
  let A (u : Nat) : C := fourierT q r n N V b (m - 1) (h ++ [u]) (dropSlotFreq r n j0 lam)
  have hnorm_C : C.ofR (sumR (tuplesMod q n) (fun τ => (fourierT q r n N V b m h (lamShift τ)).normSq)) =
      C.ofRat ((q ^ n : Nat) : Rat) * C.ofR (sumR (List.range N) (fun u => (A u).normSq)) := by
    have hsumC_ofR : ∀ {α : Type} (L : List α) (f : α → R), C.ofR (sumR L f) = sumC L (fun a => C.ofR (f a)) := by
      intro _ L f; induction L with | nil => rfl | cons _ _ ih => simp only [sumR, sumC, C.ofR_add, ih]
    rw [hsumC_ofR, hsumC_ofR]
    -- Expand `(sumC u) * conj (sumC v)` inside `sumC (tuplesMod q n)`!
    have hexp : sumC (tuplesMod q n) (fun τ => C.ofR (fourierT q r n N V b m h (lamShift τ)).normSq) =
        sumC (List.range N) (fun u => sumC (List.range N) (fun v =>
          (chiG q n (lam ⟨j0, by omega⟩) (V.getD u (fun _ => 0)) * (chiG q n (lam ⟨j0, by omega⟩) (V.getD v (fun _ => 0))).conj *
            (A u * (A v).conj)) *
          sumC (tuplesMod q n) (fun τ =>
            chiG q n (fun c => c0 * gAt n τ c) (V.getD u (fun _ => 0)) *
            (chiG q n (fun c => c0 * gAt n τ c) (V.getD v (fun _ => 0))).conj))) := by
      have h1 : sumC (tuplesMod q n) (fun τ => C.ofR (fourierT q r n N V b m h (lamShift τ)).normSq) =
          sumC (tuplesMod q n) (fun τ => sumC (List.range N) (fun u => sumC (List.range N) (fun v =>
            (chiG q n (lam ⟨j0, by omega⟩) (V.getD u (fun _ => 0)) * (chiG q n (lam ⟨j0, by omega⟩) (V.getD v (fun _ => 0))).conj *
              (A u * (A v).conj)) *
            (chiG q n (fun c => c0 * gAt n τ c) (V.getD u (fun _ => 0)) *
             (chiG q n (fun c => c0 * gAt n τ c) (V.getD v (fun _ => 0))).conj)))) := by
        apply sumC_congr; intro τ _
        rw [← C.mul_conj, hdecomp τ, sumC_conj, ← sumC_mul_right]
        apply sumC_congr; intro u _
        rw [← sumC_mul_left]
        apply sumC_congr; intro v _
        have hch : ∀ w, chiG q n (lamShift τ ⟨j0, by omega⟩) w =
            chiG q n (lam ⟨j0, by omega⟩) w * chiG q n (fun c => c0 * gAt n τ c) w := by
          intro w
          rw [← chiG_add_left hq_pos]
          apply chiG_congr_mod _ (fun _ => rfl)
          intro c; dsimp only [lamShift, vecAdd]; simp
        rw [hch (V.getD u (fun _ => 0)), hch (V.getD v (fun _ => 0)), C.conj_mul, C.conj_mul]
        -- Pure `C` commutativity/associativity:
        let l1 := chiG q n (lam ⟨j0, by omega⟩) (V.getD u (fun _ => 0))
        let t1 := chiG q n (fun c => c0 * gAt n τ c) (V.getD u (fun _ => 0))
        let l2 := (chiG q n (lam ⟨j0, by omega⟩) (V.getD v (fun _ => 0))).conj
        let t2 := (chiG q n (fun c => c0 * gAt n τ c) (V.getD v (fun _ => 0))).conj
        calc (l1 * t1 * A u) * (l2 * t2 * (A v).conj)
            = ((l1 * t1) * (l2 * t2)) * (A u * (A v).conj) := C_mul_four_comm _ _ _ _
          _ = ((l1 * l2) * (t1 * t2)) * (A u * (A v).conj) := by rw [C_mul_four_comm l1 t1 l2 t2]
          _ = (l1 * l2) * ((t1 * t2) * (A u * (A v).conj)) := C.mul_assoc _ _ _
          _ = (l1 * l2) * ((A u * (A v).conj) * (t1 * t2)) := by rw [C.mul_comm (t1 * t2)]
          _ = (l1 * l2 * (A u * (A v).conj)) * (t1 * t2) := (C.mul_assoc _ _ _).symm
      rw [h1, sumC_swap]
      apply sumC_congr; intro u _
      rw [sumC_swap]
      apply sumC_congr; intro v _
      exact sumC_mul_left _ (tuplesMod q n) _
    rw [hexp]
    -- Evaluate inner character sum over `τ ∈ tuplesMod q n`: equals `q^n` iff `u = v`, else `0`!
    have horth : ∀ u ∈ List.range N, ∀ v ∈ List.range N,
        sumC (tuplesMod q n) (fun τ =>
          chiG q n (fun c => c0 * gAt n τ c) (V.getD u (fun _ => 0)) *
          (chiG q n (fun c => c0 * gAt n τ c) (V.getD v (fun _ => 0))).conj) =
        if u = v then C.ofRat ((q ^ n : Nat) : Rat) else 0 := by
      intro u hu v hv
      have huN : u < V.length := List.mem_range.mp hu
      have hvN : v < V.length := List.mem_range.mp hv
      let ψ : Fin n → Nat := fun c => (c0 * ((V.getD u (fun _ => 0)) c + (q - (V.getD v (fun _ => 0)) c % q))) % q
      have hterm : ∀ τ : List Nat,
          chiG q n (fun c => c0 * gAt n τ c) (V.getD u (fun _ => 0)) *
          (chiG q n (fun c => c0 * gAt n τ c) (V.getD v (fun _ => 0))).conj =
          chiG q n ψ (gAt n τ) := by
        intro τ
        have hconj : (chiG q n (fun c => c0 * gAt n τ c) (V.getD v (fun _ => 0))).conj =
            chiG q n (fun c => c0 * gAt n τ c) (fun c => (q - (V.getD v (fun _ => 0)) c % q) % q) := by
          rw [chiG_conj hq_pos]
          unfold chiG
          have hL := primRoot_mod hq_pos (vecDot q n (vecScale q n (q - 1) (fun c => c0 * gAt n τ c)) (V.getD v (fun _ => 0)))
          have hR := primRoot_mod hq_pos (vecDot q n (fun c => c0 * gAt n τ c) (fun c => (q - (V.getD v (fun _ => 0)) c % q) % q))
          rw [← hL, ← hR]; congr 1
          unfold vecDot
          rw [foldl_add_mod_zero_eq_sum_mod, foldl_add_mod_zero_eq_sum_mod]
          have hms : ∀ (L : List (Fin n)) (f1 f2 : Fin n → Nat), (∀ c ∈ L, f1 c % q = f2 c % q) → (L.map f1).sum % q = (L.map f2).sum % q := by
            intro L f1 f2 hm; induction L with | nil => rfl | cons _ _ ih => simp only [List.map_cons, List.sum_cons]; rw [Nat.add_mod, hm _ (List.mem_cons_self ..), ih (fun y hy => hm y (List.mem_cons_of_mem _ hy)), ← Nat.add_mod]
          apply hms; intro c _
          unfold vecScale
          have ha : (c0 * gAt n τ c) % q < q := Nat.mod_lt _ hq_pos
          have hb : (V.getD v (fun _ => 0)) c % q < q := Nat.mod_lt _ hq_pos
          rw [Nat.mul_mod ((q - 1) * (c0 * gAt n τ c) % q), Nat.mod_mod,
              Nat.mul_mod (c0 * gAt n τ c) ((q - (V.getD v (fun _ => 0)) c % q) % q), Nat.mod_mod]
          by_cases ha0 : (c0 * gAt n τ c) % q = 0
          · rw [Nat.mul_mod (q - 1), ha0, Nat.mul_zero, Nat.zero_mod, Nat.zero_mul, Nat.zero_mul, Nat.zero_mod]
          · by_cases hb0 : (V.getD v (fun _ => 0)) c % q = 0
            · rw [hb0, Nat.sub_zero, Nat.mod_self, Nat.mul_zero, Nat.mul_zero, Nat.zero_mod]
            · rw [Nat.mod_eq_of_lt (by omega : q - (V.getD v (fun _ => 0)) c % q < q)]
              have hq1 : (q - 1) * (c0 * gAt n τ c) % q = q - (c0 * gAt n τ c) % q := by
                have hsum : (q - 1) * ((c0 * gAt n τ c) % q) + (c0 * gAt n τ c) % q = q * ((c0 * gAt n τ c) % q) := by
                  have h1 : q - 1 + 1 = q := by omega
                  calc (q - 1) * ((c0 * gAt n τ c) % q) + (c0 * gAt n τ c) % q
                      = (q - 1) * ((c0 * gAt n τ c) % q) + 1 * ((c0 * gAt n τ c) % q) := by rw [Nat.one_mul]
                    _ = (q - 1 + 1) * ((c0 * gAt n τ c) % q) := (Nat.add_mul ..).symm
                    _ = q * ((c0 * gAt n τ c) % q) := by rw [h1]
                have hm : ((q - 1) * ((c0 * gAt n τ c) % q) + (c0 * gAt n τ c) % q) % q = 0 := by rw [hsum, Nat.mul_mod_right]
                rw [Nat.add_mod, Nat.mod_eq_of_lt ha] at hm
                have heq1 : ((q - 1) * (c0 * gAt n τ c)) % q = ((q - 1) * ((c0 * gAt n τ c) % q)) % q := by
                  rw [Nat.mul_mod, Nat.mod_eq_of_lt (by omega : q - 1 < q), Nat.mul_mod (q - 1), Nat.mod_eq_of_lt (by omega : q - 1 < q), Nat.mod_mod]
                rw [heq1]
                let x := ((q - 1) * ((c0 * gAt n τ c) % q)) % q
                let y := (c0 * gAt n τ c) % q
                have hxlt : x < q := Nat.mod_lt _ hq_pos
                have hxy0 : (x + y) % q = 0 := hm
                change x = q - y
                by_cases hltq : x + y < q
                · rw [Nat.mod_eq_of_lt hltq] at hxy0; omega
                · have hs : (x + y - q) % q = 0 := by have := Nat.mod_eq_sub_mod (a := x + y) (b := q) (by omega); omega
                  rw [Nat.mod_eq_of_lt (by omega : x + y - q < q)] at hs; omega
              rw [hq1]
              have h1 : (q - (c0 * gAt n τ c) % q) * ((V.getD v (fun _ => 0)) c % q) +
                  ((c0 * gAt n τ c) % q) * ((V.getD v (fun _ => 0)) c % q) = q * ((V.getD v (fun _ => 0)) c % q) := by
                rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt ha)]
              have h2 : ((c0 * gAt n τ c) % q) * (q - (V.getD v (fun _ => 0)) c % q) +
                  ((c0 * gAt n τ c) % q) * ((V.getD v (fun _ => 0)) c % q) = ((c0 * gAt n τ c) % q) * q := by
                rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hb)]
              have hm1 : ((q - (c0 * gAt n τ c) % q) * ((V.getD v (fun _ => 0)) c % q) +
                  ((c0 * gAt n τ c) % q) * ((V.getD v (fun _ => 0)) c % q)) % q = 0 := by rw [h1, Nat.mul_mod_right]
              have hm2 : (((c0 * gAt n τ c) % q) * (q - (V.getD v (fun _ => 0)) c % q) +
                  ((c0 * gAt n τ c) % q) * ((V.getD v (fun _ => 0)) c % q)) % q = 0 := by rw [h2, Nat.mul_mod_left]
              rw [Nat.add_mod] at hm1 hm2
              let x := ((q - (c0 * gAt n τ c) % q) * ((V.getD v (fun _ => 0)) c % q)) % q
              let y := (((c0 * gAt n τ c) % q) * (q - (V.getD v (fun _ => 0)) c % q)) % q
              let z := (((c0 * gAt n τ c) % q) * ((V.getD v (fun _ => 0)) c % q)) % q
              have hxlt : x < q := Nat.mod_lt _ hq_pos
              have hylt : y < q := Nat.mod_lt _ hq_pos
              have hzlt : z < q := Nat.mod_lt _ hq_pos
              have hx0 : (x + z) % q = 0 := hm1
              have hy0 : (y + z) % q = 0 := hm2
              change x = y
              by_cases hz0 : z = 0
              · rw [hz0, Nat.add_zero, Nat.mod_eq_of_lt hxlt] at hx0
                rw [hz0, Nat.add_zero, Nat.mod_eq_of_lt hylt] at hy0; omega
              · have hxq : x + z = q := by
                  by_cases hltq : x + z < q
                  · rw [Nat.mod_eq_of_lt hltq] at hx0; omega
                  · have hs : (x + z - q) % q = 0 := by have := Nat.mod_eq_sub_mod (a := x + z) (b := q) (by omega); omega
                    rw [Nat.mod_eq_of_lt (by omega : x + z - q < q)] at hs; omega
                have hyq : y + z = q := by
                  by_cases hltq : y + z < q
                  · rw [Nat.mod_eq_of_lt hltq] at hy0; omega
                  · have hs : (y + z - q) % q = 0 := by have := Nat.mod_eq_sub_mod (a := y + z) (b := q) (by omega); omega
                    rw [Nat.mod_eq_of_lt (by omega : y + z - q < q)] at hs; omega
                omega
        rw [hconj, ← chiG_add_right hq_pos]
        unfold chiG
        have hL := primRoot_mod hq_pos (vecDot q n (fun c => c0 * gAt n τ c) (vecAdd q n (V.getD u (fun _ => 0)) (fun c => (q - (V.getD v (fun _ => 0)) c % q) % q)))
        have hR := primRoot_mod hq_pos (vecDot q n ψ (gAt n τ))
        rw [← hL, ← hR]; congr 1
        unfold vecDot
        rw [foldl_add_mod_zero_eq_sum_mod, foldl_add_mod_zero_eq_sum_mod]
        have hms : ∀ (L : List (Fin n)) (f1 f2 : Fin n → Nat), (∀ c ∈ L, f1 c % q = f2 c % q) → (L.map f1).sum % q = (L.map f2).sum % q := by
          intro L f1 f2 hm; induction L with | nil => rfl | cons _ _ ih => simp only [List.map_cons, List.sum_cons]; rw [Nat.add_mod, hm _ (List.mem_cons_self ..), ih (fun y hy => hm y (List.mem_cons_of_mem _ hy)), ← Nat.add_mod]
        apply hms; intro c _
        dsimp only [ψ, vecAdd]
        rw [Nat.mul_mod (c0 * gAt n τ c), Nat.mod_mod, Nat.add_mod ((V.getD u (fun _ => 0)) c), Nat.mod_mod, ← Nat.add_mod, ← Nat.mul_mod]
        rw [Nat.mul_mod (c0 * _ % q), Nat.mod_mod, ← Nat.mul_mod]
        congr 1; ac_rfl
      rw [sumC_congr (fun τ _ => hterm τ), sumC_chiG_orthog hq_pos n ψ]
      have hall_iff : (List.finRange n).all (fun c => decide (ψ c % q = 0)) = true ↔ u = v := by
        rw [List.all_eq_true]; constructor
        · intro hall
          apply hV_inj u v huN hvN; intro c
          have hc := of_decide_eq_true (hall c (List.mem_finRange c))
          dsimp only [ψ] at hc; rw [Nat.mod_mod] at hc
          obtain ⟨c0inv, hc0inv_lt, hc0inv⟩ := prime_exists_inv hq (Nat.pos_of_ne_zero hc0) (Nat.mod_lt c0 hq_pos)
          have hc0_prod : (c0inv * c0) % q = 1 := by
            rw [Nat.mul_comm, Nat.mul_mod, Nat.mod_eq_of_lt hc0inv_lt]
            exact hc0inv
          have hmul : (c0inv * (c0 * ((V.getD u (fun _ => 0)) c + (q - (V.getD v (fun _ => 0)) c % q)))) % q = 0 := by
            rw [Nat.mul_mod, hc, Nat.mul_zero, Nat.zero_mod]
          rw [← Nat.mul_assoc, Nat.mul_mod (c0inv * c0), hc0_prod, Nat.one_mul, Nat.mod_mod] at hmul
          have hvb : (V.getD v (fun _ => 0)) c % q < q := Nat.mod_lt _ hq_pos
          have hub : (V.getD u (fun _ => 0)) c % q < q := Nat.mod_lt _ hq_pos
          by_cases hv0 : (V.getD v (fun _ => 0)) c % q = 0
          · rw [hv0, Nat.sub_zero, Nat.add_mod_right] at hmul; omega
          · rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : q - (V.getD v (fun _ => 0)) c % q < q)] at hmul
            let a1 := (V.getD u (fun _ => 0)) c % q
            let b1 := (V.getD v (fun _ => 0)) c % q
            change a1 = b1
            have h0' : (a1 + (q - b1)) % q = 0 := hmul
            by_cases hltq : a1 + (q - b1) < q
            · rw [Nat.mod_eq_of_lt hltq] at h0'; omega
            · have hs : (a1 + (q - b1) - q) % q = 0 := by have := Nat.mod_eq_sub_mod (a := a1 + (q - b1)) (b := q) (by omega); omega
              rw [Nat.mod_eq_of_lt (by omega : a1 + (q - b1) - q < q)] at hs; omega
        · rintro rfl c _
          dsimp only [ψ]; rw [decide_eq_true_eq, Nat.mod_mod]
          have hvb : (V.getD u (fun _ => 0)) c % q < q := Nat.mod_lt _ hq_pos
          have h0 : ((V.getD u (fun _ => 0)) c + (q - (V.getD u (fun _ => 0)) c % q)) % q = 0 := by
            by_cases h0' : (V.getD u (fun _ => 0)) c % q = 0
            · rw [Nat.add_mod, h0', Nat.sub_zero, Nat.zero_add, Nat.mod_self, Nat.zero_mod]
            · rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : q - (V.getD u (fun _ => 0)) c % q < q)]
              have : (V.getD u (fun _ => 0)) c % q + (q - (V.getD u (fun _ => 0)) c % q) = q :=
                Nat.add_sub_of_le (Nat.le_of_lt hvb)
              rw [this, Nat.mod_self]
          rw [Nat.mul_mod, h0, Nat.mul_zero, Nat.zero_mod]
      by_cases huv : u = v
      · have ht := hall_iff.mpr huv; simp [huv, ht]
      · have hf : (List.finRange n).all (fun c => decide (ψ c % q = 0)) = false :=
          Bool.eq_false_iff.mpr (fun h => huv (hall_iff.mp h))
        simp [huv, hf]
    rw [sumC_congr (fun u hu => sumC_congr (fun v hv => by rw [horth u hu v hv]))]
    rw [← sumC_mul_left]
    apply sumC_congr; intro u hu
    let termV (v : Nat) : C :=
      chiG q n (lam ⟨j0, by omega⟩) (V.getD u (fun _ => 0)) *
      (chiG q n (lam ⟨j0, by omega⟩) (V.getD v (fun _ => 0))).conj * (A u * (A v).conj)
    have hpick : ∀ (L : List Nat), L.Nodup → u ∈ L →
        sumC L (fun v => termV v * (if u = v then C.ofRat ((q ^ n : Nat) : Rat) else 0)) =
        C.ofRat ((q ^ n : Nat) : Rat) * C.ofR (A u).normSq := by
      intro L; induction L with
      | nil => intro _ hm; cases hm
      | cons v vs ihL =>
        intro hndL hmL; rw [List.nodup_cons] at hndL
        by_cases huv : u = v
        · subst huv
          have h0 : ∀ M : List Nat, u ∉ M → sumC M (fun w => termV w * (if u = w then C.ofRat ((q ^ n : Nat) : Rat) else 0)) = 0 := by
            intro M; induction M with
            | nil => intro _; rfl
            | cons w ws ihw =>
              intro hni; have hne : u ≠ w := fun e => hni (e ▸ List.mem_cons_self ..)
              rw [sumC_cons, ite_eq_right hne, C.mul_zero, C.zero_add]
              exact ihw (fun e => hni (List.mem_cons_of_mem w e))
          rw [sumC_cons, ite_eq_left rfl, h0 vs hndL.1, C.add_zero]
          dsimp only [termV]
          have hC1 : C.ofR (1 : R) = 1 := rfl
          rw [C.mul_conj, chiG_normSq, hC1, C.one_mul, C.mul_conj, C.mul_comm]
        · have hm' : u ∈ vs := by rcases List.mem_cons.mp hmL with rfl | h'; exact absurd rfl huv; exact h'
          rw [sumC_cons, ite_eq_right huv, C.mul_zero, C.zero_add, ihL hndL.2 hm']
    exact hpick (List.range N) List.nodup_range hu
  have hreal := congrArg C.re hnorm_C
  rw [C.ofRat_mul_re] at hreal
  change sumR (tuplesMod q n) (fun τ => (fourierT q r n N V b m h (lamShift τ)).normSq) =
    R.ofRat ((q ^ n : Nat) : Rat) * sumR (List.range N) (fun u => (A u).normSq) at hreal
  rw [hreal, ← R.mul_assoc, ← R.ofRat_mul, Rat.inv_mul_cancel _ hqn_ne, R_ofRat_one, R.one_mul]

/-- A vector `v : Fin r → Nat` lies in the ray union of `projPool q r` iff it is zero mod `q`
    or an invertible scalar multiple of some generator in `projPool q r`. -/
def InProjPoolRay (q r : Nat) (v : Fin r → Nat) : Prop :=
  (∀ i, v i % q = 0) ∨ ∃ u ∈ projPool q r, ∃ c : Nat, 0 < c % q ∧ ∀ i, v i % q = (c * u i) % q

/-- **Slice Parseval Gain Lemma (`gain_one_fixed_coord`)**:
    Suppose `IsPrime q`, `3 ≤ q`, `r ≥ 1`, `V` is injective mod `q`, `0 < p ≤ 3/16`, `1 ≤ m`,
    `s + m ≤ r`, `j0 < m`, `c0 % q ≠ 0`, `ms ∈ allSlotMaps r r`, and `Brest : List (Fin r → Nat)`
    is any list of shift columns whose `dropSlotVec r j0` images each satisfy `InProjPoolRay q r`!
    Then adding the independent uniform column `c0 * e_{j0}` yields the **GAIN BOUND**
    `E_ω E_{τ0, ηs} ∑_{h ∈ [0, N)^s} |T_{s, m}(h; applySlotMap ms ω + c0 τ0 e_{j0} + Brest · ηs)|^2`
    `≤ 2 A_r * (s + 1)! * (4p)^{s+1} * L_sq_bound(r) * (6r)^{2(m-1)} * Q`!! -/
theorem gain_one_fixed_coord {q r n : Nat} (hq_prime : IsPrime q) (hq : 3 ≤ q) (hr : 1 ≤ r)
    (V : List (Fin n → Nat))
    (hV_inj : ∀ i j, i < V.length → j < V.length → (∀ c : Fin n, (V.getD i (fun _ => 0)) c % q = (V.getD j (fun _ => 0)) c % q) → i = j)
    {p : Rat} (hp : 0 < p) (hp_le : p ≤ (3 : Rat) / 16)
    (c : List Nat → R) {s m : Nat} (hm : 1 ≤ m) (hsm : s + m ≤ r)
    {j0 : Nat} (hj0 : j0 < m) {c0 : Nat} (hc0 : c0 % q ≠ 0)
    {ms : List (SignedSlot r)} (hms : ms.length = r)
    (Brest : List (Fin r → Nat))
    (hBrest : ∀ v ∈ Brest, InProjPoolRay q r (dropSlotVec r j0 v)) :
    let N := V.length
    let b : List Nat → R := fun I => R.ofRat (p ^ I.length) * c I
    let Q : R := avgAll q r n (fun t ω ζ =>
      sumR (subsetsLe N r) (fun I => sumR (subsetsLe N r) (fun J =>
        c I * c J * prodR (unionSorted I J) (fun v => R.ofRat p * fVal q r n t ω ζ (V.getD v (fun _ => 0))))))
    let col0 : Fin r → Nat := vecScale q r c0 (stdVec r ⟨j0, by omega⟩)
    avgW q r n (fun w =>
      gShiftAvg q r n (applySlotMap q r n ms (freqAt r n w)) (col0 :: Brest) (fun lam =>
        sumR (tuplesMod N s) (fun h => (fourierT q r n N V b m h lam).normSq))) ≤
      R.ofRat ((2 * ((allShiftKernels q r n).length : Rat)) *
        (fact (s + 1) : Rat) * (4 * p) ^ (s + 1) * L_sq_bound r *
        (((6 * r : Nat) : Rat) ^ (m - 1) * ((6 * r : Nat) : Rat) ^ (m - 1))) * Q := by
  intro N b Q col0
  have hq_pos : 0 < q := by omega
  -- Step 1: Reduce `Brest.map (dropSlotVec r j0)` to a canonical basis `B0 ∈ basisList q r` with identical `F_q`-span!
  obtain ⟨B0, hB0_mem, hspan_B0⟩ := reduce_to_basisList hq_prime (Brest.map (dropSlotVec r j0))
    (fun v hv => by rw [List.mem_map] at hv; obtain ⟨u, hu, rfl⟩ := hv; exact hBrest u hu)
  -- Step 2: Show pointwise for every `w ∈ tuplesMod q (r * n)` that averaging `τ0` first applies `slice_parseval_exact`
  -- and turns `sumR (tuplesMod N s) (sumR (range N))` into `sumR (tuplesMod N (s + 1))`!
  have hpoint_eq : ∀ w : List Nat,
      gShiftAvg q r n (applySlotMap q r n ms (freqAt r n w)) (col0 :: Brest) (fun lam =>
        sumR (tuplesMod N s) (fun h => (fourierT q r n N V b m h lam).normSq)) =
      gShiftAvg q r n (applySlotMap q r n (dropSlotMap r j0 ms) (freqAt r n w)) B0 (fun lam =>
        sumR (tuplesMod N (s + 1)) (fun h => (fourierT q r n N V b (m - 1) h lam).normSq)) := by
    intro w
    let ω0 := applySlotMap q r n ms (freqAt r n w)
    -- Peel `τ0` out of `gShiftAvg ... (col0 :: Brest)`!
    have hpeel : gShiftAvg q r n ω0 (col0 :: Brest) (fun lam =>
          sumR (tuplesMod N s) (fun h => (fourierT q r n N V b m h lam).normSq)) =
        gShiftAvg q r n ω0 Brest (fun lam =>
          R.ofRat (((q ^ n : Nat) : Rat)⁻¹) * sumR (tuplesMod q n) (fun τ0 =>
            sumR (tuplesMod N s) (fun h =>
              (fourierT q r n N V b m h (fun j c => (lam j c + if j.val = j0 then c0 * gAt n τ0 c else 0) % q)).normSq))) := by
      unfold gShiftAvg
      have hflat : ∀ {α β : Type} (L : List α) (G : α → List β) (g : β → R),
          sumR (L.flatMap G) g = sumR L (fun a => sumR (G a) g) := by
        intro _ _ L G g; induction L with | nil => rfl | cons _ _ ih => simp only [List.flatMap_cons, sumR_append, sumR_cons, ih]
      have hmap : ∀ {α β : Type} (L : List α) (G : α → β) (g : β → R),
          sumR (L.map G) g = sumR L (fun a => g (G a)) := by
        intro _ _ L G g; induction L with | nil => rfl | cons _ _ ih => simp only [List.map_cons, sumR_cons, ih]
      simp only [List.length_cons]
      change R.ofRat ((((q ^ n) ^ (Brest.length + 1) : Nat) : Rat)⁻¹) *
          sumR ((tuplesMod q n).flatMap (fun τ0 => (gTuples q n Brest.length).map (τ0 :: ·))) _ = _
      rw [hflat]
      have hmap_in : sumR (tuplesMod q n) (fun τ0 => sumR ((gTuples q n Brest.length).map (τ0 :: ·)) (fun ηs =>
            sumR (tuplesMod N s) (fun h => (fourierT q r n N V b m h (gLinShift q r n ω0 (col0 :: Brest) ηs)).normSq))) =
          sumR (gTuples q n Brest.length) (fun rest => sumR (tuplesMod q n) (fun τ0 =>
            sumR (tuplesMod N s) (fun h =>
              (fourierT q r n N V b m h (fun j c => (gLinShift q r n ω0 Brest rest j c + if j.val = j0 then c0 * gAt n τ0 c else 0) % q)).normSq))) := by
        rw [sumR_congr (fun τ0 _ => hmap _ _ _), sumR_swap]
        apply sumR_congr; intro rest _
        apply sumR_congr; intro τ0 _
        apply sumR_congr; intro h _
        apply congrArg C.normSq; unfold fourierT
        apply sumC_congr; intro x _; apply congrArg (C.ofR (bTuple N r b h x) * ·); apply prodC_congr; intro j _
        by_cases hlt : j.val < r
        · simp only [hlt, dite_true]
          apply chiG_congr_mod _ (fun _ => rfl); intro c
          simp only [gLinShift, List.map_cons, vecLinComb, vecAdd, vecScale, col0, stdVec, Nat.mod_mod]
          by_cases hjj : j.val = j0
          · simp only [hjj, ite_true, Nat.mul_one]
            let a := ω0 ⟨j0, by omega⟩ c
            let b' := vecLinComb q r Brest (List.map (fun η => gAt n η c) rest) ⟨j0, by omega⟩
            have h1 : (a + (gAt n τ0 c * (c0 % q) % q + b') % q) % q = (a + (gAt n τ0 c * c0 + b')) % q := by
              rw [Nat.add_mod a, Nat.mod_mod, Nat.add_mod (gAt n τ0 c * (c0 % q) % q), Nat.mod_mod,
                  Nat.mul_mod (gAt n τ0 c), Nat.mod_mod, ← Nat.mul_mod,
                  ← Nat.add_mod (gAt n τ0 c * c0) b' q, ← Nat.add_mod a (gAt n τ0 c * c0 + b') q]
            have h2 : ((a + b') % q + c0 * gAt n τ0 c) % q = (a + (gAt n τ0 c * c0 + b')) % q := by
              rw [Nat.add_mod ((a + b') % q), Nat.mod_mod, ← Nat.add_mod]
              congr 1; rw [Nat.mul_comm c0 (gAt n τ0 c)]; omega
            exact h1.trans h2.symm
          · have hfe : (⟨j.val, hlt⟩ : Fin r) ≠ ⟨j0, by omega⟩ := fun e => hjj (congrArg Fin.val e)
            simp only [hjj, hfe, ite_false, Nat.mul_zero, Nat.zero_mod, Nat.zero_add, Nat.add_zero, Nat.mod_mod]
            rw [Nat.add_mod (ω0 ⟨j.val, hlt⟩ c), Nat.mod_mod, ← Nat.add_mod]
        · simp [hlt]
      rw [hmap_in, sumR_mul_left, ← R.mul_assoc, ← R.ofRat_mul]
      apply congrArg (· * sumR (gTuples q n Brest.length) (fun rest => sumR (tuplesMod q n) (fun τ0 =>
          sumR (tuplesMod N s) (fun h =>
            (fourierT q r n N V b m h (fun j c => (gLinShift q r n ω0 Brest rest j c + if j.val = j0 then c0 * gAt n τ0 c else 0) % q)).normSq))))
      apply congrArg R.ofRat
      have hpow_inv : ((((q ^ n) ^ (Brest.length + 1) : Nat) : Rat)⁻¹) =
          ((((q ^ n) ^ Brest.length : Nat) : Rat)⁻¹) * (((q ^ n : Nat) : Rat)⁻¹) := by
        rw [Nat.pow_succ, Rat.natCast_mul]
        have ha : (((q ^ n) ^ Brest.length : Nat) : Rat) ≠ 0 := by
          have hp1 : (0 : Rat) < (((q ^ n) ^ Brest.length : Nat) : Rat) := rat_pos_of_nat (Nat.pow_pos (Nat.pow_pos hq_pos))
          intro e; rw [e] at hp1; exact Rat.lt_irrefl hp1
        have hb : ((q ^ n : Nat) : Rat) ≠ 0 := by
          have hp1 : (0 : Rat) < ((q ^ n : Nat) : Rat) := rat_pos_of_nat (Nat.pow_pos hq_pos)
          intro e; rw [e] at hp1; exact Rat.lt_irrefl hp1
        have hab : (((q ^ n) ^ Brest.length : Nat) : Rat) * ((q ^ n : Nat) : Rat) ≠ 0 := by
          intro e; apply ha; have := congrArg (· * ((q ^ n : Nat) : Rat)⁻¹) e; rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hb, Rat.mul_one, Rat.zero_mul] at this; exact this
        have h1 : (((((q ^ n) ^ Brest.length : Nat) : Rat)⁻¹) * (((q ^ n : Nat) : Rat)⁻¹)) *
            ((((q ^ n) ^ Brest.length : Nat) : Rat) * ((q ^ n : Nat) : Rat)) = 1 := by
          calc (((((q ^ n) ^ Brest.length : Nat) : Rat)⁻¹) * (((q ^ n : Nat) : Rat)⁻¹)) * ((((q ^ n) ^ Brest.length : Nat) : Rat) * ((q ^ n : Nat) : Rat))
              = (((((q ^ n) ^ Brest.length : Nat) : Rat)⁻¹) * (((q ^ n) ^ Brest.length : Nat) : Rat)) * ((((q ^ n : Nat) : Rat)⁻¹) * ((q ^ n : Nat) : Rat)) := by grind
            _ = 1 * 1 := by rw [Rat.inv_mul_cancel _ ha, Rat.inv_mul_cancel _ hb]
            _ = 1 := by grind
        have h2 := congrArg (· * ((((q ^ n) ^ Brest.length : Nat) : Rat) * ((q ^ n : Nat) : Rat))⁻¹) h1
        rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hab, Rat.mul_one, Rat.one_mul] at h2
        exact h2.symm
      exact hpow_inv
    -- Apply `slice_parseval_exact` inside `sumR (tuplesMod N s)`!
    have hparseval : ∀ lam : Fin r → Fin n → Nat,
        R.ofRat (((q ^ n : Nat) : Rat)⁻¹) * sumR (tuplesMod q n) (fun τ0 =>
          sumR (tuplesMod N s) (fun h =>
            (fourierT q r n N V b m h (fun j c => (lam j c + if j.val = j0 then c0 * gAt n τ0 c else 0) % q)).normSq)) =
        sumR (tuplesMod N (s + 1)) (fun h' => (fourierT q r n N V b (m - 1) h' (dropSlotFreq r n j0 lam)).normSq) := by
      intro lam
      rw [sumR_swap, ← sumR_mul_left]
      have h1 : sumR (tuplesMod N s) (fun h => R.ofRat (((q ^ n : Nat) : Rat)⁻¹) *
            sumR (tuplesMod q n) (fun τ0 => (fourierT q r n N V b m h (fun j c => (lam j c + if j.val = j0 then c0 * gAt n τ0 c else 0) % q)).normSq)) =
          sumR (tuplesMod N s) (fun h => sumR (List.range N) (fun u =>
            (fourierT q r n N V b (m - 1) (h ++ [u]) (dropSlotFreq r n j0 lam)).normSq)) :=
        sumR_congr (fun h _ => slice_parseval_exact hq_prime V hV_inj b hm hsm hj0 hc0 h lam)
      rw [h1]
      -- Identify `∑_{h ∈ tuplesMod N s} ∑_{u < N} f (h ++ [u]) = ∑_{h' ∈ tuplesMod N (s + 1)} f h'`!
      have happ_sum : ∀ (d : Nat) (F : List Nat → R),
          sumR (tuplesMod N d) (fun h => sumR (List.range N) (fun u => F (h ++ [u]))) =
          sumR (tuplesMod N (d + 1)) F := by
        intro d; induction d with
        | zero =>
          intro F
          have hflat : ∀ {α β : Type} (L : List α) (G : α → List β) (g : β → R), sumR (L.flatMap G) g = sumR L (fun a => sumR (G a) g) := by
            intro _ _ L G g; induction L with | nil => rfl | cons _ _ ih => simp only [List.flatMap_cons, sumR_append, sumR_cons, ih]
          change sumR [[]] (fun h => sumR (List.range N) (fun u => F (h ++ [u]))) =
            sumR ((List.range N).flatMap (fun u => [[]].map (u :: ·))) F
          rw [hflat]; simp [sumR, R.add_zero]
        | succ d ihd =>
          intro F
          have hflat : ∀ {α β : Type} (L : List α) (G : α → List β) (g : β → R), sumR (L.flatMap G) g = sumR L (fun a => sumR (G a) g) := by
            intro _ _ L G g; induction L with | nil => rfl | cons _ _ ih => simp only [List.flatMap_cons, sumR_append, sumR_cons, ih]
          have hmap : ∀ {α β : Type} (L : List α) (G : α → β) (g : β → R), sumR (L.map G) g = sumR L (fun a => g (G a)) := by
            intro _ _ L G g; induction L with | nil => rfl | cons _ _ ih => simp only [List.map_cons, sumR_cons, ih]
          change sumR ((List.range N).flatMap (fun a => (tuplesMod N d).map (a :: ·))) _ =
            sumR ((List.range N).flatMap (fun a => (tuplesMod N (d + 1)).map (a :: ·))) F
          rw [hflat, hflat]
          apply sumR_congr; intro a _
          rw [hmap, hmap]
          exact ihd (fun t => F (a :: t))
      exact happ_sum s (fun h' => (fourierT q r n N V b (m - 1) h' (dropSlotFreq r n j0 lam)).normSq)
    -- Step 3: Push `dropSlotFreq r j0` through `gLinShift q r n (applySlotMap ms ω) Brest ηs`!
    have hpush_drop : gShiftAvg q r n ω0 Brest (fun lam =>
          sumR (tuplesMod N (s + 1)) (fun h' => (fourierT q r n N V b (m - 1) h' (dropSlotFreq r n j0 lam)).normSq)) =
        gShiftAvg q r n (applySlotMap q r n (dropSlotMap r j0 ms) (freqAt r n w)) (Brest.map (dropSlotVec r j0)) (fun lam =>
          sumR (tuplesMod N (s + 1)) (fun h' => (fourierT q r n N V b (m - 1) h' lam).normSq)) := by
      unfold gShiftAvg
      simp only [List.length_map]
      apply congrArg (R.ofRat ((((q ^ n) ^ Brest.length : Nat) : Rat)⁻¹) * ·)
      apply sumR_congr; intro ηs _
      apply sumR_congr; intro h' _
      apply congrArg C.normSq; unfold fourierT
      apply sumC_congr; intro x _; apply congrArg (C.ofR (bTuple N r b h' x) * ·); apply prodC_congr; intro j _
      by_cases hlt : j.val < r
      · simp only [hlt, dite_true]
        apply chiG_congr_mod _ (fun _ => rfl); intro c
        have hbase : dropSlotFreq r n j0 ω0 ⟨j.val, hlt⟩ c % q =
            applySlotMap q r n (dropSlotMap r j0 ms) (freqAt r n w) ⟨j.val, hlt⟩ c % q := by
          have hget_drop : (dropSlotMap r j0 ms).getD j.val SignedSlot.zero =
              if j.val < j0 then ms.getD j.val SignedSlot.zero
              else if j.val + 1 < r then ms.getD (j.val + 1) SignedSlot.zero
              else SignedSlot.zero := by
            unfold dropSlotMap
            rw [list_getD_eq_getElem _ _ _ (by simp [hlt]), List.getElem_map]
            have hfj : (List.finRange r)[j.val]'(by simp [hlt]) = ⟨j.val, hlt⟩ := by simp [List.getElem_finRange]
            rw [hfj]
          dsimp only [dropSlotFreq, ω0, applySlotMap]
          rw [hget_drop]
          by_cases h1 : j.val < j0
          · simp [h1]
          · by_cases h2 : j.val + 1 < r
            · simp [h1, h2]
            · simp [h1, h2]
        have hcomb_drop : ∀ (B : List (Fin r → Nat)) (cs : List Nat),
            (if j.val < j0 then vecLinComb q r B cs ⟨j.val, hlt⟩
             else if h2 : j.val + 1 < r then vecLinComb q r B cs ⟨j.val + 1, h2⟩
             else 0) % q =
            vecLinComb q r (B.map (dropSlotVec r j0)) cs ⟨j.val, hlt⟩ % q := by
          intro B; induction B with
          | nil =>
            intro cs; cases cs with
            | nil => by_cases h1 : j.val < j0 <;> simp [h1, vecLinComb, vecZero] <;> (by_cases h2 : j.val + 1 < r <;> simp [h2])
            | cons _ _ => by_cases h1 : j.val < j0 <;> simp [h1, vecLinComb, vecZero] <;> (by_cases h2 : j.val + 1 < r <;> simp [h2])
          | cons v vs ihB =>
            intro cs; cases cs with
            | nil => by_cases h1 : j.val < j0 <;> simp [h1, vecLinComb, vecZero] <;> (by_cases h2 : j.val + 1 < r <;> simp [h2])
            | cons a as =>
              have hih := ihB as
              by_cases h1 : j.val < j0
              · simp only [h1, ite_true, List.map_cons, vecLinComb, vecAdd, vecScale, dropSlotVec, Nat.mod_mod] at hih ⊢
                rw [Nat.add_mod, hih, ← Nat.add_mod]
              · by_cases h2 : j.val + 1 < r
                · simp only [h1, ite_false, h2, dite_true, List.map_cons, vecLinComb, vecAdd, vecScale, dropSlotVec, Nat.mod_mod] at hih ⊢
                  rw [Nat.add_mod, hih, ← Nat.add_mod]
                · simp only [h1, ite_false, h2, dite_false, List.map_cons, vecLinComb, vecAdd, vecScale, dropSlotVec, Nat.mul_zero, Nat.zero_mod, Nat.zero_add, Nat.mod_mod] at hih ⊢
                  exact hih
        have hlc := hcomb_drop Brest (ηs.map (fun g => gAt n g c))
        dsimp only [dropSlotFreq] at hbase
        dsimp only [dropSlotFreq, gLinShift]
        by_cases h1 : j.val < j0
        · simp only [h1, ite_true, Nat.mod_mod] at hbase hlc ⊢
          rw [Nat.add_mod, hbase, hlc, ← Nat.add_mod]
        · by_cases h2 : j.val + 1 < r
          · simp only [h1, ite_false, h2, dite_true, Nat.mod_mod] at hbase hlc ⊢
            rw [Nat.add_mod, hbase, hlc, ← Nat.add_mod]
          · simp only [h1, ite_false, h2, dite_false, Nat.zero_mod, Nat.mod_mod] at hbase hlc ⊢
            rw [Nat.add_mod, ← hbase, ← hlc, Nat.add_zero, Nat.zero_mod]
      · simp [hlt]
    rw [hpeel]
    have h2 : gShiftAvg q r n ω0 Brest (fun lam =>
          R.ofRat (((q ^ n : Nat) : Rat)⁻¹) * sumR (tuplesMod q n) (fun τ0 =>
            sumR (tuplesMod N s) (fun h =>
              (fourierT q r n N V b m h (fun j c => (lam j c + if j.val = j0 then c0 * gAt n τ0 c else 0) % q)).normSq))) =
        gShiftAvg q r n ω0 Brest (fun lam =>
          sumR (tuplesMod N (s + 1)) (fun h' => (fourierT q r n N V b (m - 1) h' (dropSlotFreq r n j0 lam)).normSq)) := by
      unfold gShiftAvg
      exact congrArg (R.ofRat ((((q ^ n) ^ Brest.length : Nat) : Rat)⁻¹) * ·) (sumR_congr (fun ηs _ => hparseval _))
    rw [h2, hpush_drop]
    -- Step 4: Replace `Brest.map (dropSlotVec r j0)` by canonical `B0 ∈ basisList q r` via `gShiftAvg_same_span`!
    apply gShiftAvg_same_span hq_pos _ B0 hspan_B0.1 hspan_B0.2 (applySlotMap q r n (dropSlotMap r j0 ms) (freqAt r n w))
    intro lam1 lam2 hmod
    apply sumR_congr; intro h' _
    apply congrArg C.normSq; unfold fourierT
    apply sumC_congr; intro x _; apply congrArg (C.ofR (bTuple N r b h' x) * ·); apply prodC_congr; intro j _
    by_cases hlt : j.val < r
    · simp only [hlt, dite_true]; exact chiG_congr_mod (fun c => hmod ⟨j.val, hlt⟩ c) (fun _ => rfl)
    · simp [hlt]
  -- Step 5: Apply `extract_T_bound_kernel` at `(s + 1, m - 1)`!
  have havg_eq : avgW q r n (fun w =>
        gShiftAvg q r n (applySlotMap q r n ms (freqAt r n w)) (col0 :: Brest) (fun lam =>
          sumR (tuplesMod N s) (fun h => (fourierT q r n N V b m h lam).normSq))) =
      avgW q r n (fun w =>
        gShiftAvg q r n (applySlotMap q r n (dropSlotMap r j0 ms) (freqAt r n w)) B0 (fun lam =>
          sumR (tuplesMod N (s + 1)) (fun h => (fourierT q r n N V b (m - 1) h lam).normSq))) := by
    unfold avgW
    exact sumR_congr (fun w _ => congrArg (R.ofRat (domMeasure (tuplesMod q (r * n)) (allShiftKernels q r n) w) * ·) (hpoint_eq w))
  rw [havg_eq]
  exact extract_T_bound_kernel hq hr V hp hp_le c (s := s + 1) (m := m - 1) (by omega)
    (dropSlotMap_length r j0 ms) hB0_mem

end AllOrderLasserre
