-- SPDX-License-Identifier: Apache-2.0
module

public import Std

/-!
# Self-Contained Ordered Cauchy Reals `R` and Complex Numbers `C`

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, Lean 4.35.0 (`Std` only).

Provides:
- Complete ordered commutative ring `R` with exact rational embedding `R.ofRat : Rat → R`
  and Cauchy limit operator `R.lim`.
- Complex numbers `C` with `conj`, `normSq`, `ofR`, `I`, and finite list sums `sumR`, `sumC`.
- Finite Cauchy-Schwarz inequality `sumR_cauchy`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace AllOrderLasserre

/-! ## Section 1. Helper Lemmas on `Rat` -/

def invNat (k : Nat) : Rat := (1 : Rat) / ((k + 1 : Nat) : Rat)

theorem rat_intCast_le {a b : Int} : ((a : Int) : Rat) ≤ ((b : Int) : Rat) ↔ a ≤ b := by
  rw [Rat.le_iff_sub_nonneg, ← Rat.intCast_sub, Rat.intCast_nonneg]
  omega

theorem rat_natCast_le {a b : Nat} : ((a : Nat) : Rat) ≤ ((b : Nat) : Rat) ↔ a ≤ b := by
  have h1 : ((a : Nat) : Rat) = (((a : Int) : Rat)) := rfl
  have h2 : ((b : Nat) : Rat) = (((b : Int) : Rat)) := rfl
  rw [h1, h2, rat_intCast_le]
  omega

theorem rat_natCast_pos {n : Nat} (h : 0 < n) : (0 : Rat) < (n : Rat) := by
  have hge : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
  have hne : (n : Rat) ≠ 0 := by
    intro heq
    have hcast : ((n : Int) : Rat) = ((0 : Int) : Rat) := by simpa using heq
    have : (n : Int) = 0 := Rat.intCast_inj.mp hcast
    omega
  exact Rat.lt_of_le_of_ne hge hne.symm

theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]
  exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)

theorem invNat_pos (k : Nat) : (0 : Rat) < invNat k :=
  rat_div_pos (by decide) (rat_natCast_pos (Nat.succ_pos k))

theorem invNat_nonneg (k : Nat) : (0 : Rat) ≤ invNat k :=
  Rat.le_of_lt (invNat_pos k)

theorem invNat_zero : invNat 0 = 1 := by
  unfold invNat
  rw [Rat.div_def, Rat.one_mul]
  have h1 : ((0 + 1 : Nat) : Rat) = 1 := by rfl
  rw [h1]
  have : (1 : Rat) * (1 : Rat)⁻¹ = 1 := Rat.mul_inv_cancel 1 (by decide)
  rwa [Rat.one_mul] at this

theorem invNat_le_invNat {a b : Nat} (h : a ≤ b) : invNat b ≤ invNat a := by
  unfold invNat
  have ha : (0 : Rat) < ((a + 1 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos a)
  have hb : (0 : Rat) < ((b + 1 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos b)
  have hab : ((a + 1 : Nat) : Rat) ≤ ((b + 1 : Nat) : Rat) :=
    rat_natCast_le.mpr (Nat.add_le_add_right h 1)
  rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul]
  have hmul : (((b + 1 : Nat) : Rat)⁻¹ * ((a + 1 : Nat) : Rat)) * ((a + 1 : Nat) : Rat)⁻¹ ≤
      (((b + 1 : Nat) : Rat)⁻¹ * ((b + 1 : Nat) : Rat)) * ((a + 1 : Nat) : Rat)⁻¹ := by
    apply Rat.mul_le_mul_of_nonneg_right
    · exact Rat.mul_le_mul_of_nonneg_left hab (Rat.le_of_lt (Rat.inv_pos.mpr hb))
    · exact Rat.le_of_lt (Rat.inv_pos.mpr ha)
  rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt ha), Rat.mul_one,
      Rat.inv_mul_cancel _ (Rat.ne_of_gt hb), Rat.one_mul] at hmul
  exact hmul

theorem invNat_add_self (k : Nat) : invNat (2 * k + 1) + invNat (2 * k + 1) = invNat k := by
  unfold invNat
  have h1 : ((2 * k + 1 + 1 : Nat) : Rat) = 2 * ((k + 1 : Nat) : Rat) := by
    have hnat : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    rw [hnat, Rat.natCast_mul]
    rfl
  have hne : ((k + 1 : Nat) : Rat) ≠ 0 := Rat.ne_of_gt (rat_natCast_pos (Nat.succ_pos k))
  have h2 : (2 : Rat) * ((k + 1 : Nat) : Rat) ≠ 0 := by intro h; exact hne (by grind)
  rw [h1, Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul]
  have hstep : (2 * ((k + 1 : Nat) : Rat))⁻¹ * (2 * ((k + 1 : Nat) : Rat)) = 1 :=
    Rat.inv_mul_cancel _ h2
  have hstep2 : ((k + 1 : Nat) : Rat)⁻¹ * ((k + 1 : Nat) : Rat) = 1 :=
    Rat.inv_mul_cancel _ hne
  have hgoal : ((2 * ((k + 1 : Nat) : Rat))⁻¹ + (2 * ((k + 1 : Nat) : Rat))⁻¹) *
      ((k + 1 : Nat) : Rat) = ((k + 1 : Nat) : Rat)⁻¹ * ((k + 1 : Nat) : Rat) := by
    rw [hstep2]
    have : ((2 * ((k + 1 : Nat) : Rat))⁻¹ + (2 * ((k + 1 : Nat) : Rat))⁻¹) *
        ((k + 1 : Nat) : Rat) =
        (2 * ((k + 1 : Nat) : Rat))⁻¹ * (2 * ((k + 1 : Nat) : Rat)) := by grind
    rw [this, hstep]
  have hcancel := congrArg (· * ((k + 1 : Nat) : Rat)⁻¹) hgoal
  simp only [Rat.mul_assoc, Rat.mul_inv_cancel _ hne, Rat.mul_one] at hcancel
  exact hcancel

theorem rat_eq_num_div_den (q : Rat) : q = (q.num : Rat) / (q.den : Rat) := by
  have h1 : Rat.divInt q.num (q.den : Int) = q := Rat.num_divInt_den q
  have h2 : Rat.divInt q.num (q.den : Int) = (q.num : Rat) / ((q.den : Int) : Rat) :=
    Rat.divInt_eq_div q.num (q.den : Int)
  exact h1.symm.trans h2

theorem rat_arch (q : Rat) (hq : 0 < q) : ∃ k : Nat, invNat k ≤ q := by
  refine ⟨q.den, ?_⟩
  have hnum_ge : (0 : Int) ≤ q.num := Rat.num_nonneg.mpr (Rat.le_of_lt hq)
  have hnum_ne : q.num ≠ 0 := by
    intro h0
    have hq0 : q = 0 := by
      rw [rat_eq_num_div_den q, h0, Rat.div_def]
      have : ((0 : Int) : Rat) = 0 := rfl
      rw [this, Rat.zero_mul]
    exact (Rat.ne_of_gt hq) hq0
  have hnum1 : (1 : Int) ≤ q.num := by omega
  have hd_pos : (0 : Rat) < (q.den : Rat) := rat_natCast_pos q.den_pos
  have hd1_pos : (0 : Rat) < ((q.den + 1 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos q.den)
  have h1 : invNat q.den ≤ (1 : Rat) / (q.den : Rat) := by
    unfold invNat
    have hle : (q.den : Rat) ≤ ((q.den + 1 : Nat) : Rat) := rat_natCast_le.mpr (Nat.le_succ q.den)
    rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul]
    have hm : (((q.den + 1 : Nat) : Rat)⁻¹ * (q.den : Rat)) * (q.den : Rat)⁻¹ ≤
        (((q.den + 1 : Nat) : Rat)⁻¹ * ((q.den + 1 : Nat) : Rat)) * (q.den : Rat)⁻¹ := by
      apply Rat.mul_le_mul_of_nonneg_right
      · exact Rat.mul_le_mul_of_nonneg_left hle (Rat.le_of_lt (Rat.inv_pos.mpr hd1_pos))
      · exact Rat.le_of_lt (Rat.inv_pos.mpr hd_pos)
    rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt hd_pos), Rat.mul_one,
        Rat.inv_mul_cancel _ (Rat.ne_of_gt hd1_pos), Rat.one_mul] at hm
    exact hm
  have h2 : (1 : Rat) / (q.den : Rat) ≤ (q.num : Rat) / (q.den : Rat) := by
    rw [Rat.div_def, Rat.div_def]
    apply Rat.mul_le_mul_of_nonneg_right
    · exact rat_intCast_le.mpr hnum1
    · exact Rat.le_of_lt (Rat.inv_pos.mpr hd_pos)
  have h2' : (1 : Rat) / (q.den : Rat) ≤ q :=
    Eq.subst (motive := fun x => (1 : Rat) / (q.den : Rat) ≤ x) (rat_eq_num_div_den q).symm h2
  exact Rat.le_trans h1 h2'

theorem rat_abs_nonneg (x : Rat) : 0 ≤ x.abs := by
  unfold Rat.abs; split <;> grind

theorem rat_abs_neg (x : Rat) : (-x).abs = x.abs := by
  unfold Rat.abs; split <;> split <;> grind

theorem rat_abs_le_iff (x b : Rat) : x.abs ≤ b ↔ -b ≤ x ∧ x ≤ b := by
  unfold Rat.abs; split <;> constructor <;> intro h <;> grind

theorem rat_abs_add (x y : Rat) : (x + y).abs ≤ x.abs + y.abs := by
  rw [rat_abs_le_iff]
  have hx := (rat_abs_le_iff x x.abs).mp Rat.le_refl
  have hy := (rat_abs_le_iff y y.abs).mp Rat.le_refl
  grind

theorem rat_abs_sub_comm (x y : Rat) : (x - y).abs = (y - x).abs := by
  have : x - y = -(y - x) := by grind
  rw [this, rat_abs_neg]

theorem rat_abs_mul (x y : Rat) : (x * y).abs = x.abs * y.abs := by
  by_cases hx : 0 ≤ x
  · by_cases hy : 0 ≤ y
    · have hxy : 0 ≤ x * y := Rat.mul_nonneg hx hy
      unfold Rat.abs; simp [hx, hy, hxy]
    · have hny : 0 ≤ -y := by grind
      have hxy : 0 ≤ -(x * y) := by have := Rat.mul_nonneg hx hny; grind
      unfold Rat.abs
      by_cases h0 : 0 ≤ x * y
      · simp [hx, hy, h0]; grind
      · simp [hx, hy, h0]; grind
  · have hnx : 0 ≤ -x := by grind
    by_cases hy : 0 ≤ y
    · have hxy : 0 ≤ -(x * y) := by have := Rat.mul_nonneg hnx hy; grind
      unfold Rat.abs
      by_cases h0 : 0 ≤ x * y
      · simp [hx, hy, h0]; grind
      · simp [hx, hy, h0]; grind
    · have hny : 0 ≤ -y := by grind
      have hxy : 0 ≤ x * y := by have := Rat.mul_nonneg hnx hny; grind
      unfold Rat.abs; simp [hx, hy, hxy]; grind

theorem rat_abs_zero : (0 : Rat).abs = 0 := by decide

theorem rat_nat_bound (q : Rat) : ∃ B : Nat, q.abs ≤ (B : Rat) := by
  refine ⟨q.num.natAbs + 1, ?_⟩
  have hd : (1 : Rat) ≤ (q.den : Rat) := rat_natCast_le.mpr q.den_pos
  have hdpos : (0 : Rat) < (q.den : Rat) := rat_natCast_pos q.den_pos
  have habs : (q.num : Rat).abs = (q.num.natAbs : Rat) := by
    cases h : q.num with
    | ofNat n =>
      have hcast : ((Int.ofNat n : Int) : Rat) = (n : Rat) := rfl
      have hnn : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
      rw [hcast]; unfold Rat.abs; simp [hnn]
    | negSucc n =>
      have hneg : ¬ (0 : Rat) ≤ ((Int.negSucc n : Int) : Rat) := by
        intro hle
        have : (0 : Int) ≤ Int.negSucc n := Rat.intCast_nonneg.mp hle
        omega
      unfold Rat.abs; simp [hneg]
      have h1 : -((Int.negSucc n : Int) : Rat) = (((-Int.negSucc n : Int)) : Rat) :=
        (Rat.intCast_neg _).symm
      have h2 : (-Int.negSucc n : Int) = ((n + 1 : Nat) : Int) := rfl
      rw [h1, h2]
      change ((n + 1 : Nat) : Rat) = (n : Rat) + 1
      rw [Rat.natCast_add]; rfl
  have hinv : ((q.den : Rat)⁻¹).abs = (q.den : Rat)⁻¹ := by
    have hp : 0 ≤ (q.den : Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hdpos)
    unfold Rat.abs; simp [hp]
  have hinv1 : (q.den : Rat)⁻¹ ≤ 1 := by
    have hm := Rat.mul_le_mul_of_nonneg_left hd (Rat.le_of_lt (Rat.inv_pos.mpr hdpos))
    rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt hdpos), Rat.mul_one] at hm
    exact hm
  have h1 : q.abs ≤ (q.num.natAbs : Rat) := by
    have hmul : q.abs = (q.num.natAbs : Rat) * (q.den : Rat)⁻¹ := by
      have hqeq := rat_eq_num_div_den q
      have hsub := congrArg Rat.abs hqeq
      rw [Rat.div_def, rat_abs_mul, habs, hinv] at hsub
      exact hsub
    rw [hmul]
    calc (q.num.natAbs : Rat) * (q.den : Rat)⁻¹ ≤ (q.num.natAbs : Rat) * 1 :=
          Rat.mul_le_mul_of_nonneg_left hinv1 Rat.natCast_nonneg
      _ = (q.num.natAbs : Rat) := Rat.mul_one _
  have h2 : (q.num.natAbs : Rat) ≤ ((q.num.natAbs + 1 : Nat) : Rat) :=
    rat_natCast_le.mpr (Nat.le_succ _)
  exact Rat.le_trans h1 h2

/-! ## Section 2. Cauchy Reals `R` -/

def IsCauchy (f : Nat → Rat) : Prop :=
  ∀ k : Nat, ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → (f m - f n).abs ≤ invNat k

structure CSeq where
  seq : Nat → Rat
  cauchy : IsCauchy seq

def CSeq.equiv (a b : CSeq) : Prop :=
  ∀ k : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n → (a.seq n - b.seq n).abs ≤ invNat k

theorem CSeq.equiv_refl (a : CSeq) : CSeq.equiv a a := by
  intro k; refine ⟨0, fun n _ => ?_⟩
  have : a.seq n - a.seq n = 0 := by grind
  rw [this, rat_abs_zero]; exact invNat_nonneg k

theorem CSeq.equiv_symm {a b : CSeq} (h : CSeq.equiv a b) : CSeq.equiv b a := by
  intro k; obtain ⟨N, hN⟩ := h k
  exact ⟨N, fun n hn => by rw [rat_abs_sub_comm]; exact hN n hn⟩

theorem CSeq.equiv_trans {a b c : CSeq} (hab : CSeq.equiv a b) (hbc : CSeq.equiv b c) :
    CSeq.equiv a c := by
  intro k
  obtain ⟨N1, h1⟩ := hab (2 * k + 1)
  obtain ⟨N2, h2⟩ := hbc (2 * k + 1)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have heq : a.seq n - c.seq n = (a.seq n - b.seq n) + (b.seq n - c.seq n) := by grind
  rw [heq]
  have htri := rat_abs_add (a.seq n - b.seq n) (b.seq n - c.seq n)
  have ha := h1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hb := h2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hsum := invNat_add_self k
  grind

instance instSetoidCSeq : Setoid CSeq where
  r := CSeq.equiv
  iseqv := ⟨CSeq.equiv_refl, CSeq.equiv_symm, CSeq.equiv_trans⟩

def R : Type := Quotient instSetoidCSeq

theorem CSeq.bounded (a : CSeq) : ∃ B : Nat, 0 < B ∧ ∀ n : Nat, (a.seq n).abs ≤ (B : Rat) := by
  obtain ⟨N, hN⟩ := a.cauchy 0
  have hpref : ∀ M : Nat, ∃ B : Nat, ∀ n : Nat, n ≤ M → (a.seq n).abs ≤ (B : Rat) := by
    intro M
    induction M with
    | zero =>
      obtain ⟨B, hB⟩ := rat_nat_bound (a.seq 0)
      exact ⟨B, fun n hn => by cases hn; exact hB⟩
    | succ m ih =>
      obtain ⟨B1, hB1⟩ := ih
      obtain ⟨B2, hB2⟩ := rat_nat_bound (a.seq (m + 1))
      refine ⟨max B1 B2, fun n hn => ?_⟩
      by_cases hnm : n ≤ m
      · exact Rat.le_trans (hB1 n hnm) (rat_natCast_le.mpr (Nat.le_max_left _ _))
      · have heq : n = m + 1 := by omega
        subst heq
        exact Rat.le_trans hB2 (rat_natCast_le.mpr (Nat.le_max_right _ _))
  obtain ⟨B, hB⟩ := hpref N
  refine ⟨B + 1, Nat.succ_pos B, fun n => ?_⟩
  by_cases hn : n ≤ N
  · exact Rat.le_trans (hB n hn) (rat_natCast_le.mpr (Nat.le_succ B))
  · have hge : N ≤ n := by omega
    have hdiff := hN n N hge (Nat.le_refl N)
    have hNle := hB N (Nat.le_refl N)
    have htri : (a.seq n).abs ≤ (a.seq n - a.seq N).abs + (a.seq N).abs := by
      have h1 := rat_abs_add (a.seq n - a.seq N) (a.seq N)
      have heq : (a.seq n - a.seq N) + a.seq N = a.seq n := by grind
      rwa [heq] at h1
    have hB1 : ((B + 1 : Nat) : Rat) = (B : Rat) + 1 := by rw [Rat.natCast_add]; rfl
    rw [invNat_zero] at hdiff
    grind

def CSeq.ofRat (q : Rat) : CSeq where
  seq := fun _ => q
  cauchy := fun k => ⟨0, fun _ _ _ _ => by
    have : q - q = 0 := by grind
    rw [this, rat_abs_zero]; exact invNat_nonneg k⟩

def CSeq.add (a b : CSeq) : CSeq where
  seq := fun n => a.seq n + b.seq n
  cauchy := fun k => by
    obtain ⟨N1, h1⟩ := a.cauchy (2 * k + 1)
    obtain ⟨N2, h2⟩ := b.cauchy (2 * k + 1)
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have heq : (a.seq m + b.seq m) - (a.seq n + b.seq n) =
        (a.seq m - a.seq n) + (b.seq m - b.seq n) := by grind
    rw [heq]
    have htri := rat_abs_add (a.seq m - a.seq n) (b.seq m - b.seq n)
    have ha := h1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
    have hb := h2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
    have hsum := invNat_add_self k
    grind

def CSeq.neg (a : CSeq) : CSeq where
  seq := fun n => -(a.seq n)
  cauchy := fun k => by
    obtain ⟨N, hN⟩ := a.cauchy k
    refine ⟨N, fun m n hm hn => ?_⟩
    have : -a.seq m - -a.seq n = -(a.seq m - a.seq n) := by grind
    rw [this, rat_abs_neg]; exact hN m n hm hn

theorem invNat_mul_bound (M k : Nat) :
    let k' := 2 * M * (k + 1)
    invNat k' * (M : Rat) + (M : Rat) * invNat k' ≤ invNat k := by
  intro k'
  have hle : (2 * M * (k + 1) : Nat) ≤ k' + 1 := by omega
  have hpos1 : (0 : Rat) < ((k' + 1 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos k')
  have hpos2 : (0 : Rat) < ((k + 1 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos k)
  have hcast : (2 : Rat) * (M : Rat) * ((k + 1 : Nat) : Rat) ≤ ((k' + 1 : Nat) : Rat) := by
    have h2' : ((2 * M * (k + 1) : Nat) : Rat) ≤ ((k' + 1 : Nat) : Rat) := rat_natCast_le.mpr hle
    simpa [Rat.natCast_mul] using h2'
  unfold invNat
  rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul]
  have hmul := Rat.mul_le_mul_of_nonneg_left hcast (Rat.le_of_lt (Rat.inv_pos.mpr hpos1))
  rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt hpos1)] at hmul
  have hmul2 := Rat.mul_le_mul_of_nonneg_right hmul (Rat.le_of_lt (Rat.inv_pos.mpr hpos2))
  have hlhs : ((k' + 1 : Nat) : Rat)⁻¹ * (2 * (M : Rat) * ((k + 1 : Nat) : Rat)) *
      ((k + 1 : Nat) : Rat)⁻¹ =
      ((k' + 1 : Nat) : Rat)⁻¹ * (M : Rat) + (M : Rat) * ((k' + 1 : Nat) : Rat)⁻¹ := by
    have hinv := Rat.mul_inv_cancel ((k + 1 : Nat) : Rat) (Rat.ne_of_gt hpos2)
    calc ((k' + 1 : Nat) : Rat)⁻¹ * (2 * (M : Rat) * ((k + 1 : Nat) : Rat)) * ((k + 1 : Nat) : Rat)⁻¹
        = (((k' + 1 : Nat) : Rat)⁻¹ * (2 * (M : Rat))) * (((k + 1 : Nat) : Rat) * ((k + 1 : Nat) : Rat)⁻¹) := by grind
      _ = (((k' + 1 : Nat) : Rat)⁻¹ * (2 * (M : Rat))) * 1 := by rw [hinv]
      _ = ((k' + 1 : Nat) : Rat)⁻¹ * (M : Rat) + (M : Rat) * ((k' + 1 : Nat) : Rat)⁻¹ := by grind
  rw [hlhs, Rat.one_mul] at hmul2
  exact hmul2

def CSeq.mul (a b : CSeq) : CSeq where
  seq := fun n => a.seq n * b.seq n
  cauchy := fun k => by
    obtain ⟨Ba, _, hBa⟩ := a.bounded
    obtain ⟨Bb, _, hBb⟩ := b.bounded
    let M := max Ba Bb
    let k' := 2 * M * (k + 1)
    obtain ⟨N1, h1⟩ := a.cauchy k'
    obtain ⟨N2, h2⟩ := b.cauchy k'
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have heq : a.seq m * b.seq m - a.seq n * b.seq n =
        (a.seq m - a.seq n) * b.seq m + a.seq n * (b.seq m - b.seq n) := by grind
    rw [heq]
    have htri := rat_abs_add ((a.seq m - a.seq n) * b.seq m) (a.seq n * (b.seq m - b.seq n))
    rw [rat_abs_mul, rat_abs_mul] at htri
    have hda := h1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
    have hdb := h2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
    have hBm : (b.seq m).abs ≤ (M : Rat) := Rat.le_trans (hBb m) (rat_natCast_le.mpr (Nat.le_max_right _ _))
    have hAn : (a.seq n).abs ≤ (M : Rat) := Rat.le_trans (hBa n) (rat_natCast_le.mpr (Nat.le_max_left _ _))
    have ht1 : (a.seq m - a.seq n).abs * (b.seq m).abs ≤ invNat k' * (M : Rat) :=
      Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hda (rat_abs_nonneg _))
        (Rat.mul_le_mul_of_nonneg_left hBm (invNat_nonneg k'))
    have ht2 : (a.seq n).abs * (b.seq m - b.seq n).abs ≤ (M : Rat) * invNat k' :=
      Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hAn (rat_abs_nonneg _))
        (Rat.mul_le_mul_of_nonneg_left hdb Rat.natCast_nonneg)
    have hstep := invNat_mul_bound M k
    grind

theorem CSeq.add_equiv {a1 a2 b1 b2 : CSeq} (ha : a1 ≈ a2) (hb : b1 ≈ b2) :
    CSeq.add a1 b1 ≈ CSeq.add a2 b2 := by
  intro k
  obtain ⟨N1, h1⟩ := ha (2 * k + 1)
  obtain ⟨N2, h2⟩ := hb (2 * k + 1)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  change ((a1.seq n + b1.seq n) - (a2.seq n + b2.seq n)).abs ≤ invNat k
  have heq : (a1.seq n + b1.seq n) - (a2.seq n + b2.seq n) =
      (a1.seq n - a2.seq n) + (b1.seq n - b2.seq n) := by grind
  rw [heq]
  have htri := rat_abs_add (a1.seq n - a2.seq n) (b1.seq n - b2.seq n)
  have hha := h1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hhb := h2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hsum := invNat_add_self k
  grind

theorem CSeq.neg_equiv {a1 a2 : CSeq} (ha : a1 ≈ a2) : CSeq.neg a1 ≈ CSeq.neg a2 := by
  intro k; obtain ⟨N, hN⟩ := ha k
  refine ⟨N, fun n hn => ?_⟩
  change (-a1.seq n - -a2.seq n).abs ≤ invNat k
  have : -a1.seq n - -a2.seq n = -(a1.seq n - a2.seq n) := by grind
  rw [this, rat_abs_neg]; exact hN n hn

theorem CSeq.mul_equiv {a1 a2 b1 b2 : CSeq} (ha : a1 ≈ a2) (hb : b1 ≈ b2) :
    CSeq.mul a1 b1 ≈ CSeq.mul a2 b2 := by
  intro k
  obtain ⟨Ba, _, hBa⟩ := a2.bounded
  obtain ⟨Bb, _, hBb⟩ := b1.bounded
  let M := max Ba Bb
  let k' := 2 * M * (k + 1)
  obtain ⟨N1, h1⟩ := ha k'
  obtain ⟨N2, h2⟩ := hb k'
  refine ⟨max N1 N2, fun n hn => ?_⟩
  change (a1.seq n * b1.seq n - a2.seq n * b2.seq n).abs ≤ invNat k
  have heq : a1.seq n * b1.seq n - a2.seq n * b2.seq n =
      (a1.seq n - a2.seq n) * b1.seq n + a2.seq n * (b1.seq n - b2.seq n) := by grind
  rw [heq]
  have htri := rat_abs_add ((a1.seq n - a2.seq n) * b1.seq n) (a2.seq n * (b1.seq n - b2.seq n))
  rw [rat_abs_mul, rat_abs_mul] at htri
  have hda := h1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hdb := h2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hBm : (b1.seq n).abs ≤ (M : Rat) := Rat.le_trans (hBb n) (rat_natCast_le.mpr (Nat.le_max_right _ _))
  have hAn : (a2.seq n).abs ≤ (M : Rat) := Rat.le_trans (hBa n) (rat_natCast_le.mpr (Nat.le_max_left _ _))
  have ht1 : (a1.seq n - a2.seq n).abs * (b1.seq n).abs ≤ invNat k' * (M : Rat) :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hda (rat_abs_nonneg _))
      (Rat.mul_le_mul_of_nonneg_left hBm (invNat_nonneg k'))
  have ht2 : (a2.seq n).abs * (b1.seq n - b2.seq n).abs ≤ (M : Rat) * invNat k' :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hAn (rat_abs_nonneg _))
      (Rat.mul_le_mul_of_nonneg_left hdb Rat.natCast_nonneg)
  have hstep := invNat_mul_bound M k
  grind

def R.ofRat (q : Rat) : R := Quotient.mk instSetoidCSeq (CSeq.ofRat q)
def R.ofInt (z : Int) : R := R.ofRat (z : Rat)
def R.ofNat (n : Nat) : R := R.ofRat (n : Rat)

instance : Zero R := ⟨R.ofRat 0⟩
instance : One R := ⟨R.ofRat 1⟩
instance {n : Nat} : OfNat R n := ⟨R.ofNat n⟩
instance : Add R := ⟨Quotient.lift₂ (fun a b => Quotient.mk _ (CSeq.add a b))
  (fun _ _ _ _ ha hb => Quotient.sound (CSeq.add_equiv ha hb))⟩
instance : Neg R := ⟨Quotient.lift (fun a => Quotient.mk _ (CSeq.neg a))
  (fun _ _ ha => Quotient.sound (CSeq.neg_equiv ha))⟩
instance : Sub R := ⟨fun a b => a + (-b)⟩
instance : Mul R := ⟨Quotient.lift₂ (fun a b => Quotient.mk _ (CSeq.mul a b))
  (fun _ _ _ _ ha hb => Quotient.sound (CSeq.mul_equiv ha hb))⟩

def R.pow (x : R) : Nat → R
  | 0 => 1
  | n + 1 => R.pow x n * x

instance : Pow R Nat := ⟨R.pow⟩

theorem R.add_comm (a b : R) : a + b = b + a := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  apply Quotient.sound; intro k; refine ⟨0, fun n _ => ?_⟩
  change ((a.seq n + b.seq n) - (b.seq n + a.seq n)).abs ≤ invNat k
  have : (a.seq n + b.seq n) - (b.seq n + a.seq n) = 0 := by grind
  rw [this, rat_abs_zero]; exact invNat_nonneg k

theorem R.add_assoc (a b c : R) : (a + b) + c = a + (b + c) := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  apply Quotient.sound; intro k; refine ⟨0, fun n _ => ?_⟩
  change (((a.seq n + b.seq n) + c.seq n) - (a.seq n + (b.seq n + c.seq n))).abs ≤ invNat k
  have : ((a.seq n + b.seq n) + c.seq n) - (a.seq n + (b.seq n + c.seq n)) = 0 := by grind
  rw [this, rat_abs_zero]; exact invNat_nonneg k

theorem R.zero_add (a : R) : 0 + a = a := by
  induction a using Quotient.ind with | _ a =>
  apply Quotient.sound; intro k; refine ⟨0, fun n _ => ?_⟩
  change ((0 + a.seq n) - a.seq n).abs ≤ invNat k
  have : (0 + a.seq n) - a.seq n = 0 := by grind
  rw [this, rat_abs_zero]; exact invNat_nonneg k

theorem R.add_zero (a : R) : a + 0 = a := by rw [R.add_comm, R.zero_add]

theorem R.add_neg_cancel (a : R) : a + (-a) = 0 := by
  induction a using Quotient.ind with | _ a =>
  apply Quotient.sound; intro k; refine ⟨0, fun n _ => ?_⟩
  change ((a.seq n + -a.seq n) - 0).abs ≤ invNat k
  have : (a.seq n + -a.seq n) - 0 = 0 := by grind
  rw [this, rat_abs_zero]; exact invNat_nonneg k

theorem R.neg_add_cancel (a : R) : (-a) + a = 0 := by rw [R.add_comm, R.add_neg_cancel]
theorem R.sub_eq_add_neg (a b : R) : a - b = a + (-b) := rfl
theorem R.sub_self (a : R) : a - a = 0 := R.add_neg_cancel a

theorem R.neg_neg (a : R) : -(-a) = a := by
  induction a using Quotient.ind with | _ a =>
  apply Quotient.sound; intro k; refine ⟨0, fun n _ => ?_⟩
  change (-(-a.seq n) - a.seq n).abs ≤ invNat k
  have : -(-a.seq n) - a.seq n = 0 := by grind
  rw [this, rat_abs_zero]; exact invNat_nonneg k

theorem R.neg_add (a b : R) : -(a + b) = -a + -b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  apply Quotient.sound; intro k; refine ⟨0, fun n _ => ?_⟩
  change (-(a.seq n + b.seq n) - (-a.seq n + -b.seq n)).abs ≤ invNat k
  have : -(a.seq n + b.seq n) - (-a.seq n + -b.seq n) = 0 := by grind
  rw [this, rat_abs_zero]; exact invNat_nonneg k

theorem R.mul_comm (a b : R) : a * b = b * a := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  apply Quotient.sound; intro k; refine ⟨0, fun n _ => ?_⟩
  change (a.seq n * b.seq n - b.seq n * a.seq n).abs ≤ invNat k
  have : a.seq n * b.seq n - b.seq n * a.seq n = 0 := by grind
  rw [this, rat_abs_zero]; exact invNat_nonneg k

theorem R.mul_assoc (a b c : R) : (a * b) * c = a * (b * c) := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  apply Quotient.sound; intro k; refine ⟨0, fun n _ => ?_⟩
  change ((a.seq n * b.seq n) * c.seq n - a.seq n * (b.seq n * c.seq n)).abs ≤ invNat k
  have : (a.seq n * b.seq n) * c.seq n - a.seq n * (b.seq n * c.seq n) = 0 := by grind
  rw [this, rat_abs_zero]; exact invNat_nonneg k

theorem R.one_mul (a : R) : 1 * a = a := by
  induction a using Quotient.ind with | _ a =>
  apply Quotient.sound; intro k; refine ⟨0, fun n _ => ?_⟩
  change (1 * a.seq n - a.seq n).abs ≤ invNat k
  have : 1 * a.seq n - a.seq n = 0 := by grind
  rw [this, rat_abs_zero]; exact invNat_nonneg k

theorem R.mul_one (a : R) : a * 1 = a := by rw [R.mul_comm, R.one_mul]

theorem R.zero_mul (a : R) : 0 * a = 0 := by
  induction a using Quotient.ind with | _ a =>
  apply Quotient.sound; intro k; refine ⟨0, fun n _ => ?_⟩
  change (0 * a.seq n - 0).abs ≤ invNat k
  have : 0 * a.seq n - 0 = 0 := by grind
  rw [this, rat_abs_zero]; exact invNat_nonneg k

theorem R.mul_zero (a : R) : a * 0 = 0 := by rw [R.mul_comm, R.zero_mul]

theorem R.mul_add (a b c : R) : a * (b + c) = a * b + a * c := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  apply Quotient.sound; intro k; refine ⟨0, fun n _ => ?_⟩
  change (a.seq n * (b.seq n + c.seq n) - (a.seq n * b.seq n + a.seq n * c.seq n)).abs ≤ invNat k
  have : a.seq n * (b.seq n + c.seq n) - (a.seq n * b.seq n + a.seq n * c.seq n) = 0 := by grind
  rw [this, rat_abs_zero]; exact invNat_nonneg k

theorem R.add_mul (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [R.mul_comm, R.mul_add, R.mul_comm c a, R.mul_comm c b]

theorem R.neg_mul (a b : R) : (-a) * b = -(a * b) := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  apply Quotient.sound; intro k; refine ⟨0, fun n _ => ?_⟩
  change ((-a.seq n) * b.seq n - -(a.seq n * b.seq n)).abs ≤ invNat k
  have : (-a.seq n) * b.seq n - -(a.seq n * b.seq n) = 0 := by grind
  rw [this, rat_abs_zero]; exact invNat_nonneg k

theorem R.mul_neg (a b : R) : a * (-b) = -(a * b) := by
  rw [R.mul_comm, R.neg_mul, R.mul_comm]

theorem R.sub_mul (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [R.sub_eq_add_neg, R.add_mul, R.neg_mul, R.sub_eq_add_neg]

theorem R.mul_sub (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [R.sub_eq_add_neg, R.mul_add, R.mul_neg, R.sub_eq_add_neg]

theorem R.ofRat_zero : R.ofRat 0 = 0 := rfl
theorem R.ofRat_one : R.ofRat 1 = 1 := rfl
theorem R.ofRat_add (p q : Rat) : R.ofRat (p + q) = R.ofRat p + R.ofRat q := rfl
theorem R.ofRat_neg (p : Rat) : R.ofRat (-p) = -(R.ofRat p) := rfl
theorem R.ofRat_sub (p q : Rat) : R.ofRat (p - q) = R.ofRat p - R.ofRat q := by
  change R.ofRat (p - q) = R.ofRat (p + -q); congr 1; grind
theorem R.ofRat_mul (p q : Rat) : R.ofRat (p * q) = R.ofRat p * R.ofRat q := rfl

theorem R.ofInt_add (a b : Int) : R.ofInt (a + b) = R.ofInt a + R.ofInt b := by
  unfold R.ofInt; rw [Rat.intCast_add, R.ofRat_add]
theorem R.ofInt_mul (a b : Int) : R.ofInt (a * b) = R.ofInt a * R.ofInt b := by
  unfold R.ofInt; rw [Rat.intCast_mul, R.ofRat_mul]
theorem R.ofInt_neg (a : Int) : R.ofInt (-a) = -(R.ofInt a) := by
  unfold R.ofInt; rw [Rat.intCast_neg, R.ofRat_neg]
theorem R.ofInt_sub (a b : Int) : R.ofInt (a - b) = R.ofInt a - R.ofInt b := by
  unfold R.ofInt; rw [Rat.intCast_sub, R.ofRat_sub]

/-! ### Order on `R` -/

def CSeq.le (a b : CSeq) : Prop :=
  ∀ k : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n → a.seq n ≤ b.seq n + invNat k

theorem CSeq.le_congr {a1 a2 b1 b2 : CSeq} (ha : a1 ≈ a2) (hb : b1 ≈ b2) :
    CSeq.le a1 b1 ↔ CSeq.le a2 b2 := by
  have fwd : ∀ {x1 x2 y1 y2 : CSeq}, x1 ≈ x2 → y1 ≈ y2 → CSeq.le x1 y1 → CSeq.le x2 y2 := by
    intro x1 x2 y1 y2 hx hy hxy k
    let k1 := 2 * k + 1
    let k2 := 2 * k1 + 1
    obtain ⟨N1, h1⟩ := hx k2
    obtain ⟨N2, h2⟩ := hy k2
    obtain ⟨N3, h3⟩ := hxy k1
    refine ⟨max N1 (max N2 N3), fun n hn => ?_⟩
    have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
    have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hn
    have hn3 : N3 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hn
    have hha := (rat_abs_le_iff _ _).mp (h1 n hn1)
    have hhb := (rat_abs_le_iff _ _).mp (h2 n hn2)
    have hhc := h3 n hn3
    have hs1 := invNat_add_self k
    have hs2 := invNat_add_self k1
    grind
  exact ⟨fwd ha hb, fwd (CSeq.equiv_symm ha) (CSeq.equiv_symm hb)⟩

def R.le : R → R → Prop :=
  Quotient.lift₂ CSeq.le (fun _ _ _ _ ha hb => propext (CSeq.le_congr ha hb))

instance : LE R := ⟨R.le⟩
instance : LT R := ⟨fun a b => a ≤ b ∧ ¬ b ≤ a⟩

theorem R.le_refl (a : R) : a ≤ a := by
  induction a using Quotient.ind with | _ a =>
  intro k; refine ⟨0, fun n _ => ?_⟩
  have := invNat_nonneg k; grind

theorem R.le_trans {a b c : R} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  intro k
  obtain ⟨N1, h1⟩ := hab (2 * k + 1)
  obtain ⟨N2, h2⟩ := hbc (2 * k + 1)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have ha := h1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hb := h2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hs := invNat_add_self k
  grind

instance : Trans (α := R) LE.le LE.le LE.le := ⟨R.le_trans⟩

theorem R.le_antisymm {a b : R} (hab : a ≤ b) (hba : b ≤ a) : a = b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  apply Quotient.sound; intro k
  obtain ⟨N1, h1⟩ := hab k
  obtain ⟨N2, h2⟩ := hba k
  refine ⟨max N1 N2, fun n hn => ?_⟩
  rw [rat_abs_le_iff]
  have ha := h1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hb := h2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  grind

theorem R.le_total (a b : R) : a ≤ b ∨ b ≤ a := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  by_cases h : CSeq.le a b
  · exact Or.inl h
  · right
    have hneg : ∃ k0 : Nat, ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ b.seq n + invNat k0 < a.seq n := by
      apply Classical.byContradiction; intro hno
      apply h; intro k0
      apply Classical.byContradiction; intro hnoN
      apply hno; refine ⟨k0, fun N => ?_⟩
      apply Classical.byContradiction; intro hno2
      apply hnoN; refine ⟨N, fun n hn => ?_⟩
      apply Classical.byContradiction; intro hnotle
      apply hno2; exact ⟨n, hn, by grind⟩
    obtain ⟨k0, hk0⟩ := hneg
    let k1 := 2 * k0 + 1
    let k2 := 2 * k1 + 1
    obtain ⟨Na, hNa⟩ := a.cauchy k2
    obtain ⟨Nb, hNb⟩ := b.cauchy k2
    obtain ⟨n0, hn0, hstrict⟩ := hk0 (max Na Nb)
    intro k
    refine ⟨max Na Nb, fun n hn => ?_⟩
    have hca := (rat_abs_le_iff _ _).mp (hNa n n0
      (Nat.le_trans (Nat.le_max_left _ _) hn)
      (Nat.le_trans (Nat.le_max_left _ _) hn0))
    have hcb := (rat_abs_le_iff _ _).mp (hNb n n0
      (Nat.le_trans (Nat.le_max_right _ _) hn)
      (Nat.le_trans (Nat.le_max_right _ _) hn0))
    have hs1 := invNat_add_self k0
    have hs2 := invNat_add_self k1
    have hposk := invNat_nonneg k
    grind

theorem R.add_le_add_left {a b : R} (h : a ≤ b) (c : R) : c + a ≤ c + b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  intro k; obtain ⟨N, hN⟩ := h k
  refine ⟨N, fun n hn => ?_⟩
  change c.seq n + a.seq n ≤ c.seq n + b.seq n + invNat k
  have := hN n hn; grind

theorem R.add_le_add {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  calc a + c ≤ b + c := by rw [R.add_comm a c, R.add_comm b c]; exact R.add_le_add_left h1 c
    _ ≤ b + d := R.add_le_add_left h2 b

theorem R.le_iff_sub_nonneg (a b : R) : a ≤ b ↔ 0 ≤ b - a := by
  constructor
  · intro h
    have h1 := R.add_le_add_left h (-a)
    rw [R.neg_add_cancel, R.add_comm (-a) b] at h1
    exact h1
  · intro h
    have h1 := R.add_le_add_left h a
    rw [R.add_zero, R.sub_eq_add_neg, R.add_comm b (-a), ← R.add_assoc, R.add_neg_cancel, R.zero_add] at h1
    exact h1

theorem R.neg_le_neg {a b : R} (h : a ≤ b) : -b ≤ -a := by
  rw [R.le_iff_sub_nonneg] at h ⊢
  have : -a - (-b) = b - a := by
    rw [R.sub_eq_add_neg, R.neg_neg, R.add_comm, ← R.sub_eq_add_neg]
  rw [this]; exact h

theorem R.mul_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  obtain ⟨Ba, _, hBa⟩ := a.bounded
  obtain ⟨Bb, _, hBb⟩ := b.bounded
  let M := max Ba Bb + 1
  intro k
  let k' := 3 * M * (k + 1)
  obtain ⟨N1, h1⟩ := ha k'
  obtain ⟨N2, h2⟩ := hb k'
  refine ⟨max N1 N2, fun n hn => ?_⟩
  change (0 : Rat) ≤ a.seq n * b.seq n + invNat k
  have ha' : -invNat k' ≤ a.seq n := by
    have htmp := h1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    change (0 : Rat) ≤ a.seq n + invNat k' at htmp
    grind
  have hb' : -invNat k' ≤ b.seq n := by
    have htmp := h2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
    change (0 : Rat) ≤ b.seq n + invNat k' at htmp
    grind
  have hprod : 0 ≤ (a.seq n + invNat k') * (b.seq n + invNat k') :=
    Rat.mul_nonneg (by grind) (by grind)
  have hAn : a.seq n ≤ (M : Rat) := by
    have h1' := (rat_abs_le_iff _ _).mp (hBa n)
    have h2' : (Ba : Rat) ≤ (M : Rat) := rat_natCast_le.mpr (by omega)
    grind
  have hBn : b.seq n ≤ (M : Rat) := by
    have h1' := (rat_abs_le_iff _ _).mp (hBb n)
    have h2' : (Bb : Rat) ≤ (M : Rat) := rat_natCast_le.mpr (by omega)
    grind
  have hinv_le1 : invNat k' ≤ (M : Rat) := by
    have hle1 : invNat k' ≤ 1 := by
      have := invNat_le_invNat (Nat.zero_le k')
      rwa [invNat_zero] at this
    have h1M : ((1 : Nat) : Rat) ≤ (M : Rat) := rat_natCast_le.mpr (by omega)
    exact Rat.le_trans hle1 h1M
  have hextra : (a.seq n + b.seq n + invNat k') * invNat k' ≤ (3 * (M : Rat)) * invNat k' := by
    apply Rat.mul_le_mul_of_nonneg_right _ (invNat_nonneg k'); grind
  have hstep : (3 * (M : Rat)) * invNat k' ≤ invNat k := by
    have hle : (3 * M * (k + 1) : Nat) ≤ k' + 1 := by omega
    have hpos1 : (0 : Rat) < ((k' + 1 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos k')
    have hpos2 : (0 : Rat) < ((k + 1 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos k)
    have hcast : (3 : Rat) * (M : Rat) * ((k + 1 : Nat) : Rat) ≤ ((k' + 1 : Nat) : Rat) := by
      have h2' : ((3 * M * (k + 1) : Nat) : Rat) ≤ ((k' + 1 : Nat) : Rat) := rat_natCast_le.mpr hle
      simpa [Rat.natCast_mul] using h2'
    unfold invNat
    rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul]
    have hm1 := Rat.mul_le_mul_of_nonneg_left hcast (Rat.le_of_lt (Rat.inv_pos.mpr hpos1))
    rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt hpos1)] at hm1
    have hm2 := Rat.mul_le_mul_of_nonneg_right hm1 (Rat.le_of_lt (Rat.inv_pos.mpr hpos2))
    have hlhs : ((k' + 1 : Nat) : Rat)⁻¹ * (3 * (M : Rat) * ((k + 1 : Nat) : Rat)) *
        ((k + 1 : Nat) : Rat)⁻¹ = (3 * (M : Rat)) * ((k' + 1 : Nat) : Rat)⁻¹ := by
      have hinv := Rat.mul_inv_cancel ((k + 1 : Nat) : Rat) (Rat.ne_of_gt hpos2)
      calc ((k' + 1 : Nat) : Rat)⁻¹ * (3 * (M : Rat) * ((k + 1 : Nat) : Rat)) * ((k + 1 : Nat) : Rat)⁻¹
          = (3 * (M : Rat) * ((k' + 1 : Nat) : Rat)⁻¹) * (((k + 1 : Nat) : Rat) * ((k + 1 : Nat) : Rat)⁻¹) := by grind
        _ = (3 * (M : Rat) * ((k' + 1 : Nat) : Rat)⁻¹) * 1 := by rw [hinv]
        _ = (3 * (M : Rat)) * ((k' + 1 : Nat) : Rat)⁻¹ := by grind
    rw [hlhs, Rat.one_mul] at hm2
    exact hm2
  have hexp : (a.seq n + invNat k') * (b.seq n + invNat k') =
      a.seq n * b.seq n + (a.seq n + b.seq n + invNat k') * invNat k' := by grind
  grind

theorem R.mul_le_mul_of_nonneg_left {a b c : R} (hab : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  rw [R.le_iff_sub_nonneg] at hab ⊢
  rw [← R.mul_sub]
  exact R.mul_nonneg hc hab

theorem R.mul_le_mul_of_nonneg_right {a b c : R} (hab : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [R.mul_comm a c, R.mul_comm b c]
  exact R.mul_le_mul_of_nonneg_left hab hc

theorem R.sq_nonneg (a : R) : 0 ≤ a * a := by
  rcases R.le_total 0 a with h | h
  · exact R.mul_nonneg h h
  · have hn : 0 ≤ -a := by
      have := R.neg_le_neg h
      have h0 : -(0 : R) = 0 := by
        have := R.add_neg_cancel (0 : R); rw [R.zero_add] at this; exact this
      rwa [h0] at this
    have heq : a * a = (-a) * (-a) := by rw [R.neg_mul, R.mul_neg, R.neg_neg]
    rw [heq]; exact R.mul_nonneg hn hn

theorem R.ofRat_le_iff (p q : Rat) : R.ofRat p ≤ R.ofRat q ↔ p ≤ q := by
  constructor
  · intro h
    by_cases hpq : p ≤ q
    · exact hpq
    · exfalso
      have hpos : 0 < p - q := by grind
      obtain ⟨k, hk⟩ := rat_arch ((p - q) / 2) (rat_div_pos hpos (by decide))
      obtain ⟨N, hN⟩ := h k
      have hle := hN N (Nat.le_refl N)
      change p ≤ q + invNat k at hle
      grind
  · intro h k; refine ⟨0, fun _ _ => ?_⟩
    change p ≤ q + invNat k
    have := invNat_nonneg k; grind

theorem R.ofInt_le_iff (a b : Int) : R.ofInt a ≤ R.ofInt b ↔ a ≤ b := by
  unfold R.ofInt
  rw [R.ofRat_le_iff, rat_intCast_le]

theorem R.ofRat_lt_iff (p q : Rat) : R.ofRat p < R.ofRat q ↔ p < q := by
  change (R.ofRat p ≤ R.ofRat q ∧ ¬ R.ofRat q ≤ R.ofRat p) ↔ p < q
  rw [R.ofRat_le_iff, R.ofRat_le_iff]
  grind

theorem R.lt_of_le_of_lt {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  ⟨R.le_trans h1 h2.1, fun hca => h2.2 (R.le_trans hca h1)⟩

theorem R.lt_of_lt_of_le {a b c : R} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  ⟨R.le_trans h1.1 h2, fun hca => h1.2 (R.le_trans h2 hca)⟩

theorem R.ne_of_lt {a b : R} (h : a < b) : a ≠ b :=
  fun heq => h.2 (heq ▸ R.le_refl a)

theorem R.ne_of_gt {a b : R} (h : b < a) : a ≠ b :=
  (R.ne_of_lt h).symm

theorem R.mul_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  refine ⟨R.mul_nonneg ha.1 hb.1, ?_⟩
  intro hle
  have hzero : a * b = 0 := R.le_antisymm hle (R.mul_nonneg ha.1 hb.1)
  have hpos_rat : ∀ x : R, 0 < x → ∃ k : Nat, R.ofRat (invNat k) ≤ x := by
    intro x hx
    induction x using Quotient.ind with | _ x =>
    have hnot : ¬ CSeq.le x (CSeq.ofRat 0) := hx.2
    have hstr : ∃ k0 : Nat, ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ invNat k0 < x.seq n := by
      apply Classical.byContradiction; intro hno
      apply hnot; intro k0
      apply Classical.byContradiction; intro hnoN
      apply hno; refine ⟨k0, fun N => ?_⟩
      apply Classical.byContradiction; intro hno2
      apply hnoN; refine ⟨N, fun n hn => ?_⟩
      apply Classical.byContradiction; intro hnotle
      apply hno2; refine ⟨n, hn, ?_⟩
      change ¬ x.seq n ≤ 0 + invNat k0 at hnotle; grind
    obtain ⟨k0, hk0⟩ := hstr
    let k1 := 2 * k0 + 1
    obtain ⟨Nx, hNx⟩ := x.cauchy k1
    obtain ⟨n0, hn0, hlt⟩ := hk0 Nx
    refine ⟨k1, fun k => ⟨Nx, fun n hn => ?_⟩⟩
    change invNat k1 ≤ x.seq n + invNat k
    have hc := (rat_abs_le_iff _ _).mp (hNx n n0 hn hn0)
    have hs := invNat_add_self k0
    have hpk := invNat_nonneg k
    grind
  obtain ⟨ka, hka⟩ := hpos_rat a ha
  obtain ⟨kb, hkb⟩ := hpos_rat b hb
  have hprod : R.ofRat (invNat ka * invNat kb) ≤ a * b := by
    rw [R.ofRat_mul]
    calc R.ofRat (invNat ka) * R.ofRat (invNat kb)
        ≤ a * R.ofRat (invNat kb) := R.mul_le_mul_of_nonneg_right hka (by
            rw [← R.ofRat_zero, R.ofRat_le_iff]; exact invNat_nonneg kb)
      _ ≤ a * b := R.mul_le_mul_of_nonneg_left hkb ha.1
  rw [hzero, ← R.ofRat_zero, R.ofRat_le_iff] at hprod
  have hp := Rat.mul_pos (invNat_pos ka) (invNat_pos kb)
  grind

/-! ### Completeness of `R` (Cauchy limit of sequences in `R`) -/

def R.abs_le (x b : R) : Prop := -b ≤ x ∧ x ≤ b

theorem R.rat_approx (x : R) (k : Nat) :
    ∃ q : Rat, R.abs_le (x - R.ofRat q) (R.ofRat (invNat k)) := by
  induction x using Quotient.ind with | _ x =>
  obtain ⟨N, hN⟩ := x.cauchy k
  refine ⟨x.seq N, ?_, ?_⟩
  · change CSeq.le (CSeq.neg (CSeq.ofRat (invNat k))) (CSeq.add x (CSeq.neg (CSeq.ofRat (x.seq N))))
    intro m; refine ⟨N, fun n hn => ?_⟩
    change -invNat k ≤ (x.seq n + -(x.seq N)) + invNat m
    have h1 := (rat_abs_le_iff _ _).mp (hN n N hn (Nat.le_refl N))
    have h2 := invNat_nonneg m
    grind
  · change CSeq.le (CSeq.add x (CSeq.neg (CSeq.ofRat (x.seq N)))) (CSeq.ofRat (invNat k))
    intro m; refine ⟨N, fun n hn => ?_⟩
    change (x.seq n + -(x.seq N)) ≤ invNat k + invNat m
    have h1 := (rat_abs_le_iff _ _).mp (hN n N hn (Nat.le_refl N))
    have h2 := invNat_nonneg m
    grind

def IsCauchyR (u : Nat → R) : Prop :=
  ∀ k : Nat, ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → R.abs_le (u m - u n) (R.ofRat (invNat k))

noncomputable def R.lim (u : Nat → R) (hu : IsCauchyR u) : R :=
  let approx : Nat → Rat := fun n => Classical.choose (R.rat_approx (u n) n)
  have happrox : ∀ n, R.abs_le (u n - R.ofRat (approx n)) (R.ofRat (invNat n)) :=
    fun n => Classical.choose_spec (R.rat_approx (u n) n)
  Quotient.mk instSetoidCSeq {
    seq := approx
    cauchy := fun k => by
      let k1 := 2 * k + 1
      let k2 := 2 * k1 + 1
      obtain ⟨N, hN⟩ := hu k1
      refine ⟨max N k2, fun m n hm hn => ?_⟩
      have hmN : N ≤ m := Nat.le_trans (Nat.le_max_left _ _) hm
      have hnN : N ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
      have hmk : k2 ≤ m := Nat.le_trans (Nat.le_max_right _ _) hm
      have hnk : k2 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
      have h1 := happrox m
      have h2 := happrox n
      have h3 := hN m n hmN hnN
      have hle_m : R.ofRat (invNat m) ≤ R.ofRat (invNat k2) :=
        (R.ofRat_le_iff _ _).mpr (invNat_le_invNat hmk)
      have hle_n : R.ofRat (invNat n) ≤ R.ofRat (invNat k2) :=
        (R.ofRat_le_iff _ _).mpr (invNat_le_invNat hnk)
      rw [rat_abs_le_iff]
      have hid : R.ofRat (approx m - approx n) =
          -(u m - R.ofRat (approx m)) + (u m - u n) + (u n - R.ofRat (approx n)) := by
        rw [R.ofRat_sub, R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg,
            R.sub_eq_add_neg, R.neg_add, R.neg_neg]
        have hstep1 : -u m + R.ofRat (approx m) + (u m + -u n) = R.ofRat (approx m) + -u n := by
          rw [R.add_comm (-u m) (R.ofRat (approx m)), R.add_assoc,
              ← R.add_assoc (-u m) (u m) (-u n), R.neg_add_cancel, R.zero_add]
        rw [hstep1, R.add_assoc, ← R.add_assoc (-u n) (u n) (-R.ofRat (approx n)),
            R.neg_add_cancel, R.zero_add]
      have hsum1 : R.ofRat (invNat k2) + R.ofRat (invNat k2) = R.ofRat (invNat k1) := by
        rw [← R.ofRat_add, invNat_add_self]
      have hsum2 : R.ofRat (invNat k1) + R.ofRat (invNat k1) = R.ofRat (invNat k) := by
        rw [← R.ofRat_add, invNat_add_self]
      constructor
      · rw [← R.ofRat_le_iff, R.ofRat_neg, hid]
        have ha : -R.ofRat (invNat k2) ≤ -(u m - R.ofRat (approx m)) :=
          R.neg_le_neg (R.le_trans h1.2 hle_m)
        have hb : -R.ofRat (invNat k1) ≤ u m - u n := h3.1
        have hc : -R.ofRat (invNat k2) ≤ u n - R.ofRat (approx n) :=
          R.le_trans (R.neg_le_neg hle_n) h2.1
        have htot := R.add_le_add (R.add_le_add ha hb) hc
        have hlhs : -R.ofRat (invNat k2) + -R.ofRat (invNat k1) + -R.ofRat (invNat k2) =
            -R.ofRat (invNat k) := by
          rw [← R.neg_add, ← R.neg_add, R.add_comm (R.ofRat (invNat k2)) (R.ofRat (invNat k1)),
              R.add_assoc, hsum1, hsum2]
        rwa [hlhs] at htot
      · rw [← R.ofRat_le_iff, hid]
        have ha : -(u m - R.ofRat (approx m)) ≤ R.ofRat (invNat k2) := by
          have := R.neg_le_neg (R.le_trans (R.neg_le_neg hle_m) h1.1)
          rwa [R.neg_neg] at this
        have hb : u m - u n ≤ R.ofRat (invNat k1) := h3.2
        have hc : u n - R.ofRat (approx n) ≤ R.ofRat (invNat k2) := R.le_trans h2.2 hle_n
        have htot := R.add_le_add (R.add_le_add ha hb) hc
        have hrhs : R.ofRat (invNat k2) + R.ofRat (invNat k1) + R.ofRat (invNat k2) =
            R.ofRat (invNat k) := by
          rw [R.add_comm (R.ofRat (invNat k2)) (R.ofRat (invNat k1)), R.add_assoc, hsum1, hsum2]
        rwa [hrhs] at htot
  }

theorem R.lim_spec (u : Nat → R) (hu : IsCauchyR u) :
    ∀ k : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n → R.abs_le (u n - R.lim u hu) (R.ofRat (invNat k)) := by
  intro k
  let k1 := 2 * k + 1
  obtain ⟨N, hN⟩ := hu k1
  let approx : Nat → Rat := fun n => Classical.choose (R.rat_approx (u n) n)
  have happrox : ∀ n, R.abs_le (u n - R.ofRat (approx n)) (R.ofRat (invNat n)) :=
    fun n => Classical.choose_spec (R.rat_approx (u n) n)
  refine ⟨max N k1, fun n hn => ?_⟩
  have hnN : N ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hstep : ∀ j : Nat, max N k1 ≤ j →
      R.abs_le (u n - R.ofRat (approx j)) (R.ofRat (invNat k)) := by
    intro j hj
    have hjN : N ≤ j := Nat.le_trans (Nat.le_max_left _ _) hj
    have hjk : k1 ≤ j := Nat.le_trans (Nat.le_max_right _ _) hj
    have h1 := hN n j hnN hjN
    have h2 := happrox j
    have hle : R.ofRat (invNat j) ≤ R.ofRat (invNat k1) :=
      (R.ofRat_le_iff _ _).mpr (invNat_le_invNat hjk)
    have hid : u n - R.ofRat (approx j) = (u n - u j) + (u j - R.ofRat (approx j)) := by
      rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.add_assoc,
          ← R.add_assoc (-u j) (u j) _, R.neg_add_cancel, R.zero_add]
    have hs : R.ofRat (invNat k1) + R.ofRat (invNat k1) = R.ofRat (invNat k) := by
      rw [← R.ofRat_add, invNat_add_self]
    rw [hid]
    constructor
    · have := R.add_le_add h1.1 (R.le_trans (R.neg_le_neg hle) h2.1)
      rwa [← R.neg_add, hs] at this
    · have := R.add_le_add h1.2 (R.le_trans h2.2 hle)
      rwa [hs] at this
  obtain ⟨un_seq, hun_eq⟩ := Quotient.exists_rep (u n)
  rw [← hun_eq] at hstep ⊢
  constructor
  · change CSeq.le (CSeq.neg (CSeq.ofRat (invNat k))) (CSeq.add un_seq (CSeq.neg _))
    intro m
    obtain ⟨M, hM⟩ := un_seq.cauchy (2 * m + 1)
    refine ⟨max (max N k1) M, fun j hj => ?_⟩
    have hj1 : max N k1 ≤ j := Nat.le_trans (Nat.le_max_left _ _) hj
    have hbounds := (hstep j hj1).1
    obtain ⟨J, hJ⟩ := hbounds (2 * m + 1)
    let j0 := max J (max M j)
    have h1 := hJ j0 (Nat.le_max_left _ _)
    change -invNat k ≤ (un_seq.seq j0 + -approx j) + invNat (2 * m + 1) at h1
    have h2 := (rat_abs_le_iff _ _).mp (hM j0 j
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      (Nat.le_trans (Nat.le_max_right _ _) hj))
    have hs := invNat_add_self m
    change -invNat k ≤ (un_seq.seq j + -approx j) + invNat m
    grind
  · change CSeq.le (CSeq.add un_seq (CSeq.neg _)) (CSeq.ofRat (invNat k))
    intro m
    obtain ⟨M, hM⟩ := un_seq.cauchy (2 * m + 1)
    refine ⟨max (max N k1) M, fun j hj => ?_⟩
    have hj1 : max N k1 ≤ j := Nat.le_trans (Nat.le_max_left _ _) hj
    have hbounds := (hstep j hj1).2
    obtain ⟨J, hJ⟩ := hbounds (2 * m + 1)
    let j0 := max J (max M j)
    have h1 := hJ j0 (Nat.le_max_left _ _)
    change (un_seq.seq j0 + -approx j) ≤ invNat k + invNat (2 * m + 1) at h1
    have h2 := (rat_abs_le_iff _ _).mp (hM j0 j
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      (Nat.le_trans (Nat.le_max_right _ _) hj))
    have hs := invNat_add_self m
    change (un_seq.seq j + -approx j) ≤ invNat k + invNat m
    grind

theorem R.le_of_forall_sub_le_invNat {x y : R}
    (hxy : ∀ k : Nat, x - y ≤ R.ofRat (invNat k)) : x ≤ y := by
  induction x using Quotient.ind with | _ x =>
  induction y using Quotient.ind with | _ y =>
  intro k
  obtain ⟨N, hN⟩ := hxy (2 * k + 1) (2 * k + 1)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  change x.seq n + -y.seq n ≤ invNat (2 * k + 1) + invNat (2 * k + 1) at h1
  have hs := invNat_add_self k
  grind

theorem R.lim_unique {u : Nat → R} {L1 L2 : R}
    (h1 : ∀ k, ∃ N, ∀ n, N ≤ n → R.abs_le (u n - L1) (R.ofRat (invNat k)))
    (h2 : ∀ k, ∃ N, ∀ n, N ≤ n → R.abs_le (u n - L2) (R.ofRat (invNat k))) :
    L1 = L2 := by
  apply R.le_antisymm
  · apply R.le_of_forall_sub_le_invNat; intro k
    obtain ⟨N1, hN1⟩ := h1 (2 * k + 1)
    obtain ⟨N2, hN2⟩ := h2 (2 * k + 1)
    let n := max N1 N2
    have ha := (hN1 n (Nat.le_max_left _ _)).1
    have hb := (hN2 n (Nat.le_max_right _ _)).2
    have ha' : L1 - u n ≤ R.ofRat (invNat (2 * k + 1)) := by
      have := R.neg_le_neg ha
      have heq : -(u n - L1) = L1 - u n := by
        rw [R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm, ← R.sub_eq_add_neg]
      rwa [heq, R.neg_neg] at this
    have hid : L1 - L2 = (L1 - u n) + (u n - L2) := by
      rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.add_assoc,
          ← R.add_assoc (-u n) (u n) _, R.neg_add_cancel, R.zero_add]
    have hs : R.ofRat (invNat (2 * k + 1)) + R.ofRat (invNat (2 * k + 1)) = R.ofRat (invNat k) := by
      rw [← R.ofRat_add, invNat_add_self]
    rw [hid, ← hs]
    exact R.add_le_add ha' hb
  · apply R.le_of_forall_sub_le_invNat; intro k
    obtain ⟨N1, hN1⟩ := h1 (2 * k + 1)
    obtain ⟨N2, hN2⟩ := h2 (2 * k + 1)
    let n := max N1 N2
    have ha := (hN2 n (Nat.le_max_right _ _)).1
    have hb := (hN1 n (Nat.le_max_left _ _)).2
    have ha' : L2 - u n ≤ R.ofRat (invNat (2 * k + 1)) := by
      have := R.neg_le_neg ha
      have heq : -(u n - L2) = L2 - u n := by
        rw [R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm, ← R.sub_eq_add_neg]
      rwa [heq, R.neg_neg] at this
    have hid : L2 - L1 = (L2 - u n) + (u n - L1) := by
      rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.add_assoc,
          ← R.add_assoc (-u n) (u n) _, R.neg_add_cancel, R.zero_add]
    have hs : R.ofRat (invNat (2 * k + 1)) + R.ofRat (invNat (2 * k + 1)) = R.ofRat (invNat k) := by
      rw [← R.ofRat_add, invNat_add_self]
    rw [hid, ← hs]
    exact R.add_le_add ha' hb

theorem R.lim_le {u : Nat → R} {L B : R}
    (hu : ∀ k, ∃ N, ∀ n, N ≤ n → R.abs_le (u n - L) (R.ofRat (invNat k)))
    (hb : ∃ M, ∀ n, M ≤ n → u n ≤ B) : L ≤ B := by
  obtain ⟨M, hM⟩ := hb
  apply R.le_of_forall_sub_le_invNat; intro k
  obtain ⟨N, hN⟩ := hu k
  let n := max M N
  have h1 := (hN n (Nat.le_max_right _ _)).1
  have h2 : L - u n ≤ R.ofRat (invNat k) := by
    have := R.neg_le_neg h1
    have heq : -(u n - L) = L - u n := by
      rw [R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm, ← R.sub_eq_add_neg]
    rwa [heq, R.neg_neg] at this
  have h3 : u n - B ≤ 0 := by
    have := R.add_le_add_left (hM n (Nat.le_max_left _ _)) (-B)
    rwa [R.neg_add_cancel, R.add_comm (-B) (u n)] at this
  have hid : L - B = (L - u n) + (u n - B) := by
    rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.add_assoc,
        ← R.add_assoc (-u n) (u n) _, R.neg_add_cancel, R.zero_add]
  rw [hid]
  have := R.add_le_add h2 h3
  rwa [R.add_zero] at this

theorem R.ge_lim {u : Nat → R} {L A : R}
    (hu : ∀ k, ∃ N, ∀ n, N ≤ n → R.abs_le (u n - L) (R.ofRat (invNat k)))
    (ha : ∃ M, ∀ n, M ≤ n → A ≤ u n) : A ≤ L := by
  have hneg : ∀ k, ∃ N, ∀ n, N ≤ n → R.abs_le ((-u n) - (-L)) (R.ofRat (invNat k)) := by
    intro k; obtain ⟨N, hN⟩ := hu k
    refine ⟨N, fun n hn => ?_⟩
    have h := hN n hn
    have heq : (-u n) - (-L) = -(u n - L) := by
      rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg]
    rw [heq]
    exact ⟨R.neg_le_neg h.2, by have := R.neg_le_neg h.1; rwa [R.neg_neg] at this⟩
  obtain ⟨M, hM⟩ := ha
  have h1 := R.lim_le hneg ⟨M, fun n hn => R.neg_le_neg (hM n hn)⟩
  have h2 := R.neg_le_neg h1
  rwa [R.neg_neg, R.neg_neg] at h2

/-! ## Section 3. Complex Numbers `C` and Finite Sums -/

structure C where
  re : R
  im : R

namespace C

def ofR (x : R) : C := ⟨x, 0⟩
def ofRat (q : Rat) : C := ⟨R.ofRat q, 0⟩
def ofInt (z : Int) : C := ⟨R.ofInt z, 0⟩
def I : C := ⟨0, 1⟩

instance : Zero C := ⟨⟨0, 0⟩⟩
instance : One C := ⟨⟨1, 0⟩⟩
instance : Add C := ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩
instance : Neg C := ⟨fun a => ⟨-a.re, -a.im⟩⟩
instance : Sub C := ⟨fun a b => ⟨a.re - b.re, a.im - b.im⟩⟩
instance : Mul C := ⟨fun a b => ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩⟩

def conj (z : C) : C := ⟨z.re, -z.im⟩
def normSq (z : C) : R := z.re * z.re + z.im * z.im

def pow (z : C) : Nat → C
  | 0 => 1
  | n + 1 => pow z n * z

instance : Pow C Nat := ⟨C.pow⟩

theorem ext {a b : C} (hre : a.re = b.re) (him : a.im = b.im) : a = b := by
  cases a; cases b; simp at hre him; subst hre; subst him; rfl

theorem add_comm (a b : C) : a + b = b + a := ext (R.add_comm _ _) (R.add_comm _ _)
theorem add_assoc (a b c : C) : (a + b) + c = a + (b + c) := ext (R.add_assoc _ _ _) (R.add_assoc _ _ _)
theorem zero_add (a : C) : 0 + a = a := ext (R.zero_add _) (R.zero_add _)
theorem add_zero (a : C) : a + 0 = a := ext (R.add_zero _) (R.add_zero _)
theorem add_neg_cancel (a : C) : a + (-a) = 0 := ext (R.add_neg_cancel _) (R.add_neg_cancel _)
theorem sub_eq_add_neg (a b : C) : a - b = a + (-b) := ext rfl rfl

theorem mul_comm (a b : C) : a * b = b * a := by
  apply ext
  · change a.re * b.re - a.im * b.im = b.re * a.re - b.im * a.im
    rw [R.mul_comm a.re b.re, R.mul_comm a.im b.im]
  · change a.re * b.im + a.im * b.re = b.re * a.im + b.im * a.re
    rw [R.mul_comm a.re b.im, R.mul_comm a.im b.re, R.add_comm]

theorem one_mul (a : C) : 1 * a = a := by
  apply ext
  · change 1 * a.re - 0 * a.im = a.re
    rw [R.one_mul, R.zero_mul, R.sub_eq_add_neg]
    have h0 : -(0 : R) = 0 := by have := R.add_neg_cancel (0 : R); rwa [R.zero_add] at this
    rw [h0, R.add_zero]
  · change 1 * a.im + 0 * a.re = a.im
    rw [R.one_mul, R.zero_mul, R.add_zero]

theorem mul_one (a : C) : a * 1 = a := by rw [C.mul_comm, C.one_mul]

theorem zero_mul (a : C) : 0 * a = 0 := by
  apply ext
  · change 0 * a.re - 0 * a.im = 0; rw [R.zero_mul, R.zero_mul, R.sub_self]
  · change 0 * a.im + 0 * a.re = 0; rw [R.zero_mul, R.zero_mul, R.add_zero]

theorem mul_zero (a : C) : a * 0 = 0 := by rw [C.mul_comm, C.zero_mul]

theorem mul_add (a b c : C) : a * (b + c) = a * b + a * c := by
  apply ext
  · change a.re * (b.re + c.re) - a.im * (b.im + c.im) =
      (a.re * b.re - a.im * b.im) + (a.re * c.re - a.im * c.im)
    rw [R.mul_add, R.mul_add, R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add]
    rw [R.add_assoc, ← R.add_assoc (a.re * c.re) (-(a.im * b.im)) _,
        R.add_comm (a.re * c.re) (-(a.im * b.im)), R.add_assoc, R.add_assoc]
  · change a.re * (b.im + c.im) + a.im * (b.re + c.re) =
      (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re)
    rw [R.mul_add, R.mul_add]
    rw [R.add_assoc, ← R.add_assoc (a.re * c.im) (a.im * b.re) _,
        R.add_comm (a.re * c.im) (a.im * b.re), R.add_assoc, R.add_assoc]

theorem add_mul (a b c : C) : (a + b) * c = a * c + b * c := by
  rw [C.mul_comm, C.mul_add, C.mul_comm c a, C.mul_comm c b]

theorem mul_assoc (a b c : C) : (a * b) * c = a * (b * c) := by
  apply ext
  · change (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re) * c.im =
      a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re)
    rw [R.sub_mul, R.add_mul, R.mul_sub, R.mul_add]
    simp only [R.sub_eq_add_neg, R.neg_add, R.mul_assoc]
    rw [R.add_assoc, R.add_assoc]
    congr 1
    rw [R.add_comm (-(a.im * (b.im * c.re))) _, R.add_assoc,
        R.add_comm (-(a.im * (b.re * c.im))) (-(a.im * (b.im * c.re))), ← R.add_assoc]
  · change (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
      a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re - b.im * c.im)
    rw [R.sub_mul, R.add_mul, R.mul_add, R.mul_sub]
    simp only [R.sub_eq_add_neg, R.mul_assoc]
    rw [R.add_assoc, R.add_assoc]
    congr 1
    rw [R.add_comm (-(a.im * (b.im * c.im))) _, R.add_assoc,
        R.add_comm (a.im * (b.re * c.re)) (-(a.im * (b.im * c.im)))]

theorem conj_add (a b : C) : conj (a + b) = conj a + conj b := ext rfl (R.neg_add _ _)

theorem conj_mul (a b : C) : conj (a * b) = conj a * conj b := by
  apply ext
  · change a.re * b.re - a.im * b.im = a.re * b.re - (-a.im) * (-b.im)
    rw [R.neg_mul, R.mul_neg, R.neg_neg]
  · change -(a.re * b.im + a.im * b.re) = a.re * (-b.im) + (-a.im) * b.re
    rw [R.neg_add, R.mul_neg, R.neg_mul]

theorem conj_conj (a : C) : conj (conj a) = a := ext rfl (R.neg_neg _)

theorem conj_ofR (x : R) : conj (ofR x) = ofR x := by
  apply ext; rfl
  change -(0 : R) = 0
  have := R.add_neg_cancel (0 : R); rwa [R.zero_add] at this

theorem mul_conj (z : C) : z * conj z = ofR (normSq z) := by
  apply ext
  · change z.re * z.re - z.im * (-z.im) = z.re * z.re + z.im * z.im
    rw [R.mul_neg, R.sub_eq_add_neg, R.neg_neg]
  · change z.re * (-z.im) + z.im * z.re = 0
    rw [R.mul_neg, R.mul_comm z.im z.re, R.neg_add_cancel]

theorem normSq_nonneg (z : C) : 0 ≤ normSq z := by
  unfold normSq
  have := R.add_le_add (R.sq_nonneg z.re) (R.sq_nonneg z.im)
  rwa [R.add_zero] at this

theorem normSq_conj (z : C) : normSq (conj z) = normSq z := by
  unfold normSq conj; rw [R.neg_mul, R.mul_neg, R.neg_neg]

theorem normSq_mul (a b : C) : normSq (a * b) = normSq a * normSq b := by
  have h1 : ofR (normSq (a * b)) = ofR (normSq a * normSq b) := by
    rw [← mul_conj, conj_mul]
    have hre : (a * b) * (conj a * conj b) = (a * conj a) * (b * conj b) := by
      rw [C.mul_assoc, ← C.mul_assoc b (conj a) (conj b), C.mul_comm b (conj a),
          C.mul_assoc (conj a) b (conj b), ← C.mul_assoc]
    rw [hre, mul_conj, mul_conj]
    apply ext
    · change normSq a * normSq b - 0 * 0 = normSq a * normSq b
      rw [R.zero_mul, R.sub_eq_add_neg]
      have h0 : -(0 : R) = 0 := by have := R.add_neg_cancel (0 : R); rwa [R.zero_add] at this
      rw [h0, R.add_zero]
    · change normSq a * 0 + 0 * normSq b = 0
      rw [R.mul_zero, R.zero_mul, R.add_zero]
  exact congrArg C.re h1

theorem ofR_add (x y : R) : ofR (x + y) = ofR x + ofR y := by
  apply ext; rfl; change 0 = 0 + 0; rw [R.add_zero]

theorem ofR_mul (x y : R) : ofR (x * y) = ofR x * ofR y := by
  apply ext
  · change x * y = x * y - 0 * 0
    rw [R.zero_mul, R.sub_eq_add_neg]
    have h0 : -(0 : R) = 0 := by have := R.add_neg_cancel (0 : R); rwa [R.zero_add] at this
    rw [h0, R.add_zero]
  · change 0 = x * 0 + 0 * y
    rw [R.mul_zero, R.zero_mul, R.add_zero]

theorem ofR_inj {x y : R} (h : ofR x = ofR y) : x = y := congrArg C.re h

end C

/-! ## Section 4. Finite Sums over `R` and `C` -/

def sumR {α : Type} : List α → (α → R) → R
  | [], _ => 0
  | x :: xs, f => f x + sumR xs f

def sumC {α : Type} : List α → (α → C) → C
  | [], _ => 0
  | x :: xs, f => f x + sumC xs f

theorem sumR_nil {α : Type} (f : α → R) : sumR [] f = 0 := rfl
theorem sumR_cons {α : Type} (x : α) (xs : List α) (f : α → R) :
    sumR (x :: xs) f = f x + sumR xs f := rfl

theorem sumR_append {α : Type} (L1 L2 : List α) (f : α → R) :
    sumR (L1 ++ L2) f = sumR L1 f + sumR L2 f := by
  induction L1 with
  | nil => simp [sumR, R.zero_add]
  | cons x xs ih => simp only [List.cons_append, sumR, ih, R.add_assoc]

theorem sumR_add {α : Type} (L : List α) (f g : α → R) :
    sumR L (fun x => f x + g x) = sumR L f + sumR L g := by
  induction L with
  | nil => simp [sumR, R.add_zero]
  | cons x xs ih =>
    simp only [sumR, ih]
    rw [R.add_assoc, ← R.add_assoc (g x) (sumR xs f), R.add_comm (g x) (sumR xs f),
        R.add_assoc, R.add_assoc]

theorem sumR_mul_left {α : Type} (c : R) (L : List α) (f : α → R) :
    sumR L (fun x => c * f x) = c * sumR L f := by
  induction L with
  | nil => simp [sumR, R.mul_zero]
  | cons x xs ih => simp only [sumR, ih, R.mul_add]

theorem sumR_mul_right {α : Type} (c : R) (L : List α) (f : α → R) :
    sumR L (fun x => f x * c) = sumR L f * c := by
  induction L with
  | nil => simp [sumR, R.zero_mul]
  | cons x xs ih => simp only [sumR, ih, R.add_mul]

theorem sumR_nonneg {α : Type} {L : List α} {f : α → R} (h : ∀ x ∈ L, 0 ≤ f x) :
    0 ≤ sumR L f := by
  induction L with
  | nil => exact R.le_refl 0
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    have := R.add_le_add hx hxs
    rwa [R.add_zero] at this

theorem sumR_le {α : Type} {L : List α} {f g : α → R} (h : ∀ x ∈ L, f x ≤ g x) :
    sumR L f ≤ sumR L g := by
  induction L with
  | nil => exact R.le_refl 0
  | cons x xs ih =>
    exact R.add_le_add (h x (List.mem_cons_self ..)) (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

theorem sumR_congr {α : Type} {L : List α} {f g : α → R} (h : ∀ x ∈ L, f x = g x) :
    sumR L f = sumR L g := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumR, h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem sumR_swap {α β : Type} (A : List α) (B : List β) (f : α → β → R) :
    sumR A (fun a => sumR B (fun b => f a b)) = sumR B (fun b => sumR A (fun a => f a b)) := by
  induction A with
  | nil =>
    have h0 : ∀ L : List β, sumR L (fun _ => (0 : R)) = 0 := by
      intro L; induction L with | nil => rfl | cons _ _ ih => simp [sumR, ih, R.zero_add]
    simp [sumR, h0]
  | cons a as ih =>
    simp only [sumR, ih, ← sumR_add]

theorem sumC_re {α : Type} (L : List α) (f : α → C) :
    (sumC L f).re = sumR L (fun x => (f x).re) := by
  induction L with
  | nil => rfl
  | cons x xs ih => change (f x).re + (sumC xs f).re = (f x).re + sumR xs _; rw [ih]

theorem sumC_im {α : Type} (L : List α) (f : α → C) :
    (sumC L f).im = sumR L (fun x => (f x).im) := by
  induction L with
  | nil => rfl
  | cons x xs ih => change (f x).im + (sumC xs f).im = (f x).im + sumR xs _; rw [ih]

theorem sumC_conj {α : Type} (L : List α) (f : α → C) :
    C.conj (sumC L f) = sumC L (fun x => C.conj (f x)) := by
  induction L with
  | nil =>
    apply C.ext; rfl
    change -(0 : R) = 0
    have := R.add_neg_cancel (0 : R); rwa [R.zero_add] at this
  | cons x xs ih => simp only [sumC, C.conj_add, ih]

theorem sumC_mul_left {α : Type} (c : C) (L : List α) (f : α → C) :
    sumC L (fun x => c * f x) = c * sumC L f := by
  induction L with
  | nil => simp [sumC, C.mul_zero]
  | cons x xs ih => simp only [sumC, ih, C.mul_add]

theorem sumC_mul_right {α : Type} (c : C) (L : List α) (f : α → C) :
    sumC L (fun x => f x * c) = sumC L f * c := by
  induction L with
  | nil => simp [sumC, C.zero_mul]
  | cons x xs ih => simp only [sumC, ih, C.add_mul]

theorem sumC_add {α : Type} (L : List α) (f g : α → C) :
    sumC L (fun x => f x + g x) = sumC L f + sumC L g := by
  induction L with
  | nil => simp [sumC, C.add_zero]
  | cons x xs ih =>
    simp only [sumC, ih]
    rw [C.add_assoc, ← C.add_assoc (g x) (sumC xs f), C.add_comm (g x) (sumC xs f),
        C.add_assoc, C.add_assoc]

theorem sumC_congr {α : Type} {L : List α} {f g : α → C} (h : ∀ x ∈ L, f x = g x) :
    sumC L f = sumC L g := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumC, h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem sumC_swap {α β : Type} (A : List α) (B : List β) (f : α → β → C) :
    sumC A (fun a => sumC B (fun b => f a b)) = sumC B (fun b => sumC A (fun a => f a b)) := by
  induction A with
  | nil =>
    have h0 : ∀ L : List β, sumC L (fun _ => (0 : C)) = 0 := by
      intro L; induction L with | nil => rfl | cons _ _ ih => simp [sumC, ih, C.zero_add]
    simp [sumC, h0]
  | cons a as ih =>
    simp only [sumC, ih, ← sumC_add]

/-- Finite Cauchy-Schwarz inequality over `R`. -/
theorem sumR_cauchy {α : Type} (L : List α) (x y : α → R) :
    (sumR L (fun i => x i * y i)) * (sumR L (fun i => x i * y i)) ≤
      sumR L (fun i => x i * x i) * sumR L (fun i => y i * y i) := by
  have h2 : R.ofRat 2 = (1 : R) + 1 := by
    rw [← R.ofRat_one, ← R.ofRat_add]; congr 1; grind
  have hcross : ∀ (a b : R) (Rlist : List α),
      (R.ofRat 2 * a * b) * sumR Rlist (fun i => x i * y i) ≤
        (a * a) * sumR Rlist (fun i => y i * y i) + (b * b) * sumR Rlist (fun i => x i * x i) := by
    intro a b Rlist
    induction Rlist with
    | nil =>
      simp only [sumR, R.mul_zero, R.add_zero]
      exact R.le_refl 0
    | cons i rest ih =>
      simp only [sumR, R.mul_add]
      have hsq : 0 ≤ (a * y i - b * x i) * (a * y i - b * x i) := R.sq_nonneg _
      have hexp : (a * y i - b * x i) * (a * y i - b * x i) =
          (a * a) * (y i * y i) + (b * b) * (x i * x i) - (R.ofRat 2 * a * b) * (x i * y i) := by
        rw [R.sub_mul, R.mul_sub, R.mul_sub, h2]
        simp only [R.sub_eq_add_neg, R.add_mul, R.one_mul, R.neg_add, R.neg_neg]
        have t1 : (a * y i) * (a * y i) = (a * a) * (y i * y i) := by
          rw [R.mul_assoc, ← R.mul_assoc (y i) a (y i), R.mul_comm (y i) a, R.mul_assoc, R.mul_assoc]
        have t2 : (b * x i) * (b * x i) = (b * b) * (x i * x i) := by
          rw [R.mul_assoc, ← R.mul_assoc (x i) b (x i), R.mul_comm (x i) b, R.mul_assoc, R.mul_assoc]
        have t3 : (a * y i) * (b * x i) = (a * b) * (x i * y i) := by
          rw [R.mul_assoc, ← R.mul_assoc (y i) b (x i), R.mul_comm (y i) b,
              R.mul_assoc b (y i) (x i), R.mul_comm (y i) (x i), ← R.mul_assoc]
        have t4 : (b * x i) * (a * y i) = (a * b) * (x i * y i) := by
          rw [R.mul_comm (b * x i) (a * y i), t3]
        rw [t1, t2, t3, t4]
        rw [R.add_assoc, R.add_assoc, R.add_comm (-(a * b * (x i * y i))) _,
            R.add_assoc, ← R.add_assoc (-(a * b * (x i * y i))) ((b * b) * (x i * x i)) _,
            R.add_comm (-(a * b * (x i * y i))) ((b * b) * (x i * x i)),
            R.add_assoc, ← R.add_assoc ((a * a) * (y i * y i))]
      have hterm : (R.ofRat 2 * a * b) * (x i * y i) ≤
          (a * a) * (y i * y i) + (b * b) * (x i * x i) := by
        rw [hexp] at hsq
        exact (R.le_iff_sub_nonneg _ _).mpr hsq
      have htot := R.add_le_add hterm ih
      have hre : ((a * a) * (y i * y i) + (b * b) * (x i * x i)) +
          ((a * a) * sumR rest (fun i => y i * y i) + (b * b) * sumR rest (fun i => x i * x i)) =
          ((a * a) * (y i * y i) + (a * a) * sumR rest (fun i => y i * y i)) +
          ((b * b) * (x i * x i) + (b * b) * sumR rest (fun i => x i * x i)) := by
        rw [R.add_assoc, ← R.add_assoc ((b * b) * (x i * x i)) ((a * a) * _) _,
            R.add_comm ((b * b) * (x i * x i)) ((a * a) * _), R.add_assoc, R.add_assoc]
      rwa [hre] at htot
  induction L with
  | nil => simp [sumR, R.mul_zero]; exact R.le_refl 0
  | cons i rest ih =>
    simp only [sumR]
    have hc := hcross (x i) (y i) rest
    let S := sumR rest (fun j => x j * y j)
    let X := sumR rest (fun j => x j * x j)
    let Y := sumR rest (fun j => y j * y j)
    change (x i * y i + S) * (x i * y i + S) ≤ (x i * x i + X) * (y i * y i + Y)
    have hlhs : (x i * y i + S) * (x i * y i + S) =
        (x i * x i) * (y i * y i) + (R.ofRat 2 * x i * y i) * S + S * S := by
      rw [R.add_mul, R.mul_add, R.mul_add, h2]
      simp only [R.add_mul, R.one_mul]
      have t1 : (x i * y i) * (x i * y i) = (x i * x i) * (y i * y i) := by
        rw [R.mul_assoc, ← R.mul_assoc (y i) (x i) (y i), R.mul_comm (y i) (x i),
            R.mul_assoc, R.mul_assoc]
      have t2 : S * (x i * y i) = (x i * y i) * S := R.mul_comm _ _
      rw [t1, t2, R.add_assoc, R.add_assoc, ← R.add_assoc ((x i * y i) * S) ((x i * y i) * S)]
    have hrhs : (x i * x i + X) * (y i * y i + Y) =
        (x i * x i) * (y i * y i) + ((x i * x i) * Y + (y i * y i) * X) + X * Y := by
      rw [R.add_mul, R.mul_add, R.mul_add, R.mul_comm X (y i * y i)]
      rw [R.add_assoc, R.add_assoc, ← R.add_assoc ((x i * x i) * Y) ((y i * y i) * X)]
    rw [hlhs, hrhs]
    exact R.add_le_add (R.add_le_add (R.le_refl _) hc) ih

end AllOrderLasserre
