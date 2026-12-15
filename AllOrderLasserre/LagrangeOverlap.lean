module
public import AllOrderLasserre.RealTrig
public import AllOrderLasserre.TrigRoot
public import AllOrderLasserre.PrimRoot
public import AllOrderLasserre.PrimeField
public import AllOrderLasserre.FrequencyDomination
public import AllOrderLasserre.LasserreModel

/-!
# Lagrange-Phase Extraction, Division-Free Gram Overlap, and Slice Parseval Gain

Part 1 of the unconditional all-order Lasserre / SoS linear barrier:
1. Finite products `prodR`, `prodC`, `prodRat` and exact rational AM-GM inequalities over `R` and `C`
   (zero square roots!).
2. Sharpened Fourier witness `f_v = t (1 + ε ∑_{j<r} 2 Re(ζ_j χ_{ω_j}(v)))` with `ε = 1/(6r)`,
   `f_v ∈ [1/3, 4/3]`, `E[f_v] = 3/4`, `f_v(1 - p f_v) ∈ [1/4, 4/3]` for `p ≤ 3/16`,
   and exact moment rationality via `domMeasure_char_rat`.
3. Division-free Gram overlap identity `Q = ∑_H p^{-|H|} E[∏_{h ∈ H} f_h(1 - p f_h) G_H^2]`
   and fixed-overlap energy bound `∑_{|H|=s} E[G_H^2] ≤ (4p)^s Q`.
4. Exact rational Lagrange interpolation on `t_k = 1/2 + k/(2r)` with closed-form `k!(r-k)!`
   denominator bound `L_sq(r)` + 4th-root phase extraction yielding:
   - `extract_T_bound`: `E_ω ∑_{h ∈ V^s} |T_{s,m}(h; ω)|^2 ≤ s! (4p)^s L_sq(r) (6r)^{2m} Q`
   - `extract_T_bound_kernel`: dominated shift-kernel bound with factor `2 A_r`
   - `gain_one_fixed_coord`: slice Parseval gain saving one factor of `p`!

Zero `sorry`, zero custom axioms, zero Mathlib.
-/

@[expose] public section

namespace AllOrderLasserre

/-! ## Section 1. Finite Products, Cauchy–Schwarz, and Square-Root-Free AM-GM -/

theorem R_neg_zero : -(0 : R) = 0 := by
  have := R.add_neg_cancel (0 : R); rwa [R.zero_add] at this

theorem R_le_of_lt {a b : R} (h : a < b) : a ≤ b := h.1

theorem R_not_le_iff_lt (a b : R) : ¬ (a ≤ b) ↔ b < a :=
  ⟨fun h => ⟨(R.le_total a b).resolve_left h, h⟩, fun h => h.2⟩

theorem R_add_le_add_right {a b : R} (h : a ≤ b) (c : R) : a + c ≤ b + c :=
  R.add_le_add h (R.le_refl c)

theorem R_add_le_add_left {a b : R} (h : a ≤ b) (c : R) : c + a ≤ c + b :=
  R.add_le_add (R.le_refl c) h

theorem R_add_lt_add_right {a b : R} (h : a < b) (c : R) : a + c < b + c := by
  refine ⟨R_add_le_add_right h.1 c, fun hle => h.2 ?_⟩
  have h1 := R_add_le_add_right hle (-c)
  rwa [R.add_assoc, R.add_assoc, R.add_neg_cancel, R.add_zero, R.add_zero] at h1

theorem R_add_lt_add_left {a b : R} (h : a < b) (c : R) : c + a < c + b := by
  rw [R.add_comm c a, R.add_comm c b]; exact R_add_lt_add_right h c

theorem R_mul_lt_mul_of_pos_left {a b c : R} (hab : a < b) (hc : 0 < c) : c * a < c * b := by
  have hpos : 0 < b - a := by
    have := R_add_lt_add_right hab (-a)
    rwa [R.add_neg_cancel] at this
  have hm := R.mul_pos hc hpos
  rw [R.mul_sub] at hm
  have := R_add_lt_add_right hm (c * a)
  rwa [R.zero_add, R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero] at this

theorem R_zero_lt_one : (0 : R) < 1 := (R.ofRat_lt_iff 0 1).mpr (by grind)

theorem R_ofRat_one : R.ofRat 1 = 1 := rfl

theorem R_ofRat_zero : R.ofRat 0 = 0 := rfl

theorem rat_pos_of_nat {k : Nat} (h : 0 < k) : (0 : Rat) < (k : Rat) := by
  change ((0 : Nat) : Rat) < (k : Rat); exact Rat.natCast_lt_natCast.mpr h

theorem rat_nonneg_nat (k : Nat) : (0 : Rat) ≤ (k : Rat) := by
  change ((0 : Nat) : Rat) ≤ (k : Rat); exact Rat.natCast_le_natCast.mpr (Nat.zero_le k)

theorem sumC_cons {α : Type} (x : α) (xs : List α) (f : α → C) :
    sumC (x :: xs) f = f x + sumC xs f := rfl

theorem C_mul_four_comm (a b c d : C) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [C.mul_assoc a b (c * d), ← C.mul_assoc b c d, C.mul_comm b c,
      C.mul_assoc c b d, ← C.mul_assoc a c (b * d)]

def prodR {α : Type} : List α → (α → R) → R
  | [], _ => 1
  | x :: xs, f => f x * prodR xs f

def prodC {α : Type} : List α → (α → C) → C
  | [], _ => 1
  | x :: xs, f => f x * prodC xs f

def prodRat {α : Type} : List α → (α → Rat) → Rat
  | [], _ => 1
  | x :: xs, f => f x * prodRat xs f

theorem prodR_nil {α : Type} (f : α → R) : prodR [] f = 1 := rfl
theorem prodR_cons {α : Type} (x : α) (xs : List α) (f : α → R) :
    prodR (x :: xs) f = f x * prodR xs f := rfl

theorem prodR_append {α : Type} (L1 L2 : List α) (f : α → R) :
    prodR (L1 ++ L2) f = prodR L1 f * prodR L2 f := by
  induction L1 with
  | nil => simp [prodR, R.one_mul]
  | cons x xs ih => simp only [List.cons_append, prodR, ih, R.mul_assoc]

theorem prodR_congr {α : Type} {L : List α} {f g : α → R} (h : ∀ x ∈ L, f x = g x) :
    prodR L f = prodR L g := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [prodR, h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem prodR_mul {α : Type} (L : List α) (f g : α → R) :
    prodR L (fun x => f x * g x) = prodR L f * prodR L g := by
  induction L with
  | nil => simp [prodR, R.one_mul]
  | cons x xs ih =>
    simp only [prodR, ih]
    rw [R.mul_assoc, ← R.mul_assoc (g x), R.mul_comm (g x) (prodR xs f),
        R.mul_assoc (prodR xs f), ← R.mul_assoc]

theorem prodR_const {α : Type} (L : List α) (c : R) :
    prodR L (fun _ => c) = R.pow c L.length := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [prodR, List.length_cons, ih]
    change c * R.pow c xs.length = R.pow c xs.length * c
    exact R.mul_comm _ _

theorem prodR_nonneg {α : Type} {L : List α} {f : α → R} (h : ∀ x ∈ L, 0 ≤ f x) :
    0 ≤ prodR L f := by
  induction L with
  | nil => exact R_le_of_lt R_zero_lt_one
  | cons x xs ih =>
    exact R.mul_nonneg (h x (List.mem_cons_self ..)) (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

theorem prodR_le {α : Type} {L : List α} {f g : α → R}
    (hf : ∀ x ∈ L, 0 ≤ f x) (hle : ∀ x ∈ L, f x ≤ g x) :
    prodR L f ≤ prodR L g := by
  induction L with
  | nil => exact R.le_refl _
  | cons x xs ih =>
    simp only [prodR]
    have hfx := hf x (List.mem_cons_self ..)
    have hgx := R.le_trans hfx (hle x (List.mem_cons_self ..))
    have h1 := R.mul_le_mul_of_nonneg_right (hle x (List.mem_cons_self ..))
      (prodR_nonneg (fun y hy => hf y (List.mem_cons_of_mem x hy)))
    have h2 := R.mul_le_mul_of_nonneg_left
      (ih (fun y hy => hf y (List.mem_cons_of_mem x hy)) (fun y hy => hle y (List.mem_cons_of_mem x hy))) hgx
    exact R.le_trans h1 h2

theorem prodR_ofRat {α : Type} (L : List α) (f : α → Rat) :
    prodR L (fun x => R.ofRat (f x)) = R.ofRat (prodRat L f) := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [prodR, prodRat, ih, R.ofRat_mul]

theorem prodC_nil {α : Type} (f : α → C) : prodC [] f = 1 := rfl
theorem prodC_cons {α : Type} (x : α) (xs : List α) (f : α → C) :
    prodC (x :: xs) f = f x * prodC xs f := rfl

theorem prodC_append {α : Type} (L1 L2 : List α) (f : α → C) :
    prodC (L1 ++ L2) f = prodC L1 f * prodC L2 f := by
  induction L1 with
  | nil => simp [prodC, C.one_mul]
  | cons x xs ih => simp only [List.cons_append, prodC, ih, C.mul_assoc]

theorem prodC_congr {α : Type} {L : List α} {f g : α → C} (h : ∀ x ∈ L, f x = g x) :
    prodC L f = prodC L g := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [prodC, h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem prodC_mul {α : Type} (L : List α) (f g : α → C) :
    prodC L (fun x => f x * g x) = prodC L f * prodC L g := by
  induction L with
  | nil => simp [prodC, C.one_mul]
  | cons x xs ih =>
    simp only [prodC, ih]
    rw [C.mul_assoc, ← C.mul_assoc (g x), C.mul_comm (g x) (prodC xs f),
        C.mul_assoc (prodC xs f), ← C.mul_assoc]

theorem prodC_ofR {α : Type} (L : List α) (f : α → R) :
    prodC L (fun x => C.ofR (f x)) = C.ofR (prodR L f) := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [prodC, prodR, ih, C.ofR_mul]

theorem prodC_normSq {α : Type} (L : List α) (f : α → C) :
    (prodC L f).normSq = prodR L (fun x => (f x).normSq) := by
  induction L with
  | nil =>
    change (1 : R) * 1 + 0 * 0 = 1
    rw [R.one_mul, R.zero_mul, R.add_zero]
  | cons x xs ih =>
    simp only [prodC, prodR, C.normSq_mul, ih]

theorem prodC_conj {α : Type} (L : List α) (f : α → C) :
    (prodC L f).conj = prodC L (fun x => (f x).conj) := by
  induction L with
  | nil => exact C.conj_ofR 1
  | cons x xs ih => simp only [prodC, C.conj_mul, ih]

theorem prodR_perm_insert {α : Type} (a : α) (L1 L2 : List α) (f : α → R) :
    prodR (L1 ++ a :: L2) f = f a * prodR (L1 ++ L2) f := by
  rw [prodR_append, prodR_cons, prodR_append, ← R.mul_assoc, R.mul_comm (prodR L1 f) (f a), R.mul_assoc]

theorem prodR_eq_of_perm {α : Type} [DecidableEq α] :
    ∀ (L1 L2 : List α) (f : α → R), L1.Nodup → L2.Nodup → (∀ x, x ∈ L1 ↔ x ∈ L2) →
      prodR L1 f = prodR L2 f := by
  intro L1; induction L1 with
  | nil =>
    intro L2 f _ _ h
    cases L2 with
    | nil => rfl
    | cons y _ => exact absurd ((h y).mpr (List.mem_cons_self ..)) (List.not_mem_nil)
  | cons x xs ih =>
    intro L2 f hnd1 hnd2 hmem
    rw [List.nodup_cons] at hnd1
    have hx2 : x ∈ L2 := (hmem x).mp (List.mem_cons_self ..)
    obtain ⟨A, B, rfl⟩ := List.append_of_mem hx2
    rw [prodR_cons, prodR_perm_insert]
    congr 1
    have hndAB : (A ++ B).Nodup := by
      have h1 := List.nodup_append.mp hnd2
      rw [List.nodup_cons] at h1
      rw [List.nodup_append]
      exact ⟨h1.1, h1.2.1.2, fun a ha b hb => h1.2.2 a ha b (List.mem_cons_of_mem x hb)⟩
    have hx_not_AB : x ∉ A ++ B := by
      have h1 := List.nodup_append.mp hnd2
      rw [List.nodup_cons] at h1
      intro h; rcases List.mem_append.mp h with hA | hB
      · exact h1.2.2 x hA x (List.mem_cons_self ..) rfl
      · exact h1.2.1.1 hB
    apply ih (A ++ B) f hnd1.2 hndAB
    intro z
    have hz := hmem z
    simp only [List.mem_cons, List.mem_append] at hz ⊢
    constructor
    · intro hzs
      have hne : z ≠ x := fun h => hnd1.1 (h ▸ hzs)
      rcases hz.mp (Or.inr hzs) with hA | rfl | hB
      · exact Or.inl hA
      · exact absurd rfl hne
      · exact Or.inr hB
    · intro hAB
      have hne : z ≠ x := fun h => hx_not_AB (by rw [← h]; exact List.mem_append.mpr hAB)
      have hin : z ∈ A ∨ z = x ∨ z ∈ B := by rcases hAB with hA | hB; exact Or.inl hA; exact Or.inr (Or.inr hB)
      rcases hz.mpr hin with rfl | hzs
      · exact absurd rfl hne
      · exact hzs

/-- **Exact Rational-Scaling AM-GM over `R`**:
    If `0 ≤ α`, `0 ≤ αinv`, and `α * αinv = 1`, then for all `a b : R`,
    `2 * (a * b) ≤ α * (a * a) + αinv * (b * b)` and `-(2 * (a * b)) ≤ α * (a * a) + αinv * (b * b)`. -/
theorem R_two_mul_le_amgm {α αinv : R} (hαinv : 0 ≤ αinv) (hinv : α * αinv = 1) (a b : R) :
    (a * b) + (a * b) ≤ α * (a * a) + αinv * (b * b) := by
  have hsq : 0 ≤ αinv * ((α * a - b) * (α * a - b)) :=
    R.mul_nonneg hαinv (R.sq_nonneg (α * a - b))
  have hexp : αinv * ((α * a - b) * (α * a - b)) =
      (α * (a * a) + αinv * (b * b)) - ((a * b) + (a * b)) := by
    have h1 : (α * a - b) * (α * a - b) =
        (α * a) * (α * a) - ((α * a) * b + (α * a) * b) + b * b := by
      rw [R.sub_mul, R.mul_sub, R.mul_sub, R.mul_comm b (α * a)]
      simp only [R.sub_eq_add_neg, R.neg_add, R.neg_neg]
      rw [R.add_assoc, R.add_assoc, R.add_assoc]
    rw [h1, R.mul_add, R.mul_sub, R.mul_add]
    have ht1 : αinv * ((α * a) * (α * a)) = α * (a * a) := by
      have : αinv * ((α * a) * (α * a)) = (α * αinv) * (α * (a * a)) := by
        rw [R.mul_comm α αinv, R.mul_assoc, R.mul_assoc]
        congr 1; congr 1
        rw [← R.mul_assoc, R.mul_comm a α, R.mul_assoc]
      rw [this, hinv, R.one_mul]
    have ht2 : αinv * ((α * a) * b) = a * b := by
      have : αinv * ((α * a) * b) = (α * αinv) * (a * b) := by
        rw [R.mul_comm α αinv, R.mul_assoc, R.mul_assoc]
      rw [this, hinv, R.one_mul]
    rw [ht1, ht2]
    simp only [R.sub_eq_add_neg]
    rw [R.add_assoc, R.add_comm (-(a * b + a * b)) (αinv * (b * b)), ← R.add_assoc]
  rw [hexp] at hsq
  have := R_add_le_add_right hsq ((a * b) + (a * b))
  rw [R.zero_add, R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero] at this
  exact this

theorem R_neg_two_mul_le_amgm {α αinv : R} (hαinv : 0 ≤ αinv) (hinv : α * αinv = 1) (a b : R) :
    -((a * b) + (a * b)) ≤ α * (a * a) + αinv * (b * b) := by
  have h := R_two_mul_le_amgm hαinv hinv a (-b)
  have hbb : (-b) * (-b) = b * b := by rw [R.neg_mul, R.mul_neg, R.neg_neg]
  rw [R.mul_neg a b, hbb] at h
  have hneg : -(a * b) + -(a * b) = -((a * b) + (a * b)) := (R.neg_add _ _).symm
  rwa [hneg] at h

/-- **Exact Rational-Scaling AM-GM over `C`**:
    For `α, αinv ≥ 0` with `α * αinv = 1` and ANY `a b : C`:
    `± 2 * (a * b).re ≤ α * a.normSq + αinv * b.normSq`. -/
theorem C_two_re_mul_le_amgm {α αinv : R} (hαinv : 0 ≤ αinv) (hinv : α * αinv = 1) (a b : C) :
    ((a * b).re + (a * b).re) ≤ α * a.normSq + αinv * b.normSq ∧
    -((a * b).re + (a * b).re) ≤ α * a.normSq + αinv * b.normSq := by
  have h1 := R_two_mul_le_amgm hαinv hinv a.re b.re
  have h2 := R_neg_two_mul_le_amgm hαinv hinv a.im b.im
  have h3 := R_neg_two_mul_le_amgm hαinv hinv a.re b.re
  have h4 := R_two_mul_le_amgm hαinv hinv a.im b.im
  have hrhs : α * a.normSq + αinv * b.normSq =
      (α * (a.re * a.re) + αinv * (b.re * b.re)) + (α * (a.im * a.im) + αinv * (b.im * b.im)) := by
    unfold C.normSq; rw [R.mul_add, R.mul_add]
    rw [R.add_assoc, ← R.add_assoc (α * (a.im * a.im)) (αinv * (b.re * b.re)),
        R.add_comm (α * (a.im * a.im)) (αinv * (b.re * b.re)), R.add_assoc, ← R.add_assoc]
  rw [hrhs]
  constructor
  · have hsum := R.add_le_add h1 h2
    have hlhs : (a * b).re + (a * b).re = (a.re * b.re + a.re * b.re) + -(a.im * b.im + a.im * b.im) := by
      change (a.re * b.re - a.im * b.im) + (a.re * b.re - a.im * b.im) = _
      simp only [R.sub_eq_add_neg, R.neg_add]
      rw [R.add_assoc, ← R.add_assoc (-(a.im * b.im)) (a.re * b.re),
          R.add_comm (-(a.im * b.im)) (a.re * b.re), R.add_assoc, ← R.add_assoc]
    rwa [hlhs]
  · have hsum := R.add_le_add h3 h4
    have hlhs : -((a * b).re + (a * b).re) = -(a.re * b.re + a.re * b.re) + (a.im * b.im + a.im * b.im) := by
      change -((a.re * b.re - a.im * b.im) + (a.re * b.re - a.im * b.im)) = _
      simp only [R.sub_eq_add_neg, R.neg_add, R.neg_neg]
      rw [R.add_assoc, ← R.add_assoc (a.im * b.im) (-(a.re * b.re)),
          R.add_comm (a.im * b.im) (-(a.re * b.re)), R.add_assoc, ← R.add_assoc]
    rwa [hlhs]

/-- Real Cauchy–Schwarz on finite lists: `(sumR L (fun x => a x * b x))^2 ≤ (sumR L (a^2)) * (sumR L (b^2))`. -/
theorem sumR_cauchy_schwarz {α : Type} (L : List α) (a b : α → R) :
    sumR L (fun x => a x * b x) * sumR L (fun x => a x * b x) ≤
      sumR L (fun x => a x * a x) * sumR L (fun x => b x * b x) := by
  -- Lagrange's identity: `(∑ a^2)(∑ b^2) - (∑ ab)^2 = (1/2) ∑_{x,y} (a_x b_y - a_y b_x)^2 ≥ 0`!
  have hlag : (sumR L (fun x => a x * a x) * sumR L (fun x => b x * b x) -
      sumR L (fun x => a x * b x) * sumR L (fun x => a x * b x)) +
      (sumR L (fun x => a x * a x) * sumR L (fun x => b x * b x) -
      sumR L (fun x => a x * b x) * sumR L (fun x => a x * b x)) =
      sumR L (fun x => sumR L (fun y => (a x * b y - a y * b x) * (a x * b y - a y * b x))) := by
    have hexp : ∀ x y, (a x * b y - a y * b x) * (a x * b y - a y * b x) =
        ((a x * a x) * (b y * b y) + (a y * a y) * (b x * b x)) +
        (-((a x * b x) * (a y * b y)) + -((a x * b x) * (a y * b y))) := by
      intro x y
      rw [R.sub_mul, R.mul_sub, R.mul_sub]
      simp only [R.sub_eq_add_neg]
      have ht1 : (a x * b y) * (a x * b y) = (a x * a x) * (b y * b y) := by
        rw [R.mul_assoc, ← R.mul_assoc (b y) (a x) (b y), R.mul_comm (b y) (a x),
            R.mul_assoc (a x) (b y) (b y), ← R.mul_assoc]
      have ht2 : (a y * b x) * (a y * b x) = (a y * a y) * (b x * b x) := by
        rw [R.mul_assoc, ← R.mul_assoc (b x) (a y) (b x), R.mul_comm (b x) (a y),
            R.mul_assoc (a y) (b x) (b x), ← R.mul_assoc]
      have ht3 : (a x * b y) * (a y * b x) = (a x * b x) * (a y * b y) := by
        rw [R.mul_assoc, ← R.mul_assoc (b y) (a y) (b x), R.mul_comm (b y) (a y),
            R.mul_assoc (a y) (b y) (b x), R.mul_comm (b y) (b x),
            ← R.mul_assoc (a y) (b x) (b y), R.mul_comm (a y) (b x),
            R.mul_assoc (b x) (a y) (b y), ← R.mul_assoc (a x) (b x) (a y * b y)]
      have ht4 : (a y * b x) * (a x * b y) = (a x * b x) * (a y * b y) := by
        rw [R.mul_comm, ht3]
      rw [ht1, ht2, ht3, ht4]
      simp only [R.neg_add, R.neg_neg]
      rw [R.add_assoc, R.add_assoc, R.add_comm (-(a x * b x * (a y * b y))) (a y * a y * (b x * b x)),
          ← R.add_assoc, R.add_assoc (a x * a x * (b y * b y)) (-(a x * b x * (a y * b y))) _,
          R.add_comm (-(a x * b x * (a y * b y))) (a y * a y * (b x * b x) + -(a x * b x * (a y * b y))),
          ← R.add_assoc, R.add_assoc, R.add_assoc]
    rw [sumR_congr (fun x _ => sumR_congr (fun y _ => hexp x y))]
    simp only [sumR_add]
    have hprod : ∀ (f g : α → R),
        sumR L (fun x => sumR L (fun y => f x * g y)) = sumR L f * sumR L g := by
      intro f g
      rw [← sumR_mul_right]
      exact sumR_congr (fun x _ => sumR_mul_left (f x) L g)
    have hneg : ∀ (M : List α) (f : α → R), sumR M (fun x => -(f x)) = -(sumR M f) := by
      intro M f; induction M with
      | nil => exact R_neg_zero.symm
      | cons _ _ ih => simp only [sumR, ih, R.neg_add]
    have hA : sumR L (fun x => sumR L (fun y => (a x * a x) * (b y * b y))) =
        sumR L (fun x => a x * a x) * sumR L (fun x => b x * b x) := hprod _ _
    have hB : sumR L (fun x => sumR L (fun y => (a y * a y) * (b x * b x))) =
        sumR L (fun x => a x * a x) * sumR L (fun x => b x * b x) := by
      rw [sumR_swap]; exact hprod _ _
    have hC : sumR L (fun x => sumR L (fun y => -((a x * b x) * (a y * b y)))) =
        -(sumR L (fun x => a x * b x) * sumR L (fun x => a x * b x)) := by
      rw [sumR_congr (fun x _ => hneg L (fun y => (a x * b x) * (a y * b y))), hneg L, hprod]
    rw [hA, hB, hC]
    simp only [R.sub_eq_add_neg]
    rw [R.add_assoc, ← R.add_assoc (-(sumR L (fun x => a x * b x) * sumR L (fun x => a x * b x)))
          (sumR L (fun x => a x * a x) * sumR L (fun x => b x * b x)),
        R.add_comm (-(sumR L (fun x => a x * b x) * sumR L (fun x => a x * b x)))
          (sumR L (fun x => a x * a x) * sumR L (fun x => b x * b x)),
        R.add_assoc, ← R.add_assoc]
  have hnn : 0 ≤ sumR L (fun x => sumR L (fun y => (a x * b y - a y * b x) * (a x * b y - a y * b x))) :=
    sumR_nonneg (fun x _ => sumR_nonneg (fun y _ => R.sq_nonneg _))
  rw [← hlag] at hnn
  let d := sumR L (fun x => a x * a x) * sumR L (fun x => b x * b x) -
           sumR L (fun x => a x * b x) * sumR L (fun x => a x * b x)
  have hd_nn : 0 ≤ d := by
    have h2 : d + d = R.ofRat 2 * d := by
      have : (2 : Rat) = 1 + 1 := by grind
      rw [this, R.ofRat_add, R.add_mul, R_ofRat_one, R.one_mul]
    have hnn' : 0 ≤ d + d := hnn
    rw [h2] at hnn'
    have hhalf_nn : (0 : R) ≤ R.ofRat (1 / 2) := (R.ofRat_le_iff 0 (1 / 2)).mpr (by grind)
    have hmul := R.mul_le_mul_of_nonneg_left hnn' hhalf_nn
    rw [R.mul_zero, ← R.mul_assoc, ← R.ofRat_mul] at hmul
    have h12 : ((1 / 2 : Rat) * 2) = 1 := by grind
    rw [h12] at hmul
    change (0 : R) ≤ 1 * d at hmul
    rwa [R.one_mul] at hmul
  have hfin := R_add_le_add_right hd_nn (sumR L (fun x => a x * b x) * sumR L (fun x => a x * b x))
  rw [R.zero_add] at hfin
  dsimp only [d] at hfin
  rw [R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero] at hfin
  exact hfin

/-- Complex-weighted Cauchy–Schwarz: `|∑_x c_x z_x|^2 ≤ (∑_x |c_x|^2) * (∑_x |z_x|^2)` for `c_x : R`, `z_x : C`! -/
theorem sumC_real_cauchy_schwarz {α : Type} (L : List α) (c : α → R) (z : α → C) :
    (sumC L (fun x => C.ofR (c x) * z x)).normSq ≤
      sumR L (fun x => c x * c x) * sumR L (fun x => (z x).normSq) := by
  have hre : (sumC L (fun x => C.ofR (c x) * z x)).re = sumR L (fun x => c x * (z x).re) := by
    rw [sumC_re]; apply sumR_congr; intro x _
    change c x * (z x).re - 0 * (z x).im = c x * (z x).re
    rw [R.zero_mul, R.sub_eq_add_neg]
    have h0 : -(0 : R) = 0 := by have := R.add_neg_cancel (0 : R); rwa [R.zero_add] at this
    rw [h0, R.add_zero]
  have him : (sumC L (fun x => C.ofR (c x) * z x)).im = sumR L (fun x => c x * (z x).im) := by
    rw [sumC_im]; apply sumR_congr; intro x _
    change c x * (z x).im + 0 * (z x).re = c x * (z x).im
    rw [R.zero_mul, R.add_zero]
  unfold C.normSq
  rw [hre, him]
  have h1 := sumR_cauchy_schwarz L c (fun x => (z x).re)
  have h2 := sumR_cauchy_schwarz L c (fun x => (z x).im)
  have hsum := R.add_le_add h1 h2
  rw [← R.mul_add, ← sumR_add] at hsum
  exact hsum

/-- Uniform complex Cauchy–Schwarz: `|∑_{x ∈ L} z x|^2 ≤ |L| * ∑_{x ∈ L} |z x|^2`. -/
theorem sumC_uniform_cauchy_schwarz {α : Type} (L : List α) (z : α → C) :
    (sumC L z).normSq ≤ R.ofNat L.length * sumR L (fun x => (z x).normSq) := by
  have h := sumC_real_cauchy_schwarz L (fun _ => (1 : R)) z
  have hl : sumC L (fun x => C.ofR (1 : R) * z x) = sumC L z :=
    sumC_congr (fun x _ => C.one_mul (z x))
  have hr : sumR L (fun _ => (1 : R) * 1) = R.ofNat L.length := by
    have hgen : ∀ M : List α, sumR M (fun _ => (1 : R) * 1) = R.ofNat M.length := by
      intro M; induction M with
      | nil => rfl
      | cons _ xs ih =>
        rw [sumR_cons, ih, R.one_mul]
        change R.ofRat 1 + R.ofRat (xs.length : Rat) = R.ofRat ((xs.length + 1 : Nat) : Rat)
        rw [← R.ofRat_add]; congr 1; rw [Rat.natCast_add]; grind
    exact hgen L
  rwa [hl, hr] at h

/-! ## Section 2. Sharpened Fourier Witness, 4th-Root Phase Orthogonality, and Exact Moment Rationality -/

/-- Exact rational grid `t_k = 1/2 + k / (2r)` for `k = 0, 1, ..., r`. -/
def tGrid (r : Nat) : List Rat :=
  (List.range (r + 1)).map (fun (k : Nat) => ((1 : Rat) / 2) + (k : Rat) / ((2 * r : Nat) : Rat))

theorem tGrid_length (r : Nat) : (tGrid r).length = r + 1 := by simp [tGrid]

theorem tGrid_bounds {r : Nat} (hr : 1 ≤ r) {t : Rat} (ht : t ∈ tGrid r) :
    (1 : Rat) / 2 ≤ t ∧ t ≤ 1 := by
  simp only [tGrid, List.mem_map, List.mem_range] at ht
  obtain ⟨k, hk, rfl⟩ := ht
  have h2r_pos : (0 : Rat) < ((2 * r : Nat) : Rat) := rat_pos_of_nat (by omega)
  have hk_nn : (0 : Rat) ≤ (k : Rat) := rat_nonneg_nat k
  have hk_le : (k : Rat) ≤ (r : Rat) := Rat.natCast_le_natCast.mpr (by omega)
  have hdiv_nn : (0 : Rat) ≤ (k : Rat) / ((2 * r : Nat) : Rat) := by
    rw [Rat.div_def]; exact Rat.mul_nonneg hk_nn (Rat.le_of_lt (Rat.inv_pos.mpr h2r_pos))
  have hdiv_le : (k : Rat) / ((2 * r : Nat) : Rat) ≤ (1 : Rat) / 2 := by
    have hmul : (k : Rat) * 2 ≤ ((2 * r : Nat) : Rat) := by
      have h2r : ((2 * r : Nat) : Rat) = (r : Rat) * 2 := by
        rw [Nat.mul_comm, Rat.natCast_mul]; rfl
      rw [h2r]; exact Rat.mul_le_mul_of_nonneg_right hk_le (by grind)
    have h1 := Rat.mul_le_mul_of_nonneg_right hmul (Rat.le_of_lt (Rat.inv_pos.mpr h2r_pos))
    have h2r_ne : ((2 * r : Nat) : Rat) ≠ 0 := fun h => by rw [h] at h2r_pos; exact Rat.lt_irrefl h2r_pos
    rw [Rat.mul_inv_cancel _ h2r_ne] at h1
    have h2 : ((k : Rat) * 2 * ((2 * r : Nat) : Rat)⁻¹) * ((1 : Rat) / 2) ≤ 1 * ((1 : Rat) / 2) :=
      Rat.mul_le_mul_of_nonneg_right h1 (by grind)
    have hl : ((k : Rat) * 2 * ((2 * r : Nat) : Rat)⁻¹) * ((1 : Rat) / 2) = (k : Rat) / ((2 * r : Nat) : Rat) := by
      rw [Rat.div_def]; grind
    have hr' : 1 * ((1 : Rat) / 2) = (1 : Rat) / 2 := by grind
    rwa [hl, hr'] at h2
  exact ⟨by grind, by grind⟩

theorem sumRat_tGrid {r : Nat} (hr : 1 ≤ r) :
    sumRat (tGrid r) (fun t => t) = ((r + 1 : Nat) : Rat) * ((3 : Rat) / 4) := by
  unfold tGrid
  have hmap : ∀ {α β : Type} (L : List α) (g : α → β) (h : β → Rat),
      sumRat (L.map g) h = sumRat L (fun x => h (g x)) := by
    intro _ _ L g h; induction L with | nil => rfl | cons _ _ ih => simp [sumRat, ih]
  rw [hmap]
  have hsum_range : ∀ m : Nat, sumRat (List.range (m + 1)) (fun k => (k : Rat)) =
      ((m * (m + 1) : Nat) : Rat) / 2 := by
    intro m; induction m with
    | zero => simp [List.range_succ, sumRat]; grind
    | succ m ih =>
      rw [List.range_succ, sumRat_append, ih]
      simp only [sumRat, Rat.add_zero]
      have h1 : ((m + 1) * (m + 1 + 1) : Nat) = m * (m + 1) + 2 * (m + 1) := by grind
      have hcast : (((m + 1) * (m + 1 + 1) : Nat) : Rat) = ((m * (m + 1) : Nat) : Rat) + 2 * ((m + 1 : Nat) : Rat) := by
        rw [h1, Rat.natCast_add, Rat.natCast_mul]; grind
      rw [hcast]; grind
  have hadd : ∀ (L : List Nat) (f g : Nat → Rat),
      sumRat L (fun k => f k + g k) = sumRat L f + sumRat L g := by
    intro L f g; induction L with | nil => simp [sumRat]; grind | cons _ _ ih => simp only [sumRat, ih]; grind
  rw [hadd, sumRat_const, List.length_range]
  have hdiv : sumRat (List.range (r + 1)) (fun k => (k : Rat) / ((2 * r : Nat) : Rat)) =
      sumRat (List.range (r + 1)) (fun k => (k : Rat)) * (((2 * r : Nat) : Rat)⁻¹) := by
    rw [← sumRat_mul_right]; exact sumRat_congr (fun _ _ => Rat.div_def _ _)
  rw [hdiv, hsum_range r]
  have hr_pos : (0 : Rat) < (r : Rat) := rat_pos_of_nat (by omega)
  have hr_ne : (r : Rat) ≠ 0 := fun h => by rw [h] at hr_pos; exact Rat.lt_irrefl hr_pos
  have h2r : ((2 * r : Nat) : Rat) = 2 * (r : Rat) := by rw [Rat.natCast_mul]; rfl
  have hrr1 : ((r * (r + 1) : Nat) : Rat) = (r : Rat) * ((r + 1 : Nat) : Rat) := Rat.natCast_mul r (r + 1)
  rw [h2r, hrr1]
  have h2r_ne : (2 : Rat) * (r : Rat) ≠ 0 := by intro h; apply hr_ne; grind
  have hcancel : ((r : Rat) * ((r + 1 : Nat) : Rat)) / 2 * (2 * (r : Rat))⁻¹ =
      ((r + 1 : Nat) : Rat) * ((1 : Rat) / 4) := by
    have hmul : (((r : Rat) * ((r + 1 : Nat) : Rat)) / 2 * (2 * (r : Rat))⁻¹) * (2 * (r : Rat)) =
        (((r + 1 : Nat) : Rat) * ((1 : Rat) / 4)) * (2 * (r : Rat)) := by
      rw [Rat.mul_assoc, Rat.inv_mul_cancel _ h2r_ne, Rat.mul_one]; grind
    have h1 := congrArg (· * (2 * (r : Rat))⁻¹) hmul
    have hc1 : (((r : Rat) * ((r + 1 : Nat) : Rat)) / 2 * (2 * (r : Rat))⁻¹) * (2 * (r : Rat)) * (2 * (r : Rat))⁻¹ =
        ((r : Rat) * ((r + 1 : Nat) : Rat)) / 2 * (2 * (r : Rat))⁻¹ := by
      rw [Rat.mul_assoc, Rat.mul_inv_cancel _ h2r_ne, Rat.mul_one]
    have hc2 : (((r + 1 : Nat) : Rat) * ((1 : Rat) / 4)) * (2 * (r : Rat)) * (2 * (r : Rat))⁻¹ =
        ((r + 1 : Nat) : Rat) * ((1 : Rat) / 4) := by
      rw [Rat.mul_assoc, Rat.mul_inv_cancel _ h2r_ne, Rat.mul_one]
    rw [hc1, hc2] at h1; exact h1
  rw [hcancel]; grind

/-- Exact 4th roots of unity `{1, i, -1, -i}` indexed by `Nat` modulo 4. -/
def phase4 (k : Nat) : C :=
  match k % 4 with
  | 0 => ⟨1, 0⟩
  | 1 => ⟨0, 1⟩
  | 2 => ⟨-1, 0⟩
  | _ => ⟨0, -1⟩

theorem phase4_mod (k : Nat) : phase4 (k % 4) = phase4 k := by
  unfold phase4; rw [Nat.mod_mod]

theorem phase4_zero : phase4 0 = 1 := rfl

theorem phase4_add (a b : Nat) : phase4 (a + b) = phase4 a * phase4 b := by
  have ha : a % 4 < 4 := Nat.mod_lt a (by decide)
  have hb : b % 4 < 4 := Nat.mod_lt b (by decide)
  rw [← phase4_mod (a + b), ← phase4_mod a, ← phase4_mod b, Nat.add_mod]
  generalize a % 4 = x at ha ⊢
  generalize b % 4 = y at hb ⊢
  have h0 : -(0 : R) = 0 := by have := R.add_neg_cancel (0 : R); rwa [R.zero_add] at this
  have h1 : ∀ u v : Nat, u < 4 → v < 4 → phase4 ((u + v) % 4) = phase4 u * phase4 v := by
    intro u v hu hv
    match u, v with
    | 0, 0 | 0, 1 | 0, 2 | 0, 3
    | 1, 0 | 1, 1 | 1, 2 | 1, 3
    | 2, 0 | 2, 1 | 2, 2 | 2, 3
    | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
      apply C.ext
      · change _ = _ * _ - _ * _
        simp only [phase4, R.mul_zero, R.mul_one, R.mul_neg,
          R.neg_neg, R.sub_eq_add_neg, R.add_zero, R.zero_add, h0]
      · change _ = _ * _ + _ * _
        simp only [phase4, R.mul_zero, R.mul_one, R.mul_neg,
          R.neg_neg, R.add_zero, R.zero_add, h0]
    | _ + 4, _ => omega
    | _, _ + 4 => omega
  exact h1 x y ha hb

theorem phase4_conj (a : Nat) : (phase4 a).conj = phase4 (4 - a % 4) := by
  have ha : a % 4 < 4 := Nat.mod_lt a (by decide)
  rw [← phase4_mod a]
  generalize a % 4 = x at ha ⊢
  have h0 : -(0 : R) = 0 := by have := R.add_neg_cancel (0 : R); rwa [R.zero_add] at this
  match x with
  | 0 | 1 | 2 | 3 =>
    apply C.ext
    · simp only [phase4, C.conj, R.neg_neg, h0]; try rfl
    · simp only [phase4, C.conj, R.neg_neg, h0]; try rfl
  | _ + 4 => omega

theorem phase4_normSq (a : Nat) : (phase4 a).normSq = 1 := by
  have ha : a % 4 < 4 := Nat.mod_lt a (by decide)
  rw [← phase4_mod a]
  generalize a % 4 = x at ha ⊢
  match x with
  | 0 | 1 | 2 | 3 =>
    unfold phase4 C.normSq
    simp only [R.zero_mul, R.one_mul, R.neg_mul, R.mul_neg, R.neg_neg, R.add_zero, R.zero_add]
  | _ + 4 => omega

theorem sumC_phase4_orthog (m : Nat) :
    sumC (List.range 4) (fun k => phase4 (m * k)) =
      if m % 4 = 0 then C.ofRat 4 else 0 := by
  have h4 : List.range 4 = [0, 1, 2, 3] := by decide
  rw [h4]
  have hm : m % 4 < 4 := Nat.mod_lt m (by decide)
  have hmod : ∀ k, phase4 (m * k) = phase4 ((m % 4) * k) := fun k => by
    rw [← phase4_mod (m * k), ← phase4_mod ((m % 4) * k)]
    congr 1; rw [Nat.mul_mod (m % 4) k, Nat.mod_mod, ← Nat.mul_mod]
  simp only [sumC, hmod]
  generalize m % 4 = x at hm ⊢
  have h0 : -(0 : R) = 0 := R_neg_zero
  have h11 : (1 : R) + (1 + (1 + (1 + 0))) = R.ofRat 4 := by
    rw [R.add_zero]
    change R.ofRat 1 + (R.ofRat 1 + (R.ofRat 1 + R.ofRat 1)) = R.ofRat 4
    simp only [← R.ofRat_add]; congr 1; grind
  match x with
  | 0 =>
    simp only [ite_true]
    apply C.ext
    · change (1 : R) + (1 + (1 + (1 + 0))) = R.ofRat 4; exact h11
    · change (0 : R) + (0 + (0 + (0 + 0))) = 0; simp only [R.add_zero]
  | 1 =>
    simp only [show (1 : Nat) ≠ 0 by decide, ite_false]
    apply C.ext
    · change (1 : R) + (0 + (-1 + (0 + 0))) = 0
      simp only [R.add_zero, R.zero_add, R.add_neg_cancel]
    · change (0 : R) + (1 + (0 + (-1 + 0))) = 0
      simp only [R.add_zero, R.zero_add, R.add_neg_cancel]
  | 2 =>
    simp only [show (2 : Nat) ≠ 0 by decide, ite_false]
    apply C.ext
    · change (1 : R) + (-1 + (1 + (-1 + 0))) = 0
      rw [R.add_zero, R.add_neg_cancel, R.add_zero, R.add_neg_cancel]
    · change (0 : R) + (0 + (0 + (0 + 0))) = 0; simp only [R.add_zero]
  | 3 =>
    simp only [show (3 : Nat) ≠ 0 by decide, ite_false]
    apply C.ext
    · change (1 : R) + (0 + (-1 + (0 + 0))) = 0
      simp only [R.add_zero, R.zero_add, R.add_neg_cancel]
    · change (0 : R) + (-1 + (0 + (1 + 0))) = 0
      simp only [R.add_zero, R.zero_add, R.neg_add_cancel]
  | _ + 4 => omega

/-- Multi-slot 4th-root phase orthogonality on `tuplesMod 4 r`! -/
theorem sumC_phaseTuples_orthog :
    ∀ (r : Nat) (e : Fin r → Nat),
      sumC (tuplesMod 4 r) (fun ζ => prodC (List.finRange r) (fun j => phase4 (e j * ζ.getD j.val 0))) =
        if (List.finRange r).all (fun j => decide (e j % 4 = 0)) then C.ofRat ((4 ^ r : Nat) : Rat) else 0 := by
  intro r; induction r with
  | zero =>
    intro e
    simp [tuplesMod, sumC, prodC, C.add_zero]
    rfl
  | succ r ih =>
    intro e
    have hflat : ∀ {α β : Type} (L : List α) (F : α → List β) (g : β → C),
        sumC (L.flatMap F) g = sumC L (fun a => sumC (F a) g) := by
      intro _ _ L F g; induction L with | nil => rfl | cons _ _ ihl => simp [List.flatMap_cons, sumC_cons, sumC_append, ihl]
    have hmap : ∀ {α β : Type} (L : List α) (F : α → β) (g : β → C),
        sumC (L.map F) g = sumC L (fun a => g (F a)) := by
      intro _ _ L F g; induction L with | nil => rfl | cons _ _ ihl => simp [sumC, ihl]
    have hfin_succ : List.finRange (r + 1) = ⟨0, Nat.zero_lt_succ r⟩ :: (List.finRange r).map Fin.succ := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        cases i with
        | zero => simp
        | succ i' => simp
    let e' : Fin r → Nat := fun j => e j.succ
    have hsplit : sumC (tuplesMod 4 (r + 1)) (fun ζ => prodC (List.finRange (r + 1)) (fun j => phase4 (e j * ζ.getD j.val 0))) =
        sumC (List.range 4) (fun k => phase4 (e ⟨0, Nat.zero_lt_succ r⟩ * k)) *
        sumC (tuplesMod 4 r) (fun rest => prodC (List.finRange r) (fun j => phase4 (e' j * rest.getD j.val 0))) := by
      change sumC ((List.range 4).flatMap (fun k => (tuplesMod 4 r).map (k :: ·))) _ = _
      rw [hflat, ← sumC_mul_right]
      apply sumC_congr; intro k _
      rw [hmap, ← sumC_mul_left]
      apply sumC_congr; intro rest _
      rw [hfin_succ, prodC_cons]
      congr 1
      have hmp : ∀ {α β : Type} (L : List α) (F : α → β) (g : β → C),
          prodC (L.map F) g = prodC L (fun a => g (F a)) := by
        intro _ _ L F g; induction L with | nil => rfl | cons _ _ ihl => simp [prodC, ihl]
      rw [hmp]
      exact prodC_congr (fun j _ => rfl)
    rw [hsplit, sumC_phase4_orthog, ih e', hfin_succ]
    simp only [List.all_cons, List.all_map, Function.comp_def]
    by_cases h0 : e ⟨0, Nat.zero_lt_succ r⟩ % 4 = 0
    · simp only [h0, decide_true, Bool.true_and, ite_true]
      by_cases hrest : (List.finRange r).all (fun j => decide (e' j % 4 = 0)) = true
      · simp only [hrest, ite_true, ← C.ofRat_mul_eq]
        have hrest' : (List.finRange r).all (fun j => decide (e j.succ % 4 = 0)) = true := hrest
        simp only [hrest', ite_true]
        congr 1
        have h4 : (4 : Rat) = ((4 : Nat) : Rat) := rfl
        rw [h4, ← Rat.natCast_mul, Nat.mul_comm, ← Nat.pow_succ]
      · have hf := Bool.eq_false_iff.mpr hrest
        have hf' : (List.finRange r).all (fun j => decide (e j.succ % 4 = 0)) = false := hf
        simp only [hf, hf', Bool.false_eq_true, ite_false, C.mul_zero]
    · simp only [h0, decide_false, Bool.false_and, Bool.false_eq_true, ite_false, C.zero_mul]

/-- Sharpened perturbation amplitude `ε = 1 / (6 * r)`. -/
def eps (r : Nat) : Rat := ((6 * r : Nat) : Rat)⁻¹

theorem eps_pos {r : Nat} (hr : 1 ≤ r) : (0 : Rat) < eps r :=
  Rat.inv_pos.mpr (rat_pos_of_nat (by omega))

def phaseAt (r : Nat) (ζ : List Nat) (j : Fin r) : C := phase4 (ζ.getD j.val 0)

/-- Complex-valued witness factor (imaginary part is identically 0!). -/
noncomputable def fValC (q r n : Nat) (t : Rat) (ω : Fin r → Fin n → Nat) (ζ : List Nat) (v : Fin n → Nat) : C :=
  C.ofRat t * (1 + C.ofRat (eps r) * sumC (List.finRange r) (fun j =>
    phaseAt r ζ j * chiG q n (ω j) v + (phaseAt r ζ j * chiG q n (ω j) v).conj))

/-- Real-valued witness factor `f_v(t, ω, ζ)`. -/
noncomputable def fVal (q r n : Nat) (t : Rat) (ω : Fin r → Fin n → Nat) (ζ : List Nat) (v : Fin n → Nat) : R :=
  (fValC q r n t ω ζ v).re

theorem fValC_im_zero (q r n : Nat) (t : Rat) (ω : Fin r → Fin n → Nat) (ζ : List Nat) (v : Fin n → Nat) :
    (fValC q r n t ω ζ v).im = 0 := by
  unfold fValC
  rw [C.ofRat_mul_im]
  have him : (1 + C.ofRat (eps r) * sumC (List.finRange r) (fun j =>
      phaseAt r ζ j * chiG q n (ω j) v + (phaseAt r ζ j * chiG q n (ω j) v).conj)).im = 0 := by
    change (0 : R) + (C.ofRat (eps r) * sumC (List.finRange r) (fun j =>
      phaseAt r ζ j * chiG q n (ω j) v + (phaseAt r ζ j * chiG q n (ω j) v).conj)).im = 0
    rw [R.zero_add, C.ofRat_mul_im, sumC_im]
    have hz : sumR (List.finRange r) (fun j => (phaseAt r ζ j * chiG q n (ω j) v + (phaseAt r ζ j * chiG q n (ω j) v).conj).im) = 0 := by
      have h0 : ∀ (L : List (Fin r)), sumR L (fun j => (phaseAt r ζ j * chiG q n (ω j) v + (phaseAt r ζ j * chiG q n (ω j) v).conj).im) = 0 := by
        intro L; induction L with
        | nil => rfl
        | cons x xs ih =>
          rw [sumR_cons, ih, R.add_zero]
          change (phaseAt r ζ x * chiG q n (ω x) v).im + -(phaseAt r ζ x * chiG q n (ω x) v).im = 0
          exact R.add_neg_cancel _
      exact h0 _
    rw [hz, R.mul_zero]
  rw [him, R.mul_zero]

theorem fValC_eq_ofR (q r n : Nat) (t : Rat) (ω : Fin r → Fin n → Nat) (ζ : List Nat) (v : Fin n → Nat) :
    fValC q r n t ω ζ v = C.ofR (fVal q r n t ω ζ v) :=
  C.ext rfl (fValC_im_zero q r n t ω ζ v)

/-- Every unit-norm complex number satisfies `-1 ≤ z.re ≤ 1`. -/
theorem C_re_bounds_of_normSq_one {z : C} (hz : z.normSq = 1) :
    -(1 : R) ≤ z.re ∧ z.re ≤ 1 := by
  have hsq : z.re * z.re ≤ 1 := by
    have him := R.sq_nonneg z.im
    have hadd := R.add_le_add_left him (z.re * z.re)
    rw [R.add_zero] at hadd
    exact hz ▸ hadd
  constructor
  · by_cases h : -(1 : R) ≤ z.re
    · exact h
    · exfalso
      have hlt : z.re < -(1 : R) := (R_not_le_iff_lt _ _).mp h
      have hpos : (1 : R) < -z.re := by
        have hgt : (0 : R) < -(1 : R) - z.re := by
          have h1 := R_add_lt_add_right hlt (-z.re)
          rwa [R.add_neg_cancel] at h1
        have h2 := R_add_lt_add_left hgt (1 : R)
        rw [R.add_zero, R.sub_eq_add_neg, ← R.add_assoc, R.add_neg_cancel, R.zero_add] at h2
        exact h2
      have hmul := R_mul_lt_mul_of_pos_left hpos (R.lt_of_lt_of_le R_zero_lt_one hpos.1)
      have h1lt : (1 : R) < (-z.re) * (-z.re) := by
        rw [R.mul_one] at hmul
        exact R.lt_of_lt_of_le hpos hmul.1
      rw [R.neg_mul, R.mul_neg, R.neg_neg] at h1lt
      exact (R_not_le_iff_lt _ _).mpr h1lt hsq
  · by_cases h : z.re ≤ 1
    · exact h
    · exfalso
      have hlt : (1 : R) < z.re := (R_not_le_iff_lt _ _).mp h
      have hmul := R_mul_lt_mul_of_pos_left hlt (R.lt_of_lt_of_le R_zero_lt_one hlt.1)
      rw [R.mul_one] at hmul
      have h1lt := R.lt_of_lt_of_le hlt hmul.1
      exact (R_not_le_iff_lt _ _).mpr h1lt hsq

/-- **Sharpened Witness Range Bounds**: `f_v ∈ [1/3, 4/3]` for all `r ≥ 1` and `t ∈ tGrid r`! -/
theorem fVal_bounds {q r n : Nat} (hr : 1 ≤ r) {t : Rat} (ht : t ∈ tGrid r)
    (ω : Fin r → Fin n → Nat) (ζ : List Nat) (v : Fin n → Nat) :
    R.ofRat ((1 : Rat) / 3) ≤ fVal q r n t ω ζ v ∧ fVal q r n t ω ζ v ≤ R.ofRat ((4 : Rat) / 3) := by
  have ht_b := tGrid_bounds hr ht
  have ht_nn : (0 : R) ≤ R.ofRat t := (R.ofRat_le_iff 0 t).mpr (by grind)
  have ht_lo : R.ofRat ((1 : Rat) / 2) ≤ R.ofRat t := (R.ofRat_le_iff _ _).mpr ht_b.1
  have ht_hi : R.ofRat t ≤ R.ofRat 1 := (R.ofRat_le_iff _ _).mpr ht_b.2
  have heps_nn : (0 : R) ≤ R.ofRat (eps r) := (R.ofRat_le_iff 0 _).mpr (Rat.le_of_lt (eps_pos hr))
  -- Each summand `(z + conj z).re = 2 * z.re ∈ [-2, 2]` since `|z|^2 = 1`!
  let S := sumR (List.finRange r) (fun j =>
    (phaseAt r ζ j * chiG q n (ω j) v + (phaseAt r ζ j * chiG q n (ω j) v).conj).re)
  have hS_bounds : R.ofRat (-((2 * r : Nat) : Rat)) ≤ S ∧ S ≤ R.ofRat ((2 * r : Nat) : Rat) := by
    have hterm : ∀ j ∈ List.finRange r,
        R.ofRat (-2) ≤ (phaseAt r ζ j * chiG q n (ω j) v + (phaseAt r ζ j * chiG q n (ω j) v).conj).re ∧
        (phaseAt r ζ j * chiG q n (ω j) v + (phaseAt r ζ j * chiG q n (ω j) v).conj).re ≤ R.ofRat 2 := by
      intro j _
      let z := phaseAt r ζ j * chiG q n (ω j) v
      have hz1 : z.normSq = 1 := by
        dsimp only [z]; rw [C.normSq_mul, phaseAt, phase4_normSq, chiG_normSq, R.one_mul]
      have hb := C_re_bounds_of_normSq_one hz1
      change R.ofRat (-2) ≤ z.re + z.re ∧ z.re + z.re ≤ R.ofRat 2
      constructor
      · have h2 : R.ofRat (-2) = -(1 : R) + -(1 : R) := by
          change R.ofRat (-2) = -(R.ofRat 1) + -(R.ofRat 1)
          rw [← R.ofRat_neg, ← R.ofRat_add]; congr 1; grind
        rw [h2]; exact R.add_le_add hb.1 hb.1
      · have h2 : R.ofRat 2 = (1 : R) + 1 := by
          change R.ofRat 2 = R.ofRat 1 + R.ofRat 1
          rw [← R.ofRat_add]; congr 1; grind
        rw [h2]; exact R.add_le_add hb.2 hb.2
    have hsum_const : ∀ (L : List (Fin r)) (c : Rat), sumR L (fun _ => R.ofRat c) = R.ofRat ((L.length : Rat) * c) := by
      intro L c; induction L with
      | nil => simp [sumR]; rfl
      | cons _ xs ih =>
        simp only [sumR, List.length_cons, ih, ← R.ofRat_add]
        congr 1; rw [Rat.natCast_add]; grind
    constructor
    · have hle := sumR_le (fun j hj => (hterm j hj).1)
      rw [hsum_const, List.length_finRange] at hle
      have heq : (r : Rat) * (-2) = -((2 * r : Nat) : Rat) := by rw [Rat.natCast_mul]; grind
      rwa [heq] at hle
    · have hle := sumR_le (fun j hj => (hterm j hj).2)
      rw [hsum_const, List.length_finRange] at hle
      have heq : (r : Rat) * 2 = ((2 * r : Nat) : Rat) := by rw [Rat.natCast_mul]; grind
      rwa [heq] at hle
  -- Multiply by `ε = 1/(6r)`: `ε * S ∈ [-1/3, 1/3]`, so `1 + ε * S ∈ [2/3, 4/3]`!
  have h6r_ne : ((6 * r : Nat) : Rat) ≠ 0 := by
    have hpos : (0 : Rat) < ((6 * r : Nat) : Rat) := rat_pos_of_nat (by omega)
    intro h; rw [h] at hpos; exact Rat.lt_irrefl hpos
  have heps2r : eps r * ((2 * r : Nat) : Rat) = (1 : Rat) / 3 := by
    unfold eps
    have hmul : ((6 * r : Nat) : Rat)⁻¹ * ((2 * r : Nat) : Rat) * ((6 * r : Nat) : Rat) =
        ((1 : Rat) / 3) * ((6 * r : Nat) : Rat) := by
      rw [Rat.mul_comm (((6 * r : Nat) : Rat)⁻¹), Rat.mul_assoc, Rat.inv_mul_cancel _ h6r_ne, Rat.mul_one]
      have h6 : ((6 * r : Nat) : Rat) = 3 * ((2 * r : Nat) : Rat) := by
        have : 6 * r = 3 * (2 * r) := by omega
        rw [this, Rat.natCast_mul]; rfl
      rw [h6]; grind
    have h1 := congrArg (· * ((6 * r : Nat) : Rat)⁻¹) hmul
    have hcan : (((6 * r : Nat) : Rat)⁻¹ * ((2 * r : Nat) : Rat)) * ((6 * r : Nat) : Rat) * ((6 * r : Nat) : Rat)⁻¹ =
        ((6 * r : Nat) : Rat)⁻¹ * ((2 * r : Nat) : Rat) := by
      rw [Rat.mul_assoc, Rat.mul_inv_cancel _ h6r_ne, Rat.mul_one]
    have hcan2 : ((1 : Rat) / 3) * ((6 * r : Nat) : Rat) * ((6 * r : Nat) : Rat)⁻¹ = (1 : Rat) / 3 := by
      rw [Rat.mul_assoc, Rat.mul_inv_cancel _ h6r_ne, Rat.mul_one]
    rw [hcan, hcan2] at h1
    exact h1
  have hf_eq : fVal q r n t ω ζ v = R.ofRat t * (1 + R.ofRat (eps r) * S) := by
    unfold fVal fValC
    rw [C.ofRat_mul_re]
    congr 1
    change (1 : R) + (C.ofRat (eps r) * sumC (List.finRange r) _).re = _
    rw [C.ofRat_mul_re, sumC_re]
  rw [hf_eq]
  have hmid_lo : R.ofRat ((2 : Rat) / 3) ≤ 1 + R.ofRat (eps r) * S := by
    have h1 := R.mul_le_mul_of_nonneg_left hS_bounds.1 heps_nn
    rw [← R.ofRat_mul] at h1
    have heq : eps r * -((2 * r : Nat) : Rat) = -((1 : Rat) / 3) := by
      rw [Rat.mul_neg, heps2r]
    rw [heq] at h1
    have h2 := R_add_le_add_left h1 (1 : R)
    have h23 : R.ofRat ((2 : Rat) / 3) = 1 + R.ofRat (-((1 : Rat) / 3)) := by
      change R.ofRat ((2 : Rat) / 3) = R.ofRat 1 + R.ofRat (-((1 : Rat) / 3))
      rw [← R.ofRat_add]; congr 1; grind
    rwa [← h23] at h2
  have hmid_hi : 1 + R.ofRat (eps r) * S ≤ R.ofRat ((4 : Rat) / 3) := by
    have h1 := R.mul_le_mul_of_nonneg_left hS_bounds.2 heps_nn
    rw [← R.ofRat_mul, heps2r] at h1
    have h2 := R_add_le_add_left h1 (1 : R)
    have h43 : 1 + R.ofRat ((1 : Rat) / 3) = R.ofRat ((4 : Rat) / 3) := by
      change R.ofRat 1 + R.ofRat ((1 : Rat) / 3) = R.ofRat ((4 : Rat) / 3)
      rw [← R.ofRat_add]; congr 1; grind
    rwa [h43] at h2
  constructor
  · have h1 := R.mul_le_mul_of_nonneg_left hmid_lo ht_nn
    have h2 := R.mul_le_mul_of_nonneg_right ht_lo ((R.ofRat_le_iff 0 ((2 : Rat) / 3)).mpr (by grind))
    rw [← R.ofRat_mul] at h2
    have h13 : ((1 : Rat) / 2) * ((2 : Rat) / 3) = (1 : Rat) / 3 := by grind
    rw [h13] at h2
    exact R.le_trans h2 h1
  · have h1 := R.mul_le_mul_of_nonneg_left hmid_hi ht_nn
    have h2 := R.mul_le_mul_of_nonneg_right ht_hi ((R.ofRat_le_iff 0 ((4 : Rat) / 3)).mpr (by grind))
    rw [R_ofRat_one, R.one_mul] at h2
    exact R.le_trans h1 h2

/-- **Variance Factor Bounds**: for `0 ≤ p ≤ 3/16`, `f_v (1 - p f_v) ∈ [1/4, 4/3]`! -/
theorem fVal_var_bounds {q r n : Nat} (hr : 1 ≤ r) {p : Rat} (hp0 : 0 ≤ p) (hp_le : p ≤ (3 : Rat) / 16)
    {t : Rat} (ht : t ∈ tGrid r) (ω : Fin r → Fin n → Nat) (ζ : List Nat) (v : Fin n → Nat) :
    R.ofRat ((1 : Rat) / 4) ≤ fVal q r n t ω ζ v * (1 - R.ofRat p * fVal q r n t ω ζ v) ∧
    fVal q r n t ω ζ v * (1 - R.ofRat p * fVal q r n t ω ζ v) ≤ R.ofRat ((4 : Rat) / 3) := by
  have hb := fVal_bounds (q := q) hr ht ω ζ v
  let f := fVal q r n t ω ζ v
  have hf0 : 0 ≤ f := R.le_trans ((R.ofRat_le_iff 0 _).mpr (by grind)) hb.1
  have hpR : (0 : R) ≤ R.ofRat p := (R.ofRat_le_iff 0 p).mpr hp0
  have hpf_le : R.ofRat p * f ≤ R.ofRat ((1 : Rat) / 4) := by
    have h1 := R.mul_le_mul_of_nonneg_left hb.2 hpR
    have h2 := R.mul_le_mul_of_nonneg_right ((R.ofRat_le_iff _ _).mpr hp_le) ((R.ofRat_le_iff 0 ((4 : Rat) / 3)).mpr (by grind))
    have h14 : R.ofRat ((3 : Rat) / 16) * R.ofRat ((4 : Rat) / 3) = R.ofRat ((1 : Rat) / 4) := by
      rw [← R.ofRat_mul]; congr 1; grind
    rw [h14] at h2
    exact R.le_trans h1 h2
  have h1mpf_ge : R.ofRat ((3 : Rat) / 4) ≤ 1 - R.ofRat p * f := by
    have hneg := R.neg_le_neg hpf_le
    have hadd := R_add_le_add_left hneg (1 : R)
    have h34 : R.ofRat ((3 : Rat) / 4) = 1 + -(R.ofRat ((1 : Rat) / 4)) := by
      change R.ofRat ((3 : Rat) / 4) = R.ofRat 1 + -(R.ofRat ((1 : Rat) / 4))
      rw [← R.ofRat_neg, ← R.ofRat_add]; congr 1; grind
    rwa [← h34, ← R.sub_eq_add_neg] at hadd
  have h1mpf_le : 1 - R.ofRat p * f ≤ 1 := by
    have hpf0 : 0 ≤ R.ofRat p * f := R.mul_nonneg hpR hf0
    have hneg := R.neg_le_neg hpf0
    rw [R_neg_zero] at hneg
    have hadd := R_add_le_add_left hneg (1 : R)
    rwa [R.add_zero, ← R.sub_eq_add_neg] at hadd
  constructor
  · have h1 := R.mul_le_mul_of_nonneg_left h1mpf_ge hf0
    have h2 := R.mul_le_mul_of_nonneg_right hb.1 ((R.ofRat_le_iff 0 ((3 : Rat) / 4)).mpr (by grind))
    rw [← R.ofRat_mul] at h2
    have h14 : ((1 : Rat) / 3) * ((3 : Rat) / 4) = (1 : Rat) / 4 := by grind
    rw [h14] at h2
    exact R.le_trans h2 h1
  · have h1 := R.mul_le_mul_of_nonneg_left h1mpf_le hf0
    rw [R.mul_one] at h1
    exact R.le_trans h1 hb.2

/-- Exact expectation operators over `t`, `ζ`, `ω` (under `domMeasure`), and joint `(t, ζ, ω)`. -/
noncomputable def avgT (r : Nat) (F : Rat → R) : R :=
  R.ofRat (((r + 1 : Nat) : Rat)⁻¹) * sumR (tGrid r) F

noncomputable def avgZ (r : Nat) (F : List Nat → R) : R :=
  R.ofRat (((4 ^ r : Nat) : Rat)⁻¹) * sumR (tuplesMod 4 r) F

noncomputable def avgW (q r n : Nat) (F : List Nat → R) : R :=
  sumR (tuplesMod q (r * n)) (fun w =>
    R.ofRat (domMeasure (tuplesMod q (r * n)) (allShiftKernels q r n) w) * F w)

noncomputable def avgAll (q r n : Nat) (F : Rat → (Fin r → Fin n → Nat) → List Nat → R) : R :=
  avgW q r n (fun w => avgT r (fun t => avgZ r (fun ζ => F t (freqAt r n w) ζ)))

theorem avgT_nonneg {r : Nat} {F : Rat → R} (h : ∀ t ∈ tGrid r, 0 ≤ F t) : 0 ≤ avgT r F := by
  unfold avgT
  exact R.mul_nonneg ((R.ofRat_le_iff 0 _).mpr (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_lt_natCast.mpr (Nat.succ_pos r))))) (sumR_nonneg h)

theorem avgZ_nonneg {r : Nat} {F : List Nat → R} (h : ∀ ζ ∈ tuplesMod 4 r, 0 ≤ F ζ) : 0 ≤ avgZ r F := by
  unfold avgZ
  have hpos : 0 < 4 ^ r := Nat.pow_pos (by decide)
  exact R.mul_nonneg ((R.ofRat_le_iff 0 _).mpr (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_lt_natCast.mpr hpos)))) (sumR_nonneg h)

theorem domMeasure_allShiftKernels_props {q r n : Nat} (hq : 3 ≤ q) :
    (∀ w ∈ tuplesMod q (r * n), 0 ≤ domMeasure (tuplesMod q (r * n)) (allShiftKernels q r n) w) ∧
    sumRat (tuplesMod q (r * n)) (domMeasure (tuplesMod q (r * n)) (allShiftKernels q r n)) = 1 ∧
    (∀ K ∈ allShiftKernels q r n, ∀ y ∈ tuplesMod q (r * n),
      sumRat (tuplesMod q (r * n)) (fun x => domMeasure (tuplesMod q (r * n)) (allShiftKernels q r n) x * K x y) ≤
        (2 * ((allShiftKernels q r n).length : Rat)) * domMeasure (tuplesMod q (r * n)) (allShiftKernels q r n) y) := by
  have hq_pos : 0 < q := by omega
  have hW_ne : tuplesMod q (r * n) ≠ [] := by
    intro h; have hlen := tuplesMod_length q (r * n)
    rw [h, List.length_nil] at hlen
    have : 0 < q ^ (r * n) := Nat.pow_pos hq_pos; omega
  have hKs_ne : allShiftKernels q r n ≠ [] := by
    intro h; have hlen := allShiftKernels_length q r n
    rw [h, List.length_nil] at hlen
    have h1 : 0 < (2 * r + 1) ^ r := Nat.pow_pos (by omega)
    have h2 : 0 < 1 + sumBinomLt (projPool q r).length r := by omega
    have h3 : 0 < (2 * r + 1) ^ r * (1 + sumBinomLt (projPool q r).length r) := Nat.mul_pos h1 h2
    rw [← hlen] at h3; omega
  apply exists_domination_law hW_ne hKs_ne
  · intro K hK x _ y _
    simp only [allShiftKernels, List.mem_flatMap, List.mem_map] at hK
    obtain ⟨ms, _, B, _, rfl⟩ := hK
    exact shiftKernel_nonneg q r n ms B x y
  · intro K hK x _
    simp only [allShiftKernels, List.mem_flatMap, List.mem_map] at hK
    obtain ⟨ms, _, B, _, rfl⟩ := hK
    exact shiftKernel_sum_one hq_pos ms B x

theorem avgW_nonneg {q r n : Nat} (hq : 3 ≤ q) {F : List Nat → R}
    (h : ∀ w ∈ tuplesMod q (r * n), 0 ≤ F w) : 0 ≤ avgW q r n F := by
  have hdom := (domMeasure_allShiftKernels_props (r := r) (n := n) hq).1
  unfold avgW
  exact sumR_nonneg (fun w hw => R.mul_nonneg ((R.ofRat_le_iff 0 _).mpr (hdom w hw)) (h w hw))

theorem avgW_const {q r n : Nat} (hq : 3 ≤ q) (c : R) : avgW q r n (fun _ => c) = c := by
  have hsum := (domMeasure_allShiftKernels_props (r := r) (n := n) hq).2.1
  unfold avgW
  rw [sumR_mul_right, sumR_ofRat, hsum]
  exact R.one_mul c

theorem avgT_const (r : Nat) (c : R) : avgT r (fun _ => c) = c := by
  unfold avgT
  have hsum : sumR (tGrid r) (fun _ => c) = R.ofNat (r + 1) * c := by
    have hlen := tGrid_length r
    have hgen : ∀ (L : List Rat), sumR L (fun _ => c) = R.ofNat L.length * c := by
      intro L; induction L with
      | nil => simp [sumR]; exact (R.zero_mul c).symm
      | cons _ xs ih =>
        rw [sumR_cons, ih]
        change c + R.ofRat (xs.length : Rat) * c = R.ofRat ((xs.length + 1 : Nat) : Rat) * c
        have h1 : (((xs.length + 1 : Nat) : Rat)) = 1 + (xs.length : Rat) := by rw [Rat.natCast_add]; grind
        rw [h1, R.ofRat_add, R.add_mul, R_ofRat_one, R.one_mul]
    rw [hgen, hlen]
  rw [hsum, ← R.mul_assoc]; unfold R.ofNat; rw [← R.ofRat_mul]
  have hne : ((r + 1 : Nat) : Rat) ≠ 0 := by
    have hpos : (0 : Rat) < ((r + 1 : Nat) : Rat) := rat_pos_of_nat (Nat.succ_pos r)
    intro h; rw [h] at hpos; exact Rat.lt_irrefl hpos
  rw [Rat.inv_mul_cancel _ hne, R_ofRat_one]; exact R.one_mul c

theorem avgZ_const (r : Nat) (c : R) : avgZ r (fun _ => c) = c := by
  unfold avgZ
  have hgen : ∀ (L : List (List Nat)), sumR L (fun _ => c) = R.ofNat L.length * c := by
    intro L; induction L with
    | nil => simp [sumR]; exact (R.zero_mul c).symm
    | cons _ xs ih =>
      rw [sumR_cons, ih]
      change c + R.ofRat (xs.length : Rat) * c = R.ofRat ((xs.length + 1 : Nat) : Rat) * c
      have h1 : (((xs.length + 1 : Nat) : Rat)) = 1 + (xs.length : Rat) := by rw [Rat.natCast_add]; grind
      rw [h1, R.ofRat_add, R.add_mul, R_ofRat_one, R.one_mul]
  rw [hgen, tuplesMod_length, ← R.mul_assoc]; unfold R.ofNat; rw [← R.ofRat_mul]
  have hne : ((4 ^ r : Nat) : Rat) ≠ 0 := by
    have hpos : (0 : Rat) < ((4 ^ r : Nat) : Rat) := rat_pos_of_nat (Nat.pow_pos (by decide))
    intro h; rw [h] at hpos; exact Rat.lt_irrefl hpos
  rw [Rat.inv_mul_cancel _ hne, R_ofRat_one]; exact R.one_mul c

theorem avgAll_const {q r n : Nat} (hq : 3 ≤ q) (c : R) : avgAll q r n (fun _ _ _ => c) = c := by
  unfold avgAll
  simp only [avgZ_const, avgT_const]
  exact avgW_const hq c

theorem avgAll_nonneg {q r n : Nat} (hq : 3 ≤ q) {F : Rat → (Fin r → Fin n → Nat) → List Nat → R}
    (h : ∀ t ∈ tGrid r, ∀ w ∈ tuplesMod q (r * n), ∀ ζ ∈ tuplesMod 4 r, 0 ≤ F t (freqAt r n w) ζ) :
    0 ≤ avgAll q r n F :=
  avgW_nonneg hq (fun w hw => avgT_nonneg (fun t ht => avgZ_nonneg (fun ζ hζ => h t ht w hw ζ hζ)))

theorem avgAll_add (q r n : Nat) (F G : Rat → (Fin r → Fin n → Nat) → List Nat → R) :
    avgAll q r n (fun t ω ζ => F t ω ζ + G t ω ζ) = avgAll q r n F + avgAll q r n G := by
  unfold avgAll avgW avgT avgZ
  simp only [sumR_add, R.mul_add]

theorem avgAll_mul_left (q r n : Nat) (c : R) (F : Rat → (Fin r → Fin n → Nat) → List Nat → R) :
    avgAll q r n (fun t ω ζ => c * F t ω ζ) = c * avgAll q r n F := by
  unfold avgAll avgW avgT avgZ; dsimp only
  have hpull3 : ∀ a b x : R, a * (b * (c * x)) = c * (a * (b * x)) := fun a b x => by
    rw [← R.mul_assoc b c x, R.mul_comm b c, R.mul_assoc c b x,
        ← R.mul_assoc a c (b * x), R.mul_comm a c, R.mul_assoc c a (b * x)]
  have h1 : ∀ w, sumR (tGrid r) (fun t => R.ofRat (((4 ^ r : Nat) : Rat)⁻¹) * sumR (tuplesMod 4 r) (fun ζ => c * F t (freqAt r n w) ζ)) =
      c * sumR (tGrid r) (fun t => R.ofRat (((4 ^ r : Nat) : Rat)⁻¹) * sumR (tuplesMod 4 r) (fun ζ => F t (freqAt r n w) ζ)) := by
    intro w
    rw [← sumR_mul_left]
    apply sumR_congr; intro t _
    rw [sumR_mul_left, ← R.mul_assoc, R.mul_comm _ c, R.mul_assoc]
  have h2 : ∀ w, R.ofRat (domMeasure (tuplesMod q (r * n)) (allShiftKernels q r n) w) *
        (R.ofRat (((r + 1 : Nat) : Rat)⁻¹) * sumR (tGrid r) (fun t => R.ofRat (((4 ^ r : Nat) : Rat)⁻¹) * sumR (tuplesMod 4 r) (fun ζ => c * F t (freqAt r n w) ζ))) =
      c * (R.ofRat (domMeasure (tuplesMod q (r * n)) (allShiftKernels q r n) w) *
        (R.ofRat (((r + 1 : Nat) : Rat)⁻¹) * sumR (tGrid r) (fun t => R.ofRat (((4 ^ r : Nat) : Rat)⁻¹) * sumR (tuplesMod 4 r) (fun ζ => F t (freqAt r n w) ζ)))) := fun w => by
    rw [h1 w]; exact hpull3 _ _ _
  rw [sumR_congr (fun w _ => h2 w), sumR_mul_left]

theorem avgAll_congr (q r n : Nat) {F G : Rat → (Fin r → Fin n → Nat) → List Nat → R}
    (h : ∀ t ∈ tGrid r, ∀ w ∈ tuplesMod q (r * n), ∀ ζ ∈ tuplesMod 4 r, F t (freqAt r n w) ζ = G t (freqAt r n w) ζ) :
    avgAll q r n F = avgAll q r n G := by
  unfold avgAll avgW avgT avgZ; dsimp only
  apply sumR_congr; intro w hw
  congr 1; congr 1
  apply sumR_congr; intro t ht
  congr 1
  exact sumR_congr (fun ζ hζ => h t ht w hw ζ hζ)

theorem avgAll_le {q r n : Nat} (hq : 3 ≤ q) {F G : Rat → (Fin r → Fin n → Nat) → List Nat → R}
    (h : ∀ t ∈ tGrid r, ∀ w ∈ tuplesMod q (r * n), ∀ ζ ∈ tuplesMod 4 r, F t (freqAt r n w) ζ ≤ G t (freqAt r n w) ζ) :
    avgAll q r n F ≤ avgAll q r n G := by
  have hdom := (domMeasure_allShiftKernels_props (r := r) (n := n) hq).1
  unfold avgAll avgW avgT avgZ
  apply sumR_le; intro w hw
  apply R.mul_le_mul_of_nonneg_left _ ((R.ofRat_le_iff 0 _).mpr (hdom w hw))
  apply R.mul_le_mul_of_nonneg_left _ ((R.ofRat_le_iff 0 _).mpr (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_lt_natCast.mpr (Nat.succ_pos r)))))
  apply sumR_le; intro t ht
  apply R.mul_le_mul_of_nonneg_left _ ((R.ofRat_le_iff 0 _).mpr (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_lt_natCast.mpr (Nat.pow_pos (by decide))))))
  exact sumR_le (fun ζ hζ => h t ht w hw ζ hζ)

/-- **Exact Singleton Expectation**: `E[f_v] = 3/4` for every vertex `v ∈ F_q^n`! -/
theorem avgAll_singleton {q r n : Nat} (hq : 3 ≤ q) (hr : 1 ≤ r) (v : Fin n → Nat) :
    avgAll q r n (fun t ω ζ => fVal q r n t ω ζ v) = R.ofRat ((3 : Rat) / 4) := by
  -- First average over `ζ ∈ tuplesMod 4 r`: `E_ζ[phaseAt r ζ j] = 0`, so `E_ζ[fVal] = t`!
  have hZ : ∀ (t : Rat) (ω : Fin r → Fin n → Nat),
      avgZ r (fun ζ => fVal q r n t ω ζ v) = R.ofRat t := by
    intro t ω
    have hsumZ : sumC (tuplesMod 4 r) (fun ζ => fValC q r n t ω ζ v) =
        C.ofRat (((4 ^ r : Nat) : Rat) * t) := by
      -- For each `j`, `∑_ζ phaseAt r ζ j = 0` by `sumC_phaseTuples_orthog`!
      have hphase0 : ∀ j : Fin r, sumC (tuplesMod 4 r) (fun ζ => phaseAt r ζ j) = 0 := by
        intro j
        let e : Fin r → Nat := fun i => if i = j then 1 else 0
        have h1 : sumC (tuplesMod 4 r) (fun ζ => phaseAt r ζ j) =
            sumC (tuplesMod 4 r) (fun ζ => prodC (List.finRange r) (fun i => phase4 (e i * ζ.getD i.val 0))) := by
          apply sumC_congr; intro ζ _
          have hprod : ∀ (L : List (Fin r)), L.Nodup →
              prodC L (fun i => phase4 (e i * ζ.getD i.val 0)) = if j ∈ L then phaseAt r ζ j else 1 := by
            intro L; induction L with
            | nil => intro _; simp [prodC]
            | cons x xs ih =>
              intro hnd; rw [List.nodup_cons] at hnd
              rw [prodC_cons, ih hnd.2]
              by_cases hxj : x = j
              · subst hxj
                have hni : x ∉ xs := hnd.1
                simp only [e, ite_true, Nat.one_mul, List.mem_cons_self, hni, ite_false, C.mul_one]
                rfl
              · simp only [e, hxj, ite_false, Nat.zero_mul, phase4_zero, C.one_mul, List.mem_cons]
                by_cases hjm : j ∈ xs
                · have hne : j ≠ x := fun h => hxj h.symm
                  simp [hjm]
                · have hne : j ≠ x := fun h => hxj h.symm
                  simp [hne, hjm]
          rw [hprod (List.finRange r) (List.nodup_finRange r), ite_eq_left_of_eq_true _ _ (eq_true (List.mem_finRange j))]
        rw [h1, sumC_phaseTuples_orthog r e]
        have hf : (List.finRange r).all (fun i => decide (e i % 4 = 0)) = false := by
          rw [Bool.eq_false_iff]; intro hall
          rw [List.all_eq_true] at hall
          have hj := hall j (List.mem_finRange j)
          simp [e] at hj
        simp [hf]
      have hexp : sumC (tuplesMod 4 r) (fun ζ => fValC q r n t ω ζ v) =
          C.ofRat t * (sumC (tuplesMod 4 r) (fun _ => (1 : C)) +
            C.ofRat (eps r) * sumC (List.finRange r) (fun j =>
              (sumC (tuplesMod 4 r) (fun ζ => phaseAt r ζ j)) * chiG q n (ω j) v +
              ((sumC (tuplesMod 4 r) (fun ζ => phaseAt r ζ j)) * chiG q n (ω j) v).conj)) := by
        unfold fValC
        rw [sumC_mul_left, sumC_add, sumC_mul_left, sumC_swap]
        congr 1; congr 1; congr 1
        apply sumC_congr; intro j _
        rw [sumC_add, sumC_mul_right, ← sumC_conj, sumC_mul_right]
      rw [hexp]
      have h0sum : sumC (List.finRange r) (fun j =>
          (sumC (tuplesMod 4 r) (fun ζ => phaseAt r ζ j)) * chiG q n (ω j) v +
          ((sumC (tuplesMod 4 r) (fun ζ => phaseAt r ζ j)) * chiG q n (ω j) v).conj) = 0 := by
        have h0 : ∀ L : List (Fin r), sumC L (fun j =>
            (sumC (tuplesMod 4 r) (fun ζ => phaseAt r ζ j)) * chiG q n (ω j) v +
            ((sumC (tuplesMod 4 r) (fun ζ => phaseAt r ζ j)) * chiG q n (ω j) v).conj) = 0 := by
          intro L; induction L with
          | nil => rfl
          | cons j js ih =>
            rw [sumC_cons, ih, C.add_zero, hphase0 j, C.zero_mul]
            change (0 : C) + (C.ofR 0).conj = 0
            rw [C.conj_ofR 0]; exact C.add_zero 0
        exact h0 _
      rw [h0sum, C.mul_zero, C.add_zero]
      have h1sum : sumC (tuplesMod 4 r) (fun _ => (1 : C)) = C.ofRat ((4 ^ r : Nat) : Rat) := by
        have hgen : ∀ (L : List (List Nat)), sumC L (fun _ => (1 : C)) = C.ofRat (L.length : Rat) := by
          intro L; induction L with
          | nil => rfl
          | cons _ xs ih =>
            rw [sumC_cons, ih]
            change C.ofRat 1 + C.ofRat (xs.length : Rat) = C.ofRat ((xs.length + 1 : Nat) : Rat)
            rw [← C.ofRat_add_eq]; congr 1; rw [Rat.natCast_add]; grind
        rw [hgen, tuplesMod_length]
      rw [h1sum, ← C.ofRat_mul_eq]; congr 1; grind
    unfold avgZ fVal
    rw [← sumC_re, hsumZ]
    change R.ofRat (((4 ^ r : Nat) : Rat)⁻¹) * R.ofRat (((4 ^ r : Nat) : Rat) * t) = R.ofRat t
    rw [← R.ofRat_mul]; congr 1
    have hne : ((4 ^ r : Nat) : Rat) ≠ 0 := by
      have hpos : (0 : Rat) < ((4 ^ r : Nat) : Rat) := Rat.natCast_lt_natCast.mpr (Nat.pow_pos (by decide))
      intro h; rw [h] at hpos; exact Rat.lt_irrefl hpos
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hne, Rat.one_mul]
  unfold avgAll
  have hT : ∀ w, avgT r (fun t => avgZ r (fun ζ => fVal q r n t (freqAt r n w) ζ v)) = R.ofRat ((3 : Rat) / 4) := by
    intro w
    have h1 : avgT r (fun t => avgZ r (fun ζ => fVal q r n t (freqAt r n w) ζ v)) =
        avgT r (fun t => R.ofRat t) := by
      unfold avgT; congr 1; exact sumR_congr (fun t _ => hZ t (freqAt r n w))
    rw [h1]; unfold avgT
    rw [sumR_ofRat, sumRat_tGrid hr, ← R.ofRat_mul]
    congr 1
    have hne : ((r + 1 : Nat) : Rat) ≠ 0 := by
      have hpos : (0 : Rat) < ((r + 1 : Nat) : Rat) := Rat.natCast_lt_natCast.mpr (Nat.succ_pos r)
      intro h; rw [h] at hpos; exact Rat.lt_irrefl hpos
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hne, Rat.one_mul]
  have hW : avgW q r n (fun w => avgT r (fun t => avgZ r (fun ζ => fVal q r n t (freqAt r n w) ζ v))) =
      avgW q r n (fun _ => R.ofRat ((3 : Rat) / 4)) := by
    unfold avgW; exact sumR_congr (fun w _ => congrArg _ (hT w))
  rw [hW, avgW_const hq]

/-- Expand a single factor `fValC` as a sum over `SignedSlot r` (`2r + 1` terms)! -/
noncomputable def slotFactorC (q r n : Nat) (ω : Fin r → Fin n → Nat) (ζ : List Nat) (v : Fin n → Nat)
    (s : SignedSlot r) : C :=
  match s with
  | SignedSlot.zero => 1
  | SignedSlot.pos j => C.ofRat (eps r) * (phaseAt r ζ j * chiG q n (ω j) v)
  | SignedSlot.neg j => C.ofRat (eps r) * ((phaseAt r ζ j).conj * chiG q n (fun c => (q - ω j c % q) % q) v)

theorem fValC_eq_sum_slots {q r n : Nat} (hq : 0 < q) (t : Rat)
    (ω : Fin r → Fin n → Nat) (ζ : List Nat) (v : Fin n → Nat) :
    fValC q r n t ω ζ v =
      C.ofRat t * sumC (allSignedSlots r) (slotFactorC q r n ω ζ v) := by
  unfold fValC allSignedSlots
  congr 1
  rw [sumC_append, sumC_cons, C.add_assoc]
  congr 1
  have hmap : ∀ {α β : Type} (L : List α) (F : α → β) (g : β → C),
      sumC (L.map F) g = sumC L (fun a => g (F a)) := by
    intro _ _ L F g; induction L with | nil => rfl | cons _ _ ih => simp [sumC, ih]
  rw [hmap, hmap, ← sumC_add, ← sumC_mul_left]
  apply sumC_congr; intro j _
  unfold slotFactorC
  rw [← C.mul_add]
  congr 1; congr 1
  rw [C.conj_mul, chiG_conj hq]
  congr 1
  apply chiG_congr_mod _ (fun _ => rfl)
  intro c; unfold vecScale
  rw [Nat.mod_mod]
  have hlt : ω j c % q < q := Nat.mod_lt _ hq
  by_cases h0 : ω j c % q = 0
  · rw [Nat.mul_mod, h0, Nat.mul_zero, Nat.zero_mod, Nat.sub_zero, Nat.mod_self, Nat.zero_mod]
  · rw [Nat.mul_mod, Nat.mod_eq_of_lt (by omega : q - 1 < q), Nat.mod_eq_of_lt (by omega : q - ω j c % q < q)]
    have hsum : (q - 1) * (ω j c % q) + ω j c % q = q * (ω j c % q) := by
      have : q - 1 + 1 = q := by omega
      calc (q - 1) * (ω j c % q) + ω j c % q
          = (q - 1) * (ω j c % q) + 1 * (ω j c % q) := by rw [Nat.one_mul]
        _ = (q - 1 + 1) * (ω j c % q) := (Nat.add_mul ..).symm
        _ = q * (ω j c % q) := by rw [this]
    have hmod0 : ((q - 1) * (ω j c % q) + ω j c % q) % q = 0 := by rw [hsum, Nat.mul_mod_right]
    rw [Nat.add_mod, Nat.mod_eq_of_lt hlt] at hmod0
    let x := ((q - 1) * (ω j c % q)) % q
    let y := ω j c % q
    have hxlt : x < q := Nat.mod_lt _ hq
    have hxy0 : (x + y) % q = 0 := hmod0
    have hxyq : x + y = q := by
      by_cases hltq : x + y < q
      · rw [Nat.mod_eq_of_lt hltq] at hxy0; omega
      · have hsub : (x + y - q) % q = 0 := by
          have := Nat.mod_eq_sub_mod (a := x + y) (b := q) (by omega)
          omega
        rw [Nat.mod_eq_of_lt (by omega : x + y - q < q)] at hsub; omega
    change x = (q - y) % q
    rw [Nat.mod_eq_of_lt (by omega : q - y < q)]; omega

/-- **Exact Product Expansion over `allSlotMaps r U.length`**:
    `∏_{u ∈ U} fValC(u) = t^{|U|} * ∑_{ms ∈ allSlotMaps r |U|} ∏_{idx} slotFactorC(u_{idx}, ms_{idx})`. -/
theorem prodC_fValC_expand {q r n : Nat} (hq : 0 < q) (t : Rat)
    (ω : Fin r → Fin n → Nat) (ζ : List Nat) (U : List (Fin n → Nat)) :
    prodC U (fun v => fValC q r n t ω ζ v) =
      C.ofRat (t ^ U.length) *
        sumC (allSlotMaps r U.length) (fun ms =>
          prodC (List.zip U ms) (fun p => slotFactorC q r n ω ζ p.1 p.2)) := by
  induction U with
  | nil =>
    simp [prodC, allSlotMaps, sumC, C.add_zero, C.mul_one]
    rfl
  | cons v vs ih =>
    simp only [List.length_cons, prodC_cons, ih]
    rw [fValC_eq_sum_slots hq t ω ζ v]
    have hpow : t ^ (vs.length + 1) = t * t ^ vs.length := by rw [Rat.pow_succ, Rat.mul_comm]
    rw [hpow, C.ofRat_mul_eq]
    have hlhs : (C.ofRat t * sumC (allSignedSlots r) (slotFactorC q r n ω ζ v)) *
        (C.ofRat (t ^ vs.length) * sumC (allSlotMaps r vs.length) (fun ms => prodC (List.zip vs ms) (fun p => slotFactorC q r n ω ζ p.1 p.2))) =
        (C.ofRat t * C.ofRat (t ^ vs.length)) *
        (sumC (allSignedSlots r) (slotFactorC q r n ω ζ v) *
         sumC (allSlotMaps r vs.length) (fun ms => prodC (List.zip vs ms) (fun p => slotFactorC q r n ω ζ p.1 p.2))) := by
      rw [C.mul_assoc, ← C.mul_assoc (sumC (allSignedSlots r) _),
          C.mul_comm (sumC (allSignedSlots r) _) (C.ofRat (t ^ vs.length)),
          C.mul_assoc (C.ofRat (t ^ vs.length)), ← C.mul_assoc]
    rw [hlhs]; congr 1
    have hflat : ∀ {α β : Type} (L : List α) (F : α → List β) (g : β → C),
        sumC (L.flatMap F) g = sumC L (fun a => sumC (F a) g) := by
      intro _ _ L F g; induction L with | nil => rfl | cons _ _ ihl => simp [List.flatMap_cons, sumC_cons, sumC_append, ihl]
    have hmap : ∀ {α β : Type} (L : List α) (F : α → β) (g : β → C),
        sumC (L.map F) g = sumC L (fun a => g (F a)) := by
      intro _ _ L F g; induction L with | nil => rfl | cons _ _ ihl => simp [sumC, ihl]
    change _ = sumC ((allSignedSlots r).flatMap (fun s => (allSlotMaps r vs.length).map (s :: ·))) _
    rw [hflat, ← sumC_mul_right]
    apply sumC_congr; intro s _
    rw [hmap, ← sumC_mul_left]
    apply sumC_congr; intro ms _
    simp [List.zip_cons_cons, prodC_cons]

/-- **Exact Moment Rationality Theorem**:
    For ANY finite vertex list `U : List (Fin n → Nat)` and rational `p`,
    `E_{t, ω, ζ}[∏_{v ∈ U} (p * f_v)]` is an **EXACT RATIONAL NUMBER**! -/
theorem moment_is_rational {q r n : Nat} (hq : 3 ≤ q) (p : Rat) (U : List (Fin n → Nat)) :
    ∃ y : Rat, avgAll q r n (fun t ω ζ => prodR U (fun v => R.ofRat p * fVal q r n t ω ζ v)) = R.ofRat y := by
  have hq_pos : 0 < q := by omega
  -- Helper: extract phase exponent, frequency functional, and `eps` power from any paired list `P : List ((Fin n → Nat) × SignedSlot r)`!
  let epsPow (P : List ((Fin n → Nat) × SignedSlot r)) : Nat :=
    (P.filter (fun pair => match pair.2 with | SignedSlot.zero => false | _ => true)).length
  let phaseExp (P : List ((Fin n → Nat) × SignedSlot r)) (j : Fin r) : Nat :=
    (P.map (fun pair => match pair.2 with
      | SignedSlot.zero => 0
      | SignedSlot.pos i => if i = j then 1 else 0
      | SignedSlot.neg i => if i = j then 3 else 0)).sum
  let freqFunc (P : List ((Fin n → Nat) × SignedSlot r)) (j : Fin r) (c : Fin n) : Nat :=
    (P.map (fun pair => match pair.2 with
      | SignedSlot.zero => 0
      | SignedSlot.pos i => if i = j then pair.1 c % q else 0
      | SignedSlot.neg i => if i = j then (q - pair.1 c % q) % q else 0)).sum
  -- Prove that `prodC P (slotFactorC) = C.ofRat (eps^k) * (∏_j phase4(e_j * ζ_j)) * primRoot q (freqDot ω φ)`!
  have hprod_factor : ∀ (P : List ((Fin n → Nat) × SignedSlot r)) (ω : Fin r → Fin n → Nat) (ζ : List Nat),
      prodC P (fun pair => slotFactorC q r n ω ζ pair.1 pair.2) =
      C.ofRat ((eps r) ^ epsPow P) *
      (prodC (List.finRange r) (fun j => phase4 (phaseExp P j * ζ.getD j.val 0)) *
       primRoot q (freqDot q r n ω (freqFunc P))) := by
    intro P ω ζ
    induction P with
    | nil =>
      have hpe : ∀ j, phaseExp [] j = 0 := fun _ => rfl
      have hff : ∀ j c, freqFunc [] j c = 0 := fun _ _ => rfl
      have hp1 : prodC (List.finRange r) (fun j => phase4 (phaseExp [] j * ζ.getD j.val 0)) = 1 := by
        have h1 : ∀ L : List (Fin r), prodC L (fun _ => (1 : C)) = 1 := by
          intro L; induction L with | nil => rfl | cons _ _ ih => simp [prodC, ih, C.one_mul]
        rw [prodC_congr (fun j _ => by simp [phaseExp]; rfl)]
        exact h1 _
      have hdot0 : freqDot q r n ω (freqFunc []) = 0 := by
        unfold freqDot vecDot
        have h0 : ∀ {α : Type} (L : List α), L.foldl (fun acc _ => (acc + 0) % q) 0 = 0 := by
          intro _ L; induction L with | nil => rfl | cons _ _ ih => simp only [List.foldl_cons, Nat.zero_add, Nat.zero_mod]; exact ih
        have h1 : ∀ (L : List (Fin r)), L.foldl (fun acc _ => (acc + (List.finRange n).foldl (fun a _ => (a + 0) % q) 0) % q) 0 = 0 := by
          intro L; simp only [h0]
        have hff0 : ∀ j c, freqFunc [] j c = 0 := fun _ _ => rfl
        simpa [hff0, Nat.mul_zero] using h1 (List.finRange r)
      have hC1 : C.ofRat (1 : Rat) = 1 := rfl
      rw [hp1, hdot0, primRoot_zero, C.one_mul]
      simp only [prodC, epsPow, List.filter_nil, List.length_nil, Rat.pow_zero, hC1, C.one_mul]
    | cons hd tl ih =>
      rw [prodC_cons, ih]
      rcases hd with ⟨v, s⟩
      cases s with
      | zero =>
        have hep : epsPow ((v, SignedSlot.zero) :: tl) = epsPow tl := rfl
        have hpe : ∀ j, phaseExp ((v, SignedSlot.zero) :: tl) j = phaseExp tl j := fun j => by
          simp [phaseExp]
        have hff : ∀ j c, freqFunc ((v, SignedSlot.zero) :: tl) j c = freqFunc tl j c := fun j c => by
          simp [freqFunc]
        simp only [slotFactorC, C.one_mul, hep]
        congr 1; congr 1
        · exact prodC_congr (fun j _ => by rw [hpe j])
        · congr 1; exact freqDot_congr_mod (fun _ _ => rfl) (fun j c => by rw [hff j c])
      | pos i =>
        have hep : epsPow ((v, SignedSlot.pos i) :: tl) = epsPow tl + 1 := by simp [epsPow]
        have hpe : ∀ j, phaseExp ((v, SignedSlot.pos i) :: tl) j = (if i = j then 1 else 0) + phaseExp tl j := fun j => by
          simp [phaseExp]
        have hff : ∀ j c, freqFunc ((v, SignedSlot.pos i) :: tl) j c = (if i = j then v c % q else 0) + freqFunc tl j c := fun j c => by
          simp [freqFunc]
        have hphase_split : prodC (List.finRange r) (fun j => phase4 (phaseExp ((v, SignedSlot.pos i) :: tl) j * ζ.getD j.val 0)) =
            phaseAt r ζ i * prodC (List.finRange r) (fun j => phase4 (phaseExp tl j * ζ.getD j.val 0)) := by
          have h1 : prodC (List.finRange r) (fun j => phase4 (phaseExp ((v, SignedSlot.pos i) :: tl) j * ζ.getD j.val 0)) =
              prodC (List.finRange r) (fun j => phase4 ((if i = j then 1 else 0) * ζ.getD j.val 0) * phase4 (phaseExp tl j * ζ.getD j.val 0)) := by
            apply prodC_congr; intro j _; rw [hpe j, Nat.add_mul, phase4_add]
          rw [h1, prodC_mul]
          congr 1
          have hsingle : ∀ (L : List (Fin r)), L.Nodup →
              prodC L (fun j => phase4 ((if i = j then 1 else 0) * ζ.getD j.val 0)) = if i ∈ L then phaseAt r ζ i else 1 := by
            intro L; induction L with
            | nil => intro _; rfl
            | cons x xs ihL =>
              intro hnd; rw [List.nodup_cons] at hnd; rw [prodC_cons, ihL hnd.2]
              by_cases hix : i = x
              · subst hix; simp only [ite_true, Nat.one_mul, List.mem_cons_self, hnd.1, ite_false, C.mul_one]; rfl
              · simp only [hix, ite_false, Nat.zero_mul, phase4_zero, C.one_mul, List.mem_cons, false_or]
          rw [hsingle (List.finRange r) (List.nodup_finRange r), ite_eq_left_of_eq_true _ _ (eq_true (List.mem_finRange i))]
        have hchi_split : primRoot q (freqDot q r n ω (freqFunc ((v, SignedSlot.pos i) :: tl))) =
            chiG q n (ω i) v * primRoot q (freqDot q r n ω (freqFunc tl)) := by
          unfold chiG
          rw [← primRoot_add, ← primRoot_mod hq_pos (freqDot _ _ _ _ _), ← primRoot_mod hq_pos (vecDot _ _ _ _ + freqDot _ _ _ _ _)]
          congr 1
          -- `freqDot ω (δ_i v + φ) % q = (vecDot (ω i) v + freqDot ω φ) % q`!
          unfold freqDot
          rw [foldl_add_mod_zero_eq_sum_mod, Nat.add_mod (vecDot q n (ω i) v), foldl_add_mod_zero_eq_sum_mod, ← Nat.add_mod]
          have hcoord : ∀ j : Fin r,
              vecDot q n (ω j) (freqFunc ((v, SignedSlot.pos i) :: tl) j) % q =
              ((if i = j then vecDot q n (ω i) v else 0) + vecDot q n (ω j) (freqFunc tl j)) % q := by
            intro j
            unfold vecDot
            rw [foldl_add_mod_zero_eq_sum_mod]
            by_cases hij : i = j
            · subst hij
              rw [ite_eq_left rfl, Nat.add_mod, foldl_add_mod_zero_eq_sum_mod, foldl_add_mod_zero_eq_sum_mod, ← Nat.add_mod]
              have hsum_add : ∀ (L : List (Fin n)) (f1 f2 : Fin n → Nat),
                  (L.map (fun c => f1 c + f2 c)).sum = (L.map f1).sum + (L.map f2).sum := by
                intro L f1 f2; induction L with | nil => simp | cons _ _ ihl => simp [ihl]; omega
              have hmod_sum : ∀ (L : List (Fin n)) (f1 f2 : Fin n → Nat),
                  (∀ c ∈ L, f1 c % q = f2 c % q) → (L.map f1).sum % q = (L.map f2).sum % q := by
                intro L f1 f2 hm; induction L with
                | nil => rfl
                | cons _ _ ihl => simp only [List.map_cons, List.sum_cons]; rw [Nat.add_mod, hm _ (List.mem_cons_self ..), ihl (fun y hy => hm y (List.mem_cons_of_mem _ hy)), ← Nat.add_mod]
              rw [← hsum_add]
              apply hmod_sum; intro c _
              rw [hff i c, ite_eq_left rfl, Nat.mul_add, Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
            · simp only [hij, ite_false, Nat.zero_add]
              rw [foldl_add_mod_zero_eq_sum_mod]
              congr 1; congr 1; apply List.map_congr_left; intro c _; rw [hff j c, ite_eq_right hij, Nat.zero_add]
          have hmod_r : ∀ (L : List (Fin r)) (f1 f2 : Fin r → Nat),
              (∀ j ∈ L, f1 j % q = f2 j % q) → (L.map f1).sum % q = (L.map f2).sum % q := by
            intro L f1 f2 hm; induction L with
            | nil => rfl
            | cons _ _ ihl => simp only [List.map_cons, List.sum_cons]; rw [Nat.add_mod, hm _ (List.mem_cons_self ..), ihl (fun y hy => hm y (List.mem_cons_of_mem _ hy)), ← Nat.add_mod]
          rw [hmod_r (List.finRange r) _ _ (fun j _ => hcoord j)]
          have hsum_add : ∀ (L : List (Fin r)) (f1 f2 : Fin r → Nat),
              (L.map (fun j => f1 j + f2 j)).sum = (L.map f1).sum + (L.map f2).sum := by
            intro L f1 f2; induction L with | nil => simp | cons _ _ ihl => simp [ihl]; omega
          rw [hsum_add]
          have hsingle_sum : ∀ (L : List (Fin r)), L.Nodup →
              (L.map (fun j => if i = j then vecDot q n (ω i) v else 0)).sum =
              if i ∈ L then vecDot q n (ω i) v else 0 := by
            intro L; induction L with
            | nil => intro _; simp
            | cons x xs ihl =>
              intro hnd; rw [List.nodup_cons] at hnd
              simp only [List.map_cons, List.sum_cons, ihl hnd.2]
              by_cases hix : i = x
              · subst hix; simp [hnd.1]
              · simp [hix]
          rw [hsingle_sum (List.finRange r) (List.nodup_finRange r), ite_eq_left_of_eq_true _ _ (eq_true (List.mem_finRange i))]
        simp only [slotFactorC, hep, Rat.pow_succ, C.ofRat_mul_eq]
        rw [hphase_split, hchi_split]
        rw [C.mul_comm (C.ofRat (eps r ^ epsPow tl)) (C.ofRat (eps r))]
        rw [C_mul_four_comm (C.ofRat (eps r)) (phaseAt r ζ i * chiG q n (ω i) v)
            (C.ofRat (eps r ^ epsPow tl)) (prodC (List.finRange r) (fun j => phase4 (phaseExp tl j * ζ.getD j.val 0)) * primRoot q (freqDot q r n ω (freqFunc tl)))]
        congr 1
        exact C_mul_four_comm _ _ _ _
      | neg i =>
        have hep : epsPow ((v, SignedSlot.neg i) :: tl) = epsPow tl + 1 := by simp [epsPow]
        have hpe : ∀ j, phaseExp ((v, SignedSlot.neg i) :: tl) j = (if i = j then 3 else 0) + phaseExp tl j := fun j => by
          simp [phaseExp]
        have hff : ∀ j c, freqFunc ((v, SignedSlot.neg i) :: tl) j c = (if i = j then (q - v c % q) % q else 0) + freqFunc tl j c := fun j c => by
          simp [freqFunc]
        have hphase_split : prodC (List.finRange r) (fun j => phase4 (phaseExp ((v, SignedSlot.neg i) :: tl) j * ζ.getD j.val 0)) =
            (phaseAt r ζ i).conj * prodC (List.finRange r) (fun j => phase4 (phaseExp tl j * ζ.getD j.val 0)) := by
          have h1 : prodC (List.finRange r) (fun j => phase4 (phaseExp ((v, SignedSlot.neg i) :: tl) j * ζ.getD j.val 0)) =
              prodC (List.finRange r) (fun j => phase4 ((if i = j then 3 else 0) * ζ.getD j.val 0) * phase4 (phaseExp tl j * ζ.getD j.val 0)) := by
            apply prodC_congr; intro j _; rw [hpe j, Nat.add_mul, phase4_add]
          rw [h1, prodC_mul]
          congr 1
          have h3conj : phase4 (3 * ζ.getD i.val 0) = (phaseAt r ζ i).conj := by
            unfold phaseAt; rw [phase4_conj]
            rw [← phase4_mod (3 * ζ.getD i.val 0), ← phase4_mod (4 - ζ.getD i.val 0 % 4)]
            congr 1; omega
          have hsingle : ∀ (L : List (Fin r)), L.Nodup →
              prodC L (fun j => phase4 ((if i = j then 3 else 0) * ζ.getD j.val 0)) = if i ∈ L then (phaseAt r ζ i).conj else 1 := by
            intro L; induction L with
            | nil => intro _; rfl
            | cons x xs ihL =>
              intro hnd; rw [List.nodup_cons] at hnd; rw [prodC_cons, ihL hnd.2]
              by_cases hix : i = x
              · subst hix; simp only [ite_true, h3conj, List.mem_cons_self, hnd.1, ite_false, C.mul_one]
              · simp only [hix, ite_false, Nat.zero_mul, phase4_zero, C.one_mul, List.mem_cons, false_or]
          rw [hsingle (List.finRange r) (List.nodup_finRange r), ite_eq_left_of_eq_true _ _ (eq_true (List.mem_finRange i))]
        have hchi_split : primRoot q (freqDot q r n ω (freqFunc ((v, SignedSlot.neg i) :: tl))) =
            chiG q n (fun c => (q - ω i c % q) % q) v * primRoot q (freqDot q r n ω (freqFunc tl)) := by
          unfold chiG
          rw [← primRoot_add, ← primRoot_mod hq_pos (freqDot _ _ _ _ _), ← primRoot_mod hq_pos (vecDot _ _ _ _ + freqDot _ _ _ _ _)]
          congr 1
          unfold freqDot
          rw [foldl_add_mod_zero_eq_sum_mod, Nat.add_mod (vecDot q n _ v), foldl_add_mod_zero_eq_sum_mod, ← Nat.add_mod]
          have hneg_swap : ∀ a b : Nat, (a * ((q - b % q) % q)) % q = (((q - a % q) % q) * b) % q := by
            intro a b
            have ha : a % q < q := Nat.mod_lt a hq_pos
            have hb : b % q < q := Nat.mod_lt b hq_pos
            rw [Nat.mul_mod a ((q - b % q) % q), Nat.mod_mod,
                Nat.mul_mod ((q - a % q) % q) b, Nat.mod_mod]
            by_cases ha0 : a % q = 0
            · simp [ha0]
            · by_cases hb0 : b % q = 0
              · simp [hb0]
              · rw [Nat.mod_eq_of_lt (by omega : q - b % q < q), Nat.mod_eq_of_lt (by omega : q - a % q < q)]
                have h1 : (a % q) * (q - b % q) + (a % q) * (b % q) = (a % q) * q := by
                  rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hb)]
                have h2 : (q - a % q) * (b % q) + (a % q) * (b % q) = q * (b % q) := by
                  rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt ha)]
                have hm1 : ((a % q) * (q - b % q) + (a % q) * (b % q)) % q = 0 := by rw [h1, Nat.mul_mod_left]
                have hm2 : ((q - a % q) * (b % q) + (a % q) * (b % q)) % q = 0 := by rw [h2, Nat.mul_mod_right]
                rw [Nat.add_mod] at hm1 hm2
                let x := ((a % q) * (q - b % q)) % q
                let y := ((q - a % q) * (b % q)) % q
                let z := ((a % q) * (b % q)) % q
                have hxlt : x < q := Nat.mod_lt _ hq_pos
                have hylt : y < q := Nat.mod_lt _ hq_pos
                have hzlt : z < q := Nat.mod_lt _ hq_pos
                have hx0 : (x + z) % q = 0 := hm1
                have hy0 : (y + z) % q = 0 := hm2
                change x = y
                by_cases hz0 : z = 0
                · rw [hz0, Nat.add_zero, Nat.mod_eq_of_lt hxlt] at hx0
                  rw [hz0, Nat.add_zero, Nat.mod_eq_of_lt hylt] at hy0
                  omega
                · have hxq : x + z = q := by
                    by_cases hltq : x + z < q
                    · rw [Nat.mod_eq_of_lt hltq] at hx0; omega
                    · have hs : (x + z - q) % q = 0 := by
                        have := Nat.mod_eq_sub_mod (a := x + z) (b := q) (by omega); omega
                      rw [Nat.mod_eq_of_lt (by omega : x + z - q < q)] at hs; omega
                  have hyq : y + z = q := by
                    by_cases hltq : y + z < q
                    · rw [Nat.mod_eq_of_lt hltq] at hy0; omega
                    · have hs : (y + z - q) % q = 0 := by
                        have := Nat.mod_eq_sub_mod (a := y + z) (b := q) (by omega); omega
                      rw [Nat.mod_eq_of_lt (by omega : y + z - q < q)] at hs; omega
                  omega
          have hcoord : ∀ j : Fin r,
              vecDot q n (ω j) (freqFunc ((v, SignedSlot.neg i) :: tl) j) % q =
              ((if i = j then vecDot q n (fun c => (q - ω i c % q) % q) v else 0) + vecDot q n (ω j) (freqFunc tl j)) % q := by
            intro j
            unfold vecDot
            rw [foldl_add_mod_zero_eq_sum_mod]
            by_cases hij : i = j
            · subst hij
              rw [ite_eq_left rfl, Nat.add_mod, foldl_add_mod_zero_eq_sum_mod, foldl_add_mod_zero_eq_sum_mod, ← Nat.add_mod]
              have hsum_add : ∀ (L : List (Fin n)) (f1 f2 : Fin n → Nat),
                  (L.map (fun c => f1 c + f2 c)).sum = (L.map f1).sum + (L.map f2).sum := by
                intro L f1 f2; induction L with | nil => simp | cons _ _ ihl => simp [ihl]; omega
              have hmod_sum : ∀ (L : List (Fin n)) (f1 f2 : Fin n → Nat),
                  (∀ c ∈ L, f1 c % q = f2 c % q) → (L.map f1).sum % q = (L.map f2).sum % q := by
                intro L f1 f2 hm; induction L with
                | nil => rfl
                | cons _ _ ihl => simp only [List.map_cons, List.sum_cons]; rw [Nat.add_mod, hm _ (List.mem_cons_self ..), ihl (fun y hy => hm y (List.mem_cons_of_mem _ hy)), ← Nat.add_mod]
              rw [← hsum_add]
              apply hmod_sum; intro c _
              rw [hff i c, ite_eq_left rfl, Nat.mul_add, Nat.add_mod, hneg_swap (ω i c) (v c), ← Nat.add_mod]
            · simp only [hij, ite_false, Nat.zero_add]
              rw [foldl_add_mod_zero_eq_sum_mod]
              congr 1; congr 1; apply List.map_congr_left; intro c _; rw [hff j c, ite_eq_right hij, Nat.zero_add]
          have hmod_r : ∀ (L : List (Fin r)) (f1 f2 : Fin r → Nat),
              (∀ j ∈ L, f1 j % q = f2 j % q) → (L.map f1).sum % q = (L.map f2).sum % q := by
            intro L f1 f2 hm; induction L with
            | nil => rfl
            | cons _ _ ihl => simp only [List.map_cons, List.sum_cons]; rw [Nat.add_mod, hm _ (List.mem_cons_self ..), ihl (fun y hy => hm y (List.mem_cons_of_mem _ hy)), ← Nat.add_mod]
          rw [hmod_r (List.finRange r) _ _ (fun j _ => hcoord j)]
          have hsum_add : ∀ (L : List (Fin r)) (f1 f2 : Fin r → Nat),
              (L.map (fun j => f1 j + f2 j)).sum = (L.map f1).sum + (L.map f2).sum := by
            intro L f1 f2; induction L with | nil => simp | cons _ _ ihl => simp [ihl]; omega
          rw [hsum_add]
          have hsingle_sum : ∀ (L : List (Fin r)), L.Nodup →
              (L.map (fun j => if i = j then vecDot q n (fun c => (q - ω i c % q) % q) v else 0)).sum =
              if i ∈ L then vecDot q n (fun c => (q - ω i c % q) % q) v else 0 := by
            intro L; induction L with
            | nil => intro _; simp
            | cons x xs ihl =>
              intro hnd; rw [List.nodup_cons] at hnd
              simp only [List.map_cons, List.sum_cons, ihl hnd.2]
              by_cases hix : i = x
              · subst hix; simp [hnd.1]
              · simp [hix]
          rw [hsingle_sum (List.finRange r) (List.nodup_finRange r), ite_eq_left_of_eq_true _ _ (eq_true (List.mem_finRange i))]
        simp only [slotFactorC, hep, Rat.pow_succ, C.ofRat_mul_eq]
        rw [hphase_split, hchi_split]
        rw [C.mul_comm (C.ofRat (eps r ^ epsPow tl)) (C.ofRat (eps r))]
        rw [C_mul_four_comm (C.ofRat (eps r)) ((phaseAt r ζ i).conj * chiG q n (fun c => (q - ω i c % q) % q) v)
            (C.ofRat (eps r ^ epsPow tl)) (prodC (List.finRange r) (fun j => phase4 (phaseExp tl j * ζ.getD j.val 0)) * primRoot q (freqDot q r n ω (freqFunc tl)))]
        congr 1
        exact C_mul_four_comm _ _ _ _
  -- Now average `prodC U fValC` over `(t, ζ, ω)` using `sumC_phaseTuples_orthog` and `domMeasure_char_rat`!
  have hterm_rat : ∀ ms ∈ allSlotMaps r U.length, ∃ qms : Rat,
      sumC (tuplesMod q (r * n)) (fun w =>
        C.ofRat (domMeasure (tuplesMod q (r * n)) (allShiftKernels q r n) w) *
        sumC (tuplesMod 4 r) (fun ζ => prodC (List.zip U ms) (fun pair => slotFactorC q r n (freqAt r n w) ζ pair.1 pair.2))) =
      C.ofRat qms := by
    intro ms _
    let P := List.zip U ms
    have hZ_sum : ∀ w, sumC (tuplesMod 4 r) (fun ζ => prodC P (fun pair => slotFactorC q r n (freqAt r n w) ζ pair.1 pair.2)) =
        C.ofRat ((eps r) ^ epsPow P * (if (List.finRange r).all (fun j => decide (phaseExp P j % 4 = 0)) then ((4 ^ r : Nat) : Rat) else 0)) *
        primRoot q (freqDot q r n (freqAt r n w) (freqFunc P)) := by
      intro w
      rw [sumC_congr (fun ζ _ => hprod_factor P (freqAt r n w) ζ)]
      rw [sumC_mul_left, sumC_mul_right, sumC_phaseTuples_orthog r (phaseExp P)]
      rw [← C.mul_assoc]
      congr 1
      by_cases hall : (List.finRange r).all (fun j => decide (phaseExp P j % 4 = 0)) = true
      · simp only [hall, ite_true, C.ofRat_mul_eq]
      · have hf := Bool.eq_false_iff.mpr hall
        simp only [hf, Bool.false_eq_true, ite_false, Rat.mul_zero, C.mul_zero]; rfl
    obtain ⟨qw, hqw⟩ := domMeasure_char_rat (r := r) (n := n) hq (freqFunc P)
    let cZ : Rat := (eps r) ^ epsPow P * (if (List.finRange r).all (fun j => decide (phaseExp P j % 4 = 0)) then ((4 ^ r : Nat) : Rat) else 0)
    refine ⟨cZ * qw, ?_⟩
    have hstep : sumC (tuplesMod q (r * n)) (fun w =>
          C.ofRat (domMeasure (tuplesMod q (r * n)) (allShiftKernels q r n) w) *
          sumC (tuplesMod 4 r) (fun ζ => prodC P (fun pair => slotFactorC q r n (freqAt r n w) ζ pair.1 pair.2))) =
        C.ofRat cZ * sumC (tuplesMod q (r * n)) (fun w =>
          C.ofRat (domMeasure (tuplesMod q (r * n)) (allShiftKernels q r n) w) *
          primRoot q (freqDot q r n (freqAt r n w) (freqFunc P))) := by
      rw [← sumC_mul_left]
      apply sumC_congr; intro w _
      rw [hZ_sum w, ← C.mul_assoc, C.mul_comm _ (C.ofRat cZ), C.mul_assoc]
    rw [hstep, hqw, ← C.ofRat_mul_eq]
  have hsum_ms : ∀ (L : List (List (SignedSlot r))), (∀ ms ∈ L, ∃ qms : Rat,
        sumC (tuplesMod q (r * n)) (fun w =>
          C.ofRat (domMeasure (tuplesMod q (r * n)) (allShiftKernels q r n) w) *
          sumC (tuplesMod 4 r) (fun ζ => prodC (List.zip U ms) (fun pair => slotFactorC q r n (freqAt r n w) ζ pair.1 pair.2))) =
        C.ofRat qms) →
      ∃ qtot : Rat, sumC L (fun ms =>
        sumC (tuplesMod q (r * n)) (fun w =>
          C.ofRat (domMeasure (tuplesMod q (r * n)) (allShiftKernels q r n) w) *
          sumC (tuplesMod 4 r) (fun ζ => prodC (List.zip U ms) (fun pair => slotFactorC q r n (freqAt r n w) ζ pair.1 pair.2)))) =
      C.ofRat qtot := by
    intro L; induction L with
    | nil => intro _; exact ⟨0, rfl⟩
    | cons m ms ihL =>
      intro hL
      obtain ⟨q1, hq1⟩ := hL m (List.mem_cons_self ..)
      obtain ⟨q2, hq2⟩ := ihL (fun x hx => hL x (List.mem_cons_of_mem m hx))
      exact ⟨q1 + q2, by simp only [sumC, hq1, hq2, ← C.ofRat_add_eq]⟩
  obtain ⟨qtot, hqtot⟩ := hsum_ms (allSlotMaps r U.length) hterm_rat
  let Et : Rat := ((r + 1 : Nat) : Rat)⁻¹ * sumRat (tGrid r) (fun t => t ^ U.length)
  refine ⟨(p ^ U.length) * Et * (((4 ^ r : Nat) : Rat)⁻¹ * qtot), ?_⟩
  -- Pull `p^|U|` out of `prodR U (fun v => p * fVal v)`, convert `prodR fVal` to `(prodC fValC).re`, and assemble!
  have hpull_p : ∀ t ω ζ, prodR U (fun v => R.ofRat p * fVal q r n t ω ζ v) =
      R.ofRat (p ^ U.length) * (prodC U (fun v => fValC q r n t ω ζ v)).re := by
    intro t ω ζ
    rw [prodR_mul, prodR_const]
    have hpowR : ∀ k : Nat, R.pow (R.ofRat p) k = R.ofRat (p ^ k) := fun k => by
      induction k with
      | zero => simp [R.pow, Rat.pow_zero]; rfl
      | succ k ihk => rw [Rat.pow_succ]; change R.pow (R.ofRat p) k * R.ofRat p = R.ofRat (p ^ k * p); rw [ihk, R.ofRat_mul]
    rw [hpowR U.length]; congr 1
    have hprodC : prodC U (fun v => fValC q r n t ω ζ v) = C.ofR (prodR U (fun v => fVal q r n t ω ζ v)) := by
      rw [← prodC_ofR]; exact prodC_congr (fun v _ => fValC_eq_ofR q r n t ω ζ v)
    rw [hprodC]; rfl
  rw [avgAll_congr q r n (G := fun t ω ζ => R.ofRat (p ^ U.length) * (prodC U (fun v => fValC q r n t ω ζ v)).re)
      (fun t _ w _ ζ _ => hpull_p t (freqAt r n w) ζ), avgAll_mul_left]
  -- Evaluate `avgAll (fun t ω ζ => (prodC U fValC).re)`!
  have havg_prod : avgAll q r n (fun t ω ζ => (prodC U (fun v => fValC q r n t ω ζ v)).re) =
      R.ofRat (Et * (((4 ^ r : Nat) : Rat)⁻¹ * qtot)) := by
    unfold avgAll avgW avgT avgZ
    -- Factor out `t^|U|` inside `sumR (tGrid r)`!
    have h1 : ∀ w, R.ofRat (((r + 1 : Nat) : Rat)⁻¹) * sumR (tGrid r) (fun t =>
          R.ofRat (((4 ^ r : Nat) : Rat)⁻¹) * sumR (tuplesMod 4 r) (fun ζ =>
            (prodC U (fun v => fValC q r n t (freqAt r n w) ζ v)).re)) =
        R.ofRat Et * (R.ofRat (((4 ^ r : Nat) : Rat)⁻¹) *
          (sumC (tuplesMod 4 r) (fun ζ => sumC (allSlotMaps r U.length) (fun ms =>
            prodC (List.zip U ms) (fun pair => slotFactorC q r n (freqAt r n w) ζ pair.1 pair.2)))).re) := by
      intro w
      have hinner : ∀ t, sumR (tuplesMod 4 r) (fun ζ => (prodC U (fun v => fValC q r n t (freqAt r n w) ζ v)).re) =
          R.ofRat (t ^ U.length) * (sumC (tuplesMod 4 r) (fun ζ => sumC (allSlotMaps r U.length) (fun ms =>
            prodC (List.zip U ms) (fun pair => slotFactorC q r n (freqAt r n w) ζ pair.1 pair.2)))).re := by
        intro t
        rw [← sumC_re, sumC_congr (fun ζ _ => prodC_fValC_expand hq_pos t (freqAt r n w) ζ U),
            sumC_mul_left, C.ofRat_mul_re]
      rw [sumR_congr (fun t _ => by rw [hinner t, ← R.mul_assoc, R.mul_comm _ (R.ofRat (t ^ U.length)), R.mul_assoc]),
          sumR_mul_right, ← R.mul_assoc, sumR_ofRat, ← R.ofRat_mul]
    have h1' : ∀ w, R.ofRat (domMeasure (tuplesMod q (r * n)) (allShiftKernels q r n) w) *
          (R.ofRat (((r + 1 : Nat) : Rat)⁻¹) * sumR (tGrid r) (fun t =>
            R.ofRat (((4 ^ r : Nat) : Rat)⁻¹) * sumR (tuplesMod 4 r) (fun ζ =>
              (prodC U (fun v => fValC q r n t (freqAt r n w) ζ v)).re))) =
        R.ofRat Et * (R.ofRat (((4 ^ r : Nat) : Rat)⁻¹) *
          (R.ofRat (domMeasure (tuplesMod q (r * n)) (allShiftKernels q r n) w) *
            (sumC (tuplesMod 4 r) (fun ζ => sumC (allSlotMaps r U.length) (fun ms =>
              prodC (List.zip U ms) (fun pair => slotFactorC q r n (freqAt r n w) ζ pair.1 pair.2)))).re)) := by
      intro w
      rw [h1 w]
      let a := R.ofRat (domMeasure (tuplesMod q (r * n)) (allShiftKernels q r n) w)
      let b := R.ofRat Et
      let c := R.ofRat (((4 ^ r : Nat) : Rat)⁻¹)
      let x := (sumC (tuplesMod 4 r) (fun ζ => sumC (allSlotMaps r U.length) (fun ms =>
        prodC (List.zip U ms) (fun pair => slotFactorC q r n (freqAt r n w) ζ pair.1 pair.2)))).re
      calc a * (b * (c * x)) = (a * b) * (c * x) := (R.mul_assoc a b (c * x)).symm
        _ = (b * a) * (c * x) := by rw [R.mul_comm a b]
        _ = b * (a * (c * x)) := R.mul_assoc b a (c * x)
        _ = b * ((a * c) * x) := by rw [← R.mul_assoc a c x]
        _ = b * ((c * a) * x) := by rw [R.mul_comm a c]
        _ = b * (c * (a * x)) := by rw [R.mul_assoc c a x]
    rw [sumR_congr (fun w _ => h1' w), sumR_mul_left, sumR_mul_left]
    have hW_C : sumR (tuplesMod q (r * n)) (fun w =>
          R.ofRat (domMeasure (tuplesMod q (r * n)) (allShiftKernels q r n) w) *
          (sumC (tuplesMod 4 r) (fun ζ => sumC (allSlotMaps r U.length) (fun ms =>
            prodC (List.zip U ms) (fun pair => slotFactorC q r n (freqAt r n w) ζ pair.1 pair.2)))).re) =
        (sumC (allSlotMaps r U.length) (fun ms =>
          sumC (tuplesMod q (r * n)) (fun w =>
            C.ofRat (domMeasure (tuplesMod q (r * n)) (allShiftKernels q r n) w) *
            sumC (tuplesMod 4 r) (fun ζ =>
              prodC (List.zip U ms) (fun pair => slotFactorC q r n (freqAt r n w) ζ pair.1 pair.2))))).re := by
      rw [sumC_swap, sumC_re]
      apply sumR_congr; intro w _
      rw [← C.ofRat_mul_re, sumC_swap, sumC_mul_left]
    rw [hW_C, hqtot]
    change R.ofRat Et * (R.ofRat (((4 ^ r : Nat) : Rat)⁻¹) * R.ofRat qtot) = _
    rw [← R.ofRat_mul, ← R.ofRat_mul]
  rw [havg_prod, ← R.ofRat_mul]
  congr 1; grind

/-- Constructive choice of the exact rational raw unmasked moment `E[∏_{v ∈ U} p f_v]`
    (uses standard `Classical.choice` only — audited in `VerifyAxioms.lean`). -/
noncomputable def rawMomentRat {q r n : Nat} (hq : 3 ≤ q) (V : List (Fin n → Nat)) (p : Rat) (U : List Nat) : Rat :=
  Classical.choose (moment_is_rational (r := r) (n := n) hq p (U.map (fun idx => V.getD idx (fun _ => 0))))

theorem rawMomentRat_spec {q r n : Nat} (hq : 3 ≤ q) (V : List (Fin n → Nat)) (p : Rat) (U : List Nat) :
    R.ofRat (rawMomentRat (r := r) hq V p U) =
      avgAll q r n (fun t ω ζ => prodR U (fun idx => R.ofRat p * fVal q r n t ω ζ (V.getD idx (fun _ => 0)))) := by
  unfold rawMomentRat
  have h := (Classical.choose_spec (moment_is_rational (r := r) (n := n) hq p (U.map (fun idx => V.getD idx (fun _ => 0))))).symm
  rw [h]
  apply avgAll_congr; intro t _ w _ ζ _
  have hmp : ∀ (L : List Nat), prodR (L.map (fun idx => V.getD idx (fun _ => 0))) (fun v => R.ofRat p * fVal q r n t (freqAt r n w) ζ v) =
      prodR L (fun idx => R.ofRat p * fVal q r n t (freqAt r n w) ζ (V.getD idx (fun _ => 0))) := by
    intro L; induction L with | nil => rfl | cons _ _ ih => simp only [List.map_cons, prodR, ih]
  exact hmp U

/-- Masked exact rational moment functional `y_U = 1_{no group 3-AP in U} * rawMomentRat U`. -/
noncomputable def maskedMomentRat {q r n : Nat} (hq : 3 ≤ q) (V : List (Fin n → Nat)) (p : Rat) (U : List Nat) : Rat :=
  if hasGroup3AP q n V U then 0 else rawMomentRat (r := r) hq V p U

theorem maskedMomentRat_nil {q r n : Nat} (hq : 3 ≤ q) (V : List (Fin n → Nat)) (p : Rat) :
    maskedMomentRat (r := r) hq V p [] = 1 := by
  have h3 : hasGroup3AP q n V [] = false := by simp [hasGroup3AP]
  unfold maskedMomentRat; simp only [h3, Bool.false_eq_true, ite_false]
  apply R.ofRat_inj_eq
  rw [rawMomentRat_spec (r := r)]
  simp only [prodR_nil]
  rw [avgAll_const hq 1]; rfl

theorem maskedMomentRat_nonneg {q r n : Nat} (hq : 3 ≤ q) (hr : 1 ≤ r) (V : List (Fin n → Nat))
    {p : Rat} (hp0 : 0 ≤ p) (U : List Nat) :
    0 ≤ maskedMomentRat (r := r) hq V p U := by
  unfold maskedMomentRat
  by_cases h3 : hasGroup3AP q n V U = true
  · simp only [h3, ite_true]; exact Rat.le_refl
  · have hf := Bool.eq_false_iff.mpr h3
    simp only [hf, Bool.false_eq_true, ite_false]
    apply (R.ofRat_le_iff 0 _).mp
    rw [rawMomentRat_spec (r := r), R_ofRat_zero]
    apply avgAll_nonneg hq; intro t ht w _ ζ _
    exact prodR_nonneg (fun idx _ => R.mul_nonneg ((R.ofRat_le_iff 0 p).mpr hp0)
      (R.le_trans ((R.ofRat_le_iff 0 ((1 : Rat) / 3)).mpr (by grind)) (fVal_bounds (q := q) hr ht (freqAt r n w) ζ _).1))

theorem maskedMomentRat_singleton {q r n : Nat} (hq : 3 ≤ q) (hr : 1 ≤ r)
    (V : List (Fin n → Nat)) (p : Rat) (i : Nat) :
    maskedMomentRat (r := r) hq V p [i] = ((3 : Rat) / 4) * p := by
  have h3 : hasGroup3AP q n V [i] = false := by
    unfold hasGroup3AP; simp
  unfold maskedMomentRat; simp only [h3, Bool.false_eq_true, ite_false]
  apply R.ofRat_inj_eq
  rw [rawMomentRat_spec (r := r)]
  have h1 : avgAll q r n (fun t ω ζ => prodR [i] (fun idx => R.ofRat p * fVal q r n t ω ζ (V.getD idx (fun _ => 0)))) =
      R.ofRat p * avgAll q r n (fun t ω ζ => fVal q r n t ω ζ (V.getD i (fun _ => 0))) := by
    rw [← avgAll_mul_left]
    exact avgAll_congr q r n (fun t _ w _ ζ _ => by simp [prodR, R.mul_one])
  rw [h1, avgAll_singleton hq hr, ← R.ofRat_mul]
  congr 1; grind

/-! ## Section 3. Division-Free Unmasked Gram Overlap Identity & Fixed-Overlap Energy Bound -/

theorem mem_interSorted_iff : ∀ {A B : List Nat} {z : Nat},
    A.Pairwise (· < ·) → B.Pairwise (· < ·) →
    (z ∈ interSorted A B ↔ z ∈ A ∧ z ∈ B) := by
  intro A; induction A with
  | nil => intro B z _ _; simp [interSorted]
  | cons x xs ihA =>
    intro B; induction B with
    | nil => intro z _ _; simp [interSorted]
    | cons y ys ihB =>
      intro z hA hB
      rw [List.pairwise_cons] at hA hB
      unfold interSorted
      by_cases hxy : x < y
      · simp only [hxy, ite_true]
        rw [ihA hA.2 (List.pairwise_cons.mpr hB)]
        simp only [List.mem_cons]
        constructor
        · rintro ⟨hzxs, hzB⟩; exact ⟨Or.inr hzxs, hzB⟩
        · rintro ⟨hz1 | hzxs, hz2 | hzys⟩
          · omega
          · subst hz1; have := hB.1 z hzys; omega
          · exact ⟨hzxs, Or.inl hz2⟩
          · exact ⟨hzxs, Or.inr hzys⟩
      · by_cases hyx : y < x
        · simp only [hxy, hyx, ite_false, ite_true]
          rw [ihB (List.pairwise_cons.mpr hA) hB.2]
          simp only [List.mem_cons]
          constructor
          · rintro ⟨hzA, hzys⟩; exact ⟨hzA, Or.inr hzys⟩
          · rintro ⟨hz1 | hzxs, hz2 | hzys⟩
            · omega
            · exact ⟨Or.inl hz1, hzys⟩
            · subst hz2; have := hA.1 z hzxs; omega
            · exact ⟨Or.inr hzxs, hzys⟩
        · have heq : x = y := by omega
          subst heq
          simp only [hxy, ite_false, List.mem_cons]
          rw [ihA hA.2 hB.2]
          constructor
          · rintro (rfl | ⟨hzxs, hzys⟩)
            · exact ⟨Or.inl rfl, Or.inl rfl⟩
            · exact ⟨Or.inr hzxs, Or.inr hzys⟩
          · rintro ⟨hz1 | hzxs, hz2 | hzys⟩
            · exact Or.inl hz1
            · exact Or.inl hz1
            · exact Or.inl hz2
            · exact Or.inr ⟨hzxs, hzys⟩

theorem interSorted_pairwise : ∀ {A B : List Nat},
    A.Pairwise (· < ·) → B.Pairwise (· < ·) → (interSorted A B).Pairwise (· < ·) := by
  intro A; induction A with
  | nil => intro B _ _; simp [interSorted]
  | cons x xs ihA =>
    intro B; induction B with
    | nil => intro _ _; simp [interSorted]
    | cons y ys ihB =>
      intro hA hB
      rw [List.pairwise_cons] at hA hB
      unfold interSorted
      by_cases hxy : x < y
      · simp only [hxy, ite_true]; exact ihA hA.2 (List.pairwise_cons.mpr hB)
      · by_cases hyx : y < x
        · simp only [hxy, hyx, ite_false, ite_true]; exact ihB (List.pairwise_cons.mpr hA) hB.2
        · have heq : x = y := by omega
          subst heq
          simp only [hxy, ite_false, List.pairwise_cons]
          exact ⟨fun z hz => hA.1 z ((mem_interSorted_iff hA.2 hB.2).mp hz).1, ihA hA.2 hB.2⟩

theorem mem_diffSorted_iff : ∀ {A B : List Nat} {z : Nat},
    A.Pairwise (· < ·) → B.Pairwise (· < ·) →
    (z ∈ diffSorted A B ↔ z ∈ A ∧ z ∉ B) := by
  intro A; induction A with
  | nil => intro B z _ _; simp [diffSorted]
  | cons x xs ihA =>
    intro B; induction B with
    | nil => intro z _ _; simp [diffSorted]
    | cons y ys ihB =>
      intro z hA hB
      rw [List.pairwise_cons] at hA hB
      unfold diffSorted
      by_cases hxy : x < y
      · simp only [hxy, ite_true, List.mem_cons]
        rw [ihA hA.2 (List.pairwise_cons.mpr hB)]
        constructor
        · rintro (hzx | ⟨hzxs, hzn⟩)
          · subst hzx; exact ⟨Or.inl rfl, fun h => by
              rcases h with hzy | hys
              · omega
              · have := hB.1 z hys; omega⟩
          · exact ⟨Or.inr hzxs, fun h => hzn (List.mem_cons.mpr h)⟩
        · rintro ⟨hzx | hzxs, hzn⟩
          · exact Or.inl hzx
          · exact Or.inr ⟨hzxs, fun h => hzn (List.mem_cons.mp h)⟩
      · by_cases hyx : y < x
        · simp only [hxy, hyx, ite_false, ite_true]
          rw [ihB (List.pairwise_cons.mpr hA) hB.2]
          simp only [List.mem_cons]
          constructor
          · rintro ⟨hzA, hnys⟩
            refine ⟨hzA, fun h => ?_⟩
            rcases h with hzy | hys
            · subst hzy
              rcases hzA with hzx | hxs
              · omega
              · have := hA.1 z hxs; omega
            · exact hnys hys
          · rintro ⟨hzA, hnB⟩
            exact ⟨hzA, fun hys => hnB (Or.inr hys)⟩
        · have heq : x = y := by omega
          subst heq
          simp only [hxy, ite_false]
          rw [ihA hA.2 hB.2]
          simp only [List.mem_cons]
          constructor
          · rintro ⟨hzxs, hnys⟩
            have hzx : z ≠ x := fun h => by subst h; exact Nat.lt_irrefl z (hA.1 z hzxs)
            exact ⟨Or.inr hzxs, fun h => by rcases h with hzx' | hys; exact hzx hzx'; exact hnys hys⟩
          · rintro ⟨hzx | hzxs, hnB⟩
            · exact absurd (Or.inl hzx) hnB
            · exact ⟨hzxs, fun hys => hnB (Or.inr hys)⟩

theorem diffSorted_pairwise : ∀ {A B : List Nat},
    A.Pairwise (· < ·) → B.Pairwise (· < ·) → (diffSorted A B).Pairwise (· < ·) := by
  intro A; induction A with
  | nil => intro B _ _; simp [diffSorted]
  | cons x xs ihA =>
    intro B; induction B with
    | nil => intro hA _; simpa [diffSorted] using hA
    | cons y ys ihB =>
      intro hA hB
      rw [List.pairwise_cons] at hA hB
      unfold diffSorted
      by_cases hxy : x < y
      · simp only [hxy, ite_true, List.pairwise_cons]
        exact ⟨fun z hz => hA.1 z ((mem_diffSorted_iff hA.2 (List.pairwise_cons.mpr hB)).mp hz).1,
               ihA hA.2 (List.pairwise_cons.mpr hB)⟩
      · by_cases hyx : y < x
        · simp only [hxy, hyx, ite_false, ite_true]
          exact ihB (List.pairwise_cons.mpr hA) hB.2
        · have heq : x = y := by omega
          subst heq
          simp only [hxy, ite_false]
          exact ihA hA.2 hB.2

theorem diffSorted_length_add {A B : List Nat} (hA : A.Pairwise (· < ·)) (hB : B.Pairwise (· < ·))
    (hsub : ∀ z ∈ B, z ∈ A) : (diffSorted A B).length + B.length = A.length := by
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => simp [diffSorted]
    | cons y _ => exact absurd (hsub y (List.mem_cons_self ..)) (List.not_mem_nil)
  | cons x xs ih =>
    cases B with
    | nil => simp [diffSorted]
    | cons y ys =>
      rw [List.pairwise_cons] at hA hB
      have hyA := hsub y (List.mem_cons_self ..)
      simp only [List.mem_cons] at hyA
      rcases hyA with rfl | hyxs
      · simp only [diffSorted, Nat.lt_irrefl, ite_false, List.length_cons]
        have hsub' : ∀ z ∈ ys, z ∈ xs := fun z hz => by
          rcases List.mem_cons.mp (hsub z (List.mem_cons_of_mem y hz)) with hzy | hxs
          · subst hzy; exact absurd (hB.1 z hz) (Nat.lt_irrefl z)
          · exact hxs
        have := ih hA.2 hB.2 hsub'; omega
      · have hxy : x < y := hA.1 y hyxs
        simp only [diffSorted, hxy, ite_true, List.length_cons]
        have hsub' : ∀ z ∈ y :: ys, z ∈ xs := fun z hz => by
          rcases List.mem_cons.mp (hsub z hz) with hzx | hxs
          · subst hzx
            rcases List.mem_cons.mp hz with hzy | hys
            · omega
            · have := hB.1 z hys; omega
          · exact hxs
        have := ih hA.2 (List.pairwise_cons.mpr hB) hsub'
        simp only [List.length_cons] at this; omega

/-- All sublists (power set) of a list `L`. -/
def powerSublists {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => powerSublists xs ++ (powerSublists xs).map (x :: ·)

theorem mem_powerSublists_iff {α : Type} : ∀ {L H : List α},
    H ∈ powerSublists L ↔ H.Sublist L := by
  intro L; induction L with
  | nil =>
    intro H; simp only [powerSublists, List.mem_singleton]
    constructor
    · rintro rfl; exact List.Sublist.slnil
    · intro h; cases h; rfl
  | cons x xs ih =>
    intro H; simp only [powerSublists, List.mem_append, List.mem_map, ih]
    constructor
    · rintro (h | ⟨H', h', rfl⟩)
      · exact List.Sublist.cons x h
      · exact List.Sublist.cons_cons x h'
    · intro h; cases h with
      | cons _ h' => exact Or.inl h'
      | cons_cons _ h' => exact Or.inr ⟨_, h', rfl⟩

theorem powerSublists_nodup {α : Type} : ∀ {L : List α}, L.Nodup → (powerSublists L).Nodup := by
  have hnodup_map : ∀ {β γ : Type} {f : β → γ} (hf : ∀ a b, f a = f b → a = b) {M : List β},
      M.Nodup → (M.map f).Nodup := by
    intro _ _ f hf M; induction M with
    | nil => intro _; exact List.nodup_nil
    | cons a as ihM =>
      intro hnd; rw [List.nodup_cons] at hnd; simp only [List.map_cons, List.nodup_cons]
      exact ⟨fun hm => by rw [List.mem_map] at hm; obtain ⟨b, hb, heq⟩ := hm; exact hnd.1 (hf b a heq ▸ hb), ihM hnd.2⟩
  intro L; induction L with
  | nil => intro _; simp [powerSublists]
  | cons x xs ih =>
    intro hnd; rw [List.nodup_cons] at hnd
    simp only [powerSublists, List.nodup_append]
    refine ⟨ih hnd.2, hnodup_map (fun _ _ h => (List.cons.inj h).2) (ih hnd.2), ?_⟩
    intro A hA B hB heq
    rw [List.mem_map] at hB; obtain ⟨B', _, rfl⟩ := hB
    rw [heq] at hA
    have hsub := mem_powerSublists_iff.mp hA
    exact hnd.1 (hsub.subset (List.mem_cons_self ..))

/-- **Division-Free Algebraic Overlap Identity** (the 10-line heart of eq:gram!):
    For any `a : Nat → R` and strictly sorted `I, J : List Nat`,
    `∏_{v ∈ I ∪ J} a(v) = ∑_{H ⊆ I ∩ J} (∏_{v ∈ H} a(v)(1 - a(v))) (∏_{u ∈ I \ H} a(u)) (∏_{w ∈ J \ H} a(w))`! -/
theorem prodR_union_overlap_expand (a : Nat → R) {I J : List Nat}
    (hI : I.Pairwise (· < ·)) (hJ : J.Pairwise (· < ·)) :
    prodR (unionSorted I J) a =
      sumR (powerSublists (interSorted I J)) (fun H =>
        prodR H (fun v => a v * (1 - a v)) * prodR (diffSorted I H) a * prodR (diffSorted J H) a) := by
  -- Prove generalized identity for ANY strictly sorted `K, A, B` with `K ⊆ A ∩ B`!
  have hgen : ∀ (K A B : List Nat), K.Pairwise (· < ·) → A.Pairwise (· < ·) → B.Pairwise (· < ·) →
      (∀ z ∈ K, z ∈ A ∧ z ∈ B) →
      sumR (powerSublists K) (fun H =>
        prodR H (fun v => a v * (1 - a v)) * prodR (diffSorted A H) a * prodR (diffSorted B H) a) =
      prodR K a * prodR (diffSorted A K) a * prodR (diffSorted B K) a := by
    intro K; induction K with
    | nil =>
      intro A B _ _ _ _
      simp only [powerSublists, sumR, prodR, R.one_mul, R.add_zero]
    | cons x xs ih =>
      intro A B hK hA hB hKsub
      rw [List.pairwise_cons] at hK
      have hmap : ∀ {α β : Type} (L : List α) (F : α → β) (g : β → R),
          sumR (L.map F) g = sumR L (fun z => g (F z)) := by
        intro _ _ L F g; induction L with | nil => rfl | cons _ _ ihl => simp [sumR, ihl]
      simp only [powerSublists, sumR_append, hmap]
      have hx_pw : ([x] : List Nat).Pairwise (· < ·) := List.pairwise_singleton _ _
      let A' := diffSorted A [x]
      let B' := diffSorted B [x]
      have hA'pw : A'.Pairwise (· < ·) := diffSorted_pairwise hA hx_pw
      have hB'pw : B'.Pairwise (· < ·) := diffSorted_pairwise hB hx_pw
      have hxAB := hKsub x (List.mem_cons_self ..)
      have hxs_sub : ∀ z ∈ xs, z ∈ A' ∧ z ∈ B' := fun z hz => by
        have h1 := hKsub z (List.mem_cons_of_mem x hz)
        have hne : z ≠ x := Nat.ne_of_gt (hK.1 z hz)
        exact ⟨(mem_diffSorted_iff hA hx_pw).mpr ⟨h1.1, by simp [hne]⟩,
               (mem_diffSorted_iff hB hx_pw).mpr ⟨h1.2, by simp [hne]⟩⟩
      have hdiff_eq : ∀ (C : List Nat) (hC : C.Pairwise (· < ·)) (H : List Nat) (hH : H.Sublist xs),
          diffSorted C (x :: H) = diffSorted (diffSorted C [x]) H := by
        intro C hC H hH
        have hHpw : H.Pairwise (· < ·) := hK.2.sublist hH
        have hxHpw : (x :: H).Pairwise (· < ·) :=
          List.pairwise_cons.mpr ⟨fun z hz => hK.1 z (hH.subset hz), hHpw⟩
        have hLpw := diffSorted_pairwise hC hxHpw
        have hRpw := diffSorted_pairwise (diffSorted_pairwise hC hx_pw) hHpw
        have heq_of_mem : ∀ {U1 U2 : List Nat}, U1.Pairwise (· < ·) → U2.Pairwise (· < ·) →
            (∀ z, z ∈ U1 ↔ z ∈ U2) → U1 = U2 := by
          intro U1; induction U1 with
          | nil => intro U2 _ _ h; cases U2 with | nil => rfl | cons u _ => exact absurd ((h u).mpr (List.mem_cons_self ..)) (List.not_mem_nil)
          | cons u us ihU =>
            intro U2 h1 h2 h; cases U2 with
            | nil => exact absurd ((h u).mp (List.mem_cons_self ..)) (List.not_mem_nil)
            | cons v vs =>
              rw [List.pairwise_cons] at h1 h2
              have huv : u = v := by
                rcases List.mem_cons.mp ((h u).mp (List.mem_cons_self ..)) with rfl | hvs
                · rfl
                · rcases List.mem_cons.mp ((h v).mpr (List.mem_cons_self ..)) with rfl | hus
                  · rfl
                  · have := h1.1 v hus; have := h2.1 u hvs; omega
              subst huv; congr 1; apply ihU h1.2 h2.2; intro z
              have hz := h z; simp only [List.mem_cons] at hz
              constructor
              · intro hz1; rcases hz.mp (Or.inr hz1) with rfl | hz2; exact absurd (h1.1 z hz1) (Nat.lt_irrefl z); exact hz2
              · intro hz1; rcases hz.mpr (Or.inr hz1) with rfl | hz2; exact absurd (h2.1 z hz1) (Nat.lt_irrefl z); exact hz2
        apply heq_of_mem hLpw hRpw; intro z
        rw [mem_diffSorted_iff hC hxHpw, mem_diffSorted_iff (diffSorted_pairwise hC hx_pw) hHpw,
            mem_diffSorted_iff hC hx_pw]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro ⟨hzC, hzn⟩
          exact ⟨⟨hzC, fun hzx => hzn (Or.inl hzx)⟩, fun hzH => hzn (Or.inr hzH)⟩
        · rintro ⟨⟨hzC, hzx⟩, hzH⟩
          exact ⟨hzC, fun h => by rcases h with hzx' | h2; exact hzx hzx'; exact hzH h2⟩
      have hpeel : ∀ (C : List Nat) (hC : C.Pairwise (· < ·)) (hxC : x ∈ C) (H : List Nat) (hH : H.Sublist xs),
          prodR (diffSorted C H) a = a x * prodR (diffSorted (diffSorted C [x]) H) a := by
        intro C hC hxC H hH
        rw [← hdiff_eq C hC H hH]
        have hHpw : H.Pairwise (· < ·) := hK.2.sublist hH
        have hxHpw : (x :: H).Pairwise (· < ·) :=
          List.pairwise_cons.mpr ⟨fun z hz => hK.1 z (hH.subset hz), hHpw⟩
        have hx_nin_H : x ∉ H := fun h => Nat.lt_irrefl x (hK.1 x (hH.subset h))
        have h1pw := diffSorted_pairwise hC hHpw
        have h2pw := diffSorted_pairwise hC hxHpw
        have h1nd : (diffSorted C H).Nodup := h1pw.imp (fun h => Nat.ne_of_lt h)
        have h2nd : (x :: diffSorted C (x :: H)).Nodup := by
          rw [List.nodup_cons]
          refine ⟨fun h => ((mem_diffSorted_iff hC hxHpw).mp h).2 (List.mem_cons_self ..),
                  h2pw.imp (fun h => Nat.ne_of_lt h)⟩
        rw [← prodR_cons]
        apply prodR_eq_of_perm _ _ a h1nd h2nd
        intro z
        rw [mem_diffSorted_iff hC hHpw, List.mem_cons, mem_diffSorted_iff hC hxHpw]
        simp only [List.mem_cons]
        constructor
        · rintro ⟨hzC, hznH⟩
          by_cases hzx : z = x
          · exact Or.inl hzx
          · exact Or.inr ⟨hzC, fun h => by rcases h with rfl | hzH; exact hzx rfl; exact hznH hzH⟩
        · rintro (rfl | ⟨hzC, hzn⟩)
          · exact ⟨hxC, hx_nin_H⟩
          · exact ⟨hzC, fun hzH => hzn (Or.inr hzH)⟩
      have hcomb : sumR (powerSublists xs) (fun H =>
            prodR H (fun v => a v * (1 - a v)) * prodR (diffSorted A H) a * prodR (diffSorted B H) a) +
          sumR (powerSublists xs) (fun H =>
            prodR (x :: H) (fun v => a v * (1 - a v)) * prodR (diffSorted A (x :: H)) a * prodR (diffSorted B (x :: H)) a) =
          a x * sumR (powerSublists xs) (fun H =>
            prodR H (fun v => a v * (1 - a v)) * prodR (diffSorted A' H) a * prodR (diffSorted B' H) a) := by
        rw [← sumR_add, ← sumR_mul_left]
        apply sumR_congr; intro H hH
        have hsub := mem_powerSublists_iff.mp hH
        rw [hpeel A hA hxAB.1 H hsub, hpeel B hB hxAB.2 H hsub,
            hdiff_eq A hA H hsub, hdiff_eq B hB H hsub, prodR_cons]
        let P := prodR H (fun v => a v * (1 - a v))
        let DA := prodR (diffSorted A' H) a
        let DB := prodR (diffSorted B' H) a
        have ht1 : P * (a x * DA) * (a x * DB) = (a x * a x) * (P * DA * DB) := by
          rw [← R.mul_assoc P (a x) DA, R.mul_comm P (a x), R.mul_assoc (a x) P DA,
              R.mul_assoc (a x) (P * DA) (a x * DB), ← R.mul_assoc (P * DA) (a x) DB,
              R.mul_comm (P * DA) (a x), R.mul_assoc (a x) (P * DA) DB, ← R.mul_assoc (a x) (a x)]
        have ht2 : (a x * (1 - a x) * P) * DA * DB = (a x * (1 - a x)) * (P * DA * DB) := by
          rw [R.mul_assoc (a x * (1 - a x)), R.mul_assoc (a x * (1 - a x))]
        have hax : a x * a x + a x * (1 - a x) = a x := by
          rw [← R.mul_add, R.add_comm (a x), R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero, R.mul_one]
        rw [ht1, ht2, ← R.add_mul, hax]
      rw [hcomb, ih A' B' hK.2 hA'pw hB'pw hxs_sub,
          hdiff_eq A hA xs (List.Sublist.refl xs), hdiff_eq B hB xs (List.Sublist.refl xs), prodR_cons]
      rw [R.mul_assoc (a x), R.mul_assoc (a x)]
  -- Apply `hgen` with `K = interSorted I J`!
  have hKpw : (interSorted I J).Pairwise (· < ·) := interSorted_pairwise hI hJ
  have hKsub : ∀ z ∈ interSorted I J, z ∈ I ∧ z ∈ J := fun z hz => (mem_interSorted_iff hI hJ).mp hz
  rw [hgen (interSorted I J) I J hKpw hI hJ hKsub]
  -- Finally show `prodR (unionSorted I J) a = prodR (interSorted I J) a * prodR (diffSorted I (interSorted I J)) a * prodR (diffSorted J (interSorted I J)) a`!
  rw [← prodR_append, ← prodR_append]
  have hndL : (unionSorted I J).Nodup := (unionSorted_pairwise hI hJ).imp (fun h => Nat.ne_of_lt h)
  have hndK : (interSorted I J).Nodup := hKpw.imp (fun h => Nat.ne_of_lt h)
  have hndDI : (diffSorted I (interSorted I J)).Nodup := (diffSorted_pairwise hI hKpw).imp (fun h => Nat.ne_of_lt h)
  have hndDJ : (diffSorted J (interSorted I J)).Nodup := (diffSorted_pairwise hJ hKpw).imp (fun h => Nat.ne_of_lt h)
  have hndR : ((interSorted I J ++ diffSorted I (interSorted I J)) ++ diffSorted J (interSorted I J)).Nodup := by
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨hndK, hndDI, ?_⟩, hndDJ, ?_⟩
    · intro x hx y hy heq; subst heq
      exact ((mem_diffSorted_iff hI hKpw).mp hy).2 hx
    · intro x hx y hy heq; subst heq
      have hy' := (mem_diffSorted_iff hJ hKpw).mp hy
      rcases List.mem_append.mp hx with hK | hDI
      · exact hy'.2 hK
      · have hxI := ((mem_diffSorted_iff hI hKpw).mp hDI).1
        exact hy'.2 ((mem_interSorted_iff hI hJ).mpr ⟨hxI, hy'.1⟩)
  apply prodR_eq_of_perm _ _ a hndL hndR
  intro z
  rw [mem_unionSorted_iff, List.mem_append, List.mem_append,
      mem_diffSorted_iff hI hKpw, mem_diffSorted_iff hJ hKpw, mem_interSorted_iff hI hJ]
  by_cases hzI : z ∈ I <;> by_cases hzJ : z ∈ J <;> simp [hzI, hzJ]

/-- Scaled Gram polynomial `G_H(t, ω, ζ) = ∑_{I ∈ subsetsLe N r, H ⊆ I} b_I ∏_{u ∈ I \ H} f_u`. -/
noncomputable def gramPoly (N r : Nat) (b : List Nat → R) (f : Nat → R) (H : List Nat) : R :=
  sumR (subsetsLe N r) (fun I => if subBool H I then b I * prodR (diffSorted I H) f else 0)

/-- **Unmasked Gram Decomposition Theorem (`unmasked_gram_identity`)**:
    For ANY `p > 0`, `f : Nat → R`, `c : List Nat → R`, letting `b I = p^{|I|} * c I`,
    `∑_{I, J ∈ subsetsLe N r} c I * c J * ∏_{v ∈ I ∪ J} (p * f v)`
    `= ∑_{H ∈ subsetsLe N r} p^{-|H|} * (∏_{v ∈ H} f v * (1 - p * f v)) * (gramPoly N r b f H)^2`! -/
theorem unmasked_gram_identity (N r : Nat) {p : Rat} (hp : 0 < p) (f : Nat → R) (c : List Nat → R) :
    let b : List Nat → R := fun I => R.ofRat (p ^ I.length) * c I
    sumR (subsetsLe N r) (fun I => sumR (subsetsLe N r) (fun J =>
      c I * c J * prodR (unionSorted I J) (fun v => R.ofRat p * f v))) =
    sumR (subsetsLe N r) (fun H =>
      R.ofRat ((p ^ H.length)⁻¹) *
        prodR H (fun v => f v * (1 - R.ofRat p * f v)) *
        (gramPoly N r b f H * gramPoly N r b f H)) := by
  intro b
  have hp_ne : p ≠ 0 := fun h => by rw [h] at hp; exact Rat.lt_irrefl hp
  have hp_pow_ne : ∀ k : Nat, p ^ k ≠ 0 := fun k => by
    induction k with
    | zero => rw [Rat.pow_zero]; decide
    | succ k ih => rw [Rat.pow_succ]; intro h; exact ih (by grind)
  -- Rewrite `prodR (unionSorted I J) (p * f)` via `prodR_union_overlap_expand` and switch sum over `H ∈ powerSublists (I ∩ J)` to `H ∈ subsetsLe N r`!
  have hterm_eq : ∀ I ∈ subsetsLe N r, ∀ J ∈ subsetsLe N r,
      c I * c J * prodR (unionSorted I J) (fun v => R.ofRat p * f v) =
      sumR (subsetsLe N r) (fun H =>
        if subBool H I && subBool H J then
          R.ofRat ((p ^ H.length)⁻¹) * prodR H (fun v => f v * (1 - R.ofRat p * f v)) *
            ((b I * prodR (diffSorted I H) f) * (b J * prodR (diffSorted J H) f))
        else 0) := by
    intro I hI J hJ
    have hIspec := mem_subsetsLe_iff.mp hI
    have hJspec := mem_subsetsLe_iff.mp hJ
    rw [prodR_union_overlap_expand (fun v => R.ofRat p * f v) hIspec.2.1 hJspec.2.1, ← sumR_mul_left]
    -- Show every `H ∈ powerSublists (interSorted I J)` is in `subsetsLe N r` with `subBool H I && subBool H J = true`,
    -- and conversely!
    have hsub_iff : ∀ H ∈ subsetsLe N r,
        (subBool H I && subBool H J) = true ↔ H ∈ powerSublists (interSorted I J) := by
      intro H hH
      have hHspec := mem_subsetsLe_iff.mp hH
      rw [Bool.and_eq_true, subBool_eq_true_iff, subBool_eq_true_iff, mem_powerSublists_iff]
      have hKpw := interSorted_pairwise hIspec.2.1 hJspec.2.1
      constructor
      · rintro ⟨hHI, hHJ⟩
        -- Strictly sorted `H` whose elements are all in strictly sorted `interSorted I J` is a sublist!
        have hmemK : ∀ z ∈ H, z ∈ interSorted I J := fun z hz => (mem_interSorted_iff hIspec.2.1 hJspec.2.1).mpr ⟨hHI z hz, hHJ z hz⟩
        have hsub_of_pw : ∀ (A B : List Nat), A.Pairwise (· < ·) → B.Pairwise (· < ·) →
            (∀ z ∈ A, z ∈ B) → A.Sublist B := by
          intro A; induction A with
          | nil => intro B _ _ _; exact List.nil_sublist B
          | cons x xs ihA =>
            intro B; induction B with
            | nil => intro _ _ h; exact absurd (h x (List.mem_cons_self ..)) (List.not_mem_nil)
            | cons y ys ihB =>
              intro hA hB h
              rw [List.pairwise_cons] at hA hB
              have hxB := h x (List.mem_cons_self ..)
              rcases List.mem_cons.mp hxB with rfl | hxys
              · apply List.Sublist.cons_cons
                apply ihA ys hA.2 hB.2
                intro z hz
                rcases List.mem_cons.mp (h z (List.mem_cons_of_mem x hz)) with rfl | hzys
                · exact absurd (hA.1 z hz) (Nat.lt_irrefl z)
                · exact hzys
              · apply List.Sublist.cons
                apply ihB (List.pairwise_cons.mpr hA) hB.2
                intro z hz
                rcases List.mem_cons.mp (h z hz) with hzy | hzys
                · subst hzy
                  have hzx : z < x := hB.1 x hxys
                  rcases List.mem_cons.mp hz with hzx' | hzxs
                  · omega
                  · have := hA.1 z hzxs; omega
                · exact hzys
        exact hsub_of_pw H (interSorted I J) hHspec.2.1 hKpw hmemK
      · intro hsub
        exact ⟨fun z hz => ((mem_interSorted_iff hIspec.2.1 hJspec.2.1).mp (hsub.subset hz)).1,
               fun z hz => ((mem_interSorted_iff hIspec.2.1 hJspec.2.1).mp (hsub.subset hz)).2⟩
    -- Compare the two sums over `powerSublists (interSorted I J)` and `subsetsLe N r` (both Nodup!)
    have hKpw := interSorted_pairwise hIspec.2.1 hJspec.2.1
    have hnd1 : (powerSublists (interSorted I J)).Nodup := powerSublists_nodup (hKpw.imp (fun h => Nat.ne_of_lt h))
    have hnd2 : (subsetsLe N r).Nodup := subsetsLe_nodup N r
    have hsub12 : ∀ H ∈ powerSublists (interSorted I J), H ∈ subsetsLe N r := fun H hH => by
      have hsub := mem_powerSublists_iff.mp hH
      apply mem_subsetsLe_iff.mpr
      have hHpw : H.Pairwise (· < ·) := hKpw.sublist hsub
      have hHsubI : ∀ z ∈ H, z ∈ I := fun z hz => ((mem_interSorted_iff hIspec.2.1 hJspec.2.1).mp (hsub.subset hz)).1
      have hHlen : H.length ≤ I.length := by
        have := diffSorted_length_add hIspec.2.1 hHpw hHsubI; omega
      exact ⟨by omega, hHpw, fun z hz => hIspec.2.2 z (hHsubI z hz)⟩
    -- Helper: sum of `g` over `L1` equals sum of `if H ∈ L1 then g H else 0` over `L2` when `L1 ⊆ L2` and both Nodup!
    have hsum_restrict : ∀ (L1 L2 : List (List Nat)) (g : List Nat → R),
        L1.Nodup → L2.Nodup → (∀ x ∈ L1, x ∈ L2) →
        sumR L1 g = sumR L2 (fun x => if x ∈ L1 then g x else 0) := by
      intro L1; induction L1 with
      | nil =>
        intro L2 g _ _ _
        have h0 : ∀ L : List (List Nat), sumR L (fun _ => (0 : R)) = 0 := by
          intro L; induction L with | nil => rfl | cons _ _ ih => simp [sumR, ih, R.zero_add]
        simp only [List.not_mem_nil, ite_false]; exact (h0 L2).symm
      | cons x xs ihL =>
        intro L2 g hnd1' hnd2' hsub'
        rw [List.nodup_cons] at hnd1'
        have hx2 : x ∈ L2 := hsub' x (List.mem_cons_self ..)
        rw [sumR_cons, ihL L2 g hnd1'.2 hnd2' (fun y hy => hsub' y (List.mem_cons_of_mem x hy))]
        have hsingle : ∀ (L : List (List Nat)), L.Nodup → x ∈ L →
            sumR L (fun y => if y = x then g x else 0) = g x := by
          intro L; induction L with
          | nil => intro _ hx; cases hx
          | cons y ys ihy =>
            intro hnd hx; rw [List.nodup_cons] at hnd
            by_cases hyx : y = x
            · subst hyx
              have hz : ∀ M : List (List Nat), y ∉ M → sumR M (fun z => if z = y then g y else 0) = 0 := by
                intro M; induction M with
                | nil => intro _; rfl
                | cons z zs ihz =>
                  intro hni; have hne : z ≠ y := fun h => hni (h ▸ List.mem_cons_self ..)
                  simp [sumR, hne, R.zero_add, ihz (fun h => hni (List.mem_cons_of_mem z h))]
              simp [sumR, hz ys hnd.1, R.add_zero]
            · have hx' : x ∈ ys := by rcases List.mem_cons.mp hx with rfl | h; exact absurd rfl hyx; exact h
              simp [sumR, hyx, R.zero_add, ihy hnd.2 hx']
        rw [← hsingle L2 hnd2' hx2, ← sumR_add]
        apply sumR_congr; intro y _
        by_cases hyx : y = x
        · subst hyx; simp [hnd1'.1, R.add_zero]
        · simp [hyx, R.zero_add]
    rw [hsum_restrict (powerSublists (interSorted I J)) (subsetsLe N r) _ hnd1 hnd2 hsub12]
    apply sumR_congr; intro H hH
    by_cases hmem : H ∈ powerSublists (interSorted I J)
    · have hcond : (subBool H I && subBool H J) = true := (hsub_iff H hH).mpr hmem
      simp only [hmem, hcond, ite_true]
      -- Now match the algebraic powers of `p`:
      -- `c I * c J * (p^|H| * prodR H (f*(1-pf))) * (p^{|I|-|H|} * prodR (I\H) f) * (p^{|J|-|H|} * prodR (J\H) f)`
      -- `= p^{-|H|} * prodR H (f*(1-pf)) * (p^|I| c I * prodR (I\H) f) * (p^|J| c J * prodR (J\H) f)`!
      have hHspec := mem_subsetsLe_iff.mp hH
      have hsubI : ∀ z ∈ H, z ∈ I := fun z hz => (subBool_eq_true_iff.mp (Bool.and_eq_true _ _ |>.mp hcond).1) z hz
      have hsubJ : ∀ z ∈ H, z ∈ J := fun z hz => (subBool_eq_true_iff.mp (Bool.and_eq_true _ _ |>.mp hcond).2) z hz
      have hlenI := diffSorted_length_add hIspec.2.1 hHspec.2.1 hsubI
      have hlenJ := diffSorted_length_add hJspec.2.1 hHspec.2.1 hsubJ
      have hpowR : ∀ k : Nat, R.pow (R.ofRat p) k = R.ofRat (p ^ k) := fun k => by
        induction k with
        | zero => simp [R.pow, Rat.pow_zero]; rfl
        | succ k ihk => rw [Rat.pow_succ]; change R.pow (R.ofRat p) k * R.ofRat p = R.ofRat (p ^ k * p); rw [ihk, R.ofRat_mul]
      have h1 : prodR H (fun v => R.ofRat p * f v * (1 - R.ofRat p * f v)) =
          R.ofRat (p ^ H.length) * prodR H (fun v => f v * (1 - R.ofRat p * f v)) := by
        have : prodR H (fun v => R.ofRat p * f v * (1 - R.ofRat p * f v)) =
            prodR H (fun v => R.ofRat p * (f v * (1 - R.ofRat p * f v))) :=
          prodR_congr (fun v _ => R.mul_assoc _ _ _)
        rw [this, prodR_mul, prodR_const, hpowR]
      have h2 : prodR (diffSorted I H) (fun v => R.ofRat p * f v) =
          R.ofRat (p ^ (diffSorted I H).length) * prodR (diffSorted I H) f := by
        rw [prodR_mul, prodR_const, hpowR]
      have h3 : prodR (diffSorted J H) (fun v => R.ofRat p * f v) =
          R.ofRat (p ^ (diffSorted J H).length) * prodR (diffSorted J H) f := by
        rw [prodR_mul, prodR_const, hpowR]
      rw [h1, h2, h3]
      have hp_eq : p ^ H.length * p ^ (diffSorted I H).length * p ^ (diffSorted J H).length =
          (p ^ H.length)⁻¹ * (p ^ I.length * p ^ J.length) := by
        have hrat_pow_add : ∀ a b : Nat, p ^ (a + b) = p ^ a * p ^ b := fun a b => by
          induction b with
          | zero => rw [Nat.add_zero, Rat.pow_zero, Rat.mul_one]
          | succ b ihb => rw [Nat.add_succ, Rat.pow_succ, Rat.pow_succ, ihb, Rat.mul_assoc]
        have hIpow : p ^ I.length = p ^ (diffSorted I H).length * p ^ H.length := by
          rw [← hrat_pow_add, hlenI]
        have hJpow : p ^ J.length = p ^ (diffSorted J H).length * p ^ H.length := by
          rw [← hrat_pow_add, hlenJ]
        rw [hIpow, hJpow]
        have hne := hp_pow_ne H.length
        calc p ^ H.length * p ^ (diffSorted I H).length * p ^ (diffSorted J H).length
            = ((p ^ H.length)⁻¹ * p ^ H.length) * (p ^ H.length * p ^ (diffSorted I H).length * p ^ (diffSorted J H).length) := by
              rw [Rat.inv_mul_cancel _ hne, Rat.one_mul]
          _ = (p ^ H.length)⁻¹ * (p ^ (diffSorted I H).length * p ^ H.length * (p ^ (diffSorted J H).length * p ^ H.length)) := by grind
      -- Group all scalars on both sides and apply `hp_eq`!
      let FH := prodR H (fun v => f v * (1 - R.ofRat p * f v))
      let FI := prodR (diffSorted I H) f
      let FJ := prodR (diffSorted J H) f
      have hL : c I * c J * (R.ofRat (p ^ H.length) * FH * (R.ofRat (p ^ (diffSorted I H).length) * FI) * (R.ofRat (p ^ (diffSorted J H).length) * FJ)) =
          R.ofRat (p ^ H.length * p ^ (diffSorted I H).length * p ^ (diffSorted J H).length) * (c I * c J * (FH * FI * FJ)) := by
        rw [R.ofRat_mul, R.ofRat_mul]
        let pH := R.ofRat (p ^ H.length)
        let pI := R.ofRat (p ^ (diffSorted I H).length)
        let pJ := R.ofRat (p ^ (diffSorted J H).length)
        calc c I * c J * (pH * FH * (pI * FI) * (pJ * FJ))
            = c I * c J * ((pH * pI * pJ) * (FH * FI * FJ)) := by
              congr 1
              calc pH * FH * (pI * FI) * (pJ * FJ)
                  = (pH * pI) * (FH * FI) * (pJ * FJ) := by
                    congr 1; rw [R.mul_assoc pH, ← R.mul_assoc FH pI FI, R.mul_comm FH pI,
                      R.mul_assoc pI FH FI, ← R.mul_assoc pH pI]
                _ = (pH * pI * pJ) * (FH * FI * FJ) := by
                    rw [R.mul_assoc (pH * pI), ← R.mul_assoc (FH * FI) pJ FJ, R.mul_comm (FH * FI) pJ,
                      R.mul_assoc pJ (FH * FI) FJ, ← R.mul_assoc (pH * pI) pJ]
          _ = (pH * pI * pJ) * (c I * c J * (FH * FI * FJ)) := by
              rw [← R.mul_assoc (c I * c J), R.mul_comm (c I * c J) (pH * pI * pJ), R.mul_assoc]
      have hR : R.ofRat (p ^ H.length)⁻¹ * FH * (b I * FI * (b J * FJ)) =
          R.ofRat ((p ^ H.length)⁻¹ * (p ^ I.length * p ^ J.length)) * (c I * c J * (FH * FI * FJ)) := by
        dsimp only [b]
        rw [R.ofRat_mul, R.ofRat_mul]
        let pHi := R.ofRat (p ^ H.length)⁻¹
        let pI := R.ofRat (p ^ I.length)
        let pJ := R.ofRat (p ^ J.length)
        calc pHi * FH * (pI * c I * FI * (pJ * c J * FJ))
            = pHi * FH * ((pI * pJ) * (c I * c J * (FI * FJ))) := by
              congr 1
              calc pI * c I * FI * (pJ * c J * FJ)
                  = (pI * (c I * FI)) * (pJ * (c J * FJ)) := by rw [R.mul_assoc pI, R.mul_assoc pJ]
                _ = (pI * pJ) * ((c I * FI) * (c J * FJ)) := by
                    rw [R.mul_assoc pI, ← R.mul_assoc (c I * FI) pJ, R.mul_comm (c I * FI) pJ,
                      R.mul_assoc pJ (c I * FI), ← R.mul_assoc pI pJ]
                _ = (pI * pJ) * (c I * c J * (FI * FJ)) := by
                    congr 1
                    rw [R.mul_assoc (c I), ← R.mul_assoc FI (c J) FJ, R.mul_comm FI (c J),
                      R.mul_assoc (c J) FI FJ, ← R.mul_assoc (c I) (c J)]
          _ = (pHi * (pI * pJ)) * (c I * c J * (FH * FI * FJ)) := by
              rw [R.mul_assoc pHi FH, ← R.mul_assoc FH (pI * pJ), R.mul_comm FH (pI * pJ),
                  R.mul_assoc (pI * pJ) FH, ← R.mul_assoc pHi (pI * pJ)]
              congr 1
              rw [← R.mul_assoc FH (c I * c J), R.mul_comm FH (c I * c J), R.mul_assoc (c I * c J),
                  ← R.mul_assoc FH FI FJ]
      rw [hL, hR, hp_eq]
    · have hcond : (subBool H I && subBool H J) = false :=
        Bool.eq_false_iff.mpr (fun h => hmem ((hsub_iff H hH).mp h))
      simp [hmem, hcond]
  -- Swap sum over `H` outside `I, J`, and factor `∑_I ∑_J` into `gramPoly * gramPoly`!
  rw [sumR_congr (fun I hI => sumR_congr (fun J hJ => hterm_eq I hI J hJ))]
  rw [sumR_congr (fun I _ => sumR_swap (subsetsLe N r) (subsetsLe N r) _), sumR_swap]
  apply sumR_congr; intro H _
  have hfac : sumR (subsetsLe N r) (fun I => sumR (subsetsLe N r) (fun J =>
        if subBool H I && subBool H J then
          R.ofRat (p ^ H.length)⁻¹ * prodR H (fun v => f v * (1 - R.ofRat p * f v)) *
            (b I * prodR (diffSorted I H) f * (b J * prodR (diffSorted J H) f))
        else 0)) =
      R.ofRat (p ^ H.length)⁻¹ * prodR H (fun v => f v * (1 - R.ofRat p * f v)) *
        (gramPoly N r b f H * gramPoly N r b f H) := by
    unfold gramPoly
    rw [← sumR_mul_right, ← sumR_mul_left]
    apply sumR_congr; intro I _
    rw [← sumR_mul_left, ← sumR_mul_left]
    apply sumR_congr; intro J _
    by_cases hHI : subBool H I = true <;> by_cases hHJ : subBool H J = true
    · simp only [hHI, hHJ, Bool.and_self, ite_true]
    · simp [hHI, hHJ, R.mul_zero]
    · simp [hHI, hHJ, R.zero_mul, R.mul_zero]
    · simp [hHI, hHJ, R.mul_zero]
  exact hfac

/-- **Unmasked Energy Nonnegativity & Fixed-Overlap Energy Bound (`sum_G_sq_le`)**:
    For `q ≥ 3`, `r ≥ 1`, `0 < p ≤ 3/16`, `s ≤ r`, letting
    `Q = avgAll (∑_{I,J} c_I c_J ∏_{v ∈ I∪J} p f_v)`:
    1. `0 ≤ Q`, and
    2. `∑_{H ∈ subsetsOfSize N s} avgAll (G_H^2) ≤ (4p)^s * Q`! -/
theorem unmasked_Q_nonneg_and_sum_G_sq_le {q r n N : Nat} (hq : 3 ≤ q) (hr : 1 ≤ r)
    (V : List (Fin n → Nat)) {p : Rat} (hp : 0 < p) (hp_le : p ≤ (3 : Rat) / 16)
    (c : List Nat → R) :
    let b : List Nat → R := fun I => R.ofRat (p ^ I.length) * c I
    let fOf (t : Rat) (ω : Fin r → Fin n → Nat) (ζ : List Nat) (idx : Nat) : R :=
      fVal q r n t ω ζ (V.getD idx (fun _ => 0))
    let Q : R := avgAll q r n (fun t ω ζ =>
      sumR (subsetsLe N r) (fun I => sumR (subsetsLe N r) (fun J =>
        c I * c J * prodR (unionSorted I J) (fun v => R.ofRat p * fOf t ω ζ v))))
    0 ≤ Q ∧
    ∀ s ≤ r,
      sumR (subsetsOfSize N s) (fun H => avgAll q r n (fun t ω ζ =>
        gramPoly N r b (fOf t ω ζ) H * gramPoly N r b (fOf t ω ζ) H)) ≤
      R.ofRat ((4 * p) ^ s) * Q := by
  intro b fOf Q
  have hp0 : 0 ≤ p := Rat.le_of_lt hp
  have hp_pow_pos : ∀ k : Nat, (0 : Rat) < p ^ k := fun k => by
    induction k with | zero => rw [Rat.pow_zero]; decide | succ k ih => rw [Rat.pow_succ]; exact Rat.mul_pos ih hp
  have hterm_nn : ∀ t ∈ tGrid r, ∀ ω ζ H,
      0 ≤ R.ofRat ((p ^ H.length)⁻¹) * prodR H (fun v => fOf t ω ζ v * (1 - R.ofRat p * fOf t ω ζ v)) *
        (gramPoly N r b (fOf t ω ζ) H * gramPoly N r b (fOf t ω ζ) H) := by
    intro t ht ω ζ H
    apply R.mul_nonneg _ (R.sq_nonneg _)
    apply R.mul_nonneg ((R.ofRat_le_iff 0 _).mpr (Rat.le_of_lt (Rat.inv_pos.mpr (hp_pow_pos H.length))))
    exact prodR_nonneg (fun v _ => R.le_trans ((R.ofRat_le_iff 0 _).mpr (by grind))
      (fVal_var_bounds hr hp0 hp_le ht ω ζ _).1)
  have hQ_eq : Q = avgAll q r n (fun t ω ζ =>
      sumR (subsetsLe N r) (fun H =>
        R.ofRat ((p ^ H.length)⁻¹) * prodR H (fun v => fOf t ω ζ v * (1 - R.ofRat p * fOf t ω ζ v)) *
        (gramPoly N r b (fOf t ω ζ) H * gramPoly N r b (fOf t ω ζ) H))) := by
    apply avgAll_congr; intro t _ w _ ζ _
    exact unmasked_gram_identity N r hp (fOf t (freqAt r n w) ζ) c
  constructor
  · rw [hQ_eq]
    exact avgAll_nonneg hq (fun t ht w _ ζ _ => sumR_nonneg (fun H _ => hterm_nn t ht (freqAt r n w) ζ H))
  · intro s hs
    have hsum_avg : ∀ (L : List (List Nat)) (F : List Nat → Rat → (Fin r → Fin n → Nat) → List Nat → R),
        sumR L (fun H => avgAll q r n (F H)) = avgAll q r n (fun t ω ζ => sumR L (fun H => F H t ω ζ)) := by
      intro L F; induction L with
      | nil => exact (avgAll_const hq 0).symm
      | cons H Hs ih => rw [sumR_cons, ih, ← avgAll_add]; rfl
    rw [hsum_avg, hQ_eq, ← avgAll_mul_left]
    apply avgAll_le hq; intro t ht w _ ζ _
    let ω := freqAt r n w
    -- Extract the `s`-layer from `subsetsLe N r`!
    have hlayer_le : sumR (subsetsOfSize N s) (fun H =>
          R.ofRat ((p ^ H.length)⁻¹) * prodR H (fun v => fOf t ω ζ v * (1 - R.ofRat p * fOf t ω ζ v)) *
          (gramPoly N r b (fOf t ω ζ) H * gramPoly N r b (fOf t ω ζ) H)) ≤
        sumR (subsetsLe N r) (fun H =>
          R.ofRat ((p ^ H.length)⁻¹) * prodR H (fun v => fOf t ω ζ v * (1 - R.ofRat p * fOf t ω ζ v)) *
          (gramPoly N r b (fOf t ω ζ) H * gramPoly N r b (fOf t ω ζ) H)) := by
      unfold subsetsLe
      have hs_mem : s ∈ List.range (r + 1) := List.mem_range.mpr (by omega)
      have hflat : ∀ (L : List Nat) (G : List Nat → R), (∀ H, 0 ≤ G H) → s ∈ L →
          sumR (subsetsOfSize N s) G ≤ sumR (L.flatMap (fun k => subsetsOfSize N k)) G := by
        intro L G hG; induction L with
        | nil => intro h; cases h
        | cons k ks ihL =>
          intro hmem; simp only [List.flatMap_cons, sumR_append]
          rcases List.mem_cons.mp hmem with rfl | hks
          · have hrest := sumR_nonneg (L := ks.flatMap (fun k => subsetsOfSize N k)) (fun H _ => hG H)
            have := R.add_le_add_left hrest (sumR (subsetsOfSize N s) G)
            rwa [R.add_zero] at this
          · have hhead := sumR_nonneg (L := subsetsOfSize N k) (fun H _ => hG H)
            have h1 := R_add_le_add_right hhead (sumR (ks.flatMap (fun k => subsetsOfSize N k)) G)
            rw [R.zero_add] at h1
            exact R.le_trans (ihL hks) h1
      exact hflat (List.range (r + 1)) _ (fun H => hterm_nn t ht ω ζ H) hs_mem
    have h4p_pow_pos : ∀ k : Nat, (0 : Rat) < (4 * p) ^ k := fun k => by
      have h4p : (0 : Rat) < 4 * p := Rat.mul_pos (by grind) hp
      induction k with | zero => rw [Rat.pow_zero]; decide | succ k ihk => rw [Rat.pow_succ]; exact Rat.mul_pos ihk h4p
    have hmul := R.mul_le_mul_of_nonneg_left hlayer_le
      ((R.ofRat_le_iff 0 _).mpr (Rat.le_of_lt (h4p_pow_pos s)))
    apply R.le_trans _ hmul
    rw [← sumR_mul_left]
    apply sumR_le; intro H hH
    have hHlen : H.length = s := (mem_subsetsOfSize_iff.mp hH).1
    have hprod_ge : R.ofRat (((1 : Rat) / 4) ^ s) ≤ prodR H (fun v => fOf t ω ζ v * (1 - R.ofRat p * fOf t ω ζ v)) := by
      have hconst : R.ofRat (((1 : Rat) / 4) ^ s) = prodR H (fun _ => R.ofRat ((1 : Rat) / 4)) := by
        rw [prodR_const, hHlen]
        have hpow_14 : ∀ k : Nat, R.ofRat (((1 : Rat) / 4) ^ k) = R.pow (R.ofRat ((1 : Rat) / 4)) k := fun k => by
          induction k with
          | zero => rw [Rat.pow_zero]; rfl
          | succ k ihk => rw [Rat.pow_succ]; change R.ofRat (((1 : Rat) / 4) ^ k * ((1 : Rat) / 4)) = R.pow (R.ofRat ((1 : Rat) / 4)) k * R.ofRat ((1 : Rat) / 4); rw [R.ofRat_mul, ihk]
        exact hpow_14 s
      rw [hconst]
      exact prodR_le (fun _ _ => (R.ofRat_le_iff 0 ((1 : Rat) / 4)).mpr (by grind))
        (fun v _ => (fVal_var_bounds (q := q) hr hp0 hp_le ht ω ζ _).1)
    have hcoeff_ge : (1 : R) ≤ R.ofRat ((4 * p) ^ s) * (R.ofRat ((p ^ H.length)⁻¹) * prodR H (fun v => fOf t ω ζ v * (1 - R.ofRat p * fOf t ω ζ v))) := by
      rw [hHlen]
      have h4p_nn : (0 : R) ≤ R.ofRat ((4 * p) ^ s) := (R.ofRat_le_iff 0 _).mpr (Rat.le_of_lt (h4p_pow_pos s))
      have hinv_nn : (0 : R) ≤ R.ofRat ((p ^ s)⁻¹) :=
        (R.ofRat_le_iff 0 _).mpr (Rat.le_of_lt (Rat.inv_pos.mpr (hp_pow_pos s)))
      have h1 := R.mul_le_mul_of_nonneg_left (R.mul_le_mul_of_nonneg_left hprod_ge hinv_nn) h4p_nn
      rw [← R.ofRat_mul, ← R.ofRat_mul] at h1
      have hid : (4 * p) ^ s * ((p ^ s)⁻¹ * ((1 : Rat) / 4) ^ s) = 1 := by
        have hmul_pow : ∀ (a b : Rat) (k : Nat), (a * b) ^ k = a ^ k * b ^ k := by
          intro a b k; induction k with | zero => rw [Rat.pow_zero, Rat.pow_zero, Rat.pow_zero]; grind | succ k ihk => rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, ihk]; grind
        rw [hmul_pow 4 p s]
        have h4inv : (4 : Rat) ^ s * ((1 : Rat) / 4) ^ s = 1 := by
          rw [← hmul_pow 4 ((1 : Rat) / 4) s]
          have h41 : (4 : Rat) * ((1 : Rat) / 4) = 1 := by grind
          rw [h41]
          have h1p : ∀ k : Nat, (1 : Rat) ^ k = 1 := fun k => by
            induction k with | zero => rw [Rat.pow_zero] | succ k ihk => rw [Rat.pow_succ, ihk]; grind
          exact h1p s
        have hp_ne : p ^ s ≠ 0 := by
          have hpos := hp_pow_pos s; intro h; rw [h] at hpos; exact Rat.lt_irrefl hpos
        calc (4 : Rat) ^ s * p ^ s * ((p ^ s)⁻¹ * ((1 : Rat) / 4) ^ s)
            = ((4 : Rat) ^ s * ((1 : Rat) / 4) ^ s) * (p ^ s * (p ^ s)⁻¹) := by grind
          _ = 1 * 1 := by rw [h4inv, Rat.mul_inv_cancel _ hp_ne]
          _ = 1 := by grind
      rwa [hid] at h1
    have hfin := R.mul_le_mul_of_nonneg_right hcoeff_ge (R.sq_nonneg (gramPoly N r b (fOf t ω ζ) H))
    rw [R.one_mul, R.mul_assoc, R.mul_assoc] at hfin
    simpa [R.mul_assoc] using hfin

end AllOrderLasserre

