import Mathlib

namespace Conjectures.LanglandsBridges.LongShortRootStationaryMaximum

-- ============================================================
-- 1. Core definitions matching the target statement verbatim
-- ============================================================
abbrev I := Fin 4
abbrev V := I → ℤ
abbrev J := I ⊕ (Bool × Fin 24)

def Q (a : V) : ℤ :=
  2 * (a 0) ^ 2 + 2 * (a 1) ^ 2 + (a 2) ^ 2 + (a 3) ^ 2 -
    2 * a 0 * a 1 - 2 * a 1 * a 2 - a 2 * a 3

def root (a : V) : Prop := Q a = 1 ∨ Q a = 2

def e (i : I) : V := fun j : I => if i = j then (1 : ℤ) else 0

def pair (a : V) (i : I) : ℤ :=
  (Q (fun j => a j + e i j) - Q a - Q (e i)) / Q (e i)

def D (j b : ℕ) : I → ℕ := ![j, b, 0, 0]

def hgt (u : I → ℕ) : ℕ := 2 * u 0 + 3 * u 1 + 4 * u 2 + 2 * u 3

def ord (u : I → ℕ) : I → ℕ :=
  ![hgt u, 3 * u 0 + 6 * u 1 + 8 * u 2 + 4 * u 3,
    2 * u 0 + 4 * u 1 + 6 * u 2 + 3 * u 3, u 0 + 2 * u 1 + 3 * u 2 + 2 * u 3]

def dom (u v : I → ℕ) : Prop := ∀ i, ord u i ≤ ord v i

def top (n h : ℕ) : I → ℕ :=
  if n ≤ 2 * h + 1 then D n 0
  else if n = 2 * h + 2 then D (2 * h + 1) 0
  else if n ≤ 3 * h + 2 then D (2 * h) 1
  else if Even (n + h) then D ((n + h) / 2) 0 else D ((n + h - 3) / 2) 1

-- ============================================================
-- 2. Fast decidable R4 representation & canonical F4 ordering
-- ============================================================
abbrev R4 := ℤ × ℤ × ℤ × ℤ

def toR4 (a : V) : R4 := (a 0, a 1, a 2, a 3)

def ofR4 (r : R4) : V := ![r.1, r.2.1, r.2.2.1, r.2.2.2]

lemma toR4_ofR4 (r : R4) : toR4 (ofR4 r) = r := by
  rcases r with ⟨a, b, c, d⟩; rfl

lemma ofR4_toR4 (a : V) : ofR4 (toR4 a) = a := by
  ext i; fin_cases i <;> rfl

lemma toR4_inj {a b : V} (h : toR4 a = toR4 b) : a = b := by
  rw [← ofR4_toR4 a, ← ofR4_toR4 b, h]

def QR4 (r : R4) : ℤ :=
  2 * r.1 ^ 2 + 2 * r.2.1 ^ 2 + r.2.2.1 ^ 2 + r.2.2.2 ^ 2 -
    2 * r.1 * r.2.1 - 2 * r.2.1 * r.2.2.1 - r.2.2.1 * r.2.2.2

def rootR4 (r : R4) : Bool := QR4 r == 1 || QR4 r == 2

def addR4 (a b : R4) : R4 := (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2)
def subR4 (a b : R4) : R4 := (a.1 - b.1, a.2.1 - b.2.1, a.2.2.1 - b.2.2.1, a.2.2.2 - b.2.2.2)
def negR4 (a : R4) : R4 := (-a.1, -a.2.1, -a.2.2.1, -a.2.2.2)
def smulR4 (c : ℤ) (a : R4) : R4 := (c * a.1, c * a.2.1, c * a.2.2.1, c * a.2.2.2)
def htR4 (a : R4) : ℤ := a.1 + a.2.1 + a.2.2.1 + a.2.2.2

def eR4 : I → R4
  | 0 => (1, 0, 0, 0)
  | 1 => (0, 1, 0, 0)
  | 2 => (0, 0, 1, 0)
  | 3 => (0, 0, 0, 1)

def pairR4 (a : R4) (i : I) : ℤ :=
  (QR4 (addR4 a (eR4 i)) - QR4 a - QR4 (eR4 i)) / QR4 (eR4 i)

lemma Q_eq_QR4 (a : V) : Q a = QR4 (toR4 a) := rfl

lemma root_iff_rootR4 (a : V) : root a ↔ rootR4 (toR4 a) = true := by
  simp [root, rootR4, Q_eq_QR4]

lemma toR4_add (a b : V) : toR4 (a + b) = addR4 (toR4 a) (toR4 b) := rfl
lemma toR4_sub (a b : V) : toR4 (a - b) = subR4 (toR4 a) (toR4 b) := rfl
lemma toR4_neg (a : V) : toR4 (-a) = negR4 (toR4 a) := rfl
lemma toR4_smul2 (a : V) : toR4 ((2 : ℕ) • a) = smulR4 2 (toR4 a) := by
  simp only [toR4, smulR4, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]

lemma toR4_e (i : I) : toR4 (e i) = eR4 i := by
  fin_cases i <;> rfl

lemma pair_eq_pairR4 (a : V) (i : I) : pair a i = pairR4 (toR4 a) i := by
  fin_cases i <;> rfl

-- Canonical ordering: 0..14 have a_0 >= 1 (sorted by height), 15..23 have a_0 = 0 (sorted by height)
def posRootsR4 (i : Fin 24) : R4 :=
  match i.val with
  | 0 => (1, 0, 0, 0)
  | 1 => (1, 1, 0, 0)
  | 2 => (1, 1, 1, 0)
  | 3 => (1, 1, 1, 1)
  | 4 => (1, 1, 2, 0)
  | 5 => (1, 1, 2, 1)
  | 6 => (1, 2, 2, 0)
  | 7 => (1, 1, 2, 2)
  | 8 => (1, 2, 2, 1)
  | 9 => (1, 2, 2, 2)
  | 10 => (1, 2, 3, 1)
  | 11 => (1, 2, 3, 2)
  | 12 => (1, 2, 4, 2)
  | 13 => (1, 3, 4, 2)
  | 14 => (2, 3, 4, 2)
  | 15 => (0, 0, 0, 1)
  | 16 => (0, 0, 1, 0)
  | 17 => (0, 1, 0, 0)
  | 18 => (0, 0, 1, 1)
  | 19 => (0, 1, 1, 0)
  | 20 => (0, 1, 1, 1)
  | 21 => (0, 1, 2, 0)
  | 22 => (0, 1, 2, 1)
  | _ => (0, 1, 2, 2)

def β0 (i : Fin 24) : V := ofR4 (posRootsR4 i)

def w0 : J → V := Sum.elim (fun _ => 0) (fun z => if z.1 then β0 z.2 else -(β0 z.2))

def w0R4 : J → R4 := Sum.elim (fun _ => (0, 0, 0, 0))
  (fun z => if z.1 then posRootsR4 z.2 else negR4 (posRootsR4 z.2))

lemma toR4_w0 (x : J) : toR4 (w0 x) = w0R4 x := by
  rcases x with j | ⟨b, i⟩
  · rfl
  · cases b <;> simp [w0, w0R4, β0, toR4_neg, toR4_ofR4]

lemma posRootsR4_inj : Function.Injective posRootsR4 := by decide

lemma β0_inj : Function.Injective β0 := fun i j h =>
  posRootsR4_inj (by have := congrArg toR4 h; simpa [β0, toR4_ofR4] using this)

lemma posRootsR4_complete (r : R4) :
    (rootR4 r = true ∧ 0 ≤ r.1 ∧ 0 ≤ r.2.1 ∧ 0 ≤ r.2.2.1 ∧ 0 ≤ r.2.2.2) ↔
      ∃ i : Fin 24, posRootsR4 i = r := by
  constructor
  · rintro ⟨hr, h0, h1, h2, h3⟩
    have hq : QR4 r = 1 ∨ QR4 r = 2 := by simpa [rootR4] using hr
    have hq2 : QR4 r ≤ 2 := by omega
    have h12 : 12 * QR4 r =
        6 * (2 * r.1 - r.2.1) ^ 2 + 2 * (3 * r.2.1 - 2 * r.2.2.1) ^ 2 +
        (2 * r.2.2.1 - 3 * r.2.2.2) ^ 2 + 3 * r.2.2.2 ^ 2 := by
      simp only [QR4]; ring
    have ha3 : r.2.2.2 ≤ 2 := by nlinarith
    have hd23 : -4 ≤ 2 * r.2.2.1 - 3 * r.2.2.2 ∧ 2 * r.2.2.1 - 3 * r.2.2.2 ≤ 4 := by
      constructor <;> nlinarith
    have ha2 : r.2.2.1 ≤ 5 := by omega
    have hd12 : -3 ≤ 3 * r.2.1 - 2 * r.2.2.1 ∧ 3 * r.2.1 - 2 * r.2.2.1 ≤ 3 := by
      constructor <;> nlinarith
    have ha1 : r.2.1 ≤ 4 := by omega
    have hd01 : -2 ≤ 2 * r.1 - r.2.1 ∧ 2 * r.1 - r.2.1 ≤ 2 := by
      constructor <;> nlinarith
    have ha0 : r.1 ≤ 3 := by omega
    rcases r with ⟨a0, a1, a2, a3⟩
    dsimp only at h0 h1 h2 h3 ha0 ha1 ha2 ha3 hr
    have hchk : ∀ x0 : Fin 4, ∀ x1 : Fin 5, ∀ x2 : Fin 6, ∀ x3 : Fin 3,
        rootR4 ((x0.val : ℤ), (x1.val : ℤ), (x2.val : ℤ), (x3.val : ℤ)) = true →
        (List.finRange 24).any (fun i => posRootsR4 i == ((x0.val : ℤ), (x1.val : ℤ), (x2.val : ℤ), (x3.val : ℤ))) = true := by
      decide
    have hfin := hchk ⟨a0.toNat, by omega⟩ ⟨a1.toNat, by omega⟩ ⟨a2.toNat, by omega⟩ ⟨a3.toNat, by omega⟩
      (by simpa [Int.toNat_of_nonneg h0, Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2, Int.toNat_of_nonneg h3] using hr)
    rw [List.any_eq_true] at hfin
    rcases hfin with ⟨i, _, hi⟩
    refine ⟨i, ?_⟩
    have hi' := beq_iff_eq.mp hi
    simpa [Int.toNat_of_nonneg h0, Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2, Int.toNat_of_nonneg h3] using hi'
  · rintro ⟨i, rfl⟩
    have hall : ∀ i : Fin 24,
        rootR4 (posRootsR4 i) = true ∧
        0 ≤ (posRootsR4 i).1 ∧ 0 ≤ (posRootsR4 i).2.1 ∧
        0 ≤ (posRootsR4 i).2.2.1 ∧ 0 ≤ (posRootsR4 i).2.2.2 := by decide
    exact hall i

lemma range_β0 : Set.range β0 = {a | root a ∧ ∀ i, 0 ≤ a i} := by
  ext a
  simp only [Set.mem_range, Set.mem_ofPred_eq, root_iff_rootR4]
  constructor
  · rintro ⟨i, rfl⟩
    have h := (posRootsR4_complete (posRootsR4 i)).mpr ⟨i, rfl⟩
    refine ⟨by simpa [β0, toR4_ofR4] using h.1, fun j => ?_⟩
    fin_cases j
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2.1
    · exact h.2.2.2.2
  · rintro ⟨hr, hnn⟩
    obtain ⟨i, hi⟩ := (posRootsR4_complete (toR4 a)).mp ⟨hr, hnn 0, hnn 1, hnn 2, hnn 3⟩
    exact ⟨i, toR4_inj (by simpa [β0, toR4_ofR4] using hi)⟩

-- Any injective enumeration β of F4 positive roots is a permutation of β0!
lemma exists_equiv_β0 (β : Fin 24 → V) (_hinj : Function.Injective β)
    (hrange : Set.range β = {a | root a ∧ ∀ i, 0 ≤ a i}) :
    ∃ σ : Fin 24 ≃ Fin 24, ∀ i, β (σ i) = β0 i := by
  have hmem : ∀ i : Fin 24, ∃ j : Fin 24, β j = β0 i := fun i => by
    have : β0 i ∈ Set.range β := by rw [hrange, ← range_β0]; exact ⟨i, rfl⟩
    exact this
  choose f hf using hmem
  have hfinj : Function.Injective f := fun i1 i2 h =>
    β0_inj (by rw [← hf i1, ← hf i2, h])
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj), hf⟩

-- ============================================================
-- 3. Canonical step0, A0, H0 & bijection conjugation transport
-- ============================================================
open Classical in
noncomputable def stepOf {k : Type*} [Field k] (β : Fin 24 → V) (i : Fin 24)
    (z : PowerSeries k) : Matrix J J (PowerSeries k) :=
  let w : J → V := Sum.elim (fun _ => 0) (fun p => if p.1 then β p.2 else -(β p.2))
  let a := β i
  Matrix.of fun s b : J =>
    let v := w b
    (if s = b then (1 : PowerSeries k) else 0) +
    match b with
    | Sum.inl j => if w s = a then (pair a j : PowerSeries k) * z else 0
    | Sum.inr _ =>
      if v = -a then
        match s with
        | Sum.inl j => ((a j * Q (e j) / Q a : ℤ) : PowerSeries k) * z
        | Sum.inr _ => if w s = a then z ^ 2 else 0
      else if w s = v + a ∧ ¬ root (v - a) then z
      else if w s = v + (2 : ℕ) • a then z ^ 2 else 0

noncomputable abbrev step0 {k : Type*} [Field k] (i : Fin 24) (z : PowerSeries k) :
    Matrix J J (PowerSeries k) :=
  stepOf β0 i z

open Classical in
noncomputable def AOf {k : Type*} [Field k] (β : Fin 24 → V) (c : PowerSeries k) :
    J → PowerSeries k :=
  let w : J → V := Sum.elim (fun _ => 0) (fun p => if p.1 then β p.2 else -(β p.2))
  fun b : J =>
    if (∑ j, w b j) = 1 then (1 : PowerSeries k)
    else if w b = ![0, -1, -2, -2] then c else 0

noncomputable abbrev A0 {k : Type*} [Field k] (c : PowerSeries k) : J → PowerSeries k :=
  AOf β0 c

noncomputable def H0 {k : Type*} [Field k] (B : J → PowerSeries k) : PowerSeries k :=
  ∑ i : I, ((![(2 : ℕ), 3, 2, 1] i : PowerSeries k) * B (Sum.inl i))

def equivJ (σ : Fin 24 ≃ Fin 24) : J ≃ J :=
  Equiv.sumCongr (Equiv.refl I) (Equiv.prodCongr (Equiv.refl Bool) σ)

lemma stepOf_reindex {k : Type*} [Field k] (β : Fin 24 → V) (σ : Fin 24 ≃ Fin 24)
    (hβ : ∀ i, β (σ i) = β0 i) (j : Fin 24) (z : PowerSeries k) (s b : J) :
    stepOf β j z (equivJ σ s) (equivJ σ b) = step0 (σ.symm j) z s b := by
  have hw : ∀ x : J, Sum.elim (fun _ => (0 : V)) (fun p => if p.1 then β p.2 else -(β p.2)) (equivJ σ x) = w0 x := by
    intro x; rcases x with r | ⟨fl, idx⟩
    · rfl
    · cases fl <;> simp [equivJ, w0, hβ]
  have ha : β j = β0 (σ.symm j) := by rw [← hβ (σ.symm j), σ.apply_symm_apply]
  classical
  simp only [step0, stepOf, Matrix.of_apply, hw, ha, Equiv.apply_eq_iff_eq]
  rcases b with jb | ⟨fb, ib⟩
  · rfl
  · rcases s with js | ⟨fs, is⟩ <;> rfl

lemma vecMul_stepOf_reindex {k : Type*} [Field k] (β : Fin 24 → V) (σ : Fin 24 ≃ Fin 24)
    (hβ : ∀ i, β (σ i) = β0 i) (B : J → PowerSeries k) (j : Fin 24) (z : PowerSeries k) (b : J) :
    Matrix.vecMul B (stepOf β j z) (equivJ σ b) =
      Matrix.vecMul (B ∘ equivJ σ) (step0 (σ.symm j) z) b := by
  simp only [Matrix.vecMul, dotProduct]
  rw [← (equivJ σ).sum_comp]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Function.comp_apply, stepOf_reindex β σ hβ]

lemma vecMul_prod_reindex {k : Type*} [Field k] (β : Fin 24 → V) (σ : Fin 24 ≃ Fin 24)
    (hβ : ∀ i, β (σ i) = β0 i) (z : Fin 24 → PowerSeries k) :
    ∀ l : List (Fin 24), ∀ B : J → PowerSeries k, ∀ b : J,
      Matrix.vecMul B (l.map fun j => stepOf β j (z j)).prod (equivJ σ b) =
        Matrix.vecMul (B ∘ equivJ σ) (l.map fun j => step0 (σ.symm j) (z j)).prod b := by
  intro l
  induction l with
  | nil => intro B b; simp [Matrix.vecMul_one]
  | cons j js ih =>
    intro B b
    simp only [List.map_cons, List.prod_cons, ← Matrix.vecMul_vecMul]
    rw [ih (Matrix.vecMul B (stepOf β j (z j))) b]
    congr 1
    funext x
    exact vecMul_stepOf_reindex β σ hβ B j (z j) x

lemma val_reindex {k : Type*} [Field k] (β : Fin 24 → V) (σ : Fin 24 ≃ Fin 24)
    (hβ : ∀ i, β (σ i) = β0 i) (c : PowerSeries k) (z : Fin 24 → PowerSeries k) (b : J) :
    Matrix.vecMul (AOf β c) (List.ofFn fun j => stepOf β j (z j)).prod (equivJ σ b) =
      Matrix.vecMul (A0 c) (List.ofFn fun j => step0 (σ.symm j) (z j)).prod b := by
  have hA : AOf β c ∘ equivJ σ = A0 c := by
    ext x
    have hw : Sum.elim (fun _ => (0 : V)) (fun p => if p.1 then β p.2 else -(β p.2)) (equivJ σ x) = w0 x := by
      rcases x with r | ⟨fl, idx⟩
      · rfl
      · cases fl <;> simp [equivJ, w0, hβ]
    simp only [Function.comp_apply, A0, AOf, hw, w0]
  rw [List.ofFn_eq_map, List.ofFn_eq_map, vecMul_prod_reindex β σ hβ z, hA]

-- ============================================================
-- 4. PowerSeries k helpers in CharP k 2
-- ============================================================
lemma charP_powerSeries_two {k : Type*} [Field k] [CharP k 2] : CharP (PowerSeries k) 2 := by
  constructor
  intro n
  constructor
  · intro h
    have h0 := congrArg PowerSeries.constantCoeff h
    simp only [map_natCast, map_zero] at h0
    exact (CharP.cast_eq_zero_iff k 2 n).mp h0
  · intro h
    rw [← map_natCast (PowerSeries.C (R := k)), (CharP.cast_eq_zero_iff k 2 n).mpr h, map_zero]

lemma add_self_char2 {R : Type*} [CommRing R] [CharP R 2] (a : R) : a + a = 0 := by
  have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
  calc a + a = 2 * a := (two_mul a).symm
    _ = 0 * a := by rw [h2]
    _ = 0 := zero_mul a

lemma intCast_mod_two {R : Type*} [CommRing R] [CharP R 2] (z : ℤ) :
    (z : R) = if z % 2 = 0 then 0 else 1 := by
  have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
  have hdiv : z = 2 * (z / 2) + z % 2 := by omega
  conv_lhs => rw [hdiv]
  push_cast
  rw [h2, zero_mul, zero_add]
  have hm : z % 2 = 0 ∨ z % 2 = 1 := by omega
  rcases hm with h | h <;> simp [h]

lemma X_pow_dvd_mono {k : Type*} [Field k] {a b : ℕ} {f : PowerSeries k}
    (hab : a ≤ b) (h : (PowerSeries.X : PowerSeries k) ^ b ∣ f) :
    (PowerSeries.X : PowerSeries k) ^ a ∣ f :=
  dvd_trans (pow_dvd_pow PowerSeries.X hab) h

lemma X_pow_dvd_mul_pow {k : Type*} [Field k] {a b : ℕ} {f g : PowerSeries k}
    (hf : (PowerSeries.X : PowerSeries k) ^ a ∣ f)
    (hg : (PowerSeries.X : PowerSeries k) ^ b ∣ g) :
    (PowerSeries.X : PowerSeries k) ^ (a + b) ∣ f * g := by
  rw [pow_add]; exact mul_dvd_mul hf hg

lemma coeff_sq_odd_eq_zero {k : Type*} [Field k] [CharP k 2] (y : PowerSeries k) (m : ℕ) :
    PowerSeries.coeff (2 * m + 1) (y ^ 2) = 0 := by
  rw [sq, PowerSeries.coeff_mul]
  apply Finset.sum_involution (fun p _ => (p.2, p.1))
  · intro p _
    rw [mul_comm (PowerSeries.coeff p.2 y), add_self_char2]
  · intro p hp _ hfix
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have h1 : p.2 = p.1 := congrArg Prod.fst hfix
    omega
  · intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢; omega
  · intro p _; rfl

lemma coeff_sq_even_of_dvd {k : Type*} [Field k] [CharP k 2] {u : PowerSeries k} {h : ℕ}
    (hu : (PowerSeries.X : PowerSeries k) ^ h ∣ u) :
    PowerSeries.coeff (2 * h) (u ^ 2) = (PowerSeries.coeff h u) ^ 2 := by
  rw [sq, sq, PowerSeries.coeff_mul]
  have hu0 : ∀ i < h, PowerSeries.coeff i u = 0 := PowerSeries.X_pow_dvd_iff.mp hu
  rw [Finset.sum_eq_single (h, h)]
  · intro p hp hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    by_cases h1 : p.1 < h
    · rw [hu0 p.1 h1, zero_mul]
    · have h2 : p.2 < h := by
        by_contra hge
        exact hne (Prod.ext (by omega) (by omega))
      rw [hu0 p.2 h2, mul_zero]
  · intro hnm
    exfalso; apply hnm; rw [Finset.HasAntidiagonal.mem_antidiagonal]; omega

lemma coeff_eq_zero_of_dvd {k : Type*} [Field k] {f : PowerSeries k} {m : ℕ}
    (hf : (PowerSeries.X : PowerSeries k) ^ m ∣ f) {i : ℕ} (hi : i < m) :
    PowerSeries.coeff i f = 0 :=
  PowerSeries.X_pow_dvd_iff.mp hf i hi

lemma coeff_ne_zero_of_dvd_not_dvd {k : Type*} [Field k] {f : PowerSeries k} {m : ℕ}
    (h1 : (PowerSeries.X : PowerSeries k) ^ m ∣ f)
    (h2 : ¬ (PowerSeries.X : PowerSeries k) ^ (m + 1) ∣ f) :
    PowerSeries.coeff m f ≠ 0 := by
  intro hm
  apply h2
  rw [PowerSeries.X_pow_dvd_iff]
  intro i hi
  by_cases him : i < m
  · exact PowerSeries.X_pow_dvd_iff.mp h1 i him
  · have : i = m := by omega
    subst this; exact hm

lemma odd_val_plus_sq_not_dvd {k : Type*} [Field k] [CharP k 2] {c u y : PowerSeries k} {h : ℕ}
    (hc1 : (PowerSeries.X : PowerSeries k) ∣ c) (hc2 : ¬ (PowerSeries.X : PowerSeries k) ^ 2 ∣ c)
    (hu1 : (PowerSeries.X : PowerSeries k) ^ h ∣ u) (hu2 : ¬ (PowerSeries.X : PowerSeries k) ^ (h + 1) ∣ u) :
    ¬ (PowerSeries.X : PowerSeries k) ^ (2 * h + 2) ∣ c * u ^ 2 + y ^ 2 := by
  intro hd
  have hzero : PowerSeries.coeff (2 * h + 1) (c * u ^ 2 + y ^ 2) = 0 :=
    coeff_eq_zero_of_dvd hd (by omega)
  rw [map_add, coeff_sq_odd_eq_zero y h, add_zero, PowerSeries.coeff_mul] at hzero
  have hc1' : (PowerSeries.X : PowerSeries k) ^ 1 ∣ c := by simpa using hc1
  have hc0 : PowerSeries.coeff 0 c = 0 :=
    coeff_eq_zero_of_dvd hc1' (by omega)
  have hu2_dvd : (PowerSeries.X : PowerSeries k) ^ (2 * h) ∣ u ^ 2 := by
    rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd hu1 2
  rw [Finset.sum_eq_single (1, 2 * h)] at hzero
  · rw [coeff_sq_even_of_dvd hu1] at hzero
    have hc1_ne : PowerSeries.coeff 1 c ≠ 0 :=
      coeff_ne_zero_of_dvd_not_dvd hc1' hc2
    have huh_ne : PowerSeries.coeff h u ≠ 0 :=
      coeff_ne_zero_of_dvd_not_dvd hu1 hu2
    exact mul_ne_zero hc1_ne (pow_ne_zero 2 huh_ne) hzero
  · intro p hp hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    by_cases hp1 : p.1 = 0
    · rw [hp1, hc0, zero_mul]
    · have hp2 : p.2 < 2 * h := by
        by_contra hge
        exact hne (Prod.ext (by omega) (by omega))
      rw [coeff_eq_zero_of_dvd hu2_dvd hp2, mul_zero]
  · intro hnm
    exfalso; apply hnm; rw [Finset.HasAntidiagonal.mem_antidiagonal]; omega

-- ============================================================
-- 5. Pure integer arithmetic for dominance table & h=1 corollaries
-- ============================================================
lemma dom_iff_coords (u v : I → ℕ) :
    dom u v ↔
      (2 * u 0 + 3 * u 1 + 4 * u 2 + 2 * u 3 ≤ 2 * v 0 + 3 * v 1 + 4 * v 2 + 2 * v 3) ∧
      (3 * u 0 + 6 * u 1 + 8 * u 2 + 4 * u 3 ≤ 3 * v 0 + 6 * v 1 + 8 * v 2 + 4 * v 3) ∧
      (2 * u 0 + 4 * u 1 + 6 * u 2 + 3 * u 3 ≤ 2 * v 0 + 4 * v 1 + 6 * v 2 + 3 * v 3) ∧
      (u 0 + 2 * u 1 + 3 * u 2 + 2 * u 3 ≤ v 0 + 2 * v 1 + 3 * v 2 + 2 * v 3) := by
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2, h 3⟩
  · rintro ⟨h0, h1, h2, h3⟩ i
    fin_cases i <;> assumption

lemma dom_top_Dn0 (n h : ℕ) (_hn : 2 ≤ n) (hh : 1 ≤ h) (hhn : h < n) :
    dom (top n h) (D n 0) := by
  rw [dom_iff_coords]
  unfold top
  split_ifs with h1 h2 h3 h4
  · simp [D]
  · simp [D]; omega
  · simp [D]; omega
  · simp [D]; omega
  · simp [D]; omega

lemma top_shape (n h : ℕ) :
    top n h = ![0, 0, 0, 1] ∨ (top n h = D (top n h 0) (top n h 1) ∧ top n h 1 ≤ 1) := by
  right
  unfold top
  split_ifs <;> refine ⟨?_, by simp [D]⟩ <;> (ext i; fin_cases i <;> simp [D])

lemma top_L_le_u0 (n h : ℕ) (_hn : 2 ≤ n) (hh : 1 ≤ h) (hhn : h < n) :
    0 < hgt (top n h) - n → hgt (top n h) - n ≤ top n h 0 := by
  unfold top
  split_ifs with h1 h2 h3 h4 <;> simp [hgt, D] <;> omega

lemma dom_u_top_of_bounds (n h : ℕ) (hn : 2 ≤ n) (hh : 1 ≤ h) (_hhn : h < n)
    (u : I → ℕ)
    (hdomn : dom u (D n 0))
    (hshape : u = ![0, 0, 0, 1] ∨ (u = D (u 0) (u 1) ∧ u 1 ≤ 1))
    (hL0 : 0 < hgt u - n → hgt u - n ≤ u 0)
    (hb0 : ∀ j : ℕ, u = D j 0 → n + h < 2 * j → j ≤ 2 * h + 1)
    (hb1 : ∀ j : ℕ, u = D j 1 → n + h < 2 * j + 3 → j ≤ 2 * h) :
    dom u (top n h) := by
  rw [dom_iff_coords] at hdomn ⊢
  simp only [D, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hdomn
  rcases hshape with rfl | ⟨hu_eq, hb_le⟩
  · -- u = ![0, 0, 0, 1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    unfold top
    split_ifs with h1 h2 h3 h4 <;> simp [D] <;> omega
  · set j := u 0
    set b := u 1
    have hbu : b = 0 ∨ b = 1 := by omega
    rcases hbu with hb | hb
    · have huD : u = D j 0 := by rw [hu_eq, hb]
      rw [huD] at hdomn hL0 ⊢
      have hjb : n + h < 2 * j → j ≤ 2 * h + 1 := hb0 j huD
      simp only [D, hgt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hdomn hL0 ⊢
      unfold top
      split_ifs with h1 h2 h3 h4
      · simp [D]; omega
      · simp [D]; omega
      · simp [D]; omega
      · rcases h4 with ⟨m, hm⟩; simp [D]; omega
      · have hodd : (n + h) % 2 = 1 := by
          by_contra he; apply h4; exact ⟨(n + h) / 2, by omega⟩
        simp [D]; omega
    · have huD : u = D j 1 := by rw [hu_eq, hb]
      rw [huD] at hdomn hL0 ⊢
      have hjb : n + h < 2 * j + 3 → j ≤ 2 * h := hb1 j huD
      simp only [D, hgt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hdomn hL0 ⊢
      unfold top
      split_ifs with h1 h2 h3 h4
      · simp [D]; omega
      · simp [D]; omega
      · simp [D]; omega
      · rcases h4 with ⟨m, hm⟩; simp [D]; omega
      · have hodd : (n + h) % 2 = 1 := by
          by_contra he; apply h4; exact ⟨(n + h) / 2, by omega⟩
        simp [D]; omega

lemma h_eq_1_corollaries (n : ℕ) (_hn : 2 ≤ n)
    (u : I → ℕ) (hdom : dom u (top n 1)) :
    (6 ≤ n → hgt u ≤ n + 1) ∧ (4 ≤ n → u = D n 0 → False) := by
  have h0 : hgt u ≤ hgt (top n 1) := hdom 0
  constructor
  · intro hn6
    unfold top at h0
    split_ifs at h0 with h1 h2 h3 h4
    · omega
    · omega
    · omega
    · rcases h4 with ⟨m, hm⟩; simp only [hgt, D, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 ⊢; omega
    · simp only [hgt, D, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 ⊢; omega
  · intro hn4 hu
    rw [hu] at h0
    unfold top at h0
    split_ifs at h0 with h1 h2 h3 h4
    · omega
    · simp [hgt, D] at h0; omega
    · simp [hgt, D] at h0; omega
    · simp [hgt, D] at h0; omega
    · simp [hgt, D] at h0; omega

end Conjectures.LanglandsBridges.LongShortRootStationaryMaximum
