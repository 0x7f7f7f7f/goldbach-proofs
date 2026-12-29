import Mathlib

namespace Conjectures.LanglandsBridges.OpenHeckeCellOrigin

-- ============================================================
-- 1. Core E8 lattice and root definitions matching the statement
-- ============================================================
abbrev Λ := Fin 8 → ℤ

def D (a b : Λ) : ℤ :=
  (∑ i : Fin 8, a i * b i) - a 0 * b 1 - a 0 * b 2 - a 2 * b 3 -
    a 0 * b 4 - a 4 * b 5 - a 5 * b 6 - a 6 * b 7

def e (i j : Fin 8) : ℤ := if i = j then (1 : ℤ) else 0

def pair (a b : Λ) : ℤ := D a b + D b a

def θ : Λ := ![6, 3, 4, 2, 5, 4, 3, 2]

def ht (a : Λ) : ℤ := ∑ i : Fin 8, a i

-- ============================================================
-- 2. Fast decidable R8 structure (O(1) DecidableEq)
-- ============================================================
structure R8 where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  c4 : ℤ
  c5 : ℤ
  c6 : ℤ
  c7 : ℤ
  deriving DecidableEq

def toR8 (a : Λ) : R8 := ⟨a 0, a 1, a 2, a 3, a 4, a 5, a 6, a 7⟩

def ofR8 (r : R8) : Λ := ![r.c0, r.c1, r.c2, r.c3, r.c4, r.c5, r.c6, r.c7]

lemma toR8_ofR8 (r : R8) : toR8 (ofR8 r) = r := by
  cases r; rfl

lemma ofR8_toR8 (a : Λ) : ofR8 (toR8 a) = a := by
  ext i; fin_cases i <;> rfl

lemma toR8_inj {a b : Λ} (h : toR8 a = toR8 b) : a = b := by
  rw [← ofR8_toR8 a, ← ofR8_toR8 b, h]

def DR8 (a b : R8) : ℤ :=
  a.c0 * b.c0 + a.c1 * b.c1 + a.c2 * b.c2 + a.c3 * b.c3 +
    a.c4 * b.c4 + a.c5 * b.c5 + a.c6 * b.c6 + a.c7 * b.c7 -
    a.c0 * b.c1 - a.c0 * b.c2 - a.c2 * b.c3 - a.c0 * b.c4 -
    a.c4 * b.c5 - a.c5 * b.c6 - a.c6 * b.c7

def htR8 (a : R8) : ℤ := a.c0 + a.c1 + a.c2 + a.c3 + a.c4 + a.c5 + a.c6 + a.c7

def addR8 (a b : R8) : R8 :=
  ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3,
   a.c4 + b.c4, a.c5 + b.c5, a.c6 + b.c6, a.c7 + b.c7⟩

def subR8 (a b : R8) : R8 :=
  ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3,
   a.c4 - b.c4, a.c5 - b.c5, a.c6 - b.c6, a.c7 - b.c7⟩

def negR8 (a : R8) : R8 :=
  ⟨-a.c0, -a.c1, -a.c2, -a.c3, -a.c4, -a.c5, -a.c6, -a.c7⟩

def θR8 : R8 := ⟨6, 3, 4, 2, 5, 4, 3, 2⟩

def eR8 : Fin 8 → R8
  | 0 => ⟨1, 0, 0, 0, 0, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0, 0, 0, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0, 0, 0, 0, 0⟩
  | 3 => ⟨0, 0, 0, 1, 0, 0, 0, 0⟩
  | 4 => ⟨0, 0, 0, 0, 1, 0, 0, 0⟩
  | 5 => ⟨0, 0, 0, 0, 0, 1, 0, 0⟩
  | 6 => ⟨0, 0, 0, 0, 0, 0, 1, 0⟩
  | 7 => ⟨0, 0, 0, 0, 0, 0, 0, 1⟩

lemma D_eq_DR8 (a b : Λ) : D a b = DR8 (toR8 a) (toR8 b) := by
  simp only [D, DR8, toR8, Fin.sum_univ_eight]

lemma ht_eq_htR8 (a : Λ) : ht a = htR8 (toR8 a) := by
  simp only [ht, htR8, toR8, Fin.sum_univ_eight]

lemma toR8_add (a b : Λ) : toR8 (a + b) = addR8 (toR8 a) (toR8 b) := rfl
lemma toR8_sub (a b : Λ) : toR8 (a - b) = subR8 (toR8 a) (toR8 b) := rfl
lemma toR8_neg (a : Λ) : toR8 (-a) = negR8 (toR8 a) := rfl
lemma toR8_θ : toR8 θ = θR8 := rfl
lemma toR8_e (i : Fin 8) : toR8 (e i) = eR8 i := by fin_cases i <;> rfl

-- ============================================================
-- 3. Bilinear identities & orthonormal embedding 8 * D a a = sum u_i^2
-- ============================================================
lemma D_add_left (a b c : Λ) : D (a + b) c = D a c + D b c := by
  simp only [D_eq_DR8, toR8_add, DR8, addR8]; ring

lemma D_add_right (a b c : Λ) : D a (b + c) = D a b + D a c := by
  simp only [D_eq_DR8, toR8_add, DR8, addR8]; ring

lemma D_sub_left (a b c : Λ) : D (a - b) c = D a c - D b c := by
  simp only [D_eq_DR8, toR8_sub, DR8, subR8]; ring

lemma D_sub_right (a b c : Λ) : D a (b - c) = D a b - D a c := by
  simp only [D_eq_DR8, toR8_sub, DR8, subR8]; ring

lemma D_neg_left (a b : Λ) : D (-a) b = -D a b := by
  simp only [D_eq_DR8, toR8_neg, DR8, negR8]; ring

lemma D_neg_right (a b : Λ) : D a (-b) = -D a b := by
  simp only [D_eq_DR8, toR8_neg, DR8, negR8]; ring

lemma D_neg_neg (a : Λ) : D (-a) (-a) = D a a := by
  rw [D_neg_left, D_neg_right, neg_neg]

lemma D_zero_left (b : Λ) : D 0 b = 0 := by
  simp only [D, Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]

lemma D_zero_right (a : Λ) : D a 0 = 0 := by
  simp only [D, Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero]

lemma D_sub_self_eq (a b : Λ) : D (a - b) (a - b) = D a a - pair a b + D b b := by
  rw [D_sub_left, D_sub_right, D_sub_right, pair]; ring

lemma D_add_self_eq (a b : Λ) : D (a + b) (a + b) = D a a + pair a b + D b b := by
  rw [D_add_left, D_add_right, D_add_right, pair]; ring

lemma pair_comm (a b : Λ) : pair a b = pair b a := by
  simp only [pair]; ring

lemma pair_self (a : Λ) : pair a a = 2 * D a a := by
  simp only [pair]; ring

lemma pair_θ (r : Λ) : pair θ r = r 7 := by
  rw [pair, D_eq_DR8, D_eq_DR8, toR8_θ]
  simp only [θR8, DR8, toR8]; ring

lemma pair_neg_θ (r : Λ) : pair (-θ) r = -r 7 := by
  rw [pair, D_neg_left, D_neg_right, ← neg_add, ← pair, pair_θ]

lemma sum_pair_e_mul (b : Λ) : (∑ j : Fin 8, pair b (e j) * b j) = 2 * D b b := by
  simp only [Fin.sum_univ_eight, pair, D, e, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    mul_one, mul_zero, zero_mul, one_mul, add_zero, zero_add, sub_zero]
  ring

lemma D_sub_sub_ne_one {b r : Λ} (hb : D b b = 1) (hr : D r r = 1)
    (hrb : D (r - b) (r - b) = 1) : D (r - b - b) (r - b - b) ≠ 1 := by
  have hp : pair r b = 1 := by
    have := D_sub_self_eq r b; linarith
  have h2 : D (r - b - b) (r - b - b) = 3 := by
    have h1 := D_sub_self_eq (r - b) b
    have hp2 : pair (r - b) b = pair r b - pair b b := by
      simp only [pair, D_sub_left, D_sub_right]; ring
    have hpb : pair b b = 2 := by rw [pair_self, hb]; ring
    linarith
  omega

lemma D_eq_one_ne_zero {b : Λ} (hb : D b b = 1) : b ≠ 0 := by
  intro h; subst h; rw [D_zero_left] at hb; omega

lemma D_neg_sub_ne_one {b : Λ} (hb : D b b = 1) : D (-b - b) (-b - b) ≠ 1 := by
  have h1 : D (-b - b) (-b - b) = 4 := by
    have := D_sub_self_eq (-b) b
    have hp : pair (-b) b = -2 := by
      simp only [pair, D_neg_left, D_neg_right]; linarith
    rw [D_neg_neg, hb, hp] at this; linarith
  omega

lemma D_sub_self_ne_one (b : Λ) : D (b - b) (b - b) ≠ 1 := by
  rw [sub_self, D_zero_left]; omega

lemma D_e_self (i : Fin 8) : D (e i) (e i) = 1 := by
  fin_cases i <;> decide

lemma D_θ_self : D θ θ = 1 := by decide

-- Exact orthonormal coordinates u0..u7 with 8 * D a a = sum u_i^2
def uOfR8 (r : R8) : R8 :=
  ⟨2 * r.c7 - r.c3, 2 * r.c6 - 2 * r.c7 - r.c3, 2 * r.c5 - 2 * r.c6 - r.c3,
   2 * r.c4 - 2 * r.c5 - r.c3, 2 * r.c0 - 2 * r.c4 - r.c3,
   -2 * r.c0 + 2 * r.c1 + 2 * r.c2 - r.c3, 2 * r.c1 - 2 * r.c2 + r.c3, r.c3⟩

lemma eight_mul_DR8_eq_sum_sq (r : R8) :
    let u := uOfR8 r
    8 * DR8 r r =
      u.c0 ^ 2 + u.c1 ^ 2 + u.c2 ^ 2 + u.c3 ^ 2 +
      u.c4 ^ 2 + u.c5 ^ 2 + u.c6 ^ 2 + u.c7 ^ 2 := by
  cases r; simp only [uOfR8, DR8]; ring

def fromU (u : R8) : R8 :=
  ⟨(u.c0 + u.c1 + u.c2 + u.c3 + u.c4 + 5 * u.c7) / 2,
   (u.c0 + u.c1 + u.c2 + u.c3 + u.c4 + u.c5 + u.c6 + 5 * u.c7) / 4,
   (u.c0 + u.c1 + u.c2 + u.c3 + u.c4 + u.c5 - u.c6 + 7 * u.c7) / 4,
   u.c7,
   (u.c0 + u.c1 + u.c2 + u.c3 + 4 * u.c7) / 2,
   (u.c0 + u.c1 + u.c2 + 3 * u.c7) / 2,
   (u.c0 + u.c1 + 2 * u.c7) / 2,
   (u.c0 + u.c7) / 2⟩

lemma fromU_uOfR8 (r : R8) : fromU (uOfR8 r) = r := by
  cases r
  simp only [fromU, uOfR8, R8.mk.injEq]
  refine ⟨by omega, by omega, by omega, trivial, by omega, by omega, by omega, by omega⟩

-- ============================================================
-- 4. Complete list of 56 grade-1 roots & root classification
-- ============================================================
def bRootsList : List R8 := [
  ⟨0, 0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 0, 0, 0, 0, 1, 1⟩, ⟨0, 0, 0, 0, 0, 1, 1, 1⟩, ⟨0, 0, 0, 0, 1, 1, 1, 1⟩,
  ⟨1, 0, 0, 0, 1, 1, 1, 1⟩, ⟨1, 0, 1, 0, 1, 1, 1, 1⟩, ⟨1, 1, 0, 0, 1, 1, 1, 1⟩, ⟨1, 0, 1, 1, 1, 1, 1, 1⟩,
  ⟨1, 1, 1, 0, 1, 1, 1, 1⟩, ⟨1, 1, 1, 1, 1, 1, 1, 1⟩, ⟨2, 1, 1, 0, 1, 1, 1, 1⟩, ⟨2, 1, 1, 0, 2, 1, 1, 1⟩,
  ⟨2, 1, 1, 1, 1, 1, 1, 1⟩, ⟨2, 1, 1, 0, 2, 2, 1, 1⟩, ⟨2, 1, 1, 1, 2, 1, 1, 1⟩, ⟨2, 1, 2, 1, 1, 1, 1, 1⟩,
  ⟨2, 1, 1, 0, 2, 2, 2, 1⟩, ⟨2, 1, 1, 1, 2, 2, 1, 1⟩, ⟨2, 1, 2, 1, 2, 1, 1, 1⟩, ⟨2, 1, 1, 1, 2, 2, 2, 1⟩,
  ⟨2, 1, 2, 1, 2, 2, 1, 1⟩, ⟨3, 1, 2, 1, 2, 1, 1, 1⟩, ⟨2, 1, 2, 1, 2, 2, 2, 1⟩, ⟨3, 1, 2, 1, 2, 2, 1, 1⟩,
  ⟨3, 2, 2, 1, 2, 1, 1, 1⟩, ⟨3, 1, 2, 1, 2, 2, 2, 1⟩, ⟨3, 1, 2, 1, 3, 2, 1, 1⟩, ⟨3, 2, 2, 1, 2, 2, 1, 1⟩,
  ⟨3, 1, 2, 1, 3, 2, 2, 1⟩, ⟨3, 2, 2, 1, 2, 2, 2, 1⟩, ⟨3, 2, 2, 1, 3, 2, 1, 1⟩, ⟨3, 1, 2, 1, 3, 3, 2, 1⟩,
  ⟨3, 2, 2, 1, 3, 2, 2, 1⟩, ⟨4, 2, 2, 1, 3, 2, 1, 1⟩, ⟨3, 2, 2, 1, 3, 3, 2, 1⟩, ⟨4, 2, 2, 1, 3, 2, 2, 1⟩,
  ⟨4, 2, 3, 1, 3, 2, 1, 1⟩, ⟨4, 2, 2, 1, 3, 3, 2, 1⟩, ⟨4, 2, 3, 1, 3, 2, 2, 1⟩, ⟨4, 2, 3, 2, 3, 2, 1, 1⟩,
  ⟨4, 2, 2, 1, 4, 3, 2, 1⟩, ⟨4, 2, 3, 1, 3, 3, 2, 1⟩, ⟨4, 2, 3, 2, 3, 2, 2, 1⟩, ⟨4, 2, 3, 1, 4, 3, 2, 1⟩,
  ⟨4, 2, 3, 2, 3, 3, 2, 1⟩, ⟨4, 2, 3, 2, 4, 3, 2, 1⟩, ⟨5, 2, 3, 1, 4, 3, 2, 1⟩, ⟨5, 2, 3, 2, 4, 3, 2, 1⟩,
  ⟨5, 3, 3, 1, 4, 3, 2, 1⟩, ⟨5, 2, 4, 2, 4, 3, 2, 1⟩, ⟨5, 3, 3, 2, 4, 3, 2, 1⟩, ⟨5, 3, 4, 2, 4, 3, 2, 1⟩,
  ⟨6, 3, 4, 2, 4, 3, 2, 1⟩, ⟨6, 3, 4, 2, 5, 3, 2, 1⟩, ⟨6, 3, 4, 2, 5, 4, 2, 1⟩, ⟨6, 3, 4, 2, 5, 4, 3, 1⟩
]

def posOrNegR8 (r : R8) : Bool :=
  (decide (0 ≤ r.c0) && decide (0 ≤ r.c1) && decide (0 ≤ r.c2) && decide (0 ≤ r.c3) &&
   decide (0 ≤ r.c4) && decide (0 ≤ r.c5) && decide (0 ≤ r.c6) && decide (0 ≤ r.c7)) ||
  (decide (r.c0 ≤ 0) && decide (r.c1 ≤ 0) && decide (r.c2 ≤ 0) && decide (r.c3 ≤ 0) &&
   decide (r.c4 ≤ 0) && decide (r.c5 ≤ 0) && decide (r.c6 ≤ 0) && decide (r.c7 ≤ 0))

def checkU (u : R8) : Bool :=
  let r := fromU u
  if uOfR8 r == u then
    posOrNegR8 r && (if r.c7 == 1 then bRootsList.contains r else true)
  else true

def mkEvenU (i j : Fin 8) (s1 s2 : Bool) : R8 :=
  let f (k : Fin 8) : ℤ :=
    if k == i then (if s1 then 2 else -2)
    else if k == j then (if s2 then 2 else -2)
    else 0
  ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7⟩

def mkOddU (m : ℕ) : R8 :=
  let f (k : ℕ) : ℤ := if (m >>> k) % 2 == 0 then 1 else -1
  ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7⟩

private lemma checkU_even : ∀ i j : Fin 8, i.val < j.val → ∀ s1 s2 : Bool,
    checkU (mkEvenU i j s1 s2) = true := by decide

private lemma checkU_odd_0 : ∀ m : Fin 64, checkU (mkOddU m.val) = true := by decide
private lemma checkU_odd_1 : ∀ m : Fin 64, checkU (mkOddU (64 + m.val)) = true := by decide
private lemma checkU_odd_2 : ∀ m : Fin 64, checkU (mkOddU (128 + m.val)) = true := by decide
private lemma checkU_odd_3 : ∀ m : Fin 64, checkU (mkOddU (192 + m.val)) = true := by decide

private lemma checkU_odd (m : Fin 256) : checkU (mkOddU m.val) = true := by
  by_cases h1 : m.val < 64
  · exact checkU_odd_0 ⟨m.val, h1⟩
  · by_cases h2 : m.val < 128
    · have := checkU_odd_1 ⟨m.val - 64, by omega⟩
      rwa [show 64 + (m.val - 64) = m.val by omega] at this
    · by_cases h3 : m.val < 192
      · have := checkU_odd_2 ⟨m.val - 128, by omega⟩
        rwa [show 128 + (m.val - 128) = m.val by omega] at this
      · have := checkU_odd_3 ⟨m.val - 192, by omega⟩
        rwa [show 192 + (m.val - 192) = m.val by omega] at this

private lemma bRootsList_valid :
    bRootsList.all (fun r => decide (DR8 r r = 1) && decide (r.c7 = 1) &&
      decide (1 ≤ htR8 r) && decide (htR8 r ≤ 28) &&
      decide (0 ≤ r.c0) && decide (0 ≤ r.c1) && decide (0 ≤ r.c2) && decide (0 ≤ r.c3) &&
      decide (0 ≤ r.c4) && decide (0 ≤ r.c5) && decide (0 ≤ r.c6)) = true := by
  decide

private lemma root_u_class (r : R8) (hr : DR8 r r = 1) :
    (∃ i j : Fin 8, i.val < j.val ∧ ∃ s1 s2 : Bool, uOfR8 r = mkEvenU i j s1 s2) ∨
    (∃ m : Fin 256, uOfR8 r = mkOddU m.val) := by
  have hsq := eight_mul_DR8_eq_sum_sq r
  rw [hr] at hsq
  rcases r with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  set u0 := 2 * a7 - a3
  set u1 := 2 * a6 - 2 * a7 - a3
  set u2 := 2 * a5 - 2 * a6 - a3
  set u3 := 2 * a4 - 2 * a5 - a3
  set u4 := 2 * a0 - 2 * a4 - a3
  set u5 := -2 * a0 + 2 * a1 + 2 * a2 - a3
  set u6 := 2 * a1 - 2 * a2 + a3
  set u7 := a3
  change 8 * 1 = u0 ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2 + u5 ^ 2 + u6 ^ 2 + u7 ^ 2 at hsq
  by_cases hpar : a3 % 2 = 0
  · left
    have hval : ∀ x : ℤ, x % 2 = 0 → x ^ 2 ≤ 8 → x = 0 ∨ x = 2 ∨ x = -2 := by
      intro x hx hle
      have hbd : -3 ≤ x ∧ x ≤ 3 := by
        constructor <;> nlinarith
      omega
    have hv0 := hval u0 (by omega) (by nlinarith)
    have hv1 := hval u1 (by omega) (by nlinarith)
    have hv2 := hval u2 (by omega) (by nlinarith)
    have hv3 := hval u3 (by omega) (by nlinarith)
    have hv4 := hval u4 (by omega) (by nlinarith)
    have hv5 := hval u5 (by omega) (by nlinarith)
    have hv6 := hval u6 (by omega) (by nlinarith)
    have hv7 := hval u7 (by omega) (by nlinarith)
    let vec : Fin 8 → ℤ := ![u0, u1, u2, u3, u4, u5, u6, u7]
    let indNZ : ℤ → ℕ := fun x => if x = 0 then 0 else 1
    have hnz_sum : (∑ k : Fin 8, indNZ (vec k)) = 2 := by
      have h4 : ∀ x : ℤ, (x = 0 ∨ x = 2 ∨ x = -2) → x ^ 2 = 4 * (indNZ x : ℤ) := by
        intro x hx; rcases hx with rfl | rfl | rfl <;> simp [indNZ]
      have hs : (∑ k : Fin 8, vec k ^ 2) = 8 := by
        simp only [Fin.sum_univ_eight, vec, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]; linarith
      have hterm : ∀ k : Fin 8, vec k ^ 2 = 4 * (indNZ (vec k) : ℤ) := by
        intro k; fin_cases k
        · exact h4 u0 hv0
        · exact h4 u1 hv1
        · exact h4 u2 hv2
        · exact h4 u3 hv3
        · exact h4 u4 hv4
        · exact h4 u5 hv5
        · exact h4 u6 hv6
        · exact h4 u7 hv7
      have h4s : 4 * ((∑ k : Fin 8, indNZ (vec k) : ℕ) : ℤ) = 8 := by
        rw [Nat.cast_sum, Finset.mul_sum, ← hs]
        exact Finset.sum_congr rfl fun k _ => (hterm k).symm
      omega
    have hcard : (Finset.univ.filter fun k : Fin 8 => vec k ≠ 0).card = 2 := by
      rw [Finset.card_filter]; convert hnz_sum using 2 with k; dsimp only [indNZ]; split_ifs <;> simp_all
    obtain ⟨i, j, hij, hs_eq⟩ := Finset.card_eq_two.mp hcard
    have hlt_or : i.val < j.val ∨ j.val < i.val := lt_or_gt_of_ne (fun h => hij (Fin.ext h))
    have hpair : ∃ p q : Fin 8, p.val < q.val ∧
        Finset.univ.filter (fun k : Fin 8 => vec k ≠ 0) = {p, q} := by
      rcases hlt_or with h | h
      · exact ⟨i, j, h, hs_eq⟩
      · exact ⟨j, i, h, by rw [hs_eq, Finset.pair_comm]⟩
    obtain ⟨p, q, hpq, hfilt⟩ := hpair
    have hvec_all : ∀ k : Fin 8, vec k = 0 ∨ vec k = 2 ∨ vec k = -2 := by
      intro k; fin_cases k
      · exact hv0
      · exact hv1
      · exact hv2
      · exact hv3
      · exact hv4
      · exact hv5
      · exact hv6
      · exact hv7
    have hvec_p : vec p = 2 ∨ vec p = -2 := by
      have hp_mem : p ∈ Finset.univ.filter (fun k : Fin 8 => vec k ≠ 0) := by rw [hfilt]; simp
      have hp_ne : vec p ≠ 0 := (Finset.mem_filter.mp hp_mem).2
      exact (hvec_all p).resolve_left hp_ne
    have hvec_q : vec q = 2 ∨ vec q = -2 := by
      have hq_mem : q ∈ Finset.univ.filter (fun k : Fin 8 => vec k ≠ 0) := by rw [hfilt]; simp
      have hq_ne : vec q ≠ 0 := (Finset.mem_filter.mp hq_mem).2
      exact (hvec_all q).resolve_left hq_ne
    have hvec_zero : ∀ k : Fin 8, k ≠ p → k ≠ q → vec k = 0 := by
      intro k hkp hkq
      by_contra hkn
      have hk_mem : k ∈ Finset.univ.filter (fun k : Fin 8 => vec k ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkn⟩
      rw [hfilt] at hk_mem
      simp [hkp, hkq] at hk_mem
    refine ⟨p, q, hpq, decide (vec p = 2), decide (vec q = 2), ?_⟩
    have hpt : ∀ k : Fin 8, vec k =
        (if k == p then (if decide (vec p = 2) then 2 else -2)
         else if k == q then (if decide (vec q = 2) then 2 else -2)
         else 0) := by
      intro k
      by_cases hkp : k = p
      · subst hkp; simp only [beq_self_eq_true, ↓reduceIte]; rcases hvec_p with h | h <;> simp [h]
      · have hkpf : (k == p) = false := beq_false_of_ne hkp
        simp only [hkpf, Bool.false_eq_true, ↓reduceIte]
        by_cases hkq : k = q
        · subst hkq; simp only [beq_self_eq_true, ↓reduceIte]; rcases hvec_q with h | h <;> simp [h]
        · have hkqf : (k == q) = false := beq_false_of_ne hkq
          simp only [hkqf, Bool.false_eq_true, ↓reduceIte]
          exact hvec_zero k hkp hkq
    change R8.mk (vec 0) (vec 1) (vec 2) (vec 3) (vec 4) (vec 5) (vec 6) (vec 7) = mkEvenU p q _ _
    simp only [mkEvenU, R8.mk.injEq]
    exact ⟨hpt 0, hpt 1, hpt 2, hpt 3, hpt 4, hpt 5, hpt 6, hpt 7⟩
  · right
    have hge1 : ∀ x : ℤ, x % 2 ≠ 0 → 1 ≤ x ^ 2 := fun x hx => by
      have : 1 ≤ x ∨ x ≤ -1 := by omega
      rcases this with h | h <;> nlinarith
    have hsq1 : ∀ x : ℤ, x % 2 ≠ 0 → x ^ 2 ≤ 1 → x = 1 ∨ x = -1 := fun x hx hle => by
      have : -1 ≤ x ∧ x ≤ 1 := by constructor <;> nlinarith
      omega
    have g0 := hge1 u0 (by omega); have g1 := hge1 u1 (by omega)
    have g2 := hge1 u2 (by omega); have g3 := hge1 u3 (by omega)
    have g4 := hge1 u4 (by omega); have g5 := hge1 u5 (by omega)
    have g6 := hge1 u6 (by omega); have g7 := hge1 u7 (by omega)
    have o0 := hsq1 u0 (by omega) (by linarith)
    have o1 := hsq1 u1 (by omega) (by linarith)
    have o2 := hsq1 u2 (by omega) (by linarith)
    have o3 := hsq1 u3 (by omega) (by linarith)
    have o4 := hsq1 u4 (by omega) (by linarith)
    have o5 := hsq1 u5 (by omega) (by linarith)
    have o6 := hsq1 u6 (by omega) (by linarith)
    have o7 := hsq1 u7 (by omega) (by linarith)
    let b0 : ℕ := if u0 = 1 then 0 else 1
    let b1 : ℕ := if u1 = 1 then 0 else 1
    let b2 : ℕ := if u2 = 1 then 0 else 1
    let b3 : ℕ := if u3 = 1 then 0 else 1
    let b4 : ℕ := if u4 = 1 then 0 else 1
    let b5 : ℕ := if u5 = 1 then 0 else 1
    let b6 : ℕ := if u6 = 1 then 0 else 1
    let b7 : ℕ := if u7 = 1 then 0 else 1
    have hb0 : b0 ≤ 1 := by dsimp [b0]; split_ifs <;> omega
    have hb1 : b1 ≤ 1 := by dsimp [b1]; split_ifs <;> omega
    have hb2 : b2 ≤ 1 := by dsimp [b2]; split_ifs <;> omega
    have hb3 : b3 ≤ 1 := by dsimp [b3]; split_ifs <;> omega
    have hb4 : b4 ≤ 1 := by dsimp [b4]; split_ifs <;> omega
    have hb5 : b5 ≤ 1 := by dsimp [b5]; split_ifs <;> omega
    have hb6 : b6 ≤ 1 := by dsimp [b6]; split_ifs <;> omega
    have hb7 : b7 ≤ 1 := by dsimp [b7]; split_ifs <;> omega
    let mval : ℕ := b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5 + 64 * b6 + 128 * b7
    have hm_lt : mval < 256 := by omega
    refine ⟨⟨mval, hm_lt⟩, ?_⟩
    change R8.mk u0 u1 u2 u3 u4 u5 u6 u7 = mkOddU mval
    simp only [mkOddU, R8.mk.injEq]
    have hbit : ∀ (x : ℤ) (_hx : x = 1 ∨ x = -1) (k : ℕ),
        (k = if x = 1 then 0 else 1) → x = (if k == 0 then (1 : ℤ) else -1) := by
      intro x hx k hk; rcases hx with rfl | rfl <;> simp_all
    refine ⟨hbit u0 o0 _ (by omega), hbit u1 o1 _ (by omega), hbit u2 o2 _ (by omega),
            hbit u3 o3 _ (by omega), hbit u4 o4 _ (by omega), hbit u5 o5 _ (by omega),
            hbit u6 o6 _ (by omega), hbit u7 o7 _ (by omega)⟩

lemma root_checkU_of_D {r : Λ} (hr : D r r = 1) :
    posOrNegR8 (toR8 r) = true ∧ (r 7 = 1 → toR8 r ∈ bRootsList) := by
  have hr8 : DR8 (toR8 r) (toR8 r) = 1 := by rw [← D_eq_DR8]; exact hr
  have hchk : checkU (uOfR8 (toR8 r)) = true := by
    rcases root_u_class (toR8 r) hr8 with ⟨i, j, hij, s1, s2, heq⟩ | ⟨m, heq⟩
    · rw [heq]; exact checkU_even i j hij s1 s2
    · rw [heq]; exact checkU_odd m
  simp only [checkU, fromU_uOfR8, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
  refine ⟨hchk.1, fun hr7 => ?_⟩
  have h2 := hchk.2
  have h7 : (toR8 r).c7 = 1 := hr7
  simp only [h7, beq_self_eq_true, ↓reduceIte, List.contains_eq_mem] at h2
  exact of_decide_eq_true h2

lemma root_pos_or_neg {r : Λ} (hr : D r r = 1) : (∀ i, 0 ≤ r i) ∨ (∀ i, r i ≤ 0) := by
  have h := (root_checkU_of_D hr).1
  simp only [posOrNegR8, toR8, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ |
                ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  · left; intro i; fin_cases i
    · exact of_decide_eq_true h0
    · exact of_decide_eq_true h1
    · exact of_decide_eq_true h2
    · exact of_decide_eq_true h3
    · exact of_decide_eq_true h4
    · exact of_decide_eq_true h5
    · exact of_decide_eq_true h6
    · exact of_decide_eq_true h7
  · right; intro i; fin_cases i
    · exact of_decide_eq_true h0
    · exact of_decide_eq_true h1
    · exact of_decide_eq_true h2
    · exact of_decide_eq_true h3
    · exact of_decide_eq_true h4
    · exact of_decide_eq_true h5
    · exact of_decide_eq_true h6
    · exact of_decide_eq_true h7

lemma bRoots_complete (r : Λ) : (D r r = 1 ∧ r 7 = 1) ↔ toR8 r ∈ bRootsList := by
  constructor
  · rintro ⟨hr, hr7⟩; exact (root_checkU_of_D hr).2 hr7
  · intro hmem
    have hv := List.all_eq_true.mp bRootsList_valid (toR8 r) hmem
    simp only [Bool.and_eq_true] at hv
    exact ⟨by rw [D_eq_DR8]; exact of_decide_eq_true hv.1.1.1.1.1.1.1.1.1.1,
           of_decide_eq_true hv.1.1.1.1.1.1.1.1.1.2⟩

lemma bRoot_nonneg {r : Λ} (hr : D r r = 1) (hr7 : r 7 = 1) : ∀ i, 0 ≤ r i := by
  have hmem := (bRoots_complete r).mp ⟨hr, hr7⟩
  have hv := List.all_eq_true.mp bRootsList_valid (toR8 r) hmem
  simp only [Bool.and_eq_true, toR8] at hv
  intro i; fin_cases i
  · exact of_decide_eq_true hv.1.1.1.1.1.1.2
  · exact of_decide_eq_true hv.1.1.1.1.1.2
  · exact of_decide_eq_true hv.1.1.1.1.2
  · exact of_decide_eq_true hv.1.1.1.2
  · exact of_decide_eq_true hv.1.1.2
  · exact of_decide_eq_true hv.1.2
  · exact of_decide_eq_true hv.2
  · change 0 ≤ r 7; omega

lemma bRoot_ht_bounds {r : Λ} (hr : D r r = 1) (hr7 : r 7 = 1) : 1 ≤ ht r ∧ ht r ≤ 28 := by
  have hmem := (bRoots_complete r).mp ⟨hr, hr7⟩
  have hv := List.all_eq_true.mp bRootsList_valid (toR8 r) hmem
  simp only [Bool.and_eq_true] at hv
  rw [ht_eq_htR8]
  exact ⟨of_decide_eq_true hv.1.1.1.1.1.1.1.1.2, of_decide_eq_true hv.1.1.1.1.1.1.1.2⟩

lemma root_r7_le_two {r : Λ} (hr : D r r = 1) : r 7 ≤ 2 := by
  have hsq := eight_mul_DR8_eq_sum_sq (toR8 r)
  rw [← D_eq_DR8, hr] at hsq
  simp only [uOfR8, toR8] at hsq
  have h07 : (2 * r 7 - r 3) ^ 2 + (r 3) ^ 2 ≤ 8 := by nlinarith
  nlinarith [sq_nonneg (2 * r 7 - 2 * r 3)]

lemma root_r7_eq_two {r : Λ} (hr : D r r = 1) (hr7 : r 7 = 2) : r = θ := by
  have hsq := eight_mul_DR8_eq_sum_sq (toR8 r)
  rw [← D_eq_DR8, hr] at hsq
  simp only [uOfR8, toR8] at hsq
  set x0 := 2 * r 7 - r 3
  set x1 := 2 * r 6 - 2 * r 7 - r 3
  set x2 := 2 * r 5 - 2 * r 6 - r 3
  set x3 := 2 * r 4 - 2 * r 5 - r 3
  set x4 := 2 * r 0 - 2 * r 4 - r 3
  set x5 := -2 * r 0 + 2 * r 1 + 2 * r 2 - r 3
  set x6 := 2 * r 1 - 2 * r 2 + r 3
  set x7 := r 3
  have hsq' : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2 + x5 ^ 2 + x6 ^ 2 + x7 ^ 2 = 8 := by
    linarith
  have h07 : x0 ^ 2 + x7 ^ 2 ≤ 8 := by
    linarith [sq_nonneg x1, sq_nonneg x2, sq_nonneg x3, sq_nonneg x4, sq_nonneg x5, sq_nonneg x6]
  have hsum07 : x0 + x7 = 4 := by dsimp [x0, x7]; omega
  have hdiff07 : (x0 - x7) ^ 2 = 2 * (x0 ^ 2 + x7 ^ 2) - (x0 + x7) ^ 2 := by ring
  have hdiff_sq : (x0 - x7) ^ 2 = 0 := by
    have h1 : (x0 - x7) ^ 2 ≤ 0 := by rw [hdiff07, hsum07]; linarith
    linarith [sq_nonneg (x0 - x7)]
  have hx0_eq_x7 : x0 = x7 := sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq)
  have hx07 : x0 = 2 ∧ x7 = 2 := by omega
  have hrest : x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2 + x5 ^ 2 + x6 ^ 2 = 0 := by
    rw [hx07.1, hx07.2] at hsq'; linarith
  have hx1 : x1 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg x1, sq_nonneg x2, sq_nonneg x3, sq_nonneg x4, sq_nonneg x5, sq_nonneg x6])
  have hx2 : x2 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg x1, sq_nonneg x2, sq_nonneg x3, sq_nonneg x4, sq_nonneg x5, sq_nonneg x6])
  have hx3 : x3 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg x1, sq_nonneg x2, sq_nonneg x3, sq_nonneg x4, sq_nonneg x5, sq_nonneg x6])
  have hx4 : x4 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg x1, sq_nonneg x2, sq_nonneg x3, sq_nonneg x4, sq_nonneg x5, sq_nonneg x6])
  have hx5 : x5 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg x1, sq_nonneg x2, sq_nonneg x3, sq_nonneg x4, sq_nonneg x5, sq_nonneg x6])
  have hx6 : x6 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg x1, sq_nonneg x2, sq_nonneg x3, sq_nonneg x4, sq_nonneg x5, sq_nonneg x6])
  have hr3 : r 3 = 2 := hx07.2
  have hr6 : 2 * r 6 - 2 * r 7 - r 3 = 0 := hx1
  have hr5 : 2 * r 5 - 2 * r 6 - r 3 = 0 := hx2
  have hr4 : 2 * r 4 - 2 * r 5 - r 3 = 0 := hx3
  have hr0 : 2 * r 0 - 2 * r 4 - r 3 = 0 := hx4
  have hr12a : -2 * r 0 + 2 * r 1 + 2 * r 2 - r 3 = 0 := hx5
  have hr12b : 2 * r 1 - 2 * r 2 + r 3 = 0 := hx6
  ext i; fin_cases i <;> simp [θ] <;> omega

lemma bRoot_ht_eq_one {r : Λ} (hr : D r r = 1) (hr7 : r 7 = 1) (hht : ht r = 1) : r = e 7 := by
  have hnn := bRoot_nonneg hr hr7
  have hsum : r 0 + r 1 + r 2 + r 3 + r 4 + r 5 + r 6 + r 7 = 1 := by
    simpa [ht, Fin.sum_univ_eight] using hht
  have h0 := hnn 0; have h1 := hnn 1; have h2 := hnn 2; have h3 := hnn 3
  have h4 := hnn 4; have h5 := hnn 5; have h6 := hnn 6
  ext i; fin_cases i <;> simp [e] <;> omega

lemma negRoot_ht_eq_neg_one {r : Λ} (hr : D r r = 1) (hr7 : r 7 = 0) (hht : ht r = -1) :
    ∃ l : Fin 7, r = -e ⟨l.val, by omega⟩ := by
  have hnp : ∀ i, r i ≤ 0 := by
    rcases root_pos_or_neg hr with hp | hn
    · exfalso; have := hp 0; have := hp 1; have := hp 2; have := hp 3
      have := hp 4; have := hp 5; have := hp 6; have := hp 7
      simp only [ht, Fin.sum_univ_eight] at hht; omega
    · exact hn
  have hsum : r 0 + r 1 + r 2 + r 3 + r 4 + r 5 + r 6 + r 7 = -1 := by
    simpa [ht, Fin.sum_univ_eight] using hht
  have h0 := hnp 0; have h1 := hnp 1; have h2 := hnp 2; have h3 := hnp 3
  have h4 := hnp 4; have h5 := hnp 5; have h6 := hnp 6
  by_cases c0 : r 0 = -1
  · refine ⟨⟨0, by omega⟩, ?_⟩; ext i; fin_cases i <;> simp [e] <;> omega
  · by_cases c1 : r 1 = -1
    · refine ⟨⟨1, by omega⟩, ?_⟩; ext i; fin_cases i <;> simp [e] <;> omega
    · by_cases c2 : r 2 = -1
      · refine ⟨⟨2, by omega⟩, ?_⟩; ext i; fin_cases i <;> simp [e] <;> omega
      · by_cases c3 : r 3 = -1
        · refine ⟨⟨3, by omega⟩, ?_⟩; ext i; fin_cases i <;> simp [e] <;> omega
        · by_cases c4 : r 4 = -1
          · refine ⟨⟨4, by omega⟩, ?_⟩; ext i; fin_cases i <;> simp [e] <;> omega
          · by_cases c5 : r 5 = -1
            · refine ⟨⟨5, by omega⟩, ?_⟩; ext i; fin_cases i <;> simp [e] <;> omega
            · refine ⟨⟨6, by omega⟩, ?_⟩; ext i; fin_cases i <;> simp [e] <;> omega

lemma posRoot_of_gt_zero_ht {r : Λ} (hr : D r r = 1) (hht : 0 < ht r) : ∀ i, 0 ≤ r i := by
  rcases root_pos_or_neg hr with hp | hn
  · exact hp
  · exfalso; have := hn 0; have := hn 1; have := hn 2; have := hn 3
    have := hn 4; have := hn 5; have := hn 6; have := hn 7
    simp only [ht, Fin.sum_univ_eight] at hht; omega

lemma negRoot_of_lt_zero_r7 {r : Λ} (hr : D r r = 1) (hr7 : r 7 < 0) : ∀ i, r i ≤ 0 := by
  rcases root_pos_or_neg hr with hp | hn
  · exfalso; have := hp 7; omega
  · exact hn

-- ============================================================
-- 5. F3 Levi lowering matrices & H=6, H=10 quadratic witnesses
-- ============================================================
def srcList (H : ℕ) : List R8 := bRootsList.filter fun r => htR8 r == (H : ℤ)
def dstList (H : ℕ) : List R8 := bRootsList.filter fun r => htR8 r == (H : ℤ) - 1

def leviCoeffNat (r b : R8) : ℕ :=
  let diff := subR8 r b
  if DR8 diff diff == 1 then
    if DR8 b diff % 2 == 0 then 1 else 2
  else 0

def leftInvMat : ℕ → List (List ℕ)
  | 2 => [[2]]
  | 3 => [[2]]
  | 4 => [[2]]
  | 5 => [[2]]
  | 7 => [[1, 2], [0, 1]]
  | 8 => [[1, 0], [2, 1]]
  | 9 => [[2, 1], [1, 0]]
  | 11 => [[1, 2, 1], [0, 1, 2], [0, 0, 1]]
  | 12 => [[1, 0, 0], [2, 1, 0], [2, 1, 2]]
  | 13 => [[1, 0, 0], [1, 2, 0], [1, 2, 2]]
  | 14 => [[2, 0, 0], [1, 1, 1], [0, 0, 1]]
  | 15 => [[2, 2, 2], [1, 2, 2], [2, 1, 2]]
  | 16 => [[1, 1, 0], [0, 1, 0], [0, 2, 1]]
  | 17 => [[2, 0, 0], [1, 1, 0], [1, 1, 2]]
  | 18 => [[1, 0, 0], [1, 2, 0], [1, 2, 2]]
  | 19 => [[1, 1, 1], [0, 1, 1], [0, 0, 1]]
  | 20 => [[2, 0, 0], [2, 2, 0]]
  | 21 => [[0, 1], [2, 2]]
  | 22 => [[2, 0], [2, 1]]
  | 23 => [[2, 2], [0, 2]]
  | 24 => [[1, 0]]
  | 25 => [[1]]
  | 26 => [[2]]
  | 27 => [[2]]
  | 28 => [[2]]
  | _ => []

def checkLeftInv (H : ℕ) : Bool :=
  let src := srcList H
  let dst := dstList H
  let L := leftInvMat H
  (L.length == src.length) &&
  (List.finRange src.length).all fun i =>
    let row := L.getD i.val []
    (row.length == dst.length) &&
    (List.finRange src.length).all fun j =>
      let b := src.getD j.val ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
      let dot := ((List.finRange dst.length).map fun t =>
        row.getD t.val 0 * leviCoeffNat (dst.getD t.val ⟨0, 0, 0, 0, 0, 0, 0, 0⟩) b).sum
      (dot % 3) == (if i == j then 1 else 0)

lemma checkLeftInv_all : ∀ H : Fin 29,
    2 ≤ H.val → H.val ≠ 6 → H.val ≠ 10 → checkLeftInv H.val = true := by decide

lemma bRootsList_nodup : bRootsList.Nodup := by decide

lemma srcList_6 : srcList 6 = [⟨1, 0, 1, 0, 1, 1, 1, 1⟩, ⟨1, 1, 0, 0, 1, 1, 1, 1⟩] := by decide
lemma dstList_6 : dstList 6 = [⟨1, 0, 0, 0, 1, 1, 1, 1⟩] := by decide
lemma levi_6_check :
    leviCoeffNat ⟨1, 0, 0, 0, 1, 1, 1, 1⟩ ⟨1, 0, 1, 0, 1, 1, 1, 1⟩ = 1 ∧
    leviCoeffNat ⟨1, 0, 0, 0, 1, 1, 1, 1⟩ ⟨1, 1, 0, 0, 1, 1, 1, 1⟩ = 1 := by decide

lemma srcList_10 :
    srcList 10 = [⟨2, 1, 1, 0, 2, 2, 1, 1⟩, ⟨2, 1, 1, 1, 2, 1, 1, 1⟩, ⟨2, 1, 2, 1, 1, 1, 1, 1⟩] := by
  decide
lemma dstList_10 :
    dstList 10 = [⟨2, 1, 1, 0, 2, 1, 1, 1⟩, ⟨2, 1, 1, 1, 1, 1, 1, 1⟩] := by decide
lemma levi_10_check :
    leviCoeffNat ⟨2, 1, 1, 0, 2, 1, 1, 1⟩ ⟨2, 1, 1, 0, 2, 2, 1, 1⟩ = 1 ∧
    leviCoeffNat ⟨2, 1, 1, 0, 2, 1, 1, 1⟩ ⟨2, 1, 1, 1, 2, 1, 1, 1⟩ = 1 ∧
    leviCoeffNat ⟨2, 1, 1, 0, 2, 1, 1, 1⟩ ⟨2, 1, 2, 1, 1, 1, 1, 1⟩ = 0 ∧
    leviCoeffNat ⟨2, 1, 1, 1, 1, 1, 1, 1⟩ ⟨2, 1, 1, 0, 2, 2, 1, 1⟩ = 0 ∧
    leviCoeffNat ⟨2, 1, 1, 1, 1, 1, 1, 1⟩ ⟨2, 1, 1, 1, 2, 1, 1, 1⟩ = 1 ∧
    leviCoeffNat ⟨2, 1, 1, 1, 1, 1, 1, 1⟩ ⟨2, 1, 2, 1, 1, 1, 1, 1⟩ = 1 := by decide

def t6R8 : R8 := ⟨2, 1, 1, 0, 2, 2, 2, 1⟩
def t10R8 : R8 := ⟨4, 2, 2, 1, 4, 3, 2, 1⟩

lemma quad_6_check :
    t6R8 ∈ bRootsList ∧ htR8 t6R8 = 11 ∧
    subR8 t6R8 ⟨1, 0, 1, 0, 1, 1, 1, 1⟩ = subR8 ⟨1, 1, 0, 0, 1, 1, 1, 1⟩ (eR8 7) ∧
    subR8 t6R8 ⟨1, 1, 0, 0, 1, 1, 1, 1⟩ = subR8 ⟨1, 0, 1, 0, 1, 1, 1, 1⟩ (eR8 7) ∧
    DR8 (subR8 ⟨1, 0, 1, 0, 1, 1, 1, 1⟩ (eR8 7)) (subR8 ⟨1, 0, 1, 0, 1, 1, 1, 1⟩ (eR8 7)) = 1 ∧
    DR8 (subR8 ⟨1, 1, 0, 0, 1, 1, 1, 1⟩ (eR8 7)) (subR8 ⟨1, 1, 0, 0, 1, 1, 1, 1⟩ (eR8 7)) = 1 := by
  decide

lemma quad_10_check :
    t10R8 ∈ bRootsList ∧ htR8 t10R8 = 19 ∧
    subR8 t10R8 ⟨2, 1, 1, 0, 2, 2, 1, 1⟩ = subR8 ⟨2, 1, 1, 1, 2, 1, 1, 1⟩ (eR8 7) ∧
    subR8 t10R8 ⟨2, 1, 1, 1, 2, 1, 1, 1⟩ = subR8 ⟨2, 1, 1, 0, 2, 2, 1, 1⟩ (eR8 7) ∧
    DR8 (subR8 ⟨2, 1, 1, 0, 2, 2, 1, 1⟩ (eR8 7)) (subR8 ⟨2, 1, 1, 0, 2, 2, 1, 1⟩ (eR8 7)) = 1 ∧
    DR8 (subR8 ⟨2, 1, 1, 1, 2, 1, 1, 1⟩ (eR8 7)) (subR8 ⟨2, 1, 1, 1, 2, 1, 1, 1⟩ (eR8 7)) = 1 ∧
    DR8 (subR8 t10R8 ⟨2, 1, 2, 1, 1, 1, 1, 1⟩) (subR8 t10R8 ⟨2, 1, 2, 1, 1, 1, 1, 1⟩) ≠ 1 := by
  decide

end Conjectures.LanglandsBridges.OpenHeckeCellOrigin
