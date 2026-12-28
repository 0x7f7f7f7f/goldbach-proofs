import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Conjectures.CenterManuscripts.HqqSeventeen.Rational.Lucas
import Mathlib.Tactic.Positivity
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Computability.Halting
import Mathlib.Computability.Reduce
import Conjectures.CenterManuscripts.HqqFixedQuartic.Coefficients
import Conjectures.CenterManuscripts.CuspDegreeBoundary.DprmCore.BrFinal
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.RingTheory.Coprime.Basic

-- Rational.Integer.Terminal
section

/-!
A two-square specialization of Sun--Xie (Hexagon 2612.00568v1, §§3,9).
We work over ℤ throughout. Rationalize a branch denominator before applying
the construction, so the single divisibility modulus is branch independent.
The constant coefficient of the last norm rules out identically zero linear
remainders. This replaces estimates on complex embeddings.
-/

namespace Hqq17.Terminal

/-- A linear expression evaluated at one of the two slow roots. -/
def lin {R : Type} [CommRing R] (p : R × R) (y : R) : R := p.1 + p.2 * y

def prod {R : Type} [CommRing R] (f : R) (p q : R × R) : R × R :=
  (p.1 * q.1 + f * p.2 * q.2, p.1 * q.2 + p.2 * q.1)

theorem lin_prod {R : Type} [CommRing R] {f y : R} (hy : y ^ 2 = f) (p q : R × R) :
    lin (prod f p q) y = lin p y * lin q y := by
  simp only [prod, lin, ← hy]
  ring

/-- Clear a denominator depending on the slow root alone. -/
theorem clear_dvd {f y : ℤ} (hy : y ^ 2 = f) (d p q : ℤ × ℤ) (w : ℤ)
    (hne : lin d (-y) ≠ 0) :
    let dc := (d.1, -d.2)
    lin d y ∣ lin p y + lin q y * w ↔
      d.1 ^ 2 - f * d.2 ^ 2 ∣ lin (prod f dc p) y + lin (prod f dc q) y * w := by
  intro dc
  have hdc : lin dc y = lin d (-y) := by simp [dc, lin]
  have he : d.1 ^ 2 - f * d.2 ^ 2 = lin d (-y) * lin d y := by
    unfold lin
    rw [← hy]
    ring
  rw [he, lin_prod hy, lin_prod hy, hdc, mul_assoc, ← mul_add,
    mul_dvd_mul_iff_left hne]

private theorem abs_le_square (z : ℤ) : |z| ≤ z ^ 2 := by
  rw [← sq_abs]
  have hz := abs_nonneg z
  by_cases h : |z| = 0
  · simp [h]
  nlinarith [show 1 ≤ |z| by omega]

theorem square_cancel {s a b : ℤ} (hb : b ≠ 0) (h : a ^ 2 = b ^ 2 * s) :
    ∃ y : ℤ, y ^ 2 = s ∧ a = b * y := by
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have hs : IsSquare (s : ℚ) := by
    refine ⟨(a : ℚ) / b, ?_⟩
    rw [← sq, div_pow, eq_div_iff (pow_ne_zero 2 hb')]
    exact_mod_cast (by rw [h, mul_comm] : s * b ^ 2 = a ^ 2)
  obtain ⟨y, hy⟩ := Rat.isSquare_intCast_iff.mp hs
  have hys : y ^ 2 = s := by rw [sq, ← hy]
  have hp : (a - b * y) * (a + b * y) = 0 := by
    rw [mul_comm, ← sq_sub_sq, mul_pow, hys, h, sub_self]
  rcases mul_eq_zero.mp hp with h₁ | h₂
  · exact ⟨y, hys, sub_eq_zero.mp h₁⟩
  · refine ⟨-y, by rw [neg_sq, hys], ?_⟩
    rw [mul_neg]
    linarith

section Formulas
variable {R : Type} [CommRing R]

def bound (f : R) (p : R × R) : R := p.1 ^ 2 + (p.2 * f) ^ 2

def weight (f : R) (q : R × R) : R := 1 + bound f q

def coeff (f d : R) (q : R × R) : R × R := (d * weight f q + q.1, q.2)

/-- The coefficient of Y is odd, and adding Y preserves the sign on integer roots. -/
def center (f : R) (a : R × R) : R × R :=
  ((2 * a.1 + 1) * (f + 2), 2 * a.2 * (f + 2) + 1)

def rhs (f d : R) (q g : R × R) : R × R :=
  prod f (prod f (coeff f d q) (coeff f d q)) g

def scale (f : R) (p r : R × R) : R := 1 + bound f p + bound f r

def left (f d : R) (a p r : R × R) (t : R) : R × R :=
  (d * (t - scale f p r * (center f a).1) - p.1,
    -(d * scale f p r * (center f a).2 + p.2))

def normEquation (f d : R) (a p q g : R × R) (t : R) : R :=
  let r := rhs f d q g
  let u := left f d a p r t
  let v := prod f u u
  (v.1 - r.1) ^ 2 - f * (v.2 - r.2) ^ 2

end Formulas

private theorem bound_spec {f : ℤ} (hf : 1 ≤ f) (p : ℤ × ℤ) :
    |p.1| + |p.2| * f ≤ bound f p := by
  have h := abs_le_square (p.2 * f)
  rw [abs_mul, abs_of_nonneg (show 0 ≤ f by omega)] at h
  exact add_le_add (abs_le_square _) h

private theorem bound_lin {y f : ℤ} (hy : y ^ 2 = f) (p : ℤ × ℤ) :
    |lin p y| ≤ bound f p := by
  have h := abs_le_square y
  rw [hy] at h
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  apply add_le_add (abs_le_square _)
  have ht := abs_le_square (p.2 * f)
  rw [abs_mul, abs_of_nonneg ((abs_nonneg y).trans h)] at ht
  exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans ht

private theorem large_mul {d m : ℤ} (hd : d ≠ 0) (hm : 0 ≤ m) : m ≤ |d * m| := by
  rw [abs_mul, abs_of_nonneg hm]
  exact le_mul_of_one_le_left hm (Int.one_le_abs hd)

private theorem coeff_ne {f y d : ℤ} (hy : y ^ 2 = f) (hd : d ≠ 0) (q : ℤ × ℤ) :
    lin (coeff f d q) y ≠ 0 := by
  have hq := bound_lin hy q
  have hw : 0 ≤ weight f q := by unfold weight; linarith [abs_nonneg (lin q y)]
  have hl := large_mul hd hw
  have he : lin (coeff f d q) y = d * weight f q + lin q y := by
    simp [coeff, lin, add_assoc]
  rw [he]
  intro heq
  rw [show d * weight f q = -lin q y by linarith, abs_neg] at hl
  unfold weight at hl
  linarith

private theorem no_double_root {f d : ℤ} (hf : 1 ≤ f) (hd : d ≠ 0)
    (a p r : ℤ × ℤ) (t : ℤ) :
    r.1 < (prod f (left f d a p r t) (left f d a p r t)).1 := by
  have hc : (center f a).2 ≠ 0 := by
    simp only [center, mul_assoc]
    omega
  have hp := bound_spec hf p
  have hr := bound_spec hf r
  have h : |p.2| + |r.1| < scale f p r := by
    unfold scale
    linarith [abs_nonneg p.1, le_mul_of_one_le_right (abs_nonneg p.2) hf,
      mul_nonneg (abs_nonneg r.2) (show 0 ≤ f by omega)]
  have hs : 0 ≤ scale f p r := by linarith [abs_nonneg p.2, abs_nonneg r.1]
  have hmul := large_mul (mul_ne_zero hd hc) hs
  rw [mul_right_comm] at hmul
  have htr := abs_sub_abs_le_abs_add (d * scale f p r * (center f a).2) p.2
  have hu : |r.1| < |(left f d a p r t).2| := by
    simp only [left, abs_neg]
    linarith
  let u := left f d a p r t
  change r.1 < u.1 * u.1 + f * u.2 * u.2
  rw [mul_assoc f, ← sq, ← sq]
  have hle : r.1 < u.2 ^ 2 :=
    lt_of_le_of_lt (le_abs_self _) (hu.trans_le (abs_le_square _))
  linarith [sq_nonneg u.1, le_mul_of_one_le_left (sq_nonneg u.2) hf]

theorem norm_iff {f d : ℤ} (hf : 1 ≤ f) (hd : d ≠ 0)
    (a p q g : ℤ × ℤ) (t : ℤ) :
    normEquation f d a p q g t = 0 ↔
    ∃ y w : ℤ, y ^ 2 = f ∧ w ^ 2 = lin g y ∧
      d * (t - scale f p (rhs f d q g) * lin (center f a) y) =
        lin p y + lin (coeff f d q) y * w := by
  let r := rhs f d q g
  let u := left f d a p r t
  let v := prod f u u
  have hl (y : ℤ) : lin u y =
      d * (t - scale f p r * lin (center f a) y) - lin p y := by
    simp only [u, left, lin]
    ring
  have he (y : ℤ) (hy : y ^ 2 = f) :
      v.1 - r.1 + (v.2 - r.2) * y =
      lin u y ^ 2 - lin (coeff f d q) y ^ 2 * lin g y := by
    have hv : lin v y = lin u y ^ 2 := by rw [show v = prod f u u from rfl, lin_prod hy, sq]
    have hr : lin r y = lin (coeff f d q) y ^ 2 * lin g y := by
      unfold r rhs
      rw [lin_prod hy, lin_prod hy, sq]
    rw [← hv, ← hr]
    unfold lin
    ring
  change (v.1 - r.1) ^ 2 - f * (v.2 - r.2) ^ 2 = 0 ↔ _
  constructor
  · intro h
    have hpos : r.1 < v.1 := no_double_root hf hd a p r t
    have hn : v.2 - r.2 ≠ 0 := by
      intro hz
      rw [hz, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at h
      exact (pow_ne_zero 2 (sub_pos.mpr hpos).ne') h
    have hsq : (-(v.1 - r.1)) ^ 2 = (v.2 - r.2) ^ 2 * f := by
      rw [neg_sq, mul_comm _ f, sub_eq_zero.mp h]
    obtain ⟨y, hy, hy'⟩ := square_cancel hn hsq
    have h₁ : lin u y ^ 2 = lin (coeff f d q) y ^ 2 * lin g y := by
      apply sub_eq_zero.mp
      rw [← he y hy, ← hy']
      ring
    obtain ⟨w, hw, hw'⟩ := square_cancel (coeff_ne hy hd q) h₁
    refine ⟨y, w, hy, hw, ?_⟩
    rw [hl y] at hw'
    exact (sub_eq_iff_eq_add'.mp hw')
  · rintro ⟨y, w, hy, hw, hw'⟩
    have hzero : v.1 - r.1 + (v.2 - r.2) * y = 0 := by
      rw [he y hy, hl y, hw', ← hw]
      ring
    rw [show v.1 - r.1 = -((v.2 - r.2) * y) by linarith, neg_sq, mul_pow, hy]
    ring

private theorem sign_of_eq {f d y w t : ℤ} (hd : d ≠ 0)
    (a p q g : ℤ × ℤ) (hy : y ^ 2 = f) (hw : w ^ 2 = lin g y)
    (he : d * (t - scale f p (rhs f d q g) * lin (center f a) y) =
          lin p y + lin (coeff f d q) y * w) :
    0 ≤ t ↔ 0 ≤ lin a y := by
  let r := rhs f d q g
  let u := scale f p r
  let b := lin (center f a) y
  have hb : b = (2 * lin a y + 1) * (f + 2) + y := by
    simp only [b, center, lin]
    ring
  have ht : |t - u * b| < u := by
    have hr : (lin (coeff f d q) y * w) ^ 2 = lin r y := by
      unfold r rhs
      rw [lin_prod hy, lin_prod hy, mul_pow, hw, sq]
    have haux := abs_le_square (lin (coeff f d q) y * w)
    rw [hr] at haux
    have hp := bound_lin hy p
    have hq := (le_abs_self (lin r y)).trans (bound_lin hy r)
    calc
      |t - u * b| ≤ |d * (t - u * b)| := by
        rw [abs_mul]
        exact le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs hd)
      _ = |lin p y + lin (coeff f d q) y * w| := congrArg abs he
      _ ≤ |lin p y| + |lin (coeff f d q) y * w| := abs_add_le _ _
      _ < u := by unfold u scale; linarith
  have hpos := (abs_nonneg _).trans_lt ht
  obtain ⟨hlo, hhi⟩ := abs_lt.mp ht
  have hy' := abs_le_square y
  rw [hy] at hy'
  obtain ⟨hl, hu⟩ := abs_le.mp hy'
  have hf : 0 ≤ f := (abs_nonneg _).trans hy'
  constructor
  · intro ht'
    by_contra! ha
    have hneg : 2 * lin a y + 1 ≤ -1 := by omega
    have hb' : b ≤ -1 := by
      linarith [mul_le_mul_of_nonneg_right hneg (show 0 ≤ f + 2 by omega)]
    linarith [mul_le_mul_of_nonneg_left hb' hpos.le]
  · intro ha
    have hpos' : 1 ≤ 2 * lin a y + 1 := by omega
    have hb' : 1 ≤ b := by
      linarith [mul_le_mul_of_nonneg_right hpos' (show 0 ≤ f + 2 by omega)]
    linarith [mul_le_mul_of_nonneg_left hb' hpos.le]

/-- One nonnegative integer captures both signed square roots, a sign condition
and one divisibility test. There is no restriction on either root's sign. -/
theorem norm_nat_iff {f d : ℤ} (hf : 1 ≤ f) (hd : d ≠ 0)
    (a p q g : ℤ × ℤ) :
    (∃ t : ℕ, normEquation f d a p q g t = 0) ↔
    ∃ y w : ℤ, y ^ 2 = f ∧ w ^ 2 = lin g y ∧ 0 ≤ lin a y ∧
      d ∣ lin p y + lin q y * w := by
  have hc (y : ℤ) : lin (coeff f d q) y = d * weight f q + lin q y := by
    simp [coeff, lin, add_assoc]
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨y, w, hy, hw, he⟩ := (norm_iff hf hd a p q g t).mp ht
    refine ⟨y, w, hy, hw, (sign_of_eq hd a p q g hy hw he).mp (Int.natCast_nonneg t), ?_⟩
    refine ⟨t - scale f p (rhs f d q g) * lin (center f a) y - weight f q * w, ?_⟩
    rw [mul_sub, he, hc]
    ring
  · rintro ⟨y, w, hy, hw, ha, q', hq'⟩
    let t := scale f p (rhs f d q g) * lin (center f a) y + weight f q * w + q'
    have he : d * (t - scale f p (rhs f d q g) * lin (center f a) y) =
        lin p y + lin (coeff f d q) y * w := by
      rw [hc]
      unfold t
      linear_combination -hq'
    have ht := (sign_of_eq hd a p q g hy hw he).mpr ha
    refine ⟨t.toNat, ?_⟩
    rw [Int.toNat_of_nonneg ht]
    exact (norm_iff hf hd a p q g t).mpr ⟨y, w, hy, hw, he⟩

end Hqq17.Terminal

end

-- Rational.Integer.Gap
section

/-!
A discrete short window. Compare Sun--Xie 2612.00568v1, (4.6)--(4.9).

This variant uses the exact subtraction formula D(L-f)/T(L) =
T(f) D(L)/T(L) - D(f). No asymptotic expansion of powers of a real
quadratic unit is needed. Choose the weights so that the coefficients
p_i have pairwise distinct 2-adic valuations. Then every nonempty
subsum of p_i is nonzero. Looking for one empty multiplicative
interval among the T(f)'s gives a single norm argument, even when k=0.
The resulting outer box may be any fixed multiple of s. Orientation
uses parity and equality can use two independent parents.
-/

namespace Hqq17.Window

open Finset

variable {ι : Type}

theorem gap (I : Finset ι) (F : ι → ℝ) {G W : ℝ} (hG : 1 ≤ G) (hW : 0 < W) :
    ∃ t : ℝ, W ≤ t ∧ t ≤ W*G^I.card ∧ ∀ i ∈ I, F i < t ∨ t*G ≤ F i := by
  classical
  induction I using Finset.strongInductionOn generalizing W with
  | _ I ih =>
    by_cases ha : ∀ i ∈ I, F i < W ∨ W*G ≤ F i
    · exact ⟨W,le_rfl,le_mul_of_one_le_right hW.le (one_le_pow₀ hG),ha⟩
    obtain ⟨i,hi⟩ := not_forall.mp ha
    obtain ⟨hi,hn⟩ := not_imp.mp hi
    have hu : F i < W*G := lt_of_not_ge fun h => hn (.inr h)
    obtain ⟨t,ht,ht',hh⟩ := ih (I.erase i) (erase_ssubset hi)
      (mul_pos hW (zero_lt_one.trans_le hG))
    refine ⟨t,(le_mul_of_one_le_right hW.le hG).trans ht,ht'.trans_eq ?_,?_⟩
    · rw [mul_assoc,← pow_succ',card_erase_add_one hi]
    · intro j hj
      by_cases h : j = i
      · rw [h]
        exact Or.inl (hu.trans_le ht)
      · exact hh j (mem_erase.mpr ⟨h,hj⟩)

private theorem sub_bound (x y : ℝ) : |x-y| ≤ |x|+|y| := by
  simpa only [sub_eq_add_neg,abs_neg] using abs_add_le x (-y)

theorem norm_zero {A P Q : ℤ} {ω V : ℝ} (ha : 1 < A)
    (hw : ω^2 = (A:ℝ)^2-1) (hv : 4 ≤ V)
    (hp : 4*|(P:ℝ)| ≤ V) (he : 4*|(P:ℝ)-ω*Q| *V ≤ 1) :
    P = 0 ∧ Q = 0 := by
  have he' : |(P:ℝ)-ω*Q| ≤ 1 := by nlinarith [abs_nonneg ((P:ℝ)-ω*Q)]
  have hc : |(P:ℝ)+ω*Q| ≤ V := by
    have ht := sub_bound ((P:ℝ)+(P:ℝ)) ((P:ℝ)-ω*Q)
    rw [show (P:ℝ)+P-(P-ω*Q)=P+ω*Q by ring] at ht
    linarith [abs_add_le (P:ℝ) P]
  let N : ℤ := P^2-(A^2-1)*Q^2
  have heq : (N:ℝ) = ((P:ℝ)-ω*Q)*((P:ℝ)+ω*Q) := by
    unfold N
    push_cast
    rw [← hw]
    ring
  have hn : |(N:ℝ)| < 1 := by
    rw [heq,abs_mul]
    linarith [mul_le_mul_of_nonneg_left hc (abs_nonneg ((P:ℝ)-ω*Q))]
  have hz : |N| < 1 := by exact_mod_cast hn
  have hn₀ : N = 0 := by
    by_contra h
    exact hz.not_ge (Int.one_le_abs h)
  have he₀ : P^2 = Q^2*(A^2-1) := by unfold N at hn₀; linear_combination hn₀
  by_cases hq : Q = 0
  · rw [hq] at he₀
    exact ⟨by nlinarith,hq⟩
  obtain ⟨y,hy,_⟩ := Terminal.square_cancel hq he₀
  rcases lt_or_ge |y| A with h | h
  · nlinarith [sq_abs y,pow_le_pow_left₀ (abs_nonneg y) (show |y| ≤ A-1 by omega) 2]
  · nlinarith [sq_abs y,pow_le_pow_left₀ (show 0 ≤ A by omega) h 2]

/-- Cut at t. The errors in the retained sum and the discarded tail
have the same bound after multiplication by t*U². -/
theorem norm_cut {A k : ℤ} {ω U t M c : ℝ} (I : Finset ι)
    (F y : ι → ℝ) (p q : ι → ℤ) (ha : 1 < A)
    (hw : ω^2 = (A:ℝ)^2-1) (hu : 4 ≤ U) (ht : 1 ≤ t)
    (hm : t*U^2 ≤ M) (hc : 0 ≤ c) (hs : 4*(1+I.card*c) ≤ U)
    (hgap : ∀ i ∈ I, F i < t ∨ t*U^2 ≤ F i)
    (hy : ∀ i ∈ I, |ω*y i| *F i ≤ c)
    (hp : ∀ i ∈ I, |(p i:ℝ)| ≤ c*F i)
    (he : ∀ i ∈ I, |ω*y i-((p i:ℝ)-ω*q i)| *M^2 ≤ c*F i)
    (hk : |ω*((∑ i ∈ I, y i)-(k:ℝ))| *M ≤ 1) :
    (∑ i ∈ I with F i < t, p i) = 0 ∧ k+(∑ i ∈ I with F i < t, q i) = 0 := by
  classical
  let P (i : ι) : ℤ := if F i < t then p i else 0
  let Q (i : ι) : ℤ := if F i < t then q i else 0
  let d (i : ι) := ω*y i-((P i:ℝ)-ω*Q i)
  have ht₀ : 0 < t := by linarith
  have hu₀ : 0 < U := by linarith
  have hm₁ : t ≤ M := (le_mul_of_one_le_right ht₀.le (by nlinarith : 1 ≤ U^2)).trans hm
  have hm₀ := ht₀.trans_le hm₁
  have h₁ (i : ι) (hi : i ∈ I) : |(P i:ℝ)| ≤ c*t := by
    unfold P
    split
    · exact (hp i hi).trans (mul_le_mul_of_nonneg_left (by assumption : F i < t).le hc)
    · simp only [Int.cast_zero,abs_zero]
      exact mul_nonneg hc ht₀.le
  have h₂ (i : ι) (hi : i ∈ I) : |d i| *(t*U^2) ≤ c := by
    rcases hgap i hi with h | h
    · have hh : |d i| *M^2 ≤ c*F i := by simpa only [d,P,Q,ite_eq_left h] using he i hi
      apply le_of_mul_le_mul_right _ hm₀
      rw [mul_assoc]
      refine le_trans ?_ (hh.trans (mul_le_mul_of_nonneg_left (h.le.trans hm₁) hc))
      rw [sq M]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm hm₀.le) (abs_nonneg _)
    · have hn := not_lt.mpr ((le_mul_of_one_le_right ht₀.le
        (by nlinarith : 1 ≤ U^2)).trans h)
      simp only [d,P,Q,ite_eq_right hn,Int.cast_zero,mul_zero,sub_zero]
      exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans (hy i hi)
  have hb₁ : |∑ i ∈ I, (P i:ℝ)| ≤ I.card*(c*t) := by
    exact (abs_sum_le_sum_abs _ _).trans (by simpa using sum_le_sum h₁)
  have hb₂ : |∑ i ∈ I, d i| *(t*U^2) ≤ I.card*c := by
    apply (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _)
      (mul_nonneg ht₀.le (sq_nonneg U))).trans
    rw [sum_mul]
    simpa using sum_le_sum h₂
  have heq : ((∑ i ∈ I, P i : ℤ):ℝ)-ω*((k+∑ i ∈ I, Q i : ℤ):ℝ) =
      ω*((∑ i ∈ I, y i)-(k:ℝ)) - ∑ i ∈ I, d i := by
    simp only [d,Int.cast_sum,Int.cast_add,sum_sub_distrib,← mul_sum]
    ring
  rw [sum_filter,sum_filter]
  apply norm_zero (P := ∑ i ∈ I, P i) (Q := k+∑ i ∈ I, Q i) ha hw (V := t*U)
  · nlinarith
  · rw [Int.cast_sum]
    linarith [mul_le_mul_of_nonneg_right hs ht₀.le]
  · rw [heq]
    have hx := (mul_le_mul_of_nonneg_left hm
      (abs_nonneg (ω*((∑ i ∈ I, y i)-(k:ℝ))))).trans hk
    have hy' := mul_le_mul_of_nonneg_right
      (sub_bound (ω*((∑ i ∈ I, y i)-(k:ℝ))) (∑ i ∈ I, d i)) (mul_nonneg ht₀.le (sq_nonneg U))
    apply le_of_mul_le_mul_right _ hu₀
    linarith

theorem short {A k : ℤ} {ω U W M c : ℝ} (I : Finset ι)
    (F y : ι → ℝ) (p q : ι → ℤ) (ha : 1 < A)
    (hw : ω^2 = (A:ℝ)^2-1) (hu : 4 ≤ U) (hW : 1 ≤ W)
    (hm : W*(U^2)^I.card*U^2 ≤ M) (hc : 0 ≤ c) (hs : 4*(1+I.card*c) ≤ U)
    (hn : ∀ J ⊆ I, J.Nonempty → (∑ i ∈ J, p i) ≠ 0)
    (hy : ∀ i ∈ I, |ω*y i| *F i ≤ c)
    (hp : ∀ i ∈ I, |(p i:ℝ)| ≤ c*F i)
    (he : ∀ i ∈ I, |ω*y i-((p i:ℝ)-ω*q i)| *M^2 ≤ c*F i)
    (hk : |ω*((∑ i ∈ I, y i)-(k:ℝ))| *M ≤ 1) :
    k = 0 ∧ ∀ i ∈ I, W ≤ F i := by
  obtain ⟨t,ht,hb,hg⟩ := gap I F (G := U^2) (by nlinarith) (zero_lt_one.trans_le hW)
  obtain ⟨h₁,h₂⟩ := norm_cut I F y p q ha hw hu (hW.trans ht)
    ((mul_le_mul_of_nonneg_right hb (sq_nonneg U)).trans hm) hc hs hg hy hp he hk
  have hz : (I.filter fun i => F i < t) = ∅ := by
    by_contra h
    exact hn _ (filter_subset _ _) (nonempty_iff_ne_empty.mpr h) h₁
  refine ⟨by simpa [hz] using h₂,fun i hi => ht.trans (le_of_not_gt fun h => ?_)⟩
  have hx : i ∈ I.filter (fun j => F j < t) := mem_filter.mpr ⟨hi,h⟩
  rw [hz] at hx
  exact notMem_empty i hx

end Hqq17.Window

end

-- Rational.Integer.Pure
section

/-!
Normalization on a pure support, Sun--Xie 2612.00568v1, Lemma 6.5.
The proof here obtains the exact divisibility criterion from the
order modulo a half-trace. It also supplies the solution class for
negative n, y, g and signed periods.
-/

namespace Hqq17.Lucas

theorem pure_expansion (A J C g z : ℤ) :
    T A (C*(g+4*J*z)) ≡ T A (C*g) +
      T A J * (-4*C*delta A*D A J*D A (C*g)*z) [ZMOD T A J^2] := by
  have hpow : T A J^2 ∣ T A J^3 := pow_dvd_pow _ (by decide)
  obtain ⟨ht,hd⟩ := four_signed A J (C*z)
  have ht₁ : T A (4*J*(C*z)) ≡ 1 [ZMOD T A J^2] :=
    (ht.of_dvd hpow).trans (Int.modEq_iff_dvd.mpr ⟨8*(C*z)^2,by ring⟩)
  rw [show C*(g+4*J*z) = C*g+4*J*(C*z) by ring,T_add]
  refine ((ht₁.mul_left _).add ((hd.of_dvd hpow).mul_left _)).trans ?_
  exact Int.modEq_iff_dvd.mpr ⟨0,by ring⟩

theorem pure_factor (A r : ℤ) {g s : ℤ} (hs : Odd s) (hgs : g ∣ s) :
    T A (r*g) ∣ T A (r*s) := by
  obtain ⟨b,rfl⟩ := hgs
  rw [← mul_assoc]
  exact T_odd_mul _ _ (Int.odd_mul.mp hs).2

theorem pure_unit (A r : ℤ) {g s : ℤ} (hg : Odd g) :
    IsCoprime (T A (r*s)) (D A (r*g)) := by
  have hd : D A (r*g) ∣ D A (r*s*g) := by
    rw [mul_right_comm]
    exact D_multiple _ _ _
  exact ((T_D_coprime A (r*s*g)).of_isCoprime_of_dvd_left
    (T_odd_mul _ _ hg)).of_isCoprime_of_dvd_right hd

theorem even_T_two (A u : ℤ) (hu : 2 ∣ u) : IsCoprime (T A u) 2 := by
  obtain ⟨k,rfl⟩ := hu
  rw [T_double]
  exact ⟨-1,T A k^2,by ring⟩

theorem normalization {A : ℕ} (hA : 1 < A) {s g : ℤ}
    (hs : Odd s) (hg : Odd g) (hgs : g ∣ s) {f : ℕ} (hf : 0 < f) (y : ℤ) :
    let r : ℤ := 2^f
    let C := 2*r
    let J := r*s
    ∃ L z₀ : ℤ, T A J = T A (r*g)*L ∧
      ∀ z : ℤ, T A J^2 ∣ T A (C*(g+4*J*z))-T A (C*g)-T A J*D A (C*y) ↔
        g ∣ y ∧ z ≡ z₀ [ZMOD L] := by
  let r : ℤ := 2^f
  let C := 2*r
  let J := r*s
  let U := -4*C*delta A*D A J*(2*D A (r*g))
  have hr : r ≠ 0 := by unfold r; positivity
  have hg₀ : g ≠ 0 := by
    obtain ⟨a,ha⟩ := hg
    omega
  have hn := (T_pos hA J).ne'
  obtain ⟨L,hL⟩ := pure_factor A r hs hgs
  have hl : L ∣ T A J := ⟨_,hL.trans (mul_comm _ _)⟩
  have ht := even_T_two A J (dvd_mul_of_dvd_left (dvd_pow_self _ hf.ne') s)
  have hc : IsCoprime (T A J) C := ht.mul_right (ht.pow_right (n := f))
  have h₄ : IsCoprime (T A J) (-4) := by
    rw [show (-4:ℤ) = -(2*2) by decide]
    exact (ht.mul_right ht).neg_right
  have hu : IsCoprime L U :=
    ((((h₄.mul_right hc).mul_right (T_delta_coprime A J)).mul_right
      (T_D_coprime A J)).mul_right (ht.mul_right (pure_unit A r hg))).of_isCoprime_of_dvd_left hl
  have hx (z : ℤ) : T A (C*(g+4*J*z)) ≡ T A (C*g)+T A J*(T A (r*g)*U*z)
      [ZMOD T A J^2] := by
    refine (pure_expansion A J C g z).trans ?_
    rw [show C*g=2*(r*g) by unfold C; ring,D_double]
    exact Int.modEq_iff_dvd.mpr ⟨0,by unfold U; ring⟩
  obtain ⟨z₀,hz⟩ := linear_reader (y := D A (C*y)) hL hn hu hx
  refine ⟨L,z₀,hL,fun z => ?_⟩
  have he : T A (r*g) ∣ D A (C*y) ↔ g ∣ y := by
    unfold C
    rw [D_mod_T hA (mul_ne_zero hr hg₀),← mul_assoc,
      mul_dvd_mul_iff_left (mul_ne_zero (by decide : (2:ℤ) ≠ 0) hr)]
  exact (hz z).trans (and_congr he Iff.rfl)

end Hqq17.Lucas

end

-- Rational.Integer.Slow
section

/-!
Polynomial slow coordinates with explicit progression locks at a fixed
base, cf. Sun--Xie, Hexagon 2612.00568v1, §4. We take the base 1 modulo
the dyadic period and incorporate the odd part via a single fixed
ordinate. The two signed polynomial inputs can be used without separate
variables for their absolute values.
-/

namespace Hqq17.Lucas

theorem index_mod {A m : ℤ} (h : A ≡ 1 [ZMOD m]) (n : ℤ) :
    T A n ≡ 1 [ZMOD m] ∧ D A n ≡ n [ZMOD m] := by
  obtain ⟨ht,hd⟩ := base_congr h n
  rw [(special_one n).1] at ht
  rw [(special_one n).2] at hd
  exact ⟨ht,hd⟩

theorem characterize_mod {A : ℕ} (hA : 1 < A) {m : ℤ} (ha : (A:ℤ) ≡ 1 [ZMOD m])
    (hm : 2 < m) {x y : ℤ} (hx : x ≡ 1 [ZMOD m])
    (he : x^2 = 1+delta A*y^2) :
    ∃ n : ℤ, T A n = x ∧ D A n = y := by
  obtain ⟨n,ht,hd⟩ := characterize hA (abs_nonneg x) (y := y) (by rw [sq_abs]; linarith)
  have hx' := (index_mod ha n).1
  rw [ht] at hx'
  have hpos : 0 ≤ x := by
    by_contra! h
    rw [abs_of_neg h] at hx'
    have h₂ := (hx.add hx').dvd
    rw [add_neg_cancel,sub_zero] at h₂
    exact (not_le.mpr hm) (Int.le_of_dvd (by decide) h₂)
  exact ⟨n,ht.trans (abs_of_nonneg hpos),hd⟩

/-- At fixed A all of these are constants in the template. -/
def slow (A Q L h : ℤ) := 1+2*D A (Q*L)*h

theorem slow_forward (A Q L s : ℤ) (hs : s ≡ 1 [ZMOD 2*(Q*L)]) :
    ∃ h : ℤ, D A s = slow A Q L h := by
  obtain ⟨k,hk⟩ := hs.symm.dvd
  let j := Q*L*k
  have he : s = (j+1)+j := by unfold j; linear_combination hk
  have hd := D_difference A (j+1) j
  rw [← he,show j+1-j=1 by ring,D_one] at hd
  obtain ⟨c,hc⟩ := D_multiple A (Q*L) k
  change D A j = _ at hc
  rw [hc] at hd
  exact ⟨T A (j+1)*c,by unfold slow; linear_combination hd⟩

theorem slow_reverse {A : ℕ} (hA : 1 < A) {Q L : ℤ} (ha : (A:ℤ) ≡ 1 [ZMOD Q])
    (hq : 2 ∣ Q) (hl : Odd L) {s h : ℤ} (hh : D A s = slow A Q L h) :
    s ≡ 1 [ZMOD Q] ∧ s ≡ 1 [ZMOD L] := by
  have hd : Q ∣ D A (Q*L) := ((index_mod ha (Q*L)).2.dvd_iff).mpr (dvd_mul_right Q L)
  have hd' : D A L ∣ D A (Q*L) := (D_dvd hA _ _).mpr (dvd_mul_left _ _)
  have hg : D A (Q*L) ∣ D A s-1 := by
    rw [hh,slow]
    exact ⟨2*h,by ring⟩
  have hs := (index_mod ha s).2.symm.trans (Int.modEq_iff_dvd.mpr (hd.trans hg)).symm
  obtain ⟨k,hk⟩ := (hs.of_dvd hq).symm.dvd
  have he : s = (k+1)+k := by omega
  have hv := D_difference A (k+1) k
  rw [← he,show k+1-k=1 by ring,D_one] at hv
  have hw := hd'.trans hg
  rw [hv,((D_odd_two A hl).mul_right (D_odd_T A (k+1) hl)).dvd_mul_left_iff,
    D_dvd hA] at hw
  refine ⟨hs,Int.modEq_iff_dvd.mpr ?_⟩
  rw [show 1-s = -2*k by omega]
  exact dvd_mul_of_dvd_right hw _

theorem slow_spec {A : ℕ} (hA : 1 < A) {Q L : ℤ} (ha : (A:ℤ) ≡ 1 [ZMOD Q])
    (hq : 4 ∣ Q) (hl : Odd L) {R h : ℤ}
    (hr : R ≡ 1 [ZMOD 4]) (he : R^2 = 1+delta A*(slow A Q L h)^2) :
    ∃ s : ℤ, T A s = R ∧ D A s = slow A Q L h ∧
      s ≡ 1 [ZMOD Q] ∧ s ≡ 1 [ZMOD L] := by
  obtain ⟨s,ht,hd⟩ := characterize_mod hA (ha.of_dvd hq) (by decide) hr he
  exact ⟨s,ht,hd,slow_reverse hA ha (dvd_trans (by decide : (2:ℤ) ∣ 4) hq) hl hd⟩

theorem fast_spec {F : ℕ} (hF : 1 < F) {Q : ℤ}
    (ha : (F:ℤ) ≡ 1 [ZMOD Q]) (hf : (F:ℤ) ≡ 1 [ZMOD 3])
    {W x : ℤ} (hw : W ≡ 1 [ZMOD 3]) (he : W^2 = 1+delta F*(1+Q*x)^2) :
    ∃ n : ℤ, T F n = W ∧ D F n = 1+Q*x ∧ n ≡ 1 [ZMOD Q] := by
  obtain ⟨n,ht,hd⟩ := characterize_mod hF hf (by decide) hw he
  have hn := (index_mod ha n).2.symm
  rw [hd] at hn
  exact ⟨n,ht,hd,hn.trans (Int.modEq_iff_dvd.mpr ⟨-x,by ring⟩)⟩

end Hqq17.Lucas

end

-- Rational.Integer.Rows
section

/-!
Pell specialization of the short window. The index r below is the
absolute value of a folded row. Include its sign in the weight v.
For a signed odd weight unit, the 2-adic valuation is unaffected.
-/

namespace Hqq17.Window

open Finset Lucas

variable {A : ℕ}

private theorem D_nonneg (ha : 1 < A) (i : ℕ) : 0 ≤ (D A i:ℝ) := by
  rw [(nat_pair ha i).2]
  exact_mod_cast Nat.zero_le _

private theorem T_positive (ha : 1 < A) (i : ℕ) : 0 < (T A i:ℝ) := by
  exact_mod_cast T_pos ha i

theorem real_pell {ω : ℝ} (hw : ω^2 = (A:ℝ)^2-1) (i : ℕ) :
    ((T A i:ℝ)-ω*D A i)*((T A i:ℝ)+ω*D A i) = 1 := by
  have hh : (T A i:ℝ)^2-((A:ℝ)^2-1)*(D A i:ℝ)^2 = 1 := by
    exact_mod_cast (show T A i^2-((A:ℤ)^2-1)*D A i^2 = 1 from pell A i)
  rw [← hw] at hh
  linear_combination hh

/-- A quantitative one-row estimate using only the two Pell coordinates. -/
theorem row_bounds (ha : 1 < A) {ω M c : ℝ} (hw : ω^2 = (A:ℝ)^2-1)
    (hw₀ : 0 ≤ ω) {L r : ℕ} (hr : r ≤ L) {v : ℤ} (hv : |(v:ℝ)| ≤ c)
    (hm₀ : 0 ≤ M) (hm : M ≤ (T A L:ℝ)) :
    let F := (T A (↑(L-r:ℕ)):ℝ)
    let y := (v:ℝ)*D A r / T A L
    let p := v*T A (↑(L-r:ℕ))
    let q := v*D A (↑(L-r:ℕ))
    |ω*y| *F ≤ c ∧ |(p:ℝ)| ≤ c*F ∧ |ω*y-((p:ℝ)-ω*q)| *M^2 ≤ c*F := by
  let f := L-r
  let u : ℝ := T A L
  let w : ℝ := ω * D A L
  let F : ℝ := T A f
  let y := (v:ℝ)*D A r / u
  let p := v*T A f
  let q := v*D A f
  have hu : 0 < u := T_positive ha L
  have hf : 0 < F := T_positive ha f
  have hw' : 0 ≤ w := mul_nonneg hw₀ (D_nonneg ha L)
  have hn : (u-w)*(u+w) = 1 := real_pell hw L
  have hl : w ≤ u := by nlinarith
  have hu' : (u-w)*u ≤ 1 := by nlinarith
  have hd : (D A r:ℝ)*F ≤ D A L := by
    have h : D A L = T A r*D A f+D A r*T A f := by
      rw [← D_add,← Nat.cast_add,show r+f=L by unfold f;omega]
    have hh := congrArg (Int.cast (R := ℝ)) h
    push_cast at hh
    unfold F
    linarith [mul_nonneg (T_positive ha r).le (D_nonneg ha f)]
  have hy : y*u = (v:ℝ)*D A r := div_mul_cancel₀ _ hu.ne'
  have hy' : y*u = (v:ℝ)*(F*D A L - D A f*u) := by
    have h : D A r = T A f*D A L-D A f*T A L := by
      have h₁ := D_add A (-(f:ℤ)) L
      rw [T_neg,D_neg,show -(f:ℤ)+L=(r:ℤ) by unfold f;omega] at h₁
      linear_combination h₁
    rw [hy,h]
    push_cast
    rfl
  change |ω*y| *F ≤ c ∧ |(p:ℝ)| ≤ c*F ∧ |ω*y-((p:ℝ)-ω*q)| *M^2 ≤ c*F
  have hp : (p:ℝ) = v*F := by unfold p F; push_cast <;> rfl
  have hq : (q:ℝ) = v*(D A f:ℝ) := by unfold q; push_cast <;> rfl
  refine ⟨?_,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hu
    rw [mul_right_comm,show |ω*y| *u = |ω*y*u| by rw [abs_mul (ω*y) u,abs_of_pos hu]]
    rw [mul_assoc ω y u,hy,abs_mul,abs_mul,abs_of_nonneg hw₀,
      abs_of_nonneg (D_nonneg ha r)]
    have hz : ω*((D A r:ℝ)*F) ≤ u :=
      (mul_le_mul_of_nonneg_left hd hw₀).trans hl
    calc
      _ = |(v:ℝ)| *(ω*((D A r:ℝ)*F)) := by ring
      _ ≤ |(v:ℝ)| *u := mul_le_mul_of_nonneg_left hz (abs_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right hv hu.le
  · rw [hp,abs_mul,abs_of_pos hf]
    exact mul_le_mul_of_nonneg_right hv hf.le
  · let z := ω*y-((p:ℝ)-ω*q)
    have hz : z*u = (v:ℝ)*F*(w-u) := by
      unfold z w
      rw [hp,hq]
      linear_combination ω*hy'
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm₀ hm 2) (abs_nonneg _)).trans ?_
    change |z| *u^2 ≤ c*F
    rw [sq,← mul_assoc,show |z| *u = |z*u| by rw [abs_mul,abs_of_pos hu],
      hz,abs_mul,abs_mul,abs_of_pos hf,abs_of_nonpos (sub_nonpos.mpr hl),neg_sub,mul_assoc]
    exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) hf.le) hu').trans
      (mul_le_mul_of_nonneg_right hv hf.le)

/-- No cancellation: reduce the subsum modulo twice the lowest
participating dyadic power. -/
theorem separated_sum {n : ℕ} {p : Fin n → ℤ}
    (hp : ∀ i, ∃ a : ℤ, p i = 2^i.val*(2*a+1))
    (I : Finset (Fin n)) (hi : I.Nonempty) : (∑ i ∈ I, p i) ≠ 0 := by
  let j := I.min' hi
  have hj : j ∈ I := min'_mem I hi
  have hd : (2:ℤ)^(j.val+1) ∣ ∑ i ∈ I.erase j, p i := by
    apply dvd_sum
    intro i h
    obtain ⟨hne,hmem⟩ := mem_erase.mp h
    have hlt : j < i := lt_of_le_of_ne (min'_le I i hmem) hne.symm
    obtain ⟨a,ha⟩ := hp i
    rw [ha]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (show j.val+1 ≤ i.val from hlt)) _
  rw [← add_sum_erase _ _ hj]
  obtain ⟨a,ha⟩ := hp j
  obtain ⟨b,hb⟩ := hd
  rw [ha,hb,pow_succ,show (2:ℤ)^j.val*(2*a+1)+2^j.val*2*b =
    2^j.val*(2*(a+b)+1) by ring]
  exact mul_ne_zero (pow_ne_zero _ (by decide)) (by omega)

theorem rows {n : ℕ} {ω U W M c : ℝ} {k : ℤ} (L r : Fin n → ℕ) (v : Fin n → ℤ)
    (ha : 1 < A) (ha₂ : (A:ℤ) ≡ 1 [ZMOD 2])
    (hw : ω^2 = (A:ℝ)^2-1) (hw₀ : 0 ≤ ω)
    (hu : 4 ≤ U) (hW : 1 ≤ W) (hm : W*(U^2)^n*U^2 ≤ M) (hc : 0 ≤ c)
    (hs : 4*(1+n*c) ≤ U) (hM : ∀ i, M ≤ (T A (L i):ℝ))
    (hr : ∀ i, r i ≤ L i) (hv : ∀ i, |(v i:ℝ)| ≤ c)
    (hd : ∀ i, ∃ a : ℤ, v i = 2^i.val*(2*a+1))
    (hk : |ω*((∑ i, (v i:ℝ)*D A (r i)/T A (L i))-(k:ℝ))| *M ≤ 1) :
    k = 0 ∧ ∀ i, W ≤ (T A (↑(L i-r i:ℕ)):ℝ) := by
  let f (i : Fin n) := L i-r i
  let p (i : Fin n) := v i*T A (f i)
  let q (i : Fin n) := v i*D A (f i)
  have h₀ : 0 ≤ M := le_trans (mul_nonneg (mul_nonneg (by linarith) (pow_nonneg (sq_nonneg _) _)) (sq_nonneg _)) hm
  have hb (i : Fin n) := row_bounds ha hw hw₀ (hr i) (hv i) h₀ (hM i)
  have hp (i : Fin n) : ∃ a : ℤ, p i = 2^i.val*(2*a+1) := by
    obtain ⟨a,ha⟩ := hd i
    obtain ⟨b,hb⟩ := (index_mod ha₂ (f i)).1.symm.dvd
    refine ⟨a+b+2*a*b,?_⟩
    unfold p
    rw [ha,show T A (f i)=2*b+1 by omega]
    ring
  have h := short univ (fun i => (T A (f i):ℝ))
    (fun i => (v i:ℝ)*D A (r i)/T A (L i)) p q
    (by exact_mod_cast ha : 1 < (A:ℤ)) (by simpa using hw) hu hW
    (by simpa using hm : W*(U^2)^(univ : Finset (Fin n)).card*U^2 ≤ M) hc
    (by simpa using hs) (fun J _ hJ => separated_sum hp J hJ)
    (fun i _ => (hb i).1) (fun i _ => (hb i).2.1) (fun i _ => (hb i).2.2) hk
  exact ⟨h.1,fun i => h.2 i (mem_univ _)⟩

end Hqq17.Window

end

-- Rational.Integer.Mask
section

/-!
Explicit masked measurements for the power-of-two parent layout of
Sun--Xie, Hexagon 2612.00568v1, §4. We avoid Laurent division in Lemma
4.1: each main index L_i differs from four times a multiple of a shallow
index by a fixed constant. Reduce the half-trace at each squared support
using one doubling computation. Its representative grows at most
quadratically in the two shallow coordinates. The extra term in the
mask fixes dyadic valuations, independently of the requested weights.
-/

namespace Hqq17.Lucas

theorem T_shift {A u n z : ℤ} (h : n = u + 4*z) (d : ℤ)
    (ht : T A (4*z) ≡ 1 [ZMOD d]) (hd : D A (4*z) ≡ 0 [ZMOD d]) :
    T A n ≡ T A u [ZMOD d] ∧ D A n ≡ D A u [ZMOD d] := by
  rw [h,T_add,D_add]
  exact ⟨by simpa using (ht.mul_left (T A u)).add (hd.mul_left (delta A*D A u)),
    by simpa using (hd.mul_left (T A u)).add (ht.mul_left (D A u))⟩

def maskT (A j u z : ℤ) :=
  T A u-4*z*delta A*D A u*T A j*D A j

def maskD (A j u z : ℤ) :=
  T A u+4*z*delta A*D A u*T A j*D A j

theorem maskT_spec (A j u z : ℤ) :
    T A (u+4*j*z) ≡ maskT A j u z [ZMOD T A j^2] := by
  obtain ⟨ht,hd⟩ := four_signed A j z
  have hp : T A j^2 ∣ T A j^3 := pow_dvd_pow _ (by decide)
  rw [T_add]
  refine (((ht.of_dvd hp).mul_left _).add ((hd.of_dvd hp).mul_left _)).trans ?_
  exact Int.modEq_iff_dvd.mpr ⟨8*T A u*z^2,by unfold maskT; ring⟩

theorem maskD_spec (A j u z : ℤ) :
    T A (u+4*j*z) ≡ maskD A j u z [ZMOD D A j^2] := by
  have ht : T A (2*j) ≡ 1 [ZMOD D A j^2] := by
    rw [T_double]
    exact Int.modEq_iff_dvd.mpr ⟨-2*delta A,by linear_combination -2*pell A j⟩
  obtain ⟨h₁,h₂⟩ := base_congr ht (2*z)
  rw [(special_one _).1] at h₁
  rw [(special_one _).2] at h₂
  rw [show u+4*j*z = u+(2*j)*(2*z) by ring,T_add,
    (composition A (2*j) (2*z)).1,(composition A (2*j) (2*z)).2,D_double]
  refine ((h₁.mul_left _).add ((h₂.mul_left _).mul_left _)).trans ?_
  exact Int.modEq_iff_dvd.mpr ⟨0,by unfold maskD; ring⟩

end Hqq17.Lucas

namespace Hqq17.Window

open Finset

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

def other {R : Type} [CommRing R] (m : α → R) (i : α) := ∏ j ∈ univ.erase i, m j

theorem prod_other {R : Type} [CommRing R] (m : α → R) (i : α) :
    other m i * m i = ∏ j, m j := prod_erase_mul _ _ (mem_univ i)

theorem other_dvd (m : α → ℤ) {i j : α} (h : i ≠ j) : m i ∣ other m j :=
  dvd_prod_of_mem m (mem_erase.mpr ⟨h,mem_univ _⟩)

theorem other_unit (m : α → ℤ) (hm : Pairwise (fun i j => IsCoprime (m i) (m j))) (i : α) :
    IsCoprime (m i) (other m i) :=
  IsCoprime.prod_right fun j hj => hm (mem_erase.mp hj).1.symm

def mask {R : Type} [CommRing R] (m : β → R) (res w : α → β → R)
    (C : R) (v : α → R) (i : α) :=
  C*(∑ j, other m j * res i j * w i j) + v i*(∏ j, m j)

def readSum {R : Type} [CommRing R] (N V d : α → R) :=
  ∑ i, V i * other N i * d i

def factor {R : Type} [CommRing R] (N : α → R) (m : β → R) (C : R) (j : β) :=
  C * (∏ i, N i) * other m j

theorem mask_mod (m : β → ℤ) (res w : α → β → ℤ) (C : ℤ) (v : α → ℤ)
    (i : α) (j : β) :
    mask m res w C v i ≡ C*(other m j * res i j * w i j) [ZMOD m j] := by
  let t (k : β) := other m k * res i k * w i k
  have hd : m j ∣ ∑ k ∈ univ.erase j, t k := by
    apply dvd_sum
    intro k hk
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (other_dvd m (mem_erase.mp hk).1.symm) _) _
  have hp : m j ∣ v i*(∏ k, m k) :=
    dvd_mul_of_dvd_right (dvd_prod_of_mem m (mem_univ j)) _
  change C*(∑ k, t k)+_ ≡ C*t j [ZMOD m j]
  rw [← add_sum_erase _ _ (mem_univ j)]
  simpa using (((hd.modEq_zero_int.add_left (t j)).mul_left C).add hp.modEq_zero_int)

theorem measurement (N : α → ℤ) (m : β → ℤ) (res w : α → β → ℤ)
    (C : ℤ) (v d : α → ℤ) (j : β) (hr : ∀ i, N i ≡ res i j [ZMOD m j]) :
    readSum N (mask m res w C v) d ≡ factor N m C j * ∑ i, w i j*d i [ZMOD m j] := by
  rw [Int.modEq_iff_dvd,readSum,mul_sum,← sum_sub_distrib]
  apply dvd_sum
  intro i _
  apply Int.modEq_iff_dvd.mp
  have h := (mask_mod m res w C v i j).trans
    (((((hr i).symm.mul_left (other m j)).mul_right (w i j)).mul_left C))
  refine ((h.mul_right (other N i)).mul_right (d i)).trans ?_
  rw [factor,← prod_other N i]
  exact Int.modEq_iff_dvd.mpr ⟨0,by ring⟩

theorem mask_dyadic {n : ℕ} (m : β → ℤ) (res w : Fin n → β → ℤ)
    (hm : Odd (∏ j, m j)) (i : Fin n) :
    ∃ a : ℤ, mask m res w (2^n) (fun k => 2^k.val) i = 2^i.val*(2*a+1) := by
  obtain ⟨b,hb⟩ := hm
  obtain ⟨z,hz⟩ : (2:ℤ)^(i.val+1) ∣ 2^n := pow_dvd_pow _ i.isLt
  refine ⟨z*(∑ j, other m j * res i j * w i j)+b,?_⟩
  rw [mask,hb,hz,pow_succ]
  ring

/-- The signed fourth-coordinate residual has no implicit division. -/
theorem residual (N V d : α → ℤ) (X : ℤ)
    (hx : ∀ i, X ≡ d i [ZMOD N i]) :
    ∃ l : ℤ, X*(∑ i, V i*other N i) - (∏ i, N i)*l = readSum N V d := by
  have hd : (∏ i, N i) ∣ X*(∑ i, V i*other N i) - readSum N V d := by
    rw [mul_sum,readSum,← sum_sub_distrib]
    apply dvd_sum
    intro i _
    obtain ⟨k,hk⟩ := (hx i).symm.dvd
    rw [← prod_other N i]
    exact ⟨V i*k,by linear_combination V i*other N i*hk⟩
  obtain ⟨l,hl⟩ := hd
  exact ⟨l,by linarith⟩

end Hqq17.Window

end

-- Rational.Integer.Box
section

/-!
The residual sign and the inner and outer boxes for the discrete
short-window argument. All estimates use the actual half-traces. For
example take u = J*s, b = (κ-J-4)*s, w = b-(2n+2)*u and
(κ-1)*s ≤ L_i ≤ κ*s. The choices leave room for any fixed additive
shifts, with the lower bound on s imposed by the sign polynomial.
-/

namespace Hqq17.Window

open Finset Lucas

variable {A n : ℕ}

theorem T_mono (ha : 1 < A) : StrictMono (fun i : ℕ => (T A i:ℝ)) := by
  intro i j h
  change (T A i:ℝ) < (T A j:ℝ)
  rw [(nat_pair ha i).1,(nat_pair ha j).1]
  exact_mod_cast Pell.strictMono_x ha h

theorem T_one_le (ha : 1 < A) (i : ℕ) : 1 ≤ (T A i:ℝ) := by
  simpa using (T_mono ha).monotone (Nat.zero_le i)

theorem T_super (ha : 1 < A) (i j : ℕ) :
    (T A i:ℝ)*T A j ≤ T A (↑(i+j:ℕ)) := by
  rw [Nat.cast_add,T_add]
  push_cast
  have hδ : 0 ≤ (delta A:ℝ) := by
    have h : 0 ≤ delta A := by unfold delta; nlinarith [show 1 ≤ (A:ℤ) by omega]
    exact_mod_cast h
  have hd (k : ℕ) : 0 ≤ (D A k:ℝ) := by
    rw [(nat_pair ha k).2]
    exact_mod_cast Nat.zero_le _
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hδ (hd i)) (hd j))

theorem T_power (ha : 1 < A) (i j : ℕ) :
    (T A i:ℝ)^j ≤ T A (↑(i*j:ℕ)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,Nat.mul_succ]
    exact (mul_le_mul_of_nonneg_right ih (zero_le_one.trans (T_one_le ha i))).trans
      (T_super ha _ _)

theorem outer_box {u w b : ℕ} {ω c : ℝ} {k : ℤ}
    (L r : Fin n → ℕ) (v : Fin n → ℤ)
    (ha : 1 < A) (ha₂ : (A:ℤ) ≡ 1 [ZMOD 2])
    (hw : ω^2 = (A:ℝ)^2-1) (hw₀ : 0 ≤ ω) (hc : 0 ≤ c)
    (hu : 4*(1+n*c) ≤ (T A u:ℝ))
    (hb : w+u*(2*n+2) ≤ b) (hL : ∀ i, b ≤ L i) (hr : ∀ i, r i ≤ L i)
    (hv : ∀ i, |(v i:ℝ)| ≤ c)
    (hd : ∀ i, ∃ a : ℤ, v i = 2^i.val*(2*a+1))
    (hk : |ω*((∑ i, (v i:ℝ)*D A (r i)/T A (L i))-(k:ℝ))| * T A b ≤ 1) :
    k = 0 ∧ ∀ i, r i + w ≤ L i := by
  have h₁ : (T A w:ℝ)*((T A u:ℝ)^2)^n*(T A u:ℝ)^2 ≤ T A b := by
    rw [mul_assoc,← pow_mul,← pow_add]
    exact (mul_le_mul_of_nonneg_left (T_power ha _ _)
      (zero_le_one.trans (T_one_le ha w))).trans ((T_super ha _ _).trans
      ((T_mono ha).monotone hb))
  obtain ⟨h₀,hh⟩ := rows L r v ha ha₂ hw hw₀
    (show 4 ≤ (T A u:ℝ) by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hc])
    (T_one_le ha w) h₁ hc hu (fun i => (T_mono ha).monotone (hL i)) hr hv hd hk
  refine ⟨h₀,fun i => ?_⟩
  have h : w ≤ L i-r i := (T_mono ha).le_iff_le.mp (hh i)
  have := hr i
  omega

/-- The fixed signed input l only occurs by way of E. -/
def sign {R : Type} [CommRing R] (A H H₀ B M E : R) :=
  (H-H₀)*B^2-(A*H*M*E)^2

theorem sign_upper {a H H₀ B M E ω : ℝ} (ha : 0 ≤ ω) (hw : ω ≤ a)
    (hb : 0 < B) (hm : 0 ≤ M) (hc : 1 ≤ H₀)
    (hs : 0 ≤ sign a H H₀ B M E) :
    H₀ ≤ H ∧ |ω*(E/B)| * M ≤ 1 := by
  unfold sign at hs
  have hh : H₀ ≤ H := by
    by_contra! h
    linarith [mul_neg_of_neg_of_pos (sub_neg.mpr h) (pow_pos hb 2),sq_nonneg (a*H*M*E)]
  have h₁ : 1 ≤ H := hc.trans hh
  have h₂ : 0 < H := by linarith
  have hh' : |a*H*M*E| ≤ H*B := by
    have ht : (H-H₀)*B^2 ≤ H^2*B^2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    nlinarith [sq_abs (a*H*M*E),mul_pos h₂ hb,
      show (H*B)^2 = H^2*B^2 by ring]
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (ha.trans hw),abs_of_pos h₂,
    abs_of_nonneg hm] at hh'
  refine ⟨hh,?_⟩
  rw [abs_mul,abs_of_nonneg ha,abs_div,abs_of_pos hb,← mul_div_assoc,
    div_mul_eq_mul_div,div_le_iff₀ hb,one_mul]
  apply le_of_mul_le_mul_left _ h₂
  refine le_trans ?_ hh'
  calc
    _ = H*ω*(|E| *M) := by ring
    _ ≤ H*a*(|E| *M) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw h₂.le)
        (mul_nonneg (abs_nonneg _) hm)
    _ = _ := by ring

theorem sign_lower {a H H₀ B M E : ℝ} (hb : 0 < B) (hh : H₀+1 ≤ H)
    (he : |a*H*M*(E/B)| ≤ 1) : 0 ≤ sign a H H₀ B M E := by
  unfold sign
  rw [← mul_div_assoc,abs_div,abs_of_pos hb,div_le_iff₀ hb,one_mul] at he
  have ht := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at ht
  linarith [mul_le_mul_of_nonneg_right (by linarith : 1 ≤ H-H₀) (sq_nonneg B)]

/-- The exact link from a residual with signed fourth-coordinate error
to the normalized real sum. -/
theorem ratio (N V d : Fin n → ℤ) (hN : ∀ i, N i ≠ 0) (k : ℤ) :
    ((readSum N V d - (∏ i, N i)*k : ℤ):ℝ) / ((∏ i, N i : ℤ):ℝ) =
      (∑ i, (V i:ℝ)*d i/N i)-k := by
  let B := ∏ i, N i
  have hb : (B:ℝ) ≠ 0 := by
    have hz : B ≠ 0 := prod_ne_zero_iff.mpr fun i _ => hN i
    exact_mod_cast hz
  change ((readSum N V d - B*k : ℤ):ℝ) / (B:ℝ) = _
  rw [Int.cast_sub,Int.cast_mul,sub_div,mul_div_cancel_left₀ _ hb,readSum,Int.cast_sum,sum_div]
  congr 1
  apply sum_congr rfl
  intro i _
  have hi : (N i:ℝ) ≠ 0 := by exact_mod_cast hN i
  rw [div_eq_div_iff hb hi,show B = other N i*N i from (prod_other N i).symm]
  push_cast
  ring

theorem D_abs (A i : ℤ) : |D A i| = |D A i.natAbs| := by
  rw [Int.natCast_natAbs]
  rcases le_total 0 i with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,D_neg,abs_neg]

theorem inner_box {b u s : ℕ} {c H : ℝ} (L : Fin n → ℕ) (r v : Fin n → ℤ)
    (ha : 1 < A) (hc : 0 ≤ c) (hh : |H| ≤ (T A s:ℝ))
    (hu : (A:ℝ)*(n*c) ≤ T A u)
    (hl : ∀ i, u+s+s+b ≤ L i) (hr : ∀ i, (r i).natAbs ≤ s)
    (hv : ∀ i, |(v i:ℝ)| ≤ c) :
    |(A:ℝ)*H*T A b*(∑ i, (v i:ℝ)*D A (r i)/T A (L i))| ≤ 1 := by
  have hT (i : ℕ) : 0 < (T A i:ℝ) := zero_lt_one.trans_le (T_one_le ha i)
  have hd (i : Fin n) : |(D A (r i):ℝ)| ≤ T A s := by
    rw [← Int.cast_abs,D_abs]
    have hn : 0 ≤ D A (r i).natAbs := by
      rw [(nat_pair ha _).2]
      exact Int.natCast_nonneg _
    rw [abs_of_nonneg hn]
    apply le_trans _ ((T_mono ha).monotone (hr i))
    exact_mod_cast (D_lt_T ha ((r i).natAbs:ℤ)).le
  let N := u+s+s+b
  have h₁ (i : Fin n) : |(v i:ℝ)*D A (r i)/T A (L i)| ≤ c*T A s/T A N := by
    rw [abs_div,abs_mul,abs_of_pos (hT (L i))]
    exact div_le_div₀ (mul_nonneg hc (hT s).le)
      (mul_le_mul (hv i) (hd i) (abs_nonneg _) hc) (hT N) ((T_mono ha).monotone (hl i))
  have h₂ : |∑ i, (v i:ℝ)*D A (r i)/T A (L i)| ≤ n*(c*T A s/T A N) := by
    exact (abs_sum_le_sum_abs _ _).trans
      (by simpa using sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ => h₁ i))
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg A),abs_of_pos (hT b)]
  have hh' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg A))
    (hT b).le
  refine (mul_le_mul hh' h₂ (abs_nonneg _)
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hT s).le) (hT b).le)).trans ?_
  rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (hT N),one_mul]
  calc
    _ = (A:ℝ)*(n*c)*T A s*T A s*T A b := by ring
    _ ≤ (T A (↑(u+s:ℕ)):ℝ)*T A s*T A b :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right hu (hT _).le).trans (T_super ha _ _))
        (hT _).le) (hT _).le
    _ ≤ (T A (↑(u+s+s:ℕ)):ℝ)*T A b :=
      mul_le_mul_of_nonneg_right (T_super ha _ _) (hT _).le
    _ ≤ _ := T_super ha _ _

/-- Signed row representatives, so the orientation port is used
only after this statement has removed the integral carry. -/
theorem signed_box {u w b : ℕ} {ω c : ℝ} {k : ℤ}
    (L : Fin n → ℕ) (r v : Fin n → ℤ)
    (ha : 1 < A) (ha₂ : (A:ℤ) ≡ 1 [ZMOD 2])
    (hw : ω^2 = (A:ℝ)^2-1) (hw₀ : 0 ≤ ω) (hc : 0 ≤ c)
    (hu : 4*(1+n*c) ≤ (T A u:ℝ))
    (hb : w+u*(2*n+2) ≤ b) (hL : ∀ i, b ≤ L i) (hr : ∀ i, (r i).natAbs ≤ L i)
    (hv : ∀ i, |(v i:ℝ)| ≤ c)
    (hd : ∀ i, ∃ a : ℤ, v i = 2^i.val*(2*a+1))
    (hk : |ω*((∑ i, (v i:ℝ)*D A (r i)/T A (L i))-(k:ℝ))| * T A b ≤ 1) :
    k = 0 ∧ ∀ i, (r i).natAbs + w ≤ L i := by
  let v' := fun i => if 0 ≤ r i then v i else -v i
  have hv' (i : Fin n) : |(v' i:ℝ)| ≤ c := by
    unfold v'
    split <;> simpa using hv i
  have hd' (i : Fin n) : ∃ a : ℤ, v' i = 2^i.val*(2*a+1) := by
    obtain ⟨a,h⟩ := hd i
    unfold v'
    split
    · exact ⟨a,h⟩
    · exact ⟨-a-1,by rw [h];ring⟩
  have he (i : Fin n) : (v' i:ℝ)*D A (r i).natAbs = (v i:ℝ)*D A (r i) := by
    rw [Int.natCast_natAbs]
    unfold v'
    split
    · rw [abs_of_nonneg (by assumption)]
    · rw [abs_of_nonpos (by omega),D_neg,Int.cast_neg,Int.cast_neg,neg_mul_neg]
  apply outer_box L (fun i => (r i).natAbs) v' ha ha₂ hw hw₀ hc hu hb hL hr hv' hd'
  simpa only [he] using hk

end Hqq17.Window

end

-- Rational.Integer.Window
section

/-!
Centered folding, orientation and affine comparisons, cf. Sun--Xie,
Hexagon 2612.00568v1, §4. Orientation here only needs the parity of
the folded ordinate index. For equality we can compare on two parents,
so even the enlarged outer box from the discrete norm argument works.
-/

namespace Hqq17.Lucas

theorem at_period (A j : ℤ) {m n : ℤ} (h : m ≡ n [ZMOD 4*j]) :
    T A m ≡ T A n [ZMOD T A j] ∧ D A m ≡ D A n [ZMOD T A j] := by
  obtain ⟨z,hz⟩ := h.symm.dvd
  obtain ⟨ht,hd⟩ := four_signed A j z
  have hp : T A j ∣ T A j^3 := dvd_pow_self _ (by decide)
  have ht' : T A (4*j*z) ≡ 1 [ZMOD T A j] :=
    (ht.of_dvd hp).trans (Int.modEq_iff_dvd.mpr ⟨8*T A j*z^2,by ring⟩)
  have hd' : D A (4*j*z) ≡ 0 [ZMOD T A j] :=
    (hd.of_dvd hp).trans (Int.modEq_iff_dvd.mpr ⟨4*D A j*z,by ring⟩)
  rw [show m = n+4*j*z by linarith,T_add,D_add]
  exact ⟨by simpa using (ht'.mul_left (T A n)).add (hd'.mul_left (delta A*D A n)),
    by simpa using (hd'.mul_left (T A n)).add (ht'.mul_left (D A n))⟩

def Fold (n L r : ℤ) : Prop :=
  n ≡ r [ZMOD 4*L] ∨ n ≡ 2*L-r [ZMOD 4*L]

theorem centered {L n : ℤ} (hl : 0 < L) (hn : Odd n) :
    ∃ r : ℤ, |r| ≤ L ∧ Odd r ∧ Fold n L r := by
  let q := (n+L)/(2*L)
  let t := (n+L) % (2*L)-L
  have he : n = t+2*L*q := by
    unfold q t
    linarith [Int.emod_add_mul_ediv (n+L) (2*L)]
  have ht : |t| ≤ L := by
    unfold t
    exact abs_le.mpr (by
      have hp := Int.emod_nonneg (n+L) (by omega : 2*L ≠ 0)
      have hu := Int.emod_lt_of_pos (n+L) (by omega : 0 < 2*L)
      omega)
  have ho : Odd t := by
    obtain ⟨u,hu⟩ := hn
    exact ⟨u-L*q,by linear_combination hu-he⟩
  rcases Int.even_or_odd q with ⟨a,ha⟩ | ⟨a,ha⟩
  · refine ⟨t,ht,ho,.inl (Int.modEq_iff_dvd.mpr ⟨-a,?_⟩)⟩
    linear_combination -he - 2*L*ha
  · refine ⟨-t,by rw [abs_neg]; exact ht,ho.neg,
      .inr (Int.modEq_iff_dvd.mpr ⟨-a,?_⟩)⟩
    linear_combination -he - 2*L*ha

theorem Fold.read {A F n L r : ℤ} (h : Fold n L r)
    (hb : F ≡ A [ZMOD T A L]) : D F n ≡ D A r [ZMOD T A L] := by
  refine (base_congr hb n).2.trans ?_
  rcases h with h | h
  · exact (at_period A L h).2
  refine (at_period A L h).2.trans ?_
  rw [sub_eq_add_neg,D_add,T_neg,D_neg,T_double,D_double]
  exact Int.modEq_iff_dvd.mpr
    ⟨2*T A L*D A r-2*D A L*T A r,by ring⟩

theorem Fold.orient {A : ℕ} (ha : 1 < A) {F j n L r : ℤ} (h : Fold n L r)
    (hj : j ≠ 0) (he : 2 ∣ j) (hd : 2*j ∣ L) (hr : Odd r)
    (hb : F ≡ A [ZMOD T A j]) (hx : D F n ≡ D A r [ZMOD T A j]) :
    n ≡ r [ZMOD 4*L] := by
  rcases h with h | h
  · exact h
  have hn : n ≡ -r [ZMOD 4*j] := by
    obtain ⟨k,hk⟩ := hd
    obtain ⟨l,hl⟩ := h.dvd
    refine Int.modEq_iff_dvd.mpr ⟨2*k*l-k,?_⟩
    linear_combination hl + (4*l-2)*hk
  have ht := hx.symm.trans ((base_congr hb n).2.trans (at_period A j hn).2)
  rw [D_neg] at ht
  have hz : T A j ∣ 2*D A r := by
    rw [show 2*D A r = D A r - -D A r by ring]
    exact ht.symm.dvd
  have h₂ := (D_mod_T ha hj).mp ((even_T_two A j he).dvd_of_dvd_mul_left hz)
  obtain ⟨u,hu⟩ := dvd_of_mul_right_dvd h₂
  obtain ⟨v,hv⟩ := hr
  omega

/-- For equal orientation modulo four, the mean index is odd.
Its half-trace is thus a unit on any even-depth support. -/
theorem affine_dvd {A : ℕ} (ha : 1 < A) {j x y : ℤ}
    (hj : j ≠ 0) (he : 2 ∣ j) (hx : x ≡ 1 [ZMOD 4]) (hy : y ≡ 1 [ZMOD 4])
    (ht : D A x ≡ D A y [ZMOD T A j]) : 4*j ∣ x-y := by
  obtain ⟨a,h₁⟩ := hx.symm.dvd
  obtain ⟨b,h₂⟩ := hy.symm.dvd
  let m := 2*(a+b)+1
  let d := 2*(a-b)
  have hc : IsCoprime (T A j) (T A m) := by
    have ho : Odd m := ⟨a+b,rfl⟩
    obtain ⟨k,hk⟩ := he
    have hd : T A m ∣ D A (j*m) := by
      rw [hk,show 2*k*m = 2*m*k by ring]
      apply dvd_trans _ (D_multiple A (2*m) k)
      rw [D_double]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    exact ((T_D_coprime A (j*m)).of_isCoprime_of_dvd_left
      (T_odd_mul A j ho)).of_isCoprime_of_dvd_right hd
  have hh := ht.symm.dvd
  rw [show x = m+d by unfold m d;omega,
      show y = m-d by unfold m d;omega,D_difference,
      ((even_T_two A j he).mul_right hc).dvd_mul_left_iff,D_mod_T ha hj] at hh
  obtain ⟨k,hk⟩ := hh
  exact ⟨k,by unfold d at hk;linear_combination h₁-h₂+2*hk⟩

end Hqq17.Lucas

/-!
Integral interpolation for a mixed support. For any fixed even slope
2a, the product T(2as+c) T(2as-c) is an integer polynomial in H=D(s).
Use its value at H=1 and a polynomial divided difference to construct
an inverse of a constant on the whole progression. In particular the
trace program needs no rational coefficients.
-/

namespace Hqq17.Lucas

open Polynomial

theorem polynomials (n : ℤ) : ∃ p q : ℤ[X], ∀ A : ℤ,
    p.eval A = T A n ∧ q.eval A = D A n := by
  have hn (i : ℕ) : ∃ p q : ℤ[X], ∀ A : ℤ,
      p.eval A = T A i ∧ q.eval A = D A i := by
    induction i with
    | zero => exact ⟨1,0,fun A => by simp⟩
    | succ i ih =>
      obtain ⟨p,q,h⟩ := ih
      refine ⟨p*X+(X^2-1)*q,p+q*X,fun A => ?_⟩
      rw [Nat.cast_succ,T_add,D_add,T_one,D_one]
      simp [delta,(h A).1,(h A).2]
  rcases Int.eq_nat_or_neg n with ⟨i,rfl | rfl⟩
  · exact hn i
  obtain ⟨p,q,h⟩ := hn i
  exact ⟨p,-q,fun A => by simp [(h A).1,(h A).2]⟩

theorem conjugate (A u v : ℤ) :
    T A (u+v)*T A (u-v) = T A u^2 + T A v^2 - 1 := by
  rw [sub_eq_add_neg,T_add,T_add,T_neg,D_neg]
  linear_combination (T A v^2-1)*pell A u + delta A * D A u^2 * pell A v

theorem even_norm_poly (A a c : ℤ) : ∃ p : ℤ[X], ∀ s : ℤ,
    p.eval (D A s) = T A (2*a*s+c)*T A (2*a*s-c) := by
  obtain ⟨q,_,hq⟩ := polynomials a
  refine ⟨(q.comp (1+2*C (delta A)*X^2))^2+C (T A c)^2-1,fun s => ?_⟩
  have ht : T A (2*s) = 1+2*delta A*D A s^2 := by
    rw [T_double]
    linear_combination 2*pell A s
  rw [conjugate,show 2*a*s = 2*s*a by ring,(composition A (2*s) a).1,ht]
  simp [eval_comp,(hq _).1]

theorem progression_inverse (p : ℤ[X]) {d M : ℤ}
    (hc : IsCoprime d (p.eval 1)) (hM : d ∣ M) :
    ∃ q : ℤ[X], ∀ h : ℤ, q.eval h*d ≡ 1 [ZMOD p.eval (1+M*h)] := by
  obtain ⟨u,v,hv⟩ := hc
  obtain ⟨m,hm⟩ := hM
  obtain ⟨r,hr⟩ : X-C 1 ∣ p-C (p.eval 1) := X_sub_C_dvd_sub_C_eval
  let R := r.comp (1+C M*X)
  refine ⟨C u-C v*C m*X*R,fun h => ?_⟩
  have he := congrArg (fun f : ℤ[X] => f.eval (1+M*h)) hr
  simp only [eval_sub,eval_C,eval_X,eval_mul,add_sub_cancel_left] at he
  have ht : R.eval h = r.eval (1+M*h) := by simp [R,eval_comp]
  rw [eval_sub,eval_mul,eval_mul,eval_mul,eval_C,eval_C,eval_C,eval_X,ht]
  refine Int.modEq_iff_dvd.mpr ⟨v,?_⟩
  linear_combination -hv - v*he - v*h*r.eval (1+M*h)*hm

theorem mixed_inverse (A a c : ℤ) {d M : ℤ} (hM : d ∣ M)
    (hc : IsCoprime d (T A (2*a+c))) (hc' : IsCoprime d (T A (2*a-c))) :
    ∃ q : ℤ[X], ∀ h s : ℤ, D A s = 1+M*h →
      q.eval h*d ≡ 1 [ZMOD T A (2*a*s+c)] := by
  obtain ⟨p,hp⟩ := even_norm_poly A a c
  have h₁ := hp 1
  rw [D_one,mul_one] at h₁
  obtain ⟨q,hq⟩ := progression_inverse p (by rw [h₁]; exact hc.mul_right hc') hM
  refine ⟨q,fun h s hs => (hq h).of_dvd ?_⟩
  rw [← hs,hp]
  exact dvd_mul_right _ _

end Hqq17.Lucas

namespace Hqq17.Window

open Polynomial Lucas

/-- A polynomial in the signed slow ordinate and the signed half-trace,
reduced to degree one in the latter. -/
def Reduced (A : ℤ) (z : ℤ → ℤ) : Prop :=
  ∃ p q : ℤ[X], ∀ s, z s = p.eval (D A s) + q.eval (D A s) * T A s

namespace Reduced

variable {A : ℤ} {z w : ℤ → ℤ}

theorem const (a : ℤ) : Reduced A (fun _ => a) :=
  ⟨C a,0,fun s => by simp⟩

theorem ordinate (A : ℤ) : Reduced A (D A) :=
  ⟨X,0,fun s => by simp⟩

theorem halfTrace (A : ℤ) : Reduced A (T A) :=
  ⟨0,1,fun s => by simp⟩

theorem add (hz : Reduced A z) (hw : Reduced A w) : Reduced A (fun s => z s+w s) := by
  obtain ⟨p,q,h⟩ := hz
  obtain ⟨r,t,k⟩ := hw
  refine ⟨p+r,q+t,fun s => ?_⟩
  simp only [h,k,eval_add]
  ring

theorem mul (hz : Reduced A z) (hw : Reduced A w) : Reduced A (fun s => z s*w s) := by
  obtain ⟨p,q,h⟩ := hz
  obtain ⟨r,t,k⟩ := hw
  refine ⟨p*r+q*t*(1+C (delta A)*X^2),p*t+q*r,fun s => ?_⟩
  simp only [h,k,eval_mul,eval_add,eval_one,eval_C,eval_pow,eval_X]
  linear_combination q.eval (D A s)*t.eval (D A s)*pell A s

theorem neg (hz : Reduced A z) : Reduced A (fun s => -z s) := by
  simpa only [neg_one_mul] using (const (-1)).mul hz

theorem sub (hz : Reduced A z) (hw : Reduced A w) : Reduced A (fun s => z s-w s) := by
  simpa only [sub_eq_add_neg] using hz.add hw.neg

theorem pow (hz : Reduced A z) (n : ℕ) : Reduced A (fun s => z s^n) := by
  induction n with
  | zero => simpa using (const (A := A) 1)
  | succ n ih => simpa only [pow_succ] using ih.mul hz

theorem affine (A a b : ℤ) :
    Reduced A (fun s => T A (a*s+b)) ∧ Reduced A (fun s => D A (a*s+b)) := by
  have h (n : ℕ) :
      Reduced A (fun s => T A (n*s)) ∧ Reduced A (fun s => D A (n*s)) := by
    induction n with
    | zero => simpa using And.intro (const (A := A) 1) (const (A := A) 0)
    | succ n ih =>
      simp only [Nat.cast_succ,add_mul,one_mul,T_add,D_add]
      exact ⟨(ih.1.mul (halfTrace A)).add (((const _).mul ih.2).mul (ordinate A)),
        (ih.1.mul (ordinate A)).add (ih.2.mul (halfTrace A))⟩
  have g : Reduced A (fun s => T A (a*s)) ∧ Reduced A (fun s => D A (a*s)) := by
    rcases Int.eq_nat_or_neg a with ⟨n,rfl | rfl⟩
    · exact h n
    simpa only [neg_mul,T_neg,D_neg] using And.intro (h n).1 (h n).2.neg
  simp only [T_add,D_add]
  exact ⟨(g.1.mul (const _)).add (((const _).mul g.2).mul (const _)),
    (g.1.mul (const _)).add (g.2.mul (const _))⟩

theorem quadratic_second {a b : ℤ} (ha : a = 2*b) :
    ∃ p : ℤ[X], ∀ s, p.eval (D A s) = T A (a*s) := by
  obtain ⟨q,_,hq⟩ := polynomials b
  refine ⟨q.comp (1+2*C (delta A)*X^2),fun s => ?_⟩
  have ht : T A (2*s) = 1+2*delta A*D A s^2 := by
    rw [T_double]
    linear_combination 2*pell A s
  rw [ha,show 2*b*s = 2*s*b by ring,(composition A (2*s) b).1,ht]
  simp [eval_comp,(hq _).1]

end Reduced
end Hqq17.Window

/-!
Mixed half-trace programming. Variant of Sun--Xie 2612.00568v1, (4.10)
and (4.11). All mixed supports are placed at the same total slope.
Give them different rows i = 1,...,r with different depths e_i = c-i.
Place the ordinary supports at rows greater than c+1. Every remaining
support can have total slope divisible by four times the mixed slope.
This reduces the factors at a mixed support either to constants or to
one constant times the oriented ordinate. Thus the inverse construction
can use the entire support on a fixed progression.
-/

namespace Hqq17.Lucas

/-- L_i = 2^e_i (1+2^i (s-1)). Equal total slopes cancel the variable
part in the difference. -/
theorem equal_slope (A j u : ℤ) :
    (-D A j)*T A (j+u) ≡ D A u [ZMOD T A j] := by
  rw [T_add]
  refine Int.modEq_iff_dvd.mpr ⟨D A j*T A u+T A j*D A u,?_⟩
  linear_combination -D A u*pell A j

theorem higher_slope (A j z u : ℤ) :
    T A (u+4*j*z) ≡ T A u [ZMOD T A j] ∧
    D A (u+4*j*z) ≡ D A u [ZMOD T A j] :=
  at_period _ _ (Int.modEq_iff_dvd.mpr ⟨-z,by ring⟩)

/-- A mixed support cannot share a factor with an ordinate of no higher
dyadic depth. -/
theorem lower_D_unit (A j k r : ℤ) {v : ℤ} (hv : Odd v) (hj : j = k*r) :
    IsCoprime (T A j) (D A (k*v)) := by
  rw [hj]
  exact pure_unit A k hv

/-- A constant residue inverse works for the whole progression.
The integer witness I is evaluated as (1-c*K)/δ. -/
theorem fixed_inverse {K K₀ δ c a G : ℤ} (hk : K ≡ K₀ [ZMOD δ])
    (hc : c*K₀ ≡ 1 [ZMOD δ]) (ha : a*G ≡ δ [ZMOD K]) :
    ∃ I : ℤ, δ*I = 1-c*K ∧ (I*a)*G ≡ 1 [ZMOD K] := by
  obtain ⟨I,hI⟩ := ((hk.mul_left c).trans hc).dvd
  refine ⟨I,hI.symm,?_⟩
  rw [mul_assoc]
  exact (ha.mul_left I).trans (Int.modEq_iff_dvd.mpr ⟨c,by linear_combination hI⟩)

theorem product_unit {A j x : ℤ} (h₂ : 2 ∣ j) (hx : x ≡ 2 [ZMOD 4]) :
    IsCoprime (T A j) (D A x) := by
  obtain ⟨k,hk⟩ := h₂
  obtain ⟨u,hu⟩ := hx.symm.dvd
  rw [show x=2*(2*u+1) by omega]
  exact lower_D_unit A j 2 k ⟨u,rfl⟩ hk

theorem product_read {A : ℕ} (ha : 1 < A) {j F n x y k : ℤ}
    (hj : j ≠ 0) (h₂ : 2 ∣ j) (hn : n ≡ x [ZMOD 4*j])
    (hx : x ≡ 1 [ZMOD 4]) (hy : y ≡ 1 [ZMOD 4]) (hk : k ≡ 1 [ZMOD 4])
    (hf : F ≡ T A (2*y) [ZMOD T A j]) :
    T F n ≡ T A (2*k) [ZMOD T A j] ↔ 2*j ∣ x*y-k := by
  have h := (base_congr hf n).1
  rw [← (composition A (2*y) n).1] at h
  have hm := (at_period A j (hn.mul_left (2*y))).1
  rw [show 2*y*x=2*(x*y) by ring] at hm
  have hc := h.trans hm
  have hplus : x*y+k ≡ 2 [ZMOD 4] := by simpa using (hx.mul hy).add hk
  have hunit : IsCoprime (T A j) (2*delta A*D A (x*y+k)) :=
    ((even_T_two A j h₂).mul_right (T_delta_coprime A j)).mul_right (product_unit h₂ hplus)
  have hd := T_difference A (x*y+k) (x*y-k)
  rw [show x*y+k+(x*y-k)=2*(x*y) by ring,show x*y+k-(x*y-k)=2*k by ring] at hd
  refine Iff.trans (show _ ↔ T A (2*(x*y)) ≡ T A (2*k) [ZMOD T A j] from
    ⟨fun h' => hc.symm.trans h',fun h' => hc.trans h'⟩) ?_
  rw [Int.modEq_comm,Int.modEq_iff_dvd,hd,hunit.dvd_mul_left_iff,D_mod_T ha hj]

end Hqq17.Lucas

namespace Hqq17.Window

open Finset Lucas

/-- The factor G at a mixed support is a fixed multiple b of the
measurement factor. A single inverse thus suffices for both. -/
def programmed (A b J E : ℤ) :=
  J*(1-A+2*delta A*(b*J*E)^2)

def boosted (K Y : ℤ) := Y + K*(Y^2+1)

theorem boosted_pos {K : ℤ} (hk : 0 < K) (Y : ℤ) : 0 < boosted K Y := by
  have h : 1 ≤ K := hk
  have hb : 0 < Y^2+Y+1 := by nlinarith [sq_nonneg (2*Y+1)]
  unfold boosted
  nlinarith [mul_le_mul_of_nonneg_right h (show 0 ≤ Y^2+1 by nlinarith)]

theorem program_spec {A K b J G E Y d : ℤ}
    (hJ : J*(b*G) ≡ 1 [ZMOD K]) (he : E ≡ G*d [ZMOD K])
    (hy : Y = programmed A b J E) :
    A+b*G*boosted K Y ≡ 1+2*delta A*d^2 [ZMOD K] := by
  have hv : b*J*E ≡ d [ZMOD K] := by
    refine (he.mul_left (b*J)).trans ?_
    rw [show b*J*(G*d) = J*(b*G)*d by ring]
    simpa only [one_mul] using hJ.mul_right d
  have hb : boosted K Y ≡ Y [ZMOD K] :=
    Int.modEq_iff_dvd.mpr ⟨-(Y^2+1),by unfold boosted;ring⟩
  refine ((hb.mul_left (b*G)).add_left A).trans ?_
  rw [hy,programmed,show b*G*(J*(1-A+2*delta A*(b*J*E)^2)) =
      J*(b*G)*(1-A+2*delta A*(b*J*E)^2) by ring]
  refine ((hJ.mul (((hv.pow 2).mul_left (2*delta A)).add_left (1-A))).add_left A).trans ?_
  exact Int.modEq_iff_dvd.mpr ⟨0,by ring⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def trace (A B b : ℤ) (m G Y : ι → ℤ) :=
  A+B*(∏ i, m i)+∑ i, b*G i*boosted (m i) (Y i)

theorem trace_spec (A B b E : ℤ) (m G Y : ι → ℤ) (i : ι) (J r : ℤ)
    (h : ∀ j, i ≠ j → m i ∣ G j) (hj : J*(b*G i) ≡ 1 [ZMOD m i])
    (he : E ≡ G i*D A r [ZMOD m i]) (hy : Y i = programmed A b J E) :
    trace A B b m G Y ≡ T A (2*r) [ZMOD m i] := by
  let t (j : ι) := b*G j*boosted (m j) (Y j)
  have ht : m i ∣ ∑ j ∈ univ.erase i, t j := by
    apply dvd_sum
    intro j h'
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h j (mem_erase.mp h').1.symm) _) _
  have hm : m i ∣ B*(∏ j, m j) := dvd_mul_of_dvd_right (dvd_prod_of_mem m (mem_univ i)) _
  have hh := (hm.modEq_zero_int.add_left A).add (ht.modEq_zero_int.add_left (t i))
  change A+B*(∏ j,m j)+(∑ j, t j) ≡ _ [ZMOD m i]
  rw [← add_sum_erase _ _ (mem_univ i)]
  rw [add_zero,add_zero] at hh
  refine (hh.trans (program_spec hj he hy)).trans ?_
  rw [T_double]
  exact Int.modEq_iff_dvd.mpr ⟨0,by linear_combination 2*pell A r⟩

end Hqq17.Window

/-!
One integral sign constraint and one integral residual coordinate.
The fast base is supplied at the intended measurement for completeness;
in the converse it can be any base satisfying the main congruences.
No size condition is imposed on the fast index.
-/

namespace Hqq17.Window

open Finset Lucas

structure Ledger (n : ℕ) where
  A : ℕ
  L : Fin n → ℕ
  V : Fin n → ℤ
  H : ℤ
  cutoff : ℤ
  b : ℕ

namespace Ledger

variable {n : ℕ} (z : Ledger n)

def N (i : Fin n) : ℤ := T z.A (z.L i)
def B := ∏ i, z.N i
def M := T z.A z.b

def residualValue (X l : ℤ) := X*(∑ i, z.V i*other z.N i)-z.B*l

def measure (r : Fin n → ℤ) := readSum z.N z.V (fun i => D z.A (r i))

def passes (E : ℤ) := 0 ≤ sign (z.A:ℤ) z.H z.cutoff z.B z.M E

theorem positive (ha : 1 < z.A) : 0 < z.B :=
  prod_pos fun i _ => T_pos ha (z.L i)

theorem real_sign (E : ℤ) :
    z.passes E ↔ 0 ≤ sign (z.A:ℝ) z.H z.cutoff z.B z.M (E:ℝ) := by
  unfold passes sign
  constructor <;> intro h <;> exact_mod_cast h

theorem evaluation (ha : 1 < z.A) (r : Fin n → ℤ) (k : ℤ) :
    ((z.measure r-z.B*k:ℤ):ℝ)/(z.B:ℝ) =
      (∑ i, (z.V i:ℝ)*D z.A (r i)/T z.A (z.L i))-k :=
  ratio z.N z.V (fun i => D z.A (r i)) (fun i => (T_pos ha (z.L i)).ne') k

theorem forward {s u : ℕ} {c : ℝ} (ha : 1 < z.A)
    (hh : |(z.H:ℝ)| ≤ T z.A s) (hh' : z.cutoff+1 ≤ z.H)
    (hc : 0 ≤ c) (hu : (z.A:ℝ)*(n*c) ≤ T z.A u)
    (hl : ∀ i, u+s+s+z.b ≤ z.L i)
    (hv : ∀ i, |(z.V i:ℝ)| ≤ c)
    {r : Fin n → ℤ} (hr : ∀ i, (r i).natAbs ≤ s)
    {F m : ℤ} (hf : ∀ i, F ≡ (z.A:ℤ) [ZMOD z.N i])
    (hn : ∀ i, m ≡ r i [ZMOD 4*z.L i]) :
    ∃ l : ℤ, z.residualValue (D F m) l = z.measure r ∧ z.passes (z.measure r) := by
  obtain ⟨l,he⟩ := residual z.N z.V (fun i => D z.A (r i)) (D F m)
    (fun i => Fold.read (Or.inl (hn i)) (hf i))
  refine ⟨l,he,(z.real_sign _).mpr ?_⟩
  apply sign_lower (by exact_mod_cast z.positive ha) (by exact_mod_cast hh')
  have h := z.evaluation ha r 0
  rw [mul_zero,sub_zero,Int.cast_zero,sub_zero] at h
  rw [h]
  exact inner_box z.L r z.V ha hc hh hu hl hr hv

theorem reverse {u w : ℕ} {c : ℝ}
    (ha : 1 < z.A) (ha₂ : (z.A:ℤ) ≡ 1 [ZMOD 2])
    (hc : 0 ≤ c) (hu : 4*(1+n*c) ≤ (T z.A u:ℝ))
    (hb : w+u*(2*n+2) ≤ z.b) (hL : ∀ i, z.b ≤ z.L i)
    (hl : ∀ i, 0 < z.L i)
    (hv : ∀ i, |(z.V i:ℝ)| ≤ c)
    (hd : ∀ i, ∃ a : ℤ, z.V i = 2^i.val*(2*a+1))
    (hcut : 1 ≤ z.cutoff)
    {F m l : ℤ} (hf : ∀ i, F ≡ (z.A:ℤ) [ZMOD z.N i]) (hm : Odd m)
    (hs : z.passes (z.residualValue (D F m) l)) :
    z.cutoff ≤ z.H ∧ ∃ r : Fin n → ℤ,
      z.residualValue (D F m) l = z.measure r ∧
      ∀ i, Odd (r i) ∧ Fold m (z.L i) (r i) ∧ (r i).natAbs+w ≤ z.L i := by
  choose r hsize ho hr using fun i => centered (by exact_mod_cast hl i : 0 < (z.L i:ℤ)) hm
  obtain ⟨l₀,he⟩ := residual z.N z.V (fun i => D z.A (r i)) (D F m)
    (fun i => (hr i).read (hf i))
  change z.residualValue (D F m) l₀ = z.measure r at he
  have he' : z.residualValue (D F m) l = z.measure r - z.B*(l-l₀) := by
    rw [← he]
    unfold residualValue
    ring
  let ω := Real.sqrt ((z.A:ℝ)^2-1)
  have h₁ : 1 < (z.A:ℝ) := by exact_mod_cast ha
  have hw₀ : 0 ≤ ω := Real.sqrt_nonneg _
  have hw : ω^2 = (z.A:ℝ)^2-1 := Real.sq_sqrt (by nlinarith)
  have hwa : ω ≤ z.A := by nlinarith
  have hp : 0 < (z.B:ℝ) := by exact_mod_cast z.positive ha
  have ht : 0 ≤ (z.M:ℝ) := zero_le_one.trans (T_one_le ha _)
  obtain ⟨hh,hk⟩ := sign_upper hw₀ hwa hp ht (by exact_mod_cast hcut) ((z.real_sign _).mp hs)
  rw [he',z.evaluation ha] at hk
  have hsize' (i : Fin n) : (r i).natAbs ≤ z.L i := by
    have h := hsize i
    rw [Int.abs_eq_natAbs] at h
    exact_mod_cast h
  obtain ⟨h₀,hb'⟩ := signed_box z.L r z.V ha ha₂ hw hw₀ hc hu hb hL hsize' hv hd hk
  exact ⟨by exact_mod_cast hh,r,by rw [he',h₀,mul_zero,sub_zero],
    fun i => ⟨ho i,hr i,hb' i⟩⟩

end Ledger
end Hqq17.Window

end

-- Rational.Integer.Ports
section

/-!
Fast-ordinate tests and simultaneous lifting, Sun--Xie, Hexagon
2612.00568v1, §§4--6. Every local solution class is stated for signed
indices. The other synchronized periods need to be units modulo the
support; no such condition is used on a port's own parent.
-/

namespace Hqq17.Lucas

/-- Double f+1 times starting with the fast ordinate. -/
def phi (A X : ℤ) : ℕ → ℤ
  | 0 => 1+2*delta A*X^2
  | f+1 => 2*(phi A X f)^2-1

theorem phi_spec (A n : ℤ) (f : ℕ) :
    phi A (D A n) f = T A (2*2^f*n) := by
  induction f with
  | zero =>
    simp only [phi,pow_zero,mul_one,T_double]
    linear_combination -2*pell A n
  | succ f ih =>
    rw [phi,ih,show 2*2^(f+1)*n=2*(2*2^f*n) by ring,T_double]

theorem phi_congr {F A m : ℤ} (ha : F ≡ A [ZMOD m]) (n : ℤ) (f : ℕ) :
    phi A (D F n) f ≡ T A (2*2^f*n) [ZMOD m] := by
  rw [← phi_spec]
  induction f with
  | zero => exact (((base_congr ha n).2.pow 2).mul_left _).add_left _
  | succ f ih => exact ((ih.pow 2).mul_left _).sub_right _

/-- A base congruence at the squared support permits using only the
polynomial fast read X in the given test. -/
structure Port where
  source : ℤ
  step : ℤ
  support : ℤ
  cond : Prop
  test : ℤ → Prop

def Port.localClass (p : Port) : Prop :=
  ∃ L r : ℤ, L ∣ p.support ∧ ∀ z : ℤ,
    p.test (p.source + p.step*z) ↔ p.cond ∧ z ≡ r [ZMOD L]

def ordinaryPort (F A τ e u v : ℤ) : Port :=
  ⟨e,2*τ,D A τ,e ∣ v,fun n =>
    D A τ^2 ∣ phi A (D F n) 0-T A (2*e)-D A τ*(D A (u+v)-D A (u-v))⟩

theorem ordinaryPort_exact {A : ℕ} (hA : 1 < A) {F τ e : ℤ}
    (hτ : Odd τ) (he : Odd e) (hd : e ∣ τ) (hc : IsCoprime τ (delta A))
    (hF : F ≡ A [ZMOD D A τ^2]) (u v : ℤ) :
    (ordinaryPort F A τ e u v).localClass := by
  have hn : D A τ ≠ 0 := D_ne_zero hA (by obtain ⟨i,hi⟩ := hτ; omega)
  obtain ⟨L,hL⟩ := (D_dvd hA _ _).mpr hd
  obtain ⟨r,hr⟩ := ordinary_reader hA hτ he hc hL hn u v
  refine ⟨L,r,⟨_,hL.trans (mul_comm _ _)⟩,fun z => ?_⟩
  have h := phi_congr hF (e+2*τ*z) 0
  rw [pow_zero,mul_one] at h
  exact (((h.sub_right _).sub_right _).dvd_iff).trans (hr z)

def purePort (F A s g y : ℤ) (f : ℕ) : Port :=
  let r : ℤ := 2^f
  let C := 2*r
  let K := T A (r*s)
  ⟨g,4*(r*s),K,g ∣ y,fun n =>
    K^2 ∣ phi A (D F n) f-T A (C*g)-K*D A (C*y)⟩

theorem purePort_exact {A : ℕ} (hA : 1 < A) {F s g : ℤ} (hs : Odd s) (hg : Odd g)
    (hgs : g ∣ s) {f : ℕ} (hf : 0 < f) (hF : F ≡ A [ZMOD T A (2^f*s)^2]) (y : ℤ) :
    (purePort F A s g y f).localClass := by
  obtain ⟨L,r,hL,hr⟩ := normalization hA hs hg hgs hf y
  refine ⟨L,r,⟨_,hL.trans (mul_comm _ _)⟩,fun z => ?_⟩
  have h := phi_congr hF (g+4*(2^f*s)*z) f
  exact (((h.sub_right _).sub_right _).dvd_iff).trans (hr z)

variable {ι : Type} [Fintype ι]

theorem simultaneous_mod (m a : ι → ℤ)
    (hc : Pairwise (fun i j => IsCoprime (m i) (m j))) :
    ∃ z : ℤ, ∀ i, z ≡ a i [ZMOD m i] := by
  classical
  let P (i : ι) := ∏ j ∈ Finset.univ.erase i, m j
  have hu (i : ι) : IsCoprime (m i) (P i) :=
    IsCoprime.prod_right fun j hj => hc (Finset.mem_erase.mp hj).1.symm
  have hw (i : ι) : ∃ c, P i*c ≡ a i [ZMOD m i] := by
    obtain ⟨r,s,hrs⟩ := hu i
    exact ⟨s*a i,Int.modEq_iff_dvd.mpr ⟨r*a i,by linear_combination -a i*hrs⟩⟩
  choose c hv using hw
  refine ⟨∑ i, P i*c i,fun i => ?_⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h₀ : m i ∣ ∑ j ∈ Finset.univ.erase i, P j*c j := by
    apply Finset.dvd_sum
    intro j hj
    exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem m
      (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1.symm, Finset.mem_univ _⟩)) _
  simpa only [add_zero] using (hv i).add h₀.modEq_zero_int

/-- The periodic extension of a fixed oriented row class n₀ mod P. -/
def Port.sync (p : Port) (n₀ P : ℤ) : Prop :=
  ∃ a b : ℤ, n₀ = p.source+p.step*a ∧ P = p.step*b ∧ IsCoprime p.support b

theorem Port.extension {p : Port} (hp : p.localClass) {n₀ P : ℤ} (hs : p.sync n₀ P) :
    ∃ c : ℤ, ∀ z : ℤ, z ≡ c [ZMOD p.support] → (p.test (n₀+P*z) ↔ p.cond) := by
  obtain ⟨L,r,hl,hr⟩ := hp
  obtain ⟨a,b,rfl,rfl,hb⟩ := hs
  obtain ⟨c,hc⟩ := Hqq17.Lifting.linear_class hb (r-a)
  refine ⟨c,fun z hz => ?_⟩
  have h : a+b*z ≡ r [ZMOD L] := by
    rw [Int.modEq_comm,Int.modEq_iff_dvd,show a+b*z-r=b*z-(r-a) by ring]
    exact hl.trans ((hc z).mpr hz)
  rw [show p.source+p.step*a+p.step*b*z=p.source+p.step*(a+b*z) by ring,
    hr,and_iff_left h]

theorem simultaneous_test (ps : ι → Port) (hp : ∀ i, (ps i).localClass)
    {n₀ P : ℤ} (hs : ∀ i, (ps i).sync n₀ P)
    (hc : Pairwise (fun i j => IsCoprime (ps i).support (ps j).support)) :
    (∃ z : ℤ, ∀ i, (ps i).test (n₀+P*z)) ↔ ∀ i, (ps i).cond := by
  constructor
  · rintro ⟨z,hz⟩ i
    obtain ⟨L,r,_,hr⟩ := hp i
    obtain ⟨a,b,ha,hb,_⟩ := hs i
    have hi := hz i
    rw [ha,hb,show (ps i).source+(ps i).step*a+(ps i).step*b*z =
      (ps i).source+(ps i).step*(a+b*z) by ring,hr] at hi
    exact hi.1
  · intro h
    choose c hh using fun i => Port.extension (hp i) (hs i)
    obtain ⟨z,hz⟩ := simultaneous_mod (fun i => (ps i).support) c hc
    exact ⟨z,fun i => (hh i z (hz i)).mpr (h i)⟩

end Hqq17.Lucas

end

-- Rational.Integer.Template
section

/-!
Polynomial implementation of the two-root certificate. The three signed
coordinates will be the slow input, the fast input, and the quotient of the
window residual. The fourth coordinate is used solely by the terminal test.
-/

namespace Hqq17.Terminal

open MvPolynomial

variable {R S : Type} [CommRing R] [CommRing S]

def pairMap (φ : R →+* S) (p : R × R) : S × S := (φ p.1, φ p.2)

@[simp] theorem map_prod (φ : R →+* S) (f : R) (p q : R × R) :
    pairMap φ (prod f p q) = prod (φ f) (pairMap φ p) (pairMap φ q) := by
  simp [pairMap, prod]

@[simp] theorem map_bound (φ : R →+* S) (f : R) (p : R × R) :
    φ (bound f p) = bound (φ f) (pairMap φ p) := by
  simp [pairMap, bound]

@[simp] theorem map_coeff (φ : R →+* S) (f d : R) (q : R × R) :
    pairMap φ (coeff f d q) = coeff (φ f) (φ d) (pairMap φ q) := by
  simp [pairMap, coeff, weight, bound]

@[simp] theorem map_rhs (φ : R →+* S) (f d : R) (q g : R × R) :
    pairMap φ (rhs f d q g) = rhs (φ f) (φ d) (pairMap φ q) (pairMap φ g) := by
  simp only [rhs, map_prod, map_coeff]

@[simp] theorem map_left (φ : R →+* S) (f d : R) (a p r : R × R) (t : R) :
    pairMap φ (left f d a p r t) =
      left (φ f) (φ d) (pairMap φ a) (pairMap φ p) (pairMap φ r) (φ t) := by
  have h₂ : φ 2 = 2 := by rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]
  simp [left, scale, center, bound, pairMap, h₂]

theorem map_normEquation (φ : R →+* S) (f d : R) (a p q g : R × R) (t : R) :
    φ (normEquation f d a p q g t) =
      normEquation (φ f) (φ d) (pairMap φ a) (pairMap φ p)
        (pairMap φ q) (pairMap φ g) (φ t) := by
  have h₁ (v : R × R) : φ v.1 = (pairMap φ v).1 := rfl
  have h₂ (v : R × R) : φ v.2 = (pairMap φ v).2 := rfl
  simp only [normEquation, map_sub, map_pow, map_mul, h₁, h₂, map_prod, map_left, map_rhs]

/-- All entries are defined before choosing the terminal coordinate. -/
structure Data (A : Type) where
  f : A
  d : A
  sign : A × A
  p : A × A
  q : A × A
  g : A × A

def Data.map (φ : R →+* S) (D : Data R) : Data S :=
  ⟨φ D.f, φ D.d, pairMap φ D.sign, pairMap φ D.p, pairMap φ D.q, pairMap φ D.g⟩

def Data.accepts (D : Data ℤ) : Prop :=
  ∃ y w : ℤ, y ^ 2 = D.f ∧ w ^ 2 = lin D.g y ∧ 0 ≤ lin D.sign y ∧
    D.d ∣ lin D.p y + lin D.q y * w

variable {ι : Type}

def extend : ι ⊕ Fin 3 → ι ⊕ Fin 4 := Sum.map id Fin.castSucc

noncomputable def polynomial (D : Data (MvPolynomial (ι ⊕ Fin 3) ℤ)) :
    MvPolynomial (ι ⊕ Fin 4) ℤ :=
  let D' := D.map (rename extend).toRingHom
  normEquation D'.f D'.d D'.sign D'.p D'.q D'.g (X (Sum.inr 3))

theorem polynomial_spec (D : Data (MvPolynomial (ι ⊕ Fin 3) ℤ))
    (θ : ι → ℤ) (h x l : ℤ)
    (hf : 1 ≤ eval (Sum.elim θ ![h,x,l]) D.f)
    (hd : eval (Sum.elim θ ![h,x,l]) D.d ≠ 0) :
    (∃ t : ℕ, eval (Sum.elim θ ![h,x,l,(t:ℤ)]) (polynomial D) = 0) ↔
    (D.map (eval (Sum.elim θ ![h,x,l]))).accepts := by
  have he (t : ℕ) :
      (Sum.elim θ ![h,x,l,(t:ℤ)]) ∘ extend = Sum.elim θ ![h,x,l] := by
    funext j
    rcases j with j | j
    · rfl
    · fin_cases j <;> rfl
  have ht (t : ℕ) : ![h,x,l,(t:ℤ)] 3 = (t : ℤ) := rfl
  simp only [polynomial, Data.map, map_normEquation, pairMap, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, eval_rename, he, eval_X, Sum.elim_inr, ht]
  exact norm_nat_iff hf hd _ _ _ _

end Hqq17.Terminal

end

-- Rational.Integer.Pack
section

/-!
Combine all pairwise coprime modulus tests into one terminal polynomial.
The moduli live in the slow quadratic algebra. First pack the congruences
on the chosen branch, then clear the resulting denominator once. This
allows the conjugate moduli to have common prime divisors.
-/

namespace Hqq17.Terminal

open MvPolynomial

theorem combine_dvd {ι : Type} [Fintype ι] [DecidableEq ι] (d v : ι → ℤ)
    (hc : Pairwise (fun i j => IsCoprime (d i) (d j))) :
    (∏ i, d i) ∣ ∑ i, (∏ j ∈ Finset.univ.erase i, d j) * v i ↔ ∀ i, d i ∣ v i := by
  let a (i : ι) := ∏ j ∈ Finset.univ.erase i, d j
  have he (i : ι) : a i * d i = ∏ j, d j :=
    Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  constructor
  · intro h i
    have hi : d i ∣ ∑ j, a j * v j :=
      dvd_trans (by rw [← he i]; exact dvd_mul_left _ _) h
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hi
    have ht : d i ∣ ∑ j ∈ Finset.univ.erase i, a j * v j := by
      apply Finset.dvd_sum
      intro j hj
      apply dvd_mul_of_dvd_left
      exact Finset.dvd_prod_of_mem d
        (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1.symm, Finset.mem_univ _⟩)
    have hu : IsCoprime (d i) (a i) :=
      IsCoprime.prod_right fun j hj => hc (Finset.mem_erase.mp hj).1.symm
    exact hu.dvd_of_dvd_mul_left ((dvd_add_left ht).mp hi)
  · intro h
    apply Finset.dvd_sum
    intro i _
    rw [← he i]
    exact mul_dvd_mul_left _ (h i)

variable {R : Type} [CommRing R]

def tripleSum (f : R) : List ((R × R) × (R × R) × (R × R)) →
    (R × R) × (R × R) × (R × R)
  | [] => ((1,0),(0,0),(0,0))
  | (d,p,q) :: l =>
    let (d',p',q') := tripleSum f l
    (prod f d d', prod f d p' + prod f d' p, prod f d q' + prod f d' q)

abbrev Test (A : Type) := (A × A) × (A × A) × (A × A)

def project (y w : R) (u : Test R) :=
  (lin u.1 y, lin u.2.1 y + lin u.2.2 y * w)

def valid (y w : ℤ) (u : Test ℤ) : Prop :=
  (project y w u).1 ∣ (project y w u).2

/-- Coprimality applies only to integral trajectories. -/
def separated (y : ℤ) (l : List (Test ℤ)) :=
  l.Pairwise (fun u v => IsCoprime (lin u.1 y) (lin v.1 y))

theorem lin_add (a b : R × R) (y : R) :
    lin (a+b) y = lin a y + lin b y := by
  simp only [lin, Prod.fst_add, Prod.snd_add]
  ring

theorem project_cons {y f : R} (hy : y^2 = f) (w : R) (u : Test R) (l : List (Test R)) :
    let t := project y w (tripleSum f l)
    let b := project y w u
    project y w (tripleSum f (u :: l)) = (b.1*t.1, b.1*t.2 + t.1*b.2) := by
  rcases u with ⟨d,p,q⟩
  simp only [project, tripleSum, lin_add, lin_prod hy]
  congr 1
  ring

theorem combined_iff {y f : ℤ} (hy : y^2 = f) (w : ℤ) (l : List (Test ℤ))
    (hc : separated y l) :
    valid y w (tripleSum f l) ↔ ∀ u ∈ l, valid y w u := by
  have aux (v : ℤ) (s : List (Test ℤ)) (hs : ∀ u ∈ s, IsCoprime v (lin u.1 y)) :
      IsCoprime v (project y w (tripleSum f s)).1 := by
    induction s with
    | nil => simp [project, tripleSum, lin, isCoprime_one_right]
    | cons u s ih =>
      rw [project_cons hy]
      exact (hs u (.head _)).mul_right (ih fun a ha => hs a (.tail _ ha))
  induction l with
  | nil => simp [valid, project, tripleSum, lin]
  | cons u l ih =>
    obtain ⟨hh,ht⟩ := List.pairwise_cons.mp hc
    have hp := aux (lin u.1 y) l hh
    rw [List.forall_mem_cons]
    refine Iff.trans ?_ (and_congr Iff.rfl (ih ht))
    unfold valid
    rw [project_cons hy]
    let d := (project y w u).1
    let p := (project y w u).2
    let e := (project y w (tripleSum f l)).1
    let q := (project y w (tripleSum f l)).2
    change d*e ∣ d*q+e*p ↔ d ∣ p ∧ e ∣ q
    change IsCoprime d e at hp
    constructor
    · intro h
      have hx := dvd_of_mul_right_dvd h
      have hz := dvd_of_mul_left_dvd h
      exact ⟨hp.dvd_of_dvd_mul_left ((dvd_add_right (dvd_mul_right d q)).mp hx),
        hp.symm.dvd_of_dvd_mul_left ((dvd_add_left (dvd_mul_right e p)).mp hz)⟩
    · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
      exact ⟨b+a, by rw [ha,hb]; ring⟩

def pack (f : R) (a g : R × R) (tests : List (Test R)) : Data R :=
  let (d,p,q) := tripleSum f tests
  let dc := (d.1, -d.2)
  ⟨f, d.1 ^ 2 - f * d.2 ^ 2, a, prod f dc p, prod f dc q, g⟩

theorem pack_spec (f : ℤ) (a g : ℤ × ℤ) (tests : List (Test ℤ))
    (hd : (pack f a g tests).d ≠ 0)
    (hc : ∀ y : ℤ, y^2 = f → separated y tests) :
    (pack f a g tests).accepts ↔
    ∃ y w : ℤ, y^2 = f ∧ w^2 = lin g y ∧ 0 ≤ lin a y ∧ ∀ u ∈ tests, valid y w u := by
  let d := (tripleSum f tests).1
  let p := (tripleSum f tests).2.1
  let q := (tripleSum f tests).2.2
  refine exists_congr fun y => exists_congr fun w => and_congr_right fun hy => ?_
  change y^2 = f at hy
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  have hne : lin d (-y) ≠ 0 := by
    have hh : (pack f a g tests).d = lin d (-y) * lin d y := by
      change d.1 ^ 2 - f * d.2 ^ 2 = _
      unfold lin
      rw [← hy]
      ring
    exact left_ne_zero_of_mul (hh ▸ hd)
  rw [← combined_iff hy w tests (hc y hy)]
  exact (clear_dvd hy d p q w hne).symm

variable {S : Type} [CommRing S]

def testMap (φ : R →+* S) (u : Test R) : Test S :=
  (pairMap φ u.1, pairMap φ u.2.1, pairMap φ u.2.2)

theorem map_tripleSum (φ : R →+* S) (f : R) (l : List (Test R)) :
    testMap φ (tripleSum f l) = tripleSum (φ f) (l.map (testMap φ)) := by
  have h (a b : R × R) : pairMap φ (a+b) = pairMap φ a + pairMap φ b := by
    simp [pairMap]
  induction l with
  | nil => simp [testMap, tripleSum, pairMap]
  | cons u l ih =>
    rcases u with ⟨d,p,q⟩
    simp only [List.map_cons, tripleSum, ← ih, testMap, h, map_prod]

theorem map_pack (φ : R →+* S) (f : R) (a g : R × R) (l : List (Test R)) :
    (pack f a g l).map φ = pack (φ f) (pairMap φ a) (pairMap φ g) (l.map (testMap φ)) := by
  have h (d : R × R) : pairMap φ (d.1,-d.2) = ((pairMap φ d).1, -(pairMap φ d).2) :=
    Prod.ext rfl (map_neg φ _)
  simp only [Data.map, pack, ← map_tripleSum φ f l, testMap, map_prod, h, map_sub,
    map_pow, map_mul]
  rfl

end Hqq17.Terminal

end

-- Rational.Integer.Synchronization
section

/-!
Synchronization of parents and the single fast index. The oriented
rows determine one class modulo Q times the product of the parents.
Local windings then live on the quotient periods. This is the reason
that a support need only be coprime to the *other* parents.
-/

namespace Hqq17.Window

open Lucas Finset

variable {ι : Type} [Fintype ι]

theorem base_class (τ d r : ι → ℤ) (Q : ℤ)
    (hc : Pairwise (fun i j => IsCoprime (τ i) (τ j)))
    (hq : ∀ i, IsCoprime (τ i) Q) (hd : ∀ i, d i ∣ Q)
    (hr : ∀ i, r i ≡ 1 [ZMOD d i]) :
    ∃ n₀ : ℤ, n₀ ≡ 1 [ZMOD Q] ∧ ∀ i, n₀ ≡ r i [ZMOD d i*τ i] := by
  choose a ha using fun i => Lifting.linear_class (hq i) (r i-1)
  obtain ⟨k,hk⟩ := simultaneous_mod τ a hc
  refine ⟨1+Q*k,Int.modEq_iff_dvd.mpr ⟨-k,by ring⟩,fun i => ?_⟩
  rw [Int.modEq_comm,Int.modEq_iff_dvd,show 1+Q*k-r i = Q*k-(r i-1) by ring]
  exact ((hq i).of_isCoprime_of_dvd_right (hd i)).symm.mul_dvd
    (dvd_sub (dvd_mul_of_dvd_left (hd i) _) (hr i).symm.dvd) ((ha i k).mpr (hk i))

def Period (Q : ℤ) (τ : ι → ℤ) := Q*∏ i, τ i

theorem row_period {τ d r : ι → ℤ} {Q n₀ : ℤ}
    (hd : ∀ i, d i ∣ Q) (hb : ∀ i, n₀ ≡ r i [ZMOD d i*τ i]) (z : ℤ) (i : ι) :
    n₀+Period Q τ*z ≡ r i [ZMOD d i*τ i] := by
  have hh : d i*τ i ∣ Period Q τ*z :=
    dvd_mul_of_dvd_left (mul_dvd_mul (hd i) (dvd_prod_of_mem τ (mem_univ i))) z
  simpa only [add_zero] using (hb i).add hh.modEq_zero_int

/-- All facts here concern just the parent of the port, the step at
that parent and the support. The predicate of the gate is unrestricted. -/
def Attached (p : Port) (i : ι) (Q : ℤ) (τ d r : ι → ℤ) : Prop :=
  p.source = r i ∧ (∃ k, k ∣ d i ∧ p.step = k*τ i) ∧
  IsCoprime p.support Q ∧ ∀ j, i ≠ j → IsCoprime p.support (τ j)

theorem attached_sync {p : Port} {i : ι} {Q n₀ : ℤ} {τ d r : ι → ℤ}
    (hp : Attached p i Q τ d r)
    (hd : d i ∣ Q) (hb : n₀ ≡ r i [ZMOD d i*τ i]) :
    p.sync n₀ (Period Q τ) := by
  classical
  obtain ⟨hs,⟨k,hk,hstep⟩,hq,hc⟩ := hp
  have hq' := hk.trans hd
  obtain ⟨b,hb'⟩ := hq'
  obtain ⟨a,ha⟩ := (hb.of_dvd (mul_dvd_mul_right hk (τ i))).symm.dvd
  have hu : IsCoprime p.support b := hq.of_isCoprime_of_dvd_right
    ⟨k,hb'.trans (mul_comm _ _)⟩
  refine ⟨a,b*other τ i,?_,?_,hu.mul_right (IsCoprime.prod_right
    fun _ hj => hc _ (mem_erase.mp hj).1.symm)⟩
  · rw [hs,hstep]
    linarith
  · rw [Period,hstep,hb',← prod_other τ i]
    ring

variable {β : Type} [Fintype β]

theorem synchronize (τ d r : ι → ℤ) (Q : ℤ) (ps : β → Port) (parent : β → ι)
    (hc : Pairwise (fun i j => IsCoprime (τ i) (τ j)))
    (hq : ∀ i, IsCoprime (τ i) Q) (hd : ∀ i, d i ∣ Q)
    (hr : ∀ i, r i ≡ 1 [ZMOD d i])
    (hp : ∀ j, (ps j).localClass) (ha : ∀ j, Attached (ps j) (parent j) Q τ d r)
    (hu : Pairwise (fun i j => IsCoprime (ps i).support (ps j).support)) :
    (∃ m : ℤ, m ≡ 1 [ZMOD Q] ∧ (∀ i, m ≡ r i [ZMOD d i*τ i]) ∧
      ∀ j, (ps j).test m) ↔ ∀ j, (ps j).cond := by
  constructor
  · rintro ⟨m,_,hm,ht⟩ j
    obtain ⟨hs,⟨k,hk,he⟩,_⟩ := ha j
    obtain ⟨a,ha'⟩ := ((hm (parent j)).of_dvd (mul_dvd_mul_right hk _)).symm.dvd
    have hh : m = (ps j).source + (ps j).step*a := by rw [hs,he]; linarith
    obtain ⟨_,_,_,hlocal⟩ := hp j
    have ht' := ht j
    rw [hh,hlocal] at ht'
    exact ht'.1
  · intro h
    obtain ⟨n₀,h₀,hb⟩ := base_class τ d r Q hc hq hd hr
    obtain ⟨z,hz⟩ := (simultaneous_test ps hp
      (fun j => attached_sync (ha j) (hd _) (hb _)) hu).mpr h
    have hq' : Q ∣ Period Q τ*z := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    exact ⟨_,by simpa only [add_zero] using h₀.add hq'.modEq_zero_int,
      row_period hd hb z,hz⟩

/-- A complete oriented small row vector produces the two integer inputs
x,l and the signed root W. F is the base evaluated at the predicted
measurement. Its value is known before choosing the fast index. -/
theorem fast_complete {n : ℕ} (z : Ledger n) (τ d r : Fin n → ℤ) (Q : ℤ)
    (ps : β → Port) (parent : β → Fin n)
    (hc : Pairwise (fun i j => IsCoprime (τ i) (τ j)))
    (hq : ∀ i, IsCoprime (τ i) Q) (hd : ∀ i, d i ∣ Q)
    (hr : ∀ i, r i ≡ 1 [ZMOD d i])
    (hp : ∀ j, (ps j).localClass) (ha : ∀ j, Attached (ps j) (parent j) Q τ d r)
    (hu : Pairwise (fun i j => IsCoprime (ps i).support (ps j).support))
    (hlen : ∀ i, d i*τ i = 4*z.L i) {s u : ℕ} {c : ℝ}
    (hA : 1 < z.A) (hh : |(z.H:ℝ)| ≤ T z.A s) (hh' : z.cutoff+1 ≤ z.H)
    (hc' : 0 ≤ c) (hu' : (z.A:ℝ)*(n*c) ≤ T z.A u)
    (hl : ∀ i, u+s+s+z.b ≤ z.L i)
    (hv : ∀ i, |(z.V i:ℝ)| ≤ c) (hr' : ∀ i, (r i).natAbs ≤ s)
    {F : ℤ} (hf : ∀ i, F ≡ (z.A:ℤ) [ZMOD z.N i])
    (hfQ : F ≡ 1 [ZMOD Q]) (hf₃ : F ≡ 1 [ZMOD 3])
    (ht : ∀ j, (ps j).cond) :
    ∃ x l W m : ℤ, W^2 = 1+delta F*(1+Q*x)^2 ∧ W ≡ 1 [ZMOD 3] ∧
      D F m = 1+Q*x ∧ T F m = W ∧
      z.residualValue (1+Q*x) l = z.measure r ∧ z.passes (z.measure r) ∧
      (∀ i, m ≡ r i [ZMOD 4*z.L i]) ∧ ∀ j, (ps j).test m := by
  obtain ⟨m,hm,hm',h⟩ := (synchronize τ d r Q ps parent hc hq hd hr hp ha hu).mpr ht
  have hrow (i : Fin n) : m ≡ r i [ZMOD 4*z.L i] := by rw [← hlen]; exact hm' i
  obtain ⟨l,hl₁,hl₂⟩ := z.forward hA hh hh' hc' hu' hl hv hr' hf hrow
  obtain ⟨x,hx⟩ := ((index_mod hfQ m).2.trans hm).symm.dvd
  have hx' : D F m = 1+Q*x := by linarith
  refine ⟨x,l,T F m,m,?_,(index_mod hf₃ m).1,hx',rfl,?_,hl₂,hrow,h⟩
  · rw [← hx']
    linarith [pell F m]
  · rw [← hx']
    exact hl₁

end Hqq17.Window

/-!
Uniform growth calculus for the measurement coefficients. The slope
is independent of additive constants, including the main depth. Thus
the slope can be fixed before enlarging that depth. The final additive
constant is absorbed by the lower cutoff on s.
-/

namespace Hqq17.Window

open Finset Lucas

def Growth (A d : ℕ) (v : ℕ → ℤ) : Prop :=
  ∃ b : ℕ, ∀ s : ℕ, |v s| ≤ T A (↑(d*s+b:ℕ))

namespace Growth

variable {A d e : ℕ} {v w : ℕ → ℤ}

theorem monotone (ha : 1 < A) {i j : ℕ} (h : i ≤ j) : T A i ≤ T A j := by
  exact_mod_cast (T_mono ha).monotone h

theorem super (ha : 1 < A) (i j : ℕ) : T A i*T A j ≤ T A (↑(i+j:ℕ)) := by
  exact_mod_cast T_super ha i j

theorem dominates (ha : 1 < A) (i : ℕ) : (i:ℤ) ≤ T A i := by
  apply le_trans _ (D_lt_T ha i).le
  rw [(nat_pair ha i).2]
  exact_mod_cast Pell.yn_ge_n ha i

theorem constant (ha : 1 < A) (a : ℤ) : Growth A 0 (fun _ => a) := by
  refine ⟨a.natAbs,fun s => ?_⟩
  simpa only [zero_mul,zero_add,Int.natCast_natAbs] using (dominates ha a.natAbs)

theorem weaken (hv : Growth A d v) (ha : 1 < A) (h : d ≤ e) : Growth A e v := by
  obtain ⟨b,hb⟩ := hv
  exact ⟨b,fun s => (hb s).trans (monotone ha (Nat.add_le_add_right (Nat.mul_le_mul_right s h) b))⟩

theorem add (hv : Growth A d v) (hw : Growth A d w) (ha : 1 < A) :
    Growth A d (fun s => v s+w s) := by
  obtain ⟨b,hb⟩ := hv
  obtain ⟨c,hc⟩ := hw
  refine ⟨max b c + 1,fun s => ?_⟩
  let j := d*s+max b c
  have h₁ : |v s| ≤ T A j := (hb s).trans (monotone ha (by unfold j; omega))
  have h₂ : |w s| ≤ T A j := (hc s).trans (monotone ha (by unfold j; omega))
  have h₃ := super ha j 1
  rw [Nat.cast_one,T_one] at h₃
  rw [← Nat.add_assoc]
  exact (abs_add_le _ _).trans (le_trans (by
    nlinarith [T_pos ha j,show (2:ℤ) ≤ A by omega]) h₃)

theorem mul (hv : Growth A d v) (hw : Growth A e w) (ha : 1 < A) :
    Growth A (d+e) (fun s => v s*w s) := by
  obtain ⟨b,hb⟩ := hv
  obtain ⟨c,hc⟩ := hw
  refine ⟨b+c,fun s => ?_⟩
  rw [abs_mul,show (d+e)*s+(b+c) = d*s+b+(e*s+c) by ring]
  exact (mul_le_mul (hb s) (hc s) (abs_nonneg _) (T_pos ha _).le).trans (super ha _ _)

theorem left (hv : Growth A d v) (ha : 1 < A) (a : ℤ) :
    Growth A d (fun s => a*v s) := by
  simpa only [zero_add] using (constant ha a).mul hv ha

theorem right (hv : Growth A d v) (ha : 1 < A) (a : ℤ) :
    Growth A d (fun s => v s*a) := by
  simpa only [add_zero] using hv.mul (constant ha a) ha

theorem affine (ha : 1 < A) (a b : ℤ) :
    Growth A a.natAbs (fun s => T A (a*s+b)) ∧
    Growth A a.natAbs (fun s => D A (a*s+b)) := by
  have h (s : ℕ) : (a*s+b).natAbs ≤ a.natAbs*s+b.natAbs := by
    simpa [Int.natAbs_mul] using Int.natAbs_add_le (a*s) b
  have hT (x : ℤ) : T A x = T A x.natAbs := by
    rw [Int.natCast_natAbs]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx,T_neg]
  refine ⟨⟨b.natAbs,fun s => ?_⟩,⟨b.natAbs,fun s => ?_⟩⟩
  · rw [abs_of_pos (T_pos ha _),hT]
    exact monotone ha (h s)
  · have h₀ : 0 ≤ D A (↑(a*s+b).natAbs) := by
      rw [(nat_pair ha _).2]
      exact Int.natCast_nonneg _
    rw [D_abs,abs_of_nonneg h₀]
    exact (D_lt_T ha _).le.trans (monotone ha (h s))

theorem mask_representatives (ha : 1 < A) (a b u z : ℤ) :
    Growth A (a.natAbs+a.natAbs) (fun s => maskT A (a*s+b) u z) ∧
    Growth A (a.natAbs+a.natAbs) (fun s => maskD A (a*s+b) u z) := by
  obtain ⟨ht,hd⟩ := affine ha a b
  have hx := ht.mul hd ha
  have h₀ := (constant ha (T A u)).weaken ha (Nat.zero_le (a.natAbs+a.natAbs))
  constructor
  · simpa only [maskT,sub_eq_add_neg,mul_assoc,neg_mul] using
      h₀.add (hx.left ha (-(4*z*delta A*D A u))) ha
  · simpa only [maskD,mul_assoc] using h₀.add (hx.left ha (4*z*delta A*D A u)) ha

variable {α : Type}

theorem sum (ha : 1 < A) (I : Finset α) (f : α → ℕ → ℤ)
    (h : ∀ i ∈ I, Growth A d (f i)) : Growth A d (fun s => ∑ i ∈ I, f i s) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simpa using (constant ha 0).weaken ha (Nat.zero_le d)
  | @insert i I hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add
      (ih (fun j hj => h j (mem_insert_of_mem hj))) ha

theorem prod (ha : 1 < A) (I : Finset α) (f : α → ℕ → ℤ)
    (h : ∀ i ∈ I, Growth A d (f i)) :
    Growth A (I.card*d) (fun s => ∏ i ∈ I, f i s) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using constant ha 1
  | @insert i I hi ih =>
    rw [card_insert_of_notMem hi,Nat.succ_mul,add_comm]
    simp only [prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul
      (ih (fun j hj => h j (mem_insert_of_mem hj))) ha

theorem weights {β : Type} [Fintype β] [DecidableEq β] (ha : 1 < A)
    (m : ℕ → β → ℤ) (res : ℕ → α → β → ℤ) (w : α → β → ℤ) (C : ℤ) (z : α → ℤ)
    (hm : ∀ j, Growth A d (fun s => m s j)) (hr : ∀ i j, Growth A d (fun s => res s i j))
    (i : α) : Growth A (Fintype.card β*d+d) (fun s => mask (m s) (res s) w C z i) := by
  have hh (I : Finset β) : Growth A (Fintype.card β*d) (fun s => ∏ j ∈ I, m s j) :=
    (prod ha I (fun j s => m s j) (fun j _ => hm j)).weaken ha
      (Nat.mul_le_mul_right d (card_le_univ I))
  have h₁ := sum ha univ (fun j s => other (m s) j * res s i j * w i j)
    (fun j _ => ((hh (univ.erase j)).mul (hr i j) ha).right ha (w i j))
  exact (h₁.left ha C).add (((hh univ).left ha (z i)).weaken ha (Nat.le_add_right _ _)) ha

/-- The extra unit of slope works uniformly over a finite row family.
Only the additive cutoff depends on the values of the coefficients. -/
theorem margin {n : ℕ} (ha : 1 < A) (V : ℕ → Fin n → ℤ)
    (h : ∀ i, Growth A d (fun s => V s i)) :
    ∃ s₀ : ℕ, ∀ s ≥ s₀, ∃ c : ℝ, 0 ≤ c ∧ (∀ i, |(V s i:ℝ)| ≤ c) ∧
      4*(1+n*c) ≤ (T A (↑((d+1)*s:ℕ)):ℝ) ∧
      (A:ℝ)*(n*c) ≤ T A (↑((d+1)*s:ℕ)) := by
  classical
  unfold Growth at h
  choose b hb using h
  let B := univ.sup b
  let K := 4+(4+A)*n
  refine ⟨B+K,fun s hs => ?_⟩
  let c := (T A (↑(d*s+B:ℕ)):ℝ)
  have hc : 1 ≤ c := T_one_le ha _
  have hk : (K:ℝ) ≤ T A K := by exact_mod_cast dominates ha K
  have ht : (K:ℝ)*c ≤ (T A (↑((d+1)*s:ℕ)):ℝ) := by
    have he : K+(d*s+B) ≤ (d+1)*s := by rw [Nat.add_mul,one_mul];omega
    exact (mul_le_mul_of_nonneg_right hk (zero_le_one.trans hc)).trans
      ((T_super ha K _).trans ((T_mono ha).monotone he))
  have hK : (K:ℝ) = 4+(4+(A:ℝ))*n := by
    simp only [K,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  rw [hK] at ht
  have hc₀ := zero_le_one.trans hc
  refine ⟨c,hc₀,fun i => ?_,?_,?_⟩
  · have hi : b i ≤ B := le_sup (mem_univ i)
    have hv := (hb i s).trans (monotone ha (Nat.add_le_add_left hi (d*s)))
    unfold c
    exact_mod_cast hv
  · linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) A)
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hc₀)]
  · linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hc₀]

end Growth
end Hqq17.Window

/-!
The two small sign guards are checked before expanding the packed
large moduli. Pairwise separation of the latter is only needed on the
correctly oriented branch; the conjugate branch need not satisfy any
progression lock beyond the small-prime units.
-/

namespace Hqq17.Terminal

variable {R : Type} [CommRing R]

def guarded (f : R) (l : List (Test R)) : List (Test R) :=
  [((4,0),(-1,1),(0,0)),((3,0),(-1,0),(1,0)),tripleSum f l]

theorem map_guarded (φ : R →+* ℤ) (f : R) (l : List (Test R)) :
    (guarded f l).map (testMap φ) = guarded (φ f) (l.map (testMap φ)) := by
  rw [guarded,guarded,List.map_cons,List.map_cons,List.map_cons,map_tripleSum]
  have h₃ : φ 3 = 3 := by simpa only [Nat.cast_ofNat] using (map_natCast φ 3)
  have h₄ : φ 4 = 4 := by simpa only [Nat.cast_ofNat] using (map_natCast φ 4)
  simp [testMap,pairMap,h₃,h₄]

theorem small_separation {f y : ℤ} (hy : y^2 = f) (l : List (Test ℤ))
    (hu : ∀ u ∈ l, IsCoprime 12 (lin u.1 y)) :
    separated y (guarded f l) := by
  have h (s : List (Test ℤ)) (hs : ∀ u ∈ s, IsCoprime 12 (lin u.1 y)) :
      IsCoprime 12 (project y 0 (tripleSum f s)).1 := by
    induction s with
    | nil => simp [project,tripleSum,lin,isCoprime_one_right]
    | cons u s ih =>
      rw [project_cons hy]
      exact (hs u (.head _)).mul_right (ih fun v hv => hs v (.tail _ hv))
  have hc : IsCoprime (4*3:ℤ) (lin (tripleSum f l).1 y) := by
    rw [show (4*3:ℤ)=12 by decide]
    exact h l hu
  have h₀ : IsCoprime (4:ℤ) 3 := ⟨1,-1,by decide⟩
  simpa [separated,guarded,lin] using
    (show (IsCoprime (4:ℤ) 3 ∧ IsCoprime 4 (lin (tripleSum f l).1 y)) ∧
       IsCoprime 3 (lin (tripleSum f l).1 y) from
      ⟨⟨h₀,hc.of_mul_left_left⟩,hc.of_mul_left_right⟩)

theorem guards_iff {f y : ℤ} (hy : y^2 = f) (w : ℤ) (l : List (Test ℤ))
    (hc : y ≡ 1 [ZMOD 4] → w ≡ 1 [ZMOD 3] → separated y l) :
    (∀ u ∈ guarded f l, valid y w u) ↔
      y ≡ 1 [ZMOD 4] ∧ w ≡ 1 [ZMOD 3] ∧ ∀ u ∈ l, valid y w u := by
  have h (p m : ℤ) : m ∣ -1+p ↔ p ≡ 1 [ZMOD m] := by
    rw [Int.modEq_comm,Int.modEq_iff_dvd,show -1+p=p-1 by ring]
  simp only [guarded,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  have h₁ : valid y w ((4,0),(-1,1),(0,0)) ↔ y ≡ 1 [ZMOD 4] := by
    simpa [valid,project,lin] using h y 4
  have h₂ : valid y w ((3,0),(-1,0),(1,0)) ↔ w ≡ 1 [ZMOD 3] := by
    simpa [valid,project,lin] using h w 3
  rw [h₁,h₂]
  exact and_congr_right fun h₃ => and_congr_right fun h₄ =>
    combined_iff hy w l (hc h₃ h₄)

theorem guarded_nonzero {f : ℤ} (a g : ℤ × ℤ) (l : List (Test ℤ))
    (hn : (tripleSum f l).1.1^2 - f*(tripleSum f l).1.2^2 ≠ 0) :
    (pack f a g (guarded f l)).d ≠ 0 := by
  have he : (pack f a g (guarded f l)).d =
      144*((tripleSum f l).1.1^2 - f*(tripleSum f l).1.2^2) := by
    simp only [pack,guarded,tripleSum,prod]
    ring
  rw [he]
  exact mul_ne_zero (by decide) hn

end Hqq17.Terminal

end

-- Rational.Cutoff
section

/-!
A query may depend both on the input and on an unbounded cutoff.  A yes
instance must survive every cutoff, a no instance need only fail once.
The latter cutoff need not be effectively bounded.  All witness coordinates
below are over ℚ, and the two parameters are specialized into coefficients.
-/

namespace Hqq17

open MvPolynomial HqqSpecialization

def Soluble (n : ℕ) (p : Code) : Prop :=
  ∃ x : Fin n → ℚ, aeval x (decode n p) = 0

/-- Search for a failed query. Only the complement uses the decision procedure. -/
theorem search {α : Type} [Primcodable α] {R : α × ℕ → Prop}
    (h : ComputablePred R) : REPred (fun a => ¬ ∀ t, R (a, t)) := by
  classical
  have step : Partrec (fun a => Nat.rfind (fun t => Part.some (decide (¬ R (a, t))))) :=
    Partrec.rfind h.not.decide.partrec
  refine step.dom_re.of_eq fun a => ?_
  exact (Nat.rfind_dom (p := fun t => Part.some (decide (¬ R (a,t))))).trans (by simp)

theorem cutoff {α : Type} [Primcodable α] {V : α → Prop} {n : ℕ}
    (positive : REPred V) (negative : ¬ ComputablePred V)
    (f : α × ℕ → Code) (hf : Computable f)
    (correct : ∀ a, V a ↔ ∀ t, Soluble n (f (a, t))) :
    ¬ ComputablePred (Soluble n) := by
  intro h
  have test : ComputablePred (fun p => Soluble n (f p)) :=
    ComputablePred.computable_of_manyOneReducible ⟨f, hf, fun _ => Iff.rfl⟩ h
  apply negative
  exact ComputablePred.computable_iff_re_compl_re'.mpr
    ⟨positive, (search test).of_eq (fun a => not_congr (correct a).symm)⟩

def Halts (e : ℕ) : Prop :=
  (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code e) 0).Dom

theorem halts_re : REPred Halts :=
  (Nat.Partrec.Code.eval_part.comp (Computable.ofNat Nat.Partrec.Code) (Computable.const 0)).dom_re

theorem halts_not_computable : ¬ ComputablePred Halts := by
  intro h
  apply ComputablePred.halting_problem 0
  exact ComputablePred.computable_of_manyOneReducible
    ⟨Encodable.encode, Computable.encode, fun c => by simp [Halts]⟩ h

/-- Pad by renaming at the polynomial level. In particular, the interpretation
of out-of-bounds indices in a pre-existing code never changes. -/
theorem pad {ι : Type} {m n : ℕ} (h : m ≤ n) (P : MvPolynomial (ι ⊕ Fin m) ℤ)
    (a : ι → ℚ) :
    (∃ x : Fin n → ℚ, aeval (Sum.elim a x) (rename (Sum.map id (Fin.castLE h)) P) = 0) ↔
      ∃ y : Fin m → ℚ, aeval (Sum.elim a y) P = 0 := by
  have ev (x : Fin n → ℚ) :
      aeval (Sum.elim a x) (rename (Sum.map id (Fin.castLE h)) P) =
        aeval (Sum.elim a (x ∘ Fin.castLE h)) P := by
    rw [aeval_rename]
    congr 2
    funext j
    cases j <;> rfl
  simp only [ev]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x ∘ Fin.castLE h, hx⟩
  · rintro ⟨y, hy⟩
    let x : Fin n → ℚ := fun i => if hi : i.val < m then y ⟨i.val, hi⟩ else 0
    have he : x ∘ Fin.castLE h = y := by
      funext i
      simp [x, i.isLt]
    exact ⟨x, he.symm ▸ hy⟩

theorem polynomial_cutoff {ι : Type} {m n : ℕ} (h : m ≤ n)
    (P : MvPolynomial (ι ⊕ Fin m) ℤ)
    (a : ℕ × ℕ → ι → ℤ) (ha : ∀ j, Primrec fun d => a d j)
    (correct : ∀ e, Halts e ↔ ∀ t : ℕ, ∃ x : Fin m → ℚ,
      aeval (Sum.elim (fun j => (a (e,t) j : ℚ)) x) P = 0) :
    ¬ ComputablePred (Soluble n) := by
  let Q := rename (Sum.map id (Fin.castLE h)) P
  have hs : Primrec (fun d : ℕ × ℕ => specialize Q (a d)) := by
    have hp := specialize_primrec Q (fun i => a (Nat.unpair i))
      (fun j => (ha j).comp Primrec.unpair)
    exact (hp.comp Primrec₂.natPair).of_eq fun d => by simp
  apply cutoff halts_re halts_not_computable _ hs.to_comp
  intro e
  rw [correct]
  apply forall_congr'
  intro t
  unfold Soluble
  simp only [eval_specialize, Q]
  exact (pad h P _).symm

end Hqq17

end

-- Rational.Integer.Source
section

/-!
The input for the integer reduction.  Sun and Xie, *On Hilbert's tenth problem
with 4 or 5 unknowns* (Hexagon 2612.00568v1), §7, work with an arbitrary
integral polynomial. Here the source from the verified DPRM development is
already a fixed system of quadratics. Its input is an actual coordinate,
so that the circuit and every coefficient can be chosen before the input.
-/

namespace Hqq17

open MvPolynomial

theorem halts_quadratic_source :
    ∃ (n : ℕ) (qs : List (MvPolynomial (Fin (n+1)) ℤ)),
      (∀ q ∈ qs, q.totalDegree ≤ 2) ∧
      ∀ e : ℕ, Halts e ↔ ∃ z : Fin (n+1) → ℤ,
        z 0 = (e : ℤ) ∧ ∀ q ∈ qs, eval z q = 0 := by
  obtain ⟨n, qs, hd, hq⟩ :=
    DprmCore.dprm_quad' 1 _ (DprmCore.rePred_fin1 halts_re)
  let move : Fin 1 ⊕ Fin n → Fin (n+1) := Sum.elim (fun _ => 0) Fin.succ
  refine ⟨n, qs.map (rename move), ?_, fun e => ?_⟩
  · intro p hp
    obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hp
    exact (totalDegree_rename_le _ _).trans (hd q hq')
  have key : Halts e ↔ ∃ t : Fin n → ℤ,
      ∀ q ∈ qs, eval (Sum.elim (fun _ => (e : ℤ)) t) q = 0 := hq (fun _ => e)
  rw [key]
  simp only [List.forall_mem_map, eval_rename]
  have split (z : Fin (n+1) → ℤ) :
      z ∘ move = Sum.elim (fun _ => z 0) (fun j => z j.succ) := by
    funext i
    cases i <;> rfl
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨Fin.cons (e : ℤ) t, by simp, ?_⟩
    simpa only [split, Fin.cons_zero, Fin.cons_succ] using ht
  · rintro ⟨z, hz, h⟩
    rw [split, hz] at h
    exact ⟨fun j => z j.succ, h⟩

/-- A single fixed polynomial with a distinguished coordinate. All other
coordinates range over the unrestricted integers. -/
theorem halts_integer_source :
    ∃ (n : ℕ) (F : MvPolynomial (Fin (n+1)) ℤ),
    ∀ e : ℕ, Halts e ↔ ∃ z : Fin (n+1) → ℤ, z 0 = (e : ℤ) ∧ eval z F = 0 := by
  classical
  obtain ⟨n, qs, _, h⟩ := halts_quadratic_source
  refine ⟨n, ∑ q ∈ qs.toFinset, q ^ 2, fun e => ?_⟩
  rw [h e]
  refine exists_congr fun z => and_congr_right fun _ => ?_
  simp only [map_sum, map_pow, Finset.sum_sq_eq_zero_iff, List.mem_toFinset]

end Hqq17

end

-- Rational.Integer.Circuit
section

/-!
Arithmetic before the Lucas encoding (Sun--Xie, Hexagon 2612.00568v1, §7).
Use polynomial values as wire labels, so common subexpressions can share a
wire. A finite set of gates suffices. In the forward direction all wire
values, including the intermediate values of each square block, can be
taken in the class 1 modulo a prescribed positive integer.
-/

namespace Hqq17.Circuit

open MvPolynomial

inductive Gate (σ : Type) where
  | const (i : σ) (a : ℤ)
  | add (i j k : σ)
  | mul (i j k : σ)

variable {σ : Type}

def Gate.holds (z : σ → ℤ) : Gate σ → Prop
  | .const i a => z i = a
  | .add i j k => z i + z j = z k
  | .mul i j k => z i * z j = z k

def Gate.args : Gate σ → List σ
  | .const i _ => [i]
  | .add i j k | .mul i j k => [i,j,k]

def Gate.map {τ : Type} (f : σ → τ) : Gate σ → Gate τ
  | .const i a => .const (f i) a
  | .add i j k => .add (f i) (f j) (f k)
  | .mul i j k => .mul (f i) (f j) (f k)

theorem holds_map {τ : Type} (f : σ → τ) (z : τ → ℤ) (g : Gate σ) :
    (g.map f).holds z ↔ g.holds (z ∘ f) := by cases g <;> rfl

theorem gates (p : MvPolynomial σ ℤ) :
    ∃ gs : List (Gate (MvPolynomial σ ℤ)),
      (∀ z : σ → ℤ, ∀ g ∈ gs, g.holds (eval z)) ∧
      ∀ v : MvPolynomial σ ℤ → ℤ, (∀ g ∈ gs, g.holds v) →
        v p = eval (v ∘ X) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨[.const (C a) a], ?_, ?_⟩
    · simp [Gate.holds]
    · intro v hv
      simpa [Gate.holds] using hv _ (List.mem_singleton_self _)
  | add p q hp hq =>
    obtain ⟨left, hl, hl'⟩ := hp
    obtain ⟨right, hr, hr'⟩ := hq
    refine ⟨.add p q (p+q) :: (left ++ right), ?_, ?_⟩
    · intro z g hg
      simp only [List.mem_cons, List.mem_append] at hg
      rcases hg with rfl | h | h
      · simp [Gate.holds]
      · exact hl z g h
      · exact hr z g h
    · intro v hv
      have h : v p + v q = v (p + q) := hv _ (.head _)
      rw [← h, map_add, hl' v (fun g hg => hv g (by simp [hg])),
        hr' v (fun g hg => hv g (by simp [hg]))]
  | mul_X p i hp =>
    obtain ⟨gs, hs, hs'⟩ := hp
    refine ⟨.mul p (X i) (p * X i) :: gs, ?_, ?_⟩
    · intro z g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · simp [Gate.holds]
      exact hs z g hg
    · intro v hv
      have h : v p * v (X i) = v (p * X i) := hv _ (.head _)
      rw [← h, map_mul, eval_X, hs' v (fun g hg => hv g (.tail _ hg))]
      rfl

/-- Number just the wires actually used, including the distinguished input. -/
theorem halts_gates :
    ∃ (n : ℕ) (input : Fin n) (gs : List (Gate (Fin n))),
      ∀ e, Halts e ↔ ∃ z : Fin n → ℤ, z input = (e : ℤ) ∧ ∀ g ∈ gs, g.holds z := by
  classical
  obtain ⟨m, p, hp⟩ := halts_integer_source
  obtain ⟨gs, hf, hb⟩ := gates p
  let l := Gate.const p 0 :: gs
  let wires := (X (0 : Fin (m+1)) :: l.flatMap Gate.args).toFinset
  let root : ↥wires := ⟨X 0, by simp [wires]⟩
  let number := Fintype.equivFin ↥wires
  let f (q : MvPolynomial (Fin (m+1)) ℤ) :=
    if h : q ∈ wires then number ⟨q,h⟩ else number root
  refine ⟨Fintype.card ↥wires, f (X 0), l.map (Gate.map f), fun e => ?_⟩
  rw [hp]
  simp only [List.forall_mem_map, holds_map]
  constructor
  · rintro ⟨z, hz, hz'⟩
    let v (i : Fin (Fintype.card ↥wires)) := eval z (number.symm i).val
    have hval (q : MvPolynomial (Fin (m+1)) ℤ) (hq : q ∈ wires) :
        (v ∘ f) q = eval z q := by simp [v, f, hq]
    refine ⟨v, (hval (X 0) (by simp [wires])).trans ((eval_X _).trans hz), ?_⟩
    intro g hg
    have h (q) (hq : q ∈ g.args) : (v ∘ f) q = eval z q :=
      hval q (by
        apply List.mem_toFinset.mpr
        exact .tail _ (List.mem_flatMap.mpr ⟨g,hg,hq⟩))
    have htrue : g.holds (eval z) := by
      rcases List.mem_cons.mp hg with rfl | hg
      · exact hz'
      exact hf z g hg
    cases g with
    | const i a => exact (h i (by simp [Gate.args])).trans htrue
    | add i j k =>
      simp only [Gate.holds, h i (by simp [Gate.args]), h j (by simp [Gate.args]),
        h k (by simp [Gate.args])]
      exact htrue
    | mul i j k =>
      simp only [Gate.holds, h i (by simp [Gate.args]), h j (by simp [Gate.args]),
        h k (by simp [Gate.args])]
      exact htrue
  · rintro ⟨v, hv, hgs⟩
    refine ⟨(v ∘ f) ∘ X, hv, ?_⟩
    rw [← hb (v ∘ f) (fun g hg => hgs _ (.tail _ hg))]
    exact hgs _ (.head _)

/-- A wire can be marked as a reciprocal operand at any prime dividing M. -/
def good (M v : ℤ) : Prop := M ∣ v - 1

theorem good.unit {M v : ℤ} (h : good M v) : IsCoprime v M := by
  simpa using IsCoprime.add_one_left_of_dvd (show M ∣ v - 1 from h)

theorem good.ne {M v : ℤ} (h : good M v) (hm : 1 < M) : v ≠ 0 := by
  rintro rfl
  have hu : IsUnit M := isCoprime_zero_left.mp h.unit
  rcases Int.isUnit_iff.mp hu with h | h <;> omega

/-- Reciprocal rows written with their common scale s. No rational division
is used in either the assertion or its proof. -/
def Square (T A B U V W s u v w : ℤ) : Prop :=
  U = A - T ∧ V = A + T ∧ B = W + T^2 ∧
  U*u = s ∧ V*v = s ∧ W*w = s ∧ u - v - 2*T*w = 0

theorem Square.exact {T A B U V W s u v w : ℤ} (h : Square T A B U V W s u v w)
    (ht : T ≠ 0) (hs : s ≠ 0) : B = A^2 := by
  obtain ⟨rfl, rfl, rfl, hu, hv, hw, h⟩ := h
  apply mul_left_cancel₀ (show 2*T*s ≠ 0 by exact mul_ne_zero (mul_ne_zero (by decide) ht) hs)
  linear_combination (A-T)*(A+T)*W*h - (A+T)*W*hu + (A-T)*W*hv + 2*T*(A-T)*(A+T)*hw

theorem square_fill {T A s u v w : ℤ}
    (hu : (A-T)*u = s) (hv : (A+T)*v = s) (hw : (A^2-T^2)*w = s)
    (hs : s ≠ 0) :
    Square T A (A^2) (A-T) (A+T) (A^2-T^2) s u v w := by
  refine ⟨rfl, rfl, by ring, hu, hv, hw, ?_⟩
  have hne (a b : ℤ) (hab : a*b = s) : a ≠ 0 :=
    left_ne_zero_of_mul (hab.symm ▸ hs : a*b ≠ 0)
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (hne _ _ hu) (hne _ _ hv)) (hne _ _ hw))
  linear_combination (A+T)*(A^2-T^2)*hu - (A-T)*(A^2-T^2)*hv - 2*T*(A-T)*(A+T)*hw

/-- Polarization in normalised coordinates (equations (7.2)--(7.3)). -/
theorem product_exact {a b m u v z w p : ℤ}
    (hm : 2*m = a+b) (hu : u = a^2) (hv : v = b^2) (hz : z = m^2)
    (hw : 2*w = u+v) (hp : p+w = 2*z) : p = a*b := by
  apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
  linear_combination 2*hp - hw - hu - hv + 4*hz + (2*m+a+b)*hm

end Hqq17.Circuit

end
