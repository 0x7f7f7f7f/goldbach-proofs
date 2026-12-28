import Conjectures.CenterManuscripts.HqqDenominatorGuard.Congruences
import Mathlib
import Conjectures.CenterManuscripts.HqqDenominatorGuard.Heights
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Conjectures.CenterManuscripts.HqqContactHeight
import Mathlib.RingTheory.Localization.Integral
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Tactic.Ring
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Order.Filter.Ultrafilter.Basic
import Conjectures.CenterManuscripts.HqqDenominatorGuard.ExistentialPredicates
import Conjectures.CenterManuscripts.HqqSeventeen.Twists.Descent

-- Rational.Anchor.Defs
section

/-!
Six entries for one mark, after Zhi-Wei Sun, *17 unknowns for Hilbert's
tenth problem over Q*, hexagon:2612.05565v1, §§4–5. The curve here is
the denominator guard's curve over `HqqField.K`. As in the trusted
`HqqGlobal.data`, we use the inverse of the first projective x-coordinate
and the local parameter -x/y. The inverse is 1 at infinity, so the strict
norm test excludes that point.
-/

namespace Hqq17

open HqqField HqqGlobal
noncomputable section

namespace Anchor

def pole (P : G) : K := (P.xRep 0)⁻¹

def param : G → K
  | 0 => 0
  | .some x y _ => HqqShort.t x y

def regular (H U V W : G) : Prop :=
  pole H ≠ 0 ∧ pole U ≠ 0 ∧ pole V ≠ 0 ∧ pole W ≠ 0

/-- Evaluate the second pair of points at the conjugate place. -/
abbrev conjugation : K →+* K := QuadraticAlgebra.starAlgEquiv.toRingHom

end Anchor

def entries (q : ℚ) (H U V W : G) : Fin 6 → K :=
  ![Anchor.pole H, Anchor.pole U, star (Anchor.pole V), star (Anchor.pole W),
    Anchor.param U / Anchor.param H - (q : K),
    star (Anchor.param W / Anchor.param V) - (q : K)]

end
end Hqq17

end

-- Rational.Anchor.Local
section

/-!
Formal coordinates over an arbitrary ultrametric extension. Adapted from
`HqqGlobal.d_le`, `at_param`, `recover_disk` and `HqqLocal.red_disk` in the
verified HqqDenominatorGuard modules Congruences and GoodReduction.
The affine regularity argument is the one of `HqqGlobal.affine_regular`.
-/

namespace Hqq17.Anchor

open HqqField HqqGlobal HqqShort WeierstrassCurve Affine
open scoped Classical
noncomputable section

/-- Nonzero multiples on an infinite cyclic subgroup are affine with
nonvanishing x and y, since a zero ordinate would give two-torsion. -/
theorem affine_multiple {Q : G} (hq : ¬ IsOfFinAddOrder Q) {m : ℤ} (hm : m ≠ 0) :
    ∃ x y : K, ∃ h : (C D).Nonsingular x y,
      m • Q = .some x y h ∧ x ≠ 0 ∧ y ≠ 0 := by
  have ht : m • Q + m • Q ≠ 0 := by
    intro he
    have hh := injective_zsmul_iff_not_isOfFinAddOrder.mpr hq
      (show (m+m) • Q = (0 : ℤ) • Q from
        (add_smul m m Q).trans (he.trans (zero_zsmul Q).symm))
    omega
  generalize m • Q = P at ht ⊢
  cases P with
  | zero => exact (ht rfl).elim
  | some x y k =>
    have hy : y ≠ 0 := by
      intro h
      exact ht (Point.add_self_of_Y_eq (by rw [ny, h, neg_zero]))
    refine ⟨x, y, k, rfl, ?_, hy⟩
    intro hx
    have h := on_curve k
    rw [hx, zero_mul] at h
    exact (pow_ne_zero 2 hy) h

theorem pole_multiple {Q : G} (hq : ¬ IsOfFinAddOrder Q) {m : ℤ} (hm : m ≠ 0) :
    pole (m • Q) ≠ 0 := by
  obtain ⟨x, y, h, he, hx, _⟩ := affine_multiple hq hm
  rw [he]
  exact inv_ne_zero hx

variable {F : Type*} [NormedField F] [CharZero F] [IsUltrametricDist F]

omit [IsUltrametricDist F] in
local instance smooth_at (f : K →+* F) : (C (f D)).IsElliptic :=
  smooth ((map_ne_zero_iff f f.injective).mpr HqqCurve.D_ne) two_ne_zero

omit [CharZero F] in
theorem d_integral (f : K →+* F) : ‖f D‖ ≤ 1 := by
  by_contra! hh
  have h3 : ‖(3 : F)‖ ≤ 1 := by
    simpa using IsUltrametricDist.norm_natCast_le_one F 3
  have h : ‖f D‖^2 ≤ ‖f D‖ := by
    rw [← norm_pow, ← map_pow, D_sq, map_add, map_ofNat]
    exact plus (h3.trans hh.le) le_rfl
  nlinarith

abbrev localPoint (f : K →+* F) : G →+ (C (f D)).Point := base D f

omit [IsUltrametricDist F] in
theorem param_map (f : K →+* F) (P : G) :
    f (param P) = par (localPoint f P) := by
  cases P with
  | zero => exact map_zero f
  | some x y h =>
    obtain ⟨_, he⟩ := base_some f h
    rw [localPoint, he, par_some, param, t, t, map_div₀, map_neg]

theorem disk_of_pole (f : K →+* F) {P : G} (hp : pole P ≠ 0) (hx : ‖f (pole P)‖ < 1) :
    Disk ‖par (localPoint f P)‖ (localPoint f P) ∧
    0 < ‖par (localPoint f P)‖ ∧ ‖par (localPoint f P)‖ < 1 := by
  cases P with
  | zero =>
    have h : pole 0 = 1 := by simp [pole]
    rw [← Point.zero_def, h, map_one, norm_one] at hx
    exact (lt_irrefl _ hx).elim
  | some x y h =>
    obtain ⟨k, hk⟩ := base_some f h
    have hx₀ : x ≠ 0 := fun hz => hp (show x⁻¹ = 0 by rw [hz, inv_zero])
    have hfx : 0 < ‖f x‖ := norm_pos_iff.mpr ((map_ne_zero_iff f f.injective).mpr hx₀)
    change ‖f (x⁻¹)‖ < 1 at hx
    rw [map_inv₀, norm_inv, inv_lt_one₀ hfx] at hx
    obtain ⟨_, h₁, h₂, h₃⟩ := in_disk (d_integral f) k hx
    rw [localPoint, hk, par_some]
    exact ⟨h₃, h₁, h₂⟩

/-- Inside the formal disk the affine ordinate has norm greater than one.
The curve equation then forces the same strict inequality for x. -/
theorem pole_of_disk (f : K →+* F) {Q : G} (hq : ¬ IsOfFinAddOrder Q)
    {m : ℤ} (hm : m ≠ 0) {r : ℝ} (hr : r < 1) (hd : Disk r (localPoint f (m • Q))) :
    ‖f (pole (m • Q))‖ < 1 := by
  obtain ⟨x, y, h, he, _, _⟩ := affine_multiple hq hm
  obtain ⟨k, hk⟩ := base_some f h
  rw [he, localPoint, hk] at hd
  rw [he]
  change ‖f (x⁻¹)‖ < 1
  rw [map_inv₀, norm_inv]
  apply inv_lt_one_of_one_lt₀
  by_contra! hx
  have hs : ‖s (f y)‖ < 1 := hd.2.2.trans_lt hr
  rw [s, norm_div, norm_neg, norm_one, div_lt_one (norm_pos_iff.mpr hd.1)] at hs
  have hy : ‖f y‖^2 ≤ 1 := by
    rw [← norm_pow, on_curve k]
    exact unit_mul hx (minus (sq_unit hx) (sq_unit (d_integral f)))
  nlinarith

end
end Hqq17.Anchor

end

-- Rational.Marks.Defs
section

/-! The finite primes in the numerators at the two families of integer marks. -/

namespace Hqq17

open Height MvPolynomial

def markSupport (k : ℕ) (t : Fin 2 → ℚ) : Finset ℕ :=
  Finset.univ.biUnion fun i : Fin 2 => Finset.univ.biUnion fun a : Fin k =>
    (t i - (a.val : ℚ)).num.natAbs.primeFactors

end Hqq17

end

-- Rational.Contacts
section

/-! Simple prime divisors of two families of marked fibers. -/
namespace Hqq17

def markCount (t : Fin 2 → ℚ) (p : ℕ) : ℕ :=
  ∑ i : Fin 2, ∑ a : Fin 12, (t i - (a.val : ℚ)).num.natAbs.factorization p

def touched (t : Fin 2 → ℚ) (a : Fin 12) (p : ℕ) : Prop :=
  ∃ i : Fin 2, p ∣ (t i - (a.val : ℚ)).num.natAbs

open scoped Classical in
noncomputable def contacts (t : Fin 2 → ℚ) (bad : Finset (Fin 12)) : Finset ℕ :=
  (markSupport 12 t).filter fun p =>
    25 < p ∧ markCount t p = 1 ∧ (∀ i, ¬ p ∣ (t i).den) ∧ ∀ a ∈ bad, ¬ touched t a p

def clearMarks (t : Fin 2 → ℚ) : Prop :=
  ∀ i : Fin 2, ∀ a : Fin 12, t i ≠ (a.val : ℚ)

def ratSample (u : Fin 3 → ℚ) (a : Fin 12) : ℚ :=
  u 0 + a.val * u 1 + (a.val : ℚ)^2 * u 2

def intSample (n : Fin 3 → ℤ) (a : Fin 12) : ℤ :=
  n 0 + a.val * n 1 + (a.val : ℤ)^2 * n 2

def discrepancies (u : Fin 3 → ℚ) (n : Fin 3 → ℤ) (a : Fin 12) : ℤ :=
  (ratSample u a).num - ((ratSample u a).den : ℤ) * intSample n a

open scoped Classical in
noncomputable def exactMarks (u : Fin 3 → ℚ) (n : Fin 3 → ℤ) : Finset (Fin 12) :=
  Finset.univ.filter fun a => discrepancies u n a = 0

end Hqq17

end

-- Rational.SimpleContacts
section

/-!
Simple contacts at the two families of twelve marks from `Marks.Defs` and
`Contacts`. Each prime in the support contributes at least one numerator
valuation. For the second copy we use either another valuation, a simple
contact, or a valuation witnessing why the prime was excluded.

Mathlib's `Real.log_nat_eq_sum_factorization` converts these valuations to
logarithms. The height bounds use `Rat.logHeight₁_eq_log_max` and
`Height.logHeight₁_sub_le`.
-/

namespace Hqq17

open Finset Height
open scoped Classical

private def orders (t : Fin 2 → ℚ) (A : Finset (Fin 12)) (p : ℕ) : ℕ :=
  ∑ i : Fin 2, ∑ a ∈ A, (t i - (a.val : ℚ)).num.natAbs.factorization p

private def denOrders (t : Fin 2 → ℚ) (p : ℕ) : ℕ :=
  ∑ i : Fin 2, (t i).den.factorization p

private theorem mark_ne_zero {t : Fin 2 → ℚ} (ht : clearMarks t) (i : Fin 2) (a : Fin 12) :
    (t i - (a.val : ℚ)).num.natAbs ≠ 0 :=
  Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr (sub_ne_zero.mpr (ht i a)))

private theorem orders_pos {t : Fin 2 → ℚ} (ht : clearMarks t) {p : ℕ} (hp : p.Prime)
    {A : Finset (Fin 12)} {a : Fin 12} (ha : a ∈ A) (hit : touched t a p) :
    0 < orders t A p := by
  obtain ⟨i, hi⟩ := hit
  refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨i, mem_univ i, ?_⟩
  exact sum_pos' (fun _ _ => Nat.zero_le _)
    ⟨a, ha, hp.factorization_pos_of_dvd (mark_ne_zero ht i a) hi⟩

/-- A prime of multiplicity one excluded from the contacts divides at least
one of 25!, a denominator, or a numerator at a discarded mark. -/
private theorem two_orders {t : Fin 2 → ℚ} (ht : clearMarks t)
    (bad : Finset (Fin 12)) {p : ℕ} (hs : p ∈ markSupport 12 t) :
    2 ≤ markCount t p + orders t bad p + denOrders t p +
      (Nat.factorial 25).factorization p + if p ∈ contacts t bad then 1 else 0 := by
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hs
  obtain ⟨a, ha, hia⟩ := mem_biUnion.mp hi
  have hp := Nat.prime_of_mem_primeFactors hia
  have hpos : 0 < markCount t p :=
    orders_pos ht hp ha ⟨i, Nat.dvd_of_mem_primeFactors hia⟩
  by_cases hc : p ∈ contacts t bad
  · rw [ite_eq_left hc]
    omega
  rw [ite_eq_right hc]
  by_contra! hlt
  refine hc (mem_filter.mpr ⟨hs, ?_, by omega, ?_, ?_⟩)
  · by_contra! hsmall
    have := hp.factorization_pos_of_dvd (Nat.factorial_ne_zero 25)
      (Nat.dvd_factorial hp.pos hsmall)
    omega
  · intro j hd
    have hdpos : 0 < denOrders t p := sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨j, mem_univ j, hp.factorization_pos_of_dvd (t j).den_nz hd⟩
    omega
  · intro b hb hit
    have := orders_pos ht hp hb hit
    omega

private noncomputable def logWeight (P : Finset ℕ) (v : ℕ → ℕ) : ℝ :=
  ∑ p ∈ P, (v p : ℝ) * Real.log p

private theorem logWeight_sum {ι : Type} (P : Finset ℕ) (s : Finset ι) (v : ι → ℕ → ℕ) :
    logWeight P (fun p => ∑ i ∈ s, v i p) = ∑ i ∈ s, logWeight P (v i) := by
  simp only [logWeight, Nat.cast_sum, sum_mul]
  rw [sum_comm]

/-- Enlarge the sum to include every nonzero valuation. -/
private theorem logWeight_factorization (P : Finset ℕ) (n : ℕ) :
    logWeight P n.factorization ≤ Real.log n := by
  have hs : n.factorization.support ⊆ P ∪ n.factorization.support := subset_union_right
  rw [Real.log_nat_eq_sum_factorization n, Finsupp.sum_of_support_subset _ hs _ (by simp)]
  exact sum_le_sum_of_subset_of_nonneg subset_union_left fun p _ _ =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)

private theorem logWeight_den (P : Finset ℕ) (t : Fin 2 → ℚ) :
    logWeight P (denOrders t) ≤ logHeight₁ (t 0) + logHeight₁ (t 1) := by
  unfold denOrders
  rw [logWeight_sum]
  calc
    _ ≤ ∑ i : Fin 2, logHeight₁ (t i) := by
      refine sum_le_sum fun i _ => (logWeight_factorization P (t i).den).trans ?_
      rw [Rat.logHeight₁_eq_log_max]
      exact Real.log_le_log (Nat.cast_pos.mpr (t i).den_pos) (Nat.cast_le.mpr (le_max_right _ _))
    _ = _ := Fin.sum_univ_two _

private noncomputable def shiftCost (a : Fin 12) : ℝ :=
  (totalWeight ℚ : ℝ) * Real.log 2 + logHeight₁ (a.val : ℚ)

/-- The height of one coordinate occurs once per mark. The cost of all
translations is bounded uniformly over the chosen subset of marks. -/
private theorem logWeight_orders (P : Finset ℕ) {t : Fin 2 → ℚ} (ht : clearMarks t)
    (A : Finset (Fin 12)) {m : ℕ} (hm : A.card ≤ m) :
    logWeight P (orders t A) ≤
      (m : ℝ) * (logHeight₁ (t 0) + logHeight₁ (t 1)) + 2 * ∑ a : Fin 12, shiftCost a := by
  have one (i : Fin 2) :
      logWeight P (fun p => ∑ a ∈ A, (t i - (a.val : ℚ)).num.natAbs.factorization p) ≤
        (m : ℝ) * logHeight₁ (t i) + ∑ a : Fin 12, shiftCost a := by
    rw [logWeight_sum]
    calc
      _ ≤ ∑ a ∈ A, (logHeight₁ (t i) + shiftCost a) := by
        refine sum_le_sum fun a _ =>
          (logWeight_factorization P (t i - (a.val : ℚ)).num.natAbs).trans ?_
        have hn : Real.log (t i - (a.val : ℚ)).num.natAbs ≤ logHeight₁ (t i - (a.val : ℚ)) := by
          rw [Rat.logHeight₁_eq_log_max]
          exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mark_ne_zero ht i a)))
            (Nat.cast_le.mpr (le_max_left _ _))
        unfold shiftCost
        linarith only [hn, logHeight₁_sub_le (t i) (a.val : ℚ)]
      _ ≤ _ := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul]
        refine add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm)
          (zero_le_logHeight₁ _)) (sum_le_sum_of_subset_of_nonneg (subset_univ A) ?_)
        intro a _ _
        exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
          (zero_le_logHeight₁ _)
  unfold orders
  rw [logWeight_sum, Fin.sum_univ_two]
  linarith only [one 0, one 1]

/-- Weight the pointwise inequality by log p. The indicator contributes
exactly the contact sum since the contacts form a subset of the support. -/
private theorem weighted_orders {t : Fin 2 → ℚ} (ht : clearMarks t) (bad : Finset (Fin 12)) :
    2 * (∑ p ∈ markSupport 12 t, Real.log p) ≤
      logWeight (markSupport 12 t) (orders t univ) +
      logWeight (markSupport 12 t) (orders t bad) +
      logWeight (markSupport 12 t) (denOrders t) +
      logWeight (markSupport 12 t) (Nat.factorial 25).factorization +
      ∑ p ∈ contacts t bad, Real.log p := by
  have hfilter : (markSupport 12 t).filter (fun p => p ∈ contacts t bad) = contacts t bad := by
    ext p
    exact mem_filter.trans (and_iff_right_of_imp fun hp => (mem_filter.mp hp).1)
  rw [← hfilter, sum_filter, mul_sum]
  simp only [logWeight, ← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have he := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr (two_orders ht bad hp))
    (Real.log_natCast_nonneg p)
  by_cases hc : p ∈ contacts t bad <;>
    simpa only [hc, ite_true, ite_false, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, add_mul, one_mul, zero_mul, markCount, orders] using he

/-- The twelve marks cost twelve copies of the height sum, the discarded
marks at most two more, and the denominators one. -/
theorem simple_contacts :
    ∃ B : ℝ, ∀ (t : Fin 2 → ℚ) (bad : Finset (Fin 12)), clearMarks t → bad.card ≤ 2 →
      2 * (∑ p ∈ markSupport 12 t, Real.log p) ≤
        B + 15 * (logHeight₁ (t 0) + logHeight₁ (t 1)) +
        ∑ p ∈ contacts t bad, Real.log p := by
  refine ⟨4 * (∑ a : Fin 12, shiftCost a) + Real.log (Nat.factorial 25), ?_⟩
  intro t bad ht hb
  have hall := logWeight_orders (markSupport 12 t) ht univ (m := 12) (by simp)
  have hbad := logWeight_orders (markSupport 12 t) ht bad hb
  simp only [Nat.cast_ofNat] at hall hbad
  refine (weighted_orders ht bad).trans ?_
  linarith only [hall, hbad, logWeight_den (markSupport 12 t) t,
    logWeight_factorization (markSupport 12 t) (Nat.factorial 25)]

end Hqq17

end

-- Rational.Discrepancy
section

/-!
Three exact samples determine all coefficients of the quadratic. For the
remaining samples we use the signed discrepancy estimate from
`HqqDenominatorGuard.Heights`. Taking the product of the nonzero discrepancies
counts every prime in the contact set at least once, even when several marks
give the same prime.
-/

namespace Hqq17

private theorem quadratic_three {c b d x y z : ℚ}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : c + x * b + x ^ 2 * d = 0)
    (hy : c + y * b + y ^ 2 * d = 0)
    (hz : c + z * b + z ^ 2 * d = 0) :
    c = 0 ∧ b = 0 ∧ d = 0 := by
  have h₁ : b + (x + y) * d = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hxy)
    linear_combination hx - hy
  have h₂ : b + (x + z) * d = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hxz)
    linear_combination hx - hz
  have hd : d = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hyz)
    linear_combination h₁ - h₂
  have hb : b = 0 := by simpa [hd] using h₁
  exact ⟨by simpa [hb, hd] using hx, hb, hd⟩

theorem exact_card {u : Fin 3 → ℚ} {n : Fin 3 → ℤ} (h : ¬ ∀ i, u i = (n i : ℚ)) :
    (exactMarks u n).card ≤ 2 := by
  have root (a : Fin 12) (ha : a ∈ exactMarks u n) :
      (u 0 - (n 0 : ℚ)) + a.val * (u 1 - (n 1 : ℚ)) +
        (a.val : ℚ) ^ 2 * (u 2 - (n 2 : ℚ)) = 0 := by
    have he := (HqqContact.exact_of_zero (ratSample u a) (intSample n a)
      (Finset.mem_filter.mp ha).2).symm
    unfold ratSample intSample at he
    push_cast at he
    linear_combination he
  have ne {x y : Fin 12} (hxy : x ≠ y) : (x.val : ℚ) ≠ (y.val : ℚ) := by
    intro e
    exact hxy (Fin.ext (by exact_mod_cast e))
  by_contra! hc
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (exactMarks u n).card by omega)
  have he : 1 < ((exactMarks u n).erase x).card := by
    rw [Finset.card_erase_of_mem hx]
    omega
  obtain ⟨y, hy, z, hz, hyz⟩ := Finset.one_lt_card.mp he
  obtain ⟨hyx, hy'⟩ := Finset.mem_erase.mp hy
  obtain ⟨hzx, hz'⟩ := Finset.mem_erase.mp hz
  obtain ⟨h₀, h₁, h₂⟩ := quadratic_three (ne hyx.symm) (ne hzx.symm) (ne hyz)
    (root x hx) (root y hy') (root z hz')
  apply h
  intro i
  fin_cases i
  · exact sub_eq_zero.mp h₀
  · exact sub_eq_zero.mp h₁
  · exact sub_eq_zero.mp h₂

/-- A product of distinct primes divides the product of their witnesses.
No assumption on the multiplicity in any individual witness is needed. -/
private theorem log_cover (s : Finset ℕ) (d : Fin 12 → ℕ) (hd : ∀ a, 0 < d a)
    (hs : ∀ p ∈ s, p.Prime ∧ ∃ a, p ∣ d a) :
    (∑ p ∈ s, Real.log p) ≤ ∑ a, Real.log (d a) := by
  have hdiv : (∏ p ∈ s, p) ∣ ∏ a, d a := by
    refine Finset.prod_primes_dvd _ (fun p hp => Nat.prime_iff.mp (hs p hp).1) ?_
    intro p hp
    obtain ⟨a, ha⟩ := (hs p hp).2
    exact ha.trans (Finset.dvd_prod_of_mem d (Finset.mem_univ a))
  have hpos : 0 < ∏ p ∈ s, p := Finset.prod_pos fun p hp => (hs p hp).1.pos
  have hle := Nat.le_of_dvd (Finset.prod_pos fun a _ => hd a) hdiv
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr hle)
  rw [Nat.cast_prod, Nat.cast_prod,
    Real.log_prod (fun p hp => Nat.cast_ne_zero.mpr (hs p hp).1.ne_zero),
    Real.log_prod (fun a _ => Nat.cast_ne_zero.mpr (hd a).ne')] at hlog
  exact hlog

open Height

private noncomputable def markCost (a : Fin 12) : ℝ :=
  2 * ((totalWeight ℚ : ℝ) * Real.log 2) +
    logHeight₁ (a.val : ℚ) + logHeight₁ ((a.val : ℚ) ^ 2)

private theorem sample_height (u : Fin 3 → ℚ) (a : Fin 12) :
    logHeight₁ (ratSample u a) ≤ markCost a + ∑ i, logHeight₁ (u i) := by
  unfold ratSample markCost
  rw [Fin.sum_univ_three]
  refine (logHeight₁_add_le _ _).trans ?_
  linarith only [logHeight₁_add_le (u 0) ((a.val : ℚ) * u 1),
    logHeight₁_mul_le (a.val : ℚ) (u 1), logHeight₁_mul_le ((a.val : ℚ) ^ 2) (u 2)]

private theorem sample_size (n : Fin 3 → ℤ) (a : Fin 12) :
    ((intSample n a).natAbs : ℝ) ≤ 121 * ∑ i, ((n i).natAbs : ℝ) := by
  have ha : a.val ≤ 11 := by omega
  have ha2 : a.val ^ 2 ≤ 121 := Nat.pow_le_pow_left ha 2
  have hn : (intSample n a).natAbs ≤
      121 * ((n 0).natAbs + (n 1).natAbs + (n 2).natAbs) := by
    unfold intSample
    refine (Int.natAbs_add_le _ _).trans ?_
    refine (Nat.add_le_add (Int.natAbs_add_le _ _) (le_refl _)).trans ?_
    simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, Nat.mul_add]
    exact Nat.add_le_add (Nat.add_le_add (Nat.le_mul_of_pos_left _ (by decide))
      (Nat.mul_le_mul_right _ (by omega))) (Nat.mul_le_mul_right _ ha2)
  rw [Fin.sum_univ_three]
  exact_mod_cast hn

/-- Each of the twelve marks costs at most one copy of the three heights
and 11² copies of the sum of the absolute integer coefficients. -/
theorem contact_discrepancy :
    ∃ B : ℝ, ∀ (u : Fin 3 → ℚ) (n : Fin 3 → ℤ) (s : Finset ℕ),
      (∀ p ∈ s, p.Prime ∧ ∃ a : Fin 12, discrepancies u n a ≠ 0 ∧
        (p : ℤ) ∣ discrepancies u n a) →
      (∑ p ∈ s, Real.log p) ≤ B + 12 * (∑ i, logHeight₁ (u i)) +
        1452 * (∑ i, ((n i).natAbs : ℝ)) := by
  refine ⟨∑ a, markCost a, ?_⟩
  intro u n s hs
  let d (a : Fin 12) := if discrepancies u n a = 0 then 1 else (discrepancies u n a).natAbs
  have hd (a : Fin 12) : 0 < d a := by
    unfold d
    split
    · exact Nat.one_pos
    · exact Int.natAbs_pos.mpr (by assumption)
  have cover : ∀ p ∈ s, p.Prime ∧ ∃ a, p ∣ d a := by
    intro p hp
    obtain ⟨hprime, a, ha, hdiv⟩ := hs p hp
    refine ⟨hprime, a, ?_⟩
    simpa [d, ha] using Int.natAbs_dvd_natAbs.mpr hdiv
  have price (a : Fin 12) :
      Real.log (d a) ≤ logHeight₁ (ratSample u a) + ((intSample n a).natAbs : ℝ) := by
    by_cases ha : discrepancies u n a = 0
    · simpa [d, ha] using add_nonneg (zero_le_logHeight₁ (ratSample u a))
        (Nat.cast_nonneg (α := ℝ) (intSample n a).natAbs)
    · refine HqqContact.estimate (q := ratSample u a) (n := intSample n a) ha (hd a) ?_
      change d a ∣ (discrepancies u n a).natAbs
      simp [d, ha]
  refine (log_cover s d hd cover).trans ?_
  calc
    _ ≤ ∑ a : Fin 12, (markCost a + (∑ i, logHeight₁ (u i)) +
        121 * (∑ i, ((n i).natAbs : ℝ))) :=
      Finset.sum_le_sum fun a _ =>
        (price a).trans (add_le_add (sample_height u a) (sample_size n a))
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      ring

end Hqq17

end

-- Rational.Costs
section

/-! Quantitative cost of incorrect interpolation at twelve marks. -/
namespace Hqq17

open Height MvPolynomial
noncomputable section

def SimpleTest (u : Fin 3 → ℚ) (n : Fin 3 → ℤ) (t : Fin 2 → ℚ) : Prop :=
  ∀ p ∈ contacts t ∅, ∃ a, touched t a p ∧ (p : ℤ) ∣ discrepancies u n a

def RadicalEstimate (P : MvPolynomial (Fin 3) ℚ) (C : ℝ) : Prop :=
  ∀ t : Fin 2 → ℚ, clearMarks t → eval ![t 0,t 1,1] P ≠ 0 →
    (19/2 : ℝ) * (logHeight₁ (t 0) + logHeight₁ (t 1)) ≤
      C + ∑ p ∈ markSupport 12 t, Real.log p

theorem usable_contact {u : Fin 3 → ℚ} {n : Fin 3 → ℤ} {t : Fin 2 → ℚ}
    (hs : SimpleTest u n t) (p : ℕ) (hp : p ∈ contacts t (exactMarks u n)) :
    p.Prime ∧ ∃ a, discrepancies u n a ≠ 0 ∧ (p : ℤ) ∣ discrepancies u n a := by
  classical
  obtain ⟨h,h25,hc,hd,hbad⟩ := Finset.mem_filter.mp hp
  have hpr : p.Prime := by
    obtain ⟨i,_,ha⟩ := Finset.mem_biUnion.mp h
    obtain ⟨a,_,hb⟩ := Finset.mem_biUnion.mp ha
    exact Nat.prime_of_mem_primeFactors hb
  have h0 : p ∈ contacts t ∅ := Finset.mem_filter.mpr ⟨h,h25,hc,hd,by simp⟩
  obtain ⟨a,ha,had⟩ := hs p h0
  exact ⟨hpr,a,fun he => hbad a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩) ha,had⟩

theorem discrepancy_cost {P : MvPolynomial (Fin 3) ℚ} {C : ℝ} (h : RadicalEstimate P C) :
    ∃ B : ℝ, ∀ (u : Fin 3 → ℚ) (n : Fin 3 → ℤ) (t : Fin 2 → ℚ),
      clearMarks t → eval ![t 0,t 1,1] P ≠ 0 → SimpleTest u n t →
      (¬ ∀ i, u i = (n i : ℚ)) →
      4 * (logHeight₁ (t 0) + logHeight₁ (t 1)) ≤
        B + 12 * (∑ i, logHeight₁ (u i)) + 1452 * (∑ i, ((n i).natAbs : ℝ)) := by
  obtain ⟨A,hs⟩ := simple_contacts
  obtain ⟨D,hd⟩ := contact_discrepancy
  refine ⟨2*C+A+D,?_⟩
  intro u n t h0 he ht hne
  have h₁ := h t h0 he
  have h₂ := hs t _ h0 (exact_card hne)
  have h₃ := hd u n _ (usable_contact ht)
  linarith only [h₁,h₂,h₃]

/-- A uniform lower bound for the slope heights forces equality.
The linear cost of the integer indices is absorbed by their squares. -/
theorem force_integral {P : MvPolynomial (Fin 3) ℚ} {C : ℝ} (h : RadicalEstimate P C) :
    ∃ B : ℝ, ∀ (u : Fin 3 → ℚ) (n : Fin 3 → ℤ) (t : Fin 2 → ℚ),
      clearMarks t → eval ![t 0,t 1,1] P ≠ 0 → SimpleTest u n t →
      B + 3 * (∑ i, logHeight₁ (u i)) + (∑ i, ((n i).natAbs : ℝ)^2) ≤
        logHeight₁ (t 0) + logHeight₁ (t 1) → ∀ i, u i = (n i : ℚ) := by
  obtain ⟨D,hd⟩ := discrepancy_cost h
  refine ⟨|D|+1000000,?_⟩
  intro u n t ht he hs hh
  by_contra hn
  have hcost := hd u n t ht he hs hn
  have hb := Finset.sum_nonneg (s := Finset.univ) (fun i _ => sq_nonneg (2*((n i).natAbs:ℝ)-363))
  simp only [sub_sq, mul_pow, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hb
  rw [Nat.cast_ofNat] at hb
  linarith only [hb,hh,hcost,le_abs_self D,abs_nonneg D]

end
end Hqq17

end

-- Rational.Exception
section

/-!
A single affine point of the complement controls which parallel lines can
lie in the exceptional locus. The bound need not be effective or depend
on the final cutoff. All slopes on each remaining line except a finite
set avoid the exceptional locus.
-/

namespace Hqq17
open Height MvPolynomial

private theorem affine_point {P : MvPolynomial (Fin 3) ℚ} {d : ℕ}
    (hp : P ≠ 0) (hh : P.IsHomogeneous d) :
    ∃ x y : ℚ, eval ![x,y,1] P ≠ 0 := by
  obtain ⟨v,hv⟩ : ∃ v : Fin 3 → ℚ, eval v (P * X 2) ≠ 0 := by
    by_contra! hn
    apply (mul_ne_zero hp (X_ne_zero (2 : Fin 3)))
    exact MvPolynomial.funext (fun v => by rw [map_zero,hn])
  rw [map_mul, eval_X] at hv
  obtain ⟨hpv,hv2⟩ := mul_ne_zero_iff.mp hv
  refine ⟨(v 2)⁻¹ * v 0, (v 2)⁻¹ * v 1, ?_⟩
  have he : ![(v 2)⁻¹ * v 0,(v 2)⁻¹ * v 1,1] = (v 2)⁻¹ • v := by
    funext i
    fin_cases i <;> simp [hv2]
  rw [he,hh.eval_smul]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hv2)) hpv

private theorem line_finite (P : MvPolynomial (Fin 3) ℚ)
    (v : ℚ → Fin 3 → ℚ) (f : Fin 3 → Polynomial ℚ)
    (hv : ∀ t i, Polynomial.eval t (f i) = v t i)
    (t₀ : ℚ) (h : eval (v t₀) P ≠ 0) :
    Set.Finite {t | eval (v t) P = 0} := by
  let q := aeval f P
  have he (t : ℚ) : Polynomial.eval t q = eval (v t) P := by
    unfold q
    clear q h
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb => rw [map_add,Polynomial.eval_add,ha,hb,map_add]
    | mul_X a i ha => rw [map_mul,Polynomial.eval_mul,ha,aeval_X,hv,map_mul,eval_X]
  by_contra hn
  have hz : q = 0 := Polynomial.eq_of_infinite_eval_eq q 0 (by
    simpa only [he,Polynomial.eval_zero] using (show Set.Infinite {t | eval (v t) P = 0} from hn))
  exact h (by rw [← he,hz,Polynomial.eval_zero])

theorem exception_bound {P : MvPolynomial (Fin 3) ℚ} {d : ℕ}
    (hp : P ≠ 0) (hh : P.IsHomogeneous d) :
    ∃ B : ℝ, ∀ A : ℚ, B ≤ logHeight₁ A →
      Set.Finite {t : ℚ | eval ![t,t+A,1] P = 0} := by
  obtain ⟨x,y,hxy⟩ := affine_point hp hh
  have hf := line_finite P (fun A => ![x,x+A,1])
    ![Polynomial.C x,Polynomial.C x + Polynomial.X,1]
    (fun t i => by fin_cases i <;> simp) (y-x) (by simpa using hxy)
  obtain ⟨B,hB⟩ := (hf.image logHeight₁).bddAbove
  refine ⟨B+1,fun A hA => ?_⟩
  have hn : eval ![x,x+A,1] P ≠ 0 := by
    intro he
    have hle : logHeight₁ A ≤ B := hB ⟨A,he,rfl⟩
    linarith
  exact line_finite P (fun t => ![t,t+A,1])
    ![Polynomial.X,Polynomial.X + Polynomial.C A,1]
    (fun t i => by fin_cases i <;> simp) x hn

end Hqq17

end

-- Rational.Amplifier.Pair
section

/-!
The two-variable high-power estimate in the project's formulation of
Sun, Lemma 2.2. We use `HqqContactHeightAux.signed_abc`, the signed reduction
of the Goldbach port of OpenAI/math in `HqqContactHeight`.

Write r = u/v and w = u^24 + v^24. Applying ABC to the reduced numerator
and negative denominator of r^24 removes the common factor at the outset.
The remaining term is the numerator of r^24 + 1 = w/v^24. Its primes
therefore come from the numerator of w and the denominator of v.
-/

namespace Hqq17.Amplifier

open Height HqqContactHeightAux

private theorem add_one_num (q : ℚ) : q.num - -(q.den : ℤ) = (q + 1).num := by
  have hd : (q + 1).den = q.den := by
    simpa only [Int.cast_one] using Rat.add_intCast_den q 1
  apply Int.cast_injective (α := ℚ)
  rw [← Rat.mul_den_eq_num (q + 1), hd, add_mul, Rat.mul_den_eq_num]
  simp

/-- A bound for the log height of q from any positive multiple N of
the radical of the three integers in the signed ABC relation. -/
private theorem rational_abc {K : ℝ} (hk : 0 < K) (habc : SignedBound K)
    {q : ℚ} (hq : q ≠ 0) (h1 : q + 1 ≠ 0) {N : ℕ} (hN : 0 < N)
    (support : ∀ p : ℕ, p.Prime → p ∣ q.num.natAbs * q.den * (q + 1).num.natAbs → p ∣ N) :
    logHeight₁ q ≤ Real.log K + (1 + (1 : ℝ)/6) * Real.log N := by
  have hd : (q.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr q.den_nz
  have hs := habc q.num (-(q.den : ℤ)) (Rat.num_ne_zero.mpr hq) (neg_ne_zero.mpr hd)
    (by rw [add_one_num]; exact Rat.num_ne_zero.mpr h1)
  rw [Int.gcd_eq_natAbs, Int.natAbs_neg, Int.natAbs_natCast, q.reduced.gcd_eq_one,
    Nat.cast_one, one_mul, add_one_num] at hs
  have hr : rad (q.num.natAbs * q.den * (q + 1).num.natAbs) ≤ N := by
    apply Nat.le_of_dvd hN
    apply (Nat.prod_primeFactors_dvd_iff hN.ne').mpr
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    exact Nat.mem_primeFactors.mpr
      ⟨hprime, support p hprime (Nat.dvd_of_mem_primeFactors hp), hN.ne'⟩
  have hm : 0 < (↑(max q.num.natAbs q.den) : ℝ) :=
    Nat.cast_pos.mpr (q.den_pos.trans_le (le_max_right _ _))
  have hpow := hs.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hr) (by norm_num)) hk.le)
  have hlog := Real.log_le_log hm hpow
  rw [Real.log_mul hk.ne' (by positivity), Real.log_rpow (Nat.cast_pos.mpr hN)] at hlog
  rwa [Rat.logHeight₁_eq_log_max]

private theorem numerator_dvd {r v w : ℚ} (hv : v ≠ 0) (he : (r^24 + 1) * v^24 = w) :
    (r^24 + 1).num.natAbs ∣ w.num.natAbs * v.den^24 := by
  have hv' := pow_ne_zero 24 hv
  rw [(eq_div_iff hv').mpr he, div_eq_mul_inv]
  have hd : (w * (v^24)⁻¹).num ∣ w.num * ((v^24)⁻¹).num :=
    ⟨_, Rat.num_mul_num_eq_num_mul_gcd _ _⟩
  have h := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_mul, Rat.num_inv, Int.natAbs_mul,
    Int.natAbs_sign_of_ne_zero (Rat.num_ne_zero.mpr hv'), one_mul, Int.natAbs_natCast,
    Rat.den_pow] at h
  exact h

private theorem log_num_le {q : ℚ} (hq : q ≠ 0) :
    Real.log q.num.natAbs ≤ logHeight₁ q := by
  rw [Rat.logHeight₁_eq_log_max]
  exact Real.log_le_log (Nat.cast_pos.mpr (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hq)))
    (Nat.cast_le.mpr (le_max_left _ _))

private theorem log_den_le (q : ℚ) : Real.log q.den ≤ logHeight₁ q := by
  rw [Rat.logHeight₁_eq_log_max]
  exact Real.log_le_log (Nat.cast_pos.mpr q.den_pos) (Nat.cast_le.mpr (le_max_right _ _))

/-- The two perfect powers in the ABC relation cost only 2 h(r) in
the logarithm of the radical. The left hand side retains all 24 copies. -/
private theorem ratio_bound {K : ℝ} (hk : 0 < K) (habc : SignedBound K)
    {r v w : ℚ} (hr : r ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (he : (r^24 + 1) * v^24 = w) :
    24 * logHeight₁ r ≤ Real.log K +
      (1 + (1 : ℝ)/6) * (2 * logHeight₁ r + logHeight₁ w + logHeight₁ v) := by
  have h1 : r^24 + 1 ≠ 0 := left_ne_zero_of_mul (he.symm ▸ hw)
  have hrn := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hr)
  have hwn := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hw)
  have hN := Nat.mul_pos (Nat.mul_pos hrn r.den_pos) (Nat.mul_pos hwn v.den_pos)
  have estimate := rational_abc hk habc (pow_ne_zero 24 hr) h1 hN (by
    intro p hp hd
    rw [Rat.num_pow, Int.natAbs_pow, Rat.den_pow, ← mul_pow] at hd
    apply hp.dvd_mul.mpr
    rcases hp.dvd_mul.mp hd with h | h
    · exact Or.inl (hp.dvd_of_dvd_pow h)
    · right
      rcases hp.dvd_mul.mp (h.trans (numerator_dvd hv he)) with hn | hd
      · exact dvd_mul_of_dvd_left hn _
      · exact dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hd) _)
  rw [logHeight₁_pow, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at estimate
  linarith only [estimate, log_num_le hr, log_den_le r, log_num_le hw, log_den_le v]

/-- Since v^24 = w / (r^24 + 1), its height is bounded by h(w) + 24 h(r)
up to the fixed cost of adding one. This absorbs the h(v) in the radical. -/
private theorem pair_ne_zero {K : ℝ} (hk : 0 < K) (habc : SignedBound K)
    {u v : ℚ} (hu : u ≠ 0) (hv : v ≠ 0) :
    logHeight₁ u + logHeight₁ v ≤
      |Real.log K| + (totalWeight ℚ : ℝ) * Real.log 2 + logHeight₁ (u^24 + v^24) := by
  let r := u / v
  let w := u^24 + v^24
  have hr : r ≠ 0 := div_ne_zero hu hv
  have even24 : Even (24 : ℕ) := by decide
  have hw : 0 < w := add_pos (even24.pow_pos hu) (even24.pow_pos hv)
  have he : (r^24 + 1) * v^24 = w := by
    unfold r w
    rw [add_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hv), one_mul]
  have h1 : r^24 + 1 ≠ 0 := left_ne_zero_of_mul (he.symm ▸ hw.ne')
  have ratio := ratio_bound hk habc hr hv hw.ne' he
  have hy := logHeight₁_mul_le w (r^24 + 1)⁻¹
  have hy' : w * (r^24 + 1)⁻¹ = v^24 := by
    rw [← he, mul_comm _ (v^24), mul_assoc, mul_inv_cancel₀ h1, mul_one]
  rw [hy', logHeight₁_inv, logHeight₁_pow, Nat.cast_ofNat] at hy
  have hs := logHeight₁_add_le (r^24) 1
  rw [logHeight₁_pow, Nat.cast_ofNat, logHeight₁_one] at hs
  have hx := logHeight₁_mul_le r v
  rw [show r * v = u from div_mul_cancel₀ u hv] at hx
  have hc : 0 ≤ (totalWeight ℚ : ℝ) * Real.log 2 := by positivity
  change _ ≤ _ + logHeight₁ w
  linarith only [ratio, hx, hy, hs, hc, le_abs_self (Real.log K), abs_nonneg (Real.log K),
    zero_le_logHeight₁ w, zero_le_logHeight₁ v, zero_le_logHeight₁ r]

theorem pair_height : ∃ C : ℝ, ∀ u v : ℚ,
    logHeight₁ u + logHeight₁ v ≤ C + logHeight₁ (u^24 + v^24) := by
  obtain ⟨K, hk, habc⟩ := signed_abc
  let C := |Real.log K| + (totalWeight ℚ : ℝ) * Real.log 2
  have hc : 0 ≤ C := by unfold C; positivity
  refine ⟨C, fun u v => ?_⟩
  rcases eq_or_ne u 0 with rfl | hu
  · rw [logHeight₁_zero, zero_add, zero_pow (by decide : 24 ≠ 0), zero_add,
      logHeight₁_pow, Nat.cast_ofNat]
    linarith only [hc, zero_le_logHeight₁ v]
  rcases eq_or_ne v 0 with rfl | hv
  · rw [logHeight₁_zero, add_zero, zero_pow (by decide : 24 ≠ 0), add_zero,
      logHeight₁_pow, Nat.cast_ofNat]
    linarith only [hc, zero_le_logHeight₁ u]
  exact pair_ne_zero hk habc hu hv

end Hqq17.Amplifier

end

-- Rational.Amplifier
section

/-!
Iterate the two-variable estimate of `Amplifier.pair_height` (the project's
Sun Lemma 2.2 argument) starting at the constant 1. Raising the previous
value to the 24th power preserves its lower bound, and the new coordinate
contributes a nonnegative 24th power. Each step adds the same height error.
-/

namespace Hqq17

open Height MvPolynomial

structure HeightMap (n : ℕ) where
  P : MvPolynomial (Fin n) ℤ
  C : ℝ
  positive : ∀ x : Fin n → ℚ, 1 ≤ aeval x P
  high : ∀ x : Fin n → ℚ, (∑ i, logHeight₁ (x i)) ≤ C + logHeight₁ (aeval x P)

theorem high_map (n : ℕ) : Nonempty (HeightMap n) := by
  obtain ⟨B, pair⟩ := Amplifier.pair_height
  induction n with
  | zero =>
    exact ⟨⟨1, 0, by simp, by simp⟩⟩
  | succ n ih =>
    obtain ⟨M⟩ := ih
    let P : MvPolynomial (Fin (n + 1)) ℤ :=
      (rename Fin.castSucc M.P)^24 + (X (Fin.last n))^24
    have eval_step (x : Fin (n + 1) → ℚ) :
        aeval x P = (aeval (x ∘ Fin.castSucc) M.P)^24 + (x (Fin.last n))^24 := by
      unfold P
      rw [map_add, map_pow, aeval_rename, map_pow, aeval_X]
    refine ⟨⟨P, M.C + B, ?_, ?_⟩⟩
    · intro x
      rw [eval_step]
      exact le_add_of_le_of_nonneg (one_le_pow₀ (M.positive _))
        ((by decide : Even (24 : ℕ)).pow_nonneg _)
    · intro x
      rw [eval_step, Fin.sum_univ_castSucc]
      have h := M.high (x ∘ Fin.castSucc)
      have hp := pair (aeval (x ∘ Fin.castSucc) M.P) (x (Fin.last n))
      simp only [Function.comp_apply] at h
      linarith only [h, hp]

end Hqq17

end

-- Rational.Gap
section

/-!
A polynomial gap for the two marked fibres. The quadratic-field coordinate
estimate comes from `HqqGrowth.coordinates` and `HqqCurve.rational_coordinates`
in the denominator guard. The high-power estimate is `Amplifier.pair_height`.

After reindexing the height map, raise its value to a power k to cover the
coordinate coefficients. One more application of the two-variable estimate
with a large constant integer absorbs all additive errors uniformly.
-/

namespace Hqq17

open Height MvPolynomial HqqGlobal HqqField

noncomputable def allCoords (u : Fin 3 → ℚ) (P : Fin 3 → G) : Fin 3 ⊕ (Fin 3 × Bool) → ℚ :=
  Sum.elim u (fun i => if i.2 then ((P i.1).xRep 0).re else ((P i.1).xRep 0).im)

/-- Use the same integer coefficient for each rational coordinate, and
allow one constant term for each of the three points. -/
private theorem coordinate_cost :
    ∃ k : ℕ, ∀ (u : Fin 3 → ℚ) (P : Fin 3 → G),
      3 * (∑ i, logHeight₁ (u i)) + (∑ i, (P i).naiveHeight) ≤
        (k : ℝ) * (3 + ∑ i, logHeight₁ (allCoords u P i)) := by
  obtain ⟨L, _, hc⟩ := HqqGrowth.coordinates HqqField.D
  obtain ⟨k, hk⟩ := exists_nat_gt (max 3 L)
  have hk3 := (le_max_left 3 L).trans hk.le
  have hkL := (le_max_right 3 L).trans hk.le
  refine ⟨k, fun u P => ?_⟩
  let Y (i : Fin 3) :=
    logHeight₁ ((P i).xRep 0).re + logHeight₁ ((P i).xRep 0).im
  have hsum : (∑ i, logHeight₁ (allCoords u P i)) =
      (∑ i, logHeight₁ (u i)) + ∑ i, Y i := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    rfl
  have hpoint (i : Fin 3) : (P i).naiveHeight ≤ (k : ℝ) * (1 + Y i) := by
    let z := (P i).xRep 0
    calc
      _ = logHeight₁ ((z.re : K) + (z.im : K) * HqqField.D) := by
        rw [WeierstrassCurve.Affine.Point.naiveHeight_eq_logHeight₁,
          ← HqqCurve.rational_coordinates z]
      _ ≤ L * (1 + logHeight₁ z.re + logHeight₁ z.im) := hc _ _
      _ ≤ (k : ℝ) * (1 + Y i) := by
        rw [add_assoc]
        exact mul_le_mul_of_nonneg_right hkL (add_nonneg zero_le_one
          (add_nonneg (zero_le_logHeight₁ _) (zero_le_logHeight₁ _)))
  have hP := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpoint i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_one] at hP
  have hu : 0 ≤ ∑ i, logHeight₁ (u i) := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  rw [hsum]
  linarith only [hP, mul_le_mul_of_nonneg_right hk3 hu]

private theorem large_integer (A : ℝ) :
    ∃ N : ℕ, 12 < (N : ℚ) ∧ A ≤ logHeight₁ (N : ℚ) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max 12 (Real.exp A))
  have hx := (le_max_right 12 (Real.exp A)).trans_lt hN
  have hn := (Real.exp_pos A).trans hx
  let _ : NeZero N := ⟨(Nat.cast_pos.mp hn).ne'⟩
  refine ⟨N, ?_, ?_⟩
  · exact_mod_cast (le_max_left 12 (Real.exp A)).trans_lt hN
  · rw [Rat.logHeight₁_natCast]
    exact ((Real.lt_log_iff_exp_lt hn).mpr hx).le

/-- For a height map Q with error C use (Q^k)^24 + N^24. The contribution
h(N) covers k C, the error of the final pair, and the prescribed offset. -/
private theorem scaled_height (ι : Type) [Fintype ι] (k : ℕ) (A : ℝ) :
    ∃ R : MvPolynomial ι ℤ, ∀ x : ι → ℚ, 12 < aeval x R ∧
      A + (k : ℝ) * (∑ i, logHeight₁ (x i)) ≤ logHeight₁ (aeval x R) := by
  let e := (Fintype.equivFin ι).symm
  obtain ⟨M⟩ := high_map (Fintype.card ι)
  obtain ⟨C, pair⟩ := Amplifier.pair_height
  obtain ⟨N, hN, hn⟩ := large_integer (A + (k : ℝ) * M.C + C)
  refine ⟨((rename e M.P)^k)^24 + (N : MvPolynomial ι ℤ)^24, fun x => ?_⟩
  rw [map_add, map_pow, map_pow, aeval_rename, map_pow, map_natCast]
  constructor
  · have hpow : (N : ℚ) ≤ (N : ℚ)^24 :=
      le_self_pow₀ (by linarith only [hN]) (by decide)
    exact (hN.trans_le hpow).trans_le
      (le_add_of_nonneg_left ((by decide : Even (24 : ℕ)).pow_nonneg _))
  · have h := M.high (x ∘ e)
    simp only [Function.comp_apply] at h
    rw [e.sum_comp (fun i => logHeight₁ (x i))] at h
    have hp := pair ((aeval (x ∘ e) M.P)^k) (N : ℚ)
    rw [logHeight₁_pow] at hp
    linarith only [hp, hn, mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) k)]

/-- The gap is the difference of the two parameters. Include the archimedean
subtraction error in the offset before applying the polynomial estimate. -/
theorem large_gap (B : ℝ) :
    ∃ R : MvPolynomial (Fin 3 ⊕ (Fin 3 × Bool)) ℤ, ∀ (u : Fin 3 → ℚ) (P : Fin 3 → G),
      12 < aeval (allCoords u P) R ∧
      B ≤ logHeight₁ (aeval (allCoords u P) R) ∧
      ∀ t : Fin 2 → ℚ, t 1 = t 0 + aeval (allCoords u P) R →
        B + 3 * (∑ i, logHeight₁ (u i)) + (∑ i, (P i).naiveHeight) ≤
          logHeight₁ (t 0) + logHeight₁ (t 1) := by
  obtain ⟨k, cost⟩ := coordinate_cost
  let E := (totalWeight ℚ : ℝ) * Real.log 2
  obtain ⟨R, hR⟩ := scaled_height (Fin 3 ⊕ (Fin 3 × Bool)) k (B + E + (k : ℝ) * 3)
  refine ⟨R, fun u P => ?_⟩
  obtain ⟨hsize, hh⟩ := hR (allCoords u P)
  refine ⟨hsize, ?_, ?_⟩
  · have hsum : 0 ≤ ∑ i, logHeight₁ (allCoords u P i) :=
      Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
    have he : 0 ≤ E := by unfold E; positivity
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
    linarith only [hh, he, hk, mul_nonneg hk hsum]
  · intro t ht
    have hd := logHeight₁_sub_le (t 1) (t 0)
    rw [show t 1 - t 0 = aeval (allCoords u P) R by rw [ht, add_sub_cancel_left]] at hd
    unfold E at hh
    linarith only [hh, hd, cost u P]

end Hqq17

end

-- Rational.Frame
section

/-!
Choice of a generator and a fixed height amplifier before seeing any
input or cutoff. The generator argument is adapted from the verified
HqqDenominatorGuard.Progressions, HqqProjection.fixed.
-/

namespace Hqq17

open HqqGlobal HqqField Height MvPolynomial
noncomputable section

abbrev GapPolynomial := MvPolynomial (Fin 3 ⊕ (Fin 3 × Bool)) ℤ

structure Base where
  m : ℤ
  Q : G
  generated : Generated m Q
  infinite : ¬IsOfFinAddOrder Q
  doubled : ∃ T : G, T+T = Q
  growth : ∀ n : ℤ, (n.natAbs : ℝ)^2 ≤ (n • Q).naiveHeight

private theorem nontorsion_mul {Q : G} (h : ¬ IsOfFinAddOrder Q)
    {c : ℤ} (hc : c ≠ 0) : ¬ IsOfFinAddOrder (c • Q) := by
  apply injective_zsmul_iff_not_isOfFinAddOrder.mp
  intro a b he
  change a • c • Q = b • c • Q at he
  rw [← mul_smul,← mul_smul] at he
  exact mul_right_cancel₀ hc (injective_zsmul_iff_not_isOfFinAddOrder.mpr h he)

/-- An additional fixed integer factor may be imposed on the image. -/
theorem base_exists (M : ℤ) (hM : M ≠ 0) : ∃ b : Base, M ∣ b.m := by
  obtain ⟨m,P,_,hp,hg⟩ := HqqCurve.rank_one
  have hP := nontorsion_mul (Q := P) hp (mul_ne_zero (show (2 : ℤ) ≠ 0 by decide) hM)
  obtain ⟨k,hk,he⟩ := HqqGrowth.quadratic _ hP
  let Q : G := k • ((2:ℤ)*M) • P
  have hgen : Generated ((k*(2*M))*(m:ℤ)) Q := by
    have hg' := HqqCurve.multiply hg (k*(2*M))
    rw [mul_smul k (2*M) P] at hg'
    exact hg'
  have hd : ∃ T : G, T+T = Q := by
    refine ⟨k • M • P,?_⟩
    change k • M • P + k • M • P = k • ((2:ℤ)*M) • P
    rw [mul_smul,two_zsmul,zsmul_add]
  refine ⟨⟨_,Q,hgen,nontorsion_mul hP hk,hd,he⟩,?_⟩
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_left M 2) k) m

def offset (R : GapPolynomial) (u : Fin 3 → ℚ) (N : Fin 3 → G) : ℚ :=
  aeval (allCoords u N) R

def lines (η A : ℚ) : Fin 2 → ℚ := ![η,η+A]

def outside (P : MvPolynomial (Fin 3) ℚ) (η A : ℚ) : Prop :=
  clearMarks (lines η A) ∧ eval ![η,η+A,1] P ≠ 0

structure Frame where
  P : MvPolynomial (Fin 3) ℚ
  R : GapPolynomial
  size : ∀ u N, 12 < offset R u N
  avoid : ∀ u N, Set.Finite {η : ℚ | eval ![η,η + offset R u N,1] P = 0}
  sound : ∀ (b : Base) (u : Fin 3 → ℚ) (n : Fin 3 → ℤ) (η : ℚ),
    let A := offset R u (fun i => n i • b.Q)
    outside P η A → SimpleTest u n (lines η A) → ∀ i, u i = (n i : ℚ)

theorem frame_of_radical {P : MvPolynomial (Fin 3) ℚ} {d : ℕ} {C : ℝ}
    (hp : P ≠ 0) (hh : P.IsHomogeneous d) (h : RadicalEstimate P C) :
    Nonempty Frame := by
  obtain ⟨B, hb⟩ := exception_bound hp hh
  obtain ⟨D, hd⟩ := force_integral h
  obtain ⟨R, hr⟩ := large_gap (max B D)
  refine ⟨⟨P,R,fun u N => (hr u N).1,fun u N =>
    hb _ ((le_max_left _ _).trans (hr u N).2.1),?_⟩⟩
  intro b u n η A hout ht
  let N := fun i => n i • b.Q
  refine hd u n _ hout.1 hout.2 ht ?_
  exact le_trans (add_le_add (add_le_add_left (le_max_right B D) _)
    (Finset.sum_le_sum fun i _ => b.growth (n i))) ((hr u N).2.2 (lines η A) rfl)

end
end Hqq17

end

-- Rational.Anchor.Sound
section

/-!
The second half of Sun, hexagon:2612.05565v1, Lemma 4.2.
Adapted from `HqqGlobal.clear_den` and `HqqGlobal.side` in the trusted
HqqDenominatorGuard.Congruences. We work over a general ultrametric field,
so the prime need not split. Clearing the rational denominator before
subtracting the two congruences avoids assuming it is a local unit.
-/

namespace Hqq17.Anchor

open HqqField HqqGlobal HqqShort
open scoped Classical

variable {F : Type*} [NormedField F] [CharZero F] [IsUltrametricDist F]

private theorem clear_ratio (q : ℚ) {x y : F} (hx : 0 < ‖x‖) (hl : ‖y/x - q‖ < 1) :
    ‖(q.den : F)*y - (q.num : F)*x‖ < ‖x‖ := by
  have h : (q.den : F) * (q : F) = q.num := by
    exact_mod_cast (congrArg (fun z : ℚ => (z : F)) (Rat.den_mul_eq_num q))
  have he : (q.den : F)*y - (q.num : F)*x = q.den*((y/x - q)*x) := by
    rw [← h, sub_mul, div_mul_cancel₀ _ (norm_pos_iff.mp hx)]
    ring
  rw [he]
  exact unit_lt (IsUltrametricDist.norm_natCast_le_one F _) (small_mul hl le_rfl hx)

/-- On one side multiply the numerator point by the denominator index
and conversely. The two resulting points coincide. -/
private theorem side (f : K →+* F) (q : ℚ) {H U : G} (h z : ℤ)
    (he : h • U = z • H) (hH : pole H ≠ 0) (hU : pole U ≠ 0)
    (h₀ : ‖f (pole H)‖ < 1) (h₁ : ‖f (pole U)‖ < 1)
    (hl : ‖f (param U / param H) - (q : F)‖ < 1) :
    ‖(q.num : F) * h - (q.den : F) * z‖ < 1 := by
  obtain ⟨dH, hp, hs⟩ := disk_of_pole f hH h₀
  obtain ⟨dU, up, us⟩ := disk_of_pole f hU h₁
  have eq := congrArg (localPoint f) he
  rw [map_zsmul, map_zsmul] at eq
  have hu := (linear_int (d_integral f) up us dU h).2
  rw [eq] at hu
  rw [map_div₀, param_map, param_map] at hl
  exact compare_algebra hp (IsUltrametricDist.norm_intCast_le_one F q.num)
    (IsUltrametricDist.norm_natCast_le_one F q.den)
    (IsUltrametricDist.norm_intCast_le_one F h) (clear_ratio q hp hl) hu
    (linear_int (d_integral f) hp hs dH z).2

/-- The difference of the two cleared congruences is C times the required
integer discrepancy. Only the invertibility of C modulo p is used. -/
theorem sound {p : ℕ} (hp : p.Prime) (f : K →+* F)
    (hf : ∀ m : ℤ, ‖(m : F)‖ < 1 ↔ (p : ℤ) ∣ m)
    (b : Base) (q : ℚ) (h z C n : ℤ) (hC : ¬ (p : ℤ) ∣ C)
    (hr : regular (h • b.Q) (z • b.Q) (h • b.Q - C • b.Q) (z • b.Q - C • (n • b.Q)))
    (he : ∀ j, ‖f (entries q (h • b.Q) (z • b.Q)
      (h • b.Q - C • b.Q) (z • b.Q - C • (n • b.Q)) j)‖ < 1) :
    (p : ℤ) ∣ q.num - (q.den : ℤ) * n := by
  obtain ⟨hH, hU, hV, hW⟩ := hr
  have left := side f q h z (H := h • b.Q) (U := z • b.Q)
    (by rw [← mul_smul h z b.Q, ← mul_smul z h b.Q, mul_comm h z]) hH hU (he 0) (he 1) (by
      rw [← map_ratCast f, ← map_sub]
      exact he 4)
  have right := side (f.comp conjugation) q (h-C) (z-C*n)
    (H := h • b.Q - C • b.Q) (U := z • b.Q - C • (n • b.Q)) (by
      rw [← mul_smul C n b.Q, ← sub_smul z (C*n) b.Q, ← sub_smul h C b.Q,
        ← mul_smul (h-C) (z-C*n) b.Q, ← mul_smul (z-C*n) (h-C) b.Q, mul_comm (h-C)])
    hV hW (he 2) (he 3) (by
      rw [← map_ratCast f, RingHom.comp_apply, ← map_sub]
      exact he 5)
  have hd : (p : ℤ) ∣ C * (q.num - (q.den : ℤ)*n) := by
    apply (hf _).mp
    convert diff_lt left right using 2
    push_cast
    ring
  exact ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd).resolve_left hC

end Hqq17.Anchor

end

-- Rational.Anchor
section

/-!
Single-prime construction for Sun, *17 unknowns for Hilbert's tenth problem
over Q*, hexagon:2612.05565v1, Lemma 5.1. We factor the anchor index at p
instead of estimating the depth of a sequence of formal points. Both points
on one side become multiples of the same formal point, with a unit multiplier
for the anchor. First-order linearity from HqqDenominatorGuard.FormalParameter
then suffices even for the target integer zero.
-/

namespace Hqq17.Anchor

open HqqField HqqGlobal HqqShort
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

/-- The parameter of a unit multiple has the same norm. For a second
multiple whose multiplier is congruent to n times the unit, the quotient
of the parameters reduces to n. -/
private theorem unit_ratio {d : ℚ_[p]} (hd : ‖d‖ ≤ 1) {P : (C d).Point}
    (hP : Disk ‖par P‖ P) (hr : 0 < ‖par P‖) (hs : ‖par P‖ < 1)
    (a c n : ℤ) (ha : ¬ (p : ℤ) ∣ a) (hc : (p : ℤ) ∣ c - a*n) :
    ‖par (c • P) / par (a • P) - (n : ℚ_[p])‖ < 1 := by
  have ea := (linear_int hd hr hs hP a).2
  have ec := (linear_int hd hr hs hP c).2
  have hu : ‖(a : ℚ_[p])‖ = 1 := le_antisymm (Padic.norm_int_le_one a)
    (not_lt.mp (mt Padic.norm_intCast_lt_one_iff.mp ha))
  have he : ‖(a : ℚ_[p]) * par P‖ = ‖par P‖ := by rw [norm_mul, hu, one_mul]
  have he' : ‖par (a • P)‖ = ‖par P‖ := by
    have h := norm_minus (a := (a : ℚ_[p]) * par P) (ea.trans_eq he.symm)
    rwa [sub_sub_cancel, he] at h
  have hpos : 0 < ‖par (a • P)‖ := hr.trans_eq he'.symm
  have ed := small_mul ((Padic.norm_intCast_lt_one_iff (p := p)).mpr hc)
    (le_refl ‖par P‖) hr
  have en := unit_lt (Padic.norm_int_le_one (p := p) n) ea
  rw [div_sub' (norm_pos_iff.mp hpos), norm_div, div_lt_one hpos, he']
  convert diff_lt (smaller ed en) ec using 2
  push_cast
  ring

/-- A formal multiple stays formal under nonzero integer scaling. -/
private theorem formal_multiple (f : K →+* ℚ_[p]) (b : Base) {d m : ℤ}
    (hd : d ≠ 0) (hm : m ≠ 0) (div : d ∣ m) (h : ‖f (pole (d • b.Q))‖ < 1) :
    ‖f (pole (m • b.Q))‖ < 1 := by
  obtain ⟨hs, h₀, h₁⟩ := disk_of_pole f (pole_multiple b.infinite hd) h
  obtain ⟨a, rfl⟩ := div
  apply pole_of_disk f b.infinite hm h₁
  rw [mul_comm d a, mul_smul a d b.Q, map_zsmul (localPoint f) a (d • b.Q)]
  exact (linear_int (d_integral f) h₀ h₁ hs a).1

/-- Write h = d p^e a with a prime to p, and put T = [d p^e]Q. Then H = [a]T
and every admissible U is [c]T for c congruent to a*n modulo p. -/
private theorem one_place (f : K →+* ℚ_[p]) (b : Base) (h n d : ℤ)
    (hd : d ≠ 0) (hh : h ≠ 0) (hdh : d ∣ h) (hf : ‖f (pole (d • b.Q))‖ < 1) :
    ∃ B : ℕ, ∀ z : ℤ, z ≠ 0 → d * (p : ℤ)^B ∣ z - h*n →
      ‖f (pole (h • b.Q))‖ < 1 ∧ ‖f (pole (z • b.Q))‖ < 1 ∧
      ‖f (param (z • b.Q) / param (h • b.Q)) - (n : ℚ_[p])‖ < 1 := by
  obtain ⟨m, rfl⟩ := hdh
  have hp : p.Prime := Fact.out
  have hfin : FiniteMultiplicity (p : ℤ) m :=
    Int.finiteMultiplicity_iff.mpr ⟨by simpa using hp.ne_one, right_ne_zero_of_mul hh⟩
  obtain ⟨a, he, ha⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  let e := multiplicity (p : ℤ) m
  let l := d * (p : ℤ)^e
  have hl : l ≠ 0 := mul_ne_zero hd (pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.ne_zero))
  have hla : d*m = l*a := (congrArg (d * ·) he).trans (mul_assoc _ _ _).symm
  have hdl : d ∣ l := dvd_mul_right _ _
  have ht := formal_multiple f b hd hl hdl hf
  obtain ⟨hs, h₀, h₁⟩ := disk_of_pole f (pole_multiple b.infinite hl) ht
  refine ⟨e + 1, fun z hz hz' => ?_⟩
  rw [pow_succ, ← mul_assoc, hla] at hz'
  obtain ⟨w, hw⟩ := hz'
  let c := a*n + (p : ℤ)*w
  have hzc : z = l*c := by
    change z - l*a*n = l * (p : ℤ) * w at hw
    unfold c
    linear_combination hw
  have hpc : (p : ℤ) ∣ c - a*n := ⟨w, by unfold c; ring⟩
  refine ⟨formal_multiple f b hd hh (dvd_mul_right _ _) hf,
    formal_multiple f b hd hz (hzc.symm ▸ hdl.trans (dvd_mul_right l c)) hf, ?_⟩
  rw [hzc, hla, mul_comm l c, mul_comm l a, mul_smul c l b.Q, mul_smul a l b.Q,
    map_div₀, param_map, param_map, map_zsmul (localPoint f) c (l • b.Q),
    map_zsmul (localPoint f) a (l • b.Q)]
  exact unit_ratio (d_integral f) hs h₀ h₁ a c n ha hpc

/-- Both pairs use the same discrepancy z - h n. Taking the larger of the
two exponents works without any coprimality assumptions on the two orders. -/
theorem complete (f : K →+* ℚ_[p]) (b : Base) (h C n : ℤ) (dPlus dMinus : ℕ)
    (hdPlus : 0 < dPlus) (hdMinus : 0 < dMinus) (hh : h ≠ 0) (hC : h ≠ C)
    (hPlus : (dPlus : ℤ) ∣ h) (hMinus : (dMinus : ℤ) ∣ h - C)
    (hfPlus : ‖f (pole (dPlus • b.Q))‖ < 1) (hfMinus : ‖f (star (pole (dMinus • b.Q)))‖ < 1) :
    ∃ B : ℕ, ∀ z : ℤ, z ≠ 0 → z ≠ C*n → (dPlus : ℤ)*dMinus*(p : ℤ)^B ∣ z-h*n →
      regular (h • b.Q) (z • b.Q) (h • b.Q - C • b.Q) (z • b.Q - C • (n • b.Q)) ∧
      ∀ j, ‖f (entries (n : ℚ) (h • b.Q) (z • b.Q)
        (h • b.Q - C • b.Q) (z • b.Q - C • (n • b.Q)) j)‖ < 1 := by
  have hv := sub_ne_zero.mpr hC
  obtain ⟨r, first⟩ := one_place f b h n dPlus (Int.natCast_ne_zero.mpr hdPlus.ne') hh hPlus
    (by rw [natCast_zsmul]; exact hfPlus)
  obtain ⟨s, second⟩ := one_place (f.comp conjugation) b (h-C) n dMinus
    (Int.natCast_ne_zero.mpr hdMinus.ne') hv hMinus (by rw [natCast_zsmul]; exact hfMinus)
  refine ⟨max r s, fun z hz hzn hdiv => ?_⟩
  have hw := sub_ne_zero.mpr hzn
  obtain ⟨e₀, e₁, e₄⟩ := first z hz
    ((mul_dvd_mul (dvd_mul_right _ _) (pow_dvd_pow _ (le_max_left r s))).trans hdiv)
  obtain ⟨e₂, e₃, e₅⟩ := second (z-C*n) hw (by
    rw [show z-C*n-(h-C)*n = z-h*n by ring]
    exact (mul_dvd_mul (dvd_mul_left _ _) (pow_dvd_pow _ (le_max_right r s))).trans hdiv)
  rw [← mul_smul C n b.Q, ← sub_smul h C b.Q, ← sub_smul z (C*n) b.Q]
  refine ⟨⟨pole_multiple b.infinite hh, pole_multiple b.infinite hz,
    pole_multiple b.infinite hv, pole_multiple b.infinite hw⟩, ?_⟩
  intro j
  fin_cases j
  · exact e₀
  · exact e₁
  · exact e₂
  · exact e₃
  · change ‖f (param (z • b.Q) / param (h • b.Q) - ((n : ℚ) : K))‖ < 1
    rw [map_sub, map_ratCast, Rat.cast_intCast]
    exact e₄
  · change ‖f (star (param ((z-C*n) • b.Q) / param ((h-C) • b.Q)) - ((n : ℚ) : K))‖ < 1
    rw [map_sub, map_ratCast, Rat.cast_intCast]
    exact e₅

end Hqq17.Anchor

end

-- Rational.Packing.Denominators
section

/-!
A field generator of a finite extension need not generate an integral
algebra over the parameter ring. Encode a common denominator into the
same coordinate by translation, after making the generator integral.
-/
namespace Hqq17.Packing
open Polynomial Algebra
open scoped nonZeroDivisors

section
variable {R E : Type} [CommRing R] [Field E] [Algebra R E]

theorem inverse_mem {S : Subalgebra R E} {x : E}
    (hi : IsIntegral S x⁻¹) (hx : x ∈ S) : x⁻¹ ∈ S := by
  by_cases hx0 : x = 0
  · simp [hx0]
  obtain ⟨p,hp,he⟩ := hi
  have ev : aeval x⁻¹ p = 0 := he
  rw [aeval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_smul] at ev
  have hn : p.natDegree ≠ 0 := by
    intro hz
    simp [hz] at ev
  have hh := congrArg (fun a => x^(p.natDegree-1) * a) ev
  have last : x^(p.natDegree-1) * (x⁻¹)^p.natDegree = x⁻¹ := by
    conv_lhs => arg 2; rw [← Nat.sub_add_cancel (show 1 ≤ p.natDegree by omega), pow_succ]
    rw [← mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hx0), one_mul]
  rw [mul_add, last, mul_zero, Finset.mul_sum] at hh
  rw [eq_neg_of_add_eq_zero_right hh]
  apply S.neg_mem
  refine S.sum_mem fun i hi' => ?_
  have hi : i ≤ p.natDegree - 1 := by have := Finset.mem_range.mp hi'; omega
  rw [Algebra.smul_def, mul_left_comm, ← Nat.sub_add_cancel hi, pow_add, mul_assoc,
    inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hx0), mul_one]
  exact S.mul_mem (p.coeff i).property (S.pow_mem hx _)

theorem shift {θ : E} (ht : IsIntegral R θ) (q : R) :
    let S := adjoin R {θ + (algebraMap R E q)⁻¹}
    θ ∈ S ∧ (algebraMap R E q)⁻¹ ∈ S := by
  intro S
  let z : S := ⟨θ + (algebraMap R E q)⁻¹, subset_adjoin rfl⟩
  have hi : IsIntegral S ((z : E) - θ) :=
    (isIntegral_algebraMap (x := z)).sub ht.tower_top
  have he : (z : E) - θ = (algebraMap R E q)⁻¹ := add_sub_cancel_left _ _
  rw [he] at hi
  have hi' := inverse_mem hi (S.algebraMap_mem q)
  exact ⟨by simpa [z] using S.sub_mem z.property hi', hi'⟩

end

section
variable {R E : Type} [CommRing R] [IsDomain R] [Field E] [Algebra R E]

/-- Multiplying by a base denominator clears each element of K[θ]. -/
theorem clear (K : Type) [Field K] [Algebra R K] [IsFractionRing R K] [Algebra K E]
    [IsScalarTower R K E] {θ x : E} (hx : x ∈ adjoin K {θ}) :
    ∃ d : R, d ≠ 0 ∧ algebraMap R E d * x ∈ adjoin R {θ} := by
  let S := adjoin R {θ}
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact ⟨1,one_ne_zero, by simpa using (subset_adjoin (R := R) hx)⟩
  | algebraMap k =>
    obtain ⟨d, a, ha⟩ := IsLocalization.exists_integer_multiple R⁰ k
    refine ⟨d, mem_nonZeroDivisors_iff_ne_zero.mp d.property, ?_⟩
    rw [IsScalarTower.algebraMap_apply R K E, ← map_mul, ← Algebra.smul_def, ← ha]
    rw [← IsScalarTower.algebraMap_apply R K E]
    exact S.algebraMap_mem _
  | add u v _ _ hu hv =>
    obtain ⟨a,ha,hu⟩ := hu
    obtain ⟨b,hb,hv⟩ := hv
    refine ⟨a*b, mul_ne_zero ha hb, ?_⟩
    rw [map_mul, mul_add, mul_right_comm _ _ u, mul_assoc _ _ v]
    exact S.add_mem (S.mul_mem hu (S.algebraMap_mem b)) (S.mul_mem (S.algebraMap_mem a) hv)
  | mul u v _ _ hu hv =>
    obtain ⟨a,ha,hu⟩ := hu
    obtain ⟨b,hb,hv⟩ := hv
    exact ⟨a*b, mul_ne_zero ha hb, by rw [map_mul, mul_mul_mul_comm]; exact S.mul_mem hu hv⟩

end
end Hqq17.Packing

end

-- Rational.Packing.Generator
section

namespace Hqq17.Packing
open Algebra

variable {R K E ι : Type} [CommRing R] [IsDomain R] [Field K] [Field E]
    [Algebra R K] [IsFractionRing R K] [Algebra R E] [Algebra K E] [IsScalarTower R K E]
    [Finite ι]

/-- Work first over the fraction field and make the primitive element integral
by rescaling. -/
theorem generator [CharZero K] (x : ι → E) (h : ∀ i, IsAlgebraic R (x i)) :
    ∃ θ : E, IsIntegral R θ ∧ ∀ i, x i ∈ Algebra.adjoin K {θ} := by
  classical
  let S := IntermediateField.adjoin K (Set.range x)
  have hi : ∀ u ∈ Set.range x, IsIntegral K u := by
    rintro _ ⟨i,rfl⟩
    exact ((IsFractionRing.isAlgebraic_iff R K E).mp (h i)).isIntegral
  have : FiniteDimensional K S := IntermediateField.finiteDimensional_adjoin hi
  obtain ⟨y,hy⟩ := Field.exists_primitive_element K S
  have hy' : IntermediateField.adjoin K {(y:E)} = S := by
    rw [← IntermediateField.lift_adjoin_simple K S y, hy, IntermediateField.lift_top]
  have halg : IsAlgebraic K (y:E) :=
    IntermediateField.isAlgebraic_iff.mp (Algebra.IsAlgebraic.isAlgebraic y)
  obtain ⟨a,ha,ht⟩ := ((IsFractionRing.isAlgebraic_iff R K E).mpr halg).exists_integral_multiple
  refine ⟨a • (y:E),ht,fun i => ?_⟩
  apply Algebra.adjoin_le (R := K) (s := {(y:E)}) (S := Algebra.adjoin K {a • (y:E)}) ?_ ?_
  · rintro v (rfl : v = (y:E))
    have hn : algebraMap R K a ≠ 0 := IsFractionRing.to_map_eq_zero_iff.not.mpr ha
    have hv : a • (y:E) ∈ Algebra.adjoin K {a • (y:E)} := Algebra.subset_adjoin rfl
    have h' := (Algebra.adjoin K {a • (y:E)}).smul_mem hv (algebraMap R K a)⁻¹
    rwa [← algebraMap_smul K a (y:E), inv_smul_smul₀ hn, algebraMap_smul] at h'
  · rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg, hy']
    exact IntermediateField.subset_adjoin K _ (Set.mem_range_self i)

theorem pack [CharZero K] (x : ι → E) (h : ∀ i, IsAlgebraic R (x i)) :
    ∃ z : E, ∀ i, x i ∈ Algebra.adjoin R {z} := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨θ,ht,hx⟩ := generator (K := K) x h
  choose d hd he using fun i => clear (R := R) K (hx i)
  let q := ∏ i, d i
  have hq : q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hd i
  let z := θ + (algebraMap R E q)⁻¹
  let S := Algebra.adjoin R {z}
  obtain ⟨hm,hi⟩ := shift ht q
  have hle : Algebra.adjoin R {θ} ≤ S := Algebra.adjoin_le (Set.singleton_subset_iff.mpr hm)
  have hne : algebraMap R E q ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply R K E, map_ne_zero_iff _ (RingHom.injective _)]
    exact IsFractionRing.to_map_eq_zero_iff.not.mpr hq
  refine ⟨z,fun i => ?_⟩
  obtain ⟨e,he'⟩ : d i ∣ q := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
  have hh : algebraMap R E q * x i ∈ S := by
    rw [he', map_mul, mul_right_comm]
    exact S.mul_mem (hle (he i)) (S.algebraMap_mem _)
  simpa only [inv_mul_cancel_left₀ hne] using S.mul_mem hi hh

end Hqq17.Packing

end

-- Rational.Packing.Uniform
section

/-!
One extra coordinate, uniformly. The primitive element theorem works over
the field of fractions of the parameter ring in each ultraproduct. The
compactness argument only chooses finitely many *fixed* polynomial maps.
The input and cutoff will enter separately by primitive recursive
specialization of integral coefficients.
-/

namespace Hqq17.Packing
open MvPolynomial Filter
noncomputable section

variable {σ ι T E : Type} [Field E]

def base (x : σ → E) : Subalgebra ℤ E :=
  (aeval x : MvPolynomial σ ℤ →ₐ[ℤ] E).range

def extra (x : σ → E) (z : E) : Option σ → E
  | none => z
  | some i => x i

theorem polynomial {x : σ → E} {z u : E} (hu : u ∈ Algebra.adjoin (base x) {z}) :
    ∃ P : MvPolynomial (Option σ) ℤ, aeval (extra x z) P = u := by
  induction hu using Algebra.adjoin_induction with
  | mem v hv =>
    obtain rfl : v = z := hv
    exact ⟨X none, aeval_X _ _⟩
  | algebraMap r =>
    obtain ⟨p,hp⟩ := r.property
    refine ⟨rename some p, ?_⟩
    rw [aeval_rename]
    exact hp
  | add u v _ _ hu hv =>
    obtain ⟨p,hp⟩ := hu
    obtain ⟨q,hq⟩ := hv
    exact ⟨p+q, by rw [map_add, hp, hq]⟩
  | mul u v _ _ hu hv =>
    obtain ⟨p,hp⟩ := hu
    obtain ⟨q,hq⟩ := hv
    exact ⟨p*q, by rw [map_mul, hp, hq]⟩

theorem field_coordinate [CharZero E] [Finite ι] (x : σ → E) (y : ι → E)
    (h : ∀ i, IsAlgebraic (base x) (y i)) :
    ∃ (z : E) (P : ι → MvPolynomial (Option σ) ℤ), ∀ i, aeval (extra x z) (P i) = y i := by
  let _ := FractionRing.liftAlgebra (base x) E
  obtain ⟨z,hz⟩ := pack (K := FractionRing (base x)) y h
  choose P hP using fun i => polynomial (hz i)
  exact ⟨z,P,hP⟩

abbrev UQ (l : Ultrafilter T) := Germ (l : Filter T) ℚ

def values (l : Ultrafilter T) (x : T → σ → ℚ) (j : σ) : UQ l :=
  ↑(fun t => x t j)

def Algebraic (x : T → σ → ℚ) (y : T → ℚ) : Prop :=
  ∀ l : Ultrafilter T, IsAlgebraic (base (values l x)) (↑y : UQ l)

theorem transfer (l : Ultrafilter T) (x : T → σ → ℚ) (P : MvPolynomial σ ℤ) :
    (↑(fun t => aeval (x t) P) : UQ l) = aeval (values l x) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C]
    exact map_intCast (Germ.coeRingHom (l : Filter T) : (T → ℚ) →+* UQ l) a
  | add P Q hp hq =>
    simp only [map_add]
    rw [← hp, ← hq]
    rfl
  | mul_X P j hp =>
    simp only [map_mul, aeval_X]
    rw [← hp]
    rfl

def Recovered (x : σ → ℚ) (y : ι → ℚ) (P : ι → MvPolynomial (Option σ) ℤ) : Prop :=
  ∃ z : ℚ, ∀ i, aeval (extra x z) (P i) = y i

theorem recover [Finite ι] (x : T → σ → ℚ) (y : T → ι → ℚ)
    (h : ∀ i, Algebraic x (fun t => y t i)) (l : Ultrafilter T) :
    ∃ P, ∀ᶠ t in (l : Filter T), Recovered (x t) (y t) P := by
  obtain ⟨z,P,hP⟩ := field_coordinate (values l x) (values l y) (fun i => h i l)
  refine ⟨P,?_⟩
  induction z using Germ.inductionOn with
  | _ z =>
    have hh : ∀ᶠ t in (l : Filter T), ∀ i, aeval (extra (x t) (z t)) (P i) = y t i := by
      rw [eventually_all]
      intro i
      apply Germ.coe_eq.mp
      rw [transfer l (fun t => extra (x t) (z t))]
      have he : values l (fun t => extra (x t) (z t)) = extra (values l x) (z : UQ l) := by
        funext j
        cases j <;> rfl
      rw [he]
      exact hP i
    exact hh.mono fun t ht => ⟨z t,ht⟩

/-- If no finite collection of formulas sufficed, take an ultrafilter of
counterexamples which eventually defeats each individual formula. -/
theorem uniform [Finite ι] (x : T → σ → ℚ) (y : T → ι → ℚ)
    (h : ∀ i, Algebraic x (fun t => y t i)) :
    ∃ S : Finset (ι → MvPolynomial (Option σ) ℤ), ∀ t, ∃ P ∈ S, Recovered (x t) (y t) P := by
  classical
  by_contra! hf
  choose a ha using hf
  let l := Ultrafilter.of (atTop : Filter (Finset (ι → MvPolynomial (Option σ) ℤ)))
  obtain ⟨P,hP⟩ := recover x y h (Ultrafilter.map a l)
  rw [Ultrafilter.coe_map, eventually_map] at hP
  have hm : ∀ᶠ S in (l : Filter (Finset (ι → MvPolynomial (Option σ) ℤ))), P ∈ S :=
    (eventually_ge_atTop ({P} : Finset _)).filter_mono (Ultrafilter.of_le _)
      |>.mono (fun _ h => h (Finset.mem_singleton_self P))
  obtain ⟨S,hS,h'⟩ := (hm.and hP).exists
  exact ha S P hS h'

end
end Hqq17.Packing

end

-- Rational.Packing.Algebraic
section

namespace Hqq17.Packing
open Filter MvPolynomial

variable {σ T : Type} {x : T → σ → ℚ} {y z : T → ℚ}

namespace Algebraic

theorem var (x : T → σ → ℚ) (i : σ) : Algebraic x (fun t => x t i) := by
  intro l
  let r : base (values l x) := ⟨values l x i,X i,aeval_X _ _⟩
  exact isAlgebraic_algebraMap r

theorem const (q : ℚ) : Algebraic x (fun _ => q) := by
  intro l
  let f := (Germ.coeRingHom (l : Filter T) : (T → ℚ) →+* UQ l)
  have h : (fun _ : T => q) = ((q.num : T → ℚ) / q.den) := by
    ext t
    simp [Rat.num_div_den]
  rw [h, div_eq_mul_inv, Germ.coe_mul, Germ.coe_inv]
  have hn : (↑(q.num : T → ℚ) : UQ l) = (q.num : UQ l) := map_intCast f _
  have hd : (↑(q.den : T → ℚ) : UQ l) = (q.den : UQ l) := map_natCast f _
  rw [hn,hd]
  exact (isAlgebraic_intCast _).mul (IsAlgebraic.inv_iff.mpr (isAlgebraic_natCast _))

theorem add (h : Algebraic x y) (k : Algebraic x z) :
    Algebraic x (fun t => y t + z t) := by
  intro l
  change IsAlgebraic (base (values l x)) (↑(y + z) : UQ l)
  rw [Germ.coe_add]
  exact (h l).add (k l)

theorem sub (h : Algebraic x y) (k : Algebraic x z) :
    Algebraic x (fun t => y t - z t) :=
  fun l => (h l).sub (k l)

theorem mul (h : Algebraic x y) (k : Algebraic x z) :
    Algebraic x (fun t => y t * z t) := by
  intro l
  change IsAlgebraic (base (values l x)) (↑(y * z) : UQ l)
  rw [Germ.coe_mul]
  exact (h l).mul (k l)

theorem neg (h : Algebraic x y) : Algebraic x (fun t => -y t) :=
  fun l => (h l).neg

theorem inv (h : Algebraic x y) : Algebraic x (fun t => (y t)⁻¹) := by
  intro l
  change IsAlgebraic (base (values l x)) (↑(y⁻¹) : UQ l)
  rw [Germ.coe_inv]
  exact IsAlgebraic.inv_iff.mpr (h l)

theorem div (h : Algebraic x y) (k : Algebraic x z) :
    Algebraic x (fun t => y t / z t) := by
  simp only [div_eq_mul_inv]
  exact h.mul k.inv

theorem pow (h : Algebraic x y) (n : ℕ) :
    Algebraic x (fun t => y t ^ n) :=
  fun l => (h l).pow n

theorem root {n : ℕ} (hn : 0 < n) (h : Algebraic x (fun t => y t ^ n)) :
    Algebraic x y :=
  fun l => IsAlgebraic.of_pow hn (h l)

theorem cases {f : T → ℚ} (h : Algebraic x y) (k : Algebraic x z)
    (hs : ∀ t, f t = y t ∨ f t = z t) : Algebraic x f := by
  intro l
  rcases (Ultrafilter.eventually_or ..).mp (Eventually.of_forall hs :
    ∀ᶠ t in (l : Filter T), f t = y t ∨ f t = z t) with he | he
  · rw [Germ.coe_eq.mpr he]
    exact h l
  · rw [Germ.coe_eq.mpr he]
    exact k l

theorem ite (p : T → Prop) [DecidablePred p] (h : Algebraic x y) (k : Algebraic x z) :
    Algebraic x (fun t => if p t then y t else z t) :=
  h.cases k (fun t => by split <;> simp)

theorem eval {ι : Type} {f : T → ι → ℚ} (h : ∀ i, Algebraic x (fun t => f t i))
    (P : MvPolynomial ι ℤ) : Algebraic x (fun t => aeval (f t) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C]
    exact const _
  | add P Q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X P i hp =>
    simp only [map_mul, aeval_X]
    exact hp.mul (h i)

end Algebraic
end Hqq17.Packing

end

-- Rational.Packing.Formula
section

/-!
Algebraic witnesses for coordinate predicates. The chart convention and
polynomial graph constructions are adapted from the verified
HqqDenominatorGuard.ExistentialPredicates. Here each construction also
specifies how to choose its auxiliary witnesses, including on unused
branches, so they can be projected together into a single coordinate.
-/
namespace Hqq17.Formula
open HqqDSL.Chart Hqq17.Packing MvPolynomial

variable {X Y Z : Type} [HqqDSL.Chart X] [HqqDSL.Chart Y] [HqqDSL.Chart Z]
variable {σ T : Type}

def Over (b : T → σ → ℚ) (u : T → X) : Prop :=
  ∀ i : Idx X, Algebraic b (fun t => rep (u t) i)

def Regular (f : X → Y) : Prop :=
  ∀ {σ T : Type} (b : T → σ → ℚ) (u : T → X), Over b u → Over b (fun t => f (u t))

def Witness {ι : Type} (w : X → ι → ℚ) : Prop :=
  ∀ {σ T : Type} (b : T → σ → ℚ) (u : T → X), Over b u →
    ∀ i, Algebraic b (fun t => w (u t) i)

theorem Over.first {b : T → σ → ℚ} {u : T → X × Y} (h : Over b u) :
    Over b (fun t => (u t).1) :=
  fun i => h (.inl i)

theorem Over.second {b : T → σ → ℚ} {u : T → X × Y} (h : Over b u) :
    Over b (fun t => (u t).2) :=
  fun i => h (.inr i)

theorem Over.pair {b : T → σ → ℚ} {u : T → X} {v : T → Y} (h : Over b u) (k : Over b v) :
    Over b (fun t => (u t,v t)) := by
  rintro (i|j)
  · exact h i
  · exact k j

theorem Regular.comp {f : X → Y} {g : Y → Z} (hg : Regular g) (hf : Regular f) :
    Regular (fun x => g (f x)) :=
  fun b u h => hg b _ (hf b u h)

theorem Regular.const (c : Y) : Regular (fun _ : X => c) :=
  fun b _ _ i => Algebraic.const (x := b) (rep c i)

theorem Regular.pair {f : X → Y} {g : X → Z} (hf : Regular f) (hg : Regular g) :
    Regular (fun x => (f x,g x)) := fun b u h => (hf b u h).pair (hg b u h)

theorem Regular.cases {f g w : X → Y} (hf : Regular f) (hg : Regular g)
    (hw : ∀ x, w x = f x ∨ w x = g x) : Regular w :=
  fun b u h i => (hf b u h i).cases (hg b u h i) fun t =>
    (hw (u t)).imp (congrArg (fun y => rep y i)) (congrArg (fun y => rep y i))

def AP (p : X → Prop) : Prop :=
  ∃ β : Type, Finite β ∧ ∃ (P : MvPolynomial (Idx X ⊕ β) ℤ) (w : X → β → ℚ),
    Witness w ∧ (∀ x, p x → aeval (Sum.elim (rep x) (w x)) P = 0) ∧
    ∀ x y, aeval (Sum.elim (rep x) y) P = 0 → p x

namespace AP
variable {p q : X → Prop}

theorem congr (hp : AP p) (h : ∀ x, p x ↔ q x) : AP q :=
  (show p = q from funext fun x => propext (h x)) ▸ hp

theorem ofPolynomial (P : MvPolynomial (Idx X) ℤ)
    (h : ∀ x, p x ↔ aeval (rep x) P = 0) : AP p := by
  refine ⟨Empty, inferInstance, rename Sum.inl P, fun _ _ => 0,
    fun _ _ _ _ => Algebraic.const _, ?_, ?_⟩
  · intro x hx
    rw [aeval_rename]
    exact (h x).mp hx
  · intro x y hy
    rw [aeval_rename] at hy
    exact (h x).mpr hy

theorem nonzero (P : MvPolynomial (Idx X) ℤ) :
    AP (fun x : X => aeval (rep x) P ≠ 0) := by
  refine ⟨Unit, inferInstance, rename Sum.inl P * MvPolynomial.X (.inr ()) - 1,
    fun x _ => (aeval (rep x) P)⁻¹, ?_, ?_, ?_⟩
  · intro σ T b u hu _
    exact (Algebraic.eval (f := fun t => rep (u t)) hu P).inv
  · intro x hx
    rw [map_sub,map_mul,aeval_rename,aeval_X,map_one]
    exact sub_eq_zero.mpr (mul_inv_cancel₀ hx)
  · intro x y hy hz
    rw [map_sub,map_mul,aeval_rename,aeval_X,map_one] at hy
    change aeval (rep x) P * y () - 1 = 0 at hy
    simp [hz] at hy

theorem reindex (hp : AP p) (f : Y → X) (i : Idx X → Idx Y)
    (h : ∀ y j, rep (f y) j = rep y (i j)) : AP (fun y => p (f y)) := by
  obtain ⟨β,hβ,P,w,hw,hp,hs⟩ := hp
  have hmap (y : Y) (v : β → ℚ) :
      Sum.elim (rep y) v ∘ Sum.map i id = Sum.elim (rep (f y)) v := by
    funext j
    cases j with
    | inl j => exact (h y j).symm
    | inr => rfl
  refine ⟨β,hβ,rename (Sum.map i id) P,fun y => w (f y),?_,?_,?_⟩
  · intro σ T b u hu
    apply hw b (fun t => f (u t))
    intro j
    simp_rw [h]
    exact hu (i j)
  · intro y hy
    rw [aeval_rename,hmap]
    exact hp _ hy
  · intro y v hv
    rw [aeval_rename,hmap] at hv
    exact hs _ _ hv

theorem both (hp : AP p) (hq : AP q) :
    AP (fun x => p x ∧ q x) ∧ AP (fun x => p x ∨ q x) := by
  obtain ⟨β,hβ,P,v,hv,hp,hs⟩ := hp
  obtain ⟨γ,hγ,Q,w,hw,hq,ht⟩ := hq
  let A : MvPolynomial (Idx X ⊕ (β ⊕ γ)) ℤ := rename (Sum.map id Sum.inl) P
  let B : MvPolynomial (Idx X ⊕ (β ⊕ γ)) ℤ := rename (Sum.map id Sum.inr) Q
  let W (x : X) := Sum.elim (v x) (w x)
  have hw' : Witness W := by
    rintro σ T b u hu (i|i)
    · exact hv b u hu i
    · exact hw b u hu i
  have left (x : X) (r : β ⊕ γ → ℚ) : aeval (Sum.elim (rep x) r) A =
      aeval (Sum.elim (rep x) (r ∘ Sum.inl)) P := by
    unfold A
    rw [aeval_rename]
    congr 2
    funext i
    cases i <;> rfl
  have right (x : X) (r : β ⊕ γ → ℚ) : aeval (Sum.elim (rep x) r) B =
      aeval (Sum.elim (rep x) (r ∘ Sum.inr)) Q := by
    unfold B
    rw [aeval_rename]
    congr 2
    funext i
    cases i <;> rfl
  constructor
  · refine ⟨β ⊕ γ,inferInstance,A^2+B^2,W,hw',?_,?_⟩
    · intro x h
      rw [map_add,map_pow,map_pow,sq_add_sq_eq_zero,left,right]
      exact ⟨hp x h.1,hq x h.2⟩
    · intro x r h
      rw [map_add,map_pow,map_pow,sq_add_sq_eq_zero,left,right] at h
      exact ⟨hs _ _ h.1,ht _ _ h.2⟩
  · refine ⟨β ⊕ γ,inferInstance,A*B,W,hw',?_,?_⟩
    · intro x h
      rw [map_mul,mul_eq_zero,left,right]
      exact h.imp (hp x) (hq x)
    · intro x r h
      rw [map_mul,mul_eq_zero,left,right] at h
      exact h.imp (hs x _) (ht x _)

theorem and (hp : AP p) (hq : AP q) : AP (fun x => p x ∧ q x) := (hp.both hq).1
theorem or (hp : AP p) (hq : AP q) : AP (fun x => p x ∨ q x) := (hp.both hq).2

/-- Project coordinates for which a regular choice is available. -/
theorem ex {p : X → Y → Prop} (h : AP (fun z : X × Y => p z.1 z.2))
    (f : X → Y) (hf : Regular f) (hs : ∀ x, (∃ y, p x y) → p x (f x)) :
    AP (fun x => ∃ y, p x y) := by
  obtain ⟨β,hβ,P,w,hw,hp,ht⟩ := h
  let i : (Idx X ⊕ Idx Y) ⊕ β → Idx X ⊕ (Idx Y ⊕ β) := Equiv.sumAssoc _ _ _
  have he (x : X) (r : Idx Y ⊕ β → ℚ) :
      Sum.elim (rep x) r ∘ i =
        Sum.elim (rep (x,(rep.symm (r ∘ Sum.inl) : Y))) (r ∘ Sum.inr) := by
    funext j
    rcases j with (j|j)|j
    · rfl
    · exact (congrFun ((rep (X := Y)).apply_symm_apply (r ∘ Sum.inl)) j).symm
    · rfl
  refine ⟨Idx Y ⊕ β,inferInstance,rename i P,fun x => Sum.elim (rep (f x)) (w (x,f x)),?_,?_,?_⟩
  · rintro σ T b u hu (j|j)
    · exact hf b u hu j
    · exact hw b (fun t => (u t,f (u t))) (hu.pair (hf b u hu)) j
  · intro x hx
    rw [aeval_rename,he]
    change aeval (Sum.elim (rep (x,rep.symm (rep (f x)))) (w (x,f x))) P = 0
    rw [Equiv.symm_apply_apply]
    exact hp _ (hs x hx)
  · intro x r hr
    rw [aeval_rename,he] at hr
    exact ⟨_,ht _ _ hr⟩

end AP
end Hqq17.Formula

end

-- Rational.Packing.Maps
section

/-!
Adapted from Conjectures.CenterManuscripts.HqqDenominatorGuard.ExistentialPredicates.
The underlying charts are the original ones. Regularity and the explicit
choice of graph witnesses ensure algebraicity after substituting parameters.
-/
namespace Hqq17.Formula
open HqqDSL (Chart)
open HqqDSL.Chart

open MvPolynomial Hqq17.Packing

variable {X Y Z : Type} [Chart X] [Chart Y] [Chart Z]

namespace AP
variable {ι : Type} [Finite ι]

theorem all (p : X → ι → Prop) (h : ∀ i, AP (fun x => p x i)) :
    AP (fun x => ∀ i, p x i) := by
  classical
  let := Fintype.ofFinite ι
  have aux (s : Finset ι) : AP (fun x => ∀ i ∈ s, p x i) := by
    induction s using Finset.induction_on with
    | empty => exact ofPolynomial 0 (by simp)
    | @insert i s _ ih => exact ((h i).and ih).congr (by simp)
  simpa using aux Finset.univ

theorem any (p : X → ι → Prop) (h : ∀ i, AP (fun x => p x i)) :
    AP (fun x => ∃ i, p x i) := by
  classical
  let := Fintype.ofFinite ι
  have aux (s : Finset ι) : AP (fun x => ∃ i ∈ s, p x i) := by
    induction s using Finset.induction_on with
    | empty => exact ofPolynomial 1 (by simp)
    | @insert i s _ ih => exact ((h i).or ih).congr (by simp)
  simpa using aux Finset.univ

end AP

/-- Definability of the graph, with the input block first. -/
def AF (f : X → Y) : Prop :=
  Regular f ∧ AP (fun t : X × Y => f t.1 = t.2)

theorem AF.graph {f : X → Y} (hf : AF f) : AP (fun t : X × Y => f t.1 = t.2) :=
  hf.2

theorem AP.comp {p : Y → Prop} {f : X → Y} (hp : AP p) (hf : AF f) :
    AP (fun x => p (f x)) := by
  have h := hf.graph.and (hp.reindex (Prod.snd : X × Y → Y) Sum.inr (fun _ _ => rfl))
  exact (AP.ex (p := fun x y => f x = y ∧ p y) h f hf.1 (by simp)).congr (by simp)

namespace AF

/-- Coordinate selection includes permutations, diagonals and projections. -/
theorem reindex (f : X → Y) (σ : Idx Y → Idx X)
    (h : ∀ x i, rep (f x) i = rep x (σ i)) : AF f := by
  refine ⟨?_,?_⟩
  · intro α T b u hu i
    simp_rw [h]
    exact hu _
  refine (AP.all (fun t : X × Y => fun i => rep (f t.1) i = rep t.2 i) ?_).congr
    (fun t => (Chart.eq_iff _ _).symm)
  intro i
  refine AP.ofPolynomial (MvPolynomial.X (Sum.inl (σ i)) - MvPolynomial.X (Sum.inr i)) ?_
  intro t
  simp only [h, map_sub, aeval_X, sub_eq_zero, rep_inl, rep_inr]

theorem id : AF (fun x : X => x) :=
  reindex _ (fun i => i) (fun _ _ => rfl)

theorem transport (e : X ≃ Y) (e' : Idx X ≃ Idx Y)
    (h : ∀ x i, rep (e x) (e' i) = rep x i) : AF e := by
  refine reindex e e'.symm (fun x i => ?_)
  simpa only [Equiv.apply_symm_apply] using h x (e'.symm i)

theorem const (c : Y) : AF (fun _ : X => c) := by
  refine ⟨Regular.const c,?_⟩
  refine (AP.all (fun t : X × Y => fun i => rep t.2 i = rep c i) ?_).congr
    (fun t => (Chart.eq_iff _ _).symm.trans eq_comm)
  intro i
  let q := rep c i
  refine AP.ofPolynomial (MvPolynomial.X (Sum.inr i) * C (q.den : ℤ) - C q.num) ?_
  intro t
  simp [sub_eq_zero]
  change rep t.2 i = q ↔ rep t.2 i * (q.den : ℚ) = q.num
  rw [← Rat.mul_den_eq_num q, mul_left_inj' (Nat.cast_ne_zero.mpr q.den_ne_zero)]

theorem pair {f : X → Y} {g : X → Z} (hf : AF f) (hg : AF g) :
    AF (fun x => (f x, g x)) := by
  have h₁ := hf.graph.reindex (fun t : X × (Y × Z) => (t.1, t.2.1))
    (Sum.map (fun i => i) Sum.inl) (by intro t i; cases i <;> rfl)
  have h₂ := hg.graph.reindex (fun t : X × (Y × Z) => (t.1, t.2.2))
    (Sum.map (fun i => i) Sum.inr) (by intro t i; cases i <;> rfl)
  refine ⟨Regular.pair hf.1 hg.1,?_⟩
  apply (h₁.and h₂).congr
  rintro ⟨x, y, z⟩
  simp

theorem comp {g : Y → Z} {f : X → Y} (hg : AF g) (hf : AF f) :
    AF (fun x => g (f x)) := by
  have h₁ : AF (fun t : X × Z => f t.1) :=
    ⟨fun b u hu => hf.1 b (fun t => (u t).1) hu.first,
      hf.graph.reindex (fun t : (X × Z) × Y => (t.1.1, t.2))
        (Sum.map Sum.inl (fun i => i)) (by intro t i; cases i <;> rfl)⟩
  have h₂ : AF (Prod.snd : X × Z → Z) := reindex _ Sum.inr (fun _ _ => rfl)
  exact ⟨Regular.comp hg.1 hf.1,hg.graph.comp (h₁.pair h₂)⟩

theorem fst {f : X → Y × Z} (hf : AF f) : AF (fun x => (f x).1) :=
  (reindex (Prod.fst : Y × Z → Y) Sum.inl (fun _ _ => rfl)).comp hf

theorem snd {f : X → Y × Z} (hf : AF f) : AF (fun x => (f x).2) :=
  (reindex (Prod.snd : Y × Z → Z) Sum.inr (fun _ _ => rfl)).comp hf

theorem eq {f g : X → Y} (hf : AF f) (hg : AF g) :
    AP (fun x => f x = g x) :=
  (AF.id (X := Y)).graph.comp (hf.pair hg)

theorem ne {f g : X → Y} (hf : AF f) (hg : AF g) :
    AP (fun x => f x ≠ g x) := by
  have h : AP (fun t : Y × Y => t.1 ≠ t.2) := by
    refine (AP.any (fun t : Y × Y => fun i => rep t.1 i ≠ rep t.2 i) ?_).congr ?_
    · intro i
      refine (AP.nonzero (X := Y × Y) (MvPolynomial.X (Sum.inl i) - MvPolynomial.X (Sum.inr i))).congr ?_
      simp [sub_ne_zero]
    · intro t
      rw [Ne, Chart.eq_iff, not_forall]
  simpa only using h.comp (hf.pair hg)

theorem ite {c : X → Prop} [DecidablePred c] {f g : X → Y}
    (hc : AP c) (hnc : AP (fun x => ¬ c x)) (hf : AF f) (hg : AF g) :
    AF (fun x => if c x then f x else g x) := by
  have h₁ := hc.reindex (Prod.fst : X × Y → X) Sum.inl (fun _ _ => rfl)
  have h₂ := hnc.reindex (Prod.fst : X × Y → X) Sum.inl (fun _ _ => rfl)
  refine ⟨Regular.cases (w := fun x => if c x then f x else g x) hf.1 hg.1 (fun x => by by_cases hx : c x <;> simp [hx]),?_⟩
  apply ((h₁.and hf.graph).or (h₂.and hg.graph)).congr
  intro t
  by_cases ht : c t.1 <;> simp [ht]

/-- Use an input polynomial as a rational-valued function. -/
theorem ofPolynomial {f : X → ℚ} (P : MvPolynomial (Idx X) ℤ)
    (h : ∀ x, aeval (rep x) P = f x) : AF f := by
  refine ⟨?_,?_⟩
  · intro σ T b u hu i
    simp only [rep_rat, ← h]
    exact Algebraic.eval (f := fun t => rep (u t)) hu P
  refine AP.ofPolynomial (rename Sum.inl P - MvPolynomial.X (Sum.inr ())) ?_
  intro t
  rw [map_sub, aeval_rename, aeval_X, sub_eq_zero]
  change f t.1 = t.2 ↔ aeval (rep t.1) P = t.2
  rw [h]

variable {f g : X → ℚ}

theorem add (hf : AF f) (hg : AF g) : AF (fun x => f x + g x) := by
  have h : AF (fun t : ℚ × ℚ => t.1 + t.2) :=
    ofPolynomial (MvPolynomial.X (Sum.inl ()) + MvPolynomial.X (Sum.inr ())) (by
      intro t
      rw [map_add, aeval_X, aeval_X]
      rfl)
  simpa only using h.comp (hf.pair hg)

theorem sub (hf : AF f) (hg : AF g) : AF (fun x => f x - g x) := by
  have h : AF (fun t : ℚ × ℚ => t.1 - t.2) :=
    ofPolynomial (MvPolynomial.X (Sum.inl ()) - MvPolynomial.X (Sum.inr ())) (by
      intro t
      rw [map_sub, aeval_X, aeval_X]
      rfl)
  simpa only using h.comp (hf.pair hg)

theorem mul (hf : AF f) (hg : AF g) : AF (fun x => f x * g x) := by
  have h : AF (fun t : ℚ × ℚ => t.1 * t.2) :=
    ofPolynomial (MvPolynomial.X (Sum.inl ()) * MvPolynomial.X (Sum.inr ())) (by
      intro t
      rw [map_mul, aeval_X, aeval_X]
      rfl)
  simpa only using h.comp (hf.pair hg)

theorem neg (hf : AF f) : AF (fun x => -f x) := by
  have h : AF (fun x : ℚ => -x) := ofPolynomial (-MvPolynomial.X ()) (by simp)
  exact h.comp hf

theorem pow (hf : AF f) (n : ℕ) : AF (fun x => f x ^ n) := by
  have h : AF (fun x : ℚ => x ^ n) := ofPolynomial (MvPolynomial.X () ^ n) (by simp)
  exact h.comp hf

/-- The graph includes the value zero at zero, as required by the total field inverse. -/
theorem inv (hf : AF f) : AF (fun x => (f x)⁻¹) := by
  have h : AF (fun x : ℚ => x⁻¹) := by
    have hx := (AF.id (X := ℚ × ℚ)).fst
    have hy := (AF.id (X := ℚ × ℚ)).snd
    have hzero := (hx.eq (AF.const 0)).and (hy.eq (AF.const 0))
    have hone := (hx.mul hy).eq (AF.const 1)
    refine ⟨fun _ _ hu _ => (hu ()).inv,?_⟩
    apply (hzero.or hone).congr
    rintro ⟨x, y⟩
    change (x = 0 ∧ y = 0 ∨ x * y = 1) ↔ x⁻¹ = y
    by_cases h : x = 0
    · simp [h, eq_comm]
    · simp only [h, false_and, false_or]
      rw [mul_comm, mul_eq_one_iff_eq_inv₀ h, eq_comm]
  exact h.comp hf

theorem div (hf : AF f) (hg : AF g) : AF (fun x => f x / g x) := by
  simpa only [div_eq_mul_inv] using hf.mul hg.inv

end AF

end Hqq17.Formula

end

-- Rational.Squares
section

/-!
The simultaneous square tests of Zhi-Wei Sun, *17 unknowns for Hilbert's tenth
problem over ℚ*, 2612.05565v1, (4.1) and Proposition 4.1. We retain every
nonvanishing condition so that division and the valuation argument apply.
-/

namespace Hqq17

def SquareTest (b Λ s t : ℚ) : Prop :=
  IsSquare ((1 - b) * (s^4 - b^2) * (t^4 - b^2)) ∧
  (1 - b) * (s^4 - b^2) * (t^4 - b^2) ≠ 0 ∧
  IsSquare (((s^2 + b) * (t^2 + b)) / Λ) ∧
  (s^2 + b) * (t^2 + b) ≠ 0 ∧ Λ ≠ 0

namespace SquareTest

variable {b Λ s t : ℚ}

/-- For negative b, the first product has the same sign as the numerator
of the second test. For nonnegative b that numerator is already nonnegative. -/
theorem sign (h : SquareTest b Λ s t) : 0 < Λ := by
  obtain ⟨h₁, hn₁, h₂, hn₂, hΛ⟩ := h
  have hpos : 0 < (s^2 + b) * (t^2 + b) := by
    rcases le_or_gt 0 b with hb | hb
    · exact lt_of_le_of_ne (by positivity) hn₂.symm
    have hp : 0 < (1 - b) * (s^2 - b) * (t^2 - b) :=
      mul_pos (mul_pos (by linarith) (by nlinarith [sq_nonneg s])) (by nlinarith [sq_nonneg t])
    apply (mul_pos_iff_of_pos_left hp).mp
    rw [show (1 - b) * (s^2 - b) * (t^2 - b) * ((s^2 + b) * (t^2 + b)) =
      (1 - b) * (s^4 - b^2) * (t^4 - b^2) by ring]
    exact lt_of_le_of_ne h₁.nonneg hn₁.symm
  have hdiv := lt_of_le_of_ne h₂.nonneg (div_ne_zero hn₂ hΛ).symm
  exact (div_pos_iff.mp hdiv).elim And.right (fun hneg => (hpos.not_gt hneg.1).elim)

variable {p : ℕ}

/-- The two valuations cannot tie when v(b) is odd. The zero fourth
power is treated separately since Mathlib assigns v(0) = 0. -/
theorem fourth_even [Fact p.Prime] (hb : b ≠ 0) (ho : Odd (padicValRat p b))
    {x : ℚ} (hx : x^4 - b^2 ≠ 0) : Even (padicValRat p (x^4 - b^2)) := by
  by_cases hz : x = 0
  · rw [hz, zero_pow (by decide : 4 ≠ 0), zero_sub, padicValRat.neg, padicValRat.pow]
    exact ⟨padicValRat p b, by norm_num; ring⟩
  obtain ⟨m, hm⟩ := ho
  rw [sub_eq_add_neg] at hx ⊢
  have hne : padicValRat p (x^4) ≠ padicValRat p (-(b^2)) := by
    rw [padicValRat.neg, padicValRat.pow, padicValRat.pow]
    norm_num
    omega
  rw [padicValRat.add_eq_min hx (pow_ne_zero _ hz) (neg_ne_zero.mpr (pow_ne_zero _ hb)) hne,
    padicValRat.neg, padicValRat.pow, padicValRat.pow]
  rcases min_choice ((4 : ℕ) * padicValRat p x) ((2 : ℕ) * padicValRat p b) with e | e
  · exact ⟨2 * padicValRat p x, by rw [e]; norm_num; ring⟩
  · exact ⟨padicValRat p b, by rw [e]; norm_num; ring⟩

/-- An odd valuation of b must be a zero, since at a pole v(1-b) = v(b)
and the two quartic factors have even valuation. -/
theorem pole (h : SquareTest b Λ s t) (hp : p.Prime) (ho : Odd (padicValRat p b)) :
    0 < padicValRat p b := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨⟨z, hz⟩, hn, _⟩ := h
  have hb : b ≠ 0 := by
    intro h0
    simp [h0] at ho
  have hprod := left_ne_zero_of_mul hn
  have h1 := left_ne_zero_of_mul hprod
  have hs := right_ne_zero_of_mul hprod
  have ht := right_ne_zero_of_mul hn
  obtain ⟨u, hu⟩ := fourth_even hb ho hs
  obtain ⟨v, hv⟩ := fourth_even hb ho ht
  obtain ⟨m, hm⟩ := ho
  by_contra! hnp
  have hneg : padicValRat p b < 0 := by omega
  have he : padicValRat p (1 - b) = padicValRat p b := by
    rw [sub_eq_add_neg] at h1 ⊢
    rw [padicValRat.add_eq_min h1 one_ne_zero (neg_ne_zero.mpr hb) (by
      rw [padicValRat.one, padicValRat.neg]
      omega), padicValRat.one, padicValRat.neg, min_eq_right hnp]
  have hval := congrArg (padicValRat p) hz
  rw [padicValRat.mul hprod ht, padicValRat.mul h1 hs, he, hu, hv,
    ← sq z, padicValRat.pow] at hval
  norm_num at hval
  omega

end SquareTest

namespace Formula

open Hqq17.Packing

variable {X : Type} [HqqDSL.Chart X]

/-- Choose a square root when one exists, and zero otherwise. Its square
is always one of two algebraic functions, which suffices for regularity. -/
theorem AF.isSquare {f : X → ℚ} (h : AF f) : AP (fun x => IsSquare (f x)) := by
  classical
  let r (x : X) : ℚ := if hx : IsSquare (f x) then Classical.choose hx else 0
  have hr (x : X) (hx : IsSquare (f x)) : f x = r x * r x := by
    simpa [r, hx] using (Classical.choose_spec hx)
  have hreg : Regular r := by
    intro σ T b u hu i
    change Algebraic b (fun t => r (u t))
    apply Algebraic.root (show 0 < 2 by decide)
    have hf : Algebraic b (fun t => f (u t)) := h.1 b u hu ()
    apply hf.cases (Algebraic.const 0)
    intro t
    by_cases hx : IsSquare (f (u t))
    · exact Or.inl ((sq _).trans (hr _ hx).symm)
    · exact Or.inr (by simp [r, hx])
  have hid := AF.id (X := X × ℚ)
  exact AP.ex (p := fun x y => f x = y * y)
    ((h.comp hid.fst).eq (hid.snd.mul hid.snd)) r hreg hr

theorem AF.squareTest {b Λ s t : X → ℚ} (hb : AF b) (hΛ : AF Λ) (hs : AF s) (ht : AF t) :
    AP (fun x => SquareTest (b x) (Λ x) (s x) (t x)) := by
  have h₁ := (((AF.const (1 : ℚ)).sub hb).mul ((hs.pow 4).sub (hb.pow 2))).mul
    ((ht.pow 4).sub (hb.pow 2))
  have h₂ := ((hs.pow 2).add hb).mul ((ht.pow 2).add hb)
  have hz := AF.const (X := X) (0 : ℚ)
  exact h₁.isSquare.and ((h₁.ne hz).and
    ((h₂.div hΛ).isSquare.and ((h₂.ne hz).and (hΛ.ne hz))))

end Formula
end Hqq17

end

-- Rational.TwoLabels
section

/-!
Two descent labels for the simultaneous tests of Sun, 2612.05565v1, (4.1)
and Appendix B. We use the primitive triangle convention and local equations
of HqqPairedTwists.Descent (Bhargava–Burungale, 2611.16130v2, §2).
Recovering both products from the same triangle keeps the second square
class when passing to the quartic parameter.
-/

namespace Hqq17
open HqqPT

def Both (N j e : ℕ) : Prop :=
  ∀ A B : ℕ → ZMod 2, Equations N.primeFactors A B →
    (∀ p ∈ N.primeFactors, A p = 0 ∧ B p = 0) ∨
    (∀ p ∈ N.primeFactors, A p = Descent.label j p ∧ B p = Descent.label e p)

namespace Both

open HqqPT.Descent

/-- The zero pair would give cd = ac = 1 on a minimal triangle.
In the other case squarefreeness recovers each divisor from its support. -/
theorem corners {N j e : ℕ} (h : Both N j e) (hj : j ∣ N) (he : e ∣ N)
    (hs : Squarefree N) (h8 : N % 8 = 5) (ht : Triangle N) :
    ∃ M n a b c d : ℕ, 0 < n ∧ n < M ∧ a * b * c * d = N ∧
      CongLocal.Corners M n a b c d ∧ c * d = j ∧ a * c = e := by
  obtain ⟨M,n,a,b,c,d,hn,hm,co,prod,hc,hne⟩ := nontrivial_corners hs ht
  have hcd : c*d ∣ N := ⟨a*b, by rw [← prod]; ring⟩
  have hac : a*c ∣ N := ⟨b*d, by rw [← prod]; ring⟩
  rcases h _ _ (equations hs h8 hm.le co prod hc) with hz | hl
  · have h1 (p : ℕ) : label 1 p = 0 := by simp [label]
    exact (hne ⟨label_inj hs hcd (one_dvd _) (fun p hp => (hz p hp).1.trans (h1 p).symm),
      label_inj hs hac (one_dvd _) (fun p hp => (hz p hp).2.trans (h1 p).symm)⟩).elim
  · exact ⟨M,n,a,b,c,d,hn,hm,prod,hc,
      label_inj hs hcd hj (fun p hp => (hl p hp).1),
      label_inj hs hac he (fun p hp => (hl p hp).2)⟩

/-- Write M = aX², n = bY², M+n = cZ² and M-n = dT². Taking s = cZ/T
gives s² ± cd = 2c(M or n)/T². Their product gives the quartic identity
with square class ab, while the sum case retains the class 2ac. -/
theorem parameter {j m e : ℕ} (h : Both (j*m) j e) (hj : 0 < j) (he : e ∣ j*m)
    (hs : Squarefree (j*m)) (h8 : (j*m) % 8 = 5) (ht : Triangle (j*m)) :
    ∃ s x y : ℚ, x ≠ 0 ∧ s^4 - (j : ℚ)^2 = m * x^2 ∧ s^2 + j = 2 * e * y^2 := by
  obtain ⟨M,n,a,b,c,d,hn,hM,prod,⟨X,Y,Z,T,hX,hY,hZ,hT⟩,hcd,hac⟩ :=
    h.corners (dvd_mul_right j m) he hs h8 ht
  have hab : a*b = m := by
    apply Nat.eq_of_mul_eq_mul_left hj
    rw [← prod, ← hcd]
    ring
  have hX0 : X ≠ 0 := by intro hx; simp [hx] at hX; omega
  have hY0 : Y ≠ 0 := by intro hy; simp [hy] at hY; omega
  have hT0 : T ≠ 0 := by intro ht0; simp [ht0] at hT; omega
  have hTq : (T : ℚ) ≠ 0 := by exact_mod_cast hT0
  have hp : (a : ℚ) * X^2 + b * (Y : ℚ)^2 = c * (Z : ℚ)^2 := by
    rw [hX, hY] at hZ
    exact_mod_cast hZ
  have hm : (a : ℚ) * X^2 - b * (Y : ℚ)^2 = d * (T : ℚ)^2 := by
    have hq : (M : ℚ) - n = d * (T : ℚ)^2 := by
      rw [← Nat.cast_sub hM.le, hT]
      push_cast
      rfl
    simpa only [hX, hY, Nat.cast_mul, Nat.cast_pow] using hq
  let s := (c : ℚ) * Z / T
  have hplus : s^2 + j = 2 * (e : ℚ) * ((X : ℚ) / T)^2 := by
    rw [← hcd, ← hac]
    unfold s
    push_cast
    field_simp
    linear_combination -(c : ℚ) * (hp + hm)
  have hminus : s^2 - j = 2 * (b : ℚ) * c * ((Y : ℚ) / T)^2 := by
    rw [← hcd]
    unfold s
    push_cast
    field_simp
    linear_combination -(c : ℚ) * (hp - hm)
  have hc0 : c ≠ 0 := left_ne_zero_of_mul (ne_of_eq_of_ne hcd hj.ne')
  refine ⟨s, 2 * c * X * Y / (T : ℚ)^2, (X : ℚ) / T, by positivity, ?_, hplus⟩
  rw [show s^4 - (j : ℚ)^2 = (s^2 + j) * (s^2 - j) by ring, hplus, hminus, ← hac, ← hab]
  push_cast
  ring

end Both

/-- Apply the same scaling to both primitive parameters. The quartic
classes m and mk cancel against 1-b, and the two plus classes 2e and 2f
cancel against L. -/
theorem two_labels {j e f m k : ℕ} (hj : 0 < j) (hm : 0 < m) (hk : 0 < k)
    (he : e ∣ j*m) (hf : f ∣ j*m*k)
    (hs : Squarefree (j*m)) (ht : Squarefree (j*m*k)) (h8 : (j*m) % 8 = 5) (h8' : (j*m*k) % 8 = 5)
    (h₁ : Both (j*m) j e) (h₂ : Both (j*m*k) j f)
    (h₃ : Triangle (j*m)) (h₄ : Triangle (j*m*k))
    {b L : ℚ} (hb : 0 < b) (hb' : b < 1) (hL : 0 < L) (hJ : IsSquare (b/j))
    (hK : IsSquare ((1-b)/k)) (hEF : IsSquare ((e : ℚ)*f/L)) :
    ∃ s t : ℚ, SquareTest b L s t := by
  obtain ⟨s,x,y,hx,hs₁,hs₂⟩ := h₁.parameter hj he hs h8 h₃
  rw [Nat.mul_assoc j m k] at hf ht h8' h₂ h₄
  obtain ⟨t,z,w,hz,ht₁,ht₂⟩ := h₂.parameter hj hf ht h8' h₄
  obtain ⟨u,hu⟩ := (isSquare_iff_exists_sq _).mp hJ
  obtain ⟨v,hv⟩ := (isSquare_iff_exists_sq _).mp hK
  have hu0 : u ≠ 0 := by
    intro h
    exact (div_pos hb (by positivity : (0 : ℚ) < j)).ne' (by rw [hu, h]; norm_num)
  have hv0 : v ≠ 0 := by
    intro h
    exact (div_pos (sub_pos.mpr hb') (by positivity : (0 : ℚ) < k)).ne' (by rw [hv, h]; norm_num)
  have hbu := (div_eq_iff (by positivity : (j : ℚ) ≠ 0)).mp hu
  have hkv := (div_eq_iff (by positivity : (k : ℚ) ≠ 0)).mp hv
  have hprod : (1-b) * ((s*u)^4 - b^2) * ((t*u)^4 - b^2) =
      ((m : ℚ) * k * v * x * z * u^4)^2 := by
    rw [hkv, show (s*u)^4 - b^2 = (s^4 - (j : ℚ)^2) * u^4 by rw [hbu]; ring,
      show (t*u)^4 - b^2 = (t^4 - (j : ℚ)^2) * u^4 by rw [hbu]; ring, hs₁, ht₁]
    push_cast
    ring
  refine ⟨s*u, t*u, (isSquare_iff_exists_sq _).mpr ⟨_, hprod⟩, by rw [hprod]; positivity, ?_,
    by positivity, hL.ne'⟩
  rw [show (s*u)^2 + b = (s^2 + j) * u^2 by rw [hbu]; ring,
    show (t*u)^2 + b = (t^2 + j) * u^2 by rw [hbu]; ring, hs₂, ht₂]
  convert hEF.mul (IsSquare.sq (2 * y * w * u^2)) using 1
  ring

end Hqq17

end
