import Conjectures.CenterManuscripts.HqqSeventeen.Rational.Poles
import Conjectures.CenterManuscripts.HqqDenominatorGuard.QuadraticBase
import Conjectures.CenterManuscripts.HqqDenominatorGuard.OddPrimes
import Mathlib
import Conjectures.CenterManuscripts.HqqDenominatorGuard.Progressions

-- Rational.Probe.Defs
section

/-!
A variant of the local filters of Sun, hexagon:2612.05565v1, §4. The
marked product has simple zeros at the contacts. Sum the selected products,
using one more entry to select the mark. The second summand in the
denominator bounds the real size. The third controls primes in the
additional square class. Only primes of its numerator have to be discarded.
-/

namespace Hqq17.Probe

open HqqField
noncomputable section

abbrev Data := Fin 12 → Fin 6 → K

def group (t : Fin 2 → ℚ) (a : Fin 12) : ℚ :=
  (t 0 - (a.val : ℚ)) * (t 1 - (a.val : ℚ))

def marked (t : Fin 2 → ℚ) : ℚ := 11^24 * ∏ a, group t a

def weight (J : ℚ) (z : K) : K := (11 * J : K) / (11 * J + z^4)

def term (t : Fin 2 → ℚ) (x : Data) (a : Fin 12) : K :=
  weight (marked t) (group t a) * ∏ i, weight (marked t) (x a i)

def trace (z : K) : ℚ := 2*z.re + z.im

def signal (t : Fin 2 → ℚ) (x : Data) : ℚ := trace (∑ a, term t x a)

def multiple : ℕ := 8 * Nat.factorial 1000

def label (τ η : ℚ) : ℚ := (1 + (multiple : ℚ) * τ) * (η^2 + 5) - 1

def bottom (J L q : ℚ) : ℚ := q^4 + J + 14 * J^9 / L^2

def testValue (J L q : ℚ) : ℚ := 112 * J / bottom J L q ^ 2

def scale (t : Fin 2 → ℚ) (τ : ℚ) (x : Data) : ℚ :=
  testValue (marked t) (label τ (t 0)) (signal t x)

end
end Hqq17.Probe

end

-- Rational.Probe.Contacts
section

/-! The exact valuation of the marked product at a simple contact and
identification of the selected pair of factors. -/

namespace Hqq17.Probe
open Finset

variable {p : ℕ} [Fact p.Prime] {t : Fin 2 → ℚ}

theorem group_ne (h : clearMarks t) (a : Fin 12) : group t a ≠ 0 :=
  mul_ne_zero (sub_ne_zero.mpr (h 0 a)) (sub_ne_zero.mpr (h 1 a))

theorem marked_ne (h : clearMarks t) : marked t ≠ 0 :=
  mul_ne_zero (by norm_num) (prod_ne_zero_iff.mpr fun i _ => group_ne h i)

theorem valuation_prod {ι : Type} (f : ι → ℚ) (s : Finset ι)
    (hf : ∀ i, f i ≠ 0) : padicValRat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValRat p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,padicValRat.mul (hf i)
      (prod_ne_zero_iff.mpr fun i _ => hf i),ih]

theorem num_valuation {q : ℚ} (h : ¬p ∣ q.den) :
    padicValRat p q = (q.num.natAbs.factorization p : ℤ) := by
  have hp : p.Prime := Fact.out
  rw [padicValRat_def,padicValInt,Nat.multiplicity_eq_zero_iff.mpr (.inr (.inr h))]
  simp [Nat.factorization_def _ hp]

omit [Fact p.Prime] in
theorem num_positive {q : ℚ} (h : 0 < padicValRat p q) : p ∣ q.num.natAbs := by
  by_contra hn
  rw [padicValRat_def,padicValInt,Nat.multiplicity_eq_zero_iff.mpr (.inr (.inr hn))] at h
  omega

theorem contact_value (h : clearMarks t) (hc : p ∈ contacts t ∅) :
    padicValRat p (marked t) = 1 ∧ padicValRat p (11 * marked t) = 1 := by
  classical
  obtain ⟨_,h25,hcount,hd,_⟩ := mem_filter.mp hc
  have hu : padicValRat p 11 = 0 := by
    have hs : ¬ p ∣ (11 : ℕ) := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    simpa using HqqGate.val_nat_unit hs
  have he (i : Fin 2) (a : Fin 12) :
      padicValRat p (t i - a.val) = ((t i - (a.val:ℚ)).num.natAbs.factorization p : ℤ) :=
    num_valuation (by rw [Rat.sub_natCast_den]; exact hd i)
  have hval : padicValRat p (marked t) = 1 := by
    rw [marked,padicValRat.mul (by norm_num) (prod_ne_zero_iff.mpr fun i _ => group_ne h i),
      padicValRat.pow,hu,mul_zero,zero_add,valuation_prod _ _ (group_ne h)]
    rw [markCount,Fin.sum_univ_two] at hcount
    have hm := congrArg (fun n : ℕ => (n:ℤ)) hcount
    simp only [Nat.cast_add,Nat.cast_sum,Nat.cast_one] at hm
    rw [← hm,← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [group,padicValRat.mul (sub_ne_zero.mpr (h 0 a)) (sub_ne_zero.mpr (h 1 a)),he,he]
  exact ⟨hval,by rw [padicValRat.mul (by norm_num) (marked_ne h),hu,hval,zero_add]⟩

theorem group_touched (h : clearMarks t) (a : Fin 12)
    (ha : ‖(group t a : ℚ_[p])‖ < 1) : touched t a p := by
  have hp : p.Prime := Fact.out
  rw [Padic.norm_eq_zpow_neg_valuation (Rat.cast_ne_zero.mpr (group_ne h a)),
    Padic.valuation_ratCast,← zpow_zero (p:ℝ),
    zpow_lt_zpow_iff_right₀ (by exact_mod_cast hp.one_lt : (1:ℝ)<p),
    group,padicValRat.mul (sub_ne_zero.mpr (h 0 a)) (sub_ne_zero.mpr (h 1 a))] at ha
  by_cases h₀ : 0 < padicValRat p (t 0 - a.val)
  · exact ⟨0,num_positive h₀⟩
  · exact ⟨1,num_positive (by omega)⟩

end Hqq17.Probe

end

-- Rational.Gauge
section

/-!
Valuations for the positive direction of the local test in `Probe.Defs`
(adapted from Sun, hexagon:2612.05565v1, §§4–5). There is one distinct
prime per entry of the two rows. At 11 we put one factor of 11 inside
each entry before taking the product, and use the trusted
`HqqFilter.close_prod` from HqqDenominatorGuard.OddPrimes.
-/

namespace Hqq17.Probe

open Finset

abbrev Index := Fin 2 × Fin 12

structure Grid (t : Fin 2 → ℚ) where
  D : ℕ
  pos : 0 < D
  p : Index → ℕ
  inj : Function.Injective p
  prime : ∀ i, (p i).Prime
  large : ∀ i, 25 < p i
  free : ∀ i, ¬ p i ∣ D
  eight : ∀ i, p i % 8 = 1
  shape : ∀ i, (t i.1 - (i.2.val : ℚ)) * D = (p i : ℚ)

variable {t : Fin 2 → ℚ}

private theorem marked_product (t : Fin 2 → ℚ) :
    marked t = ∏ i : Index, 11 * (t i.1 - (i.2.val : ℚ)) := by
  rw [prod_mul_distrib, prod_const, card_univ, show Fintype.card Index = 24 by simp [Index],
    Fintype.prod_prod_type, Fin.prod_univ_two]
  simp only [marked, group, prod_mul_distrib]

private theorem norm_lt_iff {p : ℕ} [Fact p.Prime] {q : ℚ} (hq : q ≠ 0) :
    ‖(q : ℚ_[p])‖ < 1 ↔ 0 < padicValRat p q := by
  have hp : p.Prime := Fact.out
  rw [Padic.norm_eq_zpow_neg_valuation (Rat.cast_ne_zero.mpr hq),
    Padic.valuation_ratCast, ← zpow_zero (p : ℝ),
    zpow_lt_zpow_iff_right₀ (by exact_mod_cast hp.one_lt : (1 : ℝ) < p)]
  omega

namespace Grid

theorem clear (g : Grid t) : clearMarks t := by
  intro b a h
  have he := g.shape (b, a)
  change (t b - (a.val : ℚ)) * g.D = (g.p (b, a) : ℚ) at he
  rw [h, sub_self, zero_mul] at he
  exact (Nat.cast_ne_zero.mpr (g.prime (b, a)).ne_zero) he.symm

/-- Exactly one of the 24 linear factors has valuation one, since the
denominator is a unit at the selected prime. -/
private theorem cell_val (g : Grid t) (i : Index) [Fact (g.p i).Prime]
    (b : Fin 2) (a : Fin 12) :
    padicValRat (g.p i) (t b - (a.val : ℚ)) = if (b, a) = i then 1 else 0 := by
  have hd : (g.D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr g.pos.ne'
  have he := congrArg (padicValRat (g.p i)) (g.shape (b, a))
  change padicValRat (g.p i) ((t b - (a.val : ℚ)) * g.D) =
    padicValRat (g.p i) (g.p (b, a) : ℚ) at he
  rw [padicValRat.mul (sub_ne_zero.mpr (g.clear b a)) hd,
    HqqGate.val_nat_unit (g.free i), add_zero] at he
  rw [he]
  split
  next h => rw [h, padicValRat.self (g.prime i).one_lt]
  next h =>
    exact HqqGate.val_nat_unit (fun hdvd => h (g.inj
      ((Nat.prime_dvd_prime_iff_eq (g.prime i) (g.prime (b, a))).mp hdvd).symm))

theorem group_val (g : Grid t) (i : Index) [Fact (g.p i).Prime] (a : Fin 12) :
    padicValRat (g.p i) (group t a) = if a = i.2 then 1 else 0 := by
  rw [group, padicValRat.mul (sub_ne_zero.mpr (g.clear 0 a))
    (sub_ne_zero.mpr (g.clear 1 a)), g.cell_val i, g.cell_val i]
  obtain ⟨b, c⟩ := i
  fin_cases b <;> simp

theorem mark (g : Grid t) (i : Index) [Fact (g.p i).Prime] :
    padicValRat (g.p i) (marked t) = 1 ∧ padicValRat (g.p i) (11 * marked t) = 1 := by
  have h11 : padicValRat (g.p i) 11 = 0 := by
    have hu : ¬ g.p i ∣ 11 := Nat.not_dvd_of_pos_of_lt (by decide)
      (lt_trans (by decide : 11 < 25) (g.large i))
    simpa using HqqGate.val_nat_unit hu
  have hm : padicValRat (g.p i) (marked t) = 1 := by
    rw [marked, padicValRat.mul (by norm_num)
      (prod_ne_zero_iff.mpr fun a _ => group_ne g.clear a),
      padicValRat.pow, h11, mul_zero, zero_add, valuation_prod _ _ (group_ne g.clear)]
    simp [g.group_val i]
  exact ⟨hm, by rw [padicValRat.mul (by norm_num) (marked_ne g.clear), h11, hm, zero_add]⟩

theorem select (g : Grid t) (i : Index) [Fact (g.p i).Prime] :
    ‖(group t i.2 : ℚ_[g.p i])‖ < 1 ∧
      ∀ a, a ≠ i.2 → ¬ ‖(group t a : ℚ_[g.p i])‖ < 1 := by
  constructor
  · rw [norm_lt_iff (group_ne g.clear _), g.group_val i, ite_eq_left rfl]
    exact zero_lt_one
  · intro a ha
    rw [norm_lt_iff (group_ne g.clear _), g.group_val i, ite_eq_right ha]
    exact lt_irrefl _

theorem factor (g : Grid t) :
    marked t = (∏ i, (g.p i : ℚ)) * ((11 / (g.D : ℚ))^12)^2 := by
  have hd : (g.D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr g.pos.ne'
  have he (i : Index) : 11 * (t i.1 - (i.2.val : ℚ)) = (g.p i : ℚ) * (11 / g.D) := by
    rw [← g.shape i]
    field_simp
  rw [marked_product]
  simp_rw [he]
  rw [prod_mul_distrib, prod_const, card_univ, show Fintype.card Index = 24 by simp [Index],
    ← pow_mul]

theorem size (_g : Grid t) (h : ∀ i, 12 < t i) : 112 < marked t := by
  have hl (b : Fin 2) (a : Fin 12) : 1 ≤ t b - (a.val : ℚ) := by
    have ha : (a.val : ℚ) ≤ 11 := by exact_mod_cast (show a.val ≤ 11 by omega)
    linarith only [ha, h b]
  have hg : 1 ≤ ∏ a, group t a := one_le_prod₀ fun a _ =>
    one_le_mul_of_one_le_of_one_le (hl 0 a) (hl 1 a)
  exact lt_of_lt_of_le (by norm_num : (112 : ℚ) < 11^24)
    (le_mul_of_one_le_right (by norm_num) hg)

end Grid

section Small

variable {p : ℕ} [Fact p.Prime] {d : ℤ}

/-- Adding an integral correction preserves a strictly negative valuation.
We handle a zero correction separately since the valuation is totalized. -/
private theorem add_integral {x y : ℚ} (hx : padicValRat p x < 0)
    (hy : 0 ≤ padicValRat p y) : x + y ≠ 0 ∧ padicValRat p (x + y) = padicValRat p x := by
  have hx' : x ≠ 0 := by intro h; rw [h, padicValRat.zero] at hx; exact lt_irrefl _ hx
  have hn : x + y ≠ 0 := by
    intro he
    rw [eq_neg_of_add_eq_zero_left he, padicValRat.neg] at hx
    exact hx.not_ge hy
  refine ⟨hn, ?_⟩
  rcases eq_or_ne y 0 with rfl | hy'
  · rw [add_zero]
  exact padicValRat.add_eq_of_lt hn hx' hy' (hx.trans_le hy)

private theorem group_negative (hd : 1 ≤ d) (ht : ∀ i, padicValRat p (t i) = -d)
    (a : Fin 12) : group t a ≠ 0 ∧ padicValRat p (group t a) = -2*d := by
  have hv (b : Fin 2) : t b - (a.val : ℚ) ≠ 0 ∧
      padicValRat p (t b - (a.val : ℚ)) = -d := by
    rw [sub_eq_add_neg, ← ht b]
    exact add_integral (by rw [ht]; omega)
      (by rw [padicValRat.neg]; exact zero_le_padicValRat_of_nat _)
  refine ⟨mul_ne_zero (hv 0).1 (hv 1).1, ?_⟩
  rw [group, padicValRat.mul (hv 0).1 (hv 1).1, (hv 0).2, (hv 1).2]
  ring

private theorem marked_val (hd : 1 ≤ d) (ht : ∀ i, padicValRat p (t i) = -d) :
    padicValRat p (marked t) = 24 * padicValRat p 11 - 24*d := by
  have hg := group_negative hd ht
  rw [marked, padicValRat.mul (by norm_num) (prod_ne_zero_iff.mpr fun a _ => (hg a).1),
    padicValRat.pow, valuation_prod _ _ (fun a => (hg a).1)]
  simp only [fun a => (hg a).2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat]
  ring

theorem marked_small (hp : p = 2 ∨ p = 7) (hd : 1 ≤ d)
    (ht : ∀ i, padicValRat p (t i) = -d) : padicValRat p (marked t) = -24*d := by
  have hu : ¬ p ∣ 11 := by rcases hp with rfl | rfl <;> decide
  have h11 : padicValRat p 11 = 0 := by simpa using HqqGate.val_nat_unit hu
  rw [marked_val hd ht, h11]
  ring

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

theorem marked_val_eleven (hd : 1 ≤ d) (ht : ∀ i, padicValRat 11 (t i) = -d) :
    padicValRat 11 (marked t) = -24*d + 24 := by
  have h11 : padicValRat 11 11 = 1 := by simpa using padicValRat.self (p := 11) (by decide)
  rw [marked_val hd ht, h11]
  ring

/-- Since p divides the factorial in `multiple`, the first factor of
the label is a unit for every natural cutoff, including zero. The integral
shift by 5 preserves the strictly negative valuation of the square. -/
theorem label_small (hp : p = 2 ∨ p = 7 ∨ p = 11) (hd : 1 ≤ d) {η : ℚ}
    (ht : padicValRat p η = -d) (l : ℕ) :
    padicValRat p (label (l : ℚ) η) = -2*d := by
  have hp' : p.Prime := Fact.out
  have hm : p ∣ multiple := dvd_mul_of_dvd_right (Nat.dvd_factorial hp'.pos
    (show p ≤ 1000 by omega)) 8
  have hu : ¬ p ∣ 1 + multiple*l := fun h =>
    hp'.not_dvd_one ((Nat.dvd_add_left (dvd_mul_of_dvd_left hm l)).mp h)
  have hunit : padicValRat p (1 + (multiple : ℚ)*l) = 0 := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_mul] using HqqGate.val_nat_unit hu
  have hx : padicValRat p (η^2) = -2*d := by rw [HqqGate.val_sq, ht]; ring
  have h5 : 0 ≤ padicValRat p 5 := by simpa using zero_le_padicValRat_of_nat (p := p) 5
  obtain ⟨hne, he⟩ := add_integral (show padicValRat p (η^2) < 0 by omega) h5
  have hv : padicValRat p ((1 + (multiple : ℚ)*l) * (η^2 + 5)) = -2*d := by
    rw [padicValRat.mul (by positivity) hne, hunit, zero_add, he, hx]
  rw [label, sub_eq_add_neg]
  exact (add_integral (show padicValRat p ((1 + (multiple : ℚ)*l) * (η^2 + 5)) < 0 by omega)
    (y := (-1 : ℚ)) (by rw [padicValRat.neg, padicValRat.one])).2.trans hv

/-- The unit condition at 11 also determines the exact input valuation. -/
theorem val_eleven {η : ℚ} (h : ‖(11 : ℚ_[11]) * (η : ℚ_[11]) - 1‖ < 1) :
    padicValRat 11 η = -1 := by
  have hu : ‖((11 * η : ℚ) : ℚ_[11])‖ = 1 := by
    rw [Rat.cast_mul, Rat.cast_ofNat]
    rw [norm_sub_rev] at h
    have he := HqqShort.norm_minus (a := (1 : ℚ_[11])) (h.trans_eq norm_one.symm)
    simpa only [sub_sub_cancel, norm_one] using he
  obtain ⟨hne, hv⟩ := HqqFilter.norm_unit hu
  have h11 : padicValRat 11 11 = 1 := by simpa using padicValRat.self (p := 11) (by decide)
  rw [padicValRat.mul (by norm_num) (right_ne_zero_of_mul hne), h11] at hv
  omega

/-- Each scaled factor 11(t_i-a) is 1 modulo 11. Their product is
`marked t`, while the unscaled pair has valuation -2. -/
theorem eleven (ht : ∀ i, ‖(11 : ℚ_[11]) * (t i : ℚ_[11]) - 1‖ < 1) :
    ‖(marked t : ℚ_[11]) - 1‖ < 1 ∧ ∀ a, ¬ ‖(group t a : ℚ_[11])‖ < 1 := by
  constructor
  · rw [marked_product, Rat.cast_prod, norm_sub_rev]
    apply HqqFilter.close_prod
    intro i _
    have h11 : ‖(11 : ℚ_[11])‖ < 1 := by
      simpa using (Padic.norm_natCast_lt_one_iff (p := 11) (n := 11)).mpr (dvd_refl _)
    have ha := HqqShort.unit_lt (IsUltrametricDist.norm_natCast_le_one ℚ_[11] i.2.val) h11
    rw [Rat.cast_mul, Rat.cast_ofNat, Rat.cast_sub, Rat.cast_natCast, norm_sub_rev]
    convert HqqShort.diff_lt (ht i.1) ha using 2
    ring
  · intro a
    obtain ⟨hne, hv⟩ := group_negative (p := 11) (t := t) (d := 1) (by decide)
      (fun i => val_eleven (ht i)) a
    rw [norm_lt_iff hne, hv]
    norm_num

end Small
end Hqq17.Probe

end

-- Rational.Align.Jacobi
section

/-!
An elementary real-coordinate version of the quartic Jacobi sum calculation
for the two orders in Sun, hexagon:2612.05565v1, Proposition 3.1.

For a nonsquare r, the sums S(1) and S(r) below are twice the two components
of the Jacobi sum (up to the choice of sign of the imaginary unit). We count
both coordinates together, using the two parametrizations y² and r y² of
the nonzero field elements. This avoids choosing a quartic character.
-/

namespace Hqq17.Align

open Finset
noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem square_fiber (h₂ : (2 : ZMod p) ≠ 0) (x : ZMod p) :
    ((univ.filter fun y : ZMod p => y ^ 2 = x).card : ℤ) = 1 + quadraticChar (ZMod p) x := by
  by_cases hx : x = 0
  · subst x
    have hf : (univ.filter fun y : ZMod p => y ^ 2 = 0) = {0} := by
      ext y
      simp
    rw [hf]
    simp
  by_cases hs : IsSquare x
  · rw [(quadraticChar_one_iff_isSquare hx).mpr hs]
    obtain ⟨t, ht⟩ := hs
    rw [← sq] at ht
    have hne : t ≠ -t := by
      intro he
      have hz : 2 * t = 0 := by rw [two_mul, ← sub_neg_eq_add, sub_eq_zero]; exact he
      exact hx (by rw [ht, (mul_eq_zero.mp hz).resolve_left h₂, zero_pow two_ne_zero])
    have hf : (univ.filter fun y : ZMod p => y ^ 2 = x) = {t, -t} := by
      ext y
      simp [ht, sq_eq_sq_iff_eq_or_eq_neg]
    rw [hf, card_insert_of_notMem (by simpa using hne), card_singleton]
    norm_num
  · have hf : (univ.filter fun y : ZMod p => y ^ 2 = x) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y hy
      exact hs ⟨y, by rw [← sq, (mem_filter.mp hy).2]⟩
    rw [hf, quadraticChar_neg_one_iff_not_isSquare.mpr hs]
    simp

private theorem sum_squares (h₂ : (2 : ZMod p) ≠ 0) (F : ZMod p → ℤ) :
    ∑ y, F (y ^ 2) = ∑ x, (1 + quadraticChar (ZMod p) x) * F x := by
  calc
    _ = ∑ x, ∑ y : ZMod p, if y ^ 2 = x then F x else 0 := by
      rw [sum_comm]
      simp
    _ = _ := by
      apply sum_congr rfl
      intro x _
      rw [← sum_filter, sum_const, nsmul_eq_mul, square_fiber h₂]

private theorem sum_both (h₂ : (2 : ZMod p) ≠ 0) {r : ZMod p} (hr : quadraticChar (ZMod p) r = -1)
    (F : ZMod p → ℤ) :
    (∑ y, F (y ^ 2)) + (∑ y, F (r * y ^ 2)) = 2 * ∑ x, F x := by
  have hr₀ : r ≠ 0 := by
    intro he
    rw [he, quadraticChar_zero] at hr
    norm_num at hr
  have he : (∑ y, F (r * y ^ 2)) = ∑ x, (1 - quadraticChar (ZMod p) x) * F x := by
    rw [sum_squares h₂ (fun x => F (r * x))]
    refine Fintype.sum_equiv (Equiv.mulLeft₀ r hr₀) _ _ fun x => ?_
    change (1 + quadraticChar (ZMod p) x) * F (r * x) =
      (1 - quadraticChar (ZMod p) (r * x)) * F (r * x)
    rw [map_mul, hr]
    ring
  rw [he, sum_squares h₂, ← sum_add_distrib, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

private theorem char_sum {r : ZMod p} (hr : quadraticChar (ZMod p) r = -1) :
    ∑ t, quadraticChar (ZMod p) t = 0 := by
  have hne : r ≠ 0 := by
    intro he
    rw [he, quadraticChar_zero] at hr
    norm_num at hr
  have h : (∑ t, quadraticChar (ZMod p) (r * t)) = ∑ t, quadraticChar (ZMod p) t :=
    Equiv.sum_comp (Equiv.mulLeft₀ r hne) (fun t => quadraticChar (ZMod p) t)
  simp only [map_mul, hr, neg_one_mul, sum_neg_distrib] at h
  omega

private def corr (t x : ZMod p) : ℤ :=
  quadraticChar (ZMod p) (1 - t ^ 2 * x) * quadraticChar (ZMod p) (1 - x)

/-- Off the diagonal the fractional linear map has one missing value, t². -/
private theorem correlation {r : ZMod p} (hr : quadraticChar (ZMod p) r = -1)
    {t : ZMod p} (ht : t ≠ 0) :
    ∑ x, corr t x = (if t ^ 2 = 1 then (p : ℤ) else 0) - 1 := by
  by_cases h : t ^ 2 = 1
  · rw [ite_eq_left h]
    have he (x : ZMod p) : corr t x = 1 - (if x = 1 then 1 else 0) := by
      unfold corr
      rw [h, one_mul]
      by_cases hx : x = 1
      · simp [hx]
      rw [ite_eq_right hx, ← map_mul, ← sq,
        quadraticChar_sq_one' (sub_ne_zero.mpr (Ne.symm hx)), sub_zero]
    simp [he, sum_sub_distrib, ZMod.card]
  rw [ite_eq_right h]
  let inv : ZMod p ≃ ZMod p := ⟨Inv.inv, Inv.inv, inv_inv, inv_inv⟩
  let e := (Equiv.subLeft (1 : ZMod p)).trans
    (inv.trans ((Equiv.mulLeft₀ (1 - t ^ 2) (sub_ne_zero.mpr (Ne.symm h))).trans
      (Equiv.addLeft (t ^ 2))))
  have he (x : ZMod p) : corr t x = quadraticChar (ZMod p) (e x) - (if x = 1 then 1 else 0) := by
    change quadraticChar (ZMod p) (1 - t ^ 2 * x) * quadraticChar (ZMod p) (1 - x) =
      quadraticChar (ZMod p) (t ^ 2 + (1 - t ^ 2) * (1 - x)⁻¹) - _
    by_cases hx : x = 1
    · simp [hx, quadraticChar_sq_one' ht]
    have hx' : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
    have hv : 1 - t ^ 2 * x = (t ^ 2 + (1 - t ^ 2) * (1 - x)⁻¹) * (1 - x) := by
      field_simp
      ring
    rw [hv, map_mul, mul_assoc, ← map_mul (quadraticChar (ZMod p)) (1 - x),
      ← sq (1 - x), quadraticChar_sq_one' hx', mul_one, ite_eq_right hx, sub_zero]
  simp only [he, sum_sub_distrib]
  rw [e.sum_comp (fun x => quadraticChar (ZMod p) x), char_sum hr]
  simp

def jacobiComponent (d : ZMod p) : ℤ :=
  ∑ x, quadraticChar (ZMod p) x * quadraticChar (ZMod p) (1 - d * x ^ 2)

/-- The two halves indexed by t and -t have equal sums. For an even-valued
function vanishing at the only fixed point, their total is divisible by 4. -/
private theorem paired_sum (h₂ : (2 : ZMod p) ≠ 0) (F : ZMod p → ℤ)
    (h0 : F 0 = 0) (hs : ∀ t, F (-t) = F t) (he : ∀ t, 2 ∣ F t) :
    (4 : ℤ) ∣ ∑ t, F t := by
  let G (t : ZMod p) := if t.val < (-t).val then F t else 0
  have split (t : ZMod p) : F t = G t + G (-t) := by
    unfold G
    rw [neg_neg, hs]
    rcases lt_trichotomy t.val (-t).val with h | h | h
    · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h.le), add_zero]
    · have ht : t = -t := ZMod.val_injective p h
      have hz : 2 * t = 0 := by rw [two_mul, ← sub_neg_eq_add, sub_eq_zero]; exact ht
      rw [(mul_eq_zero.mp hz).resolve_left h₂, h0]
      simp
    · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h.le), zero_add]
  have hd : (2 : ℤ) ∣ ∑ t, G t := by
    refine Finset.dvd_sum fun t _ => ?_
    unfold G
    split
    · exact he t
    · exact dvd_zero _
  let e : ZMod p ≃ ZMod p := ⟨Neg.neg, Neg.neg, neg_neg, neg_neg⟩
  have reindex : (∑ t, G (-t)) = ∑ t, G t := Equiv.sum_comp e G
  rw [sum_congr rfl (fun t _ => split t), sum_add_distrib, reindex]
  omega

/-- The terms at ±1 are missing from the quadratic character sum. All
other corrections are even and pair under negation, so S(1) ≡ -2 mod 4. -/
theorem jacobi_mod_four (h₂ : (2 : ZMod p) ≠ 0) (hm : quadraticChar (ZMod p) (-1) = 1)
    {r : ZMod p} (hr : quadraticChar (ZMod p) r = -1) :
    (4 : ℤ) ∣ jacobiComponent (1 : ZMod p) + 2 := by
  let F (t : ZMod p) := quadraticChar (ZMod p) t * quadraticChar (ZMod p) (1 - 1 * t ^ 2) -
    quadraticChar (ZMod p) t + (if t = 1 then 1 else 0) + (if t = -1 then 1 else 0)
  have hn : (1 : ZMod p) ≠ -1 := by
    intro he
    exact h₂ (by rw [show (2 : ZMod p) = 1 - -1 by ring, sub_eq_zero]; exact he)
  have hs (t : ZMod p) : F (-t) = F t := by
    have ht : quadraticChar (ZMod p) (-t) = quadraticChar (ZMod p) t := by
      rw [← neg_one_mul t, map_mul, hm, one_mul]
    unfold F
    simp only [ht, neg_sq, neg_inj, show -t = 1 ↔ t = -1 from neg_eq_iff_eq_neg]
    exact add_right_comm _ _ _
  have he (t : ZMod p) : (2 : ℤ) ∣ F t := by
    by_cases h : t ^ 2 = 1
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans (one_pow 2).symm) with e | e
      · rw [e]
        simp [F, hn]
      · rw [e, hs]
        simp [F, hn]
    have ht : 1 - 1 * t ^ 2 ≠ 0 := by rw [one_mul]; exact sub_ne_zero.mpr (Ne.symm h)
    have hp : t ≠ 1 := by rintro rfl; simp at h
    have hq : t ≠ -1 := by rintro rfl; simp at h
    unfold F
    rw [ite_eq_right hp, ite_eq_right hq, add_zero, add_zero]
    rcases quadraticChar_dichotomy ht with hχ | hχ <;> rw [hχ] <;> ring_nf <;> omega
  have hd := paired_sum h₂ F (by simp [F]) hs he
  unfold F at hd
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, char_sum hr] at hd
  unfold jacobiComponent
  simpa [add_assoc] using hd

/-- In the square of S(d) write x = t y. The discarded y = 0 term vanishes. -/
private theorem component_sq (d : ZMod p) :
    jacobiComponent d ^ 2 = ∑ t, quadraticChar (ZMod p) t * ((∑ y, corr t (d * y ^ 2)) - 1) := by
  let F := fun x : ZMod p => quadraticChar (ZMod p) x * quadraticChar (ZMod p) (1 - d * x ^ 2)
  change (∑ x, F x) ^ 2 = _
  rw [sq, mul_sum]
  have expand (t : ZMod p) : quadraticChar (ZMod p) t * ((∑ y, corr t (d * y ^ 2)) - 1) =
      ∑ y : ZMod p, F (y * t) * F y := by
    have he (y : ZMod p) : F (y * t) * F y =
        quadraticChar (ZMod p) t * (corr t (d * y ^ 2) - (if y = 0 then 1 else 0)) := by
      by_cases hy : y = 0
      · simp [hy, F, corr]
      unfold F corr
      rw [map_mul (quadraticChar (ZMod p)) y t, ite_eq_right hy, sub_zero,
        show d * (y * t) ^ 2 = t ^ 2 * (d * y ^ 2) by ring]
      have hy' : quadraticChar (ZMod p) y * quadraticChar (ZMod p) y = 1 := by
        rw [← map_mul, ← sq, quadraticChar_sq_one' hy]
      linear_combination quadraticChar (ZMod p) t *
        quadraticChar (ZMod p) (1 - t ^ 2 * (d * y ^ 2)) *
        quadraticChar (ZMod p) (1 - d * y ^ 2) * hy'
    simp only [he, ← mul_sum, sum_sub_distrib]
    simp
  simp only [expand]
  rw [sum_comm (f := fun t y => F (y * t) * F y)]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_mul]
  by_cases hy : y = 0
  · simp [F, hy]
  rw [show (∑ t, F (y * t)) = ∑ t, F t from Equiv.sum_comp (Equiv.mulLeft₀ y hy) F]

theorem jacobi_norm (h₂ : (2 : ZMod p) ≠ 0) (hm : quadraticChar (ZMod p) (-1) = 1)
    {r : ZMod p} (hr : quadraticChar (ZMod p) r = -1) :
    jacobiComponent (1 : ZMod p) ^ 2 + jacobiComponent r ^ 2 = 4 * (p : ℤ) := by
  rw [component_sq, component_sq, ← sum_add_distrib]
  have step (t : ZMod p) :
      quadraticChar (ZMod p) t * ((∑ y, corr t (1 * y ^ 2)) - 1) +
        quadraticChar (ZMod p) t * ((∑ y, corr t (r * y ^ 2)) - 1) =
        (if t = 1 then 2 * (p : ℤ) else 0) +
        (if t = -1 then 2 * (p : ℤ) else 0) - 4 * quadraticChar (ZMod p) t := by
    have hne : (1 : ZMod p) ≠ -1 := by
      intro he
      exact h₂ (by rw [show (2 : ZMod p) = 1 - -1 by ring, sub_eq_zero]; exact he)
    by_cases ht : t = 0
    · simp [ht]
    simp only [one_mul, ← mul_add, sub_add_sub_comm, sum_both h₂ hr (corr t),
      correlation hr ht]
    by_cases hs : t ^ 2 = 1
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hs.trans (one_pow 2).symm) with e | e
      · rw [ite_eq_left hs, e, ite_eq_left rfl, ite_eq_right hne, map_one]
        ring
      · rw [ite_eq_left hs, e, ite_eq_right hne.symm, ite_eq_left rfl, hm]
        ring
    · have ht1 : t ≠ 1 := by rintro rfl; simp at hs
      have ht2 : t ≠ -1 := by rintro rfl; simp at hs
      rw [ite_eq_right hs, ite_eq_right ht1, ite_eq_right ht2]
      ring
  rw [sum_congr rfl (fun t _ => step t), sum_sub_distrib, sum_add_distrib, ← mul_sum,
    char_sum hr]
  simp
  ring

private theorem square_mod_four (a : ℤ) :
    ∃ k : ℤ, a ^ 2 = 4*k ∨ a ^ 2 = 4*k + 1 := by
  rcases Int.even_or_odd a with ⟨x, hx⟩ | ⟨x, hx⟩
  · exact ⟨x ^ 2, .inl (by rw [hx]; ring)⟩
  · exact ⟨x ^ 2 + x, .inr (by rw [hx]; ring)⟩

theorem jacobi_coordinates (h₂ : (2 : ZMod p) ≠ 0) (hm : quadraticChar (ZMod p) (-1) = 1)
    {r : ZMod p} (hr : quadraticChar (ZMod p) r = -1) :
    ∃ x y : ℤ, x ^ 2 + y ^ 2 = p ∧ jacobiComponent (1 : ZMod p) = 2*x ∧
      jacobiComponent r = 2*y := by
  have h := jacobi_norm h₂ hm hr
  obtain ⟨a, ha⟩ := square_mod_four (jacobiComponent (1 : ZMod p))
  obtain ⟨b, hb⟩ := square_mod_four (jacobiComponent r)
  have half (z k : ℤ) (hz : z ^ 2 = 4 * k) : ∃ t : ℤ, z = 2*t := by
    rcases Int.even_or_odd z with ⟨x, hx⟩ | ⟨x, hx⟩
    · exact ⟨x, by omega⟩
    · rw [hx] at hz
      ring_nf at hz
      omega
  obtain ⟨x, hx⟩ := half _ a (show jacobiComponent (1 : ZMod p) ^ 2 = 4*a by omega)
  obtain ⟨y, hy⟩ := half _ b (show jacobiComponent r ^ 2 = 4*b by omega)
  rw [hx, hy] at h
  exact ⟨x, y, by nlinarith only [h], hx, hy⟩

end
end Hqq17.Align

end

-- Rational.Align.Orders
section

/-!
Count the two twists at the conjugate places in Sun, hexagon:2612.05565v1,
§3. We use the two real Jacobi components and count the affine fibres of
the verified HqqShort model. Group cardinalities suffice as annihilators.
-/

namespace Hqq17.Align

open HqqShort HqqGlobal HqqField HqqExtension HqqFilter HqqLocal
open WeierstrassCurve Affine Finset
noncomputable section

variable {p : ℕ} [Fact p.Prime]

/-- The candidate pair of group cardinalities coming from a representation
of p by two squares. The ordering records the choice of conjugate place. -/
def Fits (p a b : ℕ) : Prop :=
  ∃ x y : ℤ, x^2 + y^2 = p ∧ (a : ℤ) = p + 1 + 2*x ∧ (b : ℤ) = p + 1 - 2*x

private def fibers (d : ZMod p) :=
  Σ x : ZMod p, {y : ZMod p // y ^ 2 = x * (x ^ 2 - d ^ 2)}

private def fiberEquiv (d : ZMod p) [(C d).IsElliptic] :
    (C d).Point ≃ Option (fibers d) where
  toFun
    | 0 => none
    | .some x y h => some ⟨x, y, on_curve h⟩
  invFun
    | none => 0
    | some ⟨x, y, h⟩ => .some x y (mk_curve h)
  left_inv P := by cases P <;> rfl
  right_inv P := by
    rcases P with _ | ⟨x, y, h⟩ <;> rfl

private theorem fiber_count (h₂ : (2 : ZMod p) ≠ 0) (d : ZMod p) [(C d).IsElliptic] :
    (Nat.card (C d).Point : ℤ) =
      (p : ℤ) + 1 + ∑ x : ZMod p, quadraticChar (ZMod p) (x * (x ^ 2 - d ^ 2)) := by
  rw [Nat.card_congr (fiberEquiv d)]
  unfold fibers
  rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_sigma]
  simp only [Fintype.card_subtype, Nat.cast_add, Nat.cast_sum, Nat.cast_one, square_fiber h₂,
    sum_add_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  ring

/-- The sign of the trace changes exactly with the quadratic character of d. -/
theorem curve_card (h₂ : (2 : ZMod p) ≠ 0) (hm : quadraticChar (ZMod p) (-1) = 1)
    {d : ZMod p} (hd : d ≠ 0) [(C d).IsElliptic] :
    (Nat.card (C d).Point : ℤ) =
      (p : ℤ) + 1 + quadraticChar (ZMod p) d * jacobiComponent (1 : ZMod p) := by
  rw [fiber_count h₂, jacobiComponent, mul_sum]
  congr 1
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft₀ d hd) _ _ fun x => ?_
  change quadraticChar (ZMod p) d *
    (quadraticChar (ZMod p) x * quadraticChar (ZMod p) (1 - 1 * x ^ 2)) =
      quadraticChar (ZMod p) (d * x * ((d * x) ^ 2 - d ^ 2))
  rw [show d * x * ((d * x) ^ 2 - d ^ 2) = d * (x * (1 - 1 * x ^ 2)) * (-1) * d ^ 2 by ring,
    map_mul (quadraticChar (ZMod p)) _ (d ^ 2), quadraticChar_sq_one' hd, mul_one,
    map_mul (quadraticChar (ZMod p)) _ (-1), hm, mul_one, map_mul, map_mul]

private theorem opposite {d e : ZMod p} (he : e ≠ 0)
    (h : ¬ IsSquare (d / e)) : quadraticChar (ZMod p) e = -quadraticChar (ZMod p) d := by
  have hx := quadraticChar_neg_one_iff_not_isSquare.mpr h
  have hprod : quadraticChar (ZMod p) d = -quadraticChar (ZMod p) e := by
    calc
      _ = quadraticChar (ZMod p) (d / e * e) := by rw [div_mul_cancel₀ _ he]
      _ = _ := by rw [map_mul, hx, neg_one_mul]
  rw [hprod, neg_neg]

theorem conjugate_cards (h₂ : (2 : ZMod p) ≠ 0) (hm : quadraticChar (ZMod p) (-1) = 1)
    {d e : ZMod p} (hd : d ≠ 0) (he : e ≠ 0) (h : ¬ IsSquare (d / e))
    [(C d).IsElliptic] [(C e).IsElliptic] :
    ∃ x y : ℤ, x ^ 2 + y ^ 2 = p ∧
      (Nat.card (C d).Point : ℤ) = (p : ℤ) + 1 + 2*x ∧
      (Nat.card (C e).Point : ℤ) = (p : ℤ) + 1 - 2*x := by
  obtain ⟨x, y, hxy, hx, _⟩ := jacobi_coordinates h₂ hm
    (quadraticChar_neg_one_iff_not_isSquare.mpr h)
  refine ⟨quadraticChar (ZMod p) d * x, y, ?_, ?_, ?_⟩
  · rw [mul_pow, ← map_pow, quadraticChar_sq_one' hd, one_mul, hxy]
  · rw [curve_card h₂ hm hd, hx]
    ring
  · rw [curve_card h₂ hm he, opposite he h, hx]
    ring

/-- At the residue field cardinality the reduction homomorphism vanishes. -/
private theorem card_pole (f : K →+* ℚ_[p]) {Q : G} (hq : ¬ IsOfFinAddOrder Q)
    {d : ZMod p} [(C d).IsElliptic] (hd : Res (f D) d) :
    ‖f (Anchor.pole (Nat.card (C d).Point • Q))‖ < 1 := by
  classical
  let _ : Finite (C d).Point := finite_points d
  let m := Nat.card (C d).Point
  have hm : 0 < m := Nat.card_pos
  have hz : reduction hd (Anchor.localPoint f (m • Q)) = 0 := by
    rw [map_nsmul, map_nsmul]
    exact card_nsmul_eq_zero'
  obtain ⟨r, _, hr, hD⟩ := HqqLocal.disk hd (P := Anchor.localPoint f (m • Q)) hz
  have h := Anchor.pole_of_disk f hq (Int.natCast_ne_zero.mpr hm.ne') hr
    (by rw [natCast_zsmul]; exact hD)
  rw [natCast_zsmul] at h
  exact h

/-- A choice of a place and annihilators for the two reductions.
The second place is always conjugation on K followed by the first place. -/
def Located (Q : G) (a b : ℕ) : Prop :=
  ∃ f : K →+* ℚ_[p], ‖f (Anchor.pole (a • Q))‖ < 1 ∧
    ‖f (star (Anchor.pole (b • Q)))‖ < 1

theorem swap {Q : G} {a b : ℕ} (h : Located (p := p) Q a b) :
    Located (p := p) Q b a := by
  obtain ⟨f, ha, hb⟩ := h
  refine ⟨f.comp Anchor.conjugation, hb, ?_⟩
  change ‖f (star (star (Anchor.pole (a • Q))))‖ < 1
  rwa [star_star]

/-- The congruence for the real Jacobi component picks the odd coordinate
of the two-square representation, and hence makes both orders multiples of 4. -/
theorem orders_four (h25 : 25 < p) (hm : p % 156 = 17) {Q : G} (hq : ¬ IsOfFinAddOrder Q) :
    ∃ (x y : ℤ) (a b : ℕ), x ^ 2 + y ^ 2 = p ∧
      (a : ℤ) = (p : ℤ) + 1 + 2*x ∧ (b : ℤ) = (p : ℤ) + 1 - 2*x ∧
      0 < a ∧ 0 < b ∧ a % 4 = 0 ∧ b % 4 = 0 ∧ Located (p := p) Q a b := by
  have hp : p.Prime := Fact.out
  obtain ⟨f⟩ := exists_place h25 (HqqSplit.split_prime hp h25 hm)
    (by rw [padicValRat.self hp.one_lt]; exact odd_one)
  let g := f.comp sigma
  let d := modp (f D₀)
  let e := modp (g D₀)
  have hd : d ≠ 0 := d_bar_ne f h25
  have he : e ≠ 0 := d_bar_ne g h25
  have h₂ : (2 : ZMod p) ≠ 0 := HqqGlobal.two_ne h25
  have hminus : quadraticChar (ZMod p) (-1) = 1 :=
    (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr
      ⟨modp (f I), by rw [← sq, i_bar_sq f]⟩
  let _ : (C d).IsElliptic := smooth hd h₂
  let _ : (C e).IsElliptic := smooth he h₂
  let _ : Finite (C d).Point := finite_points d
  let _ : Finite (C e).Point := finite_points e
  obtain ⟨x, y, hxy, ha, hb⟩ := conjugate_cards h₂ hminus hd he (nonsquare_ratio h25 hm f)
  have hj := jacobi_mod_four h₂ hminus
    (quadraticChar_neg_one_iff_not_isSquare.mpr (nonsquare_ratio h25 hm f))
  have hcard := curve_card h₂ hminus hd
  have ha4 : Nat.card (C d).Point % 4 = 0 := by
    rcases quadraticChar_dichotomy hd with hu | hu <;> rw [hu] at hcard <;>
      simp only [one_mul, neg_one_mul] at hcard <;> omega
  refine ⟨x, y, Nat.card (C d).Point, Nat.card (C e).Point, hxy, ha, hb,
    Nat.card_pos, Nat.card_pos, ha4, by omega, f.comp incl, ?_, ?_⟩
  · exact card_pole (d := d) (f.comp incl) hq (canon (d_le f))
  · have h := card_pole (d := e) (g.comp incl) hq (canon (d_le g))
    change ‖f (sigma (incl (Anchor.pole (Nat.card (C e).Point • Q))))‖ < 1 at h
    rw [sigma_incl] at h
    exact h

/-- The two group orders, together with the actual places needed by
Anchor.complete. Either orientation can subsequently be used. -/
theorem orders (h25 : 25 < p) (hm : p % 156 = 17) {Q : G} (hq : ¬ IsOfFinAddOrder Q) :
    ∃ (x y : ℤ) (a b : ℕ), x ^ 2 + y ^ 2 = p ∧
      (a : ℤ) = (p : ℤ) + 1 + 2*x ∧ (b : ℤ) = (p : ℤ) + 1 - 2*x ∧
      0 < a ∧ 0 < b ∧ Located (p := p) Q a b := by
  obtain ⟨x, y, a, b, hxy, ha, hb, hpa, hpb, _, _, hl⟩ := orders_four h25 hm hq
  exact ⟨x, y, a, b, hxy, ha, hb, hpa, hpb, hl⟩

omit [Fact p.Prime] in
private theorem even_second {x y : ℤ} (h : x ^ 2 + y ^ 2 = p)
    (hp : p % 4 = 1) (hx : x % 2 = 1) : 2 ∣ y := by
  have parity (t : ℤ) : t ^ 2 % 2 = t % 2 := by
    rw [sq, Int.mul_emod]
    rcases (show t % 2 = 0 ∨ t % 2 = 1 by omega) with ht | ht <;> rw [ht] <;> decide
  have hx2 := parity x
  have hy2 := parity y
  omega

omit [Fact p.Prime] in
/-- The even determinant of two representations cannot be ±p. Lagrange's
identity bounds it by p, so divisibility by p forces it to vanish. -/
private theorem determinant_zero {x y u v : ℤ}
    (hxy : x ^ 2 + y ^ 2 = p) (huv : u ^ 2 + v ^ 2 = p) (hp : p % 4 = 1)
    (hy : 2 ∣ y) (hv : 2 ∣ v) (hd : (p : ℤ) ∣ x*v - y*u) :
    x ^ 2 = u ^ 2 := by
  have he : (2 : ℤ) ∣ x*v - y*u :=
    dvd_sub (dvd_mul_of_dvd_right hv _) (dvd_mul_of_dvd_left hy _)
  have hn : (x*v - y*u)^2 + (x*u + y*v)^2 = (p : ℤ)^2 := by
    rw [show (x*v - y*u)^2 + (x*u + y*v)^2 = (x^2+y^2)*(u^2+v^2) by ring, hxy, huv, sq]
  have hl : |x*v - y*u| ≤ (p : ℤ) := by
    nlinarith only [hn, sq_nonneg (x*u + y*v), sq_abs (x*v - y*u),
      abs_nonneg (x*v - y*u), Int.natCast_nonneg p]
  have hz : x*v - y*u = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd hd
    rw [abs_le] at hl
    rw [abs_lt]
    omega
  have hp0 : (p : ℤ) ≠ 0 := by omega
  apply mul_right_cancel₀ hp0
  linear_combination u^2 * hxy - x^2 * huv + (x*v + y*u) * hz

/-- Modulo p the two cross products agree up to sign. Negating the second
coordinate if necessary reduces uniqueness to the even determinant case. -/
theorem odd_coordinate_unique {x y u v : ℤ} (hp : p % 4 = 1)
    (hxy : x ^ 2 + y ^ 2 = p) (huv : u ^ 2 + v ^ 2 = p)
    (hx : x % 2 = 1) (hu : u % 2 = 1) : x = u ∨ x = -u := by
  have hy := even_second hxy hp hx
  have hv := even_second huv hp hu
  have hz : (p : ℤ) ∣ (x*v)^2 - (y*u)^2 := by
    refine ⟨x^2 - u^2, ?_⟩
    linear_combination x^2 * huv - u^2 * hxy
  rw [show (x*v)^2 - (y*u)^2 = (x*v - y*u) * (x*v + y*u) by ring] at hz
  have hprime := Nat.prime_iff_prime_int.mp (show p.Prime from Fact.out)
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rcases hprime.dvd_or_dvd hz with h | h
  · exact determinant_zero hxy huv hp hy hv h
  · have hy' : x^2 + (-y)^2 = p := by rw [neg_sq, hxy]
    exact determinant_zero hy' huv hp (by omega) hv (by rwa [neg_mul, sub_neg_eq_add])

/-- Select the place for the prescribed ordering of the two annihilators. -/
theorem fits_located {a b : ℕ} (h : Fits p a b) (h25 : 25 < p) (hm : p % 156 = 17)
    {Q : G} (hq : ¬ IsOfFinAddOrder Q) (hmod : a % 4 = 0) :
    Located (p := p) Q a b := by
  obtain ⟨x, y, hxy, ha, hb⟩ := h
  obtain ⟨u, v, c, d, huv, hc, hd, _, _, hc4, _, hl⟩ := orders_four h25 hm hq
  rcases odd_coordinate_unique (by omega) hxy huv (by omega) (by omega) with he | he
  · rwa [show a = c by omega, show b = d by omega]
  · rw [show a = d by omega, show b = c by omega]
    exact swap hl

/-- The sum of the two orders is 2(p+1), congruent to 4 modulo 8.
Choose the place so that the minus order contributes at most 4 to every
2-primary gcd, including gcds between different support primes. -/
theorem oriented (h25 : 25 < p) (hm : p % 156 = 17) {Q : G} (hq : ¬ IsOfFinAddOrder Q) :
    ∃ (x y : ℤ) (a b : ℕ), x ^ 2 + y ^ 2 = p ∧
      (a : ℤ) = (p : ℤ) + 1 + 2*x ∧ (b : ℤ) = (p : ℤ) + 1 - 2*x ∧
      0 < a ∧ 0 < b ∧ ¬ 8 ∣ b ∧ Located (p := p) Q a b := by
  obtain ⟨x, y, a, b, hxy, ha, hb, hpa, hpb, hl⟩ := orders h25 hm hq
  by_cases h8 : 8 ∣ b
  · exact ⟨-x, y, b, a, by rw [neg_sq, hxy], by omega, by omega, hpb, hpa,
      by omega, swap hl⟩
  · exact ⟨x, y, a, b, hxy, ha, hb, hpa, hpb, h8, hl⟩

end
end Hqq17.Align

end

-- Rational.Align.Conflict
section

/-!
Reduction of the order conditions in Sun, hexagon:2612.05565v1, §§3 and 5,
to congruences in pairs of integer circles. The minus order is oriented
using Align.oriented. An odd prime may occur to arbitrarily high order at
one vertex provided it does not divide both orders there or an order at
another vertex. Only the small primes require a separate power cutoff.
-/

namespace Hqq17.Align

open Probe

/-- Reflecting the first coordinate exchanges the two orders. -/
def Hit (m p : ℕ) : Prop :=
  ∃ x y : ℤ, x^2 + y^2 = p ∧ (m : ℤ) ∣ (x+1)^2 + y^2

def DoubleHit (q p : ℕ) : Prop :=
  ∃ x y : ℤ, x^2 + y^2 = p ∧ (q : ℤ) ∣ x ∧ (q : ℤ) ∣ (p : ℤ) + 1

def Conflict (T e : ℕ) (p : Index → ℕ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ 2 < q ∧
    ((q ≤ T ∧ ∃ i, Hit (q^e) (p i)) ∨
     (T < q ∧ ((∃ i, DoubleHit q (p i)) ∨
       ∃ i j, i ≠ j ∧ Hit q (p i) ∧ Hit q (p j))))

def limit (T e : ℕ) : ℕ := (T.factorial)^(e+2)

theorem limit_pos (T e : ℕ) : 0 < limit T e :=
  pow_pos (Nat.factorial_pos _) _

variable {p a d m : ℕ}

theorem Fits.reflect (h : Fits p a d) : Fits p d a := by
  obtain ⟨x,y,hp,ha,hd⟩ := h
  exact ⟨-x,y,by rw [neg_sq,hp],by omega,by omega⟩

theorem Fits.hit (h : Fits p a d) (hm : m ∣ a) : Hit m p := by
  obtain ⟨x,y,hp,ha,_⟩ := h
  have he : (x+1)^2 + y^2 = (a : ℤ) := by linear_combination hp - ha
  refine ⟨x,y,hp,?_⟩
  rw [he]
  exact_mod_cast hm

theorem Fits.doubleHit (h : Fits p a d) {q : ℕ} (hpr : q.Prime) (hq : 2 < q)
    (ha : q ∣ a) (hd : q ∣ d) : DoubleHit q p := by
  obtain ⟨x,y,hxy,h₁,h₂⟩ := h
  have hl : (q : ℤ) ∣ (a : ℤ) := by exact_mod_cast ha
  have hr : (q : ℤ) ∣ (d : ℤ) := by exact_mod_cast hd
  have hp := Nat.prime_iff_prime_int.mp hpr
  have hn : ¬ (q : ℤ) ∣ 2 := by
    have h : ¬ q ∣ 2 := fun h => hq.not_ge (Nat.le_of_dvd (by decide) h)
    exact_mod_cast h
  have cancel (z : ℤ) (hz : (q : ℤ) ∣ 2*z) : (q : ℤ) ∣ z :=
    (hp.dvd_or_dvd hz).resolve_left hn
  refine ⟨x,y,hxy,cancel _ (cancel _ ?_),cancel _ ?_⟩
  · rw [show 2*(2*x) = (a : ℤ) - d by omega]
    exact dvd_sub hl hr
  · rw [show 2*((p : ℤ)+1) = (a : ℤ) + d by omega]
    exact dvd_add hl hr

/-- Elementary bounds for either cardinality in a short interval. -/
theorem Fits.bounds (h : Fits p a d) (hp : 25 < p) (hm : p % 8 = 1) :
    0 < a ∧ 2*a < 3*p ∧ 2 ∣ a := by
  obtain ⟨x,y,hxy,ha,_⟩ := h
  have hp' : 25 < (p : ℤ) := by exact_mod_cast hp
  have h₁ : 0 < (a : ℤ) := by
    nlinarith only [hp',ha,hxy,sq_nonneg (x+2),sq_nonneg y]
  have h₂ : 2*(a : ℤ) < 3*p := by
    nlinarith only [hp',ha,hxy,sq_nonneg (x-4),sq_nonneg y]
  omega

theorem Fits.free {r : ℕ} (h : Fits p a d) (hp : 25 < p) (hm : p % 8 = 1)
    (hr : r.Prime) (hr' : 25 < r) (hnear : 3*p ≤ 4*r) : ¬ r ∣ a := by
  obtain ⟨ha,hu,he⟩ := h.bounds hp hm
  have hc : r.Coprime 2 :=
    hr.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
  intro hdiv
  have := Nat.le_of_dvd ha (hc.mul_dvd_of_dvd_of_dvd hdiv he)
  omega

private theorem bounded {T e g : ℕ} (hT : 2 ≤ T) (hg : 0 < g) (h8 : ¬ 8 ∣ g)
    (hs : ∀ q : ℕ, q.Prime → 2 < q → q ≤ T → ¬ q^e ∣ g)
    (hl : ∀ q : ℕ, q.Prime → 2 < q → T < q → ¬ q ∣ g) : g ∣ limit T e := by
  rw [← Nat.factorization_le_iff_dvd hg.ne' (limit_pos T e).ne', Finsupp.le_def]
  intro q
  by_cases h0 : g.factorization q = 0
  · exact h0.le.trans (Nat.zero_le _)
  have hd := Nat.dvd_of_factorization_pos h0
  have hq : q.Prime := by
    by_contra hn
    apply h0
    apply Nat.factorization_eq_zero_of_not_prime
    exact hn
  have hqt : q ≤ T := le_of_not_gt fun h => hl q hq (by omega) h hd
  apply (hq.pow_dvd_iff_le_factorization (limit_pos T e).ne').mp
  have he : g.factorization q ≤ e+2 := by
    rcases eq_or_ne q 2 with rfl | hn
    · have h : ¬ 3 ≤ g.factorization 2 := fun h =>
        h8 ((hq.pow_dvd_iff_le_factorization hg.ne').mpr h)
      omega
    have h : ¬ e ≤ g.factorization q :=
      fun h => hs q hq (lt_of_le_of_ne hq.two_le (Ne.symm hn)) hqt
        ((hq.pow_dvd_iff_le_factorization hg.ne').mpr h)
    omega
  exact (pow_dvd_pow q he).trans (pow_dvd_pow_of_dvd (Nat.dvd_factorial hq.pos hqt) _)

/-- This is the version of separation required for an oriented choice of places. -/
def Separated (C : ℕ) (P : Index → ℕ) : Prop :=
  ∀ a d : Index → ℕ, (∀ i, Fits (P i) (a i) (d i)) → (∀ i, ¬ 8 ∣ d i) →
    (∀ i j, Nat.gcd (a i) (d j) ∣ C) ∧
    (∀ i j, i ≠ j → Nat.gcd (d i) (d j) ∣ C) ∧
    ∀ i j, ¬ P i ∣ a j * d j

theorem separated {t : Fin 2 → ℚ} (g : Grid t) {T e : ℕ} (hT : 2 ≤ T)
    (hnear : ∀ i j, 3*g.p j ≤ 4*g.p i) (h : ¬ Conflict T e g.p) :
    Separated (limit T e) g.p := by
  intro a d hf h8
  have aux (i j : Index) (u : ℕ) (hu : ∀ m, m ∣ u → Hit m (g.p i))
      (hi : i = j → u = a j) : Nat.gcd u (d j) ∣ limit T e := by
    have hr := Nat.gcd_dvd_right u (d j)
    have hd := ((hf j).reflect.bounds (g.large j) (g.eight j)).1
    apply bounded hT (Nat.gcd_pos_of_pos_right u hd) (fun he => h8 j (he.trans hr))
    · intro q hq hq2 hqt he
      exact h ⟨q,hq,hq2,Or.inl ⟨hqt,j,(hf j).reflect.hit (he.trans hr)⟩⟩
    intro q hq hq2 hqt he
    have hl := he.trans (Nat.gcd_dvd_left u (d j))
    refine h ⟨q,hq,hq2,Or.inr ⟨hqt,?_⟩⟩
    by_cases hij : i = j
    · rw [hi hij] at hl
      exact Or.inl ⟨j,(hf j).doubleHit hq hq2 hl (he.trans hr)⟩
    exact Or.inr ⟨i,j,hij,hu q hl,(hf j).reflect.hit (he.trans hr)⟩
  refine ⟨fun i j => aux i j _ (fun _ => (hf i).hit) (fun h => congrArg a h),
    fun i j hij => aux i j _ (fun _ => (hf i).reflect.hit) (fun h => (hij h).elim),?_⟩
  intro i j he
  rcases (g.prime i).dvd_mul.mp he with ha | hd
  · exact (hf j).free (g.large j) (g.eight j) (g.prime i) (g.large i) (hnear i j) ha
  · exact (hf j).reflect.free (g.large j) (g.eight j) (g.prime i) (g.large i) (hnear i j) hd

end Hqq17.Align

end

-- Rational.Align.Layout
section

/-!
Integer positions for the two rows of marks in Sun, hexagon:2612.05565v1,
§5. The progression argument uses the verified HqqPrimes.relativeDensity
and Green--Tao theorem as in HqqDenominatorGuard.Progressions. The shape
and the step are kept explicit for counting order conflicts.
-/

namespace Hqq17.Align

open Probe Finset
noncomputable section

structure Layout where
  b : ℕ
  e : ℕ
  pos : 0 < b
  gap : 11*b < e

namespace Layout

def span (s : Layout) := s.e + 11*s.b

def site (s : Layout) (i : Index) : ℕ :=
  (11-i.2.val)*s.b + if i.1 = 0 then 0 else s.e

def row (s : Layout) (x d : ℕ) (i : Index) : ℕ := x + s.site i * d

variable (s : Layout)

theorem block (a : Fin 12) : (11-a.val)*s.b ≤ 11*s.b :=
  Nat.mul_le_mul_right _ (Nat.sub_le _ _)

theorem le_span (i : Index) : s.site i ≤ s.span := by
  have := s.block i.2
  unfold site span
  split <;> omega

theorem inj : Function.Injective s.site := by
  rintro ⟨i,a⟩ ⟨j,c⟩ h
  have ha := s.block a
  have hc := s.block c
  have hg := s.gap
  have hi : i = 0 ∨ i = 1 := by omega
  have hj : j = 0 ∨ j = 1 := by omega
  have he : i = j ∧ (11-a.val)*s.b = (11-c.val)*s.b := by
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      simp [site] at h ⊢ <;> omega
  have := Nat.eq_of_mul_eq_mul_right s.pos he.2
  have hac : a.val = c.val := by omega
  exact Prod.ext he.1 (Fin.ext hac)

theorem row_inj (x : ℕ) {d : ℕ} (hd : 0 < d) : Function.Injective (s.row x d) := by
  intro i j h
  exact s.inj (Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h))

theorem reflect (i : Index) :
    s.site (i.1.rev,i.2.rev) + s.site i = s.span := by
  rcases i with ⟨j,a⟩
  have he : (11-a.rev.val) + (11-a.val) = 11 := by
    rw [Fin.val_rev]
    omega
  have h := congrArg (fun n => n*s.b) he
  rw [add_mul] at h
  fin_cases j <;> simp [site,span,Fin.val_rev] at h ⊢ <;> omega

theorem near {x d : ℕ} (hn : 3*s.span*d ≤ x) (i j : Index) :
    3*s.row x d j ≤ 4*s.row x d i := by
  have h := Nat.mul_le_mul_right d (s.le_span j)
  rw [mul_assoc] at hn
  unfold row
  omega

/-- Multiples of the prescribed step divisor are built into the layout. -/
theorem exists_of_gap {δ : ℚ} (hδ : 11 < δ) {Q : ℕ} (hQ : 0 < Q) :
    ∃ s : Layout, Q ∣ s.b ∧ δ * (s.b : ℚ) = s.e := by
  have hd : 0 < (δ.den : ℚ) := by exact_mod_cast δ.den_pos
  have hn : 11 * (δ.den : ℤ) < δ.num := by
    have ht := mul_lt_mul_of_pos_right hδ hd
    rw [Rat.mul_den_eq_num] at ht
    exact_mod_cast ht
  have hnat : 11 * δ.den < δ.num.toNat := by omega
  have hg : 11 * (δ.den * Q) < δ.num.toNat * Q := by
    rw [← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hnat hQ
  refine ⟨⟨_,_,Nat.mul_pos δ.den_pos hQ,hg⟩,dvd_mul_left _ _,?_⟩
  change δ * ((δ.den * Q : ℕ) : ℚ) = ((δ.num.toNat * Q : ℕ) : ℚ)
  rw [Nat.cast_mul,Nat.cast_mul,← mul_assoc,Rat.mul_den_eq_num,
    ← Int.cast_natCast (R := ℚ) δ.num.toNat,Int.toNat_of_nonneg (by omega)]

def origin (x d : ℕ) : ℚ := 11 + (x : ℚ) / (s.b*d : ℕ)

theorem shape {δ : ℚ} (hδ : δ * (s.b : ℚ) = s.e) (x : ℕ) {d : ℕ} (hd : 0 < d)
    (i : Index) :
    (lines (s.origin x d) δ i.1 - (i.2.val : ℚ)) * (↑(s.b*d) : ℚ) = s.row x d i := by
  have hb : (s.b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr s.pos.ne'
  have hd' : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rcases i with ⟨j,a⟩
  have ha : a.val ≤ 11 := by omega
  rw [show δ = (s.e : ℚ) / s.b from (eq_div_iff hb).mpr hδ]
  fin_cases j <;> simp [lines,origin,row,site,Nat.cast_sub ha] <;> field_simp <;> ring

theorem wide {δ : ℚ} (hδ : δ * (s.b : ℚ) = s.e) {x d : ℕ} (hd : 0 < d)
    (hn : 3*s.span*d ≤ x) : 24 + δ < s.origin x d := by
  have he := s.gap
  have h₁ : (13*s.b+s.e)*d < x := by
    apply lt_of_lt_of_le _ hn
    apply Nat.mul_lt_mul_of_pos_right _ hd
    unfold span
    omega
  have h₂ : (13*(s.b : ℚ)+s.e)*d < (x : ℚ) := by exact_mod_cast h₁
  unfold origin
  rw [← sub_lt_iff_lt_add',lt_div_iff₀ (Nat.cast_pos.mpr (Nat.mul_pos s.pos hd)),
    Nat.cast_mul,← mul_assoc,show (24 + δ - 11) * s.b = 13*(s.b : ℚ)+s.e by
      linear_combination hδ]
  exact h₂

/-- The two endpoint bounds imply freeness and the comparison of orders
even if the step itself contains repeated prime factors. -/
theorem realize {δ : ℚ} (hδ : δ * (s.b : ℚ) = s.e) {x d : ℕ} (hd : 0 < d)
    (hn : 3*s.span*d ≤ x) (hx : 25 < x)
    (h : ∀ i, (s.row x d i).Prime ∧ s.row x d i % 312 = 17) :
    ∃ g : Grid (lines (s.origin x d) δ), g.D = s.b*d ∧ g.p = s.row x d := by
  have hl (i : Index) : x ≤ s.row x d i := Nat.le_add_right _ _
  have hb : s.b*d < x := by
    apply lt_of_lt_of_le _ hn
    apply Nat.mul_lt_mul_of_pos_right _ hd
    have := s.pos
    unfold span
    omega
  exact ⟨⟨s.b*d,Nat.mul_pos s.pos hd,s.row x d,s.row_inj x hd,fun i => (h i).1,
    fun i => hx.trans_le (hl i),
    fun i => Nat.not_dvd_of_pos_of_lt (Nat.mul_pos s.pos hd) (hb.trans_le (hl i)),
    fun i => by have := (h i).2; omega,s.shape hδ x hd⟩,rfl,rfl⟩

end Layout

def StripePrime (A p : ℕ) : Prop :=
  p.Prime ∧ p % 312 = 17 ∧ p % A = 1

set_option maxHeartbeats 800000 in
private theorem progression {A : ℕ} (ha : 1 < A) (hc : Nat.Coprime 312 A)
    (k n : ℕ) (hk : 3 ≤ k) :
    ∃ x d : ℕ, n ≤ x ∧ 1 ≤ d ∧ ∀ j ∈ range k, StripePrime A (x+j*d) := by
  let R := Nat.chineseRemainder hc 17 1
  have hr : (R : ℕ).Coprime (312*A) := by
    apply Nat.coprime_mul_iff_right.mpr
    constructor
    · rw [← ZMod.isUnit_iff_coprime,(ZMod.natCast_eq_natCast_iff _ _ _).mpr R.prop.1,
        ZMod.isUnit_iff_coprime]
      decide
    · rw [← ZMod.isUnit_iff_coprime,(ZMod.natCast_eq_natCast_iff _ _ _).mpr R.prop.2,
        ZMod.isUnit_iff_coprime]
      exact Nat.coprime_one_left _
  have hr' : (R : ℕ) < 312*A := Nat.chineseRemainder_lt_mul hc 17 1 (by decide) (by omega)
  let _ : NeZero (312*A) := ⟨by omega⟩
  obtain ⟨x,d,hx,hd,h⟩ :=
    GreenTao.part2_full
      (fun p => p.Prime ∧ p % (312*A) = (R : ℕ)) (fun _ hp => hp.1)
      (HqqPrimes.relativeDensity hr hr') k n hk
  refine ⟨x,d,hx,hd,fun j hj => ?_⟩
  have he : x + j*d ≡ (R : ℕ) [MOD 312*A] :=
    (h j hj).2.trans (Nat.mod_eq_of_lt hr').symm
  exact ⟨(h j hj).1,show (x+j*d) % 312 = 17 from
      Eq.trans ((he.of_dvd (dvd_mul_right 312 A)).trans R.prop.1) (by decide : 17 % 312 = 17),
    Eq.trans ((he.of_dvd (dvd_mul_left A 312)).trans R.prop.2) (Nat.mod_eq_of_lt ha)⟩

/-- Unconditional prime grid before the order exclusions. The class
condition can even be imposed modulo the entire prescribed modulus. -/
theorem stripe_grid {δ : ℚ} (hδ : 11 < δ) (L M : ℕ) (hL : 0 < L)
    (hM : M.Coprime 312) (hm : 1 < M) (B : ℕ) :
    ∃ (η : ℚ) (g : Grid (lines η δ)), 24 + δ < η ∧ L ∣ g.D ∧
      (∀ i, B < g.p i ∧ StripePrime M (g.p i)) ∧ ∀ i j, 3*g.p j ≤ 4*g.p i := by
  obtain ⟨s,hb,he⟩ := Layout.exists_of_gap hδ hL
  obtain ⟨u,d,hu,hd,h⟩ := progression hm hM.symm (4*s.span+3) (B+26) (by omega)
  let x := u + 3*s.span*d
  have hn : 3*s.span*d ≤ x := Nat.le_add_left _ _
  have hx : B+25 < x := by unfold x; omega
  have hs (i : Index) : StripePrime M (s.row x d i) := by
    have ht := h (3*s.span+s.site i) (mem_range.mpr (by have := s.le_span i; omega))
    rwa [add_mul,← add_assoc] at ht
  obtain ⟨g,hD,hp⟩ := s.realize he hd hn (by omega) (fun i => ⟨(hs i).1,(hs i).2.1⟩)
  refine ⟨s.origin x d,g,s.wide he hd hn,?_,?_,?_⟩
  · rw [hD]
    exact dvd_mul_of_dvd_left hb d
  · rw [hp]
    exact fun i => ⟨lt_of_lt_of_le (by omega : B < x) (Nat.le_add_right _ _),hs i⟩
  · rw [hp]
    exact s.near hn

/-- Incorporating prime powers here keeps full congruence classes at
positive relative density independent of the prescribed modulus. -/
def wheel (w : ℕ) : ℕ := w.factorial

theorem wheel_pos (w : ℕ) : 0 < wheel w := Nat.factorial_pos _

theorem dvd_wheel {n w : ℕ} (hn : 0 < n) (hw : n ≤ w) : n ∣ wheel w :=
  Nat.dvd_factorial hn hw

structure Class (w c : ℕ) : Prop where
  cop : c.Coprime (312 * wheel w)
  tag : c % 312 = 17
  one : ∀ q : ℕ, q.Prime → q ∣ wheel w → ¬ q ∣ 312 → c ≡ 1 [MOD q]

theorem exists_class (w M : ℕ) (hM : M.Coprime 312) (hm : 1 < M) :
    ∃ c, Class w c ∧ c % M = 1 := by
  let P := (wheel w).primeFactors.filter fun q => ¬ q ∣ 312
  let L := ∏ q ∈ P, q
  have hc : Nat.Coprime 312 L := by
    apply Nat.coprime_of_dvd
    intro q hq h312 hL
    unfold L at hL
    obtain ⟨p,hp,hqp⟩ := (TZPS.prime_dvd_finset_prod_iff hq P id).mp hL
    obtain ⟨hp',hn⟩ := mem_filter.mp hp
    have he := (Nat.prime_dvd_prime_iff_eq hq (Nat.prime_of_mem_primeFactors hp')).mp hqp
    exact hn (he ▸ h312)
  obtain ⟨c,hc₁,hc₂⟩ := Nat.chineseRemainder (hM.symm.mul_right hc) 17 1
  have hu (q : ℕ) (hq : q.Prime) (hw : q ∣ wheel w) (hn : ¬ q ∣ 312) :
      c ≡ 1 [MOD q] := by
    apply (hc₂.of_dvd (dvd_mul_left L M)).of_dvd
    apply dvd_prod_of_mem (fun p => p)
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq,hw,(wheel_pos w).ne'⟩,hn⟩
  refine ⟨c,⟨?_,Eq.trans hc₁ (by decide : 17 % 312 = 17),hu⟩,
    Eq.trans (hc₂.of_dvd (dvd_mul_right M L)) (Nat.mod_eq_of_lt hm)⟩
  have h312 : c.Coprime 312 := by
    rw [← ZMod.isUnit_iff_coprime,(ZMod.natCast_eq_natCast_iff _ _ _).mpr hc₁,
      ZMod.isUnit_iff_coprime]
    decide
  apply h312.mul_right
  apply Nat.coprime_of_dvd
  intro q hq hd hqw
  have hn : ¬ q ∣ 312 := fun h => hq.not_dvd_one (h312.gcd_eq_one ▸ Nat.dvd_gcd hd h)
  have hv := hu q hq hqw hn
  exact hq.not_dvd_one (Nat.dvd_iff_mod_eq_zero.mpr
    (Eq.trans (show 1 % q = c % q from hv.symm) (Nat.dvd_iff_mod_eq_zero.mp hd)))

theorem Class.prime {w c M p : ℕ} (h : Class w c) (hm : 1 < M) (hw : M ≤ w)
    (hc : c % M = 1) (hp : p.Prime) (he : p ≡ c [MOD 312 * wheel w]) :
    StripePrime M p := by
  have hd := dvd_mul_of_dvd_right (dvd_wheel (show 0 < M by omega) hw) 312
  exact ⟨hp,Eq.trans (he.of_dvd (dvd_mul_right 312 (wheel w))) h.tag,
    Eq.trans (he.of_dvd hd) hc⟩

/-- x is the smallest prime, d is the step in the integer layout.
Both parameters refer to the original scale, before division by W. -/
def rows (s : Layout) (w c N : ℕ) : Finset (ℕ × ℕ) := by
  classical
  let X := wheel w*N
  exact (range (X+1) ×ˢ Icc 1 X).filter fun z =>
    wheel w ∣ z.2 ∧ X ≤ 4*z.1 ∧ 3*(z.1+s.span*z.2) ≤ X ∧
    ∀ i, (s.row z.1 z.2 i).Prime ∧ s.row z.1 z.2 i ≡ c [MOD 312 * wheel w]

theorem mem_rows {s : Layout} {w c N x d : ℕ} :
    (x,d) ∈ rows s w c N ↔
      x ≤ wheel w*N ∧ 0 < d ∧ d ≤ wheel w*N ∧ wheel w ∣ d ∧ wheel w*N ≤ 4*x ∧
      3*(x+s.span*d) ≤ wheel w*N ∧
      ∀ i, (s.row x d i).Prime ∧ s.row x d i ≡ c [MOD 312 * wheel w] := by
  classical
  simp only [rows,mem_filter,mem_product,mem_range,mem_Icc,Nat.lt_succ_iff,and_assoc]
  rfl

/-- The normalisation in the counting bounds uses N as the size after
the W trick. The factor 1/span is required on both sides. -/
def normal (s : Layout) (w N : ℕ) : ℝ :=
  (N : ℝ)^2 / s.span *
    ((wheel w : ℝ) / (wheel w).totient / Real.log N)^24

end
end Hqq17.Align

end

-- Rational.Align.Selection
section

/-!
Selection from the lower count for prime rows and the upper count for
overlapping order factors. Both estimates use the same scale and the
same order of the quantifiers. In particular, neither cutoff can depend
on the denominator of the rational gap.
-/

namespace Hqq17.Align

open GreenTao Probe Finset
noncomputable section

def badRows (T e : ℕ) (s : Layout) (w c N : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (rows s w c N).filter fun z => Conflict T e (s.row z.1 z.2)

def LowerBound : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ s : Layout, ∃ w₀, ∀ w ≥ w₀, ∀ c, Class w c →
    ∃ N₀, ∀ N : ℕ, N₀ ≤ N → N.Prime → a * normal s w N ≤ ((rows s w c N).card : ℝ)

def UpperBound : Prop :=
  ∀ a : ℝ, 0 < a → ∃ T e : ℕ, 2 ≤ T ∧ ∀ s : Layout, ∃ w₀, ∀ w ≥ w₀, ∀ c, Class w c →
    ∃ N₀, ∀ N : ℕ, N₀ ≤ N → N.Prime → ((badRows T e s w c N).card : ℝ) < a * normal s w N

def GridSelection : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ (δ : ℚ), 11 < δ → ∀ L M : ℕ, 0 < L →
    M.Coprime 312 → 1 < M → ∀ B : ℕ,
    ∃ (η : ℚ) (g : Grid (lines η δ)), 24 + δ < η ∧ L ∣ g.D ∧
      (∀ i, B < g.p i ∧ StripePrime M (g.p i)) ∧ Separated C g.p

theorem selection_of_bounds (lower : LowerBound) (upper : UpperBound) : GridSelection := by
  classical
  obtain ⟨a,ha,hl⟩ := lower
  obtain ⟨T,e,hT,hu⟩ := upper a ha
  refine ⟨limit T e,limit_pos T e,?_⟩
  intro δ hδ L M hL hM hm B
  obtain ⟨s,hb,he⟩ := Layout.exists_of_gap hδ hL
  obtain ⟨w₁,hl⟩ := hl s
  obtain ⟨w₂,hu⟩ := hu s
  let w := max M (max w₁ w₂)
  obtain ⟨c,hc',hcm⟩ := exists_class w M hM hm
  obtain ⟨N₁,h₁⟩ := hl w (by unfold w; omega) c hc'
  obtain ⟨N₂,h₂⟩ := hu w (by unfold w; omega) c hc'
  obtain ⟨N,hN,hpr⟩ := Nat.exists_infinite_primes (max (4*(B+26)) (max N₁ N₂))
  have hlt : (badRows T e s w c N).card < (rows s w c N).card := by
    exact_mod_cast (h₂ N (by omega) hpr).trans_le (h₁ N (by omega) hpr)
  obtain ⟨⟨x,d⟩,hr,hn⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hgood : ¬ Conflict T e (s.row x d) :=
    fun hh => hn (mem_filter.mpr ⟨hr,hh⟩)
  obtain ⟨_,hd,_,_,hx,hspan,hp⟩ := mem_rows.mp hr
  have hx' : B+25 < x := by
    have := Nat.le_mul_of_pos_left N (wheel_pos w)
    omega
  have hnear : 3*s.span*d ≤ x := by rw [mul_assoc]; omega
  have hclass (i : Index) := hc'.prime hm (le_max_left _ _) hcm (hp i).1 (hp i).2
  obtain ⟨g,hD,hg⟩ := s.realize he hd hnear (by omega) (fun i => ⟨(hp i).1,(hclass i).2.1⟩)
  refine ⟨s.origin x d,g,s.wide he hd hnear,?_,?_,separated g hT ?_ ?_⟩
  · rw [hD]
    exact dvd_mul_of_dvd_left hb _
  · rw [hg]
    exact fun i => ⟨lt_of_lt_of_le (by omega : B < x) (Nat.le_add_right _ _),hclass i⟩
  · rw [hg]
    exact s.near hnear
  · rwa [hg]

end
end Hqq17.Align

end
