import Mathlib
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.FieldSupply
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.AlphabetProof
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.FourierTools
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part006
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Shares the quartic-two coordinate and analysis setup from the Goldbach mini-fleet (Apache-2.0).
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture (2e79e8c715).

section

/-!
Uniform separation of one coordinate in a discrete additive semigroup in
the plane, along unbounded integer scales. No basis of the semigroup is
needed. The same scales will work for both real embeddings.
-/

namespace CubicCount
open Finset
open scoped Classical

structure Isolated (P : ℝ → ℝ → Prop) : Prop where
  zero : P 0 0
  add : ∀ {x y u v}, P x y → P u v → P (x+u) (y+v)
  gap : ∀ {x y u v}, P x y → P u v → |x-u| ≤ 1/100 → |y-v| ≤ 1/100 → x = u ∧ y = v

namespace Isolated
variable {P : ℝ → ℝ → Prop} (h : Isolated P)

include h in
theorem scale {x y : ℝ} (hp : P x y) (n : ℕ) : P (n*x) (n*y) := by
  induction n with
  | zero => simpa using h.zero
  | succ n ih => simpa [Nat.cast_add,add_mul] using h.add ih hp

private theorem det {x y u v a b c d : ℝ} (hne : a ≠ c ∨ b ≠ d)
    (hx : a*x+b*u=c*x+d*u) (hy : a*y+b*v=c*y+d*v) : x*v = u*y := by
  rcases hne with h|h
  · apply mul_left_cancel₀ (sub_ne_zero.mpr h)
    linear_combination v*hx - u*hy
  · apply mul_left_cancel₀ (sub_ne_zero.mpr h)
    linear_combination x*hy - y*hx

private theorem slice_card (q : ℕ) (hq : 1 ≤ q) :
    (Icc (-(400000*(q:ℤ)^2)) (400000*(q:ℤ)^2)).card <
      ((range (1000*q+1)) ×ˢ (range (1000*q+1))).card := by
  rw [Int.card_Icc,card_product,card_range]
  rw [show 400000*(q:ℤ)^2+1 - -(400000*(q:ℤ)^2) = ↑(800000*q^2+1:ℕ) by
        push_cast; ring,Int.toNat_natCast]
  nlinarith

private theorem span_bd {x u t : ℝ} {q : ℕ} (hx : |x| ≤ t) (hu : |u| ≤ t)
    {a b : ℕ} (ha : a ≤ 1000*q) (hb : b ≤ 1000*q) :
    |(a:ℝ)*x+(b:ℝ)*u| ≤ 2000*q*t := by
  apply (abs_add_le _ _).trans
  simp only [abs_mul,Nat.abs_cast]
  calc
    _ ≤ 1000*q*t+1000*q*t := by
      gcongr <;> first | exact_mod_cast ha | exact_mod_cast hb
    _ = _ := by ring

include h in
theorem collinear {x y u v : ℝ} {q : ℕ} (hq : 1 ≤ q)
    (hp : P x y) (hr : P u v) (hx : |x| ≤ 1/(1000000*q))
    (hu : |u| ≤ 1/(1000000*q)) (hy : |y| ≤ 2*q) (hv : |v| ≤ 2*q) :
    x*v = u*y := by
  let A := range (1000*q+1) ×ˢ range (1000*q+1)
  let X := fun a : ℕ × ℕ => (a.1:ℝ)*x + (a.2:ℝ)*u
  let Y := fun a : ℕ × ℕ => (a.1:ℝ)*y + (a.2:ℝ)*v
  have hp' (a : ℕ × ℕ) : P (X a) (Y a) := h.add (h.scale hp a.1) (h.scale hr a.2)
  have ha (a : ℕ × ℕ) (he : a ∈ A) : a.1 ≤ 1000*q ∧ a.2 ≤ 1000*q := by
    simpa [A] using he
  have hx' (a : ℕ × ℕ) (he : a ∈ A) : |X a| ≤ 1/200 := by
    have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
    apply (span_bd hx hu (ha _ he).1 (ha _ he).2).trans
    field_simp
    norm_num
  have hmap (a : ℕ × ℕ) (he : a ∈ A) :
      ⌊100 * Y a⌋ ∈ Icc (-(400000*(q:ℤ)^2)) (400000*(q:ℤ)^2) := by
    have ht : |Y a| ≤ 2000*q*(2*q) := span_bd hy hv (ha _ he).1 (ha _ he).2
    rw [mem_Icc,Int.le_floor,← Int.lt_add_one_iff,Int.floor_lt]
    push_cast
    obtain ⟨hl,hr⟩ := abs_le.mp ht
    constructor <;> linarith
  obtain ⟨a,ha,b,hb,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (f:=fun a => ⌊100*Y a⌋) (slice_card q hq) (fun i hi => hmap i hi)
  have h₁ : |X a - X b| ≤ 1/100 := by
    apply (abs_sub _ _).trans
    linarith [hx' a ha,hx' b hb]
  have h₂ : |Y a - Y b| ≤ 1/100 := by
    have h₁ := Int.floor_le (100 * Y a)
    have h₂ := Int.lt_floor_add_one (100 * Y a)
    rw [he] at h₁ h₂
    apply abs_le.mpr
    constructor <;> linarith [Int.floor_le (100 * Y b),Int.lt_floor_add_one (100 * Y b)]
  have hxy := h.gap (hp' a) (hp' b) h₁ h₂
  apply det _ hxy.1 hxy.2
  exact_mod_cast (not_and_or.mp (mt Prod.ext_iff.mpr hne))

include h in
/-- At arbitrarily large integer scales q, every point in the |y| ≤ q
strip has zero first coordinate or first coordinate of size ≫ 1/q. -/
theorem arbitrarily_large (m : ℕ) :
    ∃ q : ℕ, m+1 ≤ q ∧ ∀ x y, P x y → |y| ≤ q → x ≠ 0 → 1/(1000000*q) ≤ |x| := by
  by_contra hbad
  push Not at hbad
  choose! x y hp hy hx hb using hbad
  let z := m+1
  have link (q : ℕ) (hq : m+1 ≤ q) : x q * y (q+1) = x (q+1) * y q := by
    have hq' : m+1 ≤ q+1 := by omega
    have hR : 1 ≤ (q:ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
    apply h.collinear (q:=q) (by omega) (hp q hq) (hp _ hq') (hb _ hq).le
    · apply (hb _ hq').le.trans
      push_cast
      gcongr
      linarith
    · exact (hy _ hq).trans (by linarith)
    · apply (hy _ hq').trans
      push_cast
      linarith
  have hall (q : ℕ) (hq : z ≤ q) : y q = x q * (y z / x z) := by
    induction q, hq using Nat.le_induction with
    | base => rw [mul_div_cancel₀ _ (hx z le_rfl)]
    | succ q hq ih =>
      apply mul_left_cancel₀ (hx q hq)
      rw [link q hq,ih]
      ring
  let r := y z / x z
  obtain ⟨q,hq⟩ := exists_nat_gt (|r|+z+1)
  have hq' : z ≤ q := by exact_mod_cast
    (show (z:ℝ) ≤ q by linarith [abs_nonneg r])
  have hq'' : 1 ≤ (q:ℝ) := by linarith [(show 0 ≤ (z:ℝ) from Nat.cast_nonneg z),abs_nonneg r]
  have h1 : |x q| ≤ 1/100 := by
    apply (hb _ hq').le.trans
    gcongr
    linarith
  have h2 : |y q| ≤ 1/100 := by
    rw [hall q hq',abs_mul]
    apply (mul_le_mul_of_nonneg_right (hb _ hq').le (abs_nonneg _)).trans
    change (1/(1000000 * (q:ℝ))) * |r| ≤ _
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith [(show 0 ≤ (z:ℝ) from Nat.cast_nonneg z)]
  exact hx q hq' (h.gap (hp _ hq') h.zero (by simpa using h1) (by simpa using h2)).1

end Isolated
end CubicCount

/-!
Reflection interchanges the real embeddings. If two units are close
on both log axes, the square of their ratio is forced to be one by
the norm inequality, even with no bound on the complex phase.
-/

namespace Quartic5.Word
open Finset
open scoped Classical

variable {t : ℝ} (h : t^4 = 5) {x y : Quad}

noncomputable def logAt (t : ℝ) (i : Fin 3) (x : Quad) :=
  Real.log |realPlaces t i x|

def unitPoint (t : ℝ) (a b : ℝ) := ∃ x : Quad, (normForm x).natAbs = 1 ∧
  logAt t 0 x = a ∧ logAt t 1 x = b

theorem unit_mul (hx : (normForm x).natAbs = 1) (hy : (normForm y).natAbs = 1) :
    (normForm (prod x y)).natAbs = 1 := by
  rw [norm_prod, Int.natAbs_mul,hx,hy]

include h in
theorem place_inj (i : Fin 3) : Function.Injective (realPlaces t i) := by
  intro x y he
  by_contra hne
  have hz : realPlaces t i (x-y) = 0 := by rw [map_sub,he,sub_self]
  have hc := arch_ne h (sub_ne_zero.mpr hne)
  fin_cases i
  · exact hc 0 (by simp only [arch_zero,show ev t (x-y) = 0 from hz,Complex.ofReal_zero])
  · exact hc 1 (by simp only [arch_one,show ev (-t) (x-y) = 0 from hz,Complex.ofReal_zero])
  · exact hc 0 (by simp only [arch_zero,show ev t (x-y) = 0 from hz,Complex.ofReal_zero])

include h in
theorem place_ne (hx : (normForm x).natAbs = 1) (i : Fin 3) : realPlaces t i x ≠ 0 := by
  intro he
  have h0 := place_inj h i (he.trans (map_zero _).symm)
  rw [h0] at hx
  exact (by decide : (normForm 0).natAbs ≠ 1) hx

include h in
theorem logAt_mul (hx : (normForm x).natAbs = 1)
    (hy : (normForm y).natAbs = 1) (i : Fin 3) :
    logAt t i (prod x y) = logAt t i x + logAt t i y := by
  unfold logAt
  rw [places_mul h,abs_mul, Real.log_mul (abs_ne_zero.mpr (place_ne h hx i))
    (abs_ne_zero.mpr (place_ne h hy i))]

private lemma small_exp {a : ℝ} (ha : a ≠ 0) (hs : |Real.log (|a|)| ≤ 1/10) :
    9/10 ≤ |a| ∧ |a^2-1| ≤ 1/4 := by
  have hh : |Real.log (a^2)| ≤ 1/5 := by
    rw [← sq_abs,Real.log_pow,abs_mul]
    rw [Real.log_abs] at hs
    norm_num
    linarith
  have hu := (Real.exp_le_exp.mpr (abs_le.mp hh).2).trans
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))
  have hl := Real.add_one_le_exp (Real.log (a^2))
  have ha' := Real.add_one_le_exp (Real.log |a|)
  rw [Real.exp_log (by positivity)] at hu hl
  rw [Real.exp_log (abs_pos.mpr ha)] at ha'
  exact ⟨by linarith [(abs_le.mp hs).1], abs_le.mpr
    ⟨by linarith [(abs_le.mp hh).1],by linarith⟩⟩

include h in
lemma unit_square (hx : (normForm x).natAbs = 1) (ha : |logAt t 0 x| ≤ 1/10)
    (hb : |logAt t 1 x| ≤ 1/10) : prod x x = one := by
  have h₀ : 9/10 ≤ |ev t x| ∧ |(ev t x)^2-1| ≤ 1/4 :=
    small_exp (place_ne h hx 0) ha
  have h₁ : 9/10 ≤ |ev (-t) x| ∧ |(ev (-t) x)^2-1| ≤ 1/4 :=
    small_exp (place_ne h hx 1) hb
  have hnorm := places_unit h hx
  rw [Fin.prod_univ_three,arch_zero,arch_one,arch_two,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs] at hnorm
  change |ev t x|^1 * |ev (-t) x|^1 * ‖complexPlace t x‖^2 = 1 at hnorm
  rw [pow_one,pow_one] at hnorm
  have hc : ‖complexPlace t x‖^2 ≤ 2 := by
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul h₀.1 h₁.1 (by norm_num) (abs_nonneg _)) (sq_nonneg ‖complexPlace t x‖)
    linarith
  have hd : ‖complexPlace t (prod x x) - complexPlace t one‖ ≤ 3 := by
    apply (norm_sub_le _ _).trans
    rw [complexPlace_mul h,norm_mul,← pow_two,show complexPlace t one = 1 by
      simp [complexPlace,one,evalQ_def],show ‖(1:ℂ)‖ = 1 by simp]
    linarith
  by_contra hne
  have hn := places_separate h hne
  rw [Fin.prod_univ_three,arch_zero,arch_zero,arch_one,arch_one,arch_two,arch_two,
    ← Complex.ofReal_sub,← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs] at hn
  change 1 ≤ |ev t (prod x x) - ev t one|^1 * |ev (-t) (prod x x) - ev (-t) one|^1 *
    ‖complexPlace t (prod x x) - complexPlace t one‖^2 at hn
  rw [ev_mul h,ev_mul (by rw [Even.neg_pow (show Even 4 from ⟨2,rfl⟩),h] : (-t)^4=5),
    show ev t one = 1 by simp [ev,one,evalQ_def],
    show ev (-t) one = 1 by simp [ev,one,evalQ_def],←pow_two,←pow_two,pow_one,pow_one] at hn
  have hh : (1:ℝ) ≤ 1/4 * (1/4) * 3^2 :=
    hn.trans (mul_le_mul (mul_le_mul h₀.2 h₁.2 (abs_nonneg _) (by norm_num))
      (pow_le_pow_left₀ (norm_nonneg _) hd 2) (sq_nonneg _) (by norm_num))
  norm_num at hh

lemma unit_inv (hx : (normForm x).natAbs = 1) :
    ∃ z : Quad, prod z x = one ∧ (normForm z).natAbs = 1 := inverse_exists hx

include h in
theorem close_sign (hx : (normForm x).natAbs = 1) (hy : (normForm y).natAbs = 1)
    (ha : |logAt t 0 x - logAt t 0 y| ≤ 1/10)
    (hb : |logAt t 1 x - logAt t 1 y| ≤ 1/10) : x = y ∨ x = -y := by
  obtain ⟨z,hz,hz'⟩ := unit_inv hy
  have hl (i : Fin 3) : logAt t i (prod x z) = logAt t i x - logAt t i y := by
    have he := logAt_mul h hz' hy i
    rw [hz,show logAt t i one = 0 by fin_cases i <;> simp [logAt,realPlaces,ev,one,evalQ_def]] at he
    rw [logAt_mul h hx hz' i]
    linarith
  have hs := unit_square h (unit_mul hx hz') (by rwa [hl]) (by rwa [hl])
  have hyx : prod (prod x z) y = x := by rw [prod_assoc,hz,prod_comm,one_prod]
  have he : (realPlaces t 0 x)^2 = (realPlaces t 0 y)^2 := by
    rw [← hyx,places_mul h,mul_pow,pow_two (realPlaces _ _ (prod x z)),←places_mul h,hs]
    simp [realPlaces,ev,one,evalQ_def]
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ he with he | he
  · exact Or.inl (place_inj h 0 he)
  exact Or.inr (place_inj h 0 (he.trans (map_neg _ _).symm))

include h in
theorem unit_isolated : CubicCount.Isolated (unitPoint t) := by
  constructor
  · exact ⟨one,norm_one ▸ by decide,by simp [logAt,realPlaces,ev,one,evalQ_def],
      by simp [logAt,realPlaces,ev,one,evalQ_def]⟩
  · rintro _ _ _ _ ⟨x,hx,rfl,rfl⟩ ⟨y,hy,rfl,rfl⟩
    exact ⟨_,unit_mul hx hy,logAt_mul h hx hy _,logAt_mul h hx hy _⟩
  · rintro _ _ _ _ ⟨x,hx,rfl,rfl⟩ ⟨y,hy,rfl,rfl⟩ h₁ h₂
    rcases close_sign h hx hy (h₁.trans (by norm_num)) (h₂.trans (by norm_num)) with he | he <;>
      rw [he] <;> simp [logAt]

def scaleGood (t : ℝ) (q : ℕ) := 1 ≤ q ∧
  ∀ a b, unitPoint t a b → |b| ≤ q → a ≠ 0 → 1/(1000000*q) ≤ |a|

include h in
theorem scaleGood_exists (m : ℕ) : ∃ q : ℕ, m+1 ≤ q ∧ scaleGood t q := by
  obtain ⟨q,hq,hg⟩ := (unit_isolated h).arbitrarily_large m
  exact ⟨q,hq,by omega,hg⟩

def next (i : Fin 3) : Fin 3 := if i = 1 then 0 else 1

theorem units_reflect (hx : (normForm x).natAbs = 1) : (normForm (reflect x)).natAbs = 1 :=
  by rwa [norm_reflect]

theorem unitPoint_at (t : ℝ) (hx : (normForm x).natAbs = 1) (i : Fin 3) :
    unitPoint t (logAt t i x) (logAt t (next i) x) := by
  fin_cases i
  · exact ⟨x,hx,rfl,rfl⟩
  · refine ⟨reflect x,units_reflect hx,?_,?_⟩
    · change Real.log |ev t (reflect x)| = Real.log |ev (-t) x|
      rw [ev_reflect]
    · change Real.log |ev (-t) (reflect x)| = Real.log |ev t x|
      rw [ev_reflect,neg_neg]
  · exact ⟨x,hx,rfl,rfl⟩

include h in
theorem logAt_gap {q : ℕ} (hq : scaleGood t q)
    (hx : (normForm x).natAbs = 1) (hy : (normForm y).natAbs = 1)
    (i : Fin 3) (hs : |logAt t (next i) x - logAt t (next i) y| ≤ q)
    (he : logAt t i x ≠ logAt t i y) :
    1/(1000000*q) ≤ |logAt t i x - logAt t i y| := by
  obtain ⟨z,hz,hz'⟩ := unit_inv hy
  have hl (j : Fin 3) : logAt t j (prod x z) = logAt t j x - logAt t j y := by
    have hem := logAt_mul h hz' hy j
    rw [hz,show logAt t j one = 0 by fin_cases j <;> simp [logAt,realPlaces,ev,one,evalQ_def]] at hem
    rw [logAt_mul h hx hz' j]
    linarith
  have hp := unitPoint_at t (unit_mul hx hz') i
  rw [hl,hl] at hp
  exact hq.2 _ _ hp hs (sub_ne_zero.mpr he)

private theorem rel_smaller {a b Q : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hq : 0 < Q) (hs : 1/Q ≤ |Real.log a - Real.log b|) :
    b ≤ (Q+1) * |a-b| := by
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log ha hab)),neg_sub,
    ← Real.log_div (ha.trans_le hab).ne' ha.ne'] at hs
  have he := hs.trans (Real.log_le_sub_one_of_pos (div_pos (ha.trans_le hab) ha))
  rw [le_sub_iff_add_le] at he
  rw [abs_of_nonpos (sub_nonpos.mpr hab)]
  field_simp at he
  linarith

private theorem relative {a b Q : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hne : a ≠ b) (hq : 0 < Q)
    (hs : Real.log |a| ≠ Real.log |b| → 1/Q ≤ abs (Real.log |a| - Real.log |b|)) :
    |a| ≤ (Q+1) * |a-b| := by
  by_cases he : Real.log |a| = Real.log |b|
  · have ht : |a| = |b| := Real.log_injOn_pos (abs_pos.mpr ha) (abs_pos.mpr hb) he
    have hn := (abs_eq_abs.mp ht).resolve_left hne
    rw [show a-b = 2*a by linarith,abs_mul,abs_of_pos (show 0 < (2:ℝ) by norm_num)]
    nlinarith [abs_nonneg a]
  apply le_trans _ (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub a b) (by positivity))
  rcases le_total |a| |b| with hr|hr
  · exact hr.trans (rel_smaller (abs_pos.mpr ha) hr hq (hs he))
  · rw [abs_sub_comm |a|]
    exact rel_smaller (abs_pos.mpr hb) hr hq
      ((hs he).trans_eq (abs_sub_comm _ _))

noncomputable def ratio (q : ℕ) : ℝ := 1000000*(q:ℝ)+1

include h in
theorem place_relative {q : ℕ} (hq : scaleGood t q)
    (hx : (normForm x).natAbs = 1) (hy : (normForm y).natAbs = 1)
    (i : Fin 3) (hs : |logAt t (next i) x - logAt t (next i) y| ≤ q) (hne : x ≠ y) :
    |realPlaces t i x| ≤ ratio q * |realPlaces t i x - realPlaces t i y| := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq.1
  exact relative (Q:=1000000*(q:ℝ)) (place_ne h hx i) (place_ne h hy i) (fun he => hne (place_inj h i he))
    (by positivity) (logAt_gap h hq hx hy i hs)

include h in
theorem place_relative_add {q : ℕ} (hq : scaleGood t q)
    (hx : (normForm x).natAbs = 1) (hy : (normForm y).natAbs = 1)
    (i : Fin 3) (hs : |logAt t (next i) x - logAt t (next i) y| ≤ q) (hne : x ≠ -y) :
    |realPlaces t i x| ≤ ratio q * |realPlaces t i x + realPlaces t i y| := by
  have hy' : (normForm (-y)).natAbs = 1 := by simpa using hy
  have hs' : |logAt t (next i) x - logAt t (next i) (-y)| ≤ q := by
    simpa [logAt] using hs
  simpa only [map_neg, sub_neg_eq_add] using place_relative h hq hx hy' i hs' hne

end Quartic5.Word

/-!
Integer bins on the logarithmic axes, with a fixed multiplicity bound
on every pair of bins. Only the size and diameter of the unit pool enter.
-/

namespace Quartic5.Word
open Finset
open scoped Classical

variable {U : Type*} [Fintype U] {v : U → Quad} {t D : ℝ} {q m s n : ℕ}

structure Window (t : ℝ) (q : ℕ) (v : U → Quad) : Prop where
  root : t^4 = 5
  inj : Function.Injective v
  unit : ∀ x, (normForm (v x)).natAbs = 1
  size : ∀ i x, 2 * |logAt t i (v x)| ≤ q

noncomputable def bin (t : ℝ) (v : U → Quad) (i : Fin 3) (x : U) :=
  ⌊logAt t i (v x)⌋

def around (s : ℕ) (b : ℤ) := Icc (b-(s:ℤ)) (b+(s:ℤ))

theorem around_card (s : ℕ) (b : ℤ) : (around s b).card = 2*s+1 := by
  unfold around
  rw [Int.card_Icc]
  omega

def width (s : ℕ) := 11979 * (2*s+1)

theorem width_pos (s : ℕ) : 0 < width s := by unfold width; positivity

theorem width_large (s : ℕ) : 11979 ≤ width s := by unfold width; omega

private theorem bin_bound {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hd : 0 < D) (hs : Real.log D ≤ (s:ℝ)) (he : |a| ≤ D*|b|) :
    ⌊Real.log |a|⌋ ≤ ⌊Real.log |b|⌋+(s:ℤ) := by
  have hl := Real.log_le_log (abs_pos.mpr ha) he
  rw [Real.log_mul hd.ne' (abs_ne_zero.mpr hb)] at hl
  rw [← Int.lt_add_one_iff,Int.floor_lt]
  push_cast
  linarith [Int.lt_floor_add_one (Real.log |b|)]

namespace Window
variable (H : Window t q v)

private lemma small_cell (a : ℤ) {r : ℝ} (h : ⌊r⌋ = a) :
    ⌊10*r⌋ ∈ Icc (10*a) (10*a+9) := by
  have hl := Int.floor_le r
  have hu := Int.lt_floor_add_one r
  rw [h] at hl hu
  rw [mem_Icc,Int.le_floor,← Int.lt_add_one_iff,Int.floor_lt]
  push_cast
  constructor <;> linarith

private lemma small_gap {r s : ℝ} (h : ⌊10*r⌋ = ⌊10*s⌋) : |r-s| ≤ 1/10 := by
  have hl := Int.floor_le (10*r)
  have hu := Int.lt_floor_add_one (10*r)
  rw [h] at hl hu
  exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one (10*s)],by linarith [Int.floor_le (10*s)]⟩

include H in
theorem joint (i j : Fin 3) (hne : next i = j) (a b : ℤ) :
    (univ.filter fun x => bin t v i x = a ∧ bin t v j x = b).card ≤ 1331 := by
  let tag (x : U) := (⌊10 * logAt t i (v x)⌋, ⌊10 * logAt t j (v x)⌋,
    decide (0 < realPlaces t 0 (v x)))
  let A := Icc (10*a) (10*a+9) ×ˢ Icc (10*b) (10*b+9) ×ˢ (univ : Finset Bool)
  have hc : A.card ≤ 1331 := by
    unfold A
    rw [card_product,card_product,Int.card_Icc,Int.card_Icc,
      show 10*a+9+1-10*a=10 by ring,show 10*b+9+1-10*b=10 by ring]
    decide
  apply le_trans _ hc
  apply card_le_card_of_injOn tag
  · intro x hx
    obtain ⟨ha,hb⟩ := (mem_filter.mp hx).2
    exact mem_product.mpr ⟨small_cell _ ha,mem_product.mpr ⟨small_cell _ hb,mem_univ _⟩⟩
  intro x _ y _ he
  simp only [tag,Prod.mk.injEq,decide_eq_decide] at he
  have hi := small_gap he.1
  have hj := small_gap he.2.1
  have hh : v x = v y ∨ v x = -v y := by
    apply close_sign H.root (H.unit x) (H.unit y) <;> subst j <;> fin_cases i
    · exact hi
    · exact hj
    · exact hi
    · exact hj
    · exact hi
    · exact hj
  rcases hh with hxy|hxy
  · exact H.inj hxy
  have hh' := he.2.2
  rw [hxy,map_neg] at hh'
  have hn := place_ne H.root (H.unit y) 0
  rcases lt_or_gt_of_ne hn with hlt|hgt
  · linarith [hh'.mp (neg_pos.mpr hlt)]
  linarith [hh'.mpr hgt]

include H in
theorem at_most (i j : Fin 3) (hne : next i = j) (T : Finset U) (A B : Finset ℤ)
    (hA : ∀ x ∈ T, bin t v i x ∈ A) (hB : ∀ x ∈ T, bin t v j x ∈ B) :
    T.card ≤ 1331 * (A.card * B.card) := by
  rw [← card_product]
  apply card_le_mul_card_image_of_maps_to (f:=fun x => (bin t v i x,bin t v j x))
    (fun x hx => mem_product.mpr ⟨hA _ hx,hB _ hx⟩)
  rintro ⟨a,b⟩ _
  apply le_trans _ (H.joint i j hne a b)
  apply card_le_card
  exact fun _ hx => mem_filter.mpr ⟨mem_univ _,Prod.mk.inj (mem_filter.mp hx).2⟩

omit [Fintype U] in
include H in
theorem fits (i : Fin 3) (hd : 0 < D) (hs : Real.log D ≤ (s:ℝ)) (x y : U)
    (he : CubicCount.Near D (realPlaces t i (v x)) (realPlaces t i (v y))) :
    bin t v i x ∈ around s (bin t v i y) := by
  have h₁ := place_ne H.root (H.unit x) i
  have h₂ := place_ne H.root (H.unit y) i
  exact mem_Icc.mpr ⟨sub_le_iff_le_add.mpr (bin_bound h₂ h₁ hd hs he.2),
    bin_bound h₁ h₂ hd hs he.1⟩

omit [Fintype U] in
include H in
theorem mem (i : Fin 3) (x : U) : bin t v i x ∈ around q 0 := by
  have hh := H.size i x
  unfold bin around
  rw [mem_Icc, Int.le_floor,← Int.lt_add_one_iff,Int.floor_lt]
  push_cast
  constructor <;> linarith [le_abs_self (logAt t i (v x)),neg_le_abs (logAt t i (v x)),
    (show 0 ≤ (q:ℝ) by positivity)]

include H in
theorem bins (hq : 1 ≤ q) (i : Fin 3) :
    (univ.image (bin t v i)).card ≤ width s * q := by
  have h : univ.image (bin t v i) ⊆ around q 0 := by
    intro a ha
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    exact H.mem i x
  apply (card_le_card h).trans
  rw [around_card]
  exact le_trans (by omega : 2*q+1 ≤ 11979*q) (Nat.mul_le_mul_right _ (width_large s))

include H in
theorem total : Fintype.card U ≤ 1331 * ((2*q+1)*(2*q+1)) := by
  rw [← card_univ]
  have hh := H.at_most 0 1 (by decide) univ (around q 0) (around q 0)
    (fun x _ => H.mem 0 x) (fun x _ => H.mem 1 x)
  rwa [around_card] at hh

include H in
theorem total_bound (hq : 1 ≤ q) : Fintype.card U ≤ width s * q^2 := by
  apply H.total.trans
  calc
    _ ≤ 1331 * ((3*q)*(3*q)) := by gcongr <;> omega
    _ = 11979 * q^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (width_large s)

include H in
theorem strip (hq : 1 ≤ q) (i : Fin 3) (hd : 0 < D) (hs : Real.log D ≤ (s:ℝ)) (y : U) :
    (univ.filter fun x => CubicCount.Near D (realPlaces t i (v x))
       (realPlaces t i (v y))).card ≤ width s * q := by
  let j := next i
  have hij : next i = j := rfl
  apply (H.at_most i j hij _ (around s (bin t v i y)) (around q 0)
    (fun x hx => H.fits i hd hs _ _ (mem_filter.mp hx).2) (fun x _ => H.mem j x)).trans
  rw [around_card,around_card]
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega : 2*q+1 ≤ 3*q))).trans
  unfold width
  nlinarith

noncomputable def axis (H : Window t q v) (hq : 1 ≤ q)
    (hd : 0 < D) (hs : Real.log D ≤ (s:ℝ)) (i : Fin 3) :
    CubicCount.Axis (fun x => realPlaces t i (v x)) D q (width s) where
  bin := bin t v i
  around := around s
  bins := H.bins hq i
  band := by intro b; rw [around_card]; unfold width; omega
  fits := H.fits i hd hs
  strip := H.strip hq i hd hs
  total := H.total_bound hq

omit [Fintype U] in
include H in
theorem span (i : Fin 3) (x y : U) :
    |logAt t i (v x) - logAt t i (v y)| ≤ q := by
  apply (abs_sub _ _).trans
  linarith [H.size i x,H.size i y]

omit [Fintype U] in
include H in
theorem relative (hq : scaleGood t q) (i : Fin 3) :
    CubicCount.Separated (fun x => realPlaces t i (v x)) (ratio q) :=
  ⟨(place_inj H.root i).comp H.inj, fun x y h => place_relative H.root hq
    (H.unit x) (H.unit y) i (H.span _ _ _) (H.inj.ne h)⟩

omit [Fintype U] in
include H in
theorem true_opp {x y : U} (he : realPlaces t 0 (v x) + realPlaces t 0 (v y) = 0) :
    v x + v y = 0 := by
  apply place_inj H.root 0
  rw [map_zero,map_add]
  exact he

omit [Fintype U] in
include H in
theorem same_opp {x y : U} (he : realPlaces t 0 (v x) + realPlaces t 0 (v y) = 0)
    (i : Fin 3) : realPlaces t i (v x) + realPlaces t i (v y) = 0 := by
  rw [← map_add,H.true_opp he,map_zero]

omit [Fintype U] in
include H in
theorem relative_add (hq : scaleGood t q) (i : Fin 3) (x y : U)
    (hne : realPlaces t 0 (v x) + realPlaces t 0 (v y) ≠ 0) :
    |realPlaces t i (v x)| ≤ ratio q *
      |realPlaces t i (v x) + realPlaces t i (v y)| := by
  apply place_relative_add H.root hq (H.unit x) (H.unit y) i (H.span _ _ _)
  rintro he
  rw [he,map_neg,neg_add_cancel] at hne
  exact hne rfl

end Window

noncomputable def gapSize (n q : ℕ) := (4*(n:ℝ)+8) * ratio q

theorem gapScale (n q : ℕ) : CubicCount.Scale n (ratio q) (gapSize n q) :=
  ⟨by unfold ratio; linarith [(show 0 ≤ (q:ℝ) by positivity)],le_rfl⟩

structure Budget (n q s N : ℕ) : Prop where
  log_gap : Real.log (gapSize n q) ≤ (s:ℝ)
  space : (width s)^30 * q^9 * (2*(n+1))^20 * (n+2)^5 ≤ N^5

noncomputable def Window.alphabet (H : Window t q v) (hq : scaleGood t q)
    (h : Budget n q s (Fintype.card U)) : CubicCount.Alphabet U n where
  f := fun x => realPlaces t 0 (v x)
  g := fun x => realPlaces t 1 (v x)
  R := ratio q
  D := gapSize n q
  L := q
  W := width s
  first := H.axis hq.1 (gapScale n q).pos h.log_gap 0
  second := H.axis hq.1 (gapScale n q).pos h.log_gap 1
  joint := fun a b => (H.joint 0 1 (by decide) a b).trans
    ((by decide : 1331 ≤ 11979).trans (width_large s))
  scale := gapScale n q
  sep₁ := H.relative hq 0
  sep₂ := H.relative hq 1
  hL := hq.1
  hW := width_pos s
  opp := fun _ _ he => H.same_opp he 1
  rel₁ := H.relative_add hq 0
  rel₂ := H.relative_add hq 1
  room := h.space

theorem Window.vanishes (H : Window t q v) (hq : scaleGood t q)
    (h : Budget n q s (Fintype.card U)) {w : ℕ → U}
    (hz : ∑ i ∈ range n, v (w i) = 0) : (H.alphabet hq h).Vanishes w := by
  change (∑ i ∈ range n, realPlaces t 0 (v (w i))) = 0 ∧
      (∑ i ∈ range n, realPlaces t 1 (v (w i))) = 0
  rw [← map_sum,hz,map_zero,← map_sum,hz,map_zero]
  exact ⟨rfl,rfl⟩

end Quartic5.Word

/-!
The local frequency multiplicity is bounded by growing a fiber through
short powers of a unit. Distinct local residues of those powers guarantee
disjoint translates. The same argument works for arbitrary shaped windows.
-/

namespace Quartic5.Word
open Finset
open scoped Classical

variable {U K : Type*} [Fintype U] [Field K] {v : U → Quad} {t : ℝ}
  {q m s n : ℕ} {u z : Quad}

def power (u : Quad) : ℕ → Quad
  | 0 => one
  | n+1 => prod u (power u n)

theorem power_unit (hu : (normForm u).natAbs = 1) (n : ℕ) :
    (normForm (power u n)).natAbs = 1 := by
  induction n with
  | zero => simp [power]
  | succ n ih => exact unit_mul hu ih

theorem logAt_power (h : t^4 = 5) (hu : (normForm u).natAbs = 1) (i : Fin 3) (n : ℕ) :
    logAt t i (power u n) = n * logAt t i u := by
  induction n with
  | zero => fin_cases i <;> norm_num [power,logAt,realPlaces,ev,evalQ_def,one]
  | succ n ih =>
    rw [power, logAt_mul h hu (power_unit hu _), ih]
    push_cast
    ring

structure Residue (K : Type*) [Field K] where
  map : Quad →+ K
  one : map one = 1
  mul : ∀ a b, map (prod a b) = map a * map b

namespace Residue
variable (ρ : Residue K)

theorem unit_ne (hu : (normForm u).natAbs = 1) : ρ.map u ≠ 0 := by
  obtain ⟨v,hv,_⟩ := inverse_exists hu
  intro h
  have he := ρ.mul v u
  rw [hv,ρ.one,h,mul_zero] at he
  exact one_ne_zero he

theorem map_power (u : Quad) (n : ℕ) : ρ.map (power u n) = ρ.map u ^ n := by
  induction n with
  | zero => rw [power,ρ.one,pow_zero]
  | succ n ih => rw [power,ρ.mul,ih,pow_succ']

structure Long (ρ : Residue K) (t : ℝ) (q m : ℕ) (u : Quad) : Prop where
  unit : (normForm u).natAbs = 1
  size : ∀ i, 2 * m * |logAt t i u| ≤ q
  order : m ≤ orderOf (ρ.map u)

variable {ρ}

theorem Long.inj (h : ρ.Long t q m u) :
    Function.Injective (fun i : Fin m => ρ.map (power u i.val)) := by
  intro i j he
  simp only [map_power] at he
  exact Fin.ext (pow_injOn_Iio_orderOf (i.isLt.trans_le h.order) (j.isLt.trans_le h.order) he)

theorem Long.fiber_window (h : ρ.Long t q m u) (H : Window t q v)
    (hz : ρ.map z ≠ 0) (b : K) :
    Window t (2*q) (fun a :
        (univ.filter fun x => ρ.map (prod z (v x)) = b) × Fin m =>
      prod (power u a.2.val) (v a.1.val)) := by
  refine ⟨H.root,?_,fun a => unit_mul (power_unit h.unit _) (H.unit _),?_⟩
  · rintro ⟨x,i⟩ ⟨y,j⟩ he
    change prod (power u i.val) (v x.val) = prod (power u j.val) (v y.val) at he
    have he' : ρ.map (v x.val) = ρ.map (v y.val) := by
      apply mul_left_cancel₀ hz
      rw [← ρ.mul,← ρ.mul,(mem_filter.mp x.property).2,(mem_filter.mp y.property).2]
    have hh := congrArg ρ.map he
    rw [ρ.mul,ρ.mul,he'] at hh
    have hij : i = j := h.inj (mul_right_cancel₀ (ρ.unit_ne (H.unit _)) hh)
    subst j
    obtain ⟨r,hr,_⟩ := inverse_exists (power_unit h.unit i.val)
    have ht := congrArg (prod r) he
    rw [← prod_assoc,← prod_assoc,hr,one_prod,one_prod] at ht
    exact Prod.ext (Subtype.ext (H.inj ht)) rfl
  · rintro i ⟨x,j⟩
    change 2 * |logAt t i (prod (power u j.val) (v x.val))| ≤ (↑(2*q:ℕ):ℝ)
    rw [logAt_mul H.root (power_unit h.unit _) (H.unit _),logAt_power H.root h.unit]
    push_cast
    apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans
    rw [abs_mul,Nat.abs_cast]
    have hle : 2 * (j.val:ℝ) * |logAt t i u| ≤ q := by
      apply le_trans _ (h.size i)
      gcongr
      exact j.isLt.le
    linarith [H.size i x.val]

theorem Long.fiber (h : ρ.Long t q m u) (H : Window t q v) (hz : ρ.map z ≠ 0)
    (hm : 0 < m) (hq : 1 ≤ q) (b : K) :
    (univ.filter fun x => ρ.map (prod z (v x)) = b).card ≤ 33275*q^2 / m := by
  rw [Nat.le_div_iff_mul_le hm]
  have hc := (h.fiber_window H hz b).total
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] at hc
  apply hc.trans
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega : 2*(2*q)+1 ≤ 5*q)
    (by omega : 2*(2*q)+1 ≤ 5*q))).trans
  exact le_of_eq (by ring)

theorem Long.local_bound (h : ρ.Long t q m u) (H : Window t q v)
    (hz : ρ.map z ≠ 0) (hm : 0 < m) (hq : scaleGood t q)
    (hb : Budget n q s (Fintype.card U)) (hf : (n+2)^6 * (33275*q^2) ≤ Fintype.card U * m) :
    (H.alphabet hq hb).Local (fun x => ρ.map (prod z (v x))) := by
  refine ⟨?_,_,h.fiber H hz hm hq.1,?_⟩
  · intro x y he
    rw [ρ.mul,ρ.mul,← mul_add,← map_add,H.true_opp he,map_zero,mul_zero]
  · apply Nat.le_of_mul_le_mul_right _ hm
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)).trans hf

end Residue
end Quartic5.Word

/-!
One choice of geometric parameters for all short lengths. The letter tags
are arbitrary finite residue homomorphisms, applied after multiplication
by the prescribed displacement z.
-/

namespace Quartic5.Word
open Finset
open scoped Classical

variable {U ι : Type*} [Fintype U] {v : U → Quad} {t : ℝ}
  {q m s n k N l : ℕ} {u z : Quad}

theorem Budget.mono (h : Budget n q s N) (hl : l ≤ n) : Budget l q s N := by
  refine ⟨(Real.log_le_log (gapScale l q).pos ?_).trans h.log_gap,?_⟩
  · unfold gapSize ratio
    gcongr
  · apply le_trans _ h.space
    gcongr

theorem Budget.of_size {A : ℕ} (hq : 1 ≤ q)
    (hl : Real.log (gapSize n q) ≤ (s:ℝ)) (hN : q^2 ≤ A*N)
    (hr : (width s)^30 * (2*(n+1))^20 * (n+2)^5 * A^5 ≤ q) :
    Budget n q s N := by
  have ha : 0 < A := Nat.pos_of_ne_zero fun h => by
    rw [h,zero_mul] at hN
    exact (show 0 < q^2 from by positivity).not_ge hN
  refine ⟨hl,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < A^5)
  calc
    _ = ((width s)^30 * (2*(n+1))^20 * (n+2)^5 * A^5)*q^9 := by ring
    _ ≤ q*q^9 := Nat.mul_le_mul_right _ hr
    _ = (q^2)^5 := by ring
    _ ≤ (A*N)^5 := Nat.pow_le_pow_left hN _
    _ = _ := by ring

theorem fiber_room {A : ℕ} (hN : q^2 ≤ A*N)
    (hM : 33275 * A * (n+2)^6 ≤ m) : (n+2)^6 * (33275*q^2) ≤ N*m := by
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hN)).trans
  apply le_trans _ (Nat.mul_le_mul_left N hM)
  exact le_of_eq (by ring)

variable {α : Type*} [Nonempty U] {X : ℕ → α → U} {T : Finset α}

theorem Window.raw (H : Window t q v) (hq : scaleGood t q)
    (hb : Budget l q s (Fintype.card U)) (hN : n ≤ l)
    (a : ℝ) (hn : n = 2*k)
    (hinj : ∀ x ∈ T, ∀ y ∈ T, (∀ i < n, X i x = X i y) → x = y)
    (hz : ∀ x ∈ T, ∑ i ∈ range n, v (X i x) = 0) :
    a^n * (T.card:ℝ) ≤ (64 * a^2 * Fintype.card U * ((n:ℝ)+1))^k :=
  (H.alphabet hq (hb.mono hN)).normalized_raw_zero a hn hinj
    (fun x hx => H.vanishes hq _ (hz x hx))

variable {K : ι → Type*} [∀ i, Field (K i)] {ρ : ∀ i, Residue (K i)}

def tags (ρ : ∀ i, Residue (K i)) (z : Quad) (v : U → Quad) (x : U) (i : ι) :=
  (ρ i).map (prod z (v x))

structure Suitable (v : U → Quad) (ρ : ∀ i, Residue (K i)) (z : Quad)
    (t : ℝ) (q s l m : ℕ) (u : Quad) : Prop where
  window : Window t q v
  good : scaleGood t q
  budget : Budget l q s (Fintype.card U)
  long : ∀ i, (ρ i).Long t q m u
  displacement : ∀ i, (ρ i).map z ≠ 0
  positive : 0 < m
  room : (l+2)^6 * (33275*q^2) ≤ Fintype.card U * m

open CubicCount

theorem Suitable.compressed [Fintype ι] [DecidableEq ι] [∀ i,Fintype (K i)]
    (h : Suitable v ρ z t q s l m u) (hB : 0 < reciprocalSum K)
    (hN : n ≤ l) (a : ℝ) (hn : n = 2*k)
    (hinj : ∀ x ∈ T, ∀ y ∈ T, (∀ i < n, X i x = X i y) → x = y)
    (hz : ∀ x ∈ T, ∑ i ∈ range n, v (X i x) = 0) :
    a^n * ((∑ x ∈ T, ((origins (tags ρ z v) n (fun i => X i x)).card:ℝ)) /
      Fintype.card (∀ i, K i)) ≤
      ((n:ℝ)+2)^2 * Alphabet.weightMax n (Real.exp (-(reciprocalSum K))) *
        (Alphabet.decay n (Fintype.card U) a (Real.exp (-(reciprocalSum K))))^k := by
  have hf : (n+2)^6 * (33275*q^2) ≤ Fintype.card U * m := by
    apply le_trans _ h.room
    gcongr
  exact (h.window.alphabet h.good (h.budget.mono hN)).normalized_compressed_zero
    (tag:=tags ρ z v) a hB (fun i => (h.long i).local_bound h.window
      (h.displacement i) h.positive h.good (h.budget.mono hN) hf) hn hinj
    (fun x hx => h.window.vanishes h.good _ (hz x hx))

end Quartic5.Word

end

section

/-!
Fourier coefficient domination of finite matrix symbols. Products of
symbols are controlled entry by entry by the convolution of their
nonnegative majorants. The matrices need not commute.
-/

namespace Quartic5.Small
open Finset Fejer
open scoped Classical BigOperators ComplexConjugate
noncomputable section

/-- The complex number b is real and bounds the modulus of a. -/
structure Cap (a b : ℂ) : Prop where
  val : (b.re:ℂ) = b
  le : ‖a‖ ≤ b.re

namespace Cap
variable {a b c d : ℂ}

theorem nn (h : Cap a b) : 0 ≤ b.re := (norm_nonneg _).trans h.le

theorem norm (h : Cap a b) : ‖b‖ = b.re := by
  calc
    ‖b‖ = ‖(b.re:ℂ)‖ := by rw [h.val]
    _ = _ := by rw [Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg h.nn]

theorem of_real {r : ℝ} (h : ‖a‖ ≤ r) : Cap a (r:ℂ) := ⟨rfl,h⟩

theorem of_nn {r : ℝ} (h : 0 ≤ r) : Cap (r:ℂ) r := by
  apply of_real
  rw [Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg h]

theorem zero : Cap 0 0 := ⟨by simp,by simp⟩
theorem one : Cap 1 1 := ⟨by simp,by simp⟩

theorem right (h : Cap a b) : Cap b b := ⟨h.val,h.norm.le⟩

theorem trans (h : Cap a b) (k : Cap b c) : Cap a c :=
  ⟨k.val,h.le.trans ((Complex.re_le_norm _).trans k.le)⟩

theorem add (h : Cap a b) (k : Cap c d) : Cap (a+c) (b+d) := by
  have he : b+d = ((b.re+d.re:ℝ):ℂ) := by rw [Complex.ofReal_add,h.val,k.val]
  rw [he]
  exact of_real ((norm_add_le _ _).trans (add_le_add h.le k.le))

theorem mul (h : Cap a b) (k : Cap c d) : Cap (a*c) (b*d) := by
  have he : b*d = ((b.re*d.re:ℝ):ℂ) := by rw [Complex.ofReal_mul,h.val,k.val]
  rw [he]
  apply of_real
  rw [norm_mul]
  exact mul_le_mul h.le k.le (norm_nonneg _) h.nn

theorem sum {ι : Type*} {s : Finset ι} {f g : ι → ℂ} (h : ∀ i ∈ s, Cap (f i) (g i)) :
    Cap (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  constructor
  · rw [Complex.re_sum, Complex.ofReal_sum]
    exact sum_congr rfl fun i hi => (h i hi).val
  · rw [Complex.re_sum]
    exact (norm_sum_le _ _).trans (sum_le_sum fun i hi => (h i hi).le)

theorem eq_zero (h : Cap a 0) : a = 0 :=
  norm_le_zero_iff.mp (by simpa using h.le)

end Cap

abbrev Symbol (Γ H : Type*) [AddCommGroup Γ] := AddChar Γ ℂ → Matrix H H ℂ

variable {Γ H ι : Type*} [AddCommGroup Γ] [Fintype Γ]
  {A B C D : Symbol Γ H}

/-- Entrywise inverse Fourier coefficient. -/
def coeff (A : Symbol Γ H) (g : Γ) (x y : H) :=
  synth (fun ξ => A ξ x y) g

def Major (A B : Symbol Γ H) : Prop :=
  ∀ g x y, Cap (coeff A g x y) (coeff B g x y)

theorem mean_apply {ι : Type*} (s : Finset ι) (A : ι → Matrix H H ℂ) (x y : H) :
    (𝔼 i ∈ s, A i) x y = 𝔼 i ∈ s, A i x y := by
  rw [expect, Matrix.smul_apply,Matrix.sum_apply]
  rfl

theorem coeff_mean (A : Symbol Γ H) (x y : H) :
    coeff A 0 x y = (𝔼 ξ, A ξ) x y := by
  simp [coeff,synth,mean_apply]

@[simp] theorem coeff_zero (g : Γ) (x y : H) : coeff 0 g x y = 0 := by simp [coeff,synth]

theorem coeff_one [DecidableEq H] (g : Γ) (x y : H) :
    coeff 1 g x y = if g = 0 ∧ x = y then 1 else 0 := by
  by_cases h : x = y
  · simp only [coeff,Pi.one_apply,Matrix.one_apply,ite_eq_left h]
    simp only [h,and_true]
    exact synth_one g
  · simp [coeff,synth,h]

theorem coeff_add (A B : Symbol Γ H) (g : Γ) (x y : H) :
    coeff (A+B) g x y = coeff A g x y + coeff B g x y := by
  simp only [coeff,synth,Pi.add_apply,Matrix.add_apply,add_mul,expect_add_distrib]

theorem coeff_scale (a : ℂ) (A : Symbol Γ H) (g : Γ) (x y : H) :
    coeff (a • A) g x y = a * coeff A g x y := by
  simp only [coeff,synth,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul,mul_assoc,mul_expect]

theorem coeff_sum (s : Finset ι) (A : ι → Symbol Γ H) (g : Γ) (x y : H) :
    coeff (∑ i ∈ s, A i) g x y = ∑ i ∈ s, coeff (A i) g x y := by
  simp only [coeff,synth,Finset.sum_apply,Matrix.sum_apply,sum_mul,expect_sum_comm]

theorem coeff_mul [Fintype H] (A B : Symbol Γ H) (g : Γ) (x y : H) :
    coeff (A*B) g x y = ∑ z, ∑ u, coeff A u x z * coeff B (g-u) z y := by
  have he (z : H) := synth_mul (fun ξ => A ξ x z) (fun ξ => B ξ z y) g
  simp only [coeff,synth,Pi.mul_apply,Matrix.mul_apply,sum_mul,expect_sum_comm]
  apply sum_congr rfl
  intro z _
  exact he z

namespace Major

theorem right (h : Major A B) : Major B B :=
  fun g x y => (h g x y).right

theorem trans (h : Major A B) (k : Major B C) : Major A C :=
  fun g x y => (h g x y).trans (k g x y)

theorem zero : Major (0 : Symbol Γ H) 0 := by
  intro g x y
  rw [coeff_zero]
  exact Cap.zero

theorem one [DecidableEq H] : Major (1 : Symbol Γ H) 1 := by
  intro g x y
  rw [coeff_one]
  split
  · exact Cap.one
  · exact Cap.zero

theorem add (h : Major A B) (k : Major C D) : Major (A+C) (B+D) := by
  intro g x y
  rw [coeff_add,coeff_add]
  exact (h g x y).add (k g x y)

theorem scale (h : Major A B) {a : ℝ} (ha : 0 ≤ a) : Major ((a:ℂ) • A) ((a:ℂ) • B) := by
  intro g x y
  rw [coeff_scale,coeff_scale]
  exact (Cap.of_nn ha).mul (h g x y)

theorem sum {s : Finset ι} {f g : ι → Symbol Γ H} (h : ∀ i ∈ s, Major (f i) (g i)) :
    Major (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro u x y
  rw [coeff_sum,coeff_sum]
  exact Cap.sum fun i hi => h i hi u x y

theorem mul [Fintype H] (h : Major A B) (k : Major C D) : Major (A*C) (B*D) := by
  intro g x y
  rw [coeff_mul,coeff_mul]
  exact Cap.sum fun z _ => Cap.sum fun u _ => (h u x z).mul (k (g-u) z y)

theorem pow [Fintype H] [DecidableEq H] (h : Major A B) (n : ℕ) :
    Major (A^n) (B^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact one
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

end Major
end
end Quartic5.Small

end

section

/-!
Averaging over shifts multiplies each Fourier coefficient by the
corresponding scalar character average. This applies to any finite
mixture, including mixtures of different residue-character lines.
-/

namespace Quartic5.Small
open Finset Fejer
open scoped Classical BigOperators ComplexConjugate
noncomputable section

variable {Γ H ι : Type*} [AddCommGroup Γ] [Fintype Γ]
  {A B C : Symbol Γ H} {d e ε : ℝ}

def shift (ψ : AddChar Γ ℂ) (A : Symbol Γ H) : Symbol Γ H := fun ξ => A (ξ+ψ)

theorem coeff_shift (ψ : AddChar Γ ℂ) (A : Symbol Γ H) (g : Γ) (x y : H) :
    coeff (shift ψ A) g x y = ψ g * coeff A g x y := by
  have he := Equiv.sum_comp (Equiv.addRight ψ)
    (fun ξ => A ξ x y * ξ (-g))
  simp only [coeff, synth, shift, expect_eq_sum_div_card]
  rw [← he,← mul_div_assoc,mul_sum]
  apply congrArg (· / _)
  apply sum_congr rfl
  intro ξ _
  change _ = ψ g * (A (ξ + ψ) x y * (ξ+ψ) (-g))
  rw [AddChar.add_apply]
  rw [show ψ g * (A (ξ+ψ) x y * (ξ (-g) * ψ (-g))) =
    A (ξ+ψ) x y * ξ (-g) * (ψ g * ψ (-g)) by ring,
    ← AddChar.map_add_eq_mul,add_neg_cancel,AddChar.map_zero_eq_one,mul_one]

def multiplier (s : Finset ι) (p : ι → AddChar Γ ℂ) (w : ι → ℝ) (g : Γ) :=
  ∑ i ∈ s, (w i:ℂ) * p i g

def mix (s : Finset ι) (p : ι → AddChar Γ ℂ) (w : ι → ℝ) (A : Symbol Γ H) :
    Symbol Γ H := ∑ i ∈ s, (w i:ℂ) • shift (p i) A

theorem coeff_mix (s : Finset ι) (p : ι → AddChar Γ ℂ) (w : ι → ℝ)
    (A : Symbol Γ H) (g : Γ) (x y : H) :
    coeff (mix s p w A) g x y = multiplier s p w g * coeff A g x y := by
  rw [mix, coeff_sum, multiplier,sum_mul]
  simp only [coeff_scale, coeff_shift,mul_assoc]

omit [Fintype Γ] in
theorem multiplier_zero {s : Finset ι} (p : ι → AddChar Γ ℂ) {w : ι → ℝ}
    (hw : ∑ i ∈ s, w i = 1) : multiplier s p w 0 = 1 := by
  simp [multiplier,← Complex.ofReal_sum,hw]

theorem point_mean {A : Symbol Γ H} (hn : ∀ g, g ≠ 0 → ∀ x y, coeff A g x y = 0)
    (ξ : AddChar Γ ℂ) : A ξ = 𝔼 ψ, A ψ := by
  apply Matrix.ext
  intro x y
  rw [← coeff_mean]
  have he : (∑ g, coeff A g x y * ξ g) = A ξ x y := wave_synth (fun ψ => A ψ x y) ξ
  rw [← he,sum_eq_single 0]
  · rw [AddChar.map_zero_eq_one,mul_one]
  · exact fun g _ h => by rw [hn g h,zero_mul]
  · simp

variable {s : Finset ι} {p : ι → AddChar Γ ℂ} {w : ι → ℝ}

theorem mix_eq_mean (hw : ∑ i ∈ s, w i = 1)
    (hz : ∀ g, g ≠ 0 → ∀ x y, coeff A g x y ≠ 0 → multiplier s p w g = 0)
    (ξ : AddChar Γ ℂ) : mix s p w A ξ = 𝔼 ψ, A ψ := by
  have h : ∀ g, g ≠ 0 → ∀ x y, coeff (mix s p w A) g x y = 0 := by
    intro g hg x y
    rw [coeff_mix]
    by_cases he : coeff A g x y = 0
    · rw [he,mul_zero]
    · rw [hz g hg x y he,zero_mul]
  rw [point_mean h]
  apply Matrix.ext
  intro x y
  rw [← coeff_mean,← coeff_mean,coeff_mix,multiplier_zero _ hw,one_mul]

variable [DecidableEq H]

/-- Bound for the diagonal and exact vanishing off the diagonal after averaging. -/
def MeanCap (A : Symbol Γ H) (d : ℝ) : Prop :=
  ∀ x y, ‖coeff A 0 x y‖ ≤ if x = y then d else 0

theorem MeanCap.mono (h : MeanCap A d) (he : d ≤ e) : MeanCap A e := by
  intro x y
  exact (h x y).trans (by split <;> simp [he])

theorem MeanCap.of_major (h : MeanCap B d) (hh : Major A B) : MeanCap A d := by
  intro x y
  exact (hh 0 x y).le.trans ((Complex.re_le_norm _).trans (h x y))

theorem MeanCap.add (h : MeanCap A d) (k : MeanCap B e) : MeanCap (A+B) (d+e) := by
  intro x y
  rw [coeff_add]
  apply (norm_add_le _ _).trans
  apply (add_le_add (h x y) (k x y)).trans
  split <;> simp

theorem MeanCap.scale (h : MeanCap A d) (he : 0 ≤ e) : MeanCap ((e:ℂ) • A) (e*d) := by
  intro x y
  rw [coeff_scale,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg he]
  apply (mul_le_mul_of_nonneg_left (h x y) he).trans
  split <;> simp

theorem MeanCap.sum {f : ι → Symbol Γ H} {b : ι → ℝ} (h : ∀ i ∈ s, MeanCap (f i) (b i)) :
    MeanCap (∑ i ∈ s, f i) (∑ i ∈ s, b i) := by
  intro x y
  rw [coeff_sum]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum fun i hi => h i hi x y).trans
  by_cases he : x = y <;> simp [he]

theorem MeanCap.zero : MeanCap (0 : Symbol Γ H) 0 := by
  intro x y
  simp

theorem MeanCap.one : MeanCap (1 : Symbol Γ H) 1 := by
  intro x y
  rw [coeff_one]
  by_cases he : x = y <;> simp [he]

theorem Major.averaged (h : Major A B) (he : 0 ≤ ε)
    (hm : MeanCap A d) (hw : ∑ i ∈ s, w i = 1)
    (hh : ∀ g, g ≠ 0 → ∀ x y, coeff B g x y ≠ 0 → ‖multiplier s p w g‖ ≤ ε) :
    Major (mix s p w A) ((d:ℂ) • (1 : Symbol Γ H) + (ε:ℂ) • B) := by
  intro g x y
  rw [coeff_mix,coeff_add,coeff_scale,coeff_scale, coeff_one]
  by_cases hg : g = 0
  · subst g
    rw [multiplier_zero _ hw,one_mul]
    have hz : Cap (coeff A 0 x y) ((d:ℂ) * if (0:Γ) = 0 ∧ x = y then 1 else 0) := by
      have hh' := Cap.of_real (hm x y)
      by_cases hxy : x = y <;> simpa [hxy] using hh'
    have hh' : Cap 0 ((ε:ℂ) * coeff B 0 x y) :=
      by simpa only [zero_mul] using (show Cap 0 (ε:ℂ) from Cap.of_real (by simpa using he)).mul (h.right 0 x y)
    simpa only [add_zero] using hz.add hh'
  simp only [hg,false_and,ite_false,mul_zero,zero_add]
  by_cases hz : coeff B g x y = 0
  · have hz' := (show Cap (coeff A g x y) 0 from hz ▸ h g x y).eq_zero
    rw [hz,hz',mul_zero,mul_zero]
    exact Cap.zero
  exact (Cap.of_real (hh g hg x y hz)).mul (h g x y)

end
end Quartic5.Small

end

section

/-!
The zero coefficient of a mixed product is bounded using the moments of
one uncompressed symbol. At each stage we only retain the running exponent
of that symbol. The scalar binomial factor accounts for the zero blocks.
-/

namespace Quartic5.Small
open Finset Fejer
open scoped Classical BigOperators ComplexConjugate
noncomputable section

variable {Γ H ι ι' : Type*} [AddCommGroup Γ] [Fintype Γ] [Fintype H] [DecidableEq H]
  {D A : Symbol Γ H} {d e R : ℝ} {n l : ℕ} {s : Finset ι} {u : ι → ℕ} {c : ι → ℝ}

/-- An arbitrary positive mixture of even powers. -/
def blend (s : Finset ι) (u : ι → ℕ) (c : ι → ℝ) (D : Symbol Γ H) :=
  ∑ i ∈ s, (c i:ℂ) • D^(2*u i)

theorem Major.blend (h : Major D D) (hc : ∀ i ∈ s, 0 ≤ c i) :
    Major (blend s u c D) (blend s u c D) :=
  Major.sum fun i hi => (h.pow _).scale (hc i hi)

theorem extend_powers (hD : ∀ k ≤ n*l, MeanCap (D^(2*k)) (R^k))
    (hc : ∀ i ∈ s, 0 ≤ c i) (hu : ∀ i ∈ s, u i ≤ l)
    (hd : 0 ≤ d) (he : 0 ≤ e) (a b : ℕ) (hab : b+a*l ≤ n*l) :
    MeanCap (D^(2*b) * ((d:ℂ) • (1 : Symbol Γ H) + (e:ℂ) • blend s u c D)^a)
      (R^b * (d + e * (∑ i ∈ s, c i * R^(u i)))^a) := by
  induction a generalizing b with
  | zero =>
    rw [pow_zero,pow_zero,mul_one,mul_one]
    exact hD _ (by omega)
  | succ a ih =>
    rw [Nat.succ_mul] at hab
    let B := (d:ℂ) • (1 : Symbol Γ H) + (e:ℂ) • blend s u c D
    let r := d + e * ∑ i ∈ s, c i * R^(u i)
    have h₁ : MeanCap ((d:ℂ) • (D^(2*b) * B^a)) (d * (R^b * r^a)) :=
      (ih b (by omega)).scale hd
    have h₂ : MeanCap ((e:ℂ) • (D^(2*b) * blend s u c D * B^a))
        (e * (∑ i ∈ s, c i * (R^(b+u i) * r^a))) := by
      apply MeanCap.scale _ he
      unfold blend
      rw [Finset.mul_sum,Finset.sum_mul]
      apply MeanCap.sum
      intro i hi
      rw [mul_smul_comm,smul_mul_assoc,← pow_add,← Nat.mul_add]
      exact (ih (b+u i) (by have := hu _ hi; omega)).scale (hc _ hi)
    rw [pow_succ',← mul_assoc,mul_add,add_mul,mul_smul_comm,mul_one,
      mul_smul_comm,smul_mul_assoc,smul_mul_assoc]
    apply (h₁.add h₂).mono
    apply le_of_eq
    change d * (R^b * r^a) + e * (∑ i ∈ s, c i * (R^(b+u i) * r^a)) = R^b * r^(a+1)
    rw [show (∑ i ∈ s, c i * (R^(b+u i) * r^a)) =
      (∑ i ∈ s, c i * R^(u i)) * (R^b * r^a) from by
        rw [sum_mul]
        apply sum_congr rfl
        intro i _
        rw [pow_add]
        ring]
    rw [pow_succ]
    unfold r
    ring

theorem blend_power_bound (hD : ∀ k ≤ n*l, MeanCap (D^(2*k)) (R^k))
    (hc : ∀ i ∈ s, 0 ≤ c i) (hu : ∀ i ∈ s, u i ≤ l)
    (hd : 0 ≤ d) (he : 0 ≤ e)
    (h : Major A ((d:ℂ) • (1 : Symbol Γ H) + (e:ℂ) • blend s u c D)) :
    MeanCap (A^n) ((d + e * (∑ i ∈ s, c i * R^(u i)))^n) := by
  apply MeanCap.of_major _ (h.pow _)
  simpa only [Nat.mul_zero,pow_zero,one_mul] using
    extend_powers hD hc hu hd he n 0 (by omega)

theorem blend_support {g : Γ} {x y : H} (h : coeff (blend s u c D) g x y ≠ 0) :
    ∃ i ∈ s, coeff (D^(2*u i)) g x y ≠ 0 := by
  by_contra! hn
  apply h
  rw [blend,coeff_sum]
  exact sum_eq_zero fun i hi => by rw [coeff_scale,hn i hi,mul_zero]

variable {t : Finset ι'} {p : ι' → AddChar Γ ℂ} {w : ι' → ℝ}

theorem secondary_estimate (hD : ∀ k ≤ n*l, MeanCap (D^(2*k)) (R^k))
    (hc : ∀ i ∈ s, 0 ≤ c i) (hu : ∀ i ∈ s, u i ≤ l)
    (hd : 0 ≤ d) (he : 0 ≤ e) (ha : MeanCap A d)
    (h : Major A (blend s u c D))
    (hw : ∑ i ∈ t, w i = 1)
    (hh : ∀ i ∈ s, ∀ g, g ≠ 0 → ∀ x y, coeff (D^(2*u i)) g x y ≠ 0 →
      ‖multiplier t p w g‖ ≤ e) :
    MeanCap ((mix t p w A)^n) ((d + e * (∑ i ∈ s, c i * R^(u i)))^n) := by
  apply blend_power_bound hD hc hu hd he
  apply h.averaged he ha hw
  intro g hg x y hy
  obtain ⟨i,hi,hc'⟩ := blend_support hy
  exact hh i hi g hg x y hc'

end
end Quartic5.Small

end

section

/-!
Finite row data for the two frequency ranges. We use the conventions and
charged row weights of Seven, Parts 004–006 (@zhengjieji, Apache-2.0).
The internal coordinate can be any finite type.
-/

namespace Quartic5.Fock
open Finset Seven Edge Supply
open scoped Classical MatrixOrder Matrix.Norms.L2Operator BigOperators Matrix
noncomputable section

variable {P Γ H : Type*} [AddCommGroup Γ] (F : P → Type*) [∀ p, AddCommGroup (F p)]
  [Fintype P] [∀ p, Fintype (F p)] (π : ∀ p, Γ →+ F p)

def mean (p : P) (u : SieveRow F → H → ℂ) (y : SieveRow F) : H → ℂ :=
  𝔼 v, u (rowWrite F p y v)

def Fixed (Φ : P → Small.Symbol Γ H) : Prop :=
  ∀ p ξ (v : AddChar (F p) ℂ), Φ p (ξ + v.compAddMonoidHom (π p)) = Φ p ξ

variable [Fintype H]

def Local (a r c : ℝ) (T : Small.Symbol Γ H) (Φ : P → Small.Symbol Γ H) : Prop :=
  ∀ (β : AddChar Γ ℂ) (u : SieveRow F → H → ℂ),
    (∀ y, u y ≠ 0 → bill F (rowActive F y) ≤ a) →
    (∑ y, ∑ i, ‖u y i‖^2) / 2 ≤
      ((∑ y, ∑ i, ‖u y i‖^2) -
        r * ∑ y, (star (u y) ⬝ᵥ (T (β+rowShift F π y) *ᵥ u y)).re) +
        c * ∑ p, ∑ y, ∑ i, ‖(Φ p (β+rowShift F π y) *ᵥ mean F p u y) i‖^2

def ScalarLocal (a r c : ℝ) (Ψ : AddChar Γ ℂ → ℝ) (φ : P → AddChar Γ ℂ → ℝ) : Prop :=
  ∀ (β : AddChar Γ ℂ) (u : SieveSpace F),
    (∀ y, u y ≠ 0 → bill F (rowActive F y) ≤ a) →
    ‖u‖^2 / 2 ≤ ‖u‖^2 +
      c * (∑ p, ‖rowCut F (fun x => φ p (β + rowShift F π x)) (rowMean F p u)‖^2) -
      r * ‖rowCut F (fun x => Ψ (β + rowShift F π x)) u‖^2

def axis (N : ℕ) (i : Fin 4) : Grid N →+ ZMod N where
  toFun x := if i = 0 then x.1 else if i = 1 then x.2.1 else if i = 2 then x.2.2.1 else x.2.2.2
  map_zero' := by simp
  map_add' x y := by
    fin_cases i <;> rfl

def step (N : ℕ) [NeZero N] (i : Fin 4) : Freq N :=
  ZMod.stdAddChar.compAddMonoidHom (axis N i)

variable [∀ p, Nontrivial (F p)]

structure Scale (L a S r c : ℝ) : Prop where
  large : 1000000 ≤ L
  first : L / 1000 ≤ a
  last : a ≤ L / 300
  small : 1000 * Real.log L ≤ S
  cut : S ≤ a / 1000
  charges : ∀ p, 1000 * Real.log L ≤ charge F p ∧ charge F p ≤ S
  mass : sieveB F ≤ a / 200
  gain : 1 ≤ r
  gain_le : r ≤ Real.exp (a / 1000)
  penalty : 0 ≤ c
  penalty_le : c ≤ L^32

variable {N : ℕ} [NeZero N] (q : ∀ p, Grid N →+ F p)

structure Residues (B : ℕ) (L : ℝ) : Prop where
  onto : Function.Surjective (fun z : Quad => fun p => q p (reduce N z))
  divisors : ∀ x : Quad, x ≠ 0 → ‖x‖ ≤ B →
    ((sieveBad F q (reduce N x)).card : ℝ) ≤ L^2

structure Symbols [DecidableEq H] (a S r c : ℝ)
    (T : Small.Symbol (Grid N) H) (Φ : P → Small.Symbol (Grid N) H) : Prop where
  dimension : (Fintype.card H:ℝ) ≤ Real.exp (a / 1000)
  target : ∀ β, 0 ≤ T β ∧ T β ≤ 1
  mask : ∀ p β, 0 ≤ Φ p β ∧ Φ p β ≤ 1
  fixed : Fixed F q Φ
  rare : ∀ p, ‖𝔼 β, Φ p β ^ 4‖ ≤ Real.exp (-50*S)
  lower : Local F q a r c T Φ
  target_step : ∀ β i, ‖T (β + step N i) - T β‖ ≤ Real.exp (a / 1000) / N
  mask_step : ∀ p β i, ‖Φ p (β + step N i) - Φ p β‖ ≤ Real.exp (a / 1000) / N

structure ScalarSymbols (a S r c : ℝ)
    (Ψ : Freq N → ℝ) (φ : P → Freq N → ℝ) : Prop where
  target : ∀ β, |Ψ β| ≤ 1
  mask : ∀ p β, |φ p β| ≤ 1
  fixed : FibreConstant F q φ
  rare : ∀ p, (𝔼 β, φ p β ^ 4) ≤ Real.exp (-50*S)
  lower : ScalarLocal F q a r c Ψ φ
  target_step : ∀ β i, |Ψ (β + step N i) - Ψ β| ≤ Real.exp (a / 2000) / N
  mask_step : ∀ p β i, |φ p (β + step N i) - φ p β| ≤ Real.exp (a / 2000) / N

def packet (W : Finset Quad) (f : Quad → Quad → H → ℂ)
    (x : Quad) (ξ : Freq N) : H → ℂ :=
  ∑ w ∈ W, ξ (reduce N w) • f x w

def WindowBound (B : ℕ) (a r : ℝ) (W : Finset Quad)
    (f : Quad → Quad → H → ℂ) (T : Small.Symbol (Grid N) H) : Prop :=
  (𝔼 x ∈ box4 (2*B), 𝔼 ξ : Freq N,
    (star (packet W f x ξ) ⬝ᵥ (T ξ *ᵥ packet W f x ξ)).re) ≤
    r⁻¹ * (𝔼 x ∈ box4 (2*B), 𝔼 ξ : Freq N, ∑ i, ‖packet W f x ξ i‖^2) +
      (W.card:ℝ)^2 * Real.exp (-0.018*a)

end
end Quartic5.Fock

end
