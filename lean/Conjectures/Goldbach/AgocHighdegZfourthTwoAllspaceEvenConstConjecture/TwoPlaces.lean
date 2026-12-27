import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.OrderPrimes
import Conjectures.Goldbach.AntoCubicCosTwoPiNineAllspaceUniversalConjecture.WordLengths

-- SPDX-License-Identifier: Apache-2.0
/- Adapted for a quartic field of signature (2,1) from WordLengths in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section
namespace Qrt2.Word
open Finset
open scoped Classical
variable {t : ℝ} (h : t^4 = 2) {x y : Triple}

include h in
theorem real_mul (i : Fin 2) (x y : Triple) :
    realPlaces t i (prod x y) = realPlaces t i x * realPlaces t i y := by
  unfold realPlaces
  refine ev_mul ?_ _ _
  split
  · exact h
  · rw [show (-t)^4 = t^4 by ring,h]

include h in
theorem place_inj (i : Fin 2) : Function.Injective (realPlaces t i) := by
  unfold realPlaces
  refine ev_inj ?_
  split
  · exact h
  · rw [show (-t)^4 = t^4 by ring,h]

include h in
theorem place_ne (hx : (normForm x).natAbs = 1) (i : Fin 2) : realPlaces t i x ≠ 0 := by
  intro he
  have hh := place_inj h i (he.trans (map_zero _).symm)
  subst x
  norm_num [normForm] at hx

noncomputable def logAt (t : ℝ) (i : Fin 2) (x : Triple) :=
  Real.log |realPlaces t i x|

def unitPoint (t : ℝ) (a b : ℝ) := ∃ x : Triple, (normForm x).natAbs = 1 ∧
  logAt t 0 x = a ∧ logAt t 1 x = b

theorem unit_mul (hx : (normForm x).natAbs = 1) (hy : (normForm y).natAbs = 1) :
    (normForm (prod x y)).natAbs = 1 := by
  rw [norm_prod, Int.natAbs_mul,hx,hy]

include h in
theorem logAt_mul (hx : (normForm x).natAbs = 1)
    (hy : (normForm y).natAbs = 1) (i : Fin 2) :
    logAt t i (prod x y) = logAt t i x + logAt t i y := by
  unfold logAt
  rw [real_mul h,abs_mul, Real.log_mul (abs_ne_zero.mpr (place_ne h hx i))
    (abs_ne_zero.mpr (place_ne h hy i))]

include h in
theorem product (x : Triple) :
    |realPlaces t 0 x| * |realPlaces t 1 x| * ‖imPlace t x‖^2 =
    ((normForm x).natAbs : ℝ) := by
  have he := congrArg abs (places_prod h x)
  rw [Fin.prod_univ_three,complex_value,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg ‖imPlace t x‖)] at he
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  exact he

include h in
theorem unit_product (hx : (normForm x).natAbs = 1) :
    |realPlaces t 0 x| * |realPlaces t 1 x| * ‖imPlace t x‖^2 = 1 := by
  rw [product h,hx,Nat.cast_one]

/- The two real coordinates control the complex radius by the norm equation.
The complex angle can be arbitrary in this argument. -/
include h in
theorem diff_bound (hx : (normForm x).natAbs = 1) (hy : (normForm y).natAbs = 1)
    {c L : ℝ} (hc : 0 ≤ c) (hl : 0 ≤ L)
    (ha : ∀ i, |realPlaces t i x - realPlaces t i y| ≤ c * |realPlaces t i y|)
    (hb : ∀ i, |realPlaces t i y| ≤ L * |realPlaces t i x|) :
    ((normForm (x-y)).natAbs : ℝ) ≤ c^2 * (L+1)^2 := by
  have hm : ‖imPlace t x‖ ≤ L*‖imPlace t y‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    have hp : 0 < |realPlaces t 0 y| * |realPlaces t 1 y| :=
      mul_pos (abs_pos.mpr (place_ne h hy _)) (abs_pos.mpr (place_ne h hy _))
    apply le_of_mul_le_mul_left _ hp
    calc
      _ ≤ (L * |realPlaces t 0 x|)*(L * |realPlaces t 1 x|) * ‖imPlace t x‖^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul (hb 0) (hb 1) (abs_nonneg _) (by positivity))
          (sq_nonneg _)
      _ = L^2 := by linear_combination L^2 * unit_product h hx
      _ = _ := by linear_combination -L^2 * unit_product h hy
  have hu : ‖imPlace t x-imPlace t y‖ ≤ (L+1)*‖imPlace t y‖ :=
    (norm_sub_le ..).trans (by linarith)
  rw [← product h,map_sub,map_sub,map_sub]
  calc
    _ ≤ c*|realPlaces t 0 y| * (c*|realPlaces t 1 y|) * ((L+1)*‖imPlace t y‖)^2 :=
      mul_le_mul (mul_le_mul (ha 0) (ha 1) (abs_nonneg _) (by positivity))
        (pow_le_pow_left₀ (by positivity) hu _) (sq_nonneg _) (by positivity)
    _ = _ := by linear_combination c^2 * (L+1)^2 * unit_product h hy

private theorem small_squares {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (he : |Real.log a - Real.log b| ≤ 1/100) : |a^2-b^2| ≤ (1/4) * b^2 := by
  have hlog : |Real.log (a^2/b^2)| ≤ 1/10 := by
    rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow,
      ← mul_sub, abs_mul]
    norm_num
    linarith
  obtain ⟨hl,hr⟩ := abs_le.mp hlog
  have hu := (Real.exp_le_exp.mpr hr).trans
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))
  have hl' := Real.add_one_le_exp (Real.log (a^2/b^2))
  rw [Real.exp_log (by positivity)] at hu hl'
  have h₁ := (div_le_iff₀ (by positivity : 0 < b^2)).mp hu
  have h₂ := (le_div_iff₀ (by positivity : 0 < b^2)).mp
    (show 9/10 ≤ a^2/b^2 by linarith)
  apply abs_le.mpr
  constructor <;> linarith [sq_nonneg b]

include h in
theorem logAt_close (hx : (normForm x).natAbs = 1)
    (hy : (normForm y).natAbs = 1)
    (hc : ∀ i : Fin 2, |logAt t i x - logAt t i y| ≤ 1/100) :
    ∀ i, logAt t i x = logAt t i y := by
  have hh (i : Fin 2) :
      |realPlaces t i (prod x x) - realPlaces t i (prod y y)| ≤
        (1/4)*|realPlaces t i (prod y y)| := by
    have hh := small_squares (abs_pos.mpr (place_ne h hx i))
      (abs_pos.mpr (place_ne h hy i)) (hc i)
    rw [real_mul h,real_mul h,← pow_two,← pow_two,abs_of_nonneg (sq_nonneg (realPlaces t i y))]
    simpa only [sq_abs] using hh
  have he : prod x x = prod y y := by
    by_contra hne
    have hb := diff_bound h (unit_mul hx hx) (unit_mul hy hy)
      (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (0:ℝ) ≤ 2) hh (fun i => by
        linarith only [hh i,abs_sub_abs_le_abs_sub (realPlaces t i (prod y y))
          (realPlaces t i (prod x x)),abs_sub_comm (realPlaces t i (prod x x))
          (realPlaces t i (prod y y)),abs_nonneg (realPlaces t i (prod y y))])
    have hn : 1 ≤ (normForm (prod x x - prod y y)).natAbs :=
      Int.natAbs_pos.mpr (norm_ne (sub_ne_zero.mpr hne))
    have h' : (1:ℝ) ≤ ((normForm (prod x x - prod y y)).natAbs:ℝ) := by exact_mod_cast hn
    linarith only [hb,h']
  intro i
  have hi := congrArg (realPlaces t i) he
  rw [real_mul h,real_mul h,← pow_two,← pow_two] at hi
  exact congrArg Real.log ((sq_eq_sq_iff_abs_eq_abs _ _).mp hi)

include h in
theorem unit_isolated : CubicCount.Isolated (unitPoint t) := by
  constructor
  · exact ⟨one,norm_one ▸ by decide,by simp [logAt,realPlaces,ev,one],
      by simp [logAt,realPlaces,ev,one]⟩
  · rintro _ _ _ _ ⟨x,hx,rfl,rfl⟩ ⟨y,hy,rfl,rfl⟩
    exact ⟨_,unit_mul hx hy,logAt_mul h hx hy _,logAt_mul h hx hy _⟩
  · rintro _ _ _ _ ⟨x,hx,rfl,rfl⟩ ⟨y,hy,rfl,rfl⟩ h₁ h₂
    have hc : ∀ i : Fin 2, |logAt t i x - logAt t i y| ≤ 1/100 := by
      intro i
      fin_cases i
      · exact h₁
      · exact h₂
    exact ⟨logAt_close h hx hy hc 0,logAt_close h hx hy hc 1⟩

def scaleGood (t : ℝ) (q : ℕ) := 1 ≤ q ∧
  ∀ a b, unitPoint t a b → |b| ≤ q → a ≠ 0 → 1/(1000000*q) ≤ |a|

include h in
theorem scaleGood_exists (m : ℕ) : ∃ q : ℕ, m+1 ≤ q ∧ scaleGood t q := by
  obtain ⟨q,hq,hg⟩ := (unit_isolated h).arbitrarily_large m
  exact ⟨q,hq,by omega,hg⟩

def next (i : Fin 2) : Fin 2 := i+1

def swap (x : Triple) : Triple := (x.1,-x.2.1,x.2.2.1,-x.2.2.2)

theorem swap_norm (x : Triple) : normForm (swap x) = normForm x := by
  simp only [normForm,swap]
  ring

theorem swap_places (t : ℝ) (x : Triple) (i : Fin 2) :
    realPlaces t i (swap x) = realPlaces t (next i) x := by
  obtain ⟨a,b,c,d⟩ := x
  fin_cases i <;> norm_num [realPlaces,swap,next,ev_def] <;> ring

theorem unitPoint_at (t : ℝ) (hx : (normForm x).natAbs = 1) (i : Fin 2) :
    unitPoint t (logAt t i x) (logAt t (next i) x) := by
  fin_cases i
  · exact ⟨x,hx,rfl,rfl⟩
  · exact ⟨swap x,by rwa [swap_norm],by rw [logAt,swap_places];rfl,
      by rw [logAt,swap_places];rfl⟩

include h in
theorem logAt_gap {q : ℕ} (hq : scaleGood t q)
    (hx : (normForm x).natAbs = 1) (hy : (normForm y).natAbs = 1)
    (i : Fin 2) (hs : |logAt t (next i) x - logAt t (next i) y| ≤ q)
    (he : logAt t i x ≠ logAt t i y) :
    1/(1000000*q) ≤ |logAt t i x - logAt t i y| := by
  obtain ⟨u,hu,hu'⟩ := inverse_exists hy
  have hh (j) : logAt t j u = -logAt t j y := by
    have hq' := logAt_mul h hu' hy j
    rw [hu] at hq'
    have hl : logAt t j one = 0 := by fin_cases j <;> simp [logAt,realPlaces,ev,one]
    linarith
  have hp := unitPoint_at t (unit_mul hx hu') i
  rw [logAt_mul h hx hu',logAt_mul h hx hu',hh,hh,← sub_eq_add_neg,← sub_eq_add_neg] at hp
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
    (i : Fin 2) (hs : |logAt t (next i) x - logAt t (next i) y| ≤ q) (hne : x ≠ y) :
    |realPlaces t i x| ≤ ratio q * |realPlaces t i x - realPlaces t i y| := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq.1
  exact relative (Q:=1000000*(q:ℝ)) (place_ne h hx i) (place_ne h hy i) (fun he => hne (place_inj h i he))
    (by positivity) (logAt_gap h hq hx hy i hs)

include h in
theorem place_relative_add {q : ℕ} (hq : scaleGood t q)
    (hx : (normForm x).natAbs = 1) (hy : (normForm y).natAbs = 1)
    (i : Fin 2) (hs : |logAt t (next i) x - logAt t (next i) y| ≤ q) (hne : x ≠ -y) :
    |realPlaces t i x| ≤ ratio q * |realPlaces t i x + realPlaces t i y| := by
  have hy' : (normForm (-y)).natAbs = 1 := by simpa using hy
  have hs' : |logAt t (next i) x - logAt t (next i) (-y)| ≤ q := by
    simpa [logAt] using hs
  simpa only [map_neg, sub_neg_eq_add] using place_relative h hq hx hy' i hs' hne

end Qrt2.Word

end
