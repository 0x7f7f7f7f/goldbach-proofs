import Conjectures.Goldbach.Ogp01AnglesTypical.GraphSample
import Conjectures.Goldbach.Ogp01AnglesTypical.GraphStart
import Mathlib
-- SPDX-License-Identifier: Apache-2.0
open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7 CurveBSD.BSD.P7.Graph

namespace Ogp01AnglesTypicalProof

-- Swell.Kernel
section
/-! A polynomial on a short interval in the reciprocal coordinate. -/
noncomputable section
open Real
namespace GLPrime.Swell
variable {s z t R δ x y : ℝ} {v : ℕ}

def base (δ s z : ℝ) := δ^2 - (z-s)^2
def bump (δ s : ℝ) (v : ℕ) (z : ℝ) := (max 0 (base δ s z))^v
def move (R z t : ℝ) := z * (1+t/R)

lemma enclosed (hd : δ ≤ 1) (hp : 0 ≤ δ) (h : 0 ≤ base δ s z) :
    |z-s| ≤ 1 := by
  unfold base at h
  rw [abs_le]
  constructor <;> nlinarith

lemma diff_move (hr : 4 ≤ R) (hz : 0 ≤ z) (hz' : z ≤ 4) (ht : |t| ≤ 1) :
    |move R z t - z| ≤ 4 / R := by
  rw [move, mul_add, mul_one, add_sub_cancel_left, abs_mul, abs_of_nonneg hz,
    abs_div, abs_of_pos (show 0 < R by linarith), ← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((mul_le_mul hz' ht (abs_nonneg _) (by norm_num)).trans_eq
    (mul_one _)) (by linarith)

lemma move_lower (hr : 4 ≤ R) (hz : 0 ≤ z) (ht : |t| ≤ 1) :
    z * (3/4) ≤ move R z t := by
  refine mul_le_mul_of_nonneg_left ?_ hz
  have h : -(1/4) ≤ t/R := (le_div_iff₀ (by linarith : 0 < R)).2 (by
    linarith [(abs_le.mp ht).1])
  linarith

lemma cross (hd : δ ≤ 1) (hp : 0 ≤ δ) (hs : s ≤ 2)
    (hr : 4 ≤ R) (hz : 0 ≤ z) (ht : |t| ≤ 1)
    (h : 0 ≤ base δ s z ∨ 0 ≤ base δ s (move R z t)) :
    |base δ s (move R z t) - base δ s z| ≤ 16 / R := by
  have hi : |z-s| ≤ 1 ∨ |move R z t-s| ≤ 1 := h.imp (enclosed hd hp) (enclosed hd hp)
  have hz' : z ≤ 4 := by
    rcases hi with h|h
    · linarith [(abs_le.mp h).2]
    · linarith [(abs_le.mp h).2,move_lower hr hz ht]
  have he := diff_move hr hz hz' ht
  have hf := he.trans ((div_le_iff₀ (by linarith : 0 < R)).2 (show 4 ≤ 1 * R by linarith))
  have ha : |(move R z t - s) + (z-s)| ≤ 4 := by
    rw [abs_le]
    rcases hi with h|h <;> constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2,
      (abs_le.mp hf).1,(abs_le.mp hf).2]
  rw [show base δ s (move R z t) - base δ s z =
    -(move R z t-z) * ((move R z t - s)+(z-s)) by unfold base; ring,
    abs_mul, abs_neg]
  exact (mul_le_mul he ha (abs_nonneg _) (div_nonneg (by norm_num) (by linarith))).trans_eq
    (by ring)

lemma leak (v : ℕ) (hv : v ≠ 0) (hd : δ ≤ 1) (hp : 0 ≤ δ) (hs : s ≤ 2)
    (hr : 4 ≤ R) (hz : 0 ≤ z) (ht : |t| ≤ 1) :
    |bump δ s v (move R z t) -
      (if 0 ≤ base δ s z then (base δ s (move R z t))^v else 0)| ≤ (16 / R)^v := by
  have hR : 0 < R := by linarith
  unfold bump
  split_ifs with h
  · rcases le_total 0 (base δ s (move R z t)) with he|he
    · rw [max_eq_right he,sub_self,abs_zero]
      positivity
    · rw [max_eq_left he,zero_pow hv,zero_sub,abs_neg,abs_pow,abs_of_nonpos he]
      exact pow_le_pow_left₀ (by linarith) (by
        linarith [(abs_le.mp (cross hd hp hs hr hz ht (.inl h))).1]) _
  · rcases le_total 0 (base δ s (move R z t)) with he|he
    · rw [max_eq_right he,sub_zero,abs_pow,abs_of_nonneg he]
      exact pow_le_pow_left₀ he (by
        linarith [(abs_le.mp (cross hd hp hs hr hz ht (.inr he))).2]) _
    · rw [max_eq_left he,zero_pow hv,sub_zero,abs_zero]
      positivity
end GLPrime.Swell
end
end

-- Swell.Shape
section
/-! Size and regularity in the logarithmic argument of a prime test. -/
noncomputable section
open Real
namespace GLPrime.Swell

variable {s z t R δ x y : ℝ} {v : ℕ}

def window (δ s : ℝ) (v : ℕ) (y : ℝ) : ℝ := bump δ s v (exp (-y))

lemma peak (hd : δ ≤ 1) (hp : 0 ≤ δ) (s z : ℝ) :
    max 0 (base δ s z) ≤ 1 :=
  max_le zero_le_one (by unfold base; nlinarith [sq_nonneg (z-s)])

lemma bump_nonneg (δ s : ℝ) (v : ℕ) (z : ℝ) : 0 ≤ bump δ s v z :=
  pow_nonneg (le_max_left ..) _

lemma bump_le (v : ℕ) (hd : δ ≤ 1) (hp : 0 ≤ δ) (s z : ℝ) :
    bump δ s v z ≤ 1 :=
  pow_le_one₀ (le_max_left ..) (peak hd hp ..)

lemma bump_pos_base (hv : v ≠ 0) (h : bump δ s v z ≠ 0) : 0 < base δ s z := by
  by_contra! hh
  exact h (by rw [bump, max_eq_left hh,zero_pow hv])

lemma support_window (hv : v ≠ 0) (hd : δ ≤ 1/4) (hp : 0 ≤ δ)
    (hl : 1/2 ≤ s) (hs : s ≤ 2) :
    Function.support (window δ s v) ⊆ Set.Icc (-4) 4 := by
  intro y hy
  have h := bump_pos_base hv (show bump δ s v (exp (-y)) ≠ 0 from hy)
  unfold base at h
  have ha : |exp (-y)-s| ≤ 1/4 := by
    rw [abs_le]
    constructor <;> nlinarith
  have hb : 1/4 ≤ exp (-y) := by linarith [(abs_le.mp ha).1]
  have hu : exp y ≤ 4 := by
    rw [exp_neg] at hb
    rw [one_div] at hb
    exact (inv_le_inv₀ (by norm_num : (0:ℝ)<4) (exp_pos y)).mp hb
  exact ⟨by linarith [add_one_le_exp (-y),(abs_le.mp ha).2],
    by linarith [add_one_le_exp y]⟩

lemma bump_lip (v : ℕ) (hd : δ ≤ 1) (hp : 0 ≤ δ)
    (hl : 0 ≤ s) (hs : s ≤ 2) (hx : 0 ≤ x) (hy : x ≤ y) (hu : y ≤ 4) :
    |bump δ s v x - bump δ s v y| ≤ 8 * (y-x) * v := by
  have hx' : |max 0 (base δ s x)| ≤ 1 := by
    rw [abs_of_nonneg (le_max_left ..)]
    exact peak hd hp ..
  have hy' : |max 0 (base δ s y)| ≤ 1 := by
    rw [abs_of_nonneg (le_max_left ..)]
    exact peak hd hp ..
  have hm : |max 0 (base δ s x)-max 0 (base δ s y)| ≤ 8*(y-x) := by
    rw [max_comm 0,max_comm 0]
    refine (abs_max_sub_max_le_abs ..).trans ?_
    rw [show base δ s x-base δ s y = (x+y-2*s)*(y-x) by unfold base; ring,
      abs_mul,abs_of_nonneg (sub_nonneg.mpr hy)]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) (by linarith)
  unfold bump
  refine (abs_pow_sub_pow_le _ _ v).trans ?_
  exact (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ ((abs_nonneg _).trans (le_max_left ..)) (max_le hx' hy'))).trans
      (mul_le_mul_of_nonneg_right hm (by positivity))

lemma coord (h : x ≤ y) : exp y - exp x ≤ (y-x)*exp y := by
  have H := mul_le_mul_of_nonneg_right (add_one_le_exp (x-y)) (exp_pos y).le
  rw [exp_sub,div_mul_cancel₀ _ (exp_pos y).ne'] at H
  linarith

lemma ordered_lip (hv : 0 < v) (hd : δ ≤ 1) (hp : 0 ≤ δ)
    (hl : 0 ≤ s) (hs : s ≤ 2) (h : x ≤ y) :
    |bump δ s v (exp x) - bump δ s v (exp y)| ≤ 32 * v * (y-x) := by
  have hxy := exp_le_exp.mpr h
  have hn := sub_nonneg.mpr h
  rcases le_or_gt (exp y) 4 with hy|hy
  · refine (bump_lip v hd hp hl hs (exp_pos _).le hxy hy).trans ?_
    have hi := (coord h).trans (mul_le_mul_of_nonneg_left hy hn)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi
      (by norm_num : (0:ℝ) ≤ 8)) (Nat.cast_nonneg v)).trans_eq (by ring)
  have he : bump δ s v (exp y) = 0 := by
    by_contra he
    linarith [(abs_le.mp (enclosed hd hp (bump_pos_base hv.ne' he).le)).2]
  rw [he,sub_zero,abs_of_nonneg (bump_nonneg ..)]
  by_cases hx : bump δ s v (exp x) = 0
  · rw [hx]; positivity
  have hx' : exp x ≤ 3 := by
    linarith [(abs_le.mp (enclosed hd hp (bump_pos_base hv.ne' hx).le)).2]
  have he' : 1 ≤ 4*(y-x) := by
    apply (mul_le_mul_iff_left₀ (exp_pos y)).mp
    linarith [coord h]
  have hv' : (1:ℝ) ≤ v := by exact_mod_cast hv
  exact (bump_le v hd hp ..).trans (by nlinarith)

lemma window_lip (hv : 0 < v) (hd : δ ≤ 1) (hp : 0 ≤ δ)
    (hl : 0 ≤ s) (hs : s ≤ 2) (x y : ℝ) :
    |window δ s v x - window δ s v y| ≤ 32 * v * |x-y| := by
  unfold window
  rcases le_total (-x) (-y) with h|h
  · rw [abs_of_nonneg (by linarith : 0 ≤ x-y),← neg_sub_neg y x]
    exact ordered_lip hv hd hp hl hs h
  · rw [abs_sub_comm (bump ..),abs_of_nonpos (by linarith : x-y ≤ 0),
      show -(x-y) = -x - -y by ring]
    exact ordered_lip hv hd hp hl hs h

end GLPrime.Swell
end
end

-- Swell.Expansion
section
/-! A finite expansion for the translated test. -/
noncomputable section
open Real Polynomial Finset
namespace GLPrime.Swell
variable {s z t R δ x y : ℝ} {v : ℕ}

def pulse (δ s R : ℝ) (v : ℕ) (z : ℝ) : ℝ[X] :=
  if 0 ≤ base δ s z then
    (C (δ^2) - (C z * (1+X * C R⁻¹) - C s)^2)^v else 0

theorem degree_pulse (δ s R : ℝ) (v : ℕ) (z : ℝ) :
    (pulse δ s R v z).natDegree < 2*v+1 := by
  apply Nat.lt_succ_of_le
  unfold pulse
  split
  · rw [Nat.mul_comm 2 v]
    refine natDegree_pow_le.trans (Nat.mul_le_mul_left _ ?_)
    refine (natDegree_sub_le ..).trans (max_le (by simp) ?_)
    refine natDegree_pow_le.trans ?_
    have h : (C z * (1+ X * C R⁻¹) - C s).natDegree ≤ 1 := by
      refine (natDegree_sub_le ..).trans (max_le (natDegree_mul_le.trans ?_) (by simp))
      rw [natDegree_C, zero_add]
      refine (natDegree_add_le ..).trans (max_le (by simp) (natDegree_mul_le.trans ?_))
      simp
    exact (Nat.mul_le_mul_left _ h).trans_eq (mul_one _)
  · simp

lemma pulse_eval (δ s R : ℝ) (v : ℕ) (z t : ℝ) :
    (pulse δ s R v z).eval t =
      if 0 ≤ base δ s z then (base δ s (move R z t))^v else 0 := by
  unfold pulse
  split <;> simp [base,move,div_eq_mul_inv,mul_comm t R⁻¹]

lemma pulse_zero (δ s R : ℝ) (v : ℕ) (hv : v ≠ 0) (z : ℝ) :
    (pulse δ s R v z).coeff 0 = bump δ s v z := by
  rw [coeff_zero_eq_eval_zero,pulse_eval,show move R z 0 = z by simp [move],bump]
  split
  next h => rw [max_eq_right h]
  next h => rw [max_eq_left (not_le.mp h).le,zero_pow hv]

def jet (δ s R : ℝ) (v : ℕ) (z : ℝ) (j : Fin (2*v+1)) : ℝ :=
  (pulse δ s R v z).coeff j.val

lemma jet_sum (δ s R : ℝ) (v : ℕ) (z t : ℝ) :
    ∑ j : Fin (2*v+1), jet δ s R v z j * t^j.val = (pulse δ s R v z).eval t := by
  rw [eval_eq_sum_range' (degree_pulse δ s R v z)]
  exact Fin.sum_univ_eq_sum_range (fun i => (pulse δ s R v z).coeff i * t^i) _

lemma window_translate (δ s R : ℝ) (v : ℕ) (y : ℝ) (hr : 4 ≤ R) (ht : |t| ≤ 1) :
    window δ s v (y - log (1+t/R)) = bump δ s v (move R (exp (-y)) t) := by
  have hp : 0 < 1+t/R := by
    have h : -1 < t/R := (lt_div_iff₀ (by linarith : 0 < R)).2 (by linarith [(abs_le.mp ht).1])
    linarith
  rw [window,neg_sub,sub_eq_add_neg,add_comm,exp_add,exp_log hp,move]

lemma uniform_jet (hv : v ≠ 0) (hd : δ ≤ 1) (hp : 0 ≤ δ) (hs : s ≤ 2)
    (hr : 4 ≤ R) (y : ℝ) (ht : |t| ≤ 1) :
    |window δ s v (y-log (1+t/R)) -
        ∑ j : Fin (2*v+1), jet δ s R v (exp (-y)) j * t^j.val| ≤ (16/R)^v := by
  rw [jet_sum, pulse_eval,window_translate _ _ _ _ _ hr ht]
  exact leak v hv hd hp hs hr (exp_pos _).le ht
end GLPrime.Swell
end
end

-- Swell.Coefficients
section
/-! Simultaneous approximation of all translates of a finite weighted sum. -/
noncomputable section
open Real Finset
namespace GLPrime.Swell

variable {s t R δ x y : ℝ} {v : ℕ} {I : Type*}
variable (S : Finset I) (w : I → ℂ) (r : I → ℝ)

def score (f : ℝ → ℂ) : ℂ := ∑ p ∈ S, w p * f (r p)
def profile (δ s : ℝ) (v : ℕ) : ℝ → ℂ := fun y => window δ s v y
def row (δ s R : ℝ) (v : ℕ) (j : Fin (2*v+1)) :=
  ∑ p ∈ S, w p * (jet δ s R v (exp (-r p)) j : ℂ)

lemma score_mul (k : ℂ) (f : ℝ → ℂ) :
    score S w r (fun y => k * f y) = k * score S w r f := by
  simp only [score, mul_sum,mul_left_comm k]

lemma row_zero (δ s R : ℝ) (hv : v ≠ 0) :
    row S w r δ s R v 0 = score S w r (profile δ s v) := by
  unfold row score profile window jet
  simp only [Fin.val_zero,pulse_zero _ _ _ v hv]

lemma row_real (h : ∀ p ∈ S, (w p).im = 0)
    (δ s R : ℝ) (v : ℕ) (j : Fin (2*v+1)) : (row S w r δ s R v j).im = 0 := by
  rw [row, Complex.im_sum]
  exact sum_eq_zero fun p hp => by rw [Complex.mul_im,h p hp,Complex.ofReal_im]; ring

lemma response (hv : v ≠ 0) (hd : δ ≤ 1) (hp : 0 ≤ δ) (hs : s ≤ 2)
    (hr : 4 ≤ R) (ht : |t| ≤ 1) :
    ‖score S w r (fun y => profile δ s v (y - log (1+t/R))) -
        ∑ j : Fin (2*v+1), row S w r δ s R v j * (t:ℂ)^j.val‖ ≤
      (∑ p ∈ S, ‖w p‖) * (16/R)^v := by
  unfold score profile row
  simp_rw [sum_mul]
  rw [sum_comm (s := (univ : Finset (Fin (2*v+1)))) (t := S),← sum_sub_distrib]
  refine norm_sum_le_of_le _ fun p _ => ?_
  simp only [mul_assoc,← mul_sum,← mul_sub,← Complex.ofReal_pow,← Complex.ofReal_mul,
    ← Complex.ofReal_sum,← Complex.ofReal_sub,norm_mul, Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (uniform_jet hv hd hp hs hr (r p) ht) (norm_nonneg _)

lemma pivot (δ s R : ℝ) (hv : v ≠ 0) :
    ∃ i : Fin (2*v+1),
      ‖score S w r (profile δ s v)‖ ≤ ‖row S w r δ s R v i‖ ∧
      ∀ j, ‖row S w r δ s R v j‖ ≤ ‖row S w r δ s R v i‖ := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun j => ‖row S w r δ s R v j‖) univ_nonempty
  rw [← row_zero S w r δ s R hv]
  exact ⟨i,hi _ (mem_univ _),fun j => hi _ (mem_univ _)⟩

end GLPrime.Swell
end
end

-- Swell.Control
section
/-! The scaled tests obey every pointwise condition in the response criterion. -/
noncomputable section
open Real Filter MeasureTheory Set
namespace GLPrime.Swell
variable {s R δ C : ℝ} {v : ℕ} {k : ℂ}

def scaled (k : ℂ) (δ s : ℝ) (v : ℕ) (y : ℝ) := k * profile δ s v y

lemma bounded (hd : δ ≤ 1) (hp : 0 ≤ δ) (hk : ‖k‖ ≤ 1) (s : ℝ) (v : ℕ) (y : ℝ) :
    ‖scaled k δ s v y‖ ≤ 1 := by
  rw [scaled,norm_mul,profile,Complex.norm_real,Real.norm_eq_abs,window,
    abs_of_nonneg (bump_nonneg ..)]
  exact (mul_le_of_le_one_left (bump_nonneg ..) hk).trans (bump_le v hd hp ..)

lemma support_scaled (hv : v ≠ 0) (hd : δ ≤ 1/4) (hp : 0 ≤ δ)
    (hl : 1/2 ≤ s) (hs : s ≤ 2) (k : ℂ) :
    Function.support (scaled k δ s v) ⊆ Icc (-4) 4 := by
  intro y hy
  apply support_window hv hd hp hl hs
  intro he
  exact hy (by rw [scaled,profile,he, Complex.ofReal_zero,mul_zero])

lemma energy (hv : v ≠ 0) (hd : δ ≤ 1/4) (hp : 0 ≤ δ)
    (hl : 1/2 ≤ s) (hs : s ≤ 2) (hk : ‖k‖ ≤ 1) :
    ∫ y, ‖scaled k δ s v y‖ ^ 2 ≤ 8 := by
  let J := Icc (-4:ℝ) 4
  have hJ : MeasurableSet J := measurableSet_Icc
  have hi : IntegrableOn (fun _ : ℝ => (1:ℝ)) J := integrableOn_const (by simp [J])
  have he : (∫ y, J.indicator (fun _ => (1:ℝ)) y) = 8 := by
    rw [integral_indicator hJ,setIntegral_const]
    unfold J
    rw [volume_real_Icc_of_le (by norm_num)]
    norm_num
  refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun y => sq_nonneg _)
    ((integrable_indicator_iff hJ).mpr hi) ?_) he.le
  refine Eventually.of_forall fun y => ?_
  by_cases h : y ∈ J
  · rw [indicator_of_mem h]
    exact pow_le_one₀ (norm_nonneg _) (bounded (by linarith) hp hk s v y)
  have h₀ : scaled k δ s v y = 0 :=
    by_contra fun hn => h (support_scaled hv hd hp hl hs k hn)
  simp [indicator_of_notMem h,h₀]

lemma window_control (hv : 0 < v) (hd : δ ≤ 1/4) (hp : 0 ≤ δ)
    (hl : 1/2 ≤ s) (hs : s ≤ 2) (hk : ‖k‖ ≤ 1) (hr : 4 ≤ R)
    (hc : 8 ≤ C) (hc' : 32 * v ≤ C)
    (x y : ℝ) :
    dist (scaled k δ s v x) (scaled k δ s v y) ≤ C * (√R * R) * dist x y := by
  rw [dist_eq_norm,Real.dist_eq,scaled,scaled,← mul_sub,norm_mul,profile,profile,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_of_le_one_left (abs_nonneg _) hk).trans ?_
  refine (window_lip hv (by linarith) hp (by linarith) hs x y).trans ?_
  have h : 1 ≤ R := by linarith
  exact mul_le_mul_of_nonneg_right
    (hc'.trans (le_mul_of_one_le_right (by linarith)
      (one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr h) h))) (abs_nonneg _)

end GLPrime.Swell
end
end

-- Swell.Pivot
section
/-! A unipotent change of basis exposing one maximal coefficient. -/
noncomputable section
namespace GLPrime.Swell
variable {u : ℕ} (i : Fin u) (r : Fin u → ℂ)

def off : Matrix (Fin u) (Fin u) ℂ := Matrix.of fun j k =>
  if j = i ∧ k ≠ i then r k / r i else 0

lemma square : off i r * off i r = 0 := by
  ext j k
  rw [Matrix.mul_apply,Matrix.zero_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases e : a = i <;> simp [off,e]

lemma matrices (hh : 0 < ‖r i‖) (hm : ∀ j, ‖r j‖ ≤ ‖r i‖) :
    ∃ A D : Matrix (Fin u) (Fin u) ℂ, A*D = 1 ∧ D*A = 1 ∧
      (∀ j k, ‖A j k‖ ≤ 2) ∧ (∀ j k, ‖D j k‖ ≤ 2) ∧
      ((∀ j, (r j).im = 0) → (∀ j k, (A j k).im = 0) ∧ (∀ j k, (D j k).im = 0)) ∧
      ∀ j, A i j = r j / r i := by
  have hn (j k) : ‖(1 : Matrix (Fin u) (Fin u) ℂ) j k‖ ≤ 1 := by
    rw [Matrix.one_apply]; split <;> simp
  have ho (j k) : ‖off i r j k‖ ≤ 1 := by
    rw [off, Matrix.of_apply]
    split
    · rw [norm_div]; exact (div_le_one hh).mpr (hm _)
    · simp
  refine ⟨1+off i r,1-off i r,?_,?_,?_,?_,?_,?_⟩
  · rw [mul_sub,mul_one,add_mul,one_mul,square,add_zero,add_sub_cancel_right]
  · rw [sub_mul,one_mul,mul_add,mul_one,square,add_zero,add_sub_cancel_right]
  · intro j k
    rw [Matrix.add_apply,show (2:ℝ) = 1+1 by norm_num]
    exact (norm_add_le ..).trans (add_le_add (hn j k) (ho j k))
  · intro j k
    rw [Matrix.sub_apply,show (2:ℝ) = 1+1 by norm_num]
    exact (norm_sub_le ..).trans (add_le_add (hn j k) (ho j k))
  · intro hr
    have hi (j k) : (off i r j k).im = 0 := by
      rw [off, Matrix.of_apply]; split <;> simp [Complex.div_im,hr]
    have he (j k) : ((1 : Matrix (Fin u) (Fin u) ℂ) j k).im = 0 := by
      rw [Matrix.one_apply]; split <;> simp
    constructor <;> intro j k <;> simp only [Matrix.add_apply,Matrix.sub_apply,Complex.add_im,
      Complex.sub_im,hi,he,zero_add,sub_zero]
  · intro j
    by_cases e : i = j
    · subst j
      simp [off,div_self (norm_pos_iff.mp hh)]
    · simp [Matrix.one_apply,off,e,Ne.symm e]

end GLPrime.Swell
end
end

-- Swell.Trigger
section
/-! From a large finite prime sum to a single funded row in the P7 obstruction. -/
noncomputable section
open Real Finset CurveBSD.BSD.P7
namespace GLPrime.Swell

variable {s R δ X C W H : ℝ} {v : ℕ} {I : Type*}
variable (S : Finset I) (w : I → ℂ) (r : I → ℝ)

def wage {n : ℕ} (W : ℝ) (i j : Fin n) := if i = j then W else 0

lemma witness {real : Prop} (hreal : real → ∀ p ∈ S, (w p).im = 0)
    (hx : 0 < X) (hv : 0 < v) (hd : δ ≤ 1/4) (hp : 0 ≤ δ)
    (hl : 1/2 ≤ s) (hs : s ≤ 2) (hr : 4 ≤ R)
    (hc : 8 ≤ C) (hc' : 32 * v ≤ C)
    (he : (∑ p ∈ S, ‖w p‖) * (16/R)^v ≤ X ^ (H-2))
    (big : X^H ≤ ‖score S w r (profile δ s v)‖) (W : ℝ) :
    ∃ i : Fin (2*v+1), Kicks real (wage W i) (fun _ => H) X R C (score S w r) := by
  let f := row S w r δ s R v
  obtain ⟨i,h,hm⟩ := pivot S w r δ s R hv.ne'
  have hi : X^H ≤ ‖f i‖ := big.trans h
  have hz : 0 < ‖f i‖ := (rpow_pos_of_pos hx _).trans_le hi
  obtain ⟨A,D,h₁,h₂,ha,hd',him,hrow⟩ := matrices i f hz hm
  let k := ((X^H : ℝ) : ℂ) / f i
  have hk : ‖k‖ ≤ 1 := by
    unfold k
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg
      (rpow_pos_of_pos hx _).le]
    exact (div_le_one hz).mpr hi
  have hreal' (b : real) (j) : (f j).im = 0 :=
    row_real S w r (hreal b) _ _ _ _ _
  have hc1 : 1 ≤ C := by linarith
  refine ⟨i,A,D,(fun _ => scaled k δ s v),h₁,h₂,
    fun j l => (ha j l).trans (by linarith),fun j l => (hd' j l).trans (by linarith),
    fun b => (him (hreal' b)).1,fun b => (him (hreal' b)).2,?_,?_,?_,?_,?_,?_⟩
  · intro b j y
    simp [scaled,profile,k,Complex.mul_im,Complex.div_im,hreal' b]
  · intro j
    exact (support_scaled hv.ne' hd hp hl hs k).trans
      (Set.Icc_subset_Icc (by linarith) (by linarith))
  · intro j t
    exact (bounded (by linarith) hp hk s v t).trans
      (one_le_mul_of_one_le_of_one_le hc1 (one_le_sqrt.mpr (by linarith)))
  · intro j
    exact (energy hv.ne' hd hp hl hs hk).trans hc
  · exact fun j x y => window_control hv hd hp hl hs hk hr hc hc' x y
  · intro j hj t ht
    have hij : i = j := by
      by_contra hn
      simp [wage,hn] at hj
    subst j
    have kk : ((X ^ (-H) : ℝ) : ℂ) * k = (f i)⁻¹ := by
      unfold k
      rw [div_eq_mul_inv,← mul_assoc,← Complex.ofReal_mul,← rpow_add hx]
      simp
    simp only [scaled, score_mul,Complex.real_smul,← mul_assoc,kk,hrow]
    simp_rw [div_eq_inv_mul _ (f i),mul_assoc,← Finset.mul_sum]
    rw [← mul_sub,norm_mul,norm_inv,← div_eq_inv_mul]
    apply (div_le_iff₀ hz).mpr
    refine (response S w r hv.ne' (by linarith) hp hs hr ht).trans (he.trans ?_)
    rw [sub_eq_add_neg, add_comm H, rpow_add hx]
    exact mul_le_mul (le_mul_of_one_le_left (by positivity) hc1) hi
      (rpow_pos_of_pos hx _).le (by positivity)

end GLPrime.Swell
end
end

-- Swell.Clip
section
/-! Replacing the infinite prime functional by one finite set for all the translated tests. -/
noncomputable section
open CurveBSD.BSD P7 Graph
open Real Finset
namespace GLPrime.Swell

def charges (f : Nat.Primes → ℂ) (r : Nat.Primes) : ℂ := weight r * f r
def site (x : ℝ) (r : Nat.Primes) : ℝ := log (size r / x)

variable {x c R Y t : ℝ} {u : ℕ} {s w : Fin u → ℝ} {real : Prop}

lemma test_eq (hx : 0 < x) (hr : 4 ≤ R) (hy : exp (c+1) * x ≤ Y)
    (f : Nat.Primes → ℂ) {φ : ℝ → ℂ}
    (hφ : Function.support φ ⊆ Set.Icc (-c) c) (ht : |t| ≤ 1) :
    primeTest f x (fun r => φ (r - log (1+t/R))) =
      score (primes Y) (charges f) (site x) (fun r => φ (r - log (1+t/R))) := by
  apply finsum_eq_sum_of_support_subset
  intro r h
  have hv : φ (log (size r / x) - log (1+t/R)) ≠ 0 := by
    intro he
    apply h
    change _ * φ (log (size r / x) - log (1+t/R)) = 0
    rw [he,mul_zero]
  have hb := (hφ hv).2
  have h₁ : log (1+t/R) ≤ 1 := by
    have hu := (abs_le.mp ht).2
    have hl := (abs_le.mp ht).1
    have hr' : 0 < R := by linarith
    have h₂ : -(1/2) ≤ t/R := (le_div_iff₀ hr').mpr (by linarith)
    refine (log_le_sub_one_of_pos (by linarith : 0 < 1+t/R)).trans ?_
    linarith [(div_le_one hr').mpr (show t ≤ R by linarith)]
  have h₂ : log (size r / x) ≤ c+1 := by linarith
  exact mem_primes.mpr (((div_le_iff₀ hx).mp
    ((log_le_iff_le_exp (div_pos (size_pos r) hx)).mp h₂)).trans hy)

lemma extend_finite (hx : 0 < x) (hr : 4 ≤ R) (hy : exp (c+1) * x ≤ Y)
    {f : Nat.Primes → ℂ}
    (h : Kicks real w s x R c (score (primes Y) (charges f) (site x))) :
    Kicks real w s x R c (primeTest f x) := by
  obtain ⟨P,Q,ψ,H⟩ := h
  refine ⟨P,Q,ψ,H.mul,H.inv,H.norm_P,H.norm_Q,H.real_P,H.real_Q,H.real_ψ,H.support,
    H.sup,H.integral,H.lip,?_⟩
  intro i hi t ht
  rw [test_eq hx hr hy f (H.support i) ht]
  exact H.response i hi t ht

end GLPrime.Swell
end
end

-- Swell.Major
section
/-! Bookkeeping of powers in the energy and transport errors. -/
noncomputable section
namespace GLPrime.Swell

structure Major (z x : ℝ) (a : ℤ) : Prop where
  nonneg : 0 ≤ x
  le : x ≤ z^a

namespace Major
variable {z x y : ℝ} {a b : ℤ}

lemma small (hx : 0 ≤ x) (h : x ≤ z) : Major z x 1 := ⟨hx,by simpa using h⟩

lemma self (hz : 0 ≤ z) (n : ℕ) : Major z (z^n) (n:ℤ) :=
  ⟨by positivity,by simp⟩

lemma unit (z : ℝ) : Major z 1 0 := ⟨zero_le_one,by simp⟩

lemma weaken (hx : Major z x a) (hz : 1 ≤ z) (e : a ≤ b) : Major z x b :=
  ⟨hx.nonneg,hx.le.trans (zpow_le_zpow_right₀ hz e)⟩

lemma le_power (hx : Major z x a) (hz : 1 ≤ z) (b : ℤ) (e : a ≤ b := by decide) :
    x ≤ z^b := (hx.weaken hz e).le

lemma sub (hx : Major z x a) (h₁ : 0 ≤ y) (h₂ : y ≤ x) : Major z y a :=
  ⟨h₁,h₂.trans hx.le⟩

lemma mul (hx : Major z x a) (hy : Major z y b) (hz : 0 < z) :
    Major z (x*y) (a+b) := by
  refine ⟨mul_nonneg hx.nonneg hy.nonneg,?_⟩
  rw [zpow_add₀ hz.ne']
  exact mul_le_mul hx.le hy.le hy.nonneg (by positivity)

lemma add (hx : Major z x a) (hy : Major z y b) (hz : 2 ≤ z) :
    Major z (x+y) (max a b+1) := by
  have hp : 0 < z := by linarith
  have h₁ : 1 ≤ z := by linarith
  have h := hx.weaken h₁ (le_max_left a b)
  have g := hy.weaken h₁ (le_max_right a b)
  refine ⟨add_nonneg hx.nonneg hy.nonneg,?_⟩
  rw [zpow_add₀ hp.ne',zpow_one]
  exact (add_le_add h.le g.le).trans (by
    rw [← mul_two]; exact mul_le_mul_of_nonneg_left hz (by positivity))

lemma pow (hx : Major z x a) (n : ℕ) (hz : 0 < z) :
    Major z (x^n) (a * n) := by
  refine ⟨pow_nonneg hx.nonneg _,?_⟩
  rw [zpow_mul,zpow_natCast]
  exact pow_le_pow_left₀ hx.nonneg hx.le _

lemma sqrt (hx : Major z x a) (hz : 1 ≤ z) (b : ℤ) (e : a ≤ b*2 := by decide) :
    Major z (Real.sqrt x) b := by
  have hp := zero_lt_one.trans_le hz
  refine ⟨Real.sqrt_nonneg _,(Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)⟩
  rw [← zpow_ofNat,← zpow_mul]
  exact (hx.weaken hz e).le

lemma div (hx : Major z x a) (hy : z^b ≤ y) (hz : 0 < z) :
    Major z (x/y) (a-b) := by
  have hp : 0 < y := lt_of_lt_of_le (by positivity) hy
  refine ⟨div_nonneg hx.nonneg hp.le,?_⟩
  rw [zpow_sub₀ hz.ne']
  exact div_le_div₀ (by positivity) hx.le (by positivity) hy

lemma divpow (hx : Major z x a) (n : ℕ) (hz : 0 < z) :
    Major z (x/z^n) (a-n) :=
  hx.div (b:=(n:ℤ)) (by simp) hz

lemma divconst (hx : Major z x a) (hy : 1 ≤ y) (hz : 0 < z) :
    Major z (x/y) a := ⟨div_nonneg hx.nonneg (by linarith), (div_le_self hx.nonneg hy).trans hx.le⟩

end Major
end GLPrime.Swell
end
end

-- Swell.Window
section
/-! A logarithmic scale for the moduli, precision parameters, and residual losses. -/
noncomputable section
open Real
namespace GLPrime.Swell

def levels (z : ℝ) := exp (z^128)
def priceZ (z : ℝ) := exp (z^160)
def budgetZ (z : ℝ) := exp (z^176)
def bufferZ (z : ℝ) := exp (z^256)

structure Tall (z : ℝ) : Prop where
  large : 1024 ≤ z

structure Window (z x : ℝ) : Prop extends Tall z where
  xp : 0 < x
  lower : z^384 ≤ 2*log x
  upper : log x ≤ z^384

variable {z x y : ℝ}
namespace Tall
variable (H : Tall z)
include H
lemma ge : 2 ≤ z := by linarith [H.large]
lemma one : 1 ≤ z := by linarith [H.ge]
lemma pos : 0 < z := by linarith [H.ge]

lemma rises (j : ℕ) (hj : j ≠ 0 := by decide) : z ≤ z^j :=
  le_self_pow₀ H.one hj

lemma step {c : ℝ} (hc : c ≤ z) (j k : ℕ) (h : j < k := by decide) :
    c*z^j ≤ z^k := by
  have hp := H.pos
  refine (mul_le_mul_of_nonneg_right hc (pow_nonneg hp.le _)).trans ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ H.one h

lemma slow (j k : ℕ) (hj : j ≤ 1024 := by decide) (hk : 2 ≤ k := by decide) :
    z^j ≤ exp (z^k) := by
  have hp := H.pos
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_pow,log_exp]
  have hu : (j:ℝ) ≤ z := by exact (Nat.cast_le.mpr hj).trans (by norm_num;exact H.large)
  have hv : log z ≤ z := by linarith [log_le_sub_one_of_pos hp]
  exact (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _)).trans
    (by simpa using H.step hu 1 k hk)

lemma level : z ≤ levels z := by simpa [levels] using H.slow 1 128

lemma price : z ≤ priceZ z := by simpa [priceZ] using H.slow 1 160

lemma top : z ≤ bufferZ z := by simpa [bufferZ] using H.slow 1 256

lemma price_budget : 1 + priceZ z ≤ budgetZ z := by
  have hp := H.pos
  have h := H.step H.ge 160 176
  have hl : 1 ≤ priceZ z := H.one.trans H.price
  have hs : priceZ z ^ 2 ≤ budgetZ z := by
    rw [priceZ,budgetZ,← Real.exp_nat_mul,exp_le_exp]
    norm_num
    exact h
  nlinarith [H.ge,H.price]

lemma base_budget : exp (z^4) ≤ budgetZ z :=
  exp_le_exp.mpr (pow_le_pow_right₀ H.one (by decide))

lemma cost : budgetZ z ^ 10 ≤ bufferZ z := by
  rw [budgetZ,bufferZ,← Real.exp_nat_mul,exp_le_exp]
  exact H.step (by norm_num;linarith [H.large]) _ _

lemma price_top : priceZ z ≤ bufferZ z :=
  exp_le_exp.mpr (pow_le_pow_right₀ H.one (by decide))

lemma small_exp {y : ℝ} (hy : y ≤ z) (h0 : 0 ≤ y) (e : ℝ) (he : 0 ≤ e)
    (hz : e ≤ z) : y^e ≤ priceZ z := by
  have hp := H.pos
  refine (rpow_le_rpow h0 hy he).trans ?_
  rw [priceZ,← log_le_log_iff (by positivity) (exp_pos _),log_rpow hp,log_exp]
  exact (mul_le_mul_of_nonneg_left
    (by linarith [log_le_sub_one_of_pos hp] : log z ≤ z) he).trans
      (by simpa using H.step hz 1 160)

end Tall

namespace Window
variable (H : Window z x)
include H

lemma log_low : z^383 ≤ log x := by
  linarith [H.step H.ge 383 384,H.lower]

lemma x_large : bufferZ z ≤ x := by
  rw [bufferZ,← log_le_log_iff (exp_pos _) H.xp,log_exp]
  exact (pow_le_pow_right₀ H.one (by decide : 256 ≤ 383)).trans H.log_low

lemma z_x : z ≤ x := H.top.trans H.x_large
lemma x_one : 1 ≤ x := H.one.trans H.z_x

lemma gain {a : ℝ} (h : 1 ≤ z*a) : bufferZ z ^ (100*z) ≤ x^a := by
  have hp := H.pos
  have hx := H.xp
  rw [bufferZ,← log_le_log_iff (by positivity) (by positivity),
    log_rpow (exp_pos _),log_exp,log_rpow hx]
  have ha : 0 ≤ a := nonneg_of_mul_nonneg_right (zero_le_one.trans h) hp
  calc
    _ = 100 * z^257 := by rw [pow_succ];ring
    _ ≤ z^382 := H.step (by linarith [H.large]) _ _
    _ ≤ (z*a) * z^382 := le_mul_of_one_le_left (by positivity) h
    _ = a * z^383 := by rw [pow_succ _ 382]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left H.log_low ha

lemma range {a : ℝ} (ha : a ≤ 1/256) : (x^a)^64 ≤ x := by
  rw [← rpow_mul_natCast H.xp.le]
  exact (rpow_le_rpow_of_exponent_le H.x_one
    (show a*(↑(64:ℕ)) ≤ 1 by norm_num;linarith)).trans_eq (rpow_one x)

lemma denom : levels z ^ 1000 ≤ x := by
  rw [levels,← Real.exp_nat_mul,← log_le_log_iff (exp_pos _) H.xp,log_exp]
  exact (H.step (by norm_num;linarith [H.large]) 128 383).trans H.log_low
end Window

end GLPrime.Swell
end
end

-- Swell.Integral
section
/-! The mass of a compact polynomial bump and the fraction retained near a cutoff. -/
noncomputable section
open Real
namespace GLPrime.Swell

open MeasureTheory Set
variable {a s y δ : ℝ} {t : ℕ}

def mass (δ : ℝ) (t : ℕ) := ∫ u : ℝ, max 0 (δ^2-u^2) ^ t

def portion (δ : ℝ) (t : ℕ) (a s : ℝ) :=
  ∫ y in Icc (a+δ) (2-δ), bump δ y t s

lemma bump_cont (δ s : ℝ) (t : ℕ) : Continuous fun y => bump δ y t s := by
  unfold bump base
  fun_prop

lemma bump_zero (ht : 0 < t) (hd : 0 ≤ δ) (h : s-y ≤ -δ ∨ δ ≤ s-y) :
    bump δ y t s = 0 := by
  have hu : base δ y s ≤ 0 := by
    unfold base
    rcases h with h|h
    · nlinarith
    · nlinarith
  rw [bump,max_eq_left hu,zero_pow ht.ne']

lemma bump_integrable (ht : 0 < t) (hd : 0 ≤ δ) (s : ℝ) :
    Integrable fun y => bump δ y t s := by
  apply ((bump_cont δ s t).integrableOn_Icc (a:=s-δ) (b:=s+δ)).integrable_of_forall_notMem_eq_zero
  intro y hy
  apply bump_zero ht hd
  rw [mem_Icc,not_and_or] at hy
  rcases hy with h | h
  · right;linarith
  · left;linarith

lemma bump_mass (δ s : ℝ) (t : ℕ) : (∫ y : ℝ, bump δ y t s) = mass δ t :=
  integral_sub_left_eq_self (fun u : ℝ => max 0 (δ^2-u^2)^t) volume s

lemma mass_lower (ht : 0 < t) (hd : 0 ≤ δ) :
    δ * (δ^2/2)^t ≤ mass δ t := by
  have hi := bump_integrable ht hd 0
  calc
    _ = ∫ _ in Icc (-δ/2) (δ/2), (δ^2/2)^t := by
      rw [setIntegral_const,volume_real_Icc,max_eq_left (by linarith),
        smul_eq_mul,show δ/2- -δ/2 = δ by ring]
    _ ≤ ∫ y in Icc (-δ/2) (δ/2), bump δ y t 0 := by
      refine setIntegral_mono_on (continuous_const.integrableOn_Icc) hi.integrableOn
        measurableSet_Icc (fun y hy => ?_)
      apply pow_le_pow_left₀ (by positivity)
      refine le_trans ?_ (le_max_right _ _)
      rw [base]
      nlinarith [hy.1,hy.2]
    _ ≤ ∫ y, bump δ y t 0 := setIntegral_le_integral hi
      (Filter.Eventually.of_forall (fun y => bump_nonneg δ y t 0))
    _ = _ := bump_mass _ _ _

lemma mass_pos (ht : 0 < t) (hd : 0 < δ) : 0 < mass δ t :=
  lt_of_lt_of_le (by positivity) (mass_lower ht hd.le)

lemma portion_bounds (ht : 0 < t) (hd : 0 ≤ δ) (a s : ℝ) :
    0 ≤ portion δ t a s ∧ portion δ t a s ≤ mass δ t := by
  have hp : ∀ y, 0 ≤ bump δ y t s := fun y => bump_nonneg _ _ _ _
  exact ⟨integral_nonneg hp,(setIntegral_le_integral (bump_integrable ht hd s)
    (Filter.Eventually.of_forall hp)).trans_eq (bump_mass _ _ _)⟩

lemma portion_full (ht : 0 < t) (hd : 0 ≤ δ) (hl : a+2*δ ≤ s) (hu : s ≤ 2-2*δ) :
    portion δ t a s = mass δ t := by
  unfold portion
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).trans (bump_mass _ _ _)
  intro y hy
  apply bump_zero ht hd
  rw [mem_Icc,not_and_or] at hy
  rcases hy with h|h
  · right;linarith
  · left;linarith

lemma portion_none (ht : 0 < t) (hd : 0 ≤ δ) (hs : s ≤ a ∨ 2 ≤ s) :
    portion δ t a s = 0 := by
  unfold portion
  have h : ∀ y ∈ Icc (a+δ) (2-δ), bump δ y t s = 0 := by
    intro y hy
    apply bump_zero ht hd
    rcases hs with h|h
    · left;linarith [hy.1]
    · right;linarith [hy.2]
  exact setIntegral_eq_zero_of_forall_eq_zero h

end GLPrime.Swell
end
end

-- Swell.Threshold
section
/-! Integrating the estimates and isolating the two boundary intervals. -/
noncomputable section
open Real
namespace GLPrime.Swell

open MeasureTheory Finset
variable {I : Type*} {a δ D B : ℝ} {t : ℕ}
variable (S : Finset I) (s : I → ℝ) (w : I → ℂ)

def slice (a : ℝ) := S.filter (fun r => a ≤ s r ∧ s r < 2)

def rim (a δ : ℝ) :=
  (slice S s a).filter (fun r => s r < a+2*δ ∨ 2-2*δ < s r)

def average (δ : ℝ) (t : ℕ) (y : ℝ) :=
  ∑ r ∈ S, w r * (bump δ y t (s r):ℂ)

lemma portion_sum (a δ : ℝ) (t : ℕ) :
    (∫ y in Set.Icc (a+δ) (2-δ), average S s w δ t y) =
      ∑ r ∈ S, w r * (portion δ t a (s r):ℂ) := by
  have hi : ∀ r ∈ S, IntegrableOn (fun y => w r * (bump δ y t (s r):ℂ))
      (Set.Icc (a+δ) (2-δ)) := fun r _ =>
    (continuous_const.mul (Complex.continuous_ofReal.comp (bump_cont δ (s r) t))).integrableOn_Icc
  unfold average
  rw [integral_finsetSum S hi]
  exact sum_congr rfl (fun r _ => by rw [integral_const_mul,integral_complex_ofReal];rfl)

lemma smooth (ht : 0 < t) (hd : 0 ≤ δ) (ha : 1 ≤ a) (hD : 0 ≤ D)
    (hw : ∀ y : ℝ, 1/2 ≤ y → y ≤ 2 → ‖average S s w δ t y‖ ≤ D) :
    ‖∑ r ∈ slice S s a, w r * (portion δ t a (s r):ℂ)‖ ≤ D := by
  have eq := sum_subset (f:=fun r => w r * (portion δ t a (s r):ℂ))
    (show slice S s a ⊆ S from filter_subset ..) (by
      intro r hr hh
      simp only [slice,mem_filter,hr,true_and,not_and_or,not_le,not_lt] at hh
      rw [portion_none ht hd (hh.imp le_of_lt id),Complex.ofReal_zero,mul_zero])
  rw [eq,← portion_sum]
  refine (norm_setIntegral_le_of_norm_le_const (measure_Icc_lt_top)
    (fun y hy => hw y (by linarith [hy.1]) (by linarith [hy.2]))).trans ?_
  rw [volume_real_Icc]
  exact mul_le_of_le_one_right hD (max_le (by linarith) zero_le_one)

lemma boundary (ht : 0 < t) (hd : 0 ≤ δ) (hw : ∀ r ∈ slice S s a, ‖w r‖ ≤ B) :
    ‖(∑ r ∈ slice S s a, w r) * (mass δ t:ℂ)
      - ∑ r ∈ slice S s a, w r * (portion δ t a (s r):ℂ)‖ ≤
      ((rim S s a δ).card:ℝ) * (B * mass δ t) := by
  let f := fun r => w r * (mass δ t:ℂ) - w r * (portion δ t a (s r):ℂ)
  have hs : rim S s a δ ⊆ slice S s a := filter_subset ..
  have eq : ∑ r ∈ rim S s a δ, f r = ∑ r ∈ slice S s a, f r := by
    refine sum_subset hs ?_
    intro r hr hh
    simp only [rim,mem_filter,hr,true_and,not_or,not_lt] at hh
    unfold f
    rw [portion_full ht hd hh.1 hh.2,sub_self]
  rw [sum_mul,← sum_sub_distrib,← eq]
  refine (norm_sum_le ..).trans ((sum_le_card_nsmul _ _ _ ?_).trans_eq (nsmul_eq_mul ..))
  intro r hr
  obtain ⟨hl,hu⟩ := portion_bounds ht hd a (s r)
  unfold f
  rw [← mul_sub,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hu)]
  exact mul_le_mul (hw r (hs hr)) (sub_le_self _ hl) (sub_nonneg.mpr hu)
    ((norm_nonneg _).trans (hw r (hs hr)))

lemma threshold (ht : 0 < t) (hd : 0 < δ) (ha : 1 ≤ a) (hD : 0 ≤ D)
    (hw : ∀ y : ℝ, 1/2 ≤ y → y ≤ 2 → ‖average S s w δ t y‖ ≤ D)
    (hb : ∀ r ∈ slice S s a, ‖w r‖ ≤ B) :
    ‖∑ r ∈ slice S s a, w r‖ ≤ D / mass δ t + ((rim S s a δ).card:ℝ) * B := by
  have hm := mass_pos ht hd
  have h := (norm_le_norm_sub_add _ _).trans
    (add_le_add (boundary S s w ht hd.le hb) (smooth S s w ht hd.le ha hD hw))
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hm] at h
  apply le_of_mul_le_mul_right _ hm
  rw [add_mul,div_mul_cancel₀ _ hm.ne']
  linarith only [h]

end GLPrime.Swell
end
end

-- Swell.Monotone
section
/-! Summation by parts for a nonnegative monotone weight on a finite set. -/
noncomputable section
open Real
namespace GLPrime.Swell

open Finset
variable {I : Type*} {D B b α : ℝ} {S : Finset I} {s u : I → ℝ} {w : I → ℂ}

lemma partial_sum (hD : 0 ≤ D) (hb : b ≤ B) (hl : ∀ r ∈ S, b ≤ u r)
    (hu : ∀ r ∈ S, u r ≤ B) (hm : ∀ i ∈ S, ∀ j ∈ S, s i ≤ s j → u i ≤ u j)
    (h : ∀ i ∈ S, ‖∑ r ∈ S.filter (s i ≤ s ·), w r‖ ≤ D) :
    ‖∑ r ∈ S, ((u r - b:ℝ):ℂ) * w r‖ ≤ (B-b)*D := by
  classical
  induction S using Finset.strongInductionOn generalizing b with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hne
    · rw [sum_empty,norm_zero]
      exact mul_nonneg (sub_nonneg.mpr hb) hD
    obtain ⟨i,hi,hmin⟩ := S.exists_min_image s hne
    let T := S.filter (s i < s ·)
    have ht : T ⊆ S := filter_subset ..
    have hs : T ⊂ S := ⟨ht,fun e => (lt_irrefl _) (mem_filter.mp (e hi)).2⟩
    have rem := ih T hs (hu i hi)
      (fun r hr => hm _ hi _ (ht hr) (hmin r (ht hr))) (fun r hr => hu r (ht hr))
      (fun j hj k hk => hm _ (ht hj) _ (ht hk)) (by
        intro j hj
        have eq : T.filter (s j ≤ s ·) = S.filter (s j ≤ s ·) := by
          ext r
          simp only [T,mem_filter]
          exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h =>
            ⟨⟨h.1,lt_of_lt_of_le (mem_filter.mp hj).2 h.2⟩,h.2⟩⟩
        rw [eq]
        exact h j (ht hj))
    have tail := h i hi
    rw [filter_true_of_mem hmin] at tail
    have eq : ∑ r ∈ T, ((u r - u i:ℝ):ℂ) * w r =
        ∑ r ∈ S, ((u r - u i:ℝ):ℂ) * w r := by
      refine sum_subset ht ?_
      intro r hr hr'
      have hle : s r ≤ s i := le_of_not_gt (fun e => hr' (mem_filter.mpr ⟨hr,e⟩))
      have hx := le_antisymm (hm _ hr _ hi hle) (hm _ hi _ hr (hmin r hr))
      simp [hx]
    rw [eq] at rem
    have split : ∑ r ∈ S, ((u r - b:ℝ):ℂ) * w r =
        (∑ r ∈ S, ((u r - u i:ℝ):ℂ) * w r) + ((u i-b:ℝ):ℂ) * ∑ r ∈ S, w r := by
      rw [mul_sum,← sum_add_distrib]
      refine sum_congr rfl (fun r _ => ?_)
      push_cast
      ring
    rw [split]
    refine (norm_add_le ..).trans ((add_le_add rem ?_).trans_eq
      (show (B-u i)*D+(u i-b)*D=(B-b)*D by ring))
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (hl i hi))]
    exact mul_le_mul_of_nonneg_left tail (sub_nonneg.mpr (hl i hi))

lemma power_sum (hD : 0 ≤ D) (hb : 0 ≤ B) (ha : 0 ≤ α) (hak : 2^α ≤ B)
    (h : ∀ a : ℝ, 1 ≤ a → a ≤ 2 → ‖∑ r ∈ slice S s a, w r‖ ≤ D) :
    ‖∑ r ∈ slice S s 1, ((s r^α:ℝ):ℂ) * w r‖ ≤ B*D := by
  have hl (r) (hr : r ∈ slice S s 1) : 1 ≤ s r ∧ s r < 2 := (mem_filter.mp hr).2
  have hp (r) (hr : r ∈ slice S s 1) : 0 ≤ s r := zero_le_one.trans (hl r hr).1
  have ht : ∀ i ∈ slice S s 1, ‖∑ r ∈ (slice S s 1).filter (s i ≤ s ·), w r‖ ≤ D := by
    intro i hi
    have eq : (slice S s 1).filter (s i ≤ s ·) = slice S s (s i) := by
      ext r
      simp only [slice,mem_filter]
      exact ⟨fun e => ⟨e.1.1,e.2,e.1.2.2⟩,
        fun e => ⟨⟨e.1,(hl i hi).1.trans e.2.1,e.2.2⟩,e.2.1⟩⟩
    rw [eq]
    exact h _ (hl _ hi).1 (hl _ hi).2.le
  simpa only [sub_zero] using partial_sum (u:=fun i => (s i)^α) hD hb
    (fun i hi => rpow_nonneg (hp i hi) _)
    (fun i hi => (rpow_le_rpow (hp _ hi) (hl i hi).2.le ha).trans hak)
    (fun i hi j _ h => rpow_le_rpow (hp _ hi) h ha) ht

end GLPrime.Swell
end
end

-- Swell.Counting
section
/-! Counting primes in the two reciprocal intervals adjacent to a cutoff. -/
noncomputable section
open Real
namespace GLPrime.Swell

open Finset CurveBSD.BSD.P7 Graph
variable {T S : Finset Nat.Primes} {a b δ x : ℝ}
def ratioAt (x : ℝ) (r : Nat.Primes) := x / size r

lemma ratioAt_mul (x : ℝ) (r : Nat.Primes) : ratioAt x r * size r = x :=
  div_mul_cancel₀ _ (size_pos r).ne'

lemma at_le {r : Nat.Primes} (h : 1 ≤ ratioAt x r) : size r ≤ x :=
  (one_le_div (size_pos _)).mp h

lemma short_card (hb : 0 ≤ b) (hw : ∀ i ∈ T, ∀ j ∈ T, size i - size j ≤ b) :
    (T.card:ℝ) ≤ b+1 := by
  classical
  rcases T.eq_empty_or_nonempty with rfl|hn
  · simp;linarith
  obtain ⟨r,hr,hm⟩ := T.exists_min_image Subtype.val hn
  have h : T.card ≤ (Icc r.val (r.val+⌊b⌋₊)).card := by
    refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
    intro i hi
    have hlo : r.val ≤ i.val := hm i hi
    refine mem_Icc.mpr ⟨hlo,?_⟩
    rw [add_comm,← Nat.sub_le_iff_le_add,Nat.le_floor_iff hb,Nat.cast_sub hlo]
    exact hw i hi r hr
  rw [Nat.card_Icc,show r.val+⌊b⌋₊+1-r.val = ⌊b⌋₊+1 by omega] at h
  exact (Nat.cast_le.mpr h).trans (by push_cast;gcongr;exact Nat.floor_le hb)

lemma reciprocal_card (hx : 0 ≤ x) (hb : 0 ≤ b)
    (hl : ∀ r ∈ T, 1 ≤ ratioAt x r)
    (hw : ∀ r ∈ T, a ≤ ratioAt x r ∧ ratioAt x r ≤ a+b) :
    (T.card:ℝ) ≤ b*x+1 := by
  refine short_card (mul_nonneg hb hx) ?_
  intro i hi j hj
  have h := hl j hj
  have he : ratioAt x j * (size i - size j) = (ratioAt x j - ratioAt x i) * size i := by
    rw [mul_sub,sub_mul,ratioAt_mul,ratioAt_mul]
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le h)
  rw [he]
  exact (mul_le_mul_of_nonneg_right (by linarith [(hw j hj).2,(hw i hi).1] :
    ratioAt x j - ratioAt x i ≤ b) (size_pos i).le).trans
    ((mul_le_mul_of_nonneg_left (at_le (hl i hi)) hb).trans
      (le_mul_of_one_le_left (mul_nonneg hb hx) h))

lemma rim_count (S : Finset Nat.Primes) (hx : 0 < x) (hd : 0 < δ) (ha : 1 ≤ a)
    (hδ : 1 ≤ δ*x) :
    ((rim S (ratioAt x) a δ).card:ℝ) ≤ 6*δ*x := by
  classical
  let F := slice S (ratioAt x) a
  let L := F.filter (fun r => ratioAt x r < a+2*δ)
  let U := F.filter (fun r => 2-2*δ < ratioAt x r)
  have hs : rim S (ratioAt x) a δ ⊆ L ∪ U := by
    intro r hr
    obtain ⟨hf,hh⟩ := mem_filter.mp hr
    exact mem_union.mpr (hh.imp (fun h => mem_filter.mpr ⟨hf,h⟩)
      (fun h => mem_filter.mpr ⟨hf,h⟩))
  have hp (r) (hr : r ∈ F) : a ≤ ratioAt x r ∧ ratioAt x r < 2 := (mem_filter.mp hr).2
  have hl : (L.card:ℝ) ≤ 2*δ*x+1 := by
    refine reciprocal_card (a:=a) hx.le (by positivity) ?_ ?_
    · exact fun r hr => ha.trans (hp r (mem_filter.mp hr).1).1
    · exact fun r hr => ⟨(hp r (mem_filter.mp hr).1).1,(mem_filter.mp hr).2.le⟩
  have hu : (U.card:ℝ) ≤ 2*δ*x+1 := by
    refine reciprocal_card (a:=2-2*δ) hx.le (by positivity) ?_ ?_
    · exact fun r hr => ha.trans (hp r (mem_filter.mp hr).1).1
    · exact fun r hr => ⟨(mem_filter.mp hr).2.le,by linarith [(hp r (mem_filter.mp hr).1).2]⟩
  have he := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hs).trans (card_union_le L U))
  rw [Nat.cast_add] at he
  linarith

end GLPrime.Swell
end
end

-- Swell.Smoothing
section
/-! An explicit lower bound for the smoothing mass, uniform in the test order. -/
noncomputable section
open Real
namespace GLPrime.Swell


def widthZ (z : ℝ) := exp (-(100*z^128))

lemma width_eq (z : ℝ) : widthZ z = (levels z^100)⁻¹ := by
  rw [widthZ,levels,exp_neg,← exp_nat_mul]
  norm_num

variable {z x a : ℝ} {t : ℕ}

lemma lv_pos (z : ℝ) : 0 < levels z := exp_pos _
lemma bz_pos (z : ℝ) : 0 < bufferZ z := exp_pos _
lemma wd_pos (z : ℝ) : 0 < widthZ z := exp_pos _
lemma lv_log (z : ℝ) : log (levels z) = z^128 := log_exp _

namespace Tall
variable (H : Tall z)
include H
lemma lp : 1024 ≤ levels z := H.large.trans H.level
lemma l_one : 1 ≤ levels z := H.one.trans H.level
lemma b_one : 1 ≤ bufferZ z := H.one.trans H.top

lemma wd_le : widthZ z ≤ 1/4 := by
  rw [width_eq,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) ((by linarith [H.lp] : 4 ≤ levels z).trans
    (le_self_pow₀ H.l_one (by decide : 100 ≠ 0)))

lemma pwr (ha : 0 ≤ a) (hu : a ≤ z) : 2 ^ a ≤ levels z := by
  rw [← log_le_log_iff (by positivity) (lv_pos _),lv_log,log_rpow (by norm_num : (0:ℝ)<2)]
  exact (mul_le_of_le_one_right ha (show log 2 ≤ 1 by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])).trans (hu.trans (H.rises _))

lemma wide (j : ℕ) (hj : j ≤ 1024 := by decide) : levels z ^ j ≤ bufferZ z := by
  rw [levels,bufferZ,← exp_nat_mul,exp_le_exp]
  exact H.step ((Nat.cast_le.mpr hj).trans (by norm_num;exact H.large)) _ _

lemma mass_low (ht : 0 < t) (hu : (t:ℝ) ≤ z) :
    (bufferZ z)⁻¹ ≤ mass (widthZ z) t := by
  refine le_trans ?_ (mass_lower ht (wd_pos _).le)
  have hy := wd_pos z
  rw [← log_le_log_iff (inv_pos.mpr (bz_pos _)) (by positivity),log_inv,
    log_mul hy.ne' (by positivity),log_pow,log_div (by positivity) (by norm_num),
    log_pow,width_eq,log_inv,log_pow,lv_log,bufferZ,log_exp]
  norm_num only [Nat.cast_ofNat]
  have hp := H.pos
  have h₁ : (t:ℝ)*z^128 ≤ z^129 := H.step hu _ _
  have h₂ : (t:ℝ)*log 2 ≤ z^129 :=
    (mul_le_of_le_one_right (Nat.cast_nonneg _)
      (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])).trans
        (hu.trans (H.rises _))
  linarith only [h₁,h₂,H.step H.one 128 129,H.step (show 301 ≤ z by linarith [H.large]) 129 256]

end Tall
namespace Window
variable (G : Window z x)
include G

lemma width_large : 1 ≤ widthZ z * x := by
  rw [width_eq,inv_mul_eq_div,one_le_div (pow_pos (lv_pos _) _)]
  exact (G.wide _).trans G.x_large

lemma buffer_gap : bufferZ z ^ 3 ≤ x ^ (1/8:ℝ) := by
  rw [bufferZ,← log_le_log_iff (by positivity) (rpow_pos_of_pos G.xp _),
    log_pow,log_exp,log_rpow G.xp]
  norm_num
  linarith [G.step (show 24 ≤ z by linarith [G.large]) 256 383,G.log_low]

lemma total_loss (ht : 0 < t) (hu : (t:ℝ) ≤ z) :
    bufferZ z * x ^ (1-1/8:ℝ) / mass (widthZ z) t ≤ widthZ z * x := by
  have hb := bz_pos z
  have hx := G.xp
  have hq := lv_pos z
  have he := (mul_le_mul_of_nonneg_left (G.wide 100) (sq_nonneg (bufferZ z))).trans
    ((pow_succ _ 2).symm.le.trans G.buffer_gap)
  refine (div_le_div_of_nonneg_left (by positivity) (inv_pos.mpr hb) (G.mass_low ht hu)).trans ?_
  rw [width_eq,rpow_sub hx,rpow_one]
  field_simp
  exact he

lemma tail_loss (ht : 0 < t) (hu : (t:ℝ) ≤ z) :
    bufferZ z * x ^ (1-1/8:ℝ) / mass (widthZ z) t +
      6*widthZ z*x * levels z ≤ x / levels z^80 := by
  have hx := G.xp
  have hq := lv_pos z
  refine (add_le_add_left (G.total_loss ht hu) _).trans ?_
  rw [width_eq]
  field_simp
  have h₁ : 1+levels z*6 ≤ levels z^2 := by nlinarith [G.lp]
  exact h₁.trans (pow_le_pow_right₀ G.l_one (by decide : 2 ≤ 20))

end Window

end GLPrime.Swell
end
end

end Ogp01AnglesTypicalProof
