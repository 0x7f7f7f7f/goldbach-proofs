import Mathlib
import Conjectures.Goldbach.RedTeamBHeckeSignedResidual.Model03
-- SPDX-License-Identifier: Apache-2.0

@[local simp] private theorem modulusCastModel08 (n : ℕ) : (n : ZMod n) = 0 := ZMod.natCast_self n

/- Adapted from Conjectures.Goldbach.Ogp06ModelSquare.ZGroup008, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
-- ComplexScale
noncomputable section
namespace DM
open UpperHalfPlane
open scoped UpperHalfPlane ComplexConjugate

structure Moderate (k : ℕ) (C : ℝ) (F : ℂ → ℂ) : Prop where
  pos : 0 < C
  holo : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ F z
  growth : ∀ z : ℂ, 0 < z.im → ‖F z‖ * z.im ^ ((k:ℝ)/2) ≤ C

variable {k : ℕ} {C r y : ℝ} {F G : ℂ → ℂ} {v t : ℂ}

lemma Moderate.mono (h : Moderate k C F) {B : ℝ} (hc : C ≤ B) : Moderate k B F :=
  ⟨h.pos.trans_le hc,h.holo,fun z hz => (h.growth z hz).trans hc⟩

lemma Moderate.lower (h : Moderate k C F) {z : ℂ} (hy : 0 < y) (hz : y ≤ z.im) :
    ‖F z‖ * y ^ ((k:ℝ)/2) ≤ C := by
  refine le_trans ?_ (h.growth z (hy.trans_le hz))
  gcongr

lemma pair_lower (hf : Moderate k C F) (hg : Moderate k C G) {z w : ℂ}
    (hy : 0 < y) (hz : y ≤ z.im) (hw : y ≤ w.im) :
    ‖F z‖ * ‖G w‖ * y^k ≤ C^2 := by
  have h := mul_le_mul (hf.lower hy hz) (hg.lower hy hw) (by positivity) hf.pos.le
  rw [mul_mul_mul_comm,← Real.rpow_add hy,add_halves,Real.rpow_natCast,← sq C] at h
  exact h

def ray (z : ℍ) (t : ℂ) := z.re + (z.im:ℂ) * Complex.I * t

lemma ray_im (z : ℍ) (t : ℂ) : (ray z t).im = z.im*t.re := by simp [ray]

def lens (k : ℕ) (F G : ℂ → ℂ) (z : ℍ) (v t : ℂ) :=
  ((z.im:ℂ)*t/(1-v))^k * F (ray z (t*slope v)) * conj (G (ray z (conj t)))

lemma lens_one (k : ℕ) (F G : ℂ → ℂ) (z : ℍ) (v : ℂ) :
    lens k F G z v 1 = pair k F G z v := by
  have h : ray z 1 = z := by simp only [ray,mul_one]; exact Complex.re_add_im z
  rw [lens,map_one,one_mul,mul_one,h]
  rfl

def cost (k : ℕ) (C r : ℝ) := (48/r^2)^k * C^2

lemma lens_bound (hf : Moderate k C F) (hg : Moderate k C G) (z : ℍ)
    (hr : 0 < r) (hv : ‖v‖ ≤ 1-r) (ht : ‖t‖ ≤ 3)
    (ha : r/16 ≤ (t*slope v).re) (hb : r/16 ≤ t.re) :
    ‖lens k F G z v t‖ ≤ cost k C r := by
  have hy : 0 < z.im * (r/16) := mul_pos z.im_pos (by positivity)
  have h1 : z.im * (r/16) ≤ (ray z (t*slope v)).im := by
    rw [ray_im]; exact mul_le_mul_of_nonneg_left ha z.im_pos.le
  have h2 : z.im * (r/16) ≤ (ray z (conj t)).im := by
    rw [ray_im,Complex.conj_re]; exact mul_le_mul_of_nonneg_left hb z.im_pos.le
  have h := pair_lower hf hg hy h1 h2
  unfold lens
  rw [norm_mul,norm_mul,norm_pow,norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg z.im_pos.le,
    RCLike.norm_conj,mul_assoc,cost]
  have hn : z.im * ‖t‖ / ‖1-v‖ ≤ 48/r^2 * (z.im * (r/16)) := by
    refine le_trans (div_le_div₀ (by have := z.im_pos; positivity)
      (mul_le_mul_of_nonneg_left ht z.im_pos.le) hr (slope_den hv)) ?_
    apply le_of_eq
    field_simp
    ring
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (by have := z.im_pos; positivity) hn k) (by positivity)) ?_
  rw [mul_pow,mul_assoc,mul_comm ((_ * (_/16))^k)]
  exact mul_le_mul_of_nonneg_left h (by positivity)


lemma lens_holo (hf : Moderate k C F) (hg : Moderate k C G) (z : ℍ)
    (hv : ‖v‖ < 1) (ha : 0 < (t*slope v).re) (hb : 0 < t.re) :
    DifferentiableAt ℂ (lens k F G z v) t := by
  have hd (a : ℂ) : DifferentiableAt ℂ (ray z) a := by unfold ray; fun_prop
  have e := hf.holo (ray z (t*slope v)) (by rw [ray_im]; exact mul_pos z.im_pos ha)
  have d := hg.holo (ray z (conj t)) (by rw [ray_im,Complex.conj_re]; exact mul_pos z.im_pos hb)
  have d' := (d.comp (conj t) (hd _)).conj_conj
  rw [starRingEnd_self_apply] at d'
  have h1 : DifferentiableAt ℂ (fun a => ((z.im:ℂ)*a/(1-v))^k) t := by
    have := one_sub_ne hv
    fun_prop
  have h2 : DifferentiableAt ℂ (fun a => F (ray z (a*slope v))) t := by
    have hc : DifferentiableAt ℂ (fun a => ray z (a*slope v)) t := by unfold ray; fun_prop
    exact DifferentiableAt.comp (f := fun a => ray z (a*slope v)) t e hc
  have h3 : DifferentiableAt ℂ (fun a => conj (G (ray z (conj a)))) t := d'
  exact (h1.mul h2).mul h3

lemma pair_holo (hf : Moderate k C F) (G : ℂ → ℂ) (z : ℍ)
    (hv : ‖v‖ < 1) : DifferentiableAt ℂ (pair k F G z) v := by
  have he := one_sub_ne hv
  have h : DifferentiableAt ℂ (beam z) v := by unfold beam slope; fun_prop
  unfold pair
  exact (DifferentiableAt.mul (by fun_prop) ((hf.holo _ (beam_pos z hv)).comp v h)).mul_const _

end DM
end

-- Disk
noncomputable section
namespace DM
open UpperHalfPlane
open scoped UpperHalfPlane ComplexConjugate

lemma hol_lip {E : ℂ → ℂ} {s : Set ℂ} {u v : ℂ} {R T : ℝ} (hR : 0 < R)
    (h : ∀ z ∈ s, ∀ w, ‖w-z‖ < R → DifferentiableAt ℂ E w ∧ ‖E w‖ ≤ T)
    (hs : Convex ℝ s) (hu : u ∈ s) (hv : v ∈ s) :
    ‖E u - E v‖ ≤ (T+T)/R * ‖u-v‖ := by
  have h0 (z : ℂ) (hz : z ∈ s) := h z hz z (by simpa using hR)
  refine Convex.norm_image_sub_le_of_norm_deriv_le (fun z hz => (h0 z hz).1) ?_ hs hv hu
  intro z hz
  refine Complex.norm_deriv_le_div_of_mapsTo_ball ?_ ?_ hR
  · intro w hw
    exact (h _ hz _ (by rwa [Metric.mem_ball,dist_eq_norm] at hw)).1.differentiableWithinAt
  · intro w hw
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (add_le_add
      (h _ hz _ (by rwa [Metric.mem_ball,dist_eq_norm] at hw)).2 (h0 z hz).2)

variable {k : ℕ} {C r : ℝ} {F G : ℂ → ℂ} {v t : ℂ}

lemma pair_bound (hf : Moderate k C F) (hg : Moderate k C G) (z : ℍ)
    (hr : 0 < r) (hv : ‖v‖ ≤ 1-r) : ‖pair k F G z v‖ ≤ cost k C r := by
  rw [← lens_one]
  apply lens_bound hf hg z hr hv (by simp)
  · rw [one_mul]; linarith [slope_low hr hv]
  · rw [Complex.one_re]; linarith [norm_nonneg v]

def diskCost (k : ℕ) (C r : ℝ) : ℝ :=
  1 + cost k C r + (cost k C (r/2) + cost k C (r/2))/(r/2)

lemma cost_nonneg (k : ℕ) (C r : ℝ) : 0 ≤ cost k C r := by unfold cost; positivity

def view (k : ℕ) (F G : ℂ → ℂ) (v : ℂ) : View := fun z w => pair k F G z (v*w)

lemma vmul_le (h : ‖v‖ ≤ 1-r) (ht : ‖t‖ ≤ 1) : ‖v*t‖ ≤ 1-r := by
  rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) ht).trans h

lemma pair_pattern (hf : Moderate k C F) (hg : Moderate k C G) (z : ℍ)
    (hr : 0 < r) (hv : ‖v‖ ≤ 1-r) :
    Pattern (diskCost k C r) (view k F G v z) := by
  have h0 := cost_nonneg k C r
  have h1 := cost_nonneg k C (r/2)
  have hp : 0 ≤ (cost k C (r/2) + cost k C (r/2))/(r/2) := by positivity
  unfold diskCost
  refine ⟨by linarith,fun w hw => (pair_bound hf hg z hr (vmul_le hv hw)).trans
    (by linarith),fun u w hu hw => ?_⟩
  let s := Metric.closedBall (0:ℂ) (1-r)
  have mem {a : ℂ} (ha : ‖a‖ ≤ 1) : v*a ∈ s := by
    simpa [s] using vmul_le hv ha
  have hb : ‖v*u - v*w‖ ≤ ‖u-w‖ := by
    rw [← mul_sub,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  refine le_trans (hol_lip (E := pair k F G z) (T := cost k C (r/2))
    (half_pos hr) ?_ (convex_closedBall _ _) (mem hu) (mem hw)) ?_
  · intro a ha b he
    have ha' : ‖a‖ ≤ 1-r := by simpa using ha
    have he' : ‖b‖ ≤ 1-r/2 := by linarith [norm_sub_norm_le b a]
    exact ⟨pair_holo hf G z (by linarith),pair_bound hf hg z (half_pos hr) he'⟩
  · exact mul_le_mul (by linarith) hb (norm_nonneg _) (by linarith)

lemma pair_cont (hf : Moderate k C F) (hg : Moderate k C G) (hv : ‖v‖ < 1) :
    Continuous (fun z => pair k F G z v) := by
  have hc : Continuous (fun z : ℍ => F (beam z v)) := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    exact (hf.holo _ (beam_pos z hv)).continuousAt.comp (f := fun x => beam x v)
      (by unfold beam; fun_prop)
  have hd : Continuous (fun z : ℍ => G z) := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    exact (hg.holo _ z.im_pos).continuousAt.comp (f := UpperHalfPlane.coe)
      (by fun_prop)
  have h1 : Continuous (fun z : ℍ => ((z.im:ℂ)/(1-v))^k) := by fun_prop
  exact (h1.mul hc).mul (Complex.continuous_conj.comp hd)

lemma pair_frame {n : ℕ} (hf : Moderate k C F) (hg : Moderate k C G)
    (hF : Adapted n k F) (hG : Adapted n k G) (hr : 0 < r) (hv : ‖v‖ ≤ 1-r) :
    Frame n (diskCost k C r) (view k F G v) := by
  refine ⟨fun z => pair_pattern hf hg z hr hv,?_,fun g h z w hw => ?_⟩
  · simpa only [view,mul_one] using pair_cont hf hg (show ‖v‖ < 1 by linarith)
  · unfold view
    rw [pair_action hF hG g h z ((vmul_le hv hw).trans_lt (by linarith)),mul_left_comm]

end DM
end

-- Vertical
noncomputable section
namespace DM
open UpperHalfPlane
open scoped UpperHalfPlane ComplexConjugate

variable {k : ℕ} {C r y a : ℝ} {F G : ℂ → ℂ} {v t : ℂ}

lemma vertical_domain (hr : 0 < r) (hv : ‖v‖ ≤ 1-r) (ha : a ∈ Set.Icc (1/2:ℝ) 2)
    (ht : ‖t-(a:ℂ)‖ < r^2/64) :
    ‖t‖ ≤ 3 ∧ r/16 ≤ (t*slope v).re ∧ r/16 ≤ t.re := by
  obtain ⟨ha1,ha2⟩ := ha
  have hr' : r ≤ 1 := by linarith [norm_nonneg v]
  have h0 : 0 < a := by linarith
  have he : ‖t-(a:ℂ)‖ ≤ 1/64 := by nlinarith
  refine ⟨?_,?_,?_⟩
  · have h := norm_sub_norm_le t (a:ℂ)
    rw [Complex.norm_real,Real.norm_of_nonneg h0.le] at h
    linarith
  · have h : ‖(a:ℂ)*slope v - t*slope v‖ ≤ r/32 := by
      rw [← sub_mul,norm_mul,norm_sub_rev]
      refine le_trans (mul_le_mul ht.le (slope_bound hr hv) (norm_nonneg _) (by positivity)) ?_
      apply le_of_eq
      field_simp
      ring
    have h1 := (Complex.re_le_norm _).trans h
    conv at h1 => lhs; rw [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    nlinarith [slope_low hr hv]
  · have h := Complex.re_le_norm ((a:ℂ)-t)
    rw [Complex.sub_re,Complex.ofReal_re,norm_sub_rev] at h
    linarith

def riseCost (k : ℕ) (C r : ℝ) := (cost k C r + cost k C r)/(r^2/64)

lemma lens_scale (k : ℕ) (F G : ℂ → ℂ) (v : ℂ) (z w : ℍ)
    (hx : z.re = w.re) :
    lens k F G z v (w.im/z.im:ℝ) = pair k F G w v := by
  have hy : (z.im:ℂ)*(↑w.im/↑z.im) = ↑w.im :=
    mul_div_cancel₀ _ (by exact_mod_cast z.im_ne_zero)
  have he : ray z (↑w.im/↑z.im) = (w:ℂ) := by
    rw [ray,hx,mul_right_comm,hy]
    exact Complex.re_add_im w
  rw [lens,Complex.conj_ofReal,Complex.ofReal_div,he,hy,pair]
  simp only [ray,beam,hx,← mul_assoc,mul_right_comm (z.im:ℂ) Complex.I
    (↑w.im/↑z.im),hy]

lemma pair_rise (hf : Moderate k C F) (hg : Moderate k C G) (hr : 0 < r)
    (hv : ‖v‖ ≤ 1-r) (z w : ℍ) (hx : z.re = w.re)
    (hy : z.im ∈ Set.Icc (w.im/2) (2*w.im)) :
    ‖pair k F G z v - pair k F G w v‖ ≤ riseCost k C r * |w.im/z.im-1| := by
  have h : w.im / z.im ∈ Set.Icc (1/2:ℝ) 2 := by
    rw [Set.mem_Icc,le_div_iff₀ z.im_pos,div_le_iff₀ z.im_pos]
    constructor <;> linarith [hy.1,hy.2]
  let S := Complex.ofRealCLM.toLinearMap '' Set.Icc (1/2:ℝ) 2
  have hg1 : (1:ℂ) ∈ S := ⟨1,by norm_num,Complex.ofReal_one⟩
  have hg2 : (↑(w.im/z.im):ℂ) ∈ S := ⟨_,h,rfl⟩
  rw [norm_sub_rev,← lens_one k F G z,← lens_scale k F G v z w hx,
    ← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_one]
  refine hol_lip (s := S) (T := cost k C r) (by positivity : 0 < r^2/64) ?_
    ((convex_Icc _ _).linear_image _) hg2 hg1
  rintro _ ⟨a,ha,rfl⟩ t ht
  obtain ⟨h1,h2,h3⟩ := vertical_domain hr hv ha (t := t) ht
  exact ⟨lens_holo hf hg z (by linarith) (by linarith) (by linarith),
    lens_bound hf hg z hr hv h1 h2 h3⟩

end DM
end

-- PairAxis
noncomputable section
namespace DM
open UpperHalfPlane Finset DRMeasure MeasureTheory Filter Topology
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open scoped UpperHalfPlane ComplexConjugate

abbrev atY (y x : ℝ) := upperHalfPlaneAt (x,y)

variable {n k : ℕ} {a y C r : ℝ} {F G : ℂ → ℂ} {P : View} {v : ℂ}

lemma atY_im (hy : 0 < y) (x : ℝ) : (atY y x).im = y := upperHalfPlaneAt_im hy
lemma atY_coe (hy : 0 < y) (x : ℝ) : (atY y x : ℂ) = x + y*Complex.I := upperHalfPlaneAt_coe hy
lemma atY_cont (hy : 0 < y) : Continuous (atY y) := by
  rw [continuous_induced_rng (f := UpperHalfPlane.coe)]
  simp only [Function.comp_def,atY_coe hy]
  fun_prop

lemma Frame.axis_int (h : Frame n C P) (hy : 0 < y) :
    IntervalIntegrable (fun x => sweep n P (atY y x)) volume 0 1 :=
  (h.continuous.comp (atY_cont hy)).intervalIntegrable 0 1

lemma pair_smooth (hf : Moderate k C F) (hg : Moderate k C G)
    (hF : Adapted n k F) (hG : Adapted n k G) (hr : 0 < r) (hv : ‖v‖ ≤ 1-r) :
    Smooth n (n*riseCost k C r) (view k F G v) := by
  have h := pair_frame hf hg hF hG hr hv
  refine ⟨by unfold riseCost cost; positivity,fun a y ha hy he => ?_⟩
  rw [axis,axis,← intervalIntegral.integral_sub (h.axis_int hy) (h.axis_int ha)]
  have hb (x : ℝ) :
      ‖sweep n (view k F G v) (atY y x) - sweep n (view k F G v) (atY a x)‖ ≤
        n*riseCost k C r*|a/y-1| := by
    rw [sweep,sweep,← sum_sub_distrib,mul_assoc]
    refine le_trans (norm_sum_le _ _) (le_trans
      (b := ∑ _i ∈ range n, riseCost k C r * |a/y-1|) (sum_le_sum (fun i _ => ?_)) ?_)
    · simp only [view,mul_one]
      have h1 : (((i:ℝ) +ᵥ atY y x : ℍ)).im = y := by rw [vadd_im,atY_im hy]
      have h2 : (((i:ℝ) +ᵥ atY a x : ℍ)).im = a := by rw [vadd_im,atY_im ha]
      simpa only [h1,h2] using pair_rise hf hg hr hv ((i:ℝ) +ᵥ atY y x)
        ((i:ℝ) +ᵥ atY a x) (by simp [vadd_re,atY,upperHalfPlaneAt_re]) (by rwa [h1,h2])
    · simp only [sum_const,card_range,nsmul_eq_mul,le_refl]
  simpa only [sub_zero,abs_one,mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1) (fun x _ => hb x)

end DM
end
end SignedDelta

/- Adapted from Conjectures.Goldbach.Ogp06ModelSquare.ZGroup009, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
-- Harmonic
noncomputable section
namespace DM
open OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

def osc (n : ℕ) (x : ℝ) := Complex.exp (2*π*Complex.I*n*x)

lemma osc_norm (n : ℕ) (x : ℝ) : ‖osc n x‖ = 1 := by
  simp [osc,Complex.norm_exp]

lemma osc_add (n : ℕ) (x y : ℝ) : osc n (x+y) = osc n x * osc n y := by
  rw [osc,osc,osc,Complex.ofReal_add,mul_add,Complex.exp_add]

lemma osc_nat (n i : ℕ) : osc n i = 1 := by
  have h := Complex.exp_int_mul_two_pi_mul_I (↑(n*i))
  push_cast at h
  rw [osc,Complex.ofReal_natCast,← h]
  congr 1
  ring

lemma shift_term (a : ℕ → ℂ) (z : ℂ) (n : ℕ) (x : ℝ) :
    term a (x+z) n = term a z n * osc n x := by
  unfold term osc
  rw [mul_add,Complex.exp_add]
  ring

lemma osc_int (m n : ℕ) :
    (∫ x in (0:ℝ)..1, osc m x * conj (osc n x)) = if m = n then 1 else 0 := by
  let c := ((m:ℂ)-n)*(2*π*Complex.I)
  have h (x : ℝ) : osc m x * conj (osc n x) = Complex.exp (c*x) := by
    simp only [osc,← Complex.exp_conj,← Complex.exp_add,map_mul,map_natCast,map_ofNat,
      Complex.conj_ofReal,Complex.conj_I]
    unfold c; congr 1; ring
  simp_rw [h]
  split
  next he =>
    have hc : c = 0 := by simp [c,he]
    simp [hc]
  next he =>
    have h0 : (m:ℂ)-n ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast he)
    have hc : c ≠ 0 := mul_ne_zero h0 (mul_ne_zero
      (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
    have hec : Complex.exp c = 1 := by
      simpa only [Int.cast_sub, Int.cast_natCast] using
        Complex.exp_int_mul_two_pi_mul_I ((m:ℤ)-n)
    rw [integral_exp_mul_complex hc]
    simp [hec]

lemma int_sum {f : ℝ → ℂ} {A : ℕ → ℝ} {u : ℕ → ℝ → ℂ}
    (hA : Summable A) (hc : ∀ n, Continuous (u n)) (hb : ∀ n x, ‖u n x‖ ≤ A n)
    (ht : ∀ x, HasSum (fun n => u n x) (f x)) :
    HasSum (fun n => ∫ x in (0:ℝ)..1, u n x) (∫ x in (0:ℝ)..1, f x) :=
  intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ => A n)
    (fun n => (hc n).aestronglyMeasurable) (fun n => Eventually.of_forall fun x _ => hb n x)
    (Eventually.of_forall fun _ _ => hA) intervalIntegrable_const
    (Eventually.of_forall fun x _ => ht x)

variable {a b : ℕ → ℂ} {z w : ℂ}

lemma coeff_int (hb : Summable (term b w)) (n : ℕ) :
    (∫ x in (0:ℝ)..1, osc n x * conj (series b (x+w))) = conj (term b w n) := by
  let u (m : ℕ) (x : ℝ) := osc n x * conj (term b (x+w) m)
  have hc (m : ℕ) : Continuous (u m) := by
    unfold u osc term
    fun_prop
  have hb' (m : ℕ) (x : ℝ) : ‖u m x‖ ≤ ‖term b w m‖ := by
    simp [u,osc_norm,shift_term]
  have hf (x : ℝ) : HasSum (fun m => term b (x+w) m) (series b (x+w)) := by
    refine Summable.hasSum (Summable.of_norm_bounded hb.norm (fun m => ?_))
    simp [shift_term,osc_norm]
  refine HasSum.unique (int_sum hb.norm hc hb' (f := fun x => osc n x * conj (series b (x+w)))
    (fun x => ((hf x).map _ Complex.continuous_conj).mul_left _)) ?_
  refine (hasSum_ite_eq' n (conj (term b w n))).congr_fun fun m => ?_
  have e (x : ℝ) : u m x = conj (term b w m) * (osc n x * conj (osc m x)) := by
    unfold u; rw [shift_term,map_mul]; ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul,osc_int]
  split <;> simp_all only [mul_one,mul_zero]


lemma cross_int (ha : Summable (term a z)) (hb : Summable (term b w))
    {k : ℕ} {C : ℝ} (hg : Moderate k C (series b)) (hw : 0 < w.im) :
    HasSum (fun m => term a z m * conj (term b w m))
      (∫ x in (0:ℝ)..1, series a (x+z) * conj (series b (x+w))) := by
  let g (x : ℝ) := series b (x+w)
  have hi (x : ℝ) : (x+w:ℂ).im = w.im := by simp
  have hgc : Continuous g := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    exact (hg.holo (x+w) (by rwa [hi])).continuousAt.comp (f := fun t : ℝ => t+w)
      (by fun_prop)
  have hgb (x : ℝ) : ‖g x‖ ≤ C/w.im^((k:ℝ)/2) := by
    rw [le_div_iff₀ (by positivity)]
    simpa only [g,hi] using hg.growth (x+w) (by rwa [hi])
  let u (m : ℕ) (x : ℝ) := term a z m * osc m x * conj (g x)
  have hc (m : ℕ) : Continuous (u m) := by unfold u osc; fun_prop
  have hb' (m : ℕ) (x : ℝ) : ‖u m x‖ ≤ ‖term a z m‖ * (C/w.im^((k:ℝ)/2)) := by
    simp only [u,norm_mul,osc_norm,mul_one,RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_left (hgb x) (norm_nonneg _)
  have hf (x : ℝ) : HasSum (fun m => term a (x+z) m) (series a (x+z)) := by
    refine Summable.hasSum (Summable.of_norm_bounded ha.norm (fun m => ?_))
    simp [shift_term,osc_norm]
  refine (int_sum (ha.norm.mul_right _) hc hb'
    (f := fun x => series a (x+z) * conj (series b (x+w)))
    (fun x => ((hf x).mul_right _).congr_fun fun m => by unfold u g; rw [shift_term])).congr_fun
    fun m => ?_
  simp only [u,mul_assoc,intervalIntegral.integral_const_mul]
  rw [← coeff_int hb m]

end DM
end

-- Heat
noncomputable section
namespace DM
open OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

variable {a b : ℕ → ℂ} {n k : ℕ} {y C : ℝ} {v : ℂ}

def Fourier (a : ℕ → ℂ) := ∀ z : ℂ, 0 < z.im → Summable (term a z)

def height (y : ℝ) (v : ℂ) := (y:ℂ)/(1-v)
def lterm (a b : ℕ → ℂ) (q : ℂ) (m : ℕ) :=
  a m * conj (b m) * Complex.exp (-(4*π*(m:ℂ)*q))
def heat (k : ℕ) (a b : ℕ → ℂ) (q : ℂ) :=
  q^k * ∑' m, lterm a b q m
def energy (k : ℕ) (a b : ℕ → ℂ) (v : ℂ) := view k (series a) (series b) v

lemma series_nat (a : ℕ → ℂ) (z : ℂ) (n : ℕ) : series a (n+z) = series a z := by
  have hn := Complex.ofReal_natCast n
  rw [← hn,series,series]
  exact tsum_congr fun m => by rw [shift_term,osc_nat,mul_one]

lemma sweep_eq (n k : ℕ) (a b : ℕ → ℂ) (v : ℂ) (z : ℍ) :
    sweep n (energy k a b v) z = n * pair k (series a) (series b) z v := by
  have h (i : ℕ) : beam ((i:ℝ) +ᵥ z) v = i + beam z v := by
    simp only [beam,UpperHalfPlane.vadd_im,UpperHalfPlane.vadd_re,Complex.ofReal_add,
      Complex.ofReal_natCast]
    ring
  simp only [sweep,energy,view,mul_one,pair,UpperHalfPlane.vadd_im,h,
    UpperHalfPlane.coe_vadd,Complex.ofReal_natCast,series_nat,sum_const,card_range,nsmul_eq_mul]

lemma axis_heat_raw (n k : ℕ) (a b : ℕ → ℂ) (v : ℂ) (hy : 0 < y) :
    axis n (energy k a b v) y =
      n * ((height y v)^k * ∫ x in (0:ℝ)..1,
        series a (x+↑y*Complex.I*slope v) * conj (series b (x+↑y*Complex.I))) := by
  rw [axis,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  change sweep _ _ (atY _ x) = _
  rw [sweep_eq,pair,beam,atY_im hy,atY_coe hy,height,mul_assoc ((↑y/(1-v))^k)]
  rfl

lemma term_lterm (a b : ℕ → ℂ) (y : ℝ) (hv : ‖v‖ < 1) (m : ℕ) :
    term a (↑y*Complex.I*slope v) m * conj (term b (↑y*Complex.I) m) =
      lterm a b (height y v) m := by
  simp only [term,map_mul,map_natCast,Complex.conj_ofReal,map_ofNat,
    ← Complex.exp_conj,Complex.conj_I,lterm]
  rw [mul_mul_mul_comm,← Complex.exp_add]
  congr 2
  unfold slope height
  have he := one_sub_ne hv
  field_simp
  ring_nf
  simp [Complex.I_sq]

lemma heat_sum (ha : Fourier a) (hb : Fourier b) (hg : Moderate k C (series b))
    (hy : 0 < y) (hv : ‖v‖ < 1) :
    HasSum (lterm a b (height y v)) (∫ x in (0:ℝ)..1,
        series a (x+↑y*Complex.I*slope v) * conj (series b (x+↑y*Complex.I))) := by
  have h1 : 0 < (↑y*Complex.I*slope v).im := by
    have h := beam_pos (atY y 0) hv
    rw [beam,atY_im hy,Complex.add_im,Complex.ofReal_im,zero_add] at h
    exact h
  have h2 : 0 < (↑y*Complex.I).im := by simpa using hy
  exact (cross_int (ha _ h1) (hb _ h2) hg h2).congr_fun (fun m => (term_lterm _ _ y hv m).symm)

lemma axis_heat (n : ℕ) (ha : Fourier a) (hb : Fourier b) (hg : Moderate k C (series b))
    (hy : 0 < y) (hv : ‖v‖ < 1) :
    axis n (energy k a b v) y = n * heat k a b (height y v) := by
  rw [axis_heat_raw _ _ _ _ _ hy,heat,(heat_sum ha hb hg hy hv).tsum_eq]

lemma hsumm (ha : Fourier a) (hb : Fourier b) (hg : Moderate k C (series b)) (hy : 0 < y) :
    Summable (lterm a b y) := by
  simpa only [height,sub_zero,div_one] using (heat_sum ha hb hg hy
    (v := 0) (by simp)).summable

end DM
end

-- Holomorphic
noncomputable section
namespace DM
open OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

variable {a b : ℕ → ℂ} {n k : ℕ} {y C r : ℝ} {v : ℂ}

structure Regular (n k : ℕ) (C : ℝ) (a : ℕ → ℂ) : Prop where
  summ : Fourier a
  bound : Moderate k C (series a)
  form : Adapted n k (series a)

lemma height_low (hy : 0 < y) (hv : ‖v‖ < 1) : y/2 ≤ (height y v).re := by
  have h : height y v = (↑(y/2):ℂ)*(1+slope v) := by
    have := one_sub_ne hv
    rw [height,slope,Complex.ofReal_div,Complex.ofReal_ofNat]
    field_simp
    ring
  have h1 : 0 < (slope v).re :=
    lt_of_lt_of_le (by linarith) (slope_low (show 0 < 1-‖v‖ by linarith)
      (show ‖v‖ ≤ 1-(1-‖v‖) by linarith))
  rw [h,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.add_re,Complex.one_re]
  nlinarith

lemma lterm_bd (a b : ℕ → ℂ) {q t : ℂ} (h : t.re ≤ q.re) (m : ℕ) :
    ‖lterm a b q m‖ ≤ ‖lterm a b t m‖ := by
  unfold lterm
  simp only [norm_mul,Complex.norm_exp]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  rw [show (4:ℂ)*π*m = (↑(4*π*m:ℝ):ℂ) by push_cast; rfl]
  simp only [Complex.neg_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]
  exact neg_le_neg (mul_le_mul_of_nonneg_left h (by positivity))

lemma heat_holo (ha : Fourier a) (hb : Fourier b) (hg : Moderate k C (series b))
    (hy : 0 < y) (hr : 0 < r) :
    DifferentiableOn ℂ (fun v => heat k a b (height y v)) (Metric.ball 0 (1-r)) := by
  have hv (v : ℂ) (h : v ∈ Metric.ball (0:ℂ) (1-r)) : ‖v‖ < 1 := by
    rw [Metric.mem_ball,dist_zero_right] at h
    linarith
  have hc : DifferentiableOn ℂ (height y) (Metric.ball 0 (1-r)) := by
    intro v h
    have := one_sub_ne (hv v h)
    apply DifferentiableAt.differentiableWithinAt
    unfold height
    fun_prop
  refine (hc.pow k).mul (Complex.differentiableOn_tsum_of_summable_norm
    (F := fun m v => lterm a b (height y v) m) (hsumm ha hb hg (half_pos hy)).norm ?_
      Metric.isOpen_ball ?_)
  · intro i
    unfold lterm
    fun_prop
  · intro i v h
    exact lterm_bd a b (by rw [Complex.ofReal_re]; exact height_low hy (hv v h)) i


variable [NeZero n] (ha : Regular n k C a) (hb : Regular n k C b)
include ha hb

lemma limit_energy (hv : ‖v‖ < 1) :
    Tendsto (axis n (energy k a b v)) (𝓝[>] (0:ℝ)) (𝓝 (avg n (energy k a b v))) := by
  have hr : 0 < 1-‖v‖ := by linarith
  have hv' : ‖v‖ ≤ 1-(1-‖v‖) := by linarith
  exact (pair_frame ha.bound hb.bound ha.form hb.form hr hv').limit
    (pair_smooth ha.bound hb.bound ha.form hb.form hr hv')

lemma rate_energy {A : ℝ} (hr : 0 < r) (hv : ‖v‖ ≤ 1-r) (hA : 2 ≤ A)
    (hc : diskCost k C r ≤ A) (hd : n*riseCost k C r ≤ A) (hn : (n:ℝ) ≤ A)
    (hy : 0 < y) (hu : y ≤ radius A) :
    ‖n * heat k a b (height y v) - avg n (energy k a b v)‖ ≤ expense/A := by
  rw [← axis_heat n ha.summ hb.summ hb.bound hy (show ‖v‖ < 1 by linarith)]
  exact (pair_frame ha.bound hb.bound ha.form hb.form hr hv).rate
    (pair_smooth ha.bound hb.bound ha.form hb.form hr hv) hA hc hd hn hy hu

lemma avg_holo (hr : 0 < r) : AnalyticOnNhd ℂ (fun v => avg n (energy k a b v))
    (Metric.ball 0 (1-r)) := by
  have h : TendstoUniformlyOn (fun y v => n * heat k a b (height y v))
      (fun v => avg n (energy k a b v)) (𝓝[>] (0:ℝ)) (Metric.ball 0 (1-r)) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
    obtain ⟨A,hA,hc,hd,hn,hu⟩ := parameter n (diskCost k C r) (n*riseCost k C r) he
    filter_upwards [Ioc_mem_nhdsGT (radius_pos (show 0 < A by linarith))] with t ht v hv
    rw [dist_comm,dist_eq_norm]
    rw [Metric.mem_ball,dist_zero_right] at hv
    exact (rate_energy ha hb hr hv.le hA hc hd hn ht.1 ht.2).trans_lt hu
  apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
  apply h.tendstoLocallyUniformlyOn.differentiableOn _ Metric.isOpen_ball
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (heat_holo ha.summ hb.summ hb.bound ht hr).const_mul (n:ℂ)

end DM
end

-- Average
noncomputable section
namespace DM
open OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

variable {a b : ℕ → ℂ} {n k : ℕ} [NeZero n] {y C r : ℝ} {v : ℂ}

def heat0 (k : ℕ) (a b : ℕ → ℂ) (t : ℝ) := heat k a b t
def main (k : ℕ) (a b : ℕ → ℂ) := limUnder (𝓝[>] (0:ℝ)) (heat0 k a b)

lemma scale_tends {u : ℝ} (hu : 0 < u) :
    Tendsto (fun t => t/u) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have h : Tendsto (fun t => t/u) (𝓝[>] (0:ℝ)) (𝓝 (0/u)) :=
      tendsto_nhdsWithin_of_tendsto_nhds ((continuousAt_id (x := (0:ℝ))).tendsto.div_const u)
    rwa [zero_div] at h
  · filter_upwards [self_mem_nhdsWithin] with t ht using div_pos ht hu

variable (ha : Regular n k C a) (hb : Regular n k C b)
include ha hb

omit [NeZero n] in
lemma axis_real (hy : 0 < y) :
    axis n (energy k a b 0) y = n * heat0 k a b y := by
  simpa only [height,sub_zero,div_one,heat0] using
    axis_heat n ha.summ hb.summ hb.bound hy (v := 0) (by simp)

lemma heat_limit : Tendsto (heat0 k a b) (𝓝[>] (0:ℝ)) (𝓝 (main k a b)) := by
  have h := (limit_energy ha hb (v := 0) (by simp)).div_const (n:ℂ)
  have h' : Tendsto (heat0 k a b) (𝓝[>] (0:ℝ)) (𝓝 (avg n (energy k a b 0)/n)) := by
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [axis_real ha hb ht,mul_div_cancel_left₀ _ (by exact_mod_cast NeZero.ne n)]
  rwa [main,h'.limUnder_eq]

lemma avg_real {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    avg n (energy k a b t) = n * main k a b := by
  have hv : ‖(t:ℂ)‖ < 1 := by rwa [Complex.norm_real,Real.norm_of_nonneg ht.le]
  have h := ((heat_limit ha hb).comp (scale_tends (sub_pos.mpr hu))).const_mul (n:ℂ)
  apply tendsto_nhds_unique (limit_energy ha hb hv)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [axis_heat n ha.summ hb.summ hb.bound hy hv,Function.comp_apply,heat0,
    Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one,height]

lemma avg_heat (hv : ‖v‖ < 1) :
    avg n (energy k a b v) = n * main k a b := by
  let r := (1-‖v‖)/2
  have hr : 0 < r := by unfold r; linarith
  have h1 : r < 1 := by unfold r; linarith [norm_nonneg v]
  have h2 : v ∈ Metric.ball (0:ℂ) (1-r) := by
    rw [Metric.mem_ball,dist_zero_right]; unfold r; linarith
  have h3 : (0:ℂ) ∈ Metric.ball (0:ℂ) (1-r) := Metric.mem_ball_self (sub_pos.mpr h1)
  have hc : Tendsto Complex.ofReal (𝓝[>] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [Complex.ofReal_zero] using (Complex.continuous_ofReal.continuousWithinAt
        (x := (0:ℝ)) (s := Set.Ioi 0)).tendsto
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (show (t:ℂ) ≠ 0 from Complex.ofReal_ne_zero.mpr (ne_of_gt ht))
  refine (avg_holo ha hb hr).eqOn_of_preconnected_of_frequently_eq
    (g := fun _ => n * main k a b) analyticOnNhd_const (convex_ball _ _).isPreconnected
    h3 (hc.frequently (Eventually.frequently ?_)) h2
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
  exact avg_real ha hb ht.1 ht.2

lemma heat_rate {A : ℝ} (hr : 0 < r) (hv : ‖v‖ ≤ 1-r) (hA : 2 ≤ A)
    (hc : diskCost k C r ≤ A) (hd : n*riseCost k C r ≤ A) (hn : (n:ℝ) ≤ A)
    (hy : 0 < y) (hu : y ≤ radius A) :
    ‖heat k a b (height y v) - main k a b‖ ≤ expense/A := by
  have h := rate_energy ha hb hr hv hA hc hd hn hy hu
  rw [avg_heat ha hb (by linarith : ‖v‖ < 1),← mul_sub,norm_mul,Complex.norm_natCast] at h
  exact (le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n) : 1 ≤ (n:ℝ))).trans h

end DM
end

-- Projection
noncomputable section
namespace DM
open OGP Finset MeasureTheory Filter ZMod
open scoped Real Topology ComplexConjugate UpperHalfPlane

variable {q k : ℕ} [NeZero q] {a : ℕ → ℂ} {ψ : DirichletCharacter ℂ q}
  {C : ℝ}

def freq (q m j : ℕ) := (m:ℝ)*j/q

lemma osc_freq (m n : ℕ) (j : ZMod q) :
    osc n (freq q m j.val) = stdAddChar (j*(m:ZMod q)*(n:ZMod q)) := by
  have e := stdAddChar_coe (N := q) ((j.val:ℤ)*m*n)
  push_cast at e
  rw [natCast_zmod_val] at e
  rw [e,osc,freq]
  push_cast
  congr 1
  ring

def spectral (ψ : DirichletCharacter ℂ q) (j : ZMod q) := (q:ℂ)⁻¹ * 𝓕 (⇑ψ) j

lemma spectral_eq (ψ : DirichletCharacter ℂ q) (m n : ℕ) :
    ∑ j : ZMod q, spectral ψ j * osc n (freq q m j.val) = ψ m * ψ n := by
  have h := congrFun ((𝓕 : (ZMod q → ℂ) ≃ₗ[ℂ] _).symm_apply_apply (⇑ψ)) ((m:ZMod q)*n)
  rw [invDFT_apply,map_mul] at h
  simp only [smul_eq_mul,mul_sum] at h
  refine Eq.trans (sum_congr rfl (fun j _ => ?_)) h
  rw [spectral,osc_freq,mul_assoc j]
  ring

lemma spectral_le (ψ : DirichletCharacter ℂ q) (j : ZMod q) : ‖spectral ψ j‖ ≤ 1 := by
  rw [spectral,norm_mul,norm_inv,Complex.norm_natCast,dft_apply]
  have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  rw [inv_mul_le_iff₀ hq,mul_one]
  refine le_trans (norm_sum_le _ _) (le_trans (b := ∑ _i : ZMod q, (1:ℝ))
    (sum_le_sum (fun i _ => ?_)) ?_)
  · rw [norm_smul,stdAddChar_apply,Circle.norm_coe,one_mul]
    exact ψ.norm_le_one _
  · simp

def twist (a : ℕ → ℂ) (ψ : DirichletCharacter ℂ q) (m : ℕ) := a m * ψ m

omit [NeZero q] in
lemma Fourier.twist (ha : Fourier a) (ψ : DirichletCharacter ℂ q) :
    Fourier (DM.twist a ψ) := by
  intro z hz
  refine Summable.of_norm_bounded (ha z hz).norm fun m => ?_
  unfold term DM.twist
  rw [mul_right_comm (a m),norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (ψ.norm_le_one _)

lemma twist_id (ha : Fourier a) (ψ : DirichletCharacter ℂ q) (m : ℕ) {z : ℂ}
    (hz : 0 < z.im) :
    ∑ j : ZMod q, spectral ψ j * series a (freq q m j.val + z) =
    ψ m * series (twist a ψ) z := by
  have h (j : ZMod q) : HasSum (fun n => spectral ψ j * term a (freq q m j.val + z) n)
      (spectral ψ j * series a (freq q m j.val + z)) :=
    (ha _ (by simpa using hz)).hasSum.mul_left _
  refine (hasSum_sum (s := univ) (fun i _ => h i)).unique ?_
  refine (((ha.twist ψ) z hz).hasSum.mul_left _).congr_fun fun n => ?_
  rw [← show (∑ j : ZMod q, spectral ψ j * osc n (freq q m j.val)) * term a z n =
      ∑ j : ZMod q, spectral ψ j * term a (freq q m j.val + z) n from by
        rw [sum_mul]
        exact sum_congr rfl fun j _ => by rw [shift_term]; ring, spectral_eq]
  unfold term twist
  ring

lemma twist_eq (ha : Fourier a) (ψ : DirichletCharacter ℂ q) {z : ℂ} (hz : 0 < z.im) :
    series (twist a ψ) z =
    ∑ j : ZMod q, spectral ψ j * series a (freq q 1 j.val + z) := by
  rw [twist_id ha ψ _ hz,Nat.cast_one,map_one,one_mul]


lemma Moderate.shift {F : ℂ → ℂ} (h : Moderate k C F) {z : ℂ} (hz : 0 < z.im) (x : ℝ) :
    DifferentiableAt ℂ (fun w : ℂ => F (x+w)) z := by
  exact DifferentiableAt.comp (f := fun w : ℂ => x+w) z
    (h.holo (x+z) (by simpa using hz)) (by fun_prop)

lemma Moderate.twist (h : Moderate k C (series a)) (ha : Fourier a)
    (ψ : DirichletCharacter ℂ q) : Moderate k (q*C) (series (twist a ψ)) := by
  have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  refine ⟨mul_pos hq h.pos,fun z hz => ?_,fun z hz => ?_⟩
  · have he : series (DM.twist a ψ) =ᶠ[𝓝 z] fun w =>
        ∑ j : ZMod q, spectral ψ j * series a (freq q 1 j.val + w) := by
      filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz)]
        with w hw using twist_eq ha ψ hw
    refine DifferentiableAt.congr_of_eventuallyEq ?_ he
    refine DifferentiableAt.fun_sum fun j _ => ?_
    exact (h.shift hz (freq q 1 j.val)).const_mul (spectral ψ j)
  · rw [twist_eq ha ψ hz]
    refine le_trans (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)) ?_
    rw [sum_mul]
    refine le_trans (sum_le_sum (g := fun _ => C) (fun j _ => ?_)) (by simp)
    rw [norm_mul,mul_assoc]
    refine le_trans (mul_le_of_le_one_left (by positivity) (spectral_le ψ j)) ?_
    simpa using h.growth (freq q 1 j.val + z) (by simpa using hz)

end DM
end
end SignedDelta

/- Adapted from Conjectures.Goldbach.Ogp06ModelSquare.ZGroup010, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
-- Shift
noncomputable section
namespace DM
open OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

def Rule (n k : ℕ) (μ : ℤ → ℂ) (F : ℂ → ℂ) : Prop :=
  ∀ u v w d : ℤ, u*d-v*w=1 → (n:ℤ) ∣ w → ∀ z : ℂ, 0 < z.im →
    F ((u*z+v)/(w*z+d)) = μ d * (w*z+d)^k * F z

def neb {N : ℕ} (χ : DirichletCharacter ℂ N) (d : ℤ) := χ (d:ZMod N)

variable {N q k : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ}
  {u v w d r D : ℤ} {z : ℂ}

lemma form_rule (f : Form N k χ a) : Rule N k (neb χ) (series a) := f.modular

lemma raw_ne (he : u*d-v*w = 1) (hz : 0 < z.im) : (w:ℂ)*z + d ≠ 0 := by
  let g : SL := ⟨!![u,v;w,d],by simp [Matrix.det_fin_two,he]⟩
  have h := UpperHalfPlane.denom_ne_zero g (⟨z,hz⟩ : ℍ)
  rw [ModularGroup.denom_apply] at h
  exact h

lemma raw_pos (he : u*d-v*w = 1) (hz : 0 < z.im) :
    0 < (((u:ℂ)*z+v)/(w*z+d)).im := by
  let g : SL := ⟨!![u,v;w,d],by simp [Matrix.det_fin_two,he]⟩
  have h := (g • (⟨z,hz⟩ : ℍ) : ℍ).im_pos
  rw [← UpperHalfPlane.coe_im,image_eq,ModularGroup.denom_apply] at h
  exact h

lemma mult_residue (he : u*d-v*w = 1) (hw : (q:ℤ) ∣ w)
    {m : ℕ} (hm : (m:ZMod q) = (d:ZMod q)^2) : (q:ℤ) ∣ d-u*m := by
  have he' := congrArg (Int.cast (R := ZMod q)) he
  push_cast at he'
  rw [(ZMod.intCast_zmod_eq_zero_iff_dvd w q).mpr hw,mul_zero,sub_zero] at he'
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,Int.cast_natCast,
    hm,sq,← mul_assoc,he',one_mul,sub_self]

lemma shifted_action [NeZero q] (f : Form N k χ a)
    (he : u*d-v*w = 1) (hw : w = (q:ℤ)^2*D) (hd : (N:ℤ) ∣ D)
    {m : ℕ} (hr : d-u*m = q*r) (j : ℕ) (hz : 0 < z.im) :
    series a (freq q 1 j + ((u:ℂ)*z+v)/(w*z+d)) =
      neb χ d * (w*z+d)^k * series a (freq q m j + z) := by
  let U := u + j*(q:ℤ)*D
  let V := v + j*r - (j:ℤ)^2*D*m
  let E := d - (q:ℤ)*D*m*j
  have hdet : U*E - V*w = 1 := by
    unfold U E V
    rw [hw] at he ⊢
    linear_combination he + (j:ℤ)*q*D*hr
  have hwN : (N:ℤ) ∣ w := hw.symm ▸ dvd_mul_of_dvd_right hd _
  have hch : neb χ E = neb χ d := by
    unfold neb
    rw [(ZMod.intCast_eq_intCast_iff_dvd_sub E d N).mpr
      (by rw [show d-E = (q:ℤ)*D*m*j by unfold E;ring]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _)]
  have hq : (q:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hw' : (w:ℂ) = (q:ℂ)^2*D := by exact_mod_cast hw
  have hr' : (d:ℂ)-u*m = q*r := by exact_mod_cast hr
  have he1 : (w:ℂ)*(freq q m j + z)+E = (w:ℂ)*z+d := by
    rw [hw']
    unfold E freq
    push_cast
    field_simp
    ring
  have he2 : (U:ℂ)*(freq q m j+z)+V =
      (freq q 1 j:ℂ)*((w:ℂ)*z+d) + ((u:ℂ)*z+v) := by
    rw [hw']
    unfold U V freq
    push_cast
    field_simp
    linear_combination -(j:ℂ)*hr'
  have h := form_rule f _ _ _ _ hdet hwN (freq q m j + z) (by simpa using hz)
  rw [hch,he1,he2,add_div,mul_div_cancel_right₀ _ (raw_ne he hz)] at h
  exact h


def twistNeb (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ q) (d : ℤ) :=
  neb χ d * neb ψ d ^ 2

lemma twist_rule [NeZero q] (f : Form N k χ a) (ψ : DirichletCharacter ℂ q) :
    Rule (N*q^2) k (twistNeb χ ψ) (series (twist a ψ)) := by
  intro u v w d he hw z hz
  obtain ⟨c,hc⟩ := hw
  let D := (N:ℤ)*c
  have hw' : w = (q:ℤ)^2*D := by rw [hc]; unfold D; push_cast; ring
  let m := ((d:ZMod q)^2).val
  have hm : (m:ZMod q) = (d:ZMod q)^2 := ZMod.natCast_zmod_val _
  obtain ⟨r,hr⟩ := mult_residue he (by rw [hw']; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _) hm
  rw [twist_eq f.summ ψ (raw_pos he hz),twistNeb]
  have h : neb ψ d ^ 2 = ψ m := by rw [hm,map_pow]; rfl
  rw [h,show neb χ d * ψ m * ((w:ℂ)*z+d)^k * series (twist a ψ) z =
    neb χ d * ((w:ℂ)*z+d)^k * (ψ m * series (twist a ψ) z) by ring,
    ← twist_id f.summ ψ m hz,mul_sum]
  exact sum_congr rfl fun j _ => by
    rw [shifted_action f he hw' (dvd_mul_right _ _) hr j.val hz]
    ring

end DM
end

-- Proper
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

variable {N q n k : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ q}
  {a : ℕ → ℂ} {C : ℝ} {F : ℂ → ℂ} {μ : ℤ → ℂ}

lemma weaken {u v : ℤ} (hd : N ∣ n) (h : (u:ZMod n) = (v:ZMod n)) :
    (u:ZMod N) = (v:ZMod N) := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h ⊢
  exact dvd_trans (by exact_mod_cast hd) h

lemma lower_zero (g : SL) (h : label n g = 1) : (n:ℤ) ∣ g 1 0 ∧ (g 1 1:ZMod n) = 1 := by
  have he : reduce n g = 1 := congrArg Subtype.val h
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,← reduce_apply,← reduce_apply,he]
  simp

lemma Rule.adapted (h : Rule N k μ F) (hd : N ∣ n)
    (hμ : ∀ d : ℤ, (d:ZMod N) = 1 → μ d = 1) : Adapted n k F := by
  intro g hg z
  obtain ⟨hw,h1⟩ := lower_zero g hg
  have he := g.property
  rw [Matrix.det_fin_two] at he
  have h2 : (g 1 1:ZMod N) = 1 := by
    simpa using weaken (v := 1) hd (by simpa using h1 : (g 1 1:ZMod n) = (↑(1:ℤ):ZMod n))
  rw [image_eq,top,ModularGroup.denom_apply,h _ _ _ _ he (dvd_trans
    (by exact_mod_cast hd : (N:ℤ) ∣ (n:ℤ)) hw) _ z.im_pos,hμ _ h2,one_mul]

lemma neb_one (χ : DirichletCharacter ℂ N) (d : ℤ) (hd : (d:ZMod N) = 1) :
    neb χ d = 1 := by rw [neb,hd,map_one]

lemma twistNeb_one (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ q)
    (d : ℤ) (hd : (d:ZMod (N*q^2)) = 1) : twistNeb χ ψ d = 1 := by
  have hd' : (d:ZMod (N*q^2)) = (↑(1:ℤ):ZMod (N*q^2)) := by simpa using hd
  have h1 : (d:ZMod N) = 1 := by simpa using weaken (dvd_mul_right _ _) hd'
  have h2 : (d:ZMod q) = 1 := by
    simpa using weaken (dvd_mul_of_dvd_right (dvd_pow_self q (by decide : 2 ≠ 0)) N) hd'
  simp [twistNeb,neb_one _ _ h1,neb_one _ _ h2]

lemma form_regular (f : Form N k χ a) (h : Moderate k C (series a)) (hd : N ∣ n) :
    Regular n k C a :=
  ⟨f.summ,h,(form_rule f).adapted hd (neb_one _)⟩

lemma twist_regular [NeZero q] (f : Form N k χ a) (h : Moderate k C (series a))
    (ψ : DirichletCharacter ℂ q) (hd : N*q^2 ∣ n) : Regular n k (q*C) (twist a ψ) :=
  ⟨Fourier.twist f.summ ψ,h.twist f.summ ψ,(twist_rule f ψ).adapted hd (twistNeb_one _ _)⟩

lemma form_bound (f : Form N k χ a) : ∃ C : ℝ, Moderate k C (series a) := by
  obtain ⟨C,hC,h⟩ := f.bound
  refine ⟨C,hC,fun z hz => ?_,h⟩
  exact f.wave.diff_series.differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz)

lemma Regular.mono (h : Regular n k C a) {B : ℝ} (hc : C ≤ B) : Regular n k B a :=
  ⟨h.summ,h.bound.mono hc,h.form⟩

lemma both [NeZero q] (f : Form N k χ a) (h : Moderate k C (series a)) (hd : N*q^2 ∣ n) :
    Regular n k (q*C) a :=
  form_regular f (h.mono (le_mul_of_one_le_left h.pos.le
    (show 1 ≤ (q:ℝ) by exact_mod_cast NeZero.pos q))) (dvd_trans (dvd_mul_right _ _) hd)

end DM
end

-- Dot
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

abbrev dotView (k : ℕ) (F G : ℂ → ℂ) := view k F G 0
def dot (n k : ℕ) (F G : ℂ → ℂ) := avg n (dotView k F G)

structure Nice (n k : ℕ) (F : ℂ → ℂ) : Prop where
  hol : ∃ C : ℝ, Moderate k C F
  action : Adapted n k F

variable {n k : ℕ} {C : ℝ} {F G U V : ℂ → ℂ} {a b : ℕ → ℂ} {c : ℂ}

lemma Regular.nice (h : Regular n k C a) : Nice n k (series a) :=
  ⟨⟨_,h.bound⟩,h.form⟩

lemma dot_def (k : ℕ) (F G : ℂ → ℂ) (z : ℍ) (w : ℂ) :
    dotView k F G z w = (z.im:ℂ)^k * F z * conj (G z) := by
  rw [dotView,view,zero_mul,pair_zero]

lemma Nice.scale (h : Nice n k F) (c : ℂ) : Nice n k (fun z => c * F z) := by
  obtain ⟨⟨C,h⟩,g⟩ := h
  refine ⟨⟨(1+‖c‖)*C,mul_pos (by positivity) h.pos,
    fun z hz => (h.holo z hz).const_mul c,fun z hz => ?_⟩,fun u hu z => ?_⟩
  · rw [norm_mul,mul_assoc]
    exact mul_le_mul (by linarith) (h.growth z hz) (by have := hz; positivity) (by positivity)
  · rw [g u hu]; ring

lemma common (hF : Nice n k F) (hG : Nice n k G)
    (hU : Nice n k U) (hV : Nice n k V) :
    ∃ B D, Frame n B (dotView k F G) ∧ Frame n B (dotView k U V) ∧
      Smooth n D (dotView k F G) ∧ Smooth n D (dotView k U V) := by
  obtain ⟨a,ha⟩ := hF.hol
  obtain ⟨b,hb⟩ := hG.hol
  obtain ⟨u,hu⟩ := hU.hol
  obtain ⟨v,hv⟩ := hV.hol
  let C := max (max a b) (max u v)
  have ha' := ha.mono (show a ≤ C by unfold C; exact le_max_of_le_left (le_max_left _ _))
  have hb' := hb.mono (show b ≤ C by unfold C; exact le_max_of_le_left (le_max_right _ _))
  have hu' := hu.mono (show u ≤ C by unfold C; exact le_max_of_le_right (le_max_left _ _))
  have hv' := hv.mono (show v ≤ C by unfold C; exact le_max_of_le_right (le_max_right _ _))
  have he : ‖(0:ℂ)‖ ≤ 1-(1:ℝ) := by simp
  exact ⟨_,_,pair_frame ha' hb' hF.action hG.action one_pos he,
    pair_frame hu' hv' hU.action hV.action one_pos he,
    pair_smooth ha' hb' hF.action hG.action one_pos he,
    pair_smooth hu' hv' hU.action hV.action one_pos he⟩

variable [NeZero n]

lemma dot_limit (hF : Nice n k F) (hG : Nice n k G) :
    Tendsto (axis n (dotView k F G)) (𝓝[>] (0:ℝ)) (𝓝 (dot n k F G)) := by
  obtain ⟨_,_,h,_,g,_⟩ := common hF hG hF hG
  exact h.limit g

lemma dot_scale (hF : Nice n k F) (hG : Nice n k G) (c : ℂ) :
    dot n k (fun z => c * F z) G = c * dot n k F G := by
  apply tendsto_nhds_unique (dot_limit (hF.scale c) hG)
  refine ((dot_limit hF hG).const_mul c).congr' (Eventually.of_forall fun y => ?_)
  rw [axis,axis,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [sweep,mul_sum]
  exact sum_congr rfl fun i _ => by rw [dot_def,dot_def]; ring

lemma dot_move (hF : Nice n k F) (hG : Nice n k G)
    (hU : Nice n k U) (hV : Nice n k V) (g : SL) (c : ℂ)
    (he : ∀ z : ℍ, dotView k F G (g • z) 1 = c * dotView k U V z 1) :
    dot n k F G = c * dot n k U V := by
  rw [← dot_scale hU hV]
  obtain ⟨_,_,h,h',d,d'⟩ := common hF hG (hU.scale c) hV
  have hp : pull (dotView k F G) g = dotView k (fun z => c * U z) V := by
    funext z w
    have e := he z
    rw [dot_def,dot_def] at e
    rw [pull,dot_def,dot_def,e]
    ring
  have hL := h.link g
  rw [hp] at hL
  exact (hL.avg_eq h' h d' d).symm

lemma dot_main (ha : Regular n k C a) (hb : Regular n k C b) :
    dot n k (series a) (series b) = (n:ℂ) * main k a b :=
  avg_heat ha hb (by simp : ‖(0:ℂ)‖ < 1)


omit [NeZero n] in
lemma dot_symm (g : SL) (z : ℍ) {c d : ℂ}
    (hf : F (g • z : ℍ) = c * (denom g z)^k * U z)
    (hg : G (g • z : ℍ) = d * (denom g z)^k * V z) :
    dotView k F G (g • z) 1 = (c * conj d) * dotView k U V z 1 := by
  have he : (((g • z : ℍ).im:ℂ)) * denom g z * conj (denom g z) = z.im := by
    rw [mul_assoc,Complex.mul_conj,ModularGroup.im_smul_eq_div_normSq,Complex.ofReal_div]
    exact div_mul_cancel₀ _ (by
      rw [Complex.normSq_eq_norm_sq]
      exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr (denom_ne_zero g z)))
  rw [dot_def,dot_def,hf,hg,map_mul,map_mul,map_pow,← he,mul_pow,mul_pow]
  ring

omit [NeZero n] in
lemma Rule.apply {μ : ℤ → ℂ} (h : Rule n k μ F) (g : SL)
    (hw : (n:ℤ) ∣ g 1 0) (z : ℍ) :
    F (g • z : ℍ) = μ (g 1 1) * (denom g z)^k * F z := by
  have he := g.property
  rw [Matrix.det_fin_two] at he
  rw [image_eq,top,ModularGroup.denom_apply]
  exact h _ _ _ _ he hw _ z.im_pos

end DM
end

-- Diamond
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

variable {q n N k : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}

lemma diamond [NeZero n] (hd : q ∣ n) (x : (ZMod q)ˣ) :
    ∃ g : SL, (n:ℤ) ∣ g 1 0 ∧ (g 1 1 : ZMod q) = x.val := by
  obtain ⟨y,hy⟩ := ZMod.unitsMap_surjective hd x
  let u := ((y⁻¹).val.val:ℤ)
  let d := (y.val.val:ℤ)
  have hd' : (d:ZMod n) = y.val := by simp [d]
  have hu' : (u:ZMod n) = (y⁻¹).val := by simp [u]
  have hz : (n:ℤ) ∣ u*d-1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,Int.cast_one,hd',hu',
      Units.inv_mul,sub_self]
  obtain ⟨v,hv⟩ := hz
  have h : u*d-v*n=1 := by linear_combination hv
  let g : SL := ⟨!![u,v;n,d],by simp [Matrix.det_fin_two,h]⟩
  refine ⟨g,dvd_refl _,?_⟩
  change (d:ZMod q) = _
  rw [← hy,ZMod.unitsMap_def,Units.coe_map,← hd']
  exact (map_intCast (ZMod.castHom hd (ZMod q)) d).symm

lemma conj_norm {c : ℂ} (h : ‖c‖ = 1) : c * conj c = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h,one_pow,Complex.ofReal_one]

lemma diamond_zero [NeZero q] (f : Form N k χ a) (ψ : DirichletCharacter ℂ q)
    (hψ : ψ^2 ≠ 1) : main k a (twist a ψ) = 0 := by
  let n := N*q^2
  have : NeZero n := ⟨(mul_pos f.level (pow_pos (NeZero.pos q) 2)).ne'⟩
  have hn : q ∣ n := dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _
  obtain ⟨C,hC⟩ := form_bound f
  have ha := both f hC (n := n) (q := q) dvd_rfl
  have hb := twist_regular f hC ψ (n := n) dvd_rfl
  by_contra ne
  apply hψ
  refine MulChar.ext fun x => ?_
  obtain ⟨g,hw,hx⟩ := diamond hn x
  have hg : (N:ℤ) ∣ g 1 0 := dvd_trans (by exact_mod_cast (dvd_mul_right N (q^2))) hw
  have e := dot_move ha.nice hb.nice ha.nice hb.nice g _ (fun z =>
    dot_symm g z ((form_rule f).apply g hg z) ((twist_rule f ψ).apply g hw z))
  rw [dot_main ha hb] at e
  have ht : (n:ℂ)*main k a (twist a ψ) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast NeZero.ne n) ne
  have hd : ‖neb χ (g 1 1)‖ = 1 := by
    have hd := g.property
    rw [Matrix.det_fin_two] at hd
    exact char_unit χ hd hg
  rw [twistNeb,map_mul,← mul_assoc (neb χ (g 1 1)),conj_norm hd,one_mul] at e
  have h1 := (mul_right_cancel₀ ht ((one_mul _).trans e)).symm
  rw [neb,hx] at h1
  have he := congrArg (conj : ℂ → ℂ) h1
  rw [starRingEnd_self_apply,map_one] at he
  rw [MulChar.pow_apply_coe,MulChar.one_apply_coe]
  exact he

end DM
end

-- Dilation
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

def thin (p : ℕ) (a : ℕ → ℂ) (m : ℕ) := a (p*m)
def stretch (p : ℕ) (a : ℕ → ℂ) (m : ℕ) := if p ∣ m then a (m/p) else 0

def raise (p : ℕ) (F : ℂ → ℂ) (z : ℂ) := F (p*z)
def lower (p : ℕ) (F : ℂ → ℂ) (z : ℂ) := F (z/p)

variable {p : ℕ} [NeZero p] {a : ℕ → ℂ} {z : ℂ}

lemma dil_pos (p : ℕ) [NeZero p] (hz : 0 < z.im) : 0 < ((p:ℂ)*z).im := by
  simp only [Complex.mul_im,Complex.natCast_im,Complex.natCast_re,zero_mul,add_zero]
  exact mul_pos (by exact_mod_cast NeZero.pos p) hz

lemma shr_pos (p : ℕ) [NeZero p] (hz : 0 < z.im) : 0 < (z/p).im := by
  rw [div_eq_mul_inv,mul_comm,← Complex.ofReal_natCast,← Complex.ofReal_inv,
    Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero]
  exact mul_pos (inv_pos.mpr (by exact_mod_cast NeZero.pos p)) hz

lemma stretch_eq (p : ℕ) [NeZero p] (a : ℕ → ℂ) (m : ℕ) : stretch p a (p*m) = a m := by
  simp [stretch,Nat.mul_div_cancel_left _ (NeZero.pos p)]

lemma Fourier.thin (ha : Fourier a) (p : ℕ) [NeZero p] : Fourier (DM.thin p a) := by
  intro z hz
  have h := (ha _ (shr_pos p hz)).comp_injective (mul_right_injective₀ (NeZero.ne p))
  refine h.congr fun m => ?_
  simp only [Function.comp_apply,term,DM.thin,Nat.cast_mul]
  congr 2
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  field_simp

lemma stretch_sum (ha : Fourier a) (p : ℕ) [NeZero p] (hz : 0 < z.im) :
    HasSum (term (stretch p a) z) (raise p (series a) z) := by
  refine (Function.Injective.hasSum_iff (mul_right_injective₀ (NeZero.ne p)) ?_).mp ?_
  · intro m hm
    have h : ¬p ∣ m := fun ⟨i,hi⟩ => hm ⟨i,hi.symm⟩
    simp [term,stretch,h]
  · refine (ha _ (dil_pos p hz)).hasSum.congr_fun fun m => ?_
    simp only [Function.comp_apply,term,stretch_eq,Nat.cast_mul]
    congr 2
    ring

lemma Fourier.stretch (ha : Fourier a) (p : ℕ) [NeZero p] : Fourier (DM.stretch p a) :=
  fun _ hz => (stretch_sum ha p hz).summable

lemma sum_osc (p : ℕ) [NeZero p] (m : ℕ) :
    ∑ j : ZMod p, osc m (freq p 1 j.val) = if p ∣ m then (p:ℂ) else 0 := by
  simp only [osc_freq,Nat.cast_one,mul_one]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p),
    ZMod.card]
  simp only [ZMod.natCast_eq_zero_iff,apply_ite (Nat.cast : ℕ → ℂ),Nat.cast_zero]

lemma trace_thin (ha : Fourier a) (p : ℕ) [NeZero p] (hz : 0 < z.im) :
    ∑ j : ZMod p, lower p (series a) (j.val+z) = p * series (thin p a) z := by
  have h (j : ZMod p) : HasSum (term a ((j.val+z)/p)) (lower p (series a) (j.val+z)) :=
    (ha _ (shr_pos p (by simpa only [Complex.add_im,Complex.natCast_im,zero_add] using hz))).hasSum
  let A (m : ℕ) := ∑ j : ZMod p, term a ((j.val+z)/p) m
  have hs : HasSum A (∑ j : ZMod p, lower p (series a) (j.val+z)) :=
    hasSum_sum fun j _ => h j
  have e (m : ℕ) : A m = term a (z/p) m * (if p ∣ m then (p:ℂ) else 0) := by
    rw [← sum_osc,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [show ((j.val:ℂ)+z)/p = freq p 1 j.val + z/p by
      rw [add_div,freq,Nat.cast_one,one_mul,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast],shift_term]
  refine hs.unique ((Function.Injective.hasSum_iff (mul_right_injective₀ (NeZero.ne p)) ?_).mp ?_)
  · intro m hm
    rw [e,ite_eq_right (fun ⟨i,hi⟩ => hm ⟨i,hi.symm⟩),mul_zero]
  · refine (((ha.thin p) z hz).hasSum.mul_left _).congr_fun fun m => ?_
    rw [Function.comp_apply,e,ite_eq_left (dvd_mul_right _ _),mul_comm]
    simp only [term,thin,Nat.cast_mul]
    have hp : (p:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
    congr 3
    field_simp

end DM
end

-- Level
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

variable {p n N k : ℕ} {χ : DirichletCharacter ℂ N} {a b : ℕ → ℂ}
  {F : ℂ → ℂ} {C : ℝ}

lemma Moderate.dilate (h : Moderate k C F) {r : ℝ} (hr : 0 < r) :
    Moderate k (C/r^((k:ℝ)/2)) (fun z => F (r*z)) := by
  have he (z : ℂ) : ((r:ℂ)*z).im = r*z.im := by simp
  refine ⟨div_pos h.pos (by positivity),fun z hz => ?_,fun z hz => ?_⟩
  · exact DifferentiableAt.comp (f := fun w : ℂ => (r:ℂ)*w) z
      (h.holo (r*z) (by rw [he]; exact mul_pos hr hz)) (by fun_prop)
  · have e := h.growth (r*z) (by rw [he]; exact mul_pos hr hz)
    rw [he,Real.mul_rpow hr.le hz.le,mul_comm (r^((k:ℝ)/2)),← mul_assoc] at e
    exact (le_div_iff₀ (by positivity)).mpr e

lemma upper_right (g : SL) (h : label n g = 1) : (n:ℤ) ∣ g 0 1 := by
  have he : reduce n g = 1 := congrArg Subtype.val h
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,← reduce_apply,he]
  simp

lemma level_info (g : SL) (h : label n g = 1) (d : p*N ∣ n) :
    (p:ℤ) ∣ g 0 1 ∧ (p:ℤ)*N ∣ g 1 0 ∧ (g 1 1:ZMod N) = 1 := by
  have hp : p ∣ n := dvd_trans (dvd_mul_right _ _) d
  have hN : N ∣ n := dvd_trans (dvd_mul_left _ _) d
  obtain ⟨hw,hd⟩ := lower_zero g h
  exact ⟨dvd_trans (by exact_mod_cast hp) (upper_right g h),
    dvd_trans (by exact_mod_cast d) hw,by simpa using weaken (v := 1) hN (by simpa using hd)⟩

variable [NeZero p]

lemma nice_lower (f : Form N k χ a) (d : p*N ∣ n) : Nice n k (lower p (series a)) := by
  obtain ⟨C,hC⟩ := form_bound f
  have hp : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
  have hp' : (p:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  refine ⟨?_,fun g hg z => ?_⟩
  · have h := hC.dilate (inv_pos.mpr hp)
    simp only [Complex.ofReal_inv,Complex.ofReal_natCast] at h
    unfold lower
    simp_rw [div_eq_mul_inv,mul_comm _ (p:ℂ)⁻¹]
    exact ⟨_,h⟩
  · obtain ⟨⟨b,hb⟩,hc,hd⟩ := level_info g hg d
    have he := g.property
    rw [Matrix.det_fin_two,hb] at he
    have hd' : g 0 0 * g 1 1 - b * ((p:ℤ)*g 1 0) = 1 := by
      linear_combination he
    have hdv : (N:ℤ) ∣ p*g 1 0 := dvd_mul_of_dvd_right (dvd_trans (dvd_mul_left _ _) hc) _
    have h := f.modular _ _ _ _ hd' hdv _ (shr_pos p z.im_pos)
    rw [hd,map_one,one_mul,Int.cast_mul,Int.cast_natCast,
      mul_comm (p:ℂ) (g 1 0),mul_assoc _ (p:ℂ) _,mul_div_cancel₀ _ hp'] at h
    rw [lower,image_eq,top,ModularGroup.denom_apply,lower,← h,hb,Int.cast_mul,Int.cast_natCast]
    congr 1
    rw [div_right_comm]
    congr 1
    field_simp


lemma nice_raise (f : Form N k χ a) (d : p*N ∣ n) : Nice n k (raise p (series a)) := by
  obtain ⟨C,hC⟩ := form_bound f
  have hp : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
  refine ⟨?_,fun g hg z => ?_⟩
  · have h := hC.dilate hp
    simp only [Complex.ofReal_natCast] at h
    exact ⟨_,h⟩
  · obtain ⟨_,⟨c,hc⟩,hd⟩ := level_info g hg d
    have he := g.property
    rw [Matrix.det_fin_two,hc] at he
    have hd' : g 0 0 * g 1 1 - ((p:ℤ)*g 0 1) * ((N:ℤ)*c) = 1 := by
      linear_combination he
    have h := f.modular _ _ _ _ hd' (dvd_mul_right _ _) _ (dil_pos p z.im_pos)
    have hc' : (↑((N:ℤ)*c):ℂ) * (p*(z:ℂ)) = (g 1 0:ℂ)*z := by rw [hc]; push_cast; ring
    rw [hd,map_one,one_mul,hc'] at h
    rw [raise,image_eq,top,ModularGroup.denom_apply,raise,← h,Int.cast_mul,Int.cast_natCast]
    congr 1
    ring

end DM
end

-- Trace
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

variable {n p k N : ℕ} {P : View} {C y : ℝ} {a b : ℕ → ℂ} {F : ℂ → ℂ}

lemma Frame.period_nat (h : Frame n C P) (z : ℍ) (i : ℕ) :
    sweep n P ((i:ℝ) +ᵥ z) = sweep n P z := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.cast_succ,add_comm,← vadd_vadd,h.period,ih]

variable [NeZero p]

lemma trace_view (k : ℕ) (ha : Fourier a) (b : ℕ → ℂ) (p : ℕ) [NeZero p] (z : ℍ) :
    ∑ j : ZMod p, dotView k (lower p (series a)) (series b) ((j.val:ℝ) +ᵥ z) 1 =
      p * dotView k (series (thin p a)) (series b) z 1 := by
  simp only [dot_def,vadd_im,coe_vadd,Complex.ofReal_natCast,series_nat,
    ← sum_mul,← mul_sum,trace_thin ha p z.im_pos]
  ring

lemma sweep_trace (ha : Fourier a) (hf : Nice n k (lower p (series a)))
    (hg : Nice n k (series b)) (z : ℍ) :
    sweep n (dotView k (lower p (series a)) (series b)) z =
    sweep n (dotView k (series (thin p a)) (series b)) z := by
  let P := dotView k (lower p (series a)) (series b)
  obtain ⟨C,_,h,_,_,_⟩ := common hf hg hf hg
  apply mul_left_cancel₀ (show (p:ℂ) ≠ 0 by exact_mod_cast NeZero.ne p)
  have he : ∑ j : ZMod p, sweep n P ((j.val:ℝ) +ᵥ z) = p * sweep n P z := by
    simp only [P,h.period_nat,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  rw [← he]
  unfold sweep P
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← trace_view k ha b p]
  refine sum_congr rfl fun j _ => ?_
  rw [vadd_vadd,vadd_vadd,add_comm]

lemma lower_axis (ha : Fourier a) (hb : Fourier b) (hg : Moderate k C (series b))
    (hf : Nice n k (lower p (series a))) (hG : Nice n k (series b)) (hy : 0 < y) :
    axis n (dotView k (lower p (series a)) (series b)) y =
    n * heat0 k (thin p a) b y := by
  have he := axis_heat n (ha.thin p) hb hg hy (v := 0) (by simp)
  rw [height,sub_zero,div_one] at he
  rw [heat0,← he,axis,axis]
  exact intervalIntegral.integral_congr fun _ _ => sweep_trace ha hf hG _

lemma raise_axis (ha : Fourier a) (hb : Fourier b) (hg : Moderate k C (series b))
    (n : ℕ) (p : ℕ) [NeZero p] (hy : 0 < y) :
    axis n (dotView k (raise p (series a)) (series b)) y =
    n * heat0 k (stretch p a) b y := by
  have he := axis_heat n (ha.stretch p) hb hg hy (v := 0) (by simp)
  rw [height,sub_zero,div_one] at he
  rw [heat0,← he,axis,axis]
  apply intervalIntegral.integral_congr
  intro x _
  unfold sweep
  refine sum_congr rfl fun i _ => ?_
  dsimp only [energy]
  change dotView _ _ _ _ _ = dotView _ _ _ _ _
  rw [dot_def,dot_def,show ∀ z : ℍ, series (stretch p a) z = raise p (series a) z from
    fun z => (stretch_sum ha p z.im_pos).tsum_eq]

end DM
end
end SignedDelta

/- Adapted from Conjectures.Goldbach.Ogp06ModelSquare.ZGroup011, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
-- Bridge
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

variable {n m p N k : ℕ} {χ : DirichletCharacter ℂ N}
  {a : ℕ → ℂ} {F : ℂ → ℂ} {μ : ℤ → ℂ}

lemma special (hp : p.Coprime m) :
    ∃ u s : ℤ, (p:ℤ)*s-u*m = 1 := by
  refine ⟨-p.gcdB m,p.gcdA m,?_⟩
  have he := Nat.gcd_eq_gcd_ab p m
  rw [hp.gcd_eq_one,Nat.cast_one] at he
  linear_combination -he

lemma dilation_gamma (f : Form N k χ a) (hd : N ∣ m) {u s : ℤ}
    (he : (p:ℤ)*s-u*m = 1) (hp : 0 < p) (z : ℍ) :
    series a (((p*s*(z:ℂ)+u)/(m*z+1))/p) =
      χ p * (p:ℂ)^k * (m*z+1)^k * series a (p*z) := by
  have : NeZero p := ⟨hp.ne'⟩
  have h := f.modular s u (m:ℤ) p (by rw [mul_comm]; exact he) (by exact_mod_cast hd)
    _ (dil_pos p z.im_pos)
  rw [Int.cast_natCast,Int.cast_natCast,Int.cast_natCast,
    show (m:ℂ)*(p*(z:ℂ))+p = p*(m*(z:ℂ)+1) by ring,mul_pow,
    ← mul_assoc (χ _)] at h
  rw [← h]
  congr 1
  rw [div_div]
  ring

lemma dot_bridge [NeZero n] [NeZero p] (f : Form N k χ a) (hd : N ∣ m)
    (hp : p.Coprime m) (hn : p*m ∣ n) (hG : Nice n k F)
    (hg : Rule m k μ F) (hμ : μ 1 = 1) :
    dot n k (lower p (series a)) F =
      (χ p * (p:ℂ)^k) * dot n k (raise p (series a)) F := by
  have hd' : p*N ∣ n := dvd_trans (Nat.mul_dvd_mul_left _ hd) hn
  obtain ⟨u,s,he⟩ := special hp
  let g : SL := ⟨!![(p:ℤ)*s,u;m,1],by simpa [Matrix.det_fin_two] using he⟩
  refine dot_move (nice_lower f hd') hG (nice_raise f hd') hG g _ fun z => ?_
  have h : lower p (series a) (g • z : ℍ) =
      χ p * (p:ℂ)^k * (denom g z)^k * raise p (series a) z := by
    rw [lower,raise,image_eq,top,ModularGroup.denom_apply]
    change series a (((↑((p:ℤ)*s)*(z:ℂ)+u)/(↑(m:ℤ)*z+↑(1:ℤ)))/p) =
      χ p * (p:ℂ)^k * (↑(m:ℤ)*z+↑(1:ℤ))^k * series a (p*z)
    rw [Int.cast_mul,Int.cast_natCast,Int.cast_natCast,Int.cast_one]
    exact dilation_gamma f hd he (NeZero.pos p) z
  have e := hg.apply g (dvd_refl (m:ℤ)) z
  have ht := dot_symm g z h e
  rw [show g 1 1 = 1 by rfl,hμ,map_one,mul_one] at ht
  exact ht

end DM
end

-- Recurrence
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

variable {p n q N k : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ q}
  {a b : ℕ → ℂ} {C y : ℝ}

lemma at_all (f : Form N k χ a) (hp : p.Prime) (m : ℕ) :
    a p * a m = thin p a m + χ p * (p:ℂ)^(k-1) * stretch p a m := by
  cases m with
  | zero => simp [thin,stretch,f.zero]
  | succ m =>
    rw [f.at_prime hp (Nat.succ_pos _),thin,stretch]
    split <;> simp

lemma heat_hecke (f : Form N k χ a) (hp : p.Prime) (hb : Fourier b)
    (hg : Moderate k C (series b)) (hy : 0 < y) :
    a p * heat0 k a b y = heat0 k (thin p a) b y +
      χ p * (p:ℂ)^(k-1) * heat0 k (stretch p a) b y := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have h := (hsumm (Fourier.thin f.summ p) hb hg hy).hasSum
  have h' := (hsumm (Fourier.stretch f.summ p) hb hg hy).hasSum
  have he : a p * (∑' m, lterm a b y m) =
      ∑' m, (lterm (thin p a) b y m + χ p * (p:ℂ)^(k-1) * lterm (stretch p a) b y m) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun m => ?_
    simp only [lterm,← mul_assoc,at_all f hp]
    ring
  unfold heat0 heat
  rw [mul_left_comm,he,(h.add (h'.mul_left (χ p * (p:ℂ)^(k-1)))).tsum_eq]
  ring

lemma quad_real (h : ψ^2 = 1) (m : ZMod q) : conj (ψ m) = ψ m := by
  rcases MulChar.isQuadratic_iff_sq_eq_one.mpr h m with e | e | e <;> simp [e]

lemma real_heat (a : ℕ → ℂ) (k : ℕ) (h : ψ^2 = 1) (y : ℝ) :
    conj (heat0 k a (twist a ψ) y) = heat0 k a (twist a ψ) y := by
  rw [heat0,heat,map_mul,map_pow,Complex.conj_ofReal,Complex.conj_tsum]
  refine congrArg _ (tsum_congr fun m => ?_)
  simp only [lterm,twist,map_mul,starRingEnd_self_apply,quad_real h,← Complex.exp_conj,
    map_neg,map_natCast,map_ofNat,Complex.conj_ofReal]
  ring

lemma stretch_heat (a : ℕ → ℂ) (k p : ℕ) [NeZero p] (h : ψ^2 = 1) (y : ℝ) :
    (p:ℂ)^k * heat0 k (stretch p a) (twist a ψ) y =
      ψ p * conj (heat0 k (thin p a) (twist a ψ) (p*y)) := by
  have hs : Function.support (lterm (stretch p a) (twist a ψ) y) ⊆
      Set.range (fun m => p*m) := by
    intro m hm
    rcases em (p ∣ m) with ⟨i,hi⟩|h'
    · exact ⟨i,hi.symm⟩
    · exact False.elim (hm (by simp [lterm,stretch,h']))
  have he : ∑' m, lterm (stretch p a) (twist a ψ) y m =
      ψ p * conj (∑' m, lterm (thin p a) (twist a ψ) (↑(p*y:ℝ)) m) := by
    rw [← (mul_right_injective₀ (NeZero.ne p)).tsum_eq hs,Complex.conj_tsum,← tsum_mul_left]
    refine tsum_congr fun m => ?_
    simp only [lterm,twist,stretch_eq,thin,Nat.cast_mul,map_mul,starRingEnd_self_apply,quad_real h,
      ← Complex.exp_conj,map_neg,map_natCast,map_ofNat,Complex.conj_ofReal,
      Complex.ofReal_mul,Complex.ofReal_natCast]
    ring
  rw [heat0,heat,heat0,heat,he,map_mul,map_pow,Complex.conj_ofReal,Complex.ofReal_mul,
    Complex.ofReal_natCast,mul_pow]
  ring

end DM
end

-- Adjoint
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

variable {p n q N k : ℕ} [NeZero n] {χ : DirichletCharacter ℂ N}
  {ψ : DirichletCharacter ℂ q} {a b : ℕ → ℂ} {C y : ℝ}

lemma dot_hecke (f : Form N k χ a) (hp : p.Prime) (d : p*N ∣ n)
    (ha : Regular n k C a) (hb : Regular n k C b) :
    a p * dot n k (series a) (series b) =
      dot n k (lower p (series a)) (series b) +
        χ p * (p:ℂ)^(k-1) * dot n k (raise p (series a)) (series b) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hf := nice_lower f d
  have hf' := nice_raise f d
  apply tendsto_nhds_unique ((dot_limit ha.nice hb.nice).const_mul _)
  refine ((dot_limit hf hb.nice).add ((dot_limit hf' hb.nice).const_mul _)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  change axis _ _ _ + _ * axis _ _ _ = a p * axis n (energy k a b 0) t
  rw [lower_axis f.summ hb.summ hb.bound hf hb.nice ht,
    raise_axis f.summ hb.summ hb.bound n p ht,axis_real ha hb ht,
    mul_left_comm (a p),heat_hecke f hp hb.summ hb.bound ht]
  ring

lemma up_tends (hp : 0 < p) :
    Tendsto (fun t => (p:ℝ)*t) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
  have h := scale_tends (inv_pos.mpr (show 0 < (p:ℝ) by exact_mod_cast hp))
  simpa only [div_inv_eq_mul,mul_comm _ (p:ℝ)] using h

lemma dot_reflect (f : Form N k χ a) (hp : p.Prime) (d : p*N ∣ n) (hψ : ψ^2 = 1)
    (hb : Regular n k C (twist a ψ)) :
    (p:ℂ)^k * dot n k (raise p (series a)) (series (twist a ψ)) =
      ψ p * conj (dot n k (lower p (series a)) (series (twist a ψ))) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hf := nice_lower f d
  have hf' := nice_raise f d
  have h1 := (dot_limit hf hb.nice).comp (up_tends hp.pos)
  apply tendsto_nhds_unique ((dot_limit hf' hb.nice).const_mul _)
  refine ((Complex.continuous_conj.continuousAt.tendsto.comp h1).const_mul _).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < (p:ℝ)*t := mul_pos (by exact_mod_cast hp.pos) ht
  simp only [Function.comp_apply,lower_axis f.summ hb.summ hb.bound hf hb.nice ht',
    raise_axis f.summ hb.summ hb.bound n p (show 0 < t from ht),map_mul,map_natCast]
  rw [mul_left_comm ((p:ℂ)^k),stretch_heat a k p hψ t]
  ring

end DM
end
end SignedDelta
