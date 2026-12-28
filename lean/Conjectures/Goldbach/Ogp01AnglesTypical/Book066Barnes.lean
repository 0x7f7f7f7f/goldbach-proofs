import Conjectures.Goldbach.Ogp01AnglesTypical.Book031Quartic
import Conjectures.Goldbach.Ogp01AnglesTypical.Book058Frequency
import Conjectures.Goldbach.Ogp01AnglesTypical.Book065OffDiagonal
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01AnglesTypicalProof

-- Barnes.PJLaplace
section
namespace GLPrime.Eisen.Higher.Hankel
open Complex Finset Filter MeasureTheory
open scoped Classical Topology ComplexConjugate
noncomputable section
open scoped Real FourierTransform
theorem right_identity {f g : ℂ → ℂ}
    (hf : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ f z)
    (hg : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ g z)
    (he : ∀ x : ℝ, 0 < x → f x = g x) {b : ℂ} (hb : 0 < b.re) :
    f b = g b := by
  have ha : DifferentiableOn ℂ f right := fun z h => (hf z h).differentiableWithinAt
  have hc : DifferentiableOn ℂ g right := fun z h => (hg z h).differentiableWithinAt
  refine (ha.analyticOnNhd right_open).eqOn_of_preconnected_of_frequently_eq
    (hc.analyticOnNhd right_open) right_pre right_one ?_ hb
  have ht : Tendsto Complex.ofReal (𝓝[>] (1:ℝ)) (𝓝[≠] (1:ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (continuous_ofReal.continuousAt (x:=(1:ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s:=Set.Ioi 1))
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact ofReal_ne_one.mpr (Set.mem_Ioi.mp hx).ne'
  apply ht.frequently
  refine Eventually.frequently ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact he x (one_pos.trans (Set.mem_Ioi.mp hx))
theorem laplace_eq {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    laplace a b = b^(-a) * Gamma a := by
  refine right_identity (f:=laplace a) (g:=fun z => z^(-a) * Gamma a)
    (fun _ h => laplace_diff ha h) ?_ ?_ hb
  · intro z h
    exact (differentiableAt_id.cpow_const (mem_slitPlane_iff.mpr (.inl h))).mul_const _
  intro x hx
  unfold laplace euler
  rw [integral_cpow_mul_exp_neg_mul_Ioi ha hx,one_div,
    inv_cpow _ _ (slitPlane_arg_ne_pi (ofReal_mem_slitPlane.mpr hx)),← cpow_neg]
end
end GLPrime.Eisen.Higher.Hankel
end

-- Barnes.Base
section
namespace GLPrime.Eisen.Higher.Barnes
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Smooth
open scoped Real Classical Topology ComplexConjugate
noncomputable section
def size (t : ℝ) := 1 + |t|
theorem size_pos (t : ℝ) : 0 < size t := by unfold size;positivity
theorem size_ge (t : ℝ) : 1 ≤ size t := by unfold size;linarith [abs_nonneg t]
@[simp] theorem size_neg (t : ℝ) : size (-t) = size t := by simp [size]
theorem size_norm {s : ℂ} {u : ℝ} (hu : 0 < u) (hs : u ≤ s.re) :
    size s.im ≤ (1+u⁻¹)*‖s‖ := by
  have ht : u ≤ ‖s‖ := hs.trans (re_le_norm _)
  have h : 1 ≤ u⁻¹ * ‖s‖ := (one_le_inv_mul₀ hu).mpr ht
  unfold size
  linarith [abs_im_le_norm s]
theorem gamma_lift {z : ℂ} {u : ℝ} (hu : 0 < u) (hz : u ≤ z.re) (k : ℕ) :
    ‖Gamma z‖ * size z.im ^ k ≤ (1+u⁻¹)^k * ‖Gamma (z+k)‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ht : u ≤ (z+k).re := by simp;linarith [Nat.cast_nonneg (α:=ℝ) k]
    have hn : z+k ≠ 0 := by intro h;rw [h,zero_re] at ht;linarith
    have h : size z.im ≤ (1+u⁻¹)*‖z+k‖ := by simpa using size_norm hu ht
    rw [Nat.cast_succ,← add_assoc,Gamma_add_one _ hn,norm_mul,pow_succ,pow_succ,← mul_assoc]
    apply (mul_le_mul ih h (size_pos _).le (by positivity)).trans_eq
    ring
theorem size_int : Integrable (fun t => (size t ^ 2)⁻¹) := by
  refine integrable_inv_one_add_sq.mono' (by unfold size;fun_prop) (.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  apply (inv_le_inv₀ (pow_pos (size_pos _) _) (by positivity)).mpr
  unfold size
  nlinarith [abs_nonneg t,sq_abs t]
theorem size_integrable {f : ℝ → ℂ} (hm : Measurable f) (C : ℝ)
    (h : ∀ t, ‖f t‖ * size t ^ 2 ≤ C) : Integrable f := by
  refine (size_int.const_mul C).mono' hm.aestronglyMeasurable (.of_forall fun t => ?_)
  rw [← div_eq_mul_inv,le_div_iff₀ (pow_pos (size_pos _) _)]
  exact h t
def Initial (s : ℝ) := 2 < s ∧ s < 17/8
class Shape (α₀ : outParam ℝ) where
  r₀ : ℝ
  a₀ : ℝ
  b₀ : ℝ
  δ₀ : ℝ
  hr₀ : 1 ≤ r₀
  ha₀ : 11/2 ≤ a₀
  hb₀ : a₀ ≤ b₀
  angle : δ₀ = α₀
variable {α₀ : ℝ} [σ₀ : Shape α₀]
open Shape
def cap : ℝ := 20 + b₀ + r₀
theorem cap_le : 20 ≤ cap := by unfold cap;linarith [hr₀,ha₀,hb₀]
theorem cap_pos : 0 < cap := by linarith [cap_le]
theorem cap_one : 1 ≤ cap := by linarith [cap_le]
def amp (s u : ℂ) :=
    Gamma (a₀+1-s-u) / Gamma (b₀+s+u) * (Gamma (r₀+u) / Gamma (r₀+1-u))
def along (t : ℝ) := line (3/2) t
@[simp] theorem along_re (t : ℝ) : (along t).re = 3/2 := line_re _ _
@[simp] theorem along_im (t : ℝ) : (along t).im = t := line_im _ _
end
end GLPrime.Eisen.Higher.Barnes
end

-- Barnes.PNHalf
section
namespace GLPrime.Eisen.Higher.Barnes
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Smooth
open scoped Real Classical Topology ComplexConjugate
noncomputable section
open Shape
variable {α₀ : ℝ} [σ₀ : Shape α₀]
def heat (t : ℝ) := Real.exp (π/2*|t|)
theorem heat_pos (t : ℝ) : 0 < heat t := Real.exp_pos _
theorem sin_bound (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  simpa only [← Complex.sin_add_pi_div_two,sub_add_cancel,sub_im,div_ofNat_im,
    ofReal_im,zero_div,sub_zero] using Packets.cosine_bound (z - π/2)
theorem sin_heat (u : ℂ) (y : ℝ) : ‖Complex.sin (π*u/2 - y)‖ ≤ heat u.im := by
  apply (sin_bound _).trans_eq
  simp only [sub_im,ofReal_im,sub_zero,div_ofNat_im,mul_im,ofReal_re,zero_mul,add_zero,
    abs_div,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos (by norm_num : (0:ℝ)<2),heat]
  ring_nf
theorem center_sq (t : ℝ) :
    ‖Gamma (line (1/2) t)‖ ^ 2 = π / Real.cosh (π*t) := by
  have hh := Gamma_mul_Gamma_one_sub (line (1/2) t)
  have he : 1-line (1/2) t = conj (line (1/2) t) := by
    apply Complex.ext <;> simp;ring
  have hp : π * line (1/2) t = ((π*t:ℝ):ℂ)*I + π/2 := by simp [line];ring
  rw [he,Gamma_conj,hp,sin_add_pi_div_two,cos_mul_I,← ofReal_cosh] at hh
  rw [sq]
  simpa only [norm_mul,RCLike.norm_conj,norm_div,Complex.norm_of_nonneg Real.pi_pos.le,
    Complex.norm_of_nonneg (Real.cosh_pos _).le] using congrArg norm hh
theorem center_bound (t : ℝ) : ‖Gamma (line (1/2) t)‖ * heat t ≤ 2*π := by
  have h : heat t ^ 2 ≤ 2*Real.cosh (π*t) := by
    rw [← Real.cosh_abs,abs_mul,abs_of_pos Real.pi_pos,Real.cosh_eq,heat,pow_two,← Real.exp_add,
      show π/2*|t|+π/2*|t| = π*|t| by ring]
    linarith [Real.exp_pos (-(π*|t|))]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,center_sq]
  apply (mul_le_mul_of_nonneg_left h (div_nonneg Real.pi_pos.le (Real.cosh_pos _).le)).trans
  rw [mul_left_comm,div_mul_cancel₀ _ (Real.cosh_pos _).ne']
  nlinarith [Real.pi_gt_three]
end
end GLPrime.Eisen.Higher.Barnes
end

-- Barnes.PNCost
section
namespace GLPrime.Eisen.Higher.Barnes
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Smooth
open scoped Real Classical Topology ComplexConjugate
noncomputable section
open Shape
variable {α₀ : ℝ} [σ₀ : Shape α₀]
theorem gamma_diff {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ Gamma z := by
  apply differentiableAt_Gamma
  intro m h
  rw [h,neg_re,natCast_re] at hz
  linarith [Nat.cast_nonneg (α:=ℝ) m]
def Cost (C : ℝ) := 1 ≤ C ∧ ∀ s w : ℂ, 1/8 ≤ s.re → s.re ≤ w.re → w.re ≤ cap →
      s.im^2 = w.im^2 → ‖Gamma s‖ ≤ C * ‖Gamma w‖
theorem exists_cost : ∃ C, Cost C := by
  let S := Set.Icc (1/8:ℝ) cap
  have hc : ContinuousOn (fun x : ℝ => Gamma x) S := by
    intro x hx
    exact ((gamma_diff (z := x) (by simp; linarith [hx.1])).continuousAt.comp
      continuous_ofReal.continuousAt).continuousWithinAt
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.inv₀ fun x hx => Gamma_ne_zero_of_re_pos (by simp;linarith [hx.1]))
  refine ⟨1+|B| * |C|,by simp [mul_nonneg (abs_nonneg B) (abs_nonneg C)],fun s w hs he hw him => ?_⟩
  have h₁ : ‖Gamma s.re‖ ≤ |B| := (hB _ ⟨hs,he.trans hw⟩).trans (le_abs_self _)
  have h₂ : ‖(Gamma w.re)⁻¹‖ ≤ |C| := (hC _ ⟨hs.trans he,hw⟩).trans (le_abs_self _)
  have hn := Gamma_ne_zero_of_re_pos (s := w.re) (by simp; linarith)
  have h := mul_le_mul_of_nonneg_right (gamma_order (by linarith) he him)
    (norm_nonneg ((Gamma w.re)⁻¹))
  rw [mul_assoc,← norm_mul,mul_inv_cancel₀ hn,norm_one,mul_one,
    mul_assoc] at h
  rw [mul_comm (1+|B| * |C|)]
  exact h.trans (mul_le_mul_of_nonneg_left
    ((mul_le_mul h₁ h₂ (norm_nonneg _) (abs_nonneg _)).trans (le_add_of_nonneg_left zero_le_one))
      (norm_nonneg _))
variable {C : ℝ} (hc : Cost C)
include hc
theorem Cost.pos : 0 < C := lt_of_lt_of_le zero_lt_one hc.1
theorem Cost.save {z w : ℂ} (k : ℕ)
    (hz : 1/8 ≤ z.re) (he : z.re+k ≤ w.re) (hw : w.re ≤ cap) (hi : z.im^2 = w.im^2) :
    ‖Gamma z / Gamma w‖ * size z.im ^ k ≤ 9^k * C := by
  have h := hc.2 (z+k) w (by simp;linarith [Nat.cast_nonneg (α:=ℝ) k]) (by simpa) hw (by simpa)
  have hn := Gamma_ne_zero_of_re_pos (s:=w) (by linarith [Nat.cast_nonneg (α:=ℝ) k])
  rw [norm_div,div_mul_eq_mul_div,div_le_iff₀ (norm_pos_iff.mpr hn),mul_assoc (9^k)]
  have hh := gamma_lift (u:=1/8) (by norm_num) hz k
  norm_num at hh
  exact hh.trans (mul_le_mul_of_nonneg_left h (by positivity))
end
end GLPrime.Eisen.Higher.Barnes
end

-- Barnes.PNPay
section
namespace GLPrime.Eisen.Higher.Barnes
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Smooth
open scoped Real Classical Topology ComplexConjugate
noncomputable section
open Shape
variable {α₀ : ℝ} [σ₀ : Shape α₀]
theorem norm_size {z : ℂ} (hz : |z.re| ≤ 20) : ‖z‖ ≤ 20*size z.im := by
  apply (norm_le_abs_re_add_abs_im _).trans
  unfold size
  linarith [abs_nonneg z.im]
theorem cap_norm {z : ℂ} (hz : |z.re| ≤ cap) : ‖z‖ ≤ cap*size z.im := by
  apply (norm_le_abs_re_add_abs_im _).trans
  unfold size
  nlinarith [cap_one,abs_nonneg z.im]
theorem gamma_shift {w : ℂ} (k : ℕ) (hl : 1/8 ≤ w.re) (hh : w.re+k ≤ cap) :
    ‖Gamma (w+k)‖ ≤ (cap*size w.im)^k * ‖Gamma w‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ] at hh
    have hx : 0 < (w+k).re := by simp;linarith [Nat.cast_nonneg (α:=ℝ) k]
    have hn : w+k ≠ 0 := by intro h; rw [h,zero_re] at hx;linarith
    have he : ‖w+k‖ ≤ cap*size w.im := by
      simpa using cap_norm (z:=w+k) (by rw [abs_of_pos hx]; simp;linarith)
    rw [Nat.cast_succ,← add_assoc,Gamma_add_one _ hn,norm_mul,pow_succ',mul_assoc]
    exact mul_le_mul he (ih (by linarith)) (norm_nonneg _) (by have := size_pos w.im;have := cap_pos;positivity)
variable {C : ℝ} (hc : Cost C)
include hc
theorem Cost.pay {z w : ℂ} (k : ℕ)
    (hz : 1/8 ≤ z.re) (hl : 1/8 ≤ w.re) (he : z.re ≤ w.re+k) (hw : w.re+k ≤ cap)
    (hi : z.im^2 = w.im^2) :
    ‖Gamma z‖ ≤ C * (cap*size w.im)^k * ‖Gamma w‖ := by
  have h := hc.2 z (w+k) hz (by simpa) (by simpa) (by simpa)
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left (gamma_shift k hl hw) hc.pos.le)
theorem Cost.loss {z w : ℂ} (k : ℕ)
    (hz : 1/8 ≤ z.re) (hl : 1/8 ≤ w.re) (he : z.re ≤ w.re+k) (hw : w.re+k ≤ cap)
    (hi : z.im^2 = w.im^2) :
    ‖Gamma z / Gamma w‖ ≤ C*cap^k * size w.im^k := by
  have hn := Gamma_ne_zero_of_re_pos (s:=w) (by linarith)
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr hn),mul_assoc C,← mul_pow]
  exact hc.pay k hz hl he hw hi
def rate (C : ℝ) (k : ℕ) := C*cap^k * (2*π)
theorem Cost.rate_pos (k : ℕ) : 0 < rate C k := by have := hc.pos;have := cap_pos;unfold rate;positivity
theorem Cost.gamma {z : ℂ} (k : ℕ) (hz : 1/8 ≤ z.re) (he : z.re ≤ 1/2+k)
    (hb : k ≤ 10) :
    ‖Gamma z‖ * heat z.im ≤ rate C k * size z.im ^ k := by
  have hm : (k:ℝ) ≤ 10 := by exact_mod_cast hb
  have h := hc.pay (w:=line (1/2) z.im) k hz (by norm_num) (by simpa using he) (by simp;linarith [cap_le]) (by simp)
  rw [line_im] at h
  apply (mul_le_mul_of_nonneg_right h (heat_pos _).le).trans
  rw [mul_assoc _ ‖Gamma _‖]
  apply (mul_le_mul_of_nonneg_left (center_bound z.im) (by have := hc.pos;have := size_pos z.im;have := cap_pos;positivity)).trans_eq
  unfold rate
  rw [mul_pow];ring
end
end GLPrime.Eisen.Higher.Barnes
end

-- Barnes.PNAmp
section
namespace GLPrime.Eisen.Higher.Barnes
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Smooth
open scoped Real Classical Topology ComplexConjugate
noncomputable section
open Shape
variable {α₀ : ℝ} [σ₀ : Shape α₀]
lemma cap_b : b₀ + 20 ≤ cap := by unfold cap;linarith [hr₀]
lemma cap_r : r₀ + 20 ≤ cap := by unfold cap;linarith [ha₀,hb₀]
def price (C : ℝ) := (cap^6*C)^2
theorem price_nn (C : ℝ) : 0 ≤ price C := sq_nonneg _
variable {C s : ℝ} {u : ℂ} (hc : Cost C) (hs : Initial s)
  (ha : -(3/4) ≤ u.re) (hb : u.re ≤ 3/2)
include hc hs ha hb
omit ha in
theorem Cost.first (k : ℕ) (hk : k ≤ 6) (hd : (k:ℝ) ≤ 3+2*u.re) :
    ‖Gamma ((a₀:ℂ)+1-(s:ℂ)-u) / Gamma ((b₀:ℂ)+(s:ℂ)+u)‖ * size u.im ^ k ≤ cap^6*C := by
  have hh := hc.save (z:=(a₀:ℂ)+1-s-u) (w:=(b₀:ℂ)+s+u) k (by simp;linarith [hr₀,ha₀,hb₀,cap_le, cap_r, cap_b, hs.2])
    (by simp;linarith [hr₀,ha₀,hb₀,cap_le, cap_r, cap_b, hs.1]) (by simp;linarith [hr₀,ha₀,hb₀,cap_le, cap_r, cap_b, hs.2]) (by simp)
  rw [show ((a₀:ℂ)+1-(s:ℂ)-u).im = -u.im by simp,size_neg] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9)
    (by linarith [hr₀,ha₀,hb₀,cap_le, cap_r, cap_b, cap_le, cap_r, cap_b] : (9:ℝ) ≤ cap) k).trans (pow_le_pow_right₀ cap_one hk)) hc.pos.le)
theorem Cost.lower (k m : ℕ) (hk : k ≤ 6) (hm : m ≤ 6)
    (hd : (k:ℝ) ≤ 3+2*u.re) (he : (m:ℝ) ≤ 1-2*u.re) :
    ‖amp s u‖ * size u.im ^ (k+m) ≤ price C := by
  have hw := hc.save (z:=(r₀:ℂ)+u) (w:=(r₀:ℂ)+1-u) m (by simp;linarith [hr₀,ha₀,hb₀,cap_le, cap_r, cap_b])
    (by simp;linarith [hr₀,ha₀,hb₀,cap_le, cap_r, cap_b]) (by simp;linarith [hr₀,ha₀,hb₀,cap_le, cap_r, cap_b]) (by simp)
  rw [show ((r₀:ℂ)+u).im = u.im by simp] at hw
  rw [amp,norm_mul,pow_add,mul_mul_mul_comm,price,sq]
  exact mul_le_mul (hc.first hs hb k hk hd)
    (hw.trans (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9)
      (by linarith [hr₀,ha₀,hb₀,cap_le, cap_r, cap_b, cap_le, cap_r, cap_b] : (9:ℝ) ≤ cap) m).trans (pow_le_pow_right₀ cap_one hm)) hc.pos.le))
    (mul_nonneg (norm_nonneg _) (pow_nonneg (size_pos _).le _)) (by have := hc.pos;have := cap_pos;positivity)
omit ha in
theorem Cost.upper (m : ℕ) (hm : m ≤ 3)
    (hd : (m:ℝ)+3 ≤ 3+2*u.re) (he : 2*u.re-1 ≤ m) :
    ‖amp s u‖ * size u.im ^ 3 ≤ price C := by
  have ht : (m:ℝ) ≤ 3 := by exact_mod_cast hm
  have hw := hc.loss (z:=(r₀:ℂ)+u) (w:=(r₀:ℂ)+1-u) m (by simp;linarith [hr₀,ha₀,hb₀,cap_le, cap_r, cap_b])
    (by simp;linarith [hr₀,ha₀,hb₀,cap_le, cap_r, cap_b]) (by simp;linarith [hr₀,ha₀,hb₀,cap_le, cap_r, cap_b]) (by simp;linarith [hr₀,ha₀,hb₀,cap_le, cap_r, cap_b]) (by simp)
  rw [show ((r₀:ℂ)+1-u).im = -u.im by simp,size_neg] at hw
  have he' : C*cap^m ≤ cap^6*C := by
    rw [mul_comm C];exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ cap_one (by omega)) hc.pos.le
  have hh := hc.first hs hb (m+3) (by omega) (by push_cast;linarith [hr₀,ha₀,hb₀,cap_le, cap_r, cap_b])
  rw [amp,norm_mul,price,sq]
  have := size_pos u.im
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
    (pow_nonneg this.le 3)).trans
  convert mul_le_mul hh he' (by have := hc.pos;have := cap_pos;positivity) (by have := hc.pos;have := cap_pos;positivity) using 1
  rw [pow_add]
  ring
end
end GLPrime.Eisen.Higher.Barnes
end

-- Barnes.PNStrip
section
namespace GLPrime.Eisen.Higher.Barnes
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Smooth
open scoped Real Classical Topology ComplexConjugate
noncomputable section
open Shape
variable {α₀ : ℝ} [σ₀ : Shape α₀]
def Region (s : ℂ) := 3/8 < s.re ∧ s.re < 17/8
def Band (u : ℂ) := -(3/4) ≤ u.re ∧ u.re ≤ 17/4
theorem of_initial {s : ℝ} (h : Initial s) : Region s :=
  ⟨by rw [ofReal_re];linarith [h.1],h.2⟩
theorem amp_diff {s u : ℂ} (hs : Region s) (hu : Band u) :
    DifferentiableAt ℂ (amp s) u ∧ DifferentiableAt ℂ (fun z => amp z u) s := by
  have h₁ : 0 < ((a₀:ℂ)+1-s-u).re := by simp;linarith [hr₀,ha₀,hb₀,cap_le, hs.2,hu.2]
  have h₂ : 0 < ((b₀:ℂ)+s+u).re := by simp;linarith [hr₀,ha₀,hb₀,cap_le, hs.1,hu.1]
  have h₃ : 0 < ((r₀:ℂ)+u).re := by simp;linarith [hr₀,ha₀,hb₀,cap_le, hu.1]
  have h₄ : Differentiable ℂ (fun w => (Gamma w)⁻¹) := by
    simpa [one_div] using Complex.differentiable_one_div_Gamma
  unfold amp
  constructor
  · rw [show (fun u => Gamma (a₀+1-s-u) / Gamma (b₀+s+u) * (Gamma (r₀+u) / Gamma (r₀+1-u))) =
        (fun u => Gamma (a₀+1-s-u) / Gamma (b₀+s+u) * (Gamma (r₀+u) * (Gamma (r₀+1-u))⁻¹)) by
         funext v;rw [div_eq_mul_inv (Gamma _ : ℂ) (Gamma (r₀+1-v))]]
    exact (((gamma_diff h₁).comp u (by fun_prop : DifferentiableAt ℂ (fun x => a₀+1-s-x) u)).div
      ((gamma_diff h₂).comp u (by fun_prop : DifferentiableAt ℂ (fun x => b₀+s+x) u))
      (Gamma_ne_zero_of_re_pos h₂)).mul
      (((gamma_diff h₃).comp u (by fun_prop : DifferentiableAt ℂ (fun x : ℂ => (r₀:ℂ)+x) u)).mul
      ((h₄.differentiableAt).comp u (by fun_prop : DifferentiableAt ℂ (fun x : ℂ => (r₀:ℂ)+1-x) u)))
  exact (((gamma_diff h₁).comp s (by fun_prop : DifferentiableAt ℂ (fun x => (a₀:ℂ)+1-x-u) s)).div
    ((gamma_diff h₂).comp s (by fun_prop : DifferentiableAt ℂ (fun x => (b₀:ℂ)+x+u) s))
    (Gamma_ne_zero_of_re_pos h₂)).mul_const _
theorem Cost.initial {C s : ℝ} {u : ℂ} (hc : Cost C) (hs : Initial s)
    (ha : -(3/4) ≤ u.re) (hb : u.re ≤ 3/2) :
    ‖amp s u‖ * size u.im ^ 3 ≤ price C := by
  rcases le_total u.re (-(1/2)) with h₁|h₁
  · exact hc.lower hs ha hb 1 2 (by decide) (by decide)
      (by norm_num;linarith) (by norm_num;linarith)
  rcases le_total u.re 0 with h₂|h₂
  · exact hc.lower hs ha hb 2 1 (by decide) (by decide)
      (by norm_num;linarith) (by norm_num;linarith)
  rcases le_total u.re (1/2) with h₃|h₃
  · exact hc.upper hs hb 0 (by decide) (by norm_num;linarith) (by norm_num;linarith)
  rcases le_total u.re 1 with h₄|h₄
  · exact hc.upper hs hb 1 (by decide) (by norm_num;linarith) (by norm_num;linarith)
  exact hc.upper hs hb 2 (by decide) (by norm_num;linarith) (by norm_num;linarith)
end
end GLPrime.Eisen.Higher.Barnes
end

-- Barnes.PNMove
section
namespace GLPrime.Eisen.Higher.Barnes
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Smooth
open scoped Real Classical Topology ComplexConjugate
noncomputable section
open Shape
variable {α₀ : ℝ} [σ₀ : Shape α₀]
open Set
open scoped Interval
def IntAt (F : ℂ → ℂ) (a : ℝ) := Integrable (fun t => F (line a t))
theorem fast {F : ℂ → ℂ} {a C : ℝ}
    (hd : ∀ z : ℂ, z.re = a → DifferentiableAt ℂ F z)
    (hg : ∀ z : ℂ, z.re = a → ‖F z‖ * size z.im ^ 2 ≤ C) :
    IntAt F a := by
  have hh : Continuous (fun u => F (line a u)) := continuous_iff_continuousAt.mpr fun u =>
    (hd _ (by simp)).continuousAt.comp (line_cont a).continuousAt
  exact size_integrable hh.measurable C (fun t => by simpa using hg (line a t) (by simp))
theorem move {F : ℂ → ℂ} {a b C : ℝ}
    (hd : ∀ z : ℂ, z.re ∈ uIcc a b → DifferentiableAt ℂ F z)
    (hg : ∀ z : ℂ, z.re ∈ uIcc a b → 1 ≤ |z.im| → ‖F z‖ * size z.im ≤ C)
    (ha : IntAt F a) (hb : IntAt F b) :
    verticalInt F a = verticalInt F b := by
  let J (u : ℝ) := ∫ x in a..b, F (line x u)
  have hj (u : ℝ) (hu : 1 ≤ |u|) : ‖J u‖ ≤ C / size u * |b-a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [le_div_iff₀ (size_pos _)]
    simpa using hg (line x u) (by simpa using (uIoc_subset_uIcc hx)) (by simpa)
  have hm : Tendsto (fun u => C / size u * |b-a|) atTop (𝓝 0) := by
    have h : Tendsto size atTop atTop := tendsto_atTop_add_const_left _ _
      (tendsto_abs_atTop_atTop)
    simpa using (tendsto_const_nhds.div_atTop (a:=C) h).mul_const |b-a|
  have hplus : Tendsto J atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hm
    filter_upwards [eventually_ge_atTop (1:ℝ)] with u hu
    exact hj u (hu.trans (le_abs_self _))
  have hminus : Tendsto (fun u => J (-u)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hm
    filter_upwards [eventually_ge_atTop (1:ℝ)] with u hu
    simpa using hj (-u) (by rw [abs_neg];exact hu.trans (le_abs_self _))
  have ht (x : ℝ) (hx : IntAt F x) :=
    (intervalIntegral_tendsto_integral hx tendsto_neg_atTop_atBot
      (tendsto_id (α:=ℝ))).const_mul I
  have h := (((hminus.sub hplus).add (ht b hb)).sub (ht a ha))
  have e (u : ℝ) :
      J (-u) - J u + I * (∫ y in -u..u, F (line b y)) - I * (∫ y in -u..u, F (line a y)) = 0 :=
    integral_boundary_rect_eq_zero_of_differentiableOn F ⟨a,-u⟩ ⟨b,u⟩
      fun z hz => (hd z hz.1).differentiableWithinAt
  have eq := tendsto_nhds_unique (h.congr' (.of_forall e)) tendsto_const_nhds
  rw [sub_zero,zero_add,sub_eq_zero] at eq
  exact (mul_left_cancel₀ I_ne_zero eq).symm
end
end GLPrime.Eisen.Higher.Barnes
end

-- Barnes.PQSpan
section
namespace GLPrime.Eisen.Higher.Barnes
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Smooth
open scoped Real Classical Topology ComplexConjugate
noncomputable section
open Shape
variable {α₀ : ℝ} [σ₀ : Shape α₀]
abbrev Family := ℂ → ℂ → ℂ
def raise (n : ℕ) (F : Family) : Family := fun s u => (u+n+1)*F s u
inductive Degree : ℕ → Family → Prop
  | scalar {f : ℂ → ℂ} (h : Differentiable ℂ f) : Degree 0 (fun s _ => f s)
  | add {n : ℕ} {F G : Family} (hf : Degree n F) (hg : Degree n G) :
      Degree n (fun s u => F s u + G s u)
  | up {n : ℕ} {F : Family} (hf : Degree n F) : Degree (n+1) F
  | shift {n : ℕ} {F : Family} (hf : Degree n F) : Degree (n+1) (raise n F)
variable {n : ℕ} {F : Family} (hf : Degree n F)
include hf
theorem Degree.scale {f : ℂ → ℂ} (h : Differentiable ℂ f) :
    Degree n (fun s u => f s * F s u) := by
  induction hf with
  | scalar g => exact Degree.scalar (h.mul g)
  | add _ _ h₁ h₂ => simpa only [mul_add] using h₁.add h₂
  | up _ hh => exact hh.up
  | @shift n F _ hh =>
    convert hh.shift using 1
    funext s u
    unfold raise
    ring
theorem Degree.linear {a b : ℂ → ℂ} (ha : Differentiable ℂ a) (hb : Differentiable ℂ b) :
    Degree (n+1) (fun s u => (a s*u + b s)*F s u) := by
  have hc : Differentiable ℂ (fun s => b s - (n+1:ℂ)*a s) :=
    hb.sub (ha.const_mul _)
  convert (hf.shift.scale ha).add ((hf.scale hc).up) using 1
  funext s u
  unfold raise
  ring
theorem Degree.quadratic {a b c : ℂ → ℂ} (ha : Differentiable ℂ a)
    (hb : Differentiable ℂ b) (hc : Differentiable ℂ c) :
    Degree (n+2) (fun s u => (a s*u^2 + b s*u + c s)*F s u) := by
  have ht := (hf.linear ha hb).linear (a:=fun _ => 1) (b:=fun _ => 0) (by fun_prop) (by fun_prop)
  convert ht.add ((hf.scale hc).up.up) using 1
  funext s u
  ring
end
end GLPrime.Eisen.Higher.Barnes
end

-- Barnes.PQBound
section
namespace GLPrime.Eisen.Higher.Barnes
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Smooth
open scoped Real Classical Topology ComplexConjugate
noncomputable section
open Shape
variable {α₀ : ℝ} [σ₀ : Shape α₀]
theorem norm_translate {u : ℂ} (h : |u.re| ≤ 20) (a : ℂ) :
    ‖u+a‖ ≤ (20 + ‖a‖)*size u.im := by
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (norm_size h)
    (le_mul_of_one_le_right (norm_nonneg _) (size_ge _)))
theorem Degree.bound {n : ℕ} {F : Family} (hf : Degree n F) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s u : ℂ, ‖s‖ ≤ R → |u.re| ≤ 20 →
      ‖F s u‖ ≤ C * size u.im^n := by
  induction hf with
  | @scalar f h =>
    obtain ⟨B,hb⟩ := (isCompact_closedBall (0:ℂ) R).exists_bound_of_continuousOn
      h.continuous.continuousOn
    refine ⟨|B|,abs_nonneg _,fun s _ hs _ => ?_⟩
    rw [pow_zero,mul_one]
    exact (hb _ (by simpa using hs)).trans (le_abs_self _)
  | add _ _ h k =>
    obtain ⟨A,ha,h₁⟩ := h
    obtain ⟨B,hb,h₂⟩ := k
    refine ⟨A+B,by positivity,fun s u hs hu => ?_⟩
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h₁ _ _ hs hu) (h₂ _ _ hs hu))
  | up _ h =>
    obtain ⟨A,ha,h₁⟩ := h
    refine ⟨A,ha,fun s u hs hu => ?_⟩
    exact (h₁ s u hs hu).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (size_ge _) (Nat.le_succ _)) ha)
  | @shift n F _ h =>
    obtain ⟨A,ha,h₁⟩ := h
    refine ⟨(20+‖(n:ℂ)+1‖)*A,by positivity,fun s u hs hu => ?_⟩
    rw [raise,norm_mul,add_assoc,pow_succ',mul_mul_mul_comm]
    exact mul_le_mul (norm_translate hu _) (h₁ s u hs hu) (norm_nonneg _)
      (by have := size_pos u.im;positivity)
def mid (s : ℂ) := s+((b₀:ℂ)-a₀)/2
def gap : ℂ := ((a₀:ℂ)+b₀)/2
def d (s u : ℂ) := (u+mid s)^2 - gap^2
def b (u : ℂ) := u^2-(r₀:ℂ)^2
def center (n : ℕ) (s : ℂ) := 2*mid s+n-1
def cubic (n : ℕ) (s u : ℂ) := (u-center n s)*d s (u+n)
def operate (n : ℕ) (F : Family) : Family := fun s u =>
  cubic n s u * F s u - (u+1)*b u*F s (u+1)
end
end GLPrime.Eisen.Higher.Barnes
end

-- Barnes.PQOrder
section
namespace GLPrime.Eisen.Higher.Barnes
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Smooth
open scoped Real Classical Topology ComplexConjugate
noncomputable section
open Shape
variable {α₀ : ℝ} [σ₀ : Shape α₀]
variable {n : ℕ} {F : Family} (hf : Degree n F)
include hf
theorem Degree.increment :
    Degree (n+2) (fun s u => (cubic (n+1) s u - cubic n s u)*F s u) := by
  let a := fun _ : ℂ => (1:ℂ)
  let v := fun s : ℂ => -2*n-4*(mid s)+1
  let w := fun s : ℂ => -3*n^2-8*n*(mid s)-n-5*(mid s)^2-2*(mid s)+gap^2
  convert hf.quadratic (a:=a) (b:=v) (c:=w) (by unfold a;fun_prop)
    (by unfold v;unfold mid;fun_prop) (by unfold w;unfold mid;fun_prop) using 1
  funext s u
  unfold a v w cubic d center
  push_cast
  ring
theorem Degree.increment_shift : Degree (n+2) (fun s u =>
    ((u+n+1)*cubic (n+1) s u - (u+n+2)*cubic n s u)*F s u) := by
  let a := fun s : ℂ => -2*n-4*(mid s)+1
  let v := fun s : ℂ => -4*n^2-8*n*(mid s)-4*n-2*(mid s)^2-8*(mid s)+2*gap^2+1
  let w := fun s : ℂ => -2*n^3-4*n^2*(mid s)-5*n^2-12*n*(mid s)-n+2*(mid s)^3-6*(mid s)^2-(2*gap^2+2)*(mid s)+2*gap^2
  convert hf.quadratic (a:=a) (b:=v) (c:=w) (by unfold a;unfold mid;fun_prop)
    (by unfold v;unfold mid;fun_prop) (by unfold w;unfold mid;fun_prop) using 1
  funext s u
  unfold a v w cubic d center
  push_cast
  ring
theorem Degree.operate : Degree (n+1) (Barnes.operate n F) := by
  induction hf with
  | @scalar f h =>
    let a := fun s : ℂ => -3*(mid s)^2+2*(mid s)+((r₀:ℂ)^2-gap^2)
    let v := fun s : ℂ => -2*(mid s)^3+(mid s)^2+2*gap^2*(mid s)+((r₀:ℂ)^2-gap^2)
    convert (Degree.scalar h).linear (a:=a) (b:=v)
      (by unfold a;unfold mid;fun_prop) (by unfold v;unfold mid;fun_prop) using 1
    funext s u
    unfold Barnes.operate cubic center d b a v
    push_cast
    ring
  | add _ _ h k =>
    convert h.add k using 1
    funext s u
    unfold Barnes.operate
    ring
  | up hf h =>
    convert h.up.add hf.increment using 1
    funext s u
    unfold Barnes.operate
    ring
  | shift hf h =>
    convert h.shift.add hf.increment_shift using 1
    funext s u
    unfold Barnes.operate raise
    push_cast
    ring
end
end GLPrime.Eisen.Higher.Barnes
end

-- Barnes.PQLevel
section
namespace GLPrime.Eisen.Higher.Barnes
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Smooth
open scoped Real Classical Topology ComplexConjugate
noncomputable section
open Shape
variable {α₀ : ℝ} [σ₀ : Shape α₀]
def num : ℕ → Family
  | 0 => fun _ _ => 0
  | 1 => fun s u => 2*(mid s)*u + ((mid s)^2+((r₀:ℂ)^2-gap^2))
  | n+2 => operate (n+1) (num (n+1))
def den (n : ℕ) (s u : ℂ) := ∏ i ∈ range n, d s (u+i)
def coeff (n : ℕ) (s u : ℂ) := amp s u * num n s u / den n s u
def next (n : ℕ) (s u : ℂ) := u * coeff n s u
def Safe (n : ℕ) (u : ℂ) := -(3/4) ≤ u.re ∧ u.re + n ≤ 17/4
theorem safe_band {n : ℕ} {u : ℂ} (h : Safe n u) : Band u :=
  ⟨h.1,by linarith [h.2,Nat.cast_nonneg (α:=ℝ) n]⟩
theorem num_degree (n : ℕ) : Degree n (num n) := by
  induction n with
  | zero => exact Degree.scalar (differentiable_const (0:ℂ))
  | succ n ih =>
    cases n with
    | zero =>
      convert (Degree.scalar (differentiable_const (1:ℂ))).linear
        (a:=fun s => 2*(mid s)) (b:=fun s => (mid s)^2+((r₀:ℂ)^2-gap^2)) (by unfold mid;fun_prop) (by unfold mid;fun_prop) using 1
      funext s u
      rw [num,mul_one]
    | succ n => exact ih.operate
theorem den_succ (n : ℕ) (s u : ℂ) : den (n+1) s u = den n s u * d s (u+n) :=
  prod_range_succ _ _
theorem den_head (n : ℕ) (s u : ℂ) : den (n+1) s u = den n s (u+1) * d s u := by
  rw [den,prod_range_succ',den]
  simp only [Nat.cast_zero,add_zero,Nat.cast_succ,add_comm (1:ℂ),add_assoc]
theorem Safe.dec {n : ℕ} {u : ℂ} (h : Safe (n+1) u) :
    Safe n u ∧ Safe n (u+1) ∧ Safe 1 u := by
  have he := h.2
  push_cast at he
  exact ⟨⟨h.1,by linarith⟩,⟨by simp;linarith [h.1],by simp;linarith⟩,
    h.1,by simp;linarith [Nat.cast_nonneg (α:=ℝ) n]⟩
theorem Safe.term {n : ℕ} {u : ℂ} (h : Safe (n+1) u) : Safe 1 (u+n) := by
  have he := h.2
  push_cast at he
  exact ⟨by simp;linarith [h.1,Nat.cast_nonneg (α:=ℝ) n],by simp;linarith⟩
theorem linear_pos {s u : ℂ} (hs : Region s) (hu : Safe 1 u) :
    1/8 ≤ ((a₀:ℂ)-s-u).re ∧ 1/8 ≤ ((b₀:ℂ)+s+u).re := by
  have he := hu.2
  push_cast at he
  constructor <;> simp <;> linarith [ha₀,hb₀,hu.1,hs.1,hs.2]
theorem d_eq (s u : ℂ) : d s u = -(((a₀:ℂ)-s-u)*((b₀:ℂ)+s+u)) := by
  unfold d gap mid;ring
theorem d_ne {s u : ℂ} (hs : Region s) (hu : Safe 1 u) : d s u ≠ 0 := by
  obtain ⟨h,k⟩ := linear_pos hs hu
  rw [d_eq,neg_ne_zero]
  apply mul_ne_zero <;> intro e
  · rw [e,zero_re] at h;norm_num at h
  rw [e,zero_re] at k;norm_num at k
theorem den_ne {s u : ℂ} {n : ℕ} (hs : Region s) (hu : Safe n u) :
    den n s u ≠ 0 := by
  induction n with
  | zero => simp [den]
  | succ n ih => rw [den_succ];exact mul_ne_zero (ih hu.dec.1) (d_ne hs hu.term)
end
end GLPrime.Eisen.Higher.Barnes
end

-- Barnes.PQDifference
section
namespace GLPrime.Eisen.Higher.Barnes
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Smooth
open scoped Real Classical Topology ComplexConjugate
noncomputable section
open Shape
variable {α₀ : ℝ} [σ₀ : Shape α₀]
variable {s u : ℂ} (hs : Region s)
include hs
theorem amp_step (hu : Safe 1 u) : amp s (u+1) = b u * amp s u / d s u := by
  obtain ⟨h,k⟩ := linear_pos hs hu
  have h₁ : (a₀:ℂ)-s-u ≠ 0 := by intro e;rw [e,zero_re] at h;norm_num at h
  have h₂ : (b₀:ℂ)+s+u ≠ 0 := by intro e;rw [e,zero_re] at k;norm_num at k
  have h₃ : (r₀:ℂ)+u ≠ 0 := by
    intro e;have he := congrArg re e;simp at he;linarith [hu.1,hr₀]
  rw [amp,amp,d_eq,show (a₀:ℂ)+1-s-(u+1) = a₀-s-u by ring,
    show (a₀:ℂ)+1-s-u = (a₀-s-u)+1 by ring,show (r₀:ℂ)+1-(u+1) = r₀-u by ring,
    show (r₀:ℂ)+1-u = (r₀-u)+1 by ring,← add_assoc,← add_assoc,
    Gamma_add_one _ h₁,Gamma_add_one _ h₂,Gamma_add_one _ h₃,
    div_eq_mul_inv _ (Gamma ((r₀:ℂ)-u)),one_div_Gamma_eq_self_mul_one_div_Gamma_add_one]
  rw [show b u = -((r₀+u)*(r₀-u)) by unfold b;ring]
  have hg := Gamma_ne_zero_of_re_pos (s:=(b₀:ℂ)+s+u) (by linarith)
  generalize (a₀:ℂ)-s-u = x at *
  generalize (b₀:ℂ)+s+u = y at *
  generalize (r₀:ℂ)-u = z at *
  field_simp
theorem diff_first (hu : Safe 1 u) : coeff 1 s u = amp s u - amp s (u+1) := by
  have hd := d_ne hs hu
  rw [amp_step hs hu,coeff,show den 1 s u = d s u by simp [den],num,div_eq_iff hd,
    sub_mul,div_mul_cancel₀ _ hd]
  unfold d b
  ring
theorem diff_next {n : ℕ} (hn : 1 ≤ n) (hu : Safe (n+1) u) :
    coeff (n+1) s u = (u-center n s)*coeff n s u - next n s (u+1) := by
  have he : num (n+1) = operate n (num n) := by cases n with
    | zero => omega
    | succ n => rfl
  have h₀ := d_ne hs hu.dec.2.2
  have h₁ := den_ne hs hu.dec.1
  have h₂ := den_ne hs hu.dec.2.1
  have h₃ := den_ne hs hu
  rw [next,coeff,coeff,coeff,he,div_eq_iff h₃,sub_mul]
  conv_rhs =>
    lhs
    rw [den_succ]
  conv_rhs =>
    rhs
    rw [den_head,amp_step hs hu.dec.2.2]
  unfold operate cubic
  field_simp
end
end GLPrime.Eisen.Higher.Barnes
end

-- Barnes.PQDen
section
namespace GLPrime.Eisen.Higher.Barnes
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Smooth
open scoped Real Classical Topology ComplexConjugate
noncomputable section
open Shape
variable {α₀ : ℝ} [σ₀ : Shape α₀]
def fare (R : ℝ) := (9*(1+R))^2
variable {s u : ℂ} {R : ℝ} (hs : Region s) (hr : ‖s‖ ≤ R)
include hr
theorem size_compare (u : ℂ) : size u.im ≤ (1+R)*size (s.im+u.im) := by
  have he : |s.im| ≤ R := (abs_im_le_norm _).trans hr
  have hh := abs_sub (s.im+u.im) s.im
  rw [add_sub_cancel_left] at hh
  have hp : 0 ≤ R := (norm_nonneg _).trans hr
  unfold size
  nlinarith [abs_nonneg (s.im+u.im)]
include hs
theorem d_bound (hu : Safe 1 u) : size u.im ^ 2 ≤ fare R * ‖d s u‖ := by
  obtain ⟨h,k⟩ := linear_pos hs hu
  have hp : 0 ≤ R := (norm_nonneg _).trans hr
  have h₁ := size_norm (by norm_num : (0:ℝ)<1/8) h
  have h₂ := size_norm (by norm_num : (0:ℝ)<1/8) k
  rw [show ((a₀:ℂ)-s-u).im = -(s.im+u.im) by simp;ring,size_neg] at h₁
  rw [show ((b₀:ℂ)+s+u).im = s.im+u.im by simp] at h₂
  have ht := mul_le_mul h₁ h₂ (size_pos _).le (by positivity)
  norm_num at ht
  rw [d_eq,norm_neg,norm_mul,fare]
  apply (pow_le_pow_left₀ (size_pos _).le (size_compare hr u) 2).trans
  rw [mul_pow,sq (size _)]
  apply (mul_le_mul_of_nonneg_left ht (sq_nonneg _)).trans_eq
  ring
theorem den_bound {n : ℕ} (hu : Safe n u) :
    (size u.im ^ n)^2 ≤ fare R ^ n * ‖den n s u‖ := by
  induction n with
  | zero => simp [den]
  | succ n ih =>
    have hh := d_bound hs hr hu.term
    rw [add_im,natCast_im,add_zero] at hh
    rw [den_succ,norm_mul,pow_succ (size u.im) n,mul_pow,pow_succ (fare R) n,mul_mul_mul_comm]
    exact mul_le_mul (ih hu.dec.1) hh (sq_nonneg _) (by unfold fare;positivity)
omit hs hr in
theorem coeff_bound (n : ℕ) (R : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ s u : ℂ, Region s → ‖s‖ ≤ R → Safe n u →
      ‖coeff n s u‖ * size u.im ^ n ≤ A * ‖amp s u‖ := by
  obtain ⟨C,hc,ht⟩ := (num_degree n).bound R
  refine ⟨C*fare R^n,by unfold fare;positivity,fun z v hz hn hv => ?_⟩
  have he := ht z v hn (by rw [abs_le];constructor <;> linarith [hv.1,(safe_band hv).2])
  have hf := den_bound hz hn hv
  have hi := den_ne hz hv
  rw [coeff,norm_div,norm_mul,div_mul_eq_mul_div,div_le_iff₀ (norm_pos_iff.mpr hi)]
  have := size_pos v.im
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (norm_nonneg _))
    (by positivity)).trans
  convert mul_le_mul_of_nonneg_left hf (show 0 ≤ C*‖amp z v‖ by positivity) using 1 <;> ring
end
end GLPrime.Eisen.Higher.Barnes
end

-- Barnes.PQGain
section
namespace GLPrime.Eisen.Higher.Barnes
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Smooth
open scoped Real Classical Topology ComplexConjugate
noncomputable section
open Shape
variable {α₀ : ℝ} [σ₀ : Shape α₀]
theorem gain {s : ℝ} (hs : Initial s) {n : ℕ} (hn : 1 ≤ n) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ u : ℂ, Safe n u → u.re ≤ 1/4 →
      ‖coeff n s u‖ * size u.im ^ 4 ≤ A ∧ ‖next n s u‖ * size u.im ^ 3 ≤ 20*A := by
  obtain ⟨C,hc⟩ := exists_cost
  obtain ⟨B,hb,ht⟩ := coeff_bound n ‖(s:ℂ)‖
  refine ⟨B*price C,mul_nonneg hb (price_nn _),fun u hu hl => ?_⟩
  have he := ht s u (of_initial hs) le_rfl hu
  have h₁ := hc.initial hs hu.1 (by linarith)
  have hx := size_pos u.im
  have h₂ : ‖coeff n s u‖ * size u.im ^ 4 ≤ B*price C := by
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (size_ge u.im)
      (show 4 ≤ n+3 by omega)) (norm_nonneg _)).trans
    rw [pow_add,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right he (by positivity)).trans
      (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left h₁ hb)
  refine ⟨h₂,?_⟩
  have hd := norm_size (z:=u) (by rw [abs_le];constructor <;>linarith [hu.1])
  rw [next,norm_mul]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd
    (norm_nonneg _)) (by positivity)).trans
  convert mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 20) using 1
  ring
end
end GLPrime.Eisen.Higher.Barnes
end

-- Barnes.PQFinal
section
namespace GLPrime.Eisen.Higher.Barnes
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Smooth
open scoped Real Classical Topology ComplexConjugate
noncomputable section
open Shape
variable {α₀ : ℝ} [σ₀ : Shape α₀]
theorem final_safe {u : ℂ} (h : u.re = -(3/4)) : Safe 5 u :=
  ⟨h.ge,by rw [h];norm_num⟩
theorem size_add {s : ℂ} {R : ℝ} (hr : ‖s‖ ≤ R) (t : ℝ) :
    size (s.im+t) ≤ (1+R)*size t := by
  have he := (abs_im_le_norm _).trans hr
  have hp := (norm_nonneg _).trans hr
  unfold size
  nlinarith [abs_nonneg t,abs_add_le s.im t]
theorem amp_final (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s u : ℂ, Region s → ‖s‖ ≤ R → u.re = -(3/4) →
      ‖amp s u‖ ≤ C := by
  obtain ⟨C,hc⟩ := exists_cost
  have hp := hc.pos
  have hc₀ := cap_pos
  have hx := cap_r
  have hy := cap_b
  have hrr := hr₀
  have hl := ha₀
  have huu := hb₀
  refine ⟨(C*cap^2*(1+R)^2)*(9^2*C),by positivity,fun s u hs hr hu => ?_⟩
  have h₁ := hc.loss (z:=(a₀:ℂ)+1-s-u) (w:=(b₀:ℂ)+s+u) 2
    (by simp;linarith [hs.2]) (by simp;linarith [hs.1]) (by simp;linarith [hs.1])
    (by simp;linarith [hs.2]) (by simp;ring)
  have h₂ := hc.save (z:=(r₀:ℂ)+u) (w:=(r₀:ℂ)+1-u) 2 (by simp;linarith) (by simp;linarith)
    (by simp;linarith) (by simp)
  rw [show ((b₀:ℂ)+s+u).im = s.im+u.im by simp] at h₁
  rw [show ((r₀:ℂ)+u).im = u.im by simp] at h₂
  have he := h₁.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (size_pos _).le (size_add hr u.im) 2) (by positivity))
  have := size_pos u.im
  rw [amp,norm_mul]
  apply le_of_mul_le_mul_right _ (pow_pos this 2)
  convert mul_le_mul he h₂ (by positivity) (by positivity) using 1 <;> ring
end
end GLPrime.Eisen.Higher.Barnes
end

-- Barnes.Rapid
section
namespace GLPrime.Eisen.Higher.Barnes
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Smooth
open scoped Real Classical Topology ComplexConjugate
noncomputable section
variable {w s z : ℂ} {F : ℂ → ℂ} {a C : ℝ}
open Shape
variable {α₀ : ℝ} [σ₀ : Shape α₀]
structure Rapid (J : Family) : Prop where
  diff : ∀ {s u}, Region s → Band u →
    DifferentiableAt ℂ (J s) u ∧ DifferentiableAt ℂ (fun z => J z u) s
  small : ∀ {s u}, Region s → Band u → ‖J s u‖ * size u.im ^ 10 ≤ 1
class Frame (β : outParam ℝ) [Shape β] (J : outParam Family) where
  sense : ℝ
  orient : sense = 1 ∨ sense = -1
  mode : J = amp ∧ sense = 1 ∨ Rapid J
variable {J₀ : Family} [T₀ : Frame α₀ J₀]
def coreAmp : Family := (fun _ : Frame α₀ J₀ => J₀) T₀
def ε₀ := T₀.sense
lemma ε_or : ε₀ = 1 ∨ ε₀ = -1 := T₀.orient
lemma ε_abs : |ε₀| = 1 := by rcases ε_or with he|he <;> simp [he]
lemma ε_norm : ‖(ε₀:ℂ)‖ = 1 := by rw [norm_real,Real.norm_eq_abs,ε_abs]
theorem core_mode : coreAmp = amp ∧ ε₀ = 1 ∨ Rapid coreAmp := T₀.mode
def coreFactor (s u : ℂ) (y : ℝ) :=
  Gamma u * coreAmp s u * Complex.sin (π*u/2 - (ε₀*y-δ₀:ℝ)) * (y:ℂ)^(-u)
def coreH (s : ℂ) (y : ℝ) := ∫ t, coreFactor s (along t) y
lemma core_diff {u : ℂ} (hs : Region s) (hu : Band u) :
    DifferentiableAt ℂ (coreAmp s) u ∧ DifferentiableAt ℂ (fun z => coreAmp z u) s := by
  rcases core_mode with he|h
  · rw [he.1];exact amp_diff hs hu
  exact h.diff hs hu
lemma Cost.core_initial (hc : Cost C) {x : ℝ} {u : ℂ} (hs : Initial x)
    (h : -(3/4) ≤ u.re) (h' : u.re ≤ 3/2) :
    ‖coreAmp x u‖ * size u.im ^ 3 ≤ price C := by
  rcases core_mode with he|hh
  · rw [he.1];exact hc.initial hs h h'
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (size_ge _)
    (show 3 ≤ 10 by decide)) (norm_nonneg _)).trans
  apply (hh.small (of_initial hs) ⟨h,by linarith⟩).trans
  exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ cap_one) hc.1)
def step : ℕ → Family
  | 0 => fun _ _ => 0
  | 1 => fun s u => coreAmp s u - ε₀ * coreAmp s (u+1)
  | n+2 => fun s u => (u-center (n+1) s) * step (n+1) s u - ε₀ * ((u+1)*step (n+1) s (u+1))
lemma step_succ {n : ℕ} (hn : 1 ≤ n) (s u : ℂ) :
    step (n+1) s u = (u-center n s) * step n s u - ε₀ * ((u+1)*step n s (u+1)) := by
  cases n with
  | zero => omega
  | succ n => rfl
lemma regular_step (h : coreAmp = amp ∧ ε₀ = 1) {n : ℕ} (hn : 1 ≤ n) {u : ℂ} (hs : Region s)
    (hu : Safe n u) : step n s u = coeff n s u := by
  induction n generalizing u with
  | zero => omega
  | succ n ih =>
    by_cases hz : n = 0
    · subst n
      rw [diff_first hs hu]
      simp only [step,h.1,h.2,ofReal_one,one_mul]
    rw [step_succ (by omega),h.2,ofReal_one,one_mul,diff_next hs (by omega) hu,next,ih (by omega) hu.dec.1,
      ih (by omega) hu.dec.2.1]
lemma step_diff {n : ℕ} {u : ℂ} (hs : Region s) (hu : Safe n u) :
    DifferentiableAt ℂ (step n s) u ∧ DifferentiableAt ℂ (fun z => step n z u) s := by
  induction n generalizing u with
  | zero => simp only [step];constructor <;> fun_prop
  | succ n ih =>
    by_cases hz : n = 0
    · subst n
      obtain ⟨h₁,h₂⟩ := core_diff hs (safe_band hu)
      obtain ⟨h₃,h₄⟩ := core_diff hs (safe_band (n:=0) hu.dec.2.1)
      rw [step]
      exact ⟨h₁.sub ((h₃.comp u (by fun_prop : DifferentiableAt ℂ (fun v => v+1) u)).const_mul _),h₂.sub (h₄.const_mul _)⟩
    obtain ⟨a,b⟩ := ih hu.dec.1
    obtain ⟨c,d⟩ := ih hu.dec.2.1
    have hstep : step (n+1) = fun x v => (v-center n x) * step n x v - ε₀ * ((v+1)*step n x (v+1)) := by
      funext x v
      exact step_succ (by omega) _ _
    rw [hstep]
    have he : DifferentiableAt ℂ (fun v => step n s (v+1)) u :=
      c.comp u (by fun_prop : DifferentiableAt ℂ (fun v => v+1) u)
    constructor <;> unfold center mid <;> fun_prop
end
end GLPrime.Eisen.Higher.Barnes
end

-- Trace.Arch
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Trace
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped FourierTransform
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectral (mult mult_strip)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {K a : ℕ}
open Spectral (liftWave lifted_norm)
open Weyl (E E_norm)
theorem tp_ne : tp ≠ 0 := by rw [tp_cast];exact ofReal_ne_zero.mpr (by positivity)
def rank : ℝ := data.k - 1
def archR (p : Bool) (u : ℂ) := if p then Gammaℝ u else Gammaℝ (u+1)
def trig (p : Bool) (u : ℂ) :=
  if p then Complex.cos (π*u/2) else Complex.sin (π*u/2)
theorem arch_eq (p : Bool) (u : ℂ) :
    Edge.factor (Voronoi.arch p) u = archR p u * Gammaℂ (rank+u) := by
  have hk := data.form.weight
  rw [← Gammaℝ_mul_Gammaℝ_add_one,Voronoi.arch,Edge.factor,Fin.prod_univ_three]
  have he : u + ((↑(2*(data.k-1):ℕ)):ℂ)/2 = rank + u := by
    rw [rank,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ data.k),Nat.cast_one,Nat.cast_ofNat]
    push_cast;ring
  have ht : u + ((↑(2*data.k:ℕ)):ℂ)/2 = rank+u+1 := by
    rw [rank,Nat.cast_mul,Nat.cast_ofNat]
    push_cast;ring
  rw [show Adjoint.params data.k (!p) 2 = 2*data.k by rfl,
    show Adjoint.params data.k (!p) 1 = 2*(data.k-1) by rfl,he,ht,mul_assoc]
  cases p <;> norm_num [Adjoint.params,archR]
theorem arch_real {u : ℂ} (hu : 0 < u.re) (p : Bool) :
    archR p u * (archR p (1-u))⁻¹ = Gammaℂ u * trig p u := by
  have hh : ∀ n : ℕ, u ≠ -n := by
    intro n h
    rw [h,neg_re,natCast_re] at hu
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  cases p
  · have h : Gammaℝ (u+1) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp;linarith)
    simp only [archR,trig,Bool.false_eq_true,ite_false]
    rw [show 1-u+1 = 2-u by ring,inv_Gammaℝ_two_sub hh]
    rw [mul_comm _ (_ * _),mul_assoc,inv_mul_cancel₀ h,mul_one]
  have h := Gammaℝ_ne_zero_of_re_pos hu
  simp only [archR,trig,ite_true]
  rw [inv_Gammaℝ_one_sub hh,mul_comm _ (_ * _),mul_assoc,inv_mul_cancel₀ h,mul_one]
theorem mult_eq {u : ℂ} (hu : 0 < u.re) (p : Bool) :
    mult p (u-1/2) = Gammaℂ u * trig p u * (Gammaℂ (rank+u) / Gammaℂ (rank+1-u)) := by
  rw [mult,GLPrime.Smooth.Smoothed.transform,show (1:ℂ)/2+(u-1/2) = u by ring,show (1:ℂ)/2 - (u-1/2) = 1-u by ring,
    arch_eq,arch_eq,mul_inv,mul_mul_mul_comm,arch_real hu,
    show (rank:ℂ)+(1-u) = rank+1-u by ring,div_eq_mul_inv]
theorem arch_ratio (u : ℂ) :
    Gammaℂ (rank+u) / Gammaℂ (rank+1-u) =
    tp ^ (1 - 2*u) * (Gamma (rank+u) / Gamma (rank+1-u)) := by
  rw [Gammaℂ_def,Gammaℂ_def,mul_div_mul_comm,mul_div_mul_left _ _ (by norm_num : (2:ℂ) ≠ 0)]
  rw [← cpow_sub _ _ (show (2:ℂ)*π ≠ 0 from tp_ne),
    show -((rank:ℂ)+u) - -(rank+1-u) = 1-2*u by ring]
  rfl
theorem mult_expand {u : ℂ} (hu : 0 < u.re) (p : Bool) :
    mult p (u-1/2) =
      2 * tp ^ (1 - 3*u) * Gamma u * (Gamma (rank+u) / Gamma (rank+1-u)) * trig p u := by
  rw [mult_eq hu,arch_ratio,Gammaℂ_def,
    show (1:ℂ)-3*u= -u+(1-2*u) by ring,cpow_add _ _ tp_ne,tp]
  ring
end GLPrime.Eisen.Higher.Trace
end
end

-- Trace.Ray
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Trace
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped FourierTransform
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectral (mult mult_strip)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {K a : ℕ}
open Spectral (liftWave lifted_norm)
open Weyl (E E_norm)
open Hankel
variable {A B R : ℂ} {T V Z : ℝ}
def ee (z : ℂ) := cexp (2 * π * I * z)
lemma ee_unit (t : ℝ) : ‖ee t‖ = 1 := by simp [ee,norm_exp]
lemma ee_add (a b : ℂ) : ee (a+b) = ee a * ee b := by rw [ee,ee,ee,mul_add,exp_add]
lemma ee_cont : Continuous ee := by unfold ee;fun_prop
def ray (t : ℝ) : ℂ := 1 - I*t
def rate (t : ℝ) : ℂ := 2*π / ray t
section
variable (t : ℝ)
@[simp] theorem ray_re : (ray t).re = 1 := by simp [ray]
theorem ray_ne : ray t ≠ 0 := by intro h;simpa [h] using ray_re t
theorem ray_norm : ‖ray t‖^2 = 1 + t^2 := by
  rw [← normSq_eq_norm_sq,normSq_apply]
  simp [ray]
  ring
theorem ray_lower : 1 ≤ ‖ray t‖ := by simpa using re_le_norm (ray t)
theorem rate_re : (rate t).re = 2*π / (1+t^2) := by
  rw [rate,div_re,normSq_eq_norm_sq,ray_norm]
  simp
theorem rate_pos : 0 < (rate t).re := by rw [rate_re];positivity
lemma ray_neg : ray (-t) = conj (ray t) := by simp [ray]
lemma ray_cnorm : ‖ray (-t)‖ = ‖ray t‖ := by rw [ray_neg,norm_conj]
lemma ray_pos : 0 < ‖ray t‖ := norm_pos_iff.mpr (ray_ne _)
lemma ray_add : ray t + ray (-t) = 2 := by simp [ray];ring
end
lemma ray_cont : Continuous ray := by unfold ray;fun_prop
lemma rate_cont : Continuous rate :=
  (continuous_const (y:=2*(π:ℂ))).div ray_cont ray_ne
theorem cpow_factor {z : ℂ} (hz : z ≠ 0) {x : ℝ} (hx : 0 < x) (a : ℂ) :
    ((x:ℂ) * z)^a = (x:ℂ)^a * z^a := by
  have h := ofReal_ne_zero.mpr hx.ne'
  rw [cpow_def_of_ne_zero (mul_ne_zero h hz),cpow_def_of_ne_zero h,cpow_def_of_ne_zero hz,
    log_ofReal_mul hx hz,ofReal_log hx.le,add_mul,exp_add]
theorem bracket_int {r : ℝ} (hr : r < -(1/2:ℝ)) :
    Integrable (fun t : ℝ => (1+t^2)^r) := by
  have hh : (Module.finrank ℝ ℝ:ℝ) < -2*r := by simp;linarith
  have h := integrable_rpow_neg_one_add_norm_sq (μ:=volume) hh
  simpa only [show -(-2*r)/2 = r by ring,Real.norm_eq_abs,sq_abs] using h
theorem ray_rpow {b : ℝ} (hb : 1 < b) :
    Integrable (fun t : ℝ => ‖ray t‖ ^ (-b)) := by
  convert (bracket_int (r:=-b/2) (by linarith)) using 1
  funext t
  rw [← ray_norm,← Real.rpow_natCast,← Real.rpow_mul (norm_nonneg _)]
  norm_num
  ring_nf
theorem cpow_upper (z a : ℂ) :
    ‖z^a‖ ≤ ‖z‖ ^ a.re * Real.exp (π*|a.im|) := by
  apply (norm_cpow_le z a).trans
  rw [div_eq_mul_inv,← Real.exp_neg]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  refine (neg_le_abs _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_arg_le_pi _) (abs_nonneg _)
theorem ray_pow {b : ℂ} (hb : 1 < b.re) :
    Integrable (fun t => ray t ^ (-b)) := by
  have hm : Measurable (fun t => ray t ^ (-b)) := by unfold ray;fun_prop
  refine ((ray_rpow hb).mul_const (Real.exp (π*|(-b).im|))).mono'
    hm.aestronglyMeasurable (.of_forall fun t => ?_)
  exact cpow_upper (ray t) (-b)
lemma rate_power (b : ℂ) (t : ℝ) :
    rate t ^ (-b) = tp ^ (-b) * ray t ^ b := by
  change (tp / ray t)^(-b) = _
  rw [tp_cast,div_eq_mul_inv,cpow_factor (inv_ne_zero (ray_ne _)) (by positivity),
    inv_cpow _ _ (slitPlane_arg_ne_pi (mem_slitPlane_iff.mpr (.inl (by rw [ray_re];norm_num)))),
    cpow_neg (ray t) b,inv_inv]
theorem tp_pos : 0 < tp.re := by rw [tp_cast,ofReal_re];positivity
end GLPrime.Eisen.Higher.Trace
end
end

-- Trace.Pulse
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Trace
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped FourierTransform
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectral (mult mult_strip)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {K a : ℕ}
open Spectral (liftWave lifted_norm)
open Weyl (E E_norm)
open Hankel
variable {A B R : ℂ} {T V Z : ℝ}
def pulse (b : ℂ) := (Set.Ioi (0:ℝ)).indicator (euler b tp)
theorem pulse_int {b : ℂ} (hb : 0 < b.re) : Integrable (pulse b) :=
  (euler_int hb tp_pos).integrable_indicator measurableSet_Ioi
lemma pulse_cont (hb : 1 < B.re) : Continuous (pulse B) := by
  have he : pulse B = fun t : ℝ => euler B tp (max t 0) := by
    funext t
    by_cases ht : 0 < t
    · rw [pulse,Set.indicator_of_mem (Set.mem_Ioi.mpr ht),max_eq_left ht.le]
    have hz : B-1 ≠ 0 := by
      intro h
      rw [sub_eq_zero.mp h,one_re] at hb;linarith
    rw [pulse,Set.indicator_of_notMem (mt Set.mem_Ioi.mp ht),max_eq_right (le_of_not_gt ht),
      euler,ofReal_zero,zero_cpow hz,zero_mul]
  rw [he]
  unfold euler
  apply Continuous.mul _ (by fun_prop)
  apply continuous_iff_continuousAt.mpr
  intro t
  have ht : ContinuousAt (fun v : ℝ => (↑(max v 0):ℂ)) t := by fun_prop
  exact (Complex.continuousAt_cpow_const_of_re_pos (.inl (show 0 ≤ ((max t 0:ℝ):ℂ).re by simp))
    (show 0 < (B-1).re by simp;linarith)).comp (f:=fun v : ℝ => (↑(max v 0):ℂ)) ht
theorem pulse_inverse {b : ℂ} (hb : 0 < b.re) (t : ℝ) :
    𝓕⁻ (pulse b) t = (tp^(-b) * Gamma b) * ray t ^ (-b) := by
  have hp : 0 < (tp * ray t).re := by rw [tp_cast,mul_re];simpa using (show 0 < 2*π by positivity)
  have h : 𝓕⁻ (pulse b) t = laplace b (tp * ray t) := by
    rw [Real.fourierInv_eq',laplace,← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ Set.Ioi (0:ℝ)
    · rw [pulse,Set.indicator_of_mem hx,Set.indicator_of_mem hx,smul_eq_mul,Real.inner_apply,
        euler,euler,mul_left_comm,← exp_add]
      congr 2
      unfold ray tp
      push_cast
      ring
    rw [pulse,Set.indicator_of_notMem hx,Set.indicator_of_notMem hx,smul_zero]
  rw [h,laplace_eq hb hp,tp_cast,cpow_factor (ray_ne _) (by positivity)]
  ring
theorem inverse_int {b : ℂ} (hb : 1 < b.re) : Integrable (𝓕⁻ (pulse b)) := by
  have hp : 0 < b.re := one_pos.trans hb
  rw [funext (pulse_inverse hp)]
  exact (ray_pow hb).const_mul _
def character (T t : ℝ) := ee (↑(-(T*t):ℝ))
theorem character_norm (T t : ℝ) : ‖character T t‖ = 1 := ee_unit _
theorem character_cont (T : ℝ) : Continuous (character T) :=
  ee_cont.comp (by fun_prop : Continuous fun t => (↑(-(T*t):ℝ) : ℂ))
lemma character_add (T R t : ℝ) : character (T+R) t = character T t * character R t := by
  simp only [character,add_mul,neg_add,ofReal_add,ee_add]
theorem fourier_value (f : ℝ → ℂ) (T : ℝ) :
    𝓕 f T = ∫ t : ℝ, f t * character T t := by
  rw [Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with t
  rw [Real.inner_apply,smul_eq_mul,character,ee]
  push_cast
  ring_nf
theorem inverse_value {b : ℂ} (hb : 1 < b.re) (T : ℝ) :
    (tp^(-b) * Gamma b) * (∫ t : ℝ, ray t ^ (-b) * character T t) = pulse b T := by
  have hp : 0 < b.re := one_pos.trans hb
  have hi : Integrable (𝓕 (pulse b)) := by
    refine (inverse_int hb).comp_neg.congr (.of_forall fun t => ?_)
    simp [Real.fourierInv_eq_fourier_neg]
  have he := (pulse_int hp).fourier_fourierInv_eq hi (pulse_cont hb).continuousAt (v:=T)
  rw [fourier_value,funext (pulse_inverse hp)] at he
  simp_rw [mul_assoc (tp^(-b) * Gamma b),integral_const_mul] at he
  exact he
theorem ray_fourier {b : ℂ} (hb : 1 < b.re) (T : ℝ) :
    (∫ t : ℝ, ray t ^ (-b) * character T t) = tp^b * pulse b T / Gamma b := by
  have hp : 0 < b.re := one_pos.trans hb
  have hs := inverse_value hb T
  rw [cpow_neg] at hs
  have ht : tp ^ b ≠ 0 := cpow_ne_zero_iff.mpr (.inl tp_ne)
  rw [eq_div_iff (Gamma_ne_zero_of_re_pos hp),← hs]
  field_simp
end GLPrime.Eisen.Higher.Trace
end
end

-- Trace.Pair
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Trace
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped FourierTransform
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectral (mult mult_strip)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {K a : ℕ}
open Spectral (liftWave lifted_norm)
open Weyl (E E_norm)
open Hankel
variable {A B R : ℂ} {T V Z : ℝ}
def overlap (A B : ℂ) (T : ℝ) := ∫ r : ℝ, pulse B r * pulse A (T+r)
def meeting (A B : ℂ) (T t r : ℝ) :=
  pulse B r * (ray t ^ (-A) * character (T+r) t)
lemma meeting_int (ha : 1 < A.re) (hb : 0 < B.re) (T : ℝ) :
    Integrable (Function.uncurry (meeting A B T)) (volume.prod volume) := by
  have hm : Measurable (Function.uncurry (meeting A B T)) := by
    have hp : Measurable (pulse B) := (euler_meas _ _).indicator measurableSet_Ioi
    unfold Function.uncurry meeting character
    have := ee_cont.measurable
    have := ray_cont.measurable
    fun_prop
  refine ((ray_pow ha).norm.mul_prod (pulse_int hb).norm).mono' hm.aestronglyMeasurable ?_
  filter_upwards with a
  simp only [Function.uncurry,meeting,norm_mul,character_norm,mul_one]
  exact le_of_eq (mul_comm ..)
theorem receive (hb : 0 < B.re) (A : ℂ) (T t : ℝ) :
    (∫ r : ℝ, meeting A B T t r) =
      (tp^(-B)*Gamma B)*(ray t ^ (-A)*ray (-t)^(-B) * character T t) := by
  have hh : ∫ r : ℝ, pulse B r * character r t = 𝓕⁻ (pulse B) (-t) := by
    rw [Real.fourierInv_eq']
    refine integral_congr_ae (.of_forall fun r => ?_)
    dsimp only
    rw [character,ee,smul_eq_mul,Real.inner_apply]
    push_cast;ring_nf
  calc
    _ = (ray t ^ (-A) * character T t) * ∫ r : ℝ, pulse B r * character r t := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun r => ?_)
      dsimp only
      rw [meeting,character_add]
      ring
    _ = _ := by rw [hh,pulse_inverse hb];ring
theorem deliver (ha : 1 < A.re) (B : ℂ) (T r : ℝ) :
    (∫ t : ℝ, meeting A B T t r) =
      (tp^A/Gamma A)*(pulse B r * pulse A (T+r)) := by
  unfold meeting
  rw [integral_const_mul,ray_fourier ha]
  ring
theorem ray_pair (ha : 1 < A.re) (hb : 0 < B.re) (T : ℝ) :
    (∫ t : ℝ, ray t^(-A) * ray (-t)^(-B) * character T t) =
    tp^(A+B)/(Gamma A*Gamma B) * overlap A B T := by
  have hh := integral_integral_swap (meeting_int ha hb T)
  simp_rw [receive hb,deliver ha,integral_const_mul] at hh
  have hn := Gamma_ne_zero_of_re_pos hb
  have ht := cpow_ne_zero_iff.mpr (.inl tp_ne : tp ≠ 0 ∨ B = 0)
  rw [cpow_add _ _ tp_ne,overlap]
  rw [cpow_neg] at hh
  apply mul_left_cancel₀ (mul_ne_zero (inv_ne_zero ht) hn)
  rw [hh]
  field_simp
end GLPrime.Eisen.Higher.Trace
end
end

-- Trace.Decay
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Trace
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped FourierTransform
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectral (mult mult_strip)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {K a : ℕ}
open Spectral (liftWave lifted_norm)
open Weyl (E E_norm)
open Hankel
variable {A B R : ℂ} {T V Z : ℝ}
open Quartic.Band (tail tail_int tail_full tail_nn)
def pulsePrice (m : ℕ) : ℝ := m.factorial + 1
lemma pulsePrice_pos (m : ℕ) : 0 < pulsePrice m := by unfold pulsePrice;positivity
lemma exp_major (h : 0 ≤ V) (hv : V ≤ m) (ht : 0 < T) :
    T ^ V ≤ pulsePrice m * Real.exp T := by
  have he : 1 ≤ Real.exp T := Real.one_le_exp ht.le
  have hp : (1:ℝ) ≤ pulsePrice m := by unfold pulsePrice;linarith [Nat.cast_nonneg (α:=ℝ) m.factorial]
  rcases le_total T 1 with ht'|ht'
  · exact (Real.rpow_le_one ht.le ht' h).trans (one_le_mul_of_one_le_of_one_le hp he)
  apply (Real.rpow_le_rpow_of_exponent_le ht' hv).trans
  rw [Real.rpow_natCast]
  have hm := (div_le_iff₀ (by positivity : (0:ℝ) < m.factorial)).mp (Real.pow_div_factorial_le_exp T ht.le m)
  rw [pulsePrice]
  nlinarith
lemma pulse_decay (ha : 1 ≤ A.re) (hm : A.re ≤ m) (t : ℝ) :
    ‖pulse A t‖ ≤ pulsePrice m * Real.exp (-(2*t)) := by
  by_cases ht : 0 < t
  · rw [pulse,Set.indicator_of_mem (Set.mem_Ioi.mpr ht),euler_norm _ _ ht,decay,tp_cast,ofReal_re]
    apply (mul_le_mul_of_nonneg_right (exp_major (by linarith : 0 ≤ A.re - 1) (by linarith : A.re - 1 ≤ m) ht)
      (Real.exp_pos _).le).trans
    rw [mul_assoc,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (pulsePrice_pos _).le
    apply Real.exp_le_exp.mpr
    nlinarith [Real.pi_gt_three]
  rw [pulse,Set.indicator_of_notMem (mt Set.mem_Ioi.mp ht),norm_zero]
  exact mul_nonneg (pulsePrice_pos _).le (Real.exp_pos _).le
lemma double_decay (ha : 1 ≤ A.re) (ha' : A.re ≤ m) (hb : 1 ≤ B.re) (hb' : B.re ≤ m)
    (T r : ℝ) : ‖pulse B r * pulse A (T+r)‖ ≤ pulsePrice m^2 * tail T * tail r := by
  by_cases hr : 0 < r
  swap
  · rw [pulse,Set.indicator_of_notMem (mt Set.mem_Ioi.mp hr),zero_mul,norm_zero]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (tail_nn _)) (tail_nn _)
  by_cases hs : 0 < T+r
  swap
  · rw [show pulse A (T+r) = 0 from Set.indicator_of_notMem (mt Set.mem_Ioi.mp hs) _,mul_zero,norm_zero]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (tail_nn _)) (tail_nn _)
  rw [norm_mul]
  apply (mul_le_mul (pulse_decay hb hb' r) (pulse_decay ha ha' (T+r)) (norm_nonneg _)
    (mul_nonneg (pulsePrice_pos _).le (Real.exp_pos _).le)).trans
  rw [mul_mul_mul_comm,← sq,tail,tail, mul_assoc (pulsePrice m^2),← Real.exp_add,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [abs_of_pos hr,Real.exp_le_exp]
  rcases le_total T 0 with h|h
  · rw [abs_of_nonpos h];linarith
  rw [abs_of_nonneg h];linarith
theorem overlap_bound (ha : 1 ≤ A.re) (ha' : A.re ≤ m) (hb : 1 ≤ B.re) (hb' : B.re ≤ m)
    (T : ℝ) : ‖overlap A B T‖ ≤ pulsePrice m^2 * 2 * tail T := by
  refine le_trans (norm_integral_le_of_norm_le (tail_int.const_mul (pulsePrice m^2*tail T))
    (.of_forall (double_decay ha ha' hb hb' T))) ?_
  rw [integral_const_mul,tail_full,mul_right_comm]
lemma pulse_diff (t : ℝ) : Differentiable ℂ (fun z => pulse z t) := by
  by_cases ht : 0 < t
  · simp only [pulse,Set.indicator_of_mem (Set.mem_Ioi.mpr ht),euler]
    exact (((show Differentiable ℂ (fun z : ℂ => z-1) by fun_prop)).const_cpow
      (.inl (ofReal_ne_zero.mpr ht.ne'))).mul_const _
  simp only [pulse,Set.indicator_of_notMem (mt Set.mem_Ioi.mp ht)]
  exact differentiable_const _
theorem overlap_diff (ha : 1 < A.re) (hb : 1 ≤ B.re) (T : ℝ) :
    DifferentiableAt ℂ (fun z => overlap z B T) A := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max A.re B.re)
  obtain ⟨ha',hb'⟩ := max_lt_iff.mp hm
  let U := {z : ℂ | 1 < z.re ∧ z.re < m}
  have hu : IsOpen U := (isOpen_lt (continuous_const (y:=(1:ℝ))) continuous_re).inter
    (isOpen_lt continuous_re (continuous_const (y:=(m:ℝ))))
  have hp (z : ℂ) : Measurable (pulse z) := (euler_meas _ _).indicator measurableSet_Ioi
  exact Arch.integral_holo (F:=fun z r => pulse B r * pulse z (T+r)) hu ⟨ha,ha'⟩
    (fun z => ((hp B).mul ((hp z).comp (measurable_const.add measurable_id))).aestronglyMeasurable)
    (.of_forall (fun r => ((pulse_diff (T+r)).const_mul (pulse B r)).differentiableOn))
    (tail_int.const_mul (pulsePrice m^2*tail T))
    (.of_forall (fun r z hz => double_decay hz.1.le hz.2.le hb hb'.le _ _))
end GLPrime.Eisen.Higher.Trace
end
end

-- Trace.Mellin
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Trace
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped FourierTransform
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectral (mult mult_strip)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {K a : ℕ}
open Spectral (liftWave lifted_norm)
open Weyl (E E_norm)
open Hankel
variable {A B R : ℂ} {T V Z : ℝ}
open Quartic.Band (tail tail_int tail_full tail_nn)
def drop (A : ℂ) (t x : ℝ) := cexp (-A*x) * cexp (-(rate t * E (-x)))
theorem drop_cont (A : ℂ) : Continuous (Function.uncurry (drop A)) := by
  have := rate_cont
  unfold Function.uncurry drop E;fun_prop
lemma drop_exp (A B : ℂ) (t x : ℝ) :
    drop A t x * cexp (B*x) = drop (A-B) t x := by
  rw [drop,drop,mul_right_comm,← exp_add]
  ring_nf
lemma drop_euler (A : ℂ) (t x : ℝ) :
    drop A t (-x) = Real.exp x • euler A (rate t) (Real.exp x) := by
  rw [drop,neg_neg,euler,real_smul,E,← mul_assoc,cpow_def_of_ne_zero
    (ofReal_ne_zero.mpr (Real.exp_pos x).ne'),← ofReal_log (Real.exp_pos x).le,Real.log_exp,
    ofReal_neg,neg_mul_neg,ofReal_exp,← exp_add (x:ℂ)]
  ring_nf
lemma drop_int (ha : 0 < A.re) (t : ℝ) : Integrable (drop A t) := by
  have hi := (integrable_comp_exp _).mpr (euler_int ha (rate_pos t))
  simp_rw [← drop_euler] at hi
  simpa only [neg_neg] using hi.comp_neg
lemma drop_value (ha : 0 < A.re) (t : ℝ) : ∫ x, drop A t x = tp^(-A) * ray t^A * Gamma A := by
  rw [← integral_neg_eq_self,← rate_power,← laplace_eq ha (rate_pos _),laplace,← integral_comp_exp]
  exact integral_congr_ae (.of_forall (drop_euler A t))
lemma drop_norm (A : ℂ) (t x : ℝ) : ‖drop A t x‖ =
    Real.exp (-A.re*x) * Real.exp (-((rate t).re*Real.exp (-x))) := by
  simp only [drop,E,norm_mul,norm_exp,mul_re,neg_re,neg_im,ofReal_im,ofReal_re,mul_zero,sub_zero]
theorem drop_mass (ha : 0 < A.re) (t : ℝ) :
    ∫ x, ‖drop A t x‖ = (rate t).re⁻¹ ^ A.re * Real.Gamma A.re := by
  rw [← integral_neg_eq_self,← one_div,← Real.integral_rpow_mul_exp_neg_mul_Ioi ha (rate_pos t),
    ← integral_comp_exp]
  apply integral_congr_ae
  filter_upwards with x
  rw [drop_euler,norm_smul,Real.norm_of_nonneg (Real.exp_pos x).le,
    euler_norm _ _ (Real.exp_pos x),decay,smul_eq_mul]
end GLPrime.Eisen.Higher.Trace
end
end

-- Trace.Window
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Trace
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped FourierTransform
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectral (mult mult_strip)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {K a : ℕ}
open Spectral (liftWave lifted_norm)
open Weyl (E E_norm)
open Hankel
variable {A B R : ℂ} {T V Z : ℝ}
open Quartic.Band (tail tail_int tail_full tail_nn)
variable {J h D : ℕ}
def stem (K J : ℕ) (T t : ℝ) :=
  (ray t^K)⁻¹ * (ray (-t)^J)⁻¹ * character T t
def sheet (K J : ℕ) (T : ℝ) (A : ℂ) (t x : ℝ) := stem K J T t * drop A t x
def window (K J : ℕ) (T : ℝ) (A : ℂ) : Weight := fun x => ∫ t, sheet K J T A t x
lemma stem_cont (K J : ℕ) (T : ℝ) : Continuous (stem K J T) :=
  (((ray_cont.pow K).inv₀ (fun t => pow_ne_zero _ (ray_ne t))).mul
    (((ray_cont.comp continuous_neg).pow J).inv₀ (fun t => pow_ne_zero _ (ray_ne (-t))))).mul
      (character_cont _)
lemma stem_norm (K J : ℕ) (T t : ℝ) :
    ‖stem K J T t‖ = ‖ray t‖ ^ (-(K+J:ℕ):ℝ) := by
  rw [stem,norm_mul,norm_mul,norm_inv,norm_inv,norm_pow,norm_pow,ray_cnorm,
    character_norm,mul_one,Real.rpow_neg (norm_nonneg _),Real.rpow_natCast,pow_add,mul_inv]
lemma stem_int (h : 1 < K+J) (T : ℝ) : Integrable (stem K J T) := by
  refine (ray_rpow (show (1:ℝ) < (K+J:ℕ) by exact_mod_cast h)).mono'
    (stem_cont _ _ _).aestronglyMeasurable (.of_forall fun t => (stem_norm K J T t).le)
theorem sheet_cont (K J : ℕ) (T : ℝ) (A : ℂ) : Continuous (Function.uncurry (sheet K J T A)) :=
  ((stem_cont K J T).comp continuous_fst).mul (drop_cont A)
theorem window_cont (h : 1 < K+J) (T : ℝ) (A : ℂ) : Continuous (window K J T A) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  refine continuousAt_of_dominated (F:=fun x t => sheet K J T A t x)
    (.of_forall fun y => ((sheet_cont K J T A).comp
      (continuous_id.prodMk (continuous_const (y:=y)))).aestronglyMeasurable)
    ?_ ((stem_int h T).norm.mul_const (Real.exp (-A.re*x)+1)) (.of_forall fun t => ?_)
  · have ha : Continuous (fun y : ℝ => Real.exp (-A.re*y)) := by fun_prop
    filter_upwards [ha.continuousAt.eventually
      (gt_mem_nhds (show Real.exp (-A.re*x) < Real.exp (-A.re*x)+1 by linarith))] with y hy
    refine .of_forall fun t => ?_
    rw [sheet,norm_mul,drop_norm]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_right (Real.exp_pos _).le (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg (rate_pos _).le (Real.exp_pos _).le)))).trans (le_of_lt hy))
      (norm_nonneg _)
  exact ((sheet_cont K J T A).comp ((continuous_const (y:=t)).prodMk continuous_id)).continuousAt
def Loaded (K J : ℕ) (A : ℂ) := 0 < A.re ∧ 1 < ((K+J:ℕ):ℝ)-2*A.re
lemma sheet_mass (ha : 0 < A.re) (K J : ℕ) (T t : ℝ) :
    ∫ x, ‖sheet K J T A t x‖ =
      ‖ray t‖ ^ (-(((K+J:ℕ):ℝ)-2*A.re)) * ((2*π:ℝ)⁻¹^A.re * Real.Gamma A.re) := by
  simp_rw [sheet,norm_mul,integral_const_mul,drop_mass ha,stem_norm,rate_re,← ray_norm]
  rw [inv_div,div_eq_mul_inv,Real.mul_rpow (sq_nonneg _) (by positivity),
    ← Real.rpow_natCast_mul (norm_nonneg _),neg_sub,sub_eq_neg_add,
    Real.rpow_add (ray_pos _)]
  push_cast;ring_nf
theorem sheet_int (h : Loaded K J A) (T : ℝ) :
    Integrable (Function.uncurry (sheet K J T A)) (volume.prod volume) := by
  rw [integrable_prod_iff (sheet_cont _ _ _ _).aestronglyMeasurable]
  refine ⟨.of_forall (fun t => (drop_int (A:=A) h.1 t).const_mul (stem K J T t)),?_⟩
  simp only [Function.uncurry,sheet_mass (A:=A) h.1]
  exact (ray_rpow h.2).mul_const _
end GLPrime.Eisen.Higher.Trace
end
end

-- Trace.Evaluation
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Trace
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped FourierTransform
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectral (mult mult_strip)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {K a : ℕ}
open Spectral (liftWave lifted_norm)
open Weyl (E E_norm)
open Hankel
variable {A B R : ℂ} {T V Z : ℝ}
open Quartic.Band (tail tail_int tail_full tail_nn)
variable {J h D : ℕ}
lemma window_mul (K J : ℕ) (T : ℝ) (A B : ℂ) (x : ℝ) :
    window K J T A x * cexp (B*x) = window K J T (A-B) x := by
  rw [window,window,← integral_mul_const]
  exact integral_congr_ae (.of_forall (fun t => by dsimp only; rw [sheet,sheet,mul_assoc,drop_exp]))
lemma window_int (h : Loaded K J A) (T : ℝ) : Integrable (window K J T A) :=
  (sheet_int h T).integral_prod_right
lemma load_plus (h : Loaded K J (A-1)) (T : ℝ) : Load (window K J T A) := by
  have hl : 1 < K+J := by
    have hh : (1:ℝ) < (K+J:ℕ) := by linarith [h.1,h.2]
    exact_mod_cast hh
  refine ⟨(window_cont hl _ _).measurable,(window_int h T).norm.congr (.of_forall fun x => ?_)⟩
  dsimp only
  rw [← window_mul,norm_mul,norm_exp,one_mul,ofReal_re]
lemma load_minus (h : Loaded K J (A- -1)) (T : ℝ) : Load (flip (window K J T A)) := by
  have hl : 1 < K+J := by
    have hh : (1:ℝ) < (K+J:ℕ) := by linarith [h.1,h.2]
    exact_mod_cast hh
  refine ⟨((window_cont hl _ _).comp continuous_neg).measurable,
    (window_int h T).norm.comp_neg.congr (.of_forall fun x => ?_)⟩
  dsimp only
  rw [← window_mul,norm_mul,norm_exp,ofReal_neg,neg_mul_neg,one_mul,ofReal_re,flip]
def rationalTerm (A : ℂ) (J : ℕ) (T t : ℝ) :=
  ray t ^ (-A) * (ray (-t)^J)⁻¹ * character T t
def rational (A : ℂ) (J : ℕ) (T : ℝ) := ∫ t, rationalTerm A J T t
lemma sheet_value (ha : 0 < A.re) (K J : ℕ) (T t : ℝ) :
    (∫ x, sheet K J T A t x) = tp^(-A) * Gamma A * rationalTerm (K-A) J T t := by
  unfold sheet
  rw [integral_const_mul,drop_value ha,stem,rationalTerm,
    show -((K:ℂ)-A) = -(K:ℂ) + A by ring,cpow_add _ _ (ray_ne _),cpow_neg (ray t),cpow_natCast]
  ring
theorem window_value (h : Loaded K J A) (T : ℝ) :
    ∫ x, window K J T A x = tp^(-A) * Gamma A * rational (K-A) J T := by
  unfold window
  rw [← integral_integral_swap (sheet_int h T)]
  simp_rw [sheet_value (A:=A) h.1,integral_const_mul]
  rfl
lemma lifted_line (t x : ℝ) : liftWave t x = cexp (line 1 t * x) := by
  rw [liftWave,E,wave,ofReal_exp,← exp_add,line,ofReal_one,add_mul,one_mul]
theorem read_window (T t : ℝ) (h : Loaded K J (A-line 1 t)) :
    read (window K J T A) t = tp^(-(A-line 1 t)) * Gamma (A-line 1 t) *
      rational (K-(A-line 1 t)) J T := by
  unfold read
  simp_rw [lifted_line,window_mul]
  exact window_value h T
theorem read_reverse (T t : ℝ) (h : Loaded K J (A- -line 1 t)) :
    read (flip (window K J T A)) t = tp^(-(A- -line 1 t)) * Gamma (A- -line 1 t) *
      rational (K-(A- -line 1 t)) J T := by
  rw [← window_value h T,read,← integral_neg_eq_self]
  exact integral_congr_ae (.of_forall fun x => by
    dsimp only
    rw [flip,neg_neg,lifted_line,ofReal_neg,show line 1 t * -(x:ℂ) = (-line 1 t)*x by ring,window_mul])
end GLPrime.Eisen.Higher.Trace
end
end

-- Trace.Split
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Trace
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped FourierTransform
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectral (mult mult_strip)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {K a : ℕ}
open Spectral (liftWave lifted_norm)
open Weyl (E E_norm)
open Hankel
variable {A B R : ℂ} {T V Z : ℝ}
open Quartic.Band (tail tail_int tail_full tail_nn)
variable {J h D : ℕ}
abbrev Slot := ℕ × ℕ
def slots (J D : ℕ) : Finset Slot :=
  ((Icc J D) ×ˢ range (J+1)).filter (fun i => i.2 = 0 ∨ i.1 = D)
lemma in_slots {i : Slot} : i ∈ slots J D ↔
    J ≤ i.1 ∧ i.1 ≤ D ∧ i.2 ≤ J ∧ (i.2 = 0 ∨ i.1 = D) := by
  simp [slots,and_assoc]
lemma ray_rec (A : ℂ) (b : ℕ) (T t : ℝ) :
    rationalTerm A (b+1) T t =
      2 * rationalTerm (A+1) (b+1) T t - rationalTerm (A+1) b T t := by
  have hr := ray_ne t
  have hl := ray_ne (-t)
  simp only [rationalTerm,pow_succ,neg_add,cpow_add _ _ hr,cpow_neg,cpow_one]
  have hs := ray_add t
  field_simp
  linear_combination (norm:=ring_nf) (character T t)*(ray t ^ A)⁻¹ * hs
lemma decompose_at (hJD : J ≤ D) (j b : ℕ) (hj : j ≤ D) (hb : b ≤ J) (h : J ≤ j+b) :
    ∃ c : Slot → ℂ, ∀ (A : ℂ) (T t : ℝ),
    rationalTerm (A+j) b T t =
      ∑ i ∈ slots J D, c i * rationalTerm (A+i.1) i.2 T t := by
  induction hm : D-j generalizing j b with
  | zero =>
    have hi : (j,b) ∈ slots J D := in_slots.mpr (by
      dsimp only
      have : J ≤ D := by omega
      omega)
    refine ⟨fun i => if i=(j,b) then 1 else 0,fun A T t => ?_⟩
    simp [ite_mul,hi]
  | succ n ih =>
    by_cases hbj : b = 0
    · subst b
      have hi : (j,0) ∈ slots J D := in_slots.mpr ⟨by simpa using h,hj,hb,.inl rfl⟩
      refine ⟨fun i => if i=(j,0) then 1 else 0,fun A T t => ?_⟩
      simp [ite_mul,hi]
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hbj
    obtain ⟨c,hc⟩ := ih (j+1) (b+1) (by omega) hb (by omega) (by omega)
    obtain ⟨d,hd⟩ := ih (j+1) b (by omega) (by omega) (by omega) (by omega)
    refine ⟨fun i => 2*c i - d i,fun A T t => ?_⟩
    rw [ray_rec,show A+j+1=A+↑(j+1:ℕ) by push_cast;ring,hc,hd,
      mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
lemma rational_int (h : 1 < A.re) (J : ℕ) (T : ℝ) : Integrable (rationalTerm A J T) := by
  have hm : Measurable (rationalTerm A J T) := by
    have := ray_cont.measurable
    have := (character_cont T).measurable
    unfold rationalTerm
    fun_prop
  refine (ray_pow h).norm.mono' hm.aestronglyMeasurable (.of_forall fun t => ?_)
  rw [rationalTerm,norm_mul,norm_mul,character_norm,mul_one,norm_inv,norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (inv_le_one_of_one_le₀ (one_le_pow₀ (ray_lower _)))
theorem decompose (h : J ≤ D) :
    ∃ c : Slot → ℂ, ∀ {A : ℂ}, 1 < A.re → ∀ T : ℝ,
    rational A J T = ∑ i ∈ slots J D, c i * rational (A+i.1) i.2 T := by
  obtain ⟨c,hc⟩ := decompose_at (D:=D) (J:=J) h 0 J (Nat.zero_le _) le_rfl (by omega)
  refine ⟨c,fun {A} ha T => ?_⟩
  simp only [Nat.cast_zero,add_zero] at hc
  have hh : ∀ i ∈ slots J D, Integrable (fun t => c i * rationalTerm (A+i.1) i.2 T t) := by
    intro i _
    exact (rational_int (A:=A+i.1) (by simp;linarith [Nat.cast_nonneg (α:=ℝ) i.1]) _ _).const_mul _
  unfold rational
  simp_rw [hc A T,integral_finsetSum _ hh,integral_const_mul]
end GLPrime.Eisen.Higher.Trace
end
end

-- Trace.Source
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Trace
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped FourierTransform
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectral (mult mult_strip)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {K a : ℕ}
open Spectral (liftWave lifted_norm)
open Weyl (E E_norm)
open Hankel
variable {A B R : ℂ} {T V Z : ℝ}
open Quartic.Band (tail tail_int tail_full tail_nn)
variable {J h D : ℕ}
def source (B : ℂ) (b : ℕ) (T : ℝ) :=
  if b = 0 then pulse B T else tp^(b:ℂ) / Gamma b * overlap B b T
theorem rational_eq (hb : 1 < B.re) (b : ℕ) (T : ℝ) :
    rational B b T = tp^B/Gamma B * source B b T := by
  by_cases h : b = 0
  · subst b
    simp only [source,ite_true,rational,rationalTerm,pow_zero,inv_one,mul_one]
    rw [ray_fourier hb];ring
  have hz : 0 < (b:ℂ).re := by rw [natCast_re];exact_mod_cast Nat.pos_of_ne_zero h
  rw [source,ite_eq_right h,rational]
  simp_rw [rationalTerm,← cpow_natCast (ray _),← cpow_neg]
  rw [ray_pair hb hz,cpow_add _ _ tp_ne]
  ring
lemma source_diff (hb : 1 < B.re) (b : ℕ) (T : ℝ) :
    DifferentiableAt ℂ (fun z => source z b T) B := by
  by_cases h : b = 0
  · simp only [source,h,ite_true]
    exact (pulse_diff T).differentiableAt
  have hz : 1 ≤ (b:ℂ).re := by rw [natCast_re];exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h)
  simp only [source,ite_eq_right h]
  exact (overlap_diff hb hz _).const_mul _
def expense (m b : ℕ) := pulsePrice m + ‖tp^(b:ℂ)/Gamma b‖ * (pulsePrice m^2 * 2)
lemma expense_nn (m b : ℕ) : 0 ≤ expense m b := add_nonneg (pulsePrice_pos _).le (by positivity)
lemma source_bound (hb : 1 ≤ B.re) (hu : B.re ≤ m) (hj : j ≤ m) (T : ℝ) :
    ‖source B j T‖ ≤ expense m j * tail T := by
  rw [source,expense,add_mul]
  split
  · apply le_trans _ (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (norm_nonneg _) (by positivity)) (tail_nn _)))
    by_cases ht : 0 < T
    · apply (pulse_decay hb hu T).trans
      rw [tail,abs_of_pos ht]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (pulsePrice_pos _).le
    rw [pulse,Set.indicator_of_notMem (mt Set.mem_Ioi.mp ht),norm_zero]
    exact mul_nonneg (pulsePrice_pos _).le (tail_nn _)
  next h =>
    apply le_trans _ (le_add_of_nonneg_left (mul_nonneg (pulsePrice_pos _).le (tail_nn T)))
    rw [norm_mul,mul_assoc ‖tp ^ (j:ℂ) / Gamma j‖]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact overlap_bound hb hu (by rw [natCast_re];exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)
      (by rw [natCast_re];exact_mod_cast hj) T
end GLPrime.Eisen.Higher.Trace
end
end

-- Trace.Piece
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Trace
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped FourierTransform
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectral (mult mult_strip)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {K a : ℕ}
open Spectral (liftWave lifted_norm)
open Weyl (E E_norm)
open Hankel
variable {A B R : ℂ} {T V Z : ℝ}
open Quartic.Band (tail tail_int tail_full tail_nn)
variable {J h D : ℕ}
open Barnes
variable {i : Slot} {σ C : ℝ} {u : ℂ}
def pieces := slots 6 36
def decompCoeff : Slot → ℂ := Classical.choose (decompose (show 6 ≤ 36 by decide))
lemma pieces_spec (ha : 1 < A.re) (T : ℝ) :
    rational A 6 T = ∑ i ∈ pieces, decompCoeff i * rational (A+i.1) i.2 T :=
  Classical.choose_spec (decompose (show 6 ≤ 36 by decide)) ha T
lemma index_bounds (hi : i ∈ pieces) : 6 ≤ (i.1:ℝ) ∧ (i.1:ℝ) ≤ 36 ∧ i.2 ≤ 6 ∧
    (i.2 = 0 ∨ (i.1:ℝ) = 36) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := in_slots.mp hi
  exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂,h₃,by exact_mod_cast h₄⟩
def start (h : ℕ) : ℝ := h+11/2
def stop (h : ℕ) (i : Slot) : ℝ := h + i.1 - 1/2
def width (h : ℕ) : ℝ := 2*h - 1
def config (hh : 0 < h) (hi : i ∈ pieces) (δ : ℝ) : Shape δ where
  a₀ := start h
  b₀ := stop h i
  r₀ := width h
  δ₀ := δ
  angle := rfl
  ha₀ := by unfold start;linarith [Nat.cast_nonneg (α:=ℝ) h]
  hb₀ := by unfold start stop;linarith [(index_bounds hi).1]
  hr₀ := by
    have : (1:ℝ) ≤ h := by exact_mod_cast hh
    unfold width;linarith
def front (h : ℕ) (s u : ℂ) := start h + 1 - s - u
def back (h : ℕ) (i : Slot) (s u : ℂ) := stop h i + s + u
lemma front_pos (hs : Region s) (hu : Band u) (h : ℕ) : 1/8 ≤ (front h s u).re := by
  simp [front,start]
  linarith [hs.2,hu.2,Nat.cast_nonneg (α:=ℝ) h]
lemma back_pos (hi : i ∈ pieces) (hs : Region s) (hu : Band u) (h : ℕ) :
    1 < (back h i s u).re := by
  simp [back,stop]
  linarith [hs.1,hu.1,(index_bounds hi).1,Nat.cast_nonneg (α:=ℝ) h]
lemma back_le (hi : i ∈ pieces) (hs : Region s) (hu : Band u) (h : ℕ) :
    (back h i s u).re ≤ (h+50:ℕ) := by
  simp [back,stop]
  linarith [hs.2,hu.2,(index_bounds hi).2.1]
def levelPrice (h : ℕ) (i : Slot) := expense (h+50) i.2
lemma levelPrice_nn (h : ℕ) (i : Slot) : 0 ≤ levelPrice h i := expense_nn ..
lemma pulse_level (hi : i ∈ pieces) (hs : Region s) (hu : Band u) (h : ℕ) (T : ℝ) :
    ‖source (back h i s u) i.2 T‖ ≤ levelPrice h i * tail T :=
  source_bound (back_pos hi hs hu h).le (back_le hi hs hu h)
    (by have := (index_bounds hi).2.2.1;omega) _
def weight (h : ℕ) (T : ℝ) (s : ℂ) := window (2*h+6) 6 T (h+6-s)
def before (h : ℕ) (i : Slot) (T : ℝ) (s u : ℂ) :=
  tp^(back h i s u-front h s u) *
  (Gamma (front h s u)/Gamma (back h i s u)) * source (back h i s u) i.2 T
def ratio (h : ℕ) (i : Slot) (s u : ℂ) :=
  Gamma (front h s u) / Gamma (back h i s u) * (Gamma (width h + u) / Gamma (width h + 1 - u))
def after (h : ℕ) (i : Slot) (T : ℝ) (s u : ℂ) (p : Bool) :=
  2 * tp^(2*s+i.1-6-u) * (Gamma u * trig p u * ratio h i s u) * source (back h i s u) i.2 T
lemma rank_eq (hk : data.k = 2*h) : rank = width h := by
  rw [rank,width,hk,Nat.cast_mul,Nat.cast_ofNat]
theorem apply_mult (hk : data.k = 2*h) (hu : 0 < u.re) (i : Slot) (T : ℝ) (s : ℂ) (p : Bool) :
    mult p (u-1/2) * before h i T s u = after h i T s u p := by
  rw [mult_expand hu,rank_eq hk,before,after,ratio,
    show 2*s+i.1-6-u = 1-3*u+(back h i s u-front h s u) by
      unfold front start back stop;push_cast;ring,
    cpow_add _ _ tp_ne]
  ring
end GLPrime.Eisen.Higher.Trace
end
end

-- Trace.Pieces
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Trace
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped FourierTransform
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectral (mult mult_strip)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {K a : ℕ}
open Spectral (liftWave lifted_norm)
open Weyl (E E_norm)
open Hankel
variable {A B R : ℂ} {T V Z : ℝ}
open Quartic.Band (tail tail_int tail_full tail_nn)
variable {J h D : ℕ}
open Barnes
variable {i : Slot} {σ C : ℝ} {u : ℂ}
def Lower (u : ℂ) := u.re = -1/2
def Upper (u : ℂ) := u.re = 3/2
def EdgeLine (u : ℂ) := Lower u ∨ Upper u
lemma EdgeLine.band (hu : EdgeLine u) : Band u := by
  rcases hu with h|h
  · unfold Lower at h;constructor <;> linarith
  unfold Upper at h;constructor <;> linarith
lemma loaded_edge (hs : Initial σ) (hu : EdgeLine u) (h : ℕ) :
    Loaded (2*h+6) 6 (front h σ u) := by
  refine ⟨by linarith [front_pos (of_initial hs) hu.band h],?_⟩
  simp only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_mul,front,sub_re,add_re,ofReal_re,one_re,start]
  rcases hu with hu|hu
  · unfold Lower at hu;linarith [hs.1]
  unfold Upper at hu;linarith [hs.1]
theorem load_both (hs : Initial σ) (h : ℕ) (T : ℝ) :
    Load (weight h T σ) ∧ Load (flip (weight h T σ)) := by
  constructor
  · apply load_plus
    convert loaded_edge hs (u:=3/2) (.inr (by simp [Upper])) h using 1
    unfold front start;push_cast;ring_nf
  apply load_minus
  convert loaded_edge hs (u:=-1/2) (.inl (by simp [Lower])) h using 1
  unfold front start;push_cast;ring_nf
theorem value_edge (hh : 0 < h) (hs : Initial σ) (hu : EdgeLine u) (T : ℝ) :
    tp^(-front h σ u)*Gamma (front h σ u) * rational (↑(2*h+6:ℕ) - front h σ u) 6 T =
      ∑ i ∈ pieces, decompCoeff i * before h i T σ u := by
  have hl : 1 < (↑(2*h+6:ℕ) - front h σ u).re := by
    simp [front,start]
    have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
    rcases hu with hu|hu
    · unfold Lower at hu;linarith [hs.1]
    unfold Upper at hu;linarith [hs.1]
  rw [pieces_spec hl,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hm : ↑(2*h+6:ℕ) - front h σ u + i.1 = back h i σ u := by
    unfold front start back stop;push_cast;ring
  rw [hm,rational_eq (back_pos hi (of_initial hs) hu.band h),before,sub_eq_add_neg,
    cpow_add _ _ tp_ne]
  ring
def returning (t : ℝ) := 1/2 - line 1 t
@[simp] theorem returning_re (t : ℝ) : (returning t).re = -1/2 := by simp [returning];ring
@[simp] theorem returning_im (t : ℝ) : (returning t).im = -t := by simp [returning]
theorem direct_edge (hh : 0 < h) (hs : Initial σ) (T t : ℝ) :
    read (flip (weight h T σ)) t =
      ∑ i ∈ pieces, decompCoeff i * before h i T σ (returning t) := by
  have hl : EdgeLine (returning t) := .inl (returning_re _)
  have he : (h:ℂ)+6-σ- -line 1 t = front h σ (returning t) := by
    unfold front start returning;push_cast;ring
  rw [weight,read_reverse T t (by rw [he];exact loaded_edge hs hl _),he]
  exact value_edge hh hs hl _
theorem dual_edge (hh : 0 < h) (hk : data.k = 2*h) (hs : Initial σ) (p : Bool) (T t : ℝ) :
    spectrum (weight h T σ) p t =
      ∑ i ∈ pieces, decompCoeff i * after h i T σ (along t) p := by
  have hl : EdgeLine (along t) := .inr (along_re _)
  have he : (h:ℂ)+6-σ-line 1 t = front h σ (along t) := by
    unfold front start along line;push_cast;ring
  rw [spectrum,symbol,weight,read_window T t (by rw [he];exact loaded_edge hs hl _),he,
    value_edge hh hs hl,show line 1 t = along t - 1/2 by unfold along line;push_cast;ring,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_left_comm,apply_mult hk (by simp)]
end GLPrime.Eisen.Higher.Trace
end
end

end Ogp01AnglesTypicalProof
