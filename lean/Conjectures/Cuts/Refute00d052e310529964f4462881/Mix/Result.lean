import Conjectures.Cuts.Refute00d052e310529964f4462881.Mix.Tones
import Conjectures.Cuts.Refute00d052e310529964f4462881.Slow.Blur

noncomputable section
open Set MeasureTheory Filter
open scoped Real Topology
namespace Mesh.Mix

open Slow

def Synth (F : ℝ → ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
    ∃ g : ℝ → ℂ, SelfDual g ∧ ∀ x : ℝ, 0 ≤ x →
      |(g x).re / amp T x - F T x| ≤ C * (size T x / base T)

variable {F G : ℝ → ℝ → ℝ}

theorem Synth.smul (c : ℝ) (h : Synth F) : Synth (fun T x => c * F T x) := by
  obtain ⟨C,hC,hf⟩ := h
  refine ⟨(|c|+1)*C, by positivity, fun T ht => ?_⟩
  obtain ⟨g,hg,he⟩ := hf T ht
  refine ⟨_, hg.scale c, fun x hx => ?_⟩
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    mul_div_assoc, ← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul (by linarith) (he x hx) (abs_nonneg _) (by positivity)

theorem Synth.add (h : Synth F) (k : Synth G) : Synth (fun T x => F T x + G T x) := by
  obtain ⟨C,hC,hf⟩ := h
  obtain ⟨D,hD,hj⟩ := k
  refine ⟨C+D, by positivity, fun T ht => ?_⟩
  obtain ⟨g,hg,he⟩ := hf T ht
  obtain ⟨w,hw,hd⟩ := hj T ht
  refine ⟨_, hg.add hw, fun x hx => ?_⟩
  rw [Complex.add_re, add_div, add_sub_add_comm, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (he x hx) (hd x hx))

theorem Synth.change {F G : ℝ → ℝ → ℝ} (hf : Synth F)
    (h : ∀ T x, F T x = G T x) : Synth G := funext (fun T => funext (h T)) ▸ hf

def rot (freq x : ℝ) := cis (π*(x^2+2*freq*x)) * cis (angle freq)
def first (T freq x : ℝ) : ℂ := rot freq x * ↑(1 + phaseD T x * (freq/2))
def side (T freq x : ℝ) : ℂ := rot freq x * (adjust T x:ℂ)

theorem norm_cis (r : ℝ) : ‖cis r‖ = 1 := by rw [cis, Complex.norm_exp]; simp
theorem norm_rot (freq x : ℝ) : ‖rot freq x‖ = 1 := by rw [rot, norm_mul, norm_cis, norm_cis, mul_one]

variable {T x : ℝ}

theorem first_est (ht : 1 ≤ T) (hx : 0 ≤ x) (freq : ℝ) :
    ‖wave (amp T) freq x / (amp T x:ℂ) - first T freq x‖ ≤
      cost freq * (size T x/base T) := by
  change ‖rot freq x * _ / _ - rot freq x * _‖ ≤ _
  rw [mul_div_assoc, ← mul_sub, norm_mul, norm_rot, one_mul]
  exact blur_amp ht hx freq

theorem side_est (ht : 1 ≤ T) (hx : 0 ≤ x) (freq : ℝ) :
    ‖wave (adjunct T) freq x / (amp T x:ℂ) - side T freq x‖ ≤
      cost freq * (size T x/base T) := by
  change ‖rot freq x * _ / _ - rot freq x * _‖ ≤ _
  rw [mul_div_assoc, ← mul_sub, norm_mul, norm_rot, one_mul]
  exact blur_adjunct ht hx freq

theorem split_rot (freq x : ℝ) :
    rot freq x = cis (π*x^2 + angle freq) * ((cs freq x:ℂ) + (sn freq x:ℂ)*Complex.I) := by
  rw [rot, cs, sn, ← Complex.exp_ofReal_mul_I]
  unfold cis
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem split_rot_neg (freq x : ℝ) :
    rot (-freq) x = cis (π*x^2 + angle freq) * ((cs freq x:ℂ) - (sn freq x:ℂ)*Complex.I) := by
  rw [split_rot, angle, angle, neg_sq, cs, cs, sn, sn,
    show 2*π*(-freq)*x = -(2*π*freq*x) by ring, Real.sin_neg, Real.cos_neg]
  push_cast
  ring

theorem first_re (T freq x : ℝ) :
    ((first T freq x + first T (-freq) x)/2).re =
     Real.cos (π*x^2 + angle freq)*cs freq x -
       Real.sin (π*x^2 + angle freq)*sn freq x*phaseD T x*freq/2 := by
  rw [first, first, split_rot, split_rot_neg]
  simp only [Complex.div_ofNat_re, Complex.add_re, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, cis, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  ring

theorem side_re (T freq x : ℝ) :
    ((side T freq x - side T (-freq) x)/(2*Complex.I)).re =
      adjust T x * (sn freq x * Real.cos (π*x^2 + angle freq)) := by
  rw [side, side, split_rot, split_rot_neg]
  have he (z : ℂ) : z / (2*Complex.I) = z * (-Complex.I)/2 := by
    field_simp
    simp [mul_assoc]
  rw [he]
  simp only [Complex.div_ofNat_re, Complex.neg_re, Complex.neg_im, Complex.add_re,
    Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, cis,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  ring

end Mesh.Mix

end

noncomputable section
open Set MeasureTheory Filter
open scoped Real Topology
namespace Mesh.Mix

open Slow

private theorem real_half {u v a b w : ℂ} {d c e : ℝ}
    (hu : ‖u / (d:ℂ) - a‖ ≤ c) (hv : ‖v / (d:ℂ) - b‖ ≤ e) (hw : ‖w‖ = 1) :
    |((u+v*w)/(2*w)).re / d - ((a+b*w)/(2*w)).re| ≤ c + e := by
  rw [← Complex.div_ofReal_re, ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [show (u+v*w)/(2*w)/(d:ℂ) - (a+b*w)/(2*w) =
    ((u/(d:ℂ)-a)+(v/(d:ℂ)-b)*w)/(2*w) by ring, norm_div, norm_mul, hw, mul_one, Complex.norm_ofNat]
  refine (div_le_self (norm_nonneg _) (by norm_num)).trans ?_
  refine (norm_add_le _ _).trans (add_le_add hu ?_)
  rwa [norm_mul, hw, mul_one]

private theorem two_reads {u v a b w : ℂ} {d c e : ℝ}
    (hu : ‖u / (d:ℂ) - a‖ ≤ c) (hv : ‖v / (d:ℂ) - b‖ ≤ e) (hw : ‖w‖ = 1) :
    |((u-v)/(2*w)).re / d - ((a-b)/(2*w)).re| ≤ c + e := by
  rw [← Complex.div_ofReal_re, ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [show (u-v)/(2*w)/(d:ℂ) - (a-b)/(2*w) =
    ((u/(d:ℂ)-a)-(v/(d:ℂ)-b))/(2*w) by ring, norm_div, norm_mul, hw, mul_one, Complex.norm_ofNat]
  refine (div_le_self (norm_nonneg _) (by norm_num)).trans ?_
  exact (norm_sub_le _ _).trans (add_le_add hu hv)

def CoreDual : Prop :=
  ∀ T : ℝ, 1 ≤ T → ∀ freq : ℝ, SelfDual (cosine (amp T) freq) ∧ SelfDual (sine (adjunct T) freq)

set_option maxRecDepth 8192 in
theorem main_synth (hd : CoreDual) (freq : ℝ) :
    Synth (fun T x => Real.cos (π*x^2 + angle freq)*cs freq x -
       Real.sin (π*x^2 + angle freq)*sn freq x*phaseD T x*freq/2) := by
  have hc := cost_nn freq
  have hk := cost_nn (-freq)
  refine ⟨cost freq + cost (-freq) + 1, by linarith, fun T ht =>
    ⟨_, (hd T ht freq).1, fun x hx => ?_⟩⟩
  have hp := real_half (first_est ht hx freq) (first_est ht hx (-freq)) (norm_one (α:=ℂ))
  rw [mul_one, mul_one, mul_one, first_re, ← add_mul] at hp
  rw [cosine, Complex.ofReal_re]
  exact hp.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (div_nonneg (size_pos ht _).le (base_pos ht).le))

set_option maxRecDepth 8192 in
theorem side_synth (hd : CoreDual) (freq : ℝ) :
    Synth (fun T x => adjust T x * (sn freq x * Real.cos (π*x^2 + angle freq))) := by
  have hc := cost_nn freq
  have hk := cost_nn (-freq)
  refine ⟨cost freq + cost (-freq) + 1, by linarith, fun T ht =>
    ⟨_, (hd T ht freq).2, fun x hx => ?_⟩⟩
  have hp := two_reads (side_est ht hx freq) (side_est ht hx (-freq)) Complex.norm_I
  rw [side_re, ← add_mul] at hp
  rw [sine, Complex.ofReal_re]
  exact hp.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (div_nonneg (size_pos ht _).le (base_pos ht).le))

theorem carrier_synth (hd : CoreDual) (κ : ℝ) :
    Synth (fun T x => carrier κ x * Real.sin (π*x^2) +
      phaseD T x/2 * train κ x * Real.cos (π*x^2)) := by
  apply (((main_synth hd a).smul (-1)).add ((main_synth hd b).smul κ)).change
  intro T x
  rw [angle_a, angle_b, ← add_assoc (π*x^2) π (π/2), Real.cos_add_pi_div_two,
    Real.sin_add_pi_div_two, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
    Real.sin_add_pi, Real.cos_add_pi]
  unfold train carrier cs
  ring

end Mesh.Mix

end

noncomputable section
open Set MeasureTheory Filter
open scoped Real Topology
namespace Mesh.Mix

open Slow

def Correctable (P : ℝ → ℝ) : Prop :=
  ∃ M : ℝ → ℝ, Tame M ∧ Synth (fun T x =>
    adjust T x * (P x * Real.cos (π*x^2) + M x * Real.sin (π*x^2)))

variable {P Q : ℝ → ℝ}

theorem Correctable.add (hp : Correctable P) (hq : Correctable Q) :
    Correctable (fun x => P x + Q x) := by
  obtain ⟨M,hm,hf⟩ := hp
  obtain ⟨N,hn,hg⟩ := hq
  exact ⟨_, hm.add hn, (hf.add hg).change (fun _ _ => by ring)⟩

theorem Correctable.smul (c : ℝ) (hp : Correctable P) :
    Correctable (fun x => c * P x) := by
  obtain ⟨M,hm,hf⟩ := hp
  exact ⟨_, hm.smul c, (hf.smul c).change (fun _ _ => by ring)⟩

theorem sine_correctable (hd : CoreDual) {freq : ℝ} (h : Real.cos (angle freq) ≠ 0) :
    Correctable (sn freq) := by
  refine ⟨_, (tame_sn freq).smul (-Real.sin (angle freq)/Real.cos (angle freq)), ?_⟩
  apply ((side_synth hd freq).smul (1/Real.cos (angle freq))).change
  intro T x
  rw [Real.cos_add]
  field_simp
  ring

theorem pair_correctable (hd : CoreDual) {r s : ℝ}
    (h : Real.cos (angle (r+s)) ≠ 0) (k : Real.cos (angle (r-s)) ≠ 0) :
    Correctable (fun x => sn r x * cs s x) := by
  rw [show (fun x => sn r x * cs s x) = fun x => (1/2)*(sn (r+s) x+sn (r-s) x)
    by funext x; rw [sum_tones]; ring]
  exact ((sine_correctable hd h).add (sine_correctable hd k)).smul _

theorem mixed_correctable (hd : CoreDual) {κ : ℝ} (hk : κ ≠ 0) :
    Correctable (fun x => carrier κ x * shift κ x - train κ x) := by
  obtain ⟨h1,h2,h3,h4⟩ := mixed_ab
  obtain ⟨h5,h6,h7,h8⟩ := mixed_ba
  simp_rw [fun x => split_tones κ x hk]
  exact ((((pair_correctable hd h1 h2).smul _).add ((pair_correctable hd h3 h4).smul _)).add
    ((pair_correctable hd h7 h8).smul _)).add ((pair_correctable hd h5 h6).smul _)

def model (κ : ℝ) (M : ℝ → ℝ) (T x : ℝ) : ℝ :=
  (carrier κ x + adjust T x * M x) * Real.sin (π*x^2) +
    (carrier κ x * adjust T x * shift κ x - knob T x * slopeH κ x) * Real.cos (π*x^2)

theorem solution (hd : CoreDual) {κ : ℝ} (hk : κ ≠ 0) :
    ∃ M, Tame M ∧ Synth (model κ M) := by
  obtain ⟨M,hm,hg⟩ := mixed_correctable hd hk
  refine ⟨M,hm,?_⟩
  apply ((carrier_synth hd κ).add hg).change
  intro T x
  rw [model, slope_train, adjust]
  ring

end Mesh.Mix

end

noncomputable section
open Set MeasureTheory Filter
open scoped Real Topology
namespace Mesh.Mix

open Slow

variable {T : ℝ}

private theorem base_ratio (ht : 1 ≤ T) (x : ℝ) :
    size T 0 * (ground x).re / amp T x ≤ size T x := by
  have hr := rad_pos ht x
  have hb := base_pos ht
  have hg := gap_pos ht x
  have hd : gap T x ≤ gap T 0 := by
    unfold gap
    rw [abs_zero, sub_zero]
    gcongr
    exact sub_le_self _ (abs_nonneg x)
  have hz : (ground x).re * rad T x ^ 10 ≤ amp T x * base T ^ 10 := by
    rw [ground, Complex.ofReal_re]
    rcases le_total |x| (3*T/2) with hl|hl
    · rw [rad_flat ht hl, amp_flat ht hl]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith [Real.pi_pos]) (sq_nonneg _)))
          (pow_pos hb _).le
    have hs : rad T x^8 = |x| := by rw [rad_pow ht, max_eq_right hl]
    have h10 := pow_le_pow_right₀ (rad_one ht x) (by decide : 10 ≤ (16:ℕ))
    rw [show rad T x^16 = (rad T x^8)^2 by ring, hs, sq_abs] at h10
    have h2 := pow_le_pow_right₀ (rad_one ht x) (by decide : 2 ≤ (16:ℕ))
    rw [show rad T x^16 = (rad T x^8)^2 by ring, hs, sq_abs] at h2
    have he := (pow_le_pow_left₀ (dist_nn ht x) (dist_le ht x) 2).trans h2
    calc
      _ ≤ Real.exp (-π*x^2) * Real.exp (x^2) :=
        mul_le_mul_of_nonneg_left (h10.trans (by linarith [Real.add_one_le_exp (x^2)]))
          (Real.exp_pos _).le
      _ ≤ amp T x := by
        rw [amp, ← Real.exp_add, Real.exp_le_exp]
        nlinarith [mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le) (sq_nonneg x)]
      _ ≤ _ := le_mul_of_one_le_right (amp_pos T x).le (one_le_pow₀ (base_one ht))
  have ha := amp_pos T x
  have hg0 := gap_pos ht 0
  have he := mul_le_mul hz (pow_le_pow_left₀ hg.le hd 48) (by positivity) (by positivity)
  unfold size
  change 1 / (base T^10 * gap T 0^48) * _ / _ ≤ _
  field_simp
  linarith

def Centered (F : ℝ → ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
    ∃ g : ℝ → ℂ, SelfDual g ∧ g 0 = 0 ∧ ∀ x : ℝ, 0 ≤ x →
      |(g x).re / amp T x - F T x| ≤ C * (size T x/base T)

theorem center {F : ℝ → ℝ → ℝ} (hf : Synth F) (h0 : ∀ T, F T 0 = 0)
    (hg : SelfDual ground) : Centered F := by
  obtain ⟨C,hC,hw⟩ := hf
  refine ⟨C+C, by positivity, fun T ht => ?_⟩
  obtain ⟨g,hd,he⟩ := hw T ht
  refine ⟨_, hd.add (hg.scale (-(g 0))), by simp [ground], fun x hx => ?_⟩
  have hu := he 0 le_rfl
  rw [h0, amp_flat ht (by simp; linarith : |(0:ℝ)| ≤ 3*T/2), div_one, sub_zero] at hu
  have hm : (ground x).im = 0 := Complex.ofReal_im _
  have hr : 0 < (ground x).re := by rw [ground, Complex.ofReal_re]; exact Real.exp_pos _
  have ha := amp_pos T x
  have hb := base_pos ht
  have hz := mul_le_mul_of_nonneg_left (base_ratio ht x) (div_pos hC hb).le
  rw [Complex.add_re, Complex.mul_re, hm, mul_zero, sub_zero, Complex.neg_re,
    neg_mul, add_div, add_sub_right_comm, add_mul]
  refine (abs_add_le _ _).trans (add_le_add (he x hx) ?_)
  rw [abs_div, abs_neg, abs_mul, abs_of_pos hr, abs_of_pos ha]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu hr.le) ha.le).trans ?_
  convert hz using 1 <;> ring

theorem model_zero (κ : ℝ) (M : ℝ → ℝ) (T : ℝ) : model κ M T 0 = 0 := by
  simp [model, shift, sn, slopeH]

end Mesh.Mix

end
