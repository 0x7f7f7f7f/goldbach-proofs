import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z05Gap
import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z13RosterRead

section PartNoise
noncomputable section
namespace Twist
open MeasureTheory Osc ProbabilityTheory
open PrimeRows (X coord)

abbrev Trio := ℝ × ℝ × ℝ
def noise : Measure Trio := gau.prod gau2
instance noiseProb : IsProbabilityMeasure noise := by unfold noise;infer_instance

def pairing (u z : Trio) := u.1*z.1 + (u.2.1*z.2.1 + u.2.2*z.2.2)
def eu (z : Trio) := z.1^2+(z.2.1^2+z.2.2^2)
lemma eu_nn (z : Trio) : 0 ≤ eu z := by unfold eu;positivity

lemma noise_mom (p : ℕ) : Integrable (fun g => ‖g‖^p) noise := by
  refine ((gau_mom p).comp_fst (ν := gau2) |>.add ((gau2_mom p).comp_snd (μ := gau))).mono'
    (by fun_prop) (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg _) p)]
  change (max ‖t.1‖ ‖t.2‖)^p ≤ ‖t.1‖^p + ‖t.2‖^p
  rcases le_total ‖t.1‖ ‖t.2‖ with h|h
  · rw [max_eq_right h];exact le_add_of_nonneg_left (by positivity)
  rw [max_eq_left h];exact le_add_of_nonneg_right (by positivity)

lemma noise_char (u : Trio) :
    (∫ g, cis (pairing u g) ∂noise) = (Real.exp (-eu u):ℂ) := by
  simp only [pairing,cis_add,eu,neg_add,Real.exp_add,Complex.ofReal_mul,← gau_exp]
  rw [← integral_prod_mul (μ := gau) (ν := gau) (fun x => cis (u.2.1*x))
    (fun x => cis (u.2.2*x))]
  exact integral_prod_mul (μ := gau) (ν := gau2) (fun x => cis (u.1*x))
    (fun y => cis (u.2.1*y.1)*cis (u.2.2*y.2))

def kG : ℝ := (Real.sqrt (4*Real.pi))⁻¹
lemma kG_pos : 0 < kG := by unfold kG;positivity
lemma kG_le : kG ≤ 1 := inv_le_one_of_one_le₀ (Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_three]))

def pdf (s u : ℝ) := (kG/s)*Real.exp (-((u/(2*s))^2))
lemma pdf_ct (s : ℝ) : Continuous (pdf s) := by unfold pdf;fun_prop
lemma pdf_nn {s : ℝ} (hs : 0 < s) (u : ℝ) : 0 ≤ pdf s u :=
  mul_nonneg (div_nonneg kG_pos.le hs.le) (Real.exp_pos _).le
lemma pdf_le {s : ℝ} (hs : 0 < s) (u : ℝ) : pdf s u ≤ s⁻¹ :=
  (mul_le_of_le_one_right (div_nonneg kG_pos.le hs.le)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))).trans
      ((div_le_div_of_nonneg_right kG_le hs.le).trans_eq (one_div s))
lemma pdf_even (s u : ℝ) : pdf s (-u) = pdf s u := by rw [pdf,neg_div,neg_sq];rfl
end Twist
end
end PartNoise

section PartJetPoly
noncomputable section
namespace Twist
open Osc Complex Metric Set
variable {f g : ℂ → ℂ} {c x y z : ℂ} {r M D q : ℝ}

variable {u : Trio}

def jetP (u : Trio) (c z : ℂ) : ℂ :=
  u.1 + (u.2.1:ℂ)*(z-c) + (u.2.2:ℂ)*(z-c)^2/2
lemma jetP_an (u : Trio) (c z : ℂ) : AnalyticAt ℂ (jetP u c) z := by
  unfold jetP;fun_prop
lemma jetP_base (u : Trio) (c : ℂ) : jetP u c c = u.1 := by simp [jetP]
lemma jetP_bound (hu : ‖u‖ ≤ M) (hz : ‖z-c‖ ≤ 1) :
    ‖jetP u c z‖ ≤ 3*M := by
  have h₁ : ‖(u.1:ℂ)‖ ≤ M := (norm_real _).trans_le ((norm_fst_le u).trans hu)
  have h₂ : ‖(u.2.1:ℂ)‖ ≤ M := (norm_real _).trans_le
    ((norm_fst_le _).trans ((norm_snd_le u).trans hu))
  have h₃ : ‖(u.2.2:ℂ)‖ ≤ M := (norm_real _).trans_le
    ((norm_snd_le _).trans ((norm_snd_le u).trans hu))
  refine (norm_add_le ..).trans ((add_le_add_left (norm_add_le ..) _).trans ?_)
  rw [norm_mul,norm_div,norm_mul,norm_pow,Complex.norm_ofNat]
  have hh := mul_le_of_le_one_right (norm_nonneg (u.2.1:ℂ)) hz
  have hk := mul_le_of_le_one_right (norm_nonneg (u.2.2:ℂ)) (pow_le_one₀ (norm_nonneg _) hz (n := 2))
  linarith [(norm_nonneg _).trans hu]

lemma jetP_div (u : Trio) (c x y : ℂ) :
    dslope (jetP u c) x y = u.2.1 + (u.2.2:ℂ)*((x-c+(y-c))/2) := by
  by_cases he : y = x
  · subst y
    rw [dslope_same]
    have hd := (hasDerivAt_id' x).sub_const c
    have hf : HasDerivAt (jetP u c) _ x := ((hd.const_mul (u.2.1:ℂ)).const_add (u.1:ℂ)).add
      (((hd.pow 2).const_mul (u.2.2:ℂ)).div_const 2)
    rw [hf.deriv]
    norm_num;ring
  apply mul_left_cancel₀ (sub_ne_zero.mpr he)
  rw [drop_eq,jetP,jetP];ring
end Twist
end
end PartJetPoly

section PartInterpolate
noncomputable section
namespace Twist
open Osc Complex Metric Set
variable {f g : ℂ → ℂ} {c x y z : ℂ} {r M D q : ℝ}

structure FitThree (c : ℂ) (q M : ℝ) (f : ℂ → ℂ) : Prop where
  pos : 0 < q
  small : q ≤ 1/2
  dom : Dome c 1 (5*M) f
  center : ‖f c‖ ≤ M*q^3
  plus : ‖f (c+q)‖ ≤ M*q^3
  minus : ‖f (c-q)‖ ≤ M*q^3

namespace FitThree
lemma nn (h : FitThree c q M f) : 0 ≤ M := by linarith [h.dom.nn]
lemma first (h : FitThree c q M f) : ‖dslope f c (c+q)‖ ≤ 2*M*q^2 :=
  increment_q h.pos h.plus h.center (pair_plus _ _ h.pos)
lemma second (h : FitThree c q M f) :
    ‖dslope (dslope f c) (c+q) (c-q)‖ ≤ 2*M*q := by
  have ht := increment_q h.pos h.minus h.center (pair_minus _ _ h.pos)
  apply (mul_le_mul_iff_right₀ (mul_pos zero_lt_two h.pos)).mp
  exact (increment ht h.first (pair_diff _ _ h.pos)).trans_eq (by ring)
lemma third (h : FitThree c q M f) :
    Dome c 1 (320*M) (dslope (dslope (dslope f c) (c+q)) (c-q)) := by
  have he := ((h.dom.unit_drop (x := c) (by norm_num)).unit_drop
    ((pair_plus _ _ h.pos).trans_le h.small)).unit_drop ((pair_minus _ _ h.pos).trans_le h.small)
  rw [show 4*(4*(4*(5*M)))=320*M by ring] at he
  exact he


lemma interpolate (h : FitThree c q M f) (hD : q ≤ D) (hu : D ≤ 1) (hz : ‖z-c‖ ≤ D) :
    ‖f z‖ ≤ 1300*M*D^3 := by
  have hd := h.pos.trans_le hD
  have hn := h.nn
  have hq := h.pos
  have near (x : ℂ) (he : ‖x-c‖ = q) : ‖z-x‖ ≤ 2*D := by
    rw [two_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ c _).trans
      (add_le_add hz ((norm_sub_rev ..).trans_le (he.trans_le hD)))
  have hs : ‖dslope (dslope f c) (c+q) z‖ ≤ 642*M*D := by
    refine (factor_bound _ (c-q) z).trans ((add_le_add h.second (mul_le_mul
      (near _ (pair_minus _ _ hq)) (h.third.bound z (hz.trans hu)) (norm_nonneg _) (by positivity))).trans ?_)
    nlinarith [mul_le_mul_of_nonneg_left hD hn]
  have hf : ‖dslope f c z‖ ≤ 1286*M*D^2 := by
    refine (factor_bound _ (c+q) z).trans ((add_le_add h.first (mul_le_mul
      (near _ (pair_plus _ _ hq)) hs (norm_nonneg _) (by positivity))).trans ?_)
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.le hD 2) hn]
  refine (factor_bound _ c z).trans ((add_le_add h.center (mul_le_mul hz hf (norm_nonneg _)
    hd.le)).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.le hD 3) hn,
    mul_nonneg hn (pow_pos hd 3).le]
end FitThree
end Twist
end
end PartInterpolate

section PartQuadratic
noncomputable section
namespace Twist
open Osc Complex Metric Set
variable {f g : ℂ → ℂ} {c x y z : ℂ} {r M D q : ℝ}

variable {u : Trio}

structure Approx (f : ℂ → ℂ) (c : ℂ) (q M : ℝ) (u : Trio) : Prop where
  dom : Dome c 1 M f
  small : ‖u‖ ≤ M
  fit : FitThree c q M (f-jetP u c)

lemma approximation (hq : 0 < q) (hu : q ≤ 1/2) (hd : Dome c 1 M f) (hw : ‖u‖ ≤ M)
    (hc : ‖f c-jetP u c c‖ ≤ M*q^3) (hp : ‖f (c+q)-jetP u c (c+q)‖ ≤ M*q^3)
    (hm : ‖f (c-q)-jetP u c (c-q)‖ ≤ M*q^3) : Approx f c q M u := by
  refine ⟨hd,hw,hq,hu,⟨zero_lt_one,hd.an.sub (fun _ _ => jetP_an ..),fun z hz => ?_⟩,hc,hp,hm⟩
  rw [Pi.sub_apply]
  exact (norm_sub_le _ _).trans (by linarith [hd.bound z hz,jetP_bound hw hz,hd.nn])

lemma dslope_subtract (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) (y : ℂ) :
    dslope (f-g) x y = dslope f x y - dslope g x y := by
  by_cases he : y = x
  · subst y
    rw [dslope_same,dslope_same,dslope_same,deriv_sub hf.differentiableAt hg.differentiableAt]
  apply mul_left_cancel₀ (sub_ne_zero.mpr he)
  rw [mul_sub,drop_eq,drop_eq,drop_eq,Pi.sub_apply,Pi.sub_apply];ring

lemma Approx.err (h : Approx f c q M u) (hD : q ≤ D) (hu : D ≤ 1) (hz : ‖z-c‖ ≤ D) :
    ‖f z - jetP u c z‖ ≤ 1300*M*D^3 := h.fit.interpolate hD hu hz

lemma Approx.err_diff (h : Approx f c q M u) (hD : q ≤ D) (hu : 2*D ≤ 1)
    (hx : ‖x-c‖ ≤ D) (hy : ‖y-c‖ ≤ D) :
    ‖dslope f x y-dslope (jetP u c) x y‖ ≤ 20800*M*D^2 := by
  have hp := h.fit.pos.trans_le hD
  have ht : Dome c (2*D) (1300*M*(2*D)^3) (f-jetP u c) :=
    ⟨by positivity,h.fit.dom.an.mono (closedBall_subset_closedBall hu),
      fun _ hq => h.fit.interpolate (by linarith) hu hq⟩
  rw [← dslope_subtract (on_closed.mp h.dom.an x (by linarith)) (jetP_an ..)]
  refine ((ht.drop (x := x) (by linarith)).bound y (by linarith)).trans_eq ?_
  field_simp
  ring
end Twist
end
end PartQuadratic

section PartDouble
noncomputable section
namespace Twist
open Osc Complex Metric Set
variable {f g : ℂ → ℂ} {c x y z : ℂ} {r M D q : ℝ}

structure Double (f : ℂ → ℂ) (x y : ℂ) : Prop where
  left : f x = 0
  right : dslope f x y = 0
lemma Double.other (h : Double f x y) : f y = 0 := by
  rw [← drop_zero h.left y,h.right,mul_zero]
lemma Double.flip (h : Double f x y) : Double f y x := by
  by_cases he : x = y
  · subst y;exact h
  refine ⟨h.other,?_⟩
  apply (mul_eq_zero.mp (show (x-y)*dslope f y x=0 by rw [drop_zero h.other,h.left])).resolve_left
    (sub_ne_zero.mpr he)

variable {u : Trio}
lemma Approx.double_B (h : Approx f c q M u) (p : Double f x y) (hD : q ≤ D) (hu : 2*D ≤ 1)
    (hx : ‖x-c‖ ≤ D) (hy : ‖y-c‖ ≤ D) :
    ‖(u.2.1:ℂ) + u.2.2*((x-c+(y-c))/2)‖ ≤ 20800*M*D^2 := by
  have he := h.err_diff hD hu hx hy
  rwa [p.right,zero_sub,norm_neg,jetP_div] at he

lemma Approx.double_A (h : Approx f c q M u) (p : Double f x y) (hD : q ≤ D) (hu : 2*D ≤ 1)
    (hx : ‖x-c‖ ≤ D) (hy : ‖y-c‖ ≤ D) :
    ‖(u.1:ℂ) - u.2.2*((x-c)*(y-c))/2‖ ≤ 22100*M*D^3 := by
  have he := h.err hD (by linarith) hx
  have hb := h.err_diff hD hu hx hy
  rw [p.left,zero_sub,norm_neg] at he
  rw [p.right,zero_sub,norm_neg] at hb
  rw [show (u.1:ℂ)-u.2.2*((x-c)*(y-c))/2 =
    jetP u c x - dslope (jetP u c) x y * (x-c) by rw [jetP,jetP_div];ring]
  refine (norm_sub_le ..).trans ((add_le_add he (Jet.bound_mul hb hx)).trans_eq ?_)
  ring
end Twist
end
end PartDouble

section PartThirdRoot
noncomputable section
namespace Twist
open Osc Complex Metric Set
variable {f g : ℂ → ℂ} {c x y z : ℂ} {r M D q : ℝ}

structure ThirdRoot (f : ℂ → ℂ) (x y z : ℂ) : Prop extends Double f x y where
  last : dslope (dslope f x) y z = 0

structure Cluster (f : ℂ → ℂ) (c : ℂ) (r : ℝ) : Prop where
  found : ∃ x y z, ThirdRoot f x y z ∧ ‖x-c‖ ≤ r ∧ ‖y-c‖ ≤ r ∧ ‖z-c‖ ≤ r

lemma nearby (hx : ‖x-c‖ ≤ r) (hz : ‖z-c‖ ≤ r) : ‖z-x‖ ≤ 2*r := by
  rw [two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ c _).trans
    (add_le_add hz ((norm_sub_rev ..).trans_le hx))

lemma Cluster.tiny (h : Cluster f c r) (hd : Dome c 1 M f) (hu : r ≤ 1/2)
    (hz : ‖z-c‖ ≤ r) : ‖f z‖ ≤ 512*M*r^3 := by
  obtain ⟨x,y,w,hp,hx,hy,hw⟩ := h.found
  have he := (((hd.unit_drop (hx.trans hu)).unit_drop
    (hy.trans hu)).unit_drop (hw.trans hu)).bound z (by linarith)
  rw [← drop_zero hp.left z,← drop_zero hp.right z,← drop_zero hp.last z]
  refine (Jet.bound_mul (nearby hx hz) (Jet.bound_mul (nearby hy hz)
    (Jet.bound_mul (nearby hw hz) he))).trans_eq ?_
  ring

variable {u : Trio}
lemma Approx.tiny (h : Approx f c q M u) (ht : Cluster f c r) (hl : q ≤ r)
    (hu : r ≤ 1/2) (hz : ‖z-c‖ ≤ r) : ‖jetP u c z‖ ≤ 1812*M*r^3 := by
  apply (norm_le_norm_sub_add (jetP u c z) (f z)).trans
  rw [norm_sub_rev]
  exact (add_le_add (h.err hl (by linarith) hz) (ht.tiny h.dom hu hz)).trans_eq (by ring)
end Twist
end
end PartThirdRoot
