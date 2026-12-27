import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z17BlurTest

section PartTriples
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S : Many.Spec K} {b : Base} {j c s : ℝ} {r : ℕ} {u : Trio}

def rho (K r : ℕ) := freq (Real.log K) r
def rot (S : Many.Spec K) (j c : ℝ) (r : ℕ) :=
  twistAt S.η c (S.unitC j) r (rho K r)
def wheel (S : Many.Spec K) (j c : ℝ) (r : ℕ) :=
  2*(Many.costAt S.g r:ℂ)*rot S j c r
def jets (v : ℝ) (d : ℂ) : Trio := (d.re, -v*d.im, -(v^2)*d.re)
def focus (S : Many.Spec K) (j c : ℝ) (x : X K) : Trio :=
  ∑ r ∈ S.g.body, jets (rho K r) (wheel S j c r*turn (coord x r))
def offset3 (a : ℝ) : Trio := (a,0,0)
def trio (S : Many.Spec K) (b : Base) (j c : ℝ) (x : X K) :=
  offset3 (S.bias b j x) + focus S j c x
def scopeAt (S : Many.Spec K) (j c : ℝ) (u : Trio) (r : ℕ) :=
  rot S j c r • arrow u (rho K r)

lemma rot_norm (h : 0 < S.amp j) (c : ℝ) (r : ℕ) : ‖rot S j c r‖ = 1 :=
  twist_norm (S.eta_norm _) (Many.Spec.unitC_norm h) c _
lemma focus_ct (S : Many.Spec K) (j c : ℝ) : Continuous (focus S j c) := by
  unfold focus jets turn coord
  fun_prop
lemma trio_ct (S : Many.Spec K) (b : Base) (j c : ℝ) : Continuous (trio S b j c) :=
  ((S.bias_ct b j).prodMk (continuous_const.prodMk continuous_const)).add (focus_ct S j c)

lemma pairing_sum {ι : Type} (s : Finset ι) (f : ι → Trio) (u : Trio) :
    pairing u (∑ r ∈ s, f r) = ∑ r ∈ s, pairing u (f r) := by
  simp only [pairing,Prod.fst_sum,Prod.snd_sum,mul_sum,sum_add_distrib]
lemma pairing_trio (S : Many.Spec K) (b : Base) (j c : ℝ) (u : Trio) (x : X K) :
    pairing u (trio S b j c x) = u.1*S.bias b j x+pairing u (focus S j c x) := by
  simp only [pairing,trio,Prod.fst_add,Prod.snd_add,offset3];ring
end Twist
end
end PartTriples

section PartFocusLaw
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S : Many.Spec K} {b : Base} {j c s : ℝ} {r : ℕ} {u : Trio}

lemma scope_proxy (h : 0 < S.amp j) (c : ℝ) (u : Trio) :
    Many.Proxy S.g S.η c (scopeAt S j c u) (arrow u) (cap u) 0 := by
  refine ⟨arrow_tame u,cap_nn u,le_rfl,fun r _ => S.eta_norm r,
    S.unitC j,Many.Spec.unitC_norm h,fun r _ => ?_⟩
  dsimp only [scopeAt,rot,rho]
  rw [sub_self,norm_zero]

lemma focus_row (S : Many.Spec K) (j c : ℝ) (u : Trio) (r : ℕ) (t : ℝ) :
    pairing u (jets (rho K r) (wheel S j c r*turn t)) =
      (Many.play S.g (scopeAt S j c u) r t).1 := by
  simp only [Many.play,scopeAt,arrow,Osc.act,Osc.duo,Prod.smul_fst,smul_eq_mul]
  unfold pairing jets wheel
  simp only [compass,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,Complex.add_re,Complex.add_im,Complex.re_ofNat,Complex.im_ofNat]
  ring

lemma focus_stream (S : Many.Spec K) (j c : ℝ) (u : Trio) (x : X K) :
    pairing u (focus S j c x) = (Many.stream S.g S.g.body (scopeAt S j c u) x).1 := by
  rw [focus,pairing_sum,Many.stream_sum,Prod.fst_sum]
  exact sum_congr rfl fun r _ => focus_row _ _ _ _ _ _

lemma focus_central (h : Many.Ready S.g b) (hp : 0 < S.amp j) (c : ℝ) (hv : ‖u‖ ≤ b.w 1000000) :
    ‖wave (law K) (focus S j c) u - boil (Many.actualCov S.g (scopeAt S j c u)).1‖ ≤
      b.w (-680000000000) := by
  have hb : cap u ≤ b.w 60000000000 :=
    b.mul_le (h.toRich.num (by norm_num : (8:ℝ) ≤ 10^80))
      (b.add_le (b.ge (by decide : (0:ℤ) ≤ 0)) hv (k := 1000001) (by decide) (by decide))
      (by positivity) (by decide)
  have ha := h.central (f := scopeAt S j c u) (fun r hr => by
    rw [scopeAt,norm_smul,rot_norm hp,one_mul]
    exact ((arrow_tame u).val _ (S.g.body_freq hr)).trans hb)
  simp only [wave,focus_stream]
  exact ha.pt
end Twist
end
end PartFocusLaw

section PartFocusNear
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S : Many.Spec K} {b : Base} {j c s : ℝ} {r : ℕ} {u : Trio}

lemma growth4_ge (u : Trio) : 1 ≤ growth4 u := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
lemma growth4_pow (u : Trio) : (1+‖u‖)^2 ≤ growth4 u :=
  pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (by decide : 2 ≤ 4)

lemma focus_near (h : Many.Ready S.g b) (hp : 0 < S.amp j) (c : ℝ) (u : Trio) :
    ‖boil (Many.actualCov S.g (scopeAt S j c u)).1 - boil (ideal (arrow u)).1‖ ≤
    b.w (-2399998)*growth4 u := by
  have hb := boil_lip (ideal_nn (arrow_tame u)) (Many.actual_nn S.g (scopeAt S j c u))
  rw [neg_zero,Real.exp_zero,one_mul] at hb
  have ht := (scope_proxy hp c u).near
  rw [mul_zero,mul_zero,zero_add] at ht
  refine hb.trans ((norm_fst_le (Many.actualCov S.g (scopeAt S j c u)-ideal (arrow u))).trans (ht.trans ?_))
  rw [show 4*(cap u*cap u) = 256*(1+‖u‖)^2 by unfold cap;ring,← mul_assoc]
  exact mul_le_mul (b.mul_le h.rate (h.toRich.num (by norm_num : (256:ℝ) ≤ 10^80))
    (by norm_num) (by decide)) (growth4_pow u) (by positivity) (b.nn _)

lemma focus_price (h : Many.Ready S.g b) (hp : 0 < S.amp j) (c : ℝ) (u : Trio) :
    ‖wave (law K) (focus S j c) u - boil (ideal (arrow u)).1‖ ≤
      b.w (-2399000)*growth4 u := by
  by_cases hu : ‖u‖ ≤ b.w 1000000
  · have hh := focus_central h hp c hu
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add
      (hh.trans (le_mul_of_one_le_right (b.nn _) (growth4_ge u))) (focus_near h hp c u)).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (b.add (by decide) (by decide)) (growth4_nn _)
  apply (norm_sub_le _ _).trans
  have h1 : ‖wave (law K) (focus S j c) u‖ ≤ 1 := prob_bound fun _ => (cis_norm _).le
  have h2 := boil_norm (ideal_nn (arrow_tame u))
  rw [neg_zero,Real.exp_zero] at h2
  have hl := (le_of_not_ge hu).trans (le_add_of_nonneg_left zero_le_one)
  have hs := pow_le_pow_left₀ (b.nn _) hl 4
  rw [b.pow] at hs
  refine (add_le_add h1 h2).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hs (b.nn _)))
  rw [b.prod]
  exact (by norm_num : (1:ℝ)+1 ≤ 2).trans (b.w2.trans (b.le (by decide)))
end Twist
end
end PartFocusNear

section PartQuadEnergy
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)

def pull (u : Trio) : Trio := (sA*(u.1-u.2.2/3),sB*u.2.1,sC*u.2.2)
def primitive (u : Trio) (t : ℝ) :=
  4*(u.1^2*t + (u.2.1^2-2*u.1*u.2.2)*(t^3/3) + u.2.2^2*(t^5/5))

lemma compass_square (u : Trio) (t : ℝ) :
    ‖compass u t‖^2 = 4*((u.1-u.2.2*t^2)^2+(u.2.1*t)^2) := by
  rw [compass,norm_mul,Complex.norm_ofNat,mul_pow,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,Complex.I_re,
    Complex.I_im,Complex.add_im,Complex.mul_im]
  ring

lemma primitive_der (u : Trio) (t : ℝ) :
    HasDerivAt (primitive u) (‖compass u t‖^2) t := by
  have h := hasDerivAt_id' t
  convert (((h.const_mul (u.1^2)).add (((h.pow 3).div_const 3).const_mul
    (u.2.1^2-2*u.1*u.2.2))).add (((h.pow 5).div_const 5).const_mul (u.2.2^2))).const_mul 4 using 1
  · rfl
  rw [compass_square]
  norm_num;ring

lemma arrow_ideal (u : Trio) : (ideal (arrow u)).1 = eu (pull u) := by
  have hc : Continuous (fun t => ‖compass u t‖^2) := by unfold compass;fun_prop
  rw [ideal_val (arrow_tame _)]
  change (∫ t in Set.Icc (0:ℝ) 1, ‖compass u t‖^2)/8 = _
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => primitive_der u x)
      (hc.intervalIntegrable _ _)]
  simp only [primitive,eu,pull,mul_pow,sA_sq,sB_sq,sC_sq]
  ring

lemma model_wave (a : ℝ) (u : Trio) :
    wave noise (model a) u = cis (u.1*a)*boil (ideal (arrow u)).1 := by
  have hh (g : Trio) : pairing u (model a g) = u.1*a+pairing (pull u) g := by
    simp only [pairing,model,pull,triMap,corr];ring
  simp only [wave,hh,cis_add,integral_const_mul,noise_char,arrow_ideal,boil]
end Twist
end
end PartQuadEnergy

section PartRephase
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S : Many.Spec K} {b : Base} {j c s : ℝ} {r : ℕ} {u : Trio}

lemma focus_renew (S : Many.Spec K) (j c : ℝ) (x y : X K) :
    focus S j c (renew S.g.body x y) = focus S j c y := by
  unfold focus
  exact sum_congr rfl fun r hr => by rw [renew_in x y hr]

lemma bias_renew (S : Many.Spec K) (b : Base) (j : ℝ) (x y : X K) :
    S.bias b j (renew S.g.body x y) = S.bias b j x := by
  rw [Many.Spec.bias,Many.Spec.bias,Many.stream_sum,Many.stream_sum]
  refine congrArg Prod.fst (sum_congr rfl fun r hr => ?_)
  rw [renew_out x y (S.g.body_sub.trans (Many.axes_odd S.g.lo))
    (Many.axes_mem.mp (S.g.right_sub hr)).2.1 (S.g.right_out hr)]

lemma wave_trio (S : Many.Spec K) (b : Base) (j c : ℝ) (u : Trio) :
    wave (law K) (trio S b j c) u =
    (∫ x, cis (u.1*S.bias b j x) ∂law K)*wave (law K) (focus S j c) u := by
  have ht := (trio_ct S b j c).measurable
  have hi := signal_int (μ := law K) (h := fun x => pairing u (trio S b j c x))
    (by unfold pairing;fun_prop)
  rw [wave,project_mean S.g.body hi,← integral_mul_const]
  simp only [project,pairing_trio,bias_renew,focus_renew,cis_add,integral_const_mul,wave]

lemma wave_rep (S : Many.Spec K) (b : Base) (j : ℝ) (u : Trio) :
    wave ((law K).prod noise) (replica (S.bias b j)) u =
    (∫ x, cis (u.1*S.bias b j x) ∂law K)*boil (ideal (arrow u)).1 := by
  have ht := rep_meas (S.bias_ct b j).measurable
  have hi := signal_int (μ := (law K).prod noise)
    (h := fun p => pairing u (replica (S.bias b j) p)) (by unfold pairing;fun_prop)
  rw [wave,integral_prod _ hi,← integral_mul_const]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => model_wave (S.bias b j x) u)
end Twist
end
end PartRephase

section PartTrioLaw
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S : Many.Spec K} {b : Base} {j c s : ℝ} {r : ℕ} {u : Trio}

lemma trio_law (h : Many.Ready S.g b) (hp : 0 < S.amp j) (c : ℝ) :
    CloseLaw b (law K) (trio S b j c) (S.bias b j) := by
  have hm := (S.bias_ct b j).measurable
  refine ⟨⟨(trio_ct ..).measurable,rep_meas hm,fun u => ?_⟩,hm⟩
  rw [wave_trio,wave_rep,← mul_sub,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (prob_bound fun x => (cis_norm _).le)).trans
    (focus_price h hp c u)

abbrev skyLaw (K : ℕ) := (law K).prod noise
def localJet (S : Many.Spec K) (b : Base) (j c s : ℝ) := dust s (trio S b j c)

lemma localJet_ct (S : Many.Spec K) (b : Base) (j c s : ℝ) :
    Continuous (localJet S b j c s) :=
  ((trio_ct S b j c).comp continuous_fst).add ((continuous_const (y := s)).smul continuous_snd)

lemma localJet_int {f : Trio → ℝ} (hf : Test f) (S : Many.Spec K) (b : Base) (j c s : ℝ) :
    Integrable (fun p => f (localJet S b j c s p)) (skyLaw K) :=
  hf.smear_int (law K) (trio_ct S b j c).measurable s

lemma localJet_price (h : Many.Ready S.g b) (hp : 0 < S.amp j) (hw : Weather b)
    (hs : Blur b s) (c : ℝ) {f : Trio → ℝ} (hf : Test f) :
    |(∫ p, f (localJet S b j c s p) ∂skyLaw K) - (∫ x, billAt f (S.bias b j x) ∂law K)| ≤
      b.w (-219997)*∫ z, |f z| := (trio_law h hp c).price_test hw hs hf
end Twist
end
end PartTrioLaw
