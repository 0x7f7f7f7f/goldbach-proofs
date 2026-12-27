import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z11Tariff
import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z07Increment
import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z10SampleShift

section PartLobe
noncomputable section
namespace Twist
open Osc MeasureTheory Set Complex
open PrimeRows (X coord)
open scoped ContDiff Topology
variable {a w u v C : ℝ} {F : ℝ → ℂ}

lemma scheme.budget {G : Param → ℝ → ℂ} (h : scheme G) :
    ∃ C : ℝ, ∀ p ∈ parBox, ∀ t ∈ Icc (1:ℝ) 2, ‖G p t‖ ≤ C := by
  obtain ⟨C,hc⟩ := ((show IsCompact parBox from isCompact_Icc).prod
    (isCompact_Icc (a := (1:ℝ)) (b := 2))).exists_bound_of_continuousOn
      (show ContDiff ℝ ∞ (Function.uncurry G) from h).continuous.continuousOn
  exact ⟨C,fun p hp t ht => hc (p,t) ⟨hp,ht⟩⟩

def stepAt (i : Fin 3) (u : ℝ) :=
  if i=0 then 1 else if u=0 then 3 else (i.val:ℝ)/u
def lobe (i : Fin 3) (u t : ℝ) : ℂ := if i=0 then 1 else
  - (Real.sin (Real.pi*(u*t-i.val)/2):ℂ)^2
def partCut (i : Fin 3) (u t : ℝ) := if stepAt i u ≤ t then lobe i u t else 0
def lobeProduct (i j : Fin 3) (p : Param) (t : ℝ) :=
  feel t * Complex.exp (-(p.1*t:ℝ)) * lobe i p.2.1 t * lobe j p.2.2 t

lemma lobe_smooth (i : Fin 3) (u : ℝ) : ContDiff ℝ ∞ (lobe i u) := by
  unfold lobe
  have hor : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
  split_ifs <;> fun_prop

lemma lobe_scheme (i j : Fin 3) : scheme (lobeProduct i j) := by
  have ht := feel_smooth
  unfold scheme Function.uncurry lobeProduct lobe
  have hor : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
  split_ifs <;> fun_prop

lemma lobe_inside (i j : Fin 3) (p : Param) : Inside (lobeProduct i j p) := by
  apply Set.Subset.trans _ feel_sup
  apply closure_mono
  intro t ht
  exact fun h => ht (by simp [lobeProduct,h])

lemma lobe_start {i : Fin 3} (ha : 1 < stepAt i u) (hb : stepAt i u ≤ 2) :
    lobe i u (stepAt i u) = 0 ∧ deriv (lobe i u) (stepAt i u) = 0 := by
  have hi : i ≠ 0 := by rintro rfl;simp [stepAt] at ha
  have hu : u ≠ 0 := by rintro rfl;norm_num [stepAt,hi] at hb
  let f (t : ℝ) := (Real.sin (Real.pi*(u*t-i.val)/2):ℂ)
  have hh : f (stepAt i u) = 0 := by
    have he : u*stepAt i u = i.val := by
      simp only [stepAt,ite_eq_right hi,ite_eq_right hu];field_simp
    unfold f;rw [he];simp
  have hf : Differentiable ℝ f := by unfold f;fun_prop
  rw [show lobe i u = fun t => -(f t)^2 from funext fun t => ite_eq_right hi]
  constructor
  · simp [hh]
  exact ((hf (stepAt i u)).hasDerivAt.pow 2).neg.deriv.trans (by simp [hh])
end Twist
end
end PartLobe

section PartStart
noncomputable section
namespace Twist
open Osc MeasureTheory Set Complex
open PrimeRows (X coord)
open scoped ContDiff Topology
variable {a w u v C : ℝ} {F : ℝ → ℂ}

def start (i j : Fin 3) (p : Param) :=
  max 1 (max (stepAt i p.2.1) (stepAt j p.2.2))

lemma touch_mul {Z Y : ℝ → ℂ} (hz : Z a = 0 ∧ deriv Z a = 0) (hd : Differentiable ℝ Z)
    (he : Differentiable ℝ Y) :
    (fun t => Z t*Y t) a = 0 ∧ deriv (fun t => Z t*Y t) a = 0 := by
  exact ⟨by simp [hz.1], ((hd a).hasDerivAt.mul (he a).hasDerivAt).deriv.trans (by simp [hz.1,hz.2])⟩

lemma start_zero (i j : Fin 3) (p : Param) (ha : a = start i j p) (hu : a ≤ 2) :
    lobeProduct i j p a = 0 ∧ deriv (lobeProduct i j p) a = 0 := by
  have hf := feel_smooth.differentiable (by simp)
  have hi := (lobe_smooth i p.2.1).differentiable (by simp)
  have hj := (lobe_smooth j p.2.2).differentiable (by simp)
  let E (t : ℝ) := Complex.exp (-(p.1*t:ℝ))
  have he : Differentiable ℝ E := by unfold E;fun_prop
  by_cases h : a ≤ 1
  · have hs := lobe_inside i j p
    exact ⟨image_eq_zero_of_notMem_tsupport fun he => by linarith [(hs he).1],
      image_eq_zero_of_notMem_tsupport fun he => by linarith [(hs.next he).1]⟩
  have hw : a = max (stepAt i p.2.1) (stepAt j p.2.2) := by unfold start at ha;grind
  rcases le_total (stepAt i p.2.1) (stepAt j p.2.2) with hl|hl
  · rw [max_eq_right hl] at hw
    have ht := lobe_start (i := j) (u := p.2.2) (by linarith) (by linarith)
    rw [← hw] at ht
    rw [show lobeProduct i j p = fun t => lobe j p.2.2 t *
        (feel t*E t*lobe i p.2.1 t) from funext fun t => mul_comm ..]
    exact touch_mul ht hj ((hf.mul he).mul hi)
  rw [max_eq_left hl] at hw
  have ht := lobe_start (i := i) (u := p.2.1) (by linarith) (by linarith)
  rw [← hw] at ht
  rw [show lobeProduct i j p = fun t => lobe i p.2.1 t *
      (feel t*E t*lobe j p.2.2 t) by ext1 t;unfold lobeProduct E;ring]
  exact touch_mul ht hi ((hf.mul he).mul hj)
end Twist
end
end PartStart

section PartSnippet
noncomputable section
namespace Twist
open Osc MeasureTheory Set Complex
open PrimeRows (X coord)
open scoped ContDiff Topology
variable {a w u v C : ℝ} {F : ℝ → ℂ}

def snippet (i j : Fin 3) (p : Param) (w : ℝ) :=
  (Icc (start i j p) 2).indicator (fun t => lobeProduct i j p t * cis (w*t))

lemma snippet_int (i j : Fin 3) (p : Param) (w : ℝ) : Integrable (snippet i j p w) := by
  have hc : Continuous (fun t => lobeProduct i j p t * cis (w*t)) := ((lobe_scheme i j).atP p).continuous.mul
    (cis_cont.comp (continuous_const.mul continuous_id'))
  exact (hc.integrableOn_Icc).integrable_indicator measurableSet_Icc

lemma snippet_cost (i j : Fin 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ parBox, ∀ w, ‖∫ t, snippet i j p w t‖ * |w|^3 ≤ C := by
  obtain ⟨x,hx⟩ := (lobe_scheme i j).next.next.budget
  obtain ⟨y,hy⟩ := (lobe_scheme i j).next.next.next.budget
  refine ⟨max 0 (x+y),le_max_left ..,fun p hp w => ?_⟩
  let a := start i j p
  rw [snippet,integral_indicator measurableSet_Icc]
  by_cases h : a ≤ 2
  · have ha : a ∈ Icc (1:ℝ) 2 := ⟨le_max_left ..,h⟩
    have hh := start_zero i j p rfl h
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le h]
    exact (third_drop ((lobe_scheme i j).atP p) (lobe_inside i j p) ha hh.1 hh.2
      (hx p hp a ha) (hy p hp) w).trans (le_max_right ..)
  rw [Icc_eq_empty h,setIntegral_empty,norm_zero,zero_mul]
  exact le_max_left ..
end Twist
end
end PartSnippet

section PartCutSum
noncomputable section
namespace Twist
open Osc MeasureTheory Set Complex
open PrimeRows (X coord)
open scoped ContDiff Topology
variable {a w u v C : ℝ} {F : ℝ → ℂ}

open Finset
def correction (u t : ℝ) := if u ≤ t then -Real.sin (Real.pi*(t-u)/2)^2 else 0

lemma cut_decompose (t : ℝ) :
    cut t = 1 + correction 1 |t| + correction 2 |t| := by
  have h₁ := Real.sin_sq_add_cos_sq (Real.pi*(|t|-1)/2)
  have h₂ : Real.sin (Real.pi*(|t|-2)/2) = - Real.cos (Real.pi*(|t|-1)/2) := by
    rw [show Real.pi*(|t|-2)/2 = Real.pi*(|t|-1)/2 - Real.pi/2 by ring,
      Real.sin_sub_pi_div_two]
  by_cases h : |t|=1
  · rw [cut,h,correction,correction];norm_num
  unfold cut correction
  split_ifs <;> first | rfl | linarith | grind | rw [h₂];nlinarith

lemma step_iff {i : Fin 3} (hi : i ≠ 0) (hu : 0 ≤ u) (hv : v ∈ Icc (1:ℝ) 2) :
    stepAt i u ≤ v ↔ (i.val:ℝ) ≤ u*v := by
  rw [stepAt,ite_eq_right hi]
  rcases hu.eq_or_lt with h|h
  · subst u
    have ht : (0:ℝ) < i.val := by exact_mod_cast (show 0 < i.val by omega)
    rw [ite_eq_left rfl,zero_mul];constructor <;> intro <;> linarith [hv.2]
  rw [ite_eq_right h.ne',div_le_iff₀ h,mul_comm]

lemma part_eq {i : Fin 3} (hi : i ≠ 0) (u : ℝ) (hv : v ∈ Icc (1:ℝ) 2) :
    partCut i |u| v = (correction i.val |u*v|:ℂ) := by
  simp only [partCut,step_iff hi (abs_nonneg _) hv,correction,abs_mul,abs_of_pos (zero_lt_one.trans_le hv.1),
    lobe,ite_eq_right hi]
  split <;> simp only [ofReal_neg,ofReal_pow,ofReal_zero]

lemma parts (u : ℝ) (hv : v ∈ Icc (1:ℝ) 2) :
    (cut (u*v):ℂ) = ∑ i, partCut i |u| v := by
  have h₀ : partCut 0 |u| v = 1 := by simp [partCut,stepAt,lobe,hv.1]
  rw [cut_decompose,Fin.sum_univ_three,h₀,part_eq (by decide) u hv,part_eq (by decide) u hv]
  norm_num
end Twist
end
end PartCutSum

section PartSnipSum
noncomputable section
namespace Twist
open Osc MeasureTheory Set Complex
open PrimeRows (X coord)
open scoped ContDiff Topology
variable {a w u v C : ℝ} {F : ℝ → ℂ}

open Finset
def args (u v : ℝ) : Param := (u+v,|u|,|v|)
def sky (u v w t : ℝ) := Complex.exp (-((u+v)*t:ℝ)) *
  (cut (u*t):ℂ) * (cut (v*t):ℂ) * cis (w*t)

lemma snippet_eq (i j : Fin 3) (u v w t : ℝ) :
    snippet i j (args u v) w t =
    feel t * Complex.exp (-((u+v)*t:ℝ)) * partCut i |u| t * partCut j |v| t * cis (w*t) := by
  unfold snippet
  by_cases h : feel t = 0
  · simp [indicator,lobeProduct,h]
  have ht : t ∈ Icc (1:ℝ) 2 := by
    obtain ⟨h₁,h₂⟩ := feel_on h;exact ⟨by linarith,by linarith⟩
  simp only [indicator,Set.mem_Icc,start,args,max_le_iff,ht.1,ht.2,true_and,and_true,lobeProduct,partCut]
  by_cases hi : stepAt i |u| ≤ t <;> by_cases hj : stepAt j |v| ≤ t <;> simp [hi,hj]

lemma snippet_expand (u v w t : ℝ) :
    feel t * sky u v w t = ∑ i, ∑ j, snippet i j (args u v) w t := by
  simp_rw [snippet_eq]
  by_cases h : feel t = 0
  · simp [h]
  have ht : t ∈ Icc (1:ℝ) 2 := by
    obtain ⟨h₁,h₂⟩ := feel_on h;exact ⟨by linarith,by linarith⟩
  rw [sky,parts _ ht,parts _ ht]
  simp only [← Finset.sum_mul,← Finset.mul_sum,← mul_assoc]

lemma sky_sum (u v w : ℝ) :
    sample (sky u v w) = ∑ i, ∑ j, ∫ t, snippet i j (args u v) w t := by
  unfold sample
  simp_rw [snippet_expand]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => snippet_int i j _ _]
  exact sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => snippet_int i j _ _
end Twist
end
end PartSnipSum

section PartSkyCost
noncomputable section
namespace Twist
open Osc MeasureTheory Set Complex
open PrimeRows (X coord)
open scoped ContDiff Topology
variable {a w u v C : ℝ} {F : ℝ → ℂ}

open Finset

lemma sky_zero (h : 2 ≤ |u| ∨ 2 ≤ |v|) (w : ℝ) : sample (sky u v w) = 0 := by
  unfold sample
  have he (t : ℝ) : feel t * sky u v w t = 0 := by
    by_cases ht : feel t = 0
    · rw [ht,zero_mul]
    have hl : 1 ≤ t := by linarith [(feel_on ht).1]
    have hc (y : ℝ) (hy : 2 ≤ |y|) : cut (y*t)=0 := by
      apply cut_off
      rw [abs_mul]
      exact hy.trans (le_mul_of_one_le_right (abs_nonneg _) (hl.trans (le_abs_self _)))
    rcases h with h|h <;> simp [sky,hc _ h]
  simp_rw [he,integral_zero]

lemma sky_cost :
    ∃ C : ℝ, ∀ u v w, ‖sample (sky u v w)‖ * |w|^3 ≤ C := by
  choose M hm hd using snippet_cost
  refine ⟨∑ i, ∑ j, M i j, fun u v w => ?_⟩
  by_cases h : 2 ≤ |u| ∨ 2 ≤ |v|
  · rw [sky_zero h,norm_zero,zero_mul]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => hm i j
  push Not at h
  have hp : args u v ∈ parBox := by
    obtain ⟨hu,hv⟩ := h
    have hh := abs_lt.mp hu;have ht := abs_lt.mp hv
    simp only [parBox,args,Set.mem_Icc,Prod.mk_le_mk]
    exact ⟨⟨by linarith,by linarith [abs_nonneg u],by linarith [abs_nonneg v]⟩,
      by linarith,by linarith,by linarith⟩
  rw [sky_sum]
  have hn := pow_nonneg (abs_nonneg w) 3
  apply (mul_le_mul_of_nonneg_right (norm_sum_le ..) hn).trans
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  apply (mul_le_mul_of_nonneg_right (norm_sum_le ..) hn).trans
  rw [sum_mul];exact sum_le_sum fun j _ => hd i j _ hp w
end Twist
end
end PartSkyCost

section PartSkyPhase
noncomputable section
namespace Twist
open Osc MeasureTheory Set Complex
open PrimeRows (X coord)
open scoped ContDiff Topology
variable {a w u v C : ℝ} {F : ℝ → ℂ}

open scoped ComplexConjugate
def side (j T : ℝ) (z : ℂ) := localBell j z * wideBell T z
def kernel (L : ℝ) (z y : ℂ) :=
  sample (sky (L*z.im) (L*y.im) (L*(z.re-y.re)))

lemma side_real (j T : ℝ) (z : ℂ) : conj (side j T z) = side j T z := by
  simp [side,localBell,wideBell]
lemma side_le (j T : ℝ) (z : ℂ) : ‖side j T z‖ ≤ 1 := by
  simp only [side,localBell,wideBell,norm_mul,norm_real,Real.norm_eq_abs,
    abs_of_nonneg (bell_nonneg _)]
  exact mul_le_one₀ (bell_le _) (bell_nonneg _) (bell_le _)

lemma phase_split (L v : ℝ) (z y : ℂ) :
    tone (L*v) z * conj (tone (L*v) y) =
    Complex.exp (-((L*z.im+L*y.im)*v:ℝ))*cis (L*(z.re-y.re)*v) := by
  unfold tone cis
  rw [← exp_conj,← Complex.exp_add,← Complex.exp_add]
  congr 1
  apply Complex.ext <;> simp <;> ring

lemma split_piece (j k T L v : ℝ) (z y : ℂ) :
    piece j T (L*v) z * conj (piece k T (L*v) y) =
      side j T z * side k T y * sky (L*z.im) (L*y.im) (L*(z.re-y.re)) v := by
  have he (j : ℝ) (z : ℂ) : piece j T (L*v) z =
      side j T z * (cut (L*z.im*v):ℂ) * tone (L*v) z := by
    rw [mul_right_comm L z.im];rfl
  rw [he,he,map_mul,map_mul,side_real,conj_ofReal,sky]
  rw [mul_mul_mul_comm _ (tone _ _),phase_split]
  ring
end Twist
end
end PartSkyPhase

section PartRoster
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S U : Many.Spec K} {b : Base} {L T l : ℝ} {j k a : ℤ}

open scoped Classical ComplexConjugate


def roster (S : Many.Spec K) (j r : ℝ) (x : X K) :=
  if h : (zeros (tile j r) (S.bright x)).Finite then h.toFinset else (∅ : Finset ℂ)
def mult (S : Many.Spec K) (x : X K) (z : ℂ) := analyticOrderNatAt (S.bright x) z

lemma roster_eq (h : Many.Bench S b j) (x : X K) (r : ℝ) (hr : r ≤ 4) :
    roster S j r x = (h.cell.table.finite x).toFinset.filter (· ∈ tile j r) := by
  have hi : zeros (tile j r) (S.bright x) ⊆ zeros (tile j 4) (S.bright x) :=
    fun _ hz => ⟨⟨hz.1.1.trans hr,hz.1.2.trans hr⟩,hz.2⟩
  rw [roster,dite_eq_left ((h.cell.table.finite x).subset hi)]
  ext z
  rw [mem_filter,Set.Finite.mem_toFinset,Set.Finite.mem_toFinset]
  exact ⟨fun hz => ⟨hi hz,hz.1⟩,fun hz => ⟨hz.2,hz.1.2⟩⟩

lemma roster_mem (h : Many.Bench S b j) (x : X K) {r : ℝ} (hr : r ≤ 4) {z : ℂ} :
    z ∈ roster S j r x ↔ z ∈ tile j r ∧ S.bright x z=0 := by
  rw [roster_eq h x r hr,mem_filter,Set.Finite.mem_toFinset]
  exact ⟨fun hz => ⟨hz.2,hz.1.2⟩,
    fun hz => ⟨⟨⟨hz.1.1.trans hr,hz.1.2.trans hr⟩,hz.2⟩,hz.1⟩⟩

lemma roster_mass (h : Many.Bench S b j) (x : X K) :
    ∑ z ∈ roster S j 1 x, (mult S x z:ℝ) ≤ wall S j x := by
  have hx := roster_eq h x 1 (by norm_num)
  apply le_trans _ (Complex.re_le_norm _)
  rw [Many.Spec.reader,h.cell.table.eq,trace,Complex.re_sum]
  simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
  rw [hx]
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset (· ∈ tile j 1) (h.cell.table.finite x).toFinset)
    (fun z _ _ => mul_nonneg (Nat.cast_nonneg _) (cover_nn _ _)))
  exact sum_congr rfl fun z hz => by
    rw [cover_eq (mem_filter.mp hz).2,Complex.one_re,mul_one];rfl
end Twist
end
end PartRoster

section PartPulseKernel
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S U : Many.Spec K} {b : Base} {L T l : ℝ} {j k a : ℤ}

structure Decay (b : Base) : Prop where
  cube : ∀ u v w, ‖sample (sky u v w)‖ * |w|^3 ≤ b.w 1
  real : ∀ w, ‖sample (fun t => cis (w*t))‖ * |w|^200 ≤ b.w 1

lemma decay_exists : ∃ C : ℝ, ∀ b : Base, C ≤ b.w 1 → Decay b := by
  obtain ⟨x,hx⟩ := sky_cost
  obtain ⟨y,hy⟩ := speed_bound 200
  exact ⟨max x y,fun b h =>
    ⟨fun u v w => (hx u v w).trans ((le_max_left ..).trans h),
      fun w => (hy w).trans ((le_max_right ..).trans h)⟩⟩

lemma Decay.drop (h : Decay b) (p : Pulse b L) (z y : ℂ) :
    ‖kernel L z y‖ * |z.re-y.re|^3 ≤ b.w (-179999) := by
  have ht := h.cube (L*z.im) (L*y.im) (L*(z.re-y.re))
  rw [abs_mul,abs_of_pos p.pos,mul_pow,mul_left_comm _ (L^3)] at ht
  change L^3*(‖kernel L z y‖ * |z.re-y.re|^3) ≤ _ at ht
  apply (mul_le_mul_iff_right₀ (pow_pos p.pos 3)).mp
  refine ht.trans ?_
  rw [p.rate,b.pow,b.prod]
  exact b.le (by decide)

lemma apart_price (h : Decay b) (p : Pulse b L) (hb : Rich b) (hd : 4 ≤ distAt j k)
    {z y : ℂ} (hz : z ∈ tile j 1) (hy : y ∈ tile k 1) :
    ‖kernel L z y‖ * (1+distAt j k)^3 ≤ b.w (-179998) := by
  have he : 1+distAt j k ≤ 3*|z.re-y.re| := by
    have ht : distAt j k ≤ 1+|z.re-y.re|+1 := by
      rw [distAt,abs_le];constructor <;> linarith [abs_le.mp hz.1,abs_le.mp hy.1,
        le_abs_self (z.re-y.re),neg_le_abs (z.re-y.re)]
    linarith
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) he 3) (norm_nonneg _)).trans
  rw [mul_pow,mul_left_comm]
  exact b.mul_le (hb.num (by norm_num)) (h.drop p z y) (by positivity) le_rfl
end Twist
end
end PartPulseKernel
