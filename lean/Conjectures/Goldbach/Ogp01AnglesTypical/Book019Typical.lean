import Conjectures.Goldbach.Ogp01AnglesTypical.Book001Engine
import Conjectures.Goldbach.Ogp01AnglesTypical.Book008PrimeMass
import Conjectures.Goldbach.Ogp01AnglesTypical.Book013Translation
import Conjectures.Goldbach.Ogp01AnglesTypical.Book015Poisson
import Conjectures.Goldbach.Ogp01AnglesTypical.Book018Typical
import Mathlib
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01AnglesTypicalProof

-- Typical.Model
section
noncomputable section
open Finset Filter OGP.Gain.Pairs OGP.Model GLPrime.Law.Mean
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Law.SieveWeight
variable {z : ℂ} {X x y B C : ℝ} {M N n q a b p d H : ℕ}
variable {k h : ℕ}
def model (X : ℝ) (n : ℕ) := weight (period (center X)) n / (X:ℂ)
lemma shifted_sum (n h : ℕ) (f : ℕ → ℂ) :
    (∑ i ∈ Icc 1 n, f (i+h)) = ∑ j ∈ Ioc h (n+h), f j := by
  refine sum_nbij' (fun i => i+h) (fun j => j-h) ?_ ?_ ?_ ?_ ?_
  · intro i hi;rw [mem_Icc] at hi;rw [mem_Ioc];omega
  · intro j hj;rw [mem_Ioc] at hj;rw [mem_Icc];omega
  · intro i hi;exact Nat.add_sub_cancel _ _
  · intro j hj;exact Nat.sub_add_cancel (mem_Ioc.mp hj).1.le
  intros;rfl
lemma shift_pref (hM : 0 < M) (n h : ℕ) (z : ℂ) :
    (∑ i ∈ Icc 1 n, weight M i*multiplicity z (i+h)) =
    pref z (n+h) M (unshift M h)-pref z h M (unshift M h) := by
  let f (m : ℕ) := weight M (m+unshift M h)*multiplicity z m
  refine Eq.trans (b:=∑ i ∈ Icc 1 n, f (i+h)) (sum_congr rfl fun i _ => ?_) ?_
  · simp only [f,weight_undo hM]
  rw [shifted_sum,pref,pref,seq_nat,seq_nat,eq_sub_iff_add_eq,add_comm]
  exact sum_Ioc_consecutive f (Nat.zero_le h) (Nat.le_add_left h n)
lemma model_cf (X : ℝ) (h : ℕ) (z : ℂ) :
    cf (shifts X) (model X) (full h) z =
    (pref z (⌊X⌋₊+h) (period (center X)) (unshift (period (center X)) h) -
      pref z h (period (center X)) (unshift (period (center X)) h)) / (X:ℂ) := by
  rw [← shift_pref (period_pos _),sum_div,cf,shifts]
  exact sum_congr rfl fun i _ => by rw [model,div_mul_eq_mul_div];rfl
lemma bounds (hs : Sized X) : center X ≤ X := by
  unfold center
  exact (Real.log_le_self (by linarith [hs.log_big] : 0 ≤ log X)).trans (Real.log_le_self hs.pos.le)
lemma loss_pow (hy : 0 < y) : loss y^5 = y^(1/4:ℝ) := by
  rw [loss,← Real.rpow_mul_natCast hy.le];norm_num
lemma end_error (hs : Sized X) (hz : ‖z‖ = 1) :
    ‖((⌊X⌋₊:ℂ)-X)*poisson (center X) z‖ ≤
      X*(loss (center X)^5*budget (center X) z) := by
  have hx := hs.pos
  have hy := hs.positive
  have hr := hs.loss
  rw [norm_mul,bernorm,← Complex.ofReal_natCast,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hx.le))]
  calc
    _ ≤ 1 := (mul_le_of_le_one_right (sub_nonneg.mpr (Nat.floor_le hx.le))
      (damp_one hz hy.le)).trans (by linarith [Nat.lt_floor_add_one X])
    _ ≤ X*(1/center X) := by rw [← mul_div_assoc,mul_one,one_le_div hy];exact bounds hs
    _ ≤ _ := mul_le_mul_of_nonneg_left ((budget_ge _ _).trans
      (le_mul_of_one_le_left (budget_nn hy.le _) (one_le_pow₀ hr))) hx.le
lemma model_pulse (hs : Sized X) (hc : Close X) (hh : √X ≤ h) (hu : (h:ℝ) ≤ X) :
    Pulse (shifts X) (model X) (full h) (center X) (22*center X^(1/4:ℝ)) := by
  intro z hz
  have hx := hs.pos
  have hy := hs.positive
  have hl : √X ≤ ((⌊X⌋₊+h:ℕ):ℝ) := hh.trans (Nat.cast_le.mpr (Nat.le_add_left h _))
  have ht : ((⌊X⌋₊+h:ℕ):ℝ) ≤ 2*X := by
    rw [Nat.cast_add];linarith [Nat.floor_le hx.le]
  let k := unshift (period (center X)) h
  let u := poisson (center X) z
  let w (n : ℕ) := pref z n (period (center X)) k
  have ha := prefix_bound hs hc hl ht hz k
  have hb := prefix_bound hs hc hh (by linarith) hz k
  have hv := budget_nn hy.le z
  have hr := zero_lt_one.trans_le hs.loss
  have he := end_error hs hz
  have h₁ := ha.trans (mul_le_mul_of_nonneg_right ht (by positivity))
  have h₂ := hb.trans (mul_le_mul_of_nonneg_right hu (by positivity))
  rw [model_cf,div_sub' (by exact_mod_cast hx.ne' : (X:ℂ) ≠ 0),norm_div,Complex.norm_real,
    Real.norm_of_nonneg hx.le,div_le_iff₀ hx,← loss_pow hy]
  change ‖w (⌊X⌋₊+h) - w h - X*u‖ ≤ _
  rw [show w (⌊X⌋₊+h)-w h-X*u =
      (w (⌊X⌋₊+h)-↑(⌊X⌋₊+h:ℕ)*u) - (w h-h*u)+((⌊X⌋₊:ℂ)-X)*u by push_cast;ring]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add h₁ h₂)) he).trans_eq ?_)
  ring
lemma model_gauss (hs : Sized X) (hc : Close X) (hh : √X ≤ h) (hu : (h:ℝ) ≤ X) (j : ℤ) :
    ‖atom (shifts X) (model X) (full h) j - (gauss (center X) j:ℂ)‖ ≤
      23*densityCost / (center X)^(3/4:ℝ) := by
  have hp := hs.positive
  have hv := (model_pulse hs hc hh hu).local_limit hp (by positivity) j
  refine hv.trans ?_
  have h₁ : 1 ≤ center X^(1/4:ℝ) := Real.one_le_rpow (by linarith [hs.base]) (by norm_num)
  have hd := cost_pos.le
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (show 22*center X^(1/4:ℝ)+1 ≤ 23*center X^(1/4:ℝ) by linarith) hd) hp.le).trans_eq ?_
  rw [div_eq_div_iff hp.ne' (by positivity),mul_assoc,mul_assoc,← Real.rpow_add hp]
  norm_num
  ring
end GLPrime.Law.SieveWeight
end
end

-- Typical.Atoms
section
noncomputable section
open Finset Filter OGP.Gain.Pairs OGP.Model GLPrime.Law.Mean
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Law.SieveWeight
variable {z : ℂ} {X x y B C : ℝ} {M N n q a b p d H : ℕ}
open GLPrime.Circle
variable {h : ℕ} {j : ℤ}
lemma two_period (hy : 0 < y) (hk : 2 ≤ cutoff y) : 2 ∣ period y :=
  dvd_prod_of_mem (fun p => p)
    ((mem_primes (cutoff_pos hy).le).mpr ⟨Nat.prime_two,by norm_num;exact hk⟩)
lemma zero (hy : 0 < y) (hk : 2 ≤ cutoff y) : weight (period y) 0 = 0 := by
  rw [weight,ite_eq_right]
  intro he
  have ht : period y = 1 := by simpa [Nat.Coprime] using he
  exact Nat.prime_two.not_dvd_one (ht ▸ two_period hy hk)
lemma drop_zero {f : ℕ → ℂ} (X : ℝ) (hf : f 0 = 0) :
    (∑ n ∈ line X, f n) = ∑ n ∈ shifts X, f n := by
  symm
  apply sum_subset
  · intro n hn
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hn).2)
  intro n hn he
  have hv := Nat.lt_succ_iff.mp (mem_range.mp hn)
  have ht : n = 0 := by
    by_contra h
    exact he (mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr h,hv⟩)
  rwa [ht]
lemma atom_prime (N : ℕ) (X : ℝ) (h : ℕ) (j : ℤ) :
    atom (line X) (primesOnly N) (full h) j / X = atom (good N X) (test X) (full h) j := by
  let S := (line X).filter (fun p => p.Prime ∧ ¬p ∣ N)
  have he : S = good N X := by
    ext n
    simp only [S,line,good,mem_filter,mem_range,mem_Icc,Nat.lt_succ_iff]
    exact ⟨fun h => ⟨⟨h.2.1.two_le,h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩
  rw [← he,atom,atom]
  simp only [S,sum_filter,sum_div,primesOnly,restrictPrime,test]
  refine sum_congr rfl fun n _ => ?_
  split_ifs <;> simp
lemma atom_model (hs : Sized X) (hk : 2 ≤ cutoff (center X)) (h : ℕ) (j : ℤ) :
    atom (line X) (weight (period (center X))) (full h) j / X =
      atom (shifts X) (model X) (full h) j := by
  rw [atom,atom,sum_filter,sum_filter,drop_zero X (by simp [zero hs.positive hk]),sum_div]
  refine sum_congr rfl fun n _ => ?_
  split <;> simp [model]
lemma atom_diff (hs : Sized X) (hk : 2 ≤ cutoff (center X)) (N h : ℕ) (j : ℤ) :
    atom (line X) (discrepancy N X) (full h) j / X =
      atom (good N X) (test X) (full h) j - atom (shifts X) (model X) (full h) j := by
  rw [← atom_prime,← atom_model hs hk]
  simp only [atom,discrepancy,diff,sum_sub_distrib,sub_div]
def bad (N : ℕ) (X : ℝ) :=
  exceptional (shifts X) (line X) (discrepancy N X) full (X/center X^(3/4:ℝ))
lemma bad_cost (hx : 0 < X) (hy : 1 ≤ y) :
    884*X^3/(cutoff y)^2 ≤ (884*X/y^(1/3:ℝ))*(X/y^(3/4:ℝ))^2 := by
  have hp := zero_lt_one.trans_le hy
  rw [div_pow,div_mul_div_comm]
  refine div_le_div₀ (by positivity) (by exact le_of_eq (by ring)) (by positivity) ?_
  rw [cutoff,← Real.rpow_mul_natCast hp.le,← Real.rpow_mul_natCast hp.le,
    ← Real.rpow_add hp]
  exact Real.rpow_le_rpow_of_exponent_le hy (by norm_num)
lemma exceptional_bound (hN : 0 < N) :
    ∀ᶠ X : ℝ in atTop, ((bad N X).card:ℝ) ≤ 884*X/center X^(1/3:ℝ) := by
  filter_upwards [compare hN,sized] with X he hs
  have hx := hs.pos
  have hy := hs.positive
  have ht : 0 < X/center X^(3/4:ℝ) := by positivity
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos ht)
  have hu := discard (A:=full) (w:=discrepancy N X) (S:=line X) (V:=shifts X) ht
    (fun z hz => he (multiplicity z) (bounded_power hz))
  exact hu.trans (bad_cost hx (by linarith [hs.base]))
theorem outside (hs : Sized X) (hk : 2 ≤ cutoff (center X)) (hc : Close X)
    (hh : h ∈ shifts X) (ht : √X ≤ h) (hu : h ∉ bad N X) :
    Main (good N X) (full h) X (center X) ((1+23*densityCost)/center X^(3/4:ℝ)) := by
  intro j
  have hx := hs.pos
  have h₁ := model_gauss hs hc ht ((Nat.le_floor_iff hx.le).mp (mem_Icc.mp hh).2) j
  have h₂ : ‖atom (good N X) (test X) (full h) j -
      atom (shifts X) (model X) (full h) j‖ ≤ 1/center X^(3/4:ℝ) := by
    rw [← atom_diff hs hk,norm_div,Complex.norm_real,Real.norm_of_nonneg hx.le]
    exact (div_le_div_of_nonneg_right (not_exceptional hh hu j) hx.le).trans_eq (by field_simp)
  rw [add_div]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₂ h₁)
end GLPrime.Law.SieveWeight
end
end

-- Typical.Main
section
noncomputable section
open Finset Filter OGP.Gain.Pairs OGP.Model GLPrime.Law.Mean
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Law.SieveWeight
variable {z : ℂ} {X x y B C : ℝ} {M N n q a b p d H : ℕ}
lemma short_shifts (hs : Sized X) :
    ((shifts √X).card:ℝ) ≤ X/(center X)^(1/3:ℝ) := by
  have hx := hs.pos
  have hy := hs.positive
  have he : center X^(1/3:ℝ) ≤ √X := by
    refine (Real.rpow_le_self_of_one_le (by linarith [hs.base]) (by norm_num)).trans ?_
    apply (Real.le_sqrt hy.le hx.le).mpr
    exact (show center X^2 ≤ (2*center X)^2 by nlinarith).trans
      (hs.room.trans (Real.log_le_self hx.le))
  rw [shifts,Nat.card_Icc,Nat.add_sub_cancel,le_div_iff₀ (by positivity)]
  exact (mul_le_mul (Nat.floor_le (Real.sqrt_nonneg X)) he (by positivity)
    (by positivity)).trans_eq (Real.mul_self_sqrt hx.le)
lemma outside_short {h : ℕ} (hh : h ∈ shifts X) (hu : h ∉ shifts √X) : √X ≤ h := by
  exact le_of_not_gt (fun he => hu (mem_Icc.mpr ⟨(mem_Icc.mp hh).1,Nat.le_floor he.le⟩))
theorem main (hN : 0 < N) : TypicalMain N := by
  have hp := cost_pos
  refine ⟨885+23*densityCost,by positivity,?_⟩
  filter_upwards [sized,close,exceptional_bound hN,
    (cutoff_top.comp OGP.Gain.Pairs.center_top).eventually_ge_atTop 2] with X hs hc hb hk
  have hx := hs.pos
  have hy := hs.positive
  refine ⟨shifts √X ∪ bad N X,?_,?_⟩
  · refine (Nat.cast_le.mpr (card_union_le _ _)).trans ?_
    rw [Nat.cast_add]
    refine (add_le_add (short_shifts hs) hb).trans ?_
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  intro h hh hu j
  obtain ⟨hs',hb'⟩ := not_or.mp (mt mem_union.mpr hu)
  exact (outside hs hk hc hh (outside_short hh hs') hb' j).trans
    (div_le_div_of_nonneg_right (by linarith) (by positivity))
end GLPrime.Law.SieveWeight
end
end

-- Smooth.Gaussian
section
namespace GLPrime.Smooth
open MeasureTheory Complex Filter
noncomputable section
def wave (v u : ℝ) : ℂ := cexp ((v:ℂ)*I*u)
def gauss (u : ℝ) : ℝ := Real.exp (-(1/2)*u^2)
def mass := ∫ u : ℝ, gauss u
theorem wave_norm (v u : ℝ) : ‖wave v u‖ = 1 := by simp [wave,norm_exp]
theorem wave_diff (v u : ℝ) :
    HasDerivAt (wave v) (wave v u * (v*I)) u := by
  have h := ((hasDerivAt_id' u).ofReal_comp.const_mul ((v:ℂ)*I)).cexp
  simpa only [ofReal_one,mul_one,wave] using! h
theorem wave_cont (v : ℝ) : Continuous (wave v) :=
  continuous_iff_continuousAt.mpr fun x => (wave_diff v x).continuousAt
theorem gauss_pos (u : ℝ) : 0 < gauss u := Real.exp_pos _
theorem gauss_diff (u : ℝ) : HasDerivAt gauss (-(u*gauss u)) u := by
  convert (((hasDerivAt_id' u).pow 2).const_mul (-(1/2:ℝ))).exp using 1
  · rfl
  · simp only [gauss,Pi.pow_apply]
    norm_num
    ring
theorem gauss_cont : Continuous gauss :=
  continuous_iff_continuousAt.mpr fun x => (gauss_diff x).continuousAt
theorem gauss_int : Integrable gauss := integrable_exp_neg_mul_sq (by norm_num)
theorem mass_pos : 0 < mass := by
  unfold mass gauss
  rw [integral_gaussian]
  positivity
def majorant (k : ℕ) (u : ℝ) := (1+|u|)^k * gauss u
theorem majorant_int (k : ℕ) : Integrable (majorant k) := by
  have h := (integrable_rpow_mul_exp_neg_mul_sq (b := 1/2) (by norm_num)
    (show -1 < (k:ℝ) by linarith [Nat.cast_nonneg (α := ℝ) k])).norm
  have h₀ : Integrable (fun u : ℝ => |u|^k * gauss u) := by
    simpa only [Real.rpow_natCast,Real.norm_eq_abs,abs_mul,abs_pow,Real.abs_exp,gauss] using h
  apply ((gauss_int.add h₀).const_mul (2^k:ℝ)).mono'
    (show Continuous (majorant k) by unfold majorant gauss; fun_prop).aestronglyMeasurable
  filter_upwards with u
  change ‖(1+|u|)^k*gauss u‖ ≤ 2^k * (gauss u + |u|^k*gauss u)
  have hg := gauss_pos u
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),← one_add_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hg.le
  rcases le_total |u| 1 with hu|hu
  · exact (pow_le_pow_left₀ (by positivity) (by linarith : 1+|u| ≤ 2) k).trans
      (le_mul_of_one_le_right (by positivity) (by simp))
  · apply le_trans (pow_le_pow_left₀ (by positivity) (by linarith : 1+|u| ≤ 2*|u|) k)
    rw [mul_pow]
    gcongr
    linarith
theorem majorant_nonneg (k : ℕ) (u : ℝ) : 0 ≤ majorant k u :=
  mul_nonneg (by positivity) (gauss_pos _).le
theorem gauss_transform (v : ℝ) :
    (∫ u : ℝ, (gauss u:ℂ) * wave v u) = (mass:ℂ) * gauss v := by
  have h (v : ℝ) : (∫ u : ℝ, (gauss u:ℂ)*wave v u) =
      (Real.pi / (1/2:ℂ))^(1/2:ℂ) * (gauss v:ℂ) := by
    have he := integral_cexp_quadratic (b := -(1/2:ℂ)) (by norm_num) ((v:ℂ)*I) 0
    rw [neg_neg] at he
    refine Eq.trans ?_ (he.trans ?_)
    · apply integral_congr_ae
      filter_upwards with u
      simp only [gauss,wave,ofReal_exp,ofReal_mul,ofReal_pow,ofReal_neg,ofReal_div,
        ofReal_one,ofReal_ofNat,add_zero,exp_add]
    · unfold gauss
      rw [ofReal_exp,ofReal_mul,ofReal_neg,ofReal_div,ofReal_one,ofReal_ofNat,ofReal_pow,
        mul_pow,I_sq]
      congr 2
      ring
  have hz := h 0
  have e : (Real.pi / (1/2:ℂ))^(1/2:ℂ) = (mass:ℂ) := by
    simpa only [wave,ofReal_zero,zero_mul,exp_zero,mul_one,show gauss 0 = 1 by simp [gauss],
      ofReal_one,integral_complex_ofReal,mass] using hz.symm
  rw [h,e]
end
end GLPrime.Smooth
end

-- Smooth.GaussianStrip
section
namespace GLPrime.Smooth.Smoothed
open Complex MeasureTheory Filter Set
open scoped Topology Interval
noncomputable section
def line (σ u : ℝ) : ℂ := ↑σ + ↑u*I
@[simp] theorem line_re (σ u : ℝ) : (line σ u).re = σ := by simp [line]
@[simp] theorem line_im (σ u : ℝ) : (line σ u).im = u := by simp [line]
theorem line_cont (σ : ℝ) : Continuous (line σ) := by unfold line; fun_prop
theorem majorant_limit (k : ℕ) : Tendsto (majorant k) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => 1+x) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
  apply squeeze_zero_norm' (a:=fun x : ℝ => (1+x)^k * Real.exp (-(1+x))) _
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp h)
  filter_upwards [eventually_ge_atTop (4:ℝ)] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (majorant_nonneg k x),majorant,abs_of_pos (by linarith : 0 < x)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
theorem majorant_even (k : ℕ) (u : ℝ) : majorant k (-u) = majorant k u := by
  simp only [majorant,gauss,abs_neg,neg_sq]
def verticalInt (F : ℂ → ℂ) (σ : ℝ) := ∫ u : ℝ, F (line σ u)
theorem contour {F : ℂ → ℂ} {a b C : ℝ} {k : ℕ}
    (hd : ∀ z : ℂ, z.re ∈ uIcc a b → DifferentiableAt ℂ F z)
    (hg : ∀ z : ℂ, z.re ∈ uIcc a b → ‖F z‖ ≤ C * majorant k z.im) :
    verticalInt F a = verticalInt F b := by
  have hi (x : ℝ) (hx : x ∈ uIcc a b) : Integrable (fun u => F (line x u)) := by
    have hc : Continuous (fun u => F (line x u)) := continuous_iff_continuousAt.mpr fun u =>
      (hd _ (by simpa)).continuousAt.comp (line_cont x).continuousAt
    exact ((majorant_int k).const_mul C).mono' hc.aestronglyMeasurable
      (.of_forall fun u => by simpa using hg (line x u) (by simpa))
  let J (u : ℝ) := ∫ x in a..b, F (line x u)
  have hj (u : ℝ) : ‖J u‖ ≤ C * majorant k u * |b-a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    simpa using hg (line x u) (by simpa using (uIoc_subset_uIcc hx))
  have hm : Tendsto (fun u => C * majorant k u * |b-a|) atTop (𝓝 0) := by
    simpa using ((majorant_limit k).const_mul C).mul_const |b-a|
  have hplus := squeeze_zero_norm' (Eventually.of_forall hj) hm
  have hminus := squeeze_zero_norm' (f := fun u => J (-u))
    (Eventually.of_forall (fun u => by simpa only [majorant_even] using hj (-u))) hm
  have ht (x : ℝ) (hx : x ∈ uIcc a b) :=
    (intervalIntegral_tendsto_integral (hi x hx) tendsto_neg_atTop_atBot
      (tendsto_id (α:=ℝ))).const_mul I
  have h := (((hminus.sub hplus).add (ht b right_mem_uIcc)).sub (ht a left_mem_uIcc))
  have e (u : ℝ) :
      J (-u) - J u + I * (∫ y in -u..u, F (line b y)) - I * (∫ y in -u..u, F (line a y)) = 0 :=
    integral_boundary_rect_eq_zero_of_differentiableOn F ⟨a,-u⟩ ⟨b,u⟩
      fun z hz => (hd z hz.1).differentiableWithinAt
  have eq := tendsto_nhds_unique (h.congr' (.of_forall e)) tendsto_const_nhds
  rw [sub_zero,zero_add,sub_eq_zero] at eq
  exact (mul_left_cancel₀ I_ne_zero eq).symm
end
end GLPrime.Smooth.Smoothed
end

-- Hybrid.Rectangle
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Hybrid
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex Set MeasureTheory
open scoped BigOperators Interval
noncomputable def rectBoundaryIntegral (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, f (x + c * I)) - (∫ x : ℝ in a..b, f (x + d * I)) +
    I * (∫ y : ℝ in c..d, f (b + y * I)) - I * (∫ y : ℝ in c..d, f (a + y * I))
lemma integral_div_affine (u v : ℂ) (a b : ℝ)
    (hpath : ∀ t ∈ [[a, b]], (t : ℂ) * v + u ∈ slitPlane) :
    (∫ t : ℝ in a..b, v / ((t : ℂ) * v + u)) =
      log ((b : ℂ) * v + u) - log ((a : ℂ) * v + u) := by
  have hint : IntervalIntegrable (fun t : ℝ => v / ((t : ℂ) * v + u)) volume a b :=
    (continuousOn_const.div (by fun_prop) fun t ht => slitPlane_ne_zero (hpath t ht)).intervalIntegrable
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ => log ((s : ℂ) * v + u)) (fun t ht => ?_) hint
  have hreal : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := by
    have hf : (ofRealCLM : ℝ → ℂ) = (fun s : ℝ => (s : ℂ)) := rfl
    simpa only [hf, ofRealCLM_apply, ofReal_one] using (ofRealCLM.hasDerivAt (x := t))
  have haff : HasDerivAt (fun s : ℝ => (s : ℂ) * v + u) v t := by
    simpa only [one_mul] using (hreal.mul_const v).add_const u
  simpa only [Function.comp_def, smul_eq_mul, div_eq_mul_inv] using
    (hasDerivAt_log (hpath t ht)).scomp t haff
lemma horizontal_inv (p : ℂ) (a b y : ℝ) (hy : y ≠ p.im) :
    (∫ x : ℝ in a..b, ((x : ℂ) + y * I - p)⁻¹) =
      log ((b : ℂ) + y * I - p) - log ((a : ℂ) + y * I - p) := by
  have hs (t : ℝ) : (t : ℂ) * 1 + ((y : ℂ) * I - p) ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    right
    simpa [add_im, sub_im, mul_im] using sub_ne_zero.mpr hy
  simpa only [mul_one, one_div, add_sub_assoc] using
    integral_div_affine ((y : ℂ) * I - p) 1 a b (fun t _ => hs t)
lemma vertical_inv_right (p : ℂ) (x a b : ℝ) (hx : p.re < x) :
    I * (∫ y : ℝ in a..b, ((x : ℂ) + y * I - p)⁻¹) =
      log ((x : ℂ) + b * I - p) - log ((x : ℂ) + a * I - p) := by
  have hs (t : ℝ) : (t : ℂ) * I + ((x : ℂ) - p) ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    left
    simpa [add_re, sub_re, mul_re] using sub_pos.mpr hx
  rw [← intervalIntegral.integral_const_mul]
  simpa only [div_eq_mul_inv, ← add_sub_assoc, add_comm ((x : ℂ))] using
    integral_div_affine ((x : ℂ) - p) I a b (fun t _ => hs t)
lemma vertical_inv_left (p : ℂ) (x a b : ℝ) (hx : x < p.re) :
    I * (∫ y : ℝ in a..b, ((x : ℂ) + y * I - p)⁻¹) =
      log (-((x : ℂ) + b * I - p)) - log (-((x : ℂ) + a * I - p)) := by
  have harg (t : ℝ) : (t : ℂ) * (-I) + (p - (x : ℂ)) = -((x : ℂ) + t * I - p) := by ring
  have hs (t : ℝ) : (t : ℂ) * (-I) + (p - (x : ℂ)) ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    left
    simpa [add_re, sub_re, mul_re, neg_re, neg_im] using sub_pos.mpr hx
  rw [← intervalIntegral.integral_const_mul]
  have h := integral_div_affine (p - (x : ℂ)) (-I) a b (fun t _ => hs t)
  simp only [harg] at h
  simpa only [div_eq_mul_inv, inv_neg, neg_mul, mul_neg, neg_neg] using h
lemma log_sub_log_neg_pos {z : ℂ} (hz : 0 < z.im) :
    log z - log (-z) = (Real.pi : ℂ) * I := by
  apply Complex.ext
  · simp [sub_re, log_re, mul_re]
  · simp [sub_im, log_im, mul_im, arg_neg_eq_arg_sub_pi_of_im_pos hz]
lemma log_sub_log_neg_neg {z : ℂ} (hz : z.im < 0) :
    log z - log (-z) = -(Real.pi : ℂ) * I := by
  apply Complex.ext
  · simp [sub_re, log_re, mul_re, neg_re]
  · simp [sub_im, log_im, mul_im, arg_neg_eq_arg_add_pi_of_im_neg hz]
theorem rectBoundaryIntegral_inv_sub {a b c d : ℝ} {p : ℂ}
    (ha : a < p.re) (hb : p.re < b) (hc : c < p.im) (hd : p.im < d) :
    rectBoundaryIntegral (fun z => (z - p)⁻¹) a b c d = 2 * (Real.pi : ℂ) * I := by
  have htop : 0 < ((a : ℂ) + d * I - p).im := by
    simpa [add_im, sub_im, mul_im] using sub_pos.mpr hd
  have hbot : ((a : ℂ) + c * I - p).im < 0 := by
    simpa [add_im, sub_im, mul_im] using sub_neg.mpr hc
  unfold rectBoundaryIntegral
  rw [horizontal_inv p a b c hc.ne, horizontal_inv p a b d hd.ne',
    vertical_inv_right p b c d hb, vertical_inv_left p a c d ha]
  calc
    _ = (log ((a : ℂ) + d * I - p) - log (-((a : ℂ) + d * I - p))) -
        (log ((a : ℂ) + c * I - p) - log (-((a : ℂ) + c * I - p))) := by ring
    _ = _ := by rw [log_sub_log_neg_pos htop, log_sub_log_neg_neg hbot]; ring
lemma integral_decompose {a b : ℝ} {f g : ℂ → ℂ}
    (S : Finset ℂ) (r : ℂ → ℂ) (γ : ℝ → ℂ) (hγ : Continuous γ)
    (hg : ContinuousOn (g ∘ γ) [[a, b]]) (haway : ∀ t ∈ [[a, b]], γ t ∉ S)
    (he : ∀ t ∈ [[a, b]], f (γ t) = g (γ t) + ∑ p ∈ S, r p / (γ t - p)) :
    (∫ t : ℝ in a..b, f (γ t)) =
      (∫ t : ℝ in a..b, g (γ t)) + ∑ p ∈ S, r p * (∫ t : ℝ in a..b, (γ t - p)⁻¹) := by
  have hterms (p : ℂ) (hp : p ∈ S) :
      ContinuousOn (fun t : ℝ => r p / (γ t - p)) [[a, b]] := by
    have hnum : ContinuousOn (fun _ : ℝ => r p) [[a, b]] := continuousOn_const
    have hdenom : ContinuousOn (fun t : ℝ => γ t - p) [[a, b]] :=
      (hγ.sub continuous_const).continuousOn
    exact hnum.div hdenom fun t ht => sub_ne_zero.mpr fun htp => haway t ht (htp.symm ▸ hp)
  have hsum : ContinuousOn (fun t : ℝ => ∑ p ∈ S, r p / (γ t - p)) [[a, b]] :=
    continuousOn_finsetSum S hterms
  calc
    _ = ∫ t : ℝ in a..b, g (γ t) + ∑ p ∈ S, r p / (γ t - p) :=
      intervalIntegral.integral_congr he
    _ = (∫ t : ℝ in a..b, g (γ t)) + ∑ p ∈ S, ∫ t : ℝ in a..b, r p / (γ t - p) := by
      have hgi : IntervalIntegrable (fun t : ℝ => g (γ t)) volume a b := hg.intervalIntegrable
      have hsi : IntervalIntegrable (fun t : ℝ => ∑ p ∈ S, r p / (γ t - p)) volume a b :=
        hsum.intervalIntegrable
      rw [intervalIntegral.integral_add hgi hsi]
      congr 1
      exact intervalIntegral.integral_finsetSum (fun p hp => (hterms p hp).intervalIntegrable)
    _ = _ := by simp_rw [div_eq_mul_inv, intervalIntegral.integral_const_mul]
lemma rect_sum_combine (S : Finset ℂ) (r bot top right left : ℂ → ℂ) :
    (∑ p ∈ S, r p * bot p) - (∑ p ∈ S, r p * top p) +
      I * (∑ p ∈ S, r p * right p) - I * (∑ p ∈ S, r p * left p) =
    ∑ p ∈ S, r p * (bot p - top p + I * right p - I * left p) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun p _ => by ring
theorem rectBoundaryIntegral_eq_sum_residues {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (f g : ℂ → ℂ) (S : Finset ℂ) (r : ℂ → ℂ)
    (hpoles : ∀ p ∈ S, a < p.re ∧ p.re < b ∧ c < p.im ∧ p.im < d)
    (hg : ContinuousOn g (Icc a b ×ℂ Icc c d))
    (hgd : ∀ z ∈ (Ioo a b ×ℂ Ioo c d) \ (S : Set ℂ), DifferentiableAt ℂ g z)
    (hfg : EqOn f (fun z => g z + ∑ p ∈ S, r p / (z - p))
      ((Icc a b ×ℂ Icc c d) \ (S : Set ℂ))) :
    rectBoundaryIntegral f a b c d = (2 * (Real.pi : ℂ) * I) * ∑ p ∈ S, r p := by
  have hgc : ContinuousOn g ([[a, b]] ×ℂ [[c, d]]) := by
    simpa only [uIcc_of_le hab, uIcc_of_le hcd] using hg
  have hgd' : ∀ z ∈ (Ioo (min a b) (max a b) ×ℂ Ioo (min c d) (max c d)) \ (S : Set ℂ),
      DifferentiableAt ℂ g z := by
    simpa only [min_eq_left hab, max_eq_right hab, min_eq_left hcd, max_eq_right hcd] using hgd
  have hzero : rectBoundaryIntegral g a b c d = 0 := by
    simpa only [rectBoundaryIntegral, smul_eq_mul] using
      Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
        g (⟨a, c⟩ : ℂ) (⟨b, d⟩ : ℂ) (S : Set ℂ) S.finite_toSet.countable hgc hgd'
  have edge {u v : ℝ} (γ : ℝ → ℂ) (hγ : Continuous γ)
      (hmem : MapsTo γ [[u, v]] (Icc a b ×ℂ Icc c d))
      (haway : ∀ t ∈ [[u, v]], γ t ∉ S) :=
    integral_decompose S r γ hγ (hg.comp hγ.continuousOn hmem) haway
      (fun t ht => hfg ⟨hmem ht, haway t ht⟩)
  have horizontal (y : ℝ) (hy : y ∈ Icc c d) (hy' : ∀ p ∈ S, y ≠ p.im) :=
    edge (u := a) (v := b) (fun x : ℝ => x + y * I) (by fun_prop)
      (fun t ht => by
        rw [mem_reProdIm]
        constructor
        · simpa [add_re, mul_re, uIcc_of_le hab] using ht
        · simpa [add_im, mul_im] using hy)
      (fun t _ hp => (hy' _ hp) (by simp [add_im, mul_im]))
  have vertical (x : ℝ) (hx : x ∈ Icc a b) (hx' : ∀ p ∈ S, x ≠ p.re) :=
    edge (u := c) (v := d) (fun y : ℝ => x + y * I) (by fun_prop)
      (fun t ht => by
        rw [mem_reProdIm]
        constructor
        · simpa [add_re, mul_re] using hx
        · simpa [add_im, mul_im, uIcc_of_le hcd] using ht)
      (fun t _ hp => (hx' _ hp) (by simp [add_re, mul_re]))
  have hdecomp :
      rectBoundaryIntegral f a b c d =
        rectBoundaryIntegral g a b c d +
          ∑ p ∈ S, r p * rectBoundaryIntegral (fun z => (z - p)⁻¹) a b c d := by
    unfold rectBoundaryIntegral
    rw [horizontal c ⟨le_rfl, hcd⟩ (fun p hp => (hpoles p hp).2.2.1.ne),
        horizontal d ⟨hcd, le_rfl⟩ (fun p hp => (hpoles p hp).2.2.2.ne'),
        vertical b ⟨hab, le_rfl⟩ (fun p hp => (hpoles p hp).2.1.ne'),
        vertical a ⟨le_rfl, hab⟩ (fun p hp => (hpoles p hp).1.ne)]
    rw [← rect_sum_combine]
    ring
  rw [hdecomp, hzero, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨ha, hb, hc, hd⟩ := hpoles p hp
  rw [rectBoundaryIntegral_inv_sub ha hb hc hd]
  ring
theorem right_vertical_integral_of_rect {f : ℂ → ℂ} {a b c d : ℝ} {R : ℂ}
    (h : rectBoundaryIntegral f a b c d = 2 * (Real.pi : ℂ) * I * R) :
    (∫ y : ℝ in c..d, f (b + y * I)) =
      (∫ y : ℝ in c..d, f (a + y * I)) + 2 * (Real.pi : ℂ) * R +
        I * ((∫ x : ℝ in a..b, f (x + c * I)) - ∫ x : ℝ in a..b, f (x + d * I)) := by
  unfold rectBoundaryIntegral at h
  set bottom := (∫ x : ℝ in a..b, f (x + c * I))
  set top := (∫ x : ℝ in a..b, f (x + d * I))
  set left := (∫ y : ℝ in c..d, f (a + y * I))
  set right := (∫ y : ℝ in c..d, f (b + y * I))
  calc
    right = left - I * (bottom - top + I * right - I * left) + I * (bottom - top) := by
      ring_nf
      simp only [I_sq]
      ring
    _ = _ := by
      rw [h]
      ring_nf
      simp only [I_sq]
      ring
end GLPrime.Eisen.Hybrid
end
end

-- Hybrid.Pole
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Hybrid
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Complex Set MeasureTheory
open scoped Interval
variable {F G : ℂ → ℂ} {A B C D R T X Y u₀ v₀ r t δ ε σ : ℝ}
def divAtZero (F : ℂ → ℂ) (z : ℂ) := F z / z
theorem one_residue (ha : a < 0) (hb : 0 < b) (ht : 0 < t)
    (hd : ∀ z : ℂ, z.re ∈ Icc a b → DifferentiableAt ℂ F z) :
    rectBoundaryIntegral (divAtZero F) a b (-t) t = 2 * (π:ℂ) * I * F 0 := by
  have he : ∀ z ∈ Icc a b ×ℂ Icc (-t) t, ContinuousAt (dslope F 0) z := by
    intro z hz
    by_cases hv : z = 0
    · subst z
      exact continuousAt_dslope_same.mpr (hd _ hz.1)
    exact (continuousAt_dslope_of_ne hv).mpr (hd _ hz.1).continuousAt
  have h := rectBoundaryIntegral_eq_sum_residues (ha.trans hb).le (by linarith : -t ≤ t)
    (divAtZero F) (dslope F 0) {0} (fun _ => F 0) (by simp [ha,hb,ht])
    (fun z hz => (he z hz).continuousWithinAt)
    (by
      intro z hz
      exact (differentiableAt_dslope_of_ne (by simpa using hz.2 : z ≠ 0)).mpr
        (hd z ⟨hz.1.1.1.le,hz.1.1.2.le⟩))
    (by
      intro z hz
      have hu : z ≠ 0 := by simpa using hz.2
      have hv := sub_smul_dslope F 0 z
      rw [smul_eq_mul,sub_zero] at hv
      simp only [divAtZero,sum_singleton,sub_zero]
      field_simp
      linear_combination -hv)
  simpa using h
theorem div_int (hσ : σ ≠ 0)
    (hd : ∀ z : ℂ, z.re = σ → DifferentiableAt ℂ F z)
    (hg : ∀ z : ℂ, z.re = σ → ‖F z‖ ≤ C * majorant k z.im) :
    Integrable (fun u => divAtZero F (line σ u)) := by
  have hv (u : ℝ) : |σ| ≤ ‖line σ u‖ := by simpa using abs_re_le_norm (line σ u)
  have hc : Continuous (fun u : ℝ => divAtZero F (line σ u)) := by
    have he : Continuous (fun u => F (line σ u)) := continuous_iff_continuousAt.mpr fun u =>
      (hd _ (line_re σ u)).continuousAt.comp (line_cont σ).continuousAt
    exact he.div (line_cont σ) (fun u => norm_pos_iff.mp ((abs_pos.mpr hσ).trans_le (hv u)))
  refine (((majorant_int k).const_mul C).div_const |σ|).mono' hc.aestronglyMeasurable
    (.of_forall fun u => ?_)
  rw [divAtZero,norm_div]
  have hh : ‖F (line σ u)‖ ≤ C * majorant k u := by simpa using hg _ (line_re σ u)
  exact div_le_div₀ ((norm_nonneg _).trans hh) hh (abs_pos.mpr hσ) (hv u)
theorem crossed (ha : a < 0) (hb : 0 < b)
    (hd : ∀ z : ℂ, z.re ∈ Icc a b → DifferentiableAt ℂ F z)
    (hg : ∀ z : ℂ, z.re ∈ Icc a b → ‖F z‖ ≤ C * majorant k z.im) :
    verticalInt (divAtZero F) b = verticalInt (divAtZero F) a + 2 * (π:ℂ) * F 0 := by
  have hi (x : ℝ) (hx : x ∈ Icc a b) (hx' : x ≠ 0) :=
    div_int hx' (fun z hz => hd z (hz.symm ▸ hx)) (fun z hz => hg z (hz.symm ▸ hx))
  let J (u : ℝ) := ∫ x in a..b, divAtZero F (line x u)
  have hj (u : ℝ) (hu : 1 ≤ |u|) : ‖J u‖ ≤ C * majorant k u * |b-a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    have hh : 1 ≤ ‖line x u‖ := hu.trans (by simpa using abs_im_le_norm (line x u))
    rw [divAtZero,norm_div]
    refine (div_le_self (norm_nonneg _) hh).trans ?_
    simpa using hg (line x u) (by simpa [uIcc_of_le (ha.trans hb).le] using uIoc_subset_uIcc hx)
  have hm : Tendsto (fun u => C * majorant k u * |b-a|) atTop (𝓝 0) := by
    simpa using ((majorant_limit k).const_mul C).mul_const |b-a|
  have hplus := squeeze_zero_norm' (f:=J) ((eventually_ge_atTop 1).mono
    (fun u hu => hj u (hu.trans (le_abs_self _)))) hm
  have hminus := squeeze_zero_norm' (f := fun u => J (-u))
    ((eventually_ge_atTop 1).mono fun u hu => by
      simpa only [majorant_even] using hj (-u) (by rw [abs_neg];exact hu.trans (le_abs_self _))) hm
  have ht (x : ℝ) (hx : x ∈ Icc a b) (hx' : x ≠ 0) :=
    intervalIntegral_tendsto_integral (hi x hx hx') tendsto_neg_atTop_atBot (tendsto_id (α:=ℝ))
  have he := ha.trans hb
  have hlo := ht a ⟨le_rfl,he.le⟩ ha.ne
  have hhi := ht b ⟨he.le,le_rfl⟩ hb.ne'
  have h := (hlo.add_const (2*(π:ℂ)*F 0)).add ((hminus.sub hplus).const_mul I)
  have hv := tendsto_nhds_unique hhi (h.congr' ((eventually_gt_atTop 0).mono fun u hu =>
    (right_vertical_integral_of_rect (one_residue ha hb hu hd)).symm))
  simpa [verticalInt] using hv
end GLPrime.Eisen.Hybrid
end
end

-- QuadSum.Model
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable [NeZero n]
def quad (d : ZMod n) : ℂ := ∑ x : ZMod n, stdAddChar (-d * x ^ 2)
def localSum (χ : DirichletCharacter ℂ n) (t : ℤ) : ℂ :=
  ∑ d : ZMod n, χ d * quad d * stdAddChar (d*(t:ZMod n))
def H (ν : DirichletCharacter ℂ Q) (t : ℤ) (n : ℕ) : ℂ :=
  if hn : n ≠ 0 then
    if h : Q ∣ n then haveI : NeZero n := ⟨hn⟩
                      localSum (ν.changeLevel h) t / n
    else 0
  else 0
lemma H_eq (ν : DirichletCharacter ℂ Q) (t : ℤ) (h : Q ∣ n) :
    H ν t n = localSum (ν.changeLevel h) t / n := by
  rw [H,dite_eq_left (NeZero.ne n),dite_eq_left h]
@[simp] theorem H_at_zero (ν : DirichletCharacter ℂ Q) (t : ℤ) : H ν t 0 = 0 := by
  simp [H]
omit [NeZero n] in
lemma H_not_dvd (ν : DirichletCharacter ℂ Q) (t : ℤ) (h : ¬Q ∣ n) : H ν t n = 0 := by
  unfold H
  split <;> rfl
lemma std_norm (x : ZMod n) : ‖stdAddChar x‖ = 1 := by
  simp [ZMod.stdAddChar_apply]
lemma quad_le (x : ZMod n) : ‖quad x‖ ≤ n := by
  refine (norm_sum_le _ _).trans ?_
  simp [ZMod.card]
lemma localSum_le (χ : DirichletCharacter ℂ n) (t : ℤ) :
    ‖localSum χ t‖ ≤ n*n := by
  refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => (n:ℝ)) ?_).trans_eq ?_)
  · intro i _
    simp only [norm_mul,std_norm,mul_one]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one i)).trans (quad_le i)
  simp [ZMod.card]
omit [NeZero n] in
lemma H_le (ν : DirichletCharacter ℂ Q) (t : ℤ) (n : ℕ) : ‖H ν t n‖ ≤ n := by
  by_cases hn : n = 0
  · simp [hn]
  let _ : NeZero n := ⟨hn⟩
  by_cases h : Q ∣ n
  · rw [H_eq _ _ h,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity)]
    exact localSum_le _ _
  rw [H_not_dvd _ _ h,norm_zero]
  positivity
lemma quad_square {u : ZMod n} (hu : IsUnit u) (x : ZMod n) :
    quad (u^2*x) = quad x := by
  obtain ⟨v,rfl⟩ := hu
  refine Eq.trans ?_ (Equiv.sum_comp v.mulLeft (fun y => stdAddChar (-x*y^2)))
  apply sum_congr rfl
  intro y _
  rw [Units.mulLeft_apply]
  congr 1
  ring
lemma localSum_move (χ : DirichletCharacter ℂ n) (t : ℤ) {u : ZMod n} (hu : IsUnit u) :
    localSum χ t = χ u ^ 2 *
      ∑ d : ZMod n, χ d * quad d * stdAddChar (d * (u^2*(t:ZMod n))) := by
  obtain ⟨v,rfl⟩ := hu
  unfold localSum
  rw [← Equiv.sum_comp (v^2).mulLeft (fun d => χ d * quad d * stdAddChar (d*(t:ZMod n))),mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [Units.mulLeft_apply,Units.val_pow_eq_pow_val,quad_square v.isUnit,map_mul,map_pow,
    mul_right_comm (_^2 : ZMod n),mul_comm (_^2 * _ : ZMod n)]
  ring
end GLPrime.Eisen
end
end

-- QuadSum.Vanish
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable [NeZero n]
lemma localSum_zero (h : χ^2 ≠ 1) [NeZero Q] : localSum χ 0 = 0 := by
  have hu : ∃ u : (ZMod Q)ˣ, χ u ^ 2 ≠ 1 := by
    by_contra! hz
    apply h
    apply MulChar.ext
    intro v
    rw [MulChar.pow_apply' χ (by decide),hz,MulChar.one_apply v.isUnit]
  obtain ⟨v,hv⟩ := hu
  have he := localSum_move χ 0 v.isUnit
  by_contra hn
  apply hv
  refine mul_right_cancel₀ hn ?_
  simpa [localSum] using he.symm
theorem H_zero (h : ν^2 ≠ 1) (m : ℕ) : H ν 0 m = 0 := by
  by_cases hm : m = 0
  · simp [hm]
  let _ : NeZero m := ⟨hm⟩
  by_cases hd : Q ∣ m
  · rw [H_eq _ _ hd,localSum_zero,zero_div]
    rw [← map_pow]
    exact mt (DirichletCharacter.changeLevel_eq_one_iff hd).mp h
  exact H_not_dvd _ _ hd
lemma nilpotent_unit {x : ZMod n} (h : x^2 = 0) (v : ZMod n) : IsUnit (1+x*v) := by
  apply IsUnit.of_mul_eq_one (1-x*v)
  linear_combination -v^2 * h
lemma localSum_vanish {χ : DirichletCharacter ℂ n} {x : ZMod n} (h : x^2 = 0)
    (hh : ∀ v : ZMod n, χ (1+x*v) = 1) (ht : x*2*(t:ZMod n) ≠ 0) :
    localSum χ t = 0 := by
  have hf (v : ZMod n) : localSum χ t =
      ∑ d : ZMod n, (χ d * quad d * stdAddChar (d*(t:ZMod n))) *
        stdAddChar ((d*(x*2*(t:ZMod n))) * v) := by
    rw [localSum_move χ t (nilpotent_unit h v),hh,one_pow,one_mul]
    refine sum_congr rfl fun d _ => ?_
    rw [mul_assoc (_ * _),← AddChar.map_add_eq_mul]
    congr 2
    linear_combination d*(t:ZMod n)*v^2 * h
  have e := sum_congr (s₁:=univ) rfl (fun v _ => hf v)
  rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul,sum_comm] at e
  refine (mul_eq_zero.mp (e.trans ?_)).resolve_left (by exact_mod_cast NeZero.ne n)
  apply sum_eq_zero
  intro d _
  rw [← mul_sum]
  by_cases hd : IsUnit d
  · have hx : d*(x*2*(t:ZMod n)) ≠ 0 :=
      fun h' => ht (hd.mul_left_cancel (h'.trans (mul_zero d).symm))
    have he : (∑ v : ZMod n, stdAddChar ((d*(x*2*(t:ZMod n))) * v)) = 0 :=
      AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n hx)
    rw [he,mul_zero]
  rw [MulChar.map_nonunit χ hd,zero_mul,zero_mul,zero_mul]
theorem H_vanish (ν : DirichletCharacter ℂ Q) (he : n = m*r)
    (hr : r ∣ m) (hq : Q ∣ m) (ht : ¬ (r:ℤ) ∣ 2*t) : H ν t n = 0 := by
  have hd : Q ∣ n := he ▸ hq.trans (dvd_mul_right _ r)
  have hh : (m:ZMod n)^2 = 0 := by
    rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff,he,sq]
    exact Nat.mul_dvd_mul_left _ hr
  have h₁ : (m:ZMod n)*2*(t:ZMod n) ≠ 0 := by
    intro h
    have h' : ((↑m * (2*t) : ℤ) : ZMod n) = 0 := by
      simpa [mul_assoc] using h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd,he,Nat.cast_mul] at h'
    have hm : m ≠ 0 := left_ne_zero_of_mul (he ▸ NeZero.ne n)
    exact ht ((mul_dvd_mul_iff_left (by exact_mod_cast hm : (m:ℤ) ≠ 0)).mp h')
  rw [H_eq _ _ hd,localSum_vanish hh _ h₁,zero_div]
  intro v
  have hv := nilpotent_unit hh v
  have he := DirichletCharacter.changeLevel_eq_cast_of_dvd ν hd hv.unit
  have h₃ : (m:ZMod Q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hq
  change _ = ν (ZMod.castHom hd (ZMod Q) _ ) at he
  simpa only [IsUnit.unit_spec,map_add,map_one,map_mul,map_natCast,h₃,zero_mul,add_zero] using he
end GLPrime.Eisen
end
end

-- Rankin.Gauss
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Rankin
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable [NeZero Q] {ξ : DirichletCharacter ℂ N}
variable (χ)
def gauss := gaussSum χ ZMod.stdAddChar
def coeffG := (Q:ℂ)⁻¹ * (χ⁻¹ (-1) * gauss χ)
omit [NeZero Q] in
theorem square_neg : χ (-1) ^ 2 = 1 := by rw [← map_pow,neg_sq,one_pow,map_one]
omit [NeZero Q] in
theorem cancel_inv (d : ZMod Q) : χ d ^ 2 * χ⁻¹ d = χ d := by
  rw [sq,mul_assoc,← MulChar.mul_apply,mul_inv_cancel,← MulChar.mul_apply,mul_one]
theorem norm_gauss (hχ : χ.IsPrimitive) : ‖gauss χ‖ = Real.sqrt Q :=
  DirichletCharacter.norm_gaussSum_stdAddChar hχ
theorem gauss_product (hχ : χ.IsPrimitive) :
    gauss χ * gauss χ⁻¹ = χ (-1) * Q := by
  have hg : gauss χ⁻¹ = χ (-1) * conj (gauss χ) := gaussSum_inv_eq_conj χ _
  rw [hg,mul_left_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_gauss χ hχ,
    Real.sq_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]
theorem gauss_inverse (hχ : χ.IsPrimitive) : gauss χ * coeffG χ⁻¹ = 1 := by
  have hq : (Q:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne Q
  rw [coeffG,inv_inv,
    show gauss χ * ((Q:ℂ)⁻¹ * (χ (-1)*gauss χ⁻¹)) =
      (Q:ℂ)⁻¹ * (χ (-1)*(gauss χ * gauss χ⁻¹)) by ring,
    gauss_product χ hχ,← mul_assoc (χ (-1)),← sq,square_neg,one_mul,inv_mul_cancel₀ hq]
def phaseSum (K : ZMod Q → ℂ) (m : ZMod Q) :=
  ∑ t, ZMod.stdAddChar (m*t) * K t
theorem gauss_shift (hχ : χ.IsPrimitive) (m : ZMod Q) :
    phaseSum χ m = χ⁻¹ m * gauss χ := by
  have h := hχ.fourierTransform_eq_inv_mul_gaussSum (-m)
  rw [ZMod.dft_apply,neg_neg] at h
  simpa only [phaseSum,smul_eq_mul,mul_neg,neg_neg,mul_comm m,gauss] using h
theorem gauss_ne (hχ : χ.IsPrimitive) : gauss χ ≠ 0 :=
  left_ne_zero_of_mul (show gauss χ * coeffG χ⁻¹ ≠ 0 by rw [gauss_inverse χ hχ];exact one_ne_zero)
end GLPrime.Eisen.Rankin
end
end

-- Rankin.Project
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Rankin
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable [NeZero Q] {ξ : DirichletCharacter ℂ N}
theorem project_sum {A : Type} [Fintype A] (σ : Equiv.Perm A) (w b : A → ℂ)
    (hw : ∀ t, w (σ t) = w t * b t) (hb : ∀ t, b (σ t) = b t)
    (hz : ∀ t, b t = 1 → w t = 0) : ∑ t, w t = 0 := by
  let f (t : A) := w t / (1 - b t)
  have he (t : A) : w t = f t - f (σ t) := by
    dsimp [f]
    rw [hw,hb]
    by_cases h : b t = 1
    · rw [hz t h];simp
    · have hn : 1 - b t ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
      field_simp
  calc
    _ = ∑ t, (f t - f (σ t)) := sum_congr rfl (fun t _ => he t)
    _ = _ := by rw [sum_sub_distrib,Equiv.sum_comp σ f,sub_self]
theorem project {u : ZMod Q} (hu : u^2 = 0) (χ : DirichletCharacter ℂ Q)
    (x : ZMod Q) (F : ZMod Q → ℂ) (hF : ∀ t, F ((1+u)*t) = F t)
    (h : ∀ t : ZMod Q, IsUnit t → χ (1+u) * stdAddChar (u*(x*t)) = 1 → F t = 0) :
    (∑ t, stdAddChar (x*t) * χ t * F t) = 0 := by
  have h₁ : IsUnit (1+u) := by simpa using nilpotent_unit hu 1
  refine project_sum h₁.unit.mulLeft _ (fun t => χ (1+u) * stdAddChar (u*(x*t))) ?_ ?_ ?_
  · intro t
    rw [Units.mulLeft_apply,IsUnit.unit_spec,hF,map_mul χ,
      show x*((1+u)*t)=x*t+u*(x*t) by ring, AddChar.map_add_eq_mul]
    ring
  · intro t
    rw [Units.mulLeft_apply,IsUnit.unit_spec,
      show u*(x*((1+u)*t)) = u*(x*t) by linear_combination x*t * hu]
  · intro t ht
    by_cases hu' : IsUnit t
    · rw [h t hu' ht,mul_zero]
    · rw [χ.map_nonunit hu',mul_zero,zero_mul]
theorem support_unit {u : ZMod Q} (hu : u^2 = 0) (hχ : χ.IsPrimitive) :
    ∃ d : ZMod Q, IsUnit d ∧ χ (1+u) * stdAddChar (u*d) = 1 := by
  by_contra! h
  have hh := project hu χ 1 (fun _ => 1) (fun _ => rfl) fun t ht he =>
    (h t ht (by simpa only [one_mul] using he)).elim
  simp only [mul_one] at hh
  have hz := gauss_shift χ hχ 1
  rw [map_one,one_mul] at hz
  exact gauss_ne χ hχ (hz.symm.trans hh)
end GLPrime.Eisen.Rankin
end
end

-- Rankin.Lift
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Rankin
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable [NeZero Q] {ξ : DirichletCharacter ℂ N}
omit [NeZero Q] in
lemma lift_unit (h : N ∣ Q) (ξ : DirichletCharacter ℂ N) {x : ZMod Q}
    (hx : IsUnit x) : ξ.changeLevel h x = ξ (ZMod.castHom h (ZMod N) x) := by
  have he := ξ.changeLevel_eq_cast_of_dvd h hx.unit
  change _ = ξ (ZMod.castHom h (ZMod N) _) at he
  simpa only [IsUnit.unit_spec] using he
omit [NeZero Q] in
lemma lift_mul (h : N ∣ Q) (ξ : DirichletCharacter ℂ N) (χ : DirichletCharacter ℂ Q)
    (x : ZMod Q) : (χ * ξ.changeLevel h) x = χ x * ξ (ZMod.castHom h (ZMod N) x) := by
  rw [MulChar.mul_apply]
  by_cases hx : IsUnit x
  · rw [lift_unit h ξ hx]
  · rw [χ.map_nonunit hx,zero_mul,zero_mul]
lemma cast_eq (h : N ∣ Q) (he : Q = m*N) {x y : ZMod Q}
    (hd : (m:ZMod Q)*x = m*y) :
    ZMod.castHom h (ZMod N) x = ZMod.castHom h (ZMod N) y := by
  have hm : m ≠ 0 := left_ne_zero_of_mul (he ▸ NeZero.ne Q)
  obtain ⟨i,hi⟩ := ZMod.intCast_surjective (x-y)
  have h₁ : (((m:ℤ)*i : ℤ) : ZMod Q) = 0 := by
    push_cast
    rw [hi,mul_sub,hd,sub_self]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd,he,Nat.cast_mul] at h₁
  rw [← sub_eq_zero,← map_sub,← hi,map_intCast,ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact (mul_dvd_mul_iff_left (by exact_mod_cast hm : (m:ℤ) ≠ 0)).mp h₁
theorem phase_lift (h : N ∣ Q) (he : Q = m*N) (hm : N ∣ m)
    (hχ : χ.IsPrimitive) {d : ZMod Q} (hd : IsUnit d)
    (hd' : χ (1+m) * stdAddChar ((m:ZMod Q)*d) = 1)
    (ξ : DirichletCharacter ℂ N) (x : ZMod Q) :
    phaseSum (χ * ξ.changeLevel h) x =
      (χ * ξ.changeLevel h)⁻¹ x * (ξ (ZMod.castHom h (ZMod N) d) * gauss χ) := by
  let f := ZMod.castHom h (ZMod N)
  let c := ξ (f d) * ξ⁻¹ (f x)
  have hn : (m:ZMod Q)^2 = 0 := by
    rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff,he,sq]
    exact Nat.mul_dvd_mul_left _ hm
  have H := project hn χ x (fun t => ξ (f t) - c) (by
    intro t
    have hm' : (m:ZMod N) = 0 := by rwa [ZMod.natCast_eq_zero_iff]
    rw [map_mul f,map_add,map_one,map_natCast,hm',add_zero,one_mul]) (by
    intro t _ ht
    have hh : f (x*t) = f d := cast_eq h he (ZMod.injective_stdAddChar
      (mul_left_cancel₀ (left_ne_zero_of_mul (show χ (1+m) * stdAddChar ((m:ZMod Q)*d) ≠ 0
        from hd'.symm ▸ one_ne_zero)) (ht.trans hd'.symm)))
    rw [map_mul] at hh
    have hu : IsUnit (f x * f t) := hh.symm ▸ hd.map f
    dsimp [c]
    rw [← hh,map_mul ξ,mul_right_comm,← MulChar.mul_apply,mul_inv_cancel,
      MulChar.one_apply (isUnit_of_mul_isUnit_left hu),one_mul,sub_self])
  have h₁ : phaseSum (χ * ξ.changeLevel h) x = phaseSum χ x * c := by
    rw [phaseSum,phaseSum,sum_mul,← sub_eq_zero,← sum_sub_distrib,← H]
    exact sum_congr rfl fun t _ => by rw [lift_mul];dsimp [f];ring
  rw [h₁,gauss_shift χ hχ,mul_inv,← map_inv,lift_mul]
  dsimp [c,f]
  ring
end GLPrime.Eisen.Rankin
end
end

-- Rankin.Factor
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Rankin
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable [NeZero Q] {ξ : DirichletCharacter ℂ N}
theorem phase_product (h : N ∣ Q) (h₂ : N^2 ∣ Q) (hχ : χ.IsPrimitive)
    (ξ : DirichletCharacter ℂ N) (x y : ZMod Q) :
    phaseSum (χ * ξ.changeLevel h) x * phaseSum (χ * (ξ.changeLevel h)⁻¹) y =
    gauss χ ^ 2 * (χ⁻¹ * (ξ.changeLevel h)⁻¹) x * (χ⁻¹ * ξ.changeLevel h) y := by
  obtain ⟨l,hl⟩ := h₂
  have he : Q = (N*l)*N := by rw [hl];ring
  have hm := dvd_mul_right N l
  have hn : ((N*l:ℕ):ZMod Q)^2 = 0 := by
    rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff,he,sq]
    exact Nat.mul_dvd_mul_left _ hm
  obtain ⟨d,hd,hd'⟩ := support_unit hn hχ
  have ha := phase_lift h he hm hχ hd hd' ξ x
  have hb := phase_lift h he hm hχ hd hd' ξ⁻¹ y
  rw [mul_inv] at ha
  rw [map_inv,mul_inv,inv_inv] at hb
  rw [ha,hb]
  have hu := hd.map (ZMod.castHom h (ZMod N))
  have hc : ξ (ZMod.castHom h (ZMod N) d) * ξ⁻¹ (ZMod.castHom h (ZMod N) d) = 1 := by
    rw [← MulChar.mul_apply,mul_inv_cancel,MulChar.one_apply hu]
  linear_combination
    ((χ⁻¹ * (ξ.changeLevel h)⁻¹) x * (χ⁻¹ * ξ.changeLevel h) y * gauss χ^2) * hc
omit [NeZero Q] in
lemma inv_neg (χ : DirichletCharacter ℂ Q) : χ⁻¹ (-1) = χ (-1) := by
  rw [← one_mul (χ⁻¹ _),← square_neg χ,cancel_inv]
def factor (χ : DirichletCharacter ℂ Q) (η : DirichletCharacter ℂ Q) :=
  η (-1) * gauss χ^4 / Q
theorem factor_eq (hχ : χ.IsPrimitive) (η : DirichletCharacter ℂ Q) :
    coeffG χ * gauss χ^2 * (χ⁻¹ * η⁻¹) (-1) = factor χ η * coeffG χ⁻¹ := by
  have hc : coeffG χ * gauss χ^2 * (χ⁻¹ * η⁻¹) (-1) = (Q:ℂ)⁻¹ * gauss χ^3 * η (-1) := by
    rw [coeffG,MulChar.mul_apply,inv_neg η]
    linear_combination ((Q:ℂ)⁻¹ * gauss χ^3 * η (-1)) * square_neg χ⁻¹
  rw [hc,factor]
  apply mul_right_cancel₀ (gauss_ne χ hχ)
  rw [mul_assoc _ (coeffG _),mul_comm (coeffG _),gauss_inverse χ hχ]
  ring
end GLPrime.Eisen.Rankin
end
end

-- Rankin.Fourier
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Rankin
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable [NeZero Q] {ξ : DirichletCharacter ℂ N}
def kernel (χ η : DirichletCharacter ℂ Q) (K : ZMod Q → ℂ) (c d : ZMod Q) :=
  coeffG χ * (χ * η⁻¹) d * ∑ t, (χ * η) (d*t-c) * K t
def dft (F : ZMod Q → ZMod Q → ℂ) (a b : ZMod Q) :=
  ∑ c, ∑ d, stdAddChar (c*b-d*a) * F c d
theorem dft_piece (α β : DirichletCharacter ℂ Q) (a b t : ZMod Q) :
    (∑ c, ∑ d, stdAddChar (c*b-d*a) * α d * β (d*t-c)) =
      phaseSum β (-b) * phaseSum α (b*t-a) := by
  rw [sum_comm,phaseSum,phaseSum,mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [← Equiv.sum_comp (Equiv.subLeft (d*t))
    (fun c => stdAddChar (c*b-d*a) * α d * β (d*t-c)),sum_mul]
  refine sum_congr rfl fun c _ => ?_
  change stdAddChar ((d*t-c)*b-d*a) * α d * β (d*t-(d*t-c)) = _
  rw [sub_sub_cancel,show (d*t-c)*b-d*a = -b*c+(b*t-a)*d by ring,AddChar.map_add_eq_mul]
  ring
theorem dft_kernel (χ η : DirichletCharacter ℂ Q) (K : ZMod Q → ℂ) (a b : ZMod Q) :
    dft (kernel χ η K) a b = ∑ t,
      coeffG χ * (phaseSum (χ * η) (-b) * phaseSum (χ * η⁻¹) (b*t-a)) * K t := by
  unfold dft kernel
  simp_rw [mul_sum]
  rw [sum_comm]
  conv_lhs => arg 2;ext d;rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [← dft_piece,sum_comm (f:=fun c d => stdAddChar (c*b-d*a)*(χ * η⁻¹) d*(χ * η) (d*t-c))]
  simp_rw [mul_sum,sum_mul]
  exact sum_congr rfl fun d _ => sum_congr rfl fun c _ => by ring
theorem scalar (h : N ∣ Q) (h₂ : N^2 ∣ Q) (hχ : χ.IsPrimitive)
    (ξ : DirichletCharacter ℂ N) (K : ZMod Q → ℂ) (a b : ZMod Q) :
    dft (kernel χ (ξ.changeLevel h) K) a b =
    factor χ (ξ.changeLevel h) * kernel χ⁻¹ (ξ.changeLevel h) K a b := by
  rw [dft_kernel,kernel,mul_sum,mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [phase_product h h₂ hχ,show -b=(-1:ZMod Q)*b by ring,
    map_mul (χ⁻¹ * (ξ.changeLevel h)⁻¹),← mul_assoc (factor _ _) (coeffG _ * _),
    ← mul_assoc (factor _ _) (coeffG _),← factor_eq hχ]
  ring
end GLPrime.Eisen.Rankin
end
end

-- Unary.Moment
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Unary
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex (I)
open scoped UpperHalfPlane
open GLPrime.Registry.Heat
variable {M c : ℕ} {τ : ℍ} {A D : ℤ}
def translate (a : ℝ) (n : ℤ) : ℂ := a + n
def twist (a : ℝ) (t : ℤ) := wave ((t:ℂ)*a)
def unit (t : ℤ) := (t:ℂ)
lemma norm_twist (a : ℝ) (t : ℤ) : ‖twist a t‖ = 1 := by
  simpa [twist] using wave_norm (t*a:ℝ)
lemma k_real (a : ℝ) (z w : ℂ) : kernel z a w =
    Complex.exp (-(π:ℂ)*z*a^2 + w*a) := by
  rw [kernel,Complex.norm_real,Real.norm_eq_abs,sq_abs,Complex.ofReal_pow]
lemma k_trans (a : ℝ) (z w : ℂ) (n : ℤ) : kernel z (translate a n) w =
    Complex.exp (-(π:ℂ)*z*(n+a)^2 + w*(n+a)) := by
  simpa [translate,add_comm (a:ℂ)] using k_real (n+a) z w
lemma k_unit (z w : ℂ) (n : ℤ) : kernel z (unit n) w =
    Complex.exp (-(π:ℂ)*z*n^2 + w*n) := by simpa [unit] using k_real n z w
def coeffA (z : ℂ) := 1 / z ^ (1/2:ℂ)
def germ (z w : ℂ) := Complex.exp (w^2 / (4 * π * z))
def slope (z : ℂ) := -I / z
lemma source (a : ℝ) (z w : ℂ) :
    moment (translate a) 1 z 0 w =
    ∑' n : ℤ, Complex.exp (-(π:ℂ)*z*(n+a)^2 + 2*π*(w/(2*π))*(n+a)) := by
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  refine tsum_congr fun n => ?_
  rw [k_trans,Pi.one_apply,pow_zero,one_mul,one_mul,mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hp)]
lemma target (a : ℝ) (z w : ℂ) (hz : z ≠ 0) :
    (∑' t : ℤ, Complex.exp (-(π:ℂ)/z*(t+I*(w/(2*π)))^2 + 2*π*I*t*a)) =
    germ z w * moment unit (twist a) z⁻¹ 0 (slope z * w) := by
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [moment,← tsum_mul_left]
  refine tsum_congr fun t => ?_
  rw [k_unit,pow_zero,mul_one,twist,wave,germ,slope,← Complex.exp_add,← Complex.exp_add]
  congr 1
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring
lemma generating (a : ℝ) (hz : 0 < z.re) (w : ℂ) :
    moment (translate a) 1 z 0 w =
    coeffA z * (germ z w * moment unit (twist a) z⁻¹ 0 (slope z * w)) := by
  have hn : z ≠ 0 := by intro he;simp [he] at hz
  rw [source,shift_sum hz,target a z w hn]
  rfl
end GLPrime.Eisen.Unary
end
end

-- Unary.Poisson
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Unary
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex (I)
open scoped UpperHalfPlane
open GLPrime.Registry.Heat
variable {M c : ℕ} {τ : ℍ} {A D : ℤ}
lemma dgerm (z : ℂ) : HasDerivAt (germ z) 0 0 := by
  simpa [germ] using! ((((hasDerivAt_id' (0:ℂ)).pow 2).div_const (4 * π * z)).cexp)
lemma shifted_moment (a : ℝ) (hz : 0 < z.re) (hj : j ≤ 1) :
    moment (translate a) 1 z j 0 =
    coeffA z * (slope z ^ j * moment unit (twist a) z⁻¹ j 0) := by
  interval_cases j
  · simpa [germ] using generating a hz 0
  have hl := ((decay_int_cast.shift (a:ℂ)).mom_deriv (χ:=1) (by simp) hz 0 0)
  change HasDerivAt (moment (translate a) 1 z 0) (moment (translate a) 1 z 1 0) 0 at hl
  have h0 : slope z * 0 = 0 := mul_zero _
  have hr := decay_int_cast.mom_deriv (norm_twist a) (inverse_pos hz) 0 (slope z * 0)
  change HasDerivAt (moment unit (twist a) z⁻¹ 0)
    (moment unit (twist a) z⁻¹ 1 (slope z * 0)) (slope z * 0) at hr
  have he := ((dgerm z).mul (hr.comp (0:ℂ) ((hasDerivAt_id' (0:ℂ)).const_mul
    (slope z)))).const_mul (coeffA z)
  rw [funext (generating a hz)] at hl
  rw [hl.unique he,h0,pow_one]
  have hg : germ z 0 = 1 := by simp [germ]
  rw [hg]
  ring
def dualTerm (z : ℂ) (j : ℕ) (t : ℤ) :=
  (t:ℂ)^j * Complex.exp (-(π:ℂ)*z⁻¹*t^2)
def initTerm (z : ℂ) (j : ℕ) (a : ℝ) (n : ℤ) :=
  (n+(a:ℂ))^j * Complex.exp (-(π:ℂ)*z*(n+a)^2)
lemma dual_sum (hz : 0 < z.re) (j : ℕ) : Summable (dualTerm z j) := by
  have hd := decay_int_cast.mom_sum (χ:=1) (by simp) (inverse_pos hz) j 0
  refine hd.congr fun n => ?_
  change (1 : ℤ → ℂ) n * unit n ^ j * kernel _ (unit n) _ = _
  rw [k_unit]
  simp [dualTerm,unit]
lemma unary_poisson (a : ℝ) (hz : 0 < z.re) (hj : j ≤ 1) :
    ∑' n : ℤ, initTerm z j a n =
      coeffA z * (slope z ^ j * ∑' t : ℤ, twist a t * dualTerm z j t) := by
  convert shifted_moment a hz hj using 1
  · refine tsum_congr fun n => ?_
    rw [k_trans]
    simp [initTerm,translate,add_comm (a:ℂ)]
  · congr 2
    refine tsum_congr fun t => ?_
    rw [k_unit];simp [dualTerm,unit,mul_assoc]
end GLPrime.Eisen.Unary
end
end

-- Unary.Projection
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Unary
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex (I)
open scoped UpperHalfPlane
open GLPrime.Registry.Heat
variable {M c : ℕ} {τ : ℍ} {A D : ℤ}
variable [NeZero c] {F G : ZMod c → ℂ}
def Gauss (F : ZMod c → ℂ) (a b : ZMod c) :=
  ∑ x : ZMod c, F x * stdAddChar (a*x^2+b*x)
def Stable (F : ZMod c → ℂ) (u : ZMod c) := ∀ x y, F (x+u*y) = F x
lemma average {u : ZMod c} (hu : u^2 = 0) (hF : Stable F u) (a b : ZMod c) :
    (c:ℂ) * Gauss F a b =
    ∑ x : ZMod c, (F x * stdAddChar (a*x^2+b*x)) *
      ∑ y : ZMod c, stdAddChar ((u*(2*a*x+b))*y) := by
  have he (y : ZMod c) : Gauss F a b =
      ∑ x : ZMod c, (F x * stdAddChar (a*x^2+b*x)) *
        stdAddChar ((u*(2*a*x+b))*y) := by
    unfold Gauss
    rw [← Equiv.sum_comp (Equiv.addRight (u*y)) (fun x => F x * stdAddChar (a*x^2+b*x))]
    apply sum_congr rfl
    intro x _
    rw [Equiv.coe_addRight,hF,mul_assoc,← AddChar.map_add_eq_mul]
    congr 2
    linear_combination a*y^2 * hu
  have h := sum_congr (s₁:=univ) rfl (fun y _ => he y)
  rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul,sum_comm] at h
  simpa only [mul_sum] using h
lemma project {u : ZMod c} (hu : u^2 = 0) (hF : Stable F u) (hG : Stable G u)
    (a b : ZMod c) (he : ∀ x, u*(2*a*x+b) = 0 → F x = G x) :
    Gauss F a b = Gauss G a b := by
  apply mul_left_cancel₀ (show (c:ℂ) ≠ 0 by exact_mod_cast NeZero.ne c)
  rw [average hu hF,average hu hG]
  apply sum_congr rfl
  intro x _
  by_cases hx : u*(2*a*x+b) = 0
  · rw [he x hx]
  · have hh : (∑ y : ZMod c, stdAddChar ((u*(2*a*x+b))*y)) = 0 :=
      AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar c hx)
    rw [hh,mul_zero,mul_zero]
def Large (M c : ℕ) := (2*M)^2 ∣ c
omit [NeZero c] in
lemma Large.scale (hc : Large M c) :
    ∃ u : ℕ, c = u * (2*M) ∧ 2*M ∣ u := by
  obtain ⟨l,he⟩ := hc
  exact ⟨2*M*l,by rw [he];ring,dvd_mul_right _ _⟩
omit [NeZero c] in
lemma Large.dvd (hc : Large M c) : M ∣ c := by
  obtain ⟨u,he,_⟩ := hc.scale
  rw [he]
  exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
omit [NeZero c] in
lemma Large.nil (hc : Large M c) :
    ∃ u : ℕ, c = u * (2*M) ∧ M ∣ u ∧ (u:ZMod c)^2 = 0 := by
  obtain ⟨u,he,hu⟩ := hc.scale
  refine ⟨u,he,(dvd_mul_left M 2).trans hu,?_⟩
  rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff,he,sq]
  exact Nat.mul_dvd_mul_left _ hu
end GLPrime.Eisen.Unary
end
end

-- Unary.Support
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Unary
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex (I)
open scoped UpperHalfPlane
open GLPrime.Registry.Heat
variable {M c : ℕ} {τ : ℍ} {A D : ℤ}
variable [NeZero c] (ψ : DirichletCharacter ℂ M)
def char (hc : Large M c) (x : ZMod c) := ψ (ZMod.castHom hc.dvd (ZMod M) x)
lemma char_int (hc : Large M c) (i : ℤ) : char ψ hc (i:ZMod c) = ψ (i:ZMod M) := by
  rw [char,map_intCast]
lemma stable_char (hc : Large M c) {u : ℕ} (h : M ∣ u) : Stable (char ψ hc) (u:ZMod c) := by
  intro x y
  have he : (u:ZMod M) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
  rw [char,char,map_add,map_mul,map_natCast,he,zero_mul,add_zero]
lemma support_div {u : ℕ} (he : c = u * (2*M)) {x : ZMod c} {t : ℤ}
    (h : u*(2*x+(t:ZMod c)) = 0) (i : ℤ) (hi : (i:ZMod c) = x) :
    2*(M:ℤ) ∣ (2*i+t) := by
  have hu : u ≠ 0 := left_ne_zero_of_mul (he ▸ NeZero.ne c)
  have ht : (((u:ℤ)*(2*i+t) : ℤ) : ZMod c) = 0 := by push_cast;rw [hi,h]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd,he,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at ht
  exact (mul_dvd_mul_iff_left (by exact_mod_cast hu : (u:ℤ) ≠ 0)).mp ht
lemma odd_zero (hc : Large M c) (a : ZMod c) (ht : ¬(2:ℤ) ∣ t) :
    Gauss (char ψ hc) a (t:ZMod c) = 0 := by
  obtain ⟨u,he,hu,h⟩ := hc.nil
  have hh : Stable (fun _ : ZMod c => (0:ℂ)) u := fun _ _ => rfl
  refine (project h (stable_char ψ hc hu) hh a t ?_).trans (by simp [Gauss])
  intro x hx
  obtain ⟨i,hi⟩ := ZMod.intCast_surjective (a*x)
  rw [mul_assoc (2:ZMod c)] at hx
  have hl := (dvd_mul_right (2:ℤ) (M:ℤ)).trans (support_div he hx i hi)
  exact (ht ((dvd_add_right (dvd_mul_right (2:ℤ) i)).mp hl)).elim
lemma even_reduce (hc : Large M c) {a d : ZMod c} (had : a*d = 1) (i : ℤ) :
    Gauss (char ψ hc) a (-2*(i:ZMod c)) =
    Gauss (fun _ => char ψ hc (d*i)) a (-2*(i:ZMod c)) := by
  obtain ⟨u,he,hu,h⟩ := hc.nil
  refine project h (stable_char ψ hc hu) (fun _ _ => rfl) _ _ ?_
  intro x hx
  have hy : (u:ZMod c)*(2*(a*x)+((-2*i:ℤ):ZMod c)) = 0 := by
    push_cast
    rwa [← mul_assoc (2:ZMod c)]
  obtain ⟨L,hL⟩ := ZMod.intCast_surjective (a*x)
  have hd := support_div he hy L hL
  rw [show 2*L+ -2*i = 2*(L-i) by ring,mul_dvd_mul_iff_left (by decide : (2:ℤ) ≠ 0)] at hd
  let f := ZMod.castHom hc.dvd (ZMod M)
  have hh : f (a*x) = f (i:ZMod c) := by
    rw [← hL,map_intCast,map_intCast,← sub_eq_zero,← Int.cast_sub,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hd
  have hx' : x = d*(a*x) := by rw [← mul_assoc,mul_comm d,had,one_mul]
  show ψ (f x) = ψ (f (d*i))
  nth_rw 1 [hx']
  rw [map_mul,map_mul f d,hh]
end GLPrime.Eisen.Unary
end
end

-- Unary.Evaluation
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Unary
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex (I)
open scoped UpperHalfPlane
open GLPrime.Registry.Heat
variable {M c : ℕ} {τ : ℍ} {A D : ℤ}
variable [NeZero c] (ψ : DirichletCharacter ℂ M)
lemma gauss_const {a d : ZMod c} (had : a*d = 1) (i : ZMod c) (v : ℂ) :
    Gauss (fun _ => v) a (-2*i) =
    v * stdAddChar (-d*i^2) * quad (-d) := by
  have hu : IsUnit a := IsUnit.of_mul_eq_one d had
  have hh : a^2 * (-d) = -a := by rw [mul_neg,sq,mul_assoc,had,mul_one]
  rw [← quad_square hu (-d),hh,Gauss,quad,mul_sum]
  rw [← Equiv.sum_comp (Equiv.addRight (d*i))
    (fun x => v * stdAddChar (a*x^2 + -2*i*x))]
  apply sum_congr rfl
  intro x _
  rw [Equiv.coe_addRight,mul_assoc v,← AddChar.map_add_eq_mul]
  congr 2
  linear_combination (2*x*i+d*i^2) * had
lemma gauss_eval (hc : Large M c) (had : (A:ZMod c)*(D:ZMod c) = 1) (i : ℤ) :
    Gauss (char ψ hc) (A:ZMod c) ((-2*i:ℤ):ZMod c) =
    ψ D * ψ i * wave ((-D:ℂ) * i^2 / c) * quad (-(D:ZMod c)) := by
  have hh := char_int ψ hc (D*i)
  rw [Int.cast_mul,Int.cast_mul,map_mul] at hh
  have ht := ZMod.stdAddChar_coe (N:=c) (-D*i^2)
  push_cast at ht
  rw [Int.cast_mul,Int.cast_neg,Int.cast_ofNat,even_reduce ψ hc had,gauss_const had,hh,ht,wave]
  congr 3
  ring
lemma conj_std (x : ZMod c) : conj (stdAddChar x) = stdAddChar (-x) := by
  obtain ⟨i,rfl⟩ := ZMod.intCast_surjective x
  rw [← Int.cast_neg,ZMod.stdAddChar_coe,ZMod.stdAddChar_coe,← Complex.exp_conj]
  simp only [map_div₀,map_mul,map_ofNat,Complex.conj_ofReal,Complex.conj_I,map_intCast,
    map_natCast,Int.cast_neg]
  congr 1
  ring
lemma conj_quad (d : ZMod c) : conj (quad (-d)) = quad d := by
  rw [quad,quad,map_sum]
  simp only [conj_std,neg_neg,neg_mul]
end GLPrime.Eisen.Unary
end
end

-- Unary.Residue
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Unary
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex (I)
open scoped UpperHalfPlane
open GLPrime.Registry.Heat
variable {M c : ℕ} {τ : ℍ} {A D : ℤ}
def splitInt (c : ℕ) [NeZero c] : ZMod c × ℤ ≃ ℤ :=
  (Equiv.prodComm _ _).trans
    ((Equiv.prodCongr (Equiv.refl _) (ZMod.finEquiv c).symm.toEquiv).trans (Int.divModEquiv c).symm)
variable [NeZero c]
lemma split_apply (v : ZMod c × ℤ) : splitInt c v = v.2 * c + v.1.val := by
  cases c
  · exact (NeZero.ne 0 rfl).elim
  · rfl
lemma split_cast (v : ZMod c × ℤ) : (splitInt c v : ZMod c) = v.1 := by
  rw [split_apply];push_cast;rw [ZMod.natCast_self,mul_zero,zero_add,ZMod.natCast_zmod_val]
lemma split_tsum {f : ℤ → ℂ} (h : Summable f) :
    ∑' n : ℤ, f n = ∑ x : ZMod c, ∑' l : ℤ, f (splitInt c (x,l)) := by
  rw [← (splitInt c).tsum_eq f]
  change ∑' v, (f ∘ splitInt c) v = _
  rw [(h.comp_injective (splitInt c).injective).tsum_prod,
    tsum_fintype]
  rfl
lemma twist_residue (x : ZMod c) (t : ℤ) :
    twist (x.val/(c:ℝ)) t = stdAddChar ((t:ZMod c) * x) := by
  have ht := ZMod.stdAddChar_coe (N:=c) (t*(x.val:ℤ))
  rw [Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val] at ht
  rw [ht,twist,wave]
  push_cast
  congr 1
  ring
lemma wave_int (i : ℤ) : wave ((i:ℂ)/c) = stdAddChar (i:ZMod c) := by
  rw [ZMod.stdAddChar_coe,wave]
  congr 1
  ring
lemma wave_residue (A : ℤ) (i : ℤ) :
    wave ((A:ℂ)/c * i^2) = stdAddChar ((A:ZMod c) * (i:ZMod c)^2) := by
  have he := wave_int (c:=c) (A*i^2)
  push_cast at he
  rw [← he];congr 1;ring
end GLPrime.Eisen.Unary
end
end

-- Unary.Theta
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Unary
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex (I)
open scoped UpperHalfPlane
open GLPrime.Registry.Heat
variable {M c : ℕ} {τ : ℍ} {A D : ℤ}
def uterm (ψ : DirichletCharacter ℂ M) (j : ℕ) (z : ℂ) (i : ℤ) :=
  ψ i * (i:ℂ)^j * wave (z*i^2)
def theta (ψ : DirichletCharacter ℂ M) (j : ℕ) (z : ℂ) := ∑' i : ℤ, uterm ψ j z i
def env (i : ℤ) : ℝ := if i = 0 then 1 else 1/(i:ℝ)^2
lemma env_nn (i : ℤ) : 0 ≤ env i := by unfold env;split <;> positivity
lemma env_sum : Summable env := by
  refine Summable.of_norm_bounded_eventually
    (Real.summable_one_div_int_pow.mpr (by decide : 1 < (2:ℕ))) ?_
  filter_upwards [eventually_cofinite_ne (0:ℤ)] with i hi
  rw [Real.norm_of_nonneg (env_nn i),env,ite_eq_right hi]
def shape (a : ℝ) := (1+a⁻¹)^2
lemma shape_anti (ha : 0 < a) (hb : a ≤ b) : shape b ≤ shape a := by
  have hp := ha.trans_le hb
  unfold shape;gcongr
lemma wave_sq_norm (z : ℂ) (i : ℤ) :
    ‖wave (z*i^2)‖ = Real.exp (-(2*π*(z.im * (i:ℝ)^2))) := by
  rw [wave,Complex.norm_exp]
  congr 1
  simp [Complex.mul_re,Complex.mul_im,sq]
lemma theta_decay {u : ℝ} (hu : 1 ≤ |u|) (ha : 0 < a) (hj : j ≤ 1) :
    |u|^j * Real.exp (-(2*π*(a*u^2))) ≤ shape a * (1/u^2) := by
  have hz : u ≠ 0 := by intro h;norm_num [h] at hu
  have ht : a*u^2 ≤ Real.exp (π*(a*u^2)) := by
    have hh : 0 ≤ a*u^2 := by positivity
    nlinarith [Real.add_one_le_exp (π*(a*u^2)),Real.pi_gt_three]
  have hw : (a*u^2)^2 ≤ Real.exp (2*π*(a*u^2)) := by
    rw [mul_assoc,two_mul,Real.exp_add,← sq]
    exact pow_le_pow_left₀ (by positivity) ht _
  have hv : |u|^j ≤ u^2 := by
    rw [← sq_abs]
    exact pow_le_pow_right₀ hu (by omega)
  have hc : (a^2)⁻¹ ≤ shape a := by
    rw [← inv_pow];unfold shape
    exact pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left zero_le_one) _
  rw [Real.exp_neg,← div_eq_mul_inv]
  refine (div_le_div₀ (sq_nonneg u) hv (by positivity) hw).trans ?_
  refine le_trans (b:= (a^2)⁻¹ * (1/u^2)) ?_ (mul_le_mul_of_nonneg_right hc (by positivity))
  exact le_of_eq (by field_simp)
variable (ψ : DirichletCharacter ℂ M)
lemma term_bound (hj : j ≤ 1) (hz : 0 < z.im) (i : ℤ) :
    ‖uterm ψ j z i‖ ≤ shape z.im * env i := by
  rw [uterm,norm_mul,norm_mul,wave_sq_norm,norm_pow,Complex.norm_intCast]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (by positivity) (ψ.norm_le_one _)) (by positivity)).trans ?_
  by_cases hi : i = 0
  · have hh : 1 ≤ shape z.im := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
    subst i
    simp [env]
    exact (pow_le_one₀ (by norm_num) (by norm_num : (0:ℝ) ≤ 1)).trans hh
  rw [env,ite_eq_right hi]
  exact theta_decay (by exact_mod_cast Int.one_le_abs hi) hz hj
theorem theta_sum (hj : j ≤ 1) (hz : 0 < z.im) : Summable (uterm ψ j z) :=
  Summable.of_norm_bounded (env_sum.mul_left (shape z.im)) (term_bound ψ hj hz)
def Ctheta := ∑' i, env i
lemma Ctheta_nn : 0 ≤ Ctheta := tsum_nonneg env_nn
theorem theta_bound (hj : j ≤ 1) (hz : 0 < z.im) :
    ‖theta ψ j z‖ ≤ shape z.im * Ctheta := by
  refine (norm_tsum_le_tsum_norm (theta_sum ψ hj hz).norm).trans
    (((theta_sum ψ hj hz).norm.tsum_le_tsum (term_bound ψ hj hz)
      (env_sum.mul_left _)).trans_eq ?_)
  rw [tsum_mul_left]; rfl
theorem theta_cont (hj : j ≤ 1) (hz : 0 < z.im) : ContinuousAt (theta ψ j) z := by
  let U := {w : ℂ | z.im / 2 < w.im}
  have hn : U ∈ 𝓝 z := Complex.continuous_im.continuousAt.eventually (lt_mem_nhds (half_lt_self hz))
  refine ContinuousOn.continuousAt (continuousOn_tsum
    (f:=fun i w => uterm ψ j w i) ?_ (env_sum.mul_left (shape (z.im/2))) ?_) hn
  · intro i;unfold uterm wave;fun_prop
  · intro i w hw
    exact (term_bound ψ hj ((half_pos hz).trans hw) i).trans
      (mul_le_mul_of_nonneg_right (shape_anti (half_pos hz) (le_of_lt hw)) (env_nn _))
end GLPrime.Eisen.Unary
end
end

-- Unary.Expansion
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Unary
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex (I)
open scoped UpperHalfPlane
open GLPrime.Registry.Heat
variable {M c : ℕ} {τ : ℍ} {A D : ℤ}
def alpha (v : ℂ) := 2 * I / v
lemma halfplane {v : ℂ} (hv : 0 < v.im) : 0 < (alpha v).re := by
  have hn : v ≠ 0 := by intro e;simp [e] at hv
  rw [alpha,Complex.div_re]
  simp [Complex.mul_re,Complex.mul_im]
  exact div_pos (by positivity) (Complex.normSq_pos.mpr hn)
variable [NeZero c] (ψ : DirichletCharacter ℂ M) {v : ℂ}
lemma shift_init (A : ℤ) (v : ℂ) (x : ZMod c) (l : ℤ) (j : ℕ) :
    (splitInt c (x,l):ℂ)^j *
      wave (((A:ℂ)/c - 1/(c^2*v)) * (splitInt c (x,l):ℂ)^2) =
    stdAddChar ((A:ZMod c)*x^2) * c^j *
      initTerm (alpha v) j (x.val/(c:ℝ)) l := by
  have hc : (c:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne c
  rw [sub_mul,sub_eq_add_neg,wave_add,wave_residue,split_cast]
  have he : (splitInt c (x,l):ℂ) = c * ((l:ℂ) + ↑(x.val/(c:ℝ))) := by
    rw [split_apply]
    push_cast;field_simp
  rw [he,mul_pow,initTerm]
  have hv : wave (-(1/((c:ℂ)^2*v) * (c * ((l:ℂ)+↑(x.val/(c:ℝ))))^2)) =
      Complex.exp (-(π:ℂ)*alpha v*((l:ℂ)+↑(x.val/(c:ℝ)))^2) := by
    rw [wave,alpha]
    congr 1
    rw [div_eq_mul_inv (1:ℂ),mul_inv,div_eq_mul_inv (2*I)]
    field_simp
  rw [hv]
  ring
lemma init_eq (hc : Large M c) (A : ℤ) (v : ℂ) (x : ZMod c) (l : ℤ) (j : ℕ) :
    uterm ψ j ((A:ℂ)/c - 1/(c^2*v)) (splitInt c (x,l)) =
    char ψ hc x * (stdAddChar ((A:ZMod c)*x^2) * c^j *
      initTerm (alpha v) j (x.val/(c:ℝ)) l) := by
  rw [uterm,mul_assoc,shift_init,← char_int ψ hc,split_cast]
lemma init_sum (hc : Large M c) (A : ℤ) (hv : 0 < v.im) (hj : j ≤ 1) (x : ZMod c) :
    ∑' l, uterm ψ j ((A:ℂ)/c - 1/(c^2*v)) (splitInt c (x,l)) =
    c^j * coeffA (alpha v) * slope (alpha v)^j *
    ∑' t : ℤ, (char ψ hc x * stdAddChar ((A:ZMod c)*x^2+(t:ZMod c)*x)) * dualTerm (alpha v) j t := by
  simp_rw [init_eq ψ hc,tsum_mul_left]
  rw [unary_poisson _ (halfplane hv) hj]
  simp_rw [← tsum_mul_left,AddChar.map_add_eq_mul,← twist_residue]
  refine tsum_congr fun t => ?_
  ring
lemma transformed (hc : Large M c) (A : ℤ) (hv : 0 < v.im)
    (hz : 0 < ((A:ℂ)/c - 1/(c^2*v)).im) (hj : j ≤ 1) :
    theta ψ j ((A:ℂ)/c - 1/(c^2*v)) =
    c^j * coeffA (alpha v) * slope (alpha v)^j *
      ∑' t : ℤ, Gauss (char ψ hc) (A:ZMod c) (t:ZMod c) * dualTerm (alpha v) j t := by
  rw [theta,split_tsum (c:=c) (theta_sum ψ hj hz)]
  simp_rw [init_sum ψ hc A hv hj]
  rw [← mul_sum]
  congr 1
  let F (x : ZMod c) (t : ℤ) :=
    (char ψ hc x * stdAddChar ((A:ZMod c)*x^2+(t:ZMod c)*x)) * dualTerm (alpha v) j t
  have hs (x : ZMod c) : Summable (F x) := by
    refine Summable.of_norm_bounded ((dual_sum (halfplane hv) j).norm.mul_left ‖char ψ hc x‖) ?_
    intro t
    unfold F
    rw [norm_mul,norm_mul,std_norm,mul_one]
  have he := (hasSum_sum (s:=univ) fun x _ => (hs x).hasSum).tsum_eq
  refine he.symm.trans (tsum_congr fun t => ?_)
  simp only [F,Gauss,sum_mul]
end GLPrime.Eisen.Unary
end
end

-- Unary.Change
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Unary
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex (I)
open scoped UpperHalfPlane
open GLPrime.Registry.Heat
variable {M c : ℕ} {τ : ℍ} {A D : ℤ}
variable [NeZero c] (ψ : DirichletCharacter ℂ M)
lemma slope_eval (v : ℂ) : slope (alpha v) * (-2) = v := by
  rw [slope,alpha,div_div_eq_mul_div]
  field_simp [Complex.I_ne_zero]
omit [NeZero c] in
lemma phase_eval (v : ℂ) (D i : ℤ) :
    wave ((-D:ℂ) * i^2 / c) *
      Complex.exp (-(π:ℂ)*(alpha v)⁻¹*((-2*i:ℤ):ℂ)^2) =
      wave ((v-(D:ℂ)/c)*i^2) := by
  rw [wave,wave,← Complex.exp_add,alpha,inv_div]
  congr 1
  push_cast
  rw [div_eq_mul_inv v,mul_inv,Complex.inv_I]
  ring
lemma even_eval (hc : Large M c) (had : (A:ZMod c)*(D:ZMod c) = 1) (v : ℂ)
    (j : ℕ) (i : ℤ) :
    c^j * coeffA (alpha v) * slope (alpha v)^j *
      (Gauss (char ψ hc) (A:ZMod c) ((-2*i:ℤ):ZMod c) * dualTerm (alpha v) j (-2*i)) =
    (ψ D * quad (-(D:ZMod c)) * coeffA (alpha v) * (c*v)^j) *
      uterm ψ j (v-(D:ℂ)/c) i := by
  rw [gauss_eval ψ hc had,dualTerm,uterm,← phase_eval]
  have he : slope (alpha v)^j * ((-2*i:ℤ):ℂ)^j = (v*i)^j := by
    rw [← mul_pow,Int.cast_mul,Int.cast_neg,Int.cast_ofNat,← mul_assoc,slope_eval]
  rw [mul_pow (c:ℂ)]
  rw [mul_pow v] at he
  linear_combination c^j * coeffA (alpha v) * ψ D * ψ i * wave ((-D:ℂ) * i^2 / c) *
    quad (-(D:ZMod c)) * Complex.exp (-(π:ℂ)*(alpha v)⁻¹*((-2*i:ℤ):ℂ)^2) * he
theorem change (hc : Large M c) (had : (A:ZMod c)*(D:ZMod c) = 1) {v : ℂ}
    (hv : 0 < v.im) (hz : 0 < ((A:ℂ)/c - 1/(c^2*v)).im) (hj : j ≤ 1) :
    theta ψ j ((A:ℂ)/c - 1/(c^2*v)) =
    ψ D * quad (-(D:ZMod c)) * coeffA (alpha v) * (c*v)^j *
      theta ψ j (v-(D:ℂ)/c) := by
  let F (t : ℤ) := Gauss (char ψ hc) (A:ZMod c) (t:ZMod c) * dualTerm (alpha v) j t
  have hi : Function.Injective (fun i : ℤ => -2*i) :=
    fun _ _ he => mul_left_cancel₀ (by decide : (-2:ℤ) ≠ 0) he
  have he : (∑' i : ℤ, F (-2*i)) = ∑' t, F t := by
    apply hi.tsum_eq (f:=F)
    intro t ht
    by_cases h : (2:ℤ) ∣ t
    · obtain ⟨i,rfl⟩ := h
      exact ⟨-i, by dsimp;ring⟩
    · exact (ht (by unfold F;rw [odd_zero ψ hc _ h,zero_mul])).elim
  rw [transformed ψ hc A hv hz hj,← he,theta,← tsum_mul_left,← tsum_mul_left]
  exact tsum_congr (even_eval ψ hc had v j)
end GLPrime.Eisen.Unary
end
end

-- Arch.Model
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Arch
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open scoped FourierTransform
variable {h v ρ : ℝ}
def U (k j m : ℕ) (s : ℂ) := ((k:ℂ) - j - 1 - s) / 2 - m
def V (k j n : ℕ) (s : ℂ) := ((j:ℂ) - k - s) / 2 - n
def B (h v : ℝ) : ℂ := h - v * I
def D (h v : ℝ) : ℂ := h + v * I
def core (k j m n : ℕ) (s : ℂ) (h v : ℝ) := B h v ^ U k j m s * D h v ^ V k j n s
lemma B_slit (hh : 0 < h) (v : ℝ) : B h v ∈ slitPlane := by
  left;simpa [B] using hh
lemma D_slit (hh : 0 < h) (v : ℝ) : D h v ∈ slitPlane := by
  left;simpa [D] using hh
lemma norm_sq_B (h v : ℝ) : ‖B h v‖ ^ 2 = h^2 + v^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [B,sq]
lemma D_conj (h v : ℝ) : D h v = conj (B h v) := by
  simp [D,B]
lemma norm_core (k j m n : ℕ) (s : ℂ) (hh : 0 < h) (v : ℝ) :
    ‖core k j m n s h v‖ = ‖B h v‖ ^ (-(s.re + 1/2 + m + n)) := by
  have hb := B_slit hh v
  have hp := norm_pos_iff.mpr (slitPlane_ne_zero hb)
  rw [core,norm_mul,norm_cpow_of_ne_zero (slitPlane_ne_zero hb),
    norm_cpow_of_ne_zero (slitPlane_ne_zero (D_slit hh v)),D_conj,norm_conj,arg_conj,
    ite_eq_right (slitPlane_arg_ne_pi hb),div_mul_div_comm,← Real.exp_add,← Real.rpow_add hp]
  have he : (U k j m s).im = (V k j n s).im := by simp [U,V,div_ofNat_im]
  have hr : (U k j m s).re + (V k j n s).re = -(s.re + 1/2 + m + n) := by
    simp [U,V,div_ofNat_re];ring
  rw [he,neg_mul,add_neg_cancel,Real.exp_zero,div_one,hr]
lemma core_cont (k j m n : ℕ) (s : ℂ) (hh : 0 < h) : Continuous (core k j m n s h) := by
  exact ((show Continuous (B h) by unfold B;fun_prop).cpow continuous_const
    (fun v => B_slit hh v)).mul
      ((show Continuous (D h) by unfold D;fun_prop).cpow continuous_const (fun v => D_slit hh v))
lemma core_holo (k j m n : ℕ) (hh : 0 < h) (v : ℝ) :
    Differentiable ℂ (fun s => core k j m n s h v) := by
  refine (Differentiable.const_cpow (f:=U k j m) ?_ ?_).mul
    (Differentiable.const_cpow (f:=V k j n) ?_ ?_)
  · unfold U;fun_prop
  · exact .inl (slitPlane_ne_zero (B_slit hh v))
  · unfold V;fun_prop
  · exact .inl (slitPlane_ne_zero (D_slit hh v))
end GLPrime.Eisen.Arch
end
end

-- Arch.Derivative
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Arch
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open scoped FourierTransform
variable {h v ρ : ℝ}
def lhs (k j m : ℕ) (s : ℂ) := -I * U k j m s
def rhs (k j n : ℕ) (s : ℂ) := I * V k j n s
lemma core_deriv (k j m n : ℕ) (s : ℂ) (hh : 0 < h) (v : ℝ) :
    HasDerivAt (core k j m n s h)
      (lhs k j m s * core k j (m+1) n s h v +
       rhs k j n s * core k j m (n+1) s h v) v := by
  have hb := (((hasDerivAt_id' (v:ℂ)).mul_const I).const_sub (h:ℂ)).cpow_const
    (c:=U k j m s) (B_slit hh v)
  have hd := (((hasDerivAt_id' (v:ℂ)).mul_const I).const_add (h:ℂ)).cpow_const
    (c:=V k j n s) (D_slit hh v)
  have hu : U k j (m+1) s = U k j m s - 1 := by unfold U;push_cast;ring
  have hv : V k j (n+1) s = V k j n s - 1 := by unfold V;push_cast;ring
  convert hb.comp_ofReal.mul hd.comp_ofReal using 1
  · rfl
  unfold lhs rhs core B D
  rw [hu,hv]
  ring
end GLPrime.Eisen.Arch
end
end

end Ogp01AnglesTypicalProof
