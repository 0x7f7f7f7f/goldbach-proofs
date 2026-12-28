import Mathlib
import Conjectures.Goldbach.RedTeamAHeckeMomentShadow.LocalKernelRows
-- SPDX-License-Identifier: Apache-2.0

section
/-! Integrating an exponential bound on a strip of bounded width. -/

namespace HeckeShadow.Rankin

open MeasureTheory Complex DRMeasure Filter
open UpperHalfPlane hiding I
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open scoped MatrixGroups ModularForm

noncomputable section

theorem strip_estimate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {S : Set ℍ} (hm : MeasurableSet S) (hS : ∀ z ∈ S, |z.re| ≤ 1)
    {f : ℍ → E} (hf : Continuous f) {a C t : ℝ} (ha : 0 < a) (ht : 1 < t)
    (hb : ∀ z : ℍ, ‖f z‖ ≤ C * (z.im^t * Real.exp (-a*z.im))) :
    IntegrableOn f S := by
  let X := Set.Icc (-1:ℝ) 1
  have hx : IntegrableOn (fun _ : ℝ => C) X := integrableOn_const measure_Icc_lt_top.ne
  have hy : IntegrableOn (fun y : ℝ => y^(t-2:ℝ) * Real.exp (-a*y)) (Set.Ioi (0:ℝ)) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := t-2) (by linarith) one_pos ha
  have hxy := hx.integrable.mul_prod hy.integrable
  rw [Measure.prod_restrict,← Measure.volume_eq_prod] at hxy
  rw [integrableOn_iff_euclid hm]
  have hs : upperHalfPlaneXY '' S ⊆ X ×ˢ Set.Ioi (0:ℝ) := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨abs_le.mp (hS _ hz),z.im_pos⟩
  apply IntegrableOn.mono_set _ hs
  refine Integrable.mono' hxy (((measurable_snd.pow_const 2).inv.smul
    (hf.measurable.comp upper_half_plane_at_measurable)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Ioi)] with p hp
  have h : 0 < p.2 := hp.2
  simp only [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (p.2^2)⁻¹)]
  refine (mul_le_mul_of_nonneg_left (hb _) (by positivity)).trans_eq ?_
  rw [upperHalfPlaneAt_im (p := p) h,show t-(2:ℝ) = t-((2:ℕ):ℝ) by norm_num,Real.rpow_sub_natCast h.ne']
  ring

theorem fd_estimate {a t : ℝ} (ha : 0 < a) (ht : 1 < t) :
    IntegrableOn (fun z : ℍ => z.im^t * Real.exp (-a*z.im)) ModularGroup.fdo := by
  rw [integrableOn_fdo_iff_fd]
  refine strip_estimate measurableSet_fd ?_ ?_ (C := 1) ha ht ?_
  · intro z hz
    have h := (show upperHalfPlaneXY z ∈ gapF by rw [← image_fd]; exact ⟨z,hz,rfl⟩).1
    exact h.trans (by norm_num)
  · exact (continuous_im.rpow_const (fun z => Or.inl z.im_ne_zero)).mul (by fun_prop)
  · intro z
    rw [one_mul,Real.norm_of_nonneg (by positivity)]

variable {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q) (f : CuspForm 𝒮ℒ 12)

theorem strip_int {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (W χ f s) unitHorocycleStrip := by
  obtain ⟨a,C,ha,hC,h⟩ := V0_decay χ f
  refine strip_estimate measurableSet_strip ?_ (wc χ f s) (C := C) ha hs ?_
  · intro z hz
    exact (abs_of_nonneg hz.1).le.trans hz.2.le
  · intro z
    rw [W,norm_mul,norm_cpow_eq_rpow_re_of_pos z.im_pos,mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (h z) (by positivity)

end

end HeckeShadow.Rankin
end

section
-- Adapted from Conjectures.Goldbach.Shimura1975DeltaRankinUnfolding.Strip.

/-! The Mellin transform of the twisted square on the strip. -/

namespace HeckeShadow.Rankin

open MeasureTheory Complex DRMeasure MordellHecke
open UpperHalfPlane hiding I
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open scoped MatrixGroups ModularForm Real

noncomputable section

variable {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q)

def coef (s : ℂ) (n : ℕ) := χ n * DeltaRankin.coef s n
def series (s : ℂ) := ∑' n, coef χ s n

omit [NeZero Q] in
theorem csum {s : ℂ} (hs : 1 < s.re) : Summable (coef χ s) := by
  refine Summable.of_norm_bounded (DeltaRankin.csum hs).norm fun n => ?_
  rw [coef,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)

theorem avg_int {s : ℂ} (hs : 1 < s.re) :
    (∫ y in Set.Ioi (0:ℝ), DeltaRankin.Y s y * avg χ CuspForm.discriminant y) =
    DeltaRankin.M s * series χ s := by
  have hp (n : ℕ) : χ n * a n^2 = 0 ∨ 0 < 4*(n:ℝ) := by
    cases n
    · simp
    · right; positivity
  have hh : Summable fun n : ℕ => ‖χ n * a n^2‖ / (4*(n:ℝ))^(s+11).re := by
    have h := (DeltaRankin.summ (s+11).re (by simp; linarith)).mul_left (((4:ℝ)^(s+11).re)⁻¹)
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h
    rw [norm_mul,norm_pow,Real.mul_rpow (by norm_num) (by positivity)]
    refine le_trans (div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (sq_nonneg _) (χ.norm_le_one _)) (by positivity)) ?_
    exact le_of_eq (by ring)
  have h := DeltaRankin.mellinPi (s := s+11) (F := avg χ CuspForm.discriminant)
    hp (by simp; linarith) (parse χ) hh
  refine h.2.trans ?_
  rw [DeltaRankin.M,series,mul_assoc _ (((4:ℂ)^(s+11))⁻¹)]
  apply congrArg (((π:ℂ)^(-(s+11)) * Gamma (s+11)) * ·)
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [ofReal_mul,mul_cpow_ofReal_nonneg (by norm_num) (by positivity),ofReal_natCast,coef,
    DeltaRankin.coef]
  push_cast
  ring

theorem horizontal (f : CuspForm 𝒮ℒ 12) (s : ℂ) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    ((y^2)⁻¹:ℝ) • W χ f s (upperHalfPlaneAt (x,y)) =
    DeltaRankin.Y s y * A χ f (upperHalfPlaneAt (x,y)) := by
  rw [W,V0,petersson,A,upperHalfPlaneAt_im (p := (x,y)) hy,DeltaRankin.Y,Complex.real_smul,
    ofReal_inv,ofReal_pow]
  have hy' : (y:ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  rw [cpow_sub _ _ hy',cpow_add _ _ hy',cpow_one,show (11:ℂ)=((11:ℕ):ℂ) by norm_num,cpow_natCast]
  norm_num
  field_simp

theorem strip_eq {s : ℂ} (hs : 1 < s.re) :
    (∫ z in unitHorocycleStrip, W χ CuspForm.discriminant s z) = DeltaRankin.M s * series χ s := by
  rw [integral_strip_eq (strip_int χ _ hs),← avg_int χ hs]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Ico_eq_integral_Ioc,← integral_smul]
  simp_rw [horizontal χ _ s hy,integral_const_mul]
  rfl

theorem folded_eq {s : ℂ} (hs : 1 < s.re) :
    (∫ z in ModularGroup.fdo, DeltaRankin.folded (W χ CuspForm.discriminant s) z) =
      DeltaRankin.M s * series χ s :=
  (DeltaRankin.unfoldInt (wc χ _ s) (wp χ _ s) (strip_int χ _ hs)).2.trans (strip_eq χ hs)

end

end HeckeShadow.Rankin
end

section
-- The primitive-row reindexing uses Conjectures.Goldbach.Shimura1975DeltaRankinUnfolding.

/-! Recovering the twisted Rankin product from an unrestricted lattice sum. -/

namespace HeckeShadow.Rankin
open Complex Filter DRMeasure MeasureTheory
open scoped MatrixGroups ModularForm UpperHalfPlane

noncomputable section

def K (z : ℍ) (s : ℂ) (r : Row) : ℂ := if r = 0 then 0 else 1 / (DeltaRankin.Q z r:ℂ)^s

theorem K_sum (z : ℍ) {s : ℂ} (hs : 1 < s.re) : Summable (K z s) := by
  refine Summable.of_norm_bounded_eventually (DeltaRankin.qsum z hs) ?_
  filter_upwards [eventually_cofinite_ne (0:Row)] with r hr
  rw [K,ite_eq_right hr,norm_div,norm_one,norm_cpow_eq_rpow_re_of_pos (DeltaRankin.qpos z hr)]

theorem K_vec (z : ℍ) (s : ℂ) (r : CosetIdx) (n : ℕ) (b : Bool) :
    K z s (DeltaRankin.vec (r,n,b)) =
      ((r.out⁻¹ • z).im:ℂ)^s * (1 / ((n:ℂ)+1)^(2*s)) := by
  have hn : DeltaRankin.vec (r,n,b) ≠ 0 := by
    intro h
    have h' := DeltaRankin.vg r n b
    simp [h] at h'
  rw [K,ite_eq_right hn,DeltaRankin.epow]

variable {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q) (f : CuspForm 𝒮ℒ 12)

def L2 (s : ℂ) := DirichletCharacter.LFunction (χ^2) (2*s)
def R (s : ℂ) := L2 χ s * series χ s

theorem L2_series {s : ℂ} (hs : 1 < s.re) :
    L2 χ s = ∑' n : ℕ, χ (n+1:ℕ)^2 / ((n:ℂ)+1)^(2*s) := by
  have h : 1 < (2*s).re := by simp; linarith
  have hh : Summable (LSeries.term (fun n : ℕ => (χ^2) n) (2*s)) :=
    (χ^2).LSeriesSummable_of_one_lt_re h
  rw [L2,DirichletCharacter.LFunction_eq_LSeries _ h,LSeries,hh.tsum_eq_zero_add,
    LSeries.term_zero,zero_add]
  refine tsum_congr fun n => ?_
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n),MulChar.pow_apply' _ two_ne_zero,
    Nat.cast_succ (R := ℂ)]

theorem V_sum (z : ℍ) {k : Row → ℂ} (hk : Summable k) :
    Summable fun r => V χ f r z * k r := by
  obtain ⟨a,C,_,_,h⟩ := V_decay χ f
  refine Summable.of_norm_bounded (hk.norm.mul_left (C * Real.exp (-a*z.im))) fun r => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (h _ _) (norm_nonneg _)

theorem lattice_eq (z : ℍ) {s : ℂ} (hs : 1 < s.re) :
    (∑' r, V χ f r z * K z s r) = (2*L2 χ s) * DeltaRankin.folded (W χ f s) z := by
  let g := fun r : Row => V χ f r z * K z s r
  have hsupp : Function.support g ⊆ Set.range DeltaRankin.vec := by
    intro r hr
    exact DeltaRankin.vsurj r (by intro e; simp [Function.mem_support,g,K,e] at hr)
  have hh : Summable (g ∘ DeltaRankin.vec) :=
    (V_sum χ f z (K_sum z hs)).comp_injective DeltaRankin.vinj
  change (∑' r, g r) = _
  rw [← DeltaRankin.vinj.tsum_eq hsupp,← Function.comp_def,hh.tsum_prod,DeltaRankin.folded,
    ← tsum_mul_left]
  refine tsum_congr fun r => ?_
  rw [(hh.prod_factor r).tsum_prod,L2_series χ hs,← tsum_mul_left,← tsum_mul_right]
  refine tsum_congr fun n => ?_
  rw [tsum_fintype,Fintype.sum_bool]
  simp only [Function.comp_apply,g,V_vec,K_vec,W]
  ring

theorem lattice_integral {s : ℂ} (hs : 1 < s.re) :
    (∫ z in ModularGroup.fdo, ∑' r, V χ CuspForm.discriminant r z * K z s r) =
    2 * DeltaRankin.M s * R χ s := by
  simp_rw [lattice_eq χ _ _ hs,integral_const_mul,folded_eq χ hs]
  unfold R
  ring

end

end HeckeShadow.Rankin
end

section
/-! Successive zero averages at translation lengths congruent to 1 modulo Q.
The coefficients are chosen to annihilate any polynomial through degree twelve. -/

namespace HeckeShadow.Rankin

open Finset Complex Polynomial
open scoped MatrixGroups ModularForm UpperHalfPlane

noncomputable section
variable {Q : ℕ} [NeZero Q]

abbrev Index := Fin 13
def node (Q : ℕ) (i : Index) : ℤ := 1 + Q * (i.val:ℤ)
def c (Q : ℕ) (i : Index) : ℂ :=
  eval (0:ℂ) (Lagrange.basis univ (fun j => (node Q j:ℂ)) i)
def offset (v : Cells Q) : Row := (Q:ℤ) • lift v

theorem node_inj : Function.Injective (fun i => (node Q i:ℂ)) := by
  intro i j he
  dsimp only at he
  have hn : node Q i = node Q j := by exact_mod_cast he
  have hq : (Q:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne Q
  have hh : (i.val:ℤ) = j.val := mul_left_cancel₀ hq (add_left_cancel hn)
  exact Fin.ext (by exact_mod_cast hh)

theorem node_formula (Q : ℕ) [NeZero Q] (P : ℂ[X]) (hp : P.natDegree ≤ 12) :
    eval 0 P = ∑ i, c Q i * eval (node Q i:ℂ) P := by
  have hh : P.degree < ↑(univ : Finset Index).card := by
    refine lt_of_le_of_lt degree_le_natDegree ?_
    exact_mod_cast (show P.natDegree < (univ : Finset Index).card by simpa [Index] using
      (show P.natDegree < 13 from Nat.lt_succ_of_le hp))
  have h := congrArg (eval (0:ℂ)) (Lagrange.eq_interpolate (node_inj (Q := Q)).injOn hh)
  simpa only [c,Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C,mul_comm] using h

variable (χ : DirichletCharacter ℂ Q) (f : CuspForm 𝒮ℒ 12)

theorem V_period (r w : Row) (z : ℍ) :
    V χ f (r + (Q:ℤ) • (Q:ℤ) • w) z = V χ f r z := by
  have hq : (Q:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne Q
  have he (a : ZMod Q) : slash f (r+(Q:ℤ) • (Q:ℤ) • w) (a.val/(Q:ℝ)) =
      slash f r (a.val/(Q:ℝ)) := by
    have hd : (Q:ℤ) ∣ (a.val:ℤ)-a.val-(a.val:ℤ)*a.val*wedge r ((Q:ℤ) • w) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp [wedge,zsmul_eq_mul]
    have hh := row_step f hq hd
    push_cast at hh
    exact hh.symm
  simp only [V,he]

theorem shift_cancel [Nontrivial (ZMod Q)] (hχ : χ.IsPrimitive) (i : Index) (r : Row) (z : ℍ) :
    (∑ v : Cells Q, V χ f (r + node Q i • offset v) z) = 0 := by
  refine Eq.trans (sum_congr rfl fun v _ => ?_) (row_cancel χ f hχ r z)
  rw [node,add_smul,one_smul,← add_assoc,offset,mul_smul,smul_comm (i.val:ℤ) (Q:ℤ),V_period]
  rfl

def diff (Q : ℕ) (k : Row → ℂ) (r h : Row) :=
  k r - ∑ i, c Q i * k (r - node Q i • h)

def regularK (Q : ℕ) [NeZero Q] (k : Row → ℂ) (r : Row) :=
  ∑ v : Cells Q, diff Q k r (offset v)

theorem shift_zero [Nontrivial (ZMod Q)] (hχ : χ.IsPrimitive) (i : Index) (z : ℍ)
    {k : Row → ℂ} (hk : Summable k) :
    HasSum (fun r => V χ f r z * ∑ v : Cells Q, k (r - node Q i • offset v)) 0 := by
  let u := fun (v : Cells Q) (r : Row) => V χ f r z * k (r - node Q i • offset v)
  let t := fun (v : Cells Q) (r : Row) => V χ f (r + node Q i • offset v) z * k r
  have hu (v : Cells Q) : Summable (u v) :=
    V_sum χ f z (hk.comp_injective (Equiv.subRight (node Q i • offset v)).injective)
  have ht (v : Cells Q) : HasSum (t v) (∑' r, u v r) := by
    refine ((Equiv.addRight (node Q i • offset v)).hasSum_iff.mpr (hu v).hasSum).congr_fun ?_
    intro r
    change _ = V χ f (r + node Q i • offset v) z * k (r + node Q i • offset v - node Q i • offset v)
    rw [add_sub_cancel_right]
  have he : (∑ v : Cells Q, ∑' r, u v r) = 0 := by
    have hh := hasSum_sum (s := univ) (f := t) (fun v _ => ht v)
    simp only [t,← sum_mul,shift_cancel χ f hχ,zero_mul] at hh
    exact hh.unique hasSum_zero
  rw [← he]
  simp_rw [mul_sum]
  exact hasSum_sum (f := u) (fun v _ => (hu v).hasSum)

theorem regular_eq [Nontrivial (ZMod Q)] (hχ : χ.IsPrimitive) (z : ℍ)
    {k : Row → ℂ} (hk : Summable k) :
    (∑' r, V χ f r z * regularK Q k r) =
      Fintype.card (Cells Q) * (∑' r, V χ f r z * k r) := by
  have hu := ((V_sum χ f z hk).hasSum.mul_left (Fintype.card (Cells Q):ℂ))
  have hv := hasSum_sum (s := univ)
    (f := fun i r => c Q i * (V χ f r z * ∑ v : Cells Q, k (r - node Q i • offset v)))
    (a := fun i => c Q i * 0) (fun i _ => (shift_zero χ f hχ i z hk).mul_left _)
  simp only [mul_zero,sum_const_zero] at hv
  have h := hu.sub hv
  rw [sub_zero] at h
  apply HasSum.tsum_eq
  refine h.congr_fun (fun r => ?_)
  rw [regularK]
  simp only [diff,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  rw [sum_comm (s := (univ : Finset (Cells Q))),mul_sub,mul_left_comm (V χ f r z)]
  congr 1
  simp_rw [← mul_sum,mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun v _ => by ring

end

end HeckeShadow.Rankin
end

section
/-! A degree-six uniform approximation to complex powers on x ≥ 1. -/

namespace HeckeShadow.Rankin

open Complex Filter Polynomial Finset
open scoped Topology

noncomputable section

theorem pow_smooth (b : ℂ) {x : ℝ} (hx : 0 < x) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (fun u : ℝ => (u:ℂ)^b) x := by
  have hh : DifferentiableOn ℂ (fun z : ℂ => z^b) slitPlane :=
    fun z hz => (differentiableAt_id.cpow_const hz).differentiableWithinAt
  have ha := hh.analyticAt (isOpen_slitPlane.mem_nhds (ofReal_mem_slitPlane.mpr hx))
  exact (ha.contDiffAt.restrict_scalars ℝ).comp x ofRealCLM.contDiff.contDiffAt

theorem pow_deriv (b : ℂ) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv n (fun u : ℝ => (u:ℂ)^b) x =
      eval b (descPochhammer ℂ n) * (x:ℂ)^(b-n) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have he : iteratedDeriv n (fun u : ℝ => (u:ℂ)^b) =ᶠ[𝓝 x]
        fun u => eval b (descPochhammer ℂ n) * (u:ℂ)^(b-n) :=
      (lt_mem_nhds hx).mono fun _ h => ih h
    have hd : DifferentiableAt ℝ (fun u : ℝ => (u:ℂ)^(b-n)) x :=
      (pow_smooth (b-n) (n := 1) hx).differentiableAt one_ne_zero
    rw [iteratedDeriv_succ,he.deriv_eq,deriv_const_mul _ hd,deriv_ofReal_cpow_const _ hx.ne',
      descPochhammer_succ_eval,Nat.cast_succ,← sub_sub,mul_assoc]

def jet (s : ℂ) := eval (-s) (descPochhammer ℂ 7)

theorem jet_cont : Continuous jet :=
  (descPochhammer ℂ 7).continuous.comp continuous_neg

theorem bound_deriv {s : ℂ} (hs : -7 ≤ s.re) {x : ℝ} (hx : 1 ≤ x) :
    ‖iteratedDeriv 7 (fun u : ℝ => (u:ℂ)^(-s)) x‖ ≤ ‖jet s‖ := by
  have hp : 0 < x := zero_lt_one.trans_le hx
  rw [pow_deriv _ _ hp,norm_mul,norm_cpow_eq_rpow_re_of_pos hp]
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos hx
    (by simp; linarith))

def tpoly (f : ℝ → ℂ) (a b : ℝ) : ℂ[X] :=
  ∑ i ∈ range 7, C (((i.factorial:ℂ)⁻¹) * iteratedDerivWithin i f (Set.Icc a b) a) *
    (X-C (a:ℂ))^i

theorem tpoly_deg (f : ℝ → ℂ) (a b : ℝ) : (tpoly f a b).natDegree ≤ 6 := by
  unfold tpoly
  apply natDegree_sum_le_of_forall_le
  intro i hi
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C,natDegree_pow,natDegree_X_sub_C,zero_add,mul_one]
  exact Nat.le_of_lt_succ (mem_range.mp hi)

theorem tpoly_eval (f : ℝ → ℂ) (a b x : ℝ) :
    eval (x:ℂ) (tpoly f a b) = taylorWithinEval f 6 (Set.Icc a b) a x := by
  simp only [tpoly,eval_finsetSum,eval_mul,eval_C,eval_sub,eval_pow,eval_X,taylor_within_apply,
    Complex.real_smul,ofReal_mul,ofReal_inv,ofReal_natCast,ofReal_pow,ofReal_sub]
  exact sum_congr rfl (fun i _ => by ring)

theorem power_approx {s : ℂ} (hs : -7 ≤ s.re) {u R : ℝ} (hu : 1 ≤ u) (hR : 0 < R) :
    ∃ P : ℂ[X], P.natDegree ≤ 6 ∧ ∀ x : ℝ, 1 ≤ x → |x-u| ≤ R →
      ‖(x:ℂ)^(-s) - eval (x:ℂ) P‖ ≤ ‖jet s‖ * (2*R)^7 := by
  let f := fun x : ℝ => (x:ℂ)^(-s)
  let a := max 1 (u-R)
  let b := u+R
  have hab : a < b := max_lt (by unfold b; linarith) (by unfold b; linarith)
  have ha : 1 ≤ a := le_max_left _ _
  have hc : ContDiffOn ℝ (↑(6:ℕ)+1) f (Set.Icc a b) :=
    fun x hx => (pow_smooth _ (by linarith [hx.1] : 0 < x)).contDiffWithinAt
  have hd (x) (hx : x ∈ Set.Icc a b) :
      ‖iteratedDerivWithin (6+1) f (Set.Icc a b) x‖ ≤ ‖jet s‖ := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
      (pow_smooth _ (by linarith [hx.1])) hx]
    exact bound_deriv hs (ha.trans hx.1)
  refine ⟨tpoly f a b,tpoly_deg ..,fun x hx hx' => ?_⟩
  have h := abs_le.mp hx'
  have hx'' : x ∈ Set.Icc a b := ⟨max_le hx (by linarith [h.1]),by unfold b; linarith [h.2]⟩
  rw [tpoly_eval]
  refine (taylor_mean_remainder_bound hc hx'' hd).trans ?_
  refine (div_le_self (by have := sub_nonneg.mpr hx''.1; positivity)
    (by exact_mod_cast Nat.factorial_pos 6)).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hx''.1)
    (by linarith [le_max_right (1:ℝ) (u-R),h.2,show a = max 1 (u-R) by rfl]) _) (norm_nonneg _)

end

end HeckeShadow.Rankin
end

section
/-! Uniform comparison of the lattice norm with the denominator on the fundamental domain. -/

namespace HeckeShadow.Rankin

open Complex Filter
open scoped UpperHalfPlane

noncomputable section

def Y (z : ℍ) := 2 * z.im
def Z (z : ℍ) (r : Row) : ℂ := (r.1:ℂ)*z + r.2

theorem Y_one {z : ℍ} (hz : z ∈ ModularGroup.fd) : 1 ≤ Y z := by
  have h := hz.1
  rw [normSq_apply] at h
  change 1 ≤ z.re * z.re + z.im * z.im at h
  have h' := abs_le.mp hz.2
  unfold Y
  nlinarith [h'.1,h'.2,z.im_pos]

theorem norm_le_Y {z : ℍ} (hz : z ∈ ModularGroup.fd) : ‖(z:ℂ)‖ ≤ Y z := by
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  change |z.re| + |z.im| ≤ _
  rw [abs_of_pos z.im_pos]
  unfold Y
  have h := Y_one hz
  unfold Y at h
  linarith [hz.2]

theorem Z_le {z : ℍ} (hz : z ∈ ModularGroup.fd) (r : Row) :
    ‖Z z r‖ ≤ 2*Y z*‖r‖ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_intCast,Complex.norm_intCast,← Int.norm_eq_abs,← Int.norm_eq_abs]
  have hy := Y_one hz
  have h := mul_le_mul (norm_fst_le r) (norm_le_Y hz) (norm_nonneg _) (norm_nonneg _)
  nlinarith [norm_snd_le r,norm_nonneg r]

theorem Z_lb {z : ℍ} (hz : z ∈ ModularGroup.fd) (r : Row) :
    ‖r‖^2 ≤ 2 * ‖Z z r‖^2 := by
  let a : ℝ := r.1
  let b : ℝ := r.2
  have he : ‖Z z r‖^2 = a^2*normSq (z:ℂ) + b^2 + 2*a*b*z.re := by
    rw [← normSq_eq_norm_sq]
    simp [Z,normSq_apply,a,b]
    ring
  have h : ‖r‖^2 ≤ a^2+b^2 := by
    rw [Prod.norm_def,Int.norm_eq_abs,Int.norm_eq_abs]
    change (max |a| |b|)^2 ≤ _
    rcases le_total |a| |b| with h|h
    · rw [max_eq_right h,sq_abs]; nlinarith [sq_nonneg a]
    · rw [max_eq_left h,sq_abs]; nlinarith [sq_nonneg b]
  have hh : 2 * |a| * |b| ≤ a^2 + b^2 := by
    nlinarith [sq_nonneg (|a|-|b|),sq_abs a,sq_abs b]
  have hx : -(a^2+b^2) ≤ 4*a*b*z.re := by
    refine neg_le.mp ?_
    refine (neg_le_abs _).trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
    exact (mul_le_mul_of_nonneg_left hz.2 (by positivity)).trans (by linarith)
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_left hz.1 (sq_nonneg a)]

theorem row_big : Tendsto (norm : Row → ℝ) cofinite atTop := by
  rw [← Filter.cocompact_eq_cofinite]
  exact tendsto_norm_cocompact_atTop

theorem row_one {r : Row} (hr : r ≠ 0) : 1 ≤ ‖r‖ := by
  have h (x : ℤ) (hx : x ≠ 0) : 1 ≤ ‖x‖ := by
    rw [Int.norm_eq_abs]
    exact_mod_cast Int.one_le_abs hx
  by_cases e : r.1 = 0
  · exact (h _ (fun he => hr (Prod.ext e he))).trans (norm_snd_le r)
  · exact (h _ e).trans (norm_fst_le r)

theorem row_sum : Summable fun r : Row => ‖r‖ ^ (-(5/2):ℝ) := by
  have hs := EisensteinSeries.summable_one_div_norm_rpow (k := (5/2:ℝ)) (by norm_num)
  refine ((finTwoArrowEquiv ℤ).symm.summable_iff.mpr hs).congr fun r => ?_
  have h : ‖(finTwoArrowEquiv ℤ).symm r‖ = ‖r‖ := by
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro i
      fin_cases i
      · exact norm_fst_le r
      · exact norm_snd_le r
    · rw [Prod.norm_def]
      exact max_le (norm_le_pi_norm ((finTwoArrowEquiv ℤ).symm r) 0)
        (norm_le_pi_norm ((finTwoArrowEquiv ℤ).symm r) 1)
  simp only [Function.comp_apply,h]

end

end HeckeShadow.Rankin
end

section
/-! Normalizing the quadratic form before Taylor approximation. -/

namespace HeckeShadow.Rankin

open Complex Polynomial
open scoped UpperHalfPlane ComplexConjugate

noncomputable section

def u (z : ℍ) (r t : Row) := 8 * ‖Z z t‖^2 / ‖r‖^2
def base (z : ℍ) (r : Row) := ‖r‖^2 / (4*Y z)
def quad (z : ℍ) (r h : Row) : ℂ[X] :=
  C (u z r r:ℂ) + C (u z r h:ℂ) * X^2 -
    C (((16 * (Z z r * conj (Z z h)).re / ‖r‖^2:ℝ):ℂ)) * X

theorem Z_sub (z : ℍ) (r h : Row) : Z z (r-h) = Z z r - Z z h := by
  simp [Z]
  ring

theorem Z_scale (z : ℍ) (h : Row) (j : ℤ) : Z z (j • h) = j * Z z h := by
  simp [Z,zsmul_eq_mul]
  ring

theorem quad_deg (z : ℍ) (r h : Row) : (quad z r h).natDegree ≤ 2 := by
  refine (natDegree_sub_le ..).trans (max_le ((natDegree_add_le ..).trans
    (max_le ?_ ((natDegree_C_mul_le ..).trans ?_))) ((natDegree_C_mul_le ..).trans ?_))
  all_goals simp

theorem quad_eval (z : ℍ) (r h : Row) (j : ℤ) :
    eval (j:ℂ) (quad z r h) = (u z r (r - j • h):ℂ) := by
  simp only [quad,eval_add,eval_sub,eval_C,eval_mul,eval_pow,eval_X,u,Z_sub,Z_scale,
    ← Complex.normSq_eq_norm_sq,normSq_sub,normSq_intCast,map_mul,map_intCast]
  rw [show Z z r * ((j:ℂ) * conj (Z z h)) = (j:ℂ)*(Z z r * conj (Z z h)) by ring,
    Complex.mul_re (j:ℂ),Complex.intCast_re,Complex.intCast_im]
  push_cast
  ring

theorem u_min {z : ℍ} (hz : z ∈ ModularGroup.fd) {r w : Row}
    (hr : 0 < ‖r‖) (hw : 2*‖w‖ ≤ ‖r‖) :
    1 ≤ u z r (r - w) := by
  rw [u,le_div_iff₀ (by positivity)]
  have h : ‖r‖ ≤ 2*‖r-w‖ := by linarith [norm_sub_norm_le r w]
  nlinarith [Z_lb hz (r-w), norm_nonneg r]

theorem u_move {z : ℍ} (hz : z ∈ ModularGroup.fd) {r w : Row} {D : ℝ}
    (hr : 0 < ‖r‖) (hw : 2*‖w‖ ≤ ‖r‖) (hd : ‖w‖ ≤ D) :
    |u z r (r-w) - u z r r| ≤ 100 * D * Y z ^ 2 / ‖r‖ := by
  have hy : 0 < Y z := zero_lt_one.trans_le (Y_one hz)
  have hD := (norm_nonneg _).trans hd
  have hh : ‖Z z (r-w)‖ + ‖Z z r‖ ≤ 6*Y z*‖r‖ := by
    have ht : ‖r-w‖ ≤ 2*‖r‖ := by linarith [norm_sub_le r w]
    nlinarith [Z_le hz (r-w),Z_le hz r,mul_le_mul_of_nonneg_left ht hy.le]
  have he : |‖Z z (r-w)‖-‖Z z r‖| ≤ 2*Y z*D := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [Z_sub,sub_right_comm,sub_self,zero_sub,norm_neg]
    exact (Z_le hz w).trans (mul_le_mul_of_nonneg_left hd (by positivity))
  rw [u,u,← sub_div,← mul_sub,sq_sub_sq,abs_div,abs_mul,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<8),abs_of_nonneg (by positivity : 0 ≤ ‖r‖^2),
    abs_of_nonneg (by positivity : 0 ≤ ‖Z z (r-w)‖ + ‖Z z r‖)]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul hh he (abs_nonneg _) (by positivity)) (by norm_num : (0:ℝ)≤8)) (by positivity)).trans ?_
  field_simp
  nlinarith [mul_nonneg hD (sq_nonneg (Y z))]

theorem K_scaled {z : ℍ} (hz : z ∈ ModularGroup.fd) {r t : Row}
    (hr : 0 < ‖r‖) (ht : 1 ≤ u z r t) (s : ℂ) :
    K z s t = (base z r:ℂ)^(-s) * (u z r t:ℂ)^(-s) := by
  have hn : t ≠ 0 := by intro h; norm_num [h,u,Z] at ht
  have hy : 0 < Y z := zero_lt_one.trans_le (Y_one hz)
  have he : DeltaRankin.Q z t = base z r * u z r t := by
    change ‖Z z t‖^2 / z.im = _
    unfold base u Y
    field_simp
    ring
  rw [K,ite_eq_right hn,one_div,← cpow_neg,he,ofReal_mul,
    mul_cpow_ofReal_nonneg (by unfold base; positivity) (by linarith)]

end

end HeckeShadow.Rankin
end

section
/-! The normalized row sum after interpolation gains seven powers of the row length. -/

namespace HeckeShadow.Rankin

open Complex Filter Polynomial Finset
open scoped UpperHalfPlane

noncomputable section

def domain : Set ℂ := {s | -(9/4) < s.re ∧ s.re < 7}
theorem domain_open : IsOpen domain :=
  (isOpen_lt (continuous_const (y := -(9/4:ℝ))) continuous_re).inter
    (isOpen_lt continuous_re (continuous_const (y := (7:ℝ))))

theorem base_bound {z : ℍ} (hz : z ∈ ModularGroup.fd) {r : Row} (hr : 1 ≤ ‖r‖)
    {s : ℂ} (hs : s ∈ domain) :
    ‖(base z r:ℂ)^(-s)‖ ≤ ‖r‖^(9/2:ℝ) * (4*Y z)^7 := by
  have hy := Y_one hz
  rw [norm_cpow_eq_rpow_re_of_pos (by unfold base; positivity),base,neg_re,
    Real.div_rpow (by positivity) (by positivity),Real.rpow_neg (by positivity : 0 ≤ 4*Y z),
    div_inv_eq_mul,← Real.rpow_natCast_mul (norm_nonneg r)]
  refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le hr ?_) ?_ (by positivity) (by positivity)
  · norm_num
    linarith [hs.1]
  · simpa only [Real.rpow_natCast] using
      (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 4*Y z)
        (by norm_num; linarith [hs.2] : s.re ≤ ((7:ℕ):ℝ)))

theorem kernel_approx {z : ℍ} (hz : z ∈ ModularGroup.fd) {r h : Row}
    {D : ℝ} (hD : 0 < D) (hr : 1 ≤ ‖r‖) (hr' : 2*D ≤ ‖r‖)
    {s : ℂ} (hs : s ∈ domain) :
    ∃ P : ℂ[X], P.natDegree ≤ 12 ∧ ∀ j : ℤ, ‖j • h‖ ≤ D →
      ‖K z s (r - j • h) - eval (j:ℂ) P‖ ≤
        (4^7 * (200*D)^7) * ‖jet s‖ * Y z ^ 21 * ‖r‖^(-(5/2):ℝ) := by
  have hy := Y_one hz
  have hp : 0 < ‖r‖ := by linarith
  have hu : 1 ≤ u z r r := by
    simpa using (u_min hz hp (w := 0) (by simp))
  let R := 100 * D * Y z ^ 2 / ‖r‖
  obtain ⟨P,hd,hp'⟩ := power_approx (s := s) (by linarith [hs.1]) hu
    (R := R) (by unfold R; positivity)
  refine ⟨C ((base z r:ℂ)^(-s)) * (P.comp (quad z r h)),?_,?_⟩
  · refine (natDegree_C_mul_le ..).trans ?_
    rw [natDegree_comp]
    exact Nat.mul_le_mul hd (quad_deg z r h)
  intro j hj
  have h2 : 2*‖j • h‖ ≤ ‖r‖ := by linarith
  have hv := u_min hz hp h2
  have ht := hp' _ hv (u_move hz hp h2 hj)
  rw [K_scaled hz hp hv,eval_mul,eval_C,eval_comp,quad_eval,← mul_sub,norm_mul]
  refine (mul_le_mul (base_bound hz hr hs) ht (norm_nonneg _) (by positivity)).trans_eq ?_
  have he : ‖r‖^(-(5/2):ℝ) = ‖r‖^(9/2:ℝ) / ‖r‖^7 := by
    rw [← Real.rpow_sub_natCast hp.ne']
    norm_num
  rw [he]
  unfold R
  ring

variable {Q : ℕ} [NeZero Q]

theorem diff_bound {k : Row → ℂ} {r h : Row} {P : ℂ[X]} {B : ℝ}
    (hp : P.natDegree ≤ 12) (h0 : ‖k r - eval 0 P‖ ≤ B)
    (hi : ∀ i, ‖k (r - node Q i • h) - eval (node Q i:ℂ) P‖ ≤ B) :
    ‖diff Q k r h‖ ≤ (1 + ∑ i, ‖c Q i‖)*B := by
  have he : diff Q k r h = (k r - eval 0 P) -
      ∑ i, c Q i * (k (r - node Q i • h) - eval (node Q i:ℂ) P) := by
    simp only [diff,node_formula Q P hp,mul_sub,sum_sub_distrib]
    abel
  rw [he,add_mul,one_mul,sum_mul]
  refine (norm_sub_le _ _).trans (add_le_add h0 ((norm_sum_le _ _).trans ?_))
  exact sum_le_sum (fun i _ => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hi _) (norm_nonneg _))

theorem diff_tail (Q : ℕ) [NeZero Q] (h : Row) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r : Row in cofinite, ∀ z ∈ ModularGroup.fd, ∀ s ∈ domain,
      ‖diff Q (K z s) r h‖ ≤ C * ‖jet s‖ * Y z ^ 21 * ‖r‖^(-(5/2):ℝ) := by
  obtain ⟨M,hM⟩ := (Set.finite_range fun i => ‖node Q i • h‖).bddAbove
  let D := |M|+1
  have hD : 0 < D := by unfold D; positivity
  refine ⟨(1+∑ i, ‖c Q i‖) * (4^7*(200*D)^7), by positivity,?_⟩
  filter_upwards [row_big.eventually (eventually_ge_atTop 1),
    row_big.eventually (eventually_ge_atTop (2*D))] with r hr hr'
  intro z hz s hs
  obtain ⟨P,hp,hk⟩ := kernel_approx (h := h) hz hD hr hr' hs
  have h0 := hk 0 (by simpa using hD.le)
  simp only [zero_smul,sub_zero,Int.cast_zero] at h0
  have hi (i : Index) := hk (node Q i)
    ((hM (Set.mem_range_self i)).trans ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one)))
  exact (diff_bound hp h0 hi).trans_eq (by ring)

end

end HeckeShadow.Rankin
end
