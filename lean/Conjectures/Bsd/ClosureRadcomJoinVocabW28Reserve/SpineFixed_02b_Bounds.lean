import Conjectures.Bsd.ClosureRadcomJoinVocabW28Reserve.SpineFixed_06_Spectrum
import Conjectures.Bsd.ClosureRadcomJoinVocabW28Reserve.SpineFixed_05_PrimeKernel

section
/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
RankCircuits/Analytic/HW/{Lap,Table,Scalar} via ClosureErHwScalarKernelTheory. -/

noncomputable section
namespace Conjectures.Bsd.SpineP677
open Filter Set MeasureTheory Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.DirSeries
open scoped Topology Classical

abbrev xlap := LapZAux.lapC

def boxC (s : ℂ) : ℂ := ∫ x in (0 : ℝ)..width, Complex.exp (s * (x : ℂ))

def moment (s : ℂ) : ℂ := boxC s * boxC (-s)

section
variable {s : ℂ}
lemma boxC_eq (hs : s ≠ 0) : boxC s = (Complex.exp (s*width) - 1) / s := by
  simp [boxC, integral_exp_mul_complex hs]


lemma boxC_regular (hs : s.re ≠ 0) : boxC s ≠ 0 ∧ DifferentiableAt ℂ boxC s := by
  have hne : s ≠ 0 := by contrapose! hs; simp [hs]
  constructor
  · rw [boxC_eq hne]
    refine div_ne_zero (sub_ne_zero.mpr (fun e => ?_)) hne
    have h := congrArg norm e
    simp [Complex.norm_exp, Real.exp_eq_one_iff, hs, width_pos.ne'] at h
  · have he : boxC =ᶠ[𝓝 s] fun z => (Complex.exp (z*width) - 1) / z :=
      (eventually_ne_nhds hne).mono fun z => boxC_eq
    exact (show DifferentiableAt ℂ (fun z => (Complex.exp (z*width) - 1) / z) s by fun_prop)
      |>.congr_of_eventuallyEq he

lemma moment_regular (hs : 0 < s.re) : moment s ≠ 0 ∧ DifferentiableAt ℂ moment s :=
  let h := boxC_regular hs.ne'
  let h' := boxC_regular (s := -s) (by simp [hs.ne'])
  ⟨mul_ne_zero h.1 h'.1, h.2.mul (h'.2.comp s differentiableAt_id.neg)⟩


end

section
def inc (i : PPIdx) : PP := (i.1, ⟨ppow i, by unfold ppow; split <;> decide⟩)

lemma inc_inj : Function.Injective inc := by
  rintro ⟨p,_|_⟩ ⟨q,_|_⟩ <;> simp [inc, ppow]

lemma inc_small (i : PPIdx) : (inc i).k ≤ 2 := by
  change ppow i ≤ 2
  unfold ppow; split <;> decide

lemma inc_exists (q : PP) (h : q.k ≤ 2) : ∃ i, inc i = q := by
  obtain h₁ | h₂ : q.k = 1 ∨ q.k = 2 := by have := q.k_pos; omega
  · exact ⟨(q.p,false), Prod.ext rfl (Subtype.ext h₁.symm)⟩
  · exact ⟨(q.p,true), Prod.ext rfl (Subtype.ext h₂.symm)⟩
end

namespace Scalar

def one : Table where
  a _ := 1
  bound _ := by norm_num

def X (s : ℂ) : ℂ :=
  letI : IsGalois ℚ ℚ := Zeta.ratGal
  OAI.NumberTheory.RankCircuits.Zeta.xi ℚ (s + 1 / 2)

def D (s : ℂ) : ℂ := X s * (s - 1 / 2)

def g (s : ℂ) : ℂ :=
  letI : IsGalois ℚ ℚ := Zeta.ratGal
  deriv (Zeta.regular ℚ) s / Zeta.regular ℚ s

def num (s : ℂ) : ℂ :=
  letI : IsGalois ℚ ℚ := Zeta.ratGal
  (X s * g (s + 1 / 2) - deriv (OAI.NumberTheory.RankCircuits.Zeta.xi ℚ) (s + 1 / 2)) * (s - 1 / 2) + X s

def a (S : Set Nat.Primes) (s : ℂ) : ℂ :=
  num s - D s * (one.hi S).tone s

def b (s : ℂ) : ℂ :=
  (tentMoment : ℂ) * (X s + D s / (s + 1 / 2))

def rhs (S : Set Nat.Primes) (s : ℂ) : ℂ :=
  a S s * moment s - b s

end Scalar

section
namespace Scalar
local instance : IsGalois ℚ ℚ := Zeta.ratGal

lemma tone (s : ℂ) : one.tone s = Zeta.pitch ℚ (s+1/2) := by
  have h : diff one.coeff = fun q => (Zeta.von ℚ q : ℂ) := by
    ext q : 1
    rw [one.coeff_diff]
    simp [one, Zeta.von, Zeta.coeff_rat]
  change total (diff one.coeff) (s+1/2) = _
  rw [h]
  rfl

lemma X_diff : Differentiable ℂ X :=
  (Zeta.xi_entire ℚ).comp (differentiable_id.add_const _)

lemma D_diff : Differentiable ℂ D :=
  X_diff.mul (differentiable_id.sub_const _)

variable {s : ℂ}

lemma xiQ_diff : Differentiable ℂ (OAI.NumberTheory.RankCircuits.Zeta.xi ℚ) := Zeta.xi_entire ℚ

lemma g_shift_diff (hs : 0 ≤ s.re) : DifferentiableAt ℂ g (s+1/2) := by
  have hpos : 0 < (s+1/2).re := by simp; linarith
  have hd : DifferentiableOn ℂ (Zeta.regular ℚ) {z | 0 < z.re} :=
    fun z hz => (Zeta.regular_jet ℚ hz).hd.differentiableAt.differentiableWithinAt
  have ha := hd.analyticOnNhd (half_open 0) (s+1/2) hpos
  exact (ha.deriv.div ha (Zeta.regular_jet ℚ hpos).nz).differentiableAt

lemma numerator_rule (F G H : ℂ → ℂ) (hF : DifferentiableAt ℂ F s)
    (hG : DifferentiableAt ℂ G (s+1/2)) (hH : DifferentiableAt ℂ H (s+1/2)) :
    DifferentiableAt ℂ (fun t => (F t * G (t+1/2) - H (t+1/2)) * (t-1/2) + F t) s :=
  (((hF.mul (hG.comp s (differentiableAt_id.add_const _))).sub
    (hH.comp s (differentiableAt_id.add_const _))).mul
    (differentiableAt_id.sub_const _)).add hF

lemma num_diff (hs : 0 ≤ s.re) : DifferentiableAt ℂ num s :=
  numerator_rule X g (deriv (OAI.NumberTheory.RankCircuits.Zeta.xi ℚ)) (X_diff s) (g_shift_diff hs) (xiQ_diff.deriv _)

lemma den_tone (hs : 1/2 < s.re) : D s * one.tone s = num s := by
  have h : 1 < (s+1/2).re := by simp; linarith
  have hn : s-1/2 ≠ 0 := by
    rw [sub_ne_zero]
    intro he; rw [he] at hs; norm_num at hs
  rw [tone, D, num, X, g]
  change OAI.NumberTheory.RankCircuits.Zeta.xi ℚ (s+1/2) * (s-1/2) * Zeta.pitch ℚ (s+1/2) =
    (OAI.NumberTheory.RankCircuits.Zeta.xi ℚ (s+1/2) * (deriv (Zeta.regular ℚ) (s+1/2) / Zeta.regular ℚ (s+1/2)) -
     deriv (OAI.NumberTheory.RankCircuits.Zeta.xi ℚ) (s+1/2)) * (s-1/2) + OAI.NumberTheory.RankCircuits.Zeta.xi ℚ (s+1/2)
  have hr := Zeta.regular_jet ℚ (lt_trans zero_lt_one h)
  rw [hr.hd.deriv, mul_div_cancel_left₀ _ hr.nz, (Zeta.xi_jet ℚ h).hd.deriv,
    Zeta.formGrad, show s+1/2-1 = s-1/2 by ring]
  linear_combination OAI.NumberTheory.RankCircuits.Zeta.xi ℚ (s+1/2) * div_mul_cancel₀ (1:ℂ) hn

variable {S : Set Nat.Primes}

lemma a_diff (hS : Sᶜ.Finite) (hs : 0 ≤ s.re) : DifferentiableAt ℂ (a S) s :=
  (num_diff hs).sub ((D_diff s).mul (one.hi_tone_diff S hS hs))

lemma b_diff (hs : 0 ≤ s.re) : DifferentiableAt ℂ b s := by
  have hn : s+1/2 ≠ 0 := by
    intro e
    have : 0 < (s+1/2).re := by simp; linarith
    rw [e] at this; exact lt_irrefl _ this
  exact (differentiableAt_const _).mul ((X_diff s).add
    ((D_diff s).div (differentiableAt_id.add_const _) hn))

end Scalar
end

/- The truncated Dirichlet series is the window transform's prime sum. -/

section
lemma lo_eq_psum (S : Set Nat.Primes) (s : ℂ) :
    (Scalar.one.lo S).tone s = LapZAux.psum S s := by
  change (∑' q : PP, term (diff (Scalar.one.lo S).coeff) (s+1/2) q) = _
  rw [← inc_inj.tsum_eq]
  · refine tsum_congr (fun i => ?_)
    rw [term, Table.coeff_diff]
    have hm : (Scalar.one.lo S).a (inc i) = if i.1 ∈ S then 1 else 0 := by
      simp [Table.lo, indicator, inc_small, Scalar.one, show (inc i).p = i.1 from rfl]
    rw [hm]
    change ((if i.1 ∈ S then 1 else 0 : ℝ) : ℂ) * (logp i.1 : ℂ) *
      Complex.exp (-(s+1/2) * (shift i : ℂ)) = _
    by_cases hi : i.1 ∈ S
    · rw [if_pos hi, if_pos hi]
      change ((1 : ℝ) : ℂ) * (logp i.1 : ℂ) * _ =
        ((logp i.1 * Real.exp (-shift i / 2) : ℝ) : ℂ) * Complex.exp (-s * (shift i : ℂ))
      push_cast
      rw [one_mul, mul_assoc, ← Complex.exp_add]
      congr 2
      ring
    · simp [hi]
  · intro q hq
    apply inc_exists
    by_contra hn
    exact hq (by rw [term, Table.coeff_diff]; simp [Table.lo, indicator, hn, not_le.mp hn])

lemma moment_eq_Tc {s : ℂ} (hs : s ≠ 0) : moment s = LapZAux.Tc s := by
  have eq (z : ℂ) (hz : z ≠ 0) : boxC z = (Complex.exp (z*width) - 1) / z := by
    simp [boxC, integral_exp_mul_complex hz]
  rw [moment, eq s hs, eq (-s) (neg_ne_zero.mpr hs), LapZAux.Tc]
  change _ = (Complex.exp (s * (width : ℂ)) - 1) * (1 - Complex.exp (-s * (width : ℂ))) / s ^ 2
  ring
end

/- Clear the denominator on the half-plane of absolute convergence. -/

section
namespace Scalar

lemma cleared_right (S : Set Nat.Primes) {s : ℂ} (hs : 1/2 < s.re) :
    D s * xlap (Z S) s = rhs S s := by
  have hn : s-1/2 ≠ 0 := sub_ne_zero.mpr fun e => by rw [e] at hs; norm_num at hs
  have h0 : s ≠ 0 := fun e => by rw [e] at hs; norm_num at hs
  have ht : xlap (Z S) s = moment s * (one.lo S).tone s -
      (tentMoment : ℂ) * (1 / (s - 1 / 2) + 1 / (s + 1 / 2)) := by
    rw [moment_eq_Tc h0, lo_eq_psum]
    exact LapZAux.Z_transform S s hs
  have hd : a S s = D s * (one.lo S).tone s := by
    rw [a, ← den_tone hs, ← one.tone_split S hs, mul_add, add_sub_cancel_right]
  have he : D s * (1 / (s - 1/2)) = X s := by
    rw [mul_one_div, D, mul_div_cancel_right₀ _ hn]
  rw [rhs, hd, ht, b]
  linear_combination -(tentMoment : ℂ) * he

end Scalar
end

/- Extend the identity on the connected right half-plane. -/

section
lemma xlap_diff {S : Set Nat.Primes} (hz : polyBound (Z S)) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (xlap (Z S)) s := by
  obtain ⟨C,n,_,h⟩ := hz
  exact (LapZAux.lapC_differentiableOn _ (LapZAux.Z_measurable S) C n h).differentiableAt
    (LapZAux.halfplane_open.mem_nhds hs)

lemma moment_diff {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ moment s := by
  have h : s ≠ 0 := fun e => by simp [e] at hs
  exact (LapZAux.Tc_differentiableAt s h).congr_of_eventuallyEq
    ((eventually_ne_nhds h).mono fun _ h' => moment_eq_Tc h')

namespace Scalar

variable {S : Set Nat.Primes} {s : ℂ}

lemma cleared (hS : Sᶜ.Finite) (hz : polyBound (Z S)) (hs : 0 < s.re) :
    D s * xlap (Z S) s = rhs S s := by
  let U := {z : ℂ | 0 < z.re}
  have hl : DifferentiableOn ℂ (fun z => D z * xlap (Z S) z) U :=
    fun z h => ((D_diff z).mul (xlap_diff hz h)).differentiableWithinAt
  have hr : DifferentiableOn ℂ (rhs S) U :=
    fun z h => (((a_diff hS (le_of_lt h)).mul (moment_diff h)).sub (b_diff (le_of_lt h))).differentiableWithinAt

  refine (hl.analyticOnNhd (half_open 0)).eqOn_of_preconnected_of_eventuallyEq
    (hr.analyticOnNhd (half_open 0)) (half_conn 0) (by simp [U] : (1:ℂ) ∈ U) ?_ hs
  filter_upwards [(half_open (1/2)).eventually_mem (by norm_num)] with z h
  exact cleared_right S h

end Scalar

end

end Conjectures.Bsd.SpineP677
end
end

section
/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
OAI/NumberTheory/BSD/RADCOM/C09/Energy/Zeta.lean. -/

noncomputable section

open Filter Set
open scoped Topology

namespace Conjectures.Bsd.SpineP677.Scalar

open OAI.NumberTheory.HeckeWeil.E1
open Conjectures.Bsd.SeedTests.Window

local instance : IsGalois ℚ ℚ := Zeta.ratGal

lemma at_real (x : ℝ) : X x ≠ 0 := by
  simpa [X] using Zeta.no_real_zero (x+1/2)

lemma entire : Entire X := ⟨X_diff, _, at_real 0⟩

lemma even (s : ℂ) : X (-s) = X s := by
  rw [X, show -s+1/2 = 1-(s+1/2) by ring, OAI.NumberTheory.RankCircuits.Zeta.xi_symm]
  rfl

lemma growth : SmallGrowth X := by
  obtain ⟨C,hC,h⟩ := Zeta.growth ℚ
  intro ε he
  have ht : Tendsto (fun j : ℕ => C * ((j+1 : ℝ)/2^j)) atTop (𝓝 0) := by
    have hp := fun k => tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ) < 2)
    simpa [add_div] using ((hp 1).add (hp 0)).const_mul C

  obtain ⟨n,hn⟩ := eventually_atTop.1 (ht.eventually (ge_mem_nhds he))
  refine ⟨ε * ((2:ℝ)^n)^2, fun z => ?_⟩
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near
    (show 1 ≤ max ((2:ℝ)^n) ‖z‖ from (one_le_pow₀ (by norm_num)).trans (le_max_left ..))
    (by norm_num : (1:ℝ) < 2)
  have hjn : n ≤ j := Nat.lt_succ_iff.mp ((pow_lt_pow_iff_right₀ (by norm_num)).mp
    ((le_max_left ..).trans_lt hj'))
  have hz : ‖z+1/2‖ ≤ 4*(2:ℝ)^j := by
    rw [pow_succ] at hj'
    refine (norm_add_le ..).trans ?_
    norm_num
    linarith [one_le_pow₀ (n := j) (by norm_num : (1:ℝ) ≤ 2),
      le_max_right ((2:ℝ)^n) ‖z‖]
  refine (h j _ hz).trans (Real.exp_le_exp.mpr ?_)
  have hjc : C * ((j+1 : ℝ)/2^j) ≤ ε := hn j hjn
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at hjc
  calc
    _ ≤ ε * (2^j)^2 := by
      rw [Zeta.bill, ← mul_assoc, sq, ← mul_assoc ε]
      gcongr
    _ ≤ _ := by
      rw [← mul_add]
      gcongr
      rcases le_max_iff.mp hj with hj|hj
      · exact le_add_of_le_of_nonneg (by gcongr) (sq_nonneg _)
      · exact le_add_of_nonneg_of_le (sq_nonneg _) (by gcongr)


/-! ## Excluding zeros via cleared derivative identity -/

def U (z : ℂ) := (z-1/2) * moment z

def V (z : ℂ) : ℂ :=
  ((g (z+1/2) * (z-1/2) + 1) - (z-1/2)*(one.hi univ).tone z) * moment z -
  tentMoment * (1 + (z-1/2)/(z+1/2)) -
  (z-1/2)*xlap (Conjectures.Bsd.SeedTests.Window.Z univ) z

lemma identity (hp : OAI.NumberTheory.RankCircuits.PNT.Effective) {z : ℂ} (hz : 0 < z.re) :
    deriv X z * U z = X z * V z := by
  have h := cleared (S := univ) (by simp) (EffectiveKernel.z_poly hp univ (by simp)) hz
  unfold rhs a b num D at h
  rw [show deriv X z = deriv (OAI.NumberTheory.RankCircuits.Zeta.xi ℚ) (z+1/2) from deriv_comp_add_const _ _ _, U, V]
  linear_combination h

lemma g_diff {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ g z := by
  have hall : DifferentiableOn ℂ (Zeta.regular ℚ) {s | 0 < s.re} :=
    fun _ hs => (Zeta.regular_jet ℚ hs).hd.differentiableAt.differentiableWithinAt
  have ha := hall.analyticOnNhd (OAI.NumberTheory.RankCircuits.DirSeries.half_open _) z hz
  exact (ha.deriv.div ha (Zeta.regular_jet ℚ hz).nz).differentiableAt

lemma U_analytic : AnalyticOnNhd ℂ U {s | 0 < s.re} := by
  refine DifferentiableOn.analyticOnNhd ?_ (OAI.NumberTheory.RankCircuits.DirSeries.half_open _)
  intro z hz
  exact ((differentiableAt_id.sub_const _).mul
    (moment_regular hz).2).differentiableWithinAt

lemma V_analytic (hp : OAI.NumberTheory.RankCircuits.PNT.Effective) : AnalyticOnNhd ℂ V {s | 0 < s.re} := by
  refine DifferentiableOn.analyticOnNhd ?_ (OAI.NumberTheory.RankCircuits.DirSeries.half_open _)
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  change 0 < z.re at hz
  have hg : 0 < (z+1/2).re := by simp; linarith
  have hg' : DifferentiableAt ℂ (fun s => g (s+1/2)) z :=
    (g_diff hg).comp z (differentiableAt_id.add_const _)
  have hn : z+1/2 ≠ 0 := fun e => by rw [e] at hg; simp at hg
  have hm := (moment_regular hz).2
  have ht := one.hi_tone_diff univ (by simp) hz.le
  have hl := xlap_diff (EffectiveKernel.z_poly hp univ (by simp)) hz
  unfold V
  fun_prop (disch := assumption)

lemma right (hp : OAI.NumberTheory.RankCircuits.PNT.Effective) {z : ℂ} (hz : 0 < z.re) : X z ≠ 0 := by
  by_cases h : z = 1/2
  · rw [h]; simpa using at_real (1/2)
  have hu : U z ≠ 0 := mul_ne_zero (sub_ne_zero.mpr h) (moment_regular hz).1
  have eq : deriv X * U =ᶠ[𝓝 z] X * V := by
    filter_upwards [(OAI.NumberTheory.RankCircuits.DirSeries.half_open 0).mem_nhds hz] with s hs
    exact identity hp hs
  intro he
  have hX := entire.ana z trivial
  have hd : analyticOrderAt (deriv X) z + 1 = analyticOrderAt X z := by
    simpa [he] using hX.analyticOrderAt_deriv_add_one
  have ho := analyticOrderAt_congr eq
  rw [analyticOrderAt_mul hX.deriv (U_analytic z hz),
    analyticOrderAt_mul hX (V_analytic hp z hz),
    (U_analytic z hz).analyticOrderAt_eq_zero.mpr hu, add_zero] at ho
  have hle : analyticOrderAt X z ≤ analyticOrderAt (deriv X) z := by
    rw [ho]; exact le_self_add
  have hle' : analyticOrderAt X z + 1 ≤ analyticOrderAt X z :=
    (add_le_add_left hle 1).trans_eq hd
  rw [← ENat.natCast_toNat (entire.finite_ord z)] at hle'
  exact (Nat.not_succ_le_self _ (by exact_mod_cast hle' :
    (analyticOrderAt X z).toNat + 1 ≤ (analyticOrderAt X z).toNat))


lemma spectral (hp : OAI.NumberTheory.RankCircuits.PNT.Effective) : Spectral X 0 where
  diff := X_diff
  symmetry := ⟨1, one_ne_zero, fun z => by rw [even,one_mul]⟩
  zeros z hz := by
    rcases lt_trichotomy z.re 0 with h|h|h
    · exact (right hp (show 0 < (-z).re by simpa) ((even z).trans hz)).elim
    · exact h
    · exact (right hp h hz).elim
  growth := growth
  center := by
    have : X 0 ≠ 0 := by simpa using at_real 0
    rw [analyticOrderNatAt, (entire.ana 0 trivial).analyticOrderAt_eq_zero.mpr this]
    rfl

lemma completion (hp : OAI.NumberTheory.RankCircuits.PNT.Effective) : Completion one 1 0 := by
  refine ⟨X, OAI.NumberTheory.RankCircuits.Zeta.C ℚ, 1/2, 2, spectral hp, by norm_num, Or.inr rfl, fun s hs => ?_⟩
  have hz : 1 < ((s:ℂ)+1/2).re := by simp; linarith [hs.gt_one]
  have hd : logDeriv X s = Zeta.formGrad ℚ (s+1/2) := by
    unfold X
    rw [← (Zeta.xi_jet ℚ hz).logDeriv_eq, logDeriv_apply, logDeriv_apply,
      deriv_comp_add_const]
  rw [tone, hd, Zeta.formGrad, Zeta.d_rat, OAI.NumberTheory.RankCircuits.Zeta.k_rat, arch, poles,
    show (s:ℂ)+1/2-1 = s-1/2 by ring]
  have inv (x : ℝ) : (1/(x:ℂ)).re = 1/x := by rw [← Complex.ofReal_one, ← Complex.ofReal_div]; rfl
  have h₁ := inv (s+1/2)
  have h₂ := inv (s-1/2)
  push_cast at h₁ h₂
  simp only [Complex.add_re, Complex.sub_re, h₁, h₂]
  simp
  ring

theorem bound (hp : OAI.NumberTheory.RankCircuits.PNT.Effective) (S : Set Nat.Primes) (h : Sᶜ.Finite) :
    Coarse (fun x => ramps S (fun _ _ => 1) x -
      4 * (Real.exp (x/2) + Real.exp (-x/2))) := by
  have ha : Agrees one (fun _ _ => 1) := Eventually.of_forall fun _ _ _ => rfl
  simpa only [one_mul, Nat.cast_zero, zero_mul, zero_div, add_zero, Conjectures.Bsd.SpineP677.polar] using
    coarse_ramps (completion hp) ha h

end Conjectures.Bsd.SpineP677.Scalar
end
end

namespace Conjectures.Bsd.SpineP677
open OAI.NumberTheory.RankCircuits

/-- Only the elliptic component is left after the scalar estimate. -/
def TraceTask : Prop :=
  ∀ (E : SeedEC.Curve) (a : ℕ), HasOrder E a →
    ∀ (S : Set Nat.Primes), Sᶜ.Finite →
      Coarse (fun x => ramps S (pairTrace (tr E)) x + a * x^2 / 2)

/-- Entry for a future arithmetic proof. The public task itself has no RH parameter. -/
theorem traceOfEllipticRH
    (rh : ∀ E : WeierstrassCurve ℚ, E.IsElliptic → HW.EllipticRH E) : TraceTask :=
  fun _ _ h => Elliptic.bound_of_ellipticRH LT.modularity rh h

end Conjectures.Bsd.SpineP677
