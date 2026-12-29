import Conjectures.TriangleLogSaving.Zk04.Defs
import Conjectures.Goldbach.ZetaZeroCountExplicit

noncomputable section
open MeasureTheory Filter ZE
open scoped Real Topology
namespace Causal

/- Reflection uses Goldbach.ZetaZeroCountExplicit and its Xi comparison.
   Short log estimates adapt our ZK01.Window proof (allezgavin). -/
open Conjectures.Goldbach.ZetaZeroCountExplicitAux.TernaryGoldbach
open Explicit RSBounds.BacklundCountIdentity Finset

private def flip (s : ℂ) := if s.re ≤ 1/2 then s else 1-s

private lemma reflection {s : ℂ} (hs : zero s) :
    zero (flip s) ∧ |(flip s).im| = |s.im| ∧ (flip s).re ≤ 1/2 ∧ ord (flip s) = ord s := by
  unfold flip
  split_ifs with h
  · exact ⟨hs,rfl,h,rfl⟩
  have ha := (xiF_eq_zero_iff hs.1 hs.2.1).mpr hs.2.2
  have hb : xiF (1-s) = 0 := by rw [xiF_one_sub,ha]
  have r : (1-s).re = 1-s.re := by simp
  have i : (1-s).im = -s.im := by simp
  have hr : 0 < (1-s).re := by linarith [hs.2.1]
  have hl : (1-s).re < 1 := by linarith [hs.1]
  refine ⟨⟨hr,hl,(xiF_eq_zero_iff hr hl).mp hb⟩,by rw [i,abs_neg],by linarith,?_⟩
  have hd : HasDerivAt (fun t : ℂ => 1-t) (-1) s := by
    simpa using (hasDerivAt_id' s).const_sub (1:ℂ)
  have hc : AnalyticAt ℂ (fun t : ℂ => 1-t) s := by fun_prop
  have he := analyticOrderAt_comp_of_deriv_ne_zero (f := xiF) hc (by rw [hd.deriv]; norm_num)
  rw [show xiF ∘ (fun t : ℂ => 1-t) = xiF from funext xiF_one_sub] at he
  unfold ord analyticOrderNatAt
  rw [← analyticOrderAt_xi_eq_zeta hb,← analyticOrderAt_xi_eq_zeta ha,he]

private lemma inj_pos (Z : Finset ℂ) (hz : ∀ s ∈ Z, 0 < s.im) : Set.InjOn flip Z := by
  intro s hs t ht he
  have ha := hz s hs
  have hb := hz t ht
  unfold flip at he
  split_ifs at he with h h' h'
  · exact he
  · have := congrArg Complex.im he
    simp at this
    linarith
  · have := congrArg Complex.im he
    simp at this
    linarith
  · exact sub_right_inj.mp he

theorem lowerCount : ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℝ in atTop, ∃ S : Finset ℂ,
    (∀ s ∈ S, zero s ∧ T < |s.im| ∧ |s.im| ≤ 2*T ∧ s.re ≤ 1/2) ∧
    c*T*Real.log T ≤ ∑ s ∈ S, (ord s : ℝ) := by
  refine ⟨1/100, by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop (1000:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 100)] with T hT hl
  have htp : 0 < T := by linarith
  obtain ⟨A,hA,ha⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit T (by linarith)
  obtain ⟨B,hB,hb⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit (2*T) (by linarith)
  have hsub : A ⊆ B := by
    intro s hs
    obtain ⟨u,v,w,k,l⟩ := (hA s).mp hs
    exact (hB s).mpr ⟨u,v,w,by linarith,l⟩
  let Z := B \ A
  have hz (s : ℂ) (hs : s ∈ Z) : zero s ∧ T < s.im ∧ s.im ≤ 2*T := by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hs
    obtain ⟨u,v,w,k,l⟩ := (hB s).mp h₁
    exact ⟨⟨u,v,l⟩, lt_of_not_ge (fun p => h₂ ((hA s).mpr ⟨u,v,w,p,l⟩)),k⟩
  have hp (s : ℂ) (hs : s ∈ Z) : 0 < s.im := htp.trans (hz s hs).2.1
  refine ⟨Z.image flip,?_,?_⟩
  · intro a h
    obtain ⟨s,hs,rfl⟩ := mem_image.mp h
    obtain ⟨u,v,w,_⟩ := reflection (hz s hs).1
    rw [v,abs_of_pos (hp s hs)]
    exact ⟨u,(hz s hs).2.1,(hz s hs).2.2,w⟩
  rw [sum_image (inj_pos Z hp),sum_congr (s₂ := Z) (f := fun s => (ord (flip s):ℝ)) (g := fun s => (ord s:ℝ)) rfl
    (fun s hs => congrArg (fun a : ℕ => (a : ℝ)) (reflection (hz s hs).1).2.2.2)]
  unfold Z ord
  rw [sum_sdiff_eq_sub hsub]
  rw [Nat.cast_sum] at ha hb
  let c := 2*π*Real.exp 1
  have hc : 0 < c := by unfold c; positivity
  have hcp : Real.log c ≤ 24 := by
    have hpc : c ≤ 8 * Real.exp 1 := by
      unfold c
      gcongr
      linarith [Real.pi_lt_four]
    linarith [Real.log_le_sub_one_of_pos hc,Real.exp_one_lt_d9]
  have hll : Real.log T - 24 ≤ Real.log (T/c) := by
    rw [Real.log_div htp.ne' hc.ne']
    linarith
  have hm := Real.log_le_log (div_pos htp hc) (show T/c ≤ 2*T/c by gcongr; linarith)
  have hq : T/8 ≤ T/(2*π) := by gcongr; linarith [Real.pi_lt_four]
  have hv := mul_le_mul hq hll (by linarith) (by positivity)
  have hh := mul_le_mul_of_nonneg_left hm (show 0 ≤ T/(2*π) by positivity)
  have hlog : Real.log (2*T) ≤ Real.log T + 1 := by
    rw [Real.log_mul (by norm_num) htp.ne']
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  unfold c at hv hh
  rw [mul_div_assoc] at hb
  nlinarith [(abs_le.mp hb).1,(abs_le.mp ha).2,
    mul_le_mul_of_nonneg_left hl htp.le,
    mul_le_mul_of_nonneg_right hT (show 0 ≤ Real.log T by linarith)]

end Causal
