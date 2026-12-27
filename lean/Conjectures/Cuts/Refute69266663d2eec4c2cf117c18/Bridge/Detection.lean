import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Random.Moving
import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Dual.Result
import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Ratios.Result
import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Ratios.Detector
import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Resonance.Result
import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Leak.Project
import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Bridge.Tails

/- The constants in the detector are independent of the shell. The threshold
in the height variable can depend on both the shell and the bandwidth. -/

open MeasureTheory Filter
noncomputable section
namespace Annulus.Bridge

lemma long_continuous (f W : ℝ → ℝ) (h T : ℝ) :
    Continuous (longWave f W h T) := by
  have := e_cont
  unfold longWave; fun_prop

theorem long_fourth (f W : ℝ → ℝ) (hf : Test f) (hw : Window W) :
    ∃ D : ℝ, 0 < D ∧ ∀ h : ℝ, 0 < h → h ≤ 0.001 →
      ∀ᶠ T : ℝ in atTop, (∫ t in Jmid T, ‖longWave f W h T t‖^4) ≤ D*h^2*T := by
  obtain ⟨K,hk,hK⟩ := duality f W hf hw
  obtain ⟨A,ha,hA⟩ := Random.moving_bound euler_bound f W hf hw
  refine ⟨8*(K^4*A+1),by positivity,?_⟩
  intro h hh hh'
  filter_upwards [hK h hh hh',hA h hh hh',eventually_gt_atTop 1] with T h₁ h₂ ht
  let X (t : ℝ) := ‖shortWave f W h T t (off T t)‖^4
  have hI : IntegrableOn X (Jmid T) := Random.off_int (Random.Local.of_window hw) f hh ht
  have hc : IntegrableOn (fun _ : ℝ => (h^2)^4) (Jmid T) :=
    continuous_const.integrableOn_Icc
  have hJ : IntegrableOn (fun t => ‖longWave f W h T t‖^4) (Jmid T) :=
    ((long_continuous f W h T).norm.pow 4).integrableOn_Icc
  calc
    _ ≤ ∫ t in Jmid T, 8*(K^4*X t+(h^2)^4) := by
      refine setIntegral_mono_on hJ (((hI.const_mul _).add hc).const_mul _)
        measurableSet_Icc ?_
      intro t htm
      refine (pow_le_pow_left₀ (norm_nonneg _) (h₁ t htm) 4).trans ?_
      exact Random.four_add.trans_eq (by rw [mul_pow])
    _ ≤ _ := by
      rw [integral_const_mul,integral_add (f := fun t => K^4*X t) (hI.const_mul (K^4)) hc,integral_const_mul,
        setIntegral_const,Resonance.vol_mid (by linarith),smul_eq_mul]
      have hh₄ := pow_le_of_le_one (sq_nonneg h) (by nlinarith : h^2 ≤ 1)
        (show (4:ℕ) ≠ 0 by decide)
      have h₃ : (T/3)*(h^2)^4 ≤ h^2*T := by
        nlinarith [mul_le_mul_of_nonneg_left hh₄ (show 0 ≤ T by linarith),
          mul_nonneg (sq_nonneg h) (show 0 ≤ T by linarith)]
      change (∫ t in Jmid T, X t) ≤ _ at h₂
      linarith only [mul_le_mul_of_nonneg_left h₂ (pow_nonneg hk.le 4),h₃]

lemma witnesses : (∃ f, Test f) ∧ ∃ W, Window W := by
  let f : ContDiffBump (0:ℝ) := ⟨0.001,0.004,by norm_num,by norm_num⟩
  let W : ContDiffBump (0.5:ℝ) := ⟨0.00002,0.00008,by norm_num,by norm_num⟩
  constructor
  · refine ⟨f,f.contDiff,?_,f.one_of_mem_closedBall ?_⟩
    · rw [f.support_eq,Real.ball_eq_Ioo]
      apply Set.Ioo_subset_Icc_self.trans
      exact Set.Icc_subset_Icc (by norm_num [f]) (by norm_num [f])
    · norm_num [Metric.mem_closedBall,f]
  · refine ⟨W,W.contDiff,?_,W.nonneg',W.one_of_mem_closedBall ?_⟩
    · rw [W.support_eq,Real.ball_eq_Ioo]
      apply Set.Ioo_subset_Icc_self.trans
      exact Set.Icc_subset_Icc (by norm_num [W]) (by norm_num [W])
    · norm_num [Metric.mem_closedBall,W]

lemma test_mult {M : ℝ → ℝ} {m : ℕ} (hs : Spectral m M) (P : Probe) (j : ℕ) :
    let V := fun z => M z * P.w j z
    Continuous V ∧ Function.support V ⊆ subband ∧
      (∀ z, |V z| ≤ 100*P.cost+1) ∧ (∀ z ∈ innerBand, V z ≤ -0.01) := by
  have hp := P.cost_pos
  refine ⟨hs.1.mul (P.continuous_w j),?_,?_,?_⟩
  · exact fun z hz => P.supp j (show P.w j z ≠ 0 from
      fun he => hz (by simp [he]))
  · intro z
    by_cases he : P.w j z = 0
    · simp only [he,mul_zero,abs_zero]; positivity
    have h := hs.2.2.1 z (P.supp j he)
    have hb : |M z| ≤ 100 := abs_le.mpr ⟨h.1,by linarith [h.2]⟩
    rw [abs_mul]
    exact (mul_le_mul hb (P.bound j z) (abs_nonneg _) (by norm_num)).trans (by linarith)
  · intro z hz
    have hl : innerBand ⊆ subband := Set.Icc_subset_Icc (by norm_num) (by norm_num)
    have ht := (hs.2.2.1 z (hl hz)).2
    nlinarith [P.lower j z hz]

theorem detected (rh : RiemannHypothesis) (P : Probe) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j : ℕ in atTop, ∀ m : ℕ, ∀ M : ℝ → ℝ, Spectral m M →
      ∀ᶠ T : ℝ in atTop, ∀ G : Finset ℝ, Complete T G →
        ¬ Rare (Jmid T) (δ*T) ((2:ℝ)^(35*j+6*j))
          (output P j T (width j)⁻¹ (pulseSum G m (width j)⁻¹ T)) := by
  obtain ⟨⟨f,hf⟩,W,hw⟩ := witnesses
  obtain ⟨D,hd,hD⟩ := long_fourth f W hf hw
  obtain ⟨c,A,hc,ha,hr⟩ := resonance rh f W hf hw (100*P.cost+1)
    (by linarith [P.cost_pos])
  obtain ⟨δ,hδ,hdet⟩ := detector c A D hc ha hd
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hdet,small_width (show 0 < (0.001:ℝ) by norm_num)] with j hj hu
  intro m M hs
  have hh : 0 < (width j)⁻¹ := by unfold width; positivity
  obtain ⟨hv,hvs,hvb,hvn⟩ := test_mult hs P j
  let V := fun z => M z * P.w j z
  filter_upwards [hr _ hh hu V hv hvs hvb hvn,hD _ hh hu,eventually_gt_atTop 1] with T hr' hd' ht
  intro G hg
  rw [funext (projected hs G ht hh P j)]
  obtain ⟨hz,hl⟩ := hr' G hg
  exact hj T (by linarith) _ _ (Resonance.z_cont hh hv hvs G T)
    (long_continuous f W _ T) hz hd' hl

end Annulus.Bridge
