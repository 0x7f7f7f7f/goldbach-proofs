import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Random.Time

open Filter MeasureTheory
noncomputable section
namespace Annulus.Random

lemma size_twelve {T : ℝ} (ht : 1 ≤ T) : (N T:ℝ)^12 ≤ Real.sqrt T := by
  have ht0 : 0 ≤ T := by linarith
  rw [Real.sqrt_eq_rpow]
  calc
    _ ≤ (T^(0.02 : ℝ))^12 := pow_le_pow_left₀ (by positivity)
          (Nat.floor_le (Real.rpow_nonneg ht0 _)) _
    _ = T^((0.02:ℝ)*(12:ℕ)) := by rw [Real.rpow_mul_natCast ht0]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le ht (by norm_num)

lemma large_parameters {h : ℝ} (hh : 0 < h) (D : ℝ) :
    ∀ᶠ T : ℝ in atTop,
      1 < T ∧ 1 ≤ h * Real.sqrt (Real.log T) ∧ 2*D^4 ≤ h^2 * Real.sqrt T := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop (1/h),
    Real.tendsto_sqrt_atTop.eventually_ge_atTop (2*D^4/h^2)] with T ht hs hd
  exact ⟨ht, (div_le_iff₀' hh).mp hs,(div_le_iff₀' (by positivity : 0<h^2)).mp hd⟩

def MomentInput : Prop :=
  ∃ (A : ℝ) (k : ℕ), 0 < A ∧ ∀ᶠ T : ℝ in atTop, RawBound T A k

theorem fixed_bound (he : MomentInput) (f W : ℝ → ℝ) (hf : Test f) (hw : Local W) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 0.001 →
      ∀ᶠ T : ℝ in atTop, ∀ a : ℝ, 0 ≤ a →
        (∫ t in Jmid T, ‖shortWave f W h T t a‖^4) ≤ C*h^2*T := by
  obtain ⟨A,k,ha,hA⟩ := he
  obtain ⟨C,hc,hC⟩ := sample_fourth hf hw k ha
  obtain ⟨D,hd,hD⟩ := weight_bdd f W hf hw
  refine ⟨C/3+1,by positivity,?_⟩
  intro h hh hh'
  filter_upwards [hA,large_parameters hh D] with T he hp
  obtain ⟨ht,hs,hl⟩ := hp
  have ht0 : 0 < T := by linarith
  intro a ha
  refine (short_comparison hD ht0 h a).trans ?_
  calc
    _ ≤ T/3 * (C*h^2) + (h^2*Real.sqrt T)*Real.sqrt T := add_le_add
      (mul_le_mul_of_nonneg_left (hC h hh hh' T ht hs he a ha) (by positivity))
        (mul_le_mul hl (size_twelve ht.le) (by positivity) (by positivity))
    _ = _ := by rw [mul_assoc (h^2),Real.mul_self_sqrt ht0.le]; ring

end Annulus.Random
