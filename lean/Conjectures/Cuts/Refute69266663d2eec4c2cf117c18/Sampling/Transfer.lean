import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Basic
import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Sampling.Result
import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Small

/-! Transport the sampling inequality to a family of phase-corrected translates.
Extend a witness for the exceptional input set by zero. Its translates control
the number of bad samples. The weighted mass is estimated separately by Fubini. -/

open MeasureTheory Filter
open scoped Real

noncomputable section
namespace Annulus.Sampling

lemma shifted_norm (T h : ℝ) (X : ℝ → ℂ) (t s : ℝ) :
    ‖shiftedWave T h X t s‖ = ‖X (t + s / (h * Real.log T))‖ := by
  rw [shiftedWave, norm_mul, e_norm, one_mul]

def shiftedMass (T h : ℝ) (X : ℝ → ℂ) (t : ℝ) : ℝ :=
  ∫ s : ℝ, ‖shiftedWave T h X t s‖ / (1+s^2)

lemma shiftedMass_nonneg (T h : ℝ) (X : ℝ → ℂ) (t : ℝ) :
    0 ≤ shiftedMass T h X t :=
  integral_nonneg (fun s => by positivity)

/-- For fixed s, integration in t sees only a translation. -/
lemma shiftedMass_integral (T h : ℝ) {X : ℝ → ℂ} (hc : Continuous X) (hi : Integrable X) :
    Integrable (shiftedMass T h X) ∧
      (∫ t : ℝ, shiftedMass T h X t) = (∫ t : ℝ, ‖X t‖) * π := by
  let d := h * Real.log T
  let f (s t : ℝ) := ‖X (t + s/d)‖ / (1+s^2)
  have he : shiftedMass T h X = fun t : ℝ => ∫ s : ℝ, f s t := by
    funext t
    simp only [shiftedMass, shifted_norm, f, d]
  have hcont : Continuous (Function.uncurry f) := by
    have hden : Continuous (fun p : ℝ × ℝ => 1+p.1^2) := by fun_prop
    have hne : ∀ p : ℝ × ℝ, 1+p.1^2 ≠ 0 := fun _ => by positivity
    exact (hc.comp (continuous_snd.add (continuous_fst.div_const d))).norm.div hden hne
  have hsec (s : ℝ) :
      (∫ t : ℝ, f s t) = (∫ t : ℝ, ‖X t‖) * (1+s^2)⁻¹ := by
    unfold f
    rw [integral_div, integral_add_right_eq_self (fun t => ‖X t‖) (s/d), div_eq_mul_inv]
  have hprod : Integrable (Function.uncurry f) (volume.prod volume) := by
    refine (integrable_prod_iff hcont.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact Eventually.of_forall fun s =>
        (hi.norm.comp_add_right (s/d)).div_const (1+s^2)
    · have hn (s t : ℝ) : ‖Function.uncurry f (s,t)‖ = f s t :=
        Real.norm_of_nonneg (show 0 ≤ f s t from div_nonneg (norm_nonneg _) (by positivity))
      simp_rw [hn, hsec]
      exact integrable_inv_one_add_sq.const_mul _
  rw [he]
  refine ⟨hprod.integral_prod_right, ?_⟩
  rw [← integral_integral_swap hprod]
  simp_rw [hsec]
  rw [integral_const_mul, integral_univ_inv_one_add_sq]

lemma rare_extension {E : Set ℝ} {m scale : ℝ} {X : ℝ → ℂ}
    (hE : MeasurableSet E) (hx : Rare E m scale X) :
    ∃ r : ℝ → ℝ, Integrable r ∧ (∀ t, 0 ≤ r t) ∧
      (∀ t ∈ E, 1 < scale * ‖X t‖ → 1 ≤ r t) ∧ (∫ t : ℝ, r t) ≤ m := by
  obtain ⟨r, hr, hb, hi⟩ := hx
  refine ⟨E.indicator r, hr.integrable_indicator hE, fun t => ?_, fun t ht => ?_, ?_⟩
  · by_cases ht : t ∈ E
    · rw [Set.indicator_of_mem ht]
      exact (hb t ht).1
    · rw [Set.indicator_of_notMem ht]
  · rw [Set.indicator_of_mem ht]
    exact (hb t ht).2
  · rw [integral_indicator hE]
    exact hi

/-- For each fixed finite grid, T may be chosen after j. -/
lemma shifts_inside {h : ℝ} (hh : 0 < h) (s : Finset ℕ) (v : ℕ → ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ i ∈ s, ∀ t ∈ Jmid T,
      t + v i / (h * Real.log T) ∈ J T := by
  refine (eventually_all_finset s).mpr (fun i _ => ?_)
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1/h)),
    eventually_ge_atTop (12 * |v i|)] with T hlog hsize
  have hd : 1 ≤ h * Real.log T := (div_le_iff₀' hh).mp hlog
  have hu : |v i / (h * Real.log T)| ≤ |v i| := by
    rw [abs_div, abs_of_pos (zero_lt_one.trans_le hd)]
    exact div_le_self (abs_nonneg _) hd
  obtain ⟨hlo,hhi⟩ := abs_le.mp hu
  intro t ht
  obtain ⟨ht₁,ht₂⟩ := ht
  unfold J
  exact ⟨by linarith, by linarith⟩

def gridLoad (K j : ℕ) (a : ℕ → ℝ) (r : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∑ i ∈ Finset.range (K*j), r (t + a i)) / j

lemma gridLoad_nonneg (K j : ℕ) (a : ℕ → ℝ) {r : ℝ → ℝ} (hr : ∀ t, 0 ≤ r t) (t : ℝ) :
    0 ≤ gridLoad K j a r t :=
  div_nonneg (Finset.sum_nonneg (fun _ _ => hr _)) (by positivity)

lemma gridLoad_integral (K j : ℕ) (hj : 0 < j) (a : ℕ → ℝ)
    {r : ℝ → ℝ} (hr : Integrable r) :
    Integrable (gridLoad K j a r) ∧
      (∫ t : ℝ, gridLoad K j a r t) = K * (∫ t : ℝ, r t) := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hi : ∀ i ∈ Finset.range (K*j), Integrable (fun t => r (t + a i)) :=
    fun i _ => hr.comp_add_right _
  refine ⟨(integrable_finsetSum _ hi).div_const _, ?_⟩
  unfold gridLoad
  rw [integral_div, integral_finsetSum _ hi]
  simp_rw [integral_add_right_eq_self r]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul]
  field_simp

lemma gridLoad_card {K j : ℕ} (hj : 0 < j) (a : ℕ → ℝ)
    {r : ℝ → ℝ} (hr : ∀ t, 0 ≤ r t) (t : ℝ)
    (bad : ℕ → Prop) [DecidablePred bad]
    (hb : ∀ i ∈ Finset.range (K*j), bad i → 1 ≤ r (t + a i))
    (hq : gridLoad K j a r t ≤ 1) :
    ((Finset.range (K*j)).filter bad).card ≤ j := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  let s := Finset.range (K*j)
  have hsum : (∑ i ∈ s, r (t + a i)) ≤ (j : ℝ) := (div_le_one hj').mp hq
  have hcard : ((s.filter bad).card : ℝ) ≤ j := by
    calc
      _ = ∑ _i ∈ s.filter bad, (1:ℝ) := by simp
      _ ≤ ∑ i ∈ s.filter bad, r (t + a i) :=
        Finset.sum_le_sum fun i hi => hb i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
      _ ≤ ∑ i ∈ s, r (t + a i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => hr _)
      _ ≤ (j:ℝ) := hsum
  exact_mod_cast hcard

lemma cost_of_shifts {T h C : ℝ} {X : ℝ → ℂ} (hc : Continuous X) (hi : Integrable X)
    (hx : (∫ t : ℝ, ‖X t‖) ≤ C*T) {K j : ℕ} (hj : 0 < j) (a : ℕ → ℝ)
    {r : ℝ → ℝ} (hr : Integrable r) {η : ℝ} (hr' : (∫ t : ℝ, r t) ≤ η*T) :
    Integrable (fun t => gridLoad K j a r t + shiftedMass T h X t / 2^j) ∧
      (∫ t : ℝ, gridLoad K j a r t + shiftedMass T h X t / 2^j) ≤
        ((K:ℝ)*η + C*π / 2^j) * T := by
  obtain ⟨hg, heg⟩ := gridLoad_integral K j hj a hr
  obtain ⟨hm, hem⟩ := shiftedMass_integral T h hc hi
  refine ⟨hg.add (hm.div_const _), ?_⟩
  rw [integral_add hg (hm.div_const _), heg, integral_div, hem]
  calc
    _ ≤ (K:ℝ) * (η*T) + C*T*π / 2^j := by gcongr
    _ = _ := by ring

end Annulus.Sampling

namespace Annulus
open Sampling

set_option maxHeartbeats 1000000 in
theorem transfer :
    ∃ P : Probe, ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧
      ∀ C : ℝ, 0 < C → ∀ᶠ j : ℕ in Filter.atTop, ∀ᶠ T : ℝ in Filter.atTop,
      ∀ X : ℝ → ℂ, Continuous X → Integrable X → (∫ t : ℝ, ‖X t‖) ≤ C*T →
      (∀ t : ℝ, bandLimited (shiftedWave T (width j)⁻¹ X t)) →
      Rare (J T) (η*T) ((2:ℝ)^(50*j)) X →
      Rare (Jmid T) (δ*T) ((2:ℝ)^(35*j+6*j)) (output P j T (width j)⁻¹ X) := by
  obtain ⟨P,K,v,hK,hstable⟩ := stable_probe
  refine ⟨P, fun δ hδ => ?_⟩
  have hK' : (0 : ℝ) < K := by exact_mod_cast (show 0 < K from hK)
  let η := (δ/2) / K
  have hη : (K:ℝ)*η = δ/2 := mul_div_cancel₀ _ hK'.ne'
  refine ⟨η, by unfold η; positivity, fun C _ => ?_⟩
  have hcost : ∀ᶠ j : ℕ in atTop, C*π / 2^j ≤ δ/2 := by
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
      (eventually_ge_atTop (C*π / (δ/2)))] with j hj
    exact (div_le_iff₀ (by positivity)).mpr ((div_le_iff₀' (by positivity)).mp hj)
  filter_upwards [eventually_gt_atTop 0, hstable, hcost] with j hj hs hbudget
  let h := (width j)⁻¹
  have hh : 0 < h := by unfold h width; positivity
  filter_upwards [eventually_ge_atTop 0, shifts_inside hh (Finset.range (K*j)) (v j)]
    with T hT hinside
  intro X hc hi hx hb hr
  obtain ⟨r,hir,hnr,her,hbr⟩ := rare_extension (show MeasurableSet (J T) from measurableSet_Icc) hr
  let a (i : ℕ) := v j i / (h * Real.log T)
  let q (t : ℝ) := gridLoad K j a r t + shiftedMass T h X t / 2^j
  have hq (t : ℝ) : 0 ≤ q t := add_nonneg
    (gridLoad_nonneg K j a hnr t)
      (div_nonneg (shiftedMass_nonneg T h X t) (by positivity))
  obtain ⟨hiq, hcq⟩ := cost_of_shifts (K := K) (h := h) hc hi hx hj a hir hbr
  refine ⟨q, hiq.integrableOn, fun t ht => ⟨hq t, fun hlarge => ?_⟩, ?_⟩
  · by_contra hnot
    have hlt : q t < 1 := lt_of_not_ge hnot
    have hg : gridLoad K j a r t ≤ 1 :=
      (le_add_of_nonneg_right (div_nonneg (shiftedMass_nonneg T h X t)
        (by positivity : (0:ℝ) ≤ 2^j))).trans hlt.le
    have hm : shiftedMass T h X t ≤ 2^j :=
      (div_le_one (by positivity : (0:ℝ) < 2^j)).mp
        ((le_add_of_nonneg_left (gridLoad_nonneg K j a hnr t)).trans hlt.le)
    apply hlarge.not_ge
    refine hs (shiftedWave T h X t) (hb t) hm ?_
    refine gridLoad_card hj a hnr t _ (fun i hi hbad => ?_) hg
    apply her _ (hinside i hi t ht)
    rwa [shifted_norm] at hbad
  · have hsub : (∫ t in Jmid T, q t) ≤ ∫ t : ℝ, q t :=
      setIntegral_le_integral hiq (Eventually.of_forall hq)
    apply hsub.trans (hcq.trans ?_)
    exact mul_le_mul_of_nonneg_right (by rw [hη]; linarith) hT

end Annulus
