import Mathlib

noncomputable section
open Finset
open scoped Classical
open MeasureTheory
namespace Avg

theorem unfolding : ∀ (E Z G : Type) [NormedAddCommGroup E] [NormedAddCommGroup Z]
      [ProperSpace E] [ProperSpace Z] [IsUltrametricDist Z] [SecondCountableTopology E] [SecondCountableTopology Z]
      [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z] [BorelSpace Z]
      [Group G] [DistribMulAction G E] [ContinuousConstSMul G E]
      (μ : MeasureTheory.Measure E) [μ.IsAddHaarMeasure]
      (ν : MeasureTheory.Measure Z) [ν.IsAddHaarMeasure]
      (ι : Z →+ E) (U A : Set E) (_s : ℕ → E ≃ₜ E) (_t : ℕ → Z ≃ₜ Z)
      (q : ℝ) (_z _N : ℕ),
    let V := {x : E | ∃ a : Z, x-ι a ∈ U}
    let test := fun f : E → ℂ => IsLocallyConstant f ∧ HasCompactSupport f
    let w := fun x : E => ∫ a, U.indicator (fun _ => (1:ℝ)) (x-ι a) ∂ν
    1 < q → Continuous ι → IsClopen U → IsClopen A → A ⊆ V →
    (∀ g : G, MeasureTheory.MeasurePreserving (fun x : E => g • x) μ μ ∧
      (∀ a, g • ι a=ι a) ∧ (∀ x, x ∈ U ↔ g • x ∈ U)) →
    (∃ K ⊆ V, IsCompact K ∧ ∀ x ∈ V, ∃ (g : G) (a : Z), g • x+ι a ∈ K) →
    (∀ K : Set E, IsCompact K → ∃ B : Set Z, IsCompact B ∧ IsOpen B ∧
      ∀ x ∈ K, ∀ a, x-ι a ∈ U → a ∈ B) →
    IsLocallyConstant w ∧ (∀ g : G, ∀ x a, w (g • x+ι a)=w x) ∧
    (∃ c C : ℝ, 0<c ∧ ∀ x ∈ V, c ≤ w x ∧ w x ≤ C) →
    ∀ (ρ : ℤ → E → ℂ),
    (∀ l, (∀ K : Set E, IsCompact K → MeasureTheory.Integrable (ρ l) (μ.restrict K)) ∧
      Function.support (ρ l) ⊆ A ∧
      ∀ (g : G) x a, ρ l (g • x+ι a)=ρ l x) →
    let τ := fun l x => U.indicator (fun y => ρ l y/(w y:ℂ)) x
    let T := fun l (f : E → ℂ) => ∫ x, f x*ρ l x ∂μ
    let T₀ := fun l (f : E → ℂ) => ∫ x, f x*τ l x ∂μ
    (∀ l, ∀ K : Set E, IsCompact K → MeasureTheory.Integrable (τ l) (μ.restrict K)) →
    ∀ l f, test f → T l f = T₀ l (fun x => ∫ a, f (x + ι a) ∂ν) := by
  intro E Z G _ _ _ _ _ _ _ _ _ _ _ _ _ _ μ _ ν _ ι U A s t q z N V test w _ hι _ _ hAV _ _ hB hw ρ hρ τ T T₀ hτ l f hf
  have hc : Continuous f := hf.1.continuous
  have hk : IsCompact (tsupport f) := hf.2
  obtain ⟨B, hb, _, hb'⟩ := hB _ hk
  let K := (fun p : E × Z => p.1 - ι p.2) '' (tsupport f ×ˢ B)
  have hK : IsCompact K :=
    (hk.prod hb).image (continuous_fst.sub (hι.comp continuous_snd))
  have ht : Integrable (K.indicator (τ l)) μ :=
    (integrable_indicator_iff hK.measurableSet).2 (hτ l K hK)
  have h1 : Integrable (B.indicator (fun _ => (1 : ℂ))) ν :=
    (integrable_indicator_iff hb.measurableSet).2 (integrableOn_const hb.measure_lt_top.ne)
  obtain ⟨C, hC⟩ := HasCompactSupport.exists_bound_of_continuous hf.2 hc
  let F := fun (a : Z) (x : E) => f (x + ι a) * τ l x
  have hF : Integrable (Function.uncurry F) (ν.prod μ) := by
    have hcf : Continuous (fun p : Z × E => f (p.2 + ι p.1)) :=
      hc.comp (continuous_snd.add (hι.comp continuous_fst))
    refine ((h1.mul_prod ht).bdd_mul hcf.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => hC (p.2 + ι p.1))).congr ?_
    apply Filter.Eventually.of_forall
    rintro ⟨a, x⟩
    change f (x + ι a) * (B.indicator (fun _ => (1 : ℂ)) a * K.indicator (τ l) x) =
      f (x + ι a) * τ l x
    by_cases hx : f (x + ι a) = 0
    · rw [hx, zero_mul, zero_mul]
    by_cases ht0 : τ l x = 0
    · simp [Set.indicator, ht0]
    have hu : x ∈ U := by
      by_contra hn
      exact ht0 (Set.indicator_of_notMem hn _)
    have hx' : x + ι a ∈ tsupport f := subset_tsupport f hx
    have ha := hb' _ hx' a (by simpa using hu)
    have hxK : x ∈ K := ⟨(x + ι a, a), ⟨hx', ha⟩, add_sub_cancel_right _ _⟩
    rw [Set.indicator_of_mem ha, Set.indicator_of_mem hxK, one_mul]
  have hmp : MeasurePreserving (fun p : Z × E => (p.1, p.2 - ι p.1)) (ν.prod μ) (ν.prod μ) :=
    (MeasurePreserving.id ν).skew_product (g := fun a x => x - ι a)
      (measurable_snd.sub (hι.measurable.comp measurable_fst))
      (Filter.Eventually.of_forall fun a => map_sub_right_eq_self μ (ι a))
  let D := fun (a : Z) (x : E) => f x * τ l (x - ι a)
  have hD : Integrable (Function.uncurry D) (ν.prod μ) := by
    refine (hmp.integrable_comp_of_integrable hF).congr ?_
    apply Filter.Eventually.of_forall
    rintro ⟨a, x⟩
    change f (x - ι a + ι a) * τ l (x - ι a) = f x * τ l (x - ι a)
    rw [sub_add_cancel]
  have hfiber (x : E) : (∫ a, τ l (x - ι a) ∂ν) = ρ l x := by
    have heq (a : Z) : τ l (x - ι a) =
        Complex.ofReal (U.indicator (fun _ => (1 : ℝ)) (x - ι a)) * (ρ l x / (w x : ℂ)) := by
      have hr : ρ l (x - ι a) = ρ l x := by
        simpa using ((hρ l).2.2 1 (x - ι a) a).symm
      have hs : w (x - ι a) = w x := by
        simpa using (hw.2.1 1 (x - ι a) a).symm
      by_cases h : x - ι a ∈ U <;> simp [τ, Set.indicator, h, hr, hs]
    simp_rw [heq]
    rw [integral_mul_const, integral_complex_ofReal]
    change (w x : ℂ) * (ρ l x / (w x : ℂ)) = ρ l x
    by_cases hr : ρ l x = 0
    · simp [hr]
    obtain ⟨c, _, hc0, hlow⟩ := hw.2.2
    have hwpos := hc0.trans_le (hlow x (hAV ((hρ l).2.1 hr))).1
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hwpos.ne')
  calc
    T l f = ∫ x, ∫ a, D a x ∂ν ∂μ := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x
      dsimp only [D]
      rw [integral_const_mul, hfiber]
    _ = ∫ a, ∫ x, D a x ∂μ ∂ν := (integral_integral_swap hD).symm
    _ = ∫ a, ∫ x, F a x ∂μ ∂ν := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro a
      simpa only [F, D, sub_add_cancel] using
        (integral_sub_right_eq_self (μ := μ) (F a) (ι a))
    _ = ∫ x, ∫ a, F a x ∂ν ∂μ := integral_integral_swap hF
    _ = T₀ l (fun x => ∫ a, f (x + ι a) ∂ν) := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x
      exact integral_mul_const (τ l x) (fun a => f (x + ι a))

end Avg
