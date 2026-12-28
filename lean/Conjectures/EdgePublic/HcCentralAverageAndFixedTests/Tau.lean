import Mathlib

noncomputable section
open Finset
open scoped Classical
open MeasureTheory
namespace Avg

theorem tau : ∀ (E Z G : Type) [NormedAddCommGroup E] [NormedAddCommGroup Z]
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
    let _T := fun l (f : E → ℂ) => ∫ x, f x*ρ l x ∂μ
    let T₀ := fun l (f : E → ℂ) => ∫ x, f x*τ l x ∂μ
    (∀ l, tsupport (τ l) ⊆ U ∧
      (∀ K : Set E, IsCompact K → MeasureTheory.Integrable (τ l) (μ.restrict K)) ∧
      (∀ (g : G) x, τ l (g • x)=τ l x) ∧
      (∀ f, test f → ∀ g : G, T₀ l (fun x => f (g • x))=T₀ l f) ∧
      (∀ f, test f → Disjoint (tsupport f) U → T₀ l f=0) ∧
      (∀ f h, test f → test h → ∀ c : ℂ,
        T₀ l (fun x => c*f x+h x)=c*T₀ l f+T₀ l h)) := by
  intro E Z G _ _ _ _ _ _ _ _ _ _ _ _ _ _ μ _ ν _ ι U A s t q z N
    V test w _ _ hU _ _ hg _ _ hw ρ hρ τ T T₀ l
  have hsup : tsupport (τ l) ⊆ U :=
    closure_minimal Set.support_indicator_subset hU.isClosed
  have hloc : ∀ K : Set E, IsCompact K → Integrable (τ l) (μ.restrict K) := by
    intro K hK
    have hc : Continuous (fun x => (w x : ℂ)⁻¹) :=
      (hw.1.comp (fun y => (y : ℂ)⁻¹)).continuous
    have hi : IntegrableOn (ρ l) K μ := (hρ l).1 K hK
    have hd : Integrable (fun y => ρ l y / (w y : ℂ)) (μ.restrict K) := by
      simp only [div_eq_mul_inv]
      exact hi.mul_continuousOn hc.continuousOn hK
    exact hd.indicator hU.isClosed.measurableSet
  have hact : ∀ (g : G) x, τ l (g • x) = τ l x := by
    intro g x
    have hr : ρ l (g • x) = ρ l x := by simpa using (hρ l).2.2 g x 0
    have hz : w (g • x) = w x := by simpa using hw.2.1 g x 0
    by_cases hx : x ∈ U
    · simp only [τ, Set.indicator_of_mem hx, Set.indicator_of_mem ((hg g).2.2 x |>.mp hx),
        hr, hz]
    · have hy : g • x ∉ U := mt ((hg g).2.2 x).mpr hx
      simp only [τ, Set.indicator_of_notMem hx, Set.indicator_of_notMem hy]
  have hi : ∀ f, test f → Integrable (fun x => f x * τ l x) μ := by
    intro f hf
    apply (integrableOn_iff_integrable_of_support_subset
      ((Function.support_mul_subset_left f (τ l)).trans (subset_tsupport f))).mp
    exact IntegrableOn.continuousOn_mul hf.1.continuous.continuousOn
      (hloc _ hf.2) hf.2
  refine ⟨hsup, hloc, hact, ?_, ?_, ?_⟩
  · intro f _ g
    have he : MeasurableEmbedding (fun x : E => g • x) :=
      (Homeomorph.smul g : E ≃ₜ E).measurableEmbedding
    simpa only [T₀, hact] using
      (hg g).1.integral_comp he (fun y => f y * τ l y)
  · intro f _ hd
    have hz : (fun x => f x * τ l x) = fun _ => (0 : ℂ) := by
      funext x
      by_cases hx : x ∈ tsupport f
      · have hy : x ∉ tsupport (τ l) := fun h => Set.disjoint_left.mp hd hx (hsup h)
        rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
    unfold T₀
    rw [hz, integral_zero]
  · intro f h hf hh c
    unfold T₀
    simp only [add_mul, mul_assoc]
    rw [integral_add ((hi f hf).const_mul c) (hi h hh), integral_const_mul]

end Avg
