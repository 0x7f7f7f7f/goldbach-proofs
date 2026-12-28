import Mathlib

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace Avg

private theorem loc {E Z : Type} [NormedAddCommGroup E] [NormedAddCommGroup Z]
    [MeasurableSpace Z] [BorelSpace Z] (ν : Measure Z) (ι : Z →+ E) (hi : Continuous ι)
    (f : E → ℂ) (hf : IsLocallyConstant f) (B : Set Z) (hc : IsCompact B) :
    IsLocallyConstant fun x => ∫ a in B, f (x+ι a) ∂ν := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro x
  let T := {p : E × Z | f (p.1 + ι p.2) = f (x + ι p.2)}
  have ht : IsOpen T := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    have g := hf.comp_continuous (continuous_fst.add (hi.comp continuous_snd) :
      Continuous fun p : E × Z => p.1 + ι p.2)
    have h := hf.comp_continuous (continuous_const.add (hi.comp continuous_snd) :
      Continuous fun p : E × Z => x + ι p.2)
    filter_upwards [g.eventually_eq p,h.eventually_eq p] with y hy hz
    exact hy.trans (Eq.trans hp hz.symm)
  obtain ⟨U,V,hu,_,h₁,h₂,h₃⟩ := generalized_tube_lemma (isCompact_singleton (x:=x)) hc ht
    (by rintro ⟨y,z⟩ ⟨hy,_⟩; change y=x at hy; subst y; exact rfl)
  refine ⟨U,hu,h₁ (Set.mem_singleton _),?_⟩
  intro y hy
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=ν) hc.measurableSet] with z hz
  exact h₃ (a:=(y,z)) ⟨hy,h₂ hz⟩

theorem ball : ∀ (E Z G : Type) [NormedAddCommGroup E] [NormedAddCommGroup Z]
      [ProperSpace E] [ProperSpace Z] [IsUltrametricDist Z] [SecondCountableTopology E] [SecondCountableTopology Z]
      [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z] [BorelSpace Z]
      [Group G] [DistribMulAction G E] [ContinuousConstSMul G E]
      (μ : MeasureTheory.Measure E) [μ.IsAddHaarMeasure]
      (ν : MeasureTheory.Measure Z) [ν.IsAddHaarMeasure]
      (ι : Z →+ E) (U _A : Set E) (s : ℕ → E ≃ₜ E) (t : ℕ → Z ≃ₜ Z)
      (q : ℝ) (z _N : ℕ),
    let _V := {x : E | ∃ a : Z, x-ι a ∈ U}
    let test := fun f : E → ℂ => IsLocallyConstant f ∧ HasCompactSupport f
    let w := fun x : E => ∫ a, U.indicator (fun _ => (1:ℝ)) (x-ι a) ∂ν
    Continuous ι →
    (∀ K : Set E, IsCompact K → ∃ B : Set Z, IsCompact B ∧ IsOpen B ∧
      ∀ x ∈ K, ∀ a, x-ι a ∈ U → a ∈ B) →
    (∀ j, Set.MapsTo (s j) U U ∧ (∀ x a, s j (x+ι a)=s j x+ι (t j a)) ∧
      ∀ h : Z → ℂ, IsLocallyConstant h → HasCompactSupport h →
        (∫ a, h (t j a) ∂ν)=((q:ℂ)^(z*j))*(∫ a, h a ∂ν)) →
    ∀ (ρ : ℤ → E → ℂ),
    let τ := fun l x => U.indicator (fun y => ρ l y/(w y:ℂ)) x
    let T := fun l (f : E → ℂ) => ∫ x, f x*ρ l x ∂μ
    let T₀ := fun l (f : E → ℂ) => ∫ x, f x*τ l x ∂μ
    (∀ l, tsupport (τ l) ⊆ U) →
    (∀ l f, test f → T l f = T₀ l (fun x => ∫ a, f (x + ι a) ∂ν)) →
    ∀ f, test f → ∃ B : Set Z, IsCompact B ∧ IsOpen B ∧
      (∃ r : ℝ, 0 < r ∧ B=Metric.closedBall (0:Z) r) ∧
      (∀ j, ∀ x ∈ U, ∀ a, s j x+ι a ∈ tsupport f → a ∈ B) ∧
      let f' := fun x => ∫ a in B, f (x+ι a) ∂ν
      test f' ∧
      (∀ l j, T l (fun x => f (s j x))=(q:ℂ)^(z*j)*T₀ l (fun x => f' (s j x))) := by
  intro E Z G _ _ _ _ _ _ _ _ _ _ _ _ _ _ μ _ ν _ ι U A s t q z N V test w hi hb ht ρ τ T T₀ hτ hun f hf
  obtain ⟨W,hw,_,hW⟩ := hb (tsupport f) hf.2
  obtain ⟨R,hR⟩ := hw.isBounded.subset_closedBall 0
  let r := max 1 R
  have hr : 0 < r := lt_of_lt_of_le one_pos (le_max_left _ _)
  let B := Metric.closedBall (0:Z) r
  have hB : IsCompact B := isCompact_closedBall _ _
  have memB (j : ℕ) (x : E) (hx : x ∈ U) (a : Z) (h : s j x+ι a ∈ tsupport f) : a ∈ B :=
    Metric.closedBall_subset_closedBall (le_max_right 1 R)
      (hR (hW _ h a (by simpa using (ht j).1 hx)))
  refine ⟨B,hB,IsUltrametricDist.isOpen_closedBall _ hr.ne',⟨r,hr,rfl⟩,memB,?_⟩
  intro f'
  refine ⟨⟨loc ν ι hi f hf.1 B hB,?_⟩,?_⟩
  · let g : E × Z → E := fun p => p.1 - ι p.2
    have hK := (IsCompact.prod (show IsCompact (tsupport f) from hf.2) hB).image
      (show Continuous g from continuous_fst.sub (hi.comp continuous_snd))
    apply HasCompactSupport.intro hK
    intro x hx
    change (∫ a in B, f (x+ι a) ∂ν) = 0
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem (μ:=ν) hB.measurableSet] with a ha
    by_contra h
    exact hx ⟨(x+ι a,a), ⟨subset_tsupport f h,ha⟩,add_sub_cancel_right _ _⟩
  · intro l j
    rw [hun l (fun x => f (s j x)) ⟨hf.1.comp_continuous (s j).continuous,hf.2.comp_homeomorph (s j)⟩]
    dsimp only [T₀]
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ U
    · let h : Z → ℂ := fun a => f (s j x+ι a)
      have h₁ : IsLocallyConstant h := hf.1.comp_continuous (continuous_const.add hi)
      have h₂ (a : Z) (ha : a ∉ B) : h a = 0 := by
        by_contra hne
        exact ha (memB j x hx a (subset_tsupport f hne))
      have h₃ : HasCompactSupport h := HasCompactSupport.intro hB h₂
      have h₄ : (∫ a, f (s j (x+ι a)) ∂ν) = (q:ℂ)^(z*j)*f' (s j x) := by
        simp_rw [(ht j).2.1]
        exact ((ht j).2.2 h h₁ h₃).trans
          (congrArg ((q:ℂ)^(z*j) * ·) (setIntegral_eq_integral_of_forall_compl_eq_zero h₂).symm)
      simp only [h₄, mul_assoc]
    · have hzero : τ l x = 0 := by
        by_contra h
        exact hx (hτ l (subset_tsupport _ h))
      simp only [hzero,mul_zero]

end Avg
