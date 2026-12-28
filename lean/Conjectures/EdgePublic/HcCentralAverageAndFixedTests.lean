import Conjectures.EdgePublic.HcCentralAverageAndFixedTests.Weight
import Conjectures.EdgePublic.HcCentralAverageAndFixedTests.Tau
import Conjectures.EdgePublic.HcCentralAverageAndFixedTests.Ball
import Conjectures.EdgePublic.HcCentralAverageAndFixedTests.Unfold
import Conjectures.EdgePublic.HcCentralAverageAndFixedTests.Growth
import Conjectures.EdgePublic.HcCentralAverageAndFixedTests.Estimate

theorem Conjectures.EdgePublic.HcCentralAverageAndFixedTests : (by
  classical
  exact (∀ (E Z G : Type) [NormedAddCommGroup E] [NormedAddCommGroup Z]
      [ProperSpace E] [ProperSpace Z] [IsUltrametricDist Z] [SecondCountableTopology E] [SecondCountableTopology Z]
      [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z] [BorelSpace Z]
      [Group G] [DistribMulAction G E] [ContinuousConstSMul G E]
      (μ : MeasureTheory.Measure E) [μ.IsAddHaarMeasure]
      (ν : MeasureTheory.Measure Z) [ν.IsAddHaarMeasure]
      (ι : Z →+ E) (U A : Set E) (s : ℕ → E ≃ₜ E) (t : ℕ → Z ≃ₜ Z)
      (q : ℝ) (z N : ℕ),
    let V := {x : E | ∃ a : Z, x-ι a ∈ U}
    let test := fun f : E → ℂ => IsLocallyConstant f ∧ HasCompactSupport f
    let w := fun x : E => ∫ a, U.indicator (fun _ => (1:ℝ)) (x-ι a) ∂ν
    1 < q → Continuous ι → IsClopen U → IsClopen A → A ⊆ V →
    (∀ g : G, MeasureTheory.MeasurePreserving (fun x : E => g • x) μ μ ∧
      (∀ a, g • ι a=ι a) ∧ (∀ x, x ∈ U ↔ g • x ∈ U)) →
    (∃ K ⊆ V, IsCompact K ∧ ∀ x ∈ V, ∃ (g : G) (a : Z), g • x+ι a ∈ K) →
    (∀ K : Set E, IsCompact K → ∃ B : Set Z, IsCompact B ∧ IsOpen B ∧
      ∀ x ∈ K, ∀ a, x-ι a ∈ U → a ∈ B) →
    (∀ j, Set.MapsTo (s j) U U ∧ (∀ x a, s j (x+ι a)=s j x+ι (t j a)) ∧
      ∀ h : Z → ℂ, IsLocallyConstant h → HasCompactSupport h →
        (∫ a, h (t j a) ∂ν)=((q:ℂ)^(z*j))*(∫ a, h a ∂ν)) →
    IsLocallyConstant w ∧ (∀ g : G, ∀ x a, w (g • x+ι a)=w x) ∧
    (∃ c C : ℝ, 0<c ∧ ∀ x ∈ V, c ≤ w x ∧ w x ≤ C) ∧
    ∀ (ρ : ℤ → E → ℂ),
    (∀ l, (∀ K : Set E, IsCompact K → MeasureTheory.Integrable (ρ l) (μ.restrict K)) ∧
      Function.support (ρ l) ⊆ A ∧
      ∀ (g : G) x a, ρ l (g • x+ι a)=ρ l x) →
    let τ := fun l x => U.indicator (fun y => ρ l y/(w y:ℂ)) x
    let T := fun l (f : E → ℂ) => ∫ x, f x*ρ l x ∂μ
    let T₀ := fun l (f : E → ℂ) => ∫ x, f x*τ l x ∂μ
    (∀ l, tsupport (τ l) ⊆ U ∧
      (∀ K : Set E, IsCompact K → MeasureTheory.Integrable (τ l) (μ.restrict K)) ∧
      (∀ (g : G) x, τ l (g • x)=τ l x) ∧
      (∀ f, test f → ∀ g : G, T₀ l (fun x => f (g • x))=T₀ l f) ∧
      (∀ f, test f → Disjoint (tsupport f) U → T₀ l f=0) ∧
      (∀ f h, test f → test h → ∀ c : ℂ,
        T₀ l (fun x => c*f x+h x)=c*T₀ l f+T₀ l h)) ∧
    ∀ f, test f → ∃ B : Set Z, IsCompact B ∧ IsOpen B ∧
      (∃ r : ℝ, 0 < r ∧ B=Metric.closedBall (0:Z) r) ∧
      (∀ j, ∀ x ∈ U, ∀ a, s j x+ι a ∈ tsupport f → a ∈ B) ∧
      let f' := fun x => ∫ a in B, f (x+ι a) ∂ν
      test f' ∧
      (∀ l j, T l (fun x => f (s j x))=(q:ℂ)^(z*j)*T₀ l (fun x => f' (s j x))) ∧
      ∀ (R : Type) [NormedAddCommGroup R] [NormedSpace ℂ R] [FiniteDimensional ℂ R]
        (S : R →ₗ[ℂ] R) (L : R →ₗ[ℂ] ℂ) (v : ℤ → R)
        (I : Type) (probe : I → E → ℂ) (P : I → R →ₗ[ℂ] ℂ)
        (J : Type) [Fintype J] (e : J → R) (σ : Equiv.Perm J) (a : J → ℂ) (d : ℕ),
      (∀ l j, L ((S^j) (v l))=T₀ l (fun x => f' (s j x))) →
      (∀ i, test (probe i) ∧ ∀ l, P i (v l)=T₀ l (probe i)) →
      (∀ x, (∀ i, P i x=0) → x=0) →
      LinearMap.range (S^d) ≤ Submodule.span ℂ (Set.range e) →
      (∀ i, S (e i)=a i • e (σ i) ∧ ‖a i‖ ≤ q^N) →
      ∃ (D : Finset I) (K : Set E) (C : ℝ), IsCompact K ∧ 0 < C ∧
        (∀ i ∈ D, tsupport (probe i) ⊆ K) ∧
        (∀ x, (∀ i ∈ D, P i x=0) → x=0) ∧
        (∀ l j, ‖T₀ l (fun x => f' (s j x))‖ ≤
          C*q^(N*j)*∑ i ∈ D, ‖T₀ l (probe i)‖) ∧
        ∀ (H : ℤ → Set E), (∀ l, MeasurableSet (H l) ∧ H l ⊆ A ∧
          ρ l=(H l).indicator (fun _ => (1:ℂ))) →
          ∀ l j, ‖T₀ l (fun x => f' (s j x))‖ ≤ C*q^(N*j)*(μ (K ∩ H l)).toReal)) := by
  classical
  intro E Z G _ _ _ _ _ _ _ _ _ _ _ _ _ _ μ _ ν _ ι U A s t q z N V test w hq hi hu ha hav hg hk hb ht
  have hw := Avg.weight E Z G μ ν ι U A s t q z N hq hi hu ha hav hg hk hb
  refine ⟨hw.1,hw.2.1,hw.2.2,?_⟩
  intro ρ hρ τ T T₀
  have hτ := Avg.tau E Z G μ ν ι U A s t q z N hq hi hu ha hav hg hk hb hw ρ hρ
  have unfoldT := Avg.unfolding E Z G μ ν ι U A s t q z N hq hi hu ha hav hg hk hb hw ρ hρ
    (fun l => (hτ l).2.1)
  refine ⟨hτ,?_⟩
  intro f hf
  obtain ⟨B,hB,ho,hr,hcont,hf',hm⟩ := Avg.ball E Z G μ ν ι U A s t q z N hi hb ht ρ
    (fun l => (hτ l).1) unfoldT f hf
  refine ⟨B,hB,ho,hr,hcont,?_⟩
  intro f'
  refine ⟨hf',hm,?_⟩
  intro R _ _ _ S L v I probe P J _ e σ a d hL hP sep hsp he
  obtain ⟨D,C,hc,hsep,hgr⟩ := Avg.growth q N hq R S L v I P J e σ a d sep hsp he
  obtain ⟨K,Y,hK,hy,hsub,hest⟩ := Avg.estimate μ U w hw.1 I probe (fun i => (hP i).1) D
  have hq' : 0 < q := one_pos.trans hq
  have main (l : ℤ) (j : ℕ) : ‖T₀ l (fun x => f' (s j x))‖ ≤
      C*q^(N*j)*∑ i ∈ D, ‖T₀ l (probe i)‖ := by
    rw [← hL]
    apply (hgr l j).trans
    apply le_of_eq
    congr 1
    exact Finset.sum_congr rfl fun i _ => congrArg norm ((hP i).2 l)
  refine ⟨D,K,C*(1+Y),hK,by positivity,hsub,hsep,?_,?_⟩
  · intro l j
    apply (main l j).trans
    gcongr
    exact le_mul_of_one_le_right hc.le (by linarith)
  · intro H hH l j
    apply (main l j).trans
    have hh : (∑ i ∈ D, ‖T₀ l (probe i)‖) ≤ Y*(μ (K ∩ H l)).toReal := by
      dsimp only [T₀,τ]
      rw [(hH l).2.2]
      exact hest _ (hH l).1
    apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ C*q^(N*j))).trans
    rw [show C*q^(N*j)*(Y*(μ (K ∩ H l)).toReal) =
      C*Y*q^(N*j)*(μ (K ∩ H l)).toReal by ring]
    gcongr
    exact le_add_of_nonneg_left zero_le_one
