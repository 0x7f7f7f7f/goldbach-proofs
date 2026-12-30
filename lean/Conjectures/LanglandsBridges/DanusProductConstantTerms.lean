import Mathlib
open Finset MeasureTheory
set_option maxHeartbeats 1200000 in

theorem Conjectures.LanglandsBridges.DanusProductConstantTerms : (by
  classical
  exact
    ∀ (I : Type) [Fintype I] (G X : I → Type)
      [∀ i, Group (G i)] [∀ i, MeasurableSpace (X i)]
      (μ : ∀ i, MeasureTheory.Measure (X i)) [∀ i, MeasureTheory.SigmaFinite (μ i)]
      (u : ∀ i, X i → G i) (V : ∀ i, Submodule ℂ (G i → ℂ))
      (e : PiTensorProduct ℂ (fun i => ↥(V i)) →ₗ[ℂ] ((∀ i, G i) → ℂ)),
      (∀ (f : ∀ i, ↥(V i)) x, e (PiTensorProduct.tprod ℂ f) x = ∏ i, (f i).val (x i)) →
      (∀ i (f : ↥(V i)) g, MeasureTheory.Integrable (fun t => f.val (u i t * g)) (μ i)) →
      (∃ j, ∀ (f : ↥(V j)) g, (∫ t, f.val (u j t * g) ∂(μ j)) = 0) →
      ∀ h ∈ LinearMap.range e, ∀ g : ∀ i, G i,
        let F := fun t : ∀ i, X i => h (fun i => u i (t i) * g i)
        MeasureTheory.Integrable F (MeasureTheory.Measure.pi μ) ∧
        (∫ t, F t ∂(MeasureTheory.Measure.pi μ)) = 0) := by
  classical
  intro I _ G X _ _ μ _ u V e he hi hj h hh g
  obtain ⟨j,hj⟩ := hj
  obtain ⟨v,rfl⟩ := hh
  induction v using PiTensorProduct.induction_on with
  | smul_tprod c f =>
    let a := fun i t => (f i).val (u i t * g i)
    have ia : ∀ i, Integrable (a i) (μ i) := fun i => hi i (f i) (g i)
    simp only [map_smul,Pi.smul_apply,he,smul_eq_mul]
    refine ⟨(Integrable.fintype_prod_dep ia).const_mul c,?_⟩
    rw [integral_const_mul,integral_fintype_prod_eq_prod a,prod_eq_zero (mem_univ j) (hj (f j) (g j)),mul_zero]
  | add x y hx hy =>
    simp only [map_add,Pi.add_apply]
    exact ⟨hx.1.add hy.1,by rw [integral_add hx.1 hy.1,hx.2,hy.2,add_zero]⟩
