import Mathlib

set_option maxHeartbeats 1000000 in

theorem TensorAux.result1 : (by
  classical
  exact
    ∀ (I : Type) [Fintype I] (X : I → Type)
      (V : ∀ i, Submodule ℂ (X i → ℂ)),
      ∃ e : PiTensorProduct ℂ (fun i => ↥(V i)) →ₗ[ℂ] ((∀ i, X i) → ℂ),
        (∀ (f : ∀ i, ↥(V i)) x,
          e (PiTensorProduct.tprod ℂ f) x = ∏ i, (f i).val (x i)) ∧
        LinearMap.range e = Submodule.span ℂ
          {h | ∃ f : ∀ i, ↥(V i), h = fun x : ∀ i, X i => ∏ i, (f i).val (x i)} ∧
        ∀ (f : ∀ i, ↥(V i)),
          (e (PiTensorProduct.tprod ℂ f) ≠ 0 ↔ ∀ i, f i ≠ 0)) := by
  classical
  intro I _ X V
  let F (x : ∀ i, X i) := (MultilinearMap.mkPiAlgebra ℂ I ℂ).compLinearMap
    (fun i => (LinearMap.proj (x i) : (X i → ℂ) →ₗ[ℂ] ℂ).comp (V i).subtype)
  let e := PiTensorProduct.lift (MultilinearMap.pi F)
  have ev (f : ∀ i, ↥(V i)) (x : ∀ i, X i) :
      e (PiTensorProduct.tprod ℂ f) x = ∏ i, (f i).val (x i) := by
    unfold e
    rw [PiTensorProduct.lift.tprod]
    rfl
  refine ⟨e,ev,le_antisymm ?_ ?_,?_⟩
  · rintro _ ⟨z,rfl⟩
    induction z using PiTensorProduct.induction_on with
    | smul_tprod r f =>
      rw [map_smul]
      exact Submodule.smul_mem _ r (Submodule.subset_span ⟨f,funext (ev f)⟩)
    | add x y hx hy => rw [map_add];exact Submodule.add_mem _ hx hy
  · apply Submodule.span_le.mpr
    rintro _ ⟨f,rfl⟩
    exact ⟨_,funext (ev f)⟩
  intro f
  constructor
  · intro h i hi
    apply h
    funext x
    rw [ev]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi];rfl)
  intro h z
  have a (i : I) : ∃ x, (f i).val x ≠ 0 := by
    by_contra! b
    exact h i (Subtype.ext (funext b))
  choose x hx using a
  have hh := ev f x
  rw [z] at hh
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => hx i) hh.symm

set_option maxHeartbeats 1000000 in

theorem TensorAux.result3 : (by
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
  intro I _ G X _ _ μ _ u V e he int zero h hh g
  obtain ⟨j,hj⟩ := zero
  obtain ⟨z,rfl⟩ := hh
  dsimp only
  induction z using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    simp only [map_smul,Pi.smul_apply,he]
    have a := MeasureTheory.Integrable.fintype_prod_dep (f := fun i t => (f i).val (u i t * g i))
      (μ := μ) (fun i => int i (f i) (g i))
    refine ⟨a.smul r,?_⟩
    rw [MeasureTheory.integral_smul,MeasureTheory.integral_fintype_prod_eq_prod
      (fun i t => (f i).val (u i t * g i)),Finset.prod_eq_zero (Finset.mem_univ j) (hj _ _),smul_zero]
  | add a b ha hb =>
    simp only [map_add,Pi.add_apply]
    exact ⟨ha.1.add hb.1,by rw [MeasureTheory.integral_add ha.1 hb.1,ha.2,hb.2,add_zero]⟩

set_option maxHeartbeats 1000000 in

theorem Conjectures.LanglandsBridges.DanusProductCuspWitness : (by
  classical
  exact
    ∀ (I P : Type) [Fintype I] (G : I → Type) [∀ i, Group (G i)]
      (X : P → I → Type) [∀ p i, MeasurableSpace (X p i)]
      (μ : ∀ p i, MeasureTheory.Measure (X p i)) [∀ p i, MeasureTheory.SigmaFinite (μ p i)]
      (u : ∀ p i, X p i → G i) (V : ∀ i, Submodule ℂ (G i → ℂ))
      (K : ∀ i, Subgroup (G i)) (f : ∀ i, ↥(V i)),
      (∀ i, f i ≠ 0) →
      (∀ i x, ∀ k ∈ K i, (f i).val (x*k) = (f i).val x) →
      (∀ p i (a : ↥(V i)) g, MeasureTheory.Integrable (fun t => a.val (u p i t * g)) (μ p i)) →
      (∀ p, ∃ j, ∀ (a : ↥(V j)) g, (∫ t, a.val (u p j t * g) ∂(μ p j)) = 0) →
      ∃ e : PiTensorProduct ℂ (fun i => ↥(V i)) →ₗ[ℂ] ((∀ i, G i) → ℂ),
        let H := e (PiTensorProduct.tprod ℂ f)
        H ≠ 0 ∧ (∀ x, H x = ∏ i, (f i).val (x i)) ∧
        (∀ x k : ∀ i, G i, (∀ i, k i ∈ K i) → H (x*k) = H x) ∧
        ∀ p, ∀ h ∈ LinearMap.range e, ∀ g : ∀ i, G i,
          let F := fun t : ∀ i, X p i => h (fun i => u p i (t i) * g i)
          MeasureTheory.Integrable F (MeasureTheory.Measure.pi (μ p)) ∧
          (∫ t, F t ∂(MeasureTheory.Measure.pi (μ p))) = 0) := by
  classical
  intro I P _ G _ X _ μ _ u V K f nz fixed integ vanish
  obtain ⟨e,ev,_,ok⟩ := TensorAux.result1 I G V
  refine ⟨e,(ok f).mpr nz,ev f,?_,?_⟩
  · intro x k hk
    rw [ev,ev]
    exact Finset.prod_congr rfl (fun i _ => fixed i _ _ (hk i))
  intro p
  exact TensorAux.result3 I G (X p) (μ p) (u p) V e ev (integ p) (vanish p)
