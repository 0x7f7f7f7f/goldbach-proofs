import Mathlib

theorem Conjectures.LanglandsBridges.DanusTensorFunctionRealization : (by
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
  intro I _ X V
  classical
  let m : (∀ i, ↥(V i)) →ₘₗ[ℂ] ((∀ i, X i) → ℂ) :=
    { toFun := fun f x => ∏ i, (f i).val (x i)
      map_update_add' := fun f i a b => by
        ext x
        simp only [Pi.add_apply]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ (fun j => ((Function.update f i a) j).val (x j)) (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ (fun j => ((Function.update f i b) j).val (x j)) (Finset.mem_univ i)]
        have h1 : ∀ c, ∏ j ∈ Finset.univ.erase i, ((Function.update f i c) j).val (x j) =
            ∏ j ∈ Finset.univ.erase i, (f j).val (x j) := fun c =>
          Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        simp only [h1, Function.update_self, Submodule.coe_add, Pi.add_apply, add_mul]
      map_update_smul' := fun f i t a => by
        ext x
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ (fun j => ((Function.update f i a) j).val (x j)) (Finset.mem_univ i)]
        have h1 : ∀ c, ∏ j ∈ Finset.univ.erase i, ((Function.update f i c) j).val (x j) =
            ∏ j ∈ Finset.univ.erase i, (f j).val (x j) := fun c =>
          Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        simp only [h1, Function.update_self, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply] }
  let e := PiTensorProduct.lift m
  have he : ∀ f x, e (PiTensorProduct.tprod ℂ f) x = ∏ i, (f i).val (x i) := fun f x => by
    simp only [e, PiTensorProduct.lift.tprod]; rfl
  refine ⟨e, he, ?_, fun f => ⟨fun h i hi => h ?_, fun h h0 => ?_⟩⟩
  · rw [LinearMap.range_eq_map, ← PiTensorProduct.span_tprod_eq_top, Submodule.map_span]
    congr 1
    ext h
    constructor
    · rintro ⟨_, ⟨f, rfl⟩, rfl⟩; exact ⟨f, funext (he f)⟩
    · rintro ⟨f, rfl⟩; exact ⟨_, ⟨f, rfl⟩, funext (he f)⟩
  · ext x; rw [he]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  · have : ∀ i, ∃ x, (f i).val x ≠ 0 := fun i => by
      by_contra hn; push Not at hn; exact h i (Subtype.ext (funext hn))
    choose x hx using this
    have := congrFun h0 x
    rw [he] at this
    exact Finset.prod_ne_zero_iff.2 (fun i _ => hx i) this
