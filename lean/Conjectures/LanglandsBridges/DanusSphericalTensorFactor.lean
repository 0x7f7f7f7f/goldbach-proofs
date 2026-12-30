import Mathlib

theorem Conjectures.LanglandsBridges.DanusSphericalTensorFactor : (by
  classical
  exact
    ∀ (k V : Type) [Field k] [AddCommGroup V] [Module k V]
      (A B : Subalgebra k (Module.End k V)) (p : Module.End k V) (v : V),
      v ≠ 0 → p v = v → p ∈ A →
      (∀ a ∈ A, ∀ b ∈ B, Commute a b) →
      (∀ x : V, x ≠ 0 →
        Submodule.span k {y | ∃ a ∈ A, ∃ b ∈ B, a (b x) = y} = ⊤) →
      (∀ a ∈ A, ∃ c : k, p (a v) = c • v) →
      let U := Submodule.span k {x | ∃ a ∈ A, a v = x}
      let W := Submodule.span k {x | ∃ b ∈ B, b v = x}
      (∀ x ∈ U, x ≠ 0 → ∃ a ∈ A, a x = v) ∧
      (∀ x ∈ U, p x = x → ∃ c : k, x = c • v) ∧
      ∃ E : TensorProduct k (↥U) (↥W) ≃ₗ[k] V,
        ∀ (a : ↥A) (b : ↥B) (x : ↥U) (y : ↥W),
          x.val = a.val v → y.val = b.val v →
          E (TensorProduct.tmul k x y) = a.val (b.val v)) := by
  classical
  intro k V _ _ _ A B p v hv hp hpA hc hcy hline U W
  have rep (C : Subalgebra k (Module.End k V)) :
      ∀ x ∈ Submodule.span k {x | ∃ a ∈ C, a v = x}, ∃ a : C, a.val v = x := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨a,ha,he⟩ := h
      exact ⟨⟨a,ha⟩,he⟩
    | zero => exact ⟨0,rfl⟩
    | add x y _ _ ix iy =>
      obtain ⟨a,ha⟩ := ix
      obtain ⟨b,hb⟩ := iy
      exact ⟨a+b,congrArg₂ (· + ·) ha hb⟩
    | smul r x _ ix =>
      obtain ⟨a,ha⟩ := ix
      exact ⟨r • a,congrArg (fun t => r • t) ha⟩
  have act (x : V) (hx : x ∈ U) (a : Module.End k V) (ha : a ∈ A) :
      ∃ c : k, p (a x) = c • v := by
    obtain ⟨b,rfl⟩ := rep A x hx
    exact hline (a * b.val) (A.mul_mem ha b.property)
  have back (x : V) (hx : x ∈ U) (hne : x ≠ 0) : ∃ a ∈ A, a x = v := by
    have h : ∃ a ∈ A, p (a x) ≠ 0 := by
      by_contra! hn
      have hh : Submodule.span k {y | ∃ a ∈ A, ∃ b ∈ B, a (b x) = y} ≤ LinearMap.ker p := by
        apply Submodule.span_le.mpr
        rintro y ⟨a,ha,b,hb,rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker]
        have c : p (a (b x)) = b (p (a x)) :=
          DFunLike.congr_fun (hc (p*a) (A.mul_mem hpA ha) b hb).eq x
        rw [c,hn a ha,map_zero]
      rw [hcy x hne] at hh
      exact hv (hp.symm.trans (LinearMap.mem_ker.mp (hh Submodule.mem_top)))
    obtain ⟨a,ha,hpax⟩ := h
    obtain ⟨c,e⟩ := act x hx a ha
    have hn : c ≠ 0 := by rintro rfl; simp [e] at hpax
    refine ⟨c⁻¹ • (p*a), A.smul_mem (A.mul_mem hpA ha) _,?_⟩
    change c⁻¹ • p (a x) = v
    rw [e,inv_smul_smul₀ hn]
  refine ⟨back,?_,?_⟩
  · intro x hx he
    obtain ⟨a,rfl⟩ := rep A x hx
    rw [← he]
    exact hline _ a.property
  choose f hf using (fun x : U => rep A x.val x.property)
  have eval (x : U) (y : W) (b : B) (hb : b.val v = y.val) :
      (f x).val y.val = b.val x.val := by
    rw [← hb]
    exact (DFunLike.congr_fun (hc _ (f x).property _ b.property).eq v).trans
      (congrArg b.val (hf x))
  let L : U →ₗ[k] W →ₗ[k] V :=
    { toFun := fun x => (f x).val.comp W.subtype
      map_add' := by
        intro x x'
        apply LinearMap.ext
        intro y
        obtain ⟨b,hb⟩ := rep B y.val y.property
        change (f (x+x')).val y.val = (f x).val y.val + (f x').val y.val
        rw [eval _ y b hb,eval _ y b hb,eval _ y b hb,Submodule.coe_add,map_add]
      map_smul' := by
        intro c x
        apply LinearMap.ext
        intro y
        obtain ⟨b,hb⟩ := rep B y.val y.property
        change (f (c • x)).val y.val = c • (f x).val y.val
        rw [eval _ y b hb,eval _ y b hb,Submodule.coe_smul_of_tower,map_smul] }
  let T : TensorProduct k U W →ₗ[k] V := TensorProduct.lift L
  have formula (x : U) (y : W) (b : B) (hb : b.val v = y.val) :
      T (TensorProduct.tmul k x y) = b.val x.val := by
    unfold T
    rw [TensorProduct.lift.tmul]
    exact eval x y b hb
  have form (a : A) (b : B) (x : U) (y : W) (hx : x.val = a.val v) (hy : y.val = b.val v) :
      T (TensorProduct.tmul k x y) = a.val (b.val v) := by
    rw [formula x y b hy.symm,hx]
    exact DFunLike.congr_fun (hc _ a.property _ b.property).eq.symm v
  have onto : Function.Surjective T := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← hcy v hv]
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,b,hb,rfl⟩
    let x : U := ⟨a v,Submodule.subset_span ⟨a,ha,rfl⟩⟩
    let y : W := ⟨b v,Submodule.subset_span ⟨b,hb,rfl⟩⟩
    exact ⟨_,form ⟨a,ha⟩ ⟨b,hb⟩ x y rfl rfl⟩
  suffices inj : Function.Injective T from ⟨LinearEquiv.ofBijective T ⟨inj,onto⟩,form⟩
  apply (injective_iff_map_eq_zero T).mpr
  intro t ht
  let e := Module.Free.chooseBasis k W
  let E : TensorProduct k U W ≃ₗ[k] _ := TensorProduct.equivFinsuppOfBasisRight e
  let q := E t
  have eq : t = ∑ i ∈ q.support, TensorProduct.tmul k (q i) (e i) := by
    exact (E.symm_apply_apply t).symm.trans (TensorProduct.equivFinsuppOfBasisRight_symm_apply e q)
  rw [eq,map_sum] at ht
  rw [eq]
  apply Finset.sum_eq_zero
  intro j hj
  by_contra hn
  have hx : (q j).val ≠ 0 := by
    intro hh
    have h0 : q j = 0 := Subtype.ext hh
    simp [h0] at hn
  obtain ⟨a,ha,ea⟩ := back _ (q j).property hx
  choose c hcoeff using (fun i => act _ (q i).property a ha)
  have hz : ∑ i ∈ q.support, c i • e i = 0 := by
    apply W.subtype_injective
    rw [map_sum,map_zero]
    have ee := congrArg (fun x => p (a x)) ht
    rw [map_sum,map_sum,map_zero,map_zero] at ee
    refine Eq.trans (Finset.sum_congr rfl ?_) ee
    intro i _
    obtain ⟨b,hb⟩ := rep B (e i).val (e i).property
    rw [formula _ _ b hb]
    change c i • (e i).val = p (a (b.val (q i).val))
    have cm : p (a (b.val (q i).val)) = b.val (p (a (q i).val)) :=
      DFunLike.congr_fun (hc (p*a) (A.mul_mem hpA ha) _ b.property).eq _
    rw [cm,hcoeff,map_smul,hb]
  have z := (linearIndependent_iff'.mp e.linearIndependent) q.support c hz j hj
  have he := hcoeff j
  rw [z,zero_smul,ea,hp] at he
  exact hv he
