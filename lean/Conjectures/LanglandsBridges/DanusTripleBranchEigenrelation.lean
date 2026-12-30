import Mathlib

theorem Conjectures.LanglandsBridges.DanusTripleBranchEigenrelation : (by
  classical
  exact
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (B : Module.End ℂ V) (s : V) (τ : Module.Dual ℂ V) (U W : Submodule ℂ V)
      (b : ℂ),
      let S := Submodule.span ℂ {s}
      τ s = 27 → (∀ x ∈ U, τ x = 0) → (∀ x ∈ W, τ x = 0) →
      IsCompl S (U ⊔ W) → Disjoint U W →
      Module.finrank ℂ U = 650 → Module.finrank ℂ W = 78 →
      B s = (30:ℂ) • s → (∀ x ∈ U, B x = (3:ℂ) • x) →
      (∀ x ∈ W, B x = b • x) → LinearMap.trace ℂ V B = τ (B s) →
      b = -15 ∧ ∀ x : V, ∀ c : ℂ,
        (B x = c • s + (3:ℂ) • x ↔ x ∈ S ⊔ U ∧ c = τ x)) := by
  have trace_compl (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (B : Module.End ℂ V) (S U W : Submodule ℂ V) (s u w : ℂ)
      (h : IsCompl S (U ⊔ W)) (hd : Disjoint U W)
      (hs : ∀ x ∈ S, B x = s • x) (hu : ∀ x ∈ U, B x = u • x)
      (hw : ∀ x ∈ W, B x = w • x) :
      LinearMap.trace ℂ V B = s * Module.finrank ℂ S + u * Module.finrank ℂ U +
        w * Module.finrank ℂ W := by
    let e : (S × U × W) ≃ₗ[ℂ] V :=
      LinearEquiv.ofBijective (S.subtype.coprod (U.subtype.coprod W.subtype)) (by
        constructor
        · rw [← LinearMap.ker_eq_bot,
            LinearMap.ker_coprod_of_disjoint_range _ _ (by
              simpa only [LinearMap.range_coprod, Submodule.range_subtype] using h.disjoint),
            LinearMap.ker_coprod_of_disjoint_range _ _ (by
              simpa only [Submodule.range_subtype] using hd)]
          simp only [Submodule.ker_subtype, Submodule.prod_bot]
        · rw [← LinearMap.range_eq_top]
          simpa only [LinearMap.range_coprod, Submodule.range_subtype] using h.sup_eq_top)
    let D : Module.End ℂ (S × U × W) :=
      LinearMap.prodMap (s • LinearMap.id) (LinearMap.prodMap (u • LinearMap.id) (w • LinearMap.id))
    have hB : B = e.conj D := by
      apply LinearMap.ext
      intro x
      obtain ⟨⟨a, b, c⟩, rfl⟩ := e.surjective x
      rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]
      change B (a.val + (b.val + c.val)) = s • a.val + (u • b.val + w • c.val)
      rw [map_add, map_add, hs _ a.property, hu _ b.property, hw _ c.property]
    rw [hB, LinearMap.trace_conj']
    simp only [D, LinearMap.trace_prodMap', map_smul, LinearMap.trace_id, smul_eq_mul, add_assoc]
  classical
  intro V _ _ _ B s τ U W b S ht htu htw hcomp hd du dw hs hu hw htrace
  have hne : s ≠ 0 := by
    intro hz
    rw [hz, map_zero] at ht
    norm_num at ht
  have ds : Module.finrank ℂ S = 1 := finrank_span_singleton hne
  have hS : ∀ y ∈ S, B y = (30 : ℂ) • y := by
    intro y hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [map_smul, hs, smul_comm]
  have hb : b = -15 := by
    rw [trace_compl V B S U W 30 3 b hcomp hd hS hu hw,
      ds, du, dw, hs, map_smul, ht, smul_eq_mul] at htrace
    push_cast at htrace
    linear_combination (1 / 78 : ℂ) * htrace
  refine ⟨hb, ?_⟩
  subst b
  have hsu : ∀ y ∈ S ⊔ U, B y = τ y • s + (3 : ℂ) • y := by
    intro y hy
    obtain ⟨z, hz, u, huz, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [map_add, map_smul, hs, hu u huz, map_add, map_smul, ht, htu u huz, smul_eq_mul]
    module
  intro x c
  constructor
  · intro he
    have hx : x ∈ (S ⊔ U) ⊔ W := by
      rw [sup_assoc, hcomp.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨y, hy, w, hw', rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add, hsu y hy, hw w hw', smul_add] at he
    have hc : c = τ y := by
      have he' := congrArg τ he
      simp only [map_add, map_smul, ht, htw w hw', smul_eq_mul] at he'
      linear_combination (-1 / 27 : ℂ) * he'
    rw [hc, add_assoc] at he
    have hew : (-15 : ℂ) • w = (3 : ℂ) • w := add_left_cancel (add_left_cancel he)
    have hz : ((-15 : ℂ) - 3) • w = 0 := by rw [sub_smul, hew, sub_self]
    have hw0 : w = 0 := (smul_eq_zero.mp hz).resolve_left (by norm_num)
    simpa only [hw0, add_zero] using And.intro hy hc
  · rintro ⟨hx, rfl⟩
    exact hsu x hx
