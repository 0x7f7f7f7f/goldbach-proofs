import Mathlib

theorem Conjectures.LanglandsBridges.V211Part3CommonEtaleSlice : (by
  classical
  exact
    ∀ (k V I : Type) [Field k] [Infinite k] [Finite I]
      [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (r : ℕ) (L : I → Submodule k V),
      (∀ i, Module.finrank k (L i) = r) →
      ∃ f : V →ₗ[k] (Fin r → k),
        ∀ i, Function.Bijective (f.comp (L i).subtype)) := by
  classical
  intro k V I _ _ _ _ _ _ r L hl
  have aux (n : ℕ) (W : I → Submodule k V) (hw : ∀ i, Module.finrank k (W i) = n) :
      ∃ f : V →ₗ[k] (Fin n → k), ∀ i, ∀ v ∈ W i, f v = 0 → v = 0 := by
    induction n generalizing W with
    | zero =>
      refine ⟨0,fun i v hv _ => ?_⟩
      rw [Submodule.finrank_eq_zero.mp (hw i)] at hv
      exact hv
    | succ n ih =>
      have hn (i : I) : ∃ v : W i, v.val ≠ 0 := by
        have h : Nontrivial (W i) := (Module.finrank_pos_iff (R:=k)).mp (by rw [hw];omega)
        obtain ⟨v,hv⟩ := exists_ne (0 : W i)
        exact ⟨v,fun he => hv (Subtype.ext he)⟩
      choose v hv using hn
      obtain ⟨l,hl'⟩ := Module.exists_dual_forall_apply_ne_zero (K:=k) (fun i => (v i).val) hv
      let p (i : I) := l.comp (W i).subtype
      let M (i : I) := (p i).ker.map (W i).subtype
      have hM (i : I) : Module.finrank k (M i) = n := by
        have he : (p i).range = ⊤ := LinearMap.range_eq_top.mpr
          (LinearMap.surjective_of_ne_zero (fun h => hl' i (show p i (v i) = 0 by rw [h];rfl)))
        have ht := (p i).finrank_range_add_finrank_ker
        rw [hw,he,finrank_top,Module.finrank_self] at ht
        unfold M
        rw [Submodule.finrank_map_subtype_eq]
        omega
      obtain ⟨f,hf⟩ := ih M hM
      let g : V →ₗ[k] (Fin (n+1) → k) :=
        { toFun := fun x => Fin.cons (l x) (f x)
          map_add' := by intro a b;funext j;cases j using Fin.cases <;> simp
          map_smul' := by intro a b;funext j;cases j using Fin.cases <;> simp }
      refine ⟨g,fun i x hx hg => hf i x ?_ ?_⟩
      · have he : l x = 0 := by simpa [g] using congrFun hg 0
        exact ⟨⟨x,hx⟩,he,rfl⟩
      funext j
      simpa [g] using congrFun hg j.succ
  obtain ⟨f,hf⟩ := aux r L hl
  refine ⟨f,fun i => ?_⟩
  have hi : Function.Injective (f.comp (L i).subtype) := by
    rw [← LinearMap.ker_eq_bot]
    apply bot_unique
    exact fun x hx => (Submodule.mem_bot k).mpr (Subtype.ext (hf i x.val x.property hx))
  have hm : Module.finrank k (L i) = Module.finrank k (Fin r → k) := by simp [hl]
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hm).mp hi⟩
