import Mathlib

theorem Conjectures.LanglandsBridges.DanusLowPositionAnnihilator : (by
  classical
  exact
    ∀ (k V U W I : Type) [Field k] [Fintype I] [DecidableEq I]
      [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U]
      [AddCommGroup W] [Module k W]
      (a : U →ₗ[k] V) (b : W →ₗ[k] (I → V)),
      (∀ l : (I → V) →ₗ[k] k, l.comp b = 0 →
        ∀ i u, l (Pi.single i (a u)) = 0) →
      ∃ f : (I → U) →ₗ[k] W, ∀ x i, b (f x) i = a (x i)) := by
  classical
  intro k V U W I _ _ _ _ _ _ _ _ _ a b h
  set S : Submodule k (I → V) := LinearMap.range b with hS
  have memS : ∀ (i : I) (u : U), Pi.single i (a u) ∈ S := by
    intro i u
    rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff S]
    intro l hl
    have hlb : l.comp b = 0 := by
      ext w
      simpa using (Submodule.mem_dualAnnihilator l).1 hl (b w) ⟨w, rfl⟩
    exact h l hlb i u
  let L : (I → U) →ₗ[k] (I → V) :=
    { toFun := fun x i => a (x i)
      map_add' := by intro x y; ext i; simp
      map_smul' := by intro c x; ext i; simp }
  have hL : ∀ x, L x ∈ S := by
    intro x
    have hx : L x = ∑ i, Pi.single i (a (x i)) := by
      simpa [L] using (LinearMap.sum_single_apply (fun _ : I => V) (fun i => a (x i))).symm
    rw [hx]
    exact Submodule.sum_mem S (fun i _ => memS i (x i))
  let L' : (I → U) →ₗ[k] S := L.codRestrict S hL
  obtain ⟨g, hg⟩ := b.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict b)
  refine ⟨g.comp L', ?_⟩
  intro x i
  have h1 : b.rangeRestrict (g (L' x)) = L' x := LinearMap.congr_fun hg (L' x)
  have h2 : b (g (L' x)) = (L' x : I → V) := by
    simpa using congrArg Subtype.val h1
  simpa [L', L] using congrFun h2 i
