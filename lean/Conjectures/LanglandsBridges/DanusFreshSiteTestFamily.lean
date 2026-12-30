import Mathlib

theorem Conjectures.LanglandsBridges.DanusFreshSiteTestFamily : (by
  classical
  exact
    ∀ (k V X F : Type) [Field k] [AddCommGroup V] [Module k V]
      [FiniteDimensional k V] (test : X → F → Module.Dual k V),
      (∀ v : V, v ≠ 0 → Set.Infinite {x | ∃ f, test x f v ≠ 0}) →
      ∀ bad : Finset X, ∃ (x : Fin (Module.finrank k V) ↪ X)
        (f : Fin (Module.finrank k V) → F),
        (∀ i, x i ∉ bad) ∧ Function.Bijective (fun v : V => fun i => test (x i) (f i) v)) := by
  classical
  intro k V X F _ _ _ _ test h bad
  have aux (n : ℕ) (hn : n ≤ Module.finrank k V) :
      ∃ (x : Fin n ↪ X) (f : Fin n → F), (∀ i, x i ∉ bad) ∧
        Function.Surjective (fun v : V => fun i => test (x i) (f i) v) := by
    induction n with
    | zero =>
      exact ⟨⟨Fin.elim0, fun i => Fin.elim0 i⟩, Fin.elim0, fun i => Fin.elim0 i,
        fun y => ⟨0, funext (fun i => Fin.elim0 i)⟩⟩
    | succ n ih =>
      obtain ⟨x,f,hx,hs⟩ := ih (by omega)
      let L : V →ₗ[k] (Fin n → k) := LinearMap.pi (fun i => test (x i) (f i))
      have hh : ¬ Function.Injective L := by
        intro hi
        have hu := LinearMap.finrank_le_finrank_of_injective hi
        rw [Module.finrank_pi, Fintype.card_fin] at hu
        omega
      rw [← LinearMap.ker_eq_bot] at hh
      obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hh
      have he : L v = 0 := hv
      obtain ⟨z,⟨g,hg⟩,hz⟩ := (h v hne).exists_notMem_finset (bad ∪ Finset.univ.image x)
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or] at hz
      let x' : Fin (n+1) ↪ X := ⟨Fin.cons z x, Fin.cons_injective_iff.mpr ⟨hz.2,x.injective⟩⟩
      let f' : Fin (n+1) → F := Fin.cons g f
      refine ⟨x', f', ?_, ?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => exact hz.1
        | succ i => exact hx i
      · intro y
        obtain ⟨a,ha⟩ := hs (fun i => y i.succ)
        refine ⟨a + ((y 0 - test z g a) / test z g v) • v, ?_⟩
        funext i
        cases i using Fin.cases with
        | zero =>
          change test z g _ = y 0
          rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hg]
          ring
        | succ i =>
          change test (x i) (f i) _ = y i.succ
          have hv' : test (x i) (f i) v = 0 := congrFun he i
          rw [map_add, map_smul, hv', smul_zero, add_zero]
          exact congrFun ha i
  obtain ⟨x,f,hx,hs⟩ := aux _ le_rfl
  let L : V →ₗ[k] (Fin (Module.finrank k V) → k) := LinearMap.pi (fun i => test (x i) (f i))
  have hi : Function.Injective L := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Module.finrank_pi, Fintype.card_fin])).mpr hs
  exact ⟨x,f,hx,hi,hs⟩
