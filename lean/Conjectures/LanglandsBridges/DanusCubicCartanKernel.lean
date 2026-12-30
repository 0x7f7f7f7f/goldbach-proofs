import Mathlib

theorem Conjectures.LanglandsBridges.DanusCubicCartanKernel : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharZero k],
      let V := Fin 27 → k
      let M := Matrix (Fin 27) (Fin 27) k
      ∀ (S C : Submodule k M) (b : M →ₗ[k] V),
        (∀ A, (A ∈ S ↔ A.IsSymm)) →
        C ≤ S → Module.finrank k C = 351 → C ≤ LinearMap.ker b →
        S.map b = ⊤ →
        S ⊓ LinearMap.ker b = C ∧
          ∃ e : (S ⧸ C.comap S.subtype) ≃ₗ[k] V,
            ∀ A : S, e ((C.comap S.subtype).mkQ A) = b A.val) := by
  classical
  intro k _ _ V M S C b hs hc hd hk htop
  let F : S →ₗ[k] (Sym2 (Fin 27) → k) := by
    refine ⟨⟨fun A => Sym2.lift ⟨A.val,fun i j => ((hs _).mp A.property).apply j i⟩,?_⟩,?_⟩
    · intro A B
      funext p
      induction p using Sym2.ind with
      | _ i j => rfl
    · intro a A
      funext p
      induction p using Sym2.ind with
      | _ i j => rfl
  have hf : Function.Injective F := by
    intro A B h
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    exact congrFun h (Sym2.mk i j)
  have hdim : Module.finrank k S ≤ 378 := by
    have he := LinearMap.finrank_le_finrank_of_injective hf
    rw [Module.finrank_fintype_fun_eq_card,Sym2.card,Fintype.card_fin] at he
    exact he
  let f := b.comp S.subtype
  have hsur : Function.Surjective f := by
    intro v
    obtain ⟨A,hA,he⟩ := (show v ∈ S.map b by rw [htop]; exact Submodule.mem_top)
    exact ⟨⟨A,hA⟩,he⟩
  have hker : C.comap S.subtype = LinearMap.ker f := by
    apply Submodule.eq_of_le_of_finrank_le
    · intro A hA
      exact hk hA
    have he := f.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsur,finrank_top] at he
    have hV : Module.finrank k V = 27 := by
      unfold V
      rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
    rw [hV] at he
    rw [(Submodule.comapSubtypeEquivOfLe hc).finrank_eq,hd]
    omega
  refine ⟨le_antisymm ?_ (le_inf hc hk),
    (Submodule.quotEquivOfEq _ _ hker).trans (f.quotKerEquivOfSurjective hsur),fun _ => rfl⟩
  intro A hA
  have ha : (⟨A,hA.1⟩ : S) ∈ C.comap S.subtype := by
    rw [hker]
    exact hA.2
  exact ha
