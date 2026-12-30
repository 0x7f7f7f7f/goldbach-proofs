import Mathlib

theorem Conjectures.LanglandsBridges.V215Part1TensorCenterOnRegularRepresentation : (by
  classical
  exact
    ∀ (G : Type) [Group G]
      (T : ∀ (V : Type) [AddCommGroup V] [Module ℂ V], Representation ℂ G V → Module.End ℂ V)
      (L : Representation ℂ G (G →₀ ℂ)),
      (∀ g h : G, L g (Finsupp.single h 1) = Finsupp.single (g*h) 1) →
      (∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
        (f : (G →₀ ℂ) →ₗ[ℂ] V), (∀ g x, f (L g x) = ρ g (f x)) →
        ∀ x, T V ρ (f x) = f (T _ L x)) →
      (∀ g x, T _ L (L g x) = L g (T _ L x)) →
      (let a := T _ L (Finsupp.single 1 1)
       a ≠ 0 ∧ ∀ g h : G, a g * a h = if g = h then a g else 0) →
      ∃! z : G, z ∈ Subgroup.center G ∧
        ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V), T V ρ = ρ z) := by
  classical
  intro G _ T L hl hn ht h
  let a := T _ L (Finsupp.single 1 1)
  obtain ⟨z,hz⟩ : ∃ z, a z ≠ 0 := by by_contra! hh;exact h.1 (Finsupp.ext hh)
  have ha : a = Finsupp.single z 1 := by
    ext y
    have e : a z * a y = if z = y then a z else 0 := h.2 z y
    by_cases hy : z = y
    · subst y
      rw [if_pos rfl] at e
      rw [Finsupp.single_eq_same]
      exact mul_left_cancel₀ hz (e.trans (mul_one _).symm)
    rw [if_neg hy] at e
    rw [Finsupp.single_eq_of_ne (Ne.symm hy)]
    exact (mul_eq_zero.mp e).resolve_left hz
  have H (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) : T V ρ = ρ z := by
    apply LinearMap.ext
    intro v
    let f := Finsupp.linearCombination ℂ (fun g => ρ g v)
    have hf (g) : f (Finsupp.single g 1) = ρ g v := by simp [f]
    have he (g) : f.comp (L g) = (ρ g).comp f := by
      apply Finsupp.lhom_ext'
      intro b
      ext
      simp [hl,hf,map_mul]
    have e := hn V ρ f (fun g x => DFunLike.congr_fun (he g) x) (Finsupp.single 1 1)
    rw [hf,map_one,Module.End.one_apply,show T _ L _ = _ from ha,hf] at e
    exact e
  have inj : Function.Injective (fun g : G => (Finsupp.single g (1:ℂ))) := by
    intro x y e
    by_contra hne
    have hh := DFunLike.congr_fun e x
    simp [hne] at hh
  refine ⟨z,?_,?_⟩
  · refine ⟨?_,H⟩
    rw [Subgroup.mem_center_iff]
    intro g
    apply inj
    have e := ht g (Finsupp.single 1 1)
    rw [H _ L,hl,hl,hl,hl,mul_one,mul_one] at e
    exact e.symm
  · rintro y ⟨_,hy⟩
    apply inj
    have e := DFunLike.congr_fun ((hy _ L).symm.trans (H _ L)) (Finsupp.single 1 1)
    simpa [hl] using e
