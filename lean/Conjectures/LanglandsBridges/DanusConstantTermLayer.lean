import Mathlib

theorem Conjectures.LanglandsBridges.DanusConstantTermLayer : (by
  classical
  exact
    ∀ (G V W X : Type) [Group G] [AddCommGroup V] [Module ℂ V]
      [AddCommGroup W] [Module ℂ W] [Nontrivial W] [AddCommGroup X] [Module ℂ X]
      (ρ : Representation ℂ G V) (π : Representation ℂ G W)
      (q : V →ₗ[ℂ] W) (n : ℕ) (C : Fin n → V →ₗ[ℂ] X),
      Function.Surjective q → (∀ g x, q (ρ g x) = π g (q x)) →
      (∀ U : Submodule ℂ W, (∀ g x, x ∈ U → π g x ∈ U) → U = ⊥ ∨ U = ⊤) →
      (∀ i g x, C i x = 0 → C i (ρ g x) = 0) →
      (∀ x, (∀ i, C i x = 0) → x = 0) →
      ∃ i : Fin n, let L := ⨅ j : Fin n, ⨅ (_ : j < i), LinearMap.ker (C j)
        L.map q = ⊤ ∧ L ⊓ LinearMap.ker (C i) ≤ LinearMap.ker q ∧
        ∃ f : (L.map (C i)) →ₗ[ℂ] W, Function.Surjective f ∧
          ∀ (x : V) (y : ↥(L.map (C i))), x ∈ L → y.val = C i x → f y = q x) := by
  classical
  intro G V W X _ _ _ _ _ _ _ _ ρ π q n C hs hq hi hc hz
  let P := fun k : ℕ => ∀ x, (∀ j : Fin n, j.val < k → C j x = 0) → q x = 0
  have h0 : ¬ P 0 := by
    obtain ⟨w,hw⟩ := exists_ne (0 : W)
    obtain ⟨x,rfl⟩ := hs w
    exact fun h => hw (h x fun j h => by omega)
  have hn (k : ℕ) (h : n ≤ k) : P k := by
    intro x hx
    rw [hz x (fun j => hx j (by omega)),map_zero]
  obtain ⟨k,hk,hk'⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists h0 ⟨n,hn n le_rfl⟩
  let i : Fin n := ⟨k,lt_of_not_ge (fun h => hk (hn k h))⟩
  let L := ⨅ j : Fin n, ⨅ (_ : j < i), LinearMap.ker (C j)
  have mem (x) : x ∈ L ↔ ∀ j : Fin n, j.val < k → C j x = 0 := by
    simp only [L,Submodule.mem_iInf,LinearMap.mem_ker]; rfl
  have le : L ⊓ LinearMap.ker (C i) ≤ LinearMap.ker q := by
    intro x hx
    apply hk' x
    intro j hj
    by_cases h : j.val < k
    · exact (mem _).mp hx.1 j h
    · have he : j = i := Fin.ext (by change j.val = k; omega)
      rw [he]
      exact hx.2
  have ht : L.map q = ⊤ := by
    apply (hi _ ?_).resolve_left
    · intro he
      apply hk
      intro x hx
      have hm : q x ∈ L.map q := ⟨x,(mem x).mpr hx,rfl⟩
      rwa [he,Submodule.mem_bot] at hm
    · rintro g _ ⟨x,hx,rfl⟩
      exact ⟨ρ g x,(mem _).mpr fun j hj => hc j g x ((mem _).mp hx j hj),hq g x⟩
  let Y := L.map (C i)
  choose r hr he using fun y : Y => Submodule.mem_map.mp y.property
  have spec (x) (y : Y) (hx : x ∈ L) (hy : y.val = C i x) : q (r y) = q x := by
    rw [← sub_eq_zero,← map_sub]
    exact le (show r y - x ∈ L ⊓ LinearMap.ker (C i) from
      ⟨L.sub_mem (hr y) hx,by change C i (r y - x) = 0;rw [map_sub,he,hy,sub_self]⟩)
  let f : Y →ₗ[ℂ] W :=
    { toFun := fun y => q (r y)
      map_add' := by
        intro y z
        rw [spec _ (y+z) (L.add_mem (hr y) (hr z)) (by rw [map_add,he,he]; rfl),map_add]
      map_smul' := by
        intro a y
        rw [spec _ (a • y) (L.smul_mem a (hr y)) (by rw [map_smul,he]; rfl),map_smul];rfl }
  refine ⟨i,ht,le,f,?_,spec⟩
  intro w
  obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp (show w ∈ L.map q by rw [ht]; trivial)
  exact ⟨⟨C i x,x,hx,rfl⟩,spec x _ hx rfl⟩
