import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

theorem Conjectures.LanglandsBridges.DanusAbelRatioSeparation : (by
  classical
  exact
    ∀ (k V I : Type) [Field k] [Infinite k] [AddCommGroup V] [Module k V]
      [Finite I] (L : I → Module.Dual k V),
      (∀ i, L i ≠ 0) → (∀ i j, i ≠ j → ∀ c : k, L i ≠ c • L j) →
      ∃ a b : V, (∀ i, L i b ≠ 0) ∧
        Function.Injective (fun i => -(L i a)/(L i b))) := by
  classical
  intro k V I _ _ _ _ _ L hn hs
  have avoid (S : Finset (Module.Dual k V)) (h : ∀ f ∈ S, f ≠ 0) :
      ∃ x : V, ∀ f ∈ S, f x ≠ 0 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | @insert f S _ ih =>
      obtain ⟨x,hx⟩ := ih (fun g hg => h g (Finset.mem_insert_of_mem hg))
      have hy : ∃ y, f y ≠ 0 := by
        by_contra! hh
        exact h f (Finset.mem_insert_self ..) (LinearMap.ext hh)
      obtain ⟨y,hy⟩ := hy
      obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset
        ((insert f S).image (fun g : Module.Dual k V => -g y / g x))
      refine ⟨y + t • x,fun g hg he => ?_⟩
      rw [map_add,map_smul,smul_eq_mul] at he
      by_cases hz : g x = 0
      · rw [hz,mul_zero,add_zero] at he
        rcases Finset.mem_insert.mp hg with rfl | hs
        · exact hy he
        exact hx _ hs hz
      exact ht (Finset.mem_image.mpr ⟨g,hg,(div_eq_iff hz).mpr (by linear_combination -he)⟩)
  let _ := Fintype.ofFinite I
  obtain ⟨b,hb⟩ := avoid (Finset.univ.image L) (by
    rintro f hf
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
    exact hn i)
  have h (i : I) : L i b ≠ 0 := hb _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  let f (p : I × I) := L p.1 - (L p.1 b / L p.2 b) • L p.2
  let S := (Finset.univ : Finset (I × I)).filter (fun p => p.1 ≠ p.2)
  obtain ⟨a,ha⟩ := avoid (S.image f) (by
    intro g hg
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hg
    exact sub_ne_zero.mpr (hs _ _ (Finset.mem_filter.mp hp).2 _))
  refine ⟨a,b,h,?_⟩
  intro i j e
  by_contra hij
  apply ha (f (i,j)) (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩))
  change L i a - (L i b / L j b)*L j a = 0
  have he := (div_eq_div_iff (h i) (h j)).mp e
  rw [sub_eq_zero,div_mul_eq_mul_div,eq_div_iff (h j)]
  linear_combination -he
