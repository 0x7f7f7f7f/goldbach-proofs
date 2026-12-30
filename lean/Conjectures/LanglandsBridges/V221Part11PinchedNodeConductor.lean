import Mathlib

theorem Conjectures.LanglandsBridges.V221Part11PinchedNodeConductor : (by
  classical
  exact
    ∀ (R k : Type) [CommRing R] [IsDomain R] [Field k] (f g : R →+* k)
      (B : Subring R), (∀ x, x ∈ B ↔ f x = g x) →
      Function.Surjective (fun x => (f x, g x)) →
      ∃ u : R, f u = 1 ∧ g u = 0 ∧ Module.Finite B R ∧
        (∀ x, ∃ a b : B, x = a.val + b.val*u) ∧
        (∀ x, ((∀ y, x*y ∈ B) ↔ x ∈ RingHom.ker f ⊓ RingHom.ker g)) ∧
        ∃ c : B, c ≠ 0 ∧ ∀ x, c.val*x ∈ B) := by
  classical
  intro R k _ _ _ f g B hb hs
  obtain ⟨u,hu⟩ := hs (1,0)
  have h1 : f u = 1 := congrArg Prod.fst hu
  have h0 : g u = 0 := congrArg Prod.snd hu
  have de (x : R) : ∃ a b : B, x = a.val + b.val*u := by
    obtain ⟨v,hv⟩ := hs (f x - g x,f x - g x)
    have hf : f v = f x - g x := congrArg Prod.fst hv
    have hg : g v = f x - g x := congrArg Prod.snd hv
    refine ⟨⟨x-v*u,(hb _).mpr ?_⟩,⟨v,(hb _).mpr (hf.trans hg.symm)⟩,(sub_add_cancel _ _).symm⟩
    rw [map_sub,map_sub,map_mul,map_mul,h1,h0,hf];ring
  have e (x : R) : (∀ y, x*y ∈ B) ↔ x ∈ RingHom.ker f ⊓ RingHom.ker g := by
    change _ ↔ f x = 0 ∧ g x = 0
    constructor
    · intro h
      have hz := (hb _).mp (h u)
      have he := (hb _).mp (h 1)
      rw [map_mul,map_mul,h1,h0,mul_one,mul_zero] at hz
      rw [mul_one] at he
      exact ⟨hz,he.symm.trans hz⟩
    rintro ⟨a,b⟩ y
    rw [hb,map_mul,map_mul,a,b,zero_mul,zero_mul]
  refine ⟨u,h1,h0,?_,de,e,?_⟩
  · refine ⟨⟨{1,u},?_⟩⟩
    apply top_unique
    intro x _
    obtain ⟨a,b,rfl⟩ := de x
    have ha : (a.val : R) = a • (1:R) := (mul_one _).symm
    rw [ha]
    exact Submodule.add_mem _ (Submodule.smul_mem _ a (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ b (Submodule.subset_span (by simp)))
  · have a : f (u*(1-u)) = 0 := by simp [h1]
    have b : g (u*(1-u)) = 0 := by simp [h0]
    refine ⟨⟨u*(1-u),(hb _).mpr (a.trans b.symm)⟩,?_,(e _).mpr ⟨a,b⟩⟩
    intro h
    have he : u * (1-u) = 0 := congrArg Subtype.val h
    rcases mul_eq_zero.mp he with h|h
    · rw [h,map_zero] at h1;exact zero_ne_one h1
    rw [← sub_eq_zero.mp h,map_one] at h0;exact one_ne_zero h0
