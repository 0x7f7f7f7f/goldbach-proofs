import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Module.LinearMap.End

theorem Conjectures.LanglandsBridges.DanusKoszulCharacterExclusion : (by
  classical
  exact
    ∀ (k R V I : Type) [Field k] [CommRing R] [Algebra k R] [AddCommGroup V] [Module k V]
      (ρ : R →ₐ[k] Module.End k V) (g : I → R) (v : V),
      Ideal.span (Set.range g) = ⊤ →
      (∀ i, ∃ n : ℕ, 0 < n ∧ (ρ (g i) ^ n) v = 0) →
      ∃ S : Finset I, ∃ n : ℕ, 0 < n ∧
        Ideal.span ((fun i => g i ^ n) '' (S : Set I)) = ⊤ ∧
        (∀ i ∈ S, (ρ (g i) ^ n) v = 0) ∧ v = 0) := by
  classical
  intro k R V I _ _ _ _ _ ρ g v h hv
  choose n _ hn using hv
  let J := Ideal.span (Set.range (fun i => g i ^ n i))
  have hJ : J.radical = ⊤ := by
    apply top_unique
    rw [← h,Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    exact ⟨n i,Ideal.subset_span ⟨i,rfl⟩⟩
  have Jtop : J = ⊤ := by simpa using hJ
  have vz : v = 0 := by
    have H : (1 : R) ∈ J := by rw [Jtop]; trivial
    have aux (r : R) (hr : r ∈ J) : ρ r v = 0 := by
      induction hr using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i,rfl⟩ := hx
        rw [map_pow]
        exact hn i
      | zero => simp
      | add a b _ _ ha hb => rw [map_add,LinearMap.add_apply,ha,hb,add_zero]
      | smul a b _ hb =>
        change ρ (a*b) v = 0
        rw [map_mul,Module.End.mul_apply,hb,map_zero]
    simpa using aux 1 H
  obtain ⟨s,hs,ht⟩ := (Ideal.span_eq_top_iff_finite _).mp h
  choose f hf using (fun x : ↥s => show ∃ i, g i = x.val from hs x.property)
  refine ⟨s.attach.image f,1,Nat.one_pos,?_,?_,vz⟩
  · apply top_unique
    rw [← ht]
    apply Ideal.span_mono
    intro x hx
    exact ⟨f ⟨x,hx⟩,Finset.mem_image.mpr ⟨⟨x,hx⟩,s.mem_attach _,rfl⟩,
      by simpa using hf ⟨x,hx⟩⟩
  · intro i _
    simp [vz]
