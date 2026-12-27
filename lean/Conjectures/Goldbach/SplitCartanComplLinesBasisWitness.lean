import Mathlib

theorem Conjectures.Goldbach.SplitCartanComplLinesBasisWitness : (∀ p : ℕ, p.Prime →
    ∀ U V : Submodule (ZMod p) (Fin 2 → ZMod p),
      U ≠ ⊥ → V ≠ ⊥ → IsCompl U V →
      ∃ v w : Fin 2 → ZMod p,
        v ∈ U ∧ v ≠ 0 ∧ w ∈ V ∧ w ≠ 0 ∧
        LinearIndependent (ZMod p) ![v, w]) := by
  intro p hp U V hu hv h
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨v,vu,vn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hu
  obtain ⟨w,wv,wn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hv
  refine ⟨v,w,vu,vn,wv,wn,?_⟩
  rw [LinearIndependent.pair_iff]
  intro a b e
  have z : a • v = 0 := (Submodule.disjoint_def.mp h.disjoint) _ (U.smul_mem a vu) (by rw [eq_neg_of_add_eq_zero_left e]; exact V.neg_mem (V.smul_mem b wv))
  rw [z,zero_add] at e
  exact ⟨(smul_eq_zero.mp z).resolve_right vn,(smul_eq_zero.mp e).resolve_right wn⟩
