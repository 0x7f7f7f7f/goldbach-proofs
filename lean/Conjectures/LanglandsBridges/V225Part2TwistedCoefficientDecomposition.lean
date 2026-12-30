import Mathlib

theorem Conjectures.LanglandsBridges.V225Part2TwistedCoefficientDecomposition : (by
  classical
  exact
    ∀ (k Z I : Type) [Field k] [CharZero k] [IsAlgClosed k] [Group Z]
      (d : I → ℕ) (R : ∀ i, Z →* Matrix (Fin (d i)) (Fin (d i)) k),
      let M := fun i => Matrix (Fin (d i)) (Fin (d i)) k
      let independent := ∀ (s : Finset I) (A : ∀ i, M i),
        (∀ z : Z, ∑ i ∈ s, Matrix.trace (R i z * A i) = 0) → ∀ i ∈ s, A i = 0

      ∀ (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
        (α : MulAut Z) (σ : Z →* Module.End k V) (a : Z → Module.Dual k V),
      independent →
      (∀ v, ∃ (s : Finset I) (A : ∀ i, M i),
        ∀ z, a z v = ∑ i ∈ s, Matrix.trace (R i z * A i)) →
      ((∀ h z v, a (α h * z * h⁻¹) (σ (α h) v) = a z v) ↔
        (∃! T : ∀ i, V →ₗ[k] M i,
          (∀ i h v, T i (σ (α h) v) * R i (α h) = R i h * T i v) ∧
          ∃ s : Finset I, (∀ i ∉ s, T i = 0) ∧
            ∀ z v, a z v = ∑ i ∈ s, Matrix.trace (R i z * T i v)))) := by
  classical
  intro k Z I _ _ _ _ d R M independent V _ _ _ α σ a hind hex
  let b := Module.finBasis k V
  choose S A hA using fun i => hex (b i)
  let s := Finset.univ.biUnion S
  let T (i : I) : V →ₗ[k] M i :=
    b.constr k (fun j => if i ∈ S j then A j i else 0)
  have hs (i : I) (hi : i ∉ s) : T i = 0 := by
    apply b.ext
    intro j
    have h : i ∉ S j := fun h => hi (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,h⟩)
    unfold T
    rw [Module.Basis.constr_basis,if_neg h,LinearMap.zero_apply]
  have ht (z : Z) (v : V) : a z v = ∑ i ∈ s, Matrix.trace (R i z * T i v) := by
    have hv : v ∈ Submodule.span k (Set.range b) := by rw [b.span_eq]; trivial
    induction hv using Submodule.span_induction with
    | mem v h =>
      obtain ⟨j,rfl⟩ := h
      rw [hA]
      have hsub : S j ⊆ s :=
        fun _ h => Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,h⟩
      calc
        _ = ∑ i ∈ S j, Matrix.trace (R i z * T i (b j)) := by
          apply Finset.sum_congr rfl
          intro i hi
          unfold T
          rw [Module.Basis.constr_basis,if_pos hi]
        _ = _ := by
          apply Finset.sum_subset hsub
          intro i _ hi
          unfold T
          rw [Module.Basis.constr_basis,if_neg hi,mul_zero,Matrix.trace_zero]
    | zero => simp
    | add v w _ _ hv hw =>
      simp only [map_add,mul_add,Matrix.trace_add,Finset.sum_add_distrib,hv,hw]
    | smul c v _ hv =>
      rw [map_smul,hv,Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul,mul_smul_comm,Matrix.trace_smul]
  have cyc (i : I) (h z : Z) (U : M i) :
      Matrix.trace (R i (α h * z * h⁻¹) * U) =
      Matrix.trace (R i z * (R i h⁻¹ * U * R i (α h))) := by
    rw [map_mul,map_mul, mul_assoc, mul_assoc, Matrix.trace_mul_comm]
    simp only [mul_assoc]
  constructor
  · intro h
    refine ⟨T,⟨?_,s,hs,ht⟩,?_⟩
    · intro i g v
      by_cases hi : i ∈ s
      · let B (j : I) := R j g⁻¹ * T j (σ (α g) v) * R j (α g) - T j v
        have h0 (z : Z) : ∑ j ∈ s, Matrix.trace (R j z * B j) = 0 := by
          simp only [B,mul_sub,Matrix.trace_sub,← cyc,Finset.sum_sub_distrib,← ht,h,sub_self]
        have e := sub_eq_zero.mp (hind s B h0 i hi)
        rw [← e,← mul_assoc,← mul_assoc,← map_mul,mul_inv_cancel,map_one,one_mul]
      · rw [hs i hi]
        simp
    · rintro U ⟨_,r,hr,hu⟩
      funext i
      apply LinearMap.ext
      intro v
      let D := fun j => U j v - T j v
      have h0 (z : Z) : ∑ j ∈ s ∪ r, Matrix.trace (R j z * D j) = 0 := by
        have hr' : a z v = ∑ j ∈ s ∪ r, Matrix.trace (R j z * U j v) := by
          rw [hu]
          exact Finset.sum_subset Finset.subset_union_right (fun j _ hj => by simp [hr j hj])
        have hs' : a z v = ∑ j ∈ s ∪ r, Matrix.trace (R j z * T j v) := by
          rw [ht]
          exact Finset.sum_subset Finset.subset_union_left (fun j _ hj => by simp [hs j hj])
        simp only [D,mul_sub,Matrix.trace_sub,Finset.sum_sub_distrib,← hr',← hs',sub_self]
      by_cases hi : i ∈ s ∪ r
      · exact sub_eq_zero.mp (hind _ D h0 i hi)
      · simp only [Finset.mem_union,not_or] at hi
        rw [hr i hi.2,hs i hi.1]
  · rintro ⟨U,⟨hU,r,_,hr⟩,_⟩ h z v
    rw [hr,hr]
    apply Finset.sum_congr rfl
    intro i _
    rw [cyc,mul_assoc (R i h⁻¹),hU,← mul_assoc (R i h⁻¹),← map_mul,
      inv_mul_cancel,map_one,one_mul]
