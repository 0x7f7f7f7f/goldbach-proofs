import Mathlib

open Finset Polynomial

theorem Conjectures.LanglandsBridges.PencilPoleBasis : (
by
  classical
  exact
    ∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
      (n : ℕ) (a : Fin (n + 2) → K) (E : Fin (n + 2) → V),
      Function.Injective a →
      (∀ c : Fin (n + 2) → K, ((∑ i, c i • E i) = 0 ↔ ∀ i j, c i = c j)) →
      let P := fun i : Fin (n + 2) =>
        ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (a j))
      let B := fun r : ℕ => ∑ i, (P i).coeff r • E i
      let v := fun r : Fin (n + 1) => B r.val
      (∀ r : ℕ, n < r → B r = 0) ∧
      LinearIndependent K v ∧
      Submodule.span K (Set.range v) = Submodule.span K (Set.range E)
) := by
  classical
  intro K V _ _ _ n a E ha hE P B v
  have hd (i) : (P i).natDegree = n+1 := by
    unfold P
    rw [natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)]
    simp
  have high (r) (hr : n < r) : B r = 0 := by
    apply (hE _).mpr
    intro i j
    have h (k) : (P k).coeff r = if r = n+1 then 1 else 0 := by
      split
      · next h =>
          rw [h,← hd k]
          exact (monic_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)).coeff_natDegree
      · exact coeff_eq_zero_of_natDegree_lt (by rw [hd]; omega)
    exact (h i).trans (h j).symm
  let U := Submodule.span K (Set.range v)
  have mem (i : Fin (n+2)) : E i ∈ U := by
    have he : ∑ r ∈ range (n+1+1), (a i)^r • B r = (P i).eval (a i) • E i := by
      calc
        _ = ∑ j, (P j).eval (a i) • E j := by
          simp only [eval_eq_sum_range,hd,Finset.sum_smul,B,Finset.smul_sum,smul_smul]
          rw [sum_comm]
          simp [mul_comm]
        _ = _ := by
          apply sum_eq_single_of_mem i (mem_univ _)
          intro j _ hji
          unfold P
          rw [eval_prod,prod_eq_zero (mem_erase.mpr ⟨Ne.symm hji,mem_univ i⟩) (by simp),zero_smul]
    have hn : (P i).eval (a i) ≠ 0 := by
      unfold P
      rw [eval_prod]
      apply prod_ne_zero_iff.mpr
      intro j hj
      simp [sub_ne_zero,ha.eq_iff,Ne.symm (mem_erase.mp hj).1]
    have hu : (P i).eval (a i) • E i ∈ U := by
      rw [← he]
      apply U.sum_mem
      intro r hr
      apply U.smul_mem
      by_cases h : r < n+1
      · exact Submodule.subset_span (Set.mem_range.mpr ⟨⟨r,h⟩,rfl⟩)
      · rw [high _ (by omega)]; exact U.zero_mem
    simpa only [inv_smul_smul₀ hn] using U.smul_mem ((P i).eval (a i))⁻¹ hu
  have eq : U = Submodule.span K (Set.range E) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨r,rfl⟩
      exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j)))
    · exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact mem i)
  refine ⟨high,?_,eq⟩
  let e : Fin (n+1) → V := fun j => E j.succ
  have li : LinearIndependent K e := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    let c : Fin (n+2) → K := Fin.cons 0 g
    have hc : ∑ i, c i • E i = 0 := by
      rw [Fin.sum_univ_succ]
      simpa [c,e] using hg
    simpa [c] using (hE c).mp hc i.succ 0
  rw [linearIndependent_iff_card_eq_finrank_span]
  apply le_antisymm _ (finrank_range_le_card v)
  rw [linearIndependent_iff_card_eq_finrank_span.mp li]
  have : Module.Finite K (Submodule.span K (Set.range v)) := Module.Finite.span_of_finite K (Set.finite_range _)
  apply Submodule.finrank_mono
  exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact mem i.succ)

