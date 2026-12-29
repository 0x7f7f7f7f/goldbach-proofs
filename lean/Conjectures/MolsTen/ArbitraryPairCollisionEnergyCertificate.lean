import Mathlib

theorem Conjectures.MolsTen.ArbitraryPairCollisionEnergyCertificate : (∀ (n : ℕ) (A B : Fin n → Fin n → Fin n),
  (∑ a, ∑ b, (Finset.univ.filter fun p : Fin n × Fin n =>
      A p.1 p.2 = a ∧ B p.1 p.2 = b).card) = n ^ 2 ∧
  n ^ 2 ≤ (∑ a, ∑ b, (Finset.univ.filter fun p : Fin n × Fin n =>
      A p.1 p.2 = a ∧ B p.1 p.2 = b).card ^ 2) ∧
  ((∑ a, ∑ b, (Finset.univ.filter fun p : Fin n × Fin n =>
      A p.1 p.2 = a ∧ B p.1 p.2 = b).card ^ 2) = n ^ 2 ↔
    Function.Injective (fun p : Fin n × Fin n => (A p.1 p.2, B p.1 p.2)))) := by
  intro n A B
  let f := fun p : Fin n × Fin n => (A p.1 p.2, B p.1 p.2)
  let S := fun z : Fin n × Fin n => Finset.univ.filter fun p => f p = z
  have mass : (∑ z, (S z).card) = n^2 := by
    have h := Finset.card_eq_sum_card_fiberwise (s := Finset.univ)
      (t := Finset.univ) (f := f) (fun _ _ => Finset.mem_univ _)
    simpa only [S,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,sq] using h.symm
  have le (z) (_ : z ∈ Finset.univ) : (S z).card ≤ (S z).card ^ 2 := by
    by_cases h : (S z).card = 0
    · simp [h]
    · nlinarith [Nat.one_le_iff_ne_zero.mpr h]
  have result : (∑ z, (S z).card) = n^2 ∧ n^2 ≤ (∑ z, (S z).card ^ 2) ∧
      ((∑ z, (S z).card ^ 2) = n^2 ↔ Function.Injective f) := by
    refine ⟨mass,mass.symm.le.trans (Finset.sum_le_sum le),?_,?_⟩
    · intro e x y hxy
      have bound : (S (f x)).card ≤ 1 := by
        by_contra! h
        have strict : (∑ z, (S z).card) < ∑ z, (S z).card ^ 2 :=
          Finset.sum_lt_sum le ⟨f x,Finset.mem_univ _,by nlinarith⟩
        rw [mass,e] at strict
        exact lt_irrefl _ strict
      exact Finset.card_le_one.mp bound x (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩)
        y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hxy.symm⟩)
    · intro inj
      refine Eq.trans (Finset.sum_congr rfl ?_) mass
      intro z _
      have b : (S z).card ≤ 1 := Finset.card_le_one.mpr fun _ hx _ hy =>
        inj ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
      interval_cases h : (S z).card <;> simp
  simpa only [Fintype.sum_prod_type,S,f,Prod.mk.injEq] using result
