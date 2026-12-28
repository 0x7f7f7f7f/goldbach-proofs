import Mathlib

theorem Conjectures.CenterManuscripts.BasaltMeadowSieve : (let C := List (ℤ × List ℕ); let poly : (n : ℕ) → C → MvPolynomial (Fin n) ℤ := fun n p => (p.map fun t => MvPolynomial.C t.1 * (t.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod).sum; ∀ (n : ℕ) (p : C), poly n (p.filter fun t => t.2.all fun i => decide (i < n)) = poly n p ∧ ∀ x : Fin n → ℚ, MvPolynomial.aeval x (poly n (p.filter fun t => t.2.all fun i => decide (i < n))) = MvPolynomial.aeval x (poly n p) ∧ (MvPolynomial.aeval x (poly n (p.filter fun t => t.2.all fun i => decide (i < n))) = 0 ↔ MvPolynomial.aeval x (poly n p) = 0)) := by
  intro C poly n p
  have key : ∀ r : C, poly n (r.filter fun t => t.2.all fun i => decide (i < n)) = poly n r := by
    intro r
    induction r with
    | nil => rfl
    | cons t r ih =>
      have ihs : ((r.filter fun t => t.2.all fun i => decide (i < n)).map fun s => MvPolynomial.C s.1 * (s.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod).sum = (r.map fun s => MvPolynomial.C s.1 * (s.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod).sum := ih
      by_cases h : t.2.all (fun i => decide (i < n)) = true
      · show (((t :: r).filter fun t => t.2.all fun i => decide (i < n)).map fun s => MvPolynomial.C s.1 * (s.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod).sum = ((t :: r).map fun s => MvPolynomial.C s.1 * (s.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod).sum
        simp only [List.filter_cons, h, if_true, List.map_cons, List.sum_cons]
        rw [ihs]
      · have hex : ∃ i ∈ t.2, ¬ i < n := by
          by_contra hc
          apply h
          rw [List.all_eq_true]
          intro i hi
          simp only [decide_eq_true_eq]
          by_contra hni
          exact hc ⟨i, hi, hni⟩
        obtain ⟨i, hi, hni⟩ := hex
        have hmem : (0 : MvPolynomial (Fin n) ℤ) ∈ t.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0 := by
          apply List.mem_map.mpr
          exact ⟨i, hi, by simp [hni]⟩
        have hprod : (t.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod = 0 := List.prod_eq_zero hmem
        show (((t :: r).filter fun t => t.2.all fun i => decide (i < n)).map fun s => MvPolynomial.C s.1 * (s.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod).sum = ((t :: r).map fun s => MvPolynomial.C s.1 * (s.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod).sum
        simp only [List.filter_cons, h, if_false, List.map_cons, List.sum_cons, hprod, mul_zero, zero_add]
        exact ihs
  refine ⟨key p, fun x => ⟨?_, ?_⟩⟩
  · rw [key p]
  · rw [key p]
