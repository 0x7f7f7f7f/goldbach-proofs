import Mathlib

theorem Conjectures.CenterManuscripts.RowanCliffMeridian : let C := List (ℤ × List ℕ); let poly : (n : ℕ) → C → MvPolynomial (Fin n) ℤ := fun n p => (p.map fun t => MvPolynomial.C t.1 * (t.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod).sum; ∀ (n : ℕ) (p : C) (σ : ℕ → ℕ) (hσ : ∀ i : ℕ, σ i < n ↔ i < n), poly n (p.map fun t => (t.1, t.2.map σ)) = MvPolynomial.rename (fun i => (⟨σ i.1, (hσ i.1).mpr i.2⟩ : Fin n)) (poly n p) ∧ ∀ x : Fin n → ℚ, MvPolynomial.aeval x (poly n (p.map fun t => (t.1, t.2.map σ))) = MvPolynomial.aeval (fun i => x (⟨σ i.1, (hσ i.1).mpr i.2⟩ : Fin n)) (poly n p) ∧ (MvPolynomial.aeval x (poly n (p.map fun t => (t.1, t.2.map σ))) = 0 ↔ MvPolynomial.aeval (fun i => x (⟨σ i.1, (hσ i.1).mpr i.2⟩ : Fin n)) (poly n p) = 0) := by
  intro C poly n p σ hσ
  have hmono : ∀ l : List ℕ, ((l.map σ).map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod = MvPolynomial.rename (fun i => (⟨σ i.1, (hσ i.1).mpr i.2⟩ : Fin n)) (l.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod := by
    intro l
    rw [map_list_prod, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    by_cases hi : i < n
    · have hsi : σ i < n := (hσ i).mpr hi
      simp [hi, hsi]
    · have hsi : ¬ σ i < n := fun h => hi ((hσ i).mp h)
      simp [hi, hsi]
  have hpoly : ∀ r : C, poly n (r.map fun t => (t.1, t.2.map σ)) = MvPolynomial.rename (fun i => (⟨σ i.1, (hσ i.1).mpr i.2⟩ : Fin n)) (poly n r) := by
    intro r
    induction r with
    | nil =>
      have hnil : poly n (List.map (fun t => (t.1, t.2.map σ)) ([] : C)) = 0 := rfl
      have hnil2 : poly n ([] : C) = 0 := rfl
      rw [hnil, hnil2, map_zero]
    | cons t r ih =>
      have hcons : poly n (List.map (fun t => (t.1, t.2.map σ)) (t :: r)) = MvPolynomial.C t.1 * ((t.2.map σ).map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod + poly n (r.map fun t => (t.1, t.2.map σ)) := rfl
      have hcons2 : poly n (t :: r) = MvPolynomial.C t.1 * (t.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod + poly n r := rfl
      rw [hcons, hcons2, map_add, map_mul, ih, hmono t.2]
      simp
  refine ⟨hpoly p, fun x => ⟨?_, ?_⟩⟩
  · rw [hpoly p, MvPolynomial.aeval_rename]
    rfl
  · rw [hpoly p, MvPolynomial.aeval_rename]
    exact Iff.rfl
