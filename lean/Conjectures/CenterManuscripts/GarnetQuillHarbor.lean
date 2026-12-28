import Mathlib

theorem Conjectures.CenterManuscripts.GarnetQuillHarbor : (let C := List (ℤ × List ℕ); let poly : (n : ℕ) → C → MvPolynomial (Fin n) ℤ := fun n p => (p.map fun t => MvPolynomial.C t.1 * (t.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod).sum; ∀ (n : ℕ) (p : C), MvPolynomial.constantCoeff (poly n p) = ((p.filter fun t => t.2 = []).map fun t => t.1).sum ∧ MvPolynomial.aeval (fun _ => (0 : ℚ)) (poly n p) = (((p.filter fun t => t.2 = []).map fun t => t.1).sum : ℚ)) := by
  intro C poly n p
  have hmono_cc : ∀ l : List ℕ, MvPolynomial.constantCoeff (l.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod = if l = [] then 1 else 0 := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      by_cases hi : i < n <;> simp [hi]
  have hcc : ∀ r : C, MvPolynomial.constantCoeff (poly n r) = ((r.filter fun t => t.2 = []).map fun t => t.1).sum := by
    intro r
    induction r with
    | nil =>
      have hnil : poly n ([] : C) = 0 := rfl
      rw [hnil]
      simp
    | cons t r ih =>
      have hcons : poly n (t :: r) = MvPolynomial.C t.1 * (t.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod + poly n r := rfl
      rw [hcons, map_add, map_mul, ih, hmono_cc t.2]
      by_cases ht : t.2 = [] <;> simp [ht]
  have hmono_ev : ∀ l : List ℕ, MvPolynomial.aeval (fun _ => (0 : ℚ)) (l.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod = if l = [] then 1 else 0 := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      by_cases hi : i < n <;> simp [hi]
  have hev : ∀ r : C, MvPolynomial.aeval (fun _ => (0 : ℚ)) (poly n r) = (((r.filter fun t => t.2 = []).map fun t => t.1).sum : ℚ) := by
    intro r
    induction r with
    | nil =>
      have hnil : poly n ([] : C) = 0 := rfl
      rw [hnil]
      simp
    | cons t r ih =>
      have hcons : poly n (t :: r) = MvPolynomial.C t.1 * (t.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod + poly n r := rfl
      rw [hcons, map_add, map_mul, ih, hmono_ev t.2]
      by_cases ht : t.2 = [] <;> simp [ht]
  exact ⟨hcc p, hev p⟩
