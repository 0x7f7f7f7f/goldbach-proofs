import Mathlib

theorem Conjectures.CenterManuscripts.VelvetOrchardLantern : (let C := List (ℤ × List ℕ); let poly : (n : ℕ) → C → MvPolynomial (Fin n) ℤ := fun n p => (p.map fun t => MvPolynomial.C t.1 * (t.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod).sum; ∀ (n : ℕ) (p : C) (d : ℕ), (∀ t ∈ p, t.2.length = d) → ∀ (c : ℚ) (x : Fin n → ℚ), MvPolynomial.aeval (fun i => c * x i) (poly n p) = c ^ d * MvPolynomial.aeval x (poly n p) ∧ (c ≠ 0 → (MvPolynomial.aeval (fun i => c * x i) (poly n p) = 0 ↔ MvPolynomial.aeval x (poly n p) = 0))) := by
  intro C poly n p d hd c x
  have hprod : ∀ l : List ℕ, (l.map fun i => if h : i < n then c * x ⟨i, h⟩ else 0).prod = c ^ l.length * (l.map fun i => if h : i < n then x ⟨i, h⟩ else 0).prod := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      by_cases hi : i < n
      · simp only [List.map_cons, List.prod_cons, List.length_cons, dif_pos hi, ih, pow_succ]
        ring
      · simp only [List.map_cons, List.prod_cons, List.length_cons, dif_neg hi, ih, pow_succ]
        ring
  have hsum : ∀ r : C, (∀ t ∈ r, t.2.length = d) → (r.map fun t => (t.1 : ℚ) * (t.2.map fun i => if h : i < n then c * x ⟨i, h⟩ else 0).prod).sum = c ^ d * (r.map fun t => (t.1 : ℚ) * (t.2.map fun i => if h : i < n then x ⟨i, h⟩ else 0).prod).sum := by
    intro r
    induction r with
    | nil => intro hr; simp
    | cons t r ih =>
      intro hr
      have ht : t.2.length = d := hr t (List.mem_cons.mpr (Or.inl rfl))
      have hr2 : ∀ s ∈ r, s.2.length = d := fun s hs => hr s (List.mem_cons_of_mem t hs)
      simp only [List.map_cons, List.sum_cons, ih hr2, hprod t.2, ht]
      ring
  have hterm : ∀ (l : List ℕ) (y : Fin n → ℚ), MvPolynomial.aeval y ((l.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod) = (l.map fun i => if h : i < n then y ⟨i, h⟩ else 0).prod := by
    intro l y
    induction l with
    | nil => simp
    | cons i l ih =>
      by_cases hi : i < n <;> simp [hi, ih]
  have heval : ∀ (r : C) (y : Fin n → ℚ), MvPolynomial.aeval y (poly n r) = (r.map fun t => (t.1 : ℚ) * (t.2.map fun i => if h : i < n then y ⟨i, h⟩ else 0).prod).sum := by
    intro r y
    induction r with
    | nil =>
      have hnil : poly n ([] : C) = 0 := rfl
      rw [hnil]
      simp
    | cons t r ih =>
      have hcons : poly n (t :: r) = MvPolynomial.C t.1 * (t.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod + poly n r := rfl
      rw [hcons, map_add, map_mul, ih, hterm t.2 y]
      simp only [List.map_cons, List.sum_cons]
      congr 1 <;> simp
  have hmain : MvPolynomial.aeval (fun i => c * x i) (poly n p) = c ^ d * MvPolynomial.aeval x (poly n p) := by
    rw [heval p (fun i => c * x i), heval p x]
    exact hsum p hd
  refine ⟨hmain, fun hc => ?_⟩
  rw [hmain]
  simp [mul_eq_zero, pow_ne_zero d hc]
