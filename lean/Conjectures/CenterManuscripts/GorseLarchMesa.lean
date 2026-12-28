import Mathlib

theorem Conjectures.CenterManuscripts.GorseLarchMesa : (let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ c : ℤ × ℤ × ℤ × ℤ × ℤ, (∀ x y : ℚ, MvPolynomial.aeval ![x, y] (poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)]) = y ^ 2 + (c.1 : ℚ) * x * y + (c.2.2.1 : ℚ) * y - x ^ 3 - (c.2.1 : ℚ) * x ^ 2 - (c.2.2.2.1 : ℚ) * x - (c.2.2.2.2 : ℚ)) ∧ ({u : ℚ × ℚ | MvPolynomial.aeval ![u.1, u.2] (poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)]) = 0} = {u : ℚ × ℚ | (W ((c.1 : ℚ), (c.2.1 : ℚ), (c.2.2.1 : ℚ), (c.2.2.2.1 : ℚ), (c.2.2.2.2 : ℚ))).toAffine.Equation u.1 u.2}) ∧ (({u : ℚ × ℚ | MvPolynomial.aeval ![u.1, u.2] (poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)]) = 0}).Nonempty ↔ ∃ x y : ℚ, (W ((c.1 : ℚ), (c.2.1 : ℚ), (c.2.2.1 : ℚ), (c.2.2.2.1 : ℚ), (c.2.2.2.2 : ℚ))).toAffine.Equation x y) ∧ (({u : ℚ × ℚ | MvPolynomial.aeval ![u.1, u.2] (poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)]) = 0}).Infinite ↔ ({u : ℚ × ℚ | (W ((c.1 : ℚ), (c.2.1 : ℚ), (c.2.2.1 : ℚ), (c.2.2.2.1 : ℚ), (c.2.2.2.2 : ℚ))).toAffine.Equation u.1 u.2}).Infinite) ∧ poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)] ≠ 0 ∧ (poly (List.reverse [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)]) = poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)] ∧ poly ([(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)] ++ [(0, 4, 4), (0, 0, 5)]) = poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)]) ∧ ([(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)].length = 7 ∧ ([(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)].map Prod.snd).Nodup)) := by
  intro poly W c
  have hpoly : ∀ l : List (ℤ × ℕ × ℕ), poly l = (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum := fun l => rfl
  have heval : ∀ (e : ℤ × ℤ × ℤ × ℤ × ℤ) (x y : ℚ), MvPolynomial.aeval ![x, y] (poly [(1, 0, 2), (e.1, 1, 1), (e.2.2.1, 0, 1), (-1, 3, 0), (-e.2.1, 2, 0), (-e.2.2.2.1, 1, 0), (-e.2.2.2.2, 0, 0)]) = y ^ 2 + (e.1 : ℚ) * x * y + (e.2.2.1 : ℚ) * y - x ^ 3 - (e.2.1 : ℚ) * x ^ 2 - (e.2.2.2.1 : ℚ) * x - (e.2.2.2.2 : ℚ) := by
    intro e x y
    simp [hpoly] <;> push_cast <;> ring
  have heq : ∀ x y : ℚ, (W ((c.1 : ℚ), (c.2.1 : ℚ), (c.2.2.1 : ℚ), (c.2.2.2.1 : ℚ), (c.2.2.2.2 : ℚ))).toAffine.Equation x y ↔ y ^ 2 + (c.1 : ℚ) * x * y + (c.2.2.1 : ℚ) * y = x ^ 3 + (c.2.1 : ℚ) * x ^ 2 + (c.2.2.2.1 : ℚ) * x + (c.2.2.2.2 : ℚ) := by
    intro x y
    rw [WeierstrassCurve.Affine.equation_iff]
  have hset : {u : ℚ × ℚ | MvPolynomial.aeval ![u.1, u.2] (poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)]) = 0} = {u : ℚ × ℚ | (W ((c.1 : ℚ), (c.2.1 : ℚ), (c.2.2.1 : ℚ), (c.2.2.2.1 : ℚ), (c.2.2.2.2 : ℚ))).toAffine.Equation u.1 u.2} := by
    ext u
    simp only [Set.mem_ofPred_eq]
    rw [heval c u.1 u.2, heq u.1 u.2]
    constructor <;> intro h <;> linarith
  have hnon : ({u : ℚ × ℚ | MvPolynomial.aeval ![u.1, u.2] (poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)]) = 0}).Nonempty ↔ ∃ x y : ℚ, (W ((c.1 : ℚ), (c.2.1 : ℚ), (c.2.2.1 : ℚ), (c.2.2.2.1 : ℚ), (c.2.2.2.2 : ℚ))).toAffine.Equation x y := by
    constructor
    · rintro ⟨u, hu⟩
      have hu2 : u ∈ {u : ℚ × ℚ | (W ((c.1 : ℚ), (c.2.1 : ℚ), (c.2.2.1 : ℚ), (c.2.2.2.1 : ℚ), (c.2.2.2.2 : ℚ))).toAffine.Equation u.1 u.2} := hset ▸ hu
      exact ⟨u.1, u.2, hu2⟩
    · rintro ⟨x, y, h⟩
      refine ⟨(x, y), ?_⟩
      rw [hset]
      exact h
  have hinf : ({u : ℚ × ℚ | MvPolynomial.aeval ![u.1, u.2] (poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)]) = 0}).Infinite ↔ ({u : ℚ × ℚ | (W ((c.1 : ℚ), (c.2.1 : ℚ), (c.2.2.1 : ℚ), (c.2.2.2.1 : ℚ), (c.2.2.2.2 : ℚ))).toAffine.Equation u.1 u.2}).Infinite := by
    rw [hset]
  have hne : poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)] ≠ 0 := by
    intro hzero
    have h0 : MvPolynomial.aeval ![(0 : ℚ), (0 : ℚ)] (poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)]) = 0 := by
      rw [hzero]
      simp
    have h1 : MvPolynomial.aeval ![(0 : ℚ), (1 : ℚ)] (poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)]) = 0 := by
      rw [hzero]
      simp
    have h2 : MvPolynomial.aeval ![(0 : ℚ), (2 : ℚ)] (poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)]) = 0 := by
      rw [hzero]
      simp
    rw [heval c 0 0] at h0
    rw [heval c 0 1] at h1
    rw [heval c 0 2] at h2
    linarith
  have hrev : poly (List.reverse [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)]) = poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)] := by
    have hlist : List.reverse [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)] = [(-c.2.2.2.2, 0, 0), (-c.2.2.2.1, 1, 0), (-c.2.1, 2, 0), (-1, 3, 0), (c.2.2.1, 0, 1), (c.1, 1, 1), (1, 0, 2)] := rfl
    rw [hlist]
    simp [hpoly] <;> ring
  have happ : poly ([(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)] ++ [(0, 4, 4), (0, 0, 5)]) = poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)] := by
    simp [hpoly] <;> ring
  have hnodup : ([(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)].map Prod.snd).Nodup := by
    show ([(0, 2), (1, 1), (0, 1), (3, 0), (2, 0), (1, 0), (0, 0)] : List (ℕ × ℕ)).Nodup
    decide
  exact ⟨heval c, hset, hnon, hinf, hne, ⟨hrev, happ⟩, ⟨rfl, hnodup⟩⟩
