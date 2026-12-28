import Mathlib

theorem Conjectures.CenterManuscripts.FoxgloveHollow : (let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ c : ℤ × ℤ × ℤ × ℤ × ℤ, (poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)] = MvPolynomial.X 1 ^ 2 + MvPolynomial.C c.1 * MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.C c.2.2.1 * MvPolynomial.X 1 - MvPolynomial.X 0 ^ 3 - MvPolynomial.C c.2.1 * MvPolynomial.X 0 ^ 2 - MvPolynomial.C c.2.2.2.1 * MvPolynomial.X 0 - MvPolynomial.C c.2.2.2.2) ∧ (MvPolynomial.aeval ![0, 0] (poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)]) = - (c.2.2.2.2 : ℚ) ∧ MvPolynomial.aeval ![1, 0] (poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)]) = -1 - (c.2.1 : ℚ) - (c.2.2.2.1 : ℚ) - (c.2.2.2.2 : ℚ) ∧ MvPolynomial.aeval ![2, 0] (poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)]) = -8 - 4 * (c.2.1 : ℚ) - 2 * (c.2.2.2.1 : ℚ) - (c.2.2.2.2 : ℚ) ∧ MvPolynomial.aeval ![0, 1] (poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)]) = 1 + (c.2.2.1 : ℚ) - (c.2.2.2.2 : ℚ) ∧ MvPolynomial.aeval ![0, 2] (poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)]) = 4 + 2 * (c.2.2.1 : ℚ) - (c.2.2.2.2 : ℚ) ∧ MvPolynomial.aeval ![1, 1] (poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)]) = (c.1 : ℚ) + (c.2.2.1 : ℚ) - (c.2.1 : ℚ) - (c.2.2.2.1 : ℚ) - (c.2.2.2.2 : ℚ)) ∧ (∀ d : ℤ × ℤ × ℤ × ℤ × ℤ, poly [(1, 0, 2), (d.1, 1, 1), (d.2.2.1, 0, 1), (-1, 3, 0), (-d.2.1, 2, 0), (-d.2.2.2.1, 1, 0), (-d.2.2.2.2, 0, 0)] = poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)] → d = c) ∧ ((W ((c.1 : ℚ), (c.2.1 : ℚ), (c.2.2.1 : ℚ), (c.2.2.2.1 : ℚ), (c.2.2.2.2 : ℚ))).a₁ = (c.1 : ℚ) ∧ (W ((c.1 : ℚ), (c.2.1 : ℚ), (c.2.2.1 : ℚ), (c.2.2.2.1 : ℚ), (c.2.2.2.2 : ℚ))).a₂ = (c.2.1 : ℚ) ∧ (W ((c.1 : ℚ), (c.2.1 : ℚ), (c.2.2.1 : ℚ), (c.2.2.2.1 : ℚ), (c.2.2.2.2 : ℚ))).a₃ = (c.2.2.1 : ℚ) ∧ (W ((c.1 : ℚ), (c.2.1 : ℚ), (c.2.2.1 : ℚ), (c.2.2.2.1 : ℚ), (c.2.2.2.2 : ℚ))).a₄ = (c.2.2.2.1 : ℚ) ∧ (W ((c.1 : ℚ), (c.2.1 : ℚ), (c.2.2.1 : ℚ), (c.2.2.2.1 : ℚ), (c.2.2.2.2 : ℚ))).a₆ = (c.2.2.2.2 : ℚ))) := by
  intro poly W c
  have hpoly : ∀ l : List (ℤ × ℕ × ℕ), poly l = (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum := fun l => rfl
  have heval : ∀ (e : ℤ × ℤ × ℤ × ℤ × ℤ) (x y : ℚ), MvPolynomial.aeval ![x, y] (poly [(1, 0, 2), (e.1, 1, 1), (e.2.2.1, 0, 1), (-1, 3, 0), (-e.2.1, 2, 0), (-e.2.2.2.1, 1, 0), (-e.2.2.2.2, 0, 0)]) = y ^ 2 + (e.1 : ℚ) * x * y + (e.2.2.1 : ℚ) * y - x ^ 3 - (e.2.1 : ℚ) * x ^ 2 - (e.2.2.2.1 : ℚ) * x - (e.2.2.2.2 : ℚ) := by
    intro e x y
    simp [hpoly] <;> push_cast <;> ring
  have hexp : poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)] = MvPolynomial.X 1 ^ 2 + MvPolynomial.C c.1 * MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.C c.2.2.1 * MvPolynomial.X 1 - MvPolynomial.X 0 ^ 3 - MvPolynomial.C c.2.1 * MvPolynomial.X 0 ^ 2 - MvPolynomial.C c.2.2.2.1 * MvPolynomial.X 0 - MvPolynomial.C c.2.2.2.2 := by
    simp [hpoly] <;> ring
  refine ⟨hexp, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  · rw [heval c 0 0]; ring
  · rw [heval c 1 0]; ring
  · rw [heval c 2 0]; ring
  · rw [heval c 0 1]; ring
  · rw [heval c 0 2]; ring
  · rw [heval c 1 1]; ring
  · intro d h
    have h00 := congrArg (fun p : MvPolynomial (Fin 2) ℤ => MvPolynomial.aeval ![(0 : ℚ), (0 : ℚ)] p) h
    have h01 := congrArg (fun p : MvPolynomial (Fin 2) ℤ => MvPolynomial.aeval ![(0 : ℚ), (1 : ℚ)] p) h
    have h10 := congrArg (fun p : MvPolynomial (Fin 2) ℤ => MvPolynomial.aeval ![(1 : ℚ), (0 : ℚ)] p) h
    have h20 := congrArg (fun p : MvPolynomial (Fin 2) ℤ => MvPolynomial.aeval ![(2 : ℚ), (0 : ℚ)] p) h
    have h11 := congrArg (fun p : MvPolynomial (Fin 2) ℤ => MvPolynomial.aeval ![(1 : ℚ), (1 : ℚ)] p) h
    rw [heval d 0 0, heval c 0 0] at h00
    rw [heval d 0 1, heval c 0 1] at h01
    rw [heval d 1 0, heval c 1 0] at h10
    rw [heval d 2 0, heval c 2 0] at h20
    rw [heval d 1 1, heval c 1 1] at h11
    have e1 : d.1 = c.1 := by
      exact_mod_cast (by linarith : (d.1 : ℚ) = (c.1 : ℚ))
    have e2 : d.2.1 = c.2.1 := by
      exact_mod_cast (by linarith : (d.2.1 : ℚ) = (c.2.1 : ℚ))
    have e3 : d.2.2.1 = c.2.2.1 := by
      exact_mod_cast (by linarith : (d.2.2.1 : ℚ) = (c.2.2.1 : ℚ))
    have e4 : d.2.2.2.1 = c.2.2.2.1 := by
      exact_mod_cast (by linarith : (d.2.2.2.1 : ℚ) = (c.2.2.2.1 : ℚ))
    have e6 : d.2.2.2.2 = c.2.2.2.2 := by
      exact_mod_cast (by linarith : (d.2.2.2.2 : ℚ) = (c.2.2.2.2 : ℚ))
    exact Prod.ext e1 (Prod.ext e2 (Prod.ext e3 (Prod.ext e4 e6)))
