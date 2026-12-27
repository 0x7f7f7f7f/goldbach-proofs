import Mathlib

theorem Conjectures.CenterManuscripts.HqqUndecidableFromFixedQuartic : ((∃ n : ℕ, ∀ V : ℕ → Prop, REPred V → ∃ f : ℕ → List (ℤ × List ℕ), Computable f ∧ ∀ e : ℕ, (∀ t ∈ f e, t.2.length ≤ 4 ∧ ∀ j ∈ t.2, j < n) ∧ (V e ↔ ∃ x : Fin n → ℚ, MvPolynomial.aeval x (((f e).map fun t => MvPolynomial.C t.1 * (t.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod).sum) = 0)) → (¬ ComputablePred (fun d : ℕ × List (ℤ × List ℕ) => ∃ x : Fin d.1 → ℚ, MvPolynomial.aeval x ((d.2.map fun t => MvPolynomial.C t.1 * (t.2.map fun i => if h : i < d.1 then (MvPolynomial.X (⟨i, h⟩ : Fin d.1) : MvPolynomial (Fin d.1) ℤ) else 0).prod).sum) = 0))) := by
  classical
  rintro ⟨n, H⟩ hQ
  let V : ℕ → Prop := fun a => (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code a) 0).Dom
  have hv : REPred V :=
    (Nat.Partrec.Code.eval_part.comp (Computable.ofNat Nat.Partrec.Code) (Computable.const 0)).dom_re
  obtain ⟨f, hf, he⟩ := H V hv
  apply ComputablePred.halting_problem 0
  refine ComputablePred.computable_of_manyOneReducible ?_ hQ
  refine ⟨_, (Computable.const n).pair (hf.comp Computable.encode), ?_⟩
  intro c
  have h := (he (Encodable.encode c)).2
  dsimp only [V] at h
  rw [Denumerable.ofNat_encode] at h
  exact h
