import Mathlib

import Conjectures.CenterManuscripts.HqqIntegerCompiler
import Conjectures.CenterManuscripts.HqqIntegerSource

theorem Conjectures.CenterManuscripts.HqqUndecidableFromIntegerDefinition : ((∃ m : ℕ, ∃ P : MvPolynomial (Fin (m+1)) ℤ, ∀ q : ℚ, ((∃ w : (Fin m → ℚ), MvPolynomial.aeval (Fin.cons q w : Fin (m+1) → ℚ) P = 0) ↔ ∃ z : ℤ, (z:ℚ) = q)) → (¬ ComputablePred (fun d : ℕ × List (ℤ × List ℕ) => ∃ x : Fin d.1 → ℚ, MvPolynomial.aeval x ((d.2.map fun t => MvPolynomial.C t.1 * (t.2.map fun i => if h : i < d.1 then (MvPolynomial.X (⟨i,h⟩ : Fin d.1) : MvPolynomial (Fin d.1) ℤ) else 0).prod).sum) = 0))) := by
  classical
  rintro ⟨m, P, hP⟩ hQ
  obtain ⟨f, hf, hr⟩ := Conjectures.CenterManuscripts.HqqIntegerCompiler m P hP
  let V : ℕ → Prop := fun n => (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code n) 0).Dom
  have hv : REPred V :=
    (Nat.Partrec.Code.eval_part.comp (Computable.ofNat Nat.Partrec.Code) (Computable.const 0)).dom_re
  obtain ⟨g, hg, he⟩ := Conjectures.CenterManuscripts.HqqIntegerSource V hv
  apply ComputablePred.halting_problem 0
  refine ComputablePred.computable_of_manyOneReducible ?_ hQ
  let t := fun d : ℕ × List (ℤ × List ℕ) => (d.1 * (m+1), f d)
  have ht : Primrec t := (Primrec.nat_mul.comp Primrec.fst (Primrec.const (m + 1))).pair hf
  refine ⟨_, ht.to_comp.comp (hg.comp Computable.encode), ?_⟩
  intro c
  have h := (he (Encodable.encode c)).trans (hr (g (Encodable.encode c)))
  dsimp only [V] at h
  rw [Denumerable.ofNat_encode] at h
  exact h
