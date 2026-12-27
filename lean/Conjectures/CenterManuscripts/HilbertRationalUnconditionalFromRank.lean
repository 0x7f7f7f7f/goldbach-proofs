import Mathlib
import Conjectures.CenterManuscripts.PlaneDecisionFromTables
import Conjectures.CenterManuscripts.HilbertRationalHighList
import Conjectures.CenterManuscripts.HilbertOneQueryList.VendorPlaneCandidateTables
import Conjectures.CenterManuscripts.HilbertRationalUnconditionalFromRank.Detector

theorem Conjectures.CenterManuscripts.HilbertRationalUnconditionalFromRank : ((∃ r : (ℚ × ℚ × ℚ × ℚ × ℚ) → ℕ, Computable r ∧ ∀ a, ∀ [h : (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).IsElliptic], r a = Module.finrank ℤ (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).toAffine.Point) → ((∃ a : List (ℤ × ℕ × ℕ) → Option (List (ℚ × ℚ)), Computable a ∧ ∀ l, (a l = none ↔ {u : ℚ × ℚ | MvPolynomial.aeval ![u.1, u.2] ((l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum) = 0}.Infinite) ∧ (∀ v, a l = some v → v.Nodup ∧ (∀ u, u ∈ v ↔ u ∈ {u : ℚ × ℚ | MvPolynomial.aeval ![u.1, u.2] ((l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum) = 0}))) ∧ (∃ b : List (ℤ × ℕ × ℕ) → Bool, Computable b ∧ ∀ l, (b l = true ↔ {u : ℚ × ℚ | MvPolynomial.aeval ![u.1, u.2] ((l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum) = 0}.Nonempty)))) := by
  intro rankAlgorithm
  have highList := Conjectures.CenterManuscripts.HilbertRationalHighList
  exact Conjectures.CenterManuscripts.PlaneDecisionFromTables
    (Conjectures.CenterManuscripts.HilbertRationalUnconditionalFromRank.Detector rankAlgorithm highList)
    (HilbertVendor.PlaneCandidateTables highList)
