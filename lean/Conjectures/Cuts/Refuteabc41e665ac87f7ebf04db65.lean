import Mathlib
import Conjectures.Cuts.Refuteabc41e665ac87f7ebf04db65.Family

/- Adapted from the proof by kent234535, Left to Solve PR 396532.
   https://github.com/lefttosolve2/open-math-agents/pull/396532
   Revision eb8d500bdd6cbdc9129d2c4b7875a22bc0e632b9.
   Copyright 2026 Guillaume Baud and the Left to Solve contributors.
   Model declarations from google-deepmind/formal-conjectures,
   Copyright 2025 The Formal Conjectures Authors.
   Apache License 2.0. See LICENSE in the repository root.
   https://www.apache.org/licenses/LICENSE-2.0
   Changes for Goldbach by nero-oss: split modules, isolate the model,
   retain the integral scaling witness and use the frozen pair statement. -/

open EllipticCurveRank Family22

theorem Conjectures.Cuts.Refuteabc41e665ac87f7ebf04db65 : ¬ (by
  classical
  exact
    let good := fun E : ℤ × ℤ => (∀ p : ℕ, p.Prime → ¬ ((p ^ 4 : ℤ) ∣ E.1 ∧ (p ^ 6 : ℤ) ∣ E.2)) ∧ 4 * E.1 ^ 3 + 27 * E.2 ^ 2 ≠ 0
    let rank := fun E : ℤ × ℤ => Module.finrank ℤ (WeierstrassCurve.Affine.Point ({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := E.1, a₆ := E.2} : WeierstrassCurve.Affine ℚ))
    Set.Finite {E : ℤ × ℤ | good E ∧ 21 < rank E}) := by
  classical
  intro hf
  have hfull : Set.Finite {E : RatEllipticCurve | 21 < E.rank} := by
    apply (hf.preimage coords_injective.injOn).subset
    intro E he
    exact ⟨⟨E.reduced,E.Δ_ne_zero⟩,he⟩
  have h : (⋃ E ∈ {E : RatEllipticCurve | 21 < E.rank},
      (↑(fibre E).roots.toFinset : Set ℤ)).Finite :=
    hfull.biUnion (fun E _ => (fibre E).roots.toFinset.finite_toSet)
  apply Set.infinite_range_of_injective param_inj (h.subset ?_)
  rintro _ ⟨n,rfl⟩
  obtain ⟨E,hE,_,hr,_⟩ := family n
  exact Set.mem_iUnion₂.mpr ⟨E,hE,Multiset.mem_toFinset.mpr hr⟩
