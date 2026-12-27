import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

open Conjectures.Bsd
open Conjectures.Bsd.MegaC14C15
open scoped Quaternion

theorem Conjectures.Bsd.WavebMixBillBudgetFields :
    ((∀ (d e : Conjectures.Bsd.MegaC14C15.Bill) (f : ℝ → ℝ → ℝ) (z : f 0 0 = 0) (r q : Conjectures.Bsd.SeedC03.RP) (v : Conjectures.Bsd.SeedC03.Abs r) (x : Conjectures.Bsd.SeedC03.KB) (g : Conjectures.Bsd.SeedC03.Ground), (Conjectures.Bsd.MegaC14C15.Bill.zip f z d e) v = f (d v) (e v) ∧ (Conjectures.Bsd.MegaC14C15.Bill.atRP r) v = 1 ∧ (q ≠ r → ∀ u : Conjectures.Bsd.SeedC03.Abs q, (Conjectures.Bsd.MegaC14C15.Bill.atRP r) u = 0) ∧ d.deg = ∑' r, d.localDeg r ∧ (Conjectures.Bsd.MegaC14C15.Budget.Covers d x ↔ ∀ ⦃r : Conjectures.Bsd.SeedC03.RP⦄ (v : Conjectures.Bsd.SeedC03.Abs r), v.abs x ≤ Real.exp (d v)) ∧ (Conjectures.Bsd.MegaC14C15.Bill.Over d g ↔ ∀ ⦃r : Conjectures.Bsd.SeedC03.RP⦄ ⦃v w : Conjectures.Bsd.SeedC03.Abs r⦄, Conjectures.Bsd.MegaC14C15.Ground.Same g v w → d v = d w)) ∧ (∀ (D : ℕ), Conjectures.Bsd.MegaC14C15.Budget.dsq D = (D : ℝ) ^ 2) ∧ ∀ {m n : ℕ → Type} (A : ∀ D, Matrix (m D) (n D) Conjectures.Bsd.SeedC03.KB) (D : ℕ), Conjectures.Bsd.MegaC14C15.Budget.entries A D = {x | ∃ i j, A D i j = x}) := by
  refine ⟨?_, fun D => rfl, fun A D => rfl⟩
  intro d e f z r q v x g
  refine ⟨rfl, ?_, ?_, rfl, Iff.rfl, Iff.rfl⟩
  · show (if r = r then (1 : ℝ) else 0) = 1
    rw [if_pos rfl]
  · intro hq u
    show (if q = r then (1 : ℝ) else 0) = 0
    rw [if_neg hq]
