import Conjectures.GeneralizedRamanujan.LocalShtukaTower.AnalyticChain
import Conjectures.GeneralizedRamanujan.LocalShtukaRigidity

open ResearchSupport.Defs.Ramanujan.C3.Disc

/-- EDGE II Appendix A. Unique coherent lifts of a chain quasi-isogeny. -/
theorem Conjectures.GeneralizedRamanujan.LocalShtukaTower :
  (by
  classical
  exact ∀ (k : Type) [Field k] [Fintype k] (R : Type) [CommRing R] [Algebra k R] (H : Type) [CommRing H] [HopfAlgebra (PowerSeries k) H] (I : Ideal R) (d : ℕ), let A := fun n : ℕ => R ⧸ I^(n+1); let G := fun n => ResearchSupport.Defs.Ramanujan.C3.Disc.Loop k (A n) H; let C := fun (l : ℕ) (u : ∀ n, Fin l → G n) => ∀ {m n : ℕ} (e : m ≤ n) i, ResearchSupport.Defs.Ramanujan.C3.Disc.changeBase (Ideal.Quotient.factorₐ k (show I^(n+1) ≤ I^(m+1) from Ideal.pow_le_pow_right (Nat.succ_le_succ e))) H (u n i) = u m i; ∀ (a b : ∀ n, Fin d → G n), C d a → C d b → ∀ y : Fin (d+1) → G 0, ResearchSupport.Defs.Ramanujan.C3.Disc.IsChainQuasi (ResearchSupport.Defs.Ramanujan.C3.Disc.τ k (A 0) H) (a 0) (b 0) y → ∃! x : ∀ n, Fin (d+1) → G n, C (d+1) x ∧ x 0 = y ∧ ∀ n, ResearchSupport.Defs.Ramanujan.C3.Disc.IsChainQuasi (ResearchSupport.Defs.Ramanujan.C3.Disc.τ k (A n) H) (a n) (b n) (x n)) := by
  intro k _ _ R _ _ H _ _ I d A G C a b ha hb y hy
  exact lift_chain_tower (I := I) (k := k) (H := H) (a := a) (b := b) (y := y) ha hb hy
