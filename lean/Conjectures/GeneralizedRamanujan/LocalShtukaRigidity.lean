import Conjectures.GeneralizedRamanujan.LocalShtukaRigidity.LoopLattices

open ResearchSupport.Defs.Ramanujan.C3.Disc

/-- EDGE II Appendix A, lines 266-278. Rigidity for trivialized local shtuka chains
over nilpotent thickenings in equal characteristic. -/
theorem Conjectures.GeneralizedRamanujan.LocalShtukaRigidity :
  (by
  classical
  exact ∀ (k : Type) [Field k] [Fintype k] (R : Type) [CommRing R] [Algebra k R] (H : Type) [CommRing H] [HopfAlgebra (PowerSeries k) H] (I : Ideal R), IsNilpotent I → let U := Localization.Away (PowerSeries.X : PowerSeries R); let V := Localization.Away (PowerSeries.X : PowerSeries (R ⧸ I)); let G := WithConv (H →ₐ[PowerSeries k] U); let D := WithConv (H →ₐ[PowerSeries k] V); ∃ (s : U →ₐ[PowerSeries k] U) (t : V →ₐ[PowerSeries k] V) (r : U →ₐ[PowerSeries k] V), (∀ f : PowerSeries R, s (algebraMap (PowerSeries R) U f) = algebraMap (PowerSeries R) U (PowerSeries.map (FiniteField.frobeniusAlgHom k R).toRingHom f)) ∧ (∀ f : PowerSeries (R ⧸ I), t (algebraMap (PowerSeries (R ⧸ I)) V f) = algebraMap (PowerSeries (R ⧸ I)) V (PowerSeries.map (FiniteField.frobeniusAlgHom k (R ⧸ I)).toRingHom f)) ∧ (∀ f : PowerSeries R, r (algebraMap (PowerSeries R) U f) = algebraMap (PowerSeries (R ⧸ I)) V (PowerSeries.map (Ideal.Quotient.mkₐ k I).toRingHom f)) ∧ let red := fun g : G => WithConv.toConv (r.comp (WithConv.ofConv g)); ∀ (d : ℕ) (a b : Fin d → G) (y : Fin (d+1) → D), (∀ i, red (b i) * y i.castSucc = y i.succ * red (a i)) → y (Fin.last d) = WithConv.toConv (t.comp (WithConv.ofConv (y 0))) → ∃! x : Fin (d+1) → G, ((∀ i, b i * x i.castSucc = x i.succ * a i) ∧ x (Fin.last d) = WithConv.toConv (s.comp (WithConv.ofConv (x 0)))) ∧ red ∘ x = y) := by
  intro k _ _ R _ _ H _ _ I h
  refine ⟨loopFrob k R,loopFrob k (R ⧸ I),punctMap (Ideal.Quotient.mkₐ k I),
    frob_inclusion k R,frob_inclusion k (R ⧸ I),punct_inc (Ideal.Quotient.mkₐ k I),?_⟩
  intro red d a b y hy ht
  exact nilpotent_chain_rigidity k H I h a b y ⟨hy,ht⟩
