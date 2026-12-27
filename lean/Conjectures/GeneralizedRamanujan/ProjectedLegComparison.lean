import Conjectures.GeneralizedRamanujan.ProjectedLegComparison.LocalBridge
import Conjectures.GeneralizedRamanujan.ExcursionMinimalQuotient
import Conjectures.GeneralizedRamanujan.NeutralHeckeEmbedding
import Conjectures.GeneralizedRamanujan.LeviParameterTransport.LocalInductionSteps

open ResearchSupport.Defs.Ramanujan.C3

/-- EDGE II Appendix A.1, IV C3. Compare all words on the projected copy. -/
theorem Conjectures.GeneralizedRamanujan.ProjectedLegComparison :
  (by
  classical
  exact ∀ (F : Type) [Field F] (m ℓ : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (B : ResearchSupport.Defs.Ramanujan.C3.MatrixFrame F m) (v : ResearchSupport.Defs.Ramanujan.C3.Place F) (p : ResearchSupport.Defs.Ramanujan.C3.PlaceLift v) (s : ResearchSupport.Defs.Ramanujan.C3.GlobalLabel F ℓ ι B) (U M : Type) [AddCommGroup U] [Module ℂ U] [AddCommGroup M] [Module ℂ M] (j : M →ₗ[ℂ] U) (H : Type) [Group H] [TopologicalSpace H] (Y : ResearchSupport.Defs.Ramanujan.C3.SmoothModule H) (Z : ResearchSupport.Defs.Ramanujan.C3.ExcursionWord p.weil B.G B.J → ResearchSupport.Defs.Ramanujan.C3.BernsteinOperator H), letI := Y.add; letI := Y.linear; ∀ (S : ∀ n, ResearchSupport.Defs.Ramanujan.C3.WordComparison.LegMaps Y.V p.weil B.G B.J n) (T : ∀ n, ResearchSupport.Defs.Ramanujan.C3.WordComparison.LegMaps U (Field.absoluteGaloisGroup F) B.G B.J n) (Q : ResearchSupport.Defs.Ramanujan.C3.LocalWD p.frame (ResearchSupport.Defs.Ramanujan.C3.localDual B p)) (f : M →ₗ[ℂ] Y.V), (∀ i, (Z i).op Y = ResearchSupport.Defs.Ramanujan.C3.WordComparison.wordOperator S i) → ResearchSupport.Defs.Ramanujan.C3.CompatibleAtLevel (ResearchSupport.Defs.Ramanujan.C3.WordComparison.wordOperator T) j s → ResearchSupport.Defs.Ramanujan.C3.LocalWordTest Z Y Q → (∀ P : Module.End ℂ U, ResearchSupport.Defs.Ramanujan.C3.JointProjection (ResearchSupport.Defs.Ramanujan.C3.WordComparison.wordOperator T) (ResearchSupport.Defs.Ramanujan.C3.jointValue s.σ) P → ∃ L : Y.V →ₗ[ℂ] U, (∀ x, L (f x) = P (j x)) ∧ ∀ n C, letI := (S n).add C; letI := (S n).linear C; letI := (T n).add C; letI := (T n).linear C; ∃ t : (S n).M C →ₗ[ℂ] (T n).M C, (∀ x, t ((S n).create C x) = (T n).create C (L x)) ∧ (∀ g y, t ((S n).act C g y) = (T n).act C (p.toGlobal ∘ g) (t y)) ∧ ∀ y, (T n).annihilate C (t y) = L ((S n).annihilate C y)) → ResearchSupport.Defs.Ramanujan.C3.jointValue (J := B.J) Q.r = ResearchSupport.Defs.Ramanujan.C3.jointValue (s.σ.comp p.toGlobal)) := by
  intro F _ m ℓ _ ι B v p s U M _ _ _ _ j H _ _ Y Z S T Q f hz ho ht hc
  exact joint_from_legs p Y Z S T hz ho Q ht f hc
