import Mathlib
import Conjectures.Bsd.ClosureLowerWaveFV1

open Conjectures.Bsd.LowerWaveFV1

theorem Conjectures.Bsd.WavefC09SkyBasicRegularLayer :
    (∀ {G : Conjectures.Bsd.SeedC07.QGroup} {a : ℕ} (S : Conjectures.Bsd.LowerWaveFV1.Sky G a) [Conjectures.Bsd.LowerWaveFV1.Sky.Basic S], G.Full ∧ 0 < a ∧ 0 ≤ S.C ∧ (∀ {P : Conjectures.Bsd.SeedC08.Profile G}, S.regular P → P.Lsc) ∧ (∀ p : Conjectures.Bsd.LowerWaveFV1.Packet, S.regular (Conjectures.Bsd.LowerWaveFV1.Packet.profile G p)) ∧ ∀ {P Q : Conjectures.Bsd.SeedC08.Profile G}, S.regular P → S.regular Q → P ≤ Q → ∀ {w : ℝ}, Q.mass < w → MeasureTheory.IsFiniteMeasure (S.layer w P Q) ∧ (S.layer w P Q).real Set.univ = Q.mass - P.mass ∧ MeasureTheory.Integrable id (S.layer w P Q) ∧ MeasureTheory.integral (S.layer w P Q) id = S.price w Q - S.price w P) := by
  intro G a S _
  refine ⟨Sky.Basic.full' (S := S), Sky.Basic.pos' (S := S),
    Sky.Basic.C_nonneg' (S := S), fun h => Sky.Basic.regular_lsc (S := S) h,
    fun p => Sky.Basic.regular_profile (S := S) p, ?_⟩
  intro P Q hP hQ hle w hw
  exact Sky.Basic.layer_law (S := S) hP hQ hle hw
