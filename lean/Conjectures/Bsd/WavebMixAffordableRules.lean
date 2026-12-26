import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

open Conjectures.Bsd
open Conjectures.Bsd.MegaC14C15
open scoped Quaternion

theorem Conjectures.Bsd.WavebMixAffordableRules :
    ((∀ [Conjectures.Bsd.MegaC14C15.Coh.Affordable.API] {W : Conjectures.Bsd.SeedC03.Coh} [W.Metric] [W.Strict] [W.TensorCompat], Conjectures.Bsd.MegaC14C15.Coh.Affordable.Rules W) ∧ (∀ (W : Conjectures.Bsd.SeedC03.Coh) [W.Metric] [Conjectures.Bsd.MegaC14C15.Coh.Affordable.Rules W] {A : W.C.Ob} {X : (Conjectures.Bsd.MegaC14C15.Sheet.Back W.G).Cut} {t : ℝ}, (Conjectures.Bsd.MegaC14C15.Coh.Regular W A X → (Conjectures.Bsd.MegaC14C15.Coh.Affordable W A t X ↔ (W.D (Conjectures.Bsd.MegaC14C15.Coh.bpre W A X)).H t = 0)) ∧ (W.Semi A t → Conjectures.Bsd.MegaC14C15.Coh.Affordable W A t (Conjectures.Bsd.MegaC14C15.Coh.H W A).full) ∧ (Conjectures.Bsd.MegaC14C15.Coh.Free W A X → Conjectures.Bsd.MegaC14C15.Coh.Affordable W A 0 X)) ∧ (∀ (W : Conjectures.Bsd.SeedC03.Coh) [W.Metric] [Conjectures.Bsd.MegaC14C15.Coh.Affordable.Rules W] {A B : W.C.Ob} {X Y : (Conjectures.Bsd.MegaC14C15.Sheet.Back W.G).Cut} {t u : ℝ} {f : (Conjectures.Bsd.MegaC14C15.Sheet.Back W.C).Arr}, (Conjectures.Bsd.MegaC14C15.Coh.Affordable W A t X → W.Bundle B → Conjectures.Bsd.SeedC03.Sheet.Arr.On f (Conjectures.Bsd.MegaC14C15.Sheet.obBack A) (Conjectures.Bsd.MegaC14C15.Sheet.obBack B) → Conjectures.Bsd.MegaC14C15.Coh.Affordable W B t ((Conjectures.Bsd.MegaC14C15.Coh.Harr W f).map X)) ∧ (Conjectures.Bsd.MegaC14C15.Coh.Affordable W A t X → Conjectures.Bsd.MegaC14C15.Coh.Affordable W B u Y → Conjectures.Bsd.MegaC14C15.Coh.Affordable W (A * B) (t + u) (X * Y)) ∧ (Conjectures.Bsd.MegaC14C15.Coh.Affordable W A t X → Conjectures.Bsd.MegaC14C15.Coh.Affordable W A t Y → Conjectures.Bsd.MegaC14C15.Coh.Affordable W A t (X ⊔ Y))) ∧ ∀ {T : Conjectures.Bsd.SeedEcTower.Tower} {W : Conjectures.Bsd.SeedC03.Coh} {a : ℕ} [W.Here] (Ps : Conjectures.Bsd.SeedC04.GoodSet) (gs : Conjectures.Bsd.MegaC14C15.GaugeSpec T.E) (M : Conjectures.Bsd.MegaC14C15.Mix T W a) (p : Nat.Primes) (C : ℝ) (post : Fin a → Conjectures.Bsd.MegaC14C15.Mix.Post a), Conjectures.Bsd.LowerWaveBV1.ReturnsPostWitness Ps gs M p C post → p ∈ Ps ∧ ∃ R > C, ∃ c : Fin a → ℤ, ∀ i, C * R < (c i : ℝ) ^ 2 ∧ M.Returns gs (W.place (some p)) R (c i) (post i)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ W _ _ _
    exact MegaC14C15.Coh.Affordable.API.rules
  · intro W _ _ A X t
    have h : MegaC14C15.Coh.Affordable.Rules W := inferInstance
    exact ⟨fun hr => h.slope hr, fun hs => h.semi hs, fun hf => h.free hf⟩
  · intro W _ _ A B X Y t u f
    have h : MegaC14C15.Coh.Affordable.Rules W := inferInstance
    exact ⟨fun ha hb hon => h.map ha hb hon,
      fun ha hb => h.mul ha hb, fun ha hb => h.sup ha hb⟩
  · intro T W a _ Ps gs M p C post h
    exact ⟨h.mem_good, h.exists_scale⟩
