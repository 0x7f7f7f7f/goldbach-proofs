import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

open Conjectures.Bsd
open Conjectures.Bsd.MegaC14C15
open scoped Quaternion

theorem Conjectures.Bsd.WavebMixSimultaneousReturns :
    ((∀ [Conjectures.Bsd.LowerWaveBV1.SimultaneousReturnsTheory] {T : Conjectures.Bsd.SeedEcTower.Tower} [T.Laws] [T.Levels] [T.Bridge] {W : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.MegaC14C15.Coh.Coords W] [W.TorComplete] [W.Scaled] {Ps : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.MegaC14C15.Coh.RRegular W Ps] {a : ℕ} (gs : Conjectures.Bsd.MegaC14C15.GaugeSpec T.E) (hd : Conjectures.Bsd.MegaC14C15.HorizontalData W T.E) (bm : Conjectures.Bsd.MegaC14C15.BaseMultSpec T) (M : Conjectures.Bsd.MegaC14C15.Mix T W a) [Conjectures.Bsd.MegaC14C15.Mix.Core M gs hd bm] [Conjectures.Bsd.MegaC14C15.Mix.Energy M] [Conjectures.Bsd.MegaC14C15.Mix.Transfer M gs] [Conjectures.Bsd.MegaC14C15.Mix.Translates gs M Ps] [Conjectures.Bsd.MegaC14C15.Mix.Restores M] (cfg : Conjectures.Bsd.MegaC14C15.C15.Final T W Ps a) {p : Nat.Primes} (hp : p ∈ Ps) (C : ℝ) (post : Fin a → Conjectures.Bsd.MegaC14C15.Mix.Post a) (dir : ∀ i, (post i).lane.1 = i), Conjectures.Bsd.LowerWaveBV1.ReturnsPostWitness Ps gs M p C post ∧ p ∈ Ps ∧ ∃ R > C, ∃ c : Fin a → ℤ, ∀ i, C * R < (c i : ℝ) ^ 2 ∧ M.Returns gs (W.place (some p)) R (c i) (post i)) ∧ (Conjectures.Bsd.LowerWaveBV1.GlueReturnsThm ↔ ∀ [Conjectures.Bsd.LowerWaveBV1.SimultaneousReturnsTheory], Conjectures.Bsd.MegaC14C15.Mix.ReturnsThm)) := by
  refine ⟨?_, Iff.rfl⟩
  · intro _ T _ _ _ W _ _ _ Ps _ a gs hd bm M _ _ _ _ _ cfg p hp C post dir
    have hw := LowerWaveBV1.SimultaneousReturnsTheory.witness
      gs hd bm M cfg hp C post dir
    exact ⟨hw, hw.mem_good, hw.exists_scale⟩
