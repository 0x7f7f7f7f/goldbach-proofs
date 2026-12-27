import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

open Conjectures.Bsd
open Conjectures.Bsd.MegaC14C15
open scoped Quaternion

theorem Conjectures.Bsd.WavebMixThmClassFields :
    ((∀ [Conjectures.Bsd.MegaC14C15.Mix.ReturnsThm] {T : Conjectures.Bsd.SeedEcTower.Tower} [T.Laws] [T.Levels] [T.Bridge] {W : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.MegaC14C15.Coh.Coords W] [W.TorComplete] [W.Scaled] (Ps : Conjectures.Bsd.SeedC04.GoodSet) [Conjectures.Bsd.MegaC14C15.Coh.RRegular W Ps] {a : ℕ} (gs : Conjectures.Bsd.MegaC14C15.GaugeSpec T.E) (hd : Conjectures.Bsd.MegaC14C15.HorizontalData W T.E) (bm : Conjectures.Bsd.MegaC14C15.BaseMultSpec T) (M : Conjectures.Bsd.MegaC14C15.Mix T W a) [Conjectures.Bsd.MegaC14C15.Mix.Core M gs hd bm] [Conjectures.Bsd.MegaC14C15.Mix.Energy M] [Conjectures.Bsd.MegaC14C15.Mix.Transfer M gs] [Conjectures.Bsd.MegaC14C15.Mix.Translates gs M Ps] [Conjectures.Bsd.MegaC14C15.Mix.Restores M] (cfg : Conjectures.Bsd.MegaC14C15.C15.Final T W Ps a) {p : Nat.Primes} (hp : p ∈ Ps) (C : ℝ) (post : Fin a → Conjectures.Bsd.MegaC14C15.Mix.Post a) (dir : ∀ i, (post i).lane.1 = i), ∃ R > C, ∃ c : Fin a → ℤ, ∀ i, C * R < (c i : ℝ) ^ 2 ∧ M.Returns gs (W.place (some p)) R (c i) (post i)) ∧ (∀ [Conjectures.Bsd.MegaC14C15.Mix.PropagationThm] {T : Conjectures.Bsd.SeedEcTower.Tower} {W : Conjectures.Bsd.SeedC03.Coh} {a : ℕ} [T.Laws] [Conjectures.Bsd.MegaC14C15.Coh.Zonal W] (gs : Conjectures.Bsd.MegaC14C15.GaugeSpec T.E) (M : Conjectures.Bsd.MegaC14C15.Mix T W a) [Conjectures.Bsd.MegaC14C15.Mix.Laws M] [Conjectures.Bsd.MegaC14C15.Mix.Action M gs] [Conjectures.Bsd.MegaC14C15.Mix.Energy M] [Conjectures.Bsd.MegaC14C15.Mix.Transfer M gs] [Conjectures.Bsd.MegaC14C15.Mix.Restores M], M.Propagates gs) ∧ (∀ [Conjectures.Bsd.MegaC14C15.Mix.Independence] {T : Conjectures.Bsd.SeedEcTower.Tower} {W : Conjectures.Bsd.SeedC03.Coh} {a : ℕ} [T.Laws] [T.Levels] [T.Bridge] [Conjectures.Bsd.MegaC14C15.Coh.Coords W] (gs : Conjectures.Bsd.MegaC14C15.GaugeSpec T.E) (hd : Conjectures.Bsd.MegaC14C15.HorizontalData W T.E) (bm : Conjectures.Bsd.MegaC14C15.BaseMultSpec T) (M : Conjectures.Bsd.MegaC14C15.Mix T W a) [Conjectures.Bsd.MegaC14C15.Mix.Core M gs hd bm] [Conjectures.Bsd.MegaC14C15.Mix.Energy M] [Conjectures.Bsd.MegaC14C15.Mix.Transfer M gs], 0 < a → M.Supported gs → ∃ P : Fin a → T.E.Point ℚ, ∀ v : Fin a → ℤ, (∑ i, v i • P i) = 0 → v = 0) ∧ ∀ [Conjectures.Bsd.MegaC14C15.C15.Stage] {T : Conjectures.Bsd.SeedEcTower.Tower} [T.Laws] [T.Levels] [T.Bridge] {W : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.MegaC14C15.Coh.Coords W] [W.TorComplete] [W.Scaled] (Ps : Conjectures.Bsd.SeedC04.GoodSet) [Conjectures.Bsd.MegaC14C15.Coh.RRegular W Ps] {a : ℕ} (gs : Conjectures.Bsd.MegaC14C15.GaugeSpec T.E) (hd : Conjectures.Bsd.MegaC14C15.HorizontalData W T.E) (bm : Conjectures.Bsd.MegaC14C15.BaseMultSpec T) (M : Conjectures.Bsd.MegaC14C15.Mix T W a) [Conjectures.Bsd.MegaC14C15.Mix.Core M gs hd bm] [Conjectures.Bsd.MegaC14C15.Mix.Energy M] [Conjectures.Bsd.MegaC14C15.Mix.Transfer M gs] [Conjectures.Bsd.MegaC14C15.Mix.Translates gs M Ps], Conjectures.Bsd.MegaC14C15.C15.Final T W Ps a → ∃ P : Fin a → T.E.Point ℚ, ∀ v : Fin a → ℤ, (∑ i, v i • P i) = 0 → v = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ T _ _ _ W _ _ _ Ps _ a gs hd bm M _ _ _ _ _ cfg p hp C
      post dir
    exact MegaC14C15.Mix.ReturnsThm.simultaneous gs hd bm M cfg hp C
      post dir
  · intro _ T W a _ _ gs M _ _ _ _ _
    exact MegaC14C15.Mix.PropagationThm.propagates gs M
  · intro _ T W a _ _ _ _ gs hd bm M _ _ _ ha hsupp
    exact MegaC14C15.Mix.Independence.independent gs hd bm M ha hsupp
  · intro _ T _ _ _ W _ _ _ Ps _ a gs hd bm M _ _ _ _ hfinal
    exact MegaC14C15.C15.Stage.points Ps gs hd bm M hfinal
