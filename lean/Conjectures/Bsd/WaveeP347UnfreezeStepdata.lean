import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext6
import Conjectures.Bsd.ClosureExportRadcomC06StageSig
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureLowerWaveEV1

open Conjectures.Bsd.LowerWaveEV1
open scoped Quaternion

theorem Conjectures.Bsd.WaveeP347UnfreezeStepdata :
    ((Conjectures.Bsd.LowerWaveEV1.TransferPipelineTheory ↔ Conjectures.Bsd.LowerWaveEV1.TransferLiftService ∧ Conjectures.Bsd.LowerWaveEV1.TransferUnfreezeTheory) ∧ (∀ [Conjectures.Bsd.LowerWaveEV1.TransferUnfreezeTheory] (T : Conjectures.Bsd.SeedEcTower.Tower) [T.Laws] {W : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC04C06.Coords W] [W.Scaled] [W.TorComplete] [W.Dense] [W.Trimmed] [Conjectures.Bsd.RadcomC06Faithful.Monster W] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] [(Conjectures.Bsd.RadcomC06Faithful.R W P).Linear Conjectures.Bsd.SeedC03.KB] [Conjectures.Bsd.RadcomMegaC04C06.Wide W.Neutral] [(Conjectures.Bsd.RadcomMegaC04C06.neutralSheet W).Length] {K : ℝ} {s : ℕ → Finset ℕ} (Bd : ℕ → Conjectures.Bsd.SeedC03.HMat ℕ) (Y : ℕ → (Conjectures.Bsd.RadcomMegaC04C06.neutralSheet W).Ob), (∀ p : Nat.Primes, p ∈ P → Conjectures.Bsd.RadcomC06Faithful.CurveGood T.E p) → Conjectures.Bsd.LowerWaveEV1.TransferStepData s Bd (Conjectures.Bsd.RadcomMegaC04C06.neutralSheet W) Y → (∀ n, ∃ (q : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P T.E) (m : Conjectures.Bsd.TowerUnified.MarkMap T (Conjectures.Bsd.RadcomC06Faithful.R W P)), Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull q (s n) 1 K ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarked q (s n) m) → ∃ (q : ℕ → Conjectures.Bsd.RadcomC06Faithful.PacketRF W P T.E) (m : ℕ → Conjectures.Bsd.TowerUnified.MarkMap T (Conjectures.Bsd.RadcomC06Faithful.R W P)), ∀ n, Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull (q n) (s n) 1 K ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarked (q n) (s n) (m n)) ∧ (∀ {s : ℕ → Finset ℕ} {Bd : ℕ → Conjectures.Bsd.SeedC03.HMat ℕ} {N : Conjectures.Bsd.SeedC03.Sheet} [N.Length] {Y : ℕ → N.Ob}, Conjectures.Bsd.LowerWaveEV1.TransferStepData s Bd N Y → (∀ n, s n ⊆ s (n + 1)) ∧ (∀ n, (Conjectures.Bsd.SeedC04.WallDom.rat (s (n + 1) \ s n)).Valid (Bd n)) ∧ (∀ n, (Bd n).PosDefOn (s (n + 1) \ s n)) ∧ (∀ n, Conjectures.Bsd.LowerWaveEV1.hmatDiag (Bd n)) ∧ ∀ n, ((Bd n).restr (s (n + 1) \ s n)).detP * (Y n).rk = 1) ∧ ∀ {ι : Type} (A : Conjectures.Bsd.SeedC03.HMat ι), Conjectures.Bsd.LowerWaveEV1.hmatDiag A ↔ ∀ ⦃i j : ι⦄, i ≠ j → A i j = 0) := by
  refine ⟨Iff.rfl, ?_, ?_, fun A => Iff.rfl⟩
  · intro _ T _ W _ _ _ _ _ _ P _ _ _ _ K s Bd Y hgood hstep hpack
    exact TransferUnfreezeTheory.tower T Bd Y hgood hstep hpack
  · intro s Bd N _ Y h
    exact ⟨h.mono, h.valid, h.posDef, h.diag, h.norm⟩
