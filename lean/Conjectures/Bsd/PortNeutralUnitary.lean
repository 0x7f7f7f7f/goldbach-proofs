import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.SplitSpine
import Conjectures.Bsd.ClosureOaiPort05.OAI_NumberTheory_BSD_RADCOM_C08_Split_Sync
import Conjectures.Bsd.PortNeutralUnitary.A58

-- Ported from openai/math (Apache-2.0), BSD/RADCOM at 25d68c071b48.
-- C08/Split/Combine.split_equiv, SpineBuild.spine, SyncInit and ReduceBuild.
-- The constructions used below follow Join/Part09, Part13 and Part24.
open PortAuxPortNeutralUnitary
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet

set_option maxHeartbeats 1500000 in
theorem Conjectures.Bsd.PortNeutralUnitary : (by
  classical
  exact ∀ [Conjectures.Bsd.SeedC03.Sheet.UPTheory] (W : Conjectures.Bsd.SeedC03.Coh) [W.Here] [Conjectures.Bsd.RadcomMegaC07C08.CohLinear W Conjectures.Bsd.SeedC03.KB] [W.Dense] [W.Trimmed] [W.Scaled] [Conjectures.Bsd.RadcomC06Faithful.Monster W] {ι : Type} [Small.{1} ι] (U : Ultrafilter ι) [Conjectures.Bsd.RadcomMegaC07C08.FreeUl U], let C := Conjectures.Bsd.RadcomMegaC07C08.UPP.upSheet U (fun _ => Conjectures.Bsd.RadcomMegaC07C08.cohN W); letI : C.Tensor := Conjectures.Bsd.RadcomMegaC07C08.UPP.instUPTensor; ∀ (A : Type) [NormedRing A] [StarRing A] [CStarRing A] [NormedAlgebra ℝ A] [StarModule ℝ A] [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A], OAI.NumberTheory.BSD.RADCOM.Split.Exchange.Alignable (unitary A) → ∀ (X : C.Ob), 0 < X.rk → ∀ L : Conjectures.Bsd.RadcomMegaC07C08.Label (X * X).End (unitary A), L.IsCocycle → ∃ V : Conjectures.Bsd.RadcomMegaC07C08.Label X.End (unitary A), L.Splits V) := by
  classical
  intro up W hW lin dense trimmed scaled monster ι small U free
  let : Coh.Linear W KB := {
    c := lin.c
    g := lin.g
    c_compatible := lin.c_compatible
    g_compatible := lin.g_compatible
    η_linear := lin.η_linear }
  let : W.Monster := Coh.monsterOnNeutral W
  let : OAI.NumberTheory.BSD.RADCOM.FreeUl U := ⟨free.exists_nat⟩
  -- Construct the limit and return functors for the neutral category.
  let : Sheet.AbelTheory := Sheet.Abel.theory
  let : Coh.Strictifier := Coh.SF.strictifier
  let : Chart.FreeTheory := Chart.freeTheory
  let : Envelope.Available := Envelope.available
  let : Sheet.FreeReplacement := Sheet.freeReplacement
  let : Coh.ChartTheory := Coh.chartTheory
  let : Coh.Limit.Theory.{0} :=
    Coh.Limit.theory Coh.Ultra.fractionTheory Coh.Ultra.cutTheory
      Coh.Ultra.ArrowProofs.arrowTheory Coh.Ultra.PlaceProofs.placeTheory Coh.Ultra.formTheory
  let : Envelope.Transports := Envelope.transports
  let : Coh.Strong.BuildTheory := Coh.Strong.buildTheory
  let : Coh.Limit.DiagTheory.{0} := Coh.Limit.diagTheory
  let : Coh.ConstSpect.{0} := Coh.provideConstSpect
  let : Coh.ReturnTheory.{0} := Coh.provideReturnTheory
  let : Coh.NSatTheory := Coh.nSatTheory
  -- Obtain splitting and quantitative descent on the original neutral sheet.
  let : Split.BackTheory := Split.backTheory
  let : Split.CompactTheory := Split.Round.compactTheory
  let : Split.GameTheory := Split.gameTheory
  let : Split.BaseTheory := Split.baseTheory
  let : Split.ViewTheory := Split.viewTheory
  let : Split.SightTheory := Split.sightTheory
  let : Split.KeepTheory := Split.keepTheory
  let : Sheet.AbelUpToTheory := Sheet.abelUpToTheory
  let : Builder.Whiskering.Available := Builder.whiskering_available
  let : Carpet.SimulationTheory := Carpet.simulationTheory
  let : Coh.GenericViaTheory := Coh.genericViaTheory
  let : Coh.ComparisonTheory := Coh.Comparison.theory
  let : Carpet.RealizationTheory := Carpet.realizationService
  let : Coh.Freshness := Coh.prove_freshness
  let : Split.RetentionTheory := Split.retentionTheory
  let : Split.GenTheory := Split.genTheory
  let : SplittingTheory := Split.splittingTheory
  -- Upgrade, install, amplify and execute on its ultrapower.
  let : C08.Approx.SplitTask := C08.Approx.Polarize.split
  let : C08.Approx.CommTask := C08.Approx.comm
  let : Split.UpgradeTask := Split.upgradeTask
  let : Split.VenueTask := Split.venue_provider
  let : Split.AmplifyTask.{0} := Split.amplifyTask
  let : Split.FittingTask := Split.Fitting.build
  let : Split.LiftTask.{0} := Split.liftTask
  let : Split.ReadTask := Split.readTask
  let : Split.InstallTask.{0} := Split.installTask
  let : Split.CorrectTask := Split.correctTask
  let : Split.ExecuteTask.{0} := Split.executeTask
  let : W.N.Sat := Coh.NSatTheory.sat W
  let : Splitting W.N := SplittingTheory.splitting W
  have split := Split.split_equiv W.N U _ (UP U (fun _ => W.N)).idMap
    ((algebraMap KB _).comp (algebraMap ℚ KB))
  intro C A _ _ _ _ _ _ _ _ align X hx L hL
  let : ProperSpace A := FiniteDimensional.proper ℝ A
  let : CompactSpace (unitary A) := by
    apply isCompact_iff_compactSpace.mp
    refine (isCompact_closedBall (0 : A) 1).of_isClosed_subset isClosed_unitary ?_
    intro a ha
    rw [Metric.mem_closedBall, dist_zero_right]
    rcases subsingleton_or_nontrivial A with h | h
    · rw [Subsingleton.elim a 0, norm_zero]
      exact zero_le_one
    · exact (CStarRing.norm_coe_unitary (⟨a, ha⟩ : unitary A)).le
  have bi : Split.Bi (unitary A) := by
    constructor
    · intro a b c
      change dist ((a : A) * b) ((a : A) * c) = dist (b : A) c
      rw [dist_eq_norm, dist_eq_norm, ← mul_sub, CStarRing.norm_coe_unitary_mul]
    · intro a b c
      change dist ((a : A) * c) ((b : A) * c) = dist (a : A) b
      rw [dist_eq_norm, dist_eq_norm, ← sub_mul, CStarRing.norm_mul_coe_unitary]
  exact split (unitary A) bi align (X := X) hx L hL
