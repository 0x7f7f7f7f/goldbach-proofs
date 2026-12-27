import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

open Conjectures.Bsd
open Conjectures.Bsd.MegaC14C15
open scoped Quaternion

theorem Conjectures.Bsd.WavebMixStageGlueRestoration :
    ((Conjectures.Bsd.LowerWaveBV1.GlueRestorationThm ↔ ∀ [Conjectures.Bsd.LowerWaveBV1.RestorationCore], Conjectures.Bsd.MegaC14C15.Mix.RestorationThm) ∧ (Conjectures.Bsd.LowerWaveBV1.GlueBackAPI ↔ ∀ [Conjectures.Bsd.LowerWaveBV1.C14BackGenericTheory], Conjectures.Bsd.MegaC14C15.Sheet.BackAPI) ∧ (Conjectures.Bsd.LowerWaveBV1.GlueEndpointIndependence ↔ ∀ [Conjectures.Bsd.MegaC14C15.Sheet.BackAPI] [Conjectures.Bsd.MegaC14C15.Arithmetic] [Conjectures.Bsd.LowerWaveBV1.EndpointSplitDescentBundle], Conjectures.Bsd.MegaC14C15.Mix.Independence) ∧ (Conjectures.Bsd.LowerWaveBV1.GlueC15Stage ↔ ∀ [Conjectures.Bsd.MegaC14C15.Mix.RestorationThm] [Conjectures.Bsd.MegaC14C15.Mix.ReturnsThm] [Conjectures.Bsd.MegaC14C15.Mix.PropagationThm] [Conjectures.Bsd.MegaC14C15.Mix.ComparisonThm] [Conjectures.Bsd.MegaC14C15.Mix.SupportThm] [Conjectures.Bsd.MegaC14C15.Mix.Independence], Conjectures.Bsd.MegaC14C15.C15.Stage) ∧ (Conjectures.Bsd.LowerWaveBV1.GlueWaveBToC15Stage ↔ ∀ [Conjectures.Bsd.MegaC14C15.Sheet.BackAPI] [Conjectures.Bsd.MegaC14C15.Arithmetic] [Conjectures.Bsd.LowerWaveBV1.RestorationCore] [Conjectures.Bsd.LowerWaveBV1.SimultaneousReturnsTheory] [Conjectures.Bsd.LowerWaveBV1.PropagationMeshTheory] [Conjectures.Bsd.LowerWaveBV1.CompareBeamTheory] [Conjectures.Bsd.LowerWaveBV1.SupportAlignTheory] [Conjectures.Bsd.LowerWaveBV1.EndpointSplitDescentBundle], Conjectures.Bsd.MegaC14C15.C15.Stage) ∧ (∀ [Conjectures.Bsd.LowerWaveBV1.RestorationCore] {T : Conjectures.Bsd.SeedEcTower.Tower} {W : Conjectures.Bsd.SeedC03.Coh} {a : ℕ} [T.Laws] [W.Here] (gs : Conjectures.Bsd.MegaC14C15.GaugeSpec T.E) (M : Conjectures.Bsd.MegaC14C15.Mix T W a) [Conjectures.Bsd.MegaC14C15.Mix.Laws M] [Conjectures.Bsd.MegaC14C15.Mix.Action M gs] [Conjectures.Bsd.MegaC14C15.Mix.Energy M], Nonempty (W.Linear ℂ) → Conjectures.Bsd.MegaC14C15.Mix.Restores M) ∧ ∀ {T : Conjectures.Bsd.SeedEcTower.Tower} {W : Conjectures.Bsd.SeedC03.Coh} [W.Here] {Ps : Conjectures.Bsd.SeedC04.GoodSet} {a : ℕ}, Conjectures.Bsd.MegaC14C15.C15.Final T W Ps a → 0 < a ∧ Conjectures.Bsd.MegaC14C15.Coh.IsoSat W W.place ∧ Conjectures.Bsd.Book2Keep.Bookable2 W ∧ Nonempty (W.Linear ℂ) ∧ (∀ {p : Nat.Primes}, p ∈ Ps → Conjectures.Bsd.MegaC14C15.CurveGood T.E p) ∧ ∀ {p : Nat.Primes}, p ∈ Ps → Conjectures.Bsd.MegaC14C15.CurveGood Conjectures.Bsd.SeedEC.Curve.aux p) := by
  refine ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, ?_, ?_⟩
  · intro _ T W a _ _ gs M _ _ _ hC
    exact LowerWaveBV1.RestorationCore.restoration_from_core gs M hC
  · intro T W _ Ps a h
    exact ⟨h.pos, h.sat, h.book, h.scalars, fun hp => h.good hp,
      fun hp => h.good_aux hp⟩
