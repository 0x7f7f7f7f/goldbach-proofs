import Mathlib
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2,
   ShaFiniteness/Fee/{WebPrice,Good}, using the public V2 block operators. -/

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaOpsSweetspotV2
open Conjectures.Bsd.ShaOpsAccessProof
open Conjectures.Bsd.FsRebuildFixed.OpExtras

theorem Conjectures.Bsd.ShaAvArenaGaugeGoodFields : ((∀ {D : Conjectures.Bsd.ShaAvArenaV2.Script}
    (S : Conjectures.Bsd.ShaAvImpossibleV1.SquareFull D),
    (∀ (s : S.menu) {N : ℕ}
        (b : Conjectures.Bsd.ShaAvArenaV2.NSA.Arr D.S
          (Conjectures.Bsd.ShaAvArenaV2.NSA.HFin
            (Conjectures.Bsd.ShaAvArenaV2.NSA.std N)))
        (t : Fin N → Option Conjectures.Bsd.ShaAvImpossibleV1.Stamp),
      Conjectures.Bsd.ShaWearFixed.PlateFacts.Good (S.slot s)
        (Conjectures.Bsd.ShaAvImpossibleV1.CabinetFull.web S.toCabinetFull s b t)) ∧
    (∀ (s : S.menu) (p : Conjectures.Bsd.ShaAvImpossibleV1.FeeProbe D),
      Conjectures.Bsd.ShaWearFixed.PlateFacts.Good (S.slot s)
        (Conjectures.Bsd.ShaAvImpossibleV1.CabinetFull.probe S.toCabinetFull s p)))) := by
  classical
  intro D S
  letI := D.field
  letI := D.numberField
  letI := D.idx
  letI := D.ne
  have webGood (s : S.menu) {N : ℕ} (b : Arr D.S (HFin (std N)))
      (t : Fin N → Option Stamp) :
      ((S.slot s).can 0).Good (CabinetFull.web S.toCabinetFull s b t) := by
    unfold CabinetFull.web
    rw [← Finset.sup_univ_eq_iSup]
    refine Finset.sup_induction ((S.slot s).can 0).good_bot
      (fun _ hx _ hy => hx.sup hy) (fun i _ => ?_)
    exact (plate_full_rational_act (S.slot s) (S.full s)
      (T := scriptLift D (opBlockExact b i))
      (fun _ => good_opBlockExact b i) 0 0).map
        (cabinet_good_suffix S.toCabinetFull s (t i))
  refine ⟨fun s {_} b t => webGood s b t, ?_⟩
  intro s p
  exact (plate_full_rational_act (S.slot s) (S.full s) (T := p.A)
    (fun br => (p.okA br).1) 0 0).map (webGood s p.block p.thinner)
