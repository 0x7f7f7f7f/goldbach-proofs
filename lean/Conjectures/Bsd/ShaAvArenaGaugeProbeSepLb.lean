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

open Conjectures.Bsd.ShaAvImpossibleV1.Stage
set_option maxHeartbeats 400000 in

theorem Conjectures.Bsd.ShaAvArenaGaugeProbeSepLb : ((∀ {D : Conjectures.Bsd.ShaAvArenaV2.Script} (S : Conjectures.Bsd.ShaAvImpossibleV1.SquareFull D) (s : S.menu) (p : Conjectures.Bsd.ShaAvImpossibleV1.FeeProbe D) (w : ℝ) {x : ℝ} (hx : 0 ≤ x) (h : Conjectures.Bsd.ShaInitialV2.W5.ScriptExt.Bop.Costs p.A x), ((S.slot s).sep w).price (S.web s p.block p.thinner) ≤ ((S.slot s).sep w).price (S.probe s p) + x * Conjectures.Bsd.ShaWearFixed.PlateFacts.capacity (S.slot s))) := by
  classical
  intro D S s p w x hx h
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
  have hw := (plate_good_sep (S.slot s) w).mpr (webGood s p.block p.thinner)
  have hf := Conjectures.Bsd.ShaAvActivationPrimer.Operators.sepGood
    (S.full s) (T := p.A) (fun i => (p.okA i).1) hx h w
  have hinv : Function.LeftInverse ((S.slot s).act p.B) ((S.slot s).act p.A) := by
    intro y
    have ha : scriptBopRat D p.A := fun i => Conjectures.Bsd.ShaOpsAccessProof.op_good_rat D (p.okA i).1
    have hb : scriptBopRat D p.B := fun i => Conjectures.Bsd.ShaOpsAccessProof.op_good_rat D (p.okB i).1
    rw [← Obj.Hom.comp_apply, ← (S.slot s).act_mul hb ha, show p.B * p.A = 1 from funext p.inv₁, (S.slot s).act_one]
    rfl
  have he := hf.map' (S.web s p.block p.thinner)
  erw [Obj.Hom.ker_eq_bot.mpr hinv.injective, inf_bot_eq, WC.Bundle.deg_bot' _, zero_add,
    hw.price, (hf.rational'.map' hw).price, ← WithBot.coe_add] at he
  exact WithBot.coe_le_coe.mp he
