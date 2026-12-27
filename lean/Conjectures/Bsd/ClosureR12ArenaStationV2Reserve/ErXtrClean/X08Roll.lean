import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X01Products
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X07Tape
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X08LookupAndSpool
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X08Relay
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X08Uniform
import Conjectures.Bsd.ClosureShaAvArenaV2.M01NsaBase
import Conjectures.Bsd.ClosureShaAvArenaV2.M02aNsaBoot
import Conjectures.Bsd.ClosureShaAvArenaV2.M02bNsaMatrix
import Conjectures.Bsd.ClosureShaInitialV2.W1NsaScale
import Conjectures.Bsd.ClosureShaInitialV2.W3_FlagsPodXtr
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2. -/
noncomputable section

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.InitialFixedIntegrator.HXFixed
open Conjectures.Bsd.ErXtrClean
open W1 (Scale)
open W2
open W2.HX (Obs Knobs Sig)

open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Filter GermKit
open W3.XTR (Packet Tape Lane Menu Preserves Pure hpermApply Temp htail accuracy certRadius lanes)

namespace Conjectures.Bsd.ErXtrClean.XTR.Player.Reel

open Equiv

/-- Repeated samples of a disjoint echo with an inert noise source, followed
    by two arrays as in the two dithering steps. -/
theorem twice {A U R K D : Type} [Finite U] [Finite R] [Finite K] [Finite D]
    {n b : ℕ} (e : Fin n × A ↪ U) (noise : Nat.card K = 2^b) :
    Display (fun g => arrowCongr (Equiv.refl D) (arrowCongr (Equiv.refl D)
      (prodCongr (arrowCongr (Equiv.refl R) (Local.echo e g)) (Equiv.refl K))))
      (Nat.card D * (Nat.card D * (Nat.card R * n)))
      ((Nat.card U * Nat.card R + b) * Nat.card D * Nat.card D) :=
  (((display_echo e).array R).noise K b noise).array D |>.array D

variable {I Ω : Obj.{0}} {j : Stage} {P B : Sample → Type} {n : Sample → ℕ}

def liftAct (hp : (Packet I).token = g j P) (hb : Ω.token = g j B)
    (act : ∀ k, Perm (P k) → Perm (B k)) (p : HPerm (Packet I)) : HPerm Ω := by
  let t := exists_pay ((tok_payload p).trans (permTok hp))
  let r := t.choose
  let ps := t.choose_spec.choose
  exact pack (permTok (atStage hb r)) fun k => act (r k) (ps k)

/-- Transfer the entire intertwining equation to internal lanes. The action
    on the sample space is the prescribed pointwise action. -/
theorem chart_of_display (hp : (Packet I).token = g j P) (hb : Ω.token = g j B)
    (hn : (HFin lanes).token = g j (fun k => Fin (n k)))
    (fp : ∀ k, Finite (P k)) (np : ∀ k, Nonempty (P k)) (fb : ∀ k, Finite (B k))
    (act : ∀ k, Perm (P k) → Perm (B k))
    (w b : Sample → ℕ) (hw : ∀ k, w k ≤ n k) (hb' : ∀ k, b k ≤ n k)
    (disp : ∀ k, Display (act k) (w k) (b k)) :
    ∃ (Z : Obj.{0}) (d : ProductChart (Lane I lanes) Ω Z),
      ∀ (p : HPerm (Packet I)) (x : Lane I lanes),
      ieval d.projection (hpermApply (relay p) x) =
      hpermApply (liftAct hp hb act p) (ieval d.projection x) := by
  classical
  have roll (k : Sample) := @Display.roll (P k) (B k) (act k) (w k) (b k)
    (fp k) (np k) (disp k) (n k) (hw k) (hb' k)
  choose K spec using roll
  choose E eq using fun k => (spec k).2.2
  let Z : Obj.{0} := Obj.ofToken (g j K)
  let L := fun k => Fin (n k) → P k × Bool
  have hl : (Lane I lanes).token = g j L :=
    arrTok hn (prodTok hp (fixedTok Bool j))
  let d : ProductChart (Lane I lanes) Ω Z := {
    j := j
    A := L
    B := B
    K := K
    ha := hl
    hb := hb
    hk := Obj.token_ofToken _
    finiteB := fb
    finiteK := fun k => (spec k).1
    start := fun k => E k (fun _ => (Classical.choice (np k),false))
    equiv := E }
  refine ⟨Z,d,?_⟩
  intro p x
  let t := exists_pay ((tok_payload p).trans (permTok hp))
  let r := t.choose
  let ps := t.choose_spec.choose
  have ep : payload p = pay r.stage ps := t.choose_spec.choose_spec.symm
  have ea : payload (liftAct hp hb act p) = pay r.stage (fun k => act (r k) (ps k)) :=
    payPack (permTok (atStage hb r)) _
  have er := relayPay (atStage hp r) (atStage hn r) ep
  obtain ⟨s,xs,ex⟩ := exists_pay ((tok_payload x).trans (atStage hl r))
  have ed : payload d.projection = pay j (fun k y => (E k y).1) :=
    payPack (arrTok hl hb) _
  have ed' := payAt (payAt ed r) s
  have hb₂ := atStage (atStage hb r) s
  apply payload_inj
  refine (evalPay hb₂ ed' (permPay (payAt er s) ex.symm)).trans ?_
  refine Eq.trans ?_ (permPay (payAt ea s) (evalPay hb₂ ed' ex.symm)).symm
  exact pay_eq.mpr (Eventually.of_forall fun k => eq (r (s k)) (ps (s k)) (xs k))

end Conjectures.Bsd.ErXtrClean.XTR.Player.Reel
end
