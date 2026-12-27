import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X01Products
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X07Tape
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X08LookupAndSpool
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X08Port
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X08ReefAndFieldsClean
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X08Roll
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X08Scripts
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X08Uniform
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X11Capacity
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X11Seating
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.XP21SampleBudget
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.XP22SampleSize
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
namespace Conjectures.Bsd.ErXtrClean.XTR.Player
open HXSysFixed.Obj ScaleExt
variable {G H : Scale} {κ : Sig G} {C : HXSysFixed G κ} {μ : Sig H} {E : HXSysFixed H μ}
variable {O W : C.Obj} {V : E.Obj} {I J A : Obj.{0}} {r : Hy ℤ}

open Equiv
variable {R : Obj.{0}}
/- NativeSample, Launch/Project. Lift the given seating itself. -/
theorem injective_at {j : Stage} {X Y : Sample → Type} {f : Arr A J}
    (ha : A.token = g j X) (hb : J.token = g j Y)
    {fs : ∀ i, X i → Y i} (hf : payload f = pay j fs) (hi : Function.Injective (ieval f)) :
    ∀ᶠ i in base j, Function.Injective (fs i) := by
  classical
  have h : (∀ᶠ i in base j, Function.Injective (fs i)) ∨
      (∀ᶠ i in base j, ¬ Function.Injective (fs i)) :=
    (Ultrafilter.eventually_or (f := uf.map (trim j))).mp
      (Eventually.of_forall fun i => Classical.em (Function.Injective (fs i)))
  apply h.resolve_right
  intro n
  obtain ⟨q,_,hq⟩ := reindex_of_eventually n
  have bad (i : Sample) : ∃ x y, fs (q i) x = fs (q i) y ∧ x ≠ y := by
    by_contra! no
    exact hq i (fun {_ _} e => no _ _ e)
  choose x y hxy using bad
  let a := pack (atStage ha q) x
  let b := pack (atStage ha q) y
  have e : a = b := by
    apply hi
    apply payload_inj
    rw [evalPay (atStage hb q) (payAt hf q) (payPack _ x),
        evalPay (atStage hb q) (payAt hf q) (payPack _ y)]
    exact pay_eq.mpr (Eventually.of_forall fun i => (hxy i).1)
  have same := pay_eq.mp (((payPack (atStage ha q) x).symm.trans
    (congrArg payload e)).trans (payPack _ y))
  obtain ⟨i,eq⟩ := same.exists
  exact (hxy i).2 eq

abbrev StageDot (u v : ℕ) := Fin u × Bool × Fin v

abbrev StageRoll (D R K U : Type) := D → D → (R → Local.Bits U) × K

def placeAt {X : Type} {n u v : ℕ} (r : 0 < u) (k : Fin n × X ↪ Fin v) :
    Fin n × X ↪ StageDot u v :=
  ⟨fun x => (⟨0,r⟩,false,k x),fun _ _ e =>
    k.injective (congrArg (fun a => a.2.2) e)⟩

def performAt {X : Type} {n u v : ℕ} (D R K : Type)
    (r : 0 < u) (k : Fin n × X ↪ Fin v) (p : Local.Op X) :
    Perm (StageRoll D R K (StageDot u v)) :=
  arrowCongr (Equiv.refl D) (arrowCongr (Equiv.refl D)
    (prodCongr (arrowCongr (Equiv.refl R) (Local.echo (placeAt r k) p)) (Equiv.refl K)))

/-- The action consists of the two array lifts of the parallel copies of
    the packet operation in block zero on the live side of the given seats. -/
def Performs (seat : Seating I) (act : HPerm (Packet I) → HPerm (RollSpace R)) : Prop :=
  ∃ (j : Stage) (X Y K : Sample → Type) (n u v d : Sample → ℕ)
    (k : ∀ i, Fin (n i) × X i ↪ Fin (v i))
    (r : ∀ i, 0 < u i)
    (hx : I.token = g j X) (hy : R.token = g j Y) (hk : Rain.token = g j K)
    (hn : copies = germ j n) (hu : repeats = germ j u)
    (hv : bankSize = germ j v) (hd : tiltCols = germ j d),
    payload seat.map = pay j (fun i a => k i a) ∧
    act = Reel.liftAct (arrTok hx (fixedTok Bool j))
      (arrTok (fin_token hd) (arrTok (fin_token hd)
        (prodTok (arrTok hy (arrTok (prodTok (fin_token hu)
          (prodTok (fixedTok Bool j) (fin_token hv))) (fixedTok Bool j))) hk)))
      (fun i => performAt (Fin (d i)) (Y i) (K i) (r i) (k i))

theorem rain_repr : ∃ K : Sample → Type, Rain.token = g Stage.first K := by
  unfold Rain Level
  rw [count]
  exact ⟨_,prodTok (fin_token (qn_repr_at 509600000))
    (prodTok (fin_token (qn_repr_at 509400000)) (fin_token (qn_repr_at 509050000)))⟩

theorem tilt_repr : ∃ d : Sample → ℕ, tiltCols = germ Stage.first d := by
  have o : (1 : Hy ℕ) = germ Stage.first (fun _ => 1) := (germ_const _ _).symm
  have mul (a b : Sample → ℕ) : germ Stage.first a * germ Stage.first b =
      germ Stage.first (fun i => a i * b i) := hyMap₂_germ (· * ·) _ _ _
  have add (a b : Sample → ℕ) : germ Stage.first a + germ Stage.first b =
      germ Stage.first (fun i => a i + b i) := hyMap₂_germ (· + ·) _ _ _
  simp only [tiltCols,qn_repr_at,o,mul,add]
  exact ⟨_,rfl⟩

theorem rainbits_repr : ∃ b : Sample → ℕ, rainBits = germ Stage.first b := by
  have add (a b : Sample → ℕ) : germ Stage.first a + germ Stage.first b =
      germ Stage.first (fun i => a i + b i) := hyMap₂_germ (· + ·) _ _ _
  simp only [rainBits,W1.ScaleSeq.Qbits,ShaAvImpossibleV1.scriptQbits,
    ShaAvImpossibleV1.scriptIdx,hyMap_germ,add]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
theorem sample_from_stage [fi : HFinite I] [fr : HFinite R]
    (seat : Seating I) (row : hnatToReal (hcard R) ≤ rowCap)
    {j : Stage} {X Y K : Sample → Type} {n u v d b l : Sample → ℕ}
    (hx : I.token = g j X) (hy : R.token = g j Y) (hk : Rain.token = g j K)
    (hn : copies = germ j n) (hu : repeats = germ j u)
    (hv : bankSize = germ j v) (hd : tiltCols = germ j d)
    (hb : rainBits = germ j b) (hl : lanes = germ j l)
    {e : ∀ i, Fin (n i) × X i → Fin (v i)}
    (he : payload seat.map = pay j e) :
    ∃ (act : HPerm (Packet I) → HPerm (RollSpace R)) (Z : Obj.{0})
      (z : ProductChart (Lane I lanes) (RollSpace R) Z),
      Performs seat act ∧ ∀ p x, ieval z.projection (hpermApply (relay p) x) =
        hpermApply (act p) (ieval z.projection x) := by
  have inj := injective_at (prodTok (fin_token hn) hx) (fin_token hv) he seat.injective
  have pos : 0 < repeats := qn_pos _
  rw [hu,show (0 : Hy ℕ) = germ j (fun _ => 0) from (germ_const _ _).symm] at pos
  have noise := rain_card
  rw [cardAt hk,hb,SAM.powTwo,hyMap_germ] at noise
  have dot := prodTok (fin_token hu) (prodTok (fixedTok Bool j) (fin_token hv))
  have mul (a c : Sample → ℕ) : germ j a * germ j c =
      germ j (fun i => a i * c i) := hyMap₂_germ (· * ·) _ _ _
  have add (a c : Sample → ℕ) : germ j a + germ j c =
      germ j (fun i => a i + c i) := hyMap₂_germ (· + ·) _ _ _
  obtain ⟨width,bits⟩ := sample_budget row
  rw [cardAt hy,hd,hn,hl,mul,mul,mul] at width
  rw [cardAt dot,cardAt hy,hd,hb,hl,mul,add,mul,mul] at bits
  have tests := ((finiteAt hx).mp fi.out).and (((finiteAt hy).mp fr.out).and
    (((finiteAt hk).mp rain_finite.out).and (inj.and (((hyPred₂_iff (· < ·)).mp pos).and
      (((germ_eq ..).mp noise).and (((hyPred₂_iff (· ≤ ·)).mp width).and
        ((hyPred₂_iff (· ≤ ·)).mp bits)))))))
  obtain ⟨q,_,ok⟩ := reindex_of_eventually tests
  let k (i : Sample) : Fin (n (q i)) × X (q i) ↪ Fin (v (q i)) :=
    ⟨e (q i),(ok i).2.2.2.1⟩
  have r (i : Sample) : 0 < u (q i) := (ok i).2.2.2.2.1
  let fn := fun i => performAt (Fin (d (q i))) (Y (q i)) (K (q i)) (r i) (k i)
  have hp := arrTok (atStage hx q) (fixedTok Bool q.stage)
  have ha := atStage (arrTok (fin_token hd) (arrTok (fin_token hd)
    (prodTok (arrTok hy (arrTok dot (fixedTok Bool j))) hk))) q
  have fp (i : Sample) : Finite (Local.Bits (X (q i))) := by
    let _ := (ok i).1
    infer_instance
  have fb (i : Sample) : Finite (StageRoll (Fin (d (q i))) (Y (q i)) (K (q i))
      (StageDot (u (q i)) (v (q i)))) := by
    let _ := (ok i).2.1
    let _ := (ok i).2.2.1
    infer_instance
  let w := fun i => d (q i) * (d (q i) * (Nat.card (Y (q i)) * n (q i)))
  let a := fun i => (Nat.card (StageDot (u (q i)) (v (q i))) * Nat.card (Y (q i)) +
    b (q i)) * d (q i) * d (q i)
  have disp (i : Sample) : Reel.Display (fn i) (w i) (a i) := by
    let _ := (ok i).2.1
    let _ := (ok i).2.2.1
    have h := Reel.twice (D := Fin (d (q i))) (K := K (q i)) (R := Y (q i))
      (placeAt (r i) (k i)) (b := b (q i)) (ok i).2.2.2.2.2.1
    simp only [Nat.card_fin] at h
    exact h
  obtain ⟨Z,z,eq⟩ := Reel.chart_of_display hp ha (atStage (fin_token hl) q) fp
    (fun _ => ⟨fun _ => false⟩) fb fn w a
    (fun i => (ok i).2.2.2.2.2.2.1) (fun i => (ok i).2.2.2.2.2.2.2) disp
  refine ⟨Reel.liftAct hp ha fn,Z,z,?_,eq⟩
  exact ⟨q.stage,_,_,_,_,_,_,_,k,r,atStage hx q,atStage hy q,atStage hk q,
    reindexNat hn q,reindexNat hu q,reindexNat hv q,reindexNat hd q,payAt he q,rfl⟩

set_option maxHeartbeats 2500000 in
theorem sample [HFinite I] [HFinite R] (row : hnatToReal (hcard R) ≤ rowCap)
    (seat : Seating I) :
    ∃ (act : HPerm (Packet I) → HPerm (RollSpace R)) (Z : Obj.{0})
      (z : ProductChart (Lane I lanes) (RollSpace R) Z),
      Performs seat act ∧ ∀ p x, ieval z.projection (hpermApply (relay p) x) =
        hpermApply (act p) (ieval z.projection x) := by
  obtain ⟨j,X,Y,hx,hy⟩ := obj_pair_tok I R
  obtain ⟨K,hk⟩ := rain_repr
  obtain ⟨d,hd⟩ := tilt_repr
  obtain ⟨b,hb⟩ := rainbits_repr
  obtain ⟨l,hl⟩ : ∃ l : Sample → ℕ, lanes = germ Stage.first l := ⟨_,slack_repr_at _⟩
  let a := Reidx.grow (Stage.le_joint_left j Stage.first)
  let c := Reidx.grow (Stage.le_joint_right j Stage.first)
  have hn : copies = germ c.stage _ := reindexNat (qn_repr_at 505000000) c
  have hu : repeats = germ c.stage _ := reindexNat (qn_repr_at 509700000) c
  have hv : bankSize = germ c.stage _ := reindexNat (qn_repr_at 506000000) c
  have ht := prodTok (fin_token hn) (atStage hx a)
  obtain ⟨s,e,h⟩ := exists_pay ((tok_payload seat.map).trans (arrTok ht (fin_token hv)))
  exact sample_from_stage seat row (atStage (atStage hx a) s) (atStage (atStage hy a) s)
    (atStage (atStage hk c) s) (reindexNat hn s) (reindexNat hu s) (reindexNat hv s)
    (reindexNat (reindexNat hd c) s) (reindexNat (reindexNat hb c) s)
    (reindexNat (reindexNat hl c) s) h.symm

end Conjectures.Bsd.ErXtrClean.XTR.Player
end
