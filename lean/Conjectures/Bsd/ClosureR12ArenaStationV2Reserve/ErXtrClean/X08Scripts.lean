import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X01Products
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X07Tape
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X08LookupAndSpool
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X08LookupFactors
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X08Port
import Conjectures.Bsd.ClosureShaAvArenaV2.M01NsaBase
import Conjectures.Bsd.ClosureShaAvArenaV2.M02aNsaBoot
import Conjectures.Bsd.ClosureShaAvArenaV2.M02bNsaMatrix
import Conjectures.Bsd.ClosureShaInitialV2.W1NsaScale
import Conjectures.Bsd.ClosureShaInitialV2.W2aNsaResidue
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

namespace Conjectures.Bsd.ErXtrClean.XTR

variable {I U : Obj.{0}} {j : Stage} {A : Sample → Type}

private def cardDyn (X : Type) (s : D.{0}) : ℕ := by
  classical
  exact if h : s.type = Finset X then (cast h s.val).card else 0

private theorem cardDyn_mk {X : Type} (s : Finset X) :
    cardDyn X ⟨Finset X,s⟩ = s.card := by simp [cardDyn]

private theorem cardMap (s : HFinset I) :
    HFinset.card s = (germEquiv ℕ).symm (G.map₂ cardDyn I.token (payload s)) := by
  let a := obj_single_tok I
  have h := a.choose_spec.choose_spec
  let t := exists_pay ((tok_payload s).trans (finsetTok h))
  let r := t.choose
  let ss := t.choose_spec.choose
  have hs : payload s = pay r.stage ss := t.choose_spec.choose_spec.symm
  exact congrArg (germEquiv ℕ).symm ((congrArg₂ (G.map₂ cardDyn) (atStage h r) hs).trans
    (congrArg (g r.stage) (funext fun k => cardDyn_mk (ss k)))).symm

theorem cardPay (h : I.token = g j A) {s : HFinset I} {ss : ∀ k, Finset (A k)}
    (hs : payload s = pay j ss) :
    HFinset.card s = germ j (fun k => (ss k).card) :=
  (cardMap s).trans (congrArg (germEquiv ℕ).symm
    ((congrArg₂ (G.map₂ cardDyn) h hs).trans (congrArg (g j) (funext fun k => cardDyn_mk (ss k)))))

theorem packetTok (ha : I.token = g j A) :
    (HPerm (Packet I)).token = g j (fun k => Local.Op (A k)) :=
  permTok (arrTok ha (fixedTok Bool j))

abbrev hlength (m a : Hy ℕ) : Hy ℕ := hyMap₂ Lookup.length m a

/-- The simultaneous script condition on a single finite representative. -/
def ScriptAt {X Y : Type} (source : Finset (Local.Op X)) (menu : Finset (Local.Op Y))
    (m : ℕ) : Prop :=
  ∀ (p : Local.Op X), p ∈ source →
    ∀ (e : X ↪ Y) (r : Finset Y) (s : Finset X), (∀ i, e i ∈ r ↔ i ∈ s) →
      m*(m+1) + Nat.card X ≤ r.card → Local.Pres s p →
      ∃ (σ : Equiv.Perm Y) (w : Fin (Lookup.length m (Nat.card X)) → Local.Op Y),
        (∀ j, w j ∈ menu ∧ Local.Pres (r.map σ.toEmbedding) (w j) ∧
          ∀ x u, u ∉ r.map σ.toEmbedding → w j x u = x u) ∧
        ∀ x u, u ∈ r → Lookup.word w (Local.move σ x) (σ u) = Local.localize e p x u

/-- All source gates, embeddings and partitions share one compressed menu
    on the same stage. Abstract cardinalities are computed on the actual
    internal source and target. -/
def RepresentativeScripts (source : Menu I) (menu : Menu U) (m : Hy ℕ) : Prop :=
  HFinset.card menu ≤ hlength m (hcard I) + 1 ∧
  ∃ (j : Stage) (A B : Sample → Type) (ms : Sample → ℕ)
    (src : ∀ k, Finset (Local.Op (A k))) (dst : ∀ k, Finset (Local.Op (B k))),
    I.token = g j A ∧ U.token = g j B ∧ m = germ j ms ∧ payload source = pay j src ∧
    payload menu = pay j dst ∧ ∀ k, ScriptAt (src k) (dst k) (ms k)

theorem scripts_at [i : HFinite I] [u : HFinite U] (source : Menu I) (m : Hy ℕ)
    (adm : HFinset.card source * SAM.powTwo (hcard I) ≤ SAM.powTwo m)
    (room : m*(m+1) + hcard I ≤ hcard U) :
    ∃ menu : Menu U, RepresentativeScripts source menu m := by
  classical
  obtain ⟨j,A,B,hi,hu⟩ := obj_pair_tok I U
  obtain ⟨r,src,e⟩ := exists_pay ((tok_payload source).trans (finsetTok (packetTok hi)))
  obtain ⟨s,ms,f⟩ := exists_pay ((tok_payload (I := fixed ℕ) m).trans (fixedTok ℕ r.stage))
  have ha := atStage (atStage hi r) s
  have hb := atStage (atStage hu r) s
  have hm := fixedPay (x := (show fixed ℕ from m)) f.symm
  have hp := payAt (x := source) e.symm s
  have hc := cardPay (packetTok ha) hp
  let X := fun k => A (r (s k))
  let Y := fun k => B (r (s k))
  have plus (a b : Sample → ℕ) : germ s.stage a + germ s.stage b =
      germ s.stage (fun k => a k + b k) := hyMap₂_germ (· + ·) _ _ _
  have times (a b : Sample → ℕ) : germ s.stage a * germ s.stage b =
      germ s.stage (fun k => a k * b k) := hyMap₂_germ (· * ·) _ _ _
  have one : (1 : Hy ℕ) = germ s.stage (fun _ => 1) := (germ_const _ _).symm
  rw [hc,cardAt ha,hm,SAM.powTwo,SAM.powTwo,hyMap_germ,hyMap_germ,times] at adm
  rw [hm,cardAt ha,cardAt hb,one,plus,times,plus] at room
  have h : ∀ᶠ k in base s.stage, Finite (X k) ∧ Finite (Y k) ∧
      (src (s k)).card * 2 ^ Nat.card (X k) ≤ 2 ^ ms k ∧
      ms k * (ms k + 1) + Nat.card (X k) ≤ Nat.card (Y k) :=
    ((finiteAt ha).mp i.out).and (((finiteAt hb).mp u.out).and
      (((hyPred₂_iff (· ≤ ·)).mp adm).and ((hyPred₂_iff (· ≤ ·)).mp room)))
  obtain ⟨q,_,ok⟩ := reindex_of_eventually h
  have step (k : Sample) : ∃ l : Finset (Local.Op (Y (q k))),
      l.card ≤ Lookup.length (ms (q k)) (Nat.card (X (q k))) + 1 ∧
      ScriptAt (src (s (q k))) l (ms (q k)) := by
    obtain ⟨a,b,c,d⟩ := ok k
    exact Local.small_menu _ _ c d
  choose dst spec using step
  have hi' := atStage ha q
  have hu' := atStage hb q
  have ht := packetTok hu'
  let menu := pack (finsetTok ht) dst
  have he : payload menu = pay q.stage dst := payPack _ _
  have hm' : m = germ q.stage (fun k => ms (q k)) :=
    hm.trans (congrArg (germEquiv ℕ).symm (g_reidx q ms).symm)
  refine ⟨menu,?_,q.stage,_,_,_,_,_,hi',hu',hm',payAt hp q,he,fun k => (spec k).2⟩
  rw [cardPay ht he,hm',cardAt hi',hlength,hyMap₂_germ]
  have z : (1 : Hy ℕ) = germ q.stage (fun _ => 1) := (germ_const _ _).symm
  rw [z]
  change _ ≤ hyMap₂ (· + ·) _ _
  rw [hyMap₂_germ]
  exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun k => (spec k).1)

end Conjectures.Bsd.ErXtrClean.XTR
end
