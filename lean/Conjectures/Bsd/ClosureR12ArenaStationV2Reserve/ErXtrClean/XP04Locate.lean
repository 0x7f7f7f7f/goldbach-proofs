import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X01Products
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X07Average
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X07Tape
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X08MeanLinear
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X08ReefAndFieldsClean
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X08Uniform
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.XP01Extraction
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.XP02Reset
import Conjectures.Bsd.ClosureShaAvArenaV2.M01NsaBase
import Conjectures.Bsd.ClosureShaAvArenaV2.M02aNsaBoot
import Conjectures.Bsd.ClosureShaAvArenaV2.M02bNsaMatrix
import Conjectures.Bsd.ClosureShaInitialV2.W1NsaScale
import Conjectures.Bsd.ClosureShaInitialV2.W2aNsaResidue
import Conjectures.Bsd.ClosureShaInitialV2.W2bLawRichOracle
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
open HXSysFixed.Obj
variable {G H : Scale} {κ : Sig G} {C : HXSysFixed G κ} {μ : Sig H} {E : HXSysFixed H μ}
variable {O W : C.Obj} {V : E.Obj} {P : Recipient E}

namespace Reef

open Player
variable {L B K U A R : Obj.{0}}

/-- A section of the uniform projection, choosing a fixed point of the discarded factor. -/
def insert (d : ProductChart L B K) : Arr B L :=
  pack (arrTok d.hb d.ha) fun k i => (d.equiv k).symm (i,(d.start k).2)

theorem project_insert (d : ProductChart L B K) (x : B) :
    ieval d.projection (ieval (insert d) x) = x := by
  obtain ⟨r,X,hx⟩ := exists_pay ((tok_payload x).trans d.hb)
  have hs : payload (insert d) =
      pay d.j (fun k i => (d.equiv k).symm (i,(d.start k).2)) := payPack _ _
  have hp : payload d.projection = pay d.j (fun k i => (d.equiv k i).1) := payPack _ _
  apply payload_inj
  rw [evalPay (atStage d.hb r) (payAt hp r)
    (evalPay (atStage d.ha r) (payAt hs r) hx.symm),← hx]
  simp only [Equiv.apply_symm_apply]

/-- Exact invariance of the totalized average. The section reflects
    representability, so no regularity premise is needed on the integrand. -/
theorem projection_mean [HFinite B] [Nonempty B] (d : ProductChart L B K)
    (f : B → G.R) : ravg (I := L) (fun x => f (ieval d.projection x)) = ravg f := by
  classical
  let _ := d.finite
  let _ := d.nonempty
  by_cases h : ∃ u, Approx f u
  · obtain ⟨u,hu⟩ := h
    obtain ⟨v,e,k⟩ := d.pull u
    have hv : Approx (I := L) (fun i => f (ieval d.projection i)) v := by
      intro i
      rw [e i]
      exact hu _
    rw [hv.ravg_eq,hu.ravg_eq,k]
  · have no : ¬ ∃ v, Approx (I := L) (fun i => f (ieval d.projection i)) v := by
      rintro ⟨v,hv⟩
      apply h
      refine ⟨icomp v (insert d),fun i => ?_⟩
      have e := hv (ieval (insert d) i)
      simp only [project_insert] at e
      rw [compEval]
      exact e
    rw [ravg,dite_eq_right no,ravg,dite_eq_right h]

def Agree (s : HFinset U) (x y : Tape U R) : Prop :=
  ∀ (r : R) (i : U), HFinset.mem i s → ieval (ieval x r) i = ieval (ieval y r) i

/-- Data required of a padded board. Only the retained columns can be
    queried. Pivots lie outside this image. -/
structure Grid (U A R K : Obj.{0}) where
  chart : ProductChart (Tape A R) (Tape U R) K
  block : Arr (HFinset U) (HFinset A)
  site : U → A
  empty : ieval block (emptySet U) = emptySet A
  single (i : U) : ieval block (oneSet i) = oneSet (site i)
  card (a : HFinset U) : HFinset.card (ieval block a) = HFinset.card a
  rect {a b c d : HFinset U} : Rect a b c d →
    Rect (ieval block a) (ieval block b) (ieval block c) (ieval block d)
  read (a : HFinset U) (x y : Tape A R) :
    Agree a (ieval chart.projection x) (ieval chart.projection y) →
    Agree (ieval block a) x y

namespace Grid

variable (w : Grid U A R K) (X : HFinset A → Tape A R → Flag W)

def Intertwines (g : HPerm (Packet U)) (p : HPerm (Packet A)) : Prop :=
  ∀ x : Tape A R, hpermApply (align g) (ieval w.chart.projection x) =
    ieval w.chart.projection (hpermApply (align p) x)

end Grid

def Off (s a : HFinset A) := ∀ i : A, HFinset.mem i a → ¬ HFinset.mem i s

structure Grid.Routes (w : Grid U A R K) (l : Menu U) (f : Menu A) (s : HFinset A) : Prop where
  off (a) : Off s (ieval w.block a)
  push (a g) : HFinset.mem g l → Focus g a →
    ∃ p, HFinset.mem p f ∧ Focus p (ieval w.block a) ∧ w.Intertwines g p
  rename (a p) : ∃ q : HPerm A, ieval w.block (himage p a) = himage q (ieval w.block a) ∧
    w.Intertwines (sew p) (sew q)

end Reef
end Conjectures.Bsd.ErXtrClean.XTR
end
