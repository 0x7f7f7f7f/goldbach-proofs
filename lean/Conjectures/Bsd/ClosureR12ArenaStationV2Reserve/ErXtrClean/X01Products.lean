import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaAvActivationPrimer.ARPortSize
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.InitialSpecs.IS01HxSysFixed
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ClosureShaErFoundationV2.Cut2Saturation
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X01XtrDepsClean
import Conjectures.Bsd.ClosureShaAvArenaV2.M01NsaBase
import Conjectures.Bsd.ClosureShaAvArenaV2.M02aNsaBoot
import Conjectures.Bsd.ClosureShaAvArenaV2.M02bNsaMatrix
import Conjectures.Bsd.ClosureShaAvArenaV2.M03PasAndFlags
import Conjectures.Bsd.ClosureShaInitialV2.W1NsaScale
import Conjectures.Bsd.ClosureShaInitialV2.W2bLawRichOracle
import Conjectures.Bsd.ClosureShaInitialV2.W2cHxCore
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
   HX/{Iso,Factor,Pi,Quotient}. Law and test helpers adapted from Cut 6.
   All hyperproducts below preserve the joint legality requirements. -/
noncomputable section
namespace Conjectures.Bsd.ErXtrClean
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaInitialV2
open W2
open W2.HX (Obs Knobs Sig)
open Conjectures.Bsd.InitialFixedIntegrator.HXFixed

open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Filter GermKit

universe u v
section
variable {A B C : Obj.{0}} {s : Stage} {α β γ : Sample → Type}
theorem payFrom (d : G D.{0}) (h : tok d = A.token) :
    payload (fromPayload A d h) = d :=
  congrArg Subtype.val (A.store.apply_symm_apply ⟨d, h⟩)
theorem arrTok (ha : A.token = g s α) (hb : B.token = g s β) :
    (Arr A B).token = g s (fun i => α i → β i) := by
  rw [Arr, obj₂, Obj.token_ofToken, ha, hb]
  rfl
theorem prodTok (ha : A.token = g s α) (hb : B.token = g s β) :
    (ProdObj A B).token = g s (fun i => α i × β i) := by
  rw [ProdObj, obj₂, Obj.token_ofToken, ha, hb]
  rfl
theorem atStage (ha : A.token = g s α) (r : Reidx s) :
    A.token = g r.stage (fun i => α (r i)) := ha.trans (g_reidx r α).symm
theorem payAt {x : A} {a : ∀ i, α i} (h : payload x = pay s a) (r : Reidx s) :
    payload x = pay r.stage (fun i => a (r i)) := h.trans (pay_reidx r a).symm
def pack (ha : A.token = g s α) (a : ∀ i, α i) : A :=
  fromPayload A (pay s a) ((tok_pay s a).trans ha.symm)
theorem payPack (ha : A.token = g s α) (a : ∀ i, α i) : payload (pack ha a) = pay s a :=
  payFrom _ _
/-- A total operation on dynamically typed values. Only the typed branch is
    used when the arguments are representatives of an arrow and its input. -/
private def applyAt (b : Type) (p : D.{0} × D.{0}) : D.{0} := by
  classical
  exact if h : p.1.type = (p.2.type → b) then ⟨b, cast h p.1.val p.2.val⟩ else p.2
private theorem applyAt_mk {X Y : Type} (f : X → Y) (x : X) :
    applyAt Y (D.mk _ f, D.mk _ x) = D.mk _ (f x) := by
  simp [applyAt]
private theorem evalMap (f : Arr A B) (x : A) : payload (ieval f x) =
    G.map₂ applyAt B.token (G.map₂ Prod.mk (payload f) (payload x)) := by
  let pt := obj_pair_tok A B
  let s := pt.choose
  let a := pt.choose_spec.choose
  let b := pt.choose_spec.choose_spec.choose
  have ha : A.token = g s a := pt.choose_spec.choose_spec.choose_spec.1
  have hb : B.token = g s b := pt.choose_spec.choose_spec.choose_spec.2
  let pf := exists_pay ((tok_payload f).trans (arrTok ha hb))
  let rf := pf.choose
  let fv := pf.choose_spec.choose
  let px := exists_pay ((tok_payload x).trans (atStage ha rf))
  let rx := px.choose
  let xv := px.choose_spec.choose
  have he : payload (ieval f x) = pay rx.stage (fun k => fv (rx k) (xv k)) := by
    unfold ieval
    exact payFrom _ _
  have hf : payload f = pay rx.stage (fun i => fv (rx i)) :=
    pf.choose_spec.choose_spec.symm.trans (pay_reidx rx fv).symm
  have hx : payload x = pay rx.stage xv := px.choose_spec.choose_spec.symm
  refine he.trans (Eq.trans (congrArg₂ (G.map₂ applyAt) (atStage (atStage hb rf) rx)
    (congrArg₂ (G.map₂ Prod.mk) hf hx)) ?_).symm
  exact congrArg (g rx.stage) (funext fun i => applyAt_mk (fv (rx i)) (xv i))
theorem evalPay (hb : B.token = g s β) {f : Arr A B} {x : A}
    {fv : ∀ i, α i → β i} {xv : ∀ i, α i}
    (hf : payload f = pay s fv) (hx : payload x = pay s xv) :
    payload (ieval f x) = pay s (fun i => fv i (xv i)) := by
  rw [evalMap, hb, hf, hx]
  simp only [pay, G.map₂_g, applyAt_mk]
theorem idEval (A : Obj.{0}) (x : A) : ieval (iid A) x = x := by
  let t := obj_single_tok A
  let a := t.choose_spec.choose
  have ha : A.token = g t.choose a := t.choose_spec.choose_spec
  have hid : payload (iid A) = pay t.choose (fun k (y : a k) => y) := by
    unfold iid
    exact payFrom _ _
  obtain ⟨r,y,e⟩ := exists_pay ((tok_payload x).trans ha)
  apply payload_inj
  exact (evalPay (atStage ha r) (payAt hid r) e.symm).trans e
theorem compEval (z : Arr B C) (f : Arr A B) (x : A) :
    ieval (icomp z f) x = ieval z (ieval f x) := by
  let pt := obj_pair_tok A B
  let s := pt.choose
  let a := pt.choose_spec.choose
  let b := pt.choose_spec.choose_spec.choose
  have ha : A.token = g s a := pt.choose_spec.choose_spec.choose_spec.1
  have hb : B.token = g s b := pt.choose_spec.choose_spec.choose_spec.2
  let tc := obj_single_tok C
  let c := tc.choose_spec.choose
  have hc : C.token = g tc.choose c := tc.choose_spec.choose_spec
  let u := Reidx.grow (Stage.le_joint_left s tc.choose)
  let v := Reidx.grow (Stage.le_joint_right s tc.choose)
  let pf := exists_pay ((tok_payload f).trans (arrTok (atStage ha u) (atStage hb u)))
  let rf := pf.choose
  let fv := pf.choose_spec.choose
  let pz := exists_pay ((tok_payload z).trans (atStage (arrTok (atStage hb u) (atStage hc v)) rf))
  let rz := pz.choose
  let zv := pz.choose_spec.choose
  have hz : payload z = pay rz.stage zv := pz.choose_spec.choose_spec.symm
  have hf : payload f = pay rf.stage fv := pf.choose_spec.choose_spec.symm
  have hcomp : payload (icomp z f) = pay rz.stage (fun i => (zv i) ∘ (fv (rz i))) := by
    unfold icomp
    exact payFrom _ _
  obtain ⟨r,y,e⟩ := exists_pay ((tok_payload x).trans (atStage (atStage (atStage ha u) rf) rz))
  have hb' := atStage (atStage (atStage (atStage hb u) rf) rz) r
  have hc' := atStage (atStage (atStage (atStage hc v) rf) rz) r
  apply payload_inj
  exact (evalPay hc' (payAt hcomp r) e.symm).trans
    (evalPay hc' (payAt hz r) (evalPay hb' (payAt (payAt hf rz) r) e.symm)).symm
theorem internalId (A : Obj.{0}) : IsInternal (fun x : A => x) :=
  ⟨iid A, funext fun x => (idEval A x).symm⟩
theorem internalComp {f : A → B} {z : B → C} (hz : IsInternal z) (hf : IsInternal f) :
    IsInternal (fun x => z (f x)) := by
  obtain ⟨f,rfl⟩ := hf
  obtain ⟨z,rfl⟩ := hz
  exact ⟨icomp z f, funext fun x => (compEval z f x).symm⟩
end
/-- Function space at a fixed internal domain. The test quantifies over
    all internal input families on every reindexed probe. -/
def plotHom (I : Obj.{0}) (S : Space.{u}) : Space.{u} where
  Carrier := I → S
  plot {P} z := ∀ (Q : Probe) (r : Arr Q.obj P.obj) (t : Q → I), IsInternal t →
    S.plot (fun j => z (r j) (t j))
  empty h _ Q r _ _ := S.empty (fun ⟨i⟩ => h ⟨r i⟩) _
  reindex := by
    intro P Q z h r R q t ht
    simpa only [compEval] using h R (icomp r q) t ht
  patch := by
    intro P p x y z hx hy hl hr Q r t ht
    refine S.patch (icomp p r) (hx Q r t ht) (hy Q r t ht) ?_ ?_
    · intro j h
      rw [compEval] at h
      exact congrFun (hl _ h) _
    · intro j h
      rw [compEval] at h
      exact congrFun (hr _ h) _
instance (priority := low) instCut6HomLaw {D : Obj.{0}} {α : D → Type u}
    {S : Space} [∀ i, Law (α i) S] : Law (∀ i, α i) (plotHom D S) :=
  ⟨fun x i => Law.code (x i)⟩
def plotProd (S : Space.{u}) (T : Space.{v}) : Space.{max u v} where
  Carrier := S × T
  plot x := S.plot (fun i => (x i).1) ∧ T.plot (fun i => (x i).2)
  empty h _ := ⟨S.empty h _, T.empty h _⟩
  reindex h r := ⟨S.reindex h.1 r, T.reindex h.2 r⟩
  patch := by
    intro I p x y z hx hy hl hr
    exact ⟨S.patch p hx.1 hy.1 (fun _ h => congrArg Prod.fst (hl _ h))
        (fun _ h => congrArg Prod.fst (hr _ h)),
      T.patch p hx.2 hy.2 (fun _ h => congrArg Prod.snd (hl _ h))
        (fun _ h => congrArg Prod.snd (hr _ h))⟩
theorem legal_iff {I : Obj.{0}} {α : I → Type u} {S : Space} [∀ i, Law (α i) S]
    {x : ∀ i, α i} : Legal x ↔ LegalFam x := by
  constructor
  · intro h P r
    exact h P P (iid P.obj) (ieval r) ⟨_,rfl⟩
  · intro h P Q r t ht
    obtain ⟨t,rfl⟩ := ht
    exact h Q t
variable {A B : Obj.{0}} {s : Stage} {α β : Sample → Type}
theorem finiteAt (ha : A.token = g s α) :
    IsHFinite A ↔ ∀ᶠ i in base s, Finite (α i) := by
  rw [IsHFinite, ha, G.map_g]
  change (↑((fun i => Finite (α i)) ∘ trim s) : Germ full Prop) =
    ↑((fun _ => True) ∘ trim Stage.first) ↔ _
  rw [Germ.coe_eq]
  change (∀ᶠ w in full, Finite (α (trim s w)) = True) ↔ ∀ᶠ w in full, Finite (α (trim s w))
  simp only [eq_iff_iff, iff_true]
theorem cardAt (ha : A.token = g s α) :
    hcard A = germ s (fun i => Nat.card (α i)) := by
  rw [hcard, ha, G.map_g]
  rfl
theorem smallFixed (X : Type) [Finite X] : Testable (fixed X) := by
  have hx : (fixed X).token = g Stage.first (fun _ => X) := rfl
  refine ⟨(finiteAt hx).mpr (Eventually.of_forall fun _ => inferInstance),1,?_⟩
  rw [underN, pow_one, cardAt hx]
  change germ Stage.first (fun _ => Nat.card X) ≤ germ Stage.first (fun s => max s.idx (horizonCount s.idx))
  apply (hyPred₂_iff (· ≤ ·)).mpr
  have he : ∀ᶠ s in base Stage.first, Nat.card X ≤ s.idx :=
    (ShelfModel.idx_ge (fun _ => Nat.card X)).mono fun _ hi => hi
  exact he.mono fun _ hi => hi.trans (le_max_left _ _)

abbrev Solo := fixed Unit
def solo : Solo := std ()

end Conjectures.Bsd.ErXtrClean

namespace Conjectures.Bsd.InitialFixedIntegrator.HXFixed.HXSysFixed
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaInitialV2
open W1 W2
open W2.HX (Obs Knobs Sig)
open Conjectures.Bsd.InitialFixedIntegrator.HXFixed

open Conjectures.Bsd.ErXtrClean
variable {G : Scale} {κ : Sig G} {C : HXSysFixed G κ} {I : NSA.Obj.{0}}

instance instObjLaw : Law C.Obj (plotProd κ.wireSpace (plotProd C.zoneSpace C.zoneSpace)) :=
  ⟨fun X => (Law.code X.wire,Law.code X.num,Law.code X.den)⟩

instance instSubLaw {X : C.Obj} : Law X.Sub C.zoneSpace := ⟨fun U => Law.code U.zone⟩

theorem legal_obj_iff {X : I → C.Obj} :
    Legal X ↔ LegalFam (fun i => (X i).wire) ∧ LegalFam (fun i => (X i).num) ∧
      LegalFam (fun i => (X i).den) := by
  rw [legal_iff]
  exact ⟨fun h => ⟨fun P r => (h P r).1, fun P r => (h P r).2.1, fun P r => (h P r).2.2⟩,
    fun h P r => ⟨h.1 P r,h.2.1 P r,h.2.2 P r⟩⟩

namespace Obj
variable {X Y : C.Obj}

namespace Sub

instance : Lattice X.Sub where
  sup := Sub.sup
  inf := Sub.inf
  le_sup_left := cut5_le_sup_left
  le_sup_right := cut5_le_sup_right
  sup_le _ _ _ := cut5_sup_le
  inf_le_left := cut5_inf_le_left
  inf_le_right := cut5_inf_le_right
  le_inf _ _ _ := cut5_le_inf

instance : BoundedOrder X.Sub where
  le_top U := cut5_zone_le.mp U.hi
  bot_le U := cut5_zone_le.mp U.lo

end Sub

namespace Hom

def Injective (f : Hom X Y) : Prop :=
  ∀ ⦃s⦄ ⦃x x' : X.El s⦄, f x = f x' → x = x'
def Surjective (f : Hom X Y) : Prop :=
  ∀ ⦃s⦄ (y : Y.El s), ∃ x, f x = y
def Bijective (f : Hom X Y) : Prop := f.Injective ∧ f.Surjective
end Hom

structure Iso (X Y : C.Obj) extends hom : Hom X Y where
  bijective : hom.Bijective

section Product
variable (sm : G.Small I) (F : I → C.Obj)

def piDen : C.Zone (Knobs.pi fun i => (F i).wire) := by
  classical
  exact if LegalFam (fun i => (F i).wire) ∧ LegalFam (fun i => (F i).den) then
    C.piZone sm (fun i => (F i).den) else C.botZone _

def piNum : C.Zone (Knobs.pi fun i => (F i).wire) := by
  classical
  exact if Legal F then C.piZone sm (fun i => (F i).num) else piDen sm F

theorem piDen_eq (l : Legal F) : piDen sm F = C.piZone sm (fun i => (F i).den) := by
  have h := legal_obj_iff.mp l
  exact ite_eq_left ⟨h.1,h.2.2⟩
theorem piNum_eq (l : Legal F) : piNum sm F = C.piZone sm (fun i => (F i).num) :=
  ite_eq_left l

theorem subzone_top {A : κ.Wire} {U V : C.Zone A}
    (le : C.repr ⊤ U ≤ C.repr ⊤ V) : U ≤ V := by
  have eq : C.zoneInf U V = U := by
    apply C.ext
    ext x
    rw [C.repr_zoneInf]
    exact ⟨And.left, fun h => ⟨h,le h⟩⟩
  intro s x hx
  rw [← eq, C.repr_zoneInf] at hx
  exact hx.2

def pi : C.Obj where
  wire := Knobs.pi fun i => (F i).wire
  den := piDen sm F
  num := piNum sm F
  le := by
    classical
    by_cases l : Legal F
    · rw [piNum_eq sm F l,piDen_eq sm F l]
      apply subzone_top
      have h := legal_obj_iff.mp l
      intro x hx
      exact (C.repr_pi (s := ⊤) sm sm h.1 h.2.1 x).mpr
        fun i => (F i).le ⊤ ((C.repr_pi (s := ⊤) sm sm h.1 h.2.2 x).mp hx i)
    · unfold piNum
      rw [ite_eq_right l]

end Product
end Obj
end Conjectures.Bsd.InitialFixedIntegrator.HXFixed.HXSysFixed
end
