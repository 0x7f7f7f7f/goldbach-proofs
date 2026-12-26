import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut2LegalRules
import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut1Internal

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Internal sections for W2 testable indices. Adapted from openai/math
   RankCircuits/NSA/{Opack,Sections}.lean at
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/
noncomputable section

namespace Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaInitialV2.W2
open GermKit
universe v

def Dyn.type (x : Dyn.{v}) : Obj.{v} := Lift.map D.type x

@[simp] theorem Dyn.type_ibox {B : Obj.{v}} (x : B) : Dyn.type (ibox x) = B := by
  apply (germEquiv _).injective
  rw [Dyn.type,Lift.map,Equiv.apply_symm_apply,germEquiv_ibox]
  exact tok_payload x

theorem ibox_itransport (A B : Obj.{v}) (h : A = B) (x : A) :
    ibox (itransport A B h x) = ibox x := by subst B; rfl

end Conjectures.Bsd.ShaAvArenaV2.NSA

namespace Conjectures.Bsd.ShaInitialV2.W2
open Conjectures.Bsd.ShaAvArenaV2.NSA
universe v

variable {I : Obj.{0}} {A : I → Obj.{v}}

theorem Legal.boxed {x : ∀ i, A i} (hx : Legal x) : Legal (fun i => ibox (x i)) :=
  legal_fun fun _ _ hi => plot_ibox (hx.map hi)

theorem Legal.family {x : ∀ i, A i} (hx : Legal x) : Legal A := by
  have k : Legal (fun i => Dyn.type (ibox (x i))) :=
    legal_fun fun _ _ hi => Lift.plot_map GermKit.D.type (hx.boxed.map hi)
  simpa only [Dyn.type_ibox] using k

end Conjectures.Bsd.ShaInitialV2.W2

namespace Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaInitialV2.W2
universe v

variable {I : Obj.{0}} {A : I → Obj.{v}}

/-- Choose an internal code when one exists. Evaluation only uses the
    branch certified by the family's legality. -/
def sectionCode (A : I → Obj.{v}) : ArrU I (fixed (Type v)) := by
  classical
  exact if h : InternalMap (B := fixed (Type v)) A then h.choose
    else (InternalMap.const I (B := fixed (Type v)) (std PUnit.{v+1})).choose

def ISections (A : I → Obj.{v}) : Obj.{v} := DArr (sectionCode A)

variable [Testable I]

theorem sectionCode_spec (h : Legal A) : evalU (sectionCode A) = A := by
  have ha : InternalMap (B := fixed (Type v)) A := h.internalU
  rw [sectionCode, dite_eq_left ha]
  exact ha.choose_spec.symm

def evalSec (x : ISections A) (h : Legal A) (i : I) : A i :=
  itransport _ _ (congrFun (sectionCode_spec h) i) (deval (B := sectionCode A) x i)

private theorem section_exists_aux (B : ArrU I (fixed (Type v))) (e : evalU B = A)
    (x : ∀ i, A i) (hx : Legal x) :
    ∃ y : DArr B, ∀ i, itransport _ _ (congrFun e i) (deval y i) = x i := by
  subst A
  obtain ⟨y,rfl⟩ := Legal.dinternal (B := B) hx
  exact ⟨y,fun _ => rfl⟩

def packSec (x : ∀ i, A i) (hx : Legal x) : ISections A :=
  (section_exists_aux (sectionCode A) (sectionCode_spec hx.family) x hx).choose

@[simp] theorem eval_pack_sec (x : ∀ i, A i) (hx : Legal x) (h : Legal A) (i : I) :
    evalSec (packSec x hx) h i = x i :=
  (section_exists_aux (sectionCode A) (sectionCode_spec hx.family) x hx).choose_spec i

theorem evalSec_ext (h : Legal A) {x y : ISections A}
    (e : ∀ i, evalSec x h i = evalSec y h i) : x = y := by
  apply darr_ext (B := sectionCode A)
  intro i
  apply ibox_inj
  simpa only [evalSec,ibox_itransport] using congrArg ibox (e i)

end Conjectures.Bsd.ShaAvArenaV2.NSA

namespace Conjectures.Bsd.ShaInitialV2.W2
open Conjectures.Bsd.ShaAvArenaV2.NSA
universe v

theorem Legal.sections {I : Obj.{0}} [Testable I] {A : I → Obj.{v}}
    {x : ∀ i, A i} (hx : Legal x) : ∃ y : ISections A, ∃ h : Legal A, x = evalSec y h :=
  ⟨packSec x hx,hx.family,funext fun i => (eval_pack_sec x hx hx.family i).symm⟩

end Conjectures.Bsd.ShaInitialV2.W2
