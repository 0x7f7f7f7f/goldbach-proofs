import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut4Sections
import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut4ObsOrder

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Standard wire operations and their finite component calculations.
   Adapted from openai/math RankCircuits/HX/Wire.lean at
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/
noncomputable section

namespace Conjectures.Bsd.ShaInitialV2.W2.HX
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA

structure StdWire where
  G : Type
  [group : AddCommGroup G]

namespace StdWire
instance : CoeSort StdWire Type := ⟨G⟩
instance (A : StdWire) : AddCommGroup A := A.group

abbrev prod (A B : StdWire) : StdWire := ⟨A × B⟩
abbrev pi {I : Type} (A : I → StdWire) : StdWire := ⟨∀ i, A i⟩
abbrev hom (A B : StdWire) : StdWire := ⟨A →+ B⟩
end StdWire

abbrev Wire := Hy StdWire

namespace Wire

def G (A : Wire) : NSA.Obj.{0} := Lift.map StdWire.G A
def functionWire (A B : Wire) : Wire := Lift.map₂ StdWire.hom A B
def prod (A B : Wire) : Wire := Lift.map₂ StdWire.prod A B
abbrev Arr (A B : Wire) : Type := (functionWire A B).G

theorem legal_G : Legal G := Lift.legal_map StdWire.G
theorem legal_functionWire : Legal functionWire := Lift.legal_map₂ StdWire.hom
theorem legal_prod : Legal prod := Lift.legal_map₂ StdWire.prod

open Classical

variable {I : Type}

def stdEval (A : I → StdWire) (i : I) (B : StdWire) : StdWire.pi A →+ B :=
  if h : A i = B then h ▸ Pi.evalAddMonoidHom (fun j => (A j).G) i else 0

@[simp] theorem stdEval_self (A : I → StdWire) (i : I) :
    stdEval A i (A i) = Pi.evalAddMonoidHom (fun j => (A j).G) i := by
  simp [stdEval]

def stdSubtotal (Z : StdWire) (p : I → Prop) : (I → Z) →+ Z :=
  if _ : Finite I then
    letI := Fintype.ofFinite I
    ∑ i with p i, Pi.evalAddMonoidHom _ i
  else 0

@[simp] theorem stdSubtotal_apply (Z : StdWire) [Fintype I] (p : I → Prop) (x : I → Z) :
    stdSubtotal Z p x = ∑ i with p i, x i := by
  rw [stdSubtotal,dite_eq_left (by infer_instance)]
  rw [Subsingleton.elim (Fintype.ofFinite I) (inferInstance : Fintype I)]
  simp

def stdTuple (A : StdWire) (W : I → StdWire)
    (f : I → GermKit.D) : A →+ StdWire.pi W :=
  AddMonoidHom.pi fun i =>
    if h : (f i).type = (A →+ W i) then cast h (f i).val else 0

@[simp] theorem stdTuple_box (A : StdWire) (W : I → StdWire)
    (f : ∀ i, A →+ W i) :
    stdTuple A W (fun i => ⟨_,f i⟩) = AddMonoidHom.pi f := by
  simp [stdTuple]

def stdSingle (W : I → StdWire) (i : I) (A : StdWire) : A →+ StdWire.pi W :=
  if h : W i = A then h ▸ AddMonoidHom.single (fun i => (W i).G) i else 0

@[simp] theorem stdSingle_self (W : I → StdWire) (i : I) :
    stdSingle W i (W i) = AddMonoidHom.single (fun i => (W i).G) i := by
  simp [stdSingle]

theorem stdEval_tuple (A : StdWire) (W : I → StdWire) (i : I) (f : ∀ j, A →+ W j) :
    (stdEval W i (W i)).comp (stdTuple A W (fun j => ⟨_,f j⟩)) = f i := by
  rw [stdEval_self,stdTuple_box]
  rfl

theorem stdEval_single_self (W : I → StdWire) (i : I) :
    (stdEval W i (W i)).comp (stdSingle W i (W i)) = AddMonoidHom.id _ := by
  ext x
  simp

theorem stdEval_single_of_ne (W : I → StdWire) {i j : I} (h : j ≠ i) :
    (stdEval W j (W j)).comp (stdSingle W i (W i)) = 0 := by
  ext x
  simp [h]

variable [Fintype I]

theorem stdSubtotal_empty (A : StdWire) : stdSubtotal A (fun _ : I => False) = 0 := by
  ext x
  simp

theorem stdSubtotal_plus (A : StdWire) (p : I → Prop) (i : I) (hi : ¬ p i) :
    stdSubtotal A (fun j => j = i ∨ p j) =
      Pi.evalAddMonoidHom (fun _ : I => A.G) i + stdSubtotal A p := by
  apply AddMonoidHom.ext
  intro x
  rw [stdSubtotal_apply,AddMonoidHom.add_apply,stdSubtotal_apply]
  change _ = x i + _
  rw [← Finset.sum_insert (show i ∉ Finset.univ.filter p by simpa using hi)]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext j
  simp

theorem stdCodiag_single (A : StdWire) (i : I) :
    (stdSubtotal A (fun _ : I => True)).comp (stdSingle (fun _ : I => A) i A) =
      AddMonoidHom.id _ := by
  ext x
  simp

theorem stdComp_codiag {A B : StdWire} (f : A →+ B) :
    f.comp (stdSubtotal A (fun _ : I => True)) =
      (stdSubtotal B (fun _ : I => True)).comp
        (AddMonoidHom.pi (fun i => f.comp (Pi.evalAddMonoidHom (fun _ : I => A.G) i))) := by
  apply AddMonoidHom.ext
  intro x
  simp

end Wire
end Conjectures.Bsd.ShaInitialV2.W2.HX
