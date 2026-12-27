import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup014ChargeWindow
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup000Mapping

section zCoverRing

/-! Addition and subtraction on two by two arrays for the arithmetic of quadratic orders. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr
variable {R S : Type} [CommRing R] [CommRing S]
  {A B C E M N W Z : Arr R} {x y f g a b D h j : R}

scoped instance : Zero (Arr R) := ⟨⟨0,0,0,0⟩⟩
scoped instance : Add (Arr R) := ⟨fun A B => ⟨A.a+B.a,A.b+B.b,A.c+B.c,A.d+B.d⟩⟩
scoped instance : Neg (Arr R) := ⟨fun A => ⟨-A.a,-A.b,-A.c,-A.d⟩⟩

variable (A B : Arr R)

@[simp] lemma zero_a : (0 : Arr R).a=0 := rfl
@[simp] lemma zero_b : (0 : Arr R).b=0 := rfl
@[simp] lemma zero_c : (0 : Arr R).c=0 := rfl
@[simp] lemma zero_d : (0 : Arr R).d=0 := rfl

@[simp] lemma add_a : (A+B).a=A.a+B.a := rfl
@[simp] lemma add_b : (A+B).b=A.b+B.b := rfl
@[simp] lemma add_c : (A+B).c=A.c+B.c := rfl
@[simp] lemma add_d : (A+B).d=A.d+B.d := rfl

@[simp] lemma neg_a : (-A).a= -A.a := rfl
@[simp] lemma neg_b : (-A).b= -A.b := rfl
@[simp] lemma neg_c : (-A).c= -A.c := rfl
@[simp] lemma neg_d : (-A).d= -A.d := rfl

scoped instance : AddCommGroup (Arr R) := {
  zero_add A := by (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp
  , add_assoc A B C := by (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [add_assoc]
  , add_zero A := by (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp
  , add_comm A B := by (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [add_comm]
  neg_add_cancel A := by (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
}

scoped instance : Ring (Arr R) where
  left_distrib A B C := by (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp <;> ring
  right_distrib A B C := by (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp <;> ring
  zero_mul A := by (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp
  mul_zero A := by (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp

@[simp] lemma sub_a : (A-B).a=A.a-B.a := by simp [sub_eq_add_neg]
@[simp] lemma sub_b : (A-B).b=A.b-B.b := by simp [sub_eq_add_neg]
@[simp] lemma sub_c : (A-B).c=A.c-B.c := by simp [sub_eq_add_neg]
@[simp] lemma sub_d : (A-B).d=A.d-B.d := by simp [sub_eq_add_neg]

end DSWBlock.Cover

end

end zCoverRing

section zCoverArray

/-! Identities for scalars and adjugates, including cancellation over domains. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr
variable {R S : Type} [CommRing R] [CommRing S]
  {A B C E M N W Z : Arr R} {x y f g a b D h j : R}

variable (A B : Arr R) (x y : R)

@[simp] lemma scalar_zero : scalar (0:R)=0 := rfl
lemma scalar_add : scalar (x+y)=scalar x+scalar y := by (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [scalar]
lemma scalar_sub : scalar (x-y)=scalar x-scalar y := by (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [scalar]
lemma scalar_neg : scalar (-x)= -scalar x := by (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [scalar]

lemma move_scalar : A*(scalar x*B)=scalar x*(A*B) := by
  rw [← mul_assoc,← scalar_comm,mul_assoc]

lemma merge_scalar : scalar x*(scalar y*A)=scalar (x*y)*A := by
  rw [← mul_assoc,scalar_mul]

lemma adj_prod : (A*B).adj=B.adj*A.adj := by (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [adj] <;> ring
lemma adj_sum : (A+B).adj=A.adj+B.adj := by (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [adj] <;> ring
lemma adj_scalar : (scalar x).adj=scalar x := by simp [scalar,adj]
lemma map_adj (π : R →+* S) : A.adj.map π=(A.map π).adj := by (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [Arr.map,adj]
lemma map_scalar (π : R →+* S) : (scalar x).map π=scalar (π x) := by (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [Arr.map,scalar]
lemma map_sum (π : R →+* S) : (A+B).map π=A.map π+B.map π := by (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [Arr.map]

variable {A B x y}

lemma scalar_cancel [IsDomain R] (hx : x≠0) (h : scalar x*A=scalar x*B) : A=B := by
  rw [scalar_comm,scalar_comm B] at h
  exact Arr.mul_cancel _ _ (by simpa [Arr.det,scalar] using mul_ne_zero hx hx) h

lemma cancel_left [IsDomain R] (ha : A.det≠0) (h : A*B=A*M) : B=M := by
  apply scalar_cancel ha
  rw [← adj_mul,mul_assoc,mul_assoc,h]

end DSWBlock.Cover

end

end zCoverArray

section zCoverDiv

/-! Common divisibility of all entries, cancellations with coprime scalars and determinants. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr
variable {R S : Type} [CommRing R] [CommRing S]
  {A B C E M N W Z : Arr R} {x y f g a b D h j : R}

def Div (h : R) (A : Arr R) := ∃ B, scalar h * B=A

lemma Div.of_dvd (h : x ∣ y) (A : Arr R) : Div x (scalar y*A) := by
  obtain ⟨z,rfl⟩ := h
  exact ⟨scalar z*A,merge_scalar _ _ _⟩

lemma Div.scalar_dvd (h : x ∣ y) : Div x (scalar y) := by
  simpa using Div.of_dvd h (1 : Arr R)

lemma Div.right (ha : Div h A) (B : Arr R) : Div h (A*B) := by
  obtain ⟨C,rfl⟩ := ha
  exact ⟨C*B,(mul_assoc _ _ _).symm⟩

lemma Div.left (ha : Div h A) (B : Arr R) : Div h (B*A) := by
  obtain ⟨C,rfl⟩ := ha
  exact ⟨B*C,(move_scalar _ _ _).symm⟩

lemma Div.plus (ha : Div h A) (hb : Div h B) : Div h (A+B) := by
  obtain ⟨M,rfl⟩ := ha
  obtain ⟨N,rfl⟩ := hb
  exact ⟨M+N,mul_add _ _ _⟩

lemma Div.minus (ha : Div h A) (hb : Div h B) : Div h (A-B) := by
  obtain ⟨M,rfl⟩ := ha
  obtain ⟨N,rfl⟩ := hb
  exact ⟨M-N,mul_sub _ _ _⟩

lemma Div.adjugate (ha : Div h A) : Div h A.adj := by
  obtain ⟨M,rfl⟩ := ha
  exact ⟨M.adj,by rw [adj_prod,adj_scalar,scalar_comm]⟩

lemma Div.map (ha : Div h A) (π : R →+* S) : Div (π h) (A.map π) := by
  obtain ⟨M,rfl⟩ := ha
  exact ⟨M.map π,by rw [Arr.map_mul,map_scalar]⟩

lemma Div.cancel (ha : Div h (scalar j*A)) (hc : IsCoprime h j) : Div h A := by
  obtain ⟨r,s,he⟩ := hc
  have hh := (Div.of_dvd (dvd_mul_left h r) A).plus (ha.left (scalar s))
  rwa [merge_scalar,← add_mul,← scalar_add,he,scalar_one,one_mul] at hh

lemma Div.cancelR (ha : Div h (A*B)) (hc : IsCoprime h B.det) : Div h A := by
  have ht := ha.right B.adj
  rw [mul_assoc,mul_adj,← scalar_comm] at ht
  exact ht.cancel hc

lemma Div.cancelL (ha : Div h (B*A)) (hc : IsCoprime h B.det) : Div h A := by
  have ht := ha.left B.adj
  rw [← mul_assoc,adj_mul] at ht
  exact ht.cancel hc

lemma Div.combine (ha : Div h A) (hb : Div j A) (hc : IsCoprime h j) : Div (h*j) A := by
  obtain ⟨M,rfl⟩ := ha
  obtain ⟨N,rfl⟩ := hb.cancel hc.symm
  exact ⟨N,(merge_scalar _ _ _).symm⟩

end DSWBlock.Cover

end

end zCoverDiv

section zCoverPencil

/-! Trace-free matrices and their quadratic norm pencil. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr
variable {R S : Type} [CommRing R] [CommRing S]
  {A B C E M N W Z : Arr R} {x y f g a b D h j : R}

def tr (A : Arr R) := A.a+A.d
def pencil (W : Arr R) (f g : R) := scalar f + scalar g*W

structure Curve (W : Arr R) (D : R) : Prop where
  zero : tr W=0
  det : W.det= -D

lemma tr_flip (A B : Arr R) : tr (A*B)=tr (B*A) := by simp [tr]; ring
lemma tr_scalar (x : R) (A : Arr R) : tr (scalar x*A)=x*tr A := by
  simp [tr,scalar]; ring

lemma Curve.last (c : Curve W D) : W.d= -W.a :=
  neg_eq_of_add_eq_zero_right c.zero |>.symm

lemma Curve.sq (c : Curve W D) : W*W=scalar D := by
  have hd := c.det
  rw [Arr.det,c.last] at hd
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [scalar,c.last] <;> first | ring1 | linear_combination -hd

lemma Curve.pencil_det (c : Curve W D) (f g : R) :
    (pencil W f g).det=f^2-D*g^2 := by
  have hd := c.det
  rw [Arr.det,c.last] at hd
  simp [pencil,scalar,Arr.det,c.last]
  linear_combination g^2*hd

lemma Curve.star (c : Curve W D) (f g : R) : (pencil W f g).adj=pencil W f (-g) := by
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [pencil,scalar,adj,c.last]

lemma Curve.product (c : Curve W D) (f g a b : R) :
    pencil W f g * pencil W a b = pencil W (f*a+D*g*b) (f*b+g*a) := by
  have hd := c.det
  rw [Arr.det,c.last] at hd
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [pencil,scalar,c.last] <;> first | ring1 | linear_combination -g*b*hd

end DSWBlock.Cover

end

end zCoverPencil

section zCoverIntertwine

/-! Intertwining and pullback through adjugates. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr
variable {R S : Type} [CommRing R] [CommRing S]
  {A B C E M N W Z : Arr R} {x y f g a b D h j : R}

lemma Curve.map (c : Curve W D) (π : R →+* S) : Curve (W.map π) (π D) where
  zero := by simpa [tr,Arr.map] using congrArg π c.zero
  det := by rw [det_map,c.det,dswRoot_map_neg]

lemma Curve.transfer [IsDomain R] (c : Curve W D) (ha : A.det ≠ 0)
    (he : A*W=Z*A) : Curve Z D := by
  have hh := congrArg tr (congrArg (· * A.adj) he)
  rw [tr_flip,mul_assoc,← mul_assoc A.adj,adj_mul,tr_scalar,c.zero,mul_zero,
    mul_adj,← scalar_comm,tr_scalar] at hh
  have hd := congrArg Arr.det he
  rw [det_mul,det_mul,c.det,mul_comm A.det] at hd
  exact ⟨(mul_eq_zero.mp hh.symm).resolve_left ha,(mul_right_cancel₀ ha hd).symm⟩

lemma adj_inter [IsDomain R] (ha : A.det ≠ 0) (he : A*W=Z*A) :
    A.adj*Z=W*A.adj := by
  apply Arr.mul_cancel _ _ ha
  rw [mul_assoc,← he,← mul_assoc,adj_mul,mul_assoc,adj_mul,scalar_comm]

lemma pencil_move (he : A*W=Z*A) (f g : R) : A*pencil W f g=pencil Z f g*A := by
  rw [pencil,pencil,mul_add,add_mul,move_scalar,he,← mul_assoc (scalar g),scalar_comm A f]

lemma pencil_comm (W : Arr R) (f g : R) : W*pencil W f g=pencil W f g*W :=
  pencil_move rfl _ _

lemma pencil_map (W : Arr R) (f g : R) (π : R →+* S) :
    (pencil W f g).map π=pencil (W.map π) (π f) (π g) := by
  rw [pencil,map_sum,Arr.map_mul,map_scalar,map_scalar,pencil]

lemma pencil_one (W : Arr R) (v : R) : pencil W v 1=scalar v+W := by
  rw [pencil,scalar_one,one_mul]

lemma pencil_split (W : Arr R) (f g v : R) :
    pencil W f g = scalar (f-v*g)+scalar g * pencil W v 1 := by
  rw [pencil_one,mul_add,scalar_mul,mul_comm g v,scalar_sub,pencil]
  abel

end DSWBlock.Cover

end

end zCoverIntertwine
