import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup001Basic

section zArr

/-! Two by two matrices over a commutative ring. The coordinate presentation
keeps polynomial degree bounds and leading coefficient computations simple. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock

structure Arr (R : Type) where
  a : R
  b : R
  c : R
  d : R
deriving Fintype

lemma Arr.ext {R : Type} {X Y : Arr R} (ha : X.a=Y.a) (hb : X.b=Y.b)
    (hc : X.c=Y.c) (hd : X.d=Y.d) : X=Y := by
  cases X
  cases Y
  simp_all

lemma Arr.ext_iff {R : Type} {X Y : Arr R} :
    X=Y ↔ X.a=Y.a ∧ X.b=Y.b ∧ X.c=Y.c ∧ X.d=Y.d := by
  cases X
  cases Y
  simp

namespace Arr
variable {R S : Type} [CommRing R] [CommRing S] (A B : Arr R)

instance : One (Arr R) := ⟨⟨1,0,0,1⟩⟩
instance : Mul (Arr R) := ⟨fun A B => ⟨A.a*B.a+A.b*B.c,A.a*B.b+A.b*B.d,
  A.c*B.a+A.d*B.c,A.c*B.b+A.d*B.d⟩⟩

@[simp] lemma one_a : (1 : Arr R).a = 1 := rfl
@[simp] lemma one_b : (1 : Arr R).b = 0 := rfl
@[simp] lemma one_c : (1 : Arr R).c = 0 := rfl
@[simp] lemma one_d : (1 : Arr R).d = 1 := rfl
@[simp] lemma mul_a : (A*B).a = A.a*B.a+A.b*B.c := rfl
@[simp] lemma mul_b : (A*B).b = A.a*B.b+A.b*B.d := rfl
@[simp] lemma mul_c : (A*B).c = A.c*B.a+A.d*B.c := rfl
@[simp] lemma mul_d : (A*B).d = A.c*B.b+A.d*B.d := rfl

instance : Monoid (Arr R) where
  one_mul X := by (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp
  mul_one X := by (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp
  mul_assoc X Y Z := by (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp only [mul_a,mul_b,mul_c,mul_d] <;> ring

def det : R := A.a*A.d-A.b*A.c
def adj : Arr R := ⟨A.d,-A.b,-A.c,A.a⟩
def scalar (u : R) : Arr R := ⟨u,0,0,u⟩
def map (π : R →+* S) : Arr S := ⟨π A.a,π A.b,π A.c,π A.d⟩
def act (z : R × R) : R × R := (A.a*z.1+A.b*z.2,A.c*z.1+A.d*z.2)

@[simp] lemma det_one : (1 : Arr R).det = 1 := by simp [det]
@[simp] lemma det_mul : (A*B).det = A.det * B.det := by simp [det]; ring
@[simp] lemma det_adj : A.adj.det = A.det := by simp [det,adj]; ring
@[simp] lemma mul_adj : A*A.adj = scalar A.det := by (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [adj,scalar,det] <;> ring
@[simp] lemma adj_mul : A.adj*A = scalar A.det := by (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [adj,scalar,det] <;> ring
@[simp] lemma scalar_one : scalar (1:R) = 1 := rfl
@[simp] lemma scalar_mul (u v : R) : scalar u * scalar v = scalar (u*v) := by
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [scalar]
lemma scalar_comm (u : R) : scalar u * A = A * scalar u := by
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [scalar,mul_comm]

@[simp] lemma map_one (π : R →+* S) : (1 : Arr R).map π = 1 := by (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [map]
@[simp] lemma map_mul (π : R →+* S) : (A*B).map π = A.map π * B.map π := by (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [map]
@[simp] lemma det_map (π : R →+* S) : (A.map π).det = π A.det := by simp [map,det]
@[simp] lemma act_one (z : R × R) : (1 : Arr R).act z = z := by simp [act]
lemma act_mul (z : R × R) : (A*B).act z = A.act (B.act z) := by
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [act] <;> ring

def perm (h : IsUnit A.det) : R × R ≃ R × R where
  toFun := A.act
  invFun := (scalar (↑h.unit⁻¹:R) * A.adj).act
  left_inv z := by
    rw [← act_mul,mul_assoc,adj_mul,scalar_mul,h.val_inv_mul,scalar_one,act_one]
  right_inv z := by
    rw [← act_mul,← mul_assoc,← scalar_comm,mul_assoc,mul_adj,scalar_mul,h.val_inv_mul,
      scalar_one,act_one]

lemma mul_cancel [IsDomain R] {D : Arr R} (h : D.det ≠ 0) (he : A*D=B*D) : A=B := by
  have e := congrArg (· * D.adj) he
  rw [mul_assoc,mul_assoc,D.mul_adj] at e
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> apply mul_right_cancel₀ h <;>
    first | simpa [scalar] using congrArg Arr.a e | simpa [scalar] using congrArg Arr.b e |
            simpa [scalar] using congrArg Arr.c e | simpa [scalar] using congrArg Arr.d e

end Arr
end DSWBlock

end

end zArr

section zSlot

/-! Degree bounds with prescribed source and target weights. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K] {i j k s t : ℕ} {p b : K[X]}

def Slot (i j : ℕ) (p : K[X]) : Prop := p = 0 ∨ p.natDegree+j ≤ i

def rim (i j : ℕ) (p : K[X]) : K := if j ≤ i then p.coeff (i-j) else 0

@[simp] lemma slot_zero (i j : ℕ) : Slot i j (0:K[X]) := .inl rfl
@[simp] lemma rim_zero (i j : ℕ) : rim i j (0:K[X]) = 0 := by simp [rim]
@[simp] lemma rim_add (i j : ℕ) (p b : K[X]) :
    rim i j (p+b) = rim i j p + rim i j b := by simp [rim]; split <;> simp
@[simp] lemma rim_neg (i j : ℕ) (p : K[X]) : rim i j (-p) = -rim i j p := by
  simp [rim]; split <;> simp
@[simp] lemma rim_sub (i j : ℕ) (p b : K[X]) :
    rim i j (p-b) = rim i j p - rim i j b := by rw [sub_eq_add_neg,rim_add,rim_neg,sub_eq_add_neg]

lemma Slot.add (hp : Slot i j p) (hb : Slot i j b) : Slot i j (p+b) := by
  rcases hp with h|h
  · simpa [h] using hb
  rcases hb with h'|h'
  · simp [h',Slot,h]
  exact .inr (by have := natDegree_add_le p b; omega)

lemma Slot.neg (hp : Slot i j p) : Slot i j (-p) := by simpa [Slot] using hp

lemma Slot.sub (hp : Slot i j p) (hb : Slot i j b) : Slot i j (p-b) := by
  rw [sub_eq_add_neg]
  exact hp.add hb.neg

lemma Slot.mul (hp : Slot i j p) (hb : Slot j k b) : Slot i k (p*b) := by
  rcases hp with h|h
  · simp [h]
  rcases hb with h'|h'
  · simp [h']
  exact .inr (by have : (p*b).natDegree ≤ p.natDegree + b.natDegree := natDegree_mul_le; omega)

lemma Slot.times (hp : Slot i j p) (hb : Slot s t b) : Slot (i+s) (j+t) (p*b) := by
  rcases hp with h|h
  · simp [h]
  rcases hb with h'|h'
  · simp [h']
  exact .inr (by have : (p*b).natDegree ≤ p.natDegree + b.natDegree := natDegree_mul_le; omega)

lemma Slot.mono (hp : Slot i j p) (hh : i+t ≤ s+j) : Slot s t p :=
  hp.imp_right (fun h => by omega)

lemma rim_eq (h : p.natDegree+j = i) : rim i j p = p.leadingCoeff := by
  rw [rim,ite_eq_left (show j ≤ i by omega),show i-j=p.natDegree by omega,coeff_natDegree]

lemma rim_lt (h : p.natDegree+j < i) : rim i j p = 0 := by
  rw [rim,ite_eq_left (show j ≤ i by omega),coeff_eq_zero_of_natDegree_lt (by omega)]

lemma Slot.low (hp : Slot i j p) (hz : rim i j p = 0) : p = 0 ∨ p.natDegree+j < i := by
  rcases hp with h|h
  · exact .inl h
  rcases h.eq_or_lt with h'|h'
  · rw [rim_eq h',leadingCoeff_eq_zero] at hz
    exact .inl hz
  exact .inr h'

lemma Slot.top (hp : Slot i j p) (hz : rim i j p ≠ 0) : p ≠ 0 ∧ p.natDegree+j=i := by
  have h : p ≠ 0 := by intro h; simp [h] at hz
  exact ⟨h,((hp.resolve_left h).eq_or_lt.resolve_right fun ht => hz (rim_lt ht))⟩

lemma rim_times (hp : Slot i j p) (hb : Slot s t b) :
    rim (i+s) (j+t) (p*b) = rim i j p * rim s t b := by
  by_cases hp₀ : p = 0
  · simp [hp₀]
  by_cases hb₀ : b = 0
  · simp [hb₀]
  have hd := natDegree_mul hp₀ hb₀
  have h := hp.resolve_left hp₀
  have h' := hb.resolve_left hb₀
  rcases h.eq_or_lt with e|e
  · rcases h'.eq_or_lt with f|f
    · rw [rim_eq (p := p*b) (by omega),leadingCoeff_mul,rim_eq e,rim_eq f]
    rw [rim_lt (p := p*b) (by omega),rim_lt f,mul_zero]
  rw [rim_lt (p := p*b) (by omega),rim_lt e,zero_mul]

lemma rim_shift (p : K[X]) (h : i+t = s+j) : rim i j p = rim s t p := by
  simp only [rim]
  split_ifs <;> first | rfl | omega | rw [show i-j=s-t by omega]

lemma rim_mul (hp : Slot i j p) (hb : Slot j k b) :
    rim i k (p*b) = rim i j p * rim j k b := by
  rw [← rim_times hp hb]
  exact rim_shift _ (by omega)

lemma Slot.mem [Fintype K] (hp : Slot i j p) : p ∈ V K (i+1) :=
  mem_iff.mpr (hp.imp_right fun h => by omega)

end DSWBlock

end

end zSlot

section zShape

/-! Bounded maps between pairs of weights. A tight map has invertible leading
matrix. A bound after composing with a tight map is reflected back. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K]

structure Shape (u v s t : ℕ) (A : Arr K[X]) : Prop where
  a : Slot u s A.a
  b : Slot u t A.b
  c : Slot v s A.c
  d : Slot v t A.d

def edge (u v s t : ℕ) (A : Arr K[X]) : Arr K :=
  ⟨rim u s A.a,rim u t A.b,rim v s A.c,rim v t A.d⟩

structure Tight (u v s t : ℕ) (A : Arr K[X]) : Prop extends Shape u v s t A where
  full : (edge u v s t A).det ≠ 0

variable {u v s t i j : ℕ} {A B : Arr K[X]}

lemma Shape.mul (h : Shape u v i j A) (g : Shape i j s t B) : Shape u v s t (A*B) :=
  ⟨(h.a.mul g.a).add (h.b.mul g.c),(h.a.mul g.b).add (h.b.mul g.d),
    (h.c.mul g.a).add (h.d.mul g.c),(h.c.mul g.b).add (h.d.mul g.d)⟩

lemma edge_mul (h : Shape u v i j A) (g : Shape i j s t B) :
    edge u v s t (A*B) = edge u v i j A * edge i j s t B := by
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp only [edge,Arr.mul_a,Arr.mul_b,Arr.mul_c,Arr.mul_d,rim_add,
    rim_mul h.a g.a,rim_mul h.a g.b,rim_mul h.b g.c,rim_mul h.b g.d,
    rim_mul h.c g.a,rim_mul h.c g.b,rim_mul h.d g.c,rim_mul h.d g.d]

lemma Tight.mul (h : Tight u v i j A) (g : Tight i j s t B) : Tight u v s t (A*B) :=
  ⟨h.toShape.mul g.toShape,by
    rw [edge_mul h.toShape g.toShape, Arr.det_mul]
    exact mul_ne_zero h.full g.full⟩

lemma Shape.det (h : Shape u v s t A) : Slot (u+v) (s+t) A.det :=
  (h.a.times h.d).sub ((h.b.times h.c).mono (by omega))

lemma edge_det (h : Shape u v s t A) :
    (edge u v s t A).det = rim (u+v) (s+t) A.det := by
  simp only [Arr.det,edge,rim_sub,rim_times h.a h.d,← rim_times h.b h.c]
  rw [rim_shift (A.b*A.c) (i := u+v) (j := t+s) (s := u+v) (t := s+t) (by omega)]

lemma Tight.deg (h : Tight u v s t A) :
    A.det ≠ 0 ∧ A.det.natDegree+(s+t)=u+v :=
  h.toShape.det.top ((edge_det h.toShape) ▸ h.full)

lemma Tight.of_deg (h : Shape u v s t A) (hn : A.det ≠ 0) (hd : A.det.natDegree+(s+t)=u+v) :
    Tight u v s t A := by
  refine ⟨h,?_⟩
  rw [edge_det h,rim_eq hd]
  exact leadingCoeff_ne_zero.mpr hn

lemma Shape.reflect (h : Shape u v s t (A*B)) (g : Tight i j s t B) :
    Shape u v i j A := by
  obtain ⟨hn,hd⟩ := g.deg
  have hB := g.toShape
  have e : (A*B)*B.adj = A*Arr.scalar B.det := by rw [mul_assoc,B.mul_adj]
  have hc {x : K[X]} {w r : ℕ} (hx : Slot (w+B.det.natDegree) r (x*B.det)) :
      Slot w r x := by
    by_cases h₀ : x = 0
    · simp [h₀]
    have he := hx.resolve_left (mul_ne_zero h₀ hn)
    rw [natDegree_mul h₀ hn] at he
    exact .inr (by omega)
  constructor
  · apply hc
    have he : (A*B).a*B.d-(A*B).b*B.c=A.a*B.det := by
      simpa [Arr.adj,Arr.scalar,sub_eq_add_neg] using congrArg Arr.a e
    rw [← he]
    exact ((h.a.times hB.d).sub ((h.b.times hB.c).mono (by omega))).mono (by omega)
  · apply hc
    have he : (A*B).b*B.a-(A*B).a*B.b=A.b*B.det := by
      simpa [Arr.adj,Arr.scalar,sub_eq_add_neg,add_comm] using congrArg Arr.b e
    rw [← he]
    exact ((h.b.times hB.a).sub ((h.a.times hB.b).mono (by omega))).mono (by omega)
  · apply hc
    have he : (A*B).c*B.d-(A*B).d*B.c=A.c*B.det := by
      simpa [Arr.adj,Arr.scalar,sub_eq_add_neg] using congrArg Arr.c e
    rw [← he]
    exact ((h.c.times hB.d).sub ((h.d.times hB.c).mono (by omega))).mono (by omega)
  · apply hc
    have he : (A*B).d*B.a-(A*B).c*B.b=A.d*B.det := by
      simpa [Arr.adj,Arr.scalar,sub_eq_add_neg,add_comm] using congrArg Arr.d e
    rw [← he]
    exact ((h.d.times hB.a).sub ((h.c.times hB.b).mono (by omega))).mono (by omega)

end DSWBlock

end

end zShape
