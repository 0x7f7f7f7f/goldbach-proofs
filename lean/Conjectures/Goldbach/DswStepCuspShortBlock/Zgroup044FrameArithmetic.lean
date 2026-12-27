import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup043SplitTest

section zFrameArithmetic

/-! Arbitrary (possibly unordered) height pairs. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Transfer
variable {K : Type} [Field K] {u v s t i j n : ℕ} {A : Arr K[X]} {H : K[X]} {D : Arr K}

lemma shift_shape : Shape (u+n) (v+n) (s+n) (t+n) A ↔ Shape u v s t A := by
  refine ⟨fun h => ?_,fun h => h.shift n⟩
  exact ⟨h.a.mono (by omega),h.b.mono (by omega),h.c.mono (by omega),h.d.mono (by omega)⟩

lemma shape_constant {a : K} (ha : a=0 ∨ s ≤ u) : Slot u s (C a) := by
  rcases ha with h|h
  · simp [h]
  exact .inr (by rwa [natDegree_C,zero_add])

lemma edge_one (u v : ℕ) : edge u v u v (1:Arr K[X]) = 1 := by
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [edge,rim]

lemma layer_mul (A B : Arr K[X]) :
    layer 0 (A*B) = layer 0 A * layer 0 B := by
  rw [layer_zero,Arr.map_mul,layer_zero,layer_zero]

lemma layer_const (D : Arr K) : layer 0 (D.map C) = D := by simp [layer,Arr.map]

lemma eval_layer (A : Arr K[X]) : layer 0 A = A.map (evalRingHom 0) := layer_zero A

variable [Fintype K]

lemma frame_spec :
    A ∈ framed u v s t H D ↔ A.det=H ∧ D.det ≠ 0 ∧ Shape u v s t A ∧ edge u v s t A=D := by
  rw [framed,mem_filter,mem_bases]
  exact ⟨fun ⟨⟨he,h⟩,hd⟩ => ⟨he,hd ▸ h.full,h.toShape,hd⟩,fun ⟨he,hn,h,hd⟩ =>
    ⟨⟨he,⟨h,by rwa [hd]⟩⟩,hd⟩⟩

lemma frame_shift (u v s t n : ℕ) (H : K[X]) (D : Arr K) :
    framed (u+n) (v+n) (s+n) (t+n) H D = framed u v s t H D := by
  ext A
  rw [frame_spec,frame_spec,shift_shape,edge_shift]

lemma frame_mul {B : Arr K[X]} {G : K[X]} {E : Arr K}
    (ha : A ∈ framed u v i j H D) (hb : B ∈ framed i j s t G E) :
    A*B ∈ framed u v s t (H*G) (D*E) := by
  obtain ⟨he,hn,hs,ht⟩ := frame_spec.mp ha
  obtain ⟨he',hn',hs',ht'⟩ := frame_spec.mp hb
  exact frame_spec.mpr ⟨by rw [Arr.det_mul,he,he'],
    by rw [Arr.det_mul]; exact mul_ne_zero hn hn',hs.mul hs',
    by rw [edge_mul hs hs',ht,ht']⟩

lemma constant_frame (h : Shape u v s t (D.map C))
    (he : s+t=u+v) (hd : D.det ≠ 0) :
    D.map C ∈ framed u v s t (C D.det) (edge u v s t (D.map C)) := by
  have hh := Tight.of_deg h (by rw [Arr.det_map]; exact C_ne_zero.mpr hd)
    (by rw [Arr.det_map,natDegree_C,zero_add,he])
  exact frame_spec.mpr ⟨Arr.det_map _ _,hh.full,h,rfl⟩

end DSWBlock.Transfer

end

end zFrameArithmetic

section zBasisChange

/-! Constant bases compatible with two ordered degree bounds.
The ordering of the two bounds may change. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Transfer

structure Change (K : Type) [Field K] (u v i j : ℕ) where
  fwd : Arr K
  inv : Arr K
  left : inv*fwd=1
  right : fwd*inv=1
  forward : Shape u v i j (fwd.map C)
  backward : Shape i j u v (inv.map C)
  deg : i+j=u+v

namespace Change
variable {K : Type} [Field K] {u v i j s t k l : ℕ}

def rev (U : Change K u v i j) : Change K i j u v :=
  ⟨U.inv,U.fwd,U.right,U.left,U.backward,U.forward,U.deg.symm⟩

def same (K : Type) [Field K] (u v : ℕ) : Change K u v u v :=
  ⟨1,1,one_mul _,one_mul _,by
    rw [Arr.map_one]
    exact ⟨.inr (by simp),slot_zero _ _,slot_zero _ _,.inr (by simp)⟩,by
    rw [Arr.map_one]
    exact ⟨.inr (by simp),slot_zero _ _,slot_zero _ _,.inr (by simp)⟩,rfl⟩

def flip (K : Type) [Field K] (u v : ℕ) : Change K u v v u :=
  ⟨⟨0,1,1,0⟩,⟨0,1,1,0⟩,by (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp,by (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp,by
    constructor <;> apply shape_constant <;> simp,by
    constructor <;> apply shape_constant <;> simp,by omega⟩

variable (U : Change K u v i j)

def lead := edge u v i j (U.fwd.map C)

lemma det_left : U.inv.det * U.fwd.det = 1 := by rw [← Arr.det_mul,U.left,Arr.det_one]
lemma det_right : U.fwd.det * U.inv.det = 1 := by rw [← Arr.det_mul,U.right,Arr.det_one]
lemma det_ne : U.fwd.det ≠ 0 := left_ne_zero_of_mul (U.det_right ▸ one_ne_zero : _ ≠ (0:K))

lemma lead_left : U.rev.lead * U.lead = 1 := by
  change edge i j u v (U.inv.map C) * edge u v i j (U.fwd.map C) = _
  rw [← edge_mul U.backward U.forward,← Arr.map_mul,U.left,Arr.map_one,edge_one]

lemma lead_right : U.lead * U.rev.lead = 1 := by
  change edge u v i j (U.fwd.map C) * edge i j u v (U.inv.map C) = _
  rw [← edge_mul U.forward U.backward,← Arr.map_mul,U.right,Arr.map_one,edge_one]

variable (V : Change K s t k l)

def transform (A : Arr K[X]) := U.fwd.map C * A * V.inv.map C
def constMap (A : Arr K) := U.fwd * A * V.inv
def scalar := U.fwd.det * V.inv.det

lemma scalar_ne : U.scalar V ≠ 0 := mul_ne_zero U.det_ne V.rev.det_ne

lemma left_transform (A : Arr K[X]) : U.rev.transform V.rev (U.transform V A)=A := by
  change U.inv.map C * (U.fwd.map C * A * V.inv.map C) * V.fwd.map C=A
  rw [← mul_assoc,← mul_assoc,← Arr.map_mul,U.left,Arr.map_one,one_mul,
    mul_assoc,← Arr.map_mul,V.left,Arr.map_one,mul_one]

lemma left_constMap (A : Arr K) : U.rev.constMap V.rev (U.constMap V A)=A := by
  change U.inv * (U.fwd * A * V.inv) * V.fwd=A
  rw [← mul_assoc,← mul_assoc,U.left,one_mul,mul_assoc,V.left,mul_one]

def perm : Equiv.Perm (Arr K) where
  toFun := U.constMap V
  invFun := U.rev.constMap V.rev
  left_inv := U.left_constMap V
  right_inv := U.rev.left_constMap V.rev

lemma layer_transform (A : Arr K[X]) :
    layer 0 (U.transform V A) = U.constMap V (layer 0 A) := by
  rw [transform,layer_mul,layer_mul,layer_const,layer_const,constMap]

lemma det_constMap (A : Arr K) : (U.constMap V A).det = U.scalar V * A.det := by
  rw [constMap,Arr.det_mul,Arr.det_mul,scalar]
  ring

end Change
end DSWBlock.Transfer

end

end zBasisChange

section zChangeSum

/-! Transport of framed sums under constant changes of basis. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Transfer.Change
variable {K : Type} [Field K] {u v i j s t k l : ℕ}
  (U : Change K u v i j) (V : Change K s t k l)

def leading (D : Arr K) := U.lead * D * V.rev.lead

lemma scalar_left : U.rev.scalar V.rev * U.scalar V = 1 := by
  change U.inv.det * V.fwd.det * (U.fwd.det * V.inv.det) = 1
  rw [mul_mul_mul_comm,U.det_left,V.det_right,mul_one]

lemma leading_left (D : Arr K) : U.rev.leading V.rev (U.leading V D) = D := by
  change U.rev.lead * (U.lead * D * V.rev.lead) * V.lead=D
  rw [← mul_assoc,← mul_assoc,U.lead_left,one_mul,mul_assoc,V.lead_left,mul_one]

lemma poly_left (H : K[X]) : C (U.rev.scalar V.rev) * (C (U.scalar V) * H)=H := by
  rw [← mul_assoc,← map_mul,U.scalar_left,map_one,one_mul]

variable [Fintype K] {A : Arr K[X]} {H : K[X]} {D : Arr K}

lemma frame : U.fwd.map C ∈ framed u v i j (C U.fwd.det) U.lead :=
  constant_frame U.forward U.deg U.det_ne

lemma transform_mem (h : A ∈ framed i j k l H D) :
    U.transform V A ∈ framed u v s t (C (U.scalar V)*H) (U.leading V D) := by
  have he := frame_mul (frame_mul U.frame h) V.rev.frame
  have hm : C (U.scalar V)*H=C U.fwd.det*H*C V.rev.fwd.det := by
    rw [scalar,map_mul,mul_right_comm]
    rfl
  rw [hm]
  exact he

lemma sum_transform (H : K[X]) (D : Arr K) (f : Arr K[X] → ℂ) :
    (∑ A ∈ framed i j k l H D, f A) =
    ∑ A ∈ framed u v s t (C (U.scalar V)*H) (U.leading V D), f (U.rev.transform V.rev A) := by
  refine sum_nbij' (U.transform V) (U.rev.transform V.rev)
    (fun _ h => U.transform_mem V h) ?_ (fun _ _ => U.left_transform V _)
    (fun _ _ => U.rev.left_transform V.rev _) (fun _ _ => by rw [left_transform])
  intro A h
  have hv := U.rev.transform_mem V.rev h
  rwa [U.poly_left,U.leading_left] at hv

lemma ground {h : K} {f : Arr K → ℂ} (hf : Ground h f) :
    Ground (U.scalar V*h) (fun M => f (U.rev.constMap V.rev M)) := by
  refine ⟨?_,(Equiv.sum_comp (U.rev.perm V.rev) f).trans hf.2⟩
  intro M hn
  apply hf.1
  intro he
  apply hn
  rw [← he,← U.det_constMap V]
  exact congrArg Arr.det (U.rev.left_constMap V.rev M).symm

lemma size_change (f : Arr K → ℂ) : size (fun M => f (U.rev.constMap V.rev M))=size f :=
  Equiv.sum_comp (U.rev.perm V.rev) (fun M => ‖f M‖)

end DSWBlock.Transfer.Change

end

end zChangeSum

section zUnordered

/-! The rational-point estimate with arbitrary degree bounds. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Transfer
variable {K : Type} [Field K] [Fintype K] {u v s t n : ℕ} {H : K[X]}
  {ψ : K → ℂ} {f : Arr K → ℂ}

lemma cost_mono (Q : Quad K) (H : K[X]) (hn : u ≤ n) : cost Q u H ≤ cost Q n H := by
  unfold cost sieveCost
  gcongr

lemma ordered_bound (Q : Quad K) (ho : Odd (Fintype.card K)) (hψ : Good ψ)
    (hh : eval 0 H ≠ 0) (hf : Ground (eval 0 H) f)
    (hv : v ≤ u) (ht : t ≤ s) (hu : u ≤ n) (D : Arr K) :
    ‖∑ A ∈ framed u v s t H D, f (layer 0 A)‖ ≤
      cost Q n H * (Fintype.card K:ℝ)^n * size f := by
  have hn : H ≠ 0 := by rintro rfl; simp at hh
  have hc := cost_nonneg Q n H
  have hs := size_nonneg f
  by_cases he : (framed u v s t H D).Nonempty
  · obtain ⟨A,hA⟩ := he
    have hm := frame_spec.mp hA
    have hd := hm.2.2.1.bounds (by rwa [hm.1]) hv ht
    have h := frame_shift (u-t) (v-t) (s-t) 0 t H D
    rw [Nat.sub_add_cancel (by omega : t ≤ u),Nat.sub_add_cancel hd.2,
      Nat.sub_add_cancel ht,zero_add] at h
    rw [h]
    have hx : u-t ≤ n := by omega
    refine (local_matrix Q ho hψ hh hf (Nat.sub_le_sub_right hv t) _ D).trans ?_
    apply mul_le_mul_of_nonneg_right _ hs
    apply mul_le_mul (cost_mono Q H hx) _ (by positivity) hc
    exact pow_le_pow_right₀ (by exact_mod_cast Fintype.card_pos) hx
  rw [not_nonempty_iff_eq_empty.mp he,sum_empty,norm_zero]
  positivity

omit [Fintype K] in
lemma sort_change (K : Type) [Field K] (u v : ℕ) :
    Nonempty (Change K (max u v) (min u v) u v) := by
  rcases le_total u v with h|h
  · rw [max_eq_right h,min_eq_left h]; exact ⟨Change.flip _ _ _⟩
  rw [max_eq_left h,min_eq_right h]; exact ⟨Change.same _ _ _⟩

theorem any_bound (Q : Quad K) (ho : Odd (Fintype.card K)) (hψ : Good ψ)
    (hh : eval 0 H ≠ 0) (hf : Ground (eval 0 H) f)
    (hu : u ≤ n) (hv : v ≤ n) (s t : ℕ) (D : Arr K) :
    ‖∑ A ∈ framed u v s t H D, f (layer 0 A)‖ ≤
      cost Q n H * (Fintype.card K:ℝ)^n * size f := by
  obtain ⟨U⟩ := sort_change K u v
  obtain ⟨V⟩ := sort_change K s t
  have hn : H ≠ 0 := by rintro rfl; simp at hh
  have h' : eval 0 (C (U.scalar V)*H) ≠ 0 := by
    rw [eval_mul,eval_C]
    exact mul_ne_zero (U.scalar_ne V) hh
  have hf' : Ground (eval 0 (C (U.scalar V)*H)) (fun M => f (U.rev.constMap V.rev M)) := by
    rw [eval_mul,eval_C]
    exact U.ground V hf
  have he := ordered_bound Q ho hψ h' hf' (min_le_max : min u v ≤ max u v) (min_le_max : min s t ≤ max s t)
    (max_le hu hv) (U.leading V D)
  rw [U.size_change V,cost_unit Q n (U.scalar_ne V) hn] at he
  rw [U.sum_transform V]
  simp only [Change.layer_transform]
  exact he

end DSWBlock.Transfer

end

end zUnordered

section zExchange

/-! A determinant-preserving change of lattices at X. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Transfer
variable {K : Type} [Field K] {u v s t : ℕ} {a : K} {p : K[X]}

lemma pin_X : Pin u t a (X*p) ↔ Pin u (t+1) a p := by
  simpa only [natDegree_X] using (pin_div (u := u) (s := t) (a := a) (p := p) monic_X)

lemma pin_shift : Pin (u+1) (t+1) a p ↔ Pin u t a p := by
  rw [Pin,Pin,rim_shift p (by omega : u+1+t=u+(t+1))]
  exact and_congr ⟨fun h => h.mono (by omega),fun h => h.mono (by omega)⟩ Iff.rfl

def down (A : Arr K[X]) : Arr K[X] := ⟨A.a,A.b.divX,X*A.c,A.d⟩
def up (B : Arr K[X]) : Arr K[X] := ⟨B.a,X*B.b,B.c.divX,B.d⟩

structure Exchange (A B : Arr K[X]) : Prop where
  a : A.a=B.a
  b : A.b=X*B.b
  c : X*A.c=B.c
  d : A.d=B.d

variable {A B : Arr K[X]} {H : K[X]} {D : Arr K}

lemma to_down (h : (layer 0 A).b=0) : Exchange A (down A) := by
  change A.b.coeff 0=0 at h
  exact ⟨rfl,by simpa only [down,h,map_zero,add_zero] using (X_mul_divX_add A.b).symm,rfl,rfl⟩

lemma to_up (h : (layer 0 B).c=0) : Exchange (up B) B := by
  change B.c.coeff 0=0 at h
  exact ⟨rfl,rfl,by simpa only [up,h,map_zero,add_zero] using X_mul_divX_add B.c,rfl⟩

lemma Exchange.low_b (he : Exchange A B) : (layer 0 A).b=0 := by
  simp [layer,he.b]

lemma Exchange.low_c (he : Exchange A B) : (layer 0 B).c=0 := by
  simp [layer,← he.c]

lemma Exchange.down_eq (he : Exchange A B) : down A=B := by
  apply Arr.ext <;> ext i <;> simp [down,he.a,he.b,he.c,he.d]

lemma Exchange.up_eq (he : Exchange A B) : up B=A := by
  apply Arr.ext <;> ext i <;> simp [up,← he.a,← he.b,← he.c,← he.d]

lemma Exchange.det (he : Exchange A B) : A.det=B.det := by
  rw [Arr.det,Arr.det,he.a,he.b,← he.c,he.d]
  ring

variable [Fintype K]

lemma pins : A ∈ framed u v s t H D ↔
    A.det=H ∧ D.det ≠ 0 ∧ Pin u s D.a A.a ∧ Pin u t D.b A.b ∧
      Pin v s D.c A.c ∧ Pin v t D.d A.d := by
  rw [frame_spec]
  constructor
  · rintro ⟨hd,hn,h,rfl⟩
    exact ⟨hd,hn,⟨h.a,rfl⟩,⟨h.b,rfl⟩,⟨h.c,rfl⟩,⟨h.d,rfl⟩⟩
  rintro ⟨hd,hn,ha,hb,hc,he⟩
  exact ⟨hd,hn,⟨ha.1,hb.1,hc.1,he.1⟩,Arr.ext ha.2 hb.2 hc.2 he.2⟩

lemma Exchange.mem (he : Exchange A B) :
    A ∈ framed u v s t H D ↔ B ∈ framed u (v+1) s (t+1) H D := by
  rw [pins,pins,he.det,he.a,he.b,← he.c,he.d,pin_X,pin_X,pin_shift,pin_shift]

end DSWBlock.Transfer

end

end zExchange

section zTangentWeight

/-! A centred weight of the tangent coordinate becomes a centred weight
on one unipotent coset in the constant matrix space. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Transfer
variable {K : Type} [Field K] [Fintype K] {H : K[X]}

def along (g : K → ℂ) (h r : K) (M : Arr K) :=
  if M.det=h ∧ M.c=0 ∧ M.d=1 then g (M.b+M.a*r) else 0

lemma along_ground {g : K → ℂ} (hg : (∑ b, g b)=0) (h r : K) :
    Ground h (along g h r) := by
  refine ⟨fun M he => by simp [along,he],?_⟩
  simp only [along]
  rw [← sum_filter]
  refine Eq.trans ?_ ((Equiv.sum_comp (Equiv.addRight (h*r)) g).trans hg)
  symm
  refine sum_nbij' (fun b => (⟨h,b,0,1⟩ : Arr K)) Arr.b
    (fun _ _ => mem_filter.mpr ⟨mem_univ _,by simp [Arr.det]⟩)
    (fun _ _ => mem_univ _) (fun _ _ => rfl) ?_ (fun _ _ => rfl)
  intro M hM
  obtain ⟨-,he,hc,hd⟩ := mem_filter.mp hM
  rw [Arr.det,hd,hc,mul_one,mul_zero,sub_zero] at he
  exact Arr.ext he.symm rfl hc.symm hd.symm

lemma along_size {g : K → ℂ} {B : ℝ} (hb : 0 ≤ B) (hB : ∀ b, ‖g b‖ ≤ B)
    (h r : K) : size (along g h r) ≤ (Fintype.card (Arr K):ℝ)*B := by
  apply size_le
  intro M
  unfold along
  split
  · exact hB _
  rwa [norm_zero]

def hits (A : Arr K[X]) := (layer 0 A).b=0 ∧ (layer 0 A).d=1
def exits (A : Arr K[X]) := (layer 0 A).c=0 ∧ (layer 0 A).d=1

lemma exchange_sum (H : K[X]) (D : Arr K) (u v s t : ℕ)
    (F : Arr K[X] → ℂ) (g : K → ℂ) (r : K)
    (he : ∀ A B, Exchange A B → (layer 0 A).d=1 →
      F A = g ((layer 0 B).b+(layer 0 B).a*r)) :
    (∑ A ∈ framed u v s t H D, if hits A then F A else 0) =
      ∑ B ∈ framed u (v+1) s (t+1) H D, along g (eval 0 H) r (layer 0 B) := by
  have ht (B) (hB : B ∈ framed u (v+1) s (t+1) H D) :
      along g (eval 0 H) r (layer 0 B) =
      if exits B then g ((layer 0 B).b+(layer 0 B).a*r) else 0 := by
    simp only [along,layer_det H B (frame_spec.mp hB).1,true_and,exits]
    congr 1
  rw [sum_congr rfl ht,← sum_filter,← sum_filter]
  refine sum_nbij' down up ?_ ?_ ?_ ?_ ?_
  · intro A hA
    obtain ⟨hf,hb,hd⟩ := mem_filter.mp hA
    have hx := to_down hb
    exact mem_filter.mpr ⟨hx.mem.mp hf,hx.low_c,hd⟩
  · intro B hB
    obtain ⟨hf,hc,hd⟩ := mem_filter.mp hB
    have hx := to_up hc
    exact mem_filter.mpr ⟨hx.mem.mpr hf,hx.low_b,hd⟩
  · exact fun A hA => (to_down (mem_filter.mp hA).2.1).up_eq
  · exact fun B hB => (to_up (mem_filter.mp hB).2.1).down_eq
  intro A hA
  exact he A _ (to_down (mem_filter.mp hA).2.1) (mem_filter.mp hA).2.2

end DSWBlock.Transfer

end

end zTangentWeight
