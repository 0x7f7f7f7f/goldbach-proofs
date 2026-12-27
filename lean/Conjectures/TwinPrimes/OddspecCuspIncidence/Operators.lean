import Conjectures.Goldbach.DswStepCuspShortBlock
import Conjectures.TwinPrimes.OddspecCenteredPlancherel
import Conjectures.TwinPrimes.OddspecCuspFourier

/-
SPDX-License-Identifier: Apache-2.0

Long windows in the function-field double-cusp inequality.
The spectral input is the verified short-block development. The geometric
idea is the reduction of test matrices in Du, Shen and Wang, Proposition 2.7.
For each digit, all the shears that preserve the leading frame are retained.
Their collision count gives the two positive parts in the final exponent.
-/

/-

Polynomial test vectors for the long windows in Du, Shen and Wang,
On Twin Primes and Goldbach Representations over Finite Fields, Proposition 2.7.
The underlying matrix calculus and the spectral estimates are from the verified
DSW short-block proof. Here a boundary digit is reduced with its leading frame.
-/

noncomputable section
open Polynomial Finset CuspWindow DSWBlock DSWBlock.Arr
open scoped Classical

namespace IncidenceWindow
variable {K : Type} [Field K]
variable {i j u v s t d : ℕ} {A B : Arr K[X]} {x y : K[X]}

lemma adjTimes {R : Type} [CommRing R] (A B : Arr R) :
    (A*B).adj = B.adj * A.adj := by
  apply Arr.ext <;> simp [adj] <;> ring

lemma invL {R : Type} [CommRing R] {A : Arr R} (ha : A.det=1) : A.adj*A=1 := by
  rw [adj_mul,ha,scalar_one]

lemma invR {R : Type} [CommRing R] {A : Arr R} (ha : A.det=1) : A*A.adj=1 := by
  rw [mul_adj,ha,scalar_one]

lemma shapeAdj (h : Shape d d u v A) (hd : u ≤ d) (hv : v ≤ d) :
    Shape (d-v) (d-u) 0 0 A.adj :=
  ⟨h.d.mono (by omega),h.b.neg.mono (by omega),
    h.c.neg.mono (by omega),h.a.mono (by omega)⟩

lemma shiftShape (h : Shape u v s t A) :
    Shape (u+i) (v+i) (s+i) (t+i) A :=
  ⟨h.a.mono (by omega),h.b.mono (by omega),h.c.mono (by omega),h.d.mono (by omega)⟩

lemma shiftEdge (A : Arr K[X]) (u v s t i : ℕ) :
    edge (u+i) (v+i) (s+i) (t+i) A = edge u v s t A := by
  apply Arr.ext <;> exact rim_shift _ (by omega)

lemma tightAdj (h : Tight u v 0 0 A) (hu : d=v+s) (hv : d=u+t) :
    Shape d d s t A.adj :=
  ⟨h.d.mono (by omega),h.b.neg.mono (by omega),h.c.neg.mono (by omega),h.a.mono (by omega)⟩

lemma tightAdjEdge (A : Arr K[X]) (hu : d=v+s) (hv : d=u+t) :
    edge d d s t A.adj = (edge u v 0 0 A).adj := by
  apply Arr.ext
  · exact rim_shift A.d (i := d) (j := s) (s := v) (t := 0) (by omega)
  · change rim d t (-A.b) = -rim u 0 A.b
    rw [rim_neg,rim_shift A.b (i := d) (j := t) (s := u) (t := 0) (by omega)]
  · change rim d s (-A.c) = -rim v 0 A.c
    rw [rim_neg,rim_shift A.c (i := d) (j := s) (s := v) (t := 0) (by omega)]
  · exact rim_shift A.a (i := d) (j := t) (s := u) (t := 0) (by omega)

def panel (i : ℕ) (x : K[X]) : Arr K[X] := ⟨1,-x,0,X^i⟩

@[simp] lemma panel_det (i : ℕ) (x : K[X]) : (panel i x).det = X^i := by simp [panel,det]

structure Frame (K : Type) [Field K] (i : ℕ) (x : K[X]) where
  u : ℕ
  v : ℕ
  N : Arr K[X]
  B : Arr K[X]
  le : v ≤ u
  unimod : N.det = 1
  fixed : B.det = X^i
  tight : Tight u v 0 0 B
  product : N * B = panel i x

theorem frameExists (i : ℕ) (x : K[X]) : Nonempty (Frame K i x) := by
  obtain ⟨u,v,h,B,hB,ht,N,hN,he⟩ := DSWBlock.reduce
    (show (panel i x).det ≠ 0 by simp) 0 0
  exact ⟨⟨u,v,N,B,h,hN,by simpa using hB,ht,he⟩⟩

def base (i : ℕ) (x : K[X]) : Frame K i x := Classical.choice (frameExists _ _)

namespace Frame
variable (a : Frame K i x)

lemma size : a.u + a.v = i := by
  have h := a.tight.deg.2
  rw [a.fixed,natDegree_X_pow] at h
  omega

def face := edge a.u a.v 0 0 a.B

lemma face_det : a.face.det=1 := by
  unfold face
  rw [edge_det a.tight.toShape,a.fixed,a.size,zero_add,rim_eq (by simp),monic_X_pow _]

def excess := a.u-a.v

lemma shape_left : Shape i i a.u a.v a.B.adj := tightAdj a.tight
  (by rw [add_comm,a.size]) a.size.symm

lemma edge_left : edge i i a.u a.v a.B.adj = a.face.adj :=
  tightAdjEdge _ (by rw [add_comm,a.size]) a.size.symm

variable [Fintype K]

lemma shearShape {z : K[X]} (hz : z ∈ V K a.excess) :
    Shape a.u a.v a.u a.v (upper z) ∧ edge a.u a.v a.u a.v (upper z) = 1 := by
  have h₁ := (rim_zero_iff (p := z) a.le).mpr hz
  have h₂ := (rim_one_iff (K := K) (p := (1:K[X])) (le_refl a.u)).mpr
    (mem_M.mpr ⟨monic_one,by simp⟩)
  have h₃ := (rim_one_iff (K := K) (p := (1:K[X])) (le_refl a.v)).mpr
    (mem_M.mpr ⟨monic_one,by simp⟩)
  refine ⟨⟨h₂.1,h₁.1,Or.inl rfl,h₃.1⟩,Arr.ext h₂.2 h₁.2 ?_ h₃.2⟩
  simp [edge,upper,rim]

def shear (z : K[X]) (hz : z ∈ V K a.excess) : Frame K i x where
  u := a.u
  v := a.v
  N := a.N * upper (-z)
  B := upper z * a.B
  le := a.le
  unimod := by rw [det_mul,a.unimod,det_upper,mul_one]
  fixed := by rw [det_mul,det_upper,one_mul,a.fixed]
  tight := by
    have h := (a.shearShape hz).1
    refine ⟨h.mul a.tight.toShape,?_⟩
    rw [edge_mul h a.tight.toShape,(a.shearShape hz).2,one_mul]
    exact a.tight.full
  product := by rw [mul_assoc,← mul_assoc (upper (-z)),upper_add,neg_add_cancel,upper_zero,
      one_mul,a.product]

lemma shear_face (z : K[X]) (hz : z ∈ V K a.excess) : (a.shear z hz).face = a.face := by
  change edge a.u a.v 0 0 (upper z * a.B) = _
  rw [edge_mul (a.shearShape hz).1 a.tight.toShape,(a.shearShape hz).2,one_mul]
  rfl

lemma shear_inj {z w : K[X]} (hz : z ∈ V K a.excess) (hw : w ∈ V K a.excess)
    (he : (a.shear z hz).N = (a.shear w hw).N) : z = w := by
  change a.N * upper (-z) = a.N * upper (-w) at he
  have h := congrArg (a.N.adj * ·) he
  rw [← mul_assoc,← mul_assoc,invL a.unimod,one_mul,one_mul] at h
  exact neg_injective (congrArg Arr.b h)

end Frame
end IncidenceWindow

end

/-
Uniqueness of a transition of given lower left entry between reduced panels.
-/

noncomputable section
open Polynomial Finset CuspWindow DSWBlock DSWBlock.Arr
open scoped Classical

namespace IncidenceWindow
variable {K : Type} [Field K] {i j : ℕ} {x y z : K[X]}

lemma sameEdge {a : Frame K i x} {b : Frame K i y}
    (hv : a.v=b.v) (he : a.face=b.face) :
    Shape i i 0 0 ((panel i y).adj * (b.N * a.N.adj) * panel i x) ∧
    edge i i 0 0 ((panel i y).adj * (b.N * a.N.adj) * panel i x) = 1 := by
  have hu : b.u=a.u := by have := a.size; have := b.size; omega
  have h₁ : Shape i i a.u a.v b.B.adj := by rw [← hu,hv]; exact b.shape_left
  have h₂ : edge i i a.u a.v b.B.adj = b.face.adj := by rw [← hu,hv]; exact b.edge_left
  rw [← a.product,← b.product,adjTimes,← mul_assoc,← mul_assoc, mul_assoc b.B.adj,
      invL b.unimod,mul_one,mul_assoc b.B.adj, invL a.unimod,mul_one]
  refine ⟨h₁.mul a.tight.toShape,?_⟩
  rw [edge_mul h₁ a.tight.toShape,h₂,← he]
  exact invL a.face_det

variable [Fintype K]

lemma shortMul {c t : K[X]} (hc : c ≠ 0) (h : c*t ∈ V K c.natDegree) : t=0 := by
  by_contra ht
  have hh := (mem_iff.mp h).resolve_left (mul_ne_zero hc ht)
  rw [natDegree_mul hc ht] at hh
  omega

lemma xmul {t : K[X]} (h : X^i*t ∈ V K i) : t=0 := by
  apply shortMul (monic_X_pow i).ne_zero
  rwa [natDegree_X_pow]

lemma lowerLeft {a : Frame K i x} {b : Frame K i y}
    (hv : a.v=b.v) (he : a.face=b.face) :
    (b.N*a.N.adj).c ∈ V K i ∧
      ((b.N*a.N.adj).d * X^i - (b.N*a.N.adj).c * x) ∈ M K i := by
  let P := b.N*a.N.adj
  obtain ⟨h₁,h₂⟩ := sameEdge hv he
  have h₃ := (rim_zero_iff (p := ((panel i y).adj * P * panel i x).c)
      (Nat.zero_le i)).mp ⟨h₁.c,congrArg Arr.c h₂⟩
  have h₄ := (rim_one_iff (p := ((panel i y).adj * P * panel i x).d)
      (Nat.zero_le i)).mp ⟨h₁.d,congrArg Arr.d h₂⟩
  simp only [panel,adj,mul_c,mul_d,neg_zero,zero_mul,one_mul,mul_one,mul_zero,
    zero_add,add_zero,mul_neg,neg_add_eq_sub,Nat.sub_zero] at h₃ h₄
  exact ⟨h₃,h₄⟩

lemma sameBottom {a : Frame K i x} {b : Frame K i y} {c : Frame K i z}
    (hv : a.v=b.v) (he : a.face=b.face) (hv' : a.v=c.v) (he' : a.face=c.face)
    (hc : (b.N*a.N.adj).c=(c.N*a.N.adj).c) : (b.N*a.N.adj).d=(c.N*a.N.adj).d := by
  have h := (lowerLeft hv he).2
  rw [hc] at h
  have h₁ : ∀ {s t : K[X]}, s ∈ M K i → t ∈ M K i → s-t ∈ V K i := by
    intro s t hs ht
    obtain ⟨s',hs',rfl⟩ := mem_image.mp hs
    obtain ⟨t',ht',rfl⟩ := mem_image.mp ht
    rw [add_sub_add_left_eq_sub]
    exact V_sub hs' ht'
  have h₂ := h₁ h (lowerLeft hv' he').2
  rw [sub_sub_sub_cancel_right,← sub_mul,mul_comm] at h₂
  exact sub_eq_zero.mp (xmul h₂)

lemma transitionUpper {a : Frame K i x} {b : Frame K i y} {c : Frame K i z}
    (hv : a.v=b.v) (he : a.face=b.face) (hv' : a.v=c.v) (he' : a.face=c.face)
    (hc : (b.N*a.N.adj).c=(c.N*a.N.adj).c) : ∃ t, c.N*b.N.adj = upper t := by
  have hd := sameBottom hv he hv' he' hc
  let P := b.N*a.N.adj
  let Q := c.N*a.N.adj
  have hp : P.det=1 := by simp [P,a.unimod,b.unimod]
  have hq : Q.det=1 := by simp [Q,a.unimod,c.unimod]
  change P.c=Q.c at hc
  change P.d=Q.d at hd
  have ht : Q*P.adj=c.N*b.N.adj := by
    unfold P Q
    rw [adjTimes,adj_adj,← mul_assoc,mul_assoc c.N,invL a.unimod,mul_one]
  rw [← ht]
  refine ⟨(Q*P.adj).b,Arr.ext ?_ rfl ?_ ?_⟩
  · simp only [mul_a,adj,upper,hc,hd,mul_neg,← sub_eq_add_neg]; exact hq
  · simp only [mul_c,adj,upper,hc,hd]; ring
  · rw [det] at hp
    rw [hc,hd] at hp
    simp only [mul_d,adj,upper]
    linear_combination hp

lemma sameTicket {a : Frame K i x} {b : Frame K i y} {c : Frame K i z}
    (hy : y ∈ V K i) (hz : z ∈ V K i)
    (hv : a.v=b.v) (he : a.face=b.face) (hv' : a.v=c.v) (he' : a.face=c.face)
    (hc : (b.N*a.N.adj).c=(c.N*a.N.adj).c) : y=z ∧ b.N=c.N := by
  obtain ⟨t,ht⟩ := transitionUpper hv he hv' he' hc
  obtain ⟨h₁,h₂⟩ := sameEdge (hv.symm.trans hv') (he.symm.trans he')
  have h₃ := (rim_zero_iff (Nat.zero_le i)).mp ⟨h₁.b,congrArg Arr.b h₂⟩
  rw [ht,Nat.sub_zero] at h₃
  have hb : ((panel i z).adj * upper t * panel i y).b = X^i * (z-y + X^i*t) := by
    simp [panel,adj,upper]
    ring
  rw [hb] at h₃
  have h₄ := xmul h₃
  have h₅ : X^i*t ∈ V K i := by rw [show X^i*t=y-z by linear_combination h₄]; exact V_sub hy hz
  have ht' := xmul h₅
  subst t
  simp only [mul_zero,add_zero,sub_eq_zero] at h₄
  refine ⟨h₄.symm,?_⟩
  have := congrArg (· * b.N) ht
  rw [mul_assoc,invL b.unimod,mul_one,upper_zero,one_mul] at this
  exact this.symm

end IncidenceWindow

end

/-
Grouping the polynomial test vectors by height and leading frame.
-/

noncomputable section
open Polynomial Finset CuspWindow DSWBlock DSWBlock.Arr
open scoped Classical
namespace IncidenceWindow

abbrev Index (K : Type) := ℕ × Arr K
abbrev Ticket (K : Type) [Field K] := K[X] × K[X]

variable {K : Type} [Field K] [Fintype K]
variable {i j : ℕ} {x y Q : K[X]} {a b : Index K} {p t : Ticket K}

def idx (i : ℕ) (x : K[X]) : Index K := ((base i x).v,(base i x).face)

def spanLen (i : ℕ) (a : Index K) : ℕ := i-2*a.1

def allIdx (K : Type) [Field K] [Fintype K] (i : ℕ) : Finset (Index K) :=
  range (i+1) ×ˢ univ

def bins (i : ℕ) (a : Index K) : Finset K[X] := (V K i).filter (fun x => idx i x = a)
def slots (i : ℕ) (a : Index K) : Finset (Ticket K) := bins i a ×ˢ V K (spanLen i a)

def frame (i : ℕ) (p : Ticket K) : Frame K i p.1 :=
  if h : p.2 ∈ V K (base i p.1).excess then (base i p.1).shear p.2 h else base i p.1

abbrev mat (i : ℕ) (p : Ticket K) := (frame i p).N

lemma idx_mem (i : ℕ) (x : K[X]) : idx i x ∈ allIdx K i := by
  have h := (base i x).size
  exact mem_product.mpr ⟨mem_range.mpr (show (base i x).v < i+1 by omega),mem_univ _⟩

lemma slot_x (hp : p ∈ slots i a) : p.1 ∈ V K i :=
  (mem_filter.mp (mem_product.mp hp).1).1

lemma slot_idx (hp : p ∈ slots i a) : idx i p.1 = a :=
  (mem_filter.mp (mem_product.mp hp).1).2

lemma frame_eq (hp : p ∈ slots i a) :
    ∃ h : p.2 ∈ V K (base i p.1).excess, frame i p = (base i p.1).shear p.2 h := by
  have hs := (mem_product.mp hp).2
  rw [← slot_idx hp] at hs
  have he : spanLen i (idx i p.1) = (base i p.1).excess := by
    change i - 2*(base i p.1).v = (base i p.1).u - (base i p.1).v
    have := (base i p.1).size
    omega
  rw [he] at hs
  exact ⟨hs,dite_eq_left hs⟩

lemma frame_v (hp : p ∈ slots i a) : (frame i p).v=a.1 := by
  obtain ⟨h,hd⟩ := frame_eq hp
  rw [hd,← slot_idx hp]; rfl

lemma frame_u (hp : p ∈ slots i a) : (frame i p).u=i-a.1 := by
  have := (frame i p).size
  rw [frame_v hp] at this
  omega

lemma frame_face (hp : p ∈ slots i a) : (frame i p).face=a.2 := by
  obtain ⟨h,hd⟩ := frame_eq hp
  rw [hd,Frame.shear_face,← slot_idx hp]; rfl

lemma frame_s (hp : p ∈ slots i a) : (frame i p).excess=spanLen i a := by
  rw [Frame.excess,frame_u hp,frame_v hp,spanLen]
  omega

lemma mat_det (i : ℕ) (p : Ticket K) : (mat i p).det=1 := (frame i p).unimod

lemma slot_inj (hp : p ∈ slots i a) (ht : t ∈ slots i a) (hx : p.1=t.1)
    (hm : mat i p = mat i t) : p=t := by
  rcases p with ⟨x,z⟩
  rcases t with ⟨y,w⟩
  change x=y at hx
  subst y
  obtain ⟨hz,he⟩ := frame_eq hp
  obtain ⟨hw,he'⟩ := frame_eq ht
  unfold mat at hm
  rw [he,he'] at hm
  exact Prod.ext rfl ((base i x).shear_inj hz hw hm)

lemma multiples (hQ : Q ≠ 0) (i : ℕ) :
    ((V K i).filter (Q ∣ ·)).card ≤ Fintype.card K ^ (i-Q.natDegree) := by
  have hs : (V K i).filter (Q ∣ ·) ⊆ (V K (i-Q.natDegree)).image (Q * ·) := by
    intro x hx
    obtain ⟨hx,y,rfl⟩ := mem_filter.mp hx
    refine mem_image.mpr ⟨y,?_,rfl⟩
    by_cases hy : y=0
    · exact mem_iff.mpr (Or.inl hy)
    have ht := (mem_iff.mp hx).resolve_left (mul_ne_zero hQ hy)
    rw [natDegree_mul hQ hy] at ht
    exact mem_iff.mpr (Or.inr (by omega))
  exact (card_le_card hs).trans (card_image_le.trans_eq (CuspWindow.count _))

def rel (Q : K[X]) (i : ℕ) (p t : Ticket K) := Q ∣ (mat i t * (mat i p).adj).c

lemma overlap_count (hQ : Q ≠ 0) (hp : p ∈ slots i a) :
    ((slots i a).filter (rel Q i p)).card ≤ Fintype.card K ^ (i-Q.natDegree) := by
  refine le_trans (card_le_card_of_injOn (fun t => (mat i t * (mat i p).adj).c)
    ?_ ?_) (multiples hQ i)
  · intro t ht
    obtain ⟨ht,hrel⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨(lowerLeft ((frame_v hp).trans (frame_v ht).symm)
      ((frame_face hp).trans (frame_face ht).symm)).1,hrel⟩
  · intro t ht z hz he
    have ht' := (mem_filter.mp ht).1
    have hz' := (mem_filter.mp hz).1
    obtain ⟨hx,hm⟩ := sameTicket (slot_x ht') (slot_x hz')
      ((frame_v hp).trans (frame_v ht').symm)
      ((frame_face hp).trans (frame_face ht').symm)
      ((frame_v hp).trans (frame_v hz').symm)
      ((frame_face hp).trans (frame_face hz').symm) he
    exact slot_inj ht' hz' hx hm

lemma rel_symm (Q : K[X]) (i : ℕ) (p t : Ticket K) : rel Q i p t ↔ rel Q i t p := by
  unfold rel
  rw [show (mat i p * (mat i t).adj).c = -(mat i t * (mat i p).adj).c by
    simp [adj]; ring,dvd_neg]

end IncidenceWindow

end

/-
Incidence and orthogonal projection on the primitive residue plane.
-/

noncomputable section
open Polynomial Finset CuspWindow DSWBlock DSWBlock.Arr DSWBlock.Plane
open scoped Classical InnerProductSpace
namespace IncidenceWindow

variable {K R : Type} [Field K] [CommRing R]

def seed (R : Type) [CommRing R] : Vec R :=
  WithLp.toLp 2 fun z => if z.2=0 then if IsUnit z.1 then 1 else 0 else 0

lemma seed_reg (R : Type) [CommRing R] : Regular (seed R) where
  scale := by
    intro u x y
    have h : (u:R)*y=0 ↔ y=0 := by simp
    simp [seed,h,IsUnit.mul_iff,u.isUnit]
  vanish := by
    intro x y hn
    by_cases hy : y=0
    · subst y
      simp [seed,mt isCoprime_zero_right.mpr hn]
    simp [seed,hy]

def flag (π : K[X] →+* R) (A : Arr K[X]) := op π A (seed R)

lemma flag_reg (π : K[X] →+* R) (A : Arr K[X]) : Regular (flag π A) :=
  (seed_reg R).op π A

variable [Fintype R] {G : Vec R} {A B D : Arr K[X]}

lemma seed_inner (hG : Regular G) :
    ⟪seed R,G⟫_ℂ = (copies R:ℂ)*G (1,0) := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type]
  simp only [seed,WithLp.ofLp_toLp,RCLike.inner_apply,apply_ite (starRingEnd ℂ),
    map_zero,show (starRingEnd ℂ) 1=1 by simp,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,↓reduceIte,← sum_filter]
  rw [copies,Complex.ofReal_natCast,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun x hx => by
    simpa using hG.scale.scaled (mem_filter.mp hx).2 1 0

lemma seed_total (R : Type) [CommRing R] [Fintype R] :
    total (seed R) = (copies R:ℂ) := by
  rw [Plane.total_def,Fintype.sum_prod_type]
  simp [seed,copies]
  conv_rhs => rw [← mul_one (((univ : Finset R).filter IsUnit).card:ℂ),← nsmul_eq_mul,← sum_const,sum_filter]
  exact sum_congr rfl fun x _ => by by_cases h : IsUnit x <;> simp [h]

lemma flag_total (π : K[X] →+* R) (hA : A.det=1) :
    total (flag π A) = (copies R:ℂ) := by
  rw [flag,total_op π (by simp [hA]),seed_total]

lemma flag_inner (π : K[X] →+* R) (hA : A.det=1) (hG : Regular G) :
    ⟪flag π A,G⟫_ℂ = (copies R:ℂ) * (op π A.adj G) (1,0) := by
  rw [← seed_inner (hG.op π A.adj),PiLp.inner_apply,PiLp.inner_apply]
  let e := (A.adj.map π).perm (by simp [hA])
  refine Fintype.sum_equiv e.symm _ _ ?_
  intro z
  have hz : (A.map π).act z=e.symm z := by
    apply e.injective
    rw [Equiv.apply_symm_apply]
    change (A.adj.map π).act _=_
    rw [← Arr.act_mul,← Arr.map_mul,adj_mul,hA,scalar_one,Arr.map_one,act_one]
  have he : (A.adj.map π).act (e.symm z)=z := e.apply_symm_apply z
  simp only [flag,op,pull_eval,hz,he]

omit [Fintype R] in
lemma seed_eval (π : K[X] →+* R) (hD : IsUnit (π D.det)) :
    (op π D (seed R)) (1,0) = if π D.c=0 then 1 else 0 := by
  have hu : IsUnit (D.map π).det := by rwa [det_map]
  have hp := act_prim hu (show prim ((1,0) : R×R) from isCoprime_one_left)
  simp only [prim,Arr.act,Arr.map,mul_one,mul_zero,add_zero] at hp
  by_cases h : π D.c=0
  · rw [h,isCoprime_zero_right] at hp
    simp [seed,op_eval,h,hp]
  simp [seed,op_eval,h]

lemma flag_incidence (π : K[X] →+* R) (hA : A.det=1) (hB : B.det=1)
    (hD : IsUnit (π D.det)) :
    ⟪flag π A,op π D (flag π B)⟫_ℂ =
      (copies R:ℂ)*(if π (B*D*A.adj).c=0 then 1 else 0) := by
  rw [flag_inner π hA ((flag_reg π B).op π D)]
  unfold flag
  rw [← op_mul,← op_mul,← mul_assoc,seed_eval]
  simpa [hA,hB] using hD

lemma flag_const (π : K[X] →+* R) (hA : A.det=1) (hD : IsUnit (π D.det)) :
    ⟪flag π A,op π D (constMass R)⟫_ℂ = (copies R:ℂ) := by
  rw [flag_inner π hA ((const_regular R).op π D),← op_mul]
  have hu : IsUnit ((D*A.adj).map π).det := by simpa [hA] using hD
  have hp := act_prim hu (show prim ((1,0) : R×R) from isCoprime_one_left)
  simp only [op,pull_eval,constMass,ite_eq_left hp,mul_one]

def cleared (G : Vec R) : Vec R := G - (total G/(primCount R:ℂ)) • constMass R

lemma cleared_reg (hG : Regular G) : Regular (cleared G) :=
  hG.sub ((const_regular R).smul _)

lemma cleared_total (G : Vec R) : total (cleared G)=0 := by
  have hm : (primCount R:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (primCount_pos R).ne'
  rw [cleared,map_sub,map_smul,smul_eq_mul,total_const,div_mul_cancel₀ _ hm,sub_self]

lemma cleared_norm (hG : Regular G) : ‖cleared G‖ ≤ ‖G‖ := by
  have hc : ⟪constMass R,cleared G⟫_ℂ = 0 := by
    rw [← cleared_total G,PiLp.inner_apply,Plane.total_def]
    refine sum_congr rfl fun z _ => ?_
    by_cases h : prim z
    · simp [constMass,h,RCLike.inner_apply]
    have hz : cleared G z=0 := (cleared_reg hG).vanish _ _ h
    rw [hz,inner_zero_right]
  let M := (total G/(primCount R:ℂ)) • constMass R
  have hm : ⟪M,cleared G⟫_ℂ=0 := by rw [show M=_ from rfl,inner_smul_left,hc,mul_zero]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero M _ hm
  rw [show M+cleared G=G from add_sub_cancel _ _] at h
  nlinarith [norm_nonneg G,sq_nonneg ‖M‖]

def density (R : Type) [CommRing R] [Fintype R] : ℝ := copies R / primCount R

lemma density_pos (R : Type) [CommRing R] [Fintype R] : 0 < density R :=
  div_pos (copies_pos R) (Nat.cast_pos.mpr (primCount_pos R))

lemma density_le (R : Type) [CommRing R] [Fintype R] :
    density R * (Fintype.card R:ℝ) ≤ 1 := by
  have h : ((univ : Finset R).filter IsUnit ×ˢ (univ : Finset R)) ⊆
      (univ : Finset (R×R)).filter prim := by
    intro z hz
    exact mem_filter.mpr ⟨mem_univ _,(regular_unit (mem_filter.mp (mem_product.mp hz).1).2).symm⟩
  rw [density,div_mul_eq_mul_div,div_le_iff₀ (Nat.cast_pos.mpr (primCount_pos R)),one_mul,copies]
  have ht := card_le_card h
  rw [card_product,card_univ] at ht
  exact_mod_cast ht

end IncidenceWindow

end

/-
Bounds for sums of flag vectors by row sums of their Gram matrices.
-/

noncomputable section
open Polynomial Finset CuspWindow DSWBlock DSWBlock.Arr DSWBlock.Plane
open scoped Classical InnerProductSpace ComplexConjugate
namespace IncidenceWindow

lemma gram {α E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (s : Finset α) (f : α → E) (g : α → ℂ) (B : ℝ)
    (hb : ∀ p ∈ s, ∑ t ∈ s, ‖⟪f p,f t⟫_ℂ‖ ≤ B) :
    ‖∑ p ∈ s, g p • f p‖^2 ≤ B * ∑ p ∈ s, ‖g p‖^2 := by
  let e (p t : α) := ‖⟪f p,f t⟫_ℂ‖ * ‖g p‖^2
  have h : (∑ p ∈ s, ∑ t ∈ s, e p t) ≤ B * ∑ p ∈ s, ‖g p‖^2 := by
    rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    unfold e
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hb p hp) (sq_nonneg _)
  calc
    _ = ‖⟪∑ p ∈ s, g p • f p,∑ p ∈ s, g p • f p⟫_ℂ‖ := by
      rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)]
    _ ≤ ∑ p ∈ s, ∑ t ∈ s, (e p t + e t p)/2 := by
      rw [sum_inner]
      refine (norm_sum_le _ _).trans (sum_le_sum fun p _ => ?_)
      rw [inner_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun t _ => ?_)
      unfold e
      rw [inner_smul_left,inner_smul_right,norm_mul,norm_mul,RCLike.norm_conj,
        ← inner_conj_symm (𝕜:=ℂ) (f t) (f p),RCLike.norm_conj]
      nlinarith [mul_nonneg (norm_nonneg ⟪f p,f t⟫_ℂ) (sq_nonneg (‖g p‖ - ‖g t‖))]
    _ ≤ _ := by
      simp only [← sum_div,sum_add_distrib]
      rw [sum_comm (f:=fun p t => e t p)]
      linarith

variable {K : Type} [Field K] [Fintype K] {Q : K[X]} {i j : ℕ} {a b : Index K}
variable {R : Type} [CommRing R] [Fintype R]

def test (π : K[X] →+* R) (i : ℕ) (a : Index K) (g : K[X] → ℂ) : Vec R :=
  ∑ p ∈ slots i a, g p.1 • flag π (mat i p)

omit [Fintype R] in
lemma test_reg (π : K[X] →+* R) (i : ℕ) (a : Index K) (g : K[X] → ℂ) :
    Regular (test π i a g) := Regular.sum fun p _ => (flag_reg π (mat i p)).smul _

lemma test_total (π : K[X] →+* R) (i : ℕ) (a : Index K) (g : K[X] → ℂ) :
    total (test π i a g) = ∑ p ∈ slots i a, g p.1 * (copies R:ℂ) := by
  simp only [test,map_sum,map_smul,smul_eq_mul,flag_total π (mat_det _ _)]

variable [Fintype (AdjoinRoot Q)]

lemma flag_pair (Q : K[X]) [Fintype (AdjoinRoot Q)] (i : ℕ) (p t : Ticket K) :
    ‖⟪flag (AdjoinRoot.mk Q) (mat i p),flag (AdjoinRoot.mk Q) (mat i t)⟫_ℂ‖ =
      if rel Q i p t then copies (AdjoinRoot Q) else 0 := by
  have h := flag_incidence (AdjoinRoot.mk Q) (mat_det i p) (mat_det i t)
    (D:=1) (by simp)
  have he : ∀ G : Vec (AdjoinRoot Q), op (AdjoinRoot.mk Q) 1 G = G := by
    intro G
    exact PiLp.ext fun z => by simp [op,pull_eval]
  rw [he,mul_one,AdjoinRoot.mk_eq_zero] at h
  rw [h]
  by_cases hs : rel Q i p t <;>
    simp [rel] at hs ⊢ <;> simp [hs,abs_of_pos (copies_pos _)]

lemma test_bound (hQ : Q ≠ 0) (i : ℕ) (a : Index K) (g : K[X] → ℂ) :
    ‖test (AdjoinRoot.mk Q) i a g‖^2 ≤ copies (AdjoinRoot Q) * (Fintype.card K:ℝ)^(i-Q.natDegree) *
      ((Fintype.card K:ℝ)^spanLen i a * mass (V K i) g) := by
  have ht : ∑ p ∈ slots i a, ‖g p.1‖^2 ≤ (Fintype.card K:ℝ)^spanLen i a * mass (V K i) g := by
    rw [slots,sum_product]
    simp only [sum_const,nsmul_eq_mul,CuspWindow.count,Nat.cast_pow,← mul_sum]
    exact mul_le_mul_of_nonneg_left (mass_mono (filter_subset _ _) g) (by positivity)
  have hc := copies_pos (AdjoinRoot Q)
  refine (gram (slots i a) (fun p => flag (AdjoinRoot.mk Q) (mat i p)) (fun p => g p.1)
    (copies (AdjoinRoot Q) * (Fintype.card K:ℝ)^(i-Q.natDegree)) ?_).trans
      (mul_le_mul_of_nonneg_left ht (by positivity))
  intro p hp
  simp only [flag_pair,← sum_filter,sum_const,nsmul_eq_mul]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast overlap_count hQ hp) hc.le

end IncidenceWindow

end

/-
The centered flag coefficient detects the congruence condition up to its mean.
-/

noncomputable section
open Polynomial Finset CuspWindow DSWBlock DSWBlock.Arr DSWBlock.Plane
open scoped Classical InnerProductSpace ComplexConjugate
namespace IncidenceWindow

variable {K : Type} [Field K] [Fintype K] {Q H : K[X]} {i j : ℕ}
variable {a b : Index K} {A B D : Arr K[X]}

def bias (Q : K[X]) (ρ : ℝ) (c : K[X]) : ℂ :=
  (if Q ∣ c then 1 else 0) - (ρ:ℂ)

def move (i j : ℕ) (p t : Ticket K) (D : Arr K[X]) :=
  mat j t * D * (mat i p).adj

def undo (i j : ℕ) (p t : Ticket K) (M : Arr K[X]) :=
  (mat j t).adj * M * mat i p

lemma undo_move (i j : ℕ) (p t : Ticket K) (D : Arr K[X]) :
    undo i j p t (move i j p t D) = D := by
  simp only [undo,move,← mul_assoc,invL (mat_det _ _),one_mul]
  rw [mul_assoc,invL (mat_det _ _),mul_one]

lemma move_undo (i j : ℕ) (p t : Ticket K) (D : Arr K[X]) :
    move i j p t (undo i j p t D) = D := by
  simp only [undo,move,← mul_assoc,invR (mat_det _ _),one_mul]
  rw [mul_assoc,invR (mat_det _ _),mul_one]

variable [Fintype (AdjoinRoot Q)]

lemma flag_cleared (hA : A.det=1) (hD : IsUnit ((AdjoinRoot.mk Q) D.det))
    (j : ℕ) (b : Index K) (f : K[X] → ℂ) :
    ⟪flag (AdjoinRoot.mk Q) A,op (AdjoinRoot.mk Q) D (cleared (test (AdjoinRoot.mk Q) j b f))⟫_ℂ =
      ∑ t ∈ slots j b, f t.1 * ((copies (AdjoinRoot Q):ℂ) *
        bias Q (density (AdjoinRoot Q)) (mat j t * D * A.adj).c) := by
  rw [cleared,map_sub,map_smul,inner_sub_right,inner_smul_right,flag_const _ hA hD,test_total]
  simp only [test,map_sum,map_smul,inner_sum,inner_smul_right,flag_incidence _ hA (mat_det _ _) hD]
  rw [sum_div,sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun t _ => ?_
  simp only [bias,AdjoinRoot.mk_eq_zero,density,Complex.ofReal_div,Complex.ofReal_natCast]
  ring

lemma test_cleared (hD : IsUnit ((AdjoinRoot.mk Q) D.det)) (i j : ℕ) (a b : Index K) (g f : K[X] → ℂ) :
    ⟪test (AdjoinRoot.mk Q) i a (fun x => conj (g x)),op (AdjoinRoot.mk Q) D (cleared (test (AdjoinRoot.mk Q) j b f))⟫_ℂ =
      (copies (AdjoinRoot Q):ℂ) * (∑ p ∈ slots i a, ∑ t ∈ slots j b,
        g p.1 * f t.1 * bias Q (density (AdjoinRoot Q)) (move i j p t D).c) := by
  conv_lhs => lhs; unfold test
  rw [sum_inner,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [inner_smul_left,starRingEnd_self_apply,flag_cleared (mat_det _ _) hD,mul_sum,mul_sum]
  exact sum_congr rfl fun t _ => by unfold move; ring

def contribution (Q : K[X]) (ρ : ℝ) (i j : ℕ) (a b : Index K)
    (g f : K[X] → ℂ) (s : Finset (Arr K[X])) :=
  ∑ p ∈ slots i a, ∑ t ∈ slots j b, ∑ D ∈ s,
    g p.1 * f t.1 * bias Q ρ (move i j p t D).c

lemma coeff_piece (hH : IsCoprime Q H) (i j : ℕ) (a b : Index K)
    (g f : K[X] → ℂ) (u v s : ℕ) (P : Arr K → Prop) :
    ⟪test (AdjoinRoot.mk Q) i a (fun x => conj (g x)),
      piece (AdjoinRoot.mk Q) u v s 0 (-H) P (cleared (test (AdjoinRoot.mk Q) j b f))⟫_ℂ =
      (copies (AdjoinRoot Q):ℂ) * contribution Q (density (AdjoinRoot Q)) i j a b g f (packet u v s 0 (-H) P) := by
  rw [piece,inner_sum,contribution]
  conv_rhs =>
    arg 2
    enter [2,p]
    rw [sum_comm]
  conv_rhs => arg 2; rw [sum_comm]
  rw [mul_sum]
  refine sum_congr rfl fun D hD => test_cleared ?_ _ _ _ _ _ _
  rw [(mem_packet.mp hD).1]
  exact unit_mk hH.neg_right

end IncidenceWindow

end

/-
The centered estimate for any packet, using the verified local and infinite bounds.
-/

noncomputable section
open Polynomial Finset CuspWindow DSWBlock DSWBlock.Arr DSWBlock.Plane
open scoped Classical InnerProductSpace ComplexConjugate
namespace IncidenceWindow

variable {K : Type} [Field K] [Fintype K] {Q H : K[X]} {i j u v : ℕ}
variable {a b : Index K} {L B : ℝ}

variable [Fintype (AdjoinRoot Q)]

theorem spectral_sq (hQ : Q ≠ 0) (hg : LevelGap Q) (hH : IsCoprime Q H) (hn : H ≠ 0)
    (hu : v ≤ u) (hl : 0 ≤ L) (hc : FiniteBound Q (spanLen i a) H L)
    (hB : globalCost K u * L ≤ B) (j : ℕ) (b : Index K)
    (P : Arr K → Prop) (g f : K[X] → ℂ) :
    ‖contribution Q (density (AdjoinRoot Q)) i j a b g f (packet u v (spanLen i a) 0 (-H) P)‖^2 ≤
      B^2 * (Fintype.card K : ℝ)^(2*u+(i-Q.natDegree)+(j-Q.natDegree)+spanLen i a+spanLen j b) *
      (mass (V K i) g * mass (V K j) f) := by
  have hg' := globalCost_nonneg K u
  have hb : 0 ≤ B := le_trans (by positivity) hB
  let G := test (AdjoinRoot.mk Q) i a (fun x => conj (g x))
  let F := test (AdjoinRoot.mk Q) j b f
  let T := piece (AdjoinRoot.mk Q) u v (spanLen i a) 0 (-H) P (cleared F)
  have hf : Regular F := test_reg _ _ _ _
  have ht : ‖T‖ ≤ B * (Fintype.card K : ℝ)^u * ‖F‖ := by
    refine (piece_bound (AdjoinRoot.mk Q) (gap_of_level hQ hg) (cleared_reg hf) (cleared_total F)
      hu (neg_ne_zero.mpr hn) hl hc P).trans ?_
    have h := cleared_norm hf
    gcongr
  have ha := copies_pos (AdjoinRoot Q)
  have h₁ : ‖G‖^2 ≤ copies (AdjoinRoot Q) * (Fintype.card K : ℝ)^(i-Q.natDegree) *
      ((Fintype.card K : ℝ)^spanLen i a * mass (V K i) g) := by
    simpa only [G,mass,RCLike.norm_conj] using test_bound hQ i a (fun x => conj (g x))
  have h₂ := test_bound hQ j b f
  have h₃ : ‖T‖^2 ≤ (B * (Fintype.card K : ℝ)^u)^2 *
      (copies (AdjoinRoot Q) * (Fintype.card K : ℝ)^(j-Q.natDegree) * ((Fintype.card K : ℝ)^spanLen j b * mass (V K j) f)) := by
    apply (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)
  apply le_of_mul_le_mul_left _ (pow_pos ha 2)
  conv_lhs => rw [← mul_pow,← Real.norm_of_nonneg ha.le,← Complex.norm_real,
    ← norm_mul,← coeff_piece hH]
  have he := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜:=ℂ) G T) 2
  rw [mul_pow] at he
  refine he.trans ((mul_le_mul h₁ h₃ (sq_nonneg _) ((sq_nonneg _).trans h₁)).trans_eq ?_)
  simp only [pow_add,pow_mul]
  ring

end IncidenceWindow

end

/-
Two-sided reduction of the polynomial matrix box, including the boundary strata.
-/

noncomputable section
open Polynomial Finset CuspWindow DSWBlock DSWBlock.Arr
open scoped Classical
namespace IncidenceWindow

variable {K : Type} [Field K] {u v s t x y w z d i j : ℕ} {A B D : Arr K[X]}

lemma feasible (h : Shape u v s t D) (hn : D.det ≠ 0) (hu : v ≤ u) (hs : t ≤ s) :
    s ≤ u ∧ t ≤ v := by
  constructor
  · by_contra h'
    have ha := h.a.resolve_right (by omega)
    have hc := h.c.resolve_right (by omega)
    exact hn (by simp [det,ha,hc])
  · by_contra h'
    have hc := h.c.resolve_right (by omega)
    have hd := h.d.resolve_right (by omega)
    exact hn (by simp [det,hc,hd])

lemma inward (hA : Tight x y 0 0 A) (hB : Tight w z 0 0 B) (hxy : y ≤ x)
    (hwz : z ≤ w) (hn : D.det≠0) (h : Shape d d 0 0 (B.adj*D*A)) :
    w+y ≤ d ∧ x+z ≤ d ∧ Shape (d-z-y) (d-w-y) (x-y) 0 D := by
  have h₁ := h.reflect hA
  have hne : (B.adj*D).det ≠ 0 := by rw [det_mul,det_adj]; exact mul_ne_zero hB.deg.1 hn
  obtain ⟨hx,hy⟩ := feasible h₁ hne le_rfl hxy
  have h₂ := shapeAdj h₁ hx hy
  rw [adjTimes,show B.adj.adj=B by simp [adj]] at h₂
  have h₃ := h₂.reflect hB
  obtain ⟨hw,hz⟩ := feasible h₃ (by rwa [det_adj]) (by omega) hwz
  refine ⟨by omega,by omega,⟨h₃.d.mono (by omega),?_,?_,h₃.a.mono (by omega)⟩⟩
  · have hb := h₃.b.neg
    simp only [adj,neg_neg] at hb
    exact hb.mono (by omega)
  · have hc := h₃.c.neg
    simp only [adj,neg_neg] at hc
    exact hc.mono (by omega)

lemma outward (hA : Tight x y 0 0 A) (hB : Tight w z 0 0 B) (hxy : y ≤ x)
    (hwz : z ≤ w) (hwy : w+y ≤ d)
    (hs : Shape (d-z-y) (d-w-y) (x-y) 0 D) :
    Shape d d 0 0 (B.adj*D*A) ∧ edge d d 0 0 (B.adj*D*A) =
      (edge w z 0 0 B).adj * edge (d-z-y) (d-w-y) (x-y) 0 D * edge x y 0 0 A := by
  have hb : Shape d d (d-z) (d-w) B.adj := tightAdj hB (by omega) (by omega)
  have he := tightAdjEdge (d:=d) (u:=w) (v:=z) (s:=d-z) (t:=d-w) B (by omega) (by omega)
  have hd := shiftShape (i:=y) hs
  have hf := shiftEdge D (d-z-y) (d-w-y) (x-y) 0 y
  rw [show d-z-y+y=d-z by omega,show d-w-y+y=d-w by omega,
    Nat.sub_add_cancel hxy,zero_add] at hd hf
  refine ⟨(hb.mul hd).mul hA.toShape,?_⟩
  rw [edge_mul (hb.mul hd) hA.toShape,edge_mul hb hd,he,hf]

def fits (i j d : ℕ) (a b : Index K) : Prop :=
  j-b.1+a.1 ≤ d ∧ i-a.1+b.1 ≤ d

def matchesEdge (a b : Index K) (E : Arr K) := mainEdge (b.2.adj * E * a.2)

def scaled (i j : ℕ) (H : K[X]) := X^j * H * X^i

def inBox [Fintype K] (i j d : ℕ) (H x y : K[X]) (M : Arr K[X]) :=
  (panel j y).adj * M * panel i x ∈ mainSet d 0 0 (scaled i j H)

variable [Fintype K] {a b : Index K} {p t' : Ticket K} {H : K[X]}

def block (i j d : ℕ) (H : K[X]) (a b : Index K) :=
  if fits i j d a b then
    packet (d-b.1-a.1) (d-(j-b.1)-a.1) (spanLen i a) 0 (-H) (matchesEdge a b)
  else ∅

lemma panel_move (i j : ℕ) (p t : Ticket K) (D : Arr K[X]) :
    (panel j t.1).adj * move i j p t D * panel i p.1 =
      (frame j t).B.adj * D * (frame i p).B := by
  rw [← (frame j t).product,← (frame i p).product,adjTimes]
  unfold move mat
  simp only [← mul_assoc]
  rw [mul_assoc (frame j t).B.adj,invL (frame j t).unimod,mul_one,
    mul_assoc _ (frame i p).N.adj,invL (frame i p).unimod,mul_one]

lemma scaled_det (i j : ℕ) (p t : Ticket K) (D : Arr K[X]) (H : K[X]) :
    ((frame j t).B.adj * D * (frame i p).B).det= -scaled i j H ↔ D.det= -H := by
  have hx : (X:K[X])^i ≠ 0 := (monic_X_pow _).ne_zero
  have hy : (X:K[X])^j ≠ 0 := (monic_X_pow _).ne_zero
  rw [det_mul,det_mul,det_adj,(frame j t).fixed,(frame i p).fixed,scaled,
    ← neg_mul,← mul_neg,mul_left_inj' hx,mul_right_inj' hy]

lemma block_iff (hp : p ∈ slots i a) (ht : t' ∈ slots j b) (hn : H ≠ 0) (d : ℕ) :
    D ∈ block i j d H a b ↔ inBox i j d H p.1 t'.1 (move i j p t' D) := by
  rw [inBox,panel_move,mainSet,mem_packet,scaled_det]
  simp only [Nat.add_zero]
  have ha := (frame i p).tight
  have hb := (frame j t').tight
  have hx := (frame i p).le
  have hw := (frame j t').le
  have hfa := frame_face hp
  have hfb := frame_face ht
  unfold Frame.face at hfa hfb
  rw [frame_v hp,frame_u hp] at ha hx hfa
  rw [frame_v ht,frame_u ht] at hb hw hfb
  have he : i-a.1-a.1=spanLen i a := by unfold spanLen; omega
  constructor
  · intro h
    rw [block] at h
    split at h
    · rename_i hfit
      obtain ⟨hd,hs,hm⟩ := mem_packet.mp h
      rw [← he] at hs
      obtain ⟨hr,hg⟩ := outward ha hb hx hw hfit.1 hs
      rw [he,hfa,hfb] at hg
      exact ⟨hd,hr,by rw [hg]; exact hm⟩
    simp at h
  rintro ⟨hd,hs,hm⟩
  obtain ⟨h₁,h₂,hr⟩ := inward ha hb hx hw (by rw [hd]; exact neg_ne_zero.mpr hn) hs
  have hg := (outward ha hb hx hw h₁ hr).2
  rw [he,hfa,hfb] at hg
  rw [he] at hr
  rw [block,ite_eq_left (show fits i j d a b from ⟨h₁,h₂⟩),mem_packet]
  exact ⟨hd,hr,by rw [hg] at hm; exact hm⟩

end IncidenceWindow

end

/-
Extracting a digit of a rational function at infinity, with no restriction
on the length of the digit relative to the denominator or level.
-/

noncomputable section
open Polynomial Finset CuspWindow DSWBlock DSWBlock.Arr
open scoped Classical
namespace IncidenceWindow

variable {K : Type} [Field K] [Fintype K] {ψ : K → ℂ}
variable {i j d : ℕ} {c z w x y m H : K[X]}

def digit (i : ℕ) (c z : K[X]) := X^i*z/c

lemma digit_rem (hc : c ∈ M K d) (i : ℕ) (z : K[X]) :
    X^i*z-c*digit i c z ∈ V K d := by
  rw [digit,show X^i*z-c*(X^i*z/c)=(X^i*z) % c by
    linear_combination -(EuclideanDomain.div_add_mod (X^i*z) c)]
  rw [← (mem_M.mp hc).2]
  exact mod_mem (mem_M.mp hc).1.ne_zero _

lemma digit_eq (hc : c ∈ M K d) : X^i*z-c*x ∈ V K d ↔ digit i c z=x := by
  constructor
  · intro h
    have hl := V_sub h (digit_rem hc i z)
    rw [sub_sub_sub_cancel_left,← mul_sub,← (mem_M.mp hc).2] at hl
    exact sub_eq_zero.mp (shortMul (mem_M.mp hc).1.ne_zero hl)
  intro h
  rw [← h]
  exact digit_rem hc i z

lemma mul_mem_iff (hc : c ≠ 0) (hd : c.natDegree=d) (z : K[X]) (i : ℕ) :
    c*z ∈ V K (d+i) ↔ z ∈ V K i := by
  by_cases h : z=0
  · simp [mem_iff,h]
  rw [mem_iff,mem_iff,natDegree_mul hc h,hd]
  simp [h,hc]

lemma digit_mem (hc : c ∈ M K d) (z : K[X]) (i : ℕ) :
    digit i c z ∈ V K i ↔ z ∈ V K d := by
  rw [← mul_mem_iff (mem_M.mp hc).1.ne_zero (mem_M.mp hc).2,
    ← mul_mem_iff (monic_X_pow i).ne_zero (natDegree_X_pow i) z d,add_comm i d]
  have hr := V_subset (Nat.le_add_right d i) (digit_rem hc i z)
  constructor
  · intro h
    simpa using V_add hr h
  intro h
  simpa using V_sub h hr

lemma digit_char (hc : c ∈ M K d) (hψ : Good ψ) (hm : m ∈ V K i) (z : K[X]) :
    E ψ c (m*z) = E ψ (X^i) (digit i c z*m) := by
  obtain ⟨hcm,hcd⟩ := mem_M.mp hc
  have h := wide_char hψ (monic_X_pow i).ne_zero hcm hcd
    (show i ≤ (X^i : K[X]).natDegree by simp) hm
    (show X^i*z-c*digit i c z ∈ V K (d+((X^i:K[X]).natDegree-i)) by
      simpa using digit_rem hc i z) (digit i c z)
  rw [sub_add_cancel,mul_left_comm m, CuspFiber.mult_char ψ (monic_X_pow i) hcm.ne_zero,
    mul_comm m (digit i c z)] at h
  exact h

lemma digit_ft (hψ : Good ψ) (hc : c ∈ M K d) {s : Finset K[X]} (hs : s ⊆ V K i)
    (g : K[X] → ℂ) (z : K[X]) :
    ft ψ (X^i) (cut s g) (digit i c z) = ∑ m ∈ s, g m * E ψ c (m*z) := by
  rw [ft,natDegree_X_pow]
  simp only [cut,ite_mul,zero_mul,← sum_filter]
  have he : (V K i).filter (· ∈ s) = s := by
    ext m
    simp only [mem_filter,and_iff_right_iff_imp]
    exact fun h => hs h
  rw [he]
  exact sum_congr rfl fun m hm => by rw [digit_char hc hψ (hs hm)]

omit [Fintype K] in
lemma scaled_degree (hn : H ≠ 0) (hh : i+j+H.natDegree ≤ 2*d) :
    (scaled i j H).natDegree ≤ 2*d+0+0 := by
  rw [scaled,natDegree_mul (mul_ne_zero (monic_X_pow j).ne_zero hn) (monic_X_pow i).ne_zero,
    natDegree_mul (monic_X_pow j).ne_zero hn,natDegree_X_pow,natDegree_X_pow]
  omega

lemma box_digits (hx : x ∈ V K i) (hy : y ∈ V K j) (hn : H ≠ 0)
    (hh : i+j+H.natDegree ≤ 2*d) (N : Arr K[X]) :
    inBox i j d H x y N ↔ N ∈ mainSet d 0 0 H ∧
      digit i N.c N.d=x ∧ digit j N.c (-N.a)=y := by
  have ha : ((panel j y).adj * N * panel i x).a= -(X^j*(-N.a)-N.c*y) := by
    simp [panel,adj]; ring
  have hd : ((panel j y).adj * N * panel i x).d= X^i*N.d-N.c*x := by
    simp [panel,adj]; ring
  have hc : ((panel j y).adj * N * panel i x).c=N.c := by simp [panel,adj]
  have he : ((panel j y).adj * N * panel i x).det= -scaled i j H ↔ N.det= -H := by
    rw [det_mul,det_mul,det_adj,panel_det,panel_det,scaled,← neg_mul,← mul_neg,
      mul_left_inj' (monic_X_pow i).ne_zero,mul_right_inj' (monic_X_pow j).ne_zero]
  have hneg (a : K[X]) : -a ∈ V K d ↔ a ∈ V K d :=
    ⟨fun h => by simpa using V_neg h,V_neg⟩
  rw [inBox,main_iff (scaled_degree hn hh),main_iff (show H.natDegree≤2*d+0+0 by omega),
    he,hc,ha,hd,Nat.add_zero,hneg]
  constructor
  · rintro ⟨hdn,hc',ha',hd'⟩
    rw [digit_eq hc'] at ha' hd'
    exact ⟨⟨hdn,hc',(hneg _).mp ((digit_mem hc' _ _).mp (ha'.symm ▸ hy)),
      (digit_mem hc' _ _).mp (hd'.symm ▸ hx)⟩,hd',ha'⟩
  rintro ⟨⟨hdn,hc',_,_⟩,hd',ha'⟩
  exact ⟨hdn,hc',(digit_eq hc').mpr ha',(digit_eq hc').mpr hd'⟩

end IncidenceWindow

end

/-
Regrouping the determinant sum and accounting exactly for the shear multiplicities.
-/

noncomputable section
open Polynomial Finset CuspWindow DSWBlock DSWBlock.Arr
open scoped Classical
namespace IncidenceWindow

variable {K : Type} [Field K] [Fintype K] {Q H : K[X]} {i j d : ℕ}
variable {a b : Index K} {p t : Ticket K}

def cell (Q : K[X]) (ρ : ℝ) (i j d : ℕ) (H : K[X]) (g f : K[X] → ℂ) (x y : K[X]) :=
  ∑ N ∈ (mainSet d 0 0 H).filter
    (fun N => digit i N.c N.d=x ∧ digit j N.c (-N.a)=y), g x * f y * bias Q ρ N.c

def zone (Q : K[X]) (ρ : ℝ) (i j d : ℕ) (H : K[X]) (g f : K[X] → ℂ) (a b : Index K) :=
  ∑ x ∈ bins i a, ∑ y ∈ bins j b, cell Q ρ i j d H g f x y

lemma one_cell (hp : p ∈ slots i a) (ht : t ∈ slots j b) (hn : H ≠ 0)
    (hh : i+j+H.natDegree ≤ 2*d) (Q : K[X]) (ρ : ℝ) (g f : K[X] → ℂ) :
    (∑ D ∈ block i j d H a b, g p.1 * f t.1 * bias Q ρ (move i j p t D).c) =
      cell Q ρ i j d H g f p.1 t.1 := by
  refine sum_bij (fun D _ => move i j p t D) ?_ ?_ ?_ (by intros; rfl)
  · intro D hD
    exact mem_filter.mpr ((box_digits (slot_x hp) (slot_x ht) hn hh _).mp
      ((block_iff hp ht hn d).mp hD))
  · intro D _ E _ he
    simpa only [undo_move] using congrArg (undo i j p t) he
  intro N hN
  refine ⟨undo i j p t N,?_,move_undo _ _ _ _ _⟩
  rw [block_iff hp ht hn d,move_undo,box_digits (slot_x hp) (slot_x ht) hn hh]
  exact mem_filter.mp hN

lemma sum_slots (i : ℕ) (a : Index K) (f : K[X] → ℂ) :
    (∑ p ∈ slots i a, f p.1) = vol K (spanLen i a) * ∑ x ∈ bins i a, f x := by
  rw [slots,sum_product]
  simp only [sum_const,nsmul_eq_mul,CuspWindow.count,Nat.cast_pow,← mul_sum,vol]

lemma zone_eq (hn : H ≠ 0) (hh : i+j+H.natDegree ≤ 2*d)
    (Q : K[X]) (ρ : ℝ) (g f : K[X] → ℂ) (a b : Index K) :
    contribution Q ρ i j a b g f (block i j d H a b) =
      vol K (spanLen i a+spanLen j b) * zone Q ρ i j d H g f a b := by
  unfold contribution
  trans ∑ p ∈ slots i a, vol K (spanLen j b) *
    ∑ y ∈ bins j b, cell Q ρ i j d H g f p.1 y
  · refine sum_congr rfl fun p hp => ?_
    rw [← sum_slots]
    exact sum_congr rfl fun t ht => one_cell hp ht hn hh _ _ _ _
  rw [sum_slots i a (fun x => vol K (spanLen j b) *
    ∑ y ∈ bins j b, cell Q ρ i j d H g f x y),← mul_sum,← mul_assoc,zone]
  simp only [vol,pow_add]

lemma sum_bins (i : ℕ) (f : K[X] → ℂ) :
    (∑ a ∈ allIdx K i, ∑ x ∈ bins i a, f x) = ∑ x ∈ V K i, f x := by
  simp only [bins,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by rw [sum_ite_eq,ite_eq_left (idx_mem i x)]

lemma cells_sum (Q : K[X]) (ρ : ℝ) (i j d : ℕ) (H : K[X])
    (g f : K[X] → ℂ) (hh : H.natDegree ≤ 2*d) :
    (∑ x ∈ V K i, ∑ y ∈ V K j, cell Q ρ i j d H g f x y) =
      ∑ N ∈ mainSet d 0 0 H, g (digit i N.c N.d) * f (digit j N.c (-N.a)) * bias Q ρ N.c := by
  simp only [cell,sum_filter]
  conv_lhs => enter [2,x]; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun N hN => ?_
  obtain ⟨_,hc,ha,hd⟩ := (main_iff (k:=d) (s:=0) (t:=0) (by simpa using hh :
    H.natDegree ≤ 2*d+0+0)).mp hN
  have hx := (digit_mem hc N.d i).mpr hd
  have hy := (digit_mem hc (-N.a) j).mpr (V_neg ha)
  rw [sum_eq_single_of_mem _ hx]
  · simp only [true_and,sum_ite_eq,ite_eq_left hy]
  intro x _ hne
  simp [Ne.symm hne]

lemma zones_sum (Q : K[X]) (ρ : ℝ) (i j d : ℕ) (H : K[X])
    (g f : K[X] → ℂ) (hh : H.natDegree ≤ 2*d) :
    (∑ a ∈ allIdx K i, ∑ b ∈ allIdx K j, zone Q ρ i j d H g f a b) =
      ∑ N ∈ mainSet d 0 0 H, g (digit i N.c N.d) * f (digit j N.c (-N.a)) * bias Q ρ N.c := by
  rw [← cells_sum Q ρ i j d H g f hh,← sum_bins]
  refine sum_congr rfl fun a _ => ?_
  unfold zone
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_bins j _

end IncidenceWindow

end

/-
Finite Fourier expansion of the bilinear form at both cusps.
-/

noncomputable section
open Polynomial Finset CuspWindow DSWBlock DSWBlock.Arr
open scoped Classical
namespace IncidenceWindow

variable {K : Type} [Field K] [Fintype K] {Q H : K[X]} {ψ : K → ℂ} {i j d : ℕ}
variable {s t : Finset K[X]}

def wave (ψ : K → ℂ) (i : ℕ) (s : Finset K[X]) (g : K[X] → ℂ) :=
  ft ψ (X^i) (cut s g)

lemma wave_mass (hψ : Good ψ) (hs : s ⊆ V K i) (g : K[X] → ℂ) :
    mass (V K i) (wave ψ i s g) = (Fintype.card K:ℝ)^i * mass s g := by
  have h := parseval hψ (monic_X_pow i).ne_zero (cut s g)
  rw [natDegree_X_pow,mass_cut hs] at h
  exact h

lemma raw_entry (hψ : Good ψ) (hh : H.natDegree ≤ 2*d) (Q m l : K[X]) :
    aggregate (raw ψ) Q H d m l = ∑ N ∈ mainSet d 0 0 H,
      E ψ N.c (m*N.d) * E ψ N.c (l*(-N.a)) * (if Q ∣ N.c then 1 else 0) := by
  rw [sum_main _ (show H.natDegree ≤ 2*d+0+0 from hh),aggregate,mods,sum_filter]
  refine sum_congr rfl fun c hc => ?_
  have hd := (mem_M.mp hc).2
  by_cases h : Q ∣ c
  · simp [raw,restricted,rep,hd,h,hψ.E_add]
  simp [rep,h]

lemma raw_form (hψ : Good ψ) (hh : H.natDegree ≤ 2*d) (Q : K[X]) (hs : s ⊆ V K i)
    (ht : t ⊆ V K j) (g f : K[X] → ℂ) :
    pair s t (aggregate (raw ψ) Q H d) g f =
      ∑ N ∈ mainSet d 0 0 H, wave ψ i s g (digit i N.c N.d) *
        wave ψ j t f (digit j N.c (-N.a)) * (if Q ∣ N.c then 1 else 0) := by
  simp only [pair,out,raw_entry hψ hh,mul_sum]
  conv_lhs => enter [2,m]; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun N hN => ?_
  have hc := ((main_iff (k:=d) (s:=0) (t:=0) (H:=H) hh).mp hN).2.1
  rw [wave,wave,digit_ft hψ hc hs,digit_ft hψ hc ht]
  simp only [sum_mul,mul_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun m _ => sum_congr rfl fun l _ => by ring

lemma raw_excess (hψ : Good ψ) (hh : H.natDegree ≤ 2*d) (Q : K[X]) (ρ : ℝ)
    (hs : s ⊆ V K i) (ht : t ⊆ V K j) (g f : K[X] → ℂ) :
    pair s t (aggregate (raw ψ) Q H d) g f -
      (ρ:ℂ)*pair s t (aggregate (raw ψ) 1 H d) g f =
      ∑ a ∈ allIdx K i, ∑ b ∈ allIdx K j, zone Q ρ i j d H (wave ψ i s g) (wave ψ j t f) a b := by
  rw [raw_form hψ hh Q hs ht,raw_form hψ hh 1 hs ht,zones_sum _ _ _ _ _ _ _ _ hh,
    mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun N _ => ?_
  simp only [bias,one_dvd,↓reduceIte]
  ring

end IncidenceWindow

end

/-
Cancellation of the reduction heights and control of the centered bilinear form.
-/

noncomputable section
open Polynomial Finset CuspWindow DSWBlock DSWBlock.Arr DSWBlock.Plane
open scoped Classical
namespace IncidenceWindow

variable {K : Type} [Field K] [Fintype K] {Q H : K[X]} {ψ : K → ℂ} {i j d : ℕ}
variable {s t : Finset K[X]} {a b : Index K} {B L : ℝ}


def loss (K : Type) [Fintype K] (r i j : ℕ) := Real.sqrt ((Fintype.card K:ℝ)^((i-r)+(j-r)))

lemma loss_nn (K : Type) [Fintype K] (r i j : ℕ) : 0 ≤ loss K r i j :=
  Real.sqrt_nonneg _

lemma loss_sq (K : Type) [Fintype K] (r i j : ℕ) :
    loss K r i j^2=(Fintype.card K:ℝ)^((i-r)+(j-r)) := Real.sq_sqrt (by positivity)

lemma bins_half (ha : (bins i a).Nonempty) : 2*a.1 ≤ i := by
  obtain ⟨x,hx⟩ := ha
  rw [← (mem_filter.mp hx).2]
  change 2*(base i x).v ≤ i
  have := (base i x).size
  have := (base i x).le
  omega

omit [Field K] in
lemma powers (ha : 2*a.1 ≤ i) (hb : 2*b.1 ≤ j) (hf : fits i j d a b)
    (r : ℕ) (M N : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N) (B : ℝ) :
    B^2 * (Fintype.card K : ℝ)^(2*(d-b.1-a.1)+(i-r)+(j-r)+spanLen i a+spanLen j b) *
      ((Fintype.card K : ℝ)^i * M * ((Fintype.card K : ℝ)^j * N)) =
      ((Fintype.card K : ℝ)^(spanLen i a+spanLen j b))^2 * (B * loss K r i j * (Fintype.card K : ℝ)^d * √M * √N)^2 := by
  have he : 2*(d-b.1-a.1)+(i-r)+(j-r)+spanLen i a+spanLen j b+i+j =
      (spanLen i a+spanLen j b)*2+((i-r)+(j-r))+d*2 := by
    unfold fits at hf
    unfold spanLen
    omega
  rw [show (Fintype.card K : ℝ)^i*M*((Fintype.card K : ℝ)^j*N)=(Fintype.card K : ℝ)^i*(Fintype.card K : ℝ)^j*(M*N) by ring,← mul_assoc,add_assoc
    (2*(d-b.1-a.1)+(i-r)+(j-r)) (spanLen i a) (spanLen j b)]
  simp only [mul_pow,loss_sq,Real.sq_sqrt hM,Real.sq_sqrt hN]
  have he' := congrArg (fun n : ℕ => (Fintype.card K : ℝ)^n) he
  simp only [pow_add,pow_mul] at he' ⊢
  linear_combination B^2 * M * N * he'

variable [Fintype (AdjoinRoot Q)]

theorem zone_le (hψ : Good ψ) (hQ : Q ≠ 0) (hg : LevelGap Q) (hH : IsCoprime Q H)
    (hn : H ≠ 0) (hh : i+j+H.natDegree ≤ 2*d)
    (hl : 0 ≤ L) (hc : ∀ k, FiniteBound Q k H L)
    (hB : ∀ u ≤ d, globalCost K u * L ≤ B)
    (hs : s ⊆ V K i) (ht : t ⊆ V K j) (g f : K[X] → ℂ) (a b : Index K) :
    ‖zone Q (density (AdjoinRoot Q)) i j d H (wave ψ i s g) (wave ψ j t f) a b‖ ≤
      B * loss K Q.natDegree i j * (Fintype.card K : ℝ)^d * √(mass s g) * √(mass t f) := by
  have hbn : 0 ≤ B := (mul_nonneg (globalCost_nonneg K d) hl).trans (hB d le_rfl)
  have hln := loss_nn K Q.natDegree i j
  by_cases ha : (bins i a).Nonempty
  case neg =>
    rw [zone,not_nonempty_iff_eq_empty.mp ha,sum_empty,norm_zero]
    positivity
  by_cases hb : (bins j b).Nonempty
  case neg =>
    simp only [zone,not_nonempty_iff_eq_empty.mp hb,sum_empty,sum_const_zero,norm_zero]
    positivity
  have h₁ := bins_half ha
  have h₂ := bins_half hb
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < ((Fintype.card K : ℝ)^(spanLen i a+spanLen j b))^2 by positivity)
  have he := zone_eq hn hh Q (density (AdjoinRoot Q)) (wave ψ i s g) (wave ψ j t f) a b
  have hvol (n : ℕ) : ‖vol K n‖=(Fintype.card K : ℝ)^n := by rw [vol,norm_pow,Complex.norm_natCast]
  conv_lhs => rw [← hvol,← mul_pow,← norm_mul,← he]
  rw [block]
  split
  · rename_i hf
    have hv : d-(j-b.1)-a.1 ≤ d-b.1-a.1 := by omega
    have h := spectral_sq hQ hg hH hn hv hl (hc (spanLen i a)) (hB _ (by omega)) j b
      (matchesEdge a b) (wave ψ i s g) (wave ψ j t f)
    rw [wave_mass hψ hs,wave_mass hψ ht,powers h₁ h₂ hf _ _ _ (mass_nonneg _ _)
      (mass_nonneg _ _)] at h
    exact h
  simp only [contribution,sum_empty,sum_const_zero,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow]
  positivity

theorem centered_bound (hψ : Good ψ) (hQ : Q ≠ 0) (hg : LevelGap Q) (hH : IsCoprime Q H)
    (hn : H ≠ 0) (hh : i+j+H.natDegree ≤ 2*d)
    (hl : 0 ≤ L) (hc : ∀ k, FiniteBound Q k H L)
    (hB : ∀ u ≤ d, globalCost K u * L ≤ B)
    (hs : s ⊆ V K i) (ht : t ⊆ V K j) (g f : K[X] → ℂ) :
    ‖pair s t (aggregate (raw ψ) Q H d) g f -
        (density (AdjoinRoot Q):ℂ)*pair s t (aggregate (raw ψ) 1 H d) g f‖ ≤
      ((allIdx K i).card:ℝ) * (allIdx K j).card * B * loss K Q.natDegree i j * (Fintype.card K : ℝ)^d *
        √(mass s g) * √(mass t f) := by
  rw [raw_excess hψ (by omega) Q (density (AdjoinRoot Q)) hs ht]
  let Z := zone Q (density (AdjoinRoot Q)) i j d H (wave ψ i s g) (wave ψ j t f)
  let W := B * loss K Q.natDegree i j * (Fintype.card K : ℝ)^d * √(mass s g) * √(mass t f)
  have he (a : Index K) : ‖∑ b ∈ allIdx K j, Z a b‖ ≤ (allIdx K j).card • W :=
    (norm_sum_le _ _).trans (sum_le_card_nsmul _ _ _ fun b _ =>
      zone_le hψ hQ hg hH hn hh hl hc hB hs ht g f a b)
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ fun a _ => he a).trans_eq ?_)
  rw [nsmul_eq_mul,nsmul_eq_mul]
  unfold W
  ring

end IncidenceWindow

end

/-
At level one, the second frequency 1 is constant in the modulus after
fixing the inverse residue. Completion gives a pointwise bound in this case.
-/

noncomputable section
open Polynomial Finset CuspWindow DSWBlock
open OddEulerRemoval (divs)
open scoped Classical
namespace IncidenceWindow

variable {K : Type} [Field K] [Fintype K] {H a b y : K[X]} {ψ : K → ℂ} {d k : ℕ}
variable {U : ℝ}

structure Allow (K : Type) [Field K] [Fintype K] (d : ℕ) (U : ℝ) : Prop where
  one : 1 ≤ U
  divs_le : ∀ a : K[X], a ≠ 0 → a.natDegree ≤ 2*d → ((divs a).card:ℝ) ≤ U

lemma Allow.nn (h : Allow K d U) : 0 ≤ U := zero_le_one.trans h.one

lemma Allow.down (h : Allow K d U) (hk : k ≤ d) : Allow K k U :=
  ⟨h.one,fun a hn ha => h.divs_le a hn (by omega)⟩

lemma Allow.length (h : Allow K d U) (hk : k ≤ 2*d) : (↑(k+1) : ℝ) ≤ U := by
  have hx := h.divs_le (X^k) (monic_X_pow k).ne_zero (by rwa [natDegree_X_pow])
  exact le_trans (by exact_mod_cast degree_loss K k) hx

lemma mean_residue (hψ : Good ψ) (hy : y ∈ (V K d).erase 0)
    (hn : a ≠ 0) (hd : a.natDegree < 2*d) :
    ‖residueSum ψ 1 d a 1 y‖ ≤ (Fintype.card K : ℝ)^(d-y.natDegree) * weight a y := by
  have he : residueSum ψ 1 d a 1 y = residueSum ψ 1 d a 0 y * E ψ (X^d) y := by
    rw [residueSum,residueSum,sum_mul]
    refine sum_congr rfl fun c hc => ?_
    obtain ⟨hm,he⟩ := mem_M.mp hc
    have hc' : E ψ c y = E ψ (X^d) y := by
      have ht : y ∈ V K c.natDegree := he.symm ▸ (mem_erase.mp hy).2
      have hu : y ∈ V K (X^d:K[X]).natDegree := by rw [natDegree_X_pow]; exact (mem_erase.mp hy).2
      rw [E,E,CuspFiber.lower hm.ne_zero ht,CuspFiber.lower (monic_X_pow d).ne_zero hu,
        natDegree_X_pow,he]
    have h0 : E ψ c 0 = 1 := by
      have hx := hψ.E_add c 0 0
      rw [add_zero] at hx
      have hn : E ψ c 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [hψ.E_norm]; exact one_ne_zero)
      exact (mul_left_cancel₀ hn ((mul_one _).trans hx)).symm
    simp only [twisted,one_mul,zero_mul,h0,mul_one,hc']
  rw [he,norm_mul,hψ.E_norm,mul_one]
  exact residue_bound hψ monic_one (zero_mem _ _) (ne_zero_short hy).1
    (ne_zero_short hy).2.le hn (by simpa using hd)

lemma sum_residues (hψ : Good ψ) (hn : a ≠ 0) (hd : a.natDegree < 2*d) :
    ‖∑ c ∈ mods 1 d, Kl ψ c a 1‖ ≤ (d:ℝ) * (((divs a).card:ℝ) * (Fintype.card K : ℝ)^(d+1)) := by
  rw [entry_residues hψ monic_one natDegree_one (Nat.zero_le d) (by omega),Nat.sub_zero]
  let S := (V K d).erase 0
  have hs : ∀ y ∈ S, y.natDegree ∈ range d := fun y hy => mem_range.mpr (ne_zero_short hy).2
  refine (norm_sum_le _ _).trans ?_
  rw [← sum_fiberwise_of_maps_to hs,← nsmul_eq_mul]
  conv_rhs => rw [← card_range d]
  refine sum_le_card_nsmul _ _ _ fun k hk => ?_
  let T := S.filter (fun y => y.natDegree=k)
  have hk' := mem_range.mp hk
  have ht : T ⊆ (V K (k+1)).erase 0 := by
    intro y hy
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    exact mem_erase.mpr ⟨(mem_erase.mp hy).1,mem_iff.mpr (Or.inr (by omega))⟩
  calc
    _ ≤ ∑ y ∈ T, (Fintype.card K : ℝ)^(d-k) * weight a y := sum_le_sum fun y hy => by
      obtain ⟨hy,he⟩ := mem_filter.mp hy
      simpa only [he] using mean_residue hψ hy hn hd
    _ ≤ (Fintype.card K : ℝ)^(d-k) * (((divs a).card:ℝ) * (Fintype.card K : ℝ)^(k+1)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (weight_mean ht hn) (by positivity)
    _ = _ := by rw [mul_left_comm,← pow_add,show d-k+(k+1)=d+1 by omega,card_range]

lemma mean_one (hψ : Good ψ) (hU : Allow K d U) (hn : a ≠ 0)
    (hd : a.natDegree < 2*d) : ‖∑ c ∈ mods 1 d, Kl ψ c a 1‖ ≤ (Fintype.card K : ℝ)*U^2*(Fintype.card K : ℝ)^d := by
  have h₁ : (d:ℝ) ≤ U := le_trans (Nat.cast_le.mpr (Nat.le_succ d)) (hU.length (by omega))
  have h₂ := hU.divs_le a hn hd.le
  refine (sum_residues hψ hn hd).trans ?_
  rw [show (Fintype.card K : ℝ)*U^2*(Fintype.card K : ℝ)^d=U*(U*(Fintype.card K : ℝ)^(d+1)) by rw [pow_succ]; ring]
  have := hU.nn
  gcongr

end IncidenceWindow

end

/-
Two applications of the determinant divisor identity. The common divisor
shortens both the product of the frequencies and the modulus in proportion.
-/

noncomputable section
open Polynomial Finset CuspWindow DSWBlock
open OddEulerRemoval (divs)
open scoped Classical
namespace IncidenceWindow

variable {K : Type} [Field K] [Fintype K] {H m l a b : K[X]} {ψ : K → ℂ} {d : ℕ}
variable {U A : ℝ}

lemma lift_mean (hψ : Good ψ) (hU : Allow K d U) (ha : 0 ≤ A)
    (hn : H ≠ 0) (hm : m ≠ 0) (hd : H.natDegree+m.natDegree+l.natDegree < 2*d)
    (h : ∀ k ≤ d, ∀ a : K[X], a ≠ 0 → a.natDegree+l.natDegree < 2*k →
      ‖∑ c ∈ mods 1 k, Kl ψ c a l‖ ≤ A*(Fintype.card K : ℝ)^k) :
    ‖aggregate (raw ψ) 1 H d m l‖ ≤ U*A*(Fintype.card K : ℝ)^d := by
  rw [raw_to_primitive hψ one_ne_zero hn isCoprime_one_left]
  have he : ∀ b ∈ divs H, ‖(1:ℂ)*rowTerm (primitiveSum ψ) 1 H d b m l‖ ≤ A*(Fintype.card K : ℝ)^d := by
    intro b hb
    rw [one_mul,rowTerm]
    split
    · rename_i hcond
      obtain ⟨hbm,hbd⟩ := hcond
      have hb' := (divs_mem hm).mpr ⟨((divs_mem hn).mp hb).1,hbm⟩
      have h₁ := (quotient_short hn hb).1
      have h₂ := (quotient_short hm hb').1
      have h₃ := deg_quotient hn hb
      have h₄ := deg_quotient hm hb'
      have ht := h (d-b.natDegree) (Nat.sub_le _ _) (H/b*(m/b)) (mul_ne_zero h₁ h₂)
        (by rw [natDegree_mul h₁ h₂]; omega)
      rw [norm_mul,vol,norm_pow,Complex.norm_natCast]
      refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq ?_
      rw [mul_left_comm,← pow_add,Nat.add_sub_of_le (by omega)]
    rw [norm_zero]
    positivity
  apply (norm_sum_le _ _).trans
  refine (sum_le_card_nsmul _ _ _ he).trans ?_
  rw [nsmul_eq_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_right (hU.divs_le H hn (by omega)) (by positivity)

lemma shift_second (hψ : Good ψ) (hn : a ≠ 0) (b : K[X]) (d : ℕ) :
    (∑ c ∈ mods 1 d, Kl ψ c a b) = aggregate (raw ψ) 1 a d b 1 := by
  have h1 : 1 ∈ divs a := (divs_mem hn).mpr ⟨monic_one,one_dvd _⟩
  rw [aggregate_comm,raw_to_primitive hψ one_ne_zero hn isCoprime_one_left,
    sum_eq_single_of_mem 1 h1]
  · simp [rowTerm,vol,aggregate,primitiveSum]
  intro e he hne
  have hu : ¬ e ∣ 1 := by
    intro he'
    have hdeg := natDegree_le_of_dvd he' one_ne_zero
    exact hne (eq_one_of_monic_natDegree_zero ((divs_mem hn).mp he).1
      (by simpa using hdeg))
  simp [rowTerm,hu]

lemma mean_two (hψ : Good ψ) (hU : Allow K d U) (hn : a ≠ 0) (hb : b ≠ 0)
    (hd : a.natDegree+b.natDegree < 2*d) :
    ‖∑ c ∈ mods 1 d, Kl ψ c a b‖ ≤ (Fintype.card K : ℝ)*U^3*(Fintype.card K : ℝ)^d := by
  rw [shift_second hψ hn,show (Fintype.card K : ℝ)*U^3=U*((Fintype.card K : ℝ)*U^2) by ring]
  apply lift_mean hψ hU (by positivity) hn hb (by simpa using hd)
  intro k hk z hz ht
  exact mean_one hψ (hU.down hk) hz (by simpa using ht)

lemma mean_raw (hψ : Good ψ) (hU : Allow K d U) (hn : H ≠ 0) (hm : m ≠ 0)
    (hl : l ≠ 0) (hd : H.natDegree+m.natDegree+l.natDegree < 2*d) :
    ‖aggregate (raw ψ) 1 H d m l‖ ≤ (Fintype.card K : ℝ)*U^4*(Fintype.card K : ℝ)^d := by
  have := hU.nn
  rw [show (Fintype.card K : ℝ)*U^4=U*((Fintype.card K : ℝ)*U^3) by ring]
  apply lift_mean hψ hU (by positivity) hn hm hd
  intro k hk z hz ht
  exact mean_two hψ (hU.down hk) hz hl ht

end IncidenceWindow

end

/-
Cardinality bound for the mean part of the operator. The density pays
for both frequency windows up to the degree of the level.
-/

noncomputable section
open Polynomial Finset CuspWindow DSWBlock DSWBlock.Plane
open OddEulerRemoval (divs)
open scoped Classical
namespace IncidenceWindow

variable {K : Type} [Field K] [Fintype K] {Q H : K[X]} {ψ : K → ℂ} {d i j r : ℕ}
variable {U A ρ : ℝ} {s t : Finset K[X]}

lemma mean_factor (hρ : 0 ≤ ρ) (hr : ρ*(Fintype.card K : ℝ)^r ≤ 1)
    (hs : s ⊆ V K i) (ht : t ⊆ V K j) :
    ρ^2 * ((s.card:ℝ)*t.card) ≤ loss K r i j^2 := by
  have hs' : (s.card:ℝ) ≤ (Fintype.card K : ℝ)^i := by exact_mod_cast (card_le_card hs).trans_eq (CuspWindow.count _)
  have ht' : (t.card:ℝ) ≤ (Fintype.card K : ℝ)^j := by exact_mod_cast (card_le_card ht).trans_eq (CuspWindow.count _)
  rw [loss_sq]
  calc
    _ ≤ ρ^2 * ((Fintype.card K : ℝ)^i*(Fintype.card K : ℝ)^j) := by gcongr
    _ ≤ ρ^2 * (Fintype.card K : ℝ)^(r*2+((i-r)+(j-r))) := by
      rw [← pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (q_ge_one K) (by omega)) (sq_nonneg _)
    _ ≤ _ := by
      rw [pow_add,pow_mul,← mul_assoc,← mul_pow]
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) hr)

lemma pointwise_form {T : MatrixFn K} (ha : 0 ≤ A) (hρ : 0 ≤ ρ) (hr : ρ*(Fintype.card K : ℝ)^r ≤ 1)
    (hs : s ⊆ V K i) (ht : t ⊆ V K j) (g f : K[X] → ℂ)
    (h : ∀ m ∈ s, ∀ l ∈ t, ‖T m l‖ ≤ A) :
    ‖(ρ:ℂ)*pair s t T g f‖ ≤ A*loss K r i j*√(mass s g)*√(mass t f) := by
  have hm := mass_nonneg s g
  have hn := mass_nonneg t f
  have hl := loss_nn K r i j
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hρ]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  have h₀ := pow_le_pow_left₀ (norm_nonneg _) (pair_cs s t T g f) 2
  rw [mul_pow,Real.sq_sqrt hm,Real.sq_sqrt (mass_nonneg _ _)] at h₀
  have h₁ := matrix_bound s t T A h f
  refine (mul_le_mul_of_nonneg_left (h₀.trans (mul_le_mul_of_nonneg_left h₁ hm))
    (sq_nonneg ρ)).trans ?_
  simp only [mul_pow,Real.sq_sqrt hm,Real.sq_sqrt hn]
  have h₂ := mul_le_mul_of_nonneg_right (mean_factor hρ hr hs ht)
    (show 0 ≤ A^2*mass s g*mass t f by positivity)
  convert h₂ using 1 <;> ring

lemma mean_bound (hψ : Good ψ) (hU : Allow K d U) (hn : H ≠ 0)
    (hh : i+j+H.natDegree ≤ 2*d) (hρ : 0 ≤ ρ) (hr : ρ*(Fintype.card K : ℝ)^r ≤ 1)
    (hs : s ⊆ (V K i).erase 0) (ht : t ⊆ (V K j).erase 0) (g f : K[X] → ℂ) :
    ‖(ρ:ℂ)*pair s t (aggregate (raw ψ) 1 H d) g f‖ ≤
      (Fintype.card K : ℝ)*U^4 * loss K r i j * (Fintype.card K : ℝ)^d * √(mass s g) * √(mass t f) := by
  rw [mul_right_comm ((Fintype.card K : ℝ)*U^4) (loss K r i j)]
  apply pointwise_form (by positivity) hρ hr (hs.trans (erase_subset _ _))
    (ht.trans (erase_subset _ _)) g f
  intro m hm l hl
  obtain ⟨hm',hm''⟩ := ne_zero_short (hs hm)
  obtain ⟨hl',hl''⟩ := ne_zero_short (ht hl)
  exact mean_raw hψ hU hn hm' hl' (by omega)

end IncidenceWindow

end

/-
Putting the two parts together and instantiating the verified spectral inputs.
-/

noncomputable section
open Polynomial Finset CuspWindow DSWBlock DSWBlock.Plane
open OddEulerRemoval (divs)
open scoped Classical
namespace IncidenceWindow

variable {K : Type} [Field K] [Fintype K] {Q H : K[X]} {ψ : K → ℂ} {d i j : ℕ}
variable {U : ℝ}

def constant (K : Type) [Field K] [Fintype K] :=
  (Fintype.card (Arr K):ℝ)^2*baseCost K*(Fintype.card K:ℝ)^3 + (Fintype.card K:ℝ)

lemma constant_pos (K : Type) [Field K] [Fintype K] : 0 < constant K := by
  have := baseCost_pos K
  unfold constant
  positivity

lemma allIdx_le (hU : Allow K d U) (hi : i ≤ 2*d) :
    ((allIdx K i).card:ℝ) ≤ U*(Fintype.card (Arr K) : ℝ) := by
  rw [allIdx,card_product,card_range,card_univ,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (hU.length hi) (Nat.cast_nonneg _)

lemma scalar_cost (hU : Allow K d U) (hi : i ≤ 2*d) (hj : j ≤ 2*d) :
    ((allIdx K i).card:ℝ) * (allIdx K j).card * (U^5*baseCost K*((Fintype.card K : ℝ)^3*U)) + (Fintype.card K : ℝ)*U^4 ≤
      constant K * U^8 := by
  have hu := hU.nn
  have ha := baseCost_pos K
  calc
    _ ≤ (U*(Fintype.card (Arr K) : ℝ)) * (U*(Fintype.card (Arr K) : ℝ)) * (U^5*baseCost K*((Fintype.card K : ℝ)^3*U)) + (Fintype.card K : ℝ)*U^8 := by
      have hx := allIdx_le hU hi
      have hy := allIdx_le hU hj
      have hw := pow_le_pow_right₀ hU.one (show 4 ≤ 8 by norm_num)
      gcongr
    _ = _ := by unfold constant; ring

lemma spectral_inputs (ho : Odd (Fintype.card K)) (hQ : Q.Monic) (hr : 1 ≤ Q.natDegree)
    (hn : H ≠ 0) (hH : IsCoprime Q H) (hU : Allow K d U) (hh : H.natDegree ≤ 2*d) :
    LevelGap Q ∧ ∀ k, FiniteBound Q k H ((Fintype.card K : ℝ)^3*U) := by
  have hinf : AllInfinite := Phase.Design.allRoutes.infinite
  have hp : AllPrimes Q := Cover.all_primes ho (AllInfinite.rational hinf) hQ hr
  refine ⟨(hinf K ho).level hQ hr,fun k => ?_⟩
  refine Plane.FiniteBound.mono (TameAt.cap (AllPrimes.at_determinant hp hH) hn hH k) ?_
  exact mul_le_mul_of_nonneg_left (hU.divs_le H hn hh) (by positivity)

theorem raw_bound (hψ : Good ψ) (ho : Odd (Fintype.card K)) (hQ : Q.Monic)
    (hn : H ≠ 0) (hH : IsCoprime Q H) (hU : Allow K d U)
    (hh : i+j+H.natDegree ≤ 2*d) :
    Bil i j (constant K * U^8 * loss K Q.natDegree i j * (Fintype.card K : ℝ)^d) (aggregate (raw ψ) Q H d) := by
  intro s t hs ht g f
  have hu := hU.nn
  have hl := loss_nn K Q.natDegree i j
  by_cases hr : 1 ≤ Q.natDegree
  case neg =>
    have he := eq_one_of_monic_natDegree_zero hQ (by omega)
    subst Q
    have hb := mean_bound hψ hU hn hh (ρ:=1) zero_le_one (r:=(1:K[X]).natDegree)
      (by simp) hs ht g f
    rw [Complex.ofReal_one,one_mul] at hb
    refine hb.trans ?_
    have hc : (Fintype.card K : ℝ)*U^4 ≤ constant K * U^8 := by
      have ha := baseCost_pos K
      apply le_trans _ (scalar_cost (i:=i) (j:=j) hU (by omega) (by omega))
      exact le_add_of_nonneg_left (by positivity)
    gcongr
  let := fin hQ.ne_zero
  obtain ⟨hg,hc⟩ := spectral_inputs ho hQ hr hn hH hU (by omega)
  have hcost (u : ℕ) (hu : u ≤ d) : globalCost K u * ((Fintype.card K : ℝ)^3*U) ≤ U^5*baseCost K*((Fintype.card K : ℝ)^3*U) := by
    have h := hU.length (k:=u) (by omega)
    rw [Nat.cast_add,Nat.cast_one] at h
    exact mul_le_mul_of_nonneg_right (polynomial_cost K h) (by have := hU.nn; positivity)
  have h₁ := centered_bound hψ hQ.ne_zero hg hH hn hh (by positivity : 0 ≤ (Fintype.card K : ℝ)^3*U) hc hcost
    (hs.trans (erase_subset _ _)) (ht.trans (erase_subset _ _)) g f
  have hρ := density_le (AdjoinRoot Q)
  rw [residue_card hQ.ne_zero,Nat.cast_pow] at hρ
  have h₂ := mean_bound hψ hU hn hh (density_pos _).le hρ hs ht g f
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add h₁ h₂).trans ?_)
  rw [← add_mul,← add_mul,← add_mul,← add_mul]
  have h₃ := scalar_cost (i:=i) (j:=j) hU (by omega) (by omega)
  gcongr

end IncidenceWindow

end

/-
Möbius inversion in the determinant and the zero column.
-/

noncomputable section
open Polynomial Finset CuspWindow DSWBlock
open OddEulerRemoval (divs)
open scoped Classical
namespace IncidenceWindow

variable {K : Type} [Field K] [Fintype K] {Q H : K[X]} {ψ : K → ℂ} {d i j r : ℕ}
variable {U : ℝ}

lemma loss_mono {k : ℕ} (h : k ≤ i) (r j : ℕ) : loss K r k j ≤ loss K r i j :=
  Real.sqrt_le_sqrt (pow_le_pow_right₀ (q_ge_one K) (by omega))

lemma primitive_bound (hψ : Good ψ) (ho : Odd (Fintype.card K)) (hQ : Q.Monic)
    (hn : H ≠ 0) (hH : IsCoprime Q H) (hU : Allow K d U)
    (hh : i+j+H.natDegree ≤ 2*d) :
    Bil i j (constant K * U^9 * loss K Q.natDegree i j * (Fintype.card K : ℝ)^d)
      (aggregate (primitiveSum ψ) Q H d) := by
  have hc := constant_pos K
  have hu := hU.nn
  have hl := loss_nn K Q.natDegree i j
  have hb : 0 ≤ constant K * U^8 * loss K Q.natDegree i j := by positivity
  refine (bil_primitive hψ hQ.ne_zero hn hH hb ?_).mono ?_
  · intro b hbd _
    by_cases hi : b.natDegree < i
    · obtain ⟨hm,hd⟩ := (divs_mem hn).mp hbd
      have he := deg_quotient hn hbd
      have hn' := (quotient_short hn hbd).1
      have hc' := coprime_quotient hH hm.ne_zero hd
      refine (raw_bound (i:=i-b.natDegree) (j:=j) hψ ho hQ hn' hc'
        (hU.down (Nat.sub_le d b.natDegree)) (by omega)).mono ?_
      gcongr
      exact loss_mono (Nat.sub_le _ _) _ _
    rw [show i-b.natDegree=0 by omega]
    exact bil_no_row (by positivity) _ _
  · exact (mul_le_mul_of_nonneg_right (hU.divs_le H hn (by omega))
      (by positivity)).trans_eq (by ring)

lemma common_power (hQ : Q.Monic) (m : K[X]) :
    (Fintype.card K : ℝ)^(2*(common m Q).natDegree) ≤ (Fintype.card K : ℝ)^Q.natDegree * weight Q m := by
  have hd := natDegree_le_of_dvd (common_dvd_right m Q) hQ.ne_zero
  have hmem : common m Q ∈ (divs Q).filter (· ∣ m) :=
    mem_filter.mpr ⟨(divs_mem hQ.ne_zero).mpr
      ⟨common_monic _ hQ.ne_zero,common_dvd_right _ _⟩,common_dvd_left _ _⟩
  rw [weight,← sum_filter,two_mul,pow_add]
  exact mul_le_mul (pow_le_pow_right₀ (q_ge_one K) hd)
    (single_le_sum (f := fun b : K[X] => (Fintype.card K : ℝ)^b.natDegree) (fun _ _ => by positivity) hmem)
    (by positivity) (by positivity)

lemma zero_bound (hψ : Good ψ) (hQ : Q.Monic) (hn : H ≠ 0) (hH : IsCoprime Q H)
    (hU : Allow K d U) (hd : Q.natDegree ≤ d) (hh : i+j+H.natDegree ≤ 2*d) :
    mass ((V K i).erase 0) (zeroCol ψ Q H d) ≤
      U^3 * (Fintype.card K : ℝ)^(2*d+((i-Q.natDegree)+(j-Q.natDegree))) := by
  have he : ∀ m ∈ (V K i).erase 0, ‖zeroCol ψ Q H d m‖^2 ≤
      U^2 * (Fintype.card K : ℝ)^(2*(d-Q.natDegree)) * ((Fintype.card K : ℝ)^Q.natDegree * weight Q m) := by
    intro m hm
    obtain ⟨hm',hm''⟩ := ne_zero_short hm
    have hn' := mul_ne_zero hn hm'
    have ht := hU.divs_le (H*m) hn' (by rw [natDegree_mul hn hm']; omega)
    have h := (zero_row hψ hQ rfl hd hH hn').trans (mul_le_mul_of_nonneg_right ht (by positivity))
    refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
    rw [pow_add,mul_pow,mul_pow,← pow_mul,← pow_mul,Nat.mul_comm (d-_),
      Nat.mul_comm (common m Q).natDegree,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (common_power hQ m) (by positivity)
  have hu := hU.nn
  refine (sum_le_sum he).trans ?_
  rw [← mul_sum,← mul_sum]
  have hm := (weight_mean (i:=i) (Subset.rfl) hQ.ne_zero).trans
    (mul_le_mul_of_nonneg_right (hU.divs_le Q hQ.ne_zero (by omega)) (by positivity))
  calc
    _ ≤ U^2*(Fintype.card K : ℝ)^(2*(d-Q.natDegree))*((Fintype.card K : ℝ)^Q.natDegree*(U*(Fintype.card K : ℝ)^i)) := by gcongr
    _ = U^3*(Fintype.card K : ℝ)^(2*(d-Q.natDegree)+Q.natDegree+i) := by rw [pow_add,pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (q_ge_one K) (by omega)) (by positivity)

lemma combined (hψ : Good ψ) (ho : Odd (Fintype.card K)) (hQ : Q.Monic)
    (hn : H ≠ 0) (hH : IsCoprime Q H) (hU : Allow K d U) (hd : Q.natDegree ≤ d)
    (hh : i+j+H.natDegree ≤ 2*d) (f : K[X] → ℂ) :
    mass ((V K i).erase 0) (DSWBlock.block ψ Q H j d f) ≤
      2*(constant K^2+1)*U^18 * (Fintype.card K : ℝ)^(2*d+((i-Q.natDegree)+(j-Q.natDegree))) * mass (V K j) f := by
  have hu := hU.nn
  have h := (primitive_bound hψ ho hQ hn hH hU hh).matrix
  have hz := zero_bound hψ hQ hn hH hU hd hh
  have he : (constant K * U^9 * loss K Q.natDegree i j * (Fintype.card K : ℝ)^d)^2 =
      constant K^2*U^18 * (Fintype.card K : ℝ)^(2*d+((i-Q.natDegree)+(j-Q.natDegree))) := by
    rw [mul_pow,mul_pow,mul_pow,loss_sq,pow_add (Fintype.card K : ℝ) (2*d),pow_mul]
    ring
  unfold MatrixBound at h
  rw [he] at h
  refine (combine_zero (A:=constant K^2*U^18) (by positivity) (by positivity) hz h f).trans ?_
  apply mul_le_mul_of_nonneg_right _ (mass_nonneg _ _)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith only [pow_le_pow_right₀ hU.one (show 3 ≤ 18 by decide)]

end IncidenceWindow

end

/-
A single divisor estimate absorbs all the polynomial and divisor losses.
-/

noncomputable section
open Polynomial Finset CuspWindow DSWBlock
open OddEulerRemoval (divs)
open scoped Classical
namespace IncidenceWindow

variable {K : Type} [Field K] [Fintype K] {Q H : K[X]} {ψ : K → ℂ} {d i j r : ℕ}
variable {ε B : ℝ}

lemma allowance (ho : Odd (Fintype.card K)) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ d : ℕ, Allow K d (B * (Fintype.card K : ℝ)^((ε/9)*(d:ℝ))) := by
  obtain ⟨A,hA,h⟩ := budget ho (show 0 < ε/18 by positivity)
  refine ⟨A,hA,fun d => ?_⟩
  have he (a : K[X]) (ha : a ≠ 0) (hd : a.natDegree ≤ 2*d) :
      ((divs a).card:ℝ) ≤ A*(Fintype.card K : ℝ)^((ε/9)*(d:ℝ)) := by
    refine (h a ha).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (q_ge_one K) ?_) hA.le)
    have hc : (a.natDegree:ℝ) ≤ 2*(d:ℝ) := by exact_mod_cast hd
    nlinarith
  refine ⟨?_,he⟩
  exact le_trans (by exact_mod_cast degree_loss K 0)
    (he (X^0) (monic_X_pow _).ne_zero (by simp))


end IncidenceWindow

end

/- Read a vector from the coefficients of its polynomial. -/
noncomputable section
open Polynomial Finset CuspWindow DSWBlock
open scoped Classical
namespace IncidenceWindow
variable {K : Type} [Field K] [Fintype K] {i j : ℕ}

omit [Fintype K] in
lemma repr_inj (k : ℕ) : Function.Injective (OddEulerRemoval.V (F:=K) (n:=k)) := by
  have h : Function.LeftInverse (OddEulerRemoval.read k)
      (OddEulerRemoval.V (F:=K) (n:=k)) := fun x => funext (OddEulerRemoval.low x)
  exact h.injective

def extend (f : (Fin j → K) → ℂ) (x : K[X]) := f (OddEulerRemoval.read j x)

omit [Fintype K] in
lemma extend_val (f : (Fin j → K) → ℂ) (x : Fin j → K) : extend f (OddEulerRemoval.V x) = f x := by
  unfold extend
  congr 1
  exact funext (OddEulerRemoval.low x)

lemma sum_coeff (i : ℕ) (g : K[X] → ℝ) :
    ∑ m ∈ (V K i).erase 0, g m =
      ∑ v ∈ (univ : Finset (Fin i → K)).filter (fun v => OddEulerRemoval.V v ≠ 0), g (OddEulerRemoval.V v) := by
  have hv : V K i = (univ : Finset (Fin i → K)).image OddEulerRemoval.V := rfl
  have he : (V K i).erase 0=(V K i).filter (· ≠ 0) := by
    ext x
    simp only [mem_erase,mem_filter,and_comm]
  rw [he,sum_filter,hv,sum_image (repr_inj i).injOn,sum_filter]

lemma mass_coeff (f : (Fin j → K) → ℂ) :
    mass (V K j) (extend f) = ∑ l, ‖f l‖^2 := by
  have hv : V K j = (univ : Finset (Fin j → K)).image OddEulerRemoval.V := rfl
  rw [mass,hv,sum_image (repr_inj j).injOn]
  simp only [extend_val]

end IncidenceWindow

end

/-
The unfiltered determinant kernel, including the constant input. We recover
it from the full primitive estimate by summing over the divisors of H.
-/

noncomputable section
open Polynomial Finset CuspWindow DSWBlock
open OddEulerRemoval (divs)
open scoped Classical
namespace IncidenceWindow

variable {K : Type} [Field K] [Fintype K] {Q H b : K[X]} {ψ : K → ℂ} {d i j : ℕ}
variable {U ε : ℝ}

lemma mass_divide (hb : b ≠ 0) (i : ℕ) (G : K[X] → ℂ) :
    mass ((V K i).erase 0) (fun m => if b ∣ m then vol K b.natDegree * G (m/b) else 0) ≤
      (Fintype.card K:ℝ)^(b.natDegree*2) * mass ((V K (i-b.natDegree)).erase 0) G := by
  let S := ((V K i).erase 0).filter (b ∣ ·)
  have hi : Set.InjOn (·/b) ↑S := by
    intro x hx y hy he
    exact (EuclideanDomain.mul_div_cancel' hb (mem_filter.mp hx).2).symm.trans
      ((congrArg (b*·) he).trans (EuclideanDomain.mul_div_cancel' hb (mem_filter.mp hy).2))
  have hs : S.image (·/b) ⊆ (V K (i-b.natDegree)).erase 0 := by
    intro z hz
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hz
    obtain ⟨hm,hb'⟩ := mem_filter.mp hm
    obtain ⟨hn,ht⟩ := ne_zero_short hm
    have he := EuclideanDomain.mul_div_cancel' hb hb'
    have hm' : m/b ≠ 0 := fun h => hn (by rw [← he,h,mul_zero])
    have hd := (natDegree_mul hb hm').symm.trans (congrArg natDegree he)
    exact mem_erase.mpr ⟨hm',mem_iff.mpr (.inr (by omega))⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mass_mono hs G) (by positivity))
  rw [mass,mass,sum_image hi,mul_sum]
  unfold S
  rw [sum_filter]
  apply le_of_eq
  refine sum_congr rfl fun m _ => ?_
  by_cases h : b ∣ m
  · rw [ite_eq_left h,ite_eq_left h,norm_mul,mul_pow,vol,norm_pow,Complex.norm_natCast,pow_mul]
  simp [h]

lemma term_bound (hψ : Good ψ) (ho : Odd (Fintype.card K)) (hQ : Q.Monic)
    (hn : H ≠ 0) (hH : IsCoprime Q H) (hU : Allow K d U)
    (hh : i+j+H.natDegree ≤ 2*d) (f : K[X] → ℂ) (hb : b ∈ divs H) :
    mass ((V K i).erase 0) (out (V K j) (rowTerm (primitiveSum ψ) Q H d b) f) ≤
      2*(constant K^2+1)*U^18 *
        (Fintype.card K:ℝ)^(2*d+((i-Q.natDegree)+(j-Q.natDegree))) * mass (V K j) f := by
  have hm := mass_nonneg (V K j) f
  by_cases hd : Q.natDegree + b.natDegree ≤ d
  case neg =>
    simp only [rowTerm,hd,and_false,↓reduceIte,out,mul_zero,sum_const_zero,mass,norm_zero,
      ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
    positivity
  obtain ⟨hbm,hdiv⟩ := (divs_mem hn).mp hb
  have he : out (V K j) (rowTerm (primitiveSum ψ) Q H d b) f =
      fun m => if b ∣ m then vol K b.natDegree *
        DSWBlock.block ψ Q (H/b) j (d-b.natDegree) f (m/b) else 0 := by
    funext m
    by_cases hb' : b ∣ m
    · simp only [out,rowTerm,hb',hd,and_self,↓reduceIte,aggregate,primitiveSum,
        DSWBlock.block,mul_sum]
      exact sum_congr rfl fun l _ => sum_congr rfl fun c _ => by ring
    simp [out,rowTerm,hb']
  rw [he]
  refine (mass_divide hbm.ne_zero _ _).trans ?_
  by_cases hi : b.natDegree < i
  case neg =>
    have hz : (V K (i-b.natDegree)).erase 0 = ∅ := by ext m; simp [mem_iff,show i-b.natDegree=0 by omega]
    rw [hz,mass,sum_empty,mul_zero]
    positivity
  have h₁ := (quotient_short hn hb).1
  have h₂ := deg_quotient hn hb
  have h₃ := coprime_quotient hH hbm.ne_zero hdiv
  have ht := combined (i:=i-b.natDegree) (j:=j) hψ ho hQ h₁ h₃ (hU.down (Nat.sub_le d b.natDegree))
    (by omega) (by omega) f
  refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_
  rw [← mul_assoc,mul_left_comm ((Fintype.card K:ℝ)^(b.natDegree*2)),← pow_add]
  apply mul_le_mul_of_nonneg_right _ hm
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_right₀ (q_ge_one K) (by omega)

theorem full_raw (hψ : Good ψ) (ho : Odd (Fintype.card K)) (hQ : Q.Monic)
    (hn : H ≠ 0) (hH : IsCoprime Q H) (hU : Allow K d U)
    (hh : i+j+H.natDegree ≤ 2*d) (f : K[X] → ℂ) :
    mass ((V K i).erase 0) (out (V K j) (aggregate (raw ψ) Q H d) f) ≤
      2*(constant K^2+1)*U^20 *
        (Fintype.card K:ℝ)^(2*d+((i-Q.natDegree)+(j-Q.natDegree))) * mass (V K j) f := by
  have he : out (V K j) (aggregate (raw ψ) Q H d) f =
      fun m => ∑ b ∈ divs H, out (V K j) (rowTerm (primitiveSum ψ) Q H d b) f m := by
    funext m
    simp only [out,raw_to_primitive hψ hQ.ne_zero hn hH,one_mul,mul_sum]
    rw [sum_comm]
  rw [he]
  have hm := mass_nonneg (V K j) f
  refine (mass_sum_bound _ (divs H)
    (fun b => out (V K j) (rowTerm (primitiveSum ψ) Q H d b) f)
    _ (fun _ hb => term_bound hψ ho hQ hn hH hU hh f hb)).trans ?_
  have h₁ := pow_le_pow_left₀ (Nat.cast_nonneg _) (hU.divs_le H hn (by omega)) 2
  exact (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans_eq (by ring)

end IncidenceWindow

end

/-
Reverse the incidence transfer. The full Fourier map is onto, by the centered
Plancherel formula with its constant term restored, as in OddspecCuspTransfer.
-/

noncomputable section
open Polynomial Finset CuspWindow DSWBlock
open scoped Classical
namespace IncidenceWindow

variable {K : Type} [Field K] [Fintype K] {ψ : AddChar K ℂ} {i j : ℕ}

def transformV (ψ : AddChar K ℂ) (i : ℕ) :
    ((Fin i → K) → ℂ) →ₗ[ℂ] ((Fin i → K) → ℂ) where
  toFun w x := ∑ z : Fin i → K, ψ (∑ t, z t*x t) * w z
  map_add' := by intros; funext; simp [mul_add,sum_add_distrib]
  map_smul' := by
    intro c w
    funext x
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma full_sum (ho : Odd (Fintype.card K)) (hψ : ψ ≠ 1) (i : ℕ)
    (w : (Fin i → K) → ℂ) :
    ∑ m, ‖transformV ψ i w m‖^2 = (Fintype.card K:ℝ)^i * ∑ x, ‖w x‖^2 := by
  let q := (Fintype.card K:ℝ)
  let a := (∑ x, w x) / (q:ℂ)^i
  have hq : 0 < q := by unfold q; positivity
  have hs : ∑ x, w x = (q^i) • a := by
    rw [Complex.real_smul,Complex.ofReal_pow]
    exact (mul_div_cancel₀ _ (pow_ne_zero i (by exact_mod_cast hq.ne' : (q:ℂ) ≠ 0))).symm
  have hc : (Fintype.card (Fin i → K):ℝ)=q^i := by simp [q]
  have hv : (∑ x, ‖w x-a‖^2) = (∑ x, ‖w x‖^2) - q^i * ‖a‖^2 := by
    simp_rw [norm_sub_sq_real]
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_inner,hs,real_inner_smul_self_left,
      sum_const,card_univ,nsmul_eq_mul,hc]
    ring
  have hz : transformV ψ i w 0 = ∑ x, w x := by simp [transformV]
  have he : (univ : Finset (Fin i → K)).filter (fun m => OddEulerRemoval.V m ≠ 0) =
      univ.erase 0 := by
    have hm (m : Fin i → K) : OddEulerRemoval.V m = 0 ↔ m=0 := by
      rw [← show OddEulerRemoval.V (0 : Fin i → K)=0 by simp [OddEulerRemoval.V]]
      exact (repr_inj i).eq_iff
    ext m
    simp [hm]
  have hw : (∑ m ∈ (univ : Finset (Fin i → K)).filter (fun m => OddEulerRemoval.V m ≠ 0),
      ‖transformV ψ i w m‖^2) = q^i * ∑ x, ‖w x-a‖^2 :=
    Conjectures.TwinPrimes.OddspecCenteredPlancherel K ψ ho hψ i w
  rw [← sum_erase_add _ _ (mem_univ 0),← he,hw,hv,hz,hs,norm_smul,Real.norm_of_nonneg
    (pow_nonneg hq.le i)]
  change _ = q^i * _
  ring

lemma fourier_onto (ho : Odd (Fintype.card K)) (hψ : ψ ≠ 1) (i : ℕ) :
    Function.Surjective (transformV ψ i) := by
  apply LinearMap.injective_iff_surjective.mp
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro w hw
  have h := full_sum ho hψ i w
  rw [hw] at h
  have hz : ∑ x, ‖w x‖^2 = 0 := by
    have hn : (Fintype.card K:ℝ)^i ≠ 0 := by positivity
    exact (mul_eq_zero.mp (by simpa using h.symm :
      (Fintype.card K:ℝ)^i * ∑ x, ‖w x‖^2 = 0)).resolve_left hn
  funext x
  have hx := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz x (mem_univ _)
  simpa using hx

def leading (k : ℕ) (c a : K[X]) (t : Fin k) :=
  ((X ^ (t : ℕ) * a) %ₘ c).coeff (c.natDegree-1)

def incidence (Q H : K[X]) (d i j : ℕ) (f : (Fin j → K) → ℂ) (v : Fin i → K) :=
  ∑ c ∈ (univ : Finset (Fin d → K)).filter (fun c => Q ∣ OddEulerRemoval.M c),
    ∑ a : Fin d → K, ∑ e : Fin d → K,
      if OddEulerRemoval.M c ∣ OddEulerRemoval.V a * OddEulerRemoval.V e - H ∧
        leading i (OddEulerRemoval.M c) (OddEulerRemoval.V a) = v
      then f (leading j (OddEulerRemoval.M c) (OddEulerRemoval.V e)) else 0

def vectorRaw (ψ : K → ℂ) (c H m l : K[X]) : ℂ :=
  ∑ x : Fin c.natDegree → K, ∑ y : Fin c.natDegree → K,
    if c ∣ OddEulerRemoval.V x * OddEulerRemoval.V y-H then
      ψ (((m*OddEulerRemoval.V x+l*OddEulerRemoval.V y) %ₘ c).coeff (c.natDegree-1)) else 0

lemma vectorRaw_eq (ψ : K → ℂ) {c : K[X]} (hc : c.Monic) (H m l : K[X]) :
    raw ψ c H m l = vectorRaw ψ c H m l := by
  have hv : V K c.natDegree=(univ : Finset (Fin c.natDegree → K)).image OddEulerRemoval.V := rfl
  simp only [raw,restricted,hv,sum_image (repr_inj c.natDegree).injOn,one_dvd,
    and_true,E,vectorRaw,modByMonic_eq_mod _ hc]

lemma vectorEntry (ψ : K → ℂ) (Q H m l : K[X]) (d : ℕ) :
    aggregate (raw ψ) Q H d m l =
      ∑ c ∈ (univ : Finset (Fin d → K)).filter (fun c => Q ∣ OddEulerRemoval.M c),
        vectorRaw ψ (OddEulerRemoval.M c) H m l := by
  have he : M K d = (univ : Finset (Fin d → K)).image OddEulerRemoval.M := by
    rw [M,V,image_image]; rfl
  have hi : Function.Injective (OddEulerRemoval.M (F:=K) (n:=d)) :=
    (add_right_injective _).comp (repr_inj d)
  rw [aggregate,mods,he,sum_filter,sum_image hi.injOn,sum_filter]
  exact sum_congr rfl fun c _ =>
    if_congr Iff.rfl (vectorRaw_eq ψ (OddEulerRemoval.spec c).1 H m l) rfl

lemma transformed (ho : Odd (Fintype.card K)) (hψ : ψ ≠ 1) (Q H : K[X]) (d i j : ℕ)
    (m : Fin i → K) (f : (Fin j → K) → ℂ) :
    out (V K j) (aggregate (raw ψ) Q H d) (extend f) (OddEulerRemoval.V m) =
      transformV ψ i (incidence Q H d i j (transformV ψ j f)) m := by
  have hv : V K j = (univ : Finset (Fin j → K)).image OddEulerRemoval.V := rfl
  have h : transformV ψ i (incidence Q H d i j (transformV ψ j f)) m =
      ∑ l : Fin j → K, (∑ c ∈ (univ : Finset (Fin d → K)).filter
        (fun c => Q ∣ OddEulerRemoval.M c), vectorRaw ψ (OddEulerRemoval.M c) H
          (OddEulerRemoval.V m) (OddEulerRemoval.V l)) * f l :=
    Conjectures.TwinPrimes.OddspecCuspFourier K ψ ho hψ Q H d i j m f
  rw [out,hv,sum_image (repr_inj j).injOn,h]
  exact sum_congr rfl fun _ _ => by rw [extend_val,vectorEntry,mul_comm]

end IncidenceWindow

end

/-
The incidence inequality, with a mean removed only on the output.
-/

noncomputable section
open Polynomial Finset CuspWindow DSWBlock
open scoped Classical
namespace IncidenceWindow

variable {K : Type} [Field K] [Fintype K] {ψ : AddChar K ℂ} {ε : ℝ}

def varianceV (i : ℕ) (w : (Fin i → K) → ℂ) : ℝ :=
  ∑ v, ‖w v - (∑ u, w u) / ((Fintype.card K:ℝ):ℂ)^i‖^2

lemma variance_eq (ho : Odd (Fintype.card K)) (hψ : ψ ≠ 1) (Q H : K[X]) (d i j : ℕ)
    (f : (Fin j → K) → ℂ) :
    mass ((V K i).erase 0) (out (V K j) (aggregate (raw ψ) Q H d) (extend f)) =
      (Fintype.card K:ℝ)^i * varianceV i (incidence Q H d i j (transformV ψ j f)) := by
  rw [mass,sum_coeff]
  simp only [transformed ho hψ]
  exact Conjectures.TwinPrimes.OddspecCenteredPlancherel K ψ ho hψ i _

lemma accounting (q : ℝ) (hq : 0 < q) (A B U ε : ℝ) (i j r d : ℕ) :
    A*(B*q^((ε/10)*(d:ℝ)))^20*q^(2*d+((i-r)+(j-r))) * U =
      q^i * (A*B^20*q^(2*(d:ℝ)-(i:ℝ)-(j:ℝ)+((i-r:ℕ):ℝ)+((j-r:ℕ):ℝ)+2*ε*d)*(q^j*U)) := by
  let E := 2*(d:ℝ)-(i:ℝ)-(j:ℝ)+((i-r:ℕ):ℝ)+((j-r:ℕ):ℝ)+2*ε*d
  have he : (q^((ε/10)*(d:ℝ)))^20 * q^(2*d+((i-r)+(j-r))) = q^i * q^E * q^j := by
    rw [← Real.rpow_mul_natCast hq.le,← Real.rpow_natCast q (2*d+((i-r)+(j-r))),
      ← Real.rpow_natCast q i,← Real.rpow_natCast q j,← Real.rpow_add hq,
      ← Real.rpow_add hq,← Real.rpow_add hq]
    congr 1
    unfold E
    push_cast
    ring
  rw [mul_pow B,← mul_assoc A,mul_assoc (A*B^20),he]
  unfold E
  ring

theorem incidence_bound (ho : Odd (Fintype.card K)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r d i j : ℕ) (Q : Fin r → K) (H : K[X]),
      H ≠ 0 → IsCoprime (OddEulerRemoval.M Q) H → r ≤ d → 1 ≤ i → i+j+H.natDegree ≤ 2*d →
      ∀ f : (Fin j → K) → ℂ,
        varianceV i (incidence (OddEulerRemoval.M Q) H d i j f) ≤
          C*(Fintype.card K:ℝ)^(2*(d:ℝ)-(i:ℝ)-(j:ℝ)+
            ((i-r:ℕ):ℝ)+((j-r:ℕ):ℝ)+2*ε*d)*∑ l : Fin j → K, ‖f l‖^2 := by
  obtain ⟨ψ,hne⟩ := AddChar.exists_apply_ne_zero.mpr (one_ne_zero : (1:K) ≠ 0)
  have hψ : ψ ≠ 1 := by intro h; exact hne (by rw [h]; rfl)
  have hg : Good (ψ : K → ℂ) := ⟨ψ.map_add_eq_mul,ψ.norm_apply,1,hne⟩
  obtain ⟨B,hB,h⟩ := allowance ho (show 0 < ε*9/10 by positivity)
  rw [show ε*9/10/9=ε/10 by ring] at h
  refine ⟨2*(constant K^2+1)*B^20,by positivity,?_⟩
  intro r d i j Q H hn hH _ _ hh f
  obtain ⟨g,rfl⟩ := fourier_onto ho hψ j f
  obtain ⟨hm,hr⟩ := OddEulerRemoval.spec Q
  have ht := full_raw (i:=i) (j:=j) hg ho hm hn hH (h d) hh (extend g)
  have hq : 0 < (Fintype.card K:ℝ) := by positivity
  rw [variance_eq ho hψ,hr,mass_coeff,accounting _ hq] at ht
  rw [full_sum ho hψ j g]
  exact le_of_mul_le_mul_left ht (pow_pos hq i)

end IncidenceWindow

end
