import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup054MarkInner
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup018LangMatch

section zIdentifyLevel

/-! A surjective evaluation into a finite ring is reduction modulo a nonzero polynomial, up to an isomorphism. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical InnerProductSpace
namespace DSWBlock.Congruence
open Plane DSWBlock.Balanced
open Arr (scalar)
variable {R S K : Type} [CommRing R] [Fintype R] [CommRing S] [Fintype S] [Field K] [Fintype K]
  {U P H : K[X]} {π : K[X] →+* R} {s n m k : ℕ} {M : Arr K[X]} {L : ℝ}
variable {g : SL R} {A : Arr R} {a : K}
omit [Fintype K] in
lemma identify_level (hs : Function.Surjective π) :
    ∃ U : K[X], U≠0 ∧ ∃ e : AdjoinRoot U ≃+* R, ∀ p, e (mk U p) = π p := by
  let U := Submodule.IsPrincipal.generator (RingHom.ker π)
  have hmem (p : K[X]) : U ∣ p ↔ π p=0 := by
    rw [← Ideal.mem_span_singleton]
    unfold U
    rw [Ideal.span_singleton_generator,RingHom.mem_ker]
  have hu : U≠0 := by
    obtain ⟨p,t,hpt,e⟩ := Finite.exists_ne_map_eq_of_infinite π
    have hd := (hmem (p-t)).mpr (by rw [map_sub,e,sub_self])
    intro he
    rw [he,zero_dvd_iff] at hd
    exact hpt (sub_eq_zero.mp hd)
  have hv : eval₂RingHom (π.comp C) (π X) = π :=
    Polynomial.ringHom_ext (by intro a; simp) (by simp)
  have he (p : K[X]) : eval₂ (π.comp C) (π X) p = π p := DFunLike.congr_fun hv p
  let L := AdjoinRoot.lift (π.comp C) (π X) (show eval₂ (π.comp C) (π X) U=0 by
    rw [he,← hmem])
  have hl (p : K[X]) : L (mk U p) = π p := (lift_mk _ _).trans (he p)
  have hi : Function.Bijective L := by
    constructor
    · intro x y h
      obtain ⟨a,rfl⟩ := mk_surjective x
      obtain ⟨b,rfl⟩ := mk_surjective y
      rw [hl,hl] at h
      rwa [mk_eq_mk,hmem,map_sub,sub_eq_zero]
    intro y
    obtain ⟨p,rfl⟩ := hs y
    exact ⟨_,hl p⟩
  exact ⟨U,hu,RingEquiv.ofBijective L hi,hl⟩

def InfiniteCounts (K : Type) [Field K] [Fintype K] : Prop :=
  ∀ U : K[X], U≠0 → ∀ [Fintype (AdjoinRoot U)],
    CentralRate (mk U) (fun m => box m m 0 0 1) (Real.sqrt (Fintype.card K:ℝ))

lemma InfiniteCounts.atMap (h : InfiniteCounts K) (hs : Function.Surjective π) :
    CentralRate π (fun m => box m m 0 0 1) (Real.sqrt (Fintype.card K:ℝ)) := by
  obtain ⟨U,hu,e,he⟩ := identify_level hs
  let := fin hu
  have eq (n : ℕ) :
      (∑ M ∈ box n n 0 0 (1:K[X]), excess (M.map π)) =
        ∑ M ∈ box n n 0 0 1, excess (M.map (mk U)) := by
    refine sum_congr rfl fun M hm => ?_
    have hM : M.map π = (M.map (mk U)).map e.toRingHom := by
      (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [Arr.map,he]
    rw [hM,excess_equiv e (by rw [Arr.det_map,(mem_box.mp hm).1,map_one])]
  unfold CentralRate
  simp_rw [eq]
  exact h U hu

end DSWBlock.Congruence

end

end zIdentifyLevel

section zProductClass

/-! The determinant-one group and its scalar subgroup on a product of rings. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical InnerProductSpace
namespace DSWBlock.Congruence
open Plane DSWBlock.Balanced
open Arr (scalar)
variable {R S K : Type} [CommRing R] [Fintype R] [CommRing S] [Fintype S] [Field K] [Fintype K]
  {U P H : K[X]} {π : K[X] →+* R} {s n m k : ℕ} {M : Arr K[X]} {L : ℝ}
variable {g : SL R} {A : Arr R} {a : K}
section
omit [Fintype R] [Fintype S]

def join (g : SL R) (h : SL S) : SL (R×S) :=
  ⟨⟨((mat g).a,(mat h).a),((mat g).b,(mat h).b),
     ((mat g).c,(mat h).c),((mat g).d,(mat h).d)⟩,Prod.ext (mat_det g) (mat_det h)⟩

def split : SL (R×S) ≃ SL R × SL S where
  toFun g := (send (RingHom.fst _ _) g,send (RingHom.snd _ _) g)
  invFun p := join p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl

lemma binary_central (x : SL (R×S)) :
    Central x ↔ Central (split x).1 ∧ Central (split x).2 := by
  constructor
  · exact fun h => ⟨central_send _ h,central_send _ h⟩
  rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
  let w : (R×S)ˣ := ⟨(u,v),(↑u⁻¹,↑v⁻¹),Prod.ext u.val_inv v.val_inv,
    Prod.ext u.inv_val v.inv_val⟩
  refine ⟨w,?_⟩
  change (mat x).map (RingHom.fst _ _) = scalar _ at hu
  change (mat x).map (RingHom.snd _ _) = scalar _ at hv
  rw [Arr.ext_iff] at hu hv
  exact Arr.ext (Prod.ext hu.1 hv.1) (Prod.ext hu.2.1 hv.2.1)
    (Prod.ext hu.2.2.1 hv.2.2.1) (Prod.ext hu.2.2.2 hv.2.2.2)

lemma binary_scalar (x : SL (R×S)) :
    isScalar x = isScalar (split x).1 * isScalar (split x).2 := by
  simp only [isScalar,binary_central]
  split_ifs <;> simp_all

end

lemma product_size (R S : Type) [CommRing R] [CommRing S] [Fintype R] [Fintype S] :
    Fintype.card (SL (R×S)) = Fintype.card (SL R) * Fintype.card (SL S) :=
  (Fintype.card_congr split).trans (Fintype.card_prod _ _)

lemma product_center (R S : Type) [CommRing R] [CommRing S] [Fintype R] [Fintype S] :
    (∑ x : SL (R×S), isScalar x) = (∑ x : SL R, isScalar x) * (∑ y : SL S, isScalar y) := by
  simp_rw [binary_scalar]
  have h := Equiv.sum_comp (split (R:=R) (S:=S)) (fun p => isScalar p.1 * isScalar p.2)
  exact h.trans (by simp [Fintype.sum_prod_type,← mul_sum,← sum_mul])

end DSWBlock.Congruence

end

end zProductClass

section zCenterFiber

/-! Sum over the value of the matrix at zero. The combined central discrepancy is a fixed positive multiple of the original one. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical InnerProductSpace
namespace DSWBlock.Congruence
open Plane DSWBlock.Balanced
open Arr (scalar)
variable {R S K : Type} [CommRing R] [Fintype R] [CommRing S] [Fintype S] [Field K] [Fintype K]
  {U P H : K[X]} {π : K[X] →+* R} {s n m k : ℕ} {M : Arr K[X]} {L : ℝ}
variable {g : SL R} {A : Arr R} {a : K}
section
omit [Fintype R]

lemma central_mul {x : SL R} (hx : Central x) (y : SL R) :
    Central (x*y) ↔ Central y := by
  obtain ⟨u,hu⟩ := hx
  unfold Central
  rw [mat_mul,hu]
  constructor
  · rintro ⟨v,e⟩
    refine ⟨u⁻¹*v,?_⟩
    have he := congrArg (scalar (↑u⁻¹:R)*·) e
    rwa [← mul_assoc,Arr.scalar_mul,Units.inv_mul,Arr.scalar_one,one_mul,Arr.scalar_mul] at he
  rintro ⟨v,e⟩
  refine ⟨u*v,?_⟩
  rw [e,Arr.scalar_mul]
  rfl

omit [Fintype K] in
lemma join_value (ι : K →+* R) (x : SL R) (g : SL K) :
    isScalar (join (send ι g * x) g) = isScalar x * isScalar g := by
  rw [binary_scalar]
  change isScalar (send ι g * x) * isScalar g = _
  by_cases h : Central g
  · simp only [isScalar,central_mul (central_send ι h)]
  simp [isScalar,h]

end

lemma excess_mat (x : SL R) : excess (mat x) = bias x := by
  by_cases h : ∃ u : Rˣ, mat x = scalar (u:R) <;> simp [excess,bias,isScalar,Central,h]

lemma fiber_total (ι : K →+* R) (x : SL R) :
    (∑ g : SL K, bias (join (send ι g * x) g)) = multiple K * bias x := by
  simp only [bias,product_size,product_center,Nat.cast_mul,join_value,sum_sub_distrib,
    ← mul_sum,sum_const,card_univ,nsmul_eq_mul,multiple]
  ring

end DSWBlock.Congruence

end

end zCenterFiber

section zLevelFiber

/-! Split off the value at zero in a determinant-one box. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical InnerProductSpace
namespace DSWBlock.Congruence
open Plane DSWBlock.Balanced
open Arr (scalar)
variable {R S K : Type} [CommRing R] [Fintype R] [CommRing S] [Fintype S] [Field K] [Fintype K]
  {U P H : K[X]} {π : K[X] →+* R} {s n m k : ℕ} {M : Arr K[X]} {L : ℝ}
variable {g : SL R} {A : Arr R} {a : K}
def baseBox (K : Type) [Field K] [Fintype K] (m : ℕ) :=
  (box m m 0 0 (1:K[X])).filter fun M => M.map (evalRingHom 0) = 1

def left (g : SL K) := (mat g).map C

omit [Fintype K] in
lemma left_eval (g : SL K) : (left g).map (evalRingHom 0) = mat g := by
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [left,Arr.map]

omit [Fintype K] in
lemma left_mul (g h : SL K) : left (g*h) = left g * left h := by
  rw [left,left,left,mat_mul,Arr.map_mul]

omit [Fintype K] in
lemma left_cancel (g : SL K) (M : Arr K[X]) : left g * (left g⁻¹ * M) = M := by
  rw [← mul_assoc,← left_mul,mul_inv_cancel,left,mat_one,Arr.map_one,one_mul]

lemma left_box (g : SL K) (hm : M ∈ box m m 0 0 1) : left g * M ∈ box m m 0 0 1 := by
  obtain ⟨hd,hs⟩ := mem_box.mp hm
  have h : Shape m m m m (left g) := by
    constructor <;> right <;> simp [left,Arr.map]
  exact mem_box.mpr ⟨by simp [left,hd],h.mul hs⟩

lemma left_value (g : SL K) (hm : M ∈ baseBox K m) :
    (left g * M).map (evalRingHom 0) = mat g := by
  rw [Arr.map_mul,(mem_filter.mp hm).2,mul_one,left_eval]

lemma sum_baseBox (m : ℕ) (f : Arr K[X] → ℝ) :
    (∑ M ∈ box m m 0 0 1, f M) =
      ∑ M ∈ baseBox K m, ∑ g : SL K, f (left g * M) := by
  rw [← sum_product (baseBox K m) univ (fun p : Arr K[X] × SL K => f (left p.2 * p.1))]
  symm
  refine sum_bij (fun p _ => left p.2 * p.1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    exact left_box _ (mem_filter.mp (mem_product.mp hp).1).1
  · intro p hp q hq e
    have he := congrArg (Arr.map · (evalRingHom 0)) e
    rw [left_value _ (mem_product.mp hp).1,left_value _ (mem_product.mp hq).1] at he
    have ha := mat_ext he
    apply Prod.ext _ ha
    rw [ha] at e
    have ht := congrArg (left q.2⁻¹ * ·) e
    have hx (N : Arr K[X]) : left q.2⁻¹ * (left q.2 * N) = N := by
      simpa only [inv_inv] using left_cancel q.2⁻¹ N
    simpa only [hx] using ht
  intro A ha
  let g : SL K := ⟨A.map (evalRingHom 0),by rw [Arr.det_map,(mem_box.mp ha).1,map_one]⟩
  refine ⟨(left g⁻¹*A,g),mem_product.mpr ⟨mem_filter.mpr ⟨left_box _ ha,?_⟩,mem_univ _⟩,
    left_cancel g A⟩
  change (left g⁻¹*A).map (evalRingHom 0) = _
  rw [Arr.map_mul,left_eval]
  change mat g⁻¹ * mat g = _
  rw [← mat_mul,inv_mul_cancel,mat_one]

end DSWBlock.Congruence

end

end zLevelFiber

section zFiberExcess

/-! Imposing the identity value at the origin is equivalent to adjoining one more rational place to the modulus. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical InnerProductSpace
namespace DSWBlock.Congruence
open Plane DSWBlock.Balanced
open Arr (scalar)
variable {R S K : Type} [CommRing R] [Fintype R] [CommRing S] [Fintype S] [Field K] [Fintype K]
  {U P H : K[X]} {π : K[X] →+* R} {s n m k : ℕ} {M : Arr K[X]} {L : ℝ}
variable {g : SL R} {A : Arr R} {a : K}
def joint (π : K[X] →+* R) := π.prod (evalRingHom 0)

omit [Fintype R] in
lemma joint_left (π : K[X] →+* R) (hm : M ∈ baseBox K m) (g : SL K)
    (x : SL R) (he : mat x = M.map π) :
    (left g * M).map (joint π) = mat (join (send (π.comp C) g * x) g) := by
  have h1 : (left g * M).map π = mat (send (π.comp C) g * x) := by
    rw [Arr.map_mul,mat_mul,he]; rfl
  have h2 := left_value g hm
  rw [Arr.ext_iff] at h1 h2
  exact Arr.ext (Prod.ext h1.1 h2.1) (Prod.ext h1.2.1 h2.2.1)
    (Prod.ext h1.2.2.1 h2.2.2.1) (Prod.ext h1.2.2.2 h2.2.2.2)

lemma sum_joint (π : K[X] →+* R) (m : ℕ) :
    (∑ M ∈ box m m 0 0 1, excess (M.map (joint π))) =
      multiple K * ∑ M ∈ baseBox K m, excess (M.map π) := by
  rw [sum_baseBox,mul_sum]
  refine sum_congr rfl fun M hm => ?_
  let x : SL R := ⟨M.map π,by rw [Arr.det_map,(mem_box.mp (mem_filter.mp hm).1).1,map_one]⟩
  have he : mat x = M.map π := rfl
  simp_rw [fun g => joint_left π hm g x he,excess_mat]
  rw [fiber_total,← he,excess_mat]

lemma InfiniteCounts.base (h : InfiniteCounts K) (hs : Function.Surjective (joint π)) :
    CentralRate π (baseBox K) (Real.sqrt (Fintype.card K:ℝ)) := by
  intro B hb
  obtain ⟨a,ha,hh⟩ := h.atMap hs B hb
  have hm := multiple_pos K
  refine ⟨a / multiple K,div_pos ha hm,fun m => ?_⟩
  dsimp only
  rw [div_mul_eq_mul_div,le_div_iff₀ hm,mul_comm,← sum_joint]
  exact hh m

end DSWBlock.Congruence

end

end zFiberExcess

section zReverseShape

/-! Reflect a polynomial matrix in a common degree. The top frame becomes the value at zero. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical InnerProductSpace
namespace DSWBlock.Congruence
open Plane DSWBlock.Balanced
open Arr (scalar)
variable {R S K : Type} [CommRing R] [Fintype R] [CommRing S] [Fintype S] [Field K] [Fintype K]
  {U P H : K[X]} {π : K[X] →+* R} {s n m k : ℕ} {M : Arr K[X]} {L : ℝ}
variable {g : SL R} {A : Arr R} {a : K}
def flip (m : ℕ) (M : Arr K[X]) : Arr K[X] :=
  ⟨reflect m M.a,reflect m M.b,reflect m M.c,reflect m M.d⟩

section
omit [Fintype K]

lemma flip_flip (m : ℕ) (M : Arr K[X]) : flip m (flip m M) = M := by
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [flip,reflect_reflect]

lemma slot_degree {p : K[X]} (hp : Slot m 0 p) : p.natDegree ≤ m := by
  rcases hp with rfl|h
  · simp
  exact h

lemma flip_slot {p : K[X]} (hp : Slot m 0 p) : Slot m 0 (reflect m p) :=
  .inr (natDegree_reflect_le.trans (max_le le_rfl (slot_degree hp)))

lemma flip_shape (h : Shape m m 0 0 M) : Shape m m 0 0 (flip m M) :=
  ⟨flip_slot h.a,flip_slot h.b,flip_slot h.c,flip_slot h.d⟩

lemma flip_det (h : Shape m m 0 0 M) :
    (flip m M).det = reflect (2*m) M.det := by
  rw [Arr.det,Arr.det,two_mul,reflect_sub,reflect_mul _ _ (slot_degree h.a) (slot_degree h.d),
    reflect_mul _ _ (slot_degree h.b) (slot_degree h.c)]
  rfl

lemma flip_frame (m : ℕ) (M : Arr K[X]) :
    (flip m M).map (evalRingHom 0) = edge m m 0 0 M := by
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [flip,edge,rim,Arr.map,← coeff_zero_eq_eval_zero,coeff_reflect]

lemma reflect_pow (m : ℕ) : reflect m ((X:K[X])^m) = 1 := by
  rw [← reflect_one,reflect_reflect]

end

lemma mem_linear_packet (hp : P.natDegree=1) :
    M ∈ finitePacket P 0 m ↔
    M.det=P^(2*m) ∧ Shape m m 0 0 M ∧ edge m m 0 0 M=1 := by
  simp only [finitePacket,hp,mul_one,zero_add,framed,mem_filter,mem_bases]
  constructor
  · exact fun h => ⟨h.1.1,h.1.2.toShape,h.2⟩
  rintro ⟨hd,hs,he⟩
  exact ⟨⟨hd,hs,by rw [he,Arr.det_one]; exact one_ne_zero⟩,he⟩

lemma packet_flip (h : M ∈ finitePacket X 0 m) : flip m M ∈ baseBox K m := by
  obtain ⟨hd,hs,he⟩ := (mem_linear_packet natDegree_X).mp h
  rw [baseBox,mem_filter,mem_box,flip_det hs,hd,reflect_pow,flip_frame,he]
  exact ⟨⟨rfl,flip_shape hs⟩,rfl⟩

lemma base_flip (h : M ∈ baseBox K m) : flip m M ∈ finitePacket X 0 m := by
  obtain ⟨hm,he⟩ := mem_filter.mp h
  obtain ⟨hd,hs⟩ := mem_box.mp hm
  rw [mem_linear_packet natDegree_X,flip_det hs,hd,reflect_one,← flip_frame,flip_flip]
  exact ⟨rfl,flip_shape hs,he⟩

end DSWBlock.Congruence

end

end zReverseShape

section zJetSlot

/-! Polynomial reflection with the degree specified by a source and a target weight. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}

variable {i j a b : ℕ}

lemma reflected (h : Slot i j P) : Slot i j (reflect (i-j) P) := by
  rcases h with rfl|h
  · rw [reflect_zero]; exact slot_zero _ _
  right
  have h' : (reflect (i-j) P).natDegree ≤ i-j :=
    natDegree_reflect_le.trans (max_le le_rfl (by omega))
  omega

lemma reflected_value (h : Slot i j P) :
    eval 0 (reflect (i-j) P)=rim i j P := by
  rcases h with rfl|h
  · simp
  simp [rim,show j ≤ i by omega,← coeff_zero_eq_eval_zero,coeff_reflect]

lemma reflected_mul (h : Slot i j P) (g : Slot a b Q) {d : ℕ}
    (e : i+a=j+b+d) :
    reflect d (P*Q)=reflect (i-j) P * reflect (a-b) Q := by
  rcases h with rfl|h
  · simp
  rcases g with rfl|g
  · simp
  rw [show d=i-j+(a-b) by omega]
  exact reflect_mul P Q (by omega) (by omega)

lemma reflected_times (h : Slot i j P) (g : Slot a b Q) {d c : ℕ}
    (e : i+a+c=j+b+d) :
    reflect (d-c) (P*Q)=reflect (i-j) P * reflect (a-b) Q := by
  rcases h with rfl|h
  · simp
  rcases g with rfl|g
  · simp
  exact reflected_mul (.inr h) (.inr g) (by omega)

end DSWBlock.Cover

end

end zJetSlot

section zJetMirror

/-! The change of affine chart at each weight preserves bounds, products and the frame. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}

variable {i j v : ℕ}

def mirror (u v s t : ℕ) (A : Arr K[X]) : Arr K[X] :=
  ⟨reflect (u-s) A.a,reflect (u-t) A.b,reflect (v-s) A.c,reflect (v-t) A.d⟩

lemma mirror_twice (u v s t : ℕ) (A : Arr K[X]) :
    mirror u v s t (mirror u v s t A)=A := by
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [mirror,reflect_reflect]

lemma mirror_shape (h : Shape u v s t A) : Shape u v s t (mirror u v s t A) :=
  ⟨reflected h.a,reflected h.b,reflected h.c,reflected h.d⟩

lemma mirror_lead (h : Shape u v s t A) :
    (mirror u v s t A).map (evalRingHom 0)=edge u v s t A :=
  Arr.ext (reflected_value h.a) (reflected_value h.b) (reflected_value h.c) (reflected_value h.d)

lemma mirror_comp (h : Shape u v i j A) (g : Shape i j s t B) :
    mirror u v s t (A*B) = mirror u v i j A * mirror i j s t B := by
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp only [mirror,mul_a,mul_b,mul_c,mul_d,reflect_add]
  · rw [reflected_times h.a g.a (by omega),reflected_times h.b g.c (by omega)]
  · rw [reflected_times h.a g.b (by omega),reflected_times h.b g.d (by omega)]
  · rw [reflected_times h.c g.a (by omega),reflected_times h.d g.c (by omega)]
  rw [reflected_times h.c g.b (by omega),reflected_times h.d g.d (by omega)]

lemma mirror_det (h : Shape u v s t A) {d : ℕ} (hd : u+v=s+t+d) :
    (mirror u v s t A).det = reflect d A.det := by
  rw [Arr.det,Arr.det,reflect_sub,reflected_mul h.a h.d hd,reflected_mul h.b h.c (by omega)]
  rfl

end DSWBlock.Cover

end

end zJetMirror

section zJetTurn

/-! Reversal composes across changes of height. A power of X in the determinant becomes a unit determinant. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}

def jet (s t n : ℕ) (A : Arr K[X]) := mirror (t+n) n s 0 A

lemma jet_jet (s t n : ℕ) (A : Arr K[X]) : jet s t n (jet s t n A)=A :=
  mirror_twice _ _ _ _ _

lemma jet_bound (h : Bound s t n A) : Bound s t n (jet s t n A) := mirror_shape h

lemma jet_tip (h : Bound s t n A) : (jet s t n A).map (evalRingHom 0)=tip s t n A :=
  mirror_lead h

lemma jet_comp (ha : Bound t u r A) (hb : Bound s t k B) :
    jet s u (r+k) (A*B)=jet t u r A * jet s t k B := by
  have h := ha.shift k
  rw [zero_add,add_assoc] at h
  rw [jet,mirror_comp h hb]
  simp only [jet,mirror,← add_assoc, Nat.add_sub_add_right,Nat.add_sub_cancel,Nat.sub_zero]

lemma jet_det (h : Arc s t n A) :
    (jet s t n A).det = reflect A.det.natDegree A.det :=
  mirror_det h.toShape (by have := h.degree;omega)

lemma jet_one (h : Bound s s n A) (hd : A.det=1) :
    (jet s s n A).det=X^(2*n) := by
  rw [jet,mirror_det h (d:=2*n) (by omega),hd,reflect_one]

lemma jet_power (h : Arc s t n A) (hd : A.det=X^m) :
    (jet s t n A).det=1 := by
  rw [jet_det h,hd,natDegree_X_pow,Congruence.reflect_pow]

lemma jet_frob {E : Type} [Field E] (κ : K →+* E) (s t n : ℕ) (A : Arr K[X]) :
    jet s t n (A.map (Polynomial.mapRingHom κ)) =
      (jet s t n A).map (Polynomial.mapRingHom κ) := by
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [jet,mirror,Arr.map,reflect_map]

end DSWBlock.Cover

end

end zJetTurn

section zCoverMap

/-! Extension of scalars preserves and reflects the degree box and commutes with leading coefficients. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr
variable {K F : Type} [Field K] [Field F] [Algebra K F] {σ : F →+* F}
  {n u l s t r k i m : ℕ} {D U β H L Q f g h x : F[X]}
  {W V Z M A B E T P : Arr F[X]}
  (p : Lang.Pair K σ n u l D U β)

variable {j : ℕ} {G : Type} [Field G] (π : F →+* G)

lemma slot_map : Slot i j (f.map π) ↔ Slot i j f := by
  simp only [Slot,natDegree_map,Polynomial.map_eq_zero]

lemma bound_map :
    Bound s t r (A.map (Polynomial.mapRingHom π)) ↔ Bound s t r A := by
  constructor
  · intro h
    exact ⟨(slot_map π).mp h.a,(slot_map π).mp h.b,(slot_map π).mp h.c,(slot_map π).mp h.d⟩
  intro h
  exact ⟨(slot_map π).mpr h.a,(slot_map π).mpr h.b,(slot_map π).mpr h.c,(slot_map π).mpr h.d⟩

lemma rim_map (i j : ℕ) (f : F[X]) : rim i j (f.map π) = π (rim i j f) := by
  unfold rim
  split <;> simp [coeff_map]

lemma tip_map (s t r : ℕ) (A : Arr F[X]) :
    tip s t r (A.map (Polynomial.mapRingHom π))=(tip s t r A).map π := by
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp only [tip,edge,Arr.map,Polynomial.coe_mapRingHom,rim_map]

lemma Arc.map (ha : Arc s t r A) : Arc s t r (A.map (Polynomial.mapRingHom π)) := by
  refine ⟨⟨(bound_map π).mpr ha.toShape,?_⟩⟩
  change (tip s t r (A.map (Polynomial.mapRingHom π))).det≠0
  rw [tip_map,det_map]
  exact (map_ne_zero_iff π π.injective).mpr ha.full

lemma arc_map : Arc s t r (A.map (Polynomial.mapRingHom π)) ↔ Arc s t r A := by
  refine ⟨?_,fun h => h.map π⟩
  intro h
  refine ⟨⟨(bound_map π).mp h.toShape,?_⟩⟩
  have he := h.full
  change (tip s t r (A.map (Polynomial.mapRingHom π))).det≠0 at he
  rw [tip_map,det_map] at he
  exact (map_ne_zero_iff π π.injective).mp he

end DSWBlock.Cover

end

end zCoverMap

section zCoverTop

/-! A monic scalar term controls the leading frame of a lower-degree perturbation. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr
variable {K F : Type} [Field K] [Field F] [Algebra K F] {σ : F →+* F}
  {n u l s t r k i m : ℕ} {D U β H L Q f g h x : F[X]}
  {W V Z M A B E T P : Arr F[X]}
  (p : Lang.Pair K σ n u l D U β)

lemma bound_scalar (s : ℕ) (f : F[X]) : Bound s s f.natDegree (scalar f) :=
  ⟨.inr (Nat.add_comm _ _).le,slot_zero _ _,slot_zero _ _,.inr le_rfl⟩

lemma tip_scalar (s : ℕ) (hf : f.Monic) : tip s s f.natDegree (scalar f)=1 := by
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [tip,edge,scalar,rim,hf.coeff_natDegree]

lemma bound_raise (ha : Bound s t r A) (hr : r≤k) : Bound s t k A :=
  ⟨ha.a.mono (by omega),ha.b.mono (by omega),ha.c.mono (by omega),ha.d.mono (by omega)⟩

lemma slot_drop {i j z : ℕ} (ha : Slot i j f) (hl : i < z) : rim z j f=0 := by
  rcases ha with rfl|ha
  · exact rim_zero _ _
  exact rim_lt (by omega)

lemma tip_small (ha : Bound s t r A) (hr : r<k) : tip s t k A=0 := by
  exact Arr.ext (slot_drop ha.a (Nat.add_lt_add_left hr t)) (slot_drop ha.b (Nat.add_lt_add_left hr t))
    (slot_drop ha.c hr) (slot_drop ha.d hr)

lemma monic_top (hf : f.Monic) (ha : Bound s s r A) (hr : r<f.natDegree) :
    Bound s s f.natDegree (scalar f+A) ∧ tip s s f.natDegree (scalar f+A)=1 := by
  have u := bound_scalar s f
  have v := bound_raise ha hr.le
  refine ⟨⟨u.a.add v.a,u.b.add v.b,u.c.add v.c,u.d.add v.d⟩,?_⟩
  rw [show tip s s f.natDegree (scalar f+A) =
      tip s s f.natDegree (scalar f) + tip s s f.natDegree A by (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [tip,edge],
    tip_scalar s hf,tip_small ha hr,add_zero]

lemma pencil_top (hw : Bound s s n W) (hf : f.Monic) (hg : g.natDegree+n<f.natDegree) :
    Bound s s f.natDegree (pencil W f g) ∧ tip s s f.natDegree (pencil W f g)=1 :=
  monic_top hf (bound_mul (bound_scalar s g) hw) hg

end DSWBlock.Cover

end

end zCoverTop
