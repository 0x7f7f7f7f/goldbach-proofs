import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup041MeanMove

section zSplitAverage

/-! In projective coordinates the two independent translations
remove the average on each affine chart. -/
noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Plane
open Lin
variable {K R : Type} [Field K] [CommRing R] (e : (K × K) ≃+* R)

def slide (t : K) : Pt K → Pt K
  | none => none
  | some x => some (x+t)

lemma values_T (F : Vec R) (a b : K) (p r : Pt K) :
    values e (T (e (a,b)) F) p r=values e F (slide a p) (slide b r) := by
  cases p <;> cases r <;>
    simp only [values,column,slide,xy,changeRing_eval,T_eval,← map_mul,← map_add,
      Prod.mk_mul_mk,Prod.mk_add_mk,mul_one,mul_zero,add_zero]

lemma values_sub (F G : Vec R) (p r : Pt K) :
    values e (F-G) p r=values e F p r-values e G p r := rfl

variable [Fintype K] [Fintype R]

lemma values_A (F : Vec R) (p r : Pt K) :
    values e (A F) p r = (Fintype.card R:ℂ)⁻¹ *
      ∑ a, ∑ b, values e F (slide a p) (slide b r) := by
  have hx : values e (A F) p r = (Fintype.card R:ℂ)⁻¹ * ∑ t, values e (T t F) p r := by
    simp only [values,xy,changeRing_eval,A_def,PiLp.smul_apply,smul_eq_mul,eval_sum]
  rw [hx,← Equiv.sum_comp e.toEquiv (fun t => values e (T t F) p r),Fintype.sum_prod_type]
  simp only [RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv,values_T]

lemma values_fixed (F : Vec R) (p r : Pt K)
    (h : ∀ a b, values e F (slide a p) (slide b r)=values e F p r) :
    values e (A F) p r=values e F p r := by
  rw [values_A,← Fintype.card_congr e.toEquiv,Fintype.card_prod]
  simp only [h,sum_const,card_univ,nsmul_eq_mul,Nat.cast_mul]
  rw [← mul_assoc (Fintype.card K:ℂ),inv_mul_cancel_left₀ (mul_ne_zero (card_ne K) (card_ne K))]

variable {F : Vec R}
lemma no_infinity (hs : ∀ t : K, T (e (t,t)) F=F) (p r : Pt K) (hp : p=none ∨ r=none) :
    values e (F-A F) p r=0 := by
  rw [values_sub,sub_eq_zero]
  symm
  apply values_fixed
  intro a b
  rcases hp with rfl|rfl
  · change values e F (slide b none) (slide b r)=_
    rw [← values_T,hs]
  change values e F (slide a p) (slide a none)=_
  rw [← values_T,hs]

omit [Fintype K] in
lemma affine_const (F : Vec R) (x y : K) :
    values e (A F) (some x) (some y)=values e (A F) (some 0) (some 0) := by
  have h := values_T e (A F) x y (some 0) (some 0)
  rw [TA,slide,slide,zero_add,zero_add] at h
  exact h.symm

lemma affine_zero (F : Vec R) : ∑ x, ∑ y, values e (F-A F) (some x) (some y)=0 := by
  have h := values_A e (F-A F) (some 0) (some 0)
  rw [map_sub,AA,sub_self] at h
  have hs (x : K) : slide x (some 0)=some x := by rw [slide,zero_add]
  refine Eq.trans ?_ ((mul_eq_zero.mp (h.symm.trans (show values e 0 (some 0) (some 0)=0 from rfl))).resolve_left
    (inv_ne_zero (Plane.card_ne R)))
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [hs x,hs y]

end DSWBlock.Plane

end

end zSplitAverage

section zSplitLow

/-! The cost of removing the translation mean is bounded by the cost
of subtracting any scalar on the affine chart. -/
noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
open Lin
variable {K R : Type} [Field K] [CommRing R] [Fintype K] [Fintype R]

omit [Field K] in
lemma offset_le (f : K → K → ℂ) (hf : ∑ x, ∑ y, f x y=0) (c : ℂ) :
    (∑ x, ∑ y, ‖f x y‖^2) ≤ ∑ x, ∑ y, ‖f x y+c‖^2 := by
  simp only [norm_add_sq_real,sum_add_distrib,← mul_sum,← sum_inner,hf,
    inner_zero_left,mul_zero,add_zero]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

variable (e : (K × K) ≃+* R) {F : Vec R}

lemma low_values (hs : ∀ t : K, T (e (t,t)) F=F) :
    (∑ p, ∑ r, ‖values e (F-A F) p r‖^2) =
      ∑ x, ∑ y, ‖values e (F-A F) (some x) (some y)‖^2 := by
  rw [Fintype.sum_option]
  have ht (r : Pt K) : values e (F-A F) none r=0 := no_infinity e hs none r (.inl rfl)
  simp only [ht,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    sum_const_zero,zero_add]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_option,no_infinity e hs _ _ (.inr rfl),norm_zero,zero_pow (by decide),zero_add]

lemma low_chart (hF : Regular F) (hs : ∀ t : K, T (e (t,t)) F=F) (c : ℂ) :
    ‖F-A F‖^2 ≤ (Fintype.card Kˣ:ℝ)^2 *
      ∑ x, ∑ y, ‖values e F (some x) (some y)-c‖^2 := by
  rw [(hF.sub hF.A).values_norm e,low_values e hs]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  refine (offset_le (fun x y => values e (F-A F) (some x) (some y)) (affine_zero e F)
    (values e (A F) (some 0) (some 0)-c)).trans_eq ?_
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [values_sub,affine_const,sub_add_sub_cancel]

end DSWBlock.Plane

end

end zSplitLow

section zSpecialConst

/-! The automorphisms at height zero are the constant determinant-one matrices. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock
open Lin
variable {K : Type} [Field K] {i : ℕ} {p : K[X]}

lemma Slot.constant (h : Slot i i p) : C (rim i i p)=p := by
  have hn : p.natDegree=0 := by
    rcases h with h|h
    · simp [h]
    omega
  rw [rim]
  simpa using (eq_C_of_natDegree_eq_zero hn).symm

def konst (a : Special K) : Arr K[X] := a.val.val.map C

lemma konst_mul (a b : Special K) : konst (a*b)=konst a*konst b := by
  change (a.val.val*b.val.val).map C=_
  rw [Arr.map_mul]
  rfl

@[simp] lemma konst_one : konst (1:Special K)=1 := Arr.map_one C

@[simp] lemma konst_det (a : Special K) : (konst a).det=1 := by
  rw [konst,Arr.det_map,special_det,map_one]

lemma konst_inj : Function.Injective (konst (K:=K)) := by
  intro a b e
  apply Subtype.ext
  apply Units.ext
  exact Arr.ext (C_injective (congrArg Arr.a e)) (C_injective (congrArg Arr.b e))
    (C_injective (congrArg Arr.c e)) (C_injective (congrArg Arr.d e))

lemma konst_edge (a : Special K) (i : ℕ) : edge i i i i (konst a)=a.val.val := by
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [edge,rim,konst,Arr.map]

lemma konst_shape (a : Special K) (i : ℕ) : Shape i i i i (konst a) := by
  constructor <;> simp [Slot,konst,Arr.map]

variable [Fintype K]

lemma zero_autos (K : Type) [Field K] [Fintype K] :
    autos K 0 0=univ.image (konst (K:=K)) := by
  ext A
  rw [mem_image,mem_autos]
  constructor
  · rintro ⟨hd,hs⟩
    have he : (edge 0 0 0 0 A).det=1 := by rw [edge_det hs,hd]; simp [rim]
    let a := special (Lin.lift _ (he ▸ one_ne_zero : (edge 0 0 0 0 A).det ≠ 0)) he
    refine ⟨a,mem_univ _,?_⟩
    exact Arr.ext hs.a.constant hs.b.constant hs.c.constant hs.d.constant
  rintro ⟨a,_,rfl⟩
  exact ⟨konst_det _,konst_shape ..⟩

lemma zero_volume (K : Type) [Field K] [Fintype K] :
    volume K 0=(Fintype.card (Special K):ℝ)⁻¹ := by
  rw [volume,invAut]
  simp only [zero_autos,card_image_of_injective _ konst_inj,card_univ]

lemma volume_ratio (K : Type) [Field K] [Fintype K] :
    volume K 1*Fintype.card K=volume K 0*(Fintype.card K+1 : ℝ) := by
  rw [zero_volume,special_card,volume,invAut]
  simp only [positive_autos K (show 0 < 1 by decide)]
  have h₀ : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h₁ : (Fintype.card Kˣ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h₂ : (Fintype.card K:ℝ)+1 ≠ 0 := by positivity
  push_cast
  field_simp

end DSWBlock

end

end zSpecialConst

section zLinearLinks

/-! Parametrization of the links from height one to height zero
for a monic polynomial of degree one. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock
open Lin
variable {K : Type} [Field K] {P : K[X]} {B : Arr K[X]}

def linearStep (P : K[X]) (t : K) : Arr K[X] := ⟨1,C t,0,P⟩
def linearLink (P : K[X]) (z : Special K × K) := konst z.1 * linearStep P z.2

@[simp] lemma linearStep_det (P : K[X]) (t : K) : (linearStep P t).det=P := by
  simp [linearStep,Arr.det]

lemma linearStep_shape (hp : P.natDegree=1) (t : K) :
    Shape 1 1 1 0 (linearStep P t) := by constructor <;> simp [Slot,linearStep,hp]

lemma linearStep_edge (hp : P.natDegree=1) (hm : P.Monic) (t : K) :
    edge 1 1 1 0 (linearStep P t)=1 := by
  have hx : rim 1 0 P=1 := (rim_eq (by omega)).trans hm
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [edge,linearStep,hx]
  · simp [rim]
  simp [rim]

lemma linearStep_of (hs : Shape 1 1 1 0 B) (hd : B.det=P) (he : edge 1 1 1 0 B=1) :
    ∃ t, B=linearStep P t := by
  have ha : B.a=1 := by
    rw [← hs.a.constant,show rim 1 1 B.a=1 from congrArg Arr.a he,map_one]
  have hc : B.c=0 := by
    rw [← hs.c.constant,show rim 1 1 B.c=0 from congrArg Arr.c he,map_zero]
  have hb := hs.b.low (show rim 1 0 B.b=0 from congrArg Arr.b he)
  have h₀ : B.b.natDegree=0 := by
    rcases hb with h|h
    · simp [h]
    omega
  rw [Arr.det,ha,hc,mul_zero,one_mul,sub_zero] at hd
  exact ⟨B.b.coeff 0,Arr.ext ha (eq_C_of_natDegree_eq_zero h₀) hc hd⟩

lemma linearLink_edge (hp : P.natDegree=1) (hm : P.Monic) (z : Special K × K) :
    edge 1 1 1 0 (linearLink P z) = z.1.val.val := by
  rw [linearLink,edge_mul (konst_shape ..) (linearStep_shape hp _),
    konst_edge,linearStep_edge hp hm,mul_one]

lemma linearLink_inj (hp : P.natDegree=1) (hm : P.Monic) : Function.Injective (linearLink P) := by
  rintro ⟨a,t⟩ ⟨b,u⟩ e
  have he := congrArg (edge 1 1 1 0) e
  rw [linearLink_edge hp hm,linearLink_edge hp hm] at he
  obtain rfl : a=b := Subtype.ext (Units.ext he)
  have hx := congrArg (konst a⁻¹ * ·) e
  change konst a⁻¹*(konst a*linearStep P t)=konst a⁻¹*(konst a*linearStep P u) at hx
  rw [← mul_assoc,← mul_assoc,← konst_mul,inv_mul_cancel,konst_one,one_mul,one_mul] at hx
  exact Prod.ext rfl (C_injective (congrArg Arr.b hx))

variable [Fintype K]

omit [Fintype K] in
lemma linearLink_face (hp : P.natDegree=1) (hm : P.Monic) (z : Special K × K) :
    face 1 0 P (linearLink P z)=z.1.val.val := by
  rw [face,drift,hp]
  exact linearLink_edge hp hm z

lemma linearLink_mem (hp : P.natDegree=1) (hm : P.Monic) (z : Special K × K) :
    linearLink P z ∈ links 1 0 P := by
  rw [mem_links,drift,hp]
  refine ⟨by rw [linearLink,Arr.det_mul,konst_det,one_mul,linearStep_det],
    ⟨(konst_shape _ 1).mul (linearStep_shape hp _),?_⟩⟩
  change (edge 1 1 1 0 (linearLink P z)).det ≠ 0
  rw [linearLink_edge hp hm,special_det]
  exact one_ne_zero

end DSWBlock

end

end zLinearLinks

section zAllLinearLinks

/-! Every link from height one to height zero is on the list. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock
open Lin
variable {K : Type} [Field K] [Fintype K] {P : K[X]} {B : Arr K[X]}

lemma linearLink_surj (hp : P.natDegree=1) (hm : P.Monic) (hb : B ∈ links 1 0 P) :
    ∃ z, linearLink P z=B := by
  have he : (face 1 0 P B).det=1 := (face_det hb).trans hm
  let a := special (Lin.lift _ (he ▸ one_ne_zero : (face 1 0 P B).det ≠ 0)) he
  have ha : edge 1 1 1 0 B=a.val.val := by
    change _=face 1 0 P B
    rw [face,drift,hp]
  have hs : Shape 1 1 1 0 B := by
    have ht := (link_tight hb).toShape
    rw [drift,hp] at ht
    exact ht
  have hd : (konst a⁻¹*B).det=P := by rw [Arr.det_mul,konst_det,link_det hb,one_mul]
  have hx : edge 1 1 1 0 (konst a⁻¹*B)=1 := by
    rw [edge_mul (konst_shape ..) hs,konst_edge,ha]
    exact a.val.inv_val
  obtain ⟨t,ht⟩ := linearStep_of ((konst_shape ..).mul hs) hd hx
  refine ⟨(a,t),?_⟩
  change konst a * linearStep P t=B
  rw [← ht,← mul_assoc,← konst_mul,mul_inv_cancel,konst_one,one_mul]

lemma linearLinks (hp : P.natDegree=1) (hm : P.Monic) :
    links 1 0 P = univ.image (linearLink P) := by
  ext B
  simp only [mem_image,mem_univ,true_and]
  exact ⟨linearLink_surj hp hm,by rintro ⟨z,rfl⟩; exact linearLink_mem hp hm z⟩

lemma no_loop (hp : P.natDegree=1) (s : ℕ) : links s s P=∅ := by
  apply eq_empty_of_forall_notMem
  intro B hb
  have hd := (link_deg hb).1
  omega

end DSWBlock

end

end zAllLinearLinks

section zFrameAverage

/-! Averaging over the constant changes of basis at height zero. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Plane
open Lin
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
variable (π : K[X] →+* R)

def frameAvg (F : HeckeFamily K R) (D : Arr K) : Vec R :=
  volume K 0 • ∑ a : Special K, op π (konst a) (F 0 (a.val.val*D))

def frameAct (a : Special K) : Equiv.Perm (Arr K) where
  toFun D := a.val.val * D
  invFun D := (a.val⁻¹).val * D
  left_inv D := by dsimp only; rw [← mul_assoc,Units.inv_mul,one_mul]
  right_inv D := by dsimp only; rw [← mul_assoc,Units.mul_inv,one_mul]

omit [Fintype R] in
lemma frame_cov (F : HeckeFamily K R) (D : Arr K) (a : Special K) :
    frameAvg π F (a.val.val*D)=op π (konst a⁻¹) (frameAvg π F D) := by
  rw [frameAvg,frameAvg,LinearMap.map_smul_of_tower,map_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight a) _ _ fun b => ?_
  change _=op π (konst a⁻¹) (op π (konst (b*a)) (F 0 (b.val.val*a.val.val*D)))
  rw [← op_mul,← konst_mul,mul_inv_cancel_right,mul_assoc]

variable {F : HeckeFamily K R}

lemma Clean.frame_reg (h : Clean F) (D : Arr K) : Regular (frameAvg π F D) := by
  apply Regular.real_smul
  exact Regular.sum fun a _ => (h 0 _).1.op π _

lemma frame_sq (F : HeckeFamily K R) (D : Arr K) :
    ‖frameAvg π F D‖^2 ≤ volume K 0 * ∑ a : Special K, ‖F 0 (a.val.val*D)‖^2 := by
  let f := fun a : Special K => op π (konst a) (F 0 (a.val.val*D))
  have hx : ‖∑ a, f a‖^2 ≤ (Fintype.card (Special K):ℝ) * ∑ a, ‖f a‖^2 := by
    rw [← card_univ]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le univ f) 2).trans sq_sum_le_card_mul_sum_sq
  have hn (a : Special K) : ‖f a‖=‖F 0 (a.val.val*D)‖ :=
    op_norm π (M:=konst a) (by simp) _
  simp only [hn] at hx
  rw [frameAvg,norm_smul,Real.norm_of_nonneg (volume_pos K 0).le,mul_pow]
  refine (mul_le_mul_of_nonneg_left hx (sq_nonneg (volume K 0))).trans_eq ?_
  have hp : (Fintype.card (Special K):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [zero_volume]
  field_simp

lemma frame_contract (F : HeckeFamily K R) :
    (∑ D, ‖frameAvg π F D‖^2) ≤ ∑ D, ‖F 0 D‖^2 := by
  refine (sum_le_sum (fun D _ => frame_sq π F D)).trans_eq ?_
  rw [← mul_sum,sum_comm]
  have he (a : Special K) : (∑ D : Arr K, ‖F 0 (a.val.val*D)‖^2)=∑ D, ‖F 0 D‖^2 :=
    Equiv.sum_comp (frameAct a) (fun D => ‖F 0 D‖^2)
  simp only [he,sum_const,card_univ,nsmul_eq_mul,zero_volume]
  rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

end DSWBlock.Plane

end

end zFrameAverage

section zLinearMove

/-! Only off-diagonal blocks survive at heights below two. In the
height-one output the entire constant frame average can be taken first. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Plane
open Lin
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
variable (π : K[X] →+* R) {P : K[X]} {F : HeckeFamily K R}

omit [Fintype R] in
lemma along_self (hp : P.natDegree=1) (F : HeckeFamily K R) (s : ℕ) (D : Arr K) :
    along π P F s s D=0 := by rw [along,no_loop hp,sum_empty]

omit [Fintype R] in
lemma Stops.one_zero (hs : Stops 2 F) (hp : P.natDegree=1) (D : Arr K) :
    Plane.move π P F 1 D=volume K 0 • along π P F 1 0 D := by
  rw [hs.truncate π P,Finset.sum_range_succ,sum_range_one,along_self π hp,smul_zero,add_zero]

omit [Fintype R] in
lemma Stops.zero_one (hs : Stops 2 F) (hp : P.natDegree=1) (D : Arr K) :
    Plane.move π P F 0 D=volume K 1 • along π P F 0 1 D := by
  rw [hs.truncate π P,Finset.sum_range_succ,sum_range_one,along_self π hp,smul_zero,zero_add]

omit [Fintype R] in
lemma Stops.linear (hs : Stops 2 F) (hp : P.natDegree=1) (hm : P.Monic) (D : Arr K) :
    Plane.move π P F 1 D=∑ t, op π (linearStep P t) (frameAvg π F D) := by
  rw [hs.one_zero π hp,along,linearLinks hp hm,sum_image (fun _ _ _ _ he =>
    linearLink_inj hp hm he),Fintype.sum_prod_type]
  simp only [linearLink_face hp hm]
  simp only [linearLink,op_mul,frameAvg,LinearMap.map_smul_of_tower,
    map_sum,smul_sum]
  rw [sum_comm]

lemma move_low_one (hp : P.natDegree=1) (hs : Stops 2 F) (D : Arr K) :
    lowPart (move π P F) 1 D =
      volume K 0 • (along π P F 1 0 D - A (along π P F 1 0 D)) := by
  simp only [lowPart,means,Pi.sub_apply,hs.one_zero π hp,LinearMap.map_smul_of_tower,smul_sub]

lemma move_low_zero (hp : P.natDegree=1) (hs : Stops 2 F) (D : Arr K) :
    lowPart (move π P F) 0 D =
      volume K 1 • (along π P F 0 1 D - A (along π P F 0 1 D)) := by
  simp only [lowPart,means,Pi.sub_apply,hs.zero_one π hp,LinearMap.map_smul_of_tower,smul_sub]

end DSWBlock.Plane

end

end zLinearMove

section zSplitCoordinates

/-! The two evaluations of a split level identify the Hecke summand
with the translated sample on projective pairs. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Plane
open Lin
variable {K R : Type} [Field K] [CommRing R] {π : K[X] →+* R} {P : K[X]}

structure SplitData (π : K[X] →+* R) (P : K[X]) where
  e : (K × K) ≃+* R
  u : K
  v : K
  diag : ∀ x : K, e (x,x)=π (C x)
  prime : e (u,v)=π P
  left : u ≠ 0
  right : v ≠ 0
  diff : u ≠ v

namespace SplitData
variable (S : SplitData π P)

lemma konst_eval (a : Special K) (G : Vec R) (x y : K × K) :
    changeRing S.e (op π (konst a) G) (xy x y) =
      changeRing S.e G (xy (a.val.val.act x) (a.val.val.act y)) := by
  simp only [xy,changeRing_eval,op_eval,konst,Arr.map,Arr.act,← S.diag,
    ← map_mul,← map_add,Prod.mk_mul_mk,Prod.mk_add_mk]

lemma konst_values (a : Special K) {G : Vec R} (h : Regular G) (p r : Lin.Pt K) :
    values S.e (op π (konst a) G) p r=values S.e G (mob a.val p) (mob a.val r) :=
  (S.konst_eval a G _ _).trans (h.values_proj S.e
    (act_ne a.val (column_ne _)) (act_ne a.val (column_ne _)))

lemma step_eval (G : Vec R) (x y t : K) :
    values S.e (op π (linearStep P t) G) (some x) (some y)=
      changeRing S.e G (xy (x+t,S.u) (y+t,S.v)) := by
  simp only [values,xy,column,changeRing_eval,op_eval,linearStep,map_one,map_zero,
    one_mul,zero_mul,zero_add,← S.diag,← S.prime,← map_mul,← map_add,
    Prod.mk_mul_mk,Prod.mk_add_mk,mul_one]

lemma step_values {G : Vec R} (h : Regular G) (x y t : K) :
    values S.e (op π (linearStep P t) G) (some x) (some y)=
      values S.e G (some ((x+t)/S.u)) (some ((y+t)/S.v)) := by
  rw [S.step_eval,h.values_proj S.e (by simp [Prod.mk_eq_zero,S.left])
    (by simp [Prod.mk_eq_zero,S.right])]
  simp only [proj]
  rw [ite_eq_right S.left,ite_eq_right S.right]

variable [Fintype K] [Fintype R] {F : HeckeFamily K R}

lemma frame_values (hf : Clean F) (D : Arr K) (a : Special K) (p r : Lin.Pt K) :
    values S.e (frameAvg π F (a.val.val*D)) p r=
      values S.e (frameAvg π F D) (mob a.val⁻¹ p) (mob a.val⁻¹ r) := by
  rw [frame_cov]
  exact S.konst_values a⁻¹ (hf.frame_reg π D) p r

lemma move_values (hp : P.natDegree=1) (hm : P.Monic) (hf : Clean F) (hs : Stops 2 F)
    (D : Arr K) (a : Special K) (x y : K) :
    values S.e (move π P F 1 (a.val.val*D)) (some x) (some y) =
      sample (values S.e (frameAvg π F D)) S.u S.v a.val⁻¹ x y := by
  have he (f : K → Vec R) : values S.e (∑ t, f t) (some x) (some y) =
      ∑ t, values S.e (f t) (some x) (some y) := eval_sum ..
  rw [hs.linear π hp hm,he,sample]
  exact sum_congr rfl fun t _ => (S.step_values (hf.frame_reg π _) x y t).trans
    (S.frame_values hf D a _ _)

end SplitData
end DSWBlock.Plane

end

end zSplitCoordinates

section zSplitFrame

/-! The height-one output bound, averaged over determinant-one frames. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock.Plane
open Lin
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
    {π : K[X] →+* R} {P : K[X]} {F : HeckeFamily K R}

namespace SplitData
variable (S : SplitData π P)

lemma low_sample (hu : IsUnit (π P)) (hp : P.natDegree=1) (hm : P.Monic)
    (hf : Clean F) (hs : Stops 2 F) (D : Arr K) (a : Special K) (c : ℂ) :
    ‖lowPart (move π P F) 1 (a.val.val*D)‖^2 ≤
      (Fintype.card Kˣ:ℝ)^2 * ∑ x, ∑ y,
        ‖sample (values S.e (frameAvg π F D)) S.u S.v a.val⁻¹ x y-c‖^2 := by
  have he (t : K) : T (S.e (t,t)) (move π P F 1 (a.val.val*D))=move π P F 1 (a.val.val*D) := by
    rw [S.diag]
    exact move_shifted π P F _ _ _ (CuspWindow.mem_iff.mpr (.inr (by simp)))
  have hx := low_chart S.e ((hf.move π hu) 1 (a.val.val*D)).1 he c
  simp only [S.move_values hp hm hf hs] at hx
  exact hx

include S in
lemma frame_bound (ho : Odd (Fintype.card K)) (hu : IsUnit (π P))
    (hp : P.natDegree=1) (hm : P.Monic) (hf : Clean F) (hs : Stops 2 F) (D : Arr K) :
    ((Fintype.card K:ℝ)+1)*(∑ a : Special K, ‖lowPart (move π P F) 1 (a.val.val*D)‖^2) ≤
      (Fintype.card K:ℝ)^2 * (4 * Fintype.card (Special K) * ‖frameAvg π F D‖^2) := by
  obtain ⟨c,hc⟩ := sample_bound ho (values S.e (frameAvg π F D)) S.diff S.left S.right
  have he := sum_le_sum (s:=univ) (fun a _ => S.low_sample hu hp hm hf hs D a c)
  rw [← mul_sum] at he
  refine (mul_le_mul_of_nonneg_left he (by positivity :
    0 ≤ (Fintype.card K:ℝ)+1)).trans ?_
  rw [mul_left_comm, (hf.frame_reg π D).values_norm S.e]
  refine (mul_le_mul_of_nonneg_left hc (sq_nonneg (Fintype.card Kˣ:ℝ))).trans_eq ?_
  ring

include S in
lemma whole (ho : Odd (Fintype.card K)) (hu : IsUnit (π P))
    (hp : P.natDegree=1) (hm : P.Monic) (hf : Clean F) (hs : Stops 2 F) :
    ((Fintype.card K:ℝ)+1)*(∑ D, ‖lowPart (move π P F) 1 D‖^2) ≤
      4*(Fintype.card K:ℝ)^2 * ∑ D, ‖F 0 D‖^2 := by
  have hx := sum_le_sum (s:=univ) (fun D _ => S.frame_bound ho hu hp hm hf hs D)
  have he (a : Special K) : (∑ D : Arr K, ‖lowPart (move π P F) 1 (a.val.val*D)‖^2)=
      ∑ D, ‖lowPart (move π P F) 1 D‖^2 :=
    Equiv.sum_comp (frameAct a) (fun D => ‖lowPart (move π P F) 1 D‖^2)
  simp only [← mul_sum] at hx
  rw [sum_comm] at hx
  simp only [he,sum_const,card_univ,nsmul_eq_mul] at hx
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (frame_contract π F) (by positivity :
    0 ≤ 4*(Fintype.card K:ℝ)^2))
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card (Special K):ℝ) from
    Nat.cast_pos.mpr Fintype.card_pos)
  linear_combination hx

end SplitData
end DSWBlock.Plane

end

end zSplitFrame

section zHeightPair

/-! Single-height scalar products for the two off-diagonal blocks. -/
noncomputable section
open Polynomial Finset
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [Fintype R]

def heightPair (s : ℕ) (F G : HeckeFamily K R) :=
  volume K s * ∑ D, ⟪F s D,G s D⟫_ℝ

def heightSq (s : ℕ) (F : HeckeFamily K R) :=
  volume K s * ∑ D, ‖F s D‖^2

lemma height_self (s : ℕ) (F : HeckeFamily K R) : heightPair s F F=heightSq s F := by
  simp only [heightPair,heightSq,real_inner_self_eq_norm_sq]

lemma heights_two (F : HeckeFamily K R) :
    normN 2 F^2=heightSq 0 F+heightSq 1 F := by
  rw [normN_sq,pairN_self,sum_range_succ,sum_range_one]
  rfl

lemma height_ineq (s : ℕ) (F G : HeckeFamily K R) {L : ℝ} (hl : 0 ≤ L) :
    2*L*heightPair s F G ≤ heightSq s F + L^2*heightSq s G := by
  rw [heightPair,heightSq,heightSq,mul_left_comm,mul_left_comm (L^2),← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (volume_pos K s).le
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun D _ => ?_
  have he := sq_nonneg ‖F s D - L • G s D‖
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_of_nonneg hl,mul_pow] at he
  linarith only [he]

def atZero (F : HeckeFamily K R) : HeckeFamily K R :=
  fun s D => if s=0 then F 0 D else 0

omit [Field K] [Fintype K] [Fintype R] in
@[simp] lemma atZero_zero (F : HeckeFamily K R) (D : Arr K) : atZero F 0 D=F 0 D := by simp [atZero]
omit [Field K] [Fintype K] [Fintype R] in
lemma atZero_stops (F : HeckeFamily K R) : Stops 2 (atZero F) :=
  fun s hs _ => ite_eq_right (by omega)

variable [CommRing R] {F G : HeckeFamily K R} {π : K[X] →+* R} {P : K[X]}

omit [Field K] [Fintype K] in
lemma Clean.atZero (hf : Clean F) : Clean (Plane.atZero F) := by
  intro s D
  by_cases hs : s=0
  · subst s; rw [atZero_zero]; exact hf _ _
  rw [Plane.atZero,ite_eq_right hs]
  exact ⟨⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩,map_zero _⟩

lemma height_low (s : ℕ) (F : HeckeFamily K R) (hg : NoMean G) :
    heightPair s (lowPart F) G=heightPair s F G := by
  refine congrArg (volume K s * ·) (sum_congr rfl fun D _ => ?_)
  change ⟪F s D-A (F s D),G s D⟫_ℝ=_
  rw [inner_sub_left,A_real,hg s D,inner_zero_right,sub_zero]

lemma height_adj (hp : P.natDegree=1) (hm : P.Monic) (hu : IsUnit (π P))
    (hs : Stops 2 F) (ht : Stops 2 G) (hg : Clean G) (hf₀ : NoMean F) (hg₀ : NoMean G) :
    heightPair 0 (lowPart (move π P F)) G=heightPair 1 (lowPart (move π P G)) F := by
  rw [height_low _ _ hg₀,height_low _ _ hf₀]
  simp only [heightPair,hs.zero_one π hp,ht.one_zero π hp,real_inner_smul_left,← mul_sum]
  rw [along_adj π hm hu F hg,mul_left_comm]
  exact congrArg (volume K 1 * ·) (congrArg (volume K 0 * ·)
    (sum_congr rfl fun D _ => real_inner_comm _ _))

end DSWBlock.Plane

end

end zHeightPair
