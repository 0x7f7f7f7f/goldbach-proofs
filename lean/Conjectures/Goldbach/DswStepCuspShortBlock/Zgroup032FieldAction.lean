import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup031MixedNorm
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup014ChargeWindow
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup000Mapping

section zFieldAction

/-! The action of base-field matrices on the extension projective line. -/
noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace DSWBlock.Lin.Basis
open Hyper
variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  [Module.Finite K E]
variable (B : Basis K E) {f h : Func K}

variable (E) in
def extend : Lin K →* Lin E :=
  Units.map (show Arr K →* Arr E from
    { toFun := fun a => a.map (algebraMap K E)
      map_one' := Arr.map_one _
      map_mul' := fun _ _ => Arr.map_mul .. })

omit [Fintype K] [Fintype E] [Module.Finite K E] in
@[simp] lemma extend_val (a : Lin K) : (extend E a).val=a.val.map (algebraMap K E) := rfl

omit [Fintype K] [Fintype E] [Module.Finite K E] in
@[simp] lemma extend_shift (a : K) : extend E (shift a)=shift ((algebraMap K E) a) := by
  apply Units.ext
  simp [Arr.map,Arr.upper]

omit [Fintype K] [Fintype E] [Module.Finite K E] in
@[simp] lemma extend_scale (t : Kˣ) : extend E (scale t)=scale (incl K E t) := by
  apply Units.ext
  simp [Arr.map,Arr.dil,incl]

variable (E) in
def ground (p : Pt K) : Pt E := Option.map (algebraMap K E) p

omit [Fintype K] [Fintype E] [Module.Finite K E] in
lemma mob_ground (a : Lin K) (p : Pt K) :
    mob (extend E a) (ground E p)=ground E (mob a p) := by
  have H (c d : K) : proj ((algebraMap K E) c,(algebraMap K E) d)=ground E (proj (c,d)) := by
    by_cases hd : d=0
    · simp [hd,proj,ground]
    have hn := (map_ne_zero_iff _ (algebraMap K E).injective).mpr hd
    simp [hd,hn,proj,ground,map_div₀]
  cases p <;> simp [mob,Arr.act,column,Arr.map,ground,← map_mul,← map_add,H]

lemma mob_tor (w : Eˣ) : mob (extend E (B.tor w)) (some B.r)=some B.r := by
  obtain ⟨ha,hc⟩ := B.tor_form w
  simp only [mob,extend_val,Arr.map,Arr.act,column,mul_one,ha,hc,proj]
  rw [ite_eq_right w.ne_zero,mul_div_cancel_left₀ _ w.ne_zero]

def extension (F : Pt E → ℂ) : Func K :=
  WithLp.toLp 2 fun a => F (mob (extend E a) (some B.r))

omit [Fintype E] in
@[simp] lemma extension_app (F : Pt E → ℂ) (a : Lin K) :
    B.extension F a=F (mob (extend E a) (some B.r)) := rfl

lemma extension_inv (F : Pt E → ℂ) (z : Eˣ) :
    rightRep K (B.tor z) (B.extension F)=B.extension F := by
  ext a
  simp only [right_apply,extension_app,map_mul,mob_mul,B.mob_tor]

end DSWBlock.Lin.Basis

end

end zFieldAction

section zFieldCount

/-! Orbit sizes for rational and nonrational points of the projective line. -/
noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace DSWBlock.Lin.Basis
open Hyper
variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  [Module.Finite K E]
variable (B : Basis K E) {f h : Func K}

include B in
lemma ext_card_nat : Fintype.card Eˣ = (Fintype.card K+1)*Fintype.card Kˣ := by
  have he := Fintype.card_congr (Equiv.ofBijective _ B.coset_bij)
  simpa only [Fintype.card_prod,Fintype.card_option] using he.symm

lemma param_bij : Function.Bijective (fun z : K × Kˣ × Eˣ =>
    shift z.1*scale z.2.1*B.tor z.2.2) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩
  · rintro ⟨x,t,u⟩ ⟨y,s,w⟩ h
    change shift x*scale t*B.tor u=shift y*scale s*B.tor w at h
    have he := congrArg B.den h
    have hd (x : K) (t : Kˣ) : B.den (shift x*scale t)=1 :=
      Units.ext (by simp [den,Arr.upper,Arr.dil])
    rw [B.den_tor,B.den_tor,hd,hd,one_mul,one_mul] at he
    subst w
    have ht := congrArg Units.val (mul_right_cancel h)
    have h₁ := congrArg Arr.a ht
    have h₂ := congrArg Arr.b ht
    simp only [Units.val_mul,shift_val,scale_val,Arr.upper,Arr.dil,Arr.mul_a,Arr.mul_b,one_mul,
      mul_zero,zero_add,add_zero,mul_one] at h₁ h₂
    rw [h₂,Units.ext h₁]
  rw [Fintype.card_prod,Fintype.card_prod,B.ext_card_nat,card_lin]
  ring

lemma orbit_count (F : Pt E → ℝ) :
    (∑ a : Lin K, F (mob (extend E a) (some B.r)))=
      Fintype.card Eˣ*∑ x : K, ∑ t : Kˣ, F (some ((algebraMap K E) x+(algebraMap K E) (t:K)*B.r)) := by
  rw [← Equiv.sum_comp (Equiv.ofBijective _ B.param_bij)
    (fun a => F (mob (extend E a) (some B.r))),Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,Equiv.ofBijective_apply]
  simp only [map_mul,mob_mul,B.mob_tor,extend_shift,extend_scale,mob_scale,mob_shift,
    sum_const,card_univ,nsmul_eq_mul,mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun t _ => by rw [add_comm]; rfl

lemma projective_count (F : Pt E → ℝ) : (∑ p, F p)=
    (∑ x : K, ∑ t : Kˣ, F (some ((algebraMap K E) x+(algebraMap K E) (t:K)*B.r))) + ∑ p, F (ground E (K:=K) p) := by
  rw [Fintype.sum_option,← Equiv.sum_comp (Equiv.ofBijective _ (B.deg.coords_bij B.away))
    (fun l => F (some l)),Fintype.sum_prod_type]
  change F none + (∑ x : K, ∑ t : K, F (some ((algebraMap K E) x+(algebraMap K E) t*B.r)))=_
  conv => lhs; rhs; arg 2; ext x; rw [units_sum]
  rw [sum_add_distrib,Fintype.sum_option]
  simp only [ground,Option.map, map_zero,zero_mul,add_zero]
  ring

lemma field_sq (F : Pt E → ℂ) :
    ‖B.extension F‖^2 + Fintype.card Eˣ*(∑ p, ‖F (ground E (K:=K) p)‖^2) =
      Fintype.card Eˣ*(∑ p, ‖F p‖^2) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [extension_app,B.orbit_count (fun p => ‖F p‖^2)]
  rw [B.projective_count (fun p => ‖F p‖^2)]
  ring

end DSWBlock.Lin.Basis

end

end zFieldCount

section zFieldCenter

/-! Separate centering on the rational and nonrational orbits. -/
noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace DSWBlock.Lin.Basis
open Hyper
variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  [Module.Finite K E]
variable (B : Basis K E) {f h : Func K}

def centeredFunc (f : Func K) (c : ℂ) : Func K := WithLp.toLp 2 fun a => f a-c

lemma remove_average (f : Func K) :
    ∃ c, (∑ a, centeredFunc f c a)=0 ∧ ‖centeredFunc f c‖^2 ≤ ‖f‖^2 := by
  let c := (∑ a, f a)/(Fintype.card (Lin K):ℂ)
  let d : Func K := WithLp.toLp 2 fun _ => c
  let g := centeredFunc f c
  have he : (∑ a, g a)=0 := by
    change (∑ a, (f a-c))=_
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
      show c = _ from rfl,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),sub_self]
  have h : ⟪g,d⟫_ℂ=0 := by
    rw [PiLp.inner_apply]
    change (∑ a, ⟪g a,c⟫_ℂ)=_
    rw [← sum_inner,he,inner_zero_left]
  have hx : g+d=f := by
    ext a
    change f a-c+c=f a
    rw [sub_add_cancel]
  refine ⟨c,he,?_⟩
  calc
    ‖g‖^2 ≤ ‖g‖^2+‖d‖^2 := le_add_of_nonneg_right (sq_nonneg _)
    _ = ‖g+d‖^2 := by rw [sq,sq,sq,norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h]
    _ = ‖f‖^2 := by rw [hx]

def restriction (F : Pt E → ℂ) (p : Pt K) := F (ground E p)

def jointVal (F : Pt E → ℂ) (a : Lin K) :=
  project (B.extension F) a + Lin.second (restriction F) a

lemma joint_center (ho : Odd (Fintype.card K)) (F : Pt E → ℂ) :
    ∃ c : ℂ, ((Fintype.card K:ℝ)+1)*(∑ a, ‖B.jointVal F a-c‖^2) ≤
      Fintype.card Kˣ*(4*Fintype.card K*‖B.extension F‖^2) +
        ((Fintype.card K:ℝ)+1)*‖Lin.second (restriction F (K:=K))‖^2 := by
  obtain ⟨c,hc,he⟩ := remove_average (B.extension F)
  obtain ⟨b,hb⟩ := center_diag (restriction F (K:=K))
  let f := centeredFunc (B.extension F) c
  let d := fun p : Pt K => restriction F p-b
  have hf (w : Eˣ) : rightRep K (B.tor w) f=f := by
    ext a
    exact congrArg (· - c) (congrArg (fun z : Func K => z a) (B.extension_inv F w))
  have hd := second_mem hb
  have hz := B.project_orth hf hd (B.tor_second hb)
  have h₁ := B.project_bound ho hf hc
  have h₂ : ‖Lin.second d‖^2 ≤ ‖Lin.second (restriction F)‖^2 :=
    centered_sq (F:=fun _ r => restriction F r) (c:=b) (by
      rw [offSum_second (fun p => restriction F p-b),hb,smul_zero])
  have hj (a : Lin K) : B.jointVal F a - (Fintype.card Kˣ*c+b)=(project f+Lin.second d) a := by
    simp only [jointVal,project_apply,PiLp.add_apply,Lin.second,liftPair_apply,d,f,centeredFunc,
      sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
    ring
  refine ⟨Fintype.card Kˣ*c+b,?_⟩
  simp only [hj,← EuclideanSpace.norm_sq_eq]
  rw [sq,norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hz,← sq,← sq, mul_add]
  refine add_le_add (h₁.trans ?_) (mul_le_mul_of_nonneg_left h₂ (by positivity))
  gcongr

end DSWBlock.Lin.Basis

end

end zFieldCenter

section zFieldNorm

/-! The mixed projective estimate with SL₂ counting measure. -/
noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace DSWBlock.Lin.Basis
open Hyper
variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  [Module.Finite K E]
variable (B : Basis K E) {f h : Func K}

lemma joint_norm (ho : Odd (Fintype.card K)) (F : Pt E → ℂ) :
    ∃ c : ℂ, ((Fintype.card K:ℝ)+1)*(∑ a, ‖B.jointVal F a-c‖^2) ≤
        4*Fintype.card (Lin K)*(∑ p, ‖F p‖^2) := by
  obtain ⟨c,hc⟩ := B.joint_center ho F
  have h₁ := B.field_sq F
  have h₂ : ((Fintype.card K:ℝ)+1)*‖Lin.second (restriction F (K:=K))‖^2 =
      Fintype.card (Lin K)*∑ p, ‖F (ground E (K:=K) p)‖^2 := by
    apply mul_left_cancel₀ (show (Fintype.card K:ℝ) ≠ 0 by positivity)
    rw [← mul_assoc,second_sq,mul_left_comm (Fintype.card K:ℝ)]
    rfl
  have h₃ : (Fintype.card (Lin K):ℝ)=Fintype.card Kˣ*Fintype.card K*(Fintype.card Eˣ:ℝ) := by
    rw [card_lin,B.ext_card_nat]
    push_cast
    ring
  refine ⟨c,hc.trans ?_⟩
  rw [h₂,h₃]
  have hn : 0 ≤ 3*(Fintype.card Kˣ*(Fintype.card K:ℝ)*Fintype.card Eˣ)*
      ∑ p, ‖F (ground E (K:=K) p)‖^2 := by positivity
  linear_combination 4*(Fintype.card Kˣ:ℝ)*Fintype.card K*h₁ + hn

omit [Fintype E] in
lemma joint_scale (F : Pt E → ℂ) (a : Lin K) (t : Kˣ) :
    B.jointVal F (a*scale t)=B.jointVal F a := by
  have h : rightRep K (scale t) (project (B.extension F))=project (B.extension F) :=
    adj_mem (rightRep K) 1 (B.extension F) t
  have hs : rightRep K (scale t) (Lin.second (restriction F))=Lin.second (restriction F) :=
    liftPair_scale _ t
  exact congrArg₂ (· + ·) (congrArg (fun z : Func K => z a) h) (congrArg (fun z : Func K => z a) hs)

omit [Fintype E] in
lemma joint_count (F : Pt E → ℂ) (c : ℂ) :
    ∑ x, ‖B.jointVal F x-c‖^2 = Fintype.card Kˣ * ∑ a : Special K, ‖B.jointVal F a.val-c‖^2 := by
  rw [← Equiv.sum_comp (specialEquiv K).symm (fun x => ‖B.jointVal F x-c‖^2),
    Fintype.sum_prod_type]
  change (∑ a : Special K, ∑ t, ‖B.jointVal F (a.val*scale t)-c‖^2)=_
  simp only [B.joint_scale,sum_const,card_univ,nsmul_eq_mul,mul_sum]

theorem special_norm (ho : Odd (Fintype.card K)) (F : Pt E → ℂ) :
    ∃ c : ℂ, ((Fintype.card K:ℝ)+1)*(∑ a : Special K, ‖B.jointVal F a.val-c‖^2) ≤
      4*Fintype.card (Special K)*(∑ p, ‖F p‖^2) := by
  obtain ⟨c,hc⟩ := B.joint_norm ho F
  have he := Fintype.card_congr (specialEquiv K)
  rw [Fintype.card_prod] at he
  rw [B.joint_count,he,Nat.cast_mul] at hc
  refine ⟨c,?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card Kˣ:ℝ) by positivity)
  linear_combination hc

end DSWBlock.Lin.Basis

end

end zFieldNorm

section zFieldSample

/-! The translated sample in a quadratic field. -/
noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace DSWBlock.Lin.Basis
open Hyper
variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  [Module.Finite K E]
variable (B : Basis K E) {f h : Func K}

def fieldSample (F : Pt E → ℂ) (a : Lin K) (x : E) :=
  ∑ t : K, F (mob (extend E a) (some ((x+(algebraMap K E) t)*B.r)))

omit [Fintype E] in
lemma field_sample_eq (F : Pt E → ℂ) (a : Lin K) (x : E) {s y : K}
    (he : x*B.r=(algebraMap K E) s+(algebraMap K E) y*B.r) :
    B.fieldSample F a x=B.jointVal F (a*shift s) := by
  have h (t : K) : (x+(algebraMap K E) (t-y))*B.r=(algebraMap K E) t*B.r+(algebraMap K E) s := by
    rw [map_sub]
    linear_combination he
  rw [fieldSample,← Equiv.sum_comp (Equiv.subRight y) (fun t =>
    F (mob (extend E a) (some ((x+(algebraMap K E) t)*B.r)))),units_sum]
  change (∑ t : Kˣ, F (mob (extend E a) (some ((x+(algebraMap K E) ((t:K)-y))*B.r))))+
    F (mob (extend E a) (some ((x+(algebraMap K E) (0-y))*B.r)))=_
  simp only [h,map_zero,zero_mul,zero_add,jointVal,project_apply,extension_app,
    Lin.second,liftPair_apply,restriction,map_mul,mob_mul,mob_shift,← mob_ground,
    extend_shift,extend_scale,mob_scale]
  rfl

lemma field_sample_sum (F : Pt E → ℂ) (x : E) (c : ℂ) :
    (∑ a : Special K, ‖B.fieldSample F a.val⁻¹ x-c‖^2)=
      ∑ a : Special K, ‖B.jointVal F a.val-c‖^2 := by
  obtain ⟨⟨s,y⟩,he⟩ := (B.deg.coords_bij B.away).surjective (x*B.r)
  have h : x*B.r=(algebraMap K E) s+(algebraMap K E) y*B.r := he.symm
  let b := special (shift s) (by simp)
  simp only [B.field_sample_eq F _ _ h]
  exact Equiv.sum_comp ((Equiv.inv (Special K)).trans (Equiv.mulRight b))
    (fun a : Special K => ‖B.jointVal F a.val-c‖^2)

theorem field_sample_bound (ho : Odd (Fintype.card K)) (F : Pt E → ℂ) :
    ∃ c : ℂ, ((Fintype.card K:ℝ)+1) *
      (∑ a : Special K, ∑ x, ‖B.fieldSample F a.val⁻¹ x-c‖^2) ≤
      (Fintype.card E:ℝ) * (4 * Fintype.card (Special K)*(∑ p, ‖F p‖^2)) := by
  obtain ⟨c,hc⟩ := B.special_norm ho F
  refine ⟨c,?_⟩
  rw [sum_comm]
  simp only [B.field_sample_sum,sum_const,card_univ,nsmul_eq_mul]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hc (by positivity)

end DSWBlock.Lin.Basis

end

end zFieldSample

section zSplitSample

/-! Projective image of the translates appearing in one linear-prime
step. There is one diagonal input and q−1 inputs on the full coset. -/
noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Lin
variable {K : Type} [Field K] {u v : K}

def cross (h : u ≠ v) : Lin K :=
  lift ⟨1,1,u,v⟩ (by simp [Arr.det,sub_ne_zero.mpr h.symm])

lemma full_cross (h : u ≠ v) (hu : u ≠ 0) (hv : v ≠ 0) : Full (cross h) :=
  ⟨one_ne_zero,one_ne_zero,hu,hv⟩

variable [Fintype K]

def sample (F : Pt K → Pt K → ℂ) (u v : K) (a : Lin K) (x y : K) :=
  ∑ t : K, F (mob a (some ((x+t)/u))) (mob a (some ((y+t)/v)))

lemma sample_eq (F : Pt K → Pt K → ℂ) (h : u ≠ v) (hu : u ≠ 0) (hv : v ≠ 0)
    (a : Lin K) (x y : K) :
    sample F u v a x y=joint (cross h) F (a*shift ((x-y)/(u-v))) := by
  let r := (x-y)/(u-v)
  let b := r*u-x
  have h₁ (t : K) : (x+(t+b))/u=t/u+r := by
    unfold b
    field_simp
    ring
  have h₂ (t : K) : (y+(t+b))/v=t/v+r := by
    have he : b=r*v-y := by
      have ht : r*(u-v)=x-y := div_mul_cancel₀ _ (sub_ne_zero.mpr h)
      unfold b
      linear_combination ht
    rw [he]
    field_simp
    ring
  have hf := full_cross h hu hv
  have ha : mob (cross h) none=some (1/u) := hf.pt₁
  have hb : mob (cross h) (some 0)=some (1/v) := hf.pt₂
  unfold sample
  rw [← Equiv.sum_comp (Equiv.addRight b) (fun t =>
    F (mob a (some ((x+t)/u))) (mob a (some ((y+t)/v)))),units_sum]
  simp only [Equiv.coe_addRight,h₁,h₂]
  simp only [joint,liftPair_apply,mob_mul,ha,hb,mob_scale,mob_shift,
    zero_div,zero_add,mul_one_div]
  rfl

lemma sample_sum (F : Pt K → Pt K → ℂ) (h : u ≠ v) (hu : u ≠ 0) (hv : v ≠ 0)
    (c : ℂ) (x y : K) :
    (∑ a : Special K, ‖sample F u v a.val⁻¹ x y-c‖^2)=
      ∑ a : Special K, ‖joint (cross h) F a.val-c‖^2 := by
  let b := special (shift ((x-y)/(u-v))) (by simp)
  simp only [sample_eq F h hu hv]
  exact Equiv.sum_comp ((Equiv.inv (Special K)).trans (Equiv.mulRight b))
    (fun a : Special K => ‖joint (cross h) F a.val-c‖^2)

theorem sample_bound (ho : Odd (Fintype.card K)) (F : Pt K → Pt K → ℂ)
    (h : u ≠ v) (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ c : ℂ, ((Fintype.card K:ℝ)+1) *
      (∑ a : Special K, ∑ x, ∑ y, ‖sample F u v a.val⁻¹ x y-c‖^2) ≤
      (Fintype.card K:ℝ)^2 * (4 * Fintype.card (Special K)*(∑ p, ∑ r, ‖F p r‖^2)) := by
  obtain ⟨c,hc⟩ := (full_cross h hu hv).special_norm ho F
  refine ⟨c,?_⟩
  have hx (x : K) :
      (∑ a : Special K, ∑ y, ‖sample F u v a.val⁻¹ x y-c‖^2) =
        ∑ _ : K, ∑ a : Special K, ‖joint (cross h) F a.val-c‖^2 := by
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sample_sum F h hu hv c x y
  rw [sum_comm]
  simp only [hx,sum_const,
    card_univ,nsmul_eq_mul]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hc (sq_nonneg (Fintype.card K:ℝ)))
  ring

end DSWBlock.Lin

end

end zSplitSample

section zThrough

/-! Factorizations through a prescribed line. There is only one intermediate
height. At that height the stabilizer acts simply transitively. -/

noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical
namespace DSWBlock
open Arr
variable {K : Type} [Field K] [Fintype K] {s t u v : ℕ}
variable {P H : K[X]} {B M N : Arr K[X]} {x : Option (AdjoinRoot P)}

lemma hits_link (hp : P ≠ 0) (s : ℕ) (x : Option (AdjoinRoot P)) :
    ∃ u, ∃ B ∈ links s u P, Hits P x B := by
  obtain ⟨E,he,h,_⟩ := row_module x
  obtain ⟨i,j,hj,B,hb,hg,N,hn,hw⟩ := reduce (by rwa [he] : E.det ≠ 0) s 0
  have h' := h.left N.adj
  rw [← hw,← mul_assoc,adj_mul,hn,scalar_one,one_mul] at h'
  exact ⟨i-j,B,Tight.link (n := j) (by rwa [Nat.sub_add_cancel hj]) (hb.trans he),h'⟩

def paths (P H : K[X]) (s t u : ℕ) := links s u P ×ˢ links u t H

def through (P H : K[X]) (s t u : ℕ) (x : Option (AdjoinRoot P)) (M : Arr K[X]) :=
  (paths P H s t u).filter fun y => Hits P x y.1 ∧ y.2*y.1=M

lemma mem_through : (B,N) ∈ through P H s t u x M ↔
    (B ∈ links s u P ∧ N ∈ links u t H) ∧ Hits P x B ∧ N*B=M := by
  simp only [through,paths,mem_filter,mem_product]

lemma through_exists (hp : P ≠ 0) (hm : M ∈ links s t (H*P)) (hx : Hits P x M) :
    ∃ u ∈ range (s+P.natDegree+1), (through P H s t u x M).Nonempty := by
  obtain ⟨u,B,hb,hx'⟩ := hits_link hp s x
  obtain ⟨N,he⟩ := Hits.factor hp (link_det hb) hx' hx
  exact ⟨u,mem_range.mpr (Nat.lt_succ_of_le (link_deg hb).2.2.1),
    (B,N),mem_through.mpr ⟨⟨hb,link_div hb (by rwa [he])⟩,hx',he⟩⟩

lemma through_change (hp : P ≠ 0) {a b : Arr K[X] × Arr K[X]}
    (ha : a ∈ through P H s t u x M) (hb : b ∈ through P H s t v x M) :
    v=u ∧ ∃ T ∈ autos K u 0, T*a.1=b.1 ∧ a.2*T.adj=b.2 := by
  obtain ⟨A,X⟩ := a
  obtain ⟨B,Y⟩ := b
  obtain ⟨⟨ha,_⟩,hx,h₁⟩ := mem_through.mp ha
  obtain ⟨⟨hb,_⟩,hy,h₂⟩ := mem_through.mp hb
  obtain ⟨T,he⟩ := Hits.factor hp (link_det ha) hx hy
  have hd : T.det=1 := by
    apply mul_right_cancel₀ hp
    rw [one_mul,← link_det ha,← det_mul,he,link_det hb,link_det ha]
  obtain ⟨hu,ht⟩ := link_unique hb ha hd he
  refine ⟨hu,T,ht,he,?_⟩
  apply Arr.mul_cancel _ _ (link_tight hb).deg.1
  change X*T.adj*B=Y*B
  rw [h₂,← he,mul_assoc,← mul_assoc T.adj,adj_mul,hd,scalar_one,one_mul,h₁]

lemma through_card (hp : P ≠ 0) (h : (through P H s t u x M).Nonempty) :
    (through P H s t u x M).card = (autos K u 0).card := by
  obtain ⟨⟨B,N⟩,h⟩ := h
  obtain ⟨⟨hb,hn⟩,hx,he⟩ := mem_through.mp h
  symm
  apply card_bij (fun T _ => (T*B,N*T.adj))
  · intro T ht
    refine mem_through.mpr ⟨⟨link_left ht hb,link_right (adj_auto ht) hn⟩,hx.left T,?_⟩
    rw [mul_assoc,← mul_assoc T.adj,adj_mul,(mem_autos.mp ht).1,scalar_one,one_mul,he]
  · intro T _ U _ he'
    exact Arr.mul_cancel T U (link_tight hb).deg.1 (congrArg Prod.fst he')
  intro b h'
  obtain ⟨T,ht,h₁,h₂⟩ := (through_change hp h h').2
  exact ⟨T,ht,Prod.ext h₁ h₂⟩

end DSWBlock

end

end zThrough

section zLineMass

/-! Division by the order of the stabilizer gives each projective kernel
direction weight one. -/

noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical
namespace DSWBlock
open Arr
variable {K : Type} [Field K] [Fintype K] {s t u : ℕ}
variable {P H : K[X]} {B M N : Arr K[X]} {x : Option (AdjoinRoot P)}
variable {E : Type} [AddCommGroup E] [Module ℝ E]

def volume (K : Type) [Field K] [Fintype K] (u : ℕ) := invAut K (u,0)
lemma volume_pos (K : Type) [Field K] [Fintype K] (u : ℕ) : 0 < volume K u :=
  inv_pos.mpr (card_autos_pos K u 0)

lemma line_mass (hp : P ≠ 0) (hm : M ∈ links s t (H*P)) (x : Option (AdjoinRoot P)) (e : E) :
    (∑ u ∈ range (s+P.natDegree+1), volume K u •
      ∑ y ∈ paths P H s t u, if Hits P x y.1 ∧ y.2*y.1=M then e else 0) =
        if Hits P x M then e else 0 := by
  split
  next hx =>
    obtain ⟨u,hu,hy⟩ := through_exists hp hm hx
    rw [sum_eq_single_of_mem u hu]
    · rw [← sum_filter,sum_const]
      change volume K u • (through P H s t u x M).card • e = e
      rw [through_card hp hy,
        ← Nat.cast_smul_eq_nsmul ℝ,volume,invAut,inv_smul_smul₀ (card_autos_pos K _ _).ne']
    intro v _ hv
    obtain ⟨b,hb⟩ := hy
    rw [sum_eq_zero (fun a ha => ite_eq_right (fun h =>
      hv (through_change hp hb (show a ∈ through P H s t v x M from mem_filter.mpr ⟨ha,h⟩)).1)),
      smul_zero]
  next hx =>
    refine sum_eq_zero fun u _ => ?_
    rw [sum_eq_zero,smul_zero]
    intro a _
    apply ite_eq_right
    rintro ⟨h,rfl⟩
    exact hx (h.left _)

omit [Fintype K] [Module ℝ E] in
lemma one_line [Fintype (AdjoinRoot P)] (hp : Irreducible P) (hb : B.det=P) (e : E) :
    (∑ x, if Hits P x B then e else 0) = e := by
  let : Fact (Irreducible P) := ⟨hp⟩
  have h : (B.map (mk P)).det=0 := by rw [det_map,hb,mk_self]
  rw [← sum_filter,sum_const]
  have hc : (univ.filter (fun x => Hits P x B)).card = 1 := by
    unfold Hits
    rw [kernel_card h,ite_eq_right (prime_nonblank hp hb),add_zero]
  rw [hc,one_smul]

omit [Module ℝ E] in
lemma all_lines [Fintype (AdjoinRoot P)] (hp : Irreducible P) (hd : M.det=H*P) (e : E) :
    (∑ x, if Hits P x M then e else 0) =
      e + Fintype.card K^P.natDegree • if (M.map (mk P)).Blank then e else 0 := by
  let : Fact (Irreducible P) := ⟨hp⟩
  have h : (M.map (mk P)).det=0 := by rw [det_map,hd,dswRoot_map_mul,mk_self,mul_zero]
  have hc := (Fintype.card_congr (Plane.residueEquiv hp.ne_zero)).symm
  rw [Fintype.card_coe,CuspWindow.count] at hc
  unfold Hits
  rw [← sum_filter,sum_const,kernel_card h,hc,add_smul,one_smul]
  split <;> simp

end DSWBlock

end

end zLineMass

section zPathMass

/-! The extra term in the product formula occurs exactly on scalar
multiples of the first prime. -/

noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical
namespace DSWBlock
open Arr
variable {K : Type} [Field K] [Fintype K] {s t : ℕ}
variable {P H : K[X]} {M : Arr K[X]}
variable {E : Type} [AddCommGroup E] [Module ℝ E]

lemma path_mass (hp : Irreducible P) (hm : M ∈ links s t (H*P)) (e : E) :
    (∑ u ∈ range (s+P.natDegree+1), volume K u •
      ∑ y ∈ paths P H s t u, if y.2*y.1=M then e else 0) =
        e + Fintype.card K^P.natDegree • if (M.map (mk P)).Blank then e else 0 := by
  let := Plane.fin hp.ne_zero
  rw [← all_lines hp (link_det hm)]
  simp_rw [← line_mass hp.ne_zero hm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [← smul_sum]
  congr 1
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun ⟨B,N⟩ hy => ?_
  change (if N*B=M then e else 0) =
    ∑ x, if Hits P x B ∧ N*B=M then e else 0
  by_cases h : N*B=M
  · simp only [h,and_true,↓reduceIte]
    exact (one_line hp (link_det (mem_product.mp hy).1) e).symm
  simp [h]

lemma path_sum (hp : Irreducible P) (H : K[X]) (s t : ℕ) (f : Arr K[X] → E) :
    (∑ u ∈ range (s+P.natDegree+1), volume K u •
      ∑ B ∈ links s u P, ∑ N ∈ links u t H, f (N*B)) =
    (∑ M ∈ links s t (H*P), f M) + Fintype.card K^P.natDegree •
      ∑ M ∈ links s t (H*P), if (M.map (mk P)).Blank then f M else 0 := by
  rw [smul_sum,← sum_add_distrib]
  refine Eq.trans (b := ∑ M ∈ links s t (H*P), ∑ u ∈ range (s+P.natDegree+1), volume K u •
      ∑ y ∈ paths P H s t u, if y.2*y.1=M then f M else 0) ?_
    (sum_congr rfl fun M hM => path_mass hp hM (f M))
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [← smul_sum]
  congr 1
  conv_rhs => rw [sum_comm]
  rw [paths,sum_product]
  refine sum_congr rfl fun B hb => sum_congr rfl fun N hn => ?_
  simp only [sum_ite_eq,ite_eq_left (link_mul hn hb).1]

end DSWBlock

end

end zPathMass

section zScalarLinks

/-! The scalar part of the Hecke product preserves both the leading frame
and the homogeneous pullback. -/

noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical
namespace DSWBlock
open Arr
variable {K : Type} [Field K] [Fintype K] {s t : ℕ}
variable {P H : K[X]} {M : Arr K[X]} {E : Type} [AddCommGroup E]

lemma scalar_link (hp : P ≠ 0) (s : ℕ) : scalar P ∈ links s s (P*P) := by
  refine Tight.link (n := P.natDegree) ?_ (scalar_det P)
  refine Tight.of_deg ?_ (by rwa [scalar_det,mul_ne_zero_iff,and_self])
    (by rw [scalar_det,natDegree_mul hp hp]; omega)
  exact ⟨.inr (by simp [scalar,add_comm]),slot_zero _ _,slot_zero _ _,.inr (by simp [scalar])⟩

omit [Fintype K] in
lemma face_scalar (hp : P.Monic) (s : ℕ) : face s s (P*P) (scalar P) = 1 := by
  have he : drift s s (P*P)=P.natDegree := by
    unfold drift
    rw [natDegree_mul hp.ne_zero hp.ne_zero]
    omega
  rw [face,he]
  apply Arr.ext <;> simp only [edge,scalar,rim_zero,one_a,one_b,one_c,one_d] <;>
    rw [rim_eq (by omega),hp.leadingCoeff]

lemma scalar_lift (hp : P.Monic) (hm : M ∈ links s t H) :
    scalar P*M ∈ links s t (H*(P*P)) ∧
      face s t (H*(P*P)) (scalar P*M) = face s t H M := by
  rw [scalar_comm]
  exact ⟨(link_mul hm (scalar_link hp.ne_zero s)).1,
    by rw [(link_mul hm (scalar_link hp.ne_zero s)).2,face_scalar hp,mul_one]⟩

lemma blank_zero (hp : P ≠ 0) (hh : ¬P ∣ H) (s t : ℕ) (f : Arr K[X] → E) :
    (∑ M ∈ links s t (H*P), if (M.map (mk P)).Blank then f M else 0) = 0 :=
  sum_eq_zero fun _ hm => ite_eq_right (fun h => hh (blank_dvd hp (link_det hm) h))

lemma blank_sum (hp : P.Monic) (H : K[X]) (s t : ℕ) (f : Arr K[X] → E) :
    (∑ M ∈ links s t (H*(P*P)), if (M.map (mk P)).Blank then f M else 0) =
      ∑ M ∈ links s t H, f (scalar P*M) := by
  rw [← sum_filter]
  symm
  apply sum_bij (fun M _ => scalar P*M)
  · intro M hm
    exact mem_filter.mpr ⟨(scalar_lift hp hm).1,(blank_iff _ _).mpr ⟨M,rfl⟩⟩
  · intro A _ B _ he
    rw [scalar_comm,scalar_comm B] at he
    exact Arr.mul_cancel _ _ (by rw [scalar_det]; exact mul_ne_zero hp.ne_zero hp.ne_zero) he
  · intro M hm
    obtain ⟨hm,h⟩ := mem_filter.mp hm
    obtain ⟨D,rfl⟩ := (blank_iff _ _).mp h
    rw [scalar_comm] at hm
    exact ⟨D,link_div (scalar_link hp.ne_zero s) hm,rfl⟩
  exact fun _ _ => rfl

namespace Plane
variable {R : Type} [CommRing R] {F : Vec R} {π : K[X] →+* R}

omit [Fintype K] in
lemma op_scalar (hp : IsUnit (π P)) (hf : hom F) :
    op π (scalar P) F = F := by
  refine PiLp.ext fun ⟨x,y⟩ => ?_
  simpa [op_eval,scalar] using (show op π (scalar P) F (x,y) = F (x,y) by
    simpa [op_eval,scalar] using hf.scaled hp x y)

end Plane
end DSWBlock

end

end zScalarLinks

section zFamily

/-! A Hecke operator on height-indexed vectors carrying a frame at infinity.
Equivariance is unnecessary since the stabilizers are averaged in each sum. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock.Plane
open Arr
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
variable (π : K[X] →+* R) {s t n : ℕ} {H : K[X]}

abbrev HeckeFamily (K R : Type) := ℕ → Arr K → Vec R

def Clean (F : HeckeFamily K R) : Prop :=
  ∀ s D, Regular (F s D) ∧ total (F s D)=0

def Stops (n : ℕ) (F : HeckeFamily K R) : Prop := ∀ s, n ≤ s → ∀ D, F s D=0

def along (H : K[X]) (F : HeckeFamily K R) (s t : ℕ) (D : Arr K) :=
  ∑ B ∈ links s t H, op π B (F t (face s t H B * D))

def move (H : K[X]) (F : HeckeFamily K R) : HeckeFamily K R := fun s D =>
  ∑ t ∈ range (s+H.natDegree+1), volume K t • along π H F s t D

variable {F : HeckeFamily K R}

omit [Fintype R] in
lemma move_expand (H : K[X]) (F : HeckeFamily K R) (D : Arr K) (h : s+H.natDegree < n) :
    move π H F s D = ∑ t ∈ range n, volume K t • along π H F s t D := by
  apply sum_subset (range_mono h)
  intro t _ ht
  rw [along,sum_eq_zero,smul_zero]
  intro B hb
  exact (ht (mem_range.mpr (Nat.lt_succ_of_le (link_deg hb).2.2.1))).elim

omit [Fintype R] [Fintype K] [Field K] [CommRing R] in
lemma Stops.mono {m : ℕ} (hf : Stops n F) (h : n ≤ m) : Stops m F :=
  fun s hs => hf s (h.trans hs)

omit [Fintype R] in
lemma Stops.move (hf : Stops n F) (H : K[X]) :
    Stops (n+H.natDegree) (move π H F) := by
  intro s hs D
  unfold Plane.move
  refine sum_eq_zero fun t _ => ?_
  rw [along,sum_eq_zero,smul_zero]
  intro B hb
  have := (link_deg hb).2.2.2
  rw [hf t (by omega),map_zero]

omit [Fintype R] in
lemma Stops.truncate (hf : Stops n F) (H : K[X]) (s : ℕ) (D : Arr K) :
    Plane.move π H F s D = ∑ t ∈ range n, volume K t • along π H F s t D := by
  rw [move_expand π H F D (show s+H.natDegree < s+H.natDegree+n+1 by omega)]
  symm
  apply sum_subset (range_mono (by omega))
  intro t _ ht
  rw [along,sum_eq_zero,smul_zero]
  intro B _
  rw [hf t (le_of_not_gt (mt mem_range.mpr ht)),map_zero]

lemma Clean.move (hf : Clean F) (hh : IsUnit (π H)) : Clean (move π H F) := by
  intro s D
  constructor
  · refine Regular.sum fun t _ => ?_
    rw [← Complex.coe_smul]
    refine Regular.smul (Regular.sum fun B _ => ?_) _
    exact (hf _ _).1.op π _
  unfold Plane.move along
  rw [map_sum]
  refine sum_eq_zero fun t _ => ?_
  rw [LinearMap.map_smul_of_tower,map_sum,sum_eq_zero,smul_zero]
  intro B hb
  rw [total_op π (by rwa [link_det hb])]
  exact (hf _ _).2

end DSWBlock.Plane

end

end zFamily
