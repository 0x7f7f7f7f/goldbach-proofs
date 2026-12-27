import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup044FrameArithmetic

section zJet

/-! Coordinates on a length-two local algebra at a rational point. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Transfer
variable {K R : Type} [Field K] [CommRing R]

def jet (σ : K[X] →+* R) (a b : K) := σ (C a) + σ X * σ (C b)
def pack (σ : K[X] →+* R) (z t : K × K) := (jet σ z.1 t.1,jet σ z.2 t.2)

structure Jets (σ : K[X] →+* R) : Prop where
  sq : σ X * σ X = 0
  bij : Function.Bijective (fun z : K × K => jet σ z.1 z.2)

variable {σ : K[X] →+* R}

lemma jet_add (σ : K[X] →+* R) (a b c d : K) :
    jet σ a b + jet σ c d = jet σ (a+c) (b+d) := by
  simp only [jet,map_add]
  ring

lemma jet_const (σ : K[X] →+* R) (a b c : K) :
    σ (C a)*jet σ b c = jet σ (a*b) (a*c) := by
  simp only [jet,map_mul]
  ring

lemma jet_base (σ : K[X] →+* R) (M : Arr K) (z t : K × K) :
    ((M.map C).map σ).act (pack σ z t) = pack σ (M.act z) (M.act t) := by
  simp only [pack,Arr.act,Arr.map,jet_const,jet_add]

lemma represent_sq (hsq : σ X * σ X = 0) (p : K[X]) : σ p = jet σ (eval 0 p) (eval 0 p.divX) := by
  have hs (r : K[X]) : σ r = σ X * σ r.divX + σ (C (eval 0 r)) := by
    have h := congrArg σ (X_mul_divX_add r)
    rwa [map_add,map_mul,coeff_zero_eq_eval_zero,eq_comm] at h
  conv_lhs => rw [hs p,hs p.divX,mul_add,← mul_assoc,hsq,zero_mul,zero_add]
  rw [jet,add_comm]

namespace Jets
variable (J : Jets σ)
include J

lemma jet_mul (a b c d : K) :
    jet σ a b * jet σ c d = jet σ (a*c) (a*d+b*c) := by
  simp only [jet,map_mul,map_add]
  linear_combination σ (C b)*σ (C d)*J.sq

lemma mul_X (b : K) : σ X * jet σ 0 b = 0 := by
  simp only [jet,map_zero,zero_add,← mul_assoc,J.sq,zero_mul]

lemma represent (p : K[X]) : σ p = jet σ (eval 0 p) (eval 0 p.divX) := represent_sq J.sq p

lemma unit (a : K) : IsUnit (jet σ 1 a) :=
  IsUnit.of_mul_eq_one (jet σ 1 (-a)) (by rw [J.jet_mul]; simp [jet])

lemma var_ne : σ X ≠ 0 := by
  intro he
  have hh : jet σ 0 1=jet σ 0 0 := by simp [jet,he]
  exact one_ne_zero (congrArg Prod.snd (J.bij.injective
    (a₁ := ((0,1):K × K)) (a₂ := (0,0)) hh))

lemma each (x : R × R) : ∃ z t : K × K, pack σ z t = x := by
  obtain ⟨⟨a,b⟩,ha⟩ := J.bij.surjective x.1
  obtain ⟨⟨c,d⟩,hc⟩ := J.bij.surjective x.2
  exact ⟨(a,c),(b,d),Prod.ext ha hc⟩

def equiv (J : Jets σ) : ((K × K) × K × K) ≃ R × R :=
  (Equiv.prodProdProdComm _ _ _ _).trans
    (Equiv.prodCongr (Equiv.ofBijective _ J.bij) (Equiv.ofBijective _ J.bij))

lemma equiv_apply (z t : K × K) : J.equiv (z,t) = pack σ z t := rfl

end Jets
end DSWBlock.Transfer

end

end zJet

section zJetAction

/-! Matrix action to first order. A homogeneous value is insensitive to
the component parallel to the zeroth order vector. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Transfer
open Plane
variable {K R : Type} [Field K] [CommRing R] {σ : K[X] →+* R}

namespace Jets
variable (J : Jets σ)
include J

lemma represent' (p : K[X]) : σ p = jet σ (p.coeff 0) (p.coeff 1) := by
  have h := J.represent p
  rwa [← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero,coeff_divX] at h

lemma act (A : Arr K[X]) (z t : K × K) :
    (A.map σ).act (pack σ z t) = pack σ ((layer 0 A).act z)
      ((layer 0 A).act t + (layer 1 A).act z) := by
  simp only [pack,Arr.act,Arr.map,layer,Prod.fst_add,Prod.snd_add,
    J.represent',J.jet_mul,jet_add]
  congr 2 <;> ring

lemma bad (t : K × K) : ¬IsCoprime (pack σ 0 t).1 (pack σ 0 t).2 := by
  rintro ⟨a,b,he⟩
  have hv := congrArg (σ X * ·) he
  change σ X*(a*jet σ 0 t.1+b*jet σ 0 t.2) = σ X*1 at hv
  rw [mul_add,mul_left_comm,mul_left_comm (σ X) b,J.mul_X,J.mul_X,
    mul_zero,mul_zero,zero_add,mul_one] at hv
  exact J.var_ne hv.symm

lemma vanish {F : Vec R} (hf : Regular F) (t : K × K) : F (pack σ 0 t)=0 :=
  hf.vanish _ _ (J.bad _)

lemma op_zero {F : Vec R} (hf : Regular F) (A : Arr K[X]) (t : K × K) :
    op σ A F (pack σ 0 t)=0 := by
  rw [op,pull_eval,J.act]
  have he : (layer 0 A).act 0=0 := by (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [Arr.act]
  rw [he,J.vanish hf]

lemma parallel {F : Vec R} (hf : Regular F) (z t : K × K) (b : K) :
    F (pack σ z (t+b • z))=F (pack σ z t) := by
  have he (x y : K) : jet σ x (y+b*x) = jet σ 1 b * jet σ x y := by
    rw [J.jet_mul,one_mul,one_mul]
  simp only [pack,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,he]
  exact hf.scale.scaled (J.unit b) _ _

end Jets
end DSWBlock.Transfer

end

end zJetAction

section zJetMean

/-! Conditional expectation over the tangent variables. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Transfer
open Plane
variable {K R : Type} [Field K] [CommRing R] [Fintype K] [Fintype R]
  {σ : K[X] →+* R} {F : Vec R}

def old (σ : K[X] →+* R) (F : Vec R) (z : K × K) :=
  (∑ t : K × K, F (pack σ z t))/(Fintype.card K:ℂ)^2

lemma old_bound (σ : K[X] →+* R) (F : Vec R) (z : K × K) : ‖old σ F z‖ ≤ ‖F‖ := by
  rw [old,norm_div,norm_pow,Complex.norm_natCast,div_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _t : K × K, ‖F‖ := sum_le_sum fun _ _ => PiLp.norm_apply_le _ _
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,Nat.cast_mul,sq,mul_comm]

def endpoint (K : Type) [Field K] : K × K := (0,1)

def tangent (σ : K[X] →+* R) (F : Vec R) (M : Arr K) (r : K) :=
  F (pack σ (M.act (endpoint K)) (M.act (r,0))) - old σ F (M.act (endpoint K))

lemma tangent_bound (σ : K[X] →+* R) (F : Vec R) (M : Arr K) (r : K) :
    ‖tangent σ F M r‖ ≤ 2*‖F‖ := by
  rw [tangent,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (PiLp.norm_apply_le _ _) (old_bound _ _ _))

namespace Jets
variable (J : Jets σ)
include J

omit [Fintype R] in
lemma old_zero (hf : Regular F) : old σ F 0 = 0 := by
  simp [old,J.vanish hf]

lemma old_total (ht : total F=0) : ∑ z, old σ F z=0 := by
  have he := J.equiv.sum_comp (fun w => F w)
  rw [Fintype.sum_prod_type,← Plane.total_def F,ht] at he
  simp only [old,← sum_div,equiv_apply] at he ⊢
  rw [he,zero_div]

omit [Fintype K] [Fintype R] in
lemma along_basis (hf : Regular F) (M : Arr K) (r b : K) :
    F (pack σ (M.act (endpoint K)) (M.act (r,b))) =
      F (pack σ (M.act (endpoint K)) (M.act (r,0))) := by
  rw [show M.act (r,b) = M.act (r,0)+b • M.act (endpoint K) by
    (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [Arr.act,endpoint] <;> ring]
  exact J.parallel hf _ _ _

omit [Fintype R] in
lemma tangent_total (hf : Regular F) {M : Arr K} (hm : M.det ≠ 0) :
    (∑ r, tangent σ F M r)=0 := by
  have ht := (M.perm hm.isUnit).sum_comp (fun t => F (pack σ (M.act (endpoint K)) t))
  conv_lhs at ht => rw [Fintype.sum_prod_type]
  simp only [Arr.perm,Equiv.coe_fn_mk,J.along_basis hf,sum_const,card_univ,
    nsmul_eq_mul,← mul_sum] at ht
  simp only [tangent,old,← ht,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  have hq := q_nonzero K
  field_simp
  ring

end Jets
end DSWBlock.Transfer

end

end zJetMean

section zPointBasis

/-! Bases with prescribed nonzero second column and determinant one.
Only interchange of the two degree bounds is needed. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Transfer
variable {K : Type} [Field K] {u v i j : ℕ} {z : K × K}

def finiteChart (hv : v ≤ u) (a b : K) (hb : b ≠ 0) : Change K u v u v where
  fwd := ⟨b⁻¹,a,0,b⟩
  inv := ⟨b,-a,0,b⁻¹⟩
  left := by (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [hb]; ring
  right := by (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [hb]; ring
  forward := by constructor <;> apply shape_constant <;> simp [hv]
  backward := by constructor <;> apply shape_constant <;> simp [hv]
  deg := rfl

def infinityChart (u v : ℕ) (a : K) (ha : a ≠ 0) : Change K u v v u where
  fwd := ⟨0,a,-a⁻¹,0⟩
  inv := ⟨0,-a,a⁻¹,0⟩
  left := by (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [ha]
  right := by (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [ha]
  forward := by constructor <;> apply shape_constant <;> simp
  backward := by constructor <;> apply shape_constant <;> simp
  deg := by omega

structure AtPoint (U : Change K u v i j) (z : K × K) : Prop where
  det : U.fwd.det = 1
  hit : U.fwd.act (endpoint K) = z
  fst : i ≤ u
  snd : j ≤ u

lemma point_basis (hv : v ≤ u) (hz : z ≠ 0) :
    ∃ i j, ∃ U : Change K u v i j, AtPoint U z := by
  by_cases h : z.2=0
  · have ha : z.1 ≠ 0 := fun he => hz (Prod.ext he h)
    refine ⟨v,u,infinityChart u v z.1 ha,?_,?_,hv,le_rfl⟩
    · simp [infinityChart,Arr.det,ha]
    (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [infinityChart,Arr.act,endpoint,h]
  refine ⟨u,v,finiteChart hv z.1 z.2 h,?_,?_,le_rfl,hv⟩
  · simp [finiteChart,Arr.det,h]
  simp [finiteChart,Arr.act,endpoint]

lemma AtPoint.invdet {U : Change K u v i j} (hU : AtPoint U z) : U.inv.det=1 := by
  simpa only [hU.det,mul_one] using U.det_left

lemma AtPoint.invhit {U : Change K u v i j} (hU : AtPoint U z) :
    U.inv.act z = endpoint K := by
  rw [← hU.hit,← Arr.act_mul,U.left,Arr.act_one]

lemma AtPoint.test {U : Change K u v i j} (hU : AtPoint U z) (w : K × K) :
    U.fwd.act w=z ↔ w=endpoint K := by
  constructor
  · intro he
    rw [← hU.invhit,← he,← Arr.act_mul,U.left,Arr.act_one]
  exact fun he => he ▸ hU.hit

end DSWBlock.Transfer

end

end zPointBasis

section zOldFibre

/-! Each nonzero residue vector occurs with the same multiplicity as the
image of a fixed vector at any prescribed nonzero determinant. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Transfer
open Plane
variable {K R : Type} [Field K] [CommRing R] [Fintype K] [Fintype R]
  {σ : K[X] →+* R} {F : Vec R}

def multiplicity (h : K) (z w : K × K) :=
  ∑ M : Arr K, if M.det=h ∧ M.act z=w then (1:ℂ) else 0

lemma same_multiplicity (h : K) (z : K × K) {w : K × K} (hw : w ≠ 0) :
    multiplicity h z (endpoint K) = multiplicity h z w := by
  obtain ⟨i,j,U,hU⟩ := point_basis (le_refl 0) hw
  refine Fintype.sum_equiv (leftEquiv U.fwd U.inv U.left U.right) _ _ fun M => ?_
  simp only [leftEquiv,Equiv.coe_fn_mk,Arr.det_mul,hU.det,one_mul,Arr.act_mul,hU.test]

def oldWeight (σ : K[X] →+* R) (F : Vec R) (h : K) (z : K × K) (M : Arr K) :=
  if M.det=h then old σ F (M.act z) else 0

lemma old_ground (J : Jets σ) (hf : Regular F) (ht : total F=0) (h : K) (z : K × K) :
    Ground h (oldWeight σ F h z) := by
  refine ⟨fun M he => by simp [oldWeight,he],?_⟩
  calc
    _ = ∑ w, multiplicity h z w * old σ F w := by
      simp only [multiplicity,sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun M _ => ?_
      rw [sum_eq_single_of_mem (M.act z) (mem_univ _)]
      · simp [oldWeight]
      intro w _ hw
      simp [Ne.symm hw]
    _ = ∑ w, multiplicity h z (endpoint K) * old σ F w := by
      refine sum_congr rfl fun w _ => ?_
      by_cases hw : w=0
      · rw [hw,J.old_zero hf,mul_zero,mul_zero]
      rw [same_multiplicity h z hw]
    _ = 0 := by rw [← mul_sum,J.old_total ht,mul_zero]

lemma old_size (σ : K[X] →+* R) (F : Vec R) (h : K) (z : K × K) :
    size (oldWeight σ F h z) ≤ (Fintype.card (Arr K):ℝ)*‖F‖ := by
  apply size_le
  intro M
  unfold oldWeight
  split
  · exact old_bound _ _ _
  rw [norm_zero]
  exact norm_nonneg _

lemma old_sum {ψ : K → ℂ} (Q : Quad K) (ho : Odd (Fintype.card K)) (hψ : Good ψ)
    (J : Jets σ) (hf : Regular F) (ht : total F=0) {H : K[X]} (hh : eval 0 H ≠ 0)
    {u v : ℕ} (hv : v ≤ u) (s : ℕ) (D : Arr K) (z : K × K) :
    ‖∑ M ∈ framed u v s 0 H D, old σ F ((layer 0 M).act z)‖ ≤
      cost Q (u+1) H * (Fintype.card K:ℝ)^(u+1) * ((Fintype.card (Arr K):ℝ)*‖F‖) := by
  have he (M) (hM : M ∈ framed u v s 0 H D) :
      old σ F ((layer 0 M).act z) = oldWeight σ F (eval 0 H) z (layer 0 M) := by
    rw [oldWeight,ite_eq_left (layer_det H M (frame_spec.mp hM).1)]
  rw [sum_congr rfl he]
  refine (any_bound Q ho hψ hh (old_ground J hf ht _ z) (Nat.le_succ u)
    (hv.trans (Nat.le_succ u)) s 0 D).trans ?_
  exact mul_le_mul_of_nonneg_left (old_size _ _ _ _)
    (mul_nonneg (cost_nonneg _ _ _) (by positivity))

end DSWBlock.Transfer

end

end zOldFibre

section zJetExchange

/-! After the lattice exchange the tangent variable is a function of
the constant matrix. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Transfer
open Plane
variable {K R : Type} [Field K] [CommRing R] {σ : K[X] →+* R}
  {u v i j s t k l : ℕ} {z w : K × K} {U : Change K u v i j} {V : Change K s t k l}
  {A B : Arr K[X]}

lemma endpoint_iff (A : Arr K[X]) :
    (layer 0 A).act (endpoint K)=endpoint K ↔ hits A := by
  simp [hits,Arr.act,endpoint]

lemma Exchange.tangent_hit (he : Exchange A B) (hd : (layer 0 A).d=1)
    (J : Jets σ) (p : K × K) :
    ∃ b : K, (A.map σ).act (pack σ (endpoint K) p) =
      pack σ (endpoint K) ((layer 0 B).b+(layer 0 B).a*p.1,b) := by
  rw [J.act,(endpoint_iff A).mpr ⟨he.low_b,hd⟩]
  let t := (layer 0 A).act p + (layer 1 A).act (endpoint K)
  have ht : t.1=(layer 0 B).b+(layer 0 B).a*p.1 := by
    simp [t,layer,Arr.act,he.a,he.b,endpoint,add_comm]
  exact ⟨t.2,congrArg (pack σ (endpoint K)) (Prod.ext ht rfl)⟩

lemma AtPoint.hits (hU : AtPoint U z) (hV : AtPoint V w) (A : Arr K[X]) :
    (layer 0 (V.transform U A)).act z = w ↔ hits A := by
  rw [V.layer_transform U,Change.constMap,Arr.act_mul,Arr.act_mul,hU.invhit,
    hV.test,endpoint_iff]

lemma AtPoint.act (hU : AtPoint U z) (V : Change K s t k l)
    (σ : K[X] →+* R) (p : K × K) (A : Arr K[X]) :
    ((V.transform U A).map σ).act (pack σ z p) =
      ((V.fwd.map C).map σ).act ((A.map σ).act
        (pack σ (endpoint K) (U.inv.act p))) := by
  rw [Change.transform,Arr.map_mul,Arr.map_mul,Arr.act_mul,Arr.act_mul,
    jet_base,hU.invhit]

variable [Fintype K] {F : Vec R}

lemma AtPoint.new_value (hU : AtPoint U z) (hV : AtPoint V w)
    (J : Jets σ) (hf : Regular F) (p : K × K) (he : Exchange A B) (hd : (layer 0 A).d=1) :
    op σ (V.transform U A) F (pack σ z p) - old σ F w =
      tangent σ F V.fwd ((layer 0 B).b+(layer 0 B).a*(U.inv.act p).1) := by
  obtain ⟨b,hb⟩ := he.tangent_hit hd J (U.inv.act p)
  rw [op,pull_eval,hU.act V,hb,jet_base,J.along_basis hf,tangent,hV.hit]

end DSWBlock.Transfer

end

end zJetExchange

section zNewFibre

/-! A single nonzero residue vector in the new part of the estimate
at a repeated linear factor. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Transfer
open Plane
variable {K R : Type} [Field K] [CommRing R] [Fintype K] {σ : K[X] →+* R}
  {u v i j s k l : ℕ} {z w : K × K} {U : Change K s 0 i j} {V : Change K u v k l}
  {F : Vec R} {ψ : K → ℂ} {H : K[X]}

def newAt (σ : K[X] →+* R) (F : Vec R) (z p w : K × K) (M : Arr K[X]) :=
  if (layer 0 M).act z=w then op σ M F (pack σ z p) - old σ F w else 0

lemma AtPoint.new_sum (hU : AtPoint U z) (hV : AtPoint V w) (J : Jets σ)
    (hf : Regular F) (p : K × K) (D : Arr K) (H : K[X]) :
    (∑ M ∈ framed u v s 0 H D, newAt σ F z p w M) =
      ∑ B ∈ framed k (l+1) i (j+1) H (V.rev.leading U.rev D),
        along (tangent σ F V.fwd) (eval 0 H) (U.inv.act p).1 (layer 0 B) := by
  have he : V.rev.scalar U.rev = 1 := by
    change V.inv.det * U.fwd.det = 1
    rw [hV.invdet,hU.det,mul_one]
  rw [V.rev.sum_transform U.rev,he,map_one,one_mul]
  have hc (A : Arr K[X]) : newAt σ F z p w (V.rev.rev.transform U.rev.rev A) =
      if Transfer.hits A then op σ (V.transform U A) F (pack σ z p) - old σ F w else 0 := by
    change newAt σ F z p w (V.transform U A) = _
    simp only [newAt,hU.hits hV]
  simp_rw [hc]
  exact exchange_sum _ _ _ _ _ _ _ _ _ fun _ _ h hd => hU.new_value hV J hf p h hd

variable [Fintype R]

theorem new_bound (Q : Quad K) (ho : Odd (Fintype.card K)) (hψ : Good ψ)
    (J : Jets σ) (hf : Regular F) (hh : eval 0 H ≠ 0)
    (hv : v ≤ u) (s : ℕ) (D : Arr K) (hz : z ≠ 0) (p : K × K) (hw : w ≠ 0) :
    ‖∑ M ∈ framed u v s 0 H D, newAt σ F z p w M‖ ≤
      cost Q (u+1) H * (Fintype.card K:ℝ)^(u+1) * ((Fintype.card (Arr K):ℝ)*(2*‖F‖)) := by
  obtain ⟨i,j,U,hU⟩ := point_basis (Nat.zero_le s) hz
  obtain ⟨k,l,V,hV⟩ := point_basis hv hw
  rw [hU.new_sum hV J hf]
  have ht := along_ground (J.tangent_total hf V.det_ne) (eval 0 H) (U.inv.act p).1
  refine (any_bound Q ho hψ hh ht (hV.fst.trans (Nat.le_succ u))
    (Nat.succ_le_succ hV.snd) _ _ _).trans ?_
  exact mul_le_mul_of_nonneg_left (along_size (by positivity) (tangent_bound σ F V.fwd) _ _)
    (mul_nonneg (cost_nonneg _ _ _) (by positivity))

end DSWBlock.Transfer

end

end zNewFibre

section zJetPointwise

/-! Combining the old and new contributions, pointwise in a primitive
input vector. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Transfer
open Plane
variable {K R : Type} [Field K] [CommRing R] [Fintype K] [Fintype R]
  {σ : K[X] →+* R} {F : Vec R} {u v : ℕ} {ψ : K → ℂ} {H : K[X]} {z : K × K}

omit [Fintype K] in
lemma act_nz {M : Arr K} (hm : M.det ≠ 0) (hz : z ≠ 0) : M.act z ≠ 0 := by
  intro h
  apply hz
  apply (M.perm hm.isUnit).injective
  change M.act z=M.act 0
  rw [h]
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [Arr.act]

omit [Fintype R] in
lemma new_zero (hh : eval 0 H ≠ 0) (hz : z ≠ 0) (σ : K[X] →+* R) (F : Vec R)
    (p : K × K) (u v s : ℕ) (D : Arr K) :
    (∑ M ∈ framed u v s 0 H D, newAt σ F z p 0 M) = 0 := by
  refine sum_eq_zero fun M hM => ?_
  have hn : (layer 0 M).det ≠ 0 := by rw [layer_det H M (frame_spec.mp hM).1]; exact hh
  exact ite_eq_right (act_nz hn hz)

omit [Fintype R] in
lemma split_hecke (σ : K[X] →+* R) (F : Vec R) (z p : K × K)
    (u v s : ℕ) (H : K[X]) (D : Arr K) :
    hecke σ u v s 0 H D F (pack σ z p) =
      (∑ M ∈ framed u v s 0 H D, old σ F ((layer 0 M).act z)) +
      ∑ w, ∑ M ∈ framed u v s 0 H D, newAt σ F z p w M := by
  rw [hecke,eval_sum]
  conv_rhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun M _ => ?_
  rw [sum_eq_single_of_mem ((layer 0 M).act z) (mem_univ _)]
  · simp [newAt]
  intro w _ hw
  exact ite_eq_right (Ne.symm hw)

def pointCost (K : Type) [Field K] [Fintype K] :=
  (Fintype.card (Arr K):ℝ)*(Fintype.card K:ℝ)*(1+2*(Fintype.card K:ℝ)^2)

theorem jet_point (Q : Quad K) (ho : Odd (Fintype.card K)) (hψ : Good ψ)
    (J : Jets σ) (hf : Regular F) (ht : total F=0) (hh : eval 0 H ≠ 0)
    (hv : v ≤ u) (s : ℕ) (D : Arr K) (x : R × R) :
    ‖hecke σ u v s 0 H D F x‖ ≤
      cost Q (u+1) H * pointCost K * (Fintype.card K:ℝ)^u * ‖F‖ := by
  obtain ⟨z,p,rfl⟩ := J.each x
  have hc := cost_nonneg Q (u+1) H
  by_cases hz : z=0
  · subst z
    rw [hecke,eval_sum,sum_eq_zero (fun A _ => J.op_zero hf A p),norm_zero]
    unfold pointCost
    positivity
  rw [split_hecke]
  let T := cost Q (u+1) H * (Fintype.card K:ℝ)^(u+1) * ((Fintype.card (Arr K):ℝ)*(2*‖F‖))
  have he (w : K × K) : ‖∑ M ∈ framed u v s 0 H D, newAt σ F z p w M‖ ≤ T := by
    by_cases hw : w=0
    · rw [hw,new_zero hh hz,norm_zero]
      unfold T
      positivity
    exact new_bound Q ho hψ J hf hh hv s D hz p hw
  refine ((norm_add_le _ _).trans (add_le_add (old_sum Q ho hψ J hf ht hh hv s D z)
    ((norm_sum_le _ _).trans (sum_le_sum (fun w _ => he w))))).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,Nat.cast_mul]
  unfold T pointCost
  apply le_of_eq
  ring

end DSWBlock.Transfer

end

end zJetPointwise

section zJetNorm

/-! The finite-place norm bound for any realization of the dual numbers,
with the degree of the determinant unrestricted. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Transfer
open Plane
variable {K R : Type} [Field K] [CommRing R] [Fintype K] [Fintype R]
  {σ : K[X] →+* R} {F : Vec R} {ψ : K → ℂ} {H : K[X]}

omit [CommRing R] in
lemma plane_norm {B : ℝ} (hb : 0 ≤ B) (h : ∀ x, ‖F x‖ ≤ B) :
    ‖F‖ ≤ (Fintype.card R:ℝ) * B := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ _x : R × R, B^2 := sum_le_sum fun x _ =>
      pow_le_pow_left₀ (norm_nonneg _) (h x) _
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,Nat.cast_mul]
      ring

lemma Jets.card (J : Jets σ) : Fintype.card R=Fintype.card K ^ 2 := by
  rw [← Fintype.card_congr (Equiv.ofBijective _ J.bij),Fintype.card_prod,pow_two]

def planeCost (K : Type) [Field K] [Fintype K] :=
  (Fintype.card K:ℝ)^2 * pointCost K

lemma plane_cost_nonneg (K : Type) [Field K] [Fintype K] : 0 ≤ planeCost K := by
  unfold planeCost pointCost
  positivity

theorem jet_norm (Q : Quad K) (ho : Odd (Fintype.card K)) (hψ : Good ψ)
    (J : Jets σ) (hh : eval 0 H ≠ 0) (s : ℕ) :
    LocalCap σ s 0 H (cost Q (H.natDegree+s+1) H * planeCost K) := by
  intro u v hv D F hf ht
  have hc := cost_nonneg Q (H.natDegree+s+1) H
  have hp := plane_cost_nonneg K
  by_cases he : Valid u v s H D
  · have hd : u+1 ≤ H.natDegree+s+1 := by
      have h := (he.bound.nonzero he.full).2
      omega
    have hc' := cost_nonneg Q (u+1) H
    have hx : 0 ≤ pointCost K := by unfold pointCost; positivity
    refine (plane_norm (by positivity) (jet_point Q ho hψ J hf ht hh hv s D)).trans ?_
    rw [J.card,Nat.cast_pow]
    calc
      _ = cost Q (u+1) H * planeCost K * (Fintype.card K:ℝ)^u * ‖F‖ := by
        unfold planeCost
        ring
      _ ≤ _ := by gcongr; exact cost_mono Q H hd
  rw [hecke,eq_empty_of_forall_notMem (s := framed u v s 0 H D)
    (fun _ hh => he (frame_valid hh)),sum_empty,norm_zero]
  positivity

end DSWBlock.Transfer

end

end zJetNorm
