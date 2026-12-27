import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup047WideQuadratic
import Conjectures.Goldbach.Bsd386Hasse
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup035Raw
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup014ChargeWindow

section zSignStar

/-! Invariance of the star average of the quadratic character. -/

noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K : Type} [Field K] [Fintype K] {Q : K[X]} (hQ : Q.Monic)

def signedStar := starOp (mk Q) (tipLift hQ (qSign K))

lemma sign_fix (hr : Q.natDegree = 3) :
    P (mk Q) 1 (tipLift hQ (qSign K)) = tipLift hQ (qSign K) := by
  apply P_fix
  intro v hv
  have he := tip_short hQ (r := 2) hr (V_subset (by decide : 1 ≤ 2) hv)
  refine PiLp.ext fun ⟨x,y⟩ => ?_
  rw [T_eval,tipLift,aff_def,aff_def]
  by_cases hy : IsUnit y
  · rw [add_mul,mul_assoc _ y,Ring.mul_inverse_cancel _ hy,mul_one,map_add,he,add_zero]
  rw [ite_eq_right hy,ite_eq_right hy]

lemma sign_inv : invariant (mk Q) (tipLift hQ (qSign K)) := by
  intro u
  rw [D_sign,Units.val_mul,qSign_mul,← sq,qSign_sq u.ne_zero,one_smul]

lemma star_hom : hom (signedStar hQ) :=
  (starOp_regular (mk Q) (tipLift_reg hQ _)).scale

lemma star_fix (hr : Q.natDegree = 3) : P (mk Q) 1 (signedStar hQ) = signedStar hQ :=
  P_starOp (mk Q) (sign_fix hQ hr)

lemma star_shift (hr : Q.natDegree = 3) (c : K) (x y : AdjoinRoot Q) :
    signedStar hQ (x+of Q c*y,y) = signedStar hQ (x,y) := by
  have hv : C c ∈ V K 1 := mem_iff.mpr (.inr (by rw [natDegree_C]; decide))
  rw [← mk_C,← T_eval,← star_fix hQ hr,TP_fix _ hv]

lemma star_translate (hr : Q.natDegree = 3) (c : K) (x : AdjoinRoot Q) :
    signedStar hQ (x+of Q c,1) = signedStar hQ (x,1) := by
  simpa only [mul_one] using star_shift hQ hr c x 1

lemma star_D (u : Kˣ) : D (mk Q) u (signedStar hQ) = qSign K u • signedStar hQ := by
  rw [signedStar,starOp_def,map_add,D_sign,map_smul,← PD,DW _ _ (tipLift_reg hQ _).scale,
    D_sign,map_smul,map_smul,Units.val_inv_eq_inv_val,qSign_inv,smul_add,smul_comm]

lemma star_scale {c : K} (hc : c ≠ 0) (t : AdjoinRoot Q) :
    signedStar hQ (of Q c*t,1) = qSign K c * signedStar hQ (t,1) := by
  have h := congrArg (fun F : Vec (AdjoinRoot Q) => F (t,1)) (star_D hQ (Units.mk0 c hc))
  exact h

variable [Fintype (AdjoinRoot Q)]

lemma star_W (hr : Q.natDegree = 3) : W (signedStar hQ) = signedStar hQ :=
  W_of_PW (mk Q) (star_fix hQ hr) (PW_starOp (mk Q) (tipLift_reg hQ _).scale
    (sign_fix hQ hr) (sign_inv hQ))

lemma star_swap (hr : Q.natDegree = 3) (x y : AdjoinRoot Q) :
    signedStar hQ (-y,x) = signedStar hQ (x,y) := by rw [← W_eval,star_W hQ hr]

lemma star_j (hr : Q.natDegree = 3) {t : AdjoinRoot Q} (ht : IsUnit t) :
    signedStar hQ (negInv t,1) = signedStar hQ (t,1) := by
  have hs := star_swap hQ hr t 1
  rwa [(star_hom hQ).unit_point _ ht,neg_one_mul] at hs

end DSWBlock.Plane

end

end zSignStar

section zTraceValue

/-! The star average at a linear unit gives the cubic trace. -/

noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K : Type} [Field K] [Fintype K] {Q : K[X]} (hQ : Q.Monic) {u : K}

def cubicTrace (Q : K[X]) : ℝ := ∑ t : K, (quadraticChar K (Q.eval t) : ℝ)

lemma trace_complex (Q : K[X]) :
    (cubicTrace Q:ℂ) = ∑ t : K, qSign K (Q.eval t) := by
  simp only [cubicTrace,qSign,Complex.ofReal_sum,Complex.ofReal_intCast]

lemma star_value (t : AdjoinRoot Q) :
    signedStar hQ (t,1) = qSign K (tip hQ t) + ∑ u : K,
      if IsUnit (t-of Q u) then qSign K (tip hQ (negInv (t-of Q u))) else 0 := by
  rw [signedStar,starOp_def,P_one,smul_inv_smul₀ (q_ne K),PiLp.add_apply,tipLift_one,eval_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.neg K) _ _ fun a => ?_
  simp only [T_eval,mk_C,mul_one,W_eval,tipLift,aff_def,neg_one_mul,Equiv.neg_apply,
    map_neg,sub_neg_eq_add,negInv]

include hQ in
omit [Fintype K] in
lemma negInv_line (hr : Q.natDegree = 3) (hu : Q.eval u ≠ 0) :
    negInv (line Q u) = of Q (Q.eval u)⁻¹ * secant Q u := by
  have h := (line_unit hQ hr).mpr hu
  apply h.mul_left_cancel
  rw [negInv,mul_neg,Ring.mul_inverse_cancel _ h,mul_left_comm,line_sec hQ hr u,
    mul_neg,← map_mul,inv_mul_cancel₀ hu,map_one]

lemma star_origin (hr : Q.natDegree = 3) :
    signedStar hQ (root Q,1) = (cubicTrace Q:ℂ) := by
  rw [star_value,tip_root hQ hr,qSign_zero,zero_add,trace_complex]
  apply sum_congr rfl
  intro a _
  change (if IsUnit (line Q a) then qSign K (tip hQ (negInv (line Q a))) else 0) = _
  by_cases h : Q.eval a = 0
  · rw [ite_eq_right (mt (line_unit hQ hr).mp (not_ne_iff.mpr h)),h,qSign_zero]
  rw [ite_eq_left ((line_unit hQ hr).mpr h),negInv_line hQ hr h,tip_scale,tip_sec hQ hr,
    mul_one,qSign_inv]

lemma qSign_norm (t : K) : ‖qSign K t‖ ≤ 1 := by
  by_cases ht : t = 0
  · simp [ht]
  have h : ‖qSign K t‖^2 = 1 := by rw [← norm_pow,qSign_sq ht,norm_one]
  nlinarith

lemma star_abs (t : AdjoinRoot Q) : ‖signedStar hQ (t,1)‖ ≤ 1+(Fintype.card K:ℝ) := by
  rw [star_value]
  refine (norm_add_le _ _).trans (add_le_add (qSign_norm _) ?_)
  apply (norm_sum_le _ _).trans
  have he : (Fintype.card K:ℝ) = ∑ _ : K, (1:ℝ) := by simp
  conv_rhs => rw [he]
  refine sum_le_sum fun a _ => ?_
  split
  · exact qSign_norm _
  simp

variable [Fintype (AdjoinRoot Q)]

lemma star_sec (hr : Q.natDegree = 3) (hu : Q.eval u ≠ 0) :
    signedStar hQ (secant Q u,1) = qSign K (Q.eval u) * cubicTrace Q := by
  have he : secant Q u = of Q (Q.eval u) * negInv (line Q u) := by
    rw [negInv_line hQ hr hu,← mul_assoc,← map_mul,mul_inv_cancel₀ hu,map_one,one_mul]
  rw [he,star_scale hQ hu,star_j hQ hr ((line_unit hQ hr).mpr hu),
    line,sub_eq_add_neg,← map_neg,star_translate hQ hr,star_origin hQ hr]

end DSWBlock.Plane

end

end zTraceValue

section zSimpleRoot

/-! A simple root contributes zero by a fractional linear change of variables. -/

noncomputable section
open Polynomial Finset AdjoinRoot
open scoped Classical
namespace DSWBlock.Plane
variable {K : Type} [Field K] {Q : K[X]} (hQ : Q.Monic) {u : K}

lemma slope_eq (Q : K[X]) (u : K) :
    slope Q u = 3*u^2 + 2*Q.coeff 2*u + Q.coeff 1 := by
  simp [slope,secPoly]
  ring

lemma sec_split (Q : K[X]) (u : K) :
    secPoly Q u = (X-C u)*(X+C (2*u+Q.coeff 2)) + C (slope Q u) := by
  rw [slope_eq,secPoly]
  simp only [map_add,map_mul,map_pow,map_ofNat]
  ring

include hQ in
lemma sec_sq (hr : Q.natDegree = 3) (hu : Q.eval u = 0) :
    secant Q u ^ 2 = of Q (slope Q u) * secant Q u := by
  have he := congrArg (mk Q) (sec_split Q u)
  rw [map_add,map_mul,map_sub,map_add,mk_X,mk_C,mk_C,mk_C] at he
  change secant Q u = line Q u * _ + _ at he
  rw [sq]
  conv_lhs => lhs; rw [he]
  rw [add_mul,mul_right_comm (line Q u),line_sec hQ hr,hu,map_zero,neg_zero,zero_mul,zero_add]

lemma shear_identity {t : AdjoinRoot Q} {a b δ : K}
    (ht : t^2 = of Q δ*t) (he : a*b*δ = a-1) :
    of Q a*t*(-1 + of Q b*t) = -t := by
  have hh : of Q a * of Q b * of Q δ = of Q a - 1 := by
    rw [← map_mul,← map_mul,he,map_sub,map_one]
  linear_combination of Q a*of Q b*ht + t*hh

lemma shear_unit {t : AdjoinRoot Q} {a b : K}
    (he : of Q a*t*(-1 + of Q b*t) = -t) : IsUnit (-1 + of Q b*t) := by
  apply isUnit_iff_exists_inv.mpr
  exact ⟨-of Q b * (of Q a*t)-1,by linear_combination -of Q b*he⟩

variable [Fintype K] [Fintype (AdjoinRoot Q)]

lemma star_simple (hr : Q.natDegree = 3) (ho : Odd (Fintype.card K)) (hu : Q.eval u = 0)
    (hs : slope Q u ≠ 0) : signedStar hQ (secant Q u,1) = 0 := by
  obtain ⟨a,ha⟩ := quadraticChar_exists_neg_one' (char_ne_two ho)
  let b := ((a:K)-1)/((a:K)*slope Q u)
  have hab : (a:K)*b*slope Q u = (a:K)-1 := by
    rw [mul_right_comm]
    exact mul_div_cancel₀ _ (mul_ne_zero a.ne_zero hs)
  let t := secant Q u
  let Y := -1 + of Q b*t
  have he : of Q a*t*Y = -t := shear_identity (sec_sq hQ hr hu) hab
  have hy : IsUnit Y := shear_unit he
  have hh : signedStar hQ (t,1) = -signedStar hQ (t,1) := by
    calc
      _ = signedStar hQ (-1,t) := (star_swap hQ hr t 1).symm
      _ = signedStar hQ (Y,t) := (star_shift hQ hr b (-1) t).symm
      _ = signedStar hQ (-t,Y) := (star_swap hQ hr _ _).symm
      _ = signedStar hQ (of Q a*t,1) := by
        rw [(star_hom hQ).unit_point _ hy,← he,mul_assoc _ Y,Ring.mul_inverse_cancel _ hy,mul_one]
      _ = _ := by rw [star_scale hQ a.ne_zero,qSign,ha,Int.cast_neg,Int.cast_one,neg_one_mul]
  change signedStar hQ (t,1) = (0:ℂ)
  linear_combination (1/2:ℂ)*hh

end DSWBlock.Plane

end

end zSimpleRoot

section zSecSum

/-! Coordinates adapted to constant translations and monic quadratic residues. -/

noncomputable section
open Polynomial Finset AdjoinRoot
open scoped Classical
namespace DSWBlock.Plane
variable {K : Type} [Field K] [Fintype K] {Q : K[X]} (hQ : Q.Monic)

def quadRep (Q : K[X]) (e b a : K) := of Q e * root Q ^ 2 + lin Q a b

lemma tip_rep (hr : Q.natDegree = 3) (e b a : K) :
    tip hQ (quadRep Q e b a) = e := by
  rw [quadRep,map_add,tip_scale,tip_root_sq hQ hr,tip_lin hQ hr,mul_one,add_zero]

include hQ in
lemma quadRep_inj (hr : Q.natDegree = 3) :
    Function.Injective (fun z : K × K × K => quadRep Q z.1 z.2.1 z.2.2) := by
  rintro ⟨e,b,a⟩ ⟨f,d,c⟩ he
  change quadRep Q e b a = quadRep Q f d c at he
  have h : e = f := by rw [← tip_rep hQ hr e b a,he,tip_rep hQ hr]
  subst f
  have h1 := lin_inj hQ hr (add_left_cancel he)
  exact Prod.ext rfl (Prod.ext h1.2 h1.1)

omit [Fintype K] in
lemma rep_sec (Q : K[X]) (e u a : K) :
    quadRep Q e (e*(u+Q.coeff 2)) a = of Q e * secant Q u +
      of Q (a - e*(u^2 + Q.coeff 2*u + Q.coeff 1)) := by
  rw [quadRep,lin,sec_expr,map_sub,map_mul,map_mul]
  ring

variable [Fintype (AdjoinRoot Q)]

include hQ in
lemma sum_quadRep {E : Type} [AddCommMonoid E] (hr : Q.natDegree = 3)
    (f : AdjoinRoot Q → E) :
    (∑ t, f t) = ∑ e : K, ∑ b : K, ∑ a : K, f (quadRep Q e b a) := by
  let m := fun z : K × K × K => quadRep Q z.1 z.2.1 z.2.2
  have hc : Fintype.card (K × K × K) = Fintype.card (AdjoinRoot Q) := by
    rw [Fintype.card_prod,Fintype.card_prod,residue_card hQ.ne_zero,hr]
    ring
  let E' := Equiv.ofBijective m ((Fintype.bijective_iff_injective_and_card m).mpr
    ⟨quadRep_inj hQ hr,hc⟩)
  rw [← E'.sum_comp f,Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rfl

lemma sum_sec {E : Type} [AddCommMonoid E] (hr : Q.natDegree = 3) (f : AdjoinRoot Q → E)
    (h0 : ∀ t, tip hQ t = 0 → f t = 0)
    (hf : ∀ (e : Kˣ) a t, f (of Q e*t + of Q a) = f t) :
    (∑ t, f t) = Fintype.card Kˣ • (Fintype.card K • ∑ u : K, f (secant Q u)) := by
  rw [sum_quadRep hQ hr,← units_sum_field (fun e => ∑ b, ∑ a, f (quadRep Q e b a))]
  have hh : ∀ b a, f (quadRep Q 0 b a) = 0 :=
    fun b a => h0 _ (tip_rep hQ hr _ _ _)
  simp only [hh,sum_const_zero,add_zero]
  rw [← card_univ,← sum_const]
  refine sum_congr rfl fun e _ => ?_
  let l := (Equiv.addRight (Q.coeff 2)).trans (Equiv.mulLeft₀ (e:K) e.ne_zero)
  rw [← l.sum_comp (fun b => ∑ a, f (quadRep Q e b a))]
  simp only [l,Equiv.trans_apply,Equiv.coe_addRight,Equiv.mulLeft₀_apply,
    rep_sec,hf,sum_const,card_univ,← Finset.smul_sum]

end DSWBlock.Plane

end

end zSecSum

section zSignForm

/-! The signed quadratic form as a sum over the parameter of the secant. -/

noncomputable section
open Polynomial Finset AdjoinRoot
open scoped Classical InnerProductSpace ComplexConjugate
namespace DSWBlock.Plane
variable {K : Type} [Field K] [Fintype K] {Q : K[X]} (hQ : Q.Monic)

def secValue (u : K) := (signedStar hQ (secant Q u,1)).re

lemma inner_one_re (x : ℂ) : ⟪(1:ℂ),x⟫_ℝ = x.re := by
  rw [real_inner_eq_re_inner (𝕜 := ℂ),RCLike.inner_apply,map_one,mul_one]
  rfl

lemma sign_inner_scale (hr : Q.natDegree = 3) (e : Kˣ) (a : K) (t : AdjoinRoot Q) :
    ⟪qSign K (tip hQ (of Q e*t+of Q a)),signedStar hQ (of Q e*t+of Q a,1)⟫_ℝ =
    ⟪qSign K (tip hQ t),signedStar hQ (t,1)⟫_ℝ := by
  rw [map_add,tip_of hQ hr,add_zero,tip_scale,qSign_mul,star_translate hQ hr,
    star_scale hQ e.ne_zero]
  rcases quadraticChar_dichotomy e.ne_zero with he|he <;>
    simp only [qSign,he,Int.cast_neg,Int.cast_one,one_mul,neg_one_mul,
      inner_neg_left,inner_neg_right,neg_neg]

variable [Fintype (AdjoinRoot Q)]

lemma sign_form_sum (hr : Q.natDegree = 3) :
    ⟪tipLift hQ (qSign K),signedStar hQ⟫_ℝ = copies (AdjoinRoot Q) *
      (((Fintype.card K:ℝ)-1)*((Fintype.card K:ℝ)*∑ u : K, secValue hQ u)) := by
  rw [tipLift,aff_inner_real _ (star_hom hQ)]
  have h0 (t : AdjoinRoot Q) (h : tip hQ t = 0) :
      ⟪qSign K (tip hQ t),signedStar hQ (t,1)⟫_ℝ = 0 := by rw [h,qSign_zero,inner_zero_left]
  rw [sum_sec hQ hr (fun t => ⟪qSign K (tip hQ t),signedStar hQ (t,1)⟫_ℝ)
    h0 (sign_inner_scale hQ hr),nsmul_eq_mul,nsmul_eq_mul,Fintype.card_units,
    Nat.cast_sub Fintype.card_pos,Nat.cast_one]
  simp_rw [tip_sec hQ hr,qSign_one,inner_one_re,secValue]

lemma sign_form (hr : Q.natDegree = 3) :
    ‖tipLift hQ (qSign K)‖^2 + invertForm (tipLift hQ (qSign K)) =
      copies (AdjoinRoot Q) * (((Fintype.card K:ℝ)-1)*
        ((Fintype.card K:ℝ)*∑ u : K, secValue hQ u)) := by
  rw [← sign_form_sum hQ hr,signedStar,starOp_def,inner_add_right,
    real_inner_self_eq_norm_sq,← Complex.ofReal_natCast,Complex.coe_smul,
    real_inner_smul_right,← P_real,sign_fix hQ hr,invertForm,real_inner_comm]

lemma sign_estimate {B : ℝ} (hr : Q.natDegree = 3)
    (ho : Odd (Fintype.card K))
    (h : (∑ u : K, secValue hQ u) ≤ (B+1)*(Fintype.card K:ℝ)) :
    invertForm (tipLift hQ (qSign K)) ≤ B * ‖tipLift hQ (qSign K)‖^2 := by
  have hp := copies_pos (AdjoinRoot Q)
  have hc : 0 ≤ (Fintype.card K:ℝ)-1 := by linarith [q_three ho]
  have ht := sign_form hQ hr
  rw [tipLift_norm hQ (r := 2) hr,sign_norm] at ht ⊢
  linarith only [ht,mul_le_mul_of_nonneg_left h
    (show 0 ≤ copies (AdjoinRoot Q)*((Fintype.card K:ℝ)-1)*(Fintype.card K:ℝ) by positivity)]

end DSWBlock.Plane

end

end zSignForm

section zRepeated

/-! Repeated roots and the singular cubic case. -/

noncomputable section
open Polynomial Finset AdjoinRoot
open scoped Classical
namespace DSWBlock.Plane
variable {K : Type} [Field K] {Q : K[X]} (hQ : Q.Monic) {u v : K}

def repeated (Q : K[X]) (x : K) := Q.eval x = 0 ∧ slope Q x = 0

include hQ in
lemma repeated_shape (hr : Q.natDegree = 3) (hu : repeated Q u) :
    Q = (X-C u)^2*(X+C (2*u+Q.coeff 2)) := by
  have h := cubic_div hQ hr u
  rwa [hu.1,sec_split,hu.2,map_zero,add_zero,add_zero,← mul_assoc,← sq] at h

include hQ in
lemma repeated_eval (hr : Q.natDegree = 3) (hu : repeated Q u) (t : K) :
    Q.eval t = (t-u)^2*(t+(2*u+Q.coeff 2)) := by
  conv_lhs => rw [repeated_shape hQ hr hu]
  simp

include hQ in
lemma repeated_unique (hr : Q.natDegree = 3) (hu : repeated Q u) (hv : repeated Q v) :
    u = v := by
  by_contra hn
  have h1 := hv.1
  have h2 := hu.1
  rw [repeated_eval hQ hr hu v] at h1
  rw [repeated_eval hQ hr hv u] at h2
  have hh := (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm hn)))
  have hi := (mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hn))
  apply hn
  linear_combination hh - hi

include hQ in
lemma repeated_iff (hr : Q.natDegree = 3) :
    repeated Q u ↔ (X-C u)*(X-C u) ∣ Q := by
  constructor
  · intro h
    exact ⟨X+C (2*u+Q.coeff 2),by rw [← sq]; exact repeated_shape hQ hr h⟩
  intro h
  have hu : Q.eval u = 0 := dvd_iff_isRoot.mp (dvd_trans (dvd_mul_right _ _) h)
  have he := cubic_div hQ hr u
  rw [hu,map_zero,add_zero] at he
  conv_rhs at h => rw [he]
  exact ⟨hu,dvd_iff_isRoot.mp ((mul_dvd_mul_iff_left (X_sub_C_ne_zero u)).mp h)⟩

include hQ in
lemma exists_repeated (hr : Q.natDegree = 3) (hs : ¬Squarefree Q) :
    ∃ u, repeated Q u := by
  unfold Squarefree at hs
  push Not at hs
  obtain ⟨p,hp,hn⟩ := hs
  have hz : p ≠ 0 := fun h => hQ.ne_zero (by simpa [h] using hp)
  have hd := natDegree_le_of_dvd hp hQ.ne_zero
  rw [natDegree_mul hz hz,hr] at hd
  have hpos : p.natDegree ≠ 0 := fun h => hn ((isUnit_iff_degree_eq_zero).mpr
    (by rw [degree_eq_natDegree hz,h,Nat.cast_zero]))
  obtain ⟨x,hx⟩ := exists_root_of_natDegree_eq_one (show p.natDegree = 1 by omega)
  have hh := dvd_iff_isRoot.mpr hx
  exact ⟨x,(repeated_iff hQ hr).mpr (dvd_trans (mul_dvd_mul hh hh) hp)⟩

lemma reduced_of_squarefree (h : Squarefree Q) : IsReduced (AdjoinRoot Q) := by
  apply (isReduced_iff_pow_one_lt 2 (by decide)).mpr
  intro x hx
  obtain ⟨a,rfl⟩ := mk_surjective x
  rw [← map_pow,mk_eq_zero] at hx
  exact mk_eq_zero.mpr (h.isRadical 2 a hx)

end DSWBlock.Plane

end

end zRepeated

section zTraceBound

/-! Elementary trace bound for singular cubics, and accounting for the possible
repeated root in the signed inversion sum. -/

noncomputable section
open Polynomial Finset AdjoinRoot
open scoped Classical
namespace DSWBlock.Plane
variable {K : Type} [Field K] [Fintype K] {Q : K[X]} (hQ : Q.Monic) {u : K}

include hQ in
lemma trace_singular (hr : Q.natDegree = 3) (ho : Odd (Fintype.card K))
    (hu : repeated Q u) : cubicTrace Q ^ 2 ≤ 1 := by
  let c := 2*u+Q.coeff 2
  have hs : ∑ a, qSign K (a+c) = 0 :=
    (Equiv.sum_comp (Equiv.addRight c) (qSign K)).trans (qSign_sum ho)
  have he : (cubicTrace Q:ℂ) = -qSign K (u+c) := by
    rw [trace_complex,← sum_erase_add _ _ (mem_univ u),hu.1,qSign_zero,add_zero]
    rw [← sum_erase_add _ _ (mem_univ u)] at hs
    apply Eq.trans _ (eq_neg_of_add_eq_zero_left hs)
    refine sum_congr rfl fun a ha => ?_
    rw [repeated_eval hQ hr hu a]
    have hh := sub_ne_zero.mpr (mem_erase.mp ha).1
    rw [sq,qSign_mul,qSign_mul,← sq,qSign_sq hh,one_mul]
  have hh := congrArg norm he
  rw [Complex.norm_real,norm_neg,Real.norm_eq_abs] at hh
  rw [← sq_abs,hh]
  exact pow_le_one₀ (norm_nonneg _) (qSign_norm _)

variable [Fintype (AdjoinRoot Q)]

lemma secValue_eq (hr : Q.natDegree = 3) (ho : Odd (Fintype.card K))
    (hu : ¬repeated Q u) :
    secValue hQ u = (quadraticChar K (Q.eval u):ℝ) * cubicTrace Q := by
  rw [secValue]
  by_cases hn : Q.eval u = 0
  · have hs : slope Q u ≠ 0 := fun h => hu ⟨hn,h⟩
    rw [star_simple hQ hr ho hn hs,hn,quadraticChar_zero,Int.cast_zero,zero_mul,Complex.zero_re]
  rw [star_sec hQ hr hn,qSign,← Complex.ofReal_intCast,← Complex.ofReal_mul,Complex.ofReal_re]

lemma secValue_regular (hr : Q.natDegree = 3) (ho : Odd (Fintype.card K)) (hs : Squarefree Q) :
    (∑ u, secValue hQ u) = cubicTrace Q^2 := by
  rw [sq]
  conv_rhs => lhs; rw [cubicTrace]
  rw [sum_mul]
  refine sum_congr rfl fun u _ => secValue_eq hQ hr ho (fun h => ?_)
  exact not_isUnit_X_sub_C u (hs _ ((repeated_iff hQ hr).mp h))

lemma secValue_singular (hr : Q.natDegree = 3) (ho : Odd (Fintype.card K)) (hs : ¬Squarefree Q) :
    (∑ u, secValue hQ u) ≤ 2*(Fintype.card K:ℝ) := by
  obtain ⟨u,hu⟩ := exists_repeated hQ hr hs
  have he : (∑ v, secValue hQ v) = cubicTrace Q ^ 2 + secValue hQ u := by
    rw [sq]
    conv_rhs => lhs; lhs; rw [cubicTrace]
    rw [sum_mul,← sum_erase_add _ (secValue hQ) (mem_univ u),
      ← sum_erase_add _ (fun v => (quadraticChar K (Q.eval v):ℝ)*cubicTrace Q) (mem_univ u),
      hu.1,quadraticChar_zero,Int.cast_zero,zero_mul,add_zero]
    congr 1
    refine sum_congr rfl fun v hv => secValue_eq hQ hr ho (fun h => ?_)
    exact (mem_erase.mp hv).1 (repeated_unique hQ hr h hu)
  have hb : secValue hQ u ≤ 1+(Fintype.card K:ℝ) := (Complex.re_le_norm _).trans (star_abs hQ _)
  rw [he]
  linarith only [hb,q_three ho,trace_singular hQ hr ho hu]

end DSWBlock.Plane

end

end zTraceBound

section zCubicCurve

/-! Relating the cubic trace to the number of points on an elliptic curve. -/

noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Plane
variable {K : Type} [Field K] [Fintype K] {Q : K[X]} (hQ : Q.Monic)

def asCubic (Q : K[X]) : Cubic K := ⟨1,Q.coeff 2,Q.coeff 1,Q.coeff 0⟩

def curve (Q : K[X]) : WeierstrassCurve K := ⟨0,Q.coeff 2,0,Q.coeff 1,Q.coeff 0⟩

def curvePoints (Q : K[X]) := univ.filter (fun p : K × K => p.2^2 = Q.eval p.1)

include hQ in
omit [Fintype K] in
lemma cubic_toPoly (hr : Q.natDegree = 3) : (asCubic Q).toPoly = Q := by
  simp only [asCubic,Cubic.toPoly,map_one,one_mul]
  exact (cubic_repr hQ hr).symm

include hQ in
lemma cubic_discr (hr : Q.natDegree = 3) (hs : Squarefree Q) : (asCubic Q).discr ≠ 0 := by
  let f := algebraMap K (AlgebraicClosure K)
  have hp : (Polynomial.map f (asCubic Q).toPoly).Splits := IsAlgClosed.splits _
  apply (Cubic.discr_ne_zero_iff_roots_nodup (show (asCubic Q).a ≠ 0 from one_ne_zero) hp).mpr
  rw [Cubic.map_roots,cubic_toPoly hQ hr]
  exact nodup_roots ((separable_map _).mpr (PerfectField.separable_iff_squarefree.mpr hs))

omit [Fintype K] in
lemma curve_nf (Q : K[X]) : (curve Q).IsCharNeTwoNF := ⟨rfl,rfl⟩

omit [Fintype K] in
lemma curve_discr (Q : K[X]) : (curve Q).Δ = (2:K)^4 * (asCubic Q).discr := by
  let := curve_nf Q
  rw [WeierstrassCurve.Δ_of_isCharNeTwoNF]
  simp only [curve,asCubic,Cubic.discr]
  ring

include hQ in
lemma curve_smooth (hr : Q.natDegree = 3) (ho : Odd (Fintype.card K)) (hs : Squarefree Q) :
    (curve Q).IsElliptic := by
  constructor
  rw [curve_discr]
  exact isUnit_iff_ne_zero.mpr
    (mul_ne_zero (pow_ne_zero 4 (Ring.two_ne_zero (char_ne_two ho))) (cubic_discr hQ hr hs))

include hQ in
lemma card_affine (hr : Q.natDegree = 3) :
    Nat.card {p : K × K // (curve Q).toAffine.Equation p.1 p.2} = (curvePoints Q).card := by
  let e : ↥(curvePoints Q) ≃ {p : K × K // (curve Q).toAffine.Equation p.1 p.2} :=
    Equiv.subtypeEquivRight fun p => by
      simp only [curvePoints,mem_filter,mem_univ,true_and,cubic_eval hQ hr,
        WeierstrassCurve.Affine.equation_iff,curve,zero_mul,add_zero]
  rw [← Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]

lemma card_trace (Q : K[X]) (ho : Odd (Fintype.card K)) :
    ((curvePoints Q).card : ℝ) = cubicTrace Q + Fintype.card K := by
  have hv (a : K) : (∑ b : K, if b^2 = Q.eval a then (1:ℝ) else 0) =
      (quadraticChar K (Q.eval a):ℝ)+1 := by
    have hh := quadraticChar_card_sqrts (char_ne_two ho) (Q.eval a)
    have he : (univ.filter fun x : K => x^2 = Q.eval a) = {x : K | x^2 = Q.eval a}.toFinset :=
      by ext; simp
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,he]
    exact_mod_cast hh
  have he : ((curvePoints Q).card:ℝ) = ∑ _p ∈ curvePoints Q, (1:ℝ) := by simp
  rw [he,curvePoints,sum_filter,Fintype.sum_prod_type]
  simp only [hv,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,cubicTrace]

include hQ in
theorem trace_hasse (hr : Q.natDegree = 3) (ho : Odd (Fintype.card K)) (hs : Squarefree Q) :
    cubicTrace Q ^ 2 ≤ 4*(Fintype.card K:ℝ) := by
  let := curve_nf Q
  let := curve_smooth hQ hr ho hs
  have h := MathlibExt.AlgebraicGeometry.EllipticCurve.ManinTwist.hasse_bound_of_isCharNeTwoNF
    (curve Q)
  rw [WeierstrassCurve.Affine.natCard_point_eq_natCard_affineSolutions_add_one,
    card_affine hQ hr,Nat.card_eq_fintype_card (α := K)] at h
  have hh : ((Fintype.card K:ℝ)+1-((curvePoints Q).card+1:ℝ))^2 ≤ 4*(Fintype.card K:ℝ) :=
    by exact_mod_cast h
  rw [card_trace Q ho] at hh
  linarith only [hh]

end DSWBlock.Plane

end

end zCubicCurve

section zCubic

/-! Degree-three levels, with no assumption on the factorization of the level. -/

noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical InnerProductSpace
namespace DSWBlock
variable {K : Type} [Field K] [Fintype K] {Q : K[X]} {ψ : K → ℂ}
variable {ε δ : ℝ}

namespace Plane

theorem inversion_bounds [Fintype (AdjoinRoot Q)] (hQ : Q.Monic) (hr : Q.natDegree = 3)
    (ho : Odd (Fintype.card K)) : InversionBounds hQ where
  radial_le := invert_radial hQ hr ho
  sign_le := by
    apply sign_estimate hQ hr ho
    by_cases hs : Squarefree Q
    · rw [secValue_regular hQ hr ho hs]
      linarith only [trace_hasse hQ hr ho hs]
    linarith only [secValue_singular hQ hr ho hs,q_three ho]
  sign_nil hn := by
    have hh := secValue_singular hQ hr ho (mt reduced_of_squarefree hn)
    have he := sign_estimate hQ (B := 1) hr ho (by linarith only [hh])
    rwa [one_mul] at he

end Plane

include ψ in
theorem level_gap_three (hψ : Good ψ) (ho : Odd (Fintype.card K))
    (hQ : Q.Monic) (hr : Q.natDegree = 3) : LevelGap Q := by
  intro h
  rw [hr]
  exact Plane.cubic_reduction hQ hψ hr ho (Plane.inversion_bounds hQ hr ho)

theorem cubic_twist (hψ : Good ψ) (ho : Odd (Fintype.card K)) (hε : 0 < ε)
    (hδ : δ < ε) (N : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (Q H : K[X]) (i j d : ℕ), Q.Monic → Q.natDegree = 3 →
      H ≠ 0 → IsCoprime Q H → i ≤ 3 → j ≤ 3 → 3 ≤ d → i+H.natDegree ≤ 2*d →
      (H.natDegree:ℝ) ≤ N + 2*δ*d → ∀ f : K[X] → ℂ,
      mass ((V K i).erase 0) (block ψ Q H j d f) ≤
        A * (Fintype.card K:ℝ)^(2*(1+ε)*d) * mass (V K j) f := by
  obtain ⟨A,hA,ha⟩ := block_gap hψ ho hε hδ N
  refine ⟨A,hA,?_⟩
  intro Q H i j d hQ hr hn hH hi hj hd ht hh f
  exact ha Q H i j d hQ (level_gap_three hψ ho hQ hr) hn hH (by omega) (by omega)
    (by omega) ht hh f

end DSWBlock

end

end zCubic

section zWideRanges

/-! Union of unconditional regions with a common constant. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open OddEulerRemoval (divs)
open scoped Classical
namespace DSWBlock
open Plane
variable {K : Type} [Field K] [Fintype K] {Q H G B : K[X]} {ψ : K → ℂ}
  {i j d s m : ℕ} {ε δ N : ℝ}

def Known (ε δ N : ℝ) (Q H : K[X]) (r i j d : ℕ) (f : K[X] → ℂ) : Prop :=
  (Covered ε r i j d ∨ r=2 ∧ ¬Squarefree Q) ∨
    (r=2 ∧ ShortResidual Q H i j d N δ) ∨
    (r=3 ∧ (H.natDegree:ℝ) ≤ N + 2*δ*d) ∨
    (off (V K j) f ∧ (H.natDegree:ℝ) ≤ N + 2*ε*d)

theorem wide_ranges (hψ : Good ψ) (ho : Odd (Fintype.card K)) (hε : 0 < ε)
    (hδ : δ < ε) (hd₀ : 0 ≤ δ) (hn₀ : 0 ≤ N) :
    ∃ A : ℝ, 0 < A ∧ ∀ (Q H : K[X]) (r i j d : ℕ), Q.Monic → Q.natDegree = r →
      H ≠ 0 → IsCoprime Q H → 1 ≤ i → i ≤ r → j ≤ r → r ≤ d → i+j+H.natDegree ≤ 2*d →
      ∀ f : K[X] → ℂ, Known ε δ N Q H r i j d f →
      mass ((V K i).erase 0) (block ψ Q H j d f) ≤
        A * (Fintype.card K : ℝ)^(2*(1+ε)*d) * mass (V K j) f := by
  obtain ⟨A,hA,ha⟩ := extended_ranges hψ ho hε
  obtain ⟨B,hB,hb⟩ := block_short_residual hψ ho hε hδ hd₀ hn₀
  obtain ⟨C,hC,hc⟩ := cubic_twist hψ ho hε hδ N
  let D := 16 * (Fintype.card K:ℝ)^(N+2)
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨A+B+C+D,by positivity,?_⟩
  intro Q H r i j d hm hr hn hu hi₀ hi hj hd he f h
  have aux (X : ℝ) (hx : X ≤ A+B+C+D) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx
      (by positivity : 0 ≤ (Fintype.card K:ℝ)^(2*(1+ε)*d))) (mass_nonneg (V K j) f)
  rcases h with h | ⟨rfl',h⟩ | ⟨rfl',h⟩ | ⟨hf,h⟩
  · exact (ha Q H r i j d hm hr hn hu hi₀ hi hj hd he h f).trans (aux A (by linarith))
  · rw [rfl'] at hr hi hj hd
    exact (hb Q H i j d hm hr h hn hu hi hj hd he f).trans (aux B (by linarith))
  · rw [rfl'] at hr hi hj hd
    exact (hc Q H i j d hm hr hn hu hi hj hd (by omega) h f).trans (aux C (by linarith))
  · exact (mass_mono (erase_subset _ _) _).trans ((block_off_twist hψ hm hu
      (by omega) (by omega) (by omega) h hf).trans (aux D (by linarith)))

end DSWBlock

end

end zWideRanges
