import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup005Row

section zAverage

/-! Nested orthogonal averages over the upper unipotent group. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace ComplexConjugate
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R]
variable (π : K[X] →+* R) {s n : ℕ}

lemma hom.smul {F : Vec R} (h : hom F) (a : ℂ) : hom (a • F) := by
  intro u x y
  simp only [PiLp.smul_apply,h u]

lemma hom.sum {α : Type} {S : Finset α} {F : α → Vec R}
    (h : ∀ i ∈ S, hom (F i)) : hom (∑ i ∈ S, F i) := by
  intro u x y
  rw [eval_sum,eval_sum]
  exact sum_congr rfl fun i hi => h i hi u x y

lemma q_ne (K : Type) [Field K] [Fintype K] : (Fintype.card K : ℂ) ≠ 0 := by
  exact_mod_cast Fintype.card_ne_zero

def P (s : ℕ) : Op R := ((Fintype.card K : ℂ)^s)⁻¹ • ∑ v ∈ V K s, T (π v)

lemma P_def (s : ℕ) (F : Vec R) :
    P π s F = ((Fintype.card K : ℂ)^s)⁻¹ • ∑ v ∈ V K s, T (π v) F := by
  simp only [P,LinearMap.smul_apply,LinearMap.sum_apply]

lemma hom.P {F : Vec R} (h : hom F) (s : ℕ) : hom (P π s F) := by
  rw [P_def]
  exact (hom.sum fun _ _ => h.T _).smul _

lemma TP (s : ℕ) (x : R) (F : Vec R) : T x (P π s F) = P π s (T x F) := by
  rw [P_def,P_def,map_smul,map_sum]
  simp only [TT, add_comm x]

lemma TP_fix {v : K[X]} (hv : v ∈ V K s) (F : Vec R) : T (π v) (P π s F) = P π s F := by
  rw [P_def,map_smul,map_sum]
  simp only [TT,← map_add]
  rw [V_shift_sum hv (fun a => T (π a) F)]

lemma P_fix {F : Vec R} (h : ∀ v ∈ V K s, T (π v) F = F) : P π s F = F := by
  rw [P_def,sum_congr rfl h,sum_const,CuspWindow.count,← Nat.cast_smul_eq_nsmul ℂ,
    Nat.cast_pow,inv_smul_smul₀ (pow_ne_zero _ (q_ne K))]

lemma PP_le (hs : s ≤ n) (F : Vec R) : P π s (P π n F) = P π n F :=
  P_fix π fun _ hv => TP_fix π (V_subset hs hv) F

lemma PP_ge (hs : s ≤ n) (F : Vec R) : P π n (P π s F) = P π n F := by
  rw [P_def π s,map_smul,map_sum]
  simp_rw [← TP]
  rw [← P_def,PP_le π hs]

@[simp] lemma PP (s : ℕ) (F : Vec R) : P π s (P π s F) = P π s F :=
  PP_le π le_rfl F

lemma P_zero (F : Vec R) : P π 0 F = F := by
  rw [P_def,sum_V_zero (fun v => T (π v) F),map_zero,T_zero,pow_zero,inv_one,one_smul]

lemma P_one (F : Vec R) :
    P π 1 F = (Fintype.card K : ℂ)⁻¹ • ∑ a : K, T (π (C a)) F := by
  rw [P_def,sum_V_one (fun v => T (π v) F),pow_one]

lemma P_succ (s : ℕ) (F : Vec R) :
    (Fintype.card K : ℂ) • P π (s+1) F =
      ∑ a : K, T (π (C a * X^s)) (P π s F) := by
  rw [P_def,sum_V_succ s (fun v => T (π v) F),smul_smul,pow_succ,mul_inv_rev,
    ← mul_assoc,mul_inv_cancel₀ (q_ne K),one_mul,smul_sum]
  simp only [P_def,map_smul,map_sum,TT,map_add]

lemma P_step (s : ℕ) (F : Vec R) :
    (∑ u : Kˣ, T (π (kc u * X^s)) (P π s F)) =
      (Fintype.card K : ℂ) • P π (s+1) F - P π s F := by
  rw [P_succ,sum_units_zero (fun a => T (π (C a*X^s)) (P π s F))]
  simp only [map_zero,zero_mul,T_zero,add_sub_cancel_left,kc]

variable [Fintype R]

lemma P_inner (s : ℕ) (F G : Vec R) : ⟪P π s F,G⟫_ℂ = ⟪F,P π s G⟫_ℂ := by
  rw [P_def,P_def,inner_smul_left,inner_smul_right,sum_inner,inner_sum]
  simp only [map_inv₀,map_pow,map_natCast,T_inner,← map_neg]
  rw [V_neg_sum s (fun v => ⟪F,T (π v) G⟫_ℂ)]

lemma P_sq (s : ℕ) (F : Vec R) : ⟪F,P π s F⟫_ℂ = (‖P π s F‖:ℂ)^2 := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (P π s F)
  rw [P_inner,PP] at h
  exact h

lemma P_norm (s : ℕ) (F : Vec R) : ‖P π s F‖ ≤ ‖F‖ := by
  have h : ‖P π s F‖ ^ 2 ≤ ‖F‖ * ‖P π s F‖ := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ),P_inner,PP]
    exact re_inner_le_norm _ _
  nlinarith [norm_nonneg F,norm_nonneg (P π s F)]

end DSWBlock.Plane

end

end zAverage

section zScale

/-! Scaling by a constant unit, and the sum over square scalings. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [CommRing R]
variable (π : K[X] →+* R)

lemma kc_prod (u v : Kˣ) : kc (u*v) = kc u * kc v := map_mul _ _ _
lemma kc_one : kc (1 : Kˣ) = 1 := map_one _

lemma unit_kc (u : Kˣ) : IsUnit (π (kc u)) := by
  apply IsUnit.map π
  exact isUnit_C.mpr (Units.isUnit u)

lemma kc_cancel (u : Kˣ) (a : R) : π (kc u) * (π (kc u⁻¹) * a) = a := by
  rw [← mul_assoc,← map_mul,kc_inv,map_one,one_mul]

lemma kc_cancel' (u : Kˣ) (a : R) : π (kc u⁻¹) * (π (kc u) * a) = a := by
  rw [← mul_assoc,← map_mul,inv_kc,map_one,one_mul]

def dil (u : Kˣ) : R × R ≃ R × R where
  toFun z := (π (kc u)*z.1,z.2)
  invFun z := (π (kc u⁻¹)*z.1,z.2)
  left_inv := by intro z; simp [kc_cancel']
  right_inv := by intro z; simp [kc_cancel]

def D (u : Kˣ) : Op R := pull (dil π u)

@[simp] lemma D_eval (u : Kˣ) (F : Vec R) (x y : R) :
    D π u F (x,y) = F (π (kc u)*x,y) := rfl

lemma hom.D {F : Vec R} (hF : hom F) (u : Kˣ) : hom (D π u F) := by
  intro v x y
  rw [D_eval,D_eval,mul_left_comm,hF v]

lemma DD (u v : Kˣ) (F : Vec R) : D π u (D π v F) = D π (u*v) F := by
  refine PiLp.ext fun ⟨x,y⟩ => ?_
  rw [D_eval,D_eval,D_eval,kc_prod,map_mul,mul_left_comm,mul_assoc]

@[simp] lemma D_one (F : Vec R) : D π 1 F = F := by
  exact PiLp.ext fun ⟨x,y⟩ => by simp [kc_one]

lemma TD (u : Kˣ) (a : R) (F : Vec R) :
    T a (D π u F) = D π u (T (π (kc u) * a) F) := by
  exact PiLp.ext fun ⟨x,y⟩ => by simp [mul_add,mul_assoc]

lemma DT (u : Kˣ) (a : R) (F : Vec R) :
    D π u (T a F) = T (π (kc u⁻¹) * a) (D π u F) := by
  rw [TD,kc_cancel]

lemma WD (u : Kˣ) {F : Vec R} (hF : hom F) : W (D π u F) = D π u⁻¹ (W F) := by
  refine PiLp.ext fun ⟨x,y⟩ => ?_
  rw [W_eval,D_eval,D_eval,W_eval,← hF.scaled (unit_kc π u) (-y) (π (kc u⁻¹) * x),kc_cancel]

lemma D_inner [Fintype R] (u : Kˣ) (F G : Vec R) :
    ⟪D π u F, G⟫_ℂ = ⟪F, D π u⁻¹ G⟫_ℂ := pull_inner _ _ _

lemma D_norm [Fintype R] (u : Kˣ) (F : Vec R) : ‖D π u F‖ = ‖F‖ := pull_norm _ _

variable [Fintype K]

lemma PD (u : Kˣ) (s : ℕ) (F : Vec R) : P π s (D π u F) = D π u (P π s F) := by
  rw [P_def,P_def,map_smul,map_sum]
  simp only [TD,← map_mul]
  rw [V_scale_sum u s (fun v => D π u (T (π v) F))]

def Z : Op R := ∑ u : Kˣ, D π (u*u)

lemma Z_def (F : Vec R) : Z π F = ∑ u : Kˣ, D π (u*u) F := by rw [Z,LinearMap.sum_apply]

lemma ZP (s : ℕ) (F : Vec R) : Z π (P π s F) = P π s (Z π F) := by
  simp only [Z_def,map_sum,PD]

lemma ZW {F : Vec R} (hF : hom F) : W (Z π F) = Z π (W F) := by
  rw [Z_def,Z_def,map_sum]
  refine Fintype.sum_equiv (Equiv.inv Kˣ) _ _ fun u => ?_
  rw [WD π _ hF,mul_inv]
  rfl

end DSWBlock.Plane

end

end zScale

section zDigit

/-! A normalized digit operator acts separately on each square-scaling mode. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R]
variable (π : K[X] →+* R) {s n : ℕ} {F : Vec R}

def B (s : ℕ) : Op R :=
  ∑ u : Kˣ, T (π (kc u*X^s)) ∘ₗ P π s ∘ₗ W ∘ₗ D π (u*u)

lemma B_def (s : ℕ) (F : Vec R) : B π s F =
    ∑ u : Kˣ, T (π (kc u*X^s)) (P π s (W (D π (u*u) F))) := by
  simp only [B,LinearMap.sum_apply,LinearMap.comp_apply]

lemma hom.B (hF : hom F) (s : ℕ) : hom (B π s F) := by
  rw [B_def]
  exact hom.sum fun u _ => (((hF.D π _).W.P π s).T _)

lemma PB_le (hs : n ≤ s) (F : Vec R) : P π n (B π s F) = B π s F := by
  rw [B_def,map_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [← TP,PP_le π hs]

lemma PB_succ (s : ℕ) (F : Vec R) :
    P π (s+1) (B π s F) = P π (s+1) (W (Z π F)) := by
  rw [B_def,Z_def,map_sum,map_sum,map_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [← TP,PP_ge π (Nat.le_succ _)]
  exact TP_fix π (last_mem (u:K) s) _

lemma PB_off (hs : s < n) (hZ : Z π F = 0) : P π n (B π s F) = 0 := by
  rw [← PP_ge π hs (B π s F),PB_succ,hZ,map_zero,map_zero,map_zero]

omit [Fintype K] in
lemma DW (u : Kˣ) (hF : hom F) : D π u (W F) = W (D π u⁻¹ F) := by
  rw [WD π _ hF,inv_inv]

lemma DB (v : Kˣ) (s : ℕ) (hF : hom F) : D π v (B π s F) = B π s (D π v F) := by
  rw [B_def,B_def,map_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft v⁻¹) _ _ fun u => ?_
  change _ = T (π (kc (v⁻¹*u) * X^s)) (P π s (W (D π ((v⁻¹*u)*(v⁻¹*u)) (D π v F))))
  rw [DT,← map_mul,← mul_assoc,← kc_prod,← PD,DW π _ (hF.D π _),DD,DD]
  have h : (v⁻¹*u)*(v⁻¹*u)*v = v⁻¹*(u*u) := by
    rw [mul_assoc _ _ v, mul_right_comm v⁻¹ u v,inv_mul_cancel,one_mul,mul_assoc]
  rw [h]

lemma ZB (s : ℕ) (hF : hom F) : Z π (B π s F) = B π s (Z π F) := by
  rw [Z_def,Z_def,map_sum]
  exact sum_congr rfl fun _ _ => DB π _ _ hF

lemma B_invariant (s : ℕ) (h : ∀ u : Kˣ, D π (u*u) F = F) :
    B π s F = (Fintype.card K : ℂ) • P π (s+1) (W F) - P π s (W F) := by
  rw [B_def,← P_step]
  exact sum_congr rfl fun u _ => by rw [h]

variable [Fintype R]

lemma B_orth {G : Vec R} (hs : s < n) (hZ : Z π F = 0) :
    ⟪B π s F,B π n G⟫_ℂ = 0 := by
  rw [← PB_le π (le_refl n) G, ← P_inner,PB_off π hs hZ,inner_zero_left]

end DSWBlock.Plane

end

end zDigit

section zRatio

/-! Computing the Gram matrix of a digit sum by the ratio of its two units. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [CommRing R]
variable (π : K[X] →+* R)

def term (s : ℕ) (u : Kˣ) (G : Vec R) :=
  T (π (kc u*X^s)) (D π (u*u)⁻¹ G)

def cross (s : ℕ) (u h : Kˣ) (G : Vec R) :=
  T (π ((kc h - 1)*kc u⁻¹*X^s)) (D π (h*h)⁻¹ G)

lemma coeff_cross (s : ℕ) (u h : Kˣ) :
    kc ((u*u)⁻¹) * (-(kc u*X^s)+kc (u*h)*X^s) = (kc h-1)*kc u⁻¹*X^s := by
  rw [mul_inv,kc_prod,kc_prod]
  linear_combination (kc u⁻¹ * (kc h-1) * X^s) * kc_inv u

lemma ratio_inner [Fintype R] (s : ℕ) (u h : Kˣ) (G : Vec R) :
    ⟪term π s u G,term π s (u*h) G⟫_ℂ = ⟪G,cross π s u h G⟫_ℂ := by
  unfold term cross
  rw [T_inner,TT,D_inner,inv_inv,DT,DD,← map_neg,← map_add,← map_mul,coeff_cross]
  have h1 : u*u * (u*h*(u*h))⁻¹ = (h*h)⁻¹ := by
    rw [mul_mul_mul_comm u h, mul_inv, mul_inv_cancel_left]
  rw [h1]

variable [Fintype K]

lemma B_term (s : ℕ) {F : Vec R} (hF : hom F) :
    B π s F = ∑ u : Kˣ, term π s u (P π s (W F)) := by
  rw [B_def]
  exact sum_congr rfl fun u _ => by rw [WD π _ hF, PD]; rfl

lemma gram [Fintype R] (s : ℕ) (G : Vec R) :
    ⟪∑ u : Kˣ, term π s u G, ∑ u : Kˣ, term π s u G⟫_ℂ =
    ⟪G, ∑ h : Kˣ, ∑ u : Kˣ, cross π s u h G⟫_ℂ := by
  rw [sum_inner,sum_comm (f := fun h u => cross π s u h G),inner_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [inner_sum,inner_sum]
  symm
  exact Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun h => (ratio_inner π s u h G).symm

lemma cross_ne {h : Kˣ} (hh : h ≠ 1) (s : ℕ) (G : Vec R) :
    (∑ u : Kˣ, cross π s u h (P π s G)) =
      (Fintype.card K : ℂ) • P π (s+1) (D π (h*h)⁻¹ G) - P π s (D π (h*h)⁻¹ G) := by
  let a := Units.mk0 ((h:K)-1) (sub_ne_zero.mpr (mt Units.val_eq_one.mp hh))
  have ha : kc a = kc h - 1 := by
    change C ((h:K)-1) = C (h:K)-1
    rw [map_sub,map_one]
  rw [← P_step]
  refine Fintype.sum_equiv ((Equiv.inv Kˣ).trans (Equiv.mulLeft a)) _ _ fun u => ?_
  change _ = T (π (kc (a*u⁻¹)*X^s)) _
  rw [kc_prod,ha,PD,cross]

lemma card_unit : (Fintype.card Kˣ : ℂ) = (Fintype.card K:ℂ) - 1 := by
  rw [Fintype.card_units,Nat.cast_sub (Fintype.card_pos : 0 < Fintype.card K),Nat.cast_one]

lemma cross_eq (s : ℕ) (G : Vec R) :
    (∑ u : Kˣ, cross π s u 1 G) = ((Fintype.card K:ℂ)-1) • G := by
  simp only [cross, kc_one, sub_self, zero_mul, map_zero, T_zero, one_mul, inv_one, D_one,
    sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℂ, card_unit]

end DSWBlock.Plane

end

end zRatio

section zEnergy

/-! Exact digit energies away from the square-scaling invariants. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R]
variable (π : K[X] →+* R) {F G : Vec R}

lemma ratio_sum (h : Kˣ) (s : ℕ) (G : Vec R) :
    (∑ u : Kˣ, cross π s u h (P π s G)) =
      ((Fintype.card K : ℂ) • P π (s+1) (D π (h*h)⁻¹ G) - P π s (D π (h*h)⁻¹ G)) +
      if h = 1 then (Fintype.card K:ℂ) • (P π s G - P π (s+1) G) else 0 := by
  by_cases hh : h = 1
  · subst h
    rw [cross_eq,ite_eq_left rfl,one_mul,inv_one,D_one]
    module
  rw [ite_eq_right hh,add_zero]
  exact cross_ne π hh _ _

lemma Z_inv (G : Vec R) : (∑ u : Kˣ, D π (u*u)⁻¹ G) = Z π G := by
  rw [Z_def]
  refine Fintype.sum_equiv (Equiv.inv Kˣ) _ _ fun u => ?_
  rw [mul_inv]; rfl

lemma gram_off (s : ℕ) (hZ : Z π G = 0) :
    (∑ h : Kˣ, ∑ u : Kˣ, cross π s u h (P π s G)) =
      (Fintype.card K:ℂ) • (P π s G - P π (s+1) G) := by
  simp only [ratio_sum,sum_add_distrib,sum_sub_distrib,← smul_sum,← map_sum,Z_inv,
    hZ,map_zero,smul_zero,sub_zero,zero_add]
  simp

variable [Fintype R]

lemma B_sq (s : ℕ) (hF : hom F) (hZ : Z π F = 0) :
    ‖B π s F‖ ^ 2 = (Fintype.card K:ℝ) * (‖P π s (W F)‖^2 - ‖P π (s+1) (W F)‖^2) := by
  have h : Z π (W F) = 0 := by rw [← ZW π hF,hZ,map_zero]
  have he := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (B π s F)).symm
  change (‖B π s F‖ : ℂ)^2 = _ at he
  conv_rhs at he => rw [B_term π s hF,gram,gram_off π s h,inner_smul_right,inner_sub_right,
    P_inner,PP,P_inner,PP_le π (Nat.le_succ s),P_sq,P_sq]
  apply Complex.ofReal_injective
  push_cast
  rw [he]

lemma B_sq_sum (n : ℕ) (hF : hom F) (hZ : Z π F = 0) :
    (∑ s ∈ range n, ‖B π (s+1) F‖^2) ≤
      (Fintype.card K:ℝ) * ‖P π 1 (W F)‖^2 := by
  simp only [B_sq π _ hF hZ]
  rw [← mul_sum, sum_range_sub' (fun s => ‖P π (s+1) (W F)‖ ^ 2)]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (by positivity)

end DSWBlock.Plane

end

end zEnergy
