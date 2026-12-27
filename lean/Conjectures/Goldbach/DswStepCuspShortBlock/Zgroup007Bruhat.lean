import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup006Average

section zBruhat

/-! The two constant-field Bruhat cells and conservation of energy. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R]
variable (π : K[X] →+* R) {F : Vec R}

lemma const_mem (a : K) : C a ∈ V K 1 := by
  simpa using last_mem a 0

lemma T_const (hP : P π 1 F = F) (a : K) : T (π (C a)) F = F :=
  hP ▸ TP_fix π (const_mem a) F

lemma T_const_eval (hP : P π 1 F = F) (u : Kˣ) (x y : R) :
    F (x+π (kc u)*y,y) = F (x,y) := by
  change T (π (C (u:K))) F (x,y) = F (x,y)
  rw [T_const π hP]

lemma bruhat_ne (hF : hom F) (hP : P π 1 F = F) (u : Kˣ) :
    W (T (π (kc u)) (W F)) =
    T (-π (kc u⁻¹)) (W (D π (u*u)⁻¹ F)) := by
  refine PiLp.ext fun ⟨x,y⟩ => ?_
  rw [W_eval,T_eval,W_eval,T_eval,W_eval,D_eval,mul_inv,kc_prod,map_mul]
  have hx : -x + π (kc u⁻¹) * (-y+π (kc u)*x) = π (kc u⁻¹)*(-y) := by
    rw [mul_add,kc_cancel']
    abel
  have hy : π (kc u⁻¹)*(-y+π (kc u)*x) = x + -π (kc u⁻¹)*y := by
    rw [mul_add,kc_cancel',mul_neg,neg_mul,add_comm]
  rw [← T_const_eval π hP u⁻¹ (-x),hx,
    ← hF.scaled (unit_kc π u⁻¹) (π (kc u⁻¹)*(-y)) (-y+π (kc u)*x),hy,mul_assoc]

lemma bruhat_term (hF : hom F) (hP : P π 1 F = F) (u : Kˣ) :
    P π 1 (W (T (π (kc u)) (W F))) =
      P π 1 (W (D π (u*u)⁻¹ F)) := by
  rw [bruhat_ne π hF hP,← TP,← map_neg]
  exact TP_fix π (V_neg (const_mem ((u⁻¹:Kˣ):K))) _

lemma bruhat (hF : hom F) (hP : P π 1 F = F) :
    P π 1 (W (P π 1 (W F))) =
    (Fintype.card K:ℂ)⁻¹ • (F + P π 1 (W (Z π F))) := by
  rw [P_one π (W F),sum_units_zero (fun a => T (π (C a)) (W F)),map_zero,map_zero,T_zero,
    map_smul,map_add,WW hF,map_sum,map_smul,map_add,hP,map_sum,← Z_inv,map_sum,map_sum]
  exact congrArg ((Fintype.card K:ℂ)⁻¹ • ·) (congrArg (F + ·)
    (sum_congr rfl fun u _ => bruhat_term π hF hP u))

variable [Fintype R]

lemma conserve (hF : hom F) (hP : P π 1 F = F) (hZ : Z π F = 0) :
    (Fintype.card K:ℝ) * ‖P π 1 (W F)‖^2 = ‖F‖^2 := by
  have h : ⟪W F,P π 1 (W F)⟫_ℂ = ⟪F,P π 1 (W (P π 1 (W F)))⟫_ℂ := by
    rw [W_inner _ (hF.W.P π 1),← P_inner π 1 F,hP]
  rw [P_sq,bruhat π hF hP,hZ,map_zero,map_zero,add_zero,inner_smul_right,
    inner_self_eq_norm_sq_to_K] at h
  apply Complex.ofReal_injective
  push_cast
  rw [h,mul_inv_cancel_left₀ (q_ne K)]
  rfl

lemma B_bound (n : ℕ) (hF : hom F) (hP : P π 1 F = F) (hZ : Z π F = 0) :
    (∑ s ∈ range n, ‖B π (s+1) F‖^2) ≤ ‖F‖^2 :=
  (B_sq_sum π n hF hZ).trans_eq (conserve π hF hP hZ)

end DSWBlock.Plane

end

end zBruhat

section zCellPlane

/-! Transposing the cells puts the digit on the left of the recurrence. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R]
variable (π : K[X] →+* R) {t s : ℕ} {F : Vec R}

def act (c : Cell K t) (z : R × R) : R × R :=
  (-π c.p*z.1 + π c.z*z.2, -π c.w*z.1 + π c.B*z.2)

def step (u : Kˣ) (a : K[X]) (z : R × R) : R × R :=
  (-π (kc u)*z.2, π (kc u⁻¹)*z.1 + π a*z.2)

lemma act_join (c : Cell K t) (u : Kˣ) (a : ↥(M K s)) (hs : 0 < s) (z : R × R) :
    act π (c.join u a hs) z = act π c (step π (-u⁻¹) a.val z) := by
  have h : ∀ v : Kˣ, kc (-v) = -kc v := fun v => map_neg _ (v : K)
  simp only [act,step, Cell.join_p, Cell.join_w, Cell.join_z, Cell.join_B,
    inv_neg,inv_inv,h,map_neg,map_mul,map_sub]
  apply Prod.ext <;> dsimp <;> ring

lemma hom.act (hF : hom F) (c : Cell K t) : hom (pull (act π c) F) := by
  intro u x y
  simp only [pull_eval,Plane.act]
  convert hF u (-π c.p*x+π c.z*y) (-π c.w*x+π c.B*y) using 2
  apply Prod.ext <;> dsimp <;> ring

omit [Fintype K] in
lemma step_scale (u : Kˣ) (a : K[X]) (hF : hom F) :
    pull (step π u a) F = T (π (kc u*a)) (W (D π (u*u) F)) := by
  refine PiLp.ext fun ⟨x,y⟩ => ?_
  rw [pull_eval,T_eval,W_eval,D_eval]
  change F (-π (kc u)*y,π (kc u⁻¹)*x+π a*y) = _
  rw [← hF.scaled (unit_kc π u) (-π (kc u)*y),mul_add,kc_cancel,kc_prod,map_mul,map_mul]
  apply congrArg F.ofLp
  apply Prod.ext <;> dsimp <;> ring

lemma step_sum (s : ℕ) (hF : hom F) :
    (∑ u : Kˣ, ∑ a : ↥(M K s), pull (step π (-u⁻¹) a.val) F) =
      (Fintype.card K:ℂ)^s • B π s F := by
  rw [B_def,smul_sum]
  refine Fintype.sum_equiv ((Equiv.inv Kˣ).trans (Equiv.neg Kˣ)) _ _ fun u => ?_
  let v := -u⁻¹
  let G := W (D π (v*v) F)
  change (∑ a : ↥(M K s), pull (step π v a.val) F) =
    (Fintype.card K:ℂ)^s • T (π (kc v*X^s)) (P π s G)
  simp_rw [step_scale π v _ hF]
  rw [M_scale_sum v s (fun a => T (π a) G)]
  rw [P_def,map_smul,smul_inv_smul₀ (pow_ne_zero _ (q_ne K)), map_sum]
  simp only [TT,map_add]

def U (n : ℕ) : Op R :=
  ((Fintype.card K:ℂ)^n)⁻¹ • ∑ c : Cell K n, pull (act π c)

lemma U_def (n : ℕ) (F : Vec R) : U π n F =
    ((Fintype.card K:ℂ)^n)⁻¹ • ∑ c : Cell K n, pull (act π c) F := by
  simp only [U,LinearMap.smul_apply,LinearMap.sum_apply]

lemma hom.U (hF : hom F) (n : ℕ) : hom (U π n F) := by
  rw [U_def]
  exact (hom.sum fun _ _ => hF.act π _).smul _

lemma U_zero (F : Vec R) : U π 0 F = F := by
  rw [U_def,pow_zero,inv_one,one_smul,Fintype.sum_unique]
  change pull (act π (Cell.base K)) F = F
  refine PiLp.ext fun ⟨x,y⟩ => ?_
  simp [act, Cell.base, Cell.p]

end DSWBlock.Plane

end

end zCellPlane

section zRecurrence

/-! Exact normalized recurrence for arbitrary finite quotient levels. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R]
variable (π : K[X] →+* R) {t s n : ℕ} {F : Vec R}

lemma act_step (c : Cell K t) (hs : 0 < s) (hF : hom F) :
    (∑ u : Kˣ, ∑ a : ↥(M K s), pull (act π (c.join u a hs)) F) =
    (Fintype.card K:ℂ)^s • B π s (pull (act π c) F) := by
  rw [← step_sum π s (hF.act π c)]
  refine sum_congr rfl fun u _ => sum_congr rfl fun a _ => PiLp.ext fun z => ?_
  simp only [pull_eval,act_join]

lemma U_layer (h : n = t+s) (hs : 0 < s) (hF : hom F) :
    ((Fintype.card K:ℂ)^n)⁻¹ •
    (∑ c : Cell K n with c.w.natDegree = t, pull (act π c) F) =
    B π s (U π t F) := by
  subst n
  rw [Cell.sum_join hs]
  simp_rw [act_step π _ hs hF]
  rw [← smul_sum,← map_sum,smul_smul,pow_add,mul_inv,mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ (q_ne K)),mul_one,U_def,map_smul]

lemma U_rec (n : ℕ) (hF : hom F) :
    U π (n+1) F = ∑ t ∈ range (n+1), B π (n-t+1) (U π t F) := by
  have hh : ∀ c : Cell K (n+1), c ∈ univ → c.w.natDegree ∈ range (n+1) :=
    fun c _ => mem_range.mpr (c.w_lt (by omega))
  rw [U_def,← sum_fiberwise_of_maps_to hh,smul_sum]
  refine sum_congr rfl fun t ht => ?_
  have := mem_range.mp ht
  exact U_layer π (by omega) (by omega) hF

lemma PU (n : ℕ) (hF : hom F) : P π 1 (U π (n+1) F) = U π (n+1) F := by
  rw [U_rec π _ hF,map_sum]
  exact sum_congr rfl fun _ _ => PB_le π (Nat.le_add_left 1 _) _

lemma DU (u : Kˣ) (n : ℕ) (hF : hom F) :
    D π u (U π n F) = U π n (D π u F) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [U_zero,U_zero]
    | succ n =>
      rw [U_rec π _ hF, U_rec π _ (hF.D π u),map_sum]
      refine sum_congr rfl fun t ht => ?_
      rw [DB π _ _ (hF.U π t),ih t (mem_range.mp ht)]

lemma ZU (n : ℕ) (hF : hom F) : Z π (U π n F) = U π n (Z π F) := by
  rw [Z_def,Z_def,map_sum]
  exact sum_congr rfl fun _ _ => DU π _ _ hF

end DSWBlock.Plane

end

end zRecurrence

section zOff

/-! Uniform norm bound for the continued-fraction sum off the invariant part. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
variable (π : K[X] →+* R) {F : Vec R}

omit [CommRing R] in
lemma squares {α : Type} (S : Finset α) (f : α → Vec R)
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ⟪f i,f j⟫_ℂ = 0) :
    ‖∑ i ∈ S, f i‖^2 = ∑ i ∈ S, ‖f i‖^2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),sum_inner,map_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [inner_sum,sum_eq_single_of_mem i hi (fun j hj hn => h i hi j hj hn.symm),
    inner_self_eq_norm_sq]

omit [Fintype R] in
lemma U_off (n : ℕ) (hF : hom F) (hZ : Z π F = 0) : Z π (U π n F) = 0 := by
  rw [ZU π n hF,hZ,map_zero]

lemma U_sq_rec (n : ℕ) (hF : hom F) (hZ : Z π F = 0) :
    ‖U π (n+1) F‖^2 = ∑ t ∈ range (n+1), ‖B π (n-t+1) (U π t F)‖^2 := by
  rw [U_rec π _ hF]
  apply squares
  intro i hi j hj hn
  rw [mem_range] at hi hj
  rcases lt_or_gt_of_ne hn with h|h
  · apply inner_eq_zero_symm.mp
    exact B_orth π (by omega) (U_off π j hF hZ)
  exact B_orth π (by omega) (U_off π i hF hZ)

lemma triangle (N : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ n ∈ range N, ∑ t ∈ range (n+1), f (n-t) t) =
      ∑ t ∈ range N, ∑ s ∈ range (N-t), f s t := by
  rw [sum_comm' (t' := range N) (s' := fun t => Ico t N)
    (by intros; simp only [mem_range,mem_Ico]; omega)]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]

lemma U_sq_total (N : ℕ) (hF : hom F) (hZ : Z π F = 0) :
    (∑ n ∈ range (N+1), ‖U π (n+1) F‖^2) ≤
      (Fintype.card K:ℝ) * ‖P π 1 (W F)‖^2 + ∑ n ∈ range N, ‖U π (n+1) F‖^2 := by
  simp_rw [U_sq_rec π _ hF hZ]
  rw [triangle (N+1) (fun s t => ‖B π (s+1) (U π t F)‖^2),
    sum_range_succ',add_comm]
  apply add_le_add
  · rw [U_zero]
    exact B_sq_sum π _ hF hZ
  · refine sum_le_sum fun n _ => ?_
    rw [← U_sq_rec π n hF hZ]
    exact B_bound π _ (hF.U π (n+1)) (PU π n hF) (U_off π _ hF hZ)

theorem U_sq_le (n : ℕ) (hF : hom F) (hZ : Z π F = 0) :
    ‖U π n F‖^2 ≤ (Fintype.card K:ℝ) * ‖F‖^2 := by
  cases n with
  | zero =>
    rw [U_zero]
    exact le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast Fintype.card_pos)
  | succ n =>
    have h := U_sq_total π n hF hZ
    rw [sum_range_succ,add_comm] at h
    refine (le_of_add_le_add_right h).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    conv_rhs => rw [← W_norm F]
    exact pow_le_pow_left₀ (norm_nonneg _) (P_norm π 1 (W F)) 2

end DSWBlock.Plane

end

end zOff

section zChart

/-! Embedding functions on the polynomial window into the affine chart. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock
variable {K : Type} [Field K] [Fintype K] {Q : K[X]}

def off (V₀ : Finset K[X]) (F : K[X] → ℂ) : Prop :=
  ∀ t ∈ V₀, (∑ u : Kˣ, F (kc (u*u)*t)) = 0

namespace Plane
open AdjoinRoot

def residueEquiv (hQ : Q ≠ 0) : ↥(V K Q.natDegree) ≃ AdjoinRoot Q :=
  Equiv.ofBijective (fun t => mk Q t.val) (by
    constructor
    · intro t a h
      exact Subtype.ext ((dvd_sub_iff hQ t.property a.property).mp (mk_eq_mk.mp h))
    · intro z
      obtain ⟨t,rfl⟩ := mk_surjective z
      refine ⟨⟨t % Q,mod_mem hQ t⟩,?_⟩
      change mk Q (t % Q) = mk Q t
      symm
      rw [mk_eq_mk,← eq_sub_iff_add_eq.mpr (EuclideanDomain.div_add_mod t Q)]
      exact dvd_mul_right _ _)

abbrev fin (hQ : Q ≠ 0) : Fintype (AdjoinRoot Q) :=
  Fintype.ofEquiv _ (residueEquiv hQ)

lemma residue_sum [Fintype (AdjoinRoot Q)] {E : Type} [AddCommMonoid E]
    (hQ : Q ≠ 0) (f : AdjoinRoot Q → E) :
    (∑ z, f z) = ∑ t ∈ V K Q.natDegree, f (mk Q t) := by
  rw [← (residueEquiv hQ).sum_comp f, ← sum_attach _ (fun t => f (mk Q t)),attach_eq_univ]
  rfl

def chart (Q : K[X]) (F : K[X] → ℂ) : Vec (AdjoinRoot Q) :=
  WithLp.toLp 2 fun z =>
    ∑ t ∈ V K Q.natDegree, if IsUnit z.2 ∧ mk Q t * z.2 = z.1 then F t else 0

lemma chart_def (Q : K[X]) (F : K[X] → ℂ) (x y : AdjoinRoot Q) :
    chart Q F (x,y) =
    ∑ t ∈ V K Q.natDegree, if IsUnit y ∧ mk Q t * y = x then F t else 0 := rfl

lemma chart_hom (Q : K[X]) (F : K[X] → ℂ) : hom (chart Q F) := by
  intro u x y
  rw [chart_def,chart_def]
  refine sum_congr rfl fun t _ => ?_
  have h : mk Q t * (u*y) = u*x ↔ mk Q t*y = x := by
    rw [mul_left_comm]
    exact ⟨u.isUnit.mul_left_cancel,congrArg _⟩
  simp only [IsUnit.mul_iff,and_iff_right u.isUnit,h]

lemma chart_at (hQ : Q ≠ 0) (F : K[X] → ℂ) {a : K[X]} (ha : a ∈ V K Q.natDegree) :
    chart Q F (mk Q a,1) = F a := by
  rw [chart_def]
  simp only [isUnit_one,true_and,mul_one,mk_eq_mk]
  rw [sum_eq_single_of_mem a ha]
  · simp
  · exact fun t ht hn => ite_eq_right (mt (dvd_sub_iff hQ ht ha).mp hn)

lemma chart_other (Q : K[X]) (F : K[X] → ℂ) (x : AdjoinRoot Q)
    {y : AdjoinRoot Q} (hy : ¬ IsUnit y) : chart Q F (x,y) = 0 := by
  simp [chart_def,hy]

lemma chart_D (Q : K[X]) (F : K[X] → ℂ) (u : Kˣ) :
    D (mk Q) u (chart Q F) = chart Q (fun t => F (kc u*t)) := by
  refine PiLp.ext fun ⟨x,y⟩ => ?_
  rw [D_eval,chart_def,chart_def]
  symm
  refine sum_nbij' (kc u * ·) (kc u⁻¹ * ·) (fun _ ht => V_scale ht _)
    (fun _ ht => V_scale ht _) (fun _ _ => inv_kc_mul _ _) (fun _ _ => kc_mul _ _) ?_
  intro t _
  rw [map_mul,mul_assoc]
  have hh := unit_kc (mk Q) u
  have h : mk Q (kc u) * (mk Q t*y) = mk Q (kc u)*x ↔ mk Q t*y = x :=
    ⟨hh.mul_left_cancel,congrArg _⟩
  simp only [h]

lemma chart_off {F : K[X] → ℂ} (h : off (V K Q.natDegree) F) :
    Z (mk Q) (chart Q F) = 0 := by
  refine PiLp.ext fun ⟨x,y⟩ => ?_
  rw [Z_def,eval_sum,PiLp.zero_apply]
  simp only [chart_D,chart_def]
  rw [sum_comm]
  refine sum_eq_zero fun t ht => ?_
  rw [sum_ite_irrel,h t ht,sum_const_zero,ite_self]

end Plane
end DSWBlock

end

end zChart

section zChartNorm

/-! The affine chart has fixed multiplicity equal to the number of units. -/

noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
variable {Q : K[X]}

def copies (R : Type) [CommRing R] [Fintype R] : ℝ :=
  ((univ : Finset R).filter IsUnit).card

lemma copies_pos (R : Type) [CommRing R] [Fintype R] : 0 < copies R := by
  unfold copies
  exact_mod_cast card_pos.mpr (show ((univ : Finset R).filter IsUnit).Nonempty from
    ⟨1,mem_filter.mpr ⟨mem_univ _,isUnit_one⟩⟩)

lemma row_energy {F : Vec R} (hF : hom F) {x : R} (hx : IsUnit x) :
    (∑ y : R, ‖F (x,y)‖^2) = ∑ y : R, ‖F (1,y)‖^2 := by
  obtain ⟨u,rfl⟩ := hx
  symm
  refine Fintype.sum_equiv (Units.mulLeft u) _ _ fun y => ?_
  rw [← hF u 1 y,mul_one]
  rfl

lemma col_energy {F : Vec R} (hF : hom F) {y : R} (hy : IsUnit y) :
    (∑ x : R, ‖F (x,y)‖^2) = ∑ x : R, ‖F (x,1)‖^2 := by
  obtain ⟨u,rfl⟩ := hy
  symm
  refine Fintype.sum_equiv (Units.mulLeft u) _ _ fun x => ?_
  rw [← hF u x 1,mul_one]
  rfl

lemma row_le {F : Vec R} (hF : hom F) :
    copies R * (∑ y : R, ‖F (1,y)‖^2) ≤ ‖F‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type,copies,← nsmul_eq_mul,← sum_const]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (filter_subset IsUnit (univ : Finset R))
    (f := fun x => ∑ y : R, ‖F (x,y)‖^2) (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _))
  exact le_of_eq (sum_congr rfl fun x hx => (row_energy hF (mem_filter.mp hx).2).symm)

lemma col_eq {F : Vec R} (hF : hom F) (h : ∀ x y, ¬IsUnit y → F (x,y) = 0) :
    ‖F‖^2 = copies R * (∑ x : R, ‖F (x,1)‖^2) := by
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type,sum_comm,copies,
    ← nsmul_eq_mul,← sum_const,sum_filter]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : IsUnit y
  · rw [ite_eq_left hy,col_energy hF hy]
  simp [hy,fun x => h x y hy]

lemma chart_norm [Fintype (AdjoinRoot Q)] (hQ : Q ≠ 0) (F : K[X] → ℂ) :
    ‖chart Q F‖^2 = copies (AdjoinRoot Q) * mass (V K Q.natDegree) F := by
  rw [col_eq (chart_hom Q F) (fun x _ hy => chart_other Q F x hy),residue_sum hQ,mass]
  exact congrArg _ (sum_congr rfl fun t ht => by rw [chart_at hQ F ht])

lemma affine_le [Fintype (AdjoinRoot Q)] (hQ : Q ≠ 0) {F : Vec (AdjoinRoot Q)} (hF : hom F) :
    copies (AdjoinRoot Q) * mass (V K Q.natDegree) (fun a => F (1,mk Q a)) ≤ ‖F‖^2 := by
  have h := row_le hF
  rw [residue_sum hQ] at h
  exact h

end DSWBlock.Plane

end

end zChartNorm
