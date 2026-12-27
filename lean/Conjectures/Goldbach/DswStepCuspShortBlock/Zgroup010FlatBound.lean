import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup009Inflate

section zFlatBound

/-! Linear growth of the normalized continued-fraction sum at flat levels. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
variable (π : K[X] →+* R) {F : Vec R}

lemma B_norm (s : ℕ) (F : Vec R) : ‖B π s F‖ ≤ (Fintype.card K:ℝ) * ‖F‖ := by
  rw [B_def]
  apply (norm_sum_le _ _).trans
  trans ∑ _u : Kˣ, ‖F‖
  · refine sum_le_sum fun _ _ => ?_
    rw [T_norm]
    exact (P_norm π s _).trans_eq ((W_norm _).trans (D_norm π _ _))
  rw [sum_const,card_univ,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact_mod_cast Fintype.card_le_of_injective (fun a : Kˣ => (a:K)) Units.val_injective

lemma U_one_norm (h : hom F) : ‖U π 1 F‖ ≤ (Fintype.card K:ℝ) * ‖F‖ := by
  rw [U_rec π 0 h,sum_range_one,Nat.sub_self,zero_add,U_zero]
  exact B_norm π _ _

lemma U_two_norm (h : hom F) :
    ‖U π 2 F‖ ≤ (Fintype.card K:ℝ) * (1+Fintype.card K) * ‖F‖ := by
  rw [U_rec π 1 h,sum_range_succ,sum_range_one,U_zero]
  apply (norm_add_le _ _).trans
  refine (add_le_add (B_norm π _ _) ((B_norm π _ _).trans
    (mul_le_mul_of_nonneg_left (U_one_norm π h) (by positivity)))).trans_eq ?_
  ring

def cost (K : Type) [Fintype K] :=
  (Fintype.card K:ℝ) * (Fintype.card K * (1+(Fintype.card K:ℝ))) + Fintype.card K

lemma cost_ge (K : Type) [Field K] [Fintype K] : (Fintype.card K:ℝ) ≤ cost K :=
  le_add_of_nonneg_left (by positivity)

lemma cost_one (K : Type) [Field K] [Fintype K] : 1 ≤ cost K :=
  (show (1:ℝ) ≤ Fintype.card K by exact_mod_cast Fintype.card_pos).trans (cost_ge K)

lemma delta_zero (h : hom F) : ‖delta π 0 F‖ ≤ cost K * ‖F‖ := by
  rw [delta,zero_add,zero_add]
  apply (norm_sub_le _ _).trans
  rw [norm_smul, Complex.norm_natCast,cost,add_mul,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left ((A_norm _).trans (U_two_norm π h)) (by positivity))
    ((A_norm _).trans (U_one_norm π h))

variable {π} [Nontrivial R]

lemma AU_bound (hπ : Flat π) (n : ℕ) (h : Regular F) (ht : total F = 0) (hi : invariant π F) :
    ‖A (U π (n+1) F)‖ ≤ cost K * ‖F‖ := by
  induction n with
  | zero =>
    exact ((A_norm _).trans (U_one_norm π h.scale)).trans
      (mul_le_mul_of_nonneg_right (cost_ge K) (norm_nonneg _))
  | succ n ih =>
    have hd := (delta_le hπ n h ht hi).trans (delta_zero π h.scale)
    have he : (Fintype.card K:ℂ) • A (U π (n+2) F) = delta π n F + A (U π (n+1) F) :=
      (sub_add_cancel _ _).symm
    have hh := norm_add_le (delta π n F) (A (U π (n+1) F))
    rw [← he,norm_smul,Complex.norm_natCast] at hh
    have hq : (2:ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.one_lt_card
    exact le_of_mul_le_mul_left
      ((mul_le_mul_of_nonneg_right hq (norm_nonneg _)).trans
        ((hh.trans (add_le_add hd ih)).trans_eq (two_mul _).symm)) (by norm_num)

lemma U_invariant_bound (hπ : Flat π) (n : ℕ) (h : Regular F) (ht : total F = 0)
    (hi : invariant π F) :
    ‖U π n F‖ ≤ ((n:ℝ)+1) * cost K * ‖F‖ := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_add,one_mul,U_zero]
    exact le_mul_of_one_le_left (norm_nonneg _) (cost_one K)
  | succ n ih =>
    apply (U_sub_bound hπ n h.scale hi).trans
    exact (add_le_add (AU_bound hπ n h ht hi) ih).trans_eq (by push_cast; ring)

end DSWBlock.Plane

end

end zFlatBound

section zFlatBoth

/-! Combining the square-scaling invariant and orthogonal components. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R]
variable (π : K[X] →+* R) {F : Vec R}

def invariantPart (F : Vec R) := (Fintype.card Kˣ:ℂ)⁻¹ • Z π F

lemma DZ (u : Kˣ) (F : Vec R) : D π (u*u) (Z π F) = Z π F := by
  rw [Z_def,map_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun v => ?_
  rw [DD,mul_mul_mul_comm u u v v]
  rfl

lemma invariant_part (F : Vec R) : invariant π (invariantPart π F) := by
  intro u
  rw [invariantPart,map_smul,DZ]

lemma Z_remainder (F : Vec R) : Z π (F - invariantPart π F) = 0 := by
  rw [map_sub,(invariant_part π F).Z π,← card_unit,invariantPart,smul_inv_smul₀ (card_ne Kˣ),
    sub_self]

lemma Regular.part (h : Regular F) : Regular (invariantPart π F) := by
  rw [invariantPart,Z_def]
  exact (Regular.sum fun _ _ => h.D π _).smul _

variable [Fintype R]

lemma part_total (h : total F = 0) : total (invariantPart π F) = 0 := by
  simp only [invariantPart,Z_def,map_smul,map_sum,total_D,h,sum_const_zero,smul_zero]

lemma part_norm (F : Vec R) : ‖invariantPart π F‖ ≤ ‖F‖ := by
  rw [invariantPart,norm_smul,norm_inv,Complex.norm_natCast,Z_def,
    inv_mul_le_iff₀ (by positivity)]
  apply (norm_sum_le _ _).trans
  simp only [D_norm,sum_const,card_univ,nsmul_eq_mul,le_refl]

lemma remainder_norm (n : ℕ) (h : Regular F) :
    ‖U π n (F-invariantPart π F)‖ ≤ 2 * (Fintype.card K:ℝ) * ‖F‖ := by
  let G := F-invariantPart π F
  have hq : (1:ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos
  have h1 : ‖U π n G‖ ≤ (Fintype.card K:ℝ) * ‖G‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow]
    exact (U_sq_le π n (h.sub (h.part π)).scale (Z_remainder π F)).trans
      (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))
  apply h1.trans
  have he : ‖G‖ ≤ 2 * ‖F‖ :=
    (norm_sub_le _ _).trans ((add_le_add le_rfl (part_norm π F)).trans_eq (two_mul _).symm)
  rw [mul_assoc, mul_left_comm]
  exact mul_le_mul_of_nonneg_left he (by positivity)

theorem U_flat_bound [Nontrivial R] (hπ : Flat π) (n : ℕ) (h : Regular F) (ht : total F = 0) :
    ‖U π n F‖ ≤ ((n:ℝ)+1) * (3 * cost K) * ‖F‖ := by
  have h1 := U_invariant_bound hπ n (h.part π) (part_total π ht) (invariant_part π F)
  have h0 : 0 ≤ cost K := zero_le_one.trans (cost_one K)
  have hp := h1.trans (mul_le_mul_of_nonneg_left (part_norm π F) (by positivity))
  have h2 : F = F - invariantPart π F + invariantPart π F := (sub_add_cancel _ _).symm
  conv_lhs => rw [h2,map_add]
  apply (norm_add_le _ _).trans
  apply (add_le_add (remainder_norm π n h) hp).trans
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  nlinarith [cost_ge K,show 0 ≤ (n:ℝ) * cost K by positivity]

end DSWBlock.Plane

end

end zFlatBoth

section zWaveBase

/-! The starOp space at the zeroth vertex of the ray. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R]
variable (π : K[X] →+* R) {X Y : Vec R}

lemma Regular.add (h : Regular X) (g : Regular Y) : Regular (X+Y) := by
  simpa using h.sub (g.smul (-1))

def starOp : Op R :=
  LinearMap.id + (Fintype.card K:ℂ) • (P π 1 ∘ₗ W)

lemma starOp_def (F : Vec R) :
    starOp π F = F + (Fintype.card K:ℂ) • P π 1 (W F) := rfl

lemma starOp_regular (h : Regular X) : Regular (starOp π X) :=
  h.add ((h.W.P π 1).smul _)

lemma P_starOp (hp : P π 1 X = X) : P π 1 (starOp π X) = starOp π X := by
  rw [starOp_def,map_add,map_smul,PP,hp]

lemma PW_starOp (h : hom X) (hp : P π 1 X = X) (hi : invariant π X) :
    P π 1 (W (starOp π X)) = starOp π X := by
  rw [starOp_def,map_add,map_smul,map_add,map_smul,bruhat π h hp,hi.Z π,
    map_smul,map_smul,smul_inv_smul₀ (q_ne K)]
  module

variable [Fintype R]

omit [CommRing R] in
lemma real_re (X Y : Vec R) : ⟪X,Y⟫_ℝ = RCLike.re ⟪X,Y⟫_ℂ := by
  linarith only [norm_add_sq_real X Y,norm_add_sq (𝕜 := ℂ) X Y]

lemma P_real (s : ℕ) (X Y : Vec R) : ⟪P π s X,Y⟫_ℝ = ⟪X,P π s Y⟫_ℝ := by
  rw [real_re,real_re X,P_inner]

lemma W_real (X : Vec R) (hY : hom Y) : ⟪W X,Y⟫_ℝ = ⟪X,W Y⟫_ℝ := by
  rw [real_re,real_re X,W_inner X hY]

lemma W_of_PW (hp : P π 1 X = X) (hw : P π 1 (W X) = X) : W X = X := by
  have he : ⟪W X,X⟫_ℝ = ‖X‖^2 := by
    calc
      _ = ⟪W X,P π 1 X⟫_ℝ := by rw [hp]
      _ = _ := by rw [← P_real,hw,real_inner_self_eq_norm_sq]
  have h : ‖W X-X‖^2 = 0 := by rw [norm_sub_sq_real,W_norm,he]; ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h))

structure Root (X : Vec R) : Prop where
  regular : Regular X
  centered : total X = 0
  fix : P π 1 X = X
  flip : W X = X

lemma Root.add (h : Root π X) (g : Root π Y) : Root π (X+Y) where
  regular := h.regular.add g.regular
  centered := by rw [map_add,h.centered,g.centered,add_zero]
  fix := by rw [map_add,h.fix,g.fix]
  flip := by rw [map_add,h.flip,g.flip]

lemma Root.sub (h : Root π X) (g : Root π Y) : Root π (X-Y) where
  regular := h.regular.sub g.regular
  centered := by rw [map_sub,h.centered,g.centered,sub_zero]
  fix := by rw [map_sub,h.fix,g.fix]
  flip := by rw [map_sub,h.flip,g.flip]

lemma Root.starOp_self (h : Root π X) :
    starOp π X = ((Fintype.card K:ℂ)+1) • X := by
  rw [starOp_def,h.flip,h.fix,add_smul,one_smul,add_comm]

lemma Root.inner (h : Root π X) (Y : Vec R) :
    ⟪starOp π Y,X⟫_ℝ = ((Fintype.card K:ℝ)+1)*⟪Y,X⟫_ℝ := by
  rw [starOp_def,inner_add_left,← Complex.ofReal_natCast,Complex.coe_smul,
    real_inner_smul_left,P_real,h.fix,W_real _ h.regular.scale,h.flip]
  ring

lemma root_starOp (h : Regular X) (ht : total X = 0) (hp : P π 1 X = X)
    (hi : invariant π X) : Root π (starOp π X) where
  regular := starOp_regular π h
  centered := by rw [starOp_def,map_add,map_smul,total_P,total_W,ht,smul_zero,add_zero]
  fix := P_starOp π hp
  flip := W_of_PW π (P_starOp π hp) (PW_starOp π h.scale hp hi)

end DSWBlock.Plane

end

end zWaveBase

section zPotential

/-! A sufficient weighted inequality on one vector for positivity of the
whole energy on the half-line. -/

noncomputable section
open Polynomial Finset
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
variable (π : K[X] →+* R) {s n : ℕ} {X Y : Vec R}

def window (X : Vec R) (n : ℕ) : ℝ :=
  ∑ j ∈ range n, ‖P π (j+2) X‖^2 / (((j:ℝ)+1)*(j+2))

lemma window_succ (X : Vec R) (n : ℕ) :
    window π X (n+1) = window π X n + ‖P π (n+2) X‖^2 / (((n:ℝ)+1)*(n+2)) := by
  rw [window,sum_range_succ,window]

def Gap : Prop :=
  ∀ X : Vec R, Root π X → ∀ n : ℕ,
    ((Fintype.card K:ℝ)+1) * window π X n ≤ 2*‖X‖^2

def localCost (x : ℕ → Vec R) (s : ℕ) : ℝ :=
  ‖x (s+1)‖^2 - ⟪x s,x (s+1)⟫_ℝ

def waveEnergy (q : ℕ) (n : ℕ) (x : ℕ → Vec R) : ℝ :=
  ‖x 0‖^2 + ((q:ℝ)+1) * ∑ s ∈ range n, localCost x s

def EnergyPos : Prop :=
  ∀ x : ℕ → Vec R, Root π (x 0) → (∀ s, P π (s+1) (x s) = x s) →
    ∀ n, 0 ≤ waveEnergy (Fintype.card K) n x

omit [CommRing R] in
lemma potential_step (x y z : Vec R) {a : ℝ} (ha : 0 < a) :
    ((a+1)*‖x‖^2 - 2*⟪z,x⟫_ℝ) / a + ‖z‖^2 / (a*(a+1)) +
    2*(‖y‖^2 - ⟪x,y⟫_ℝ) ≥ ((a+2)*‖y‖^2 - 2*⟪z,y⟫_ℝ) / (a+1) := by
  have hu := real_inner_self_nonneg (x := (a+1) • x - a • y - z)
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,real_inner_comm x y,real_inner_comm z x,real_inner_comm z y] at hu
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at hu
  field_simp
  linarith only [hu]

omit [CommRing R] in
lemma potential_end (x z : Vec R) {a : ℝ} (ha : 0 < a) :
    0 ≤ ((a+1)*‖x‖^2 - 2*⟪z,x⟫_ℝ) / a + ‖z‖^2 / (a*(a+1)) := by
  simpa using potential_step x 0 z ha

lemma potential (x : ℕ → Vec R) (hx : ∀ j, P π (j+1) (x j) = x j) (n : ℕ) :
    (((n:ℝ)+2)*‖x (n+1)‖^2 - 2*⟪x 0,x (n+1)⟫_ℝ) / (n+1) ≤
      2*(∑ j ∈ range (n+1), localCost x j) + window π (x 0) n := by
  induction n with
  | zero =>
    simp [window,localCost]
    linarith
  | succ n ih =>
    have h1 : P π (n+2) (x (n+1)) = x (n+1) := hx (n+1)
    have h2 : P π (n+2) (x (n+2)) = x (n+2) := by
      calc
        _ = P π (n+2) (P π (n+3) (x (n+2))) := by rw [hx (n+2)]
        _ = _ := by rw [PP_le π (by omega),hx (n+2)]
    have hs := potential_step (x (n+1)) (x (n+2)) (P π (n+2) (x 0))
      (show (0:ℝ) < n+1 by positivity)
    rw [P_real,h1,P_real,h2, show (n:ℝ)+1+1 = n+2 by ring] at hs
    rw [window_succ,sum_range_succ,Nat.cast_succ,
      show (n:ℝ)+1+1 = n+2 by ring]
    unfold localCost at *
    linarith only [ih,hs]

lemma potential_nonneg (x : ℕ → Vec R) (hx : ∀ j, P π (j+1) (x j) = x j) (n : ℕ) :
    0 ≤ 2*(∑ j ∈ range n, localCost x j) + window π (x 0) n := by
  cases n with
  | zero => simp [window]
  | succ n =>
    have hs := potential_end (x (n+1)) (P π (n+2) (x 0))
      (show (0:ℝ) < n+1 by positivity)
    rw [P_real,hx (n+1), show (n:ℝ)+1+1 = n+2 by ring] at hs
    rw [window_succ]
    exact hs.trans (by rw [← add_assoc]; exact add_le_add (potential π x hx n) le_rfl)

theorem Gap.energy (hg : Gap π) : EnergyPos π := by
  intro x h hx n
  have h1 := mul_nonneg (show 0 ≤ (Fintype.card K:ℝ)+1 by positivity)
    (potential_nonneg π x hx n)
  rw [waveEnergy]
  linarith only [h1,hg _ h n]

end DSWBlock.Plane

end

end zPotential

section zEnergyForm

/-! Energy identities and the norm of a change at nonadjacent sites. -/

noncomputable section
open Polynomial Finset
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {R : Type} [Fintype R] {n j : ℕ} {x y : ℕ → Vec R}

lemma local_parallel (x y : ℕ → Vec R) (s : ℕ) :
    localCost (x+y) s + localCost (x-y) s = 2*localCost x s + 2*localCost y s := by
  simp only [localCost,Pi.add_apply,Pi.sub_apply,norm_add_sq_real,norm_sub_sq_real,
    inner_add_left,inner_add_right,inner_sub_left,inner_sub_right]
  ring

lemma wave_parallel (q n : ℕ) (x y : ℕ → Vec R) :
    waveEnergy q n (x+y) + waveEnergy q n (x-y) =
      2*waveEnergy q n x + 2*waveEnergy q n y := by
  have he := sum_congr (s₁ := range n) rfl (fun s _ => local_parallel x y s)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum] at he
  simp only [waveEnergy,Pi.add_apply,Pi.sub_apply,norm_add_sq_real,norm_sub_sq_real]
  linear_combination ((q:ℝ)+1) * he

lemma wave_single (q : ℕ) (hx : ∀ s, x s = 0 ∨ x (s+1) = 0) (hj : j ≤ n) :
    ‖x j‖^2 ≤ waveEnergy q n x := by
  have he (s) : localCost x s = ‖x (s+1)‖^2 := by
    rcases hx s with h|h <;> simp [localCost,h]
  simp_rw [waveEnergy,he]
  cases j with
  | zero => exact le_add_of_nonneg_right (by positivity)
  | succ j =>
    refine le_add_of_nonneg_of_le (sq_nonneg _) ?_
    apply le_trans _ (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left (by positivity)))
    exact single_le_sum (f := fun s => ‖x (s+1)‖^2) (fun _ _ => sq_nonneg _)
      (mem_range.mpr hj)

lemma diff_square (a b : Vec R) : ‖a‖^2-‖b‖^2 = ⟪a+b,a-b⟫_ℝ := by
  rw [inner_add_left,inner_sub_right,inner_sub_right,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,real_inner_comm a b]
  ring

lemma local_diff (he : y j = x j ∨ y (j+1) = x (j+1)) :
    localCost y j - localCost x j =
      ⟪y (j+1)+x (j+1)-x j,y (j+1)-x (j+1)⟫_ℝ - ⟪x (j+1),y j-x j⟫_ℝ := by
  rw [localCost,localCost,inner_sub_left,← diff_square]
  rcases he with h|h
  · rw [h,sub_self,inner_zero_right,inner_sub_right]
    ring
  · rw [h,sub_self,sub_self,inner_zero_right,inner_sub_right,real_inner_comm (y j),real_inner_comm (x j)]
    ring

lemma energy_extend (q : ℕ) (h : x (n+1) = 0) :
    waveEnergy q (n+1) x = waveEnergy q n x := by
  rw [waveEnergy,sum_range_succ,waveEnergy]
  simp [localCost,h]

end DSWBlock.Plane

end

end zEnergyForm

section zWaveIdentity

/-! The invariant part of the continued-fraction recurrence on a ray. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R]
variable (π : K[X] →+* R) (F : Vec R)

def ray (s n : ℕ) : Vec R :=
  ∑ t ∈ range (n+1), P π (n-t+1+s) (W (U π t F))

lemma ray_zero (s : ℕ) : ray π F s 0 = P π (s+1) (W F) := by
  rw [ray,sum_range_one,U_zero,zero_tsub,zero_add,add_comm]

lemma ray_succ (s n : ℕ) :
    ray π F s (n+1) = P π (s+1) (W (U π (n+1) F)) + ray π F (s+1) n := by
  rw [ray,sum_range_succ,tsub_self,zero_add,add_comm 1 s,add_comm]
  congr 1
  refine sum_congr rfl fun t ht => ?_
  rw [show n+1-t+1+s = n-t+1+(s+1) by have := mem_range.mp ht; omega]

lemma P_ray (s n : ℕ) : P π (s+1) (ray π F s n) = ray π F s n := by
  rw [ray,map_sum]
  exact sum_congr rfl fun _ _ => PP_le π (by omega) _

lemma ray_step (s n : ℕ) :
    ray π F (s+1) (n+1) + ray π F (s+1) n =
      P π (s+2) (ray π F s (n+1)) + ray π F (s+2) n := by
  rw [ray_succ,ray_succ π F s,map_add,P_ray π F (s+1),PP_ge π (by omega)]
  abel

def front (s : ℕ) : ℕ → Vec R
  | 0 => (Fintype.card K:ℂ) • ray π F s 0
  | n+1 => (Fintype.card K:ℂ) • ray π F s (n+1) - ray π F s n

lemma front_zero (s : ℕ) : front π F s 0 = (Fintype.card K:ℂ) • P π (s+1) (W F) := by
  rw [front,ray_zero]

lemma P_front (s n : ℕ) : P π (s+1) (front π F s n) = front π F s n := by
  cases n <;> simp only [front,map_smul,map_sub,P_ray]

lemma front_first (s : ℕ) : P π (s+2) (front π F s 0) = front π F (s+1) 0 := by
  rw [front_zero,front_zero,map_smul, PP_ge π (by omega)]

lemma front_step (s n : ℕ) :
    front π F (s+1) (n+1) + front π F (s+1) n =
      P π (s+2) (front π F s (n+1)) + front π F (s+2) n := by
  cases n with
  | zero =>
    simp only [front,map_sub,map_smul]
    have h := congrArg (fun X => (Fintype.card K:ℂ) • X) (ray_step π F s 0)
    simp only [smul_add] at h
    rw [ray_zero π F s,PP_ge π (by omega),← ray_zero π F (s+1)]
    linear_combination (norm := abel) h
  | succ n =>
    simp only [front,map_sub,map_smul]
    have h := congrArg (fun X => (Fintype.card K:ℂ) • X) (ray_step π F s (n+1))
    simp only [smul_add] at h
    linear_combination (norm := abel) h - ray_step π F s n

variable {F}

lemma U_ray (h : hom F) (hi : invariant π F) (n : ℕ) :
    U π (n+1) F = (Fintype.card K:ℂ) • ray π F 1 n - ray π F 0 n := by
  rw [U_rec π n h,ray,ray,smul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun t _ => B_invariant π _ (hi.U π h t)

lemma U_front (h : hom F) (hi : invariant π F) (n : ℕ) :
    (Fintype.card K:ℂ) • U π (n+2) F - U π (n+1) F =
      (Fintype.card K:ℂ) • front π F 1 (n+1) - front π F 0 (n+1) := by
  rw [U_ray π h hi, U_ray π h hi n,front,front]
  module

lemma front_root (h : hom F) (hi : invariant π F) (n : ℕ) :
    front π F 0 (n+1) = starOp π (U π (n+1) F) := by
  rw [front,ray_succ,starOp_def]
  conv_rhs => lhs; rw [U_ray π h hi]
  module

end DSWBlock.Plane

end

end zWaveIdentity
