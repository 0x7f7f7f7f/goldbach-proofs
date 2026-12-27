import Conjectures.Goldbach.AntoCubicOnesixnineAllspaceUniversalConjecture.MetricFacts
import Conjectures.Goldbach.AntoCubicOnesixnineAllspaceUniversalConjecture.WordLengths
import Mathlib

section

/-! Counting-measure Hilbert norms of vectors and rectangular complex matrices. -/
namespace Cubic169.Fock
open Finset Seven Matrix
open scoped Classical MatrixOrder Matrix.Norms.L2Operator BigOperators Matrix ComplexConjugate
noncomputable section

variable {H X K Y : Type*} [Fintype H] [Fintype X] [Fintype K]

def vecSq (u : H → ℂ) : ℝ := ∑ i, ‖u i‖^2

def hs (A : Matrix H X ℂ) : ℝ := ∑ j, vecSq (A.col j)

lemma vecSq_nn (u : H → ℂ) : 0 ≤ vecSq u := sum_nonneg fun _ _ => sq_nonneg _

lemma vecSq_zero : vecSq (0 : H → ℂ) = 0 := by simp [vecSq]

lemma vecSq_eq_zero {u : H → ℂ} (h : vecSq u = 0) : u = 0 := by
  funext i
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h i (mem_univ _)))

lemma vecSq_dot (u : H → ℂ) : star u ⬝ᵥ u = (vecSq u : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
    vecSq, Complex.ofReal_sum, Complex.ofReal_pow]

lemma vecSq_dot_re (u : H → ℂ) : (star u ⬝ᵥ u).re = vecSq u := by rw [vecSq_dot]; rfl

lemma vecSq_eq (u : H → ℂ) : vecSq u = ‖WithLp.toLp 2 u‖^2 :=
  (EuclideanSpace.norm_sq_eq (WithLp.toLp 2 u)).symm

lemma vecSq_smul (t : ℝ) (u : H → ℂ) : vecSq (t • u) = t^2 * vecSq u := by
  simp only [vecSq, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_sum]

lemma vecSq_csmul (t : ℂ) (u : H → ℂ) : vecSq (t • u) = ‖t‖^2 * vecSq u := by
  simp only [vecSq, Pi.smul_apply, norm_smul, mul_pow, mul_sum]

lemma vecSq_le (u : H → ℂ) (i : H) : ‖u i‖^2 ≤ vecSq u :=
  single_le_sum (f := fun j => ‖u j‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)

lemma vecSq_add (u v : H → ℂ) : vecSq (u+v) ≤ 2 * (vecSq u + vecSq v) := by
  rw [vecSq,vecSq,vecSq,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun i _ => ?_
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (u i) (v i)) 2).trans
    (by nlinarith only [sq_nonneg (‖u i‖ - ‖v i‖)])

lemma vecSq_sub (u v : H → ℂ) : vecSq (u-v) ≤ 2 * (vecSq u + vecSq v) := by
  simpa only [sub_eq_add_neg, vecSq, Pi.neg_apply, Cubic169.metric_neg] using vecSq_add u (-v)

lemma vecSq_sum (s : Finset Y) (g : Y → H → ℂ) :
    vecSq (∑ y ∈ s, g y) ≤ s.card * ∑ y ∈ s, vecSq (g y) := by
  unfold vecSq
  rw [sum_comm (s := s),mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Finset.sum_apply]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun y => ‖g y i‖)

lemma dot_young (u v : H → ℂ) : 2 * (star u ⬝ᵥ v).re ≤ vecSq u + vecSq v := by
  have h := vecSq_nn (u-v)
  rw [← vecSq_dot_re, star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    Complex.sub_re, Complex.sub_re, Complex.sub_re, vecSq_dot_re, vecSq_dot_re,
    Matrix.star_dotProduct v u, Complex.star_def, Complex.conj_re] at h
  linarith only [h]

lemma dot_bound (u v : H → ℂ) :
    (star u ⬝ᵥ v).re ^ 2 ≤ vecSq u * vecSq v := by
  have e : (star u ⬝ᵥ v).re ^ 2 ≤ ‖star u ⬝ᵥ v‖^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _
  rw [vecSq,vecSq]
  apply e.trans
  rw [dotProduct]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  simp only [Pi.star_apply,norm_mul,norm_star]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

lemma vecSq_mul [DecidableEq X] (A : Matrix H X ℂ) (u : X → ℂ) :
    vecSq (A *ᵥ u) ≤ ‖A‖^2 * vecSq u := by
  rw [vecSq_eq,vecSq_eq,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (l2_opNorm_mulVec A (WithLp.toLp 2 u)) 2

lemma vecSq_contract [DecidableEq X] {A : Matrix H X ℂ} (h : ‖A‖ ≤ 1) (u : X → ℂ) :
    vecSq (A *ᵥ u) ≤ vecSq u :=
  (vecSq_mul A u).trans (mul_le_of_le_one_left (vecSq_nn _) (pow_le_one₀ (norm_nonneg _) h))

lemma norm_contract [DecidableEq H] {A : Matrix H H ℂ} (h : 0 ≤ A ∧ A ≤ 1) :
    ‖A‖ ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg A h.1).mpr h.2

lemma norm_contract_sq [DecidableEq H] {A : Matrix H H ℂ} (h : 0 ≤ A ∧ A ≤ 1) :
    ‖A^2‖ ≤ 1 := by
  rw [sq]
  exact (norm_mul_le A A).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (norm_contract h)).trans (norm_contract h))

lemma mul_symm {A : Matrix H H ℂ} (h : A.IsHermitian) (u v : H → ℂ) :
    star (A *ᵥ u) ⬝ᵥ v = star u ⬝ᵥ (A *ᵥ v) := by
  rw [star_mulVec,h.eq,dotProduct_mulVec]

lemma mul_sq_symm [DecidableEq H] {A : Matrix H H ℂ} (h : A.IsHermitian) (u v : H → ℂ) :
    star u ⬝ᵥ (A^2 *ᵥ v) = star (A *ᵥ u) ⬝ᵥ (A *ᵥ v) := by
  rw [mul_symm h, mulVec_mulVec, sq]

lemma mul_sq_norm [DecidableEq H] {A : Matrix H H ℂ} (h : A.IsHermitian) (u : H → ℂ) :
    (star u ⬝ᵥ (A^2 *ᵥ u)).re = vecSq (A *ᵥ u) := by
  rw [mul_sq_symm h, vecSq_dot_re]

lemma mul_four_norm [DecidableEq H] {A : Matrix H H ℂ} (h : A.IsHermitian) (u : H → ℂ) :
    (star u ⬝ᵥ (A^4 *ᵥ u)).re = vecSq (A^2 *ᵥ u) := by
  rw [show A^4 = (A^2)^2 by noncomm_ring]
  exact mul_sq_norm (h.pow _) u

lemma mul_quad_le [DecidableEq H] (A : Matrix H H ℂ) (u : H → ℂ) :
    (star u ⬝ᵥ (A *ᵥ u)).re ≤ ‖A‖ * vecSq u := by
  have hh := (dot_bound u (A *ᵥ u)).trans
    (mul_le_mul_of_nonneg_left (vecSq_mul A u) (vecSq_nn u))
  exact le_of_sq_le_sq (hh.trans_eq (by ring)) (mul_nonneg (norm_nonneg _) (vecSq_nn u))

lemma hs_nn (A : Matrix H X ℂ) : 0 ≤ hs A := sum_nonneg fun _ _ => vecSq_nn _

lemma hs_zero : hs (0 : Matrix H X ℂ) = 0 := by simp [hs,vecSq_zero]

lemma hs_eq (A : Matrix H X ℂ) : hs A = ∑ i, ∑ j, ‖A i j‖^2 := by
  unfold hs vecSq
  exact sum_comm

lemma hs_one [DecidableEq H] : hs (1 : Matrix H H ℂ) = Fintype.card H := by
  have he (i : H) : (∑ j, ‖(1 : Matrix H H ℂ) i j‖^2) = 1 := by
    rw [sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  simp [hs_eq,he]

lemma hs_adj (A : Matrix H X ℂ) : hs Aᴴ = hs A := by
  rw [hs_eq]
  simp only [conjTranspose_apply,norm_star]
  rfl

lemma hs_smul (t : ℝ) (A : Matrix H X ℂ) : hs (t • A) = t^2 * hs A := by
  simp only [hs,col_smul,Pi.smul_apply,vecSq_smul,mul_sum]

lemma hs_add (A B : Matrix H X ℂ) : hs (A+B) ≤ 2 * (hs A + hs B) := by
  simp only [hs,col_add,Pi.add_apply,← sum_add_distrib,mul_sum]
  exact sum_le_sum fun _ _ => vecSq_add _ _

lemma hs_sub (A B : Matrix H X ℂ) : hs (A-B) ≤ 2 * (hs A + hs B) := by
  simp only [hs,col_sub,Pi.sub_apply,← sum_add_distrib,mul_sum]
  exact sum_le_sum fun _ _ => vecSq_sub _ _

lemma hs_sum (s : Finset Y) (f : Y → Matrix H X ℂ) :
    hs (∑ y ∈ s, f y) ≤ s.card * ∑ y ∈ s, hs (f y) := by
  simp only [hs,col_sum,Finset.sum_apply]
  rw [sum_comm (s := s),mul_sum]
  exact sum_le_sum fun j _ => vecSq_sum s (fun y => (f y).col j)

omit [Fintype H] [Fintype K] in
lemma col_mul_eq (A : Matrix H X ℂ) (B : Matrix X K ℂ) (k : K) :
    (A*B).col k = A *ᵥ (B.col k) := rfl

lemma hs_left [DecidableEq X] (A : Matrix H X ℂ) (B : Matrix X K ℂ) :
    hs (A*B) ≤ ‖A‖^2 * hs B := by
  simp only [hs,mul_sum]
  exact sum_le_sum fun j _ => vecSq_mul A (B.col j)

lemma hs_contract_left [DecidableEq X] {A : Matrix H X ℂ} (h : ‖A‖ ≤ 1)
    (B : Matrix X K ℂ) : hs (A*B) ≤ hs B :=
  (hs_left A B).trans (mul_le_of_le_one_left (hs_nn _) (pow_le_one₀ (norm_nonneg _) h))

lemma hs_contract_right [DecidableEq X] [DecidableEq K] (A : Matrix H X ℂ)
    {B : Matrix X K ℂ} (h : ‖B‖ ≤ 1) : hs (A*B) ≤ hs A := by
  rw [← hs_adj,conjTranspose_mul,← hs_adj A]
  exact hs_contract_left (by rwa [l2_opNorm_conjTranspose]) _

lemma hs_both [DecidableEq H] {A B : Matrix H H ℂ} (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1)
    (C : Matrix H H ℂ) : hs (A * C * Bᴴ) ≤ hs C :=
  (hs_contract_right _ (by rwa [l2_opNorm_conjTranspose])).trans (hs_contract_left ha C)

lemma hs_mul (A : Matrix H X ℂ) (B : Matrix X K ℂ) : hs (A*B) ≤ hs A * hs B := by
  rw [hs_eq,hs_eq A,hs,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [Matrix.mul_apply]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  simp only [norm_mul]
  exact sum_mul_sq_le_sq_mul_sq univ (fun j => ‖A i j‖) (fun j => ‖B j k‖)

lemma hs_mul_adj (A : Matrix H X ℂ) (B : Matrix K X ℂ) : hs (A*Bᴴ) ≤ hs A * hs B := by
  simpa only [hs_adj] using hs_mul A Bᴴ

lemma hs_trace (A : Matrix H X ℂ) :
    (hs A)^2 ≤ Fintype.card H * hs (A*Aᴴ) := by
  have he (i : H) : (A*Aᴴ) i i = (∑ j, ‖A i j‖^2 : ℝ) := by
    simp only [Matrix.mul_apply,conjTranspose_apply,Complex.star_def,Complex.mul_conj',
      Complex.ofReal_sum,Complex.ofReal_pow]
  rw [hs_eq A]
  have hv := sum_mul_sq_le_sq_mul_sq univ (fun _ : H => (1:ℝ)) (fun i => ∑ j, ‖A i j‖^2)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at hv
  apply hv.trans
  rw [hs_eq]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _)
  have hh := single_le_sum (f := fun j => ‖(A*Aᴴ) i j‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  rwa [he,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hh

end
end Cubic169.Fock

end

section

/-!
Realification of the weighted Gram estimates of Seven.Part005
(@zhengjieji, Apache-2.0). Repeating each row weight across the internal
coordinates leaves all constants independent of the block dimension.
-/
namespace Cubic169.Fock
open Finset Seven Matrix
open scoped Classical MatrixOrder Matrix.Norms.L2Operator BigOperators Matrix ComplexConjugate
noncomputable section

variable {H X Y I P : Type*}

def liftWeight (I : Type*) (w : Y → Y → ℝ) (y z : Y × I) := w y.1 z.1

variable [Fintype Y] [Fintype X] [Fintype H]

lemma positive_lift (I : Type*) [Fintype I] {w : Y → Y → ℝ} (h : PositiveWeight w) :
    PositiveWeight (liftWeight I w) := by
  refine ⟨fun _ _ => h.nonneg _ _,fun _ _ => h.symm _ _,?_⟩
  intro f
  apply (h.psd fun y => ∑ i, f (y,i)).trans_eq
  simp only [Fintype.sum_prod_type,liftWeight, sum_mul_sum]
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => sum_comm

def part (a b : Bool) (z : ℂ) : ℝ :=
  if a = b then z.re else if a then z.im else -z.im

lemma part_mul (a b : Bool) (u v : ℂ) :
    (∑ e, part a e u * part b e v) = part a b (u * conj v) := by
  cases a <;> cases b <;> simp [part, Complex.mul_re, Complex.mul_im]
  ring

lemma part_pair (u v : ℂ) :
    (∑ a, ∑ b, part a b u * part a b v) = 2 * (conj v * u).re := by
  simp [part,Complex.mul_re]
  ring

lemma part_sum (s : Finset I) (g : I → ℂ) (a b : Bool) :
    part a b (∑ i ∈ s, g i) = ∑ i ∈ s, part a b (g i) := by
  cases a <;> cases b <;> simp [part,Complex.re_sum,Complex.im_sum,sum_neg_distrib]

lemma part_smul (r : ℝ) (a b : Bool) (z : ℂ) :
    part a b (r • z) = r * part a b z := by
  cases a <;> cases b <;> simp [part,Complex.real_smul]

def flat (U : Y → Matrix H X ℂ) (i : Y × H × Bool) (j : X × Bool) :=
  part i.2.2 j.2 (U i.1 i.2.1 j.1)

omit [Fintype Y] [Fintype X] [Fintype H] in
lemma flat_add (U V : Y → Matrix H X ℂ) :
    flat (U+V) = flat U + flat V := by
  funext i j
  rcases i with ⟨y,i,a⟩
  rcases j with ⟨j,b⟩
  cases a <;> cases b <;> simp [flat,part]
  exact add_comm _ _

omit [Fintype Y] [Fintype X] [Fintype H] in
lemma flat_sum (s : Finset I) (U : I → Y → Matrix H X ℂ) :
    flat (∑ i ∈ s, U i) = ∑ i ∈ s, flat (U i) := by
  funext y x
  simp only [flat,Finset.sum_apply,Matrix.sum_apply,part_sum]

omit [Fintype Y] [Fintype H] in
lemma rowGram_flat (G U : Y → Matrix H X ℂ) (y z : Y) (i j : H) (a b : Bool) :
    rowGram (flat G) (flat U) (y,i,a) (z,j,b) =
      part a b ((G y*(U z)ᴴ) i j) := by
  simp only [rowGram, Fintype.sum_prod_type, flat, part_mul, Matrix.mul_apply,
    conjTranspose_apply, Complex.star_def, part_sum]

def energy (w : Y → Y → ℝ) (U : Y → Matrix H X ℂ) : ℝ :=
  ∑ y, ∑ z, w y z * hs (U y*(U z)ᴴ)

def test (w : Y → Y → ℝ) (G U : Y → Matrix H X ℂ) : ℝ :=
  ∑ y, ∑ z, w y z * ∑ j,
    (star ((U y * (U z)ᴴ).col j) ⬝ᵥ (G y * (U z)ᴴ).col j).re

lemma energy_nn {w : Y → Y → ℝ} (hw : ∀ y z, 0 ≤ w y z) (U : Y → Matrix H X ℂ) :
    0 ≤ energy w U :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (hw _ _) (hs_nn _)

lemma test_self (w : Y → Y → ℝ) (U : Y → Matrix H X ℂ) :
    test w U U = energy w U := by
  simp only [test,energy,vecSq_dot_re,hs]

lemma test_flat (w : Y → Y → ℝ) (G U : Y → Matrix H X ℂ) :
    gramTest (liftWeight (H × Bool) w) (flat G) (flat U) = 2 * test w G U := by
  unfold gramTest test
  rw [Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  simp only [Fintype.sum_prod_type (α₁ := Y) (α₂ := H × Bool), liftWeight]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  simp only [Fintype.sum_prod_type,rowGram_flat, ← mul_sum]
  rw [mul_left_comm 2]
  apply congrArg (w y z * ·)
  simp only [dotProduct, Complex.re_sum, Pi.star_apply,col_apply, Complex.star_def,mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => part_pair _ _

lemma energy_flat (w : Y → Y → ℝ) (U : Y → Matrix H X ℂ) :
    gramEnergy (liftWeight (H × Bool) w) (flat U) = 2 * energy w U := by
  rw [← test_self, ← test_flat]
  simp only [gramEnergy,gramMixed,gramTest,sq]

lemma energy_factor (w : Y → Y → ℝ) (U : Y → Matrix H X ℂ) (t : ℝ) :
    energy w (t • U) = t^4 * energy w U := by
  simp only [energy, Pi.smul_apply,conjTranspose_smul,star_trivial,Matrix.smul_mul,
    Matrix.mul_smul,hs_smul,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma energy_reduce [DecidableEq H] {w : Y → Y → ℝ} (hw : ∀ y z, 0 ≤ w y z)
    (U : Y → Matrix H X ℂ) (A : Y → Matrix H H ℂ) (ha : ∀ y, ‖A y‖ ≤ 1) :
    energy w (fun y => A y * U y) ≤ energy w U := by
  refine sum_le_sum fun y _ => sum_le_sum fun z _ =>
    mul_le_mul_of_nonneg_left ?_ (hw y z)
  rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (A y)]
  exact hs_both (ha y) (ha z) _

lemma energy_equation {w : Y → Y → ℝ} (hw : PositiveWeight w) (s : Finset I)
    (G Z : I → Y → Matrix H X ℂ) (U : Y → Matrix H X ℂ)
    {t d : ℝ} (ht : 0 ≤ t) (ht' : 12 * s.card * t ≤ 1)
    (hd : s.card * d ≤ t^3/4)
    (hz : ∀ p ∈ s, energy w (Z p) ≤ d * energy w U)
    (h : energy w U / 4 ≤ test w ((∑ p ∈ s, G p) + ∑ p ∈ s, Z p) U) :
    t^3 / 4 * energy w U ≤ ∑ p ∈ s, energy w (G p) := by
  have hs := gram_equation (positive_lift (H × Bool) hw) s
    (fun i => flat (G i)) (fun i => flat (Z i)) (flat U) ht ht' hd
  simp only [energy_flat,← flat_sum,← flat_add,test_flat,← mul_sum] at hs
  have hb (p) (hp : p ∈ s) : 2 * energy w (Z p) ≤ d * (2 * energy w U) :=
    (mul_le_mul_of_nonneg_left (hz _ hp) zero_le_two).trans_eq (by ring)
  linarith only [hs hb (by linarith only [h])]

section Match
variable [Fintype I] [DecidableEq I]

lemma gram_match {w : Y → Y → ℝ} (h : PositiveWeight w)
    (s : Y → I) (t : X → I) (U : Y → X → ℝ) :
    gramEnergy w (rowMatch s t U) ≤ gramEnergy w U := by
  apply le_trans _ (h.col_blocks t U)
  unfold gramEnergy gramMixed
  rw [sum_comm (s := (univ : Finset I))]
  refine sum_le_sum fun y _ => ?_
  rw [sum_comm (s := (univ : Finset I))]
  refine sum_le_sum fun z _ => ?_
  have hn (u : I) : 0 ≤ w y z *
      rowGram (colBlock t u U) (colBlock t u U) y z ^ 2 :=
    mul_nonneg (h.nonneg _ _) (sq_nonneg _)
  apply le_trans _ (single_le_sum (fun u _ => hn u) (mem_univ (s y)))
  by_cases hy : s z = s y
  · simp [rowGram,rowMatch,colBlock,hy]
  have hz : rowGram (rowMatch s t U) (rowMatch s t U) y z = 0 := by
    refine sum_eq_zero fun i _ => ?_
    by_cases hi : t i = s z
    · simp [rowMatch,hi,hy]
    simp [rowMatch,hi]
  rw [hz]
  simpa using hn (s y)

lemma gram_complement {w : Y → Y → ℝ} (h : PositiveWeight w)
    (s : Y → I) (t : X → I) (U : Y → X → ℝ) :
    gramEnergy w (U - rowMatch s t U) ≤ 16 * gramEnergy w U := by
  let M := rowMatch s t U
  let V := U - M
  have hU := h.test U V (1/2)
  have hM := h.test M V (-(1/2))
  have he : gramTest w U V - gramTest w M V = gramEnergy w V := by
    have hV : U = V + M := (sub_add_cancel U M).symm
    rw [hV, gramTest_add,add_sub_cancel_right]
    simp only [gramTest,gramEnergy,gramMixed,sq]
  change gramEnergy w V ≤ _
  have hm : gramEnergy w M ≤ gramEnergy w U := gram_match h s t U
  linarith only [hU,hM,he,hm]

def restrictMismatch (s : Y → I) (t : X → I) (U : Y → Matrix H X ℂ) :
    Y → Matrix H X ℂ :=
  fun y => Matrix.of fun i x => if t x = s y then 0 else U y i x

lemma energy_mismatch {w : Y → Y → ℝ} (h : PositiveWeight w)
    (s : Y → I) (t : X → I) (U : Y → Matrix H X ℂ) :
    energy w (restrictMismatch s t U) ≤ 16 * energy w U := by
  have he : flat (restrictMismatch s t U) = flat U -
      rowMatch (fun y => s y.1) (fun j => t j.1) (flat U) := by
    funext y j
    have h0 (a b : Bool) : part a b 0 = 0 := by cases a <;> cases b <;> simp [part]
    by_cases hy : t j.1 = s y.1 <;>
      simp [Pi.sub_apply,rowMatch,flat,restrictMismatch,hy,h0]
  have ht := gram_complement (positive_lift (H × Bool) h)
    (fun y => s y.1) (fun j => t j.1) (flat U)
  rw [← he, energy_flat, energy_flat] at ht
  linarith only [ht]

end Match

section Loss
variable (F : P → Type*) [∀ p, AddCommGroup (F p)] [Fintype P] [∀ p, Fintype (F p)]

def matchMean (p : P) (t : X → AddChar (F p) ℂ) (U : SieveRow F → Matrix H X ℂ) :
    SieveRow F → Matrix H X ℂ :=
  fun y => Matrix.of fun i x =>
    if t x = y p then mean F p (fun z => (U z).col x) y i else 0

omit [Fintype P] [Fintype X] [Fintype H] in
lemma flat_matchMean (p : P) (t : X → AddChar (F p) ℂ)
    (U : SieveRow F → Matrix H X ℂ) :
    flat (matchMean F p t U) = rowMatch (fun y => y.1 p) (fun j => t j.1)
      (Coordinate.average (fun y v => (rowWrite F p y.1 v, y.2)) (flat U)) := by
  funext y j
  by_cases hy : t j.1 = y.1 p
  · have he : mean F p (fun z => (U z).col j.1) y.1 y.2.1 =
        (Fintype.card (AddChar (F p) ℂ):ℝ)⁻¹ •
          ∑ v, U (rowWrite F p y.1 v) y.2.1 j.1 := by
      rw [mean,expect_apply, Fintype.expect_eq_sum_div_card, Complex.real_smul,
        Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_inv_mul]
      rfl
    simp only [flat,matchMean,of_apply,ite_eq_left hy,rowMatch,Coordinate.average,
      he,part_smul,part_sum]
  have h0 (a b : Bool) : part a b 0 = 0 := by cases a <;> cases b <;> simp [part]
  simp only [flat,matchMean,of_apply,ite_eq_right hy,rowMatch,h0]

lemma match_energy {p : P} {r : P → ℝ} (hr : ∀ i, 0 ≤ r i) (hr' : ∀ i, r i ≤ 1)
    (hq : 1 ≤ (Fintype.card (F p):ℝ) * r p ^ 2)
    {J : Finset P} (hp : p ∈ J) (t : X → AddChar (F p) ℂ)
    (U : SieveRow F → Matrix H X ℂ) :
    (Fintype.card (F p):ℝ) * energy (rowWeight F r J) (matchMean F p t U) ≤
      energy (rowWeight F r J) U := by
  let write (y : SieveRow F × H × Bool) (v : AddChar (F p) ℂ) :=
    (rowWrite F p y.1 v, y.2)
  have hw : Coordinate (fun y : SieveRow F × H × Bool => y.1 p) write :=
    ⟨fun y v => (row_coordinate F p).read _ _, fun y => by simp [write,(row_coordinate F p).same],
      fun y v u => by simp [write,(row_coordinate F p).last]⟩
  have ht := hw.match_loss
    (positive_lift (H × Bool) (row_weight_psd F hr hr' (J.erase p)))
    (fun y z u v => row_weight_free F (notMem_erase p J) r y.1 z.1 u v)
    (fun j => t j.1) (flat U) (sq_nonneg (r p)) (pow_le_one₀ (hr p) (hr' p))
    (by rwa [AddChar.card_eq]) (fun _ => 1) (fun _ => by simp)
  have hl : Coordinate.link (fun y : SieveRow F × H × Bool => y.1 p) (r p ^ 2)
      (liftWeight (H × Bool) (rowWeight F r (J.erase p))) =
      liftWeight (H × Bool) (rowWeight F r J) := by
    have hh := row_weight_insert F (notMem_erase p J) r
    rw [insert_erase hp] at hh
    rw [hh]
    rfl
  have hone (B : SieveRow F × H × Bool → X × Bool → ℝ) :
      rowFactor (fun _ => 1) B = B := by funext _ _; simp [rowFactor]
  rw [hone,hl,AddChar.card_eq,← flat_matchMean,energy_flat,energy_flat] at ht
  rw [mul_left_comm] at ht
  exact le_of_mul_le_mul_left ht (by norm_num)

end Loss


end
end Cubic169.Fock

end

section

/-!
The square norm is written using ordinary row functions. The averaging
projection is symmetric for counting measure, including complex blocks.
-/
namespace Cubic169.Fock
open Finset Seven Matrix
open scoped Classical MatrixOrder Matrix.Norms.L2Operator BigOperators Matrix ComplexConjugate
noncomputable section

variable {Y H X P Γ : Type*} [Fintype H] [Fintype Y]

def rSq (u : Y → H → ℂ) : ℝ := ∑ y, vecSq (u y)
def rDot (u v : Y → H → ℂ) : ℂ := ∑ y, star (u y) ⬝ᵥ v y

lemma rSq_nn (u : Y → H → ℂ) : 0 ≤ rSq u := sum_nonneg fun _ _ => vecSq_nn _

lemma rSq_eq_zero {u : Y → H → ℂ} (h : rSq u = 0) : u = 0 :=
  funext fun y => vecSq_eq_zero ((sum_eq_zero_iff_of_nonneg
    (fun _ _ => vecSq_nn _)).mp h y (mem_univ _))

lemma rSq_dot (u : Y → H → ℂ) : rDot u u = (rSq u : ℂ) := by
  simp only [rDot,vecSq_dot,rSq,Complex.ofReal_sum]

lemma rSq_dot_re (u : Y → H → ℂ) : (rDot u u).re = rSq u := by rw [rSq_dot]; rfl

lemma rSq_smul (t : ℝ) (u : Y → H → ℂ) : rSq (t • u) = t^2 * rSq u := by
  simp only [rSq,Pi.smul_apply,vecSq_smul,mul_sum]

lemma rSq_sub (u v : Y → H → ℂ) : rSq (u-v) ≤ 2*(rSq u + rSq v) := by
  simp only [rSq,Pi.sub_apply,← sum_add_distrib,mul_sum]
  exact sum_le_sum fun _ _ => vecSq_sub _ _

lemma rSq_add (u v : Y → H → ℂ) : rSq (u+v) ≤ 2*(rSq u + rSq v) := by
  simp only [rSq,Pi.add_apply,← sum_add_distrib,mul_sum]
  exact sum_le_sum fun _ _ => vecSq_add _ _

lemma rSq_sum (s : Finset X) (f : X → Y → H → ℂ) :
    rSq (∑ x ∈ s, f x) ≤ s.card * ∑ x ∈ s, rSq (f x) := by
  simp only [rSq,Finset.sum_apply]
  rw [sum_comm (s := s),mul_sum]
  exact sum_le_sum fun y _ => vecSq_sum s (fun x => f x y)

lemma rDot_re (u v : Y → H → ℂ) :
    (rDot u v).re = ∑ y, (star (u y) ⬝ᵥ v y).re := Complex.re_sum _ _

lemma rDot_add (u v w : Y → H → ℂ) : rDot u (v+w) = rDot u v + rDot u w := by
  simp only [rDot,Pi.add_apply,dotProduct_add,sum_add_distrib]

lemma rDot_sub (u v w : Y → H → ℂ) : rDot u (v-w) = rDot u v - rDot u w := by
  simp only [rDot,Pi.sub_apply,dotProduct_sub,sum_sub_distrib]

lemma rDot_sum (u : Y → H → ℂ) (s : Finset X) (v : X → Y → H → ℂ) :
    rDot u (∑ x ∈ s, v x) = ∑ x ∈ s, rDot u (v x) := by
  simp only [rDot,Finset.sum_apply,dotProduct_sum]
  exact sum_comm

lemma rDot_smul (u v : Y → H → ℂ) (t : ℝ) :
    rDot u (t • v) = t • rDot u v := by
  simp only [rDot,Pi.smul_apply,dotProduct_smul,smul_sum]

lemma rDot_flip (u v : Y → H → ℂ) : rDot u v = conj (rDot v u) := by
  simp only [rDot,map_sum]
  exact sum_congr rfl fun _ _ => Matrix.star_dotProduct _ _

lemma rDot_bound (u v : Y → H → ℂ) : (rDot u v).re ^ 2 ≤ rSq u * rSq v := by
  simpa only [rDot,dotProduct,rSq,vecSq,Fintype.sum_prod_type,Pi.star_apply] using
    dot_bound (fun i : Y × H => u i.1 i.2) (fun i : Y × H => v i.1 i.2)

lemma rDot_ext {u v w : Y → H → ℂ} (h : ∀ y, u y ≠ 0 → v y = w y) :
    rDot u v = rDot u w := by
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : u y = 0
  · simp [hy]
  rw [h y hy]

lemma rSq_bound_of_lower {u v w : Y → H → ℂ}
    (hl : rSq u / 2 ≤ (rDot u v).re)
    (h : ∀ y, u y ≠ 0 → v y = w y) :
    rSq u ≤ 4 * rSq w := by
  rw [rDot_ext h] at hl
  rcases (rSq_nn u).eq_or_lt with hu|hu
  · rw [← hu]
    exact mul_nonneg (by norm_num) (rSq_nn _)
  have he := (pow_le_pow_left₀ (by positivity) hl 2).trans (rDot_bound u w)
  apply le_of_mul_le_mul_left _ hu
  nlinarith only [he]

variable (F : P → Type*) [∀ p, AddCommGroup (F p)] [Fintype P] [∀ p, Fintype (F p)]

section Mean
omit [Fintype P] [Fintype H]

lemma mean_eq (p : P) (u : SieveRow F → H → ℂ) (y : SieveRow F) :
    mean F p u y = (Fintype.card (F p):ℝ)⁻¹ • ∑ v, u (rowWrite F p y v) := by
  funext i
  rw [mean,expect_apply,Fintype.expect_eq_sum_div_card, AddChar.card_eq,
    Pi.smul_apply,Finset.sum_apply, Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,
    div_eq_inv_mul]

lemma mean_const_eq (p : P) (u : SieveRow F → H → ℂ) (y : SieveRow F)
    (v : AddChar (F p) ℂ) : mean F p u (rowWrite F p y v) = mean F p u y := by
  simp only [mean,(row_coordinate F p).last]

lemma mean_fixed (p : P) {u : SieveRow F → H → ℂ}
    (h : ∀ y v, u (rowWrite F p y v) = u y) : mean F p u = u := by
  funext y
  simp only [mean,h,Fintype.expect_const]

lemma mean_twice (p : P) (u : SieveRow F → H → ℂ) :
    mean F p (mean F p u) = mean F p u :=
  mean_fixed F p (mean_const_eq F p u)

lemma mean_add (p : P) (u v : SieveRow F → H → ℂ) :
    mean F p (u+v) = mean F p u + mean F p v := by
  funext y
  simp only [mean,Pi.add_apply,expect_add_distrib]

lemma mean_sub (p : P) (u v : SieveRow F → H → ℂ) :
    mean F p (u-v) = mean F p u - mean F p v := by
  funext y
  simp only [mean,Pi.sub_apply,expect_sub_distrib]

lemma mean_smul (p : P) (t : ℂ) (u : SieveRow F → H → ℂ) :
    mean F p (t • u) = t • mean F p u := by
  funext y
  simp only [mean_eq,Pi.smul_apply,← smul_sum]
  exact smul_comm _ _ _

lemma mean_re (p : P) (u : SieveRow F → H → ℂ) (y : SieveRow F) (i : H) :
    (mean F p u y i).re = rowAverage F p (fun z => (u z i).re) y := by
  simp only [mean_eq,Pi.smul_apply,Finset.sum_apply,rowAverage,Coordinate.mean,
    Complex.real_smul,Complex.re_ofReal_mul, Complex.re_sum,AddChar.card_eq]

lemma mean_im (p : P) (u : SieveRow F → H → ℂ) (y : SieveRow F) (i : H) :
    (mean F p u y i).im = rowAverage F p (fun z => (u z i).im) y := by
  simp only [mean_eq,Pi.smul_apply,Finset.sum_apply,rowAverage,Coordinate.mean,
    Complex.real_smul,Complex.im_ofReal_mul, Complex.im_sum,AddChar.card_eq]

lemma mean_shift (p : P) (u : SieveRow F → H → ℂ) (a y : SieveRow F) :
    mean F p (fun x => u (x-a)) y = mean F p u (y-a) := by
  rw [mean_eq,mean_eq]
  apply congrArg (_ • ·)
  exact Fintype.sum_equiv (Equiv.subRight (a p)) _ _ fun _ => by rw [rowWrite_sub]; rfl

end Mean

omit [Fintype P] in
lemma mean_factor (p : P) {A : SieveRow F → Matrix H H ℂ}
    (h : ∀ y v, A (rowWrite F p y v) = A y) (u : SieveRow F → H → ℂ) (y : SieveRow F) :
    mean F p (fun z => A z *ᵥ u z) y = A y *ᵥ mean F p u y := by
  simp only [mean_eq,h,mulVec_smul,mulVec_sum]

lemma mean_symmetric (p : P) (u v : SieveRow F → H → ℂ) :
    rDot u (mean F p v) = rDot (mean F p u) v := by
  simp only [rDot,mean_eq,dotProduct_smul,dotProduct_sum,star_smul,star_trivial,
    star_sum,smul_dotProduct,sum_dotProduct,← smul_sum]
  apply congrArg (_ • ·)
  rw [← Fintype.sum_prod_type',← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (row_coordinate F p).swap _ _ fun x => ?_
  simp only [Coordinate.swap,Equiv.coe_fn_mk,(row_coordinate F p).last,(row_coordinate F p).same]

lemma mean_dot (p : P) (u v : SieveRow F → H → ℂ) :
    rDot u (mean F p v) = rDot (mean F p u) (mean F p v) := by
  rw [← mean_symmetric,mean_twice]

lemma mean_contract (p : P) (u : SieveRow F → H → ℂ) :
    rSq (mean F p u) ≤ rSq u := by
  have hh := rDot_bound u (mean F p u)
  rw [mean_dot, rSq_dot_re] at hh
  rcases (rSq_nn (mean F p u)).eq_or_lt with ha|ha
  · rw [← ha]
    exact rSq_nn _
  apply le_of_mul_le_mul_right _ ha
  rwa [← sq]

variable [DecidableEq H]

/-- A multiplier following the averaging projection in each coordinate. -/
def row (d : SieveRow F → Matrix H H ℂ) (c : ℝ)
    (b : P → SieveRow F → Matrix H H ℂ) (u : SieveRow F → H → ℂ) :
    SieveRow F → H → ℂ :=
  fun y => d y *ᵥ u y + c • ∑ p, (b p y)^2 *ᵥ mean F p u y

def rowFixed (b : P → SieveRow F → Matrix H H ℂ) :=
  ∀ p y v, b p (rowWrite F p y v) = b p y

def rowBound (a : ℝ) (d : SieveRow F → Matrix H H ℂ) (c : ℝ)
    (b : P → SieveRow F → Matrix H H ℂ) : Prop :=
  ∀ u, (∀ y, u y ≠ 0 → bill F (rowActive F y) ≤ a) →
    rSq u / 2 ≤ (rDot u (row F d c b u)).re

variable (d : SieveRow F → Matrix H H ℂ) (c : ℝ) (b : P → SieveRow F → Matrix H H ℂ)

lemma row_add (u v : SieveRow F → H → ℂ) :
    row F d c b (u+v) = row F d c b u + row F d c b v := by
  funext y
  simp only [row,Pi.add_apply,mulVec_add,mean_add,sum_add_distrib,smul_add]
  abel

lemma row_sub (u v : SieveRow F → H → ℂ) :
    row F d c b (u-v) = row F d c b u - row F d c b v := by
  funext y
  simp only [row,Pi.sub_apply,mulVec_sub,mean_sub,sum_sub_distrib,smul_sub]
  abel

lemma row_smul (t : ℂ) (u : SieveRow F → H → ℂ) :
    row F d c b (t • u) = t • row F d c b u := by
  funext y
  simp only [row,Pi.smul_apply,mulVec_smul,mean_smul,← smul_sum,smul_add]
  rw [smul_comm c t]

def rowLin : (SieveRow F → H → ℂ) →ₗ[ℂ] (SieveRow F → H → ℂ) where
  toFun := row F d c b
  map_add' := row_add F d c b
  map_smul' := row_smul F d c b

lemma row_sum (s : Finset X) (u : X → SieveRow F → H → ℂ) :
    row F d c b (∑ x ∈ s, u x) = ∑ x ∈ s, row F d c b (u x) :=
  map_sum (rowLin F d c b) u s

lemma row_bilin (h : rowFixed F b) (hh : ∀ p y, (b p y).IsHermitian)
    (u v : SieveRow F → H → ℂ) :
    rDot u (row F d c b v) =
      (∑ y, star (u y) ⬝ᵥ (d y *ᵥ v y)) +
      c • ∑ p, rDot (fun y => b p y *ᵥ mean F p u y) (fun y => b p y *ᵥ mean F p v y) := by
  have he (p : P) :
      (∑ y, star (u y) ⬝ᵥ ((b p y)^2 *ᵥ mean F p v y)) =
      rDot (fun y => b p y *ᵥ mean F p u y) (fun y => b p y *ᵥ mean F p v y) := by
    have hp := mean_dot F p (fun y => b p y *ᵥ u y) (fun y => b p y *ᵥ v y)
    simp only [rDot,mean_factor F p (h p)] at hp
    simpa only [rDot,mul_sq_symm (hh p _)] using hp
  simp only [rDot,row,dotProduct_add,dotProduct_smul,dotProduct_sum,sum_add_distrib,
    ← smul_sum]
  congr 2
  rw [sum_comm]
  exact sum_congr rfl fun p _ => he p

lemma row_symmetric (hd : ∀ y, (d y).IsHermitian)
    (h : rowFixed F b) (hh : ∀ p y, (b p y).IsHermitian)
    (u v : SieveRow F → H → ℂ) :
    rDot u (row F d c b v) = rDot (row F d c b u) v := by
  rw [rDot_flip _ v,row_bilin F d c b h hh,row_bilin F d c b h hh]
  simp only [map_add,map_sum,Complex.real_smul,map_mul,Complex.conj_ofReal]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine sum_congr rfl fun y _ => ?_
    rw [← mul_symm (hd y)]
    exact Matrix.star_dotProduct _ _
  exact congrArg ((c:ℂ) * ·) (sum_congr rfl fun _ _ => rDot_flip _ _)

lemma row_form (h : rowFixed F b) (hh : ∀ p y, (b p y).IsHermitian)
    (u : SieveRow F → H → ℂ) :
    (rDot u (row F d c b u)).re =
      (∑ y, (star (u y) ⬝ᵥ (d y *ᵥ u y)).re) +
      c * ∑ p, ∑ y, vecSq (b p y *ᵥ mean F p u y) := by
  rw [row_bilin F d c b h hh]
  simp only [Complex.add_re,Complex.re_sum,Complex.real_smul,Complex.re_ofReal_mul,
    rSq_dot_re,rSq]

lemma row_form_weight (u : SieveRow F → H → ℂ) (t : SieveRow F → ℝ)
    (hh : ∀ p y, (b p y).IsHermitian) :
    (∑ y, t y ^ 2 * (star (u y) ⬝ᵥ row F d c b u y).re) =
      (∑ y, (star (t y • u y) ⬝ᵥ (d y *ᵥ (t y • u y))).re) +
      c * ∑ p, ∑ y, t y ^ 2 *
        (star (b p y *ᵥ u y) ⬝ᵥ (b p y *ᵥ mean F p u y)).re := by
  have he (y : SieveRow F) : t y ^ 2 * (star (u y) ⬝ᵥ row F d c b u y).re =
      (star (t y • u y) ⬝ᵥ (d y *ᵥ (t y • u y))).re +
      c * ∑ p, t y ^ 2 * (star (b p y *ᵥ u y) ⬝ᵥ (b p y *ᵥ mean F p u y)).re := by
    simp only [row,dotProduct_add,dotProduct_smul,dotProduct_sum,star_smul,star_trivial,
      mulVec_smul,smul_dotProduct,Complex.real_smul,Complex.re_ofReal_mul,Complex.add_re,
      Complex.re_sum,← mul_sum,mul_sq_symm (hh _ y)]
    ring
  simp only [he,sum_add_distrib]
  rw [← mul_sum, sum_comm (s := (univ : Finset (SieveRow F))) (t := (univ : Finset P))]


end
end Cubic169.Fock

end

section

/-! Testing the row equation after the weighted change of scale.
The scalar skew estimate is Seven.row_average_skew (@zhengjieji). -/
namespace Cubic169.Fock
open Finset Seven Matrix
open scoped Classical MatrixOrder Matrix.Norms.L2Operator BigOperators Matrix ComplexConjugate
noncomputable section

variable {P X H : Type*} (F : P → Type*) [∀ p, AddCommGroup (F p)]
  [Fintype P] [∀ p, Fintype (F p)]

lemma component_skew {p : P} {r : P → ℝ} (hr : 0 ≤ r p) (hr' : r p ≤ 1)
    {ε : ℝ} (he : 0 ≤ ε) (hq : 1 ≤ ε^2 * Fintype.card (F p) * r p ^ 2)
    (J : Finset P) (z : SieveRow F) (u : SieveRow F → H → ℂ) (i : H) :
    (∑ y, ‖mean F p (fun x => rowRoot F r J x z • u x) y i‖^2) ≤
      (∑ y, rowWeight F r J y z * (conj (u y i) * mean F p u y i).re) +
      (if p ∈ J then ε else 0) * ∑ y, ‖(rowRoot F r J y z • u y) i‖^2 := by
  have h1 := row_average_skew F hr hr' he hq J z (fun x => (u x i).re)
  have h2 := row_average_skew F hr hr' he hq J z (fun x => (u x i).im)
  rw [row_avg_inner] at h1 h2
  simp only [Complex.sq_norm,Complex.normSq_apply,mean_re,mean_im,Pi.smul_apply,
    Complex.real_smul,Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.im_ofReal_mul,Complex.mul_re,
    Complex.conj_re,Complex.conj_im,neg_mul,sub_neg_eq_add,mul_add,← mul_assoc,
    sum_add_distrib]
  simp only [sq,← mul_assoc] at h1 h2
  linarith only [h1,h2]

variable [Fintype H] [DecidableEq H]

omit [DecidableEq H] in
lemma vector_skew {p : P} {r : P → ℝ} (hr : 0 ≤ r p) (hr' : r p ≤ 1)
    {ε : ℝ} (he : 0 ≤ ε) (hq : 1 ≤ ε^2 * Fintype.card (F p) * r p ^ 2)
    (J : Finset P) (z : SieveRow F) (u : SieveRow F → H → ℂ) :
    (∑ y, vecSq (mean F p (fun x => rowRoot F r J x z • u x) y)) ≤
      (∑ y, rowWeight F r J y z * (star (u y) ⬝ᵥ mean F p u y).re) +
      (if p ∈ J then ε else 0) * ∑ y, vecSq (rowRoot F r J y z • u y) := by
  have h := sum_le_sum (s := univ) fun i _ => component_skew F hr hr' he hq J z u i
  rw [sum_add_distrib,← mul_sum] at h
  simp only [vecSq,dotProduct,Pi.star_apply,Complex.star_def,Complex.re_sum,mul_sum]
  simp only [mul_sum] at h
  simp_rw [sum_comm (s := (univ : Finset H)) (t := (univ : Finset (SieveRow F)))] at h
  exact h

lemma penalty_skew {p : P} {r : P → ℝ} (hr : 0 ≤ r p) (hr' : r p ≤ 1)
    {ε : ℝ} (he : 0 ≤ ε) (hq : 1 ≤ ε^2 * Fintype.card (F p) * r p ^ 2)
    (J : Finset P) (z : SieveRow F) (u : SieveRow F → H → ℂ)
    (A : SieveRow F → Matrix H H ℂ) (ha : ∀ y, ‖A y‖ ≤ 1)
    (hc : ∀ y v, A (rowWrite F p y v) = A y) :
    (∑ y, vecSq (A y *ᵥ mean F p (fun x => rowRoot F r J x z • u x) y)) ≤
      (∑ y, rowRoot F r J y z ^ 2 *
        (star (A y *ᵥ u y) ⬝ᵥ A y *ᵥ mean F p u y).re) +
      (if p ∈ J then ε else 0) * ∑ y, vecSq (rowRoot F r J y z • u y) := by
  have ht := vector_skew F hr hr' he hq J z (fun y => A y *ᵥ u y)
  have hrw (x : SieveRow F) : rowRoot F r J x z • (A x *ᵥ u x) =
      A x *ᵥ (rowRoot F r J x z • u x) := (mulVec_smul _ _ _).symm
  simp only [hrw,mean_factor F p hc,rowWeight] at ht
  exact ht.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => vecSq_contract (ha y) _)
      (by split <;> positivity)))

variable {d : SieveRow F → Matrix H H ℂ} {c a : ℝ} {b : P → SieveRow F → Matrix H H ℂ}

lemma weighted_lower (hc : 0 ≤ c) (hb : rowFixed F b) (hh : ∀ p y, (b p y).IsHermitian)
    (hn : ∀ p y, ‖b p y‖ ≤ 1) {r : P → ℝ} (hr : ∀ p, 0 ≤ r p) (hr' : ∀ p, r p ≤ 1)
    {ε : ℝ} (he : 0 ≤ ε) (hq : ∀ p, 1 ≤ ε^2 * Fintype.card (F p) * r p ^ 2)
    {J : Finset P} (hsmall : c * J.card * ε ≤ 1/4)
    (hl : rowBound F a d c b) (z : SieveRow F) (u : SieveRow F → H → ℂ)
    (hs : ∀ y, u y ≠ 0 → bill F (rowActive F y) ≤ a) :
    (∑ y, rowWeight F r J y z * vecSq (u y)) / 4 ≤
      ∑ y, rowWeight F r J y z * (star (u y) ⬝ᵥ row F d c b u y).re := by
  let t (y : SieveRow F) := rowRoot F r J y z
  have hu := hl (fun y => t y • u y) (fun y h => hs y (fun e => h (by rw [e,smul_zero])))
  rw [row_form F d c b hb hh] at hu
  have hp := sum_le_sum (s := univ) fun p _ =>
    penalty_skew F (hr p) (hr' p) he (hq p) J z u (b p) (hn p) (hb p)
  rw [sum_add_distrib,← sum_mul,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,
    nsmul_eq_mul] at hp
  have hpos := rSq_nn (fun y => t y • u y)
  change (∑ y, t y^2 * vecSq (u y)) / 4 ≤
    ∑ y, t y^2 * (star (u y) ⬝ᵥ row F d c b u y).re
  rw [row_form_weight F d c b u t hh]
  simp_rw [← vecSq_smul]
  dsimp only [rSq,t] at hu hpos ⊢
  linarith only [hu,mul_le_mul_of_nonneg_left hp hc,mul_le_mul_of_nonneg_right hsmall hpos]

variable [Fintype X]

omit [Fintype P] [Fintype H] [DecidableEq H] [∀ p, Fintype (F p)] in
lemma gram_column (U : SieveRow F → Matrix H X ℂ) (A : Matrix H X ℂ) (j : H) :
    (fun y => (U y * Aᴴ).col j) =
      ∑ x, conj (A j x) • fun y => (U y).col x := by
  funext y i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,col_apply,
    Matrix.mul_apply,conjTranspose_apply,Complex.star_def,mul_comm]

lemma gram_applied (U V : SieveRow F → Matrix H X ℂ) (A : Matrix H X ℂ) (j : H)
    (y : SieveRow F)
    (hop : ∀ x, row F d c b (fun w => (U w).col x) y = (V y).col x) :
    row F d c b (fun w => (U w * Aᴴ).col j) y = (V y * Aᴴ).col j := by
  have he := congrFun (gram_column F V A j) y
  rw [gram_column,row_sum,he]
  simp only [Finset.sum_apply,row_smul,Pi.smul_apply,hop]

lemma weighted_test (hc : 0 ≤ c) (hb : rowFixed F b) (hh : ∀ p y, (b p y).IsHermitian)
    (hn : ∀ p y, ‖b p y‖ ≤ 1) {r : P → ℝ} (hr : ∀ p, 0 ≤ r p) (hr' : ∀ p, r p ≤ 1)
    {ε : ℝ} (he : 0 ≤ ε) (hq : ∀ p, 1 ≤ ε^2 * Fintype.card (F p) * r p ^ 2)
    {J : Finset P} (hsmall : c * J.card * ε ≤ 1/4)
    (hl : rowBound F a d c b) (U V : SieveRow F → Matrix H X ℂ)
    (hs : ∀ y, U y ≠ 0 → bill F (rowActive F y) ≤ a)
    (hop : ∀ y, U y ≠ 0 → ∀ x, row F d c b (fun w => (U w).col x) y = (V y).col x) :
    energy (rowWeight F r J) U / 4 ≤ test (rowWeight F r J) V U := by
  have hbnd (z : SieveRow F) (j : H) :
      (∑ y, rowWeight F r J y z * vecSq ((U y * (U z)ᴴ).col j)) / 4 ≤
      ∑ y, rowWeight F r J y z *
        (star ((U y * (U z)ᴴ).col j) ⬝ᵥ (V y * (U z)ᴴ).col j).re := by
    let u := fun w => (U w * (U z)ᴴ).col j
    have ht (y) (hy : u y ≠ 0) : U y ≠ 0 := fun h0 => hy (by simp [u,h0])
    have hm := weighted_lower F hc hb hh hn hr hr' he hq hsmall hl z u
      (fun y hy => hs y (ht y hy))
    apply hm.trans_eq
    refine sum_congr rfl fun y _ => ?_
    change _ = _ * (star (u y) ⬝ᵥ _).re
    by_cases hy : u y = 0
    · simp [hy]
    rw [show row F d c b u y = _ from gram_applied F U V (U z) j y (hop y (ht y hy))]
  unfold energy test Cubic169.Fock.hs
  rw [sum_comm,Finset.sum_div,sum_comm (s := (univ : Finset (SieveRow F)))
    (t := (univ : Finset (SieveRow F))) (f := fun y z =>
      rowWeight F r J y z * ∑ j, (star ((U y * (U z)ᴴ).col j) ⬝ᵥ (V y * (U z)ᴴ).col j).re)]
  refine sum_le_sum fun z _ => ?_
  have ht := sum_le_sum (s := univ) fun j _ => hbnd z j
  rw [← Finset.sum_div,sum_comm,sum_comm (s := (univ : Finset H))] at ht
  simpa only [mul_sum] using ht

def matched (c : ℝ) (b : P → SieveRow F → Matrix H H ℂ)
    (col : X → SieveRow F) (U : SieveRow F → Matrix H X ℂ) (p : P) :=
  c • fun y => b p y ^ 2 * matchMean F p (fun x => col x p) U y

lemma matrix_estimate (hc : 0 ≤ c) (hb : rowFixed F b) (hh : ∀ p y, (b p y).IsHermitian)
    (hn : ∀ p y, ‖b p y‖ ≤ 1) {r : P → ℝ} (hr : ∀ p, 0 ≤ r p) (hr' : ∀ p, r p ≤ 1)
    {ε : ℝ} (he : 0 ≤ ε) (hq : ∀ p, 1 ≤ ε^2 * Fintype.card (F p) * r p ^ 2)
    (hq' : ∀ p, 1 ≤ (Fintype.card (F p):ℝ) * r p ^ 2)
    {J : Finset P} (hsmall : c * J.card * ε ≤ 1/4)
    {t D : ℝ} (ht : 0 ≤ t) (ht' : 12 * J.card * t ≤ 1)
    (hd : J.card * D ≤ t^3/4) (hD : ∀ p ∈ J, c^4 ≤ D * Fintype.card (F p))
    (hl : rowBound F a d c b) (U : SieveRow F → Matrix H X ℂ)
    (col : X → SieveRow F) (G : P → SieveRow F → Matrix H X ℂ)
    (hs : ∀ y, U y ≠ 0 → bill F (rowActive F y) ≤ a)
    (hop : ∀ y, U y ≠ 0 → ∀ x, row F d c b (fun w => (U w).col x) y =
      (∑ p ∈ J, (G p y).col x) + ∑ p ∈ J, (matched F c b col U p y).col x) :
    t^3/4 * energy (rowWeight F r J) U ≤ ∑ p ∈ J, energy (rowWeight F r J) (G p) := by
  have hw := row_weight_psd F hr hr' J
  refine energy_equation hw J G (matched F c b col U) U ht ht' hd ?_ ?_
  · intro p hp
    have hM := match_energy F hr hr' (hq' p) hp (fun x => col x p) U
    have hA (y) : ‖b p y ^ 2‖ ≤ 1 := by
      rw [sq]
      exact (norm_mul_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (hn p y)).trans (hn p y))
    rw [matched,energy_factor]
    apply le_trans (mul_le_mul_of_nonneg_left
      (energy_reduce hw.nonneg _ (fun y => (b p y)^2) hA) (by positivity : 0 ≤ c^4))
    apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card (F p):ℝ) by positivity)
    rw [mul_left_comm, ← mul_assoc (Fintype.card (F p) : ℝ), mul_comm _ D]
    exact mul_le_mul (hD p hp) hM
      (mul_nonneg (Nat.cast_nonneg _) (energy_nn hw.nonneg _))
      ((pow_nonneg (by positivity) _).trans (hD p hp))
  apply weighted_test F hc hb hh hn hr hr' he hq hsmall hl U _ hs
  intro y hy x
  simp only [hop y hy,Pi.add_apply,Finset.sum_apply,col_add,col_sum]


end
end Cubic169.Fock

end

section

open Finset MeasureTheory
open scoped ComplexConjugate

namespace Cubic169
namespace Paley

abbrev Vertex := Fin 13
def near (i : Vertex) : Finset Vertex :=
  univ.filter fun j => j-i ∈ ({1,3,4,9,10,12} : Finset Vertex)

lemma symmetric : ∀ i j, i ∈ near j ↔ j ∈ near i := by decide +kernel
lemma degree : ∀ i, (near i).card = 6 := by decide +kernel
set_option maxHeartbeats 800000 in
lemma common : ∀ i j, (near i ∩ near j).card =
    if i = j then 6 else if j ∈ near i then 2 else 3 := by
  decide +kernel

def adj (f : Vertex → ℝ) (i : Vertex) := ∑ j ∈ near i, f j

private lemma sum_near (i : Vertex) (f : Vertex → ℝ) :
    (∑ j ∈ near i, f j) = ∑ j, if j ∈ near i then f j else 0 := by
  rw [← sum_filter]
  simp

lemma self_adj (f g : Vertex → ℝ) :
    ∑ i, f i * adj g i = ∑ i, adj f i * g i := by
  simp_rw [adj, sum_near, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [ite_mul, mul_ite, mul_zero, zero_mul]
  simp only [symmetric i j]

lemma sum_adj (f : Vertex → ℝ) : ∑ i, adj f i = 6 * ∑ i, f i := by
  simpa [adj, degree, mul_sum] using self_adj (fun _ => 1) f

lemma adj_adj (f : Vertex → ℝ) (i : Vertex) :
    adj (adj f) i = 3 * f i - adj f i + 3 * ∑ j, f j := by
  have he : adj (adj f) i = ∑ j, ((near i ∩ near j).card:ℝ) * f j := by
    change ∑ k ∈ near i, (∑ j ∈ near k, f j) = _
    simp_rw [sum_near _ f]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    simp_rw [symmetric j]
    rw [← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul]
  rw [he, adj, sum_near]
  have hm : ∀ j, ((near i ∩ near j).card:ℝ) * f j =
      (if i = j then 3 * f j else 0) - (if j ∈ near i then f j else 0) + 3 * f j := by
    intro j
    rw [common]
    by_cases h : i = j
    · subst j
      have h0 : i ∉ near i := by simp [near]
      simp [h0]
      ring
    · by_cases h' : j ∈ near i
      · simp [h,h']
        ring
      · simp [h,h']
  simp_rw [hm]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  simp

lemma adj_norm (f : Vertex → ℝ) :
    ∑ i, (adj f i)^2 =
      3 * ∑ i, (f i)^2 - (∑ i, f i * adj f i) + 3 * (∑ i, f i)^2 := by
  simp_rw [sq, ← self_adj f (adj f), adj_adj, mul_add, mul_sub]
  simp_rw [show ∀ i, f i * (3 * f i) = 3 * (f i * f i) by intro i; ring]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul]
  ring

lemma real_bound (f : Vertex → ℝ) :
    -(1+Real.sqrt 13)/2 * (∑ i, (f i)^2) ≤ ∑ i, f i * adj f i := by
  let t := Real.sqrt 13
  let r := (1+t)/2
  let S := ∑ i, f i
  have ht : 0 < t := by unfold t; positivity
  have hr : r^2 = r+3 := by
    unfold r
    have : t^2 = 13 := Real.sq_sqrt (by norm_num)
    linarith
  have hi (i : Vertex) :
      (adj f i + r * f i - S/2)^2 =
       (adj f i)^2 + (2*r)*(f i * adj f i) + r^2*(f i)^2 -
         S * adj f i - (r*S)*f i + S^2/4 := by ring
  have h : 0 ≤ ∑ i, (adj f i + r * f i - S/2)^2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  simp_rw [hi] at h
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, adj_norm, sum_adj] at h
  have he : 0 ≤ t * ((∑ i, f i * adj f i) + r * (∑ i, (f i)^2)) := by
    have hpos : 0 ≤ (r-1/4)*S^2 := mul_nonneg (by dsimp [r]; linarith) (sq_nonneg _)
    have h1 : t = 2*r-1 := by unfold r; ring
    rw [h1]
    dsimp [S] at h hpos
    rw [hr] at h
    linear_combination h + hpos - 2 * (∑ i, (f i)^2) * hr
  have hq := nonneg_of_mul_nonneg_right he ht
  dsimp [r,t] at hq
  linarith

abbrev Vec := ℤ × ℤ × ℤ

def vertices : Vertex → Vec := ![
  (0,0,0), (1,0,0), (2,5,-2), (3,10,-4), (-3,-1,1), (3,2,-1),
  (-3,-9,4), (-2,-4,2), (-1,1,0), (0,1,0), (-1,-2,1), (0,3,-1), (1,3,-1)]

def aMul (v : Vec) : Vec :=
  (v.2.2, v.1 + 4*v.2.2, v.2.1 + v.2.2)

def aPow : ℕ → Vec → Vec
  | 0, v => v
  | n+1, v => aMul (aPow n v)
def bPow : ℕ → Vec → Vec
  | 0, v => v
  | n+1, v => aMul (bPow n v) + bPow n v

def right (m : Fin 5) (n : Fin 5) := bPow n (aPow m (1,0,0))
def left (i j : Vertex) := bPow 3 (aMul (vertices i - vertices j))

set_option maxHeartbeats 1800000 in
lemma witnesses : ∀ i, ∀ j ∈ near i, ∃ m n, left i j = right m n ∨ left i j = -right m n := by
  decide +kernel

variable {R : Type*} [CommRing R]
def val (c : R) (v : Vec) : R := v.1 + v.2.1 * c + v.2.2 * c^2

lemma val_aMul (c : R) (hc : c^3 = c^2 + 4*c + 1) (v : Vec) :
    val c (aMul v) = c * val c v := by
  simp only [val,aMul,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  linear_combination -(v.2.2:R) * hc

lemma val_add (c : R) (u v : Vec) :
    val c (u + v) = val c u + val c v := by
  simp [val]; ring

lemma val_neg (c : R) (v : Vec) : val c (-v) = -val c v := by
  simp [val]; ring

lemma val_sub (c : R) (u v : Vec) : val c (u - v) = val c u - val c v := by
  rw [sub_eq_add_neg, val_add, val_neg, sub_eq_add_neg]

lemma val_aPow (c : R) (hc : c^3 = c^2 + 4*c + 1) (n : ℕ) (v : Vec) :
    val c (aPow n v) = c^n * val c v := by
  induction n with
  | zero => simp [aPow]
  | succ n ih => rw [aPow, val_aMul c hc, ih, pow_succ]; ring

lemma val_bPow (c : R) (hc : c^3 = c^2 + 4*c + 1) (n : ℕ) (v : Vec) :
    val c (bPow n v) = (c+1)^n * val c v := by
  induction n with
  | zero => simp [bPow]
  | succ n ih => rw [bPow, val_add, val_aMul c hc, ih, pow_succ]; ring

lemma scale_invariance (F : R → ℝ) (c : R) (h : ∀ y, F (c*y) = F y)
    (n : ℕ) (y : R) : F (c^n * y) = F y := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',mul_assoc,h,ih]

def point (c z : R) (i : Vertex) := val c (vertices i) * z

theorem edge_invariance (c : R) (hc : c^3 = c^2 + 4*c + 1)
    (F : R → ℝ) (ha : ∀ y, F (c*y) = F y) (hb : ∀ y, F ((c+1)*y) = F y)
    (hn : ∀ y, F (-y) = F y) (z : R) (i : Vertex) {j : Vertex} (hj : j ∈ near i) :
    F (point c z i - point c z j) = F z := by
  obtain ⟨m,n,h⟩ := witnesses i j hj
  have hin : F (val c (left i j) * z) = F (point c z i - point c z j) := by
    rw [left, val_bPow c hc, mul_assoc, scale_invariance F (c+1) hb,
      val_aMul c hc, mul_assoc, ha, val_sub, sub_mul]
    rfl
  have hout : F (val c (right m n) * z) = F z := by
    rw [right, val_bPow c hc, mul_assoc, scale_invariance F (c+1) hb,
      val_aPow c hc, mul_assoc, scale_invariance F c ha]
    simp [val]
  rw [← hin]
  rcases h with h | h
  · rw [h, hout]
  · rw [h, val_neg, neg_mul, hn, hout]

lemma char_inverse (χ : AddChar R ℂ) (hχ : ∀ y, ‖χ y‖ = 1) (x : R) :
    (χ x)⁻¹ = conj (χ x) := by
  have h : χ x * conj (χ x) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hχ]
    norm_num
  exact inv_eq_of_mul_eq_one_right h

lemma char_identity (χ : AddChar R ℂ) (hχ : ∀ y, ‖χ y‖ = 1) (x y : R) :
    (χ (x-y)).re = (χ x).re * (χ y).re + (χ x).im * (χ y).im := by
  rw [AddChar.map_sub_eq_div, div_eq_mul_inv, char_inverse χ hχ,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

lemma circle_bound (w : Vertex → ℂ) (hw : ∀ i, ‖w i‖ = 1) :
    -(1+Real.sqrt 13)/2 * 13 ≤
      ∑ i, ∑ j ∈ near i, ((w i).re * (w j).re + (w i).im * (w j).im) := by
  let f := fun i => (w i).re
  let g := fun i => (w i).im
  have hs : ∑ i, (f i)^2 + ∑ i, (g i)^2 = (13:ℝ) := by
    rw [← sum_add_distrib]
    have h (i : Vertex) : (f i)^2 + (g i)^2 = 1 := by
      rw [sq, sq]
      change Complex.normSq (w i) = 1
      rw [Complex.normSq_eq_norm_sq, hw, one_pow]
    simp [h]
  have hb := add_le_add (real_bound f) (real_bound g)
  rw [← mul_add,hs,← sum_add_distrib] at hb
  simpa only [adj, f,g, mul_sum, sum_add_distrib] using hb

end Paley

open Paley
variable {R X : Type*} [CommRing R] [MeasurableSpace X]

theorem paley_pointwise (c z : R) (χ : AddChar R ℂ) (hχ : ∀ y, ‖χ y‖ = 1) :
    -(1+Real.sqrt 13)/2 * 13 ≤
      ∑ i, ∑ j ∈ near i, (χ (point c z i - point c z j)).re := by
  simp_rw [char_identity χ hχ]
  exact circle_bound (fun i => χ (point c z i)) fun i => hχ _

theorem paley_average (c : R) (hc : c^3 = c^2 + 4*c + 1)
    (μ : Measure X) [IsProbabilityMeasure μ] (χ : X → AddChar R ℂ)
    (hχ : ∀ x y, ‖χ x y‖ = 1)
    (hm : ∀ y : R, Measurable (fun x => (χ x y).re))
    (ha : ∀ y : R, (∫ x, (χ x (c*y)).re ∂μ) = ∫ x, (χ x y).re ∂μ)
    (hb : ∀ y : R, (∫ x, (χ x ((c+1)*y)).re ∂μ) = ∫ x, (χ x y).re ∂μ)
    (z : R) :
    -(1+Real.sqrt 13)/12 ≤ ∫ x, (χ x z).re ∂μ := by
  let F (y : R) := ∫ x, (χ x y).re ∂μ
  have hn (y : R) : F (-y) = F y := by
    simp only [F, AddChar.map_neg_eq_inv, char_inverse _ (hχ _), Complex.conj_re]
  let G (i j : Vertex) (x : X) := (χ x (point c z i - point c z j)).re
  have hint (i j : Vertex) : Integrable (G i j) μ := by
    refine (integrable_const (1:ℝ)).mono' (hm _).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans (hχ x _).le
  have hrow (i : Vertex) : Integrable (fun x => ∑ j ∈ near i, G i j x) μ :=
    integrable_finsetSum _ fun j _ => hint i j
  have hlem (i : Vertex) :
      (∫ x, ∑ j ∈ near i, G i j x ∂μ) = 6 * F z := by
    rw [integral_finsetSum _ fun j _ => hint i j]
    calc
      _ = ∑ _j ∈ near i, F z := sum_congr rfl fun j hj =>
        edge_invariance c hc F ha hb hn z i hj
      _ = _ := by rw [sum_const,degree,nsmul_eq_mul]; norm_num
  have h := integral_mono (integrable_const (-(1+Real.sqrt 13)/2 * 13))
    (integrable_finsetSum univ fun i _ => hrow i)
    (fun x => paley_pointwise c z (χ x) (hχ x))
  rw [integral_finsetSum _ fun i _ => hrow i] at h
  simp only [hlem, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
    integral_const, probReal_univ, one_smul] at h
  change -(1+Real.sqrt 13)/12 ≤ F z
  linarith

end Cubic169

end
