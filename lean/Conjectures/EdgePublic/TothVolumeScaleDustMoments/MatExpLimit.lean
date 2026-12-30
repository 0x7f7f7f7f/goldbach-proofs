import Mathlib
import Conjectures.EdgePublic.TothVolumeScaleDustMoments.BaseAvg
import Conjectures.EdgePublic.TothVolumeScaleDustMoments.DiscreteNetwork
import Conjectures.EdgePublic.TothVolumeScaleDustMoments.ReturnKernelX

open scoped BigOperators Classical
open Filter Topology Matrix

namespace TothDust

/-! ### Section 1: Matrix exponential via `ContinuousLinearMap` and product-formula limit -/

/-- Convert a matrix on `X d l` to a continuous linear operator on `X d l → ℝ`. -/
noncomputable def matToCLM {d l : ℕ} (A : Matrix (X d l) (X d l) ℝ) :
    (X d l → ℝ) →L[ℝ] (X d l → ℝ) :=
  A.toLin'.toContinuousLinearMap

/-- Convert a continuous linear operator on `X d l → ℝ` back to a matrix. -/
noncomputable def clmToMat {d l : ℕ} (L : (X d l → ℝ) →L[ℝ] (X d l → ℝ)) :
    Matrix (X d l) (X d l) ℝ :=
  fun i j => L (Pi.single j 1) i

lemma matToCLM_apply {d l : ℕ} (A : Matrix (X d l) (X d l) ℝ) (v : X d l → ℝ) :
    matToCLM A v = A.mulVec v := rfl

lemma clmToMat_matToCLM {d l : ℕ} (A : Matrix (X d l) (X d l) ℝ) :
    clmToMat (matToCLM A) = A := by
  ext i j
  simp [clmToMat, matToCLM_apply, Matrix.mulVec, dotProduct, Pi.single_apply]

lemma matToCLM_clmToMat {d l : ℕ} (L : (X d l → ℝ) →L[ℝ] (X d l → ℝ)) :
    matToCLM (clmToMat L) = L := by
  ext v i
  have hv : v = ∑ j : X d l, v j • Pi.single j (1 : ℝ) := by
    funext x
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv]
  rw [map_sum]
  simp only [matToCLM_apply, Matrix.mulVec, dotProduct, clmToMat, map_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma matToCLM_zero {d l : ℕ} : matToCLM (0 : Matrix (X d l) (X d l) ℝ) = 0 := by
  ext v i; simp [matToCLM_apply]

lemma matToCLM_one {d l : ℕ} : matToCLM (1 : Matrix (X d l) (X d l) ℝ) = 1 := by
  ext v i; simp [matToCLM_apply]

lemma matToCLM_add {d l : ℕ} (A B : Matrix (X d l) (X d l) ℝ) :
    matToCLM (A + B) = matToCLM A + matToCLM B := by
  ext v i; simp [matToCLM_apply, Matrix.add_mulVec]

lemma matToCLM_sub {d l : ℕ} (A B : Matrix (X d l) (X d l) ℝ) :
    matToCLM (A - B) = matToCLM A - matToCLM B := by
  ext v i; simp [matToCLM_apply, Matrix.sub_mulVec]

lemma matToCLM_smul {d l : ℕ} (c : ℝ) (A : Matrix (X d l) (X d l) ℝ) :
    matToCLM (c • A) = c • matToCLM A := by
  ext v i; simp [matToCLM_apply, Matrix.smul_mulVec]

lemma matToCLM_mul {d l : ℕ} (A B : Matrix (X d l) (X d l) ℝ) :
    matToCLM (A * B) = matToCLM A * matToCLM B := by
  ext v i
  change (A * B).mulVec v i = A.mulVec (B.mulVec v) i
  rw [Matrix.mulVec_mulVec]

lemma matToCLM_pow {d l : ℕ} (A : Matrix (X d l) (X d l) ℝ) (n : ℕ) :
    matToCLM (A ^ n) = (matToCLM A) ^ n := by
  induction n with
  | zero => exact matToCLM_one
  | succ n ih => rw [pow_succ, pow_succ, matToCLM_mul, ih]

lemma matToCLM_list_prod {d l : ℕ} (L : List (Matrix (X d l) (X d l) ℝ)) :
    matToCLM L.prod = (L.map matToCLM).prod := by
  induction L with
  | nil => exact matToCLM_one
  | cons A tl ih => rw [List.prod_cons, List.map_cons, List.prod_cons, matToCLM_mul, ih]

lemma matToCLM_list_sum {d l : ℕ} (L : List (Matrix (X d l) (X d l) ℝ)) :
    matToCLM L.sum = (L.map matToCLM).sum := by
  induction L with
  | nil => exact matToCLM_zero
  | cons A tl ih => rw [List.sum_cons, List.map_cons, List.sum_cons, matToCLM_add, ih]

lemma clmToMat_mul {d l : ℕ} (L₁ L₂ : (X d l → ℝ) →L[ℝ] (X d l → ℝ)) :
    clmToMat (L₁ * L₂) = clmToMat L₁ * clmToMat L₂ := by
  rw [← clmToMat_matToCLM (clmToMat L₁ * clmToMat L₂), matToCLM_mul,
    matToCLM_clmToMat, matToCLM_clmToMat]

lemma clmToMat_one {d l : ℕ} : clmToMat (1 : (X d l → ℝ) →L[ℝ] (X d l → ℝ)) = 1 := by
  rw [← matToCLM_one, clmToMat_matToCLM]

lemma clmToMat_pow {d l : ℕ} (L : (X d l → ℝ) →L[ℝ] (X d l → ℝ)) (n : ℕ) :
    clmToMat (L ^ n) = (clmToMat L) ^ n := by
  rw [← clmToMat_matToCLM ((clmToMat L) ^ n), matToCLM_pow, matToCLM_clmToMat]

lemma continuous_clmToMat_entry {d l : ℕ} (i j : X d l) :
    Continuous (fun L : (X d l → ℝ) →L[ℝ] (X d l → ℝ) => clmToMat L i j) := by
  let v : X d l → ℝ := Pi.single j (1 : ℝ)
  exact (continuous_apply i).comp (ContinuousLinearMap.apply ℝ (X d l → ℝ) v).continuous

/-- Matrix exponential `exp(A)` on `Matrix (X d l) (X d l) ℝ`. -/
noncomputable def matExp {d l : ℕ} (A : Matrix (X d l) (X d l) ℝ) :
    Matrix (X d l) (X d l) ℝ :=
  clmToMat (NormedSpace.exp (matToCLM A))

lemma matToCLM_matExp {d l : ℕ} (A : Matrix (X d l) (X d l) ℝ) :
    matToCLM (matExp A) = NormedSpace.exp (matToCLM A) :=
  matToCLM_clmToMat _

lemma matExp_zero {d l : ℕ} : matExp (0 : Matrix (X d l) (X d l) ℝ) = 1 := by
  unfold matExp
  rw [matToCLM_zero, NormedSpace.exp_zero, clmToMat_one]

lemma matExp_add_smul {d l : ℕ} (s t : ℝ) (A : Matrix (X d l) (X d l) ℝ) :
    matExp ((s + t) • A) = matExp (s • A) * matExp (t • A) := by
  letI : NormedAlgebra ℚ ((X d l → ℝ) →L[ℝ] (X d l → ℝ)) :=
    NormedAlgebra.restrictScalars ℚ ℝ ((X d l → ℝ) →L[ℝ] (X d l → ℝ))
  unfold matExp
  rw [add_smul, matToCLM_add, matToCLM_smul, matToCLM_smul,
    NormedSpace.exp_add_of_commute ((Commute.refl (matToCLM A)).smul_left s |>.smul_right t),
    clmToMat_mul]

lemma matExp_transpose {d l : ℕ} (A : Matrix (X d l) (X d l) ℝ) :
    (matExp A).transpose = matExp A.transpose := by
  have hsum_entry : ∀ (B : Matrix (X d l) (X d l) ℝ) (i j : X d l),
      HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) * (B ^ n) i j) (matExp B i j) := by
    intro B i j
    have h1 : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • (matToCLM B) ^ n) (NormedSpace.exp (matToCLM B)) :=
      NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (matToCLM B)
    let ev : ((X d l → ℝ) →L[ℝ] (X d l → ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) i).comp
        (ContinuousLinearMap.apply ℝ (X d l → ℝ) ((Pi.single j (1 : ℝ)) : X d l → ℝ))
    have h2 := ev.hasSum h1
    refine h2.congr_fun fun n => ?_
    rw [← matToCLM_pow, map_smul]
    have hev : ev (matToCLM (B ^ n)) = (B ^ n) i j := by
      simpa [ev, clmToMat] using congrFun (congrFun (clmToMat_matToCLM (B ^ n)) i) j
    rw [hev, smul_eq_mul]
  ext i j
  rw [Matrix.transpose_apply]
  have hL := hsum_entry A j i
  have hR := hsum_entry A.transpose i j
  have hEq : (fun n : ℕ => (n.factorial : ℝ)⁻¹ * (A ^ n) j i) =
      (fun n : ℕ => (n.factorial : ℝ)⁻¹ * (A.transpose ^ n) i j) := by
    funext n
    rw [← Matrix.transpose_pow, Matrix.transpose_apply]
  rw [hEq] at hL
  exact hL.unique hR

lemma continuous_matExp_mulVec {d l : ℕ} (A : Matrix (X d l) (X d l) ℝ) (v : X d l → ℝ) :
    Continuous (fun s : ℝ => (matExp (s • A)).mulVec v) := by
  letI : NormedAlgebra ℚ ((X d l → ℝ) →L[ℝ] (X d l → ℝ)) :=
    NormedAlgebra.restrictScalars ℚ ℝ ((X d l → ℝ) →L[ℝ] (X d l → ℝ))
  have h1 : Continuous (fun s : ℝ => NormedSpace.exp (s • matToCLM A)) :=
    (NormedSpace.exp_continuous).comp (continuous_id.smul continuous_const)
  have h2 : Continuous (fun s : ℝ => (NormedSpace.exp (s • matToCLM A)) v) :=
    (ContinuousLinearMap.apply ℝ (X d l → ℝ) v).continuous.comp h1
  refine h2.congr fun s => ?_
  rw [← matToCLM_smul, ← matToCLM_matExp, matToCLM_apply]

lemma hasDerivAt_matExp_mulVec {d l : ℕ} (A : Matrix (X d l) (X d l) ℝ) (v : X d l → ℝ)
    (t : ℝ) (x : X d l) :
    HasDerivAt (fun s : ℝ => (matExp (s • A)).mulVec v x)
      (A.mulVec ((matExp (t • A)).mulVec v) x) t := by
  have hd : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • matToCLM A))
      (matToCLM A * NormedSpace.exp (t • matToCLM A)) t := by
    have h1 := hasDerivAt_exp_smul_const (matToCLM A) t
    have hcomm : Commute (matToCLM A) (NormedSpace.exp (t • matToCLM A)) :=
      ((Commute.refl (matToCLM A)).smul_right t).exp_right
    simpa [hcomm.eq] using h1
  let ev : ((X d l → ℝ) →L[ℝ] (X d l → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) x).comp (ContinuousLinearMap.apply ℝ (X d l → ℝ) v)
  have hd2 : HasDerivAt (fun s : ℝ => ev (NormedSpace.exp (s • matToCLM A)))
      (ev (matToCLM A * NormedSpace.exp (t • matToCLM A))) t :=
    ev.hasFDerivAt.comp_hasDerivAt t hd
  have hfn : (fun s : ℝ => ev (NormedSpace.exp (s • matToCLM A))) =
      (fun s : ℝ => (matExp (s • A)).mulVec v x) := by
    funext s
    change (NormedSpace.exp (s • matToCLM A)) v x = _
    rw [← matToCLM_smul, ← matToCLM_matExp, matToCLM_apply]
  have hval : ev (matToCLM A * NormedSpace.exp (t • matToCLM A)) =
      A.mulVec ((matExp (t • A)).mulVec v) x := by
    change (matToCLM A * NormedSpace.exp (t • matToCLM A)) v x = _
    rw [← matToCLM_smul, ← matToCLM_matExp, ← matToCLM_mul, matToCLM_apply, Matrix.mulVec_mulVec]
  rw [hfn, hval] at hd2
  exact hd2

/-! ### Banach-algebra product-formula limit -/

private lemma abs_one_sub_exp_neg_sub_le {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    |(1 - Real.exp (-h)) - h| ≤ h ^ 2 := by
  have hlo : 1 - h ≤ Real.exp (-h) := by linarith [Real.add_one_le_exp (-h)]
  have hhi : Real.exp (-h) ≤ 1 - h + h ^ 2 := by
    have h1 := Real.exp_bound (x := -h) (n := 2) (by rw [abs_neg, abs_of_nonneg hh0]; exact hh1) (by omega)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, pow_zero, pow_one, div_one,
      abs_neg, abs_of_nonneg hh0] at h1
    have h2 := (abs_le.mp h1).2
    norm_num at h2
    nlinarith [sq_nonneg h]
  rw [abs_le]
  constructor <;> linarith

private lemma norm_exp_sub_one_sub_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    {x : 𝔸} (hx : ‖x‖ ≤ 1) :
    ‖NormedSpace.exp x - 1 - x‖ ≤ Real.exp 1 * ‖x‖ ^ 2 := by
  have h1 : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • x ^ n) (NormedSpace.exp x) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x
  have hshift : HasSum (fun k : ℕ => (((k + 2).factorial : ℝ)⁻¹) • x ^ (k + 2))
      (NormedSpace.exp x - 1 - x) := by
    have h2 := (hasSum_nat_add_iff' 2).mpr h1
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, pow_zero, pow_one,
      inv_one, one_smul] at h2
    have hsub : NormedSpace.exp x - (1 + x) = NormedSpace.exp x - 1 - x := by abel
    rw [hsub] at h2
    exact h2
  have hdom_sum : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) * ‖x‖ ^ (k + 2))
      (Real.exp ‖x‖ * ‖x‖ ^ 2) := by
    have hexp : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) * ‖x‖ ^ k) (Real.exp ‖x‖) := by
      simpa [Real.exp_eq_exp_ℝ, smul_eq_mul] using
        NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖x‖
    have hmul := hexp.mul_right (‖x‖ ^ 2)
    refine hmul.congr_fun fun k => ?_
    rw [pow_add]; ring
  have hterm_le (k : ℕ) :
      ‖(((k + 2).factorial : ℝ)⁻¹) • x ^ (k + 2)‖ ≤ ((k.factorial : ℝ)⁻¹) * ‖x‖ ^ (k + 2) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hfac : (k.factorial : ℝ) ≤ ((k + 2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    have hinv : (((k + 2).factorial : ℝ)⁻¹) ≤ (k.factorial : ℝ)⁻¹ :=
      inv_anti₀ (by positivity) hfac
    exact (mul_le_mul_of_nonneg_left (norm_pow_le' x (by omega)) (by positivity)).trans
      (mul_le_mul_of_nonneg_right hinv (by positivity))
  have hnorm_le : ‖NormedSpace.exp x - 1 - x‖ ≤ Real.exp ‖x‖ * ‖x‖ ^ 2 := by
    have htsum := norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      hterm_le hdom_sum.summable)
    rw [hshift.tsum_eq] at htsum
    exact htsum.trans ((Summable.tsum_le_tsum hterm_le
      (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hdom_sum.summable)
      hdom_sum.summable).trans hdom_sum.tsum_eq.le)
  exact hnorm_le.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx) (sq_nonneg _))

private lemma norm_exp_le_exp_norm_aux {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (h1 : ‖(1 : 𝔸)‖ ≤ 1) (x : 𝔸) :
    ‖NormedSpace.exp x‖ ≤ Real.exp ‖x‖ := by
  have hs : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • x ^ n) (NormedSpace.exp x) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x
  have hdom : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) * ‖x‖ ^ k) (Real.exp ‖x‖) := by
    simpa [Real.exp_eq_exp_ℝ, smul_eq_mul] using
      NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖x‖
  have hterm (k : ℕ) : ‖((k.factorial : ℝ)⁻¹) • x ^ k‖ ≤ ((k.factorial : ℝ)⁻¹) * ‖x‖ ^ k := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    cases k with
    | zero => simpa using h1
    | succ k => exact norm_pow_le' x (Nat.succ_pos k)
  have htsum := norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    hterm hdom.summable)
  rw [hs.tsum_eq] at htsum
  exact htsum.trans ((Summable.tsum_le_tsum hterm
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hdom.summable)
    hdom.summable).trans hdom.tsum_eq.le)

private lemma exp_nsmul_eq_pow {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (m : ℕ) (x : 𝔸) :
    (NormedSpace.exp x) ^ m = NormedSpace.exp ((m : ℝ) • x) := by
  letI : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  induction m with
  | zero => simp [NormedSpace.exp_zero]
  | succ m ih =>
    rw [pow_succ, ih, Nat.cast_succ, add_smul, one_smul,
      NormedSpace.exp_add_of_commute ((Commute.refl x).smul_left (m : ℝ))]

private lemma norm_list_prod_one_add_sub {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    (As : List 𝔸) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      ‖(As.map fun A => (1 : 𝔸) + p • A).prod - ((1 : 𝔸) + p • As.sum)‖ ≤ C * p ^ 2 := by
  induction As with
  | nil =>
    refine ⟨0, le_rfl, fun p _ _ => by simp⟩
  | cons A tl ih =>
    rcases ih with ⟨Ctl, hCtl, htl⟩
    let C := Ctl + ‖A‖ * (Ctl + ‖tl.sum‖)
    refine ⟨C, by positivity, fun p hp0 hp1 => ?_⟩
    set Q := (tl.map fun B => (1 : 𝔸) + p • B).prod
    set S := tl.sum
    have hsplit : ((1 : 𝔸) + p • A) * Q - (1 + p • (A + S)) =
        (Q - (1 + p • S)) + (p • A) * (Q - 1) := by
      rw [add_mul, one_mul, smul_add, mul_sub, mul_one]; abel
    have hQ1 : ‖Q - 1‖ ≤ (Ctl + ‖S‖) * p := by
      have hdecomp : Q - 1 = (Q - (1 + p • S)) + p • S := by abel
      rw [hdecomp]
      calc ‖(Q - (1 + p • S)) + p • S‖
          ≤ ‖Q - (1 + p • S)‖ + ‖p • S‖ := norm_add_le _ _
        _ ≤ Ctl * p ^ 2 + p * ‖S‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hp0]
            exact add_le_add (htl p hp0 hp1) le_rfl
        _ ≤ Ctl * p + p * ‖S‖ := by
            have hp2 : p ^ 2 ≤ p := by nlinarith
            exact add_le_add (mul_le_mul_of_nonneg_left hp2 hCtl) le_rfl
        _ = (Ctl + ‖S‖) * p := by ring
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [hsplit]
    calc ‖(Q - (1 + p • S)) + (p • A) * (Q - 1)‖
        ≤ ‖Q - (1 + p • S)‖ + ‖(p • A) * (Q - 1)‖ := norm_add_le _ _
      _ ≤ Ctl * p ^ 2 + ‖p • A‖ * ‖Q - 1‖ := by
          exact add_le_add (htl p hp0 hp1) (norm_mul_le _ _)
      _ ≤ Ctl * p ^ 2 + (p * ‖A‖) * ((Ctl + ‖S‖) * p) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hp0]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hQ1 (by positivity))
      _ = C * p ^ 2 := by dsimp only [C]; ring

private lemma norm_pow_sub_pow_le {𝔸 : Type*} [NormedRing 𝔸]
    (h1 : ‖(1 : 𝔸)‖ ≤ 1) {B E : 𝔸} {M : ℝ} (hM : 1 ≤ M) (hB : ‖B‖ ≤ M) (hE : ‖E‖ ≤ M) (m : ℕ) :
    ‖B ^ m - E ^ m‖ ≤ (m : ℝ) * M ^ m * ‖B - E‖ := by
  have hMpos : 0 ≤ M := by linarith
  have hBp (k : ℕ) : ‖B ^ k‖ ≤ M ^ k := by
    induction k with
    | zero => simpa using h1
    | succ k ih =>
      rw [pow_succ, pow_succ]
      exact (norm_mul_le _ _).trans (mul_le_mul ih hB (norm_nonneg _) (pow_nonneg hMpos _))
  have hEp (k : ℕ) : ‖E ^ k‖ ≤ M ^ k := by
    induction k with
    | zero => simpa using h1
    | succ k ih =>
      rw [pow_succ, pow_succ]
      exact (norm_mul_le _ _).trans (mul_le_mul ih hE (norm_nonneg _) (pow_nonneg hMpos _))
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : B ^ (m + 1) - E ^ (m + 1) = B * (B ^ m - E ^ m) + (B - E) * E ^ m := by
      rw [pow_succ', pow_succ', mul_sub, sub_mul]; abel
    rw [hsplit]
    have hpow_le : M ^ m ≤ M ^ (m + 1) := by
      rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg hMpos _) hM
    calc ‖B * (B ^ m - E ^ m) + (B - E) * E ^ m‖
        ≤ ‖B * (B ^ m - E ^ m)‖ + ‖(B - E) * E ^ m‖ := norm_add_le _ _
      _ ≤ ‖B‖ * ‖B ^ m - E ^ m‖ + ‖B - E‖ * ‖E ^ m‖ := by
          exact add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ M * ((m : ℝ) * M ^ m * ‖B - E‖) + ‖B - E‖ * M ^ m := by
          exact add_le_add (mul_le_mul hB ih (norm_nonneg _) hMpos)
            (mul_le_mul_of_nonneg_left (hEp m) (norm_nonneg _))
      _ = (m : ℝ) * M ^ (m + 1) * ‖B - E‖ + M ^ m * ‖B - E‖ := by rw [pow_succ']; ring
      _ ≤ (m : ℝ) * M ^ (m + 1) * ‖B - E‖ + M ^ (m + 1) * ‖B - E‖ := by
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _))
      _ = ((m + 1 : ℕ) : ℝ) * M ^ (m + 1) * ‖B - E‖ := by push_cast; ring

/-- General Banach-algebra Trotter/product-formula limit:
`∏ (1 + (1 - exp(-h_n)) • A_i) ^ m_n → exp (τ • ∑ A_i)` when `h_n → 0` and `m_n * h_n → τ`. -/
lemma tendsto_list_prod_pow_exp {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (h1 : ‖(1 : 𝔸)‖ ≤ 1)
    (As : List 𝔸) {h : ℕ → ℝ} {m : ℕ → ℕ} {τ : ℝ}
    (hh0 : ∀ n, 0 ≤ h n) (hh_lim : Tendsto h atTop (nhds 0))
    (hmh_lim : Tendsto (fun n => (m n : ℝ) * h n) atTop (nhds τ)) :
    Tendsto (fun n => ((As.map fun A => (1 : 𝔸) + (1 - Real.exp (-(h n))) • A).prod) ^ (m n))
      atTop (nhds (NormedSpace.exp (τ • As.sum))) := by
  let G := As.sum
  let R : ℝ := (As.map norm).sum + 1
  have hRpos : 0 < R := by
    have hnn : 0 ≤ (As.map norm).sum := List.sum_nonneg fun x hx => by
      rcases List.mem_map.mp hx with ⟨A, _, rfl⟩; exact norm_nonneg A
    linarith
  obtain ⟨Cprod, hCprod, hprod_err⟩ := norm_list_prod_one_add_sub As
  let P (n : ℕ) : 𝔸 := (As.map fun A => (1 : 𝔸) + (1 - Real.exp (-(h n))) • A).prod
  let E (n : ℕ) : 𝔸 := NormedSpace.exp (h n • G)
  have hP_norm (n : ℕ) : ‖P n‖ ≤ Real.exp (h n * R) := by
    have hp_le : 1 - Real.exp (-(h n)) ≤ h n := by linarith [Real.add_one_le_exp (-(h n))]
    have hp0 : 0 ≤ 1 - Real.exp (-(h n)) := by
      linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hh0 n))]
    have hgen : ∀ (L : List 𝔸),
        ‖(L.map fun A => (1 : 𝔸) + (1 - Real.exp (-(h n))) • A).prod‖ ≤
          Real.exp (h n * (L.map norm).sum) := by
      intro L
      induction L with
      | nil => simpa using h1
      | cons A tl ih =>
        simp only [List.map_cons, List.prod_cons, List.sum_cons, mul_add, Real.exp_add]
        have hstep : ‖(1 : 𝔸) + (1 - Real.exp (-(h n))) • A‖ ≤ Real.exp (h n * ‖A‖) := by
          calc ‖(1 : 𝔸) + (1 - Real.exp (-(h n))) • A‖
              ≤ ‖(1 : 𝔸)‖ + ‖(1 - Real.exp (-(h n))) • A‖ := norm_add_le _ _
            _ ≤ 1 + (1 - Real.exp (-(h n))) * ‖A‖ := by
                rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hp0]
                exact add_le_add h1 le_rfl
            _ ≤ 1 + h n * ‖A‖ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hp_le (norm_nonneg A))
            _ ≤ Real.exp (h n * ‖A‖) := by linarith [Real.add_one_le_exp (h n * ‖A‖)]
        exact (norm_mul_le _ _).trans (mul_le_mul hstep ih (norm_nonneg _) (Real.exp_pos _).le)
    exact (hgen As).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by dsimp only [R]; linarith) (hh0 n)))
  have hG_norm_le : ‖G‖ ≤ R := by
    have hsum : ∀ L : List 𝔸, ‖L.sum‖ ≤ (L.map norm).sum := by
      intro L
      induction L with
      | nil => simp
      | cons A tl ih =>
        simp only [List.sum_cons, List.map_cons]
        exact (norm_add_le _ _).trans (add_le_add le_rfl ih)
    dsimp only [G, R]; linarith [hsum As]
  have hE_norm (n : ℕ) : ‖E n‖ ≤ Real.exp (h n * R) := by
    have h2 : ‖NormedSpace.exp (h n • G)‖ ≤ Real.exp ‖h n • G‖ :=
      norm_exp_le_exp_norm_aux h1 (h n • G)
    refine h2.trans (Real.exp_le_exp.mpr ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hh0 n)]
    exact mul_le_mul_of_nonneg_left hG_norm_le (hh0 n)
  have hE_pow (n : ℕ) : E n ^ (m n) = NormedSpace.exp (((m n : ℝ) * h n) • G) := by
    dsimp only [E]
    rw [exp_nsmul_eq_pow, smul_smul]
  have hE_lim : Tendsto (fun n => E n ^ (m n)) atTop (nhds (NormedSpace.exp (τ • G))) := by
    letI : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
    simp_rw [hE_pow]
    exact (NormedSpace.exp_continuous.tendsto _).comp (hmh_lim.smul_const G)
  have hdiff_zero : Tendsto (fun n => P n ^ (m n) - E n ^ (m n)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let C := Cprod + ‖G‖ + Real.exp 1 * R ^ 2
    have hCnn : 0 ≤ C := by positivity
    have hbound : ∀ᶠ n in atTop,
        ‖P n ^ (m n) - E n ^ (m n)‖ ≤ ((m n : ℝ) * h n) * Real.exp (((m n : ℝ) * h n) * R) * C * h n := by
      have hsmall : ∀ᶠ n in atTop, h n * R ≤ 1 ∧ h n ≤ 1 := by
        have h1' : ∀ᶠ n in atTop, h n < min (1 / R) 1 :=
          hh_lim.eventually (gt_mem_nhds (lt_min (div_pos one_pos hRpos) one_pos))
        filter_upwards [h1'] with n hn
        have hlt1 : h n < 1 / R := lt_of_lt_of_le hn (min_le_left _ _)
        have hlt2 : h n < 1 := lt_of_lt_of_le hn (min_le_right _ _)
        exact ⟨(lt_div_iff₀ hRpos).mp hlt1 |>.le, hlt2.le⟩
      filter_upwards [hsmall] with n ⟨hnR, hn1⟩
      have hp0 : 0 ≤ 1 - Real.exp (-(h n)) := by
        linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hh0 n))]
      have hp1 : 1 - Real.exp (-(h n)) ≤ 1 := by linarith [Real.exp_pos (-(h n))]
      have hp_le : 1 - Real.exp (-(h n)) ≤ h n := by linarith [Real.add_one_le_exp (-(h n))]
      have hhnG : ‖h n • G‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hh0 n)]
        exact (mul_le_mul_of_nonneg_left hG_norm_le (hh0 n)).trans hnR
      have hPE : ‖P n - E n‖ ≤ C * (h n) ^ 2 := by
        have hsplit : P n - E n =
            (P n - (1 + (1 - Real.exp (-(h n))) • G)) +
            (((1 - Real.exp (-(h n))) - h n) • G) -
            (E n - 1 - h n • G) := by
          simp only [sub_smul, one_smul]; abel
        rw [hsplit]
        have ht1 : ‖P n - (1 + (1 - Real.exp (-(h n))) • G)‖ ≤ Cprod * (h n) ^ 2 :=
          (hprod_err _ hp0 hp1).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hp0 hp_le 2) hCprod)
        have ht2 : ‖((1 - Real.exp (-(h n))) - h n) • G‖ ≤ ‖G‖ * (h n) ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_left (abs_one_sub_exp_neg_sub_le (hh0 n) hn1) (norm_nonneg G)
        have ht3 : ‖E n - 1 - h n • G‖ ≤ Real.exp 1 * R ^ 2 * (h n) ^ 2 := by
          have h3 := norm_exp_sub_one_sub_le hhnG
          have hsq : ‖h n • G‖ ^ 2 ≤ R ^ 2 * (h n) ^ 2 := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hh0 n), mul_pow, mul_comm]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg G) hG_norm_le 2) (sq_nonneg _)
          exact h3.trans (by nlinarith [Real.exp_pos 1])
        calc ‖(P n - (1 + (1 - Real.exp (-(h n))) • G)) +
                (((1 - Real.exp (-(h n))) - h n) • G) - (E n - 1 - h n • G)‖
            ≤ ‖(P n - (1 + (1 - Real.exp (-(h n))) • G)) +
                (((1 - Real.exp (-(h n))) - h n) • G)‖ + ‖E n - 1 - h n • G‖ := norm_sub_le _ _
          _ ≤ ‖P n - (1 + (1 - Real.exp (-(h n))) • G)‖ +
                ‖((1 - Real.exp (-(h n))) - h n) • G‖ + ‖E n - 1 - h n • G‖ := by
              exact add_le_add (norm_add_le _ _) le_rfl
          _ ≤ Cprod * (h n) ^ 2 + ‖G‖ * (h n) ^ 2 + Real.exp 1 * R ^ 2 * (h n) ^ 2 := by
              exact add_le_add (add_le_add ht1 ht2) ht3
          _ = C * (h n) ^ 2 := by dsimp only [C]; ring
      have hM1 : 1 ≤ Real.exp (h n * R) := Real.one_le_exp (mul_nonneg (hh0 n) hRpos.le)
      have hpow := norm_pow_sub_pow_le h1 hM1 (hP_norm n) (hE_norm n) (m n)
      have hexp_pow : (Real.exp (h n * R)) ^ (m n) = Real.exp (((m n : ℝ) * h n) * R) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hexp_pow] at hpow
      calc ‖P n ^ (m n) - E n ^ (m n)‖
          ≤ (m n : ℝ) * Real.exp (((m n : ℝ) * h n) * R) * ‖P n - E n‖ := hpow
        _ ≤ (m n : ℝ) * Real.exp (((m n : ℝ) * h n) * R) * (C * (h n) ^ 2) :=
            mul_le_mul_of_nonneg_left hPE (by positivity)
        _ = ((m n : ℝ) * h n) * Real.exp (((m n : ℝ) * h n) * R) * C * h n := by ring
    have hrhs_zero : Tendsto (fun n => ((m n : ℝ) * h n) * Real.exp (((m n : ℝ) * h n) * R) * C * h n)
        atTop (nhds 0) := by
      have h1' : Tendsto (fun n => ((m n : ℝ) * h n) * Real.exp (((m n : ℝ) * h n) * R) * C)
          atTop (nhds (τ * Real.exp (τ * R) * C)) :=
        ((hmh_lim.mul ((Real.continuous_exp.tendsto _).comp (hmh_lim.mul_const R))).mul_const C)
      simpa using h1'.mul hh_lim
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound hrhs_zero
  have hsum := hdiff_zero.add hE_lim
  simpa using hsum

/-! ### Hole-hole Laplacian, one-slice matrix product, and Dirichlet energy -/

/-- Hole-hole graph Laplacian `L(B) = ∑_{e ⊆ Bᶜ} (Swap(e) - I)`. -/
noncomputable def holeLap (d l : ℕ) (B : Finset (X d l)) : Matrix (X d l) (X d l) ℝ :=
  ∑ e : E d l, if e.1 ∉ B ∧ tip e ∉ B then permMatX (step d l e) - 1 else 0

/-- Single-slice product of hole-hole edge switches with firing probability `p`. -/
noncomputable def sliceMatHole (d l : ℕ) (B : Finset (X d l)) (p : ℝ) :
    Matrix (X d l) (X d l) ℝ :=
  ((List.finRange (d * V d l)).reverse.map fun r =>
    let e := (eEquiv d l).symm r
    if e.1 ∉ B ∧ tip e ∉ B then (1 - p) • (1 : Matrix (X d l) (X d l) ℝ) + p • permMatX (step d l e)
    else 1).prod

/-- Undirected hole-hole adjacency predicate on `X d l`. -/
def holeAdj {d l : ℕ} (B : Finset (X d l)) (x y : X d l) : Bool :=
  decide (x ∉ B ∧ y ∉ B ∧ ∃ i : Fin d, tip (x, i) = y ∨ tip (y, i) = x)

/-- Edge-summed hole-hole Dirichlet energy `∑_{e ⊆ Bᶜ} (v (tip e) - v e.1)^2`. -/
def holeEnergy (d l : ℕ) (B : Finset (X d l)) (v : X d l → ℝ) : ℝ :=
  ∑ e : E d l, if e.1 ∉ B ∧ tip e ∉ B then (v (tip e) - v e.1) ^ 2 else 0

lemma permMatX_step_transpose {d l : ℕ} (e : E d l) :
    (permMatX (step d l e)).transpose = permMatX (step d l e) := by
  ext x y
  simp only [Matrix.transpose_apply, permMatX]
  have hiff : step d l e x = y ↔ step d l e y = x := by
    constructor <;> intro h
    · rw [← h]; simp [step]
    · rw [← h]; simp [step]
  by_cases hc : step d l e x = y
  · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc)]
  · rw [ite_eq_right hc, ite_eq_right (mt hiff.mpr hc)]

lemma holeLap_transpose (d l : ℕ) (B : Finset (X d l)) :
    (holeLap d l B).transpose = holeLap d l B := by
  unfold holeLap
  rw [Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs
  · rw [Matrix.transpose_sub, permMatX_step_transpose, Matrix.transpose_one]
  · rw [Matrix.transpose_zero]

lemma matExp_holeLap_transpose (d l : ℕ) (B : Finset (X d l)) (t : ℝ) :
    (matExp (t • holeLap d l B)).transpose = matExp (t • holeLap d l B) := by
  rw [matExp_transpose, Matrix.transpose_smul, holeLap_transpose]

lemma tendsto_sliceMatHole_pow {d l : ℕ} (B : Finset (X d l))
    {h : ℕ → ℝ} {m : ℕ → ℕ} {τ : ℝ}
    (hh0 : ∀ n, 0 ≤ h n) (hh_lim : Tendsto h atTop (nhds 0))
    (hmh_lim : Tendsto (fun n => (m n : ℝ) * h n) atTop (nhds τ)) :
    ∀ x y : X d l,
      Tendsto (fun n => ((sliceMatHole d l B (1 - Real.exp (-(h n)))) ^ (m n)) x y)
        atTop (nhds (matExp (τ • holeLap d l B) x y)) := by
  let As : List ((X d l → ℝ) →L[ℝ] (X d l → ℝ)) :=
    (List.finRange (d * V d l)).reverse.map fun r =>
      let e := (eEquiv d l).symm r
      if e.1 ∉ B ∧ tip e ∉ B then matToCLM (permMatX (step d l e) - 1) else 0
  have hAs_sum : As.sum = matToCLM (holeLap d l B) := by
    have hmap : As = ((List.finRange (d * V d l)).reverse.map fun r =>
        let e := (eEquiv d l).symm r
        if e.1 ∉ B ∧ tip e ∉ B then permMatX (step d l e) - 1 else 0).map matToCLM := by
      dsimp only [As]; rw [List.map_map]
      refine List.map_congr_left fun r _ => ?_
      dsimp only [Function.comp_def]
      split_ifs <;> simp [matToCLM_zero]
    rw [hmap, ← matToCLM_list_sum]
    congr 1
    unfold holeLap
    rw [← (eEquiv d l).symm.sum_comp]
    have hlist_sum : ∀ (f : Fin (d * V d l) → Matrix (X d l) (X d l) ℝ),
        ((List.finRange (d * V d l)).reverse.map f).sum = ∑ r : Fin (d * V d l), f r := by
      intro f
      rw [List.map_reverse, List.sum_reverse]
      have hfin : (List.finRange (d * V d l)).toFinset = Finset.univ := by ext r; simp
      rw [← hfin, List.sum_toFinset _ (List.nodup_finRange _)]
    exact hlist_sum _
  have hP_eq (n : ℕ) :
      matToCLM (sliceMatHole d l B (1 - Real.exp (-(h n)))) =
      (As.map fun A => (1 : (X d l → ℝ) →L[ℝ] (X d l → ℝ)) + (1 - Real.exp (-(h n))) • A).prod := by
    unfold sliceMatHole
    rw [matToCLM_list_prod, List.map_map]
    dsimp only [As]
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun r _ => ?_
    dsimp only [Function.comp_def]
    split_ifs
    · simp only [matToCLM_add, matToCLM_smul, matToCLM_sub, matToCLM_one,
        sub_smul, one_smul, smul_sub]
      abel
    · simp [matToCLM_one]
  have h1_le : ‖(1 : (X d l → ℝ) →L[ℝ] (X d l → ℝ))‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
  have hlim_clm := tendsto_list_prod_pow_exp h1_le As hh0 hh_lim hmh_lim
  rw [hAs_sum, ← matToCLM_smul] at hlim_clm
  intro x y
  have hcont := (continuous_clmToMat_entry (d := d) (l := l) x y).tendsto
    (NormedSpace.exp (matToCLM (τ • holeLap d l B)))
  have hcomp := hcont.comp hlim_clm
  refine hcomp.congr fun n => ?_
  dsimp only [Function.comp_def]
  rw [← hP_eq n, ← matToCLM_pow, clmToMat_matToCLM]

lemma isDoublyStoch_matExp_holeLap {d l : ℕ} (B : Finset (X d l)) {τ : ℝ} (hτ : 0 ≤ τ) :
    isDoublyStoch (matExp (τ • holeLap d l B)) := by
  let h : ℕ → ℝ := fun n => τ / ((n + 1 : ℕ) : ℝ)
  let m : ℕ → ℕ := fun n => n + 1
  have hh0 : ∀ n, 0 ≤ h n := fun n => div_nonneg hτ (by positivity)
  have hh_lim : Tendsto h atTop (nhds 0) := by
    have hinv : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (nhds 0) := by
      have h1 := tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      exact h1.congr fun n => by push_cast; rfl
    simpa [h, div_eq_mul_inv] using hinv.const_mul τ
  have hmh_lim : Tendsto (fun n => (m n : ℝ) * h n) atTop (nhds τ) := by
    refine tendsto_const_nhds.congr fun n => ?_
    dsimp only [m, h]
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    field_simp
  have hds_n (n : ℕ) : isDoublyStoch ((sliceMatHole d l B (1 - Real.exp (-(h n)))) ^ (m n)) := by
    have hstep : isDoublyStoch (sliceMatHole d l B (1 - Real.exp (-(h n)))) := by
      unfold sliceMatHole
      refine isDoublyStoch_list_prod _ fun M hM => ?_
      rcases List.mem_map.mp hM with ⟨r, _, rfl⟩
      dsimp only
      split_ifs
      · exact isDoublyStoch_convex isDoublyStoch_one (isDoublyStoch_permMatX _)
          (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hh0 n))])
          (by linarith [Real.exp_pos (-(h n))])
      · exact isDoublyStoch_one
    induction (m n) with
    | zero => simpa using isDoublyStoch_one
    | succ k ih => rw [pow_succ]; exact isDoublyStoch_mul ih hstep
  have hlim := tendsto_sliceMatHole_pow B hh0 hh_lim hmh_lim
  refine ⟨fun i j => ge_of_tendsto' (hlim i j) fun n => (hds_n n).1 i j, fun i => ?_, fun j => ?_⟩
  · have hsum_lim : ∀ (A : Finset (X d l)),
        Tendsto (fun n => ∑ j ∈ A, ((sliceMatHole d l B (1 - Real.exp (-(h n)))) ^ (m n)) i j)
          atTop (nhds (∑ j ∈ A, matExp (τ • holeLap d l B) i j)) := by
      intro A
      induction A using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp only [Finset.sum_insert ha]; exact (hlim i a).add ih
    have hconst : Tendsto (fun n => ∑ j : X d l, ((sliceMatHole d l B (1 - Real.exp (-(h n)))) ^ (m n)) i j)
        atTop (nhds 1) :=
      tendsto_const_nhds.congr fun n => ((hds_n n).2.1 i).symm
    exact tendsto_nhds_unique (hsum_lim Finset.univ) hconst
  · have hsum_lim : ∀ (A : Finset (X d l)),
        Tendsto (fun n => ∑ i ∈ A, ((sliceMatHole d l B (1 - Real.exp (-(h n)))) ^ (m n)) i j)
          atTop (nhds (∑ i ∈ A, matExp (τ • holeLap d l B) i j)) := by
      intro A
      induction A using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp only [Finset.sum_insert ha]; exact (hlim a j).add ih
    have hconst : Tendsto (fun n => ∑ i : X d l, ((sliceMatHole d l B (1 - Real.exp (-(h n)))) ^ (m n)) i j)
        atTop (nhds 1) :=
      tendsto_const_nhds.congr fun n => ((hds_n n).2.2 j).symm
    exact tendsto_nhds_unique (hsum_lim Finset.univ) hconst

/-- In `ZMod (l + 3)`, adding `1` and subtracting `1` give distinct elements (since `l + 3 ≥ 3`). -/
lemma zmod_add_one_ne_sub_one (l : ℕ) (a : ZMod (l + 3)) : a + 1 ≠ a - 1 := by
  intro h
  have h2 : (2 : ZMod (l + 3)) = 0 := by
    have : (a + 1) - (a - 1) = 0 := sub_eq_zero.mpr h
    have hring : (a + 1) - (a - 1) = (2 : ZMod (l + 3)) := by ring
    exact hring ▸ this
  have hval := congrArg ZMod.val h2
  rw [ZMod.val_zero] at hval
  have h2lt : 2 < l + 3 := by omega
  have hval2 : (2 : ZMod (l + 3)).val = 2 := ZMod.val_natCast_of_lt h2lt
  omega

/-- For any two distinct vertices `x, y : X d l`, there is at most one edge `e : E d l`
whose unordered endpoints are `{x, y}`. -/
lemma edge_unique_of_endpoints {d l : ℕ} {e₁ e₂ : E d l} {x y : X d l}
    (h1 : (e₁.1 = x ∧ tip e₁ = y) ∨ (e₁.1 = y ∧ tip e₁ = x))
    (h2 : (e₂.1 = x ∧ tip e₂ = y) ∨ (e₂.1 = y ∧ tip e₂ = x)) :
    e₁ = e₂ := by
  have hdir (e : E d l) (u v : X d l) (he : e.1 = u ∧ tip e = v) :
      ∀ j : Fin d, v j - u j = if j = e.2 then 1 else 0 := fun j => by
    rw [← he.1, ← he.2]; unfold tip; simp
  have hdir_neg (e : E d l) (u v : X d l) (he : e.1 = v ∧ tip e = u) :
      ∀ j : Fin d, v j - u j = if j = e.2 then -1 else 0 := fun j => by
    rw [← he.1, ← he.2]; unfold tip; split_ifs <;> simp
  have h10 : (1 : ZMod (l + 3)) ≠ 0 := fun h => by
    have hv := congrArg ZMod.val h
    rw [ZMod.val_zero, ZMod.val_one'' (by omega)] at hv
    omega
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · have hcoord : ∀ j : Fin d, (if j = e₁.2 then (1 : ZMod (l + 3)) else 0) =
        if j = e₂.2 then 1 else 0 := fun j => (hdir e₁ x y h1 j).symm.trans (hdir e₂ x y h2 j)
    have hi : e₁.2 = e₂.2 := by
      by_contra hne
      have := hcoord e₁.2
      simp only [↓reduceIte, hne] at this
      exact h10 this
    exact Prod.ext (h1.1.trans h2.1.symm) hi
  · exfalso
    have hcoord := (hdir e₁ x y h1 e₁.2).symm.trans (hdir_neg e₂ x y h2 e₁.2)
    simp only [↓reduceIte] at hcoord
    by_cases hi : e₁.2 = e₂.2
    · simp only [hi, ↓reduceIte] at hcoord
      have := zmod_add_one_ne_sub_one l 0
      simp only [zero_add, zero_sub] at this
      exact this hcoord
    · simp only [hi, ↓reduceIte] at hcoord
      exact h10 hcoord
  · exfalso
    have hcoord := (hdir e₂ x y h2 e₂.2).symm.trans (hdir_neg e₁ x y h1 e₂.2)
    simp only [↓reduceIte] at hcoord
    by_cases hi : e₂.2 = e₁.2
    · simp only [hi, ↓reduceIte] at hcoord
      have := zmod_add_one_ne_sub_one l 0
      simp only [zero_add, zero_sub] at this
      exact this hcoord
    · simp only [hi, ↓reduceIte] at hcoord
      exact h10 hcoord
  · have hcoord : ∀ j : Fin d, (if j = e₁.2 then (-1 : ZMod (l + 3)) else 0) =
        if j = e₂.2 then -1 else 0 := fun j => (hdir_neg e₁ x y h1 j).symm.trans (hdir_neg e₂ x y h2 j)
    have hi : e₁.2 = e₂.2 := by
      by_contra hne
      have := hcoord e₁.2
      simp only [↓reduceIte, hne, neg_eq_zero] at this
      exact h10 this
    exact Prod.ext (h1.1.trans h2.1.symm) hi

lemma holeAdj_symm {d l : ℕ} (B : Finset (X d l)) (x y : X d l) :
    holeAdj B x y = holeAdj B y x := by
  unfold holeAdj
  rw [decide_eq_decide]
  constructor <;> rintro ⟨h1, h2, i, hi⟩ <;> exact ⟨h2, h1, i, hi.symm⟩

lemma holeLap_mulVec {d l : ℕ} (B : Finset (X d l)) (v : X d l → ℝ) (x : X d l) :
    (holeLap d l B).mulVec v x =
      ∑ y : X d l, if holeAdj B x y then v y - v x else 0 := by
  have hL : (holeLap d l B).mulVec v x =
      ∑ e : E d l, if e.1 ∉ B ∧ tip e ∉ B then v (step d l e x) - v x else 0 := by
    unfold holeLap
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs
    · simp only [Matrix.sub_apply, Matrix.one_apply, permMatX, sub_mul, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_eq_single (step d l e x)]
        · simp [step]
        · intro y _ hne
          have : step d l e y ≠ x := fun h => hne (by rw [← h]; simp [step])
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_single x]
        · simp
        · intro y _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    · simp
  rw [hL]
  -- Biject nonzero edges touching `x` with neighbors `y` of `x` in `Bᶜ`
  let E_x : Finset (E d l) := Finset.univ.filter fun e => e.1 ∉ B ∧ tip e ∉ B ∧ (e.1 = x ∨ tip e = x)
  let Y_x : Finset (X d l) := Finset.univ.filter fun y => holeAdj B x y = true
  have hL_flt : (∑ e : E d l, if e.1 ∉ B ∧ tip e ∉ B then v (step d l e x) - v x else 0) =
      ∑ e ∈ E_x, (v (step d l e x) - v x) := by
    rw [← Finset.sum_subset (Finset.subset_univ E_x)]
    · refine Finset.sum_congr rfl fun e he => ?_
      have h' := (Finset.mem_filter.mp he).2
      simp [h'.1, h'.2.1]
    · intro e _ hnot
      by_cases hB : e.1 ∉ B ∧ tip e ∉ B
      · rw [ite_eq_left hB]
        have hne1 : x ≠ e.1 := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB.1, hB.2, Or.inl h.symm⟩)
        have hne2 : x ≠ tip e := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB.1, hB.2, Or.inr h.symm⟩)
        simp [step, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      · rw [ite_eq_right hB]
  have hR_flt : (∑ y : X d l, if holeAdj B x y then v y - v x else 0) =
      ∑ y ∈ Y_x, (v y - v x) := by
    rw [← Finset.sum_subset (Finset.subset_univ Y_x)]
    · refine Finset.sum_congr rfl fun y hy => by simp [(Finset.mem_filter.mp hy).2]
    · intro y _ hnot
      have hf : holeAdj B x y ≠ true := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp [hf]
  rw [hL_flt, hR_flt]
  refine Finset.sum_bij (fun e _ => step d l e x) ?_ ?_ ?_ ?_
  · intro e he
    have h' := (Finset.mem_filter.mp he).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true ?_⟩
    rcases h'.2.2 with heq | heq
    · rw [← heq, step, Equiv.swap_apply_left]
      exact ⟨h'.1, h'.2.1, e.2, Or.inl rfl⟩
    · rw [← heq, step, Equiv.swap_apply_right]
      exact ⟨h'.2.1, h'.1, e.2, Or.inr rfl⟩
  · intro e₁ he₁ e₂ he₂ hstep
    have h1' := (Finset.mem_filter.mp he₁).2.2.2
    have h2' := (Finset.mem_filter.mp he₂).2.2.2
    have hep1 : (e₁.1 = x ∧ tip e₁ = step d l e₁ x) ∨ (e₁.1 = step d l e₁ x ∧ tip e₁ = x) := by
      rcases h1' with h | h
      · left; exact ⟨h, by rw [← h]; simp [step]⟩
      · right; exact ⟨by rw [← h]; simp [step], h⟩
    have hep2 : (e₂.1 = x ∧ tip e₂ = step d l e₁ x) ∨ (e₂.1 = step d l e₁ x ∧ tip e₂ = x) := by
      rw [hstep]
      rcases h2' with h | h
      · left; exact ⟨h, by rw [← h]; simp [step]⟩
      · right; exact ⟨by rw [← h]; simp [step], h⟩
    exact edge_unique_of_endpoints hep1 hep2
  · intro y hy
    have hy' := of_decide_eq_true (Finset.mem_filter.mp hy).2
    rcases hy'.2.2 with ⟨i, htip | htip⟩
    · refine ⟨(x, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy'.1, htip ▸ hy'.2.1, Or.inl rfl⟩, ?_⟩
      simp [step, htip]
    · refine ⟨(y, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy'.2.1, htip ▸ hy'.1, Or.inr htip⟩, ?_⟩
      rw [← htip]; simp [step]
  · intro _ _; rfl

lemma holeHeat_eq_holeEnergy {d l : ℕ} (B : Finset (X d l)) (v : X d l → ℝ) :
    ((1 / 2 : ℝ) * ∑ x : X d l, ∑ y : X d l, if holeAdj B x y then (v x - v y) ^ 2 else 0) =
      holeEnergy d l B v := by
  have h2 : (∑ x : X d l, ∑ y : X d l, if holeAdj B x y then (v x - v y) ^ 2 else 0) =
      2 * holeEnergy d l B v := by
    unfold holeEnergy
    have hsplit : 2 * (∑ e : E d l, if e.1 ∉ B ∧ tip e ∉ B then (v (tip e) - v e.1) ^ 2 else 0) =
        (∑ e : E d l, if e.1 ∉ B ∧ tip e ∉ B then (v e.1 - v (tip e)) ^ 2 else 0) +
        (∑ e : E d l, if e.1 ∉ B ∧ tip e ∉ B then (v (tip e) - v e.1) ^ 2 else 0) := by
      rw [two_mul]
      congr 1
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs <;> ring
    rw [hsplit]
    let P_ok : Finset (X d l × X d l) := Finset.univ.filter fun p => holeAdj B p.1 p.2 = true
    have hLHS : (∑ x : X d l, ∑ y : X d l, if holeAdj B x y then (v x - v y) ^ 2 else 0) =
        ∑ p ∈ P_ok, (v p.1 - v p.2) ^ 2 := by
      rw [← Fintype.sum_prod_type', ← Finset.sum_subset (Finset.subset_univ P_ok)]
      · refine Finset.sum_congr rfl fun p hp => by simp [(Finset.mem_filter.mp hp).2]
      · intro p _ hnot
        have hf : holeAdj B p.1 p.2 ≠ true := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [hf]
    rw [hLHS]
    let E_ok : Finset (E d l) := Finset.univ.filter fun e => e.1 ∉ B ∧ tip e ∉ B
    have hsumE (f : E d l → ℝ) :
        (∑ e : E d l, if e.1 ∉ B ∧ tip e ∉ B then f e else 0) = ∑ e ∈ E_ok, f e := by
      rw [← Finset.sum_subset (Finset.subset_univ E_ok)]
      · refine Finset.sum_congr rfl fun e he => by
          have h' := (Finset.mem_filter.mp he).2; simp [h'.1, h'.2]
      · intro e _ hnot
        have hf : ¬ (e.1 ∉ B ∧ tip e ∉ B) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [hf]
    rw [hsumE, hsumE]
    -- Partition `P_ok` into `E_ok.image (e ↦ (e.1, tip e))` and `E_ok.image (e ↦ (tip e, e.1))`
    let f1 : E d l → X d l × X d l := fun e => (e.1, tip e)
    let f2 : E d l → X d l × X d l := fun e => (tip e, e.1)
    have hf1_inj : Function.Injective f1 := fun e₁ e₂ h =>
      edge_unique_of_endpoints (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩)
    have hf2_inj : Function.Injective f2 := fun e₁ e₂ h =>
      edge_unique_of_endpoints (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨(congrArg Prod.snd h).symm, (congrArg Prod.fst h).symm⟩)
    have hdisj : Disjoint (E_ok.image f1) (E_ok.image f2) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨e₁, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨e₂, _, h2eq⟩
      have heq := edge_unique_of_endpoints (x := e₁.1) (y := tip e₁)
        (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨(congrArg Prod.snd h2eq), (congrArg Prod.fst h2eq)⟩)
      subst heq
      exact tip_ne e₁ (congrArg Prod.fst h2eq)
    have hunion : E_ok.image f1 ∪ E_ok.image f2 = P_ok := by
      ext ⟨x, y⟩
      simp only [Finset.mem_union, Finset.mem_image, E_ok, P_ok, Finset.mem_filter,
        Finset.mem_univ, true_and, f1, f2, Prod.mk.injEq, holeAdj, decide_eq_true_eq]
      constructor
      · rintro (⟨e, ⟨h1, h2⟩, rfl, rfl⟩ | ⟨e, ⟨h1, h2⟩, rfl, rfl⟩)
        · exact ⟨h1, h2, e.2, Or.inl rfl⟩
        · exact ⟨h2, h1, e.2, Or.inr rfl⟩
      · rintro ⟨hx, hy, i, htip | htip⟩
        · exact Or.inl ⟨(x, i), ⟨hx, htip ▸ hy⟩, rfl, htip⟩
        · exact Or.inr ⟨(y, i), ⟨hy, htip ▸ hx⟩, htip, rfl⟩
    rw [← hunion, Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => hf1_inj h),
      Finset.sum_image (fun a _ b _ h => hf2_inj h)]
  linarith

end TothDust
