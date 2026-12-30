import Mathlib
import Conjectures.EdgePublic.TothSubsequentialDust.BaseAvg
import Conjectures.EdgePublic.TothSubsequentialDust.MatExpLimit
import Conjectures.EdgePublic.TothSubsequentialDust.ExposureEnergy

open scoped BigOperators Classical
open MeasureTheory Filter Topology Set Matrix

namespace TothSubDust

/-!
# Continuous-Time Simple Random Walk Heat Kernel on the Discrete Torus `X d l`

Defines `P_RW d l t := matExp (t • holeLap d l ∅)`, proves symmetry, semigroup property,
translation invariance, diagonal dominance `P_RW d l t y x ≤ P_RW d l t 0 0`, exact discrete
Fourier diagonalization of `P_RW d l t 0 0`, and the Gaussian/Riemann-sum upper bound yielding
`∑_{j=1}^{s₀} P_RW d l (j * β) 0 0 ≤ ((4π)^(-d/2) * z + ε) * β^(-d/2)`.
-/

section HeatKernelBasics

/-- Continuous-time simple random walk kernel on the discrete torus `X d l`. -/
noncomputable def P_RW (d l : ℕ) (t : ℝ) : Matrix (X d l) (X d l) ℝ :=
  matExp (t • holeLap d l ∅)

lemma P_RW_zero (d l : ℕ) : P_RW d l 0 = 1 := by
  unfold P_RW; rw [zero_smul, matExp_zero]

lemma P_RW_add (d l : ℕ) (s t : ℝ) : P_RW d l (s + t) = P_RW d l s * P_RW d l t :=
  matExp_add_smul s t (holeLap d l ∅)

lemma P_RW_transpose (d l : ℕ) (t : ℝ) : (P_RW d l t).transpose = P_RW d l t :=
  matExp_holeLap_transpose d l ∅ t

lemma isDoublyStoch_P_RW {d l : ℕ} {t : ℝ} (ht : 0 ≤ t) : isDoublyStoch (P_RW d l t) :=
  isDoublyStoch_matExp_holeLap ∅ ht

/-- Helper: `matExp` acts on eigenvectors of `A` by `Real.exp (t * lam)`. -/
private lemma matExp_mulVec_eigen {d l : ℕ} (A : Matrix (X d l) (X d l) ℝ) (t lam : ℝ)
    (v : X d l → ℝ) (hv : A.mulVec v = lam • v) :
    (matExp (t • A)).mulVec v = Real.exp (t * lam) • v := by
  have hpow (n : ℕ) : ((t • A) ^ n).mulVec v = (t * lam) ^ n • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, Matrix.smul_mulVec, hv,
        smul_smul, smul_smul, pow_succ']
      congr 1; ring
  funext x
  have h1 : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • (matToCLM (t • A)) ^ n)
      (NormedSpace.exp (matToCLM (t • A))) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (matToCLM (t • A))
  let ev : ((X d l → ℝ) →L[ℝ] (X d l → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) x).comp (ContinuousLinearMap.apply ℝ (X d l → ℝ) v)
  have h2 := ev.hasSum h1
  have hLHS : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ * (t * lam) ^ n * v x)
      ((matExp (t • A)).mulVec v x) := by
    have hev_exp : ev (NormedSpace.exp (matToCLM (t • A))) = (matExp (t • A)).mulVec v x := by
      rw [← matToCLM_matExp]; rfl
    rw [← hev_exp]
    refine h2.congr_fun fun n => ?_
    rw [← matToCLM_pow, map_smul]
    have hev_n : ev (matToCLM ((t • A) ^ n)) = ((t • A) ^ n).mulVec v x := rfl
    rw [hev_n, hpow n, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]
  have hRHS : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ * (t * lam) ^ n * v x)
      (Real.exp (t * lam) * v x) := by
    have hre : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ * (t * lam) ^ n) (Real.exp (t * lam)) := by
      simpa [Real.exp_eq_exp_ℝ, smul_eq_mul] using
        NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t * lam)
    exact hre.mul_right (v x)
  exact hLHS.unique hRHS

private lemma permMatX_mul_permMatX {d l : ℕ} (σ₁ σ₂ : Equiv.Perm (X d l)) :
    permMatX σ₁ * permMatX σ₂ = permMatX (σ₁ * σ₂) := by
  ext i j
  simp only [Matrix.mul_apply, permMatX]
  rw [Finset.sum_eq_single (σ₂ j)]
  · simp only [Equiv.Perm.mul_apply, ↓reduceIte, mul_one]; rfl
  · intro w _ hne; simp [Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Translation invariance of `P_RW d l t`: `P_RW d l t (x + z) (y + z) = P_RW d l t x y`. -/
lemma P_RW_trans_inv (d l : ℕ) (t : ℝ) (x y z : X d l) :
    P_RW d l t (x + z) (y + z) = P_RW d l t x y := by
  let τ : Equiv.Perm (X d l) := Equiv.addRight z
  let P : Matrix (X d l) (X d l) ℝ := permMatX τ
  have hP_comm_L : P * holeLap d l ∅ = holeLap d l ∅ * P := by
    unfold holeLap
    rw [Matrix.mul_sum, Matrix.sum_mul]
    let eShift : E d l ≃ E d l :=
      { toFun := fun e => (e.1 + z, e.2)
        invFun := fun e => (e.1 - z, e.2)
        left_inv := fun e => Prod.ext (add_sub_cancel_right _ _) rfl
        right_inv := fun e => Prod.ext (sub_add_cancel _ _) rfl }
    rw [← Equiv.sum_comp eShift (fun e : E d l =>
      (if e.1 ∉ (∅ : Finset (X d l)) ∧ tip e ∉ (∅ : Finset (X d l)) then permMatX (step d l e) - 1 else 0) * P)]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Finset.notMem_empty, not_false_eq_true, and_self, ↓reduceIte,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]
    congr 1
    rw [permMatX_mul_permMatX, permMatX_mul_permMatX]
    congr 1
    apply Equiv.ext; intro w
    have htip_add : tip (eShift e) = tip e + z := by
      funext j
      simp only [eShift, Equiv.coe_fn_mk, tip, Pi.add_apply]
      split_ifs <;> ring
    change τ (step d l e w) = step d l (eShift e) (τ w)
    rw [step, step, htip_add]
    change (Equiv.swap e.1 (tip e) w) + z = Equiv.swap (e.1 + z) (tip e + z) (w + z)
    by_cases hw1 : w = e.1
    · subst hw1; simp [Equiv.swap_apply_left]
    · by_cases hw2 : w = tip e
      · subst hw2; simp [Equiv.swap_apply_right]
      · have h1 : w + z ≠ e.1 + z := fun h => hw1 (add_right_cancel h)
        have h2 : w + z ≠ tip e + z := fun h => hw2 (add_right_cancel h)
        rw [Equiv.swap_apply_of_ne_of_ne hw1 hw2, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hP_comm_pow (n : ℕ) : P * (t • holeLap d l ∅) ^ n = (t • holeLap d l ∅) ^ n * P := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← Matrix.mul_assoc, Matrix.mul_smul, hP_comm_L, ← Matrix.smul_mul,
        Matrix.mul_assoc, ih, ← Matrix.mul_assoc, ← pow_succ']
  have hP_comm_exp : P * P_RW d l t = P_RW d l t * P := by
    have h1 : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • (matToCLM (t • holeLap d l ∅)) ^ n)
        (NormedSpace.exp (matToCLM (t • holeLap d l ∅))) :=
      NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (matToCLM (t • holeLap d l ∅))
    have hL := (ContinuousLinearMap.mul ℝ ((X d l → ℝ) →L[ℝ] (X d l → ℝ)) (matToCLM P)).hasSum h1
    have hR := (ContinuousLinearMap.mul ℝ ((X d l → ℝ) →L[ℝ] (X d l → ℝ))).flip (matToCLM P) |>.hasSum h1
    have hEq : (fun n : ℕ => (ContinuousLinearMap.mul ℝ _ (matToCLM P))
          (((n.factorial : ℝ)⁻¹) • (matToCLM (t • holeLap d l ∅)) ^ n)) =
        (fun n : ℕ => ((ContinuousLinearMap.mul ℝ _).flip (matToCLM P))
          (((n.factorial : ℝ)⁻¹) • (matToCLM (t • holeLap d l ∅)) ^ n)) := by
      funext n
      simp only [ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply, map_smul]
      congr 1
      rw [← matToCLM_pow, ← matToCLM_mul, ← matToCLM_mul, hP_comm_pow n]
    rw [hEq] at hL
    have hclm := hL.unique hR
    simp only [ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply,
      ← matToCLM_matExp] at hclm
    rw [← matToCLM_mul, ← matToCLM_mul] at hclm
    have := congrArg clmToMat hclm
    rwa [clmToMat_matToCLM, clmToMat_matToCLM] at this
  have hmul : (P * P_RW d l t) (x + z) y = (P_RW d l t * P) (x + z) y :=
    congrFun (congrFun hP_comm_exp (x + z)) y
  have hL_eval : (P * P_RW d l t) (x + z) y = P_RW d l t x y := by
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single x]
    · simp [P, permMatX, τ]
    · intro w _ hne
      have : τ w ≠ x + z := fun h => hne (add_right_cancel h)
      simp [P, permMatX, this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hR_eval : (P_RW d l t * P) (x + z) y = P_RW d l t (x + z) (y + z) := by
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single (y + z)]
    · simp [P, permMatX, τ]
    · intro w _ hne
      simp [P, permMatX, τ, Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact (hR_eval.symm.trans hmul.symm).trans hL_eval

lemma P_RW_diag_eq (d l : ℕ) (t : ℝ) (x : X d l) :
    P_RW d l t x x = P_RW d l t 0 0 := by
  have h := P_RW_trans_inv d l t 0 0 x
  simpa using h

lemma P_RW_le_diag {d l : ℕ} {t : ℝ} (ht : 0 ≤ t) (x y : X d l) :
    P_RW d l t y x ≤ P_RW d l t 0 0 := by
  have hsplit : P_RW d l t = P_RW d l (t / 2) * P_RW d l (t / 2) := by
    rw [← P_RW_add]; congr 1; ring
  have hsym := P_RW_transpose d l (t / 2)
  have hdiag (z : X d l) : ∑ w : X d l, P_RW d l (t / 2) w z ^ 2 = P_RW d l t 0 0 := by
    rw [← P_RW_diag_eq d l t z, hsplit, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hzw : P_RW d l (t / 2) z w = P_RW d l (t / 2) w z := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hsym w) z
    rw [hzw, sq]
  have hxy : P_RW d l t y x = ∑ w : X d l, P_RW d l (t / 2) w y * P_RW d l (t / 2) w x := by
    rw [hsplit, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hyw : P_RW d l (t / 2) y w = P_RW d l (t / 2) w y := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hsym w) y
    rw [hyw]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (X d l))
    (fun w => P_RW d l (t / 2) w y) (fun w => P_RW d l (t / 2) w x)
  rw [← hxy, hdiag y, hdiag x, ← sq] at hcs
  exact le_of_sq_le_sq hcs ((isDoublyStoch_P_RW ht).1 0 0)

end HeatKernelBasics

section DiscreteFourier

/-- Real Fourier cosine mode on `X d l`. -/
private noncomputable def cosMode (d l : ℕ) (k : Fin d → Fin (l + 3)) (x : X d l) : ℝ :=
  Real.cos (2 * Real.pi * (∑ j : Fin d, ((k j : ℕ) : ℝ) * ((x j).val : ℝ)) / ((l + 3 : ℕ) : ℝ))

/-- Eigenvalue of `holeLap d l ∅` on `cosMode d l k`. -/
private noncomputable def lapEig (d l : ℕ) (k : Fin d → Fin (l + 3)) : ℝ :=
  -2 * ∑ j : Fin d, (1 - Real.cos (2 * Real.pi * ((k j : ℕ) : ℝ) / ((l + 3 : ℕ) : ℝ)))

private lemma cos_zmod_add_one (l : ℕ) (m : ℕ) (a : ZMod (l + 3)) (θ₀ : ℝ) :
    Real.cos (θ₀ + 2 * Real.pi * (m : ℝ) * (((a + 1).val : ℕ) : ℝ) / ((l + 3 : ℕ) : ℝ)) =
    Real.cos (θ₀ + 2 * Real.pi * (m : ℝ) * ((a.val : ℕ) : ℝ) / ((l + 3 : ℕ) : ℝ) +
      2 * Real.pi * (m : ℝ) / ((l + 3 : ℕ) : ℝ)) := by
  have hLpos : (0 : ℝ) < ((l + 3 : ℕ) : ℝ) := by positivity
  haveI : NeZero (l + 3) := ⟨by omega⟩
  have ha_lt : a.val < l + 3 := a.val_lt
  have h1val : (1 : ZMod (l + 3)).val = 1 := ZMod.val_one_eq_one_mod (l + 3) ▸ Nat.mod_eq_of_lt (by omega)
  have hval : (a + 1).val = (a.val + 1) % (l + 3) := by rw [ZMod.val_add, h1val]
  by_cases hwrap : a.val + 1 = l + 3
  · have hz : (a + 1).val = 0 := by rw [hval, hwrap, Nat.mod_self]
    rw [hz, Nat.cast_zero, mul_zero, zero_div, add_zero]
    have hdiff : θ₀ + 2 * Real.pi * (m : ℝ) * ((a.val : ℕ) : ℝ) / ((l + 3 : ℕ) : ℝ) +
        2 * Real.pi * (m : ℝ) / ((l + 3 : ℕ) : ℝ) = θ₀ + (m : ℕ) * (2 * Real.pi) := by
      have hcast : ((a.val : ℕ) : ℝ) + 1 = ((l + 3 : ℕ) : ℝ) := by exact_mod_cast hwrap
      field_simp [hLpos.ne']
      calc θ₀ * ((l + 3 : ℕ) : ℝ) + 2 * Real.pi * (m : ℝ) * ((a.val : ℕ) : ℝ) + 2 * Real.pi * (m : ℝ)
          = θ₀ * ((l + 3 : ℕ) : ℝ) + 2 * Real.pi * (m : ℝ) * (((a.val : ℕ) : ℝ) + 1) := by ring
        _ = θ₀ * ((l + 3 : ℕ) : ℝ) + 2 * Real.pi * (m : ℝ) * ((l + 3 : ℕ) : ℝ) := by rw [hcast]
        _ = ((l + 3 : ℕ) : ℝ) * (θ₀ + 2 * Real.pi * (m : ℝ)) := by ring
    rw [hdiff, Real.cos_add_nat_mul_two_pi]
  · have hlt : a.val + 1 < l + 3 := by omega
    have hnw : (a + 1).val = a.val + 1 := by rw [hval, Nat.mod_eq_of_lt hlt]
    rw [hnw, Nat.cast_add, Nat.cast_one]
    congr 1; ring

private lemma cos_zmod_sub_one (l : ℕ) (m : ℕ) (a : ZMod (l + 3)) (θ₀ : ℝ) :
    Real.cos (θ₀ + 2 * Real.pi * (m : ℝ) * (((a - 1).val : ℕ) : ℝ) / ((l + 3 : ℕ) : ℝ)) =
    Real.cos (θ₀ + 2 * Real.pi * (m : ℝ) * ((a.val : ℕ) : ℝ) / ((l + 3 : ℕ) : ℝ) -
      2 * Real.pi * (m : ℝ) / ((l + 3 : ℕ) : ℝ)) := by
  have h1 := cos_zmod_add_one l m (a - 1) (θ₀ - 2 * Real.pi * (m : ℝ) / ((l + 3 : ℕ) : ℝ))
  have hsub : (a - 1) + 1 = a := sub_add_cancel a 1
  rw [hsub] at h1
  have hL : θ₀ - 2 * Real.pi * (m : ℝ) / ((l + 3 : ℕ) : ℝ) +
      2 * Real.pi * (m : ℝ) * ((a.val : ℕ) : ℝ) / ((l + 3 : ℕ) : ℝ) =
      θ₀ + 2 * Real.pi * (m : ℝ) * ((a.val : ℕ) : ℝ) / ((l + 3 : ℕ) : ℝ) -
      2 * Real.pi * (m : ℝ) / ((l + 3 : ℕ) : ℝ) := by ring
  have hR : θ₀ - 2 * Real.pi * (m : ℝ) / ((l + 3 : ℕ) : ℝ) +
      2 * Real.pi * (m : ℝ) * (((a - 1).val : ℕ) : ℝ) / ((l + 3 : ℕ) : ℝ) +
      2 * Real.pi * (m : ℝ) / ((l + 3 : ℕ) : ℝ) =
      θ₀ + 2 * Real.pi * (m : ℝ) * (((a - 1).val : ℕ) : ℝ) / ((l + 3 : ℕ) : ℝ) := by ring
  rw [hL, hR] at h1
  exact h1.symm

/-- `cosMode d l k` is an exact eigenfunction of `holeLap d l ∅` with eigenvalue `lapEig d l k`. -/
private lemma holeLap_mulVec_cosMode (d l : ℕ) (k : Fin d → Fin (l + 3)) :
    (holeLap d l ∅).mulVec (cosMode d l k) = lapEig d l k • cosMode d l k := by
  funext x
  have hL : (holeLap d l ∅).mulVec (cosMode d l k) x =
      ∑ e : E d l, (cosMode d l k (step d l e x) - cosMode d l k x) := by
    unfold holeLap
    simp only [Finset.notMem_empty, not_false_eq_true, and_self, ↓reduceIte,
      Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Matrix.sub_apply, Matrix.one_apply, permMatX, sub_mul, Finset.sum_sub_distrib]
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
  rw [hL]
  -- Group `E d l = X d l × Fin d` by direction `j : Fin d`: for each `j`, only 2 vertices `e.1` move `x`!
  rw [Fintype.sum_prod_type_right]
  have hdir (j : Fin d) :
      (∑ w : X d l, (cosMode d l k (step d l (w, j) x) - cosMode d l k x)) =
      -2 * (1 - Real.cos (2 * Real.pi * ((k j : ℕ) : ℝ) / ((l + 3 : ℕ) : ℝ))) * cosMode d l k x := by
    let xPrev : X d l := Function.update x j (x j - 1)
    let xNext : X d l := Function.update x j (x j + 1)
    have htip_x : tip (x, j) = xNext := by
      funext r; by_cases hr : r = j <;> simp [tip, xNext, hr]
    have htip_prev : tip (xPrev, j) = x := by
      funext r; by_cases hr : r = j <;> simp [tip, xPrev, hr]
    have hne_prev : xPrev ≠ x := by
      intro h; have hj := congrFun h j
      simp only [xPrev, Function.update_self] at hj
      have h10 : (1 : ZMod (l + 3)) = 0 := by
        have := congrArg (fun a => x j - a) hj
        simpa using this
      haveI : NeZero (l + 3) := ⟨by omega⟩
      have hval1 := congrArg ZMod.val h10
      rw [ZMod.val_zero, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)] at hval1
      omega
    have hstep_x : step d l (x, j) x = xNext := by
      simp [step, htip_x]
    have hstep_prev : step d l (xPrev, j) x = xPrev := by
      rw [show step d l (xPrev, j) x = step d l (xPrev, j) (tip (xPrev, j)) by rw [htip_prev]]
      simp [step]
    have hother (w : X d l) (hw1 : w ≠ x) (hw2 : w ≠ xPrev) : step d l (w, j) x = x := by
      have htip_ne : tip (w, j) ≠ x := by
        intro h
        apply hw2
        funext r
        have hr := congrFun h r
        by_cases hrj : r = j
        · subst hrj; simp only [tip, ↓reduceIte] at hr; simp only [xPrev, Function.update_self]
          rw [← hr]; ring
        · simp only [tip, hrj, ↓reduceIte, add_zero] at hr; simp [xPrev, hrj, hr]
      exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hw1) (Ne.symm htip_ne)
    have hsum2 : (∑ w : X d l, (cosMode d l k (step d l (w, j) x) - cosMode d l k x)) =
        (cosMode d l k xNext - cosMode d l k x) + (cosMode d l k xPrev - cosMode d l k x) := by
      rw [← Finset.sum_subset (s₁ := {x, xPrev}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair (Ne.symm hne_prev), hstep_x, hstep_prev]
      · intro w _ hw
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
        rw [hother w hw.1 hw.2, sub_self]
    rw [hsum2]
    set L : ℝ := ((l + 3 : ℕ) : ℝ)
    set θ₀ : ℝ := 2 * Real.pi * (∑ r ∈ Finset.univ.erase j, ((k r : ℕ) : ℝ) * ((x r).val : ℝ)) / L
    set θ : ℝ := 2 * Real.pi * (∑ r : Fin d, ((k r : ℕ) : ℝ) * ((x r).val : ℝ)) / L
    set φ : ℝ := 2 * Real.pi * ((k j : ℕ) : ℝ) / L
    have hθ_eq : θ = θ₀ + 2 * Real.pi * ((k j : ℕ) : ℝ) * ((x j).val : ℝ) / L := by
      dsimp only [θ, θ₀]
      rw [← Finset.add_sum_erase Finset.univ (fun r => ((k r : ℕ) : ℝ) * ((x r).val : ℝ)) (Finset.mem_univ j)]
      ring
    have hNext_eq : cosMode d l k xNext = Real.cos (θ + φ) := by
      unfold cosMode
      have hsum_upd : (∑ r : Fin d, ((k r : ℕ) : ℝ) * ((xNext r).val : ℝ)) =
          ((k j : ℕ) : ℝ) * (((x j + 1).val : ℕ) : ℝ) +
          ∑ r ∈ Finset.univ.erase j, ((k r : ℕ) : ℝ) * ((x r).val : ℝ) := by
        rw [← Finset.add_sum_erase Finset.univ (fun r => ((k r : ℕ) : ℝ) * ((xNext r).val : ℝ)) (Finset.mem_univ j)]
        congr 1
        · simp [xNext]
        · refine Finset.sum_congr rfl fun r hr => by simp [xNext, (Finset.mem_erase.mp hr).1]
      rw [hsum_upd, show 2 * Real.pi * (((k j : ℕ) : ℝ) * (((x j + 1).val : ℕ) : ℝ) +
            ∑ r ∈ Finset.univ.erase j, ((k r : ℕ) : ℝ) * ((x r).val : ℝ)) / L =
          θ₀ + 2 * Real.pi * ((k j : ℕ) : ℝ) * (((x j + 1).val : ℕ) : ℝ) / L by dsimp only [θ₀]; ring]
      rw [cos_zmod_add_one l (k j).val (x j) θ₀, ← hθ_eq]
    have hPrev_eq : cosMode d l k xPrev = Real.cos (θ - φ) := by
      unfold cosMode
      have hsum_upd : (∑ r : Fin d, ((k r : ℕ) : ℝ) * ((xPrev r).val : ℝ)) =
          ((k j : ℕ) : ℝ) * (((x j - 1).val : ℕ) : ℝ) +
          ∑ r ∈ Finset.univ.erase j, ((k r : ℕ) : ℝ) * ((x r).val : ℝ) := by
        rw [← Finset.add_sum_erase Finset.univ (fun r => ((k r : ℕ) : ℝ) * ((xPrev r).val : ℝ)) (Finset.mem_univ j)]
        congr 1
        · simp [xPrev]
        · refine Finset.sum_congr rfl fun r hr => by simp [xPrev, (Finset.mem_erase.mp hr).1]
      rw [hsum_upd, show 2 * Real.pi * (((k j : ℕ) : ℝ) * (((x j - 1).val : ℕ) : ℝ) +
            ∑ r ∈ Finset.univ.erase j, ((k r : ℕ) : ℝ) * ((x r).val : ℝ)) / L =
          θ₀ + 2 * Real.pi * ((k j : ℕ) : ℝ) * (((x j - 1).val : ℕ) : ℝ) / L by dsimp only [θ₀]; ring]
      rw [cos_zmod_sub_one l (k j).val (x j) θ₀, ← hθ_eq]
    rw [hNext_eq, hPrev_eq, show cosMode d l k x = Real.cos θ from rfl,
      Real.cos_add, Real.cos_sub]
    ring
  simp_rw [hdir]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  rfl

/-- Fourier inversion of `δ_0` on `X d l`: `∑_k cosMode d l k x = if x = 0 then V d l else 0`. -/
private lemma sum_cosMode_eq_delta (d l : ℕ) (x : X d l) :
    (∑ k : Fin d → Fin (l + 3), cosMode d l k x) = if x = 0 then (V d l : ℝ) else 0 := by
  set L : ℕ := l + 3
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  -- Express as `Complex.re` of the product of 1D character sums
  let char1 (a : ZMod L) (m : Fin L) : ℂ :=
    Complex.exp (2 * Real.pi * Complex.I * ((m : ℕ) : ℂ) * ((a.val : ℕ) : ℂ) / (L : ℂ))
  have hcos_re (k : Fin d → Fin L) :
      (cosMode d l k x : ℝ) = (∏ j : Fin d, char1 (x j) (k j)).re := by
    dsimp only [char1]
    rw [← Complex.exp_sum]
    have hsum_eq : (∑ j : Fin d, 2 * Real.pi * Complex.I * ((k j : ℕ) : ℂ) * (((x j).val : ℕ) : ℂ) / (L : ℂ)) =
        ((2 * Real.pi * (∑ j : Fin d, ((k j : ℕ) : ℝ) * (((x j).val : ℕ) : ℝ)) / (L : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      rw [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum_eq, Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
      Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, sub_self, add_zero]
    rfl
  have hsum_re : (∑ k : Fin d → Fin L, cosMode d l k x) =
      (∏ j : Fin d, ∑ m : Fin L, char1 (x j) m).re := by
    simp_rw [hcos_re]
    rw [← Complex.re_sum, Fintype.prod_sum (fun j m => char1 (x j) m)]
  rw [hsum_re]
  have h1D (a : ZMod L) : (∑ m : Fin L, char1 a m) = if a = 0 then (L : ℂ) else 0 := by
    by_cases ha : a = 0
    · subst ha
      rw [ite_eq_left rfl]
      have h1 (m : Fin L) : char1 0 m = 1 := by simp [char1]
      simp [h1]
    · rw [ite_eq_right ha]
      set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (L : ℂ))
      have hchar_pow (m : Fin L) : char1 a m = ω ^ (m : ℕ) := by
        dsimp only [char1, ω]
        rw [← Complex.exp_nat_mul]
        congr 1; ring
      have hω_powL : ω ^ L = 1 := by
        dsimp only [ω]
        rw [← Complex.exp_nat_mul]
        have hLne : (L : ℂ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
        have harg : (L : ℂ) * (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (L : ℂ)) =
            ((a.val : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
          field_simp [hLne]
        rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
      have hω_ne1 : ω ≠ 1 := by
        intro h1
        haveI : NeZero L := ⟨by omega⟩
        have ha_pos : 0 < a.val := by
          by_contra h0; push Not at h0
          have hv : a.val = 0 := Nat.eq_zero_of_le_zero h0
          exact ha (by rw [← ZMod.natCast_zmod_val a, hv, Nat.cast_zero])
        have ha_lt : a.val < L := a.val_lt
        have hre := congrArg Complex.re h1
        have harg : 2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (L : ℂ) =
            ((2 * Real.pi * ((a.val : ℕ) : ℝ) / (L : ℝ) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        dsimp only [ω] at hre
        rw [harg, Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
          Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im,
          Complex.one_re] at hre
        have hcos1 : Real.cos (2 * Real.pi * ((a.val : ℕ) : ℝ) / (L : ℝ)) = 1 := by linarith
        have hθ_pos : 0 < 2 * Real.pi * ((a.val : ℕ) : ℝ) / (L : ℝ) := by positivity
        have hθ_lt : 2 * Real.pi * ((a.val : ℕ) : ℝ) / (L : ℝ) < 2 * Real.pi := by
          have ha_ltR : ((a.val : ℕ) : ℝ) < (L : ℝ) := by exact_mod_cast ha_lt
          rw [div_lt_iff₀ hLpos]
          nlinarith [Real.pi_pos]
        rw [Real.cos_eq_one_iff] at hcos1
        rcases hcos1 with ⟨n, hn⟩
        have hn_pos : (0 : ℝ) < (n : ℝ) := by nlinarith [Real.pi_pos]
        have hn_lt1 : (n : ℝ) < 1 := by nlinarith [Real.pi_pos]
        have hn_gt0 : (0 : ℤ) < n := by exact_mod_cast hn_pos
        have hn_lt1Z : n < 1 := by exact_mod_cast hn_lt1
        omega
      have hgeom : (∑ m : Fin L, char1 a m) = ∑ m ∈ Finset.range L, ω ^ m := by
        simp_rw [hchar_pow]; exact Fin.sum_univ_eq_sum_range (fun m => ω ^ m) L
      rw [hgeom, geom_sum_eq hω_ne1, hω_powL, sub_self, zero_div]
  simp_rw [h1D]
  by_cases hx : x = 0
  · subst hx
    simp only [Pi.zero_apply, ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hV : ((L : ℂ) ^ d).re = (V d l : ℝ) := by
      unfold V; dsimp only [L]
      rw [show ((l + 3 : ℕ) : ℂ) ^ d = ((((l + 3) ^ d : ℕ) : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_re]
    exact hV
  · rw [ite_eq_right hx]
    have hex : ∃ j : Fin d, x j ≠ 0 := by
      by_contra hall; push Not at hall; exact hx (funext hall)
    rcases hex with ⟨j₀, hj₀⟩
    have hprod0 : (∏ j : Fin d, if x j = 0 then (L : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_eq_right hj₀)
    rw [hprod0, Complex.zero_re]

/-- **Exact discrete Fourier formula** for the torus heat-kernel diagonal `P_RW d l t 0 0`. -/
theorem P_RW_diag_dft (d l : ℕ) (t : ℝ) :
    P_RW d l t 0 0 =
      ((1 / ((l + 3 : ℕ) : ℝ)) *
        ∑ m : Fin (l + 3), Real.exp (-2 * t * (1 - Real.cos (2 * Real.pi * ((m : ℕ) : ℝ) / ((l + 3 : ℕ) : ℝ))))) ^ d := by
  have hVpos : (0 : ℝ) < (V d l : ℝ) := by exact_mod_cast V_pos d l
  set δ0 : X d l → ℝ := fun x => if x = 0 then 1 else 0
  have hδ0_eq : δ0 = (V d l : ℝ)⁻¹ • ∑ k : Fin d → Fin (l + 3), cosMode d l k := by
    funext x
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, sum_cosMode_eq_delta]
    dsimp only [δ0]
    split_ifs <;> simp [inv_mul_cancel₀ hVpos.ne']
  have hP00 : P_RW d l t 0 0 = (P_RW d l t).mulVec δ0 0 := by
    simp only [Matrix.mulVec, dotProduct, δ0]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hP00, hδ0_eq, Matrix.mulVec_smul]
  have hlin : (P_RW d l t).mulVec (∑ k : Fin d → Fin (l + 3), cosMode d l k) =
      ∑ k : Fin d → Fin (l + 3), (P_RW d l t).mulVec (cosMode d l k) := by
    funext x
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hlin]
  have heig (k : Fin d → Fin (l + 3)) :
      (P_RW d l t).mulVec (cosMode d l k) = Real.exp (t * lapEig d l k) • cosMode d l k :=
    matExp_mulVec_eigen (holeLap d l ∅) t (lapEig d l k) (cosMode d l k) (holeLap_mulVec_cosMode d l k)
  simp_rw [heig]
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have hcos0 (k : Fin d → Fin (l + 3)) : cosMode d l k 0 = 1 := by
    unfold cosMode; simp
  simp_rw [hcos0, mul_one]
  have hexp_prod (k : Fin d → Fin (l + 3)) :
      Real.exp (t * lapEig d l k) =
      ∏ j : Fin d, Real.exp (-2 * t * (1 - Real.cos (2 * Real.pi * ((k j : ℕ) : ℝ) / ((l + 3 : ℕ) : ℝ)))) := by
    rw [← Real.exp_sum]
    congr 1; unfold lapEig; rw [← Finset.mul_sum]; ring
  simp_rw [hexp_prod]
  rw [← Fintype.prod_sum (fun (_ : Fin d) (m : Fin (l + 3)) =>
      Real.exp (-2 * t * (1 - Real.cos (2 * Real.pi * ((m : ℕ) : ℝ) / ((l + 3 : ℕ) : ℝ))))),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hV_eq : ((V d l : ℝ))⁻¹ = (1 / ((l + 3 : ℕ) : ℝ)) ^ d := by
    unfold V; push_cast; rw [one_div, inv_pow]
  rw [hV_eq, ← mul_pow]

end DiscreteFourier

section GaussianUpperBound

/-- Elementary Taylor lower bound: `1 - cos θ ≥ θ^2 / 2 - θ^4 / 24` for all `θ ≥ 0`. -/
private lemma one_sub_cos_ge_quartic {θ : ℝ} (hθ : 0 ≤ θ) :
    θ ^ 2 / 2 - θ ^ 4 / 24 ≤ 1 - Real.cos θ := by
  let f3 : ℝ → ℝ := fun x => x - Real.sin x
  let f2 : ℝ → ℝ := fun x => x ^ 2 / 2 + Real.cos x - 1
  let f1 : ℝ → ℝ := fun x => x ^ 3 / 6 + Real.sin x - x
  let f0 : ℝ → ℝ := fun x => 1 - Real.cos x - x ^ 2 / 2 + x ^ 4 / 24
  have hf3_nn : ∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ f3 x := fun x hx => by
    have : Real.sin x ≤ x := Real.sin_le hx
    dsimp only [f3]; linarith
  have hf2_mono : MonotoneOn f2 (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact ((continuous_pow 2).div_const 2 |>.add Real.continuous_cos |>.sub continuous_const).continuousOn
    · exact ((differentiable_pow 2).div_const 2 |>.add Real.differentiable_cos |>.sub (differentiable_const 1)).differentiableOn
    · intro x hx
      have hd : HasDerivAt f2 (f3 x) x := by
        have h1 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
          have := (hasDerivAt_pow 2 x).div_const 2
          convert this using 1; ring
        have h2 := (h1.add (Real.hasDerivAt_cos x)).sub (hasDerivAt_const x (1 : ℝ))
        convert h2 using 1; dsimp only [f3]; ring
      rw [hd.deriv]; exact hf3_nn x (le_of_lt (by simpa using hx))
  have hf2_nn : ∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ f2 x := fun x hx => by
    have h0 : f2 0 = 0 := by simp [f2]
    rw [← h0]; exact hf2_mono (Set.mem_Ici.mpr le_rfl) hx hx
  have hf1_mono : MonotoneOn f1 (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact ((continuous_pow 3).div_const 6 |>.add Real.continuous_sin |>.sub continuous_id).continuousOn
    · exact ((differentiable_pow 3).div_const 6 |>.add Real.differentiable_sin |>.sub differentiable_id).differentiableOn
    · intro x hx
      have hd : HasDerivAt f1 (f2 x) x := by
        have h1 : HasDerivAt (fun y : ℝ => y ^ 3 / 6) (x ^ 2 / 2) x := by
          have := (hasDerivAt_pow 3 x).div_const 6
          convert this using 1; ring
        have h2 := (h1.add (Real.hasDerivAt_sin x)).sub (hasDerivAt_id x)
        exact h2
      rw [hd.deriv]; exact hf2_nn x (le_of_lt (by simpa using hx))
  have hf1_nn : ∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ f1 x := fun x hx => by
    have h0 : f1 0 = 0 := by simp [f1]
    rw [← h0]; exact hf1_mono (Set.mem_Ici.mpr le_rfl) hx hx
  have hf0_mono : MonotoneOn f0 (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact (continuous_const.sub Real.continuous_cos |>.sub ((continuous_pow 2).div_const 2) |>.add
        ((continuous_pow 4).div_const 24)).continuousOn
    · exact ((differentiable_const 1).sub Real.differentiable_cos |>.sub ((differentiable_pow 2).div_const 2) |>.add
        ((differentiable_pow 4).div_const 24)).differentiableOn
    · intro x hx
      have hd : HasDerivAt f0 (f1 x) x := by
        have h1 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
          have := (hasDerivAt_pow 2 x).div_const 2
          convert this using 1; ring
        have h2 : HasDerivAt (fun y : ℝ => y ^ 4 / 24) (x ^ 3 / 6) x := by
          have := (hasDerivAt_pow 4 x).div_const 24
          convert this using 1; ring
        have h3 := ((hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x)).sub h1 |>.add h2
        convert h3 using 1; dsimp only [f1]; ring
      rw [hd.deriv]; exact hf1_nn x (le_of_lt (by simpa using hx))
  have h0 : f0 0 = 0 := by simp [f0]
  have hge := hf0_mono (Set.mem_Ici.mpr le_rfl) hθ hθ
  rw [h0] at hge
  dsimp only [f0] at hge
  linarith

/-- Gaussian Riemann-sum bound: for `a > 0`, `L ≥ 1`, `R : ℕ`,
`(2 / L) * ∑_{r ∈ Icc 1 R} exp(-a * (2π r / L)^2) ≤ (4π a)^(-1/2)`. -/
private lemma riemann_gaussian_le {a : ℝ} (ha : 0 < a) (L R : ℕ) (hL : 0 < L) :
    (2 / (L : ℝ)) * ∑ r ∈ Finset.Icc 1 R, Real.exp (-a * (2 * Real.pi * (r : ℝ) / (L : ℝ)) ^ 2) ≤
      (4 * Real.pi * a) ^ (-(1 : ℝ) / 2) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  let g : ℝ → ℝ := fun u => Real.exp (-(4 * Real.pi ^ 2 * a) * u ^ 2)
  have hcoeff : 0 < 4 * Real.pi ^ 2 * a := by positivity
  have hg_anti : AntitoneOn g (Set.Ici 0) := by
    intro u hu v hv huv
    dsimp only [g]
    refine Real.exp_le_exp.mpr ?_
    have hsq : u ^ 2 ≤ v ^ 2 := by nlinarith [Set.mem_Ici.mp hu, Set.mem_Ici.mp hv]
    nlinarith
  have hg_cont : Continuous g := Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))
  have hstep (r : ℕ) (hr : 1 ≤ r) :
      (1 / (L : ℝ)) * Real.exp (-a * (2 * Real.pi * (r : ℝ) / (L : ℝ)) ^ 2) ≤
        ∫ u in (((r - 1 : ℕ) : ℝ) / (L : ℝ))..((r : ℝ) / (L : ℝ)), g u := by
    have hle : (((r - 1 : ℕ) : ℝ) / (L : ℝ)) ≤ ((r : ℝ) / (L : ℝ)) := by
      refine div_le_div_of_nonneg_right ?_ hLpos.le
      exact_mod_cast Nat.sub_le r 1
    have hval : Real.exp (-a * (2 * Real.pi * (r : ℝ) / (L : ℝ)) ^ 2) = g ((r : ℝ) / (L : ℝ)) := by
      dsimp only [g]; congr 1; ring
    rw [hval]
    have hconst : (1 / (L : ℝ)) * g ((r : ℝ) / (L : ℝ)) =
        ∫ _u in (((r - 1 : ℕ) : ℝ) / (L : ℝ))..((r : ℝ) / (L : ℝ)), g ((r : ℝ) / (L : ℝ)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      congr 1
      have hr1 : ((r : ℝ) - ((r - 1 : ℕ) : ℝ)) = 1 := by
        have : (r - 1 : ℕ) + 1 = r := Nat.sub_add_cancel hr
        have hcast : ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) := by exact_mod_cast this
        linarith
      rw [← sub_div, hr1]
    rw [hconst]
    refine intervalIntegral.integral_mono_on hle intervalIntegrable_const
      (hg_cont.intervalIntegrable _ _) fun u hu => ?_
    exact hg_anti (Set.mem_Ici.mpr (div_nonneg (Nat.cast_nonneg _) hLpos.le |>.trans hu.1))
      (Set.mem_Ici.mpr (div_nonneg (Nat.cast_nonneg _) hLpos.le)) hu.2
  have hsum_int : (1 / (L : ℝ)) * ∑ r ∈ Finset.Icc 1 R,
        Real.exp (-a * (2 * Real.pi * (r : ℝ) / (L : ℝ)) ^ 2) ≤
      ∫ u in (0 : ℝ)..((R : ℝ) / (L : ℝ)), g u := by
    rw [Finset.mul_sum]
    have h1 : (∑ r ∈ Finset.Icc 1 R, (1 / (L : ℝ)) * Real.exp (-a * (2 * Real.pi * (r : ℝ) / (L : ℝ)) ^ 2)) ≤
        ∑ r ∈ Finset.Icc 1 R, ∫ u in (((r - 1 : ℕ) : ℝ) / (L : ℝ))..((r : ℝ) / (L : ℝ)), g u :=
      Finset.sum_le_sum fun r hr => hstep r (Finset.mem_Icc.mp hr).1
    refine h1.trans_eq ?_
    -- Reindex `Icc 1 R` as `range R` via `k ↦ k + 1` and telescope!
    have hbij : (∑ r ∈ Finset.Icc 1 R, ∫ u in (((r - 1 : ℕ) : ℝ) / (L : ℝ))..((r : ℝ) / (L : ℝ)), g u) =
        ∑ k ∈ Finset.range R, ∫ u in ((k : ℝ) / (L : ℝ))..(((k + 1 : ℕ) : ℝ) / (L : ℝ)), g u := by
      refine Finset.sum_bij (fun r _ => r - 1) ?_ ?_ ?_ fun r hr => ?_
      · intro r hr; simp only [Finset.mem_Icc] at hr; simp only [Finset.mem_range]; omega
      · intro r₁ hr₁ r₂ hr₂ h; simp only [Finset.mem_Icc] at hr₁ hr₂; omega
      · intro k hk; simp only [Finset.mem_range] at hk
        exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      simp only [Finset.mem_Icc] at hr
      have hsub : r - 1 + 1 = r := Nat.sub_add_cancel hr.1
      rw [hsub]
    rw [hbij]
    have htel := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (a := fun k : ℕ => (k : ℝ) / (L : ℝ)) (f := g) (n := R) (fun k _ => hg_cont.intervalIntegrable _ _)
    simpa only [Nat.cast_zero, zero_div] using htel
  have hIoc_le_Ioi : (∫ u in (0 : ℝ)..((R : ℝ) / (L : ℝ)), g u) ≤ ∫ u in Set.Ioi (0 : ℝ), g u := by
    rw [intervalIntegral.integral_of_le (div_nonneg (Nat.cast_nonneg _) hLpos.le)]
    refine setIntegral_mono_set ?_ (Eventually.of_forall fun u => (Real.exp_pos _).le)
      (Eventually.of_forall fun u hu => hu.1)
    exact (integrable_exp_neg_mul_sq hcoeff).integrableOn
  have hgauss : 2 * (∫ u in Set.Ioi (0 : ℝ), g u) = (4 * Real.pi * a) ^ (-(1 : ℝ) / 2) := by
    dsimp only [g]
    rw [integral_gaussian_Ioi (4 * Real.pi ^ 2 * a)]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hsqrt_eq : Real.sqrt (Real.pi / (4 * Real.pi ^ 2 * a)) = (Real.sqrt (4 * Real.pi * a))⁻¹ := by
      have hdiv : Real.pi / (4 * Real.pi ^ 2 * a) = (4 * Real.pi * a)⁻¹ := by
        field_simp [hpi.ne', ha.ne']
      rw [hdiv, Real.sqrt_inv]
    rw [hsqrt_eq, show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg (by positivity),
      ← Real.sqrt_eq_rpow]
    ring
  calc (2 / (L : ℝ)) * ∑ r ∈ Finset.Icc 1 R, Real.exp (-a * (2 * Real.pi * (r : ℝ) / (L : ℝ)) ^ 2)
      = 2 * ((1 / (L : ℝ)) * ∑ r ∈ Finset.Icc 1 R, Real.exp (-a * (2 * Real.pi * (r : ℝ) / (L : ℝ)) ^ 2)) := by ring
    _ ≤ 2 * ∫ u in (0 : ℝ)..((R : ℝ) / (L : ℝ)), g u := mul_le_mul_of_nonneg_left hsum_int zero_le_two
    _ ≤ 2 * ∫ u in Set.Ioi (0 : ℝ), g u := mul_le_mul_of_nonneg_left hIoc_le_Ioi zero_le_two
    _ = (4 * Real.pi * a) ^ (-(1 : ℝ) / 2) := hgauss

/-- **Pointwise Gaussian + exponential + finite-size upper bound** on `P_RW d l t 0 0`. -/
theorem P_RW_diag_le_gaussian (d l : ℕ) {δ t : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (ht : 0 < t) :
    let θ₀ : ℝ := min 1 (Real.sqrt (12 * δ))
    let c_δ : ℝ := (1 - δ) * θ₀ ^ 2
    0 < c_δ ∧
    P_RW d l t 0 0 ≤
      ((4 * Real.pi * (1 - δ) * t) ^ (-(1 : ℝ) / 2) + Real.exp (-c_δ * t) + 1 / ((l + 3 : ℕ) : ℝ)) ^ d := by
  have hLpos : (0 : ℝ) < ((l + 3 : ℕ) : ℝ) := by positivity
  set θ₀ : ℝ := min 1 (Real.sqrt (12 * δ))
  have hθ₀_pos : 0 < θ₀ := lt_min zero_lt_one (Real.sqrt_pos.mpr (by linarith))
  have hθ₀_le1 : θ₀ ≤ 1 := min_le_left _ _
  have hθ₀_sq : θ₀ ^ 2 ≤ 12 * δ := by
    have h1 : θ₀ ≤ Real.sqrt (12 * δ) := min_le_right _ _
    calc θ₀ ^ 2 ≤ (Real.sqrt (12 * δ)) ^ 2 := by nlinarith
      _ = 12 * δ := Real.sq_sqrt (by linarith)
  set c_δ : ℝ := (1 - δ) * θ₀ ^ 2
  have hc_δ_pos : 0 < c_δ := mul_pos (by linarith) (sq_pos_of_pos hθ₀_pos)
  refine ⟨hc_δ_pos, ?_⟩
  rw [P_RW_diag_dft d l t]
  have h1D_nn : 0 ≤ (1 / ((l + 3 : ℕ) : ℝ)) *
      ∑ m : Fin (l + 3), Real.exp (-2 * t * (1 - Real.cos (2 * Real.pi * ((m : ℕ) : ℝ) / ((l + 3 : ℕ) : ℝ)))) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ => (Real.exp_pos _).le)
  refine pow_le_pow_left₀ h1D_nn ?_ d
  let L : ℕ := l + 3
  have hLne : (L : ℝ) ≠ 0 := hLpos.ne'
  let f (m : ℕ) : ℝ := Real.exp (-2 * t * (1 - Real.cos (2 * Real.pi * (m : ℝ) / (L : ℝ))))
  have hf_sym (r : ℕ) (hr : r ≤ L) : f (L - r) = f r := by
    dsimp only [f]
    have harg : 2 * Real.pi * ((L - r : ℕ) : ℝ) / (L : ℝ) =
        2 * Real.pi - 2 * Real.pi * (r : ℝ) / (L : ℝ) := by
      rw [Nat.cast_sub hr]; field_simp [hLne]
    rw [harg, Real.cos_two_pi_sub]
  have hfold : (∑ m : Fin (l + 3), f m.val) ≤ 1 + 2 * ∑ r ∈ Finset.Icc 1 (L / 2), f r := by
    rw [Fin.sum_univ_eq_sum_range f (l + 3)]
    change (∑ m ∈ Finset.range L, f m) ≤ 1 + 2 * ∑ r ∈ Finset.Icc 1 (L / 2), f r
    have hrange : Finset.range L = insert 0 (Finset.Icc 1 (L / 2) ∪ Finset.Icc (L / 2 + 1) (L - 1)) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]
      omega
    have h0not : (0 : ℕ) ∉ Finset.Icc 1 (L / 2) ∪ Finset.Icc (L / 2 + 1) (L - 1) := by
      simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc 1 (L / 2)) (Finset.Icc (L / 2 + 1) (L - 1)) :=
      Finset.disjoint_left.mpr fun m hm1 hm2 => by
        simp only [Finset.mem_Icc] at hm1 hm2; omega
    rw [hrange, Finset.sum_insert h0not, Finset.sum_union hdisj]
    have hf0 : f 0 = 1 := by simp [f]
    have hhi_le : (∑ m ∈ Finset.Icc (L / 2 + 1) (L - 1), f m) ≤ ∑ r ∈ Finset.Icc 1 (L / 2), f r := by
      have hbij : (∑ m ∈ Finset.Icc (L / 2 + 1) (L - 1), f m) =
          ∑ r ∈ Finset.Icc 1 (L - (L / 2 + 1)), f r := by
        refine Finset.sum_bij (fun m _ => L - m) ?_ ?_ ?_ ?_
        · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
        · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
        · intro r hr; simp only [Finset.mem_Icc] at hr
          exact ⟨L - r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro m hm
          have hm_le : m ≤ L := by simp only [Finset.mem_Icc] at hm; omega
          have h1 := hf_sym (L - m) (Nat.sub_le L m)
          rw [Nat.sub_sub_self hm_le] at h1
          exact h1
      rw [hbij]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun r _ _ => (Real.exp_pos _).le)
      intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
    rw [hf0]; linarith
  -- Split `Icc 1 (L / 2)` into small angles (`2π r / L ≤ θ₀`) and large angles (`θ₀ < 2π r / L`)
  let R : ℕ := min (L / 2) (Nat.floor (θ₀ * (L : ℝ) / (2 * Real.pi)))
  have hsplit_r : (∑ r ∈ Finset.Icc 1 (L / 2), f r) =
      (∑ r ∈ Finset.Icc 1 R, f r) + (∑ r ∈ Finset.Icc (R + 1) (L / 2), f r) := by
    have hunion : Finset.Icc 1 (L / 2) = Finset.Icc 1 R ∪ Finset.Icc (R + 1) (L / 2) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_union]
      have hR_le : R ≤ L / 2 := min_le_left _ _
      omega
    have hdisj : Disjoint (Finset.Icc 1 R) (Finset.Icc (R + 1) (L / 2)) :=
      Finset.disjoint_left.mpr fun r h1 h2 => by simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hunion, Finset.sum_union hdisj]
  -- Bound small angles by Gaussian sum
  have hsmall : (2 / (L : ℝ)) * ∑ r ∈ Finset.Icc 1 R, f r ≤ (4 * Real.pi * (1 - δ) * t) ^ (-(1 : ℝ) / 2) := by
    have hterm (r : ℕ) (hr : r ∈ Finset.Icc 1 R) :
        f r ≤ Real.exp (-(1 - δ) * t * (2 * Real.pi * (r : ℝ) / (L : ℝ)) ^ 2) := by
      set θ : ℝ := 2 * Real.pi * (r : ℝ) / (L : ℝ)
      have hθ_nn : 0 ≤ θ := by positivity
      have hr_le : r ≤ Nat.floor (θ₀ * (L : ℝ) / (2 * Real.pi)) := (Finset.mem_Icc.mp hr).2.trans (min_le_right _ _)
      have hθ_le : θ ≤ θ₀ := by
        have h1 : (r : ℝ) ≤ θ₀ * (L : ℝ) / (2 * Real.pi) :=
          (Nat.cast_le.mpr hr_le).trans (Nat.floor_le (by positivity))
        dsimp only [θ]
        rw [div_le_iff₀ hLpos]
        have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp h1
        linarith
      have hcos_lb : (1 - δ) * θ ^ 2 / 2 ≤ 1 - Real.cos θ := by
        have hq := one_sub_cos_ge_quartic hθ_nn
        have hθsq : θ ^ 2 ≤ 12 * δ := (sq_le_sq' (by linarith) hθ_le).trans hθ₀_sq
        nlinarith [sq_nonneg θ]
      dsimp only [f]
      refine Real.exp_le_exp.mpr ?_
      change -2 * t * (1 - Real.cos θ) ≤ -(1 - δ) * t * θ ^ 2
      nlinarith
    have hle1 : (2 / (L : ℝ)) * ∑ r ∈ Finset.Icc 1 R, f r ≤
        (2 / (L : ℝ)) * ∑ r ∈ Finset.Icc 1 R, Real.exp (-((1 - δ) * t) * (2 * Real.pi * (r : ℝ) / (L : ℝ)) ^ 2) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr => ?_) (by positivity)
      have h1 := hterm r hr
      rwa [show -(1 - δ) * t * (2 * Real.pi * (r : ℝ) / (L : ℝ)) ^ 2 =
        -((1 - δ) * t) * (2 * Real.pi * (r : ℝ) / (L : ℝ)) ^ 2 by ring] at h1
    have hgauss := riemann_gaussian_le (a := (1 - δ) * t) (mul_pos (by linarith) ht) L R (by omega)
    have harg_eq : 4 * Real.pi * ((1 - δ) * t) = 4 * Real.pi * (1 - δ) * t := by ring
    rw [harg_eq] at hgauss
    exact hle1.trans hgauss
  -- Bound large angles by `exp(-c_δ * t)`
  have hlarge : (2 / (L : ℝ)) * ∑ r ∈ Finset.Icc (R + 1) (L / 2), f r ≤ Real.exp (-c_δ * t) := by
    have hterm (r : ℕ) (hr : r ∈ Finset.Icc (R + 1) (L / 2)) : f r ≤ Real.exp (-c_δ * t) := by
      set θ : ℝ := 2 * Real.pi * (r : ℝ) / (L : ℝ)
      have hR_lt : R < L / 2 := by simp only [Finset.mem_Icc] at hr; omega
      have hR_eq : R = Nat.floor (θ₀ * (L : ℝ) / (2 * Real.pi)) := by
        dsimp only [R] at hR_lt ⊢
        exact min_eq_right (by omega)
      have hθ₀_lt_θ : θ₀ < θ := by
        have h1 : θ₀ * (L : ℝ) / (2 * Real.pi) < ((R + 1 : ℕ) : ℝ) := by
          rw [Nat.cast_add R 1, Nat.cast_one, hR_eq]; exact Nat.lt_floor_add_one _
        have h2 : ((R + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
        have h3 : θ₀ * (L : ℝ) / (2 * Real.pi) < (r : ℝ) := lt_of_lt_of_le h1 h2
        dsimp only [θ]
        rw [lt_div_iff₀ hLpos]
        have h4 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp h3
        linarith
      have hθ_le_pi : θ ≤ Real.pi := by
        have hr_le : (r : ℝ) ≤ (L : ℝ) / 2 := by
          have h1 : 2 * r ≤ L := by have := (Finset.mem_Icc.mp hr).2; omega
          have h2 : 2 * (r : ℝ) ≤ (L : ℝ) := by exact_mod_cast h1
          linarith
        dsimp only [θ]
        rw [div_le_iff₀ hLpos]
        nlinarith [Real.pi_pos]
      have hcos_le : Real.cos θ ≤ Real.cos θ₀ := by
        have hθ₀_le_pi : θ₀ ≤ Real.pi := hθ₀_le1.trans (by linarith [Real.pi_gt_three])
        exact Real.strictAntiOn_cos ⟨hθ₀_pos.le, hθ₀_le_pi⟩ ⟨by linarith, hθ_le_pi⟩ hθ₀_lt_θ |>.le
      have hcos0_lb : c_δ / 2 ≤ 1 - Real.cos θ₀ := by
        have hq := one_sub_cos_ge_quartic hθ₀_pos.le
        dsimp only [c_δ]
        nlinarith [sq_nonneg θ₀]
      dsimp only [f]
      refine Real.exp_le_exp.mpr ?_
      change -2 * t * (1 - Real.cos θ) ≤ -c_δ * t
      nlinarith
    have hcard : ((Finset.Icc (R + 1) (L / 2)).card : ℝ) ≤ (L : ℝ) / 2 := by
      have h1 : (Finset.Icc (R + 1) (L / 2)).card ≤ L / 2 := by
        rw [Nat.card_Icc]; omega
      have h2 : 2 * (L / 2) ≤ L := Nat.mul_div_le L 2
      have h3 : 2 * ((Finset.Icc (R + 1) (L / 2)).card : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 2 * (Finset.Icc (R + 1) (L / 2)).card ≤ L)
      linarith
    calc (2 / (L : ℝ)) * ∑ r ∈ Finset.Icc (R + 1) (L / 2), f r
        ≤ (2 / (L : ℝ)) * ∑ _r ∈ Finset.Icc (R + 1) (L / 2), Real.exp (-c_δ * t) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr => hterm r hr) (by positivity)
      _ = (2 / (L : ℝ)) * ((Finset.Icc (R + 1) (L / 2)).card : ℝ) * Real.exp (-c_δ * t) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (2 / (L : ℝ)) * ((L : ℝ) / 2) * Real.exp (-c_δ * t) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by positivity)) (Real.exp_pos _).le
      _ = Real.exp (-c_δ * t) := by field_simp [hLne]
  calc (1 / (L : ℝ)) * ∑ m : Fin L, f m.val
      ≤ (1 / (L : ℝ)) * (1 + 2 * ∑ r ∈ Finset.Icc 1 (L / 2), f r) :=
        mul_le_mul_of_nonneg_left hfold (by positivity)
    _ = 1 / (L : ℝ) + (2 / (L : ℝ)) * ∑ r ∈ Finset.Icc 1 R, f r +
        (2 / (L : ℝ)) * ∑ r ∈ Finset.Icc (R + 1) (L / 2), f r := by rw [hsplit_r]; ring
    _ ≤ 1 / (L : ℝ) + (4 * Real.pi * (1 - δ) * t) ^ (-(1 : ℝ) / 2) + Real.exp (-c_δ * t) := by
        linarith only [hsmall, hlarge]
    _ = (4 * Real.pi * (1 - δ) * t) ^ (-(1 : ℝ) / 2) + Real.exp (-c_δ * t) + 1 / (L : ℝ) := by ring

/-- **Finite-horizon RW return sum bound**:
for any `d ≥ 3` and `ε > 0`, there exists `B_rw > 1` (depending ONLY on `d, ε`) such that
for every `β ≥ B_rw` and every `s₀ : ℕ`, there exists `N_rw` such that for all `l ≥ N_rw`,
`∑ j ∈ Icc 1 s₀, P_RW d l (j * β) 0 0 ≤ ((4π)^(-d/2) * z + ε) * β^(-d/2)`. -/
theorem sum_P_RW_diag_eventually_le {d : ℕ} (hd : 3 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ B_rw : ℝ, 1 < B_rw ∧ ∀ β : ℝ, B_rw ≤ β → ∀ s₀ : ℕ, ∃ N_rw : ℕ, ∀ l : ℕ, N_rw ≤ l →
      (∑ j ∈ Finset.Icc 1 s₀, P_RW d l ((j : ℝ) * β) 0 0) ≤
        ((4 * Real.pi) ^ (-(d : ℝ) / 2) * (∑' i : ℕ, ((i : ℝ) + 1) ^ (-(d : ℝ) / 2)) + ε) *
          β ^ (-(d : ℝ) / 2) := by
  set s : ℝ := (d : ℝ) / 2
  have hs_gt1 : 1 < s := by
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    dsimp only [s]; linarith
  have hsumm : Summable (fun i : ℕ => ((i : ℝ) + 1) ^ (-s)) := by
    have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ s)⁻¹) := Real.summable_nat_rpow_inv.mpr hs_gt1
    have h2 : Summable (fun i : ℕ => (((i + 1 : ℕ) : ℝ) ^ s)⁻¹) :=
      h1.comp_injective (fun a b h => Nat.succ.inj h)
    refine h2.congr fun i => ?_
    rw [Real.rpow_neg (by positivity), Nat.cast_add, Nat.cast_one]
  set z : ℝ := ∑' i : ℕ, ((i : ℝ) + 1) ^ (-s)
  have hz_pos : 0 < z := by
    have h0 : (1 : ℝ) ≤ z := by
      have hterm : ((0 : ℕ) : ℝ) + 1 = 1 := by simp
      have hge := hsumm.le_tsum 0 (fun i _ => Real.rpow_nonneg (by positivity) _)
      simpa [hterm] using hge
    linarith
  have h4pi_pos : 0 < (4 * Real.pi) ^ (-s) := Real.rpow_pos_of_pos (by positivity) _
  set M₀ : ℝ := (4 * Real.pi) ^ (-s) * z
  have hM₀_pos : 0 < M₀ := mul_pos h4pi_pos hz_pos
  -- Choose `δ ∈ (0, 1/2)` and `η > 0` such that `(1 + 2 * η)^d * (1 - δ)^(-s) ≤ 1 + ε / M₀`
  have hcont_1 : ContinuousAt (fun x : ℝ => (1 + 2 * x) ^ d * (1 - x) ^ (-s)) 0 := by
    refine ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).pow d).mul ?_
    exact (continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (show (1 : ℝ) - (0 : ℝ) ≠ 0 by norm_num))
  have hval_0 : (1 + 2 * (0 : ℝ)) ^ d * (1 - (0 : ℝ)) ^ (-s) = 1 := by simp
  have htend := hcont_1.tendsto
  rw [hval_0] at htend
  have hmem : Set.Iio (1 + ε / M₀) ∈ nhds (1 : ℝ) := Iio_mem_nhds (by linarith [div_pos hε hM₀_pos])
  have hev := Metric.mem_nhds_iff.mp (htend hmem)
  rcases hev with ⟨r, hr_pos, hr_sub⟩
  set δ : ℝ := min (r / 2) (1 / 4)
  have hδ0 : 0 < δ := lt_min (half_pos hr_pos) (by norm_num)
  have hδ1 : δ < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  have h1δ_pos : 0 < 1 - δ := by linarith
  have hδ_lt_r : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  have hfactor_le : (1 + 2 * δ) ^ d * (1 - δ) ^ (-s) ≤ 1 + ε / M₀ := by
    have hdist : dist δ 0 < r := by rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]; exact hδ_lt_r
    have hlt : (1 + 2 * δ) ^ d * (1 - δ) ^ (-s) < 1 + ε / M₀ := hr_sub hdist
    exact hlt.le
  set θ₀ : ℝ := min 1 (Real.sqrt (12 * δ))
  set c_δ : ℝ := (1 - δ) * θ₀ ^ 2
  have hc_δ_pos : 0 < c_δ :=
    mul_pos (by linarith) (sq_pos_of_pos (lt_min zero_lt_one (Real.sqrt_pos.mpr (by linarith))))
  -- Choose `B_rw > 1` so that for all `t ≥ B_rw`, `exp(-c_δ * t) ≤ δ * (4π(1-δ) t)^(-1/2)`
  -- i.e. `(4π(1-δ) t)^(1/2) * exp(-c_δ * t) ≤ δ`.
  -- Using `exp(c_δ * t) ≥ 1 + c_δ * t + (c_δ * t)^2 / 2 ≥ c_δ * t`, `(4π t)^(1/2) / (c_δ * t) = √(4π) / (c_δ * √t) ≤ δ`!
  set B_rw : ℝ := max 2 ((4 * Real.pi) / (δ ^ 2 * c_δ ^ 2))
  have hBrw_gt1 : 1 < B_rw := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_left _ _)
  refine ⟨B_rw, hBrw_gt1, fun β hβ s₀ => ?_⟩
  have hβpos : 0 < β := lt_trans zero_lt_one (lt_of_lt_of_le hBrw_gt1 hβ)
  -- Choose `N_rw` so that `1 / (l + 3) ≤ δ * (4π(1-δ) * (max s₀ 1) * β)^(-1/2)`
  set Tmax : ℝ := ((max s₀ 1 : ℕ) : ℝ) * β
  have hTmax_pos : 0 < Tmax := mul_pos (by exact_mod_cast (show 0 < max s₀ 1 by omega)) hβpos
  set N_rw : ℕ := Nat.ceil (Real.sqrt (4 * Real.pi * (1 - δ) * Tmax) / δ)
  refine ⟨N_rw, fun l hl => ?_⟩
  have hLpos : (0 : ℝ) < ((l + 3 : ℕ) : ℝ) := by positivity
  have hinvL_le : 1 / ((l + 3 : ℕ) : ℝ) ≤ δ * (4 * Real.pi * (1 - δ) * Tmax) ^ (-(1 : ℝ) / 2) := by
    have h1 : Real.sqrt (4 * Real.pi * (1 - δ) * Tmax) / δ ≤ ((l + 3 : ℕ) : ℝ) := by
      have hceil : Real.sqrt (4 * Real.pi * (1 - δ) * Tmax) / δ ≤ (N_rw : ℝ) := Nat.le_ceil _
      have hle_l : (N_rw : ℝ) ≤ ((l + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : N_rw ≤ l + 3)
      exact hceil.trans hle_l
    have hsqrt_pos : 0 < Real.sqrt (4 * Real.pi * (1 - δ) * Tmax) :=
      Real.sqrt_pos.mpr (by positivity)
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, one_div,
      inv_le_comm₀ hLpos (mul_pos hδ0 (inv_pos.mpr hsqrt_pos))]
    rw [mul_inv, inv_inv, ← div_eq_inv_mul]
    exact h1
  have hterm_j (j : ℕ) (hj : j ∈ Finset.Icc 1 s₀) :
      P_RW d l ((j : ℝ) * β) 0 0 ≤
        (1 + 2 * δ) ^ d * (1 - δ) ^ (-s) * (4 * Real.pi) ^ (-s) * ((j : ℝ) ^ (-s)) * β ^ (-s) := by
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjs : j ≤ s₀ := (Finset.mem_Icc.mp hj).2
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have ht_pos : 0 < (j : ℝ) * β := mul_pos hj_pos hβpos
    have hgauss := (P_RW_diag_le_gaussian d l hδ0 hδ1 ht_pos).2
    set a_j : ℝ := (4 * Real.pi * (1 - δ) * ((j : ℝ) * β)) ^ (-(1 : ℝ) / 2)
    have ha_j_pos : 0 < a_j := Real.rpow_pos_of_pos (by positivity) _
    have hexp_le : Real.exp (-c_δ * ((j : ℝ) * β)) ≤ δ * a_j := by
      have ht_ge : B_rw ≤ (j : ℝ) * β := by
        have hj1R : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
        exact hβ.trans (le_mul_of_one_le_left hβpos.le hj1R)
      have hct_le : c_δ * ((j : ℝ) * β) ≤ Real.exp (c_δ * ((j : ℝ) * β)) := by
        linarith [Real.add_one_le_exp (c_δ * ((j : ℝ) * β))]
      have hexp_inv : Real.exp (-c_δ * ((j : ℝ) * β)) ≤ (c_δ * ((j : ℝ) * β))⁻¹ := by
        rw [neg_mul, Real.exp_neg]
        exact inv_anti₀ (mul_pos hc_δ_pos ht_pos) hct_le
      have hbase : 4 * Real.pi / (δ ^ 2 * c_δ ^ 2) ≤ (j : ℝ) * β :=
        (le_max_right _ _).trans ht_ge
      have hsq_le : (4 * Real.pi * (1 - δ) * ((j : ℝ) * β)) ≤ (δ * c_δ * ((j : ℝ) * β)) ^ 2 := by
        have h1 : 4 * Real.pi ≤ δ ^ 2 * c_δ ^ 2 * ((j : ℝ) * β) := by
          have := (div_le_iff₀ (by positivity : 0 < δ ^ 2 * c_δ ^ 2)).mp hbase
          linarith
        have h2 : 4 * Real.pi * (1 - δ) ≤ 4 * Real.pi := by nlinarith [Real.pi_pos]
        have h3 := mul_le_mul_of_nonneg_right (h2.trans h1) ht_pos.le
        linarith [show δ ^ 2 * c_δ ^ 2 * ((j : ℝ) * β) * ((j : ℝ) * β) = (δ * c_δ * ((j : ℝ) * β)) ^ 2 by ring]
      have hsqrt_le : Real.sqrt (4 * Real.pi * (1 - δ) * ((j : ℝ) * β)) ≤ δ * c_δ * ((j : ℝ) * β) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ δ * c_δ * ((j : ℝ) * β))]
        exact Real.sqrt_le_sqrt hsq_le
      have hinv_le : (c_δ * ((j : ℝ) * β))⁻¹ ≤ δ * a_j := by
        dsimp only [a_j]
        rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
        have hsqrt_pos : 0 < Real.sqrt (4 * Real.pi * (1 - δ) * ((j : ℝ) * β)) :=
          Real.sqrt_pos.mpr (by positivity)
        rw [inv_le_iff_one_le_mul₀ (mul_pos hc_δ_pos ht_pos)]
        have : δ * (Real.sqrt (4 * Real.pi * (1 - δ) * ((j : ℝ) * β)))⁻¹ * (c_δ * ((j : ℝ) * β)) =
            (δ * c_δ * ((j : ℝ) * β)) / Real.sqrt (4 * Real.pi * (1 - δ) * ((j : ℝ) * β)) := by ring
        rw [this, one_le_div hsqrt_pos]
        exact hsqrt_le
      exact hexp_inv.trans hinv_le
    have hL_le : 1 / ((l + 3 : ℕ) : ℝ) ≤ δ * a_j := by
      refine hinvL_le.trans (mul_le_mul_of_nonneg_left ?_ hδ0.le)
      refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
      have hj_le_max : (j : ℝ) ≤ ((max s₀ 1 : ℕ) : ℝ) := by exact_mod_cast (hjs.trans (le_max_left _ _))
      dsimp only [Tmax]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hj_le_max hβpos.le) (by positivity)
    have hsum_base : a_j + Real.exp (-c_δ * ((j : ℝ) * β)) + 1 / ((l + 3 : ℕ) : ℝ) ≤ (1 + 2 * δ) * a_j := by
      linarith only [hexp_le, hL_le]
    have hbase_nn : 0 ≤ a_j + Real.exp (-c_δ * ((j : ℝ) * β)) + 1 / ((l + 3 : ℕ) : ℝ) := by positivity
    have hpow_le : (a_j + Real.exp (-c_δ * ((j : ℝ) * β)) + 1 / ((l + 3 : ℕ) : ℝ)) ^ d ≤
        ((1 + 2 * δ) * a_j) ^ d := pow_le_pow_left₀ hbase_nn hsum_base d
    have ha_pow : a_j ^ d = (1 - δ) ^ (-s) * (4 * Real.pi) ^ (-s) * (j : ℝ) ^ (-s) * β ^ (-s) := by
      dsimp only [a_j, s]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      have hexp : -(1 : ℝ) / 2 * (d : ℝ) = -((d : ℝ) / 2) := by ring
      rw [hexp, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity)]
      ring
    calc P_RW d l ((j : ℝ) * β) 0 0
        ≤ (a_j + Real.exp (-c_δ * ((j : ℝ) * β)) + 1 / ((l + 3 : ℕ) : ℝ)) ^ d := hgauss
      _ ≤ ((1 + 2 * δ) * a_j) ^ d := hpow_le
      _ = (1 + 2 * δ) ^ d * a_j ^ d := mul_pow _ _ _
      _ = (1 + 2 * δ) ^ d * (1 - δ) ^ (-s) * (4 * Real.pi) ^ (-s) * (j : ℝ) ^ (-s) * β ^ (-s) := by
          rw [ha_pow]; ring
  have hsum_j_le_z : (∑ j ∈ Finset.Icc 1 s₀, (j : ℝ) ^ (-s)) ≤ z := by
    have hbij : (∑ j ∈ Finset.Icc 1 s₀, (j : ℝ) ^ (-s)) =
        ∑ i ∈ Finset.range s₀, ((i : ℝ) + 1) ^ (-s) := by
      refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hj; simp only [Finset.mem_range]; omega
      · intro j₁ h1 j₂ h2 h; simp only [Finset.mem_Icc] at h1 h2; omega
      · intro i hi; simp only [Finset.mem_range] at hi
        exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj; simp only [Finset.mem_Icc] at hj
        have : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by exact_mod_cast Nat.sub_add_cancel hj.1
        rw [this]
    rw [hbij]
    exact hsumm.sum_le_tsum (Finset.range s₀) (fun i _ => Real.rpow_nonneg (by positivity) _)
  have hβpow_nn : 0 ≤ β ^ (-s) := Real.rpow_nonneg hβpos.le _
  have hcoeff_le : (1 + 2 * δ) ^ d * (1 - δ) ^ (-s) * M₀ ≤ M₀ + ε := by
    have h1 := mul_le_mul_of_nonneg_right hfactor_le hM₀_pos.le
    rw [add_mul, one_mul, div_mul_cancel₀ ε hM₀_pos.ne'] at h1
    exact h1
  calc (∑ j ∈ Finset.Icc 1 s₀, P_RW d l ((j : ℝ) * β) 0 0)
      ≤ ∑ j ∈ Finset.Icc 1 s₀,
          (1 + 2 * δ) ^ d * (1 - δ) ^ (-s) * (4 * Real.pi) ^ (-s) * (j : ℝ) ^ (-s) * β ^ (-s) :=
        Finset.sum_le_sum fun j hj => hterm_j j hj
    _ = ((1 + 2 * δ) ^ d * (1 - δ) ^ (-s) * (4 * Real.pi) ^ (-s) *
          ∑ j ∈ Finset.Icc 1 s₀, (j : ℝ) ^ (-s)) * β ^ (-s) := by
        rw [← Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    _ ≤ ((1 + 2 * δ) ^ d * (1 - δ) ^ (-s) * M₀) * β ^ (-s) := by
        refine mul_le_mul_of_nonneg_right ?_ hβpow_nn
        have hpos1 : 0 ≤ (1 + 2 * δ) ^ d * (1 - δ) ^ (-s) * (4 * Real.pi) ^ (-s) :=
          mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg h1δ_pos.le _)) (Real.rpow_nonneg (by positivity) _)
        calc (1 + 2 * δ) ^ d * (1 - δ) ^ (-s) * (4 * Real.pi) ^ (-s) * ∑ j ∈ Finset.Icc 1 s₀, (j : ℝ) ^ (-s)
            ≤ (1 + 2 * δ) ^ d * (1 - δ) ^ (-s) * (4 * Real.pi) ^ (-s) * z :=
              mul_le_mul_of_nonneg_left hsum_j_le_z hpos1
          _ = (1 + 2 * δ) ^ d * (1 - δ) ^ (-s) * M₀ := by dsimp only [M₀]; ring
    _ ≤ (M₀ + ε) * β ^ (-s) := mul_le_mul_of_nonneg_right hcoeff_le hβpow_nn
    _ = ((4 * Real.pi) ^ (-(d : ℝ) / 2) * (∑' i : ℕ, ((i : ℝ) + 1) ^ (-(d : ℝ) / 2)) + ε) *
          β ^ (-(d : ℝ) / 2) := by
        have hneg : -s = -(d : ℝ) / 2 := by dsimp only [s]; ring
        simp only [M₀, z, hneg]

end GaussianUpperBound

end TothSubDust
