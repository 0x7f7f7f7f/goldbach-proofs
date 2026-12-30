import Mathlib
import Conjectures.EdgePublic.TothSubsequentialDust.TorusGeometry
import Conjectures.EdgePublic.TothSubsequentialDust.BootstrapDescent

open scoped BigOperators Classical
open MeasureTheory Filter Topology Set Matrix

namespace TothSubDust

/-!
# Multi-Period Killed-Propagator Monotonicity, Off-Diagonal Decay (Piece i), & Delayed Tail (Piece iii)

Proves:
1. `killedProp_mono`: monotonicity of `killedProp` in the confining ball `ballT d l x₁ A₁ ⊆ ballT d l x₂ A₂`.
2. `expandKilledProd` / `expandKilledSlice`: expanding-ball `s₀`-period killed products with
   exact `s₀`-step exit mass bound `≤ s₀ * (2 ⌊s₀ A⌋ + 1)^d * exp(-c_exit * β)`.
3. **Piece (i)** (`offdiag_multiperiod_le`): for `U`-separated `T` (`s₀ * A < U`),
   `(1 / m) * ∑ x ∈ T, ∑ y ∈ T.erase x, E[(K^j) y x] ≤ j * (2 ⌊j A⌋ + 1)^d * exp(-c_exit * β)`.
4. **Piece (iii)** (`delayed_tail_ipX_le`): delayed tail `(1 / m) * E[ipX (K^{s₀} η) g]` bounded by
   `O(s₀^((2-d)/4) * β^(-d/2)) + o_{s₀}(β^(-d/2)) + o_L(1) + O(√(m / (q * L^d)) * β^(-d/4))`.
-/

section BallMonotonicity

/-- Entrywise monotonicity of `killedStep` in the confining ball `ballT x₁ A₁ ⊆ ballT x₂ A₂`. -/
lemma killedStep_mono {d l : ℕ} (B : Finset (X d l)) {x₁ x₂ : X d l} {A₁ A₂ t : ℝ}
    (ht : 0 ≤ t) (hsub : ballT d l x₁ A₁ ⊆ ballT d l x₂ A₂) :
    ∀ x y : X d l, killedStep d l B x₁ A₁ t x y ≤ killedStep d l B x₂ A₂ t x y := by
  let h : ℕ → ℝ := fun n => t / ((n + 1 : ℕ) : ℝ)
  let m : ℕ → ℕ := fun n => n + 1
  have hh0 (n : ℕ) : 0 ≤ h n := div_nonneg ht (by positivity)
  have hh_lim : Tendsto h atTop (nhds 0) := by
    have hinv : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (nhds 0) := by
      have h1 := tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      exact h1.congr fun n => by push_cast; rfl
    simpa [h, div_eq_mul_inv] using hinv.const_mul t
  have hmh_lim : Tendsto (fun n => (m n : ℝ) * h n) atTop (nhds t) := by
    refine tendsto_const_nhds.congr fun n => ?_
    dsimp only [m, h]
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    exact (mul_div_cancel₀ t hpos.ne').symm
  let p : ℕ → ℝ := fun n => 1 - Real.exp (-(h n))
  have hp_lim : Tendsto p atTop (nhds 0) := by
    have h1 := (Real.continuous_exp.tendsto 0).comp hh_lim.neg
    simpa [p] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  have hp0 (n : ℕ) : 0 ≤ p n := by
    dsimp only [p]; linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hh0 n))]
  have hsmall : ∀ᶠ n : ℕ in atTop, ((Fintype.card (E d l) : ℕ) : ℝ) * p n ≤ 1 := by
    have h1 : Tendsto (fun n => ((Fintype.card (E d l) : ℕ) : ℝ) * p n) atTop (nhds 0) := by
      simpa using hp_lim.const_mul ((Fintype.card (E d l) : ℕ) : ℝ)
    exact h1.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hlim_killed (x₀ : X d l) (A : ℝ) (x y : X d l) :
      Tendsto (fun n => ((projBall d l x₀ A * (1 + p n • holeLap d l B) * projBall d l x₀ A) ^ (m n)) x y)
        atTop (nhds (killedStep d l B x₀ A t x y)) := by
    have hclm := tendsto_list_prod_pow_exp (𝔸 := (X d l → ℝ) →L[ℝ] (X d l → ℝ))
      ContinuousLinearMap.norm_id_le [matToCLM (killedLap d l B x₀ A)] hh0 hh_lim hmh_lim
    simp only [List.map_singleton, List.prod_singleton, List.sum_singleton] at hclm
    have hlim_L : Tendsto (fun n => ((1 + p n • killedLap d l B x₀ A) ^ (m n)) x y)
        atTop (nhds (matExp (t • killedLap d l B x₀ A) x y)) := by
      have hcont : Continuous (fun T : (X d l → ℝ) →L[ℝ] (X d l → ℝ) => clmToMat T x y) := by
        change Continuous (fun T : (X d l → ℝ) →L[ℝ] (X d l → ℝ) => T (Pi.single y 1) x)
        exact (continuous_apply x).comp (ContinuousLinearMap.apply ℝ (X d l → ℝ) (Pi.single y 1)).continuous
      have h1 := (hcont.tendsto _).comp hclm
      have htar : clmToMat (NormedSpace.exp (t • matToCLM (killedLap d l B x₀ A))) x y =
          matExp (t • killedLap d l B x₀ A) x y := by
        unfold matExp; rw [matToCLM_smul]
      rw [htar] at h1
      refine h1.congr fun n => ?_
      dsimp only [Function.comp_def, p]
      have hpow_clm : ∀ k : ℕ, clmToMat ((1 + (1 - Real.exp (-(h n))) • matToCLM (killedLap d l B x₀ A)) ^ k) =
          (1 + (1 - Real.exp (-(h n))) • killedLap d l B x₀ A) ^ k := by
        intro k; induction k with
        | zero => simp [clmToMat_one]
        | succ k ih =>
          rw [pow_succ, pow_succ, clmToMat_mul, ih]
          congr 1
          rw [← matToCLM_one, ← matToCLM_smul, ← matToCLM_add, clmToMat_matToCLM]
      rw [hpow_clm]
    have hpow_eq (n : ℕ) :
        (projBall d l x₀ A * (1 + p n • holeLap d l B) * projBall d l x₀ A) ^ (m n) =
        projBall d l x₀ A * ((1 + p n • killedLap d l B x₀ A) ^ (m n)) * projBall d l x₀ A := by
      have h1 : projBall d l x₀ A * (1 + p n • holeLap d l B) * projBall d l x₀ A =
          projBall d l x₀ A * (1 + p n • killedLap d l B x₀ A) * projBall d l x₀ A := by
        simp only [Matrix.mul_add, Matrix.add_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul,
          projBall_mul_projBall, projBall_mul_killedLap, killedLap_mul_projBall]
        rfl
      rw [h1]
      have hgen : ∀ k : ℕ,
          (projBall d l x₀ A * (1 + p n • killedLap d l B x₀ A) * projBall d l x₀ A) ^ (k + 1) =
          projBall d l x₀ A * ((1 + p n • killedLap d l B x₀ A) ^ (k + 1)) * projBall d l x₀ A := by
        intro k; induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, ih, pow_succ]
          have hcomm : projBall d l x₀ A * (1 + p n • killedLap d l B x₀ A) =
              (1 + p n • killedLap d l B x₀ A) * projBall d l x₀ A := by
            simp only [Matrix.mul_add, Matrix.add_mul, mul_one, one_mul, Matrix.mul_smul,
              Matrix.smul_mul, projBall_mul_killedLap, killedLap_mul_projBall]
          calc projBall d l x₀ A * (1 + p n • killedLap d l B x₀ A) ^ (k + 1) * projBall d l x₀ A *
                (projBall d l x₀ A * (1 + p n • killedLap d l B x₀ A) * projBall d l x₀ A)
              = projBall d l x₀ A * (1 + p n • killedLap d l B x₀ A) ^ (k + 1) *
                  (projBall d l x₀ A * projBall d l x₀ A) * (1 + p n • killedLap d l B x₀ A) * projBall d l x₀ A := by
                simp only [Matrix.mul_assoc]
            _ = projBall d l x₀ A * (1 + p n • killedLap d l B x₀ A) ^ (k + 1) *
                  (projBall d l x₀ A * (1 + p n • killedLap d l B x₀ A)) * projBall d l x₀ A := by
                rw [projBall_mul_projBall]; simp only [Matrix.mul_assoc]
            _ = projBall d l x₀ A * (1 + p n • killedLap d l B x₀ A) ^ (k + 1) *
                  (1 + p n • killedLap d l B x₀ A) * (projBall d l x₀ A * projBall d l x₀ A) := by
                rw [hcomm]; simp only [Matrix.mul_assoc]
            _ = projBall d l x₀ A * ((1 + p n • killedLap d l B x₀ A) ^ (k + 1) * (1 + p n • killedLap d l B x₀ A)) *
                  projBall d l x₀ A := by
                rw [projBall_mul_projBall]; simp only [Matrix.mul_assoc]
      exact hgen n
    have htar : killedStep d l B x₀ A t x y =
        if x ∈ ballT d l x₀ A ∧ y ∈ ballT d l x₀ A then matExp (t • killedLap d l B x₀ A) x y else 0 := by
      unfold killedStep
      rw [mul_projBall_apply, projBall_mul_apply]
      by_cases hx : x ∈ ballT d l x₀ A <;> by_cases hy : y ∈ ballT d l x₀ A <;> simp [hx, hy]
    rw [htar]
    have hstep_eq (n : ℕ) :
        ((projBall d l x₀ A * (1 + p n • holeLap d l B) * projBall d l x₀ A) ^ (m n)) x y =
        if x ∈ ballT d l x₀ A ∧ y ∈ ballT d l x₀ A then ((1 + p n • killedLap d l B x₀ A) ^ (m n)) x y else 0 := by
      rw [hpow_eq n, mul_projBall_apply, projBall_mul_apply]
      by_cases hx : x ∈ ballT d l x₀ A <;> by_cases hy : y ∈ ballT d l x₀ A <;> simp [hx, hy]
    simp_rw [hstep_eq]
    by_cases hxy : x ∈ ballT d l x₀ A ∧ y ∈ ballT d l x₀ A
    · simp only [hxy, ↓reduceIte]; exact hlim_L
    · simp only [hxy]; exact tendsto_const_nhds
  intro x y
  refine le_of_tendsto_of_tendsto (hlim_killed x₁ A₁ x y) (hlim_killed x₂ A₂ x y) ?_
  filter_upwards [hsmall] with n hsm
  have hM0 : ∀ a b : X d l, 0 ≤ (1 + p n • holeLap d l B) a b := by
    intro a b
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, holeLap,
      Matrix.sum_apply]
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte]
      have hge : -(Fintype.card (E d l) : ℝ) ≤ ∑ e : E d l,
          ((if e.1 ∉ B ∧ tip e ∉ B then permMatX (step d l e) - 1 else 0) : Matrix (X d l) (X d l) ℝ) a a := by
        calc -(Fintype.card (E d l) : ℝ)
            = ∑ _e : E d l, (-1 : ℝ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
          _ ≤ _ := Finset.sum_le_sum fun e _ => by
            split_ifs
            · simp only [Matrix.sub_apply, Matrix.one_apply_eq, permMatX]; split_ifs <;> norm_num
            · simp only [Matrix.zero_apply]; norm_num
      have hmul := mul_le_mul_of_nonneg_left hge (hp0 n)
      linarith only [hsm, hmul]
    · rw [ite_eq_right hab, zero_add]
      refine mul_nonneg (hp0 n) (Finset.sum_nonneg fun e _ => ?_)
      split_ifs
      · simp only [Matrix.sub_apply, Matrix.one_apply, hab, ↓reduceIte, sub_zero, permMatX]
        split_ifs <;> norm_num
      · simp only [Matrix.zero_apply]; norm_num
  have h10 (a b : X d l) : 0 ≤ (projBall d l x₁ A₁ * (1 + p n • holeLap d l B) * projBall d l x₁ A₁) a b := by
    rw [mul_projBall_apply, projBall_mul_apply]
    split_ifs <;> [exact hM0 a b; exact le_rfl; exact le_rfl]
  have h12 (a b : X d l) :
      (projBall d l x₁ A₁ * (1 + p n • holeLap d l B) * projBall d l x₁ A₁) a b ≤
      (projBall d l x₂ A₂ * (1 + p n • holeLap d l B) * projBall d l x₂ A₂) a b := by
    rw [mul_projBall_apply, projBall_mul_apply, mul_projBall_apply, projBall_mul_apply]
    by_cases hb1 : b ∈ ballT d l x₁ A₁
    · have hb2 : b ∈ ballT d l x₂ A₂ := hsub hb1
      rw [ite_eq_left hb1, ite_eq_left hb2]
      by_cases ha1 : a ∈ ballT d l x₁ A₁
      · rw [ite_eq_left ha1, ite_eq_left (hsub ha1)]
      · rw [ite_eq_right ha1]; split_ifs <;> [exact hM0 a b; exact le_rfl]
    · rw [ite_eq_right hb1]; split_ifs <;> [exact hM0 a b; exact le_rfl; exact le_rfl]
  exact (matrix_nonneg_pow_le h10 h12 (m n)).2 x y

private lemma list_prod_nonneg_le {d l : ℕ} {ι : Type*}
    (F1 F2 : ι → Matrix (X d l) (X d l) ℝ)
    (hstep : ∀ j, (∀ x y, 0 ≤ F1 j x y) ∧ (∀ x y, F1 j x y ≤ F2 j x y)) :
    ∀ L : List ι,
      (∀ x y, 0 ≤ (L.map F1).prod x y) ∧
      (∀ x y, (L.map F1).prod x y ≤ (L.map F2).prod x y) := by
  intro L; induction L with
  | nil =>
    refine ⟨fun x y => by simp [Matrix.one_apply]; split_ifs <;> norm_num, fun x y => le_rfl⟩
  | cons a tl ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
    exact matrix_nonneg_mul_le (hstep a).1 ih.1 (hstep a).2 ih.2

/-- Entrywise monotonicity of `killedProp` in the confining ball `ballT x₁ A₁ ⊆ ballT x₂ A₂`. -/
lemma killedProp_mono {d l : ℕ} (β : ℝ) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool))
    {x₁ x₂ : X d l} {A₁ A₂ : ℝ} (hsub : ballT d l x₁ A₁ ⊆ ballT d l x₂ A₂)
    (t₁ t₂ : ℝ) :
    ∀ x y : X d l,
      killedProp d l β T ω x₁ A₁ t₁ t₂ x y ≤ killedProp d l β T ω x₂ A₂ t₁ t₂ x y := by
  unfold killedProp
  split_ifs
  · have hstep (j : Fin (ω.1.1 + 1)) :
        (∀ x y, 0 ≤ killedSegStep d l β T ω x₁ A₁ t₁ t₂ j x y) ∧
        (∀ x y, killedSegStep d l β T ω x₁ A₁ t₁ t₂ j x y ≤ killedSegStep d l β T ω x₂ A₂ t₁ t₂ j x y) := by
      unfold killedSegStep
      have hdur : 0 ≤ segDur β ω.1 t₁ t₂ j.val := le_max_left 0 _
      have hdiff1 := (killedStep_bounds (segBlocked d l T ω j.val) x₁ A₁ hdur).1
      have hdiff12 := killedStep_mono (segBlocked d l T ω j.val) hdur hsub
      by_cases hlt : j.val < ω.1.1
      · rw [dite_eq_left hlt, dite_eq_left hlt]
        by_cases hc : t₁ < ω.1.2.1 ⟨j.val, hlt⟩ ∧ ω.1.2.1 ⟨j.val, hlt⟩ ≤ t₂
        · rw [ite_eq_left hc, ite_eq_left hc]
          have hP0 (x y : X d l) : 0 ≤ permMatX (jumpPerm d l T ω ⟨j.val, hlt⟩) x y := by
            unfold permMatX; split_ifs <;> norm_num
          have hA0 (x y : X d l) :
              0 ≤ (projBall d l x₁ A₁ * permMatX (jumpPerm d l T ω ⟨j.val, hlt⟩) * projBall d l x₁ A₁) x y := by
            rw [mul_projBall_apply, projBall_mul_apply]; split_ifs <;> [exact hP0 x y; exact le_rfl; exact le_rfl]
          have hA12 (x y : X d l) :
              (projBall d l x₁ A₁ * permMatX (jumpPerm d l T ω ⟨j.val, hlt⟩) * projBall d l x₁ A₁) x y ≤
              (projBall d l x₂ A₂ * permMatX (jumpPerm d l T ω ⟨j.val, hlt⟩) * projBall d l x₂ A₂) x y := by
            rw [mul_projBall_apply, projBall_mul_apply, mul_projBall_apply, projBall_mul_apply]
            by_cases hy1 : y ∈ ballT d l x₁ A₁
            · rw [ite_eq_left hy1, ite_eq_left (hsub hy1)]
              by_cases hx1 : x ∈ ballT d l x₁ A₁
              · rw [ite_eq_left hx1, ite_eq_left (hsub hx1)]
              · rw [ite_eq_right hx1]; split_ifs <;> [exact hP0 x y; exact le_rfl]
            · rw [ite_eq_right hy1]; split_ifs <;> [exact hP0 x y; exact le_rfl; exact le_rfl]
          exact matrix_nonneg_mul_le hA0 hdiff1 hA12 hdiff12
        · rw [ite_eq_right hc, ite_eq_right hc, projBall_mul_killedStep, projBall_mul_killedStep]
          exact ⟨hdiff1, hdiff12⟩
      · rw [dite_eq_right hlt, dite_eq_right hlt]; exact ⟨hdiff1, hdiff12⟩
    exact (list_prod_nonneg_le _ _ hstep (List.finRange (ω.1.1 + 1)).reverse).2
  · intro x y
    rw [projBall_apply, projBall_apply]
    by_cases hxy : x = y
    · subst hxy; simp only [true_and]
      by_cases hx : x ∈ ballT d l x₁ A₁
      · rw [ite_eq_left hx, ite_eq_left (hsub hx)]
      · rw [ite_eq_right hx]; split_ifs <;> norm_num
    · simp [hxy]

end BallMonotonicity

section ExpandingBallProducts

/-- Expanding-ball `k`-period killed product:
`Q_k * Q_{k-1} * ... * Q_1` with radii `A, 2A, ..., kA` centered at `x`. -/
noncomputable def expandKilledProd (d l : ℕ) (β : ℝ) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) (x : X d l) (A : ℝ) : ℕ → Matrix (X d l) (X d l) ℝ
  | 0 => 1
  | k + 1 => killedProp d l β T ω x (((k + 1 : ℕ) : ℝ) * A) 0 β * expandKilledProd d l β T ω x A k

/-- Expanding-ball `s₀`-period killed slice ending at `u ∈ [0, β]`:
`killedProp(x, s₀*A, 0, u) * expandKilledProd(x, A, s₀ - 1)`. -/
noncomputable def expandKilledSlice (d l : ℕ) (β : ℝ) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) (x : X d l) (A : ℝ) (s₀ : ℕ) (u : ℝ) :
    Matrix (X d l) (X d l) ℝ :=
  killedProp d l β T ω x ((s₀ : ℝ) * A) 0 u * expandKilledProd d l β T ω x A (s₀ - 1)

lemma measurable_expandKilledProd_entry (d l : ℕ) (β : ℝ) (T : Finset (X d l))
    (x : X d l) (A : ℝ) : ∀ k : ℕ, ∀ y z : X d l,
    Measurable fun ω => expandKilledProd d l β T ω x A k y z := by
  intro k; induction k with
  | zero => intro y z; exact measurable_const
  | succ k ih =>
    intro y z
    change Measurable fun ω => ∑ w : X d l,
      killedProp d l β T ω x (((k + 1 : ℕ) : ℝ) * A) 0 β y w * expandKilledProd d l β T ω x A k w z
    exact Finset.measurable_sum Finset.univ fun w _ =>
      (measurable_killedProp_entry β T x (((k + 1 : ℕ) : ℝ) * A) 0 β y w).mul (ih w z)

lemma measurable_expandKilledSlice_entry (d l : ℕ) (β : ℝ) (T : Finset (X d l))
    (x : X d l) (A : ℝ) (s₀ : ℕ) (u : ℝ) (y z : X d l) :
    Measurable fun ω => expandKilledSlice d l β T ω x A s₀ u y z := by
  change Measurable fun ω => ∑ w : X d l,
    killedProp d l β T ω x ((s₀ : ℝ) * A) 0 u y w * expandKilledProd d l β T ω x A (s₀ - 1) w z
  exact Finset.measurable_sum Finset.univ fun w _ =>
    (measurable_killedProp_entry β T x ((s₀ : ℝ) * A) 0 u y w).mul
      (measurable_expandKilledProd_entry d l β T x A (s₀ - 1) w z)

lemma expandKilledProd_bounds (d l : ℕ) (β : ℝ) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) (x : X d l) (A : ℝ) :
    ∀ k : ℕ,
      (∀ y z, 0 ≤ expandKilledProd d l β T ω x A k y z) ∧
      (∀ y z, expandKilledProd d l β T ω x A k y z ≤ ((contKernel d l β T ω) ^ k) y z) := by
  intro k; induction k with
  | zero =>
    exact ⟨fun y z => by simp [expandKilledProd, Matrix.one_apply]; split_ifs <;> norm_num,
      fun y z => le_rfl⟩
  | succ k ih =>
    rw [pow_succ']
    exact matrix_nonneg_mul_le (killedProp_bounds d l β T ω x _ 0 β).1 ih.1
      (killedProp_bounds d l β T ω x _ 0 β).2 ih.2

lemma expandKilledSlice_bounds (d l : ℕ) (β : ℝ) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) (x : X d l) (A : ℝ) (s₀ : ℕ) (u : ℝ) :
    (∀ y z, 0 ≤ expandKilledSlice d l β T ω x A s₀ u y z) ∧
    (∀ y z, expandKilledSlice d l β T ω x A s₀ u y z ≤
      (contProp d l β T ω 0 u * (contKernel d l β T ω) ^ (s₀ - 1)) y z) :=
  matrix_nonneg_mul_le (killedProp_bounds d l β T ω x _ 0 u).1
    (expandKilledProd_bounds d l β T ω x A (s₀ - 1)).1
    (killedProp_bounds d l β T ω x _ 0 u).2
    (expandKilledProd_bounds d l β T ω x A (s₀ - 1)).2

lemma expandKilledProd_le_pow {d l : ℕ} {β A : ℝ} (hA : 0 ≤ A) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) (x : X d l) {R : ℝ} :
    ∀ k : ℕ, (k : ℝ) * A ≤ R →
      ∀ y z, expandKilledProd d l β T ω x A k y z ≤ ((killedProp d l β T ω x R 0 β) ^ k) y z := by
  intro k; induction k with
  | zero => intro _ y z; exact le_rfl
  | succ k ih =>
    intro hR
    have hR_prev : (k : ℝ) * A ≤ R := by
      have : (k : ℝ) * A ≤ ((k + 1 : ℕ) : ℝ) * A :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hA
      linarith
    have hsub : ballT d l x (((k + 1 : ℕ) : ℝ) * A) ⊆ ballT d l x R := fun w hw => by
      simp only [ballT, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact hw.trans hR
    rw [pow_succ']
    exact (matrix_nonneg_mul_le (killedProp_bounds d l β T ω x _ 0 β).1
      (expandKilledProd_bounds d l β T ω x A k).1
      (killedProp_mono β T ω hsub 0 β) (ih hR_prev)).2

lemma expandKilledSlice_le_big {d l : ℕ} {β A : ℝ} (hA : 0 ≤ A) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) (x : X d l) {s₀ : ℕ} (hs₀ : 1 ≤ s₀) (u : ℝ) :
    ∀ y z, expandKilledSlice d l β T ω x A s₀ u y z ≤
      (killedProp d l β T ω x ((s₀ : ℝ) * A) 0 u *
        (killedProp d l β T ω x ((s₀ : ℝ) * A) 0 β) ^ (s₀ - 1)) y z := by
  have hle : ((s₀ - 1 : ℕ) : ℝ) * A ≤ (s₀ : ℝ) * A :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le s₀ 1) hA
  exact (matrix_nonneg_mul_le (killedProp_bounds d l β T ω x _ 0 u).1
    (expandKilledProd_bounds d l β T ω x A (s₀ - 1)).1
    (fun _ _ => le_rfl) (expandKilledProd_le_pow hA T ω x (s₀ - 1) hle)).2

lemma expandKilledProd_support {d l : ℕ} {β A : ℝ} (hβ : 0 < β) (hA : 0 ≤ A) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) (x : X d l) :
    ∀ k : ℕ, ∀ y : X d l, (k : ℝ) * A < rhoT d l y x → expandKilledProd d l β T ω x A k y x = 0 := by
  intro k; cases k with
  | zero =>
    intro y hgt
    simp only [Nat.cast_zero, zero_mul] at hgt
    have hne : y ≠ x := fun h => by subst h; rw [rhoT_self] at hgt; linarith
    change (1 : Matrix (X d l) (X d l) ℝ) y x = 0
    rw [Matrix.one_apply, ite_eq_right hne]
  | succ k =>
    intro y hgt
    have hnot : y ∉ ballT d l x (((k + 1 : ℕ) : ℝ) * A) := by
      simp only [ballT, Finset.mem_filter, Finset.mem_univ, true_and, not_le]; exact hgt
    have hmul := killedProp_mul hβ T ω x (((k + 1 : ℕ) : ℝ) * A) le_rfl hβ.le le_rfl le_rfl
    rw [killedProp_self d l β T ω x (((k + 1 : ℕ) : ℝ) * A) β] at hmul
    change (killedProp d l β T ω x (((k + 1 : ℕ) : ℝ) * A) 0 β * expandKilledProd d l β T ω x A k) y x = 0
    rw [← hmul, Matrix.mul_assoc, projBall_mul_apply, ite_eq_right hnot]

lemma expandKilledSlice_support {d l : ℕ} {β A u : ℝ} (hβ : 0 < β) (hu0 : 0 ≤ u) (huβ : u ≤ β)
    (T : Finset (X d l)) (ω : TimedConf (E d l) × (X d l → Bool)) (x : X d l) (s₀ : ℕ)
    {y : X d l} (hgt : (s₀ : ℝ) * A < rhoT d l y x) :
    expandKilledSlice d l β T ω x A s₀ u y x = 0 := by
  have hnot : y ∉ ballT d l x ((s₀ : ℝ) * A) := by simp [ballT, hgt]
  have hmul := killedProp_mul hβ T ω x ((s₀ : ℝ) * A) le_rfl hu0 le_rfl huβ
  rw [killedProp_self d l β T ω x ((s₀ : ℝ) * A) u] at hmul
  unfold expandKilledSlice
  rw [← hmul, Matrix.mul_assoc, projBall_mul_apply, ite_eq_right hnot]

lemma expandKilledSlice_vanishes_on_blocked {d l : ℕ} {β A u : ℝ} (hβ : 0 < β)
    (hu0 : 0 ≤ u) (huβ : u ≤ β) (T : Finset (X d l))
    {ω : TimedConf (E d l) × (X d l → Bool)} (hsim : ω.1.2.1 ∈ simplex ω.1.1 β)
    (hnoRing : ∀ r : Fin ω.1.1, ω.1.2.1 r ≠ u) (x : X d l) (hx : x ∉ contBlocked0 d l T ω)
    (s₀ : ℕ) {y : X d l} (hy : y ∈ contBlockedAt d l T u ω) :
    expandKilledSlice d l β T ω x A s₀ u y x = 0 := by
  have hsegu : segBlocked d l T ω (segIdxLe ω.1 u) = contBlockedAt d l T u ω :=
    segBlocked_segIdxLe_eq_contBlockedAt hβ T hsim hu0 huβ hnoRing
  have hseg0 : segBlocked d l T ω (segIdxLe ω.1 0) = contBlocked0 d l T ω := by
    rw [segIdxLe_zero hsim, segBlocked_zero_eq_contBlocked0]
  have hsegβ : segBlocked d l T ω (segIdxLe ω.1 β) = contBlocked0 d l T ω := by
    rw [segIdxLe_beta hsim, segBlocked_last_eq_contBlocked0]
  have hprod_van : ∀ k : ℕ, ∀ w ∈ contBlocked0 d l T ω, expandKilledProd d l β T ω x A k w x = 0 := by
    intro k; induction k with
    | zero =>
      intro w hw; simp only [expandKilledProd, Matrix.one_apply]
      exact ite_eq_right fun h => hx (by rwa [← h])
    | succ k ih =>
      intro w hw
      change (∑ z : X d l, killedProp d l β T ω x (((k + 1 : ℕ) : ℝ) * A) 0 β w z *
        expandKilledProd d l β T ω x A k z x) = 0
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hz : z ∈ contBlocked0 d l T ω
      · rw [ih z hz, mul_zero]
      · rw [killedProp_eq_zero_of_notMem_mem_segBlocked hβ T hsim x (((k + 1 : ℕ) : ℝ) * A)
          le_rfl hβ.le le_rfl (hseg0.symm ▸ hz) (hsegβ.symm ▸ hw), zero_mul]
  unfold expandKilledSlice
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases hz : z ∈ contBlocked0 d l T ω
  · rw [hprod_van (s₀ - 1) z hz, mul_zero]
  · rw [killedProp_eq_zero_of_notMem_mem_segBlocked hβ T hsim x ((s₀ : ℝ) * A)
      le_rfl hu0 huβ (hseg0.symm ▸ hz) (hsegu.symm ▸ hy), zero_mul]

/-- **Expanding-ball `k`-period exit bound**:
`E[∑ y, ((K^k) y x - expandKilledProd k y x)] ≤ k * (2 ⌊k A⌋ + 1)^d * exp(-c_exit * β)`. -/
lemma integral_expandKilledProd_exit_le {d l : ℕ} {β q A c_exit : ℝ}
    (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hA : 0 ≤ A)
    (T : Finset (X d l)) (x : X d l)
    (hexit : ∀ z : X d l,
      (∫ ω, (∑ y : X d l, (contKernel d l β T ω y z - killedProp d l β T ω z A 0 β y z))
        ∂(jointMeasure d l β q)) ≤ Real.exp (-c_exit * β)) :
    ∀ k : ℕ,
      (∫ ω, (∑ y : X d l, (((contKernel d l β T ω) ^ k) y x - expandKilledProd d l β T ω x A k y x))
        ∂(jointMeasure d l β q)) ≤
        (k : ℝ) * ((2 * Nat.floor ((k : ℝ) * A) + 1 : ℕ) : ℝ) ^ d * Real.exp (-c_exit * β) := by
  set μ := jointMeasure d l β q
  have : IsProbabilityMeasure μ := isProbabilityMeasure_jointMeasure hβ.le hq0 hq1
  have hK_pow_ds (ω : TimedConf (E d l) × (X d l → Bool)) : ∀ k : ℕ, isDoublyStoch ((contKernel d l β T ω) ^ k) := by
    intro k; induction k with
    | zero => exact isDoublyStoch_one
    | succ k ih => rw [pow_succ']; exact isDoublyStoch_mul (isDoublyStoch_contKernel β T ω) ih
  have hK_pow_meas : ∀ k : ℕ, ∀ y z : X d l, Measurable fun ω => ((contKernel d l β T ω) ^ k) y z := by
    intro k; induction k with
    | zero => intro y z; exact measurable_const
    | succ k ih =>
      intro y z
      simp_rw [pow_succ', Matrix.mul_apply]
      exact Finset.measurable_sum Finset.univ fun w _ =>
        (measurable_contKernel_entry β T y w).mul (ih w z)
  have hdiff_int (k : ℕ) :
      Integrable (fun ω => ∑ y : X d l, (((contKernel d l β T ω) ^ k) y x - expandKilledProd d l β T ω x A k y x)) μ := by
    have hm : Measurable (fun ω => ∑ y : X d l, (((contKernel d l β T ω) ^ k) y x - expandKilledProd d l β T ω x A k y x)) :=
      Finset.measurable_sum Finset.univ fun y _ => (hK_pow_meas k y x).sub (measurable_expandKilledProd_entry d l β T x A k y x)
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun ω => ?_)
    have hb := expandKilledProd_bounds d l β T ω x A k
    have hnn : 0 ≤ ∑ y : X d l, (((contKernel d l β T ω) ^ k) y x - expandKilledProd d l β T ω x A k y x) :=
      Finset.sum_nonneg fun y _ => sub_nonneg.mpr (hb.2 y x)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, Finset.sum_sub_distrib, (hK_pow_ds ω k).2.2 x]
    have h0 : 0 ≤ ∑ y : X d l, expandKilledProd d l β T ω x A k y x := Finset.sum_nonneg fun y _ => hb.1 y x
    linarith
  have hstep_int (z : X d l) :
      Integrable (fun ω => ∑ y : X d l, (contKernel d l β T ω y z - killedProp d l β T ω z A 0 β y z)) μ := by
    have hm : Measurable (fun ω => ∑ y : X d l, (contKernel d l β T ω y z - killedProp d l β T ω z A 0 β y z)) :=
      Finset.measurable_sum Finset.univ fun y _ =>
        (measurable_contKernel_entry β T y z).sub (measurable_killedProp_entry β T z A 0 β y z)
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun ω => ?_)
    have hb := killedProp_bounds d l β T ω z A 0 β
    have hnn : 0 ≤ ∑ y : X d l, (contKernel d l β T ω y z - killedProp d l β T ω z A 0 β y z) :=
      Finset.sum_nonneg fun y _ => sub_nonneg.mpr (hb.2 y z)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, Finset.sum_sub_distrib, (isDoublyStoch_contKernel β T ω).2.2 z]
    have h0 : 0 ≤ ∑ y : X d l, killedProp d l β T ω z A 0 β y z := Finset.sum_nonneg fun y _ => hb.1 y z
    linarith
  intro k; induction k with
  | zero => simp [expandKilledProd]
  | succ k ih =>
    have hpt (ω : TimedConf (E d l) × (X d l → Bool)) :
        (∑ y : X d l, (((contKernel d l β T ω) ^ (k + 1)) y x - expandKilledProd d l β T ω x A (k + 1) y x)) ≤
        (∑ z : X d l, (((contKernel d l β T ω) ^ k) z x - expandKilledProd d l β T ω x A k z x)) +
        ∑ z ∈ ballT d l x ((k : ℝ) * A), ∑ y : X d l, (contKernel d l β T ω y z - killedProp d l β T ω z A 0 β y z) := by
      have hds := isDoublyStoch_contKernel β T ω
      have hb := expandKilledProd_bounds d l β T ω x A k
      have hsplit : (∑ y : X d l, (((contKernel d l β T ω) ^ (k + 1)) y x - expandKilledProd d l β T ω x A (k + 1) y x)) =
          (∑ z : X d l, (((contKernel d l β T ω) ^ k) z x - expandKilledProd d l β T ω x A k z x)) +
          ∑ z : X d l, expandKilledProd d l β T ω x A k z x *
            (∑ y : X d l, (contKernel d l β T ω y z - killedProp d l β T ω x (((k + 1 : ℕ) : ℝ) * A) 0 β y z)) := by
        rw [Finset.sum_sub_distrib, (hK_pow_ds ω (k + 1)).2.2 x, Finset.sum_sub_distrib, (hK_pow_ds ω k).2.2 x]
        have hcol (z : X d l) : (∑ y : X d l, (contKernel d l β T ω y z - killedProp d l β T ω x (((k + 1 : ℕ) : ℝ) * A) 0 β y z)) =
            1 - ∑ y : X d l, killedProp d l β T ω x (((k + 1 : ℕ) : ℝ) * A) 0 β y z := by
          rw [Finset.sum_sub_distrib, hds.2.2 z]
        simp_rw [hcol, mul_sub, mul_one, Finset.sum_sub_distrib]
        have hmul_sum : (∑ y : X d l, expandKilledProd d l β T ω x A (k + 1) y x) =
            ∑ z : X d l, expandKilledProd d l β T ω x A k z x *
              ∑ y : X d l, killedProp d l β T ω x (((k + 1 : ℕ) : ℝ) * A) 0 β y z := by
          change (∑ y : X d l, ∑ z : X d l,
              killedProp d l β T ω x (((k + 1 : ℕ) : ℝ) * A) 0 β y z * expandKilledProd d l β T ω x A k z x) = _
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => mul_comm _ _
        rw [hmul_sum]; ring
      rw [hsplit]
      refine add_le_add le_rfl ?_
      have htrim : (∑ z : X d l, expandKilledProd d l β T ω x A k z x *
            (∑ y : X d l, (contKernel d l β T ω y z - killedProp d l β T ω x (((k + 1 : ℕ) : ℝ) * A) 0 β y z))) =
          ∑ z ∈ ballT d l x ((k : ℝ) * A), expandKilledProd d l β T ω x A k z x *
            (∑ y : X d l, (contKernel d l β T ω y z - killedProp d l β T ω x (((k + 1 : ℕ) : ℝ) * A) 0 β y z)) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
        have hgt : (k : ℝ) * A < rhoT d l z x := by
          simp only [ballT, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hz; exact hz
        rw [expandKilledProd_support hβ hA T ω x k z hgt, zero_mul]
      rw [htrim]
      refine Finset.sum_le_sum fun z hz => ?_
      have hz_dist : rhoT d l z x ≤ (k : ℝ) * A := (Finset.mem_filter.mp hz).2
      have hball_sub : ballT d l z A ⊆ ballT d l x (((k + 1 : ℕ) : ℝ) * A) := fun w hw => by
        simp only [ballT, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        have htri := rhoT_triangle d l w z x
        have h1 : A + (k : ℝ) * A = ((k + 1 : ℕ) : ℝ) * A := by push_cast; ring
        linarith
      have hle1 : expandKilledProd d l β T ω x A k z x ≤ 1 := by
        have h2 := hb.2 z x
        have h3 : ((contKernel d l β T ω) ^ k) z x ≤ 1 :=
          (Finset.single_le_sum (fun y _ => (hK_pow_ds ω k).1 y x) (Finset.mem_univ z)).trans_eq ((hK_pow_ds ω k).2.2 x)
        exact h2.trans h3
      have hnn_sum : 0 ≤ ∑ y : X d l, (contKernel d l β T ω y z - killedProp d l β T ω x (((k + 1 : ℕ) : ℝ) * A) 0 β y z) :=
        Finset.sum_nonneg fun y _ => sub_nonneg.mpr ((killedProp_bounds d l β T ω x _ 0 β).2 y z)
      refine (mul_le_of_le_one_left hnn_sum hle1).trans ?_
      exact Finset.sum_le_sum fun y _ => sub_le_sub_left (killedProp_mono β T ω hball_sub 0 β y z) _
    have hball_int : Integrable (fun ω => ∑ z ∈ ballT d l x ((k : ℝ) * A),
        ∑ y : X d l, (contKernel d l β T ω y z - killedProp d l β T ω z A 0 β y z)) μ :=
      integrable_finset_sum_aux _ fun z _ => hstep_int z
    have hint_le := integral_mono (hdiff_int (k + 1)) ((hdiff_int k).add hball_int) hpt
    change (∫ ω, ∑ y : X d l, (((contKernel d l β T ω) ^ (k + 1)) y x - expandKilledProd d l β T ω x A (k + 1) y x) ∂μ) ≤
        ∫ ω, ((∑ y : X d l, (((contKernel d l β T ω) ^ k) y x - expandKilledProd d l β T ω x A k y x)) +
          (∑ z ∈ ballT d l x ((k : ℝ) * A), ∑ y : X d l, (contKernel d l β T ω y z - killedProp d l β T ω z A 0 β y z))) ∂μ at hint_le
    rw [integral_add (hdiff_int k) hball_int,
      integral_finset_sum_aux _ fun z _ => hstep_int z] at hint_le
    have hball_le : (∑ z ∈ ballT d l x ((k : ℝ) * A),
          ∫ ω, (∑ y : X d l, (contKernel d l β T ω y z - killedProp d l β T ω z A 0 β y z)) ∂μ) ≤
        ((2 * Nat.floor (((k + 1 : ℕ) : ℝ) * A) + 1 : ℕ) : ℝ) ^ d * Real.exp (-c_exit * β) := by
      have hcard : ((ballT d l x ((k : ℝ) * A)).card : ℝ) ≤
          ((2 * Nat.floor ((k : ℝ) * A) + 1 : ℕ) : ℝ) ^ d := by
        exact_mod_cast card_ballT_le d l x (mul_nonneg (Nat.cast_nonneg k) hA)
      have hfl_mono : Nat.floor ((k : ℝ) * A) ≤ Nat.floor (((k + 1 : ℕ) : ℝ) * A) :=
        Nat.floor_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hA)
      have hcard2 : ((ballT d l x ((k : ℝ) * A)).card : ℝ) ≤
          ((2 * Nat.floor (((k + 1 : ℕ) : ℝ) * A) + 1 : ℕ) : ℝ) ^ d :=
        hcard.trans (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : 2 * Nat.floor ((k : ℝ) * A) + 1 ≤ 2 * Nat.floor (((k + 1 : ℕ) : ℝ) * A) + 1)) d)
      calc (∑ z ∈ ballT d l x ((k : ℝ) * A),
              ∫ ω, (∑ y : X d l, (contKernel d l β T ω y z - killedProp d l β T ω z A 0 β y z)) ∂μ)
          ≤ ∑ _z ∈ ballT d l x ((k : ℝ) * A), Real.exp (-c_exit * β) :=
            Finset.sum_le_sum fun z _ => hexit z
        _ = ((ballT d l x ((k : ℝ) * A)).card : ℝ) * Real.exp (-c_exit * β) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((2 * Nat.floor (((k + 1 : ℕ) : ℝ) * A) + 1 : ℕ) : ℝ) ^ d * Real.exp (-c_exit * β) :=
            mul_le_mul_of_nonneg_right hcard2 (Real.exp_pos _).le
    have hfl_mono' : Nat.floor ((k : ℝ) * A) ≤ Nat.floor (((k + 1 : ℕ) : ℝ) * A) :=
      Nat.floor_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hA)
    have hfl_ih : ((2 * Nat.floor ((k : ℝ) * A) + 1 : ℕ) : ℝ) ^ d ≤
        ((2 * Nat.floor (((k + 1 : ℕ) : ℝ) * A) + 1 : ℕ) : ℝ) ^ d :=
      pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast (show 2 * Nat.floor ((k : ℝ) * A) + 1 ≤ 2 * Nat.floor (((k + 1 : ℕ) : ℝ) * A) + 1 by omega)) d
    have hih2 : (k : ℝ) * ((2 * Nat.floor ((k : ℝ) * A) + 1 : ℕ) : ℝ) ^ d * Real.exp (-c_exit * β) ≤
        (k : ℝ) * ((2 * Nat.floor (((k + 1 : ℕ) : ℝ) * A) + 1 : ℕ) : ℝ) ^ d * Real.exp (-c_exit * β) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfl_ih (Nat.cast_nonneg k)) (Real.exp_pos _).le
    have hcomb : ((k + 1 : ℕ) : ℝ) * ((2 * Nat.floor (((k + 1 : ℕ) : ℝ) * A) + 1 : ℕ) : ℝ) ^ d * Real.exp (-c_exit * β) =
        (k : ℝ) * ((2 * Nat.floor (((k + 1 : ℕ) : ℝ) * A) + 1 : ℕ) : ℝ) ^ d * Real.exp (-c_exit * β) +
        ((2 * Nat.floor (((k + 1 : ℕ) : ℝ) * A) + 1 : ℕ) : ℝ) ^ d * Real.exp (-c_exit * β) := by
      push_cast; ring
    linarith only [hint_le, ih, hih2, hball_le, hcomb]

/-- **Expanding-ball `s₀`-period slice exit bound** at `u ∈ [0, β]`. -/
lemma integral_expandKilledSlice_exit_le {d l : ℕ} {β q A c_exit u : ℝ}
    (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hA : 0 ≤ A) (hu0 : 0 ≤ u) (huβ : u ≤ β)
    (T : Finset (X d l)) (x : X d l) {s₀ : ℕ} (hs₀ : 1 ≤ s₀)
    (hexit_β : ∀ z : X d l,
      (∫ ω, (∑ y : X d l, (contKernel d l β T ω y z - killedProp d l β T ω z A 0 β y z))
        ∂(jointMeasure d l β q)) ≤ Real.exp (-c_exit * β))
    (hexit_u : ∀ z : X d l,
      (∫ ω, (∑ y : X d l, (contProp d l β T ω 0 u y z - killedProp d l β T ω z A 0 u y z))
        ∂(jointMeasure d l β q)) ≤ Real.exp (-c_exit * β)) :
    (∫ ω, (∑ y : X d l, ((contProp d l β T ω 0 u * (contKernel d l β T ω) ^ (s₀ - 1)) y x -
        expandKilledSlice d l β T ω x A s₀ u y x)) ∂(jointMeasure d l β q)) ≤
      (s₀ : ℝ) * ((2 * Nat.floor ((s₀ : ℝ) * A) + 1 : ℕ) : ℝ) ^ d * Real.exp (-c_exit * β) := by
  set μ := jointMeasure d l β q
  have : IsProbabilityMeasure μ := isProbabilityMeasure_jointMeasure hβ.le hq0 hq1
  set k := s₀ - 1
  have hk1 : k + 1 = s₀ := Nat.sub_add_cancel hs₀
  have hK_pow_ds (ω : TimedConf (E d l) × (X d l → Bool)) (m : ℕ) : isDoublyStoch ((contKernel d l β T ω) ^ m) := by
    induction m with
    | zero => exact isDoublyStoch_one
    | succ m ih => rw [pow_succ']; exact isDoublyStoch_mul (isDoublyStoch_contKernel β T ω) ih
  have hK_pow_meas : ∀ m : ℕ, ∀ y z : X d l, Measurable fun ω => ((contKernel d l β T ω) ^ m) y z := by
    intro m; induction m with
    | zero => intro y z; exact measurable_const
    | succ m ih =>
      intro y z; simp_rw [pow_succ', Matrix.mul_apply]
      exact Finset.measurable_sum Finset.univ fun w _ =>
        (measurable_contKernel_entry β T y w).mul (ih w z)
  have hLHS_int : Integrable (fun ω => ∑ y : X d l,
      ((contProp d l β T ω 0 u * (contKernel d l β T ω) ^ k) y x -
        expandKilledSlice d l β T ω x A s₀ u y x)) μ := by
    have hm : Measurable (fun ω => ∑ y : X d l,
        ((contProp d l β T ω 0 u * (contKernel d l β T ω) ^ k) y x -
          expandKilledSlice d l β T ω x A s₀ u y x)) :=
      Finset.measurable_sum Finset.univ fun y _ =>
        (Finset.measurable_sum Finset.univ fun w _ =>
          (measurable_contProp_entry β T 0 u y w).mul (hK_pow_meas k w x)).sub
        (measurable_expandKilledSlice_entry d l β T x A s₀ u y x)
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun ω => ?_)
    have hb := expandKilledSlice_bounds d l β T ω x A s₀ u
    have hds := isDoublyStoch_mul (isDoublyStoch_contProp β T ω 0 u) (hK_pow_ds ω k)
    have hnn : 0 ≤ ∑ y : X d l, ((contProp d l β T ω 0 u * (contKernel d l β T ω) ^ k) y x -
        expandKilledSlice d l β T ω x A s₀ u y x) := Finset.sum_nonneg fun y _ => sub_nonneg.mpr (hb.2 y x)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, Finset.sum_sub_distrib, hds.2.2 x]
    have h0 : 0 ≤ ∑ y : X d l, expandKilledSlice d l β T ω x A s₀ u y x := Finset.sum_nonneg fun y _ => hb.1 y x
    linarith
  have hprod_int : Integrable (fun ω => ∑ z : X d l,
      (((contKernel d l β T ω) ^ k) z x - expandKilledProd d l β T ω x A k z x)) μ := by
    have hm : Measurable (fun ω => ∑ z : X d l,
        (((contKernel d l β T ω) ^ k) z x - expandKilledProd d l β T ω x A k z x)) :=
      Finset.measurable_sum Finset.univ fun z _ =>
        (hK_pow_meas k z x).sub (measurable_expandKilledProd_entry d l β T x A k z x)
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun ω => ?_)
    have hb := expandKilledProd_bounds d l β T ω x A k
    have hnn : 0 ≤ ∑ z : X d l, (((contKernel d l β T ω) ^ k) z x - expandKilledProd d l β T ω x A k z x) :=
      Finset.sum_nonneg fun z _ => sub_nonneg.mpr (hb.2 z x)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, Finset.sum_sub_distrib, (hK_pow_ds ω k).2.2 x]
    have h0 : 0 ≤ ∑ z : X d l, expandKilledProd d l β T ω x A k z x := Finset.sum_nonneg fun z _ => hb.1 z x
    linarith
  have hstep_u_int (z : X d l) :
      Integrable (fun ω => ∑ y : X d l, (contProp d l β T ω 0 u y z - killedProp d l β T ω z A 0 u y z)) μ := by
    have hm : Measurable (fun ω => ∑ y : X d l, (contProp d l β T ω 0 u y z - killedProp d l β T ω z A 0 u y z)) :=
      Finset.measurable_sum Finset.univ fun y _ =>
        (measurable_contProp_entry β T 0 u y z).sub (measurable_killedProp_entry β T z A 0 u y z)
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun ω => ?_)
    have hb := killedProp_bounds d l β T ω z A 0 u
    have hnn : 0 ≤ ∑ y : X d l, (contProp d l β T ω 0 u y z - killedProp d l β T ω z A 0 u y z) :=
      Finset.sum_nonneg fun y _ => sub_nonneg.mpr (hb.2 y z)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, Finset.sum_sub_distrib, (isDoublyStoch_contProp β T ω 0 u).2.2 z]
    have h0 : 0 ≤ ∑ y : X d l, killedProp d l β T ω z A 0 u y z := Finset.sum_nonneg fun y _ => hb.1 y z
    linarith
  have hpt (ω : TimedConf (E d l) × (X d l → Bool)) :
      (∑ y : X d l, ((contProp d l β T ω 0 u * (contKernel d l β T ω) ^ k) y x -
        expandKilledSlice d l β T ω x A s₀ u y x)) ≤
      (∑ z : X d l, (((contKernel d l β T ω) ^ k) z x - expandKilledProd d l β T ω x A k z x)) +
      ∑ z ∈ ballT d l x ((k : ℝ) * A), ∑ y : X d l, (contProp d l β T ω 0 u y z - killedProp d l β T ω z A 0 u y z) := by
    have hdsu := isDoublyStoch_contProp β T ω 0 u
    have hdsk := hK_pow_ds ω k
    have hb := expandKilledProd_bounds d l β T ω x A k
    have hsplit : (∑ y : X d l, ((contProp d l β T ω 0 u * (contKernel d l β T ω) ^ k) y x -
          expandKilledSlice d l β T ω x A s₀ u y x)) =
        (∑ z : X d l, (((contKernel d l β T ω) ^ k) z x - expandKilledProd d l β T ω x A k z x)) +
        ∑ z : X d l, expandKilledProd d l β T ω x A k z x *
          (∑ y : X d l, (contProp d l β T ω 0 u y z - killedProp d l β T ω x ((s₀ : ℝ) * A) 0 u y z)) := by
      rw [Finset.sum_sub_distrib, (isDoublyStoch_mul hdsu hdsk).2.2 x, Finset.sum_sub_distrib, hdsk.2.2 x]
      have hcol (z : X d l) : (∑ y : X d l, (contProp d l β T ω 0 u y z - killedProp d l β T ω x ((s₀ : ℝ) * A) 0 u y z)) =
          1 - ∑ y : X d l, killedProp d l β T ω x ((s₀ : ℝ) * A) 0 u y z := by
        rw [Finset.sum_sub_distrib, hdsu.2.2 z]
      simp_rw [hcol, mul_sub, mul_one, Finset.sum_sub_distrib]
      have hmul_sum : (∑ y : X d l, expandKilledSlice d l β T ω x A s₀ u y x) =
          ∑ z : X d l, expandKilledProd d l β T ω x A k z x *
            ∑ y : X d l, killedProp d l β T ω x ((s₀ : ℝ) * A) 0 u y z := by
        unfold expandKilledSlice
        simp_rw [Matrix.mul_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => mul_comm _ _
      rw [hmul_sum]; ring
    rw [hsplit]
    refine add_le_add le_rfl ?_
    have htrim : (∑ z : X d l, expandKilledProd d l β T ω x A k z x *
          (∑ y : X d l, (contProp d l β T ω 0 u y z - killedProp d l β T ω x ((s₀ : ℝ) * A) 0 u y z))) =
        ∑ z ∈ ballT d l x ((k : ℝ) * A), expandKilledProd d l β T ω x A k z x *
          (∑ y : X d l, (contProp d l β T ω 0 u y z - killedProp d l β T ω x ((s₀ : ℝ) * A) 0 u y z)) := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
      have hgt : (k : ℝ) * A < rhoT d l z x := by
        simp only [ballT, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hz; exact hz
      rw [expandKilledProd_support hβ hA T ω x k z hgt, zero_mul]
    rw [htrim]
    refine Finset.sum_le_sum fun z hz => ?_
    have hz_dist : rhoT d l z x ≤ (k : ℝ) * A := (Finset.mem_filter.mp hz).2
    have hball_sub : ballT d l z A ⊆ ballT d l x ((s₀ : ℝ) * A) := fun w hw => by
      simp only [ballT, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      have htri := rhoT_triangle d l w z x
      have h1 : A + (k : ℝ) * A = (s₀ : ℝ) * A := by rw [← hk1]; push_cast; ring
      linarith
    have hle1 : expandKilledProd d l β T ω x A k z x ≤ 1 :=
      (hb.2 z x).trans ((Finset.single_le_sum (fun y _ => hdsk.1 y x) (Finset.mem_univ z)).trans_eq (hdsk.2.2 x))
    have hnn_sum : 0 ≤ ∑ y : X d l, (contProp d l β T ω 0 u y z - killedProp d l β T ω x ((s₀ : ℝ) * A) 0 u y z) :=
      Finset.sum_nonneg fun y _ => sub_nonneg.mpr ((killedProp_bounds d l β T ω x _ 0 u).2 y z)
    refine (mul_le_of_le_one_left hnn_sum hle1).trans ?_
    exact Finset.sum_le_sum fun y _ => sub_le_sub_left (killedProp_mono β T ω hball_sub 0 u y z) _
  have hball_int : Integrable (fun ω => ∑ z ∈ ballT d l x ((k : ℝ) * A),
      ∑ y : X d l, (contProp d l β T ω 0 u y z - killedProp d l β T ω z A 0 u y z)) μ :=
    integrable_finset_sum_aux _ fun z _ => hstep_u_int z
  have hint_le := integral_mono hLHS_int (hprod_int.add hball_int) hpt
  change (∫ ω, ∑ y : X d l, ((contProp d l β T ω 0 u * (contKernel d l β T ω) ^ k) y x -
      expandKilledSlice d l β T ω x A s₀ u y x) ∂μ) ≤
    ∫ ω, ((∑ y : X d l, (((contKernel d l β T ω) ^ k) y x - expandKilledProd d l β T ω x A k y x)) +
      (∑ z ∈ ballT d l x ((k : ℝ) * A), ∑ y : X d l, (contProp d l β T ω 0 u y z - killedProp d l β T ω z A 0 u y z))) ∂μ at hint_le
  rw [integral_add hprod_int hball_int, integral_finset_sum_aux _ fun z _ => hstep_u_int z] at hint_le
  have hprev := integral_expandKilledProd_exit_le hβ hq0 hq1 hA T x hexit_β k
  have hfl_le : Nat.floor ((k : ℝ) * A) ≤ Nat.floor ((s₀ : ℝ) * A) :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le s₀ 1) hA)
  have hpow_mono : ((2 * Nat.floor ((k : ℝ) * A) + 1 : ℕ) : ℝ) ^ d ≤
      ((2 * Nat.floor ((s₀ : ℝ) * A) + 1 : ℕ) : ℝ) ^ d :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : 2 * Nat.floor ((k : ℝ) * A) + 1 ≤ 2 * Nat.floor ((s₀ : ℝ) * A) + 1)) d
  have hprev2 : (k : ℝ) * ((2 * Nat.floor ((k : ℝ) * A) + 1 : ℕ) : ℝ) ^ d * Real.exp (-c_exit * β) ≤
      (k : ℝ) * ((2 * Nat.floor ((s₀ : ℝ) * A) + 1 : ℕ) : ℝ) ^ d * Real.exp (-c_exit * β) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_mono (Nat.cast_nonneg k)) (Real.exp_pos _).le
  have hball_le : (∑ z ∈ ballT d l x ((k : ℝ) * A),
        ∫ ω, (∑ y : X d l, (contProp d l β T ω 0 u y z - killedProp d l β T ω z A 0 u y z)) ∂μ) ≤
      ((2 * Nat.floor ((s₀ : ℝ) * A) + 1 : ℕ) : ℝ) ^ d * Real.exp (-c_exit * β) := by
    have hcard0 : ((ballT d l x ((k : ℝ) * A)).card : ℝ) ≤
        ((2 * Nat.floor ((k : ℝ) * A) + 1 : ℕ) : ℝ) ^ d := by
      exact_mod_cast card_ballT_le d l x (mul_nonneg (Nat.cast_nonneg k) hA)
    have hcard := hcard0.trans hpow_mono
    calc (∑ z ∈ ballT d l x ((k : ℝ) * A),
            ∫ ω, (∑ y : X d l, (contProp d l β T ω 0 u y z - killedProp d l β T ω z A 0 u y z)) ∂μ)
        ≤ ∑ _z ∈ ballT d l x ((k : ℝ) * A), Real.exp (-c_exit * β) :=
          Finset.sum_le_sum fun z _ => hexit_u z
      _ = ((ballT d l x ((k : ℝ) * A)).card : ℝ) * Real.exp (-c_exit * β) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 * Nat.floor ((s₀ : ℝ) * A) + 1 : ℕ) : ℝ) ^ d * Real.exp (-c_exit * β) :=
          mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
  have hcomb : (s₀ : ℝ) * ((2 * Nat.floor ((s₀ : ℝ) * A) + 1 : ℕ) : ℝ) ^ d * Real.exp (-c_exit * β) =
      (k : ℝ) * ((2 * Nat.floor ((s₀ : ℝ) * A) + 1 : ℕ) : ℝ) ^ d * Real.exp (-c_exit * β) +
      ((2 * Nat.floor ((s₀ : ℝ) * A) + 1 : ℕ) : ℝ) ^ d * Real.exp (-c_exit * β) := by
    rw [← hk1]; push_cast; ring
  linarith only [hint_le, hprev, hprev2, hball_le, hcomb]

end ExpandingBallProducts

section PieceOneAndPieceThree

/-- **Piece (i): Off-diagonal `U`-separated multi-period bound** (NO `m`-dependence!). -/
theorem offdiag_multiperiod_le {d l : ℕ} {β q A c_exit U : ℝ}
    (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hA : 0 ≤ A)
    (T : Finset (X d l)) (hT : T.Nonempty)
    (hsep : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → U ≤ rhoT d l x y)
    {j : ℕ} (hU_gt : (j : ℝ) * A < U)
    (hexit : ∀ z : X d l,
      (∫ ω, (∑ y : X d l, (contKernel d l β T ω y z - killedProp d l β T ω z A 0 β y z))
        ∂(jointMeasure d l β q)) ≤ Real.exp (-c_exit * β)) :
    (∑ x ∈ T, ∑ y ∈ T.erase x, ∫ ω, ((contKernel d l β T ω) ^ j) y x ∂(jointMeasure d l β q)) / (T.card : ℝ) ≤
      (j : ℝ) * ((2 * Nat.floor ((j : ℝ) * A) + 1 : ℕ) : ℝ) ^ d * Real.exp (-c_exit * β) := by
  set μ := jointMeasure d l β q
  have : IsProbabilityMeasure μ := isProbabilityMeasure_jointMeasure hβ.le hq0 hq1
  have hm_pos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hT.card_pos
  have hK_pow_ds (ω : TimedConf (E d l) × (X d l → Bool)) (m : ℕ) : isDoublyStoch ((contKernel d l β T ω) ^ m) := by
    induction m with
    | zero => exact isDoublyStoch_one
    | succ m ih => rw [pow_succ']; exact isDoublyStoch_mul (isDoublyStoch_contKernel β T ω) ih
  have hK_pow_meas : ∀ m : ℕ, ∀ y z : X d l, Measurable fun ω => ((contKernel d l β T ω) ^ m) y z := by
    intro m; induction m with
    | zero => intro y z; exact measurable_const
    | succ m ih =>
      intro y z; simp_rw [pow_succ', Matrix.mul_apply]
      exact Finset.measurable_sum Finset.univ fun w _ =>
        (measurable_contKernel_entry β T y w).mul (ih w z)
  have hentry_int (y x : X d l) : Integrable (fun ω => ((contKernel d l β T ω) ^ j) y x) μ := by
    refine Integrable.of_bound (hK_pow_meas j y x).aestronglyMeasurable 1 (Eventually.of_forall fun ω => ?_)
    have hds := hK_pow_ds ω j
    rw [Real.norm_eq_abs, abs_of_nonneg (hds.1 y x)]
    exact (Finset.single_le_sum (fun w _ => hds.1 w x) (Finset.mem_univ y)).trans_eq (hds.2.2 x)
  have hterm_x (x : X d l) (hx : x ∈ T) :
      (∑ y ∈ T.erase x, ∫ ω, ((contKernel d l β T ω) ^ j) y x ∂μ) ≤
        (j : ℝ) * ((2 * Nat.floor ((j : ℝ) * A) + 1 : ℕ) : ℝ) ^ d * Real.exp (-c_exit * β) := by
    rw [← integral_finset_sum_aux (T.erase x) fun y _ => hentry_int y x]
    have hdiff_int : Integrable (fun ω => ∑ y : X d l,
        (((contKernel d l β T ω) ^ j) y x - expandKilledProd d l β T ω x A j y x)) μ := by
      have hm : Measurable (fun ω => ∑ y : X d l,
          (((contKernel d l β T ω) ^ j) y x - expandKilledProd d l β T ω x A j y x)) :=
        Finset.measurable_sum Finset.univ fun y _ =>
          (hK_pow_meas j y x).sub (measurable_expandKilledProd_entry d l β T x A j y x)
      refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun ω => ?_)
      have hb := expandKilledProd_bounds d l β T ω x A j
      have hnn : 0 ≤ ∑ y : X d l, (((contKernel d l β T ω) ^ j) y x - expandKilledProd d l β T ω x A j y x) :=
        Finset.sum_nonneg fun y _ => sub_nonneg.mpr (hb.2 y x)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn, Finset.sum_sub_distrib, (hK_pow_ds ω j).2.2 x]
      have h0 : 0 ≤ ∑ y : X d l, expandKilledProd d l β T ω x A j y x := Finset.sum_nonneg fun y _ => hb.1 y x
      linarith
    refine (integral_mono (integrable_finset_sum_aux _ fun y _ => hentry_int y x) hdiff_int fun ω => ?_).trans
      (integral_expandKilledProd_exit_le hβ hq0 hq1 hA T x hexit j)
    have hsub_le : (∑ y ∈ T.erase x, ((contKernel d l β T ω) ^ j) y x) =
        ∑ y ∈ T.erase x, (((contKernel d l β T ω) ^ j) y x - expandKilledProd d l β T ω x A j y x) := by
      refine Finset.sum_congr rfl fun y hy => ?_
      have ⟨hne, hyT⟩ := Finset.mem_erase.mp hy
      have hgt : (j : ℝ) * A < rhoT d l y x := lt_of_lt_of_le hU_gt (hsep y hyT x hx hne)
      rw [expandKilledProd_support hβ hA T ω x j y hgt, sub_zero]
    rw [hsub_le]
    exact Finset.sum_le_univ_sum_of_nonneg fun y => sub_nonneg.mpr ((expandKilledProd_bounds d l β T ω x A j).2 y x)
  rw [div_le_iff₀ hm_pos]
  calc (∑ x ∈ T, ∑ y ∈ T.erase x, ∫ ω, ((contKernel d l β T ω) ^ j) y x ∂μ)
      ≤ ∑ _x ∈ T, ((j : ℝ) * ((2 * Nat.floor ((j : ℝ) * A) + 1 : ℕ) : ℝ) ^ d * Real.exp (-c_exit * β)) :=
        Finset.sum_le_sum fun x hx => hterm_x x hx
    _ = ((j : ℝ) * ((2 * Nat.floor ((j : ℝ) * A) + 1 : ℕ) : ℝ) ^ d * Real.exp (-c_exit * β)) * (T.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma sqrt_div_split_aux {a b c m β : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hm : 0 < m) (hβ : 0 < β) :
    Real.sqrt ((m * a + m ^ 2 * b) * (3 * c / β)) / m ≤
      Real.sqrt (3 * a / β * (c / m)) + Real.sqrt (3 * m * b / β * (c / m)) := by
  have h1 : 0 ≤ 3 * a / β * (c / m) :=
    mul_nonneg (div_nonneg (mul_nonneg (by norm_num) ha) hβ.le) (div_nonneg hc hm.le)
  have h2 : 0 ≤ 3 * m * b / β * (c / m) :=
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hm.le) hb) hβ.le) (div_nonneg hc hm.le)
  have hJ : 0 ≤ (m * a + m ^ 2 * b) * (3 * c / β) :=
    mul_nonneg (add_nonneg (mul_nonneg hm.le ha) (mul_nonneg (sq_nonneg m) hb))
      (div_nonneg (mul_nonneg (by norm_num) hc) hβ.le)
  have heq : Real.sqrt ((m * a + m ^ 2 * b) * (3 * c / β)) / m =
      Real.sqrt (3 * a / β * (c / m) + 3 * m * b / β * (c / m)) := by
    calc Real.sqrt ((m * a + m ^ 2 * b) * (3 * c / β)) / m
        = Real.sqrt ((m * a + m ^ 2 * b) * (3 * c / β)) / Real.sqrt (m ^ 2) := by
          rw [Real.sqrt_sq hm.le]
      _ = Real.sqrt ((m * a + m ^ 2 * b) * (3 * c / β) / (m ^ 2)) :=
          (Real.sqrt_div hJ (m ^ 2)).symm
      _ = _ := by congr 1; field_simp [hm.ne', hβ.ne']
  rw [heq]
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  rw [add_sq, Real.sq_sqrt h1, Real.sq_sqrt h2]
  have hcross : 0 ≤ 2 * Real.sqrt (3 * a / β * (c / m)) * Real.sqrt (3 * m * b / β * (c / m)) :=
    mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  linarith only [hcross]

private lemma midSlice_sqrt_avg_le {d l : ℕ} (hd1 : 1 ≤ d) {β q J c_const I_val : ℝ}
    (hβpos : 0 < β) (hq0 : 0 < q) (hq1 : q < 1) (hJ : 0 ≤ J)
    (T : Finset (X d l)) (hT : T.Nonempty)
    (hD_int : Integrable (fun ω => DCont d l β q T ω) (jointMeasure d l β q))
    (hslice : ∀ u ∈ Set.Icc (β / 3) (2 * β / 3),
      I_val ≤ c_const + Real.sqrt (J * ∫ ω, holeEnergy d l (contBlockedAt d l T u ω) (YBack d l β q T ω u) ∂(jointMeasure d l β q))) :
    I_val ≤ c_const + Real.sqrt (J * (3 * (∫ ω, DCont d l β q T ω ∂(jointMeasure d l β q)) / β)) := by
  set μ := jointMeasure d l β q
  set E_D : ℝ := ∫ ω, DCont d l β q T ω ∂μ
  have : IsProbabilityMeasure μ := isProbabilityMeasure_jointMeasure hβpos.le hq0.le hq1.le
  let I : Set ℝ := Set.Icc (β / 3) (2 * β / 3)
  let ν : Measure ℝ := (ENNReal.ofReal (3 / β)) • volume.restrict I
  have : IsProbabilityMeasure ν := ⟨by
    dsimp only [ν, I]
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc]
    have h1 : 2 * β / 3 - β / 3 = β / 3 := by ring
    rw [h1, ← ENNReal.ofReal_mul (by positivity)]
    have h2 : (3 / β) * (β / 3) = 1 := by field_simp [hβpos.ne']
    rw [h2, ENNReal.ofReal_one]⟩
  let E_intg : ℝ × (TimedConf (E d l) × (X d l → Bool)) → ℝ := fun p =>
    if p.1 ∈ I then holeEnergy d l (contBlockedAt d l T p.1 p.2) (YBack d l β q T p.2 p.1) else 0
  have hY_joint (x : X d l) : Measurable (fun p : ℝ × (TimedConf (E d l) × (X d l → Bool)) =>
      YBack d l β q T p.2 p.1 x) := by
    simp only [YBack, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.measurable_sum Finset.univ fun y _ =>
      (measurable_uncurry_contProp_entry hd1 β T measurable_id measurable_const y x).mul
        ((measurable_gCont hd1 hβpos hq0 hq1 hT y).comp measurable_snd)
  have hE_prod_int : Integrable E_intg (ν.prod μ) := by
    have hm : Measurable E_intg :=
      Measurable.ite (measurableSet_Icc.preimage measurable_fst)
        (measurable_uncurry_holeEnergy (measurable_uncurry_contBlockedAt hd1 T) hY_joint)
        measurable_const
    refine Integrable.of_bound hm.aestronglyMeasurable (4 * (d * V d l : ℝ)) (Eventually.of_forall fun p => ?_)
    dsimp only [E_intg]
    by_cases hp : p.1 ∈ I
    · rw [ite_eq_left hp]
      have hnn : 0 ≤ holeEnergy d l (contBlockedAt d l T p.1 p.2) (YBack d l β q T p.2 p.1) :=
        Finset.sum_nonneg fun e _ => by split_ifs <;> positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      unfold holeEnergy
      calc (∑ e : E d l, if e.1 ∉ contBlockedAt d l T p.1 p.2 ∧ tip e ∉ contBlockedAt d l T p.1 p.2
              then (YBack d l β q T p.2 p.1 (tip e) - YBack d l β q T p.2 p.1 e.1) ^ 2 else 0)
          ≤ ∑ _e : E d l, (4 : ℝ) := Finset.sum_le_sum fun e _ => by
            split_ifs
            · have h1 := YBack_bounds (β := β) hq0 hq1 hT p.2 p.1 (tip e)
              have h2 := YBack_bounds (β := β) hq0 hq1 hT p.2 p.1 e.1
              nlinarith
            · norm_num
        _ = 4 * (d * V d l : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
            congr 1; exact_mod_cast card_E d l
    · rw [ite_eq_right hp, norm_zero]; positivity
  have hE_int : Integrable (fun u => ∫ ω, E_intg (u, ω) ∂μ) ν := hE_prod_int.integral_prod_left
  have hE_avg : (∫ u, (∫ ω, E_intg (u, ω) ∂μ) ∂ν) ≤ 3 * E_D / β := by
    rw [← MeasureTheory.integral_prod E_intg hE_prod_int, MeasureTheory.integral_prod_symm E_intg hE_prod_int]
    have hsim_ae : ∀ᵐ ω ∂μ, ω.1.2.1 ∈ simplex ω.1.1 β :=
      Measure.quasiMeasurePreserving_fst.ae (simplex_ae_pois hβpos.le)
    have hpt_ae : ∀ᵐ ω ∂μ, (∫ u, E_intg (u, ω) ∂ν) ≤ (3 / β) * DCont d l β q T ω := by
      filter_upwards [hsim_ae] with ω hsim
      have hν_eq : (∫ u, E_intg (u, ω) ∂ν) =
          (3 / β) * ∫ u in I, holeEnergy d l (contBlockedAt d l T u ω) (YBack d l β q T ω u) := by
        dsimp only [ν, I]
        rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
        congr 1
        refine setIntegral_congr_fun measurableSet_Icc fun u hu => by dsimp only [E_intg]; rw [ite_eq_left hu]
      rw [hν_eq]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hmeas_u : Measurable (fun u : ℝ => holeEnergy d l (contBlockedAt d l T u ω) (YBack d l β q T ω u)) :=
        measurable_apply_snd (measurable_uncurry_holeEnergy (measurable_uncurry_contBlockedAt hd1 T) hY_joint) ω
      have hint_Ioc : IntegrableOn (fun u : ℝ => holeEnergy d l (contBlockedAt d l T u ω) (YBack d l β q T ω u))
          (Set.Ioc 0 β) volume := by
        have : IsFiniteMeasure (volume.restrict (Set.Ioc 0 β)) :=
          ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
        refine Integrable.of_bound hmeas_u.aestronglyMeasurable (4 * (d * V d l : ℝ)) (Eventually.of_forall fun u => ?_)
        have hnn : 0 ≤ holeEnergy d l (contBlockedAt d l T u ω) (YBack d l β q T ω u) :=
          Finset.sum_nonneg fun e _ => by split_ifs <;> positivity
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        unfold holeEnergy
        calc (∑ e : E d l, if e.1 ∉ contBlockedAt d l T u ω ∧ tip e ∉ contBlockedAt d l T u ω
                then (YBack d l β q T ω u (tip e) - YBack d l β q T ω u e.1) ^ 2 else 0)
            ≤ ∑ _e : E d l, (4 : ℝ) := Finset.sum_le_sum fun e _ => by
              split_ifs
              · have h1 := YBack_bounds (β := β) hq0 hq1 hT ω u (tip e)
                have h2 := YBack_bounds (β := β) hq0 hq1 hT ω u e.1
                nlinarith
              · norm_num
          _ = 4 * (d * V d l : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]; congr 1; exact_mod_cast card_E d l
      have hmono := setIntegral_mono_set hint_Ioc
        (Eventually.of_forall fun u => Finset.sum_nonneg fun e _ => by split_ifs <;> positivity)
        (Eventually.of_forall fun u (hu : u ∈ I) =>
          (⟨by linarith only [hu.1, hβpos], by linarith only [hu.2, hβpos]⟩ : u ∈ Set.Ioc 0 β))
      rw [← intervalIntegral.integral_of_le hβpos.le] at hmono
      exact hmono.trans (integral_holeEnergy_YBack_le hβpos hq0 hq1 hT hsim)
    have hRHS_eq : (∫ ω, (3 / β) * DCont d l β q T ω ∂μ) = 3 * E_D / β := by
      rw [integral_const_mul]; dsimp only [E_D]; ring
    rw [← hRHS_eq]
    exact integral_mono_ae hE_prod_int.integral_prod_right (hD_int.const_mul (3 / β)) hpt_ae
  have hν_ae : ∀ᵐ u ∂ν, u ∈ I := by
    rw [ae_iff]; dsimp only [ν, I]
    rw [smul_apply, smul_eq_mul, show {a : ℝ | a ∉ Set.Icc (β / 3) (2 * β / 3)} = (Set.Icc (β / 3) (2 * β / 3))ᶜ from rfl,
      Measure.restrict_apply measurableSet_Icc.compl]
    simp
  have hE_u_nn (u : ℝ) : 0 ≤ ∫ ω, E_intg (u, ω) ∂μ := integral_nonneg fun ω => by
    dsimp only [E_intg]; by_cases hu : u ∈ I
    · rw [ite_eq_left hu]; exact Finset.sum_nonneg fun e _ => by split_ifs <;> positivity
    · rw [ite_eq_right hu]; exact le_rfl
  have hsqrt_int : Integrable (fun u => Real.sqrt (J * ∫ ω, E_intg (u, ω) ∂μ)) ν := by
    have hm : AEStronglyMeasurable (fun u => Real.sqrt (J * ∫ ω, E_intg (u, ω) ∂μ)) ν :=
      Real.continuous_sqrt.comp_aestronglyMeasurable (hE_int.aestronglyMeasurable.const_mul J)
    refine (hE_int.const_mul J |>.add (integrable_const (1 : ℝ))).mono' hm (Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hnn : 0 ≤ J * ∫ ω, E_intg (u, ω) ∂μ := mul_nonneg hJ (hE_u_nn u)
    change Real.sqrt (J * ∫ ω, E_intg (u, ω) ∂μ) ≤ J * ∫ ω, E_intg (u, ω) ∂μ + 1
    nlinarith only [sq_nonneg (Real.sqrt (J * ∫ ω, E_intg (u, ω) ∂μ) - 1), Real.sq_sqrt hnn]
  have hcs_ν : (∫ u, Real.sqrt (J * ∫ ω, E_intg (u, ω) ∂μ) ∂ν) ≤ Real.sqrt (J * (3 * E_D / β)) := by
    set m1 := ∫ u, Real.sqrt (J * ∫ ω, E_intg (u, ω) ∂μ) ∂ν
    have hsq_ge : 0 ≤ ∫ u, (Real.sqrt (J * ∫ ω, E_intg (u, ω) ∂μ) - m1) ^ 2 ∂ν :=
      integral_nonneg fun _ => sq_nonneg _
    have hsq_eq : (∫ u, (Real.sqrt (J * ∫ ω, E_intg (u, ω) ∂μ) - m1) ^ 2 ∂ν) =
        J * (∫ u, (∫ ω, E_intg (u, ω) ∂μ) ∂ν) - m1 ^ 2 := by
      have hpt (u : ℝ) : (Real.sqrt (J * ∫ ω, E_intg (u, ω) ∂μ) - m1) ^ 2 =
          J * (∫ ω, E_intg (u, ω) ∂μ) - (2 * m1) * Real.sqrt (J * ∫ ω, E_intg (u, ω) ∂μ) + m1 ^ 2 := by
        rw [sub_sq, Real.sq_sqrt (mul_nonneg hJ (hE_u_nn u))]; ring
      simp_rw [hpt]
      have h1_int : Integrable (fun u => J * ∫ ω, E_intg (u, ω) ∂μ) ν := hE_int.const_mul J
      have h2_int : Integrable (fun u => (2 * m1) * Real.sqrt (J * ∫ ω, E_intg (u, ω) ∂μ)) ν :=
        hsqrt_int.const_mul (2 * m1)
      have h12_int : Integrable (fun u => J * (∫ ω, E_intg (u, ω) ∂μ) -
          (2 * m1) * Real.sqrt (J * ∫ ω, E_intg (u, ω) ∂μ)) ν := h1_int.sub h2_int
      rw [integral_add h12_int (integrable_const (m1 ^ 2)),
        integral_sub h1_int h2_int, integral_const_mul,
        integral_const_mul, integral_const, probReal_univ, one_smul]
      dsimp only [m1]; ring
    have hm1_sq : m1 ^ 2 ≤ J * (3 * E_D / β) := by
      have h1 := mul_le_mul_of_nonneg_left hE_avg hJ
      linarith only [hsq_ge, hsq_eq, h1]
    exact Real.le_sqrt_of_sq_le hm1_sq
  have hae : ∀ᵐ u ∂ν, I_val ≤ c_const + Real.sqrt (J * ∫ ω, E_intg (u, ω) ∂μ) := by
    filter_upwards [hν_ae] with u hu
    have hE_eq : (∫ ω, E_intg (u, ω) ∂μ) = ∫ ω, holeEnergy d l (contBlockedAt d l T u ω) (YBack d l β q T ω u) ∂μ := by
      dsimp only [E_intg]; simp_rw [ite_eq_left hu]
    rw [hE_eq]
    exact hslice u hu
  have hsum_int : Integrable (fun u => c_const + Real.sqrt (J * ∫ ω, E_intg (u, ω) ∂μ)) ν :=
    (integrable_const c_const).add hsqrt_int
  have hint := integral_mono_ae (integrable_const I_val) hsum_int hae
  rw [integral_const, probReal_univ, one_smul, integral_add (integrable_const c_const) hsqrt_int,
    integral_const, probReal_univ, one_smul] at hint
  linarith only [hint, hcs_ν]

/-- **Piece (iii): Delayed-tail `ipX (K^{s₀} η) g` bound** via `expandKilledSlice`,
`hdecay_multi`, generalized `hslice_dual`, and `integral_holeEnergy_YBack_le`. -/
theorem delayed_tail_ipX_le {d l M_nash M_torus s₀ : ℕ} (hd : 3 ≤ d) (hs₀ : 1 ≤ s₀)
    {A₀_flow p₀ c_s C_s ξ_s c_exit C_dec C_dual β q p_eff A U : ℝ}
    (hβ : 1 ≤ β) (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 ≤ p_eff) (hp_le : p_eff ≤ p₀)
    (hA₀_le : A₀_flow ≤ A) (h1_le_A₀ : 1 ≤ A₀_flow) (hsqrt_le_A : Real.sqrt β ≤ A)
    (hC_dec : 0 < C_dec) (hC_dual : 0 < C_dual)
    (hL_100 : 100 * ((s₀ : ℝ) * A + 1) ≤ ((l + 3 : ℕ) : ℝ))
    (hU : 12 * ((s₀ : ℝ) * A) < U)
    (T : Finset (X d l)) (hT : T.Nonempty)
    (hsep : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → U ≤ rhoT d l x y)
    (G : Set (TimedConf (E d l) × (X d l → Bool))) (hG : MeasurableSet G)
    (hsp_G : ∀ t : ℝ, 0 < t → t < β → ∀ F : Finset (X d l), sparseT d l (M_torus : ℝ) F →
      ((jointMeasure d l β q) {ω | ω ∈ G ∧ (F : Set (X d l)) ⊆ (contBlockedAt d l T t ω : Set (X d l))}).toReal ≤
        p_eff ^ F.card)
    (hdecay_multi :
      ∀ {ω : TimedConf (E d l) × (X d l → Bool)}, ω.1.2.1 ∈ simplex ω.1.1 β →
      ∀ (z₀ : Fin d → ℤ) {A_big : ℝ}, A₀_flow ≤ A_big → 2 * A_big + 4 < ((l + 3 : ℕ) : ℝ) →
        badNashDur d l β T z₀ A_big M_nash ω ≤ β / 100 →
      ∀ {u : ℝ}, β / 3 ≤ u → u ≤ 2 * β / 3 →
      ∀ (x y : X d l), x ∉ contBlocked0 d l T ω → y ∉ segBlocked d l T ω (segIdxLe ω.1 u) →
        ((killedProp d l β T ω (redZ d l z₀) A_big 0 u) *
          (killedProp d l β T ω (redZ d l z₀) A_big 0 β) ^ (s₀ - 1)) y x ≤
            C_dec * ((s₀ : ℝ) * β) ^ (-(d : ℝ) / 2))
    (hslice_dual :
      ∀ {A_big s_scale : ℝ}, A₀_flow ≤ A_big → 1 ≤ s_scale → s_scale ≤ A_big →
        100 * (A_big + 1) ≤ ((l + 3 : ℕ) : ℝ) →
      ∀ {u : ℝ}, 0 < u → u < β →
      ∀ (P_src : (TimedConf (E d l) × (X d l → Bool)) → X d l → X d l → ℝ),
        (∀ x y : X d l, Measurable fun ω => P_src ω x y) →
        (∀ ω x y, 0 ≤ P_src ω x y) →
        (∀ ω x, (∑ y : X d l, P_src ω x y) ≤ 1) →
        (∀ ω x, x ∈ T → ∀ y, A_big < rhoT d l y x → P_src ω x y = 0) →
        (∀ ω x, x ∈ T → ∀ y, ω.1.2.1 ∈ simplex ω.1.1 β →
          (∀ r : Fin ω.1.1, ω.1.2.1 r ≠ u) → y ∈ contBlockedAt d l T u ω → P_src ω x y = 0) →
        (∀ ω x, x ∈ T → ∀ y, ω.1.2.1 ∈ simplex ω.1.1 β →
          (∀ r : Fin ω.1.1, ω.1.2.1 r ≠ u) →
          badNashDur d l β T (liftAround d l 0 x) A_big M_nash ω ≤ β / 100 →
          y ∉ contBlockedAt d l T u ω →
          P_src ω x y ≤ C_dec * s_scale ^ (-(d : ℝ))) →
      ∀ (Y : (TimedConf (E d l) × (X d l → Bool)) → X d l → ℝ),
        (∀ v : X d l, Measurable fun ω => Y ω v) →
        (∀ ω v, |Y ω v| ≤ 1) →
      ∀ U' : ℝ, 12 * A_big < U' → (∀ x ∈ T, ∀ y ∈ T, x ≠ y → U' ≤ rhoT d l x y) →
      |∫ ω, (∑ x ∈ T, ∑ y : X d l, P_src ω x y * Y ω y) ∂(jointMeasure d l β q)| ≤
        (T.card : ℝ) * (102 * (C_s * A_big ^ d * p_eff ^ (2 * d) + C_s * Real.exp (-c_s * A_big ^ ξ_s) +
          ((jointMeasure d l β q) Gᶜ).toReal)) +
        Real.sqrt (((T.card : ℝ) * C_dual * s_scale ^ ((2 : ℝ) - (d : ℝ)) +
          ((T.card : ℝ) ^ 2) * C_dual * (U' ^ ((2 : ℝ) - (d : ℝ)) + A_big ^ ((d : ℝ) / 2) * U' ^ ((1 : ℝ) - (d : ℝ)))) *
          (∫ ω, holeEnergy d l (contBlockedAt d l T u ω) (Y ω) ∂(jointMeasure d l β q))) +
        C_dual * (T.card : ℝ) * ((l + 3 : ℕ) : ℝ) ^ (-(d : ℝ) / 2) *
          Real.sqrt (∫ ω, (∑ v : X d l, (Y ω v) ^ 2) ∂(jointMeasure d l β q)))
    (hexit : ∀ (z : X d l) {u : ℝ}, 0 ≤ u → u ≤ β →
      (∫ ω, (∑ y : X d l, (contProp d l β T ω 0 u y z - killedProp d l β T ω z A 0 u y z))
        ∂(jointMeasure d l β q)) ≤ Real.exp (-c_exit * β)) :
    let μ := jointMeasure d l β q
    let A_big : ℝ := (s₀ : ℝ) * A
    let L : ℝ := ((l + 3 : ℕ) : ℝ)
    let δ_reg : ℝ := C_s * A_big ^ d * p_eff ^ (2 * d) + C_s * Real.exp (-c_s * A_big ^ ξ_s)
    let δ_G : ℝ := (μ Gᶜ).toReal
    let E_D : ℝ := ∫ ω, DCont d l β q T ω ∂μ
    (∫ ω, ipX (((contKernel d l β T ω) ^ s₀).mulVec (etaX T)) (gCont d l β q T ω) ∂μ) / (T.card : ℝ) ≤
      (s₀ : ℝ) * ((2 * Nat.floor A_big + 1 : ℕ) : ℝ) ^ d * Real.exp (-c_exit * β) +
      102 * (δ_reg + δ_G) +
      Real.sqrt (3 * C_dual * ((s₀ : ℝ) * β) ^ ((2 - (d : ℝ)) / 2) / β * (E_D / (T.card : ℝ))) +
      Real.sqrt (3 * (T.card : ℝ) * C_dual *
        (U ^ ((2 : ℝ) - (d : ℝ)) + A_big ^ ((d : ℝ) / 2) * U ^ ((1 : ℝ) - (d : ℝ))) / β * (E_D / (T.card : ℝ))) +
      C_dual * L ^ (-(d : ℝ) / 2) * Real.sqrt (E_D / q) := by
  intro μ A_big L δ_reg δ_G E_D
  have hd1 : 1 ≤ d := by omega
  have hβpos : 0 < β := by linarith
  have hs₀_real : (1 : ℝ) ≤ (s₀ : ℝ) := by exact_mod_cast hs₀
  have hA1 : 1 ≤ A := h1_le_A₀.trans hA₀_le
  have hA_nn : 0 ≤ A := by linarith
  have hAbig_lo : A₀_flow ≤ A_big := by
    dsimp only [A_big]
    exact hA₀_le.trans (le_mul_of_one_le_left hA_nn hs₀_real)
  have hAbig_nn : 0 ≤ A_big := mul_nonneg (by linarith) hA_nn
  have hLpos : 0 < L := by dsimp only [L]; positivity
  have hL_2A4 : 2 * A_big + 4 < L := by
    have : 1 ≤ A_big := h1_le_A₀.trans hAbig_lo
    linarith
  have hm_pos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hT.card_pos
  set m : ℝ := (T.card : ℝ)
  set s_scale : ℝ := Real.sqrt ((s₀ : ℝ) * β)
  have hs_ge1 : 1 ≤ s_scale := Real.one_le_sqrt.mpr (by nlinarith)
  have hs_le_Abig : s_scale ≤ A_big := by
    dsimp only [s_scale, A_big]
    rw [Real.sqrt_mul (by linarith)]
    have h1 : Real.sqrt (s₀ : ℝ) ≤ (s₀ : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by rw [sq]; exact le_mul_of_one_le_left (by linarith) hs₀_real⟩
    exact mul_le_mul h1 hsqrt_le_A (Real.sqrt_nonneg _) (by linarith)
  have hpow_neg : s_scale ^ (-(d : ℝ)) = ((s₀ : ℝ) * β) ^ (-(d : ℝ) / 2) := by
    dsimp only [s_scale]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; congr 1; ring
  have hpow_2d : s_scale ^ ((2 : ℝ) - (d : ℝ)) = ((s₀ : ℝ) * β) ^ ((2 - (d : ℝ)) / 2) := by
    dsimp only [s_scale]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; congr 1; ring
  have : IsProbabilityMeasure μ := isProbabilityMeasure_jointMeasure hβpos.le hq0.le hq1.le
  -- Bound `∫ ipX g g ≤ E_D / q` and `0 ≤ E_D`
  have hED_nn : 0 ≤ E_D := integral_nonneg fun ω =>
    le_trans (mul_nonneg hq0.le (ipX_nonneg _))
      ((killedReturnKernel_X (isDoublyStoch_contKernel β T ω) hq0 hq1 hT).1 _)
  have hg_int : Integrable (fun ω => ipX (gCont d l β q T ω) (gCont d l β q T ω)) μ := by
    have hm : Measurable (fun ω => ipX (gCont d l β q T ω) (gCont d l β q T ω)) :=
      Finset.measurable_sum Finset.univ fun x _ =>
        (measurable_gCont hd1 hβpos hq0 hq1 hT x).mul (measurable_gCont hd1 hβpos hq0 hq1 hT x)
    refine Integrable.of_bound hm.aestronglyMeasurable (V d l : ℝ) (Eventually.of_forall fun ω => ?_)
    have hkrk := killedReturnKernel_X (isDoublyStoch_contKernel β T ω) hq0 hq1 hT
    rw [Real.norm_eq_abs, abs_of_nonneg (ipX_nonneg _)]
    calc (∑ x : X d l, gCont d l β q T ω x * gCont d l β q T ω x)
        ≤ ∑ _x : X d l, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
          have hb : 0 ≤ gCont d l β q T ω x ∧ gCont d l β q T ω x ≤ 1 := hkrk.2.2.2.2.2.1 x
          nlinarith only [hb.1, hb.2]
      _ = (V d l : ℝ) := by rw [Finset.sum_const, Finset.card_univ, card_X, nsmul_eq_mul, mul_one]
  have hD_int : Integrable (fun ω => DCont d l β q T ω) μ := by
    refine Integrable.of_bound (measurable_DCont hd1 hβpos hq0 hq1 hT).aestronglyMeasurable (2 * (V d l : ℝ))
      (Eventually.of_forall fun ω => ?_)
    have hkrk := killedReturnKernel_X (isDoublyStoch_contKernel β T ω) hq0 hq1 hT
    have hnn : 0 ≤ DCont d l β q T ω := le_trans (mul_nonneg hq0.le (ipX_nonneg _)) (hkrk.1 _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hds := isDoublyStoch_contKernel β T ω
    unfold DCont dirFormX ipX
    calc (∑ x : X d l, gCont d l β q T ω x * (gCont d l β q T ω x - (1 / 2 : ℝ) *
          ((((1 - q) • contKernel d l β T ω).mulVec (gCont d l β q T ω)) x +
           ((((1 - q) • contKernel d l β T ω).transpose).mulVec (gCont d l β q T ω)) x)))
        ≤ ∑ _x : X d l, (2 : ℝ) := Finset.sum_le_sum fun x _ => by
          have hg : 0 ≤ gCont d l β q T ω x ∧ gCont d l β q T ω x ≤ 1 := hkrk.2.2.2.2.2.1 x
          have h1 : 0 ≤ (((1 - q) • contKernel d l β T ω).mulVec (gCont d l β q T ω)) x := by
            simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
            exact Finset.sum_nonneg fun y _ => mul_nonneg (mul_nonneg (by linarith only [hq1]) (hds.1 x y)) (hkrk.2.2.2.2.2.1 y).1
          have h2 : 0 ≤ ((((1 - q) • contKernel d l β T ω).transpose).mulVec (gCont d l β q T ω)) x := by
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
            exact Finset.sum_nonneg fun y _ => mul_nonneg (mul_nonneg (by linarith only [hq1]) (hds.1 y x)) (hkrk.2.2.2.2.2.1 y).1
          nlinarith only [hg.1, hg.2, h1, h2]
      _ = 2 * (V d l : ℝ) := by rw [Finset.sum_const, Finset.card_univ, card_X, nsmul_eq_mul, mul_comm]
  have hN_le_EDq : (∫ ω, ipX (gCont d l β q T ω) (gCont d l β q T ω) ∂μ) ≤ E_D / q := by
    rw [le_div_iff₀ hq0, mul_comm, ← integral_const_mul]
    exact integral_mono (hg_int.const_mul q) hD_int fun ω =>
      (killedReturnKernel_X (isDoublyStoch_contKernel β T ω) hq0 hq1 hT).1 (gCont d l β q T ω)
  -- For EVERY `u ∈ [β/3, 2β/3]`, bound `I_tail := ∫ ipX (K^{s₀} η) g` by exit + `hslice_dual` at `u`!
  set I_tail : ℝ := ∫ ω, ipX (((contKernel d l β T ω) ^ s₀).mulVec (etaX T)) (gCont d l β q T ω) ∂μ
  set J_sep : ℝ := m * C_dual * ((s₀ : ℝ) * β) ^ ((2 - (d : ℝ)) / 2) +
    (m ^ 2) * C_dual * (U ^ ((2 : ℝ) - (d : ℝ)) + A_big ^ ((d : ℝ) / 2) * U ^ ((1 : ℝ) - (d : ℝ)))
  have hU_pos : 0 < U := by linarith
  have hJsep_nn : 0 ≤ J_sep := add_nonneg
    (mul_nonneg (mul_nonneg hm_pos.le hC_dual.le) (Real.rpow_nonneg (by positivity) _))
    (mul_nonneg (mul_nonneg (sq_nonneg _) hC_dual.le) (add_nonneg (Real.rpow_nonneg hU_pos.le _)
      (mul_nonneg (Real.rpow_nonneg hAbig_nn _) (Real.rpow_nonneg hU_pos.le _))))
  let E_fn (u : ℝ) : ℝ := ∫ ω, holeEnergy d l (contBlockedAt d l T u ω) (YBack d l β q T ω u) ∂μ
  have hslice_u (u : ℝ) (hu : u ∈ Set.Icc (β / 3) (2 * β / 3)) :
      I_tail ≤ m * ((s₀ : ℝ) * ((2 * Nat.floor A_big + 1 : ℕ) : ℝ) ^ d * Real.exp (-c_exit * β)) +
        m * (102 * (δ_reg + δ_G)) + Real.sqrt (J_sep * E_fn u) +
        C_dual * m * L ^ (-(d : ℝ) / 2) * Real.sqrt (E_D / q) := by
    have hu0 : 0 < u := by linarith [hu.1]
    have huβ : u < β := by linarith [hu.2]
    have hK_pow_ds (ω : TimedConf (E d l) × (X d l → Bool)) (k : ℕ) : isDoublyStoch ((contKernel d l β T ω) ^ k) := by
      induction k with
      | zero => exact isDoublyStoch_one
      | succ k ih => rw [pow_succ']; exact isDoublyStoch_mul (isDoublyStoch_contKernel β T ω) ih
    have hK_pow_meas : ∀ k : ℕ, ∀ y z : X d l, Measurable fun ω => ((contKernel d l β T ω) ^ k) y z := by
      intro k; induction k with
      | zero => intro y z; exact measurable_const
      | succ k ih =>
        intro y z; simp_rw [pow_succ', Matrix.mul_apply]
        exact Finset.measurable_sum Finset.univ fun w _ =>
          (measurable_contKernel_entry β T y w).mul (ih w z)
    -- Rewrite `ipX (K^{s₀} η) g = ∑ x ∈ T, ∑ y, (contProp(0,u) * K^{s₀-1}) y x * YBack u y`!
    have hrew (ω : TimedConf (E d l) × (X d l → Bool)) :
        ipX (((contKernel d l β T ω) ^ s₀).mulVec (etaX T)) (gCont d l β q T ω) =
        ∑ x ∈ T, ∑ y : X d l, (contProp d l β T ω 0 u * (contKernel d l β T ω) ^ (s₀ - 1)) y x *
          YBack d l β q T ω u y := by
      have hpow_split : (contKernel d l β T ω) ^ s₀ =
          contProp d l β T ω u β * (contProp d l β T ω 0 u * (contKernel d l β T ω) ^ (s₀ - 1)) := by
        have h1 : s₀ = (s₀ - 1) + 1 := (Nat.sub_add_cancel hs₀).symm
        conv_lhs => rw [h1, pow_succ']
        rw [← Matrix.mul_assoc]
        congr 1
        unfold contKernel
        exact (contProp_mul hβpos T ω le_rfl hu0.le huβ.le le_rfl).symm
      rw [hpow_split, ← Matrix.mulVec_mulVec, ipX_comm]
      unfold ipX
      rw [ipX_mulVec_eq_transpose]
      change ipX (YBack d l β q T ω u) ((contProp d l β T ω 0 u * (contKernel d l β T ω) ^ (s₀ - 1)).mulVec (etaX T)) = _
      rw [ipX_comm]
      unfold ipX; simp only [Matrix.mulVec, dotProduct]
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      have h1 : (∑ x : X d l, ∑ y : X d l,
            (contProp d l β T ω 0 u * (contKernel d l β T ω) ^ (s₀ - 1)) y x * etaX T x * YBack d l β q T ω u y) =
          ∑ x : X d l, if x ∈ T then ∑ y : X d l,
            (contProp d l β T ω 0 u * (contKernel d l β T ω) ^ (s₀ - 1)) y x * YBack d l β q T ω u y else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x ∈ T
        · rw [ite_eq_left hx]; refine Finset.sum_congr rfl fun y _ => by simp [etaX, hx]
        · rw [ite_eq_right hx]; exact Finset.sum_eq_zero fun y _ => by simp [etaX, hx]
      rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
    let P_full (ω : TimedConf (E d l) × (X d l → Bool)) (x y : X d l) : ℝ :=
      (contProp d l β T ω 0 u * (contKernel d l β T ω) ^ (s₀ - 1)) y x
    let P_loc (ω : TimedConf (E d l) × (X d l → Bool)) (x y : X d l) : ℝ :=
      expandKilledSlice d l β T ω x A s₀ u y x
    have hPfull_meas (x y : X d l) : Measurable fun ω => P_full ω x y :=
      Finset.measurable_sum Finset.univ fun w _ =>
        (measurable_contProp_entry β T 0 u y w).mul (hK_pow_meas (s₀ - 1) w x)
    have hPloc_meas (x y : X d l) : Measurable fun ω => P_loc ω x y :=
      measurable_expandKilledSlice_entry d l β T x A s₀ u y x
    have hPloc_nn (ω : TimedConf (E d l) × (X d l → Bool)) (x y : X d l) : 0 ≤ P_loc ω x y :=
      (expandKilledSlice_bounds d l β T ω x A s₀ u).1 y x
    have hPloc_le (ω : TimedConf (E d l) × (X d l → Bool)) (x y : X d l) : P_loc ω x y ≤ P_full ω x y :=
      (expandKilledSlice_bounds d l β T ω x A s₀ u).2 y x
    have hPfull_sum (ω : TimedConf (E d l) × (X d l → Bool)) (x : X d l) : (∑ y : X d l, P_full ω x y) = 1 :=
      (isDoublyStoch_mul (isDoublyStoch_contProp β T ω 0 u) (hK_pow_ds ω (s₀ - 1))).2.2 x
    have hPloc_sum (ω : TimedConf (E d l) × (X d l → Bool)) (x : X d l) : (∑ y : X d l, P_loc ω x y) ≤ 1 :=
      (Finset.sum_le_sum fun y _ => hPloc_le ω x y).trans_eq (hPfull_sum ω x)
    -- Split `I_tail` into exit residual + localized cross term!
    have hi_diff : Integrable (fun ω => ∑ x ∈ T, ∑ y : X d l, (P_full ω x y - P_loc ω x y) * YBack d l β q T ω u y) μ := by
      have hm : Measurable (fun ω => ∑ x ∈ T, ∑ y : X d l, (P_full ω x y - P_loc ω x y) * YBack d l β q T ω u y) :=
        Finset.measurable_sum T fun x _ => Finset.measurable_sum Finset.univ fun y _ =>
          ((hPfull_meas x y).sub (hPloc_meas x y)).mul (measurable_YBack hd1 hβpos hq0 hq1 hT u y)
      refine Integrable.of_bound hm.aestronglyMeasurable m (Eventually.of_forall fun ω => ?_)
      have hnn : 0 ≤ ∑ x ∈ T, ∑ y : X d l, (P_full ω x y - P_loc ω x y) * YBack d l β q T ω u y :=
        Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
          mul_nonneg (sub_nonneg.mpr (hPloc_le ω x y)) (YBack_bounds (β := β) hq0 hq1 hT ω u y).1
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      calc (∑ x ∈ T, ∑ y : X d l, (P_full ω x y - P_loc ω x y) * YBack d l β q T ω u y)
          ≤ ∑ _x ∈ T, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
            calc (∑ y : X d l, (P_full ω x y - P_loc ω x y) * YBack d l β q T ω u y)
                ≤ ∑ y : X d l, P_full ω x y := Finset.sum_le_sum fun y _ => by
                  have h1 := mul_le_of_le_one_right (sub_nonneg.mpr (hPloc_le ω x y)) (YBack_bounds (β := β) hq0 hq1 hT ω u y).2
                  linarith only [h1, hPloc_nn ω x y]
              _ = 1 := hPfull_sum ω x
        _ = m := by simp [m]
    have hi_loc : Integrable (fun ω => ∑ x ∈ T, ∑ y : X d l, P_loc ω x y * YBack d l β q T ω u y) μ := by
      have hm : Measurable (fun ω => ∑ x ∈ T, ∑ y : X d l, P_loc ω x y * YBack d l β q T ω u y) :=
        Finset.measurable_sum T fun x _ => Finset.measurable_sum Finset.univ fun y _ =>
          (hPloc_meas x y).mul (measurable_YBack hd1 hβpos hq0 hq1 hT u y)
      refine Integrable.of_bound hm.aestronglyMeasurable m (Eventually.of_forall fun ω => ?_)
      have hnn : 0 ≤ ∑ x ∈ T, ∑ y : X d l, P_loc ω x y * YBack d l β q T ω u y :=
        Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
          mul_nonneg (hPloc_nn ω x y) (YBack_bounds (β := β) hq0 hq1 hT ω u y).1
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      calc (∑ x ∈ T, ∑ y : X d l, P_loc ω x y * YBack d l β q T ω u y)
          ≤ ∑ _x ∈ T, (1 : ℝ) := Finset.sum_le_sum fun x _ =>
            (Finset.sum_le_sum fun y _ => mul_le_of_le_one_right (hPloc_nn ω x y) (YBack_bounds (β := β) hq0 hq1 hT ω u y).2).trans
              (hPloc_sum ω x)
        _ = m := by simp [m]
    have hI_split : I_tail =
        (∫ ω, (∑ x ∈ T, ∑ y : X d l, (P_full ω x y - P_loc ω x y) * YBack d l β q T ω u y) ∂μ) +
        (∫ ω, (∑ x ∈ T, ∑ y : X d l, P_loc ω x y * YBack d l β q T ω u y) ∂μ) := by
      dsimp only [I_tail]
      simp_rw [hrew]
      rw [← integral_add hi_diff hi_loc]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      dsimp only; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => by ring
    have hi_exit_x (x : X d l) : Integrable (fun ω => ∑ y : X d l, (P_full ω x y - P_loc ω x y)) μ := by
      refine Integrable.of_bound
        ((Finset.measurable_sum Finset.univ fun y _ => (hPfull_meas x y).sub (hPloc_meas x y)).aestronglyMeasurable)
        1 (Eventually.of_forall fun ω => ?_)
      have hnn : 0 ≤ ∑ y : X d l, (P_full ω x y - P_loc ω x y) := Finset.sum_nonneg fun y _ => sub_nonneg.mpr (hPloc_le ω x y)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn, Finset.sum_sub_distrib, hPfull_sum ω x]
      have : 0 ≤ ∑ y : X d l, P_loc ω x y := Finset.sum_nonneg fun y _ => hPloc_nn ω x y
      linarith
    have hexit_part : (∫ ω, (∑ x ∈ T, ∑ y : X d l, (P_full ω x y - P_loc ω x y) * YBack d l β q T ω u y) ∂μ) ≤
        m * ((s₀ : ℝ) * ((2 * Nat.floor A_big + 1 : ℕ) : ℝ) ^ d * Real.exp (-c_exit * β)) := by
      calc (∫ ω, (∑ x ∈ T, ∑ y : X d l, (P_full ω x y - P_loc ω x y) * YBack d l β q T ω u y) ∂μ)
          ≤ ∫ ω, (∑ x ∈ T, ∑ y : X d l, (P_full ω x y - P_loc ω x y)) ∂μ :=
            integral_mono hi_diff (integrable_finset_sum_aux T fun x _ => hi_exit_x x) fun ω =>
              Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
                mul_le_of_le_one_right (sub_nonneg.mpr (hPloc_le ω x y)) (YBack_bounds (β := β) hq0 hq1 hT ω u y).2
        _ = ∑ x ∈ T, ∫ ω, (∑ y : X d l, (P_full ω x y - P_loc ω x y)) ∂μ :=
            integral_finset_sum_aux T fun x _ => hi_exit_x x
        _ ≤ ∑ _x ∈ T, ((s₀ : ℝ) * ((2 * Nat.floor A_big + 1 : ℕ) : ℝ) ^ d * Real.exp (-c_exit * β)) :=
            Finset.sum_le_sum fun x _ => integral_expandKilledSlice_exit_le hβpos hq0.le hq1.le hA_nn hu0.le huβ.le
              T x hs₀ (fun z => hexit z hβpos.le le_rfl) (fun z => hexit z hu0.le huβ.le)
        _ = m * ((s₀ : ℝ) * ((2 * Nat.floor A_big + 1 : ℕ) : ℝ) ^ d * Real.exp (-c_exit * β)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    -- Apply generalized `hslice_dual` to `P_loc` with `A_big = s₀ * A`, `s_scale = √(s₀ * β)`, `Y = YBack u`!
    have hdual_u := hslice_dual hAbig_lo hs_ge1 hs_le_Abig hL_100 hu0 huβ P_loc
      hPloc_meas hPloc_nn hPloc_sum
      (fun ω x _ y hgt => expandKilledSlice_support hβpos hu0.le huβ.le T ω x s₀ hgt)
      (fun ω x hx y hsim hnoRing hyB => expandKilledSlice_vanishes_on_blocked hβpos hu0.le huβ.le T hsim hnoRing x
        (contBlocked0_disjoint_T d l T ω hx) s₀ hyB)
      (fun ω x hx y hsim hnoRing hbad hy_notB => by
        rw [hpow_neg]
        have hsegu : segBlocked d l T ω (segIdxLe ω.1 u) = contBlockedAt d l T u ω :=
          segBlocked_segIdxLe_eq_contBlockedAt hβpos T hsim hu0.le huβ.le hnoRing
        have hdec := hdecay_multi hsim (liftAround d l 0 x) hAbig_lo hL_2A4 hbad hu.1 hu.2 x y
          (contBlocked0_disjoint_T d l T ω hx) (hsegu.symm ▸ hy_notB)
        rw [redZ_liftAround] at hdec
        exact (expandKilledSlice_le_big hA_nn T ω x hs₀ u y x).trans hdec)
      (fun ω v => YBack d l β q T ω u v)
      (fun v => measurable_YBack hd1 hβpos hq0 hq1 hT u v)
      (fun ω v => by
        have hb := YBack_bounds (β := β) hq0 hq1 hT ω u v
        rw [abs_of_nonneg hb.1]; exact hb.2)
      U hU hsep
    rw [hpow_2d] at hdual_u
    have hNu_le : (∫ ω, (∑ v : X d l, (YBack d l β q T ω u v) ^ 2) ∂μ) ≤ E_D / q := by
      have hint_yb : Integrable (fun ω => ∑ v : X d l, (YBack d l β q T ω u v) ^ 2) μ := by
        refine Integrable.of_bound
          ((Finset.measurable_sum Finset.univ fun v _ => (measurable_YBack hd1 hβpos hq0 hq1 hT u v).pow_const 2).aestronglyMeasurable)
          (V d l : ℝ) (Eventually.of_forall fun ω => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun v _ => sq_nonneg _)]
        calc (∑ v : X d l, (YBack d l β q T ω u v) ^ 2)
            ≤ ∑ _v : X d l, (1 : ℝ) := Finset.sum_le_sum fun v _ => by
              have hb := YBack_bounds (β := β) hq0 hq1 hT ω u v; nlinarith
          _ = (V d l : ℝ) := by rw [Finset.sum_const, Finset.card_univ, card_X, nsmul_eq_mul, mul_one]
      exact (integral_mono hint_yb hg_int fun ω => by
        have h := ipX_YBack_le_gCont β q T ω u; simpa only [ipX, sq] using h).trans hN_le_EDq
    have hsqrtN_le := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hNu_le)
      (mul_nonneg (mul_nonneg hC_dual.le hm_pos.le) (Real.rpow_nonneg hLpos.le (-(d : ℝ) / 2)))
    have habs_le : (∫ ω, (∑ x ∈ T, ∑ y : X d l, P_loc ω x y * YBack d l β q T ω u y) ∂μ) ≤
        |∫ ω, (∑ x ∈ T, ∑ y : X d l, P_loc ω x y * YBack d l β q T ω u y) ∂μ| := le_abs_self _
    linarith only [hI_split, hexit_part, habs_le, hdual_u, hsqrtN_le]
  -- Average `hslice_u` over `u ∈ [β/3, 2β/3]` via `midSlice_sqrt_avg_le`!
  set c_const : ℝ := m * ((s₀ : ℝ) * ((2 * Nat.floor A_big + 1 : ℕ) : ℝ) ^ d * Real.exp (-c_exit * β)) +
    m * (102 * (δ_reg + δ_G)) + C_dual * m * L ^ (-(d : ℝ) / 2) * Real.sqrt (E_D / q)
  have hI_le_avg : I_tail ≤ c_const + Real.sqrt (J_sep * (3 * E_D / β)) :=
    midSlice_sqrt_avg_le hd1 hβpos hq0 hq1 hJsep_nn T hT hD_int fun u hu => by
      have h := hslice_u u hu
      dsimp only [E_fn] at h
      linarith only [h, show c_const = m * ((s₀ : ℝ) * ((2 * Nat.floor A_big + 1 : ℕ) : ℝ) ^ d * Real.exp (-c_exit * β)) +
        m * (102 * (δ_reg + δ_G)) + C_dual * m * L ^ (-(d : ℝ) / 2) * Real.sqrt (E_D / q) from rfl]
  -- Split `√(J_sep * (3 * E_D / β)) / m` via `sqrt_div_split_aux`!
  have hsqrt_split : Real.sqrt (J_sep * (3 * E_D / β)) / m ≤
      Real.sqrt (3 * C_dual * ((s₀ : ℝ) * β) ^ ((2 - (d : ℝ)) / 2) / β * (E_D / m)) +
      Real.sqrt (3 * m * C_dual * (U ^ ((2 : ℝ) - (d : ℝ)) + A_big ^ ((d : ℝ) / 2) * U ^ ((1 : ℝ) - (d : ℝ))) / β * (E_D / m)) := by
    have ha : 0 ≤ C_dual * ((s₀ : ℝ) * β) ^ ((2 - (d : ℝ)) / 2) :=
      mul_nonneg hC_dual.le (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg s₀) hβpos.le) _)
    have hb : 0 ≤ C_dual * (U ^ ((2 : ℝ) - (d : ℝ)) + A_big ^ ((d : ℝ) / 2) * U ^ ((1 : ℝ) - (d : ℝ))) :=
      mul_nonneg hC_dual.le (add_nonneg (Real.rpow_nonneg hU_pos.le _)
        (mul_nonneg (Real.rpow_nonneg hAbig_nn _) (Real.rpow_nonneg hU_pos.le _)))
    have hsp := sqrt_div_split_aux ha hb hED_nn hm_pos hβpos
    have hJeq : m * (C_dual * ((s₀ : ℝ) * β) ^ ((2 - (d : ℝ)) / 2)) +
        m ^ 2 * (C_dual * (U ^ ((2 : ℝ) - (d : ℝ)) + A_big ^ ((d : ℝ) / 2) * U ^ ((1 : ℝ) - (d : ℝ)))) = J_sep := by
      dsimp only [J_sep]; ring
    rw [hJeq] at hsp
    simpa only [mul_assoc] using hsp
  have hdiv_main := div_le_div_of_nonneg_right hI_le_avg hm_pos.le
  rw [add_div] at hdiv_main
  have hc_div : c_const / m =
      (s₀ : ℝ) * ((2 * Nat.floor A_big + 1 : ℕ) : ℝ) ^ d * Real.exp (-c_exit * β) +
      102 * (δ_reg + δ_G) + C_dual * L ^ (-(d : ℝ) / 2) * Real.sqrt (E_D / q) := by
    dsimp only [c_const]; field_simp [hm_pos.ne']
  linarith only [hdiv_main, hc_div, hsqrt_split]

end PieceOneAndPieceThree

end TothSubDust
