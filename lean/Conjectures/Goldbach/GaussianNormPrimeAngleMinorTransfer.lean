import Mathlib
import Conjectures.Goldbach.GaussianNormPrimeAngleMinorTransfer.Stage1FourierAngle
import Conjectures.Goldbach.GaussianNormPrimeAngleMinorTransfer.Stage3SmallQExplicit
import Conjectures.Goldbach.GaussianNormPrimeAngleMinorTransfer.Stage4LargeQVaughan
-- SPDX-License-Identifier: Apache-2.0

/-!
# Minor-Arc Transfer for Gaussian-Norm Prime Angles

Proves `Conjectures.Goldbach.GaussianNormPrimeAngleMinorTransfer` by combining:
- **Stage 1** (`Stage1FourierAngle`): Fejér-Fourier expansion of the angular tent bump around
  `π / 8` reducing the target prime-angle exponential sum to harmonic sums
  `heckePrimeSum k X α` (`1 ≤ k ≤ ⌊X^(1/25)⌋₊`).
- **Stage 2** (`Stage2HeckeGRH`): GRH nonvanishing and holomorphic logarithm on `Re(s) > 1/2`
  for twisted Gaussian Hecke Grössencharacter L-functions `L(s, χ, 8 k)` (`k ≥ 1`).
- **Stage 3** (`Stage3SmallQExplicit`): Zero-residue smoothed Perron contour shift + Abel
  summation + Dirichlet character orthogonality for small denominators `1 ≤ q ≤ X^(1/5)`.
- **Stage 4** (`Stage4LargeQVaughan`): Unconditional Gaussian Vaughan decomposition (Type I
  via Abel summation + Weyl squaring + dyadic Vinogradov; Type II via Cauchy–Schwarz +
  Vinogradov) for large denominators `X^(1/5) ≤ q ≤ X^(4/5)`.
-/

open scoped BigOperators

theorem Conjectures.Goldbach.GaussianNormPrimeAngleMinorTransfer : (by
  classical
  exact
    let δ : ℕ → ℝ := fun X => Real.rpow (X : ℝ) (-(1 / 100 : ℝ))
    let bump : ℝ → ℝ := fun t => max 0 (1 - |t|)
    let w : ℕ → ℝ := fun p => Real.log (p : ℝ)
    let P : ℕ → Finset ℕ := fun X =>
      (Finset.Icc 2 (2 * X)).filter (fun p => p.Prime ∧ p % 4 = 1)
    let aWeight : ℕ → ℕ → ℝ := fun X p =>
      ∑ a ∈ Finset.Icc 1 p, ∑ b ∈ (Finset.Icc 1 a).filter
        (fun b => b < a ∧ a ^ (2 : ℕ) + b ^ (2 : ℕ) = p),
          bump ((Real.arctan ((b : ℝ) / (a : ℝ)) - Real.pi / 8) / δ X)
    let phase : ℝ → ℕ → ℂ := fun α p =>
      Complex.exp (((2 * Real.pi * α * (p : ℝ) : ℝ) : ℂ) * Complex.I)
    let major : ℕ → ℝ → Prop := fun X α =>
      ∃ q a : ℕ, 1 ≤ q ∧ q ≤ ⌊Real.rpow (X : ℝ) (1 / 50 : ℝ)⌋₊ ∧
        a < q ∧ Nat.Coprime a q ∧
        min |α - (a : ℝ) / (q : ℝ)| (1 - |α - (a : ℝ) / (q : ℝ)|) ≤
          Real.rpow (X : ℝ) (-49 / 50 : ℝ) / (q : ℝ)
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, 4 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X → ∀ α : ℝ, 0 ≤ α → α ≤ 1 → ¬ major X α →
      ‖∑ p ∈ P X,
        ((w p * (aWeight X p - (4 / Real.pi) * δ X) : ℝ) : ℂ) * phase α p‖ ≤
        C * Real.rpow (X : ℝ) (49 / 50 : ℝ)) := by
  classical
  obtain ⟨C₃, hC₃, X₃, hX₃, hStage3⟩ := GaussianNormMinor.stage3_small_q_bound
  obtain ⟨C₄, hC₄, C₅, hC₅, X₄, hX₄, hStage4⟩ := GaussianNormMinor.stage4_large_q_bound
  have hMain :
      ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, 4 ≤ X₀ ∧
        ∀ X : ℕ, X₀ ≤ X → ∀ α : ℝ, 0 ≤ α → α ≤ 1 → ¬ GaussianNormMinor.major X α →
          ‖GaussianNormMinor.targetSum X α‖ ≤ C * Real.rpow (X : ℝ) (49 / 50 : ℝ) := by
    apply GaussianNormMinor.stage1_reduce_to_hecke_modes
    refine ⟨max C₃ C₄, C₅, lt_of_lt_of_le hC₃ (le_max_left _ _), hC₅, max (max X₃ X₄) 64,
      by omega, fun X hX α _ _ _ k hk hk_le => ?_⟩
    have hX_X₃ : X₃ ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
    have hX_X₄ : X₄ ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
    have hX64 : 64 ≤ X := (le_max_right _ _).trans hX
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hX64R : (64 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX64
    set Q : ℕ := ⌊Real.rpow (X : ℝ) (4 / 5 : ℝ)⌋₊
    have hX45_ge2 : (2 : ℝ) ≤ Real.rpow (X : ℝ) (4 / 5 : ℝ) := by
      change (2 : ℝ) ≤ (X : ℝ) ^ (4 / 5 : ℝ)
      have h32 : (2 : ℝ) ^ (5 : ℕ) ≤ (X : ℝ) := by norm_num; linarith
      have h1 := Real.rpow_le_rpow (by positivity) h32 (by norm_num : (0 : ℝ) ≤ 4 / 5)
      have h2 : ((2 : ℝ) ^ (5 : ℕ)) ^ (4 / 5 : ℝ) = 16 := by
        rw [← Real.rpow_natCast (2 : ℝ) 5, ← Real.rpow_mul (by norm_num),
          show ((5 : ℕ) : ℝ) * (4 / 5 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
        norm_num
      linarith
    have hQ_ge2 : 2 ≤ Q := Nat.le_floor hX45_ge2
    have hQ_le : (Q : ℝ) ≤ Real.rpow (X : ℝ) (4 / 5 : ℝ) :=
      Nat.floor_le (Real.rpow_nonneg hX_pos.le _)
    have hQ_lb : (1 / 2 : ℝ) * Real.rpow (X : ℝ) (4 / 5 : ℝ) ≤ (Q : ℝ) := by
      have hlt : Real.rpow (X : ℝ) (4 / 5 : ℝ) - 1 < (Q : ℝ) := Nat.sub_one_lt_floor _
      linarith
    obtain ⟨q, a, hq_ge1, hq_le_Q, hcop, hdir⟩ :=
      GaussianNormMinor.dirichlet_approx α (by omega : 1 ≤ Q)
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
    by_cases hq_small : (q : ℝ) ≤ Real.rpow (X : ℝ) (1 / 5 : ℝ)
    · have happrox_sm : |α - (a : ℝ) / (q : ℝ)| ≤
          2 / ((q : ℝ) * Real.rpow (X : ℝ) (4 / 5 : ℝ)) := by
        have hden : (q : ℝ) * ((1 / 2 : ℝ) * Real.rpow (X : ℝ) (4 / 5 : ℝ)) ≤ (q : ℝ) * (Q : ℝ) :=
          mul_le_mul_of_nonneg_left hQ_lb hq_pos.le
        calc |α - (a : ℝ) / (q : ℝ)|
            ≤ 1 / ((q : ℝ) * (Q : ℝ)) := hdir
          _ ≤ 1 / ((q : ℝ) * ((1 / 2 : ℝ) * Real.rpow (X : ℝ) (4 / 5 : ℝ))) :=
              div_le_div_of_nonneg_left zero_le_one
                (mul_pos hq_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hX_pos _))) hden
          _ = 2 / ((q : ℝ) * Real.rpow (X : ℝ) (4 / 5 : ℝ)) := by ring
      have hb3 := hStage3 X hX_X₃ k hk hk_le α q a hq_ge1 hq_small happrox_sm
      have hnn1 : 0 ≤ Real.rpow (X : ℝ) (49 / 50 : ℝ) := Real.rpow_nonneg hX_pos.le _
      have hnn2 : 0 ≤ C₅ * (k : ℝ) * Real.rpow (X : ℝ) (96 / 100 : ℝ) :=
        mul_nonneg (mul_nonneg hC₅.le (Nat.cast_nonneg k)) (Real.rpow_nonneg hX_pos.le _)
      exact hb3.trans (le_add_of_le_of_nonneg
        (mul_le_mul_of_nonneg_right (le_max_left C₃ C₄) hnn1) hnn2)
    · have hq_lb : Real.rpow (X : ℝ) (1 / 5 : ℝ) ≤ (q : ℝ) := le_of_not_ge hq_small
      have hq_ub : (q : ℝ) ≤ Real.rpow (X : ℝ) (4 / 5 : ℝ) :=
        (by exact_mod_cast hq_le_Q : (q : ℝ) ≤ (Q : ℝ)).trans hQ_le
      have happrox_sq : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) ^ 2) := by
        calc |α - (a : ℝ) / (q : ℝ)|
            ≤ 1 / ((q : ℝ) * (Q : ℝ)) := hdir
          _ ≤ 1 / ((q : ℝ) * (q : ℝ)) :=
              div_le_div_of_nonneg_left zero_le_one (mul_pos hq_pos hq_pos)
                (mul_le_mul_of_nonneg_left (by exact_mod_cast hq_le_Q) hq_pos.le)
          _ = 1 / ((q : ℝ) ^ 2) := by rw [sq]
      have hb4 := hStage4 X hX_X₄ k hk α q a hq_ge1 hq_lb hq_ub hcop happrox_sq
      have hnn1 : 0 ≤ Real.rpow (X : ℝ) (49 / 50 : ℝ) := Real.rpow_nonneg hX_pos.le _
      exact hb4.trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_right C₃ C₄) hnn1) le_rfl)
  obtain ⟨C, hC, X₀, hX₀, hbound⟩ := hMain
  refine ⟨C, hC, X₀, hX₀, fun X hX α hα0 hα1 hnm => ?_⟩
  have hS_eq :
      (∑ p ∈ (Finset.Icc 2 (2 * X)).filter (fun p => p.Prime ∧ p % 4 = 1),
        ((Real.log (p : ℝ) *
          ((∑ a ∈ Finset.Icc 1 p, ∑ b ∈ (Finset.Icc 1 a).filter
              (fun b => b < a ∧ a ^ (2 : ℕ) + b ^ (2 : ℕ) = p),
              max 0 (1 - |(Real.arctan ((b : ℝ) / (a : ℝ)) - Real.pi / 8) /
                Real.rpow (X : ℝ) (-(1 / 100 : ℝ))|)) -
            (4 / Real.pi) * Real.rpow (X : ℝ) (-(1 / 100 : ℝ))) : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * α * (p : ℝ) : ℝ) : ℂ) * Complex.I)) =
      GaussianNormMinor.targetSum X α := by
    unfold GaussianNormMinor.targetSum GaussianNormMinor.PSet GaussianNormMinor.pWeight
      GaussianNormMinor.aWeight GaussianNormMinor.bump GaussianNormMinor.delta
      GaussianNormMinor.phase
    refine Finset.sum_congr (Finset.filter_congr_decidable _ _ _) fun p _ => ?_
    refine congrArg (fun x : ℝ =>
      ((Real.log (p : ℝ) * (x - (4 / Real.pi) * Real.rpow (X : ℝ) (-(1 / 100 : ℝ))) : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * α * (p : ℝ) : ℝ) : ℂ) * Complex.I)) ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    exact Finset.sum_congr (Finset.filter_congr_decidable _ _ _) fun _ _ => rfl
  rw [hS_eq]
  exact hbound X hX α hα0 hα1 hnm
