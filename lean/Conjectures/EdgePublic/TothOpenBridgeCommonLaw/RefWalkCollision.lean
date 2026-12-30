import Mathlib
import Conjectures.EdgePublic.TothDelayedTwoSidedSmoothing
import Conjectures.EdgePublic.TothOpenBridgeCommonLaw.RefWalkKernel

noncomputable section

namespace TothCapstone

open scoped BigOperators Classical
open Finset MeasureTheory Function

section RefWalkCollision

private lemma card_l1Ball_le (d R : ℕ) :
    ((Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(R : ℤ)) (R : ℤ))).filter
      (fun z : Lat d => l1Dist z 0 ≤ R)).card ≤ (2 * R + 1) ^ d := by
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcard : (Finset.Icc (-(R : ℤ)) (R : ℤ)).card = 2 * R + 1 := by rw [Int.card_Icc]; omega
  rw [hcard]

private lemma mem_l1Box_of_l1Dist_le {d R : ℕ} {z : Lat d} (h : l1Dist z 0 ≤ R) :
    z ∈ Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(R : ℤ)) (R : ℤ)) := by
  rw [Fintype.mem_piFinset]; intro i; rw [Finset.mem_Icc]
  have hi : (z i).natAbs ≤ R := by
    have h1 : (z i - 0).natAbs ≤ l1Dist z 0 :=
      Finset.single_le_sum (f := fun j : Fin d => (z j - 0).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    simpa using h1.trans h
  omega

/-- For `Q` disjoint Poisson increments with rates summing to `Λ`, the probability that
their sum is `≥ 2` is at most `Λ ^ 2`. -/
private lemma poisson_sum_ge_two_le {d : ℕ} {Ξ : Type} [MeasurableSpace Ξ]
    (ν : Measure Ξ) [IsProbabilityMeasure ν] (N : RwDir d → ℝ → Ξ → ℕ)
    (hMeas : ∀ e t, Measurable (N e t))
    (hPois : ∀ (n : ℕ) (e : Fin n → RwDir d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i) →
      (∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) →
      (ν {ξ | ∀ i, N (e i) (b i) ξ - N (e i) (a i) ξ = k i}).toReal =
        ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))
    (Q : ℕ) (eQ : Fin Q → RwDir d) (aQ bQ : Fin Q → ℝ)
    (hab : ∀ q, 0 ≤ aQ q ∧ aQ q < bQ q)
    (hdisj : ∀ q₁ q₂, q₁ ≠ q₂ → eQ q₁ = eQ q₂ → bQ q₁ ≤ aQ q₂ ∨ bQ q₂ ≤ aQ q₁) :
    (ν {ξ | 2 ≤ ∑ q : Fin Q, (N (eQ q) (bQ q) ξ - N (eQ q) (aQ q) ξ)}).toReal ≤
      (∑ q : Fin Q, (bQ q - aQ q)) ^ 2 := by
  set Λ : ℝ := ∑ q : Fin Q, (bQ q - aQ q)
  have hΛ_nn : 0 ≤ Λ := Finset.sum_nonneg fun q _ => by linarith [(hab q).2]
  let S0 : Set Ξ := {ξ | ∀ q : Fin Q, N (eQ q) (bQ q) ξ - N (eQ q) (aQ q) ξ = 0}
  let S1 : Fin Q → Set Ξ := fun q0 =>
    {ξ | ∀ q : Fin Q, N (eQ q) (bQ q) ξ - N (eQ q) (aQ q) ξ = if q = q0 then 1 else 0}
  let S2 : Set Ξ := {ξ | 2 ≤ ∑ q : Fin Q, (N (eQ q) (bQ q) ξ - N (eQ q) (aQ q) ξ)}
  have hm_cell : ∀ k : Fin Q → ℕ, MeasurableSet {ξ | ∀ q : Fin Q, N (eQ q) (bQ q) ξ - N (eQ q) (aQ q) ξ = k q} :=
    fun k => by
      have hrew : {ξ | ∀ q : Fin Q, N (eQ q) (bQ q) ξ - N (eQ q) (aQ q) ξ = k q} =
          ⋂ q : Fin Q, {ξ | N (eQ q) (bQ q) ξ - N (eQ q) (aQ q) ξ = k q} := by ext ξ; simp
      rw [hrew]; exact MeasurableSet.iInter fun q =>
        ((hMeas (eQ q) (bQ q)).sub (hMeas (eQ q) (aQ q))) (MeasurableSet.singleton _)
  have hP0 : (ν S0).toReal = Real.exp (-Λ) := by
    have h := hPois Q eQ aQ bQ (fun _ => 0) hab hdisj
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one,
      ← Real.exp_sum, Finset.sum_neg_distrib] at h
    exact h
  have hP1 : ∀ q0 : Fin Q, (ν (S1 q0)).toReal = (bQ q0 - aQ q0) * Real.exp (-Λ) := fun q0 => by
    have h := hPois Q eQ aQ bQ (fun q => if q = q0 then 1 else 0) hab hdisj
    rw [h]
    have hfac : ∀ q : Fin Q,
        Real.exp (-(bQ q - aQ q)) * (bQ q - aQ q) ^ (if q = q0 then 1 else 0) /
          (Nat.factorial (if q = q0 then 1 else 0) : ℝ) =
        Real.exp (-(bQ q - aQ q)) * (if q = q0 then (bQ q - aQ q) else 1) := fun q => by
      split_ifs <;> simp
    simp_rw [hfac]
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib]
    simp only [Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hdisj1 : Set.PairwiseDisjoint (Finset.univ : Finset (Fin Q)) S1 := by
    intro q1 _ q2 _ hne; rw [Function.onFun, Set.disjoint_left]
    intro ξ h1 h2
    have e1 := h1 q1; have e2 := h2 q1
    simp only [↓reduceIte, eq_false hne] at e1 e2; omega
  have hdisj01 : Disjoint S0 (⋃ q0 ∈ (Finset.univ : Finset (Fin Q)), S1 q0) := by
    rw [Set.disjoint_left]; intro ξ h0 h1
    rcases Set.mem_iUnion₂.mp h1 with ⟨q0, _, hq0⟩
    have e0 := h0 q0; have e1 := hq0 q0; simp only [↓reduceIte] at e1; omega
  have hdisj_all : Disjoint (S0 ∪ ⋃ q0 ∈ (Finset.univ : Finset (Fin Q)), S1 q0) S2 := by
    rw [Set.disjoint_left]; intro ξ h01 h2
    change 2 ≤ ∑ q : Fin Q, (N (eQ q) (bQ q) ξ - N (eQ q) (aQ q) ξ) at h2
    rcases h01 with h0 | h1
    · have hsum : (∑ q : Fin Q, (N (eQ q) (bQ q) ξ - N (eQ q) (aQ q) ξ)) = 0 :=
        Finset.sum_eq_zero fun q _ => h0 q
      omega
    · rcases Set.mem_iUnion₂.mp h1 with ⟨q0, _, hq0⟩
      have hsum : (∑ q : Fin Q, (N (eQ q) (bQ q) ξ - N (eQ q) (aQ q) ξ)) = 1 := by
        rw [Finset.sum_congr rfl fun q _ => hq0 q]; simp
      omega
  have hmU1 : MeasurableSet (⋃ q0 ∈ (Finset.univ : Finset (Fin Q)), S1 q0) :=
    MeasurableSet.biUnion (Finset.countable_toSet (Finset.univ : Finset (Fin Q))) fun q0 _ => hm_cell _
  have hmS2 : MeasurableSet S2 := by
    have hm : Measurable (fun ξ => ∑ q : Fin Q, (N (eQ q) (bQ q) ξ - N (eQ q) (aQ q) ξ)) :=
      Finset.measurable_sum _ fun q _ => (hMeas (eQ q) (bQ q)).sub (hMeas (eQ q) (aQ q))
    exact measurableSet_le measurable_const hm
  have hle1 : (ν S0).toReal + (∑ q0 : Fin Q, (ν (S1 q0)).toReal) + (ν S2).toReal ≤ 1 := by
    have hmu : ν ((S0 ∪ ⋃ q0 ∈ (Finset.univ : Finset (Fin Q)), S1 q0) ∪ S2) =
        ν S0 + (∑ q0 : Fin Q, ν (S1 q0)) + ν S2 := by
      rw [measure_union hdisj_all hmS2, measure_union hdisj01 hmU1,
        measure_biUnion_finset hdisj1 fun q0 _ => hm_cell _]
    have hle : ν ((S0 ∪ ⋃ q0 ∈ (Finset.univ : Finset (Fin Q)), S1 q0) ∪ S2) ≤ 1 := by
      rw [← measure_univ (μ := ν)]; exact measure_mono (Set.subset_univ _)
    rw [hmu] at hle
    have htr := ENNReal.toReal_mono ENNReal.one_ne_top hle
    rw [ENNReal.toReal_one, ENNReal.toReal_add
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _⟩)
      (measure_ne_top _ _),
      ENNReal.toReal_add (measure_ne_top _ _) (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _),
      ENNReal.toReal_sum fun _ _ => measure_ne_top _ _] at htr
    exact htr
  rw [hP0, Finset.sum_congr rfl fun q0 _ => hP1 q0, ← Finset.sum_mul] at hle1
  have hS2_le : (ν S2).toReal ≤ 1 - (1 + Λ) * Real.exp (-Λ) := by linarith
  have hexp_ge : 1 - Λ ^ 2 ≤ (1 + Λ) * Real.exp (-Λ) := by
    have h1 := Real.add_one_le_exp (-Λ)
    have h2 : (1 + Λ) * (1 - Λ) = 1 - Λ ^ 2 := by ring
    nlinarith only [h1, h2, hΛ_nn, Real.exp_pos (-Λ)]
  linarith

/-- Two-interval outer-block + one-interval inner-block + disjoint jump-count bound. -/
private lemma rw_three_block_bound {d : ℕ} {Ξ : Type} [MeasurableSpace Ξ]
    (ν : Measure Ξ) [IsProbabilityMeasure ν] (N : RwDir d → ℝ → Ξ → ℕ)
    (hMeas : ∀ e t, Measurable (N e t))
    (hPois : ∀ (n : ℕ) (e : Fin n → RwDir d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i) →
      (∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) →
      (ν {ξ | ∀ i, N (e i) (b i) ξ - N (e i) (a i) ξ = k i}).toReal =
        ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))
    {tA1 tA2 tB1 tB2 tC1 tC2 : ℝ}
    (hA : 0 ≤ tA1 ∧ tA1 ≤ tA2) (hB : tA2 ≤ tB1 ∧ tB1 < tB2) (hC : tB2 ≤ tC1 ∧ tC1 ≤ tC2)
    (htB_ge1 : 1 ≤ tB2 - tB1) (htAC_ge2 : 2 ≤ (tA2 - tA1) + (tC2 - tC1))
    (δ_out δ_mid : Lat d)
    (Q : ℕ) (eQ : Fin Q → RwDir d) (aQ bQ : Fin Q → ℝ) (kQ : Fin Q → ℕ)
    (habQ : ∀ q, 0 ≤ aQ q ∧ aQ q < bQ q)
    (hdisj_Q : ∀ q₁ q₂, q₁ ≠ q₂ → eQ q₁ = eQ q₂ → bQ q₁ ≤ aQ q₂ ∨ bQ q₂ ≤ aQ q₁)
    (hdisj_A : ∀ q, tA2 ≤ aQ q ∨ bQ q ≤ tA1)
    (hdisj_B : ∀ q, tB2 ≤ aQ q ∨ bQ q ≤ tB1)
    (hdisj_C : ∀ q, tC2 ≤ aQ q ∨ bQ q ≤ tC1) :
    (ν {ξ | rwStep N tA1 tA2 ξ + rwStep N tC1 tC2 ξ = δ_out ∧
        rwStep N tB1 tB2 ξ = δ_mid ∧
        (∀ q : Fin Q, N (eQ q) (bQ q) ξ - N (eQ q) (aQ q) ξ = kQ q)}).toReal ≤
      (2 : ℝ) ^ ((d : ℝ) / 2) * ((tA2 - tA1) + (tC2 - tC1)) ^ (-(d : ℝ) / 2) *
        (tB2 - tB1) ^ (-(d : ℝ) / 2) *
        (∏ q : Fin Q, Real.exp (-(bQ q - aQ q)) * (bQ q - aQ q) ^ kQ q / (Nat.factorial (kQ q) : ℝ)) := by
  set P_Q : ℝ := ∏ q : Fin Q, Real.exp (-(bQ q - aQ q)) * (bQ q - aQ q) ^ kQ q / (Nat.factorial (kQ q) : ℝ)
  have hPQ_nn : 0 ≤ P_Q := Finset.prod_nonneg fun q _ => by
    have := (habQ q).2; positivity
  have hB_ker : TothGreen.kernel (tB2 - tB1) δ_mid ≤ (tB2 - tB1) ^ (-(d : ℝ) / 2) :=
    TothGreen.kernel_le htB_ge1 δ_mid
  have hB_nn : 0 ≤ TothGreen.kernel (tB2 - tB1) δ_mid := TothGreen.kernel_nn (by linarith) δ_mid
  have h2s_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((d : ℝ) / 2) := Real.one_le_rpow (by norm_num) (by positivity)
  by_cases hA_eq : tA1 = tA2
  · have hC_gt : tC1 < tC2 := by linarith
    have hrew : {ξ | rwStep N tA1 tA2 ξ + rwStep N tC1 tC2 ξ = δ_out ∧
          rwStep N tB1 tB2 ξ = δ_mid ∧ (∀ q, N (eQ q) (bQ q) ξ - N (eQ q) (aQ q) ξ = kQ q)} =
        {ξ | (∀ r : Fin 2, rwStep N (![tB1, tC1] r) (![tB2, tC2] r) ξ = ![δ_mid, δ_out] r) ∧
          (∀ q, N (eQ q) (bQ q) ξ - N (eQ q) (aQ q) ξ = kQ q)} := by
      ext ξ; subst hA_eq
      have h0 : rwStep N tA1 tA1 ξ = 0 := by funext i; simp [rwStep]
      simp only [Set.mem_ofPred_eq, h0, zero_add, Fin.forall_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      tauto
    rw [hrew, rw_disjoint_steps_and_counts_law ν N hMeas hPois 2 Q ![tB1, tC1] ![tB2, tC2] ![δ_mid, δ_out]
      eQ aQ bQ kQ
      (fun r => by fin_cases r <;> dsimp <;> exact ⟨by linarith, by linarith⟩) habQ
      (fun r₁ r₂ h => by
        fin_cases r₁ <;> fin_cases r₂
        · exact absurd rfl h
        · dsimp; exact Or.inl hC.1
        · dsimp; exact Or.inr hC.1
        · exact absurd rfl h)
      hdisj_Q (fun r q => by fin_cases r; exact hdisj_B q; exact hdisj_C q)]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hC_ker : TothGreen.kernel (tC2 - tC1) δ_out ≤ ((tA2 - tA1) + (tC2 - tC1)) ^ (-(d : ℝ) / 2) := by
      rw [hA_eq, sub_self, zero_add]; exact TothGreen.kernel_le (by linarith) δ_out
    have hC_nn : 0 ≤ TothGreen.kernel (tC2 - tC1) δ_out := TothGreen.kernel_nn (by linarith) δ_out
    calc (TothGreen.kernel (tB2 - tB1) δ_mid * TothGreen.kernel (tC2 - tC1) δ_out) * P_Q
        ≤ ((tB2 - tB1) ^ (-(d : ℝ) / 2) * ((tA2 - tA1) + (tC2 - tC1)) ^ (-(d : ℝ) / 2)) * P_Q :=
          mul_le_mul_of_nonneg_right (mul_le_mul hB_ker hC_ker hC_nn (by positivity)) hPQ_nn
      _ = 1 * (((tA2 - tA1) + (tC2 - tC1)) ^ (-(d : ℝ) / 2) * (tB2 - tB1) ^ (-(d : ℝ) / 2) * P_Q) := by ring
      _ ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * (((tA2 - tA1) + (tC2 - tC1)) ^ (-(d : ℝ) / 2) * (tB2 - tB1) ^ (-(d : ℝ) / 2) * P_Q) :=
          mul_le_mul_of_nonneg_right h2s_ge1 (by positivity)
      _ = _ := by ring
  · by_cases hC_eq : tC1 = tC2
    · have hA_gt : tA1 < tA2 := lt_of_le_of_ne hA.2 hA_eq
      have hrew : {ξ | rwStep N tA1 tA2 ξ + rwStep N tC1 tC2 ξ = δ_out ∧
            rwStep N tB1 tB2 ξ = δ_mid ∧ (∀ q, N (eQ q) (bQ q) ξ - N (eQ q) (aQ q) ξ = kQ q)} =
          {ξ | (∀ r : Fin 2, rwStep N (![tA1, tB1] r) (![tA2, tB2] r) ξ = ![δ_out, δ_mid] r) ∧
            (∀ q, N (eQ q) (bQ q) ξ - N (eQ q) (aQ q) ξ = kQ q)} := by
        ext ξ; subst hC_eq
        have h0 : rwStep N tC1 tC1 ξ = 0 := by funext i; simp [rwStep]
        simp only [Set.mem_ofPred_eq, h0, add_zero, Fin.forall_fin_two,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        tauto
      rw [hrew, rw_disjoint_steps_and_counts_law ν N hMeas hPois 2 Q ![tA1, tB1] ![tA2, tB2] ![δ_out, δ_mid]
        eQ aQ bQ kQ
        (fun r => by fin_cases r <;> dsimp <;> exact ⟨by linarith, by linarith⟩) habQ
        (fun r₁ r₂ h => by
          fin_cases r₁ <;> fin_cases r₂
          · exact absurd rfl h
          · dsimp; exact Or.inl hB.1
          · dsimp; exact Or.inr hB.1
          · exact absurd rfl h)
        hdisj_Q (fun r q => by fin_cases r; exact hdisj_A q; exact hdisj_B q)]
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hA_ker : TothGreen.kernel (tA2 - tA1) δ_out ≤ ((tA2 - tA1) + (tC2 - tC1)) ^ (-(d : ℝ) / 2) := by
        rw [hC_eq, sub_self, add_zero]; exact TothGreen.kernel_le (by linarith) δ_out
      calc (TothGreen.kernel (tA2 - tA1) δ_out * TothGreen.kernel (tB2 - tB1) δ_mid) * P_Q
          ≤ (((tA2 - tA1) + (tC2 - tC1)) ^ (-(d : ℝ) / 2) * (tB2 - tB1) ^ (-(d : ℝ) / 2)) * P_Q :=
            mul_le_mul_of_nonneg_right (mul_le_mul hA_ker hB_ker hB_nn (by positivity)) hPQ_nn
        _ = 1 * (((tA2 - tA1) + (tC2 - tC1)) ^ (-(d : ℝ) / 2) * (tB2 - tB1) ^ (-(d : ℝ) / 2) * P_Q) := by ring
        _ ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * (((tA2 - tA1) + (tC2 - tC1)) ^ (-(d : ℝ) / 2) * (tB2 - tB1) ^ (-(d : ℝ) / 2) * P_Q) :=
            mul_le_mul_of_nonneg_right h2s_ge1 (by positivity)
        _ = _ := by ring
    · have hA_gt : tA1 < tA2 := lt_of_le_of_ne hA.2 hA_eq
      have hC_gt : tC1 < tC2 := lt_of_le_of_ne hC.2 hC_eq
      let E : Lat d → Set Ξ := fun z =>
        {ξ | (∀ r : Fin 3, rwStep N (![tA1, tB1, tC1] r) (![tA2, tB2, tC2] r) ξ = ![z, δ_mid, δ_out - z] r) ∧
          (∀ q, N (eQ q) (bQ q) ξ - N (eQ q) (aQ q) ξ = kQ q)}
      have hU : {ξ | rwStep N tA1 tA2 ξ + rwStep N tC1 tC2 ξ = δ_out ∧
            rwStep N tB1 tB2 ξ = δ_mid ∧ (∀ q, N (eQ q) (bQ q) ξ - N (eQ q) (aQ q) ξ = kQ q)} =
          ⋃ z : Lat d, E z := by
        ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, E]
        constructor
        · rintro ⟨h1, h2, h3⟩
          refine ⟨rwStep N tA1 tA2 ξ, fun r => ?_, h3⟩
          fin_cases r
          · rfl
          · exact h2
          · exact eq_sub_of_add_eq' h1
        · rintro ⟨z, hz, h3⟩
          have e0 : rwStep N tA1 tA2 ξ = z := hz 0
          have e1 : rwStep N tB1 tB2 ξ = δ_mid := hz 1
          have e2 : rwStep N tC1 tC2 ξ = δ_out - z := hz 2
          exact ⟨by rw [e0, e2, add_sub_cancel], e1, h3⟩
      have hdisjE : Pairwise (Function.onFun Disjoint E) := fun z₁ z₂ hne => by
        rw [Function.onFun, Set.disjoint_left]; intro ξ h1 h2
        have e1 : rwStep N tA1 tA2 ξ = z₁ := h1.1 0
        have e2 : rwStep N tA1 tA2 ξ = z₂ := h2.1 0
        exact hne (e1.symm.trans e2)
      have hmE : ∀ z : Lat d, MeasurableSet (E z) := fun z => by
        have hrew : E z =
            (⋂ r : Fin 3, {ξ | rwStep N (![tA1, tB1, tC1] r) (![tA2, tB2, tC2] r) ξ = ![z, δ_mid, δ_out - z] r}) ∩
            (⋂ q : Fin Q, {ξ | N (eQ q) (bQ q) ξ - N (eQ q) (aQ q) ξ = kQ q}) := by ext ξ; simp [E]
        rw [hrew]
        exact (MeasurableSet.iInter fun r => measurableSet_rwStep_eq hMeas _ _ _).inter
          (MeasurableSet.iInter fun q => ((hMeas (eQ q) (bQ q)).sub (hMeas (eQ q) (aQ q))) (MeasurableSet.singleton _))
      have hE_prob : ∀ z : Lat d, (ν (E z)).toReal =
          (TothGreen.kernel (tA2 - tA1) z * TothGreen.kernel (tC2 - tC1) (δ_out - z)) *
            (TothGreen.kernel (tB2 - tB1) δ_mid * P_Q) := fun z => by
        have h := rw_disjoint_steps_and_counts_law ν N hMeas hPois 3 Q ![tA1, tB1, tC1] ![tA2, tB2, tC2]
          ![z, δ_mid, δ_out - z] eQ aQ bQ kQ
          (fun r => by
            fin_cases r <;> dsimp <;> exact ⟨by linarith, by linarith⟩)
          habQ
          (fun r₁ r₂ h => by
            fin_cases r₁ <;> fin_cases r₂ <;> dsimp at h ⊢
            · exact absurd rfl h
            · exact Or.inl hB.1
            · exact Or.inl (by linarith)
            · exact Or.inr hB.1
            · exact absurd rfl h
            · exact Or.inl hC.1
            · exact Or.inr (by linarith)
            · exact Or.inr hC.1
            · exact absurd rfl h)
          hdisj_Q (fun r q => by fin_cases r; exact hdisj_A q; exact hdisj_B q; exact hdisj_C q)
        have hprod : (∏ r : Fin 3, TothGreen.kernel (![tA2, tB2, tC2] r - ![tA1, tB1, tC1] r)
              (![z, δ_mid, δ_out - z] r)) =
            TothGreen.kernel (tA2 - tA1) z * TothGreen.kernel (tB2 - tB1) δ_mid *
              TothGreen.kernel (tC2 - tC1) (δ_out - z) := by
          rw [Fin.prod_univ_three]; rfl
        rw [hprod] at h; rw [h]; ring
      rw [hU, measure_iUnion hdisjE hmE, ENNReal.tsum_toReal_eq (fun z => measure_ne_top ν _)]
      simp_rw [hE_prob]
      rw [tsum_mul_right]
      have hker_sum_le1 : ∀ {u v : ℝ}, 0 ≤ u → u < v →
          Summable (fun w : Lat d => TothGreen.kernel (v - u) w) ∧
          (∑' w : Lat d, TothGreen.kernel (v - u) w) ≤ 1 := fun {u v} hu huv => by
        have heq : ∀ w : Lat d, TothGreen.kernel (v - u) w = (ν {ξ | rwStep N u v ξ = w}).toReal := fun w => by
          have h := rw_disjoint_steps_and_counts_law ν N hMeas hPois 1 0 (fun _ => u) (fun _ => v) (fun _ => w)
            Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 (fun _ => ⟨hu, huv⟩) (fun q => Fin.elim0 q)
            (fun r₁ r₂ h => absurd (Subsingleton.elim r₁ r₂) h) (fun q => Fin.elim0 q) (fun _ q => Fin.elim0 q)
          simpa using h.symm
        have hdisjW : Pairwise (Function.onFun Disjoint fun w : Lat d => {ξ | rwStep N u v ξ = w}) := fun w₁ w₂ hne => by
          rw [Function.onFun, Set.disjoint_left]; intro ξ h1 h2; exact hne (h1.symm.trans h2)
        have hU_univ : (⋃ w : Lat d, {ξ | rwStep N u v ξ = w}) = Set.univ := by ext ξ; simp
        have hsum_enn : (∑' w : Lat d, ν {ξ | rwStep N u v ξ = w}) = 1 := by
          rw [← measure_iUnion hdisjW (fun w => measurableSet_rwStep_eq hMeas u v w), hU_univ, measure_univ]
        have hsum_real : HasSum (fun w : Lat d => (ν {ξ | rwStep N u v ξ = w}).toReal) 1 := by
          have h1 := ENNReal.hasSum_toReal (f := fun w : Lat d => ν {ξ | rwStep N u v ξ = w})
            (by rw [hsum_enn]; exact ENNReal.one_ne_top)
          rw [← ENNReal.tsum_toReal_eq (fun _ => measure_ne_top ν _), hsum_enn, ENNReal.toReal_one] at h1
          exact h1
        have hsum_ker := hsum_real.congr_fun fun w => heq w
        exact ⟨hsum_ker.summable, hsum_ker.tsum_eq.le⟩
      have hconv_le : (∑' z : Lat d, TothGreen.kernel (tA2 - tA1) z * TothGreen.kernel (tC2 - tC1) (δ_out - z)) ≤
          (2 : ℝ) ^ ((d : ℝ) / 2) * ((tA2 - tA1) + (tC2 - tC1)) ^ (-(d : ℝ) / 2) := by
        have hhalf_pow : (((tA2 - tA1) + (tC2 - tC1)) / 2) ^ (-(d : ℝ) / 2) =
            (2 : ℝ) ^ ((d : ℝ) / 2) * ((tA2 - tA1) + (tC2 - tC1)) ^ (-(d : ℝ) / 2) := by
          rw [Real.div_rpow (by linarith) (by norm_num : (0 : ℝ) ≤ 2),
            show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring,
            Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
        by_cases hAC : tC2 - tC1 ≤ tA2 - tA1
        · have htA_ge : ((tA2 - tA1) + (tC2 - tC1)) / 2 ≤ tA2 - tA1 := by linarith
          have htA_ge1 : 1 ≤ tA2 - tA1 := by linarith
          have hboundA : ∀ z : Lat d, TothGreen.kernel (tA2 - tA1) z ≤
              (2 : ℝ) ^ ((d : ℝ) / 2) * ((tA2 - tA1) + (tC2 - tC1)) ^ (-(d : ℝ) / 2) := fun z =>
            (TothGreen.kernel_le htA_ge1 z).trans
              ((Real.rpow_le_rpow_of_nonpos (by linarith) htA_ge (by linarith [Nat.cast_nonneg (α := ℝ) d])).trans_eq hhalf_pow)
          obtain ⟨hsC, hsumC⟩ := hker_sum_le1 (by linarith : 0 ≤ tC1) hC_gt
          let eqSub : Lat d ≃ Lat d := Equiv.subLeft δ_out
          have hsC' : Summable (fun z : Lat d => TothGreen.kernel (tC2 - tC1) (δ_out - z)) :=
            (eqSub.summable_iff (f := fun w => TothGreen.kernel (tC2 - tC1) w)).mpr hsC
          have hsumC' : (∑' z : Lat d, TothGreen.kernel (tC2 - tC1) (δ_out - z)) ≤ 1 := by
            change (∑' z : Lat d, TothGreen.kernel (tC2 - tC1) (eqSub z)) ≤ 1
            rw [eqSub.tsum_eq (f := fun w => TothGreen.kernel (tC2 - tC1) w)]; exact hsumC
          have htsum_le := Summable.tsum_le_tsum
            (fun z => mul_le_mul_of_nonneg_right (hboundA z) (TothGreen.kernel_nn (by linarith) _))
            (Summable.of_nonneg_of_le (fun z => mul_nonneg (TothGreen.kernel_nn (by linarith) _) (TothGreen.kernel_nn (by linarith) _))
              (fun z => mul_le_mul_of_nonneg_right (hboundA z) (TothGreen.kernel_nn (by linarith) _))
              (hsC'.mul_left _))
            (hsC'.mul_left _)
          rw [tsum_mul_left] at htsum_le
          exact htsum_le.trans (mul_le_of_le_one_right (by positivity) hsumC')
        · have htC_ge : ((tA2 - tA1) + (tC2 - tC1)) / 2 ≤ tC2 - tC1 := by linarith
          have htC_ge1 : 1 ≤ tC2 - tC1 := by linarith
          have hboundC : ∀ z : Lat d, TothGreen.kernel (tC2 - tC1) (δ_out - z) ≤
              (2 : ℝ) ^ ((d : ℝ) / 2) * ((tA2 - tA1) + (tC2 - tC1)) ^ (-(d : ℝ) / 2) := fun z =>
            (TothGreen.kernel_le htC_ge1 _).trans
              ((Real.rpow_le_rpow_of_nonpos (by linarith) htC_ge (by linarith [Nat.cast_nonneg (α := ℝ) d])).trans_eq hhalf_pow)
          obtain ⟨hsA, hsumA⟩ := hker_sum_le1 hA.1 hA_gt
          have htsum_le := Summable.tsum_le_tsum
            (fun z => mul_le_mul_of_nonneg_left (hboundC z) (TothGreen.kernel_nn (by linarith) _))
            (Summable.of_nonneg_of_le (fun z => mul_nonneg (TothGreen.kernel_nn (by linarith) _) (TothGreen.kernel_nn (by linarith) _))
              (fun z => mul_le_mul_of_nonneg_left (hboundC z) (TothGreen.kernel_nn (by linarith) _))
              (hsA.mul_right _))
            (hsA.mul_right _)
          rw [tsum_mul_right] at htsum_le
          exact htsum_le.trans (mul_le_of_le_one_left (by positivity) hsumA)
      have hconv_nn : 0 ≤ ∑' z : Lat d, TothGreen.kernel (tA2 - tA1) z * TothGreen.kernel (tC2 - tC1) (δ_out - z) :=
        tsum_nonneg fun z => mul_nonneg (TothGreen.kernel_nn (by linarith) _) (TothGreen.kernel_nn (by linarith) _)
      calc _ ≤ ((2 : ℝ) ^ ((d : ℝ) / 2) * ((tA2 - tA1) + (tC2 - tC1)) ^ (-(d : ℝ) / 2)) *
              ((tB2 - tB1) ^ (-(d : ℝ) / 2) * P_Q) :=
            mul_le_mul hconv_le (mul_le_mul_of_nonneg_right hB_ker hPQ_nn) (mul_nonneg hB_nn hPQ_nn) (by positivity)
        _ = _ := by ring

private lemma rw_pair_AtZero_le {d : ℕ} {Ξ : Type} [MeasurableSpace Ξ]
    (ν : Measure Ξ) [IsProbabilityMeasure ν] (N : RwDir d → ℝ → Ξ → ℕ)
    (hMeas : ∀ e t, Measurable (N e t))
    (hZero : ∀ e ξ, N e 0 ξ = 0)
    (hMono : ∀ e ξ, Monotone (fun t => N e t ξ))
    (hPois : ∀ (n : ℕ) (e : Fin n → RwDir d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i) →
      (∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) →
      (ν {ξ | ∀ i, N (e i) (b i) ξ - N (e i) (a i) ξ = k i}).toReal =
        ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))
    (x y : Lat d) {β : ℝ} (hβ : 4 ≤ β) {j a b : ℕ} (hab : a < b) (hbj : b < j) :
    let s : ℝ := (d : ℝ) / 2
    let ℓ : ℕ := b - a
    (ν {ξ | rwPos N x ξ ((j : ℝ) * β) = y ∧
      l1Dist (rwPos N x ξ ((a : ℝ) * β)) (rwPos N x ξ ((b : ℝ) * β)) ≤ 1}).toReal ≤
      (5 : ℝ) ^ d * (2 : ℝ) ^ s * β ^ (1 - 2 * s) * (ℓ : ℝ) ^ (-s) * ((j - ℓ : ℕ) : ℝ) ^ (-s) := by
  intro s ℓ
  have hβ_pos : 0 < β := by linarith
  have hℓ_r : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (show 1 ≤ ℓ by dsimp only [ℓ]; omega)
  have hjℓ_r : (1 : ℝ) ≤ ((j - ℓ : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ j - ℓ by dsimp only [ℓ]; omega)
  have hB_eq : (b : ℝ) * β - (a : ℝ) * β = (ℓ : ℝ) * β := by
    have hsub : (b : ℝ) - (a : ℝ) = (ℓ : ℝ) := by dsimp only [ℓ]; exact_mod_cast (Nat.cast_sub hab.le).symm
    rw [← sub_mul, hsub]
  have hAC_eq : ((a : ℝ) * β - 0) + ((j : ℝ) * β - (b : ℝ) * β) = ((j - ℓ : ℕ) : ℝ) * β := by
    have : (j - ℓ : ℕ) + b = j + a := by dsimp only [ℓ]; omega
    have hcast : ((j - ℓ : ℕ) : ℝ) + (b : ℝ) = (j : ℝ) + (a : ℝ) := by exact_mod_cast this
    nlinarith only [hcast, hβ_pos]
  set Box2 : Finset (Lat d) :=
    (Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(2 : ℤ)) (2 : ℤ))).filter (fun z => l1Dist z 0 ≤ 2)
  have hBox2_card : (Box2.card : ℝ) ≤ (5 : ℝ) ^ d := by exact_mod_cast card_l1Ball_le d 2
  have hsub : {ξ | rwPos N x ξ ((j : ℝ) * β) = y ∧
        l1Dist (rwPos N x ξ ((a : ℝ) * β)) (rwPos N x ξ ((b : ℝ) * β)) ≤ 1} ⊆
      ⋃ δ ∈ Box2,
        {ξ | rwStep N 0 ((a : ℝ) * β) ξ + rwStep N ((b : ℝ) * β) ((j : ℝ) * β) ξ = (y - x) - δ ∧
          rwStep N ((a : ℝ) * β) ((b : ℝ) * β) ξ = δ} := by
    intro ξ ⟨hy, hdist⟩
    set δ := rwStep N ((a : ℝ) * β) ((b : ℝ) * β) ξ
    have hδ_eq : δ = rwPos N x ξ ((b : ℝ) * β) - rwPos N x ξ ((a : ℝ) * β) :=
      (rwPos_sub_eq_rwStep hMono x ξ (mul_le_mul_of_nonneg_right (by exact_mod_cast hab.le) hβ_pos.le)).symm
    have hd1 : l1Dist δ 0 = l1Dist (rwPos N x ξ ((a : ℝ) * β)) (rwPos N x ξ ((b : ℝ) * β)) := by
      rw [l1Dist_symm, hδ_eq]; unfold l1Dist; refine Finset.sum_congr rfl fun i _ => by simp
    have hδ_le2 : l1Dist δ 0 ≤ 2 := by rw [hd1]; omega
    have hδ_mem : δ ∈ Box2 := Finset.mem_filter.mpr ⟨mem_l1Box_of_l1Dist_le hδ_le2, hδ_le2⟩
    refine Set.mem_iUnion₂.mpr ⟨δ, hδ_mem, ?_, rfl⟩
    have hA := rwPos_sub_eq_rwStep hMono x ξ (by positivity : (0 : ℝ) ≤ (a : ℝ) * β)
    rw [rwPos_zero hZero x ξ] at hA
    have hbj_r : (b : ℝ) ≤ (j : ℝ) := by exact_mod_cast hbj.le
    have hC := rwPos_sub_eq_rwStep hMono x ξ (mul_le_mul_of_nonneg_right hbj_r hβ_pos.le)
    rw [hy] at hC
    funext i
    have eA := congr_fun hA i; have eC := congr_fun hC i; have eδ := congr_fun hδ_eq i
    simp only [Pi.add_apply, Pi.sub_apply] at eA eC eδ ⊢; linarith
  have heach : ∀ δ ∈ Box2,
      (ν {ξ | rwStep N 0 ((a : ℝ) * β) ξ + rwStep N ((b : ℝ) * β) ((j : ℝ) * β) ξ = (y - x) - δ ∧
        rwStep N ((a : ℝ) * β) ((b : ℝ) * β) ξ = δ}).toReal ≤
      (2 : ℝ) ^ s * β ^ (1 - 2 * s) * (ℓ : ℝ) ^ (-s) * ((j - ℓ : ℕ) : ℝ) ^ (-s) := fun δ _ => by
    have hbj_r : (b : ℝ) ≤ (j : ℝ) := by exact_mod_cast hbj.le
    have h3 := rw_three_block_bound ν N hMeas hPois
      (tA1 := 0) (tA2 := (a : ℝ) * β) (tB1 := (a : ℝ) * β) (tB2 := (b : ℝ) * β)
      (tC1 := (b : ℝ) * β) (tC2 := (j : ℝ) * β)
      ⟨le_rfl, by positivity⟩ ⟨le_rfl, mul_lt_mul_of_pos_right (by exact_mod_cast hab) hβ_pos⟩
      ⟨le_rfl, mul_le_mul_of_nonneg_right hbj_r hβ_pos.le⟩
      (by rw [hB_eq]; nlinarith only [hℓ_r, hβ])
      (by rw [hAC_eq]; nlinarith only [hjℓ_r, hβ])
      ((y - x) - δ) δ 0 Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0
      (fun q => Fin.elim0 q) (fun q => Fin.elim0 q) (fun q => Fin.elim0 q) (fun q => Fin.elim0 q) (fun q => Fin.elim0 q)
    simp only [Fin.forall_fin_zero, and_true, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
      show -(d : ℝ) / 2 = -s by dsimp only [s]; ring] at h3
    rw [hB_eq, hAC_eq, Real.mul_rpow (by positivity) hβ_pos.le, Real.mul_rpow (by positivity) hβ_pos.le] at h3
    have hβ2 : β ^ (-s) * β ^ (-s) ≤ β ^ (1 - 2 * s) := by
      rw [← Real.rpow_add hβ_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hre : (2 : ℝ) ^ ((d : ℝ) / 2) * (((j - ℓ : ℕ) : ℝ) ^ (-s) * β ^ (-s)) * ((ℓ : ℝ) ^ (-s) * β ^ (-s)) =
        (2 : ℝ) ^ s * (β ^ (-s) * β ^ (-s)) * (ℓ : ℝ) ^ (-s) * ((j - ℓ : ℕ) : ℝ) ^ (-s) := by dsimp only [s]; ring
    rw [hre] at h3
    exact h3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hβ2 (by positivity)) (by positivity)) (by positivity))
  have hmu : (ν {ξ | rwPos N x ξ ((j : ℝ) * β) = y ∧
        l1Dist (rwPos N x ξ ((a : ℝ) * β)) (rwPos N x ξ ((b : ℝ) * β)) ≤ 1}).toReal ≤
      ∑ δ ∈ Box2,
        (ν {ξ | rwStep N 0 ((a : ℝ) * β) ξ + rwStep N ((b : ℝ) * β) ((j : ℝ) * β) ξ = (y - x) - δ ∧
          rwStep N ((a : ℝ) * β) ((b : ℝ) * β) ξ = δ}).toReal := by
    have h1 := (measure_mono hsub).trans (measure_biUnion_finset_le (μ := ν) Box2 _)
    have h2 := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top ν _) h1
    rwa [ENNReal.toReal_sum fun _ _ => measure_ne_top ν _] at h2
  calc _ ≤ ∑ _δ ∈ Box2, (2 : ℝ) ^ s * β ^ (1 - 2 * s) * (ℓ : ℝ) ^ (-s) * ((j - ℓ : ℕ) : ℝ) ^ (-s) :=
        hmu.trans (Finset.sum_le_sum heach)
    _ = (Box2.card : ℝ) * ((2 : ℝ) ^ s * β ^ (1 - 2 * s) * (ℓ : ℝ) ^ (-s) * ((j - ℓ : ℕ) : ℝ) ^ (-s)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (5 : ℝ) ^ d * ((2 : ℝ) ^ s * β ^ (1 - 2 * s) * (ℓ : ℝ) ^ (-s) * ((j - ℓ : ℕ) : ℝ) ^ (-s)) :=
        mul_le_mul_of_nonneg_right hBox2_card (by positivity)
    _ = _ := by ring

private lemma rw_pair_BadSlice_le {d : ℕ} {Ξ : Type} [MeasurableSpace Ξ]
    (ν : Measure Ξ) [IsProbabilityMeasure ν] (N : RwDir d → ℝ → Ξ → ℕ)
    (hMeas : ∀ e t, Measurable (N e t))
    (hPois : ∀ (n : ℕ) (e : Fin n → RwDir d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i) →
      (∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) →
      (ν {ξ | ∀ i, N (e i) (b i) ξ - N (e i) (a i) ξ = k i}).toReal =
        ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))
    {β Δ tL tR : ℝ} (hβ : 0 < β) {a b : ℕ} (hab : a < b)
    (hL0 : 0 ≤ tL) (hLR : tL < tR) (hRβ : tR ≤ β) (hlen : tR - tL ≤ 2 * Δ) :
    (ν {ξ | 2 ≤ ∑ e : RwDir d, ((N e ((a : ℝ) * β + tR) ξ - N e ((a : ℝ) * β + tL) ξ) +
      (N e ((b : ℝ) * β + tR) ξ - N e ((b : ℝ) * β + tL) ξ))}).toReal ≤
      64 * (d : ℝ) ^ 2 * Δ ^ 2 := by
  let Q := Fintype.card (RwDir d × Bool)
  let eqQ : Fin Q ≃ RwDir d × Bool := (Fintype.equivFin (RwDir d × Bool)).symm
  let eQ : Fin Q → RwDir d := fun q => (eqQ q).1
  let aQ : Fin Q → ℝ := fun q => (if (eqQ q).2 then (b : ℝ) * β else (a : ℝ) * β) + tL
  let bQ : Fin Q → ℝ := fun q => (if (eqQ q).2 then (b : ℝ) * β else (a : ℝ) * β) + tR
  have hrew : {ξ | 2 ≤ ∑ e : RwDir d, ((N e ((a : ℝ) * β + tR) ξ - N e ((a : ℝ) * β + tL) ξ) +
        (N e ((b : ℝ) * β + tR) ξ - N e ((b : ℝ) * β + tL) ξ))} =
      {ξ | 2 ≤ ∑ q : Fin Q, (N (eQ q) (bQ q) ξ - N (eQ q) (aQ q) ξ)} := by
    ext ξ; simp only [Set.mem_ofPred_eq]
    have hsum : (∑ q : Fin Q, (N (eQ q) (bQ q) ξ - N (eQ q) (aQ q) ξ)) =
        ∑ e : RwDir d, ((N e ((a : ℝ) * β + tR) ξ - N e ((a : ℝ) * β + tL) ξ) +
          (N e ((b : ℝ) * β + tR) ξ - N e ((b : ℝ) * β + tL) ξ)) := by
      rw [Fintype.sum_equiv eqQ _ (fun p : RwDir d × Bool =>
        N p.1 ((if p.2 then (b : ℝ) * β else (a : ℝ) * β) + tR) ξ -
        N p.1 ((if p.2 then (b : ℝ) * β else (a : ℝ) * β) + tL) ξ) (fun _ => rfl),
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun e _ => by simp [add_comm]
    rw [hsum]
  rw [hrew]
  have hab_gap : (a : ℝ) * β + β ≤ (b : ℝ) * β := by
    have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hab
    nlinarith only [this, hβ]
  have hbd := poisson_sum_ge_two_le ν N hMeas hPois Q eQ aQ bQ
    (fun q => by dsimp only [aQ, bQ]; split_ifs <;> exact ⟨by positivity, by linarith⟩)
    (fun q₁ q₂ hne heq => by
      have hne' : eqQ q₁ ≠ eqQ q₂ := fun h => hne (eqQ.injective h)
      have h2ne : (eqQ q₁).2 ≠ (eqQ q₂).2 := fun h => hne' (Prod.ext heq h)
      dsimp only [aQ, bQ]
      cases h1 : (eqQ q₁).2 <;> cases h2 : (eqQ q₂).2 <;> simp [h1, h2] at h2ne ⊢
      · left; linarith
      · right; linarith)
  have hsum_len : (∑ q : Fin Q, (bQ q - aQ q)) ≤ 8 * (d : ℝ) * Δ := by
    have heach : ∀ q : Fin Q, bQ q - aQ q ≤ 2 * Δ := fun q => by
      dsimp only [aQ, bQ]; split_ifs <;> linarith
    have hcardQ : (Q : ℝ) = 4 * (d : ℝ) := by
      dsimp only [Q, RwDir]; simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring
    calc _ ≤ ∑ _q : Fin Q, (2 * Δ) := Finset.sum_le_sum fun q _ => heach q
      _ = (Q : ℝ) * (2 * Δ) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = 8 * (d : ℝ) * Δ := by rw [hcardQ]; ring
  have hsum_nn : 0 ≤ ∑ q : Fin Q, (bQ q - aQ q) := Finset.sum_nonneg fun q _ => by
    dsimp only [aQ, bQ]; split_ifs <;> linarith
  exact hbd.trans ((pow_le_pow_left₀ hsum_nn hsum_len 2).trans_eq (by ring))

private lemma rw_pair_Jmp_le {d : ℕ} {Ξ : Type} [MeasurableSpace Ξ]
    (ν : Measure Ξ) [IsProbabilityMeasure ν] (N : RwDir d → ℝ → Ξ → ℕ)
    (hMeas : ∀ e t, Measurable (N e t))
    (hPois : ∀ (n : ℕ) (e : Fin n → RwDir d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i) →
      (∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) →
      (ν {ξ | ∀ i, N (e i) (b i) ξ - N (e i) (a i) ξ = k i}).toReal =
        ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))
    (x y : Lat d) {β Δ tL tR : ℝ} (hβ : 4 ≤ β) (h2Δ : 2 * Δ ≤ β / 4)
    {j a b : ℕ} (hab : a < b) (hbj : b < j)
    (hL0 : 0 ≤ tL) (hLR : tL < tR) (hRβ : tR ≤ β) (hlen : tR - tL ≤ 2 * Δ)
    (δ : Lat d) (which : Bool) (e0 : RwDir d) :
    let s : ℝ := (d : ℝ) / 2
    let ℓ : ℕ := b - a
    (ν {ξ | rwStep N 0 ((a : ℝ) * β + tL) ξ + rwStep N ((b : ℝ) * β + tR) ((j : ℝ) * β) ξ =
          (y - x) - δ - (if which then rwDirVec e0 else 0) ∧
        rwStep N ((a : ℝ) * β + tR) ((b : ℝ) * β + tL) ξ = δ - (if which then 0 else rwDirVec e0) ∧
        (∀ p : RwDir d × Bool,
          N p.1 ((if p.2 then (b : ℝ) * β else (a : ℝ) * β) + tR) ξ -
          N p.1 ((if p.2 then (b : ℝ) * β else (a : ℝ) * β) + tL) ξ =
          if p = (e0, which) then 1 else 0)}).toReal ≤
      (2 : ℝ) ^ s * (4 / 3 : ℝ) ^ (2 * s) * (2 * Δ) * β ^ (-2 * s) * (ℓ : ℝ) ^ (-s) * ((j - ℓ : ℕ) : ℝ) ^ (-s) := by
  intro s ℓ
  have hβ_pos : 0 < β := by linarith
  have hℓ_r : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (show 1 ≤ ℓ by dsimp only [ℓ]; omega)
  have hjℓ_r : (1 : ℝ) ≤ ((j - ℓ : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ j - ℓ by dsimp only [ℓ]; omega)
  let Q := Fintype.card (RwDir d × Bool)
  let eqQ : Fin Q ≃ RwDir d × Bool := (Fintype.equivFin (RwDir d × Bool)).symm
  let eQ : Fin Q → RwDir d := fun q => (eqQ q).1
  let aQ : Fin Q → ℝ := fun q => (if (eqQ q).2 then (b : ℝ) * β else (a : ℝ) * β) + tL
  let bQ : Fin Q → ℝ := fun q => (if (eqQ q).2 then (b : ℝ) * β else (a : ℝ) * β) + tR
  let kQ : Fin Q → ℕ := fun q => if eqQ q = (e0, which) then 1 else 0
  have hrew : {ξ | rwStep N 0 ((a : ℝ) * β + tL) ξ + rwStep N ((b : ℝ) * β + tR) ((j : ℝ) * β) ξ =
          (y - x) - δ - (if which then rwDirVec e0 else 0) ∧
        rwStep N ((a : ℝ) * β + tR) ((b : ℝ) * β + tL) ξ = δ - (if which then 0 else rwDirVec e0) ∧
        (∀ p : RwDir d × Bool,
          N p.1 ((if p.2 then (b : ℝ) * β else (a : ℝ) * β) + tR) ξ -
          N p.1 ((if p.2 then (b : ℝ) * β else (a : ℝ) * β) + tL) ξ =
          if p = (e0, which) then 1 else 0)} =
      {ξ | rwStep N 0 ((a : ℝ) * β + tL) ξ + rwStep N ((b : ℝ) * β + tR) ((j : ℝ) * β) ξ =
          (y - x) - δ - (if which then rwDirVec e0 else 0) ∧
        rwStep N ((a : ℝ) * β + tR) ((b : ℝ) * β + tL) ξ = δ - (if which then 0 else rwDirVec e0) ∧
        (∀ q : Fin Q, N (eQ q) (bQ q) ξ - N (eQ q) (aQ q) ξ = kQ q)} := by
    ext ξ; simp only [Set.mem_ofPred_eq]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    exact ⟨fun h q => h (eqQ q), fun h p => by simpa [eQ, aQ, bQ, kQ] using h (eqQ.symm p)⟩
  rw [hrew]
  have hB_eq : (b : ℝ) * β - (a : ℝ) * β = (ℓ : ℝ) * β := by
    have hsub : (b : ℝ) - (a : ℝ) = (ℓ : ℝ) := by dsimp only [ℓ]; exact_mod_cast (Nat.cast_sub hab.le).symm
    rw [← sub_mul, hsub]
  have hAC_eq : (a : ℝ) * β + ((j : ℝ) * β - (b : ℝ) * β) = ((j - ℓ : ℕ) : ℝ) * β := by
    have : (j - ℓ : ℕ) + b = j + a := by dsimp only [ℓ]; omega
    have hcast : ((j - ℓ : ℕ) : ℝ) + (b : ℝ) = (j : ℝ) + (a : ℝ) := by exact_mod_cast this
    nlinarith only [hcast, hβ_pos]
  have hB_len : (3 / 4 : ℝ) * ((ℓ : ℝ) * β) ≤ ((b : ℝ) * β + tL) - ((a : ℝ) * β + tR) := by
    nlinarith only [hB_eq, hlen, h2Δ, hℓ_r, hβ]
  have hAC_len : (3 / 4 : ℝ) * (((j - ℓ : ℕ) : ℝ) * β) ≤
      (((a : ℝ) * β + tL) - 0) + ((j : ℝ) * β - ((b : ℝ) * β + tR)) := by
    nlinarith only [hAC_eq, hlen, h2Δ, hjℓ_r, hβ]
  have hab_gap : (a : ℝ) * β + β ≤ (b : ℝ) * β := by
    have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hab
    nlinarith only [this, hβ_pos]
  have hbj_gap : (b : ℝ) * β + β ≤ (j : ℝ) * β := by
    have : (b : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hbj
    nlinarith only [this, hβ_pos]
  have h3 := rw_three_block_bound ν N hMeas hPois
    (tA1 := 0) (tA2 := (a : ℝ) * β + tL)
    (tB1 := (a : ℝ) * β + tR) (tB2 := (b : ℝ) * β + tL)
    (tC1 := (b : ℝ) * β + tR) (tC2 := (j : ℝ) * β)
    ⟨le_rfl, by positivity⟩ ⟨by linarith, by nlinarith only [hB_len, hℓ_r, hβ]⟩ ⟨by linarith, by linarith⟩
    (by nlinarith only [hB_len, hℓ_r, hβ]) (by nlinarith only [hAC_len, hjℓ_r, hβ])
    ((y - x) - δ - (if which then rwDirVec e0 else 0)) (δ - (if which then 0 else rwDirVec e0))
    Q eQ aQ bQ kQ
    (fun q => by dsimp only [aQ, bQ]; split_ifs <;> exact ⟨by positivity, by linarith⟩)
    (fun q₁ q₂ hne heq => by
      have hne' : eqQ q₁ ≠ eqQ q₂ := fun h => hne (eqQ.injective h)
      have h2ne : (eqQ q₁).2 ≠ (eqQ q₂).2 := fun h => hne' (Prod.ext heq h)
      dsimp only [aQ, bQ]
      cases h1 : (eqQ q₁).2 <;> cases h2 : (eqQ q₂).2 <;> simp [h1, h2] at h2ne ⊢
      · left; linarith
      · right; linarith)
    (fun q => by dsimp only [aQ, bQ]; split_ifs <;> (left; linarith))
    (fun q => by dsimp only [aQ, bQ]; split_ifs; left; linarith; right; linarith)
    (fun q => by dsimp only [aQ, bQ]; split_ifs <;> (right; linarith))
  have hPQ_le : (∏ q : Fin Q, Real.exp (-(bQ q - aQ q)) * (bQ q - aQ q) ^ kQ q / (Nat.factorial (kQ q) : ℝ)) ≤
      2 * Δ := by
    set q0 := eqQ.symm (e0, which)
    have hfac_le : ∀ q : Fin Q,
        Real.exp (-(bQ q - aQ q)) * (bQ q - aQ q) ^ kQ q / (Nat.factorial (kQ q) : ℝ) ≤
          if q = q0 then 2 * Δ else 1 := fun q => by
      have hlen_q : bQ q - aQ q = tR - tL := by dsimp only [aQ, bQ]; split_ifs <;> ring
      have hexp_le1 : Real.exp (-(bQ q - aQ q)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      by_cases hq : q = q0
      · have hk1 : kQ q = 1 := by
          dsimp only [kQ, q0]; rw [hq, Equiv.apply_symm_apply]; simp
        rw [hk1, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
        simp only [eq_true hq, ite_true]
        nlinarith only [hexp_le1, hlen_q, hlen, hLR, Real.exp_pos (-(bQ q - aQ q))]
      · have hk0 : kQ q = 0 := by
          dsimp only [kQ, q0]
          have hne : eqQ q ≠ (e0, which) := fun h => hq (eqQ.injective (by rw [h, Equiv.apply_symm_apply]))
          simp [hne]
        rw [hk0, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
        simp only [eq_false hq, ite_false]
        exact hexp_le1
    have h0_fac : ∀ q : Fin Q,
        0 ≤ Real.exp (-(bQ q - aQ q)) * (bQ q - aQ q) ^ kQ q / (Nat.factorial (kQ q) : ℝ) := fun q => by
      have hlt : aQ q < bQ q := by dsimp only [aQ, bQ]; split_ifs <;> linarith
      have hsub : 0 ≤ bQ q - aQ q := by linarith
      positivity
    have hprod : (∏ q : Fin Q, Real.exp (-(bQ q - aQ q)) * (bQ q - aQ q) ^ kQ q / (Nat.factorial (kQ q) : ℝ)) ≤
        ∏ q : Fin Q, (if q = q0 then 2 * Δ else 1) := by
      have hgen : ∀ S : Finset (Fin Q),
          (∏ q ∈ S, Real.exp (-(bQ q - aQ q)) * (bQ q - aQ q) ^ kQ q / (Nat.factorial (kQ q) : ℝ)) ≤
            ∏ q ∈ S, (if q = q0 then 2 * Δ else 1) := fun S => by
        refine Finset.induction_on S (by simp) fun a S ha ih => ?_
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hfac_le a) ih (Finset.prod_nonneg fun q _ => h0_fac q) (by split_ifs <;> linarith)
      exact hgen Finset.univ
    simpa [Finset.prod_ite_eq', Finset.mem_univ] using hprod
  have hs_neg_le : -s ≤ 0 := by dsimp only [s]; linarith [Nat.cast_nonneg (α := ℝ) d]
  have hpowB : (((b : ℝ) * β + tL) - ((a : ℝ) * β + tR)) ^ (-s) ≤
      (4 / 3 : ℝ) ^ s * ((ℓ : ℝ) * β) ^ (-s) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < (3 / 4 : ℝ) * ((ℓ : ℝ) * β)) hB_len hs_neg_le
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3 / 4) (by positivity),
      show (3 / 4 : ℝ) ^ (-s) = (4 / 3 : ℝ) ^ s by
        rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num)]; norm_num] at h1
    exact h1
  have hpowAC : ((((a : ℝ) * β + tL) - 0) + ((j : ℝ) * β - ((b : ℝ) * β + tR))) ^ (-s) ≤
      (4 / 3 : ℝ) ^ s * (((j - ℓ : ℕ) : ℝ) * β) ^ (-s) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < (3 / 4 : ℝ) * (((j - ℓ : ℕ) : ℝ) * β)) hAC_len hs_neg_le
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3 / 4) (by positivity),
      show (3 / 4 : ℝ) ^ (-s) = (4 / 3 : ℝ) ^ s by
        rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num)]; norm_num] at h1
    exact h1
  have hpow_comb : (4 / 3 : ℝ) ^ s * (4 / 3 : ℝ) ^ s = (4 / 3 : ℝ) ^ (2 * s) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  have hβ_comb : β ^ (-s) * β ^ (-s) = β ^ (-2 * s) := by
    rw [← Real.rpow_add hβ_pos]; congr 1; ring
  simp only [show -(d : ℝ) / 2 = -s by dsimp only [s]; ring] at h3
  have hB_nn : 0 ≤ (((b : ℝ) * β + tL) - ((a : ℝ) * β + tR)) ^ (-s) :=
    Real.rpow_nonneg (by nlinarith only [hB_len, hℓ_r, hβ]) _
  refine h3.trans ?_
  have h1 := mul_le_mul hpowAC hpowB hB_nn (by positivity)
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ s)
  have h3' := mul_le_mul h2 hPQ_le (Finset.prod_nonneg fun q _ => by
    have : aQ q < bQ q := by dsimp only [aQ, bQ]; split_ifs <;> linarith
    have : 0 ≤ bQ q - aQ q := by linarith
    positivity) (by positivity)
  have h2eq : (2 : ℝ) ^ ((d : ℝ) / 2) = (2 : ℝ) ^ s := rfl
  rw [h2eq, mul_assoc ((2 : ℝ) ^ s)]
  refine h3'.trans_eq ?_
  rw [Real.mul_rpow (by positivity) hβ_pos.le, Real.mul_rpow (by positivity) hβ_pos.le]
  have hre : (2 : ℝ) ^ s * ((4 / 3 : ℝ) ^ s * (((j - ℓ : ℕ) : ℝ) ^ (-s) * β ^ (-s)) *
        ((4 / 3 : ℝ) ^ s * ((ℓ : ℝ) ^ (-s) * β ^ (-s)))) * (2 * Δ) =
      (2 : ℝ) ^ s * ((4 / 3 : ℝ) ^ s * (4 / 3 : ℝ) ^ s) * (2 * Δ) * (β ^ (-s) * β ^ (-s)) *
        (ℓ : ℝ) ^ (-s) * ((j - ℓ : ℕ) : ℝ) ^ (-s) := by ring
  rw [hre, hpow_comb, hβ_comb]

/-- Pairwise strand collision bound for fixed `0 ≤ a < b < j` (`ℓ = b - a`). -/
private lemma rw_pair_strand_collision_le {d : ℕ} {Ξ : Type} [MeasurableSpace Ξ]
    (ν : Measure Ξ) [IsProbabilityMeasure ν] (N : RwDir d → ℝ → Ξ → ℕ)
    (hMeas : ∀ e t, Measurable (N e t))
    (hZero : ∀ e ξ, N e 0 ξ = 0)
    (hMono : ∀ e ξ, Monotone (fun t => N e t ξ))
    (hPois : ∀ (n : ℕ) (e : Fin n → RwDir d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i) →
      (∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) →
      (ν {ξ | ∀ i, N (e i) (b i) ξ - N (e i) (a i) ξ = k i}).toReal =
        ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))
    (x y : Lat d) {β : ℝ} (hβ : 4 ≤ β) {j a b : ℕ} (hab : a < b) (hbj : b < j) :
    let s : ℝ := (d : ℝ) / 2
    let ℓ : ℕ := b - a
    (ν {ξ | rwPos N x ξ ((j : ℝ) * β) = y ∧
      ∃ u : ℚ, 0 ≤ (u : ℝ) ∧ (u : ℝ) ≤ β ∧
        l1Dist (rwPos N x ξ ((a : ℝ) * β + (u : ℝ))) (rwPos N x ξ ((b : ℝ) * β + (u : ℝ))) ≤ 1}).toReal ≤
      ((5 : ℝ) ^ d * (2 : ℝ) ^ s * (1 + 8 * (d : ℝ) * (4 / 3 : ℝ) ^ (2 * s))) *
        β ^ (1 - 2 * s) * (ℓ : ℝ) ^ (-s) * ((j - ℓ : ℕ) : ℝ) ^ (-s) := by
  intro s ℓ
  have hβ_pos : 0 < β := by linarith
  set Box2 : Finset (Lat d) :=
    (Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(2 : ℤ)) (2 : ℤ))).filter (fun z => l1Dist z 0 ≤ 2)
  have hBox2_card : (Box2.card : ℝ) ≤ (5 : ℝ) ^ d := by exact_mod_cast card_l1Ball_le d 2
  set E_col : Set Ξ := {ξ | rwPos N x ξ ((j : ℝ) * β) = y ∧
    ∃ u : ℚ, 0 ≤ (u : ℝ) ∧ (u : ℝ) ≤ β ∧
      l1Dist (rwPos N x ξ ((a : ℝ) * β + (u : ℝ))) (rwPos N x ξ ((b : ℝ) * β + (u : ℝ))) ≤ 1}
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set M_err : ℝ := 64 * (d : ℝ) ^ 2 * β ^ 2
  obtain ⟨K_eps, hKeps⟩ := exists_nat_gt (M_err / ε)
  set K : ℕ := max 8 K_eps
  have hK8 : 8 ≤ K := le_max_left _ _
  have hK_rpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  set Δ : ℝ := β / (K : ℝ)
  have hΔ_pos : 0 < Δ := div_pos hβ_pos hK_rpos
  have h2Δ_le : 2 * Δ ≤ β / 4 := by
    dsimp only [Δ]; rw [mul_div_assoc', div_le_div_iff₀ hK_rpos (by norm_num)]
    have hK8r : (8 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK8
    nlinarith only [hK8r, hβ_pos]
  have hErr_le : M_err / (K : ℝ) ≤ ε := by
    rw [div_le_iff₀ hK_rpos]
    have h1 : M_err < ε * (K_eps : ℝ) := by have := (div_lt_iff₀ hε).mp hKeps; linarith
    have h2 : (K_eps : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_right 8 K_eps
    nlinarith only [h1, h2, hε]
  let AtZero : Set Ξ := {ξ | rwPos N x ξ ((j : ℝ) * β) = y ∧
    l1Dist (rwPos N x ξ ((a : ℝ) * β)) (rwPos N x ξ ((b : ℝ) * β)) ≤ 1}
  have hAtZero_le := rw_pair_AtZero_le ν N hMeas hZero hMono hPois x y hβ hab hbj
  let tL : Fin K → ℝ := fun r => if r.val = 0 then 0 else ((r.val - 1 : ℕ) : ℝ) * Δ
  let tR : Fin K → ℝ := fun r => ((r.val + 1 : ℕ) : ℝ) * Δ
  have htLR_bounds : ∀ r : Fin K, 0 ≤ tL r ∧ tL r < tR r ∧ tR r ≤ β ∧ tR r - tL r ≤ 2 * Δ := fun r => by
    dsimp only [tL, tR]
    split_ifs with h0
    · refine ⟨le_rfl, by rw [h0]; simp [hΔ_pos], ?_, ?_⟩
      · rw [h0]; simp only [zero_add, Nat.cast_one, one_mul, Δ]
        exact div_le_self hβ_pos.le (by exact_mod_cast (show 1 ≤ K by omega))
      · rw [h0]; simp; linarith
    · refine ⟨by positivity, ?_, ?_, ?_⟩
      · exact mul_lt_mul_of_pos_right (by exact_mod_cast (show r.val - 1 < r.val + 1 by omega)) hΔ_pos
      · have hr1 : ((r.val + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast r.isLt
        dsimp only [Δ]; rw [mul_div_assoc', div_le_iff₀ hK_rpos]; nlinarith only [hr1, hβ_pos]
      · have hsub : ((r.val + 1 : ℕ) : ℝ) - ((r.val - 1 : ℕ) : ℝ) = 2 := by
          have : r.val + 1 = (r.val - 1) + 2 := by omega
          have hcast : ((r.val + 1 : ℕ) : ℝ) = ((r.val - 1 : ℕ) : ℝ) + 2 := by exact_mod_cast this
          linarith
        rw [← sub_mul, hsub]
  let BadSlice : Fin K → Set Ξ := fun r =>
    {ξ | 2 ≤ ∑ e : RwDir d, ((N e ((a : ℝ) * β + tR r) ξ - N e ((a : ℝ) * β + tL r) ξ) +
      (N e ((b : ℝ) * β + tR r) ξ - N e ((b : ℝ) * β + tL r) ξ))}
  let Jmp : Fin K → Lat d → Bool → RwDir d → Set Ξ := fun r δ which e0 =>
    {ξ | rwStep N 0 ((a : ℝ) * β + tL r) ξ + rwStep N ((b : ℝ) * β + tR r) ((j : ℝ) * β) ξ =
        (y - x) - δ - (if which then rwDirVec e0 else 0) ∧
      rwStep N ((a : ℝ) * β + tR r) ((b : ℝ) * β + tL r) ξ = δ - (if which then 0 else rwDirVec e0) ∧
      (∀ p : RwDir d × Bool,
        N p.1 ((if p.2 then (b : ℝ) * β else (a : ℝ) * β) + tR r) ξ -
        N p.1 ((if p.2 then (b : ℝ) * β else (a : ℝ) * β) + tL r) ξ =
        if p = (e0, which) then 1 else 0)}
  have hCover : E_col ⊆ AtZero ∪ (⋃ r : Fin K, BadSlice r) ∪
      ⋃ r : Fin K, ⋃ δ ∈ Box2, ⋃ which : Bool, ⋃ e0 : RwDir d, Jmp r δ which e0 := by
    intro ξ ⟨hy, u, hu0, huβ, hdist⟩
    by_cases h0 : ξ ∈ AtZero
    · exact Or.inl (Or.inl h0)
    by_cases hbad : ξ ∈ ⋃ r : Fin K, BadSlice r
    · exact Or.inl (Or.inr hbad)
    right
    have hu_pos : (0 : ℝ) < (u : ℝ) := lt_of_le_of_ne hu0 (fun heq => h0 ⟨hy, by
      simpa only [← heq, add_zero] using hdist⟩)
    have hex_s : ∃ s_idx : ℕ, s_idx < K ∧ ∃ u' : ℚ,
        (s_idx : ℝ) * Δ < (u' : ℝ) ∧ (u' : ℝ) ≤ ((s_idx + 1 : ℕ) : ℝ) * Δ ∧
        l1Dist (rwPos N x ξ ((a : ℝ) * β + (u' : ℝ))) (rwPos N x ξ ((b : ℝ) * β + (u' : ℝ))) ≤ 1 := by
      have hceil_pos : 1 ≤ Nat.ceil ((u : ℝ) / Δ) := Nat.one_le_iff_ne_zero.mpr
        (Nat.ceil_pos.mpr (div_pos hu_pos hΔ_pos)).ne'
      set s_idx := Nat.ceil ((u : ℝ) / Δ) - 1
      have hs_ltK : s_idx < K := by
        have hle : (u : ℝ) / Δ ≤ (K : ℝ) := by
          rw [div_le_iff₀ hΔ_pos]; dsimp only [Δ]; rw [mul_div_cancel₀ β hK_rpos.ne']; exact huβ
        have hcl : Nat.ceil ((u : ℝ) / Δ) ≤ K := Nat.ceil_le.mpr hle
        dsimp only [s_idx]; omega
      refine ⟨s_idx, hs_ltK, u, ?_, ?_, hdist⟩
      · have hlt : (s_idx : ℝ) < (u : ℝ) / Δ := (Nat.lt_ceil).mp (by dsimp only [s_idx]; omega)
        exact (lt_div_iff₀ hΔ_pos).mp hlt
      · have hge : (u : ℝ) / Δ ≤ ((s_idx + 1 : ℕ) : ℝ) := by
          rw [show s_idx + 1 = Nat.ceil ((u : ℝ) / Δ) by dsimp only [s_idx]; omega]
          exact Nat.le_ceil _
        exact (div_le_iff₀ hΔ_pos).mp hge
    let s0 : ℕ := Nat.find hex_s
    obtain ⟨hs0_lt, u', hu'_gt, hu'_le, hu'_dist⟩ := Nat.find_spec hex_s
    let r : Fin K := ⟨s0, hs0_lt⟩
    have hex_prev : ∃ q_prev : ℚ, tL r ≤ (q_prev : ℝ) ∧ (q_prev : ℝ) < (u' : ℝ) ∧
        2 ≤ l1Dist (rwPos N x ξ ((a : ℝ) * β + (q_prev : ℝ))) (rwPos N x ξ ((b : ℝ) * β + (q_prev : ℝ))) := by
      by_cases hs0_0 : s0 = 0
      · refine ⟨0, ?_, by dsimp only [s0] at hs0_0; rw [hs0_0] at hu'_gt; simpa using hu'_gt, ?_⟩
        · dsimp only [tL, r]; simp [hs0_0]
        · have hnot1 : ¬ (l1Dist (rwPos N x ξ ((a : ℝ) * β)) (rwPos N x ξ ((b : ℝ) * β)) ≤ 1) :=
            fun hle => h0 ⟨hy, hle⟩
          simpa using (show 2 ≤ l1Dist (rwPos N x ξ ((a : ℝ) * β)) (rwPos N x ξ ((b : ℝ) * β)) by omega)
      · obtain ⟨q_prev, hqp1, hqp2⟩ := exists_rat_btwn
          (show ((s0 - 1 : ℕ) : ℝ) * Δ < (s0 : ℝ) * Δ from
            mul_lt_mul_of_pos_right (by exact_mod_cast (show s0 - 1 < s0 by omega)) hΔ_pos)
        refine ⟨q_prev, ?_, lt_trans hqp2 hu'_gt, ?_⟩
        · dsimp only [tL, r]; simp only [hs0_0, ↓reduceIte]; exact hqp1.le
        · by_contra hlt; push Not at hlt
          have hmin := Nat.find_min hex_s (show s0 - 1 < s0 by omega)
          apply hmin
          refine ⟨by omega, q_prev, hqp1, ?_, by omega⟩
          rw [show s0 - 1 + 1 = s0 by omega]; exact hqp2.le
    obtain ⟨q_prev, hqp_ge, hqp_lt, hqp_dist⟩ := hex_prev
    have hJ_le1 : ∑ e : RwDir d, ((N e ((a : ℝ) * β + tR r) ξ - N e ((a : ℝ) * β + tL r) ξ) +
        (N e ((b : ℝ) * β + tR r) ξ - N e ((b : ℝ) * β + tL r) ξ)) ≤ 1 := by
      have hnb : ξ ∉ BadSlice r := fun h => hbad (Set.mem_iUnion.mpr ⟨r, h⟩)
      change ¬ (2 ≤ _) at hnb; omega
    have hJ_ge1 : 1 ≤ ∑ e : RwDir d, ((N e ((a : ℝ) * β + tR r) ξ - N e ((a : ℝ) * β + tL r) ξ) +
        (N e ((b : ℝ) * β + tR r) ξ - N e ((b : ℝ) * β + tL r) ξ)) := by
      by_contra h0j; push Not at h0j
      have hall0 : ∀ e : RwDir d, N e ((a : ℝ) * β + tR r) ξ - N e ((a : ℝ) * β + tL r) ξ = 0 ∧
          N e ((b : ℝ) * β + tR r) ξ - N e ((b : ℝ) * β + tL r) ξ = 0 := fun e => by
        have hle := Finset.single_le_sum (f := fun e' : RwDir d =>
          (N e' ((a : ℝ) * β + tR r) ξ - N e' ((a : ℝ) * β + tL r) ξ) +
          (N e' ((b : ℝ) * β + tR r) ξ - N e' ((b : ℝ) * β + tL r) ξ))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
        omega
      have ha_eq : rwPos N x ξ ((a : ℝ) * β + (u' : ℝ)) = rwPos N x ξ ((a : ℝ) * β + (q_prev : ℝ)) := by
        funext i; simp only [rwPos]
        have h1t := hMono (i, true) ξ (by linarith : (a : ℝ) * β + tL r ≤ (a : ℝ) * β + (q_prev : ℝ))
        have h2t := hMono (i, true) ξ (by linarith : (a : ℝ) * β + (q_prev : ℝ) ≤ (a : ℝ) * β + (u' : ℝ))
        have h3t := hMono (i, true) ξ (by linarith : (a : ℝ) * β + (u' : ℝ) ≤ (a : ℝ) * β + tR r)
        have h1f := hMono (i, false) ξ (by linarith : (a : ℝ) * β + tL r ≤ (a : ℝ) * β + (q_prev : ℝ))
        have h2f := hMono (i, false) ξ (by linarith : (a : ℝ) * β + (q_prev : ℝ) ≤ (a : ℝ) * β + (u' : ℝ))
        have h3f := hMono (i, false) ξ (by linarith : (a : ℝ) * β + (u' : ℝ) ≤ (a : ℝ) * β + tR r)
        dsimp only at h1t h2t h3t h1f h2f h3f
        have e1 := (hall0 (i, true)).1; have e2 := (hall0 (i, false)).1
        have : N (i, true) ((a : ℝ) * β + (u' : ℝ)) ξ = N (i, true) ((a : ℝ) * β + (q_prev : ℝ)) ξ := by omega
        have : N (i, false) ((a : ℝ) * β + (u' : ℝ)) ξ = N (i, false) ((a : ℝ) * β + (q_prev : ℝ)) ξ := by omega
        omega
      have hb_eq : rwPos N x ξ ((b : ℝ) * β + (u' : ℝ)) = rwPos N x ξ ((b : ℝ) * β + (q_prev : ℝ)) := by
        funext i; simp only [rwPos]
        have h1t := hMono (i, true) ξ (by linarith : (b : ℝ) * β + tL r ≤ (b : ℝ) * β + (q_prev : ℝ))
        have h2t := hMono (i, true) ξ (by linarith : (b : ℝ) * β + (q_prev : ℝ) ≤ (b : ℝ) * β + (u' : ℝ))
        have h3t := hMono (i, true) ξ (by linarith : (b : ℝ) * β + (u' : ℝ) ≤ (b : ℝ) * β + tR r)
        have h1f := hMono (i, false) ξ (by linarith : (b : ℝ) * β + tL r ≤ (b : ℝ) * β + (q_prev : ℝ))
        have h2f := hMono (i, false) ξ (by linarith : (b : ℝ) * β + (q_prev : ℝ) ≤ (b : ℝ) * β + (u' : ℝ))
        have h3f := hMono (i, false) ξ (by linarith : (b : ℝ) * β + (u' : ℝ) ≤ (b : ℝ) * β + tR r)
        dsimp only at h1t h2t h3t h1f h2f h3f
        have e1 := (hall0 (i, true)).2; have e2 := (hall0 (i, false)).2
        have : N (i, true) ((b : ℝ) * β + (u' : ℝ)) ξ = N (i, true) ((b : ℝ) * β + (q_prev : ℝ)) ξ := by omega
        have : N (i, false) ((b : ℝ) * β + (u' : ℝ)) ξ = N (i, false) ((b : ℝ) * β + (q_prev : ℝ)) ξ := by omega
        omega
      rw [ha_eq, hb_eq] at hu'_dist; omega
    have hJ_eq1 : (∑ p : RwDir d × Bool,
        (N p.1 ((if p.2 then (b : ℝ) * β else (a : ℝ) * β) + tR r) ξ -
          N p.1 ((if p.2 then (b : ℝ) * β else (a : ℝ) * β) + tL r) ξ)) = 1 := by
      rw [Fintype.sum_prod_type]
      have hrew : (∑ e : RwDir d, ∑ w : Bool,
            (N e ((if w then (b : ℝ) * β else (a : ℝ) * β) + tR r) ξ -
              N e ((if w then (b : ℝ) * β else (a : ℝ) * β) + tL r) ξ)) =
          ∑ e : RwDir d, ((N e ((a : ℝ) * β + tR r) ξ - N e ((a : ℝ) * β + tL r) ξ) +
            (N e ((b : ℝ) * β + tR r) ξ - N e ((b : ℝ) * β + tL r) ξ)) :=
        Finset.sum_congr rfl fun e _ => by
          rw [Fintype.sum_bool]
          simp only [↓reduceIte, Bool.false_eq_true]
          exact add_comm _ _
      rw [hrew]; omega
    have hex_p : ∃ p0 : RwDir d × Bool,
        N p0.1 ((if p0.2 then (b : ℝ) * β else (a : ℝ) * β) + tR r) ξ -
          N p0.1 ((if p0.2 then (b : ℝ) * β else (a : ℝ) * β) + tL r) ξ = 1 := by
      by_contra hall0; push Not at hall0
      have h0s : (∑ p : RwDir d × Bool,
          (N p.1 ((if p.2 then (b : ℝ) * β else (a : ℝ) * β) + tR r) ξ -
            N p.1 ((if p.2 then (b : ℝ) * β else (a : ℝ) * β) + tL r) ξ)) = 0 := by
        refine Finset.sum_eq_zero fun p _ => ?_
        have hle := Finset.single_le_sum (f := fun p' : RwDir d × Bool =>
          N p'.1 ((if p'.2 then (b : ℝ) * β else (a : ℝ) * β) + tR r) ξ -
            N p'.1 ((if p'.2 then (b : ℝ) * β else (a : ℝ) * β) + tL r) ξ)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
        have hne1 := hall0 p; omega
      omega
    obtain ⟨⟨e0, which⟩, hp0⟩ := hex_p
    have huniq : ∀ p : RwDir d × Bool,
        N p.1 ((if p.2 then (b : ℝ) * β else (a : ℝ) * β) + tR r) ξ -
          N p.1 ((if p.2 then (b : ℝ) * β else (a : ℝ) * β) + tL r) ξ =
        if p = (e0, which) then 1 else 0 := fun p => by
      by_cases hp : p = (e0, which)
      · subst hp; simp [hp0]
      · simp only [eq_false hp, ite_false]
        have hsum2 : (N p.1 ((if p.2 then (b : ℝ) * β else (a : ℝ) * β) + tR r) ξ -
              N p.1 ((if p.2 then (b : ℝ) * β else (a : ℝ) * β) + tL r) ξ) +
            (N e0 ((if which then (b : ℝ) * β else (a : ℝ) * β) + tR r) ξ -
              N e0 ((if which then (b : ℝ) * β else (a : ℝ) * β) + tL r) ξ) ≤ 1 := by
          rw [← hJ_eq1]
          have hsub : ({p, (e0, which)} : Finset (RwDir d × Bool)) ⊆ Finset.univ := Finset.subset_univ _
          have hle := Finset.sum_le_sum_of_subset_of_nonneg
            (f := fun q : RwDir d × Bool =>
              N q.1 ((if q.2 then (b : ℝ) * β else (a : ℝ) * β) + tR r) ξ -
                N q.1 ((if q.2 then (b : ℝ) * β else (a : ℝ) * β) + tL r) ξ)
            hsub (fun _ _ _ => Nat.zero_le _)
          rwa [Finset.sum_pair hp] at hle
        dsimp only at hp0; omega
    set δ : Lat d := rwPos N x ξ ((b : ℝ) * β + tL r) - rwPos N x ξ ((a : ℝ) * β + tL r)
    have hδ_box : δ ∈ Box2 := by
      have hdist_u_L : l1Dist (rwPos N x ξ ((a : ℝ) * β + (u' : ℝ))) (rwPos N x ξ ((a : ℝ) * β + tL r)) +
          l1Dist (rwPos N x ξ ((b : ℝ) * β + (u' : ℝ))) (rwPos N x ξ ((b : ℝ) * β + tL r)) ≤ 1 := by
        have h1 := l1Dist_rwPos_le_jumps hMono x ξ (by linarith : (a : ℝ) * β + tL r ≤ (a : ℝ) * β + (u' : ℝ))
        have h2 := l1Dist_rwPos_le_jumps hMono x ξ (by linarith : (b : ℝ) * β + tL r ≤ (b : ℝ) * β + (u' : ℝ))
        have hm1 : (∑ e : RwDir d, (N e ((a : ℝ) * β + (u' : ℝ)) ξ - N e ((a : ℝ) * β + tL r) ξ)) ≤
            ∑ e : RwDir d, (N e ((a : ℝ) * β + tR r) ξ - N e ((a : ℝ) * β + tL r) ξ) :=
          Finset.sum_le_sum fun e _ => Nat.sub_le_sub_right (hMono e ξ (by linarith)) _
        have hm2 : (∑ e : RwDir d, (N e ((b : ℝ) * β + (u' : ℝ)) ξ - N e ((b : ℝ) * β + tL r) ξ)) ≤
            ∑ e : RwDir d, (N e ((b : ℝ) * β + tR r) ξ - N e ((b : ℝ) * β + tL r) ξ) :=
          Finset.sum_le_sum fun e _ => Nat.sub_le_sub_right (hMono e ξ (by linarith)) _
        have := Finset.sum_add_distrib (s := Finset.univ)
          (f := fun e : RwDir d => N e ((a : ℝ) * β + tR r) ξ - N e ((a : ℝ) * β + tL r) ξ)
          (g := fun e : RwDir d => N e ((b : ℝ) * β + tR r) ξ - N e ((b : ℝ) * β + tL r) ξ)
        omega
      have htri1 := l1Dist_triangle (rwPos N x ξ ((a : ℝ) * β + tL r))
        (rwPos N x ξ ((a : ℝ) * β + (u' : ℝ))) (rwPos N x ξ ((b : ℝ) * β + (u' : ℝ)))
      have htri2 := l1Dist_triangle (rwPos N x ξ ((a : ℝ) * β + tL r))
        (rwPos N x ξ ((b : ℝ) * β + (u' : ℝ))) (rwPos N x ξ ((b : ℝ) * β + tL r))
      rw [l1Dist_symm (rwPos N x ξ ((a : ℝ) * β + tL r)) (rwPos N x ξ ((a : ℝ) * β + (u' : ℝ)))] at htri1
      have hdist_L : l1Dist (rwPos N x ξ ((a : ℝ) * β + tL r)) (rwPos N x ξ ((b : ℝ) * β + tL r)) ≤ 2 := by omega
      have hδ_dist : l1Dist δ 0 = l1Dist (rwPos N x ξ ((a : ℝ) * β + tL r)) (rwPos N x ξ ((b : ℝ) * β + tL r)) := by
        rw [l1Dist_symm]; unfold l1Dist δ; refine Finset.sum_congr rfl fun i _ => by simp
      exact Finset.mem_filter.mpr ⟨mem_l1Box_of_l1Dist_le (hδ_dist ▸ hdist_L), hδ_dist ▸ hdist_L⟩
    have hjmp_a : rwStep N ((a : ℝ) * β + tL r) ((a : ℝ) * β + tR r) ξ = if which then 0 else rwDirVec e0 := by
      funext i; unfold rwStep rwDirVec
      have ht := huniq ((i, true), false); have hf := huniq ((i, false), false)
      simp only [Bool.false_eq_true, ↓reduceIte] at ht hf
      rw [ht, hf]; cases which <;> by_cases hi : i = e0.1 <;> cases h2 : e0.2 <;> simp [hi, h2, Prod.ext_iff]
    have hjmp_b : rwStep N ((b : ℝ) * β + tL r) ((b : ℝ) * β + tR r) ξ = if which then rwDirVec e0 else 0 := by
      funext i; unfold rwStep rwDirVec
      have ht := huniq ((i, true), true); have hf := huniq ((i, false), true)
      simp only [↓reduceIte] at ht hf
      rw [ht, hf]; cases which <;> by_cases hi : i = e0.1 <;> cases h2 : e0.2 <;> simp [hi, h2, Prod.ext_iff]
    refine Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion₂.mpr ⟨δ, hδ_box, Set.mem_iUnion.mpr ⟨which,
      Set.mem_iUnion.mpr ⟨e0, ?_, ?_, huniq⟩⟩⟩⟩
    · rcases htLR_bounds r with ⟨hL0, hLR, hRβ, _⟩
      have hA := rwPos_sub_eq_rwStep hMono x ξ (by positivity : 0 ≤ (a : ℝ) * β + tL r)
      rw [rwPos_zero hZero x ξ] at hA
      have hjb := rwPos_sub_eq_rwStep hMono x ξ (by linarith : (b : ℝ) * β + tL r ≤ (b : ℝ) * β + tR r)
      have hC := rwPos_sub_eq_rwStep hMono x ξ (by
        have : (b : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hbj
        nlinarith only [this, hβ_pos, hRβ] : (b : ℝ) * β + tR r ≤ (j : ℝ) * β)
      rw [hy] at hC; rw [hjmp_b] at hjb
      funext i
      have eA := congr_fun hA i; have eC := congr_fun hC i; have ej := congr_fun hjb i
      simp only [Pi.add_apply, Pi.sub_apply, δ] at eA eC ej ⊢; linarith
    · rcases htLR_bounds r with ⟨hL0, hLR, hRβ, _⟩
      have hja := rwPos_sub_eq_rwStep hMono x ξ (by linarith : (a : ℝ) * β + tL r ≤ (a : ℝ) * β + tR r)
      have hB := rwPos_sub_eq_rwStep hMono x ξ (by
        have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hab
        nlinarith only [this, hβ_pos, hRβ, hL0] : (a : ℝ) * β + tR r ≤ (b : ℝ) * β + tL r)
      rw [hjmp_a] at hja
      funext i
      have eB := congr_fun hB i; have ej := congr_fun hja i
      simp only [Pi.sub_apply, δ] at eB ej ⊢; linarith
  have hU_bad : (ν (⋃ r : Fin K, BadSlice r)).toReal ≤ M_err / (K : ℝ) := by
    have h1 := measure_iUnion_le (μ := ν) BadSlice
    have h2 : (ν (⋃ r : Fin K, BadSlice r)).toReal ≤ ∑ r : Fin K, (ν (BadSlice r)).toReal := by
      have hts := ENNReal.toReal_mono
        (by rw [tsum_fintype]; exact ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top ν _) h1
      rwa [tsum_fintype, ENNReal.toReal_sum fun _ _ => measure_ne_top ν _] at hts
    calc _ ≤ ∑ _r : Fin K, (64 * (d : ℝ) ^ 2 * Δ ^ 2) :=
          h2.trans (Finset.sum_le_sum fun r _ => by
            rcases htLR_bounds r with ⟨hL0, hLR, hRβ, hlen⟩
            exact rw_pair_BadSlice_le ν N hMeas hPois hβ_pos hab hL0 hLR hRβ hlen)
      _ = (K : ℝ) * (64 * (d : ℝ) ^ 2 * (β / (K : ℝ)) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = M_err / (K : ℝ) := by dsimp only [M_err]; field_simp [hK_rpos.ne']
  have hU_jmp : (ν (⋃ r : Fin K, ⋃ δ ∈ Box2, ⋃ which : Bool, ⋃ e0 : RwDir d, Jmp r δ which e0)).toReal ≤
      ((5 : ℝ) ^ d * (2 : ℝ) ^ s * (8 * (d : ℝ) * (4 / 3 : ℝ) ^ (2 * s))) *
        β ^ (1 - 2 * s) * (ℓ : ℝ) ^ (-s) * ((j - ℓ : ℕ) : ℝ) ^ (-s) := by
    let P := Fin K × {δ // δ ∈ Box2} × Bool × RwDir d
    have hEqP : (⋃ r : Fin K, ⋃ δ ∈ Box2, ⋃ which : Bool, ⋃ e0 : RwDir d, Jmp r δ which e0) =
        ⋃ p : P, Jmp p.1 p.2.1.1 p.2.2.1 p.2.2.2 := by
      ext ξ; simp [P]
    rw [hEqP]
    have h1 : (ν (⋃ p : P, Jmp p.1 p.2.1.1 p.2.2.1 p.2.2.2)).toReal ≤
        ∑ p : P, (ν (Jmp p.1 p.2.1.1 p.2.2.1 p.2.2.2)).toReal := by
      have hts := ENNReal.toReal_mono
        (by rw [tsum_fintype]; exact ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top ν _)
        (measure_iUnion_le (μ := ν) (fun p : P => Jmp p.1 p.2.1.1 p.2.2.1 p.2.2.2))
      rwa [tsum_fintype, ENNReal.toReal_sum fun _ _ => measure_ne_top ν _] at hts
    have hcardP : (Fintype.card P : ℝ) ≤ (K : ℝ) * (5 : ℝ) ^ d * (4 * (d : ℝ)) := by
      have hc : Fintype.card P = K * Box2.card * (4 * d) := by
        dsimp only [P, RwDir]
        simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Fintype.card_bool]
        ring
      rw [hc]; push_cast
      have := mul_le_mul_of_nonneg_left hBox2_card (Nat.cast_nonneg (α := ℝ) K)
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have hKΔ : (K : ℝ) * Δ = β := mul_div_cancel₀ β hK_rpos.ne'
    have hβ_pow : β * β ^ (-2 * s) = β ^ (1 - 2 * s) := by
      rw [show (1 : ℝ) - 2 * s = 1 + (-2 * s) by ring, Real.rpow_add hβ_pos, Real.rpow_one]
    calc _ ≤ ∑ _p : P, ((2 : ℝ) ^ s * (4 / 3 : ℝ) ^ (2 * s) * (2 * Δ) * β ^ (-2 * s) *
              (ℓ : ℝ) ^ (-s) * ((j - ℓ : ℕ) : ℝ) ^ (-s)) :=
          h1.trans (Finset.sum_le_sum fun p _ => by
            rcases htLR_bounds p.1 with ⟨hL0, hLR, hRβ, hlen⟩
            exact rw_pair_Jmp_le ν N hMeas hPois x y hβ h2Δ_le hab hbj hL0 hLR hRβ hlen p.2.1.1 p.2.2.1 p.2.2.2)
      _ = (Fintype.card P : ℝ) * ((2 : ℝ) ^ s * (4 / 3 : ℝ) ^ (2 * s) * (2 * Δ) * β ^ (-2 * s) *
              (ℓ : ℝ) ^ (-s) * ((j - ℓ : ℕ) : ℝ) ^ (-s)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ((K : ℝ) * (5 : ℝ) ^ d * (4 * (d : ℝ))) * ((2 : ℝ) ^ s * (4 / 3 : ℝ) ^ (2 * s) * (2 * Δ) * β ^ (-2 * s) *
              (ℓ : ℝ) ^ (-s) * ((j - ℓ : ℕ) : ℝ) ^ (-s)) :=
          mul_le_mul_of_nonneg_right hcardP (by positivity)
      _ = ((5 : ℝ) ^ d * (2 : ℝ) ^ s * (8 * (d : ℝ) * (4 / 3 : ℝ) ^ (2 * s))) *
            (((K : ℝ) * Δ) * β ^ (-2 * s)) * (ℓ : ℝ) ^ (-s) * ((j - ℓ : ℕ) : ℝ) ^ (-s) := by ring
      _ = _ := by rw [hKΔ, hβ_pow]
  have htot : (ν E_col).toReal ≤ (ν AtZero).toReal + (ν (⋃ r : Fin K, BadSlice r)).toReal +
      (ν (⋃ r : Fin K, ⋃ δ ∈ Box2, ⋃ which : Bool, ⋃ e0 : RwDir d, Jmp r δ which e0)).toReal := by
    have h1 : ν E_col ≤ ν AtZero + ν (⋃ r : Fin K, BadSlice r) +
        ν (⋃ r : Fin K, ⋃ δ ∈ Box2, ⋃ which : Bool, ⋃ e0 : RwDir d, Jmp r δ which e0) :=
      (measure_mono hCover).trans ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩,
      measure_ne_top _ _⟩) h1
    rwa [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) (measure_ne_top _ _),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h2
  linarith

private lemma tail_rpow_sum_le {s : ℝ} (hs : 1 < s) {n : ℕ} (hn : 1 ≤ n)
    (hζ : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (-s))) :
    (∑' k : ℕ, (((2 * n + k : ℕ) : ℝ) + 1) ^ (-s)) ≤ (n : ℝ) ^ (1 - s) / (s - 1) := by
  have htele_step : ∀ k : ℕ, (((2 * n + k : ℕ) : ℝ) + 1) ^ (-s) ≤
      ((((2 * n + k : ℕ) : ℝ)) ^ (1 - s) - (((2 * n + k : ℕ) : ℝ) + 1) ^ (1 - s)) / (s - 1) := fun k => by
    have ha_pos : (0 : ℝ) < ((2 * n + k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hderiv : ∀ t ∈ Set.Icc ((2 * n + k : ℕ) : ℝ) (((2 * n + k : ℕ) : ℝ) + 1),
        HasDerivAt (fun u : ℝ => -(u ^ (1 - s) / (s - 1))) (t ^ (-s)) t := fun t ht => by
      have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ht.1
      have h1 := Real.hasDerivAt_rpow_const (p := 1 - s) (Or.inl ht_pos.ne')
      have h2 := (h1.div_const (s - 1)).neg
      convert h2 using 1
      have hne : s - 1 ≠ 0 := by linarith
      have hexp : 1 - s - 1 = -s := by ring
      rw [hexp]; field_simp [hne]; ring
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := ((2 * n + k : ℕ) : ℝ)) (b := ((2 * n + k : ℕ) : ℝ) + 1)
      (fun t ht => hderiv t (by rw [Set.uIcc_of_le (by linarith)] at ht; exact ht))
      (ContinuousOn.intervalIntegrable (by
        rw [Set.uIcc_of_le (by linarith)]
        exact ContinuousOn.rpow_const continuousOn_id (fun t ht => Or.inl (lt_of_lt_of_le ha_pos ht.1).ne')))
    have hconst : (((2 * n + k : ℕ) : ℝ) + 1) ^ (-s) ≤
        ∫ t in ((2 * n + k : ℕ) : ℝ)..(((2 * n + k : ℕ) : ℝ) + 1), t ^ (-s) := by
      have h1 : (((2 * n + k : ℕ) : ℝ) + 1) ^ (-s) =
          ∫ _t in ((2 * n + k : ℕ) : ℝ)..(((2 * n + k : ℕ) : ℝ) + 1), (((2 * n + k : ℕ) : ℝ) + 1) ^ (-s) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [h1]
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (ContinuousOn.intervalIntegrable (by
          rw [Set.uIcc_of_le (by linarith)]
          exact ContinuousOn.rpow_const continuousOn_id (fun t ht => Or.inl (lt_of_lt_of_le ha_pos ht.1).ne')))
        (fun t ht => Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le ha_pos ht.1) ht.2 (by linarith))
    rw [hint] at hconst
    have hrhs : -((((2 * n + k : ℕ) : ℝ) + 1) ^ (1 - s) / (s - 1)) -
          -((((2 * n + k : ℕ) : ℝ)) ^ (1 - s) / (s - 1)) =
        ((((2 * n + k : ℕ) : ℝ)) ^ (1 - s) - (((2 * n + k : ℕ) : ℝ) + 1) ^ (1 - s)) / (s - 1) := by ring
    linarith
  have hpart : ∀ N : ℕ, (∑ k ∈ Finset.range N, (((2 * n + k : ℕ) : ℝ) + 1) ^ (-s)) ≤
      (((2 * n : ℕ) : ℝ) ^ (1 - s)) / (s - 1) := fun N => by
    calc _ ≤ ∑ k ∈ Finset.range N,
          ((((2 * n + k : ℕ) : ℝ)) ^ (1 - s) - (((2 * n + k : ℕ) : ℝ) + 1) ^ (1 - s)) / (s - 1) :=
        Finset.sum_le_sum fun k _ => htele_step k
      _ = ((((2 * n : ℕ) : ℝ)) ^ (1 - s) - (((2 * n + N : ℕ) : ℝ)) ^ (1 - s)) / (s - 1) := by
        rw [← Finset.sum_div]; congr 1
        induction N with
        | zero => simp
        | succ M ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
      _ ≤ (((2 * n : ℕ) : ℝ)) ^ (1 - s) / (s - 1) :=
        div_le_div_of_nonneg_right (by linarith [Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) (2 * n + N)) (1 - s)])
          (by linarith)
  have htsum_le := ((summable_nat_add_iff (2 * n)).mpr hζ).hasSum.tendsto_sum_nat
  have hle_2n : (∑' k : ℕ, (((2 * n + k : ℕ) : ℝ) + 1) ^ (-s)) ≤ (((2 * n : ℕ) : ℝ)) ^ (1 - s) / (s - 1) := by
    have htsum_eq : (∑' k : ℕ, (((2 * n + k : ℕ) : ℝ) + 1) ^ (-s)) =
        ∑' b : ℕ, (((b + 2 * n : ℕ) : ℝ) + 1) ^ (-s) :=
      tsum_congr fun k => by rw [Nat.add_comm]
    rw [htsum_eq]
    refine le_of_tendsto htsum_le (Filter.Eventually.of_forall fun N => ?_)
    have hcongr : (∑ k ∈ Finset.range N, (((k + 2 * n : ℕ) : ℝ) + 1) ^ (-s)) =
        ∑ k ∈ Finset.range N, (((2 * n + k : ℕ) : ℝ) + 1) ^ (-s) :=
      Finset.sum_congr rfl fun k _ => by rw [Nat.add_comm]
    exact hcongr.trans_le (hpart N)
  have h2n_le_n : (((2 * n : ℕ) : ℝ)) ^ (1 - s) ≤ (n : ℝ) ^ (1 - s) :=
    Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (show n ≤ 2 * n by omega)) (by linarith)
  exact hle_2n.trans (div_le_div_of_nonneg_right h2n_le_n (by linarith))

private lemma ref_bridge_diff_j_le {d m : ℕ} {Ξ : Type} [MeasurableSpace Ξ]
    (ν : Measure Ξ) [IsProbabilityMeasure ν] (N : RwDir d → ℝ → Ξ → ℕ)
    (hMeas : ∀ e t, Measurable (N e t))
    (hZero : ∀ e ξ, N e 0 ξ = 0)
    (hMono : ∀ e ξ, Monotone (fun t => N e t ξ))
    (hPois : ∀ (n : ℕ) (e : Fin n → RwDir d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i) →
      (∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) →
      (ν {ξ | ∀ i, N (e i) (b i) ξ - N (e i) (a i) ξ = k i}).toReal =
        ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))
    {β : ℝ} (hβ4 : 4 ≤ β) (hζ_sum : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (-((d : ℝ) / 2))))
    (T : Finset (Lat d)) (hTcard : T.card ≤ m) (x y : Lat d) {j : ℕ} (hj1 : 1 ≤ j) :
    let s : ℝ := (d : ℝ) / 2
    let ζs : ℝ := ∑' k : ℕ, ((k : ℝ) + 1) ^ (-s)
    let C_pair : ℝ := (5 : ℝ) ^ d * (2 : ℝ) ^ s * (1 + 8 * (d : ℝ) * (4 / 3 : ℝ) ^ (2 * s))
    (ν {ξ | rwPos N x ξ ((j : ℝ) * β) = y}).toReal - (ν (GoodBridge N T x y β j)).toReal ≤
      (m : ℝ) * β ^ (-2 * s) * (∑ k ∈ Finset.Ioo 0 j, (k : ℝ) ^ (-s) * ((j - k : ℕ) : ℝ) ^ (-s)) +
      C_pair * (2 : ℝ) ^ (s + 1) * ζs * β ^ (1 - 2 * s) * (j : ℝ) ^ (1 - s) := by
  intro s ζs C_pair
  have hβ_pos : 0 < β := by linarith
  have hζ_nn : 0 ≤ ζs := tsum_nonneg fun _ => by positivity
  let BadMid : Set Ξ := ⋃ k ∈ Finset.Ioo 0 j, ⋃ z ∈ T,
    {ξ | rwPos N x ξ ((k : ℝ) * β) = z ∧ rwPos N x ξ ((j : ℝ) * β) = y}
  let BadCol : Set Ξ := ⋃ a ∈ Finset.range j, ⋃ b ∈ Finset.Ioo a j,
    {ξ | rwPos N x ξ ((j : ℝ) * β) = y ∧
      ∃ u : ℚ, 0 ≤ (u : ℝ) ∧ (u : ℝ) ≤ β ∧
        l1Dist (rwPos N x ξ ((a : ℝ) * β + (u : ℝ))) (rwPos N x ξ ((b : ℝ) * β + (u : ℝ))) ≤ 1}
  have hcover : {ξ | rwPos N x ξ ((j : ℝ) * β) = y} ⊆ GoodBridge N T x y β j ∪ BadMid ∪ BadCol := by
    intro ξ hξ
    by_cases hgb : ξ ∈ GoodBridge N T x y β j
    · exact Or.inl (Or.inl hgb)
    · by_cases hmid : ∃ k, 0 < k ∧ k < j ∧ rwPos N x ξ ((k : ℝ) * β) ∈ T
      · rcases hmid with ⟨k, hk0, hkj, hkT⟩
        exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨k, Finset.mem_Ioo.mpr ⟨hk0, hkj⟩,
          Set.mem_iUnion₂.mpr ⟨_, hkT, rfl, hξ⟩⟩))
      · push Not at hmid
        right
        have hcol : ∃ a b, a < b ∧ b < j ∧ ∃ u : ℚ, 0 ≤ (u : ℝ) ∧ (u : ℝ) ≤ β ∧
            l1Dist (rwPos N x ξ ((a : ℝ) * β + (u : ℝ))) (rwPos N x ξ ((b : ℝ) * β + (u : ℝ))) ≤ 1 := by
          by_contra hall; push Not at hall
          exact hgb ⟨hξ, hmid, fun a b hab hbj u hu0 huβ => by have := hall a b hab hbj u hu0 huβ; omega⟩
        rcases hcol with ⟨a, b, hab, hbj, u, hu0, huβ, hd⟩
        exact Set.mem_iUnion₂.mpr ⟨a, Finset.mem_range.mpr (by omega),
          Set.mem_iUnion₂.mpr ⟨b, Finset.mem_Ioo.mpr ⟨hab, hbj⟩, hξ, u, hu0, huβ, hd⟩⟩
  have hmeas_diff : (ν {ξ | rwPos N x ξ ((j : ℝ) * β) = y}).toReal - (ν (GoodBridge N T x y β j)).toReal ≤
      (ν BadMid).toReal + (ν BadCol).toReal := by
    have h1 : ν {ξ | rwPos N x ξ ((j : ℝ) * β) = y} ≤ ν (GoodBridge N T x y β j) + ν BadMid + ν BadCol :=
      (measure_mono hcover).trans ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩,
      measure_ne_top _ _⟩) h1
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) (measure_ne_top _ _),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h2
    linarith
  have hMid_le : (ν BadMid).toReal ≤
      (m : ℝ) * β ^ (-2 * s) * ∑ k ∈ Finset.Ioo 0 j, (k : ℝ) ^ (-s) * ((j - k : ℕ) : ℝ) ^ (-s) := by
    have h1 : (ν BadMid).toReal ≤ ∑ k ∈ Finset.Ioo 0 j, ∑ z ∈ T,
        (ν {ξ | rwPos N x ξ ((k : ℝ) * β) = z ∧ rwPos N x ξ ((j : ℝ) * β) = y}).toReal := by
      have hmu : ν BadMid ≤ ∑ k ∈ Finset.Ioo 0 j, ∑ z ∈ T,
          ν {ξ | rwPos N x ξ ((k : ℝ) * β) = z ∧ rwPos N x ξ ((j : ℝ) * β) = y} :=
        (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun _ _ => measure_biUnion_finset_le _ _)
      have htr := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ =>
        ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top ν _) hmu
      rwa [ENNReal.toReal_sum fun _ _ => ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top ν _,
        Finset.sum_congr rfl fun _ _ => ENNReal.toReal_sum fun _ _ => measure_ne_top ν _] at htr
    have heach : ∀ k ∈ Finset.Ioo 0 j, ∀ z ∈ T,
        (ν {ξ | rwPos N x ξ ((k : ℝ) * β) = z ∧ rwPos N x ξ ((j : ℝ) * β) = y}).toReal ≤
        β ^ (-2 * s) * ((k : ℝ) ^ (-s) * ((j - k : ℕ) : ℝ) ^ (-s)) := fun k hk z _ => by
      rcases Finset.mem_Ioo.mp hk with ⟨hk0, hkj⟩
      have hsum_t : (k : ℝ) * β + ((j - k : ℕ) : ℝ) * β = (j : ℝ) * β := by
        have : k + (j - k) = j := by omega
        have hcast : (k : ℝ) + ((j - k : ℕ) : ℝ) = (j : ℝ) := by exact_mod_cast this
        rw [← add_mul, hcast]
      rw [← hsum_t, rw_two_time_prob_eq ν N hMeas hZero hMono hPois x z y
        (mul_pos (Nat.cast_pos.mpr hk0) hβ_pos) (mul_pos (Nat.cast_pos.mpr (by omega)) hβ_pos)]
      have hk1 : 1 ≤ (k : ℝ) * β := by
        have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
        have : (1 : ℝ) * 4 ≤ (k : ℝ) * β := mul_le_mul hk_r hβ4 (by norm_num) (by linarith)
        linarith
      have hjk1 : 1 ≤ ((j - k : ℕ) : ℝ) * β := by
        have hjk_r : (1 : ℝ) ≤ ((j - k : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ j - k by omega)
        have : (1 : ℝ) * 4 ≤ ((j - k : ℕ) : ℝ) * β := mul_le_mul hjk_r hβ4 (by norm_num) (by linarith)
        linarith
      have hle := mul_le_mul (TothGreen.kernel_le hk1 (z - x)) (TothGreen.kernel_le hjk1 (y - z))
        (TothGreen.kernel_nn (by linarith) _) (by positivity)
      simp only [show -(d : ℝ) / 2 = -s by dsimp only [s]; ring] at hle
      rw [Real.mul_rpow (Nat.cast_nonneg k) hβ_pos.le, Real.mul_rpow (Nat.cast_nonneg _) hβ_pos.le] at hle
      have hβ2 : β ^ (-s) * β ^ (-s) = β ^ (-2 * s) := by rw [← Real.rpow_add hβ_pos]; congr 1; ring
      refine hle.trans_eq ?_; rw [← hβ2]; ring
    calc _ ≤ ∑ k ∈ Finset.Ioo 0 j, ∑ _z ∈ T, (β ^ (-2 * s) * ((k : ℝ) ^ (-s) * ((j - k : ℕ) : ℝ) ^ (-s))) :=
          h1.trans (Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun z hz => heach k hk z hz)
      _ = (T.card : ℝ) * β ^ (-2 * s) * ∑ k ∈ Finset.Ioo 0 j, (k : ℝ) ^ (-s) * ((j - k : ℕ) : ℝ) ^ (-s) := by
          simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]; ring
      _ ≤ (m : ℝ) * β ^ (-2 * s) * ∑ k ∈ Finset.Ioo 0 j, (k : ℝ) ^ (-s) * ((j - k : ℕ) : ℝ) ^ (-s) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hTcard) (by positivity))
            (Finset.sum_nonneg fun _ _ => by positivity)
  have hCol_le : (ν BadCol).toReal ≤
      C_pair * (2 : ℝ) ^ (s + 1) * ζs * β ^ (1 - 2 * s) * (j : ℝ) ^ (1 - s) := by
    have h1 : (ν BadCol).toReal ≤ ∑ a ∈ Finset.range j, ∑ b ∈ Finset.Ioo a j,
        C_pair * β ^ (1 - 2 * s) * ((b - a : ℕ) : ℝ) ^ (-s) * ((j - (b - a) : ℕ) : ℝ) ^ (-s) := by
      have hmu : ν BadCol ≤ ∑ a ∈ Finset.range j, ∑ b ∈ Finset.Ioo a j,
          ν {ξ | rwPos N x ξ ((j : ℝ) * β) = y ∧
            ∃ u : ℚ, 0 ≤ (u : ℝ) ∧ (u : ℝ) ≤ β ∧
              l1Dist (rwPos N x ξ ((a : ℝ) * β + (u : ℝ))) (rwPos N x ξ ((b : ℝ) * β + (u : ℝ))) ≤ 1} :=
        (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun _ _ => measure_biUnion_finset_le _ _)
      have htr := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ =>
        ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top ν _) hmu
      rw [ENNReal.toReal_sum fun _ _ => ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top ν _,
        Finset.sum_congr rfl fun _ _ => ENNReal.toReal_sum fun _ _ => measure_ne_top ν _] at htr
      exact htr.trans (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b hb =>
        rw_pair_strand_collision_le ν N hMeas hZero hMono hPois x y hβ4
          (Finset.mem_Ioo.mp hb).1 (Finset.mem_Ioo.mp hb).2)
    have hreindex : (∑ a ∈ Finset.range j, ∑ b ∈ Finset.Ioo a j,
          ((b - a : ℕ) : ℝ) ^ (-s) * ((j - (b - a) : ℕ) : ℝ) ^ (-s)) ≤
        (j : ℝ) * ∑ ℓ ∈ Finset.Ioo 0 j, (ℓ : ℝ) ^ (-s) * ((j - ℓ : ℕ) : ℝ) ^ (-s) := by
      have heach_a : ∀ a ∈ Finset.range j,
          (∑ b ∈ Finset.Ioo a j, ((b - a : ℕ) : ℝ) ^ (-s) * ((j - (b - a) : ℕ) : ℝ) ^ (-s)) ≤
          ∑ ℓ ∈ Finset.Ioo 0 j, (ℓ : ℝ) ^ (-s) * ((j - ℓ : ℕ) : ℝ) ^ (-s) := fun a _ => by
        have hbij : (∑ b ∈ Finset.Ioo a j, ((b - a : ℕ) : ℝ) ^ (-s) * ((j - (b - a) : ℕ) : ℝ) ^ (-s)) =
            ∑ ℓ ∈ Finset.Ioo 0 (j - a), (ℓ : ℝ) ^ (-s) * ((j - ℓ : ℕ) : ℝ) ^ (-s) := by
          refine Finset.sum_bij (fun b _ => b - a)
            (fun b hb => by rw [Finset.mem_Ioo] at hb ⊢; omega)
            (fun b₁ hb₁ b₂ hb₂ h => by rw [Finset.mem_Ioo] at hb₁ hb₂; omega)
            (fun ℓ hℓ => ⟨a + ℓ, Finset.mem_Ioo.mpr (by rw [Finset.mem_Ioo] at hℓ; omega), by omega⟩)
            (fun _ _ => rfl)
        rw [hbij]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioo_subset_Ioo_right (Nat.sub_le j a))
          (fun _ _ _ => by positivity)
      calc _ ≤ ∑ _a ∈ Finset.range j, ∑ ℓ ∈ Finset.Ioo 0 j, (ℓ : ℝ) ^ (-s) * ((j - ℓ : ℕ) : ℝ) ^ (-s) :=
            Finset.sum_le_sum heach_a
        _ = (j : ℝ) * _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hconv_j : (∑ ℓ ∈ Finset.Ioo 0 j, (ℓ : ℝ) ^ (-s) * ((j - ℓ : ℕ) : ℝ) ^ (-s)) ≤
        (2 : ℝ) ^ (s + 1) * ζs * (j : ℝ) ^ (-s) := by
      have hpart_le : ∀ ℓ ∈ Finset.Ioo 0 j,
          (ℓ : ℝ) ^ (-s) * ((j - ℓ : ℕ) : ℝ) ^ (-s) ≤
          (2 : ℝ) ^ s * (j : ℝ) ^ (-s) * ((ℓ : ℝ) ^ (-s) + ((j - ℓ : ℕ) : ℝ) ^ (-s)) := fun ℓ hℓ => by
        rcases Finset.mem_Ioo.mp hℓ with ⟨hℓ0, hℓj⟩
        have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
        have hhalf_pow : ((j : ℝ) / 2) ^ (-s) = (2 : ℝ) ^ s * (j : ℝ) ^ (-s) := by
          rw [Real.div_rpow hj_pos.le (by norm_num : (0 : ℝ) ≤ 2),
            show (2 : ℝ) ^ (-s) = ((2 : ℝ) ^ s)⁻¹ from Real.rpow_neg (by norm_num) s,
            div_inv_eq_mul, mul_comm]
        have hs_neg_le : -s ≤ 0 := by dsimp only [s]; linarith [Nat.cast_nonneg (α := ℝ) d]
        by_cases hle : 2 * ℓ ≤ j
        · have hge : (j : ℝ) / 2 ≤ ((j - ℓ : ℕ) : ℝ) := by
            have : j ≤ 2 * (j - ℓ) := by omega
            have hcast : (j : ℝ) ≤ 2 * ((j - ℓ : ℕ) : ℝ) := by exact_mod_cast this
            linarith
          have hb := (Real.rpow_le_rpow_of_nonpos (by linarith) hge hs_neg_le).trans_eq hhalf_pow
          have hnn1 : 0 ≤ (ℓ : ℝ) ^ (-s) := by positivity
          have hnn2 : 0 ≤ ((j - ℓ : ℕ) : ℝ) ^ (-s) := by positivity
          have hnn3 : 0 ≤ (2 : ℝ) ^ s * (j : ℝ) ^ (-s) := by positivity
          nlinarith only [hb, hnn1, hnn2, hnn3]
        · have hge : (j : ℝ) / 2 ≤ (ℓ : ℝ) := by
            have : j ≤ 2 * ℓ := by omega
            have hcast : (j : ℝ) ≤ 2 * (ℓ : ℝ) := by exact_mod_cast this
            linarith
          have hb := (Real.rpow_le_rpow_of_nonpos (by linarith) hge hs_neg_le).trans_eq hhalf_pow
          have hnn1 : 0 ≤ (ℓ : ℝ) ^ (-s) := by positivity
          have hnn2 : 0 ≤ ((j - ℓ : ℕ) : ℝ) ^ (-s) := by positivity
          have hnn3 : 0 ≤ (2 : ℝ) ^ s * (j : ℝ) ^ (-s) := by positivity
          nlinarith only [hb, hnn1, hnn2, hnn3]
      have hsum_ζ : (∑ ℓ ∈ Finset.Ioo 0 j, (ℓ : ℝ) ^ (-s)) ≤ ζs := by
        have hbij : (∑ ℓ ∈ Finset.Ioo 0 j, (ℓ : ℝ) ^ (-s)) =
            ∑ k ∈ Finset.range (j - 1), ((k : ℝ) + 1) ^ (-s) := by
          refine Finset.sum_bij (fun ℓ _ => ℓ - 1)
            (fun ℓ hℓ => Finset.mem_range.mpr (by rw [Finset.mem_Ioo] at hℓ; omega))
            (fun ℓ₁ h₁ ℓ₂ h₂ h => by rw [Finset.mem_Ioo] at h₁ h₂; omega)
            (fun k hk => ⟨k + 1, Finset.mem_Ioo.mpr (by rw [Finset.mem_range] at hk; omega), by omega⟩)
            (fun ℓ hℓ => by
              have h1 : 1 ≤ ℓ := (Finset.mem_Ioo.mp hℓ).1
              have hcast : ((ℓ - 1 : ℕ) : ℝ) + 1 = (ℓ : ℝ) := by exact_mod_cast Nat.sub_add_cancel h1
              rw [hcast])
        rw [hbij]
        exact hζ_sum.sum_le_tsum _ (fun _ _ => by positivity)
      have hsum_rev : (∑ ℓ ∈ Finset.Ioo 0 j, ((j - ℓ : ℕ) : ℝ) ^ (-s)) =
          ∑ ℓ ∈ Finset.Ioo 0 j, (ℓ : ℝ) ^ (-s) := by
        refine Finset.sum_bij (fun ℓ _ => j - ℓ)
          (fun ℓ hℓ => by rw [Finset.mem_Ioo] at hℓ ⊢; omega)
          (fun ℓ₁ h₁ ℓ₂ h₂ h => by rw [Finset.mem_Ioo] at h₁ h₂; omega)
          (fun m hm => ⟨j - m, Finset.mem_Ioo.mpr (by rw [Finset.mem_Ioo] at hm; omega), by
            rw [Finset.mem_Ioo] at hm; omega⟩)
          (fun _ _ => rfl)
      calc _ ≤ ∑ ℓ ∈ Finset.Ioo 0 j, (2 : ℝ) ^ s * (j : ℝ) ^ (-s) * ((ℓ : ℝ) ^ (-s) + ((j - ℓ : ℕ) : ℝ) ^ (-s)) :=
            Finset.sum_le_sum hpart_le
        _ = (2 : ℝ) ^ s * (j : ℝ) ^ (-s) * ((∑ ℓ ∈ Finset.Ioo 0 j, (ℓ : ℝ) ^ (-s)) +
              ∑ ℓ ∈ Finset.Ioo 0 j, ((j - ℓ : ℕ) : ℝ) ^ (-s)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ ≤ (2 : ℝ) ^ s * (j : ℝ) ^ (-s) * (ζs + ζs) := by
            rw [hsum_rev]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (2 : ℝ) ^ (s + 1) * ζs * (j : ℝ) ^ (-s) := by
            rw [Real.rpow_add two_pos, Real.rpow_one]; ring
    have hj_pow : (j : ℝ) * (j : ℝ) ^ (-s) = (j : ℝ) ^ (1 - s) := by
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [show (1 : ℝ) - s = 1 + (-s) by ring, Real.rpow_add hj_pos, Real.rpow_one]
    have hpull : (∑ a ∈ Finset.range j, ∑ b ∈ Finset.Ioo a j,
          C_pair * β ^ (1 - 2 * s) * ((b - a : ℕ) : ℝ) ^ (-s) * ((j - (b - a) : ℕ) : ℝ) ^ (-s)) =
        C_pair * β ^ (1 - 2 * s) * ∑ a ∈ Finset.range j, ∑ b ∈ Finset.Ioo a j,
          ((b - a : ℕ) : ℝ) ^ (-s) * ((j - (b - a) : ℕ) : ℝ) ^ (-s) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
    calc (ν BadCol).toReal
        ≤ C_pair * β ^ (1 - 2 * s) * ((j : ℝ) * ∑ ℓ ∈ Finset.Ioo 0 j, (ℓ : ℝ) ^ (-s) * ((j - ℓ : ℕ) : ℝ) ^ (-s)) :=
          h1.trans (by rw [hpull]; exact mul_le_mul_of_nonneg_left hreindex (by positivity))
      _ ≤ C_pair * β ^ (1 - 2 * s) * ((j : ℝ) * ((2 : ℝ) ^ (s + 1) * ζs * (j : ℝ) ^ (-s))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hconv_j (Nat.cast_nonneg _)) (by positivity)
      _ = C_pair * (2 : ℝ) ^ (s + 1) * ζs * β ^ (1 - 2 * s) * ((j : ℝ) * (j : ℝ) ^ (-s)) := by ring
      _ = _ := by rw [hj_pow]
  linarith

/-- **Main Reference Bridge Excess Bound (`refM(univ) - γ(univ) ≤ C * β^(-s) * err`)**. -/
theorem ref_bridge_excess_le (d : ℕ) (hd3 : 3 ≤ d) (m : ℕ) :
    ∃ C_ref b_ref : ℝ, 0 < C_ref ∧ 1 < b_ref ∧
      ∀ β : ℝ, b_ref ≤ β →
        let s : ℝ := (d : ℝ) / 2
        let err : ℝ := WindowSmoothing.scale d β
        let n : ℕ := WindowSmoothing.cut d β
        ∀ (Ξ : Type) [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
          (N : RwDir d → ℝ → Ξ → ℕ),
          (∀ e t, Measurable (N e t)) →
          (∀ e ξ, N e 0 ξ = 0) →
          (∀ e ξ, Monotone (fun t => N e t ξ)) →
          (∀ (k_n : ℕ) (e : Fin k_n → RwDir d) (a b : Fin k_n → ℝ) (k : Fin k_n → ℕ),
            (∀ i, 0 ≤ a i ∧ a i < b i) →
            (∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) →
            (ν {ξ | ∀ i, N (e i) (b i) ξ - N (e i) (a i) ξ = k i}).toReal =
              ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)) →
          ∀ (T : Finset (Lat d)), T.card ≤ m → ∀ x y : Lat d,
            Summable (fun i : ℕ => (ν {ξ | rwPos N x ξ (((i : ℝ) + 1) * β) = y}).toReal) ∧
            (∑' i : ℕ, (ν {ξ | rwPos N x ξ (((i : ℝ) + 1) * β) = y}).toReal) -
              (∑ j ∈ Finset.Icc 1 (2 * n), (ν (GoodBridge N T x y β j)).toReal) ≤
              C_ref * β ^ (-s) * err := by
  have hd3R : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  set s : ℝ := (d : ℝ) / 2
  have hs_gt1 : 1 < s := by dsimp only [s]; linarith
  have hζ_sum : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (-s)) := TothGreen.powers (by linarith)
  set ζs : ℝ := ∑' k : ℕ, ((k : ℝ) + 1) ^ (-s)
  have hζ_nn : 0 ≤ ζs := tsum_nonneg fun _ => by positivity
  obtain ⟨M_win, hMwin_pos, hWin⟩ := WindowSmoothing.window_sum d hd3
  obtain ⟨b_dec, hbdec_gt1, hDec⟩ := WindowSmoothing.exponential_decay d (ξ := (1 / 2 : ℝ)) (by norm_num)
  set C_pair : ℝ := (5 : ℝ) ^ d * (2 : ℝ) ^ s * (1 + 8 * (d : ℝ) * (4 / 3 : ℝ) ^ (2 * s))
  set C_tail : ℝ := (2 : ℝ) ^ (s - 1) / (s - 1)
  set C_mid : ℝ := (m : ℝ) * ζs ^ 2
  set C_col : ℝ := C_pair * (2 : ℝ) ^ (s + 1) * ζs * M_win
  set C_ref : ℝ := C_tail + C_mid + C_col + 1
  set b_ref : ℝ := max b_dec 4
  refine ⟨C_ref, b_ref, by positivity, lt_of_lt_of_le hbdec_gt1 (le_max_left _ _), fun β hβ => ?_⟩
  intro s' err n Ξ _ ν _ N hMeas hZero hMono hPois T hTcard x y
  have hβ_dec : b_dec ≤ β := (le_max_left _ _).trans hβ
  have hβ4 : 4 ≤ β := (le_max_right _ _).trans hβ
  have hβ1 : 1 ≤ β := by linarith
  have hβ_pos : 0 < β := by linarith
  obtain ⟨hlog_ge1, _⟩ := hDec β hβ_dec
  have hn_pos : 1 ≤ n := (WindowSmoothing.cut_le hβ1).1
  have hker_eq : ∀ i : ℕ, (ν {ξ | rwPos N x ξ (((i : ℝ) + 1) * β) = y}).toReal =
      TothGreen.kernel (((i : ℝ) + 1) * β) (y - x) := fun i =>
    rw_prob_eq_kernel ν N hMeas hZero hMono hPois x y (by positivity)
  have hker_bd : ∀ i : ℕ, TothGreen.kernel (((i : ℝ) + 1) * β) (y - x) ≤
      β ^ (-s) * ((i : ℝ) + 1) ^ (-s) := fun i => by
    have h1 : 1 ≤ ((i : ℝ) + 1) * β := by nlinarith only [hβ1, Nat.cast_nonneg (α := ℝ) i]
    have hle := TothGreen.kernel_le h1 (y - x)
    rw [show -(d : ℝ) / 2 = -s by dsimp only [s]; ring, Real.mul_rpow (by positivity) hβ_pos.le] at hle
    exact hle.trans_eq (mul_comm _ _)
  have hSumm : Summable (fun i : ℕ => (ν {ξ | rwPos N x ξ (((i : ℝ) + 1) * β) = y}).toReal) := by
    simp_rw [hker_eq]
    exact Summable.of_nonneg_of_le (fun i => TothGreen.kernel_nn (by positivity) _) hker_bd
      (hζ_sum.mul_left _)
  refine ⟨hSumm, ?_⟩
  have hsplit_tsum : (∑' i : ℕ, (ν {ξ | rwPos N x ξ (((i : ℝ) + 1) * β) = y}).toReal) =
      (∑ j ∈ Finset.Icc 1 (2 * n), (ν {ξ | rwPos N x ξ ((j : ℝ) * β) = y}).toReal) +
      (∑' k : ℕ, (ν {ξ | rwPos N x ξ ((((2 * n + k : ℕ) : ℝ) + 1) * β) = y}).toReal) := by
    have h1 := (hSumm.sum_add_tsum_nat_add (2 * n)).symm
    rw [h1]; congr 1
    · refine Finset.sum_bij (fun i _ => i + 1) (fun i hi => by
          rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega)
        (fun _ _ _ _ h => by omega)
        (fun j hj => ⟨j - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega), by
          rw [Finset.mem_Icc] at hj; omega⟩)
        (fun i _ => by push_cast; rfl)
    · refine tsum_congr fun k => by push_cast; ring_nf
  have hTail : (∑' k : ℕ, (ν {ξ | rwPos N x ξ ((((2 * n + k : ℕ) : ℝ) + 1) * β) = y}).toReal) ≤
      C_tail * β ^ (-s) * err := by
    have htsum_tail : (∑' k : ℕ, (ν {ξ | rwPos N x ξ ((((2 * n + k : ℕ) : ℝ) + 1) * β) = y}).toReal) ≤
        β ^ (-s) * ∑' k : ℕ, (((2 * n + k : ℕ) : ℝ) + 1) ^ (-s) := by
      rw [← tsum_mul_left]
      have hsL : Summable (fun k : ℕ => (ν {ξ | rwPos N x ξ ((((2 * n + k : ℕ) : ℝ) + 1) * β) = y}).toReal) := by
        have h := (summable_nat_add_iff (2 * n)).mpr hSumm
        exact h.congr fun k => by rw [Nat.add_comm]
      have hsR : Summable (fun k : ℕ => β ^ (-s) * (((2 * n + k : ℕ) : ℝ) + 1) ^ (-s)) := by
        have h := ((summable_nat_add_iff (2 * n)).mpr hζ_sum).mul_left (β ^ (-s))
        exact h.congr fun k => by rw [Nat.add_comm]
      exact Summable.tsum_le_tsum (fun k => by rw [hker_eq]; exact hker_bd (2 * n + k)) hsL hsR
    have hsum_int := tail_rpow_sum_le hs_gt1 hn_pos hζ_sum
    have hscale := (WindowSmoothing.scale_bounds hd3 hβ1 hlog_ge1).2
    calc _ ≤ β ^ (-s) * ((n : ℝ) ^ (1 - s) / (s - 1)) := htsum_tail.trans (mul_le_mul_of_nonneg_left hsum_int (by positivity))
      _ ≤ β ^ (-s) * (((2 : ℝ) ^ (s - 1) * err) / (s - 1)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hscale (by linarith)) (by positivity)
      _ = C_tail * β ^ (-s) * err := by dsimp only [C_tail]; ring
  have hMid_sum : (∑ j ∈ Finset.Icc 1 (2 * n),
        (m : ℝ) * β ^ (-2 * s) * ∑ k ∈ Finset.Ioo 0 j, (k : ℝ) ^ (-s) * ((j - k : ℕ) : ℝ) ^ (-s)) ≤
      C_mid * β ^ (-s) * err := by
    have hdbl : (∑ j ∈ Finset.Icc 1 (2 * n), ∑ k ∈ Finset.Ioo 0 j, (k : ℝ) ^ (-s) * ((j - k : ℕ) : ℝ) ^ (-s)) ≤
        ζs ^ 2 := by
      have hsub_prod : (∑ j ∈ Finset.Icc 1 (2 * n), ∑ k ∈ Finset.Ioo 0 j, (k : ℝ) ^ (-s) * ((j - k : ℕ) : ℝ) ^ (-s)) ≤
          (∑ k ∈ Finset.Icc 1 (2 * n), (k : ℝ) ^ (-s)) * (∑ r ∈ Finset.Icc 1 (2 * n), (r : ℝ) ^ (-s)) := by
        rw [Finset.sum_mul]
        have hswap : (∑ j ∈ Finset.Icc 1 (2 * n), ∑ k ∈ Finset.Ioo 0 j, (k : ℝ) ^ (-s) * ((j - k : ℕ) : ℝ) ^ (-s)) =
            ∑ k ∈ Finset.Icc 1 (2 * n), ∑ j ∈ Finset.Ioc k (2 * n), (k : ℝ) ^ (-s) * ((j - k : ℕ) : ℝ) ^ (-s) := by
          have h1 : ∀ j ∈ Finset.Icc 1 (2 * n),
              (∑ k ∈ Finset.Ioo 0 j, (k : ℝ) ^ (-s) * ((j - k : ℕ) : ℝ) ^ (-s)) =
              ∑ k ∈ Finset.Icc 1 (2 * n), if k < j then (k : ℝ) ^ (-s) * ((j - k : ℕ) : ℝ) ^ (-s) else 0 := fun j hj => by
            rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext k; simp only [Finset.mem_Ioo, Finset.mem_filter, Finset.mem_Icc]
            have := (Finset.mem_Icc.mp hj).2; omega
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext j; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
          have := (Finset.mem_Icc.mp hk).1; omega
        rw [hswap]
        refine Finset.sum_le_sum fun k _ => ?_
        have hbij : (∑ j ∈ Finset.Ioc k (2 * n), (k : ℝ) ^ (-s) * ((j - k : ℕ) : ℝ) ^ (-s)) =
            ∑ r ∈ Finset.Icc 1 (2 * n - k), (k : ℝ) ^ (-s) * (r : ℝ) ^ (-s) := by
          refine Finset.sum_bij (fun j _ => j - k)
            (fun j hj => by rw [Finset.mem_Ioc] at hj; rw [Finset.mem_Icc]; omega)
            (fun j₁ h₁ j₂ h₂ h => by rw [Finset.mem_Ioc] at h₁ h₂; omega)
            (fun r hr => ⟨k + r, Finset.mem_Ioc.mpr (by rw [Finset.mem_Icc] at hr; omega), by omega⟩)
            (fun _ _ => rfl)
        rw [hbij, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.sub_le (2 * n) k))
            (fun _ _ _ => by positivity)) (by positivity)
      have hIcc_le : (∑ k ∈ Finset.Icc 1 (2 * n), (k : ℝ) ^ (-s)) ≤ ζs := by
        have hbij : (∑ k ∈ Finset.Icc 1 (2 * n), (k : ℝ) ^ (-s)) =
            ∑ i ∈ Finset.range (2 * n), ((i : ℝ) + 1) ^ (-s) := by
          refine Finset.sum_bij (fun k _ => k - 1)
            (fun k hk => Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega))
            (fun k₁ h₁ k₂ h₂ h => by rw [Finset.mem_Icc] at h₁ h₂; omega)
            (fun i hi => ⟨i + 1, Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hi; omega), by omega⟩)
            (fun k hk => by
              have h1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
              have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel h1
              rw [hcast])
        rw [hbij]; exact hζ_sum.sum_le_tsum _ (fun _ _ => by positivity)
      calc _ ≤ ζs * ζs := hsub_prod.trans (mul_le_mul hIcc_le hIcc_le (Finset.sum_nonneg fun _ _ => by positivity) hζ_nn)
        _ = ζs ^ 2 := (sq ζs).symm
    have hβ2s_le : β ^ (-2 * s) ≤ β ^ (-s) * err := by
      have hscale := WindowSmoothing.scale_product d hd3 hβ1 hlog_ge1
      have heq : -2 * s = -(d : ℝ) := by dsimp only [s]; ring
      rw [heq]
      exact (le_mul_of_one_le_left (by positivity) hβ1).trans hscale
    rw [← Finset.mul_sum]
    calc _ ≤ (m : ℝ) * β ^ (-2 * s) * ζs ^ 2 := mul_le_mul_of_nonneg_left hdbl (by positivity)
      _ = C_mid * β ^ (-2 * s) := by dsimp only [C_mid]; ring
      _ ≤ C_mid * (β ^ (-s) * err) := mul_le_mul_of_nonneg_left hβ2s_le (by positivity)
      _ = _ := by ring
  have hCol_sum : (∑ j ∈ Finset.Icc 1 (2 * n),
        C_pair * (2 : ℝ) ^ (s + 1) * ζs * β ^ (1 - 2 * s) * (j : ℝ) ^ (1 - s)) ≤
      C_col * β ^ (-s) * err := by
    have hβ_split : β ^ (1 - 2 * s) = β ^ (-s) * β ^ (1 - s) := by
      rw [← Real.rpow_add hβ_pos]; congr 1; ring
    rw [← Finset.mul_sum, hβ_split]
    have hwin := hWin β hβ1 hlog_ge1
    calc C_pair * (2 : ℝ) ^ (s + 1) * ζs * (β ^ (-s) * β ^ (1 - s)) *
            ∑ j ∈ Finset.Icc 1 (2 * n), (j : ℝ) ^ (1 - s)
        = (C_pair * (2 : ℝ) ^ (s + 1) * ζs * β ^ (-s)) *
            (β ^ (1 - s) * WindowSmoothing.partialSum s (2 * n)) := by unfold WindowSmoothing.partialSum; ring
      _ ≤ (C_pair * (2 : ℝ) ^ (s + 1) * ζs * β ^ (-s)) * (M_win * err) :=
          mul_le_mul_of_nonneg_left hwin (by positivity)
      _ = C_col * β ^ (-s) * err := by dsimp only [C_col]; ring
  have hFinite_diff : (∑ j ∈ Finset.Icc 1 (2 * n), (ν {ξ | rwPos N x ξ ((j : ℝ) * β) = y}).toReal) -
        (∑ j ∈ Finset.Icc 1 (2 * n), (ν (GoodBridge N T x y β j)).toReal) ≤
      (C_mid + C_col) * β ^ (-s) * err := by
    rw [← Finset.sum_sub_distrib]
    have h1 := (Finset.sum_le_sum (s := Finset.Icc 1 (2 * n)) fun j hj =>
      ref_bridge_diff_j_le ν N hMeas hZero hMono hPois hβ4 hζ_sum T hTcard x y (Finset.mem_Icc.mp hj).1).trans_eq
      (Finset.sum_add_distrib)
    linarith [h1, hMid_sum, hCol_sum]
  have hC_le : (C_tail + C_mid + C_col) * β ^ (-s) * err ≤ C_ref * β ^ (-s) * err := by
    have herr_nn : 0 ≤ err := (Real.rpow_nonneg hβ_pos.le _).trans (WindowSmoothing.scale_bounds hd3 hβ1 hlog_ge1).1
    have hle : C_tail + C_mid + C_col ≤ C_ref := by dsimp only [C_ref]; linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity)) herr_nn
  linarith [hsplit_tsum, hTail, hFinite_diff, hC_le]

end RefWalkCollision

end TothCapstone

end
