import Mathlib

theorem Conjectures.Goldbach.MsxxTentVonmangoldtBound : (by
  classical
  exact ∀ n : ℕ,
    let W (u : ℝ) := max 0 (1 - 6 * |u - 1 / 2|)
    let L : ℕ → ℝ := ArithmeticFunction.vonMangoldt
    let A (n : ℕ) := (∑ j ∈ (Finset.Ico 1 n).filter (fun j => Nat.Coprime j n),
      L j * L (n - j) * W ((j : ℝ) / n) ^ 2) / (n : ℝ)
    0 ≤ A n ∧ A n ≤ (Real.log n) ^ 2) := by
  intro n
  dsimp only
  have hLnn : ∀ m : ℕ, 0 ≤ ArithmeticFunction.vonMangoldt m := by
    intro m
    rw [ArithmeticFunction.vonMangoldt_apply]
    split_ifs with hm
    · apply Real.log_nonneg
      have h2 : 2 ≤ m := hm.two_le
      have hprime : (Nat.minFac m).Prime := Nat.minFac_prime (by omega)
      exact_mod_cast hprime.pos
    · exact le_refl 0
  have hLle : ∀ m : ℕ, m ≤ n → 1 < n →
      ArithmeticFunction.vonMangoldt m ≤ Real.log n := by
    intro m hm hn
    rw [ArithmeticFunction.vonMangoldt_apply]
    split_ifs with hpp
    · have h2 : 2 ≤ m := hpp.two_le
      have hmin : Nat.minFac m ≤ m := Nat.minFac_le (by omega)
      have hprime : (Nat.minFac m).Prime := Nat.minFac_prime (by omega)
      apply Real.log_le_log (by exact_mod_cast hprime.pos)
      exact_mod_cast hmin.trans hm
    · exact Real.log_nonneg (by exact_mod_cast hn.le)
  by_cases hn : n ≤ 1
  · interval_cases n <;> simp
  · push_neg at hn
    have hlognn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn.le)
    have hW : ∀ u : ℝ, 0 ≤ max 0 (1 - 6 * |u - 1 / 2|) ∧
        max 0 (1 - 6 * |u - 1 / 2|) ≤ 1 := by
      intro u
      constructor
      · exact le_max_left _ _
      · apply max_le (by norm_num)
        have : 0 ≤ 6 * |u - 1 / 2| := by positivity
        linarith
    have htermnn : ∀ j ∈ (Finset.Ico 1 n).filter (fun j => Nat.Coprime j n),
        0 ≤ ArithmeticFunction.vonMangoldt j * ArithmeticFunction.vonMangoldt (n - j) *
          max 0 (1 - 6 * |(j : ℝ) / n - 1 / 2|) ^ 2 := by
      intro j _
      exact mul_nonneg (mul_nonneg (hLnn j) (hLnn (n - j))) (by positivity)
    have htermle : ∀ j ∈ (Finset.Ico 1 n).filter (fun j => Nat.Coprime j n),
        ArithmeticFunction.vonMangoldt j * ArithmeticFunction.vonMangoldt (n - j) *
          max 0 (1 - 6 * |(j : ℝ) / n - 1 / 2|) ^ 2 ≤ (Real.log n) ^ 2 := by
      intro j hj
      rw [Finset.mem_filter, Finset.mem_Ico] at hj
      have hj1 : ArithmeticFunction.vonMangoldt j ≤ Real.log n :=
        hLle j hj.1.2.le hn
      have hj2 : ArithmeticFunction.vonMangoldt (n - j) ≤ Real.log n :=
        hLle (n - j) (Nat.sub_le n j) hn
      have hw := hW ((j : ℝ) / n)
      have hw2 : max 0 (1 - 6 * |(j : ℝ) / n - 1 / 2|) ^ 2 ≤ 1 := by
        apply pow_le_one₀ hw.1 hw.2
      calc ArithmeticFunction.vonMangoldt j * ArithmeticFunction.vonMangoldt (n - j) *
              max 0 (1 - 6 * |(j : ℝ) / n - 1 / 2|) ^ 2
          ≤ Real.log n * Real.log n * 1 := by
            apply mul_le_mul _ hw2 (by positivity)
            · exact mul_nonneg hlognn hlognn
            · exact mul_le_mul hj1 hj2 (hLnn (n - j)) hlognn
        _ = (Real.log n) ^ 2 := by ring
    have hsumnn : 0 ≤ ∑ j ∈ (Finset.Ico 1 n).filter (fun j => Nat.Coprime j n),
        ArithmeticFunction.vonMangoldt j * ArithmeticFunction.vonMangoldt (n - j) *
          max 0 (1 - 6 * |(j : ℝ) / n - 1 / 2|) ^ 2 :=
      Finset.sum_nonneg htermnn
    have hsumle : (∑ j ∈ (Finset.Ico 1 n).filter (fun j => Nat.Coprime j n),
        ArithmeticFunction.vonMangoldt j * ArithmeticFunction.vonMangoldt (n - j) *
          max 0 (1 - 6 * |(j : ℝ) / n - 1 / 2|) ^ 2) ≤
        (n : ℝ) * (Real.log n) ^ 2 := by
      calc (∑ j ∈ (Finset.Ico 1 n).filter (fun j => Nat.Coprime j n),
            ArithmeticFunction.vonMangoldt j * ArithmeticFunction.vonMangoldt (n - j) *
              max 0 (1 - 6 * |(j : ℝ) / n - 1 / 2|) ^ 2)
          ≤ ((Finset.Ico 1 n).filter (fun j => Nat.Coprime j n)).card •
              (Real.log n) ^ 2 :=
            Finset.sum_le_card_nsmul _ _ _ htermle
        _ ≤ (n : ℝ) * (Real.log n) ^ 2 := by
            rw [nsmul_eq_mul]
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have hcard : ((Finset.Ico 1 n).filter (fun j => Nat.Coprime j n)).card ≤ n := by
              calc ((Finset.Ico 1 n).filter (fun j => Nat.Coprime j n)).card
                  ≤ (Finset.Ico 1 n).card := Finset.card_filter_le _ _
                _ = n - 1 := by simp
                _ ≤ n := Nat.sub_le n 1
            exact_mod_cast hcard
    constructor
    · exact div_nonneg hsumnn (by positivity)
    · rw [div_le_iff₀ (by exact_mod_cast hn.trans' (by norm_num : (0 : ℕ) < 1))]
      calc (∑ j ∈ (Finset.Ico 1 n).filter (fun j => Nat.Coprime j n),
            ArithmeticFunction.vonMangoldt j * ArithmeticFunction.vonMangoldt (n - j) *
              max 0 (1 - 6 * |(j : ℝ) / n - 1 / 2|) ^ 2)
          ≤ (n : ℝ) * (Real.log n) ^ 2 := hsumle
        _ = (Real.log n) ^ 2 * (n : ℝ) := by ring
