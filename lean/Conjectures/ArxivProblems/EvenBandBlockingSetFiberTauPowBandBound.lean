import Mathlib

theorem EvenBandFiberCapAux27 : ∀ m d : ℕ, 43 ^ m ≤ 2 ^ d + 1 →
    27 * m ≤ 5 * d + 4 := by
  intro m d h43
  by_contra hcon
  push_neg at hcon
  have hmpos : 0 < m := by omega
  have hlt : (2 : ℕ) ^ (27 * m) < 43 ^ (5 * m) := by
    calc (2 : ℕ) ^ (27 * m) = (2 ^ 27) ^ m := by rw [pow_mul]
      _ < (43 ^ 5) ^ m :=
          Nat.pow_lt_pow_left (by norm_num) (by omega : m ≠ 0)
      _ = 43 ^ (5 * m) := by rw [← pow_mul]
  have hle1 : 43 ^ (5 * m) ≤ (2 ^ d + 1) ^ 5 := by
    calc 43 ^ (5 * m) = (43 ^ m) ^ 5 := by
          rw [← pow_mul]
          congr 1
          ring
      _ ≤ (2 ^ d + 1) ^ 5 := Nat.pow_le_pow_left h43 5
  have hle2 : (2 ^ d + 1) ^ 5 ≤ 2 ^ (5 * d + 5) := by
    calc (2 ^ d + 1) ^ 5 ≤ (2 ^ (d + 1)) ^ 5 := by
          apply Nat.pow_le_pow_left _ 5
          rw [pow_succ]
          have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
          omega
      _ = 2 ^ (5 * d + 5) := by
          rw [← pow_mul]
          congr 1
          ring
  have hle3 : 2 ^ (5 * d + 5) ≤ 2 ^ (27 * m) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem EvenBandFiberCapAux65 : ∀ m d : ℕ, 43 ^ m ≤ 2 ^ d + 1 →
    65 * m ≤ 12 * d + 11 := by
  intro m d h43
  by_contra hcon
  push_neg at hcon
  have hmpos : 0 < m := by omega
  have hlt : (2 : ℕ) ^ (65 * m) < 43 ^ (12 * m) := by
    calc (2 : ℕ) ^ (65 * m) = (2 ^ 65) ^ m := by rw [pow_mul]
      _ < (43 ^ 12) ^ m :=
          Nat.pow_lt_pow_left (by norm_num) (by omega : m ≠ 0)
      _ = 43 ^ (12 * m) := by rw [← pow_mul]
  have hle1 : 43 ^ (12 * m) ≤ (2 ^ d + 1) ^ 12 := by
    calc 43 ^ (12 * m) = (43 ^ m) ^ 12 := by
          rw [← pow_mul]
          congr 1
          ring
      _ ≤ (2 ^ d + 1) ^ 12 := Nat.pow_le_pow_left h43 12
  have hle2 : (2 ^ d + 1) ^ 12 ≤ 2 ^ (12 * d + 12) := by
    calc (2 ^ d + 1) ^ 12 ≤ (2 ^ (d + 1)) ^ 12 := by
          apply Nat.pow_le_pow_left _ 12
          rw [pow_succ]
          have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
          omega
      _ = 2 ^ (12 * d + 12) := by
          rw [← pow_mul]
          congr 1
          ring
  have hle3 : 2 ^ (12 * d + 12) ≤ 2 ^ (65 * m) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem EvenBandFiberCapAuxPow : ∀ C m d a b : ℕ, 0 < a → 0 < b →
    C ^ m ≤ 2 ^ d + 1 → 2 ^ a < C ^ b → a * m ≤ b * d + (b - 1) := by
  intro C m d a b ha hb hC hlt0
  by_contra hcon
  push_neg at hcon
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simp at hcon
    · exact hmpos
  have hlt : (2 : ℕ) ^ (a * m) < C ^ (b * m) := by
    calc (2 : ℕ) ^ (a * m) = (2 ^ a) ^ m := by rw [pow_mul]
      _ < (C ^ b) ^ m :=
          Nat.pow_lt_pow_left hlt0 (by omega : m ≠ 0)
      _ = C ^ (b * m) := by rw [← pow_mul]
  have hle1 : C ^ (b * m) ≤ (2 ^ d + 1) ^ b := by
    calc C ^ (b * m) = (C ^ m) ^ b := by
          rw [← pow_mul]
          congr 1
          ring
      _ ≤ (2 ^ d + 1) ^ b := Nat.pow_le_pow_left hC b
  have hle2 : (2 ^ d + 1) ^ b ≤ 2 ^ (b * d + b) := by
    calc (2 ^ d + 1) ^ b ≤ (2 ^ (d + 1)) ^ b := by
          apply Nat.pow_le_pow_left _ b
          rw [pow_succ]
          have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
          omega
      _ = 2 ^ (b * d + b) := by
          rw [← pow_mul]
          congr 1
          ring
  have hle3 : 2 ^ (b * d + b) ≤ 2 ^ (a * m) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem EvenBandFiberCapAuxSlope : ∀ m d : ℕ,
    d % 6 = 1 ∨ d % 6 = 5 → 43 ^ m ≤ 2 ^ d + 1 →
    (2 * d + 1) ^ m ≤ 2 ^ d + 1 →
    7 * m ≤ d + 6 ∧ 15 * m ≤ 2 * d + 17 ∧ 8 * m ≤ d + 13 := by
  intro m d hres h43 h2d
  have hbase : ∀ C : ℕ, C ≤ 2 * d + 1 → C ^ m ≤ 2 ^ d + 1 :=
    fun C hC => le_trans (Nat.pow_le_pow_left hC m) h2d
  by_cases h1 : d < 32
  · have h := EvenBandFiberCapAux27 m d h43
    clear h43 h2d hbase
    interval_cases d <;> omega
  by_cases h2 : d < 40
  · have h := EvenBandFiberCapAuxPow 65 m d 12 2 (by norm_num)
      (by norm_num) (hbase 65 (by omega)) (by norm_num)
    clear h43 h2d hbase
    refine ⟨?_, ?_, ?_⟩ <;> rcases hres with hres | hres <;> omega
  by_cases h3 : d < 48
  · have h := EvenBandFiberCapAuxPow 81 m d 19 3 (by norm_num)
      (by norm_num) (hbase 81 (by omega)) (by norm_num)
    clear h43 h2d hbase
    interval_cases d <;> omega
  by_cases h4 : d < 64
  · have h := EvenBandFiberCapAuxPow 97 m d 13 2 (by norm_num)
      (by norm_num) (hbase 97 (by omega)) (by norm_num)
    clear h43 h2d hbase
    interval_cases d <;> omega
  by_cases h5 : d < 100
  · have h := EvenBandFiberCapAuxPow 129 m d 14 2 (by norm_num)
      (by norm_num) (hbase 129 (by omega)) (by norm_num)
    clear h43 h2d hbase
    refine ⟨?_, ?_, ?_⟩ <;> rcases hres with hres | hres <;> omega
  by_cases h6 : d < 200
  · have h := EvenBandFiberCapAuxPow 201 m d 15 2 (by norm_num)
      (by norm_num) (hbase 201 (by omega)) (by norm_num)
    clear h43 h2d hbase
    refine ⟨?_, ?_, ?_⟩ <;> rcases hres with hres | hres <;> omega
  by_cases h7 : d < 500
  · have h := EvenBandFiberCapAuxPow 401 m d 17 2 (by norm_num)
      (by norm_num) (hbase 401 (by omega)) (by norm_num)
    clear h43 h2d hbase
    refine ⟨?_, ?_, ?_⟩ <;> rcases hres with hres | hres <;> omega
  by_cases h8 : d < 1000
  · have h := EvenBandFiberCapAuxPow 1001 m d 19 2 (by norm_num)
      (by norm_num) (hbase 1001 (by omega)) (by norm_num)
    omega
  · have h := EvenBandFiberCapAuxPow 2001 m d 21 2 (by norm_num)
      (by norm_num) (hbase 2001 (by omega)) (by norm_num)
    clear h43 h2d hbase
    refine ⟨?_, ?_, ?_⟩ <;> rcases hres with hres | hres <;> omega

theorem EvenBandFiberCapAuxTerm : ∀ Y a d : ℕ, 0 < a → a < d →
    Y / (2 * d) ≤ Y / (2 * a) := by
  intro Y a d ha had
  have h1 : Y / (2 * d) * (2 * d) ≤ Y := Nat.div_mul_le_self Y (2 * d)
  have h2 : Y / (2 * d) * (2 * a) ≤ Y / (2 * d) * (2 * d) :=
    Nat.mul_le_mul_left (Y / (2 * d)) (by omega)
  exact (Nat.le_div_iff_mul_le (by omega : 0 < 2 * a)).mpr (le_trans h2 h1)

theorem EvenBandFiberCapAuxBandSlope : ∀ (D : Finset ℕ) (Y a b : ℕ),
    0 < a →
    (D.filter (fun d => a < d ∧ d ≤ b)).card ≤ (b - a) / 3 + 1 →
    (∑ d ∈ D.filter (fun d => a < d ∧ d ≤ b), min (min (Y / (2 * d)) (Nat.sqrt (Y / 10))) (min ((d + 6) / 7) (min ((2 * d + 17) / 15) ((d + 13) / 8)))) ≤
      ((b - a) / 3 + 1) * min (Y / (2 * a)) (min ((b + 6) / 7) (min ((2 * b + 17) / 15) ((b + 13) / 8))) := by
  intro D Y a b ha hcount
  apply le_trans _ (Nat.mul_le_mul_right
    (min (Y / (2 * a)) (min ((b + 6) / 7) (min ((2 * b + 17) / 15) ((b + 13) / 8)))) hcount)
  calc (∑ d ∈ D.filter (fun d => a < d ∧ d ≤ b), min (min (Y / (2 * d)) (Nat.sqrt (Y / 10))) (min ((d + 6) / 7) (min ((2 * d + 17) / 15) ((d + 13) / 8))))
      ≤ ∑ _d ∈ D.filter (fun d => a < d ∧ d ≤ b),
          min (Y / (2 * a)) (min ((b + 6) / 7) (min ((2 * b + 17) / 15) ((b + 13) / 8))) := by
        apply Finset.sum_le_sum
        intro d hd
        have had : a < d := (Finset.mem_filter.mp hd).2.1
        have hdb : d ≤ b := (Finset.mem_filter.mp hd).2.2
        apply le_min
        · exact le_trans (le_trans (min_le_left _ _) (min_le_left _ _))
            (EvenBandFiberCapAuxTerm Y a d ha had)
        · apply le_min
          · exact le_trans (le_trans (min_le_right _ _) (min_le_left _ _))
              (Nat.div_le_div_right (by omega))
          · apply le_min
            · exact le_trans (le_trans (min_le_right _ _)
                (le_trans (min_le_right _ _) (min_le_left _ _)))
                (Nat.div_le_div_right (by omega))
            · exact le_trans (le_trans (min_le_right _ _)
                (le_trans (min_le_right _ _) (min_le_right _ _)))
                (Nat.div_le_div_right (by omega))
    _ = (D.filter (fun d => a < d ∧ d ≤ b)).card *
          min (Y / (2 * a)) (min ((b + 6) / 7) (min ((2 * b + 17) / 15) ((b + 13) / 8))) := by
        rw [Finset.sum_const, smul_eq_mul]

theorem EvenBandFiberCapAuxLowSlope : ∀ (D : Finset ℕ) (Y u : ℕ),
    (D.filter (fun d => d ≤ u)).card ≤ u / 3 - 1 →
    (∑ d ∈ D.filter (fun d => d ≤ u), min (min (Y / (2 * d)) (Nat.sqrt (Y / 10))) (min ((d + 6) / 7) (min ((2 * d + 17) / 15) ((d + 13) / 8)))) ≤
      (u / 3 - 1) * min (Nat.sqrt (Y / 10)) (min ((u + 6) / 7) (min ((2 * u + 17) / 15) ((u + 13) / 8))) := by
  intro D Y u hcount
  apply le_trans _ (Nat.mul_le_mul_right
    (min (Nat.sqrt (Y / 10)) (min ((u + 6) / 7) (min ((2 * u + 17) / 15) ((u + 13) / 8)))) hcount)
  calc (∑ d ∈ D.filter (fun d => d ≤ u), min (min (Y / (2 * d)) (Nat.sqrt (Y / 10))) (min ((d + 6) / 7) (min ((2 * d + 17) / 15) ((d + 13) / 8))))
      ≤ ∑ _d ∈ D.filter (fun d => d ≤ u),
          min (Nat.sqrt (Y / 10)) (min ((u + 6) / 7) (min ((2 * u + 17) / 15) ((u + 13) / 8))) := by
        apply Finset.sum_le_sum
        intro d hd
        have hdu : d ≤ u := (Finset.mem_filter.mp hd).2
        apply le_min
        · exact le_trans (min_le_left _ _) (min_le_right _ _)
        · apply le_min
          · exact le_trans (le_trans (min_le_right _ _) (min_le_left _ _))
              (Nat.div_le_div_right (by omega))
          · apply le_min
            · exact le_trans (le_trans (min_le_right _ _)
                (le_trans (min_le_right _ _) (min_le_left _ _)))
                (Nat.div_le_div_right (by omega))
            · exact le_trans (le_trans (min_le_right _ _)
                (le_trans (min_le_right _ _) (min_le_right _ _)))
                (Nat.div_le_div_right (by omega))
    _ = (D.filter (fun d => d ≤ u)).card *
          min (Nat.sqrt (Y / 10)) (min ((u + 6) / 7) (min ((2 * u + 17) / 15) ((u + 13) / 8))) := by
        rw [Finset.sum_const, smul_eq_mul]

theorem EvenBandFiberCapAuxRestSlope : ∀ (D : Finset ℕ) (Y x : ℕ),
    0 < x →
    (∑ d ∈ D.filter (fun d => x < d), min (min (Y / (2 * d)) (Nat.sqrt (Y / 10))) (min ((d + 6) / 7) (min ((2 * d + 17) / 15) ((d + 13) / 8)))) ≤
      D.card * (Y / (2 * x)) := by
  intro D Y x hx
  apply le_trans _ (Nat.mul_le_mul_right (Y / (2 * x))
    (Finset.card_filter_le D (fun d => x < d)))
  calc (∑ d ∈ D.filter (fun d => x < d), min (min (Y / (2 * d)) (Nat.sqrt (Y / 10))) (min ((d + 6) / 7) (min ((2 * d + 17) / 15) ((d + 13) / 8))))
      ≤ ∑ _d ∈ D.filter (fun d => x < d), Y / (2 * x) := by
        apply Finset.sum_le_sum
        intro d hd
        have hxd : x < d := (Finset.mem_filter.mp hd).2
        exact le_trans (le_trans (min_le_left _ _) (min_le_left _ _))
          (EvenBandFiberCapAuxTerm Y x d hx hxd)
    _ = (D.filter (fun d => x < d)).card * (Y / (2 * x)) := by
        rw [Finset.sum_const, smul_eq_mul]

theorem EvenBandFiberCapAuxBand : ∀ (D : Finset ℕ) (Y a b : ℕ), 0 < a →
    (D.filter (fun d => a < d ∧ d ≤ b)).card ≤ (b - a) / 3 + 1 →
    (∑ d ∈ D.filter (fun d => a < d ∧ d ≤ b), min (min (Y / (2 * d)) (Nat.sqrt (Y / 10))) (min ((5 * d + 4) / 27) ((12 * d + 11) / 65))) ≤
      ((b - a) / 3 + 1) * min (Y / (2 * a)) (min ((5 * b + 4) / 27) ((12 * b + 11) / 65)) := by
  intro D Y a b ha hcount
  apply le_trans _ (Nat.mul_le_mul_right
    (min (Y / (2 * a)) (min ((5 * b + 4) / 27) ((12 * b + 11) / 65))) hcount)
  calc (∑ d ∈ D.filter (fun d => a < d ∧ d ≤ b), min (min (Y / (2 * d)) (Nat.sqrt (Y / 10))) (min ((5 * d + 4) / 27) ((12 * d + 11) / 65)))
      ≤ ∑ _d ∈ D.filter (fun d => a < d ∧ d ≤ b),
          min (Y / (2 * a)) (min ((5 * b + 4) / 27) ((12 * b + 11) / 65)) := by
        apply Finset.sum_le_sum
        intro d hd
        have had : a < d := (Finset.mem_filter.mp hd).2.1
        have hdb : d ≤ b := (Finset.mem_filter.mp hd).2.2
        apply le_min
        · exact le_trans (le_trans (min_le_left _ _) (min_le_left _ _))
            (EvenBandFiberCapAuxTerm Y a d ha had)
        · apply le_min
          · exact le_trans (le_trans (min_le_right _ _) (min_le_left _ _))
              (Nat.div_le_div_right (by omega))
          · exact le_trans (le_trans (min_le_right _ _) (min_le_right _ _))
              (Nat.div_le_div_right (by omega))
    _ = (D.filter (fun d => a < d ∧ d ≤ b)).card *
          min (Y / (2 * a)) (min ((5 * b + 4) / 27) ((12 * b + 11) / 65)) := by
        rw [Finset.sum_const, smul_eq_mul]

theorem EvenBandFiberCapAuxLow : ∀ (D : Finset ℕ) (Y u : ℕ),
    (D.filter (fun d => d ≤ u)).card ≤ u / 3 - 1 →
    (∑ d ∈ D.filter (fun d => d ≤ u), min (min (Y / (2 * d)) (Nat.sqrt (Y / 10))) (min ((5 * d + 4) / 27) ((12 * d + 11) / 65))) ≤
      (u / 3 - 1) * min (Nat.sqrt (Y / 10)) (min ((5 * u + 4) / 27) ((12 * u + 11) / 65)) := by
  intro D Y u hcount
  apply le_trans _ (Nat.mul_le_mul_right
    (min (Nat.sqrt (Y / 10)) (min ((5 * u + 4) / 27) ((12 * u + 11) / 65))) hcount)
  calc (∑ d ∈ D.filter (fun d => d ≤ u), min (min (Y / (2 * d)) (Nat.sqrt (Y / 10))) (min ((5 * d + 4) / 27) ((12 * d + 11) / 65)))
      ≤ ∑ _d ∈ D.filter (fun d => d ≤ u),
          min (Nat.sqrt (Y / 10)) (min ((5 * u + 4) / 27) ((12 * u + 11) / 65)) := by
        apply Finset.sum_le_sum
        intro d hd
        have hdu : d ≤ u := (Finset.mem_filter.mp hd).2
        apply le_min
        · exact le_trans (min_le_left _ _) (min_le_right _ _)
        · apply le_min
          · exact le_trans (le_trans (min_le_right _ _) (min_le_left _ _))
              (Nat.div_le_div_right (by omega))
          · exact le_trans (le_trans (min_le_right _ _) (min_le_right _ _))
              (Nat.div_le_div_right (by omega))
    _ = (D.filter (fun d => d ≤ u)).card *
          min (Nat.sqrt (Y / 10)) (min ((5 * u + 4) / 27) ((12 * u + 11) / 65)) := by
        rw [Finset.sum_const, smul_eq_mul]

theorem EvenBandFiberCapAuxRest : ∀ (D : Finset ℕ) (Y x : ℕ), 0 < x →
    (∑ d ∈ D.filter (fun d => x < d), min (min (Y / (2 * d)) (Nat.sqrt (Y / 10))) (min ((5 * d + 4) / 27) ((12 * d + 11) / 65))) ≤
      D.card * (Y / (2 * x)) := by
  intro D Y x hx
  apply le_trans _ (Nat.mul_le_mul_right (Y / (2 * x))
    (Finset.card_filter_le D (fun d => x < d)))
  calc (∑ d ∈ D.filter (fun d => x < d), min (min (Y / (2 * d)) (Nat.sqrt (Y / 10))) (min ((5 * d + 4) / 27) ((12 * d + 11) / 65)))
      ≤ ∑ _d ∈ D.filter (fun d => x < d), Y / (2 * x) := by
        apply Finset.sum_le_sum
        intro d hd
        have hxd : x < d := (Finset.mem_filter.mp hd).2
        exact le_trans (le_trans (min_le_left _ _) (min_le_left _ _))
          (EvenBandFiberCapAuxTerm Y x d hx hxd)
    _ = (D.filter (fun d => x < d)).card * (Y / (2 * x)) := by
        rw [Finset.sum_const, smul_eq_mul]

theorem EvenBandFiberCapAuxSeven : ∀ (D : Finset ℕ)
    (Y p1 p2 p3 p4 p5 p6 p7 : ℕ), 0 < p1 → p1 ≤ p2 → p2 ≤ p3 → p3 ≤ p4 → p4 ≤ p5 → p5 ≤ p6 → p6 ≤ p7 →
    (∀ a b : ℕ, (D.filter (fun d => a < d ∧ d ≤ b)).card ≤
      (b - a) / 3 + 1) →
    (∀ u : ℕ, (D.filter (fun d => d ≤ u)).card ≤ u / 3 - 1) →
    (∑ d ∈ D, min (min (Y / (2 * d)) (Nat.sqrt (Y / 10))) (min ((5 * d + 4) / 27) ((12 * d + 11) / 65))) ≤
      (p1 / 3 - 1) * min (Nat.sqrt (Y / 10)) (min ((5 * p1 + 4) / 27) ((12 * p1 + 11) / 65)) +
        ((p2 - p1) / 3 + 1) * min (Y / (2 * p1)) (min ((5 * p2 + 4) / 27) ((12 * p2 + 11) / 65)) +
        ((p3 - p2) / 3 + 1) * min (Y / (2 * p2)) (min ((5 * p3 + 4) / 27) ((12 * p3 + 11) / 65)) +
        ((p4 - p3) / 3 + 1) * min (Y / (2 * p3)) (min ((5 * p4 + 4) / 27) ((12 * p4 + 11) / 65)) +
        ((p5 - p4) / 3 + 1) * min (Y / (2 * p4)) (min ((5 * p5 + 4) / 27) ((12 * p5 + 11) / 65)) +
        ((p6 - p5) / 3 + 1) * min (Y / (2 * p5)) (min ((5 * p6 + 4) / 27) ((12 * p6 + 11) / 65)) +
        ((p7 - p6) / 3 + 1) * min (Y / (2 * p6)) (min ((5 * p7 + 4) / 27) ((12 * p7 + 11) / 65)) +
        D.card * (Y / (2 * p7)) := by
  intro D Y p1 p2 p3 p4 p5 p6 p7 hp1 h12 h23 h34 h45 h56 h67
    hcount_interval hcount_low
  have heq_gt : ∀ a : ℕ, D.filter (fun d => ¬ d ≤ a) =
      D.filter (fun d => a < d) := by
    intro a
    ext d
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hd, h⟩
      exact ⟨hd, by omega⟩
    · rintro ⟨hd, h⟩
      exact ⟨hd, by omega⟩
  have heq_band : ∀ a b : ℕ,
      (D.filter (fun d => a < d)).filter (fun d => d ≤ b) =
        D.filter (fun d => a < d ∧ d ≤ b) := by
    intro a b
    ext d
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hd, h1⟩, h2⟩
      exact ⟨hd, h1, h2⟩
    · rintro ⟨hd, h1, h2⟩
      exact ⟨⟨hd, h1⟩, h2⟩
  have heq_rest : ∀ a b : ℕ, a ≤ b →
      (D.filter (fun d => a < d)).filter (fun d => ¬ d ≤ b) =
        D.filter (fun d => b < d) := by
    intro a b hab
    ext d
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hd, -⟩, h⟩
      exact ⟨hd, by omega⟩
    · rintro ⟨hd, h⟩
      exact ⟨⟨hd, by omega⟩, by omega⟩
  have hsplit1 := Finset.sum_filter_add_sum_filter_not D (fun d => d ≤ p1)
    (fun d => min (min (Y / (2 * d)) (Nat.sqrt (Y / 10))) (min ((5 * d + 4) / 27) ((12 * d + 11) / 65)))
  rw [heq_gt p1] at hsplit1
  have hsplit2 := Finset.sum_filter_add_sum_filter_not
    (D.filter (fun d => p1 < d)) (fun d => d ≤ p2) (fun d => min (min (Y / (2 * d)) (Nat.sqrt (Y / 10))) (min ((5 * d + 4) / 27) ((12 * d + 11) / 65)))
  rw [heq_band p1 p2, heq_rest p1 p2 h12] at hsplit2
  have hsplit3 := Finset.sum_filter_add_sum_filter_not
    (D.filter (fun d => p2 < d)) (fun d => d ≤ p3) (fun d => min (min (Y / (2 * d)) (Nat.sqrt (Y / 10))) (min ((5 * d + 4) / 27) ((12 * d + 11) / 65)))
  rw [heq_band p2 p3, heq_rest p2 p3 h23] at hsplit3
  have hsplit4 := Finset.sum_filter_add_sum_filter_not
    (D.filter (fun d => p3 < d)) (fun d => d ≤ p4) (fun d => min (min (Y / (2 * d)) (Nat.sqrt (Y / 10))) (min ((5 * d + 4) / 27) ((12 * d + 11) / 65)))
  rw [heq_band p3 p4, heq_rest p3 p4 h34] at hsplit4
  have hsplit5 := Finset.sum_filter_add_sum_filter_not
    (D.filter (fun d => p4 < d)) (fun d => d ≤ p5) (fun d => min (min (Y / (2 * d)) (Nat.sqrt (Y / 10))) (min ((5 * d + 4) / 27) ((12 * d + 11) / 65)))
  rw [heq_band p4 p5, heq_rest p4 p5 h45] at hsplit5
  have hsplit6 := Finset.sum_filter_add_sum_filter_not
    (D.filter (fun d => p5 < d)) (fun d => d ≤ p6) (fun d => min (min (Y / (2 * d)) (Nat.sqrt (Y / 10))) (min ((5 * d + 4) / 27) ((12 * d + 11) / 65)))
  rw [heq_band p5 p6, heq_rest p5 p6 h56] at hsplit6
  have hsplit7 := Finset.sum_filter_add_sum_filter_not
    (D.filter (fun d => p6 < d)) (fun d => d ≤ p7) (fun d => min (min (Y / (2 * d)) (Nat.sqrt (Y / 10))) (min ((5 * d + 4) / 27) ((12 * d + 11) / 65)))
  rw [heq_band p6 p7, heq_rest p6 p7 h67] at hsplit7
  have hb1 := EvenBandFiberCapAuxLow D Y p1 (hcount_low p1)
  have hb2 := EvenBandFiberCapAuxBand D Y p1 p2 hp1 (hcount_interval p1 p2)
  have hb3 := EvenBandFiberCapAuxBand D Y p2 p3 (by omega)
    (hcount_interval p2 p3)
  have hb4 := EvenBandFiberCapAuxBand D Y p3 p4 (by omega)
    (hcount_interval p3 p4)
  have hb5 := EvenBandFiberCapAuxBand D Y p4 p5 (by omega)
    (hcount_interval p4 p5)
  have hb6 := EvenBandFiberCapAuxBand D Y p5 p6 (by omega)
    (hcount_interval p5 p6)
  have hb7 := EvenBandFiberCapAuxBand D Y p6 p7 (by omega)
    (hcount_interval p6 p7)
  have hb8 := EvenBandFiberCapAuxRest D Y p7 (by omega)
  omega

theorem EvenBandFiberCapAuxSevenSlope : ∀ (D : Finset ℕ)
    (Y p1 p2 p3 p4 p5 p6 p7 : ℕ), 0 < p1 → p1 ≤ p2 → p2 ≤ p3 → p3 ≤ p4 → p4 ≤ p5 → p5 ≤ p6 → p6 ≤ p7 →
    (∀ a b : ℕ, (D.filter (fun d => a < d ∧ d ≤ b)).card ≤
      (b - a) / 3 + 1) →
    (∀ u : ℕ, (D.filter (fun d => d ≤ u)).card ≤ u / 3 - 1) →
    (∑ d ∈ D, min (min (Y / (2 * d)) (Nat.sqrt (Y / 10))) (min ((d + 6) / 7) (min ((2 * d + 17) / 15) ((d + 13) / 8)))) ≤
      (p1 / 3 - 1) * min (Nat.sqrt (Y / 10)) (min ((p1 + 6) / 7) (min ((2 * p1 + 17) / 15) ((p1 + 13) / 8))) +
        ((p2 - p1) / 3 + 1) * min (Y / (2 * p1)) (min ((p2 + 6) / 7) (min ((2 * p2 + 17) / 15) ((p2 + 13) / 8))) +
        ((p3 - p2) / 3 + 1) * min (Y / (2 * p2)) (min ((p3 + 6) / 7) (min ((2 * p3 + 17) / 15) ((p3 + 13) / 8))) +
        ((p4 - p3) / 3 + 1) * min (Y / (2 * p3)) (min ((p4 + 6) / 7) (min ((2 * p4 + 17) / 15) ((p4 + 13) / 8))) +
        ((p5 - p4) / 3 + 1) * min (Y / (2 * p4)) (min ((p5 + 6) / 7) (min ((2 * p5 + 17) / 15) ((p5 + 13) / 8))) +
        ((p6 - p5) / 3 + 1) * min (Y / (2 * p5)) (min ((p6 + 6) / 7) (min ((2 * p6 + 17) / 15) ((p6 + 13) / 8))) +
        ((p7 - p6) / 3 + 1) * min (Y / (2 * p6)) (min ((p7 + 6) / 7) (min ((2 * p7 + 17) / 15) ((p7 + 13) / 8))) +
        D.card * (Y / (2 * p7)) := by
  intro D Y p1 p2 p3 p4 p5 p6 p7 hp1 h12 h23 h34 h45 h56 h67
    hcount_interval hcount_low
  have heq_gt : ∀ a : ℕ, D.filter (fun d => ¬ d ≤ a) =
      D.filter (fun d => a < d) := by
    intro a
    ext d
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hd, h⟩
      exact ⟨hd, by omega⟩
    · rintro ⟨hd, h⟩
      exact ⟨hd, by omega⟩
  have heq_band : ∀ a b : ℕ,
      (D.filter (fun d => a < d)).filter (fun d => d ≤ b) =
        D.filter (fun d => a < d ∧ d ≤ b) := by
    intro a b
    ext d
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hd, h1⟩, h2⟩
      exact ⟨hd, h1, h2⟩
    · rintro ⟨hd, h1, h2⟩
      exact ⟨⟨hd, h1⟩, h2⟩
  have heq_rest : ∀ a b : ℕ, a ≤ b →
      (D.filter (fun d => a < d)).filter (fun d => ¬ d ≤ b) =
        D.filter (fun d => b < d) := by
    intro a b hab
    ext d
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hd, -⟩, h⟩
      exact ⟨hd, by omega⟩
    · rintro ⟨hd, h⟩
      exact ⟨⟨hd, by omega⟩, by omega⟩
  have hsplit1 := Finset.sum_filter_add_sum_filter_not D (fun d => d ≤ p1)
    (fun d => min (min (Y / (2 * d)) (Nat.sqrt (Y / 10))) (min ((d + 6) / 7) (min ((2 * d + 17) / 15) ((d + 13) / 8))))
  rw [heq_gt p1] at hsplit1
  have hsplit2 := Finset.sum_filter_add_sum_filter_not
    (D.filter (fun d => p1 < d)) (fun d => d ≤ p2) (fun d => min (min (Y / (2 * d)) (Nat.sqrt (Y / 10))) (min ((d + 6) / 7) (min ((2 * d + 17) / 15) ((d + 13) / 8))))
  rw [heq_band p1 p2, heq_rest p1 p2 h12] at hsplit2
  have hsplit3 := Finset.sum_filter_add_sum_filter_not
    (D.filter (fun d => p2 < d)) (fun d => d ≤ p3) (fun d => min (min (Y / (2 * d)) (Nat.sqrt (Y / 10))) (min ((d + 6) / 7) (min ((2 * d + 17) / 15) ((d + 13) / 8))))
  rw [heq_band p2 p3, heq_rest p2 p3 h23] at hsplit3
  have hsplit4 := Finset.sum_filter_add_sum_filter_not
    (D.filter (fun d => p3 < d)) (fun d => d ≤ p4) (fun d => min (min (Y / (2 * d)) (Nat.sqrt (Y / 10))) (min ((d + 6) / 7) (min ((2 * d + 17) / 15) ((d + 13) / 8))))
  rw [heq_band p3 p4, heq_rest p3 p4 h34] at hsplit4
  have hsplit5 := Finset.sum_filter_add_sum_filter_not
    (D.filter (fun d => p4 < d)) (fun d => d ≤ p5) (fun d => min (min (Y / (2 * d)) (Nat.sqrt (Y / 10))) (min ((d + 6) / 7) (min ((2 * d + 17) / 15) ((d + 13) / 8))))
  rw [heq_band p4 p5, heq_rest p4 p5 h45] at hsplit5
  have hsplit6 := Finset.sum_filter_add_sum_filter_not
    (D.filter (fun d => p5 < d)) (fun d => d ≤ p6) (fun d => min (min (Y / (2 * d)) (Nat.sqrt (Y / 10))) (min ((d + 6) / 7) (min ((2 * d + 17) / 15) ((d + 13) / 8))))
  rw [heq_band p5 p6, heq_rest p5 p6 h56] at hsplit6
  have hsplit7 := Finset.sum_filter_add_sum_filter_not
    (D.filter (fun d => p6 < d)) (fun d => d ≤ p7) (fun d => min (min (Y / (2 * d)) (Nat.sqrt (Y / 10))) (min ((d + 6) / 7) (min ((2 * d + 17) / 15) ((d + 13) / 8))))
  rw [heq_band p6 p7, heq_rest p6 p7 h67] at hsplit7
  have hb1 := EvenBandFiberCapAuxLowSlope D Y p1 (hcount_low p1)
  have hb2 := EvenBandFiberCapAuxBandSlope D Y p1 p2 hp1 (hcount_interval p1 p2)
  have hb3 := EvenBandFiberCapAuxBandSlope D Y p2 p3 (by omega)
    (hcount_interval p2 p3)
  have hb4 := EvenBandFiberCapAuxBandSlope D Y p3 p4 (by omega)
    (hcount_interval p3 p4)
  have hb5 := EvenBandFiberCapAuxBandSlope D Y p4 p5 (by omega)
    (hcount_interval p4 p5)
  have hb6 := EvenBandFiberCapAuxBandSlope D Y p5 p6 (by omega)
    (hcount_interval p5 p6)
  have hb7 := EvenBandFiberCapAuxBandSlope D Y p6 p7 (by omega)
    (hcount_interval p6 p7)
  have hb8 := EvenBandFiberCapAuxRestSlope D Y p7 (by omega)
  omega

theorem EvenBandFiberCapAuxTradeoff : ∀ (L : Finset ℕ) (B Csmall s k : ℕ),
    (L.filter (fun ℓ => ℓ ≤ 10 * s ^ 2)).card ≤ Csmall →
    3 ^ k ≤ 10 * s ^ 2 + 1 →
    (∀ Y : ℕ, (Y + 1) ^ (L.filter (fun ℓ => Y < ℓ)).card ≤
      3 ^ B) →
    (∀ Y : ℕ, L.card = (L.filter (fun ℓ => ℓ ≤ Y)).card +
      (L.filter (fun ℓ => Y < ℓ)).card) →
    k * L.card ≤ k * Csmall + B := by
  intro L B Csmall s k hsmall0 hk hlarge hcard_parts
  have hke : k * (L.filter (fun ℓ => 10 * s ^ 2 < ℓ)).card ≤ B := by
    by_contra hcon
    push_neg at hcon
    have hlarge0 := hlarge (10 * s ^ 2)
    have h1 : (3 ^ k) ^ (L.filter (fun ℓ => 10 * s ^ 2 < ℓ)).card ≤
        (10 * s ^ 2 + 1) ^ (L.filter (fun ℓ => 10 * s ^ 2 < ℓ)).card :=
      Nat.pow_le_pow_left hk _
    have h2 : 3 ^ (B + 1) ≤
        3 ^ (k * (L.filter (fun ℓ => 10 * s ^ 2 < ℓ)).card) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : (3 ^ k) ^ (L.filter (fun ℓ => 10 * s ^ 2 < ℓ)).card =
        3 ^ (k * (L.filter (fun ℓ => 10 * s ^ 2 < ℓ)).card) := by
      rw [← pow_mul]
    have h4 : 3 ^ (B + 1) = 3 * 3 ^ B := by
      rw [pow_succ]
      ring
    have h5 : 1 ≤ 3 ^ B := Nat.one_le_pow B 3 (by norm_num)
    omega
  have hsplit0 := hcard_parts (10 * s ^ 2)
  calc k * L.card = k * (L.filter (fun ℓ => ℓ ≤ 10 * s ^ 2)).card +
          k * (L.filter (fun ℓ => 10 * s ^ 2 < ℓ)).card := by
        rw [hsplit0]
        ring
    _ ≤ k * Csmall + B :=
        Nat.add_le_add (Nat.mul_le_mul_left k hsmall0) hke

theorem EvenBandFiberCapAuxMinSlope : ∀ (L D : Finset ℕ)
    (f : ℕ → ℕ),
    (∀ ℓ ∈ L, f ℓ ∈ D ∧ ℓ ∣ 2 ^ (f ℓ) + 1 ∧ 2 * f ℓ ∣ ℓ - 1) →
    (∀ Y : ℕ, ∀ d ∈ D,
      ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤
        min (Y / (2 * d)) (Nat.sqrt (Y / 10)) ∧
      7 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤
        d + 6 ∧
      15 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤
        2 * d + 17 ∧
      8 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤
        d + 13) →
    ∀ Y : ℕ, (L.filter (fun ℓ => ℓ ≤ Y)).card ≤
      ∑ d ∈ D, min (min (Y / (2 * d)) (Nat.sqrt (Y / 10))) (min ((d + 6) / 7) (min ((2 * d + 17) / 15) ((d + 13) / 8))) := by
  intro L D f hfD hfiber Y
  have hsum : (L.filter (fun ℓ => ℓ ≤ Y)).card =
      ∑ d ∈ D, ((L.filter (fun ℓ => ℓ ≤ Y)).filter
        (fun ℓ => f ℓ = d)).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro ℓ hℓ
    exact (hfD ℓ (Finset.mem_filter.mp hℓ).1).1
  rw [hsum]
  apply Finset.sum_le_sum
  intro d hd
  have h := hfiber Y d hd
  apply le_min h.1
  apply le_min
  · rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 7)]
    have hs := h.2.1
    omega
  · apply le_min
    · rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 15)]
      have hs := h.2.2.1
      omega
    · rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 8)]
      have hs := h.2.2.2
      omega

theorem EvenBandFiberCapAuxSlopePack : ∀ (B : ℕ) (L D : Finset ℕ),
    (∀ Y : ℕ, (L.filter (fun ℓ => ℓ ≤ Y)).card ≤
      ∑ d ∈ D, min (min (Y / (2 * d)) (Nat.sqrt (Y / 10))) (min ((d + 6) / 7) (min ((2 * d + 17) / 15) ((d + 13) / 8)))) →
    (∀ a b : ℕ, (D.filter (fun d => a < d ∧ d ≤ b)).card ≤
      (b - a) / 3 + 1) →
    (∀ u : ℕ, (D.filter (fun d => d ≤ u)).card ≤ u / 3 - 1) →
    D.card ≤ 2 * (Nat.sqrt ((8 * B + 11) / 5) / 3) + 1 →
    (∀ u : ℕ, (8 * B + 11) / 5 < 5 ^ (u + 1) → D.card ≤ 2 ^ u - 1) →
    (∀ Y : ℕ, (Y + 1) ^ (L.filter (fun ℓ => Y < ℓ)).card ≤
      3 ^ B) →
    (∀ Y : ℕ, L.card = (L.filter (fun ℓ => ℓ ≤ Y)).card +
      (L.filter (fun ℓ => Y < ℓ)).card) →
    (∀ Y p1 p2 p3 p4 p5 p6 p7 : ℕ, 0 < p1 → p1 ≤ p2 → p2 ≤ p3 → p3 ≤ p4 → p4 ≤ p5 → p5 ≤ p6 → p6 ≤ p7 →
      (L.filter (fun ℓ => ℓ ≤ Y)).card ≤
        (p1 / 3 - 1) * min (Nat.sqrt (Y / 10)) (min ((p1 + 6) / 7) (min ((2 * p1 + 17) / 15) ((p1 + 13) / 8))) +
        ((p2 - p1) / 3 + 1) * min (Y / (2 * p1)) (min ((p2 + 6) / 7) (min ((2 * p2 + 17) / 15) ((p2 + 13) / 8))) +
        ((p3 - p2) / 3 + 1) * min (Y / (2 * p2)) (min ((p3 + 6) / 7) (min ((2 * p3 + 17) / 15) ((p3 + 13) / 8))) +
        ((p4 - p3) / 3 + 1) * min (Y / (2 * p3)) (min ((p4 + 6) / 7) (min ((2 * p4 + 17) / 15) ((p4 + 13) / 8))) +
        ((p5 - p4) / 3 + 1) * min (Y / (2 * p4)) (min ((p5 + 6) / 7) (min ((2 * p5 + 17) / 15) ((p5 + 13) / 8))) +
        ((p6 - p5) / 3 + 1) * min (Y / (2 * p5)) (min ((p6 + 6) / 7) (min ((2 * p6 + 17) / 15) ((p6 + 13) / 8))) +
        ((p7 - p6) / 3 + 1) * min (Y / (2 * p6)) (min ((p7 + 6) / 7) (min ((2 * p7 + 17) / 15) ((p7 + 13) / 8))) +
        D.card * (Y / (2 * p7))) ∧
    (∀ Y p1 p2 p3 p4 p5 p6 p7 : ℕ, 0 < p1 → p1 ≤ p2 → p2 ≤ p3 → p3 ≤ p4 → p4 ≤ p5 → p5 ≤ p6 → p6 ≤ p7 →
      (L.filter (fun ℓ => ℓ ≤ Y)).card ≤
        (p1 / 3 - 1) * min (Nat.sqrt (Y / 10)) (min ((p1 + 6) / 7) (min ((2 * p1 + 17) / 15) ((p1 + 13) / 8))) +
        ((p2 - p1) / 3 + 1) * min (Y / (2 * p1)) (min ((p2 + 6) / 7) (min ((2 * p2 + 17) / 15) ((p2 + 13) / 8))) +
        ((p3 - p2) / 3 + 1) * min (Y / (2 * p2)) (min ((p3 + 6) / 7) (min ((2 * p3 + 17) / 15) ((p3 + 13) / 8))) +
        ((p4 - p3) / 3 + 1) * min (Y / (2 * p3)) (min ((p4 + 6) / 7) (min ((2 * p4 + 17) / 15) ((p4 + 13) / 8))) +
        ((p5 - p4) / 3 + 1) * min (Y / (2 * p4)) (min ((p5 + 6) / 7) (min ((2 * p5 + 17) / 15) ((p5 + 13) / 8))) +
        ((p6 - p5) / 3 + 1) * min (Y / (2 * p5)) (min ((p6 + 6) / 7) (min ((2 * p6 + 17) / 15) ((p6 + 13) / 8))) +
        ((p7 - p6) / 3 + 1) * min (Y / (2 * p6)) (min ((p7 + 6) / 7) (min ((2 * p7 + 17) / 15) ((p7 + 13) / 8))) +
        (2 * (Nat.sqrt ((8 * B + 11) / 5) / 3) + 1) * (Y / (2 * p7))) ∧
    (∀ s k u p1 p2 p3 p4 p5 p6 p7 : ℕ, (8 * B + 11) / 5 < 5 ^ (u + 1) → 0 < p1 → p1 ≤ p2 → p2 ≤ p3 → p3 ≤ p4 → p4 ≤ p5 → p5 ≤ p6 → p6 ≤ p7 →
      3 ^ k ≤ 10 * s ^ 2 + 1 →
      k * L.card ≤ k * ((p1 / 3 - 1) * min s (min ((p1 + 6) / 7) (min ((2 * p1 + 17) / 15) ((p1 + 13) / 8))) +
        ((p2 - p1) / 3 + 1) * min ((10 * s ^ 2) / (2 * p1)) (min ((p2 + 6) / 7) (min ((2 * p2 + 17) / 15) ((p2 + 13) / 8))) +
        ((p3 - p2) / 3 + 1) * min ((10 * s ^ 2) / (2 * p2)) (min ((p3 + 6) / 7) (min ((2 * p3 + 17) / 15) ((p3 + 13) / 8))) +
        ((p4 - p3) / 3 + 1) * min ((10 * s ^ 2) / (2 * p3)) (min ((p4 + 6) / 7) (min ((2 * p4 + 17) / 15) ((p4 + 13) / 8))) +
        ((p5 - p4) / 3 + 1) * min ((10 * s ^ 2) / (2 * p4)) (min ((p5 + 6) / 7) (min ((2 * p5 + 17) / 15) ((p5 + 13) / 8))) +
        ((p6 - p5) / 3 + 1) * min ((10 * s ^ 2) / (2 * p5)) (min ((p6 + 6) / 7) (min ((2 * p6 + 17) / 15) ((p6 + 13) / 8))) +
        ((p7 - p6) / 3 + 1) * min ((10 * s ^ 2) / (2 * p6)) (min ((p7 + 6) / 7) (min ((2 * p7 + 17) / 15) ((p7 + 13) / 8))) +
        (2 ^ u - 1) * ((10 * s ^ 2) / (2 * p7))) +
        B) := by
  intro B L D hminSlope_sum hcount_interval hcount_low_tight
    hD_tight2_B hD_tau_pow hlarge hcard_parts
  have hSlope_small : ∀ Y p1 p2 p3 p4 p5 p6 p7 : ℕ, 0 < p1 → p1 ≤ p2 → p2 ≤ p3 → p3 ≤ p4 → p4 ≤ p5 → p5 ≤ p6 → p6 ≤ p7 →
      (L.filter (fun ℓ => ℓ ≤ Y)).card ≤
        (p1 / 3 - 1) * min (Nat.sqrt (Y / 10)) (min ((p1 + 6) / 7) (min ((2 * p1 + 17) / 15) ((p1 + 13) / 8))) +
        ((p2 - p1) / 3 + 1) * min (Y / (2 * p1)) (min ((p2 + 6) / 7) (min ((2 * p2 + 17) / 15) ((p2 + 13) / 8))) +
        ((p3 - p2) / 3 + 1) * min (Y / (2 * p2)) (min ((p3 + 6) / 7) (min ((2 * p3 + 17) / 15) ((p3 + 13) / 8))) +
        ((p4 - p3) / 3 + 1) * min (Y / (2 * p3)) (min ((p4 + 6) / 7) (min ((2 * p4 + 17) / 15) ((p4 + 13) / 8))) +
        ((p5 - p4) / 3 + 1) * min (Y / (2 * p4)) (min ((p5 + 6) / 7) (min ((2 * p5 + 17) / 15) ((p5 + 13) / 8))) +
        ((p6 - p5) / 3 + 1) * min (Y / (2 * p5)) (min ((p6 + 6) / 7) (min ((2 * p6 + 17) / 15) ((p6 + 13) / 8))) +
        ((p7 - p6) / 3 + 1) * min (Y / (2 * p6)) (min ((p7 + 6) / 7) (min ((2 * p7 + 17) / 15) ((p7 + 13) / 8))) +
        D.card * (Y / (2 * p7)) :=
    fun Y p1 p2 p3 p4 p5 p6 p7 hp1 h12 h23 h34 h45 h56 h67 =>
      le_trans (hminSlope_sum Y)
        (EvenBandFiberCapAuxSevenSlope D Y p1 p2 p3 p4 p5 p6 p7 hp1 h12
          h23 h34 h45 h56 h67 hcount_interval hcount_low_tight)
  have hSlope_small_B : ∀ Y p1 p2 p3 p4 p5 p6 p7 : ℕ, 0 < p1 → p1 ≤ p2 → p2 ≤ p3 → p3 ≤ p4 → p4 ≤ p5 → p5 ≤ p6 → p6 ≤ p7 →
      (L.filter (fun ℓ => ℓ ≤ Y)).card ≤
        (p1 / 3 - 1) * min (Nat.sqrt (Y / 10)) (min ((p1 + 6) / 7) (min ((2 * p1 + 17) / 15) ((p1 + 13) / 8))) +
        ((p2 - p1) / 3 + 1) * min (Y / (2 * p1)) (min ((p2 + 6) / 7) (min ((2 * p2 + 17) / 15) ((p2 + 13) / 8))) +
        ((p3 - p2) / 3 + 1) * min (Y / (2 * p2)) (min ((p3 + 6) / 7) (min ((2 * p3 + 17) / 15) ((p3 + 13) / 8))) +
        ((p4 - p3) / 3 + 1) * min (Y / (2 * p3)) (min ((p4 + 6) / 7) (min ((2 * p4 + 17) / 15) ((p4 + 13) / 8))) +
        ((p5 - p4) / 3 + 1) * min (Y / (2 * p4)) (min ((p5 + 6) / 7) (min ((2 * p5 + 17) / 15) ((p5 + 13) / 8))) +
        ((p6 - p5) / 3 + 1) * min (Y / (2 * p5)) (min ((p6 + 6) / 7) (min ((2 * p6 + 17) / 15) ((p6 + 13) / 8))) +
        ((p7 - p6) / 3 + 1) * min (Y / (2 * p6)) (min ((p7 + 6) / 7) (min ((2 * p7 + 17) / 15) ((p7 + 13) / 8))) +
        (2 * (Nat.sqrt ((8 * B + 11) / 5) / 3) + 1) * (Y / (2 * p7)) := by
    intro Y p1 p2 p3 p4 p5 p6 p7 hp1 h12 h23 h34 h45 h56 h67
    have h := hSlope_small Y p1 p2 p3 p4 p5 p6 p7 hp1 h12 h23 h34 h45
      h56 h67
    have hmul : D.card * (Y / (2 * p7)) ≤
        (2 * (Nat.sqrt ((8 * B + 11) / 5) / 3) + 1) * (Y / (2 * p7)) :=
      Nat.mul_le_mul_right (Y / (2 * p7)) hD_tight2_B
    omega
  have htradeoff_slope : ∀ s k u p1 p2 p3 p4 p5 p6 p7 : ℕ, (8 * B + 11) / 5 < 5 ^ (u + 1) → 0 < p1 → p1 ≤ p2 → p2 ≤ p3 → p3 ≤ p4 → p4 ≤ p5 → p5 ≤ p6 → p6 ≤ p7 →
      3 ^ k ≤ 10 * s ^ 2 + 1 →
      k * L.card ≤ k * ((p1 / 3 - 1) * min s (min ((p1 + 6) / 7) (min ((2 * p1 + 17) / 15) ((p1 + 13) / 8))) +
        ((p2 - p1) / 3 + 1) * min ((10 * s ^ 2) / (2 * p1)) (min ((p2 + 6) / 7) (min ((2 * p2 + 17) / 15) ((p2 + 13) / 8))) +
        ((p3 - p2) / 3 + 1) * min ((10 * s ^ 2) / (2 * p2)) (min ((p3 + 6) / 7) (min ((2 * p3 + 17) / 15) ((p3 + 13) / 8))) +
        ((p4 - p3) / 3 + 1) * min ((10 * s ^ 2) / (2 * p3)) (min ((p4 + 6) / 7) (min ((2 * p4 + 17) / 15) ((p4 + 13) / 8))) +
        ((p5 - p4) / 3 + 1) * min ((10 * s ^ 2) / (2 * p4)) (min ((p5 + 6) / 7) (min ((2 * p5 + 17) / 15) ((p5 + 13) / 8))) +
        ((p6 - p5) / 3 + 1) * min ((10 * s ^ 2) / (2 * p5)) (min ((p6 + 6) / 7) (min ((2 * p6 + 17) / 15) ((p6 + 13) / 8))) +
        ((p7 - p6) / 3 + 1) * min ((10 * s ^ 2) / (2 * p6)) (min ((p7 + 6) / 7) (min ((2 * p7 + 17) / 15) ((p7 + 13) / 8))) +
        (2 ^ u - 1) * ((10 * s ^ 2) / (2 * p7))) +
        B := by
    intro s k u p1 p2 p3 p4 p5 p6 p7 hu5 hp1 h12 h23 h34 h45 h56 h67 hk
    have hsqrtY : Nat.sqrt (10 * s ^ 2 / 10) = s := by
      rw [Nat.mul_div_cancel_left (s ^ 2) (by norm_num : 0 < 10),
        show s ^ 2 = s * s by ring]
      apply le_antisymm
      · have h := Nat.sqrt_le (s * s)
        nlinarith [h]
      · exact Nat.le_sqrt.mpr le_rfl
    have hsmall0 : (L.filter (fun ℓ => ℓ ≤ 10 * s ^ 2)).card ≤
        (p1 / 3 - 1) * min s (min ((p1 + 6) / 7) (min ((2 * p1 + 17) / 15) ((p1 + 13) / 8))) +
        ((p2 - p1) / 3 + 1) * min ((10 * s ^ 2) / (2 * p1)) (min ((p2 + 6) / 7) (min ((2 * p2 + 17) / 15) ((p2 + 13) / 8))) +
        ((p3 - p2) / 3 + 1) * min ((10 * s ^ 2) / (2 * p2)) (min ((p3 + 6) / 7) (min ((2 * p3 + 17) / 15) ((p3 + 13) / 8))) +
        ((p4 - p3) / 3 + 1) * min ((10 * s ^ 2) / (2 * p3)) (min ((p4 + 6) / 7) (min ((2 * p4 + 17) / 15) ((p4 + 13) / 8))) +
        ((p5 - p4) / 3 + 1) * min ((10 * s ^ 2) / (2 * p4)) (min ((p5 + 6) / 7) (min ((2 * p5 + 17) / 15) ((p5 + 13) / 8))) +
        ((p6 - p5) / 3 + 1) * min ((10 * s ^ 2) / (2 * p5)) (min ((p6 + 6) / 7) (min ((2 * p6 + 17) / 15) ((p6 + 13) / 8))) +
        ((p7 - p6) / 3 + 1) * min ((10 * s ^ 2) / (2 * p6)) (min ((p7 + 6) / 7) (min ((2 * p7 + 17) / 15) ((p7 + 13) / 8))) +
        (2 ^ u - 1) * ((10 * s ^ 2) / (2 * p7)) := by
      have h := hSlope_small (10 * s ^ 2) p1 p2 p3 p4 p5 p6 p7
        hp1 h12 h23 h34 h45 h56 h67
      rw [hsqrtY] at h
      have hmul : D.card * ((10 * s ^ 2) / (2 * p7)) ≤
          (2 ^ u - 1) * ((10 * s ^ 2) / (2 * p7)) :=
        Nat.mul_le_mul_right _ (hD_tau_pow u hu5)
      omega
    exact EvenBandFiberCapAuxTradeoff L B _ s k hsmall0 hk hlarge
      hcard_parts
  exact ⟨hSlope_small, hSlope_small_B, htradeoff_slope⟩

theorem EvenBandFiberCapAuxStruct : ∀ (t : ℕ) (L : Finset ℕ), 0 < t →
    (∀ ℓ ∈ L, Nat.Prime ℓ ∧ ℓ ≠ 3 ∧ ℓ ≠ 11 ∧ ℓ ∣ 2 ^ (6 * t - 1) + 1) →
    ∀ ℓ ∈ L, 43 ≤ ℓ ∧ (ℓ % 24 = 1 ∨ ℓ % 24 = 11 ∨ ℓ % 24 = 17 ∨ ℓ % 24 = 19) ∧ ∃ d : ℕ, 7 ≤ d ∧ d ∣ 6 * t - 1 ∧ ¬ 3 ∣ d ∧ Odd d ∧ ℓ ∣ 2 ^ d + 1 ∧ 2 * d ∣ ℓ - 1 ∧ 2 * d + 1 ≤ ℓ := by
  intro t L ht hmem
  have hodd : Odd (2 ^ (6 * t - 1) + 1) := by
    obtain ⟨k, hk⟩ : ∃ k, 6 * t - 1 = k + 1 := ⟨6 * t - 2, by omega⟩
    rw [hk, pow_succ]
    exact ⟨2 ^ k, by ring⟩
  have hstruct : ∀ ℓ ∈ L, 43 ≤ ℓ ∧ (ℓ % 24 = 1 ∨ ℓ % 24 = 11 ∨ ℓ % 24 = 17 ∨ ℓ % 24 = 19) ∧ ∃ d : ℕ, 7 ≤ d ∧ d ∣ 6 * t - 1 ∧ ¬ 3 ∣ d ∧ Odd d ∧ ℓ ∣ 2 ^ d + 1 ∧ 2 * d ∣ ℓ - 1 ∧ 2 * d + 1 ≤ ℓ := by
    intro ℓ hℓ
    have h := hmem ℓ hℓ
    have hne2 : ℓ ≠ 2 := by
      intro h2
      obtain ⟨q, hq⟩ := h.2.2.2
      rw [h2] at hq
      exact Nat.not_even_iff_odd.mpr hodd ⟨q, by omega⟩
    haveI : Fact ℓ.Prime := ⟨h.1⟩
    have hcast : ((2 ^ (6 * t - 1) + 1 : ℕ) : ZMod ℓ) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr h.2.2.2
    push_cast at hcast
    have heq : (2 : ZMod ℓ) ^ (6 * t - 1) = -1 := by
      have := eq_neg_of_add_eq_zero_left hcast
      simpa using this
    have h6 : (2 : ZMod ℓ) ^ (6 * t) = -2 := by
      rw [show 6 * t = (6 * t - 1) + 1 by omega, pow_succ, heq]
      ring
    have hsq : IsSquare (-2 : ZMod ℓ) := by
      refine ⟨(2 : ZMod ℓ) ^ (3 * t), ?_⟩
      rw [← pow_add, show 3 * t + 3 * t = 6 * t by ring]
      exact h6.symm
    have hmod8 : ℓ % 8 = 1 ∨ ℓ % 8 = 3 :=
      (ZMod.exists_sq_eq_neg_two_iff hne2).mp hsq
    have hmod3 : ℓ % 3 = 1 ∨ ℓ % 3 = 2 := by
      by_contra hcon
      push_neg at hcon
      have hdvd3 : 3 ∣ ℓ := by omega
      rcases h.1.eq_one_or_self_of_dvd 3 hdvd3 with h1 | h1
      · omega
      · exact h.2.1 h1.symm
    have hmod24 : ℓ % 24 = 1 ∨ ℓ % 24 = 11 ∨ ℓ % 24 = 17 ∨ ℓ % 24 = 19 := by omega
    have hge : 43 ≤ ℓ := by
      by_contra hlt
      push_neg at hlt
      have h2le : 2 ≤ ℓ := h.1.two_le
      have hprime : Nat.Prime ℓ := h.1
      have hne3 : ℓ ≠ 3 := h.2.1
      have hne11 : ℓ ≠ 11 := h.2.2.1
      have hsmall : ℓ = 17 ∨ ℓ = 19 ∨ ℓ = 41 := by
        interval_cases ℓ <;> first | omega | norm_num at hprime
      rcases hsmall with rfl | rfl | rfl
      · have h4 : (2 : ZMod 17) ^ (4 * (6 * t - 1)) = 1 := by
          rw [mul_comm, pow_mul, heq]
          norm_num
        have hmul : (2 : ZMod 17) ^ (4 * (6 * t - 1)) * (2 : ZMod 17) ^ 4 = 1 := by
          rw [← pow_add, show 4 * (6 * t - 1) + 4 = 8 * (3 * t) by omega, pow_mul,
            show (2 : ZMod 17) ^ 8 = 1 by
              have hcast : ((256 : ℕ) : ZMod 17) = ((1 : ℕ) : ZMod 17) :=
                (ZMod.natCast_eq_natCast_iff 256 1 17).mpr rfl
              push_cast at hcast
              rw [show (2 : ZMod 17) ^ 8 = 256 by ring]
              exact hcast, one_pow]
        rw [h4] at hmul
        have hcast : ((16 : ℕ) : ZMod 17) = ((1 : ℕ) : ZMod 17) := by
          push_cast
          linear_combination hmul
        have hmod := (ZMod.natCast_eq_natCast_iff 16 1 17).mp hcast
        norm_num [Nat.ModEq] at hmod
      · have h3 : (2 : ZMod 19) ^ (3 * (6 * t - 1)) = -1 := by
          rw [mul_comm, pow_mul, heq]
          norm_num
        have hmul : (2 : ZMod 19) ^ (3 * (6 * t - 1)) * (2 : ZMod 19) ^ 3 = 1 := by
          rw [← pow_add, show 3 * (6 * t - 1) + 3 = 18 * t by omega, pow_mul,
            show (2 : ZMod 19) ^ 18 = 1 by
              have hcast : ((262144 : ℕ) : ZMod 19) = ((1 : ℕ) : ZMod 19) :=
                (ZMod.natCast_eq_natCast_iff 262144 1 19).mpr rfl
              push_cast at hcast
              rw [show (2 : ZMod 19) ^ 18 = 262144 by ring]
              exact hcast, one_pow]
        rw [h3] at hmul
        have h19 : ((19 : ℕ) : ZMod 19) = 0 := ZMod.natCast_self 19
        push_cast at h19
        have hcast : ((11 : ℕ) : ZMod 19) = ((1 : ℕ) : ZMod 19) := by
          push_cast
          linear_combination hmul + h19
        have hmod := (ZMod.natCast_eq_natCast_iff 11 1 19).mp hcast
        norm_num [Nat.ModEq] at hmod
      · have h10 : (2 : ZMod 41) ^ (10 * (6 * t - 1)) = 1 := by
          rw [mul_comm, pow_mul, heq]
          norm_num
        have hmul : (2 : ZMod 41) ^ (10 * (6 * t - 1)) * (2 : ZMod 41) ^ 10 = 1 := by
          rw [← pow_add, show 10 * (6 * t - 1) + 10 = 20 * (3 * t) by omega, pow_mul,
            show (2 : ZMod 41) ^ 20 = 1 by
              have hcast : ((1048576 : ℕ) : ZMod 41) = ((1 : ℕ) : ZMod 41) :=
                (ZMod.natCast_eq_natCast_iff 1048576 1 41).mpr rfl
              push_cast at hcast
              rw [show (2 : ZMod 41) ^ 20 = 1048576 by ring]
              exact hcast, one_pow]
        rw [h10] at hmul
        have hcast : ((1024 : ℕ) : ZMod 41) = ((1 : ℕ) : ZMod 41) := by
          push_cast
          linear_combination hmul
        have hmod := (ZMod.natCast_eq_natCast_iff 1024 1 41).mp hcast
        norm_num [Nat.ModEq] at hmod
    have hcop : Nat.Coprime 2 ℓ :=
      (Nat.coprime_primes Nat.prime_two h.1).mpr (Ne.symm hne2)
    set u : (ZMod ℓ)ˣ := ZMod.unitOfCoprime 2 hcop with hu
    have huval : (u : ZMod ℓ) = 2 := ZMod.coe_unitOfCoprime 2 hcop
    have hum : u ^ (6 * t - 1) ≠ 1 := by
      intro hcon
      have hv : ((u ^ (6 * t - 1) : (ZMod ℓ)ˣ) : ZMod ℓ) = 1 := by
        rw [hcon]
        simp
      rw [Units.val_pow_eq_pow_val, huval, heq] at hv
      have h2z : ((2 : ℕ) : ZMod ℓ) = 0 := by
        push_cast
        linear_combination -hv
      have hdvd2 : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).mp h2z
      have hle2 : ℓ ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd2
      omega
    have hu2m : u ^ (2 * (6 * t - 1)) = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, huval, show 2 * (6 * t - 1) = (6 * t - 1) * 2 by ring,
        pow_mul, heq]
      simp
    have hord_dvd : orderOf u ∣ 2 * (6 * t - 1) :=
      orderOf_dvd_iff_pow_eq_one.mpr hu2m
    have hord_not : ¬ orderOf u ∣ 6 * t - 1 :=
      fun hd => hum (orderOf_dvd_iff_pow_eq_one.mp hd)
    have hord_even : Even (orderOf u) := by
      by_contra hcon
      have hcop2 : Nat.Coprime (orderOf u) 2 := by
        apply Nat.Coprime.symm
        rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
        exact fun hdvd => hcon (even_iff_two_dvd.mpr hdvd)
      exact hord_not (hcop2.dvd_of_dvd_mul_left hord_dvd)
    obtain ⟨d, hd⟩ : ∃ d : ℕ, orderOf u = 2 * d := even_iff_two_dvd.mp hord_even
    have hdvd_m : d ∣ 6 * t - 1 := by
      apply Nat.dvd_of_mul_dvd_mul_left (show 0 < 2 by norm_num)
      rwa [hd] at hord_dvd
    have hdpos : 0 < d := by
      have hpos : 0 < orderOf u := orderOf_pos u
      omega
    have hpowd_ne : (2 : ZMod ℓ) ^ d ≠ 1 := by
      intro hcon
      have hud : u ^ d = 1 := by
        apply Units.ext
        rw [Units.val_pow_eq_pow_val, huval, hcon]
        simp
      have hdvd : orderOf u ∣ d := orderOf_dvd_iff_pow_eq_one.mpr hud
      rw [hd] at hdvd
      have hle : 2 * d ≤ d := Nat.le_of_dvd hdpos hdvd
      omega
    have hpowd_sq : ((2 : ZMod ℓ) ^ d) ^ 2 = 1 := by
      rw [← pow_mul, show d * 2 = 2 * d by ring, ← hd, ← huval,
        ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one]
      simp
    have hpowd : (2 : ZMod ℓ) ^ d = -1 := by
      have hfact : ((2 : ZMod ℓ) ^ d - 1) * ((2 : ZMod ℓ) ^ d + 1) = 0 := by
        linear_combination hpowd_sq
      rcases mul_eq_zero.mp hfact with hfact | hfact
      · exact absurd (eq_of_sub_eq_zero hfact) hpowd_ne
      · linear_combination hfact
    have hdvd_nat : ℓ ∣ 2 ^ d + 1 := by
      have hcast0 : ((2 ^ d + 1 : ℕ) : ZMod ℓ) = 0 := by
        push_cast
        rw [hpowd]
        ring
      exact (ZMod.natCast_eq_zero_iff _ _).mp hcast0
    have h3not : ¬ 3 ∣ d := by
      intro h3
      have h3m : 3 ∣ 6 * t - 1 := dvd_trans h3 hdvd_m
      obtain ⟨k, hk⟩ := h3m
      omega
    have hodd_d : Odd d := by
      by_contra hcon
      have h2d : 2 ∣ d := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hcon)
      have h2m : 2 ∣ 6 * t - 1 := dvd_trans h2d hdvd_m
      obtain ⟨k, hk⟩ := h2m
      omega
    have hdge7 : 7 ≤ d := by
      by_contra hlt
      push_neg at hlt
      have hmod2 : d % 2 = 1 := Nat.odd_iff.mp hodd_d
      have hmod3 : d % 3 ≠ 0 := by
        intro hmod
        exact h3not (Nat.dvd_of_mod_eq_zero hmod)
      have hcases : d = 1 ∨ d = 5 := by omega
      rcases hcases with rfl | rfl
      · norm_num at hdvd_nat
        have hle : ℓ ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd_nat
        omega
      · norm_num at hdvd_nat
        have hle : ℓ ≤ 33 := Nat.le_of_dvd (by norm_num) hdvd_nat
        omega
    have h2d_dvd : 2 * d ∣ ℓ - 1 := by
      have hcard : orderOf u ∣ Fintype.card (ZMod ℓ)ˣ := orderOf_dvd_card
      rw [ZMod.card_units_eq_totient, Nat.totient_prime h.1, hd] at hcard
      exact hcard
    have hle_ell : 2 * d + 1 ≤ ℓ := by
      have hle : 2 * d ≤ ℓ - 1 := Nat.le_of_dvd (by omega) h2d_dvd
      omega
    exact ⟨hge, hmod24, d, hdge7, hdvd_m, h3not, hodd_d, hdvd_nat, h2d_dvd, hle_ell⟩
  exact hstruct

theorem EvenBandFiberCapAuxGroup : ∀ (t : ℕ) (L : Finset ℕ),
    (∀ ℓ ∈ L, Nat.Prime ℓ ∧ ℓ ≠ 3 ∧ ℓ ≠ 11 ∧ ℓ ∣ 2 ^ (6 * t - 1) + 1) →
    (∀ ℓ ∈ L, 43 ≤ ℓ ∧ (ℓ % 24 = 1 ∨ ℓ % 24 = 11 ∨ ℓ % 24 = 17 ∨ ℓ % 24 = 19) ∧ ∃ d : ℕ, 7 ≤ d ∧ d ∣ 6 * t - 1 ∧ ¬ 3 ∣ d ∧ Odd d ∧ ℓ ∣ 2 ^ d + 1 ∧ 2 * d ∣ ℓ - 1 ∧ 2 * d + 1 ≤ ℓ) →
    ∀ d : ℕ, ∀ S : Finset ℕ, 0 < d → S ⊆ L →
      (∀ ℓ ∈ S, ℓ ∣ 2 ^ d + 1 ∧ 2 * d ∣ ℓ - 1) →
      (∏ ℓ ∈ S, ℓ) ∣ 2 ^ d + 1 ∧ 43 ^ S.card ≤ 2 ^ d + 1 ∧
      (2 * d + 1) ^ S.card ≤ 2 ^ d + 1 ∧ (d ≤ 10 → S.card ≤ 1) ∧
      (d ≤ 16 → S.card ≤ 2) ∧ (d ≤ 21 → S.card ≤ 3) ∧ (d ≤ 27 → S.card ≤ 4) ∧
      ∀ Y : ℕ, (∀ ℓ ∈ S, ℓ ≤ Y) → S.card ≤ Y / (2 * d) := by
  intro t L hmem hstruct
  have hpow_le_prod : ∀ s : Finset ℕ, ∀ c : ℕ, (∀ ℓ ∈ s, c ≤ ℓ) → c ^ s.card ≤ ∏ ℓ ∈ s, ℓ := by
    intro s
    induction s using Finset.induction with
    | empty => intro c _; simp
    | insert a s ha ih =>
        intro c hc
        rw [Finset.card_insert_of_notMem ha, pow_succ', Finset.prod_insert ha]
        exact Nat.mul_le_mul (hc a (Finset.mem_insert_self a s))
          (ih c (fun ℓ hℓ => hc ℓ (Finset.mem_insert_of_mem hℓ)))
  have hgroup : ∀ d : ℕ, ∀ S : Finset ℕ, 0 < d → S ⊆ L →
      (∀ ℓ ∈ S, ℓ ∣ 2 ^ d + 1 ∧ 2 * d ∣ ℓ - 1) →
      (∏ ℓ ∈ S, ℓ) ∣ 2 ^ d + 1 ∧ 43 ^ S.card ≤ 2 ^ d + 1 ∧
      (2 * d + 1) ^ S.card ≤ 2 ^ d + 1 ∧ (d ≤ 10 → S.card ≤ 1) ∧
      (d ≤ 16 → S.card ≤ 2) ∧ (d ≤ 21 → S.card ≤ 3) ∧ (d ≤ 27 → S.card ≤ 4) ∧
      ∀ Y : ℕ, (∀ ℓ ∈ S, ℓ ≤ Y) → S.card ≤ Y / (2 * d) := by
    intro d S hdpos hSL hS
    have hprod_dvd : (∏ ℓ ∈ S, ℓ) ∣ 2 ^ d + 1 :=
      Finset.prod_primes_dvd (2 ^ d + 1)
        (fun ℓ hℓ => (hmem ℓ (hSL hℓ)).1.prime) (fun ℓ hℓ => (hS ℓ hℓ).1)
    have hprod_le : (∏ ℓ ∈ S, ℓ) ≤ 2 ^ d + 1 :=
      Nat.le_of_dvd (by positivity) hprod_dvd
    have h43S : 43 ^ S.card ≤ 2 ^ d + 1 :=
      le_trans (hpow_le_prod S 43 (fun ℓ hℓ => (hstruct ℓ (hSL hℓ)).1)) hprod_le
    have h2dS : (2 * d + 1) ^ S.card ≤ 2 ^ d + 1 := by
      apply le_trans _ hprod_le
      apply hpow_le_prod
      intro ℓ hℓ
      have hge : 43 ≤ ℓ := (hstruct ℓ (hSL hℓ)).1
      have hle : 2 * d ≤ ℓ - 1 := Nat.le_of_dvd (by omega) (hS ℓ hℓ).2
      omega
    have hcap : ∀ c e : ℕ, d ≤ e → 2 ^ e + 1 < 43 ^ (c + 1) → S.card ≤ c := by
      intro c e hde hlt
      by_contra hcon
      push_neg at hcon
      have h1 : 43 ^ (c + 1) ≤ 43 ^ S.card :=
        Nat.pow_le_pow_right (by norm_num) hcon
      have h2 : 2 ^ d + 1 ≤ 2 ^ e + 1 := by
        have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hde
        omega
      omega
    refine ⟨hprod_dvd, h43S, h2dS, fun hd => hcap 1 10 hd (by norm_num),
      fun hd => hcap 2 16 hd (by norm_num), fun hd => hcap 3 21 hd (by norm_num),
      fun hd => hcap 4 27 hd (by norm_num), ?_⟩
    intro Y hY
    have hle := Finset.card_le_card_of_injOn
      (fun ℓ => (ℓ - 1) / (2 * d) - 1)
      (s := S) (t := Finset.range (Y / (2 * d))) ?_ ?_
    · rwa [Finset.card_range] at hle
    · intro ℓ hℓ
      have hge : 43 ≤ ℓ := (hstruct ℓ (hSL hℓ)).1
      obtain ⟨k, hk⟩ := (hS ℓ hℓ).2
      have hkpos : 0 < k := by
        by_contra hcon
        push_neg at hcon
        interval_cases k
        simp at hk
        omega
      have hdiv : (ℓ - 1) / (2 * d) = k := by
        rw [hk]
        exact Nat.mul_div_cancel_left k (by omega)
      have hkY : k ≤ Y / (2 * d) := by
        rw [Nat.le_div_iff_mul_le (by omega : 0 < 2 * d)]
        have hleY : ℓ ≤ Y := hY ℓ hℓ
        have : k * (2 * d) = ℓ - 1 := by rw [hk]; ring
        omega
      rw [Finset.mem_coe, Finset.mem_range]
      show (ℓ - 1) / (2 * d) - 1 < Y / (2 * d)
      rw [hdiv]
      omega
    · intro a ha b hb hab
      have hage : 43 ≤ a := (hstruct a (hSL ha)).1
      have hbge : 43 ≤ b := (hstruct b (hSL hb)).1
      obtain ⟨ka, hka⟩ := (hS a ha).2
      obtain ⟨kb, hkb⟩ := (hS b hb).2
      have hapos : 0 < ka := by
        by_contra hcon
        push_neg at hcon
        interval_cases ka
        simp at hka
        omega
      have hbpos : 0 < kb := by
        by_contra hcon
        push_neg at hcon
        interval_cases kb
        simp at hkb
        omega
      have hdiva : (a - 1) / (2 * d) = ka := by
        rw [hka]
        exact Nat.mul_div_cancel_left ka (by omega)
      have hdivb : (b - 1) / (2 * d) = kb := by
        rw [hkb]
        exact Nat.mul_div_cancel_left kb (by omega)
      change (a - 1) / (2 * d) - 1 = (b - 1) / (2 * d) - 1 at hab
      rw [hdiva, hdivb] at hab
      have hkk : ka = kb := by omega
      rw [hkk] at hka
      omega
  exact hgroup

theorem EvenBandFiberCapAuxCount : ∀ (D : Finset ℕ),
    (∀ d ∈ D, 7 ≤ d) → (∀ d ∈ D, d % 6 = 1 ∨ d % 6 = 5) →
    (∀ a b : ℕ, (D.filter (fun d => a < d ∧ d ≤ b)).card ≤
      (b - a) / 3 + 1) ∧
    (∀ u : ℕ, (D.filter (fun d => d ≤ u)).card ≤ u / 3 - 1) := by
  intro D hD7 hresidue_D
  have hcount_interval : ∀ a b : ℕ,
      (D.filter (fun d => a < d ∧ d ≤ b)).card ≤ (b - a) / 3 + 1 := by
    intro a b
    have hle := Finset.card_le_card_of_injOn (fun d => d / 3)
      (s := D.filter (fun d => a < d ∧ d ≤ b))
      (t := Finset.Icc ((a + 1) / 3) ((b - 1) / 3)) ?_ ?_
    · rw [Nat.card_Icc] at hle
      have hdivineq : (b - 1) / 3 + 1 - (a + 1) / 3 ≤ (b - a) / 3 + 1 := by
        omega
      omega
    · intro d hd
      have h := Finset.mem_filter.mp hd
      have hd7 := hD7 d h.1
      have hdres := hresidue_D d h.1
      rw [Finset.mem_coe, Finset.mem_Icc]
      show (a + 1) / 3 ≤ d / 3 ∧ d / 3 ≤ (b - 1) / 3
      exact ⟨Nat.div_le_div_right (by omega), by omega⟩
    · intro p hp q hq hpq
      have hp2 := hresidue_D p (Finset.mem_filter.mp hp).1
      have hq2 := hresidue_D q (Finset.mem_filter.mp hq).1
      change p / 3 = q / 3 at hpq
      omega
  have hcount_low_tight : ∀ u : ℕ,
      (D.filter (fun d => d ≤ u)).card ≤ u / 3 - 1 := by
    intro u
    have hle := Finset.card_le_card_of_injOn (fun d => d / 3)
      (s := D.filter (fun d => d ≤ u))
      (t := Finset.Icc 2 (u / 3)) ?_ ?_
    · rw [Nat.card_Icc] at hle
      omega
    · intro d hd
      have h := Finset.mem_filter.mp hd
      have hd7 := hD7 d h.1
      rw [Finset.mem_coe, Finset.mem_Icc]
      show 2 ≤ d / 3 ∧ d / 3 ≤ u / 3
      exact ⟨by omega, Nat.div_le_div_right h.2⟩
    · intro p hp q hq hpq
      have hp2 := hresidue_D p (Finset.mem_filter.mp hp).1
      have hq2 := hresidue_D q (Finset.mem_filter.mp hq).1
      change p / 3 = q / 3 at hpq
      omega
  exact ⟨hcount_interval, hcount_low_tight⟩

theorem EvenBandFiberCapAuxMulti : ∀ (D : Finset ℕ)
    (Y u v w x : ℕ), 0 < u → u ≤ v → v ≤ w → w ≤ x →
    (∀ a b : ℕ, (D.filter (fun d => a < d ∧ d ≤ b)).card ≤
      (b - a) / 3 + 1) →
    (∀ u : ℕ, (D.filter (fun d => d ≤ u)).card ≤ u / 3 - 1) →
    (∑ d ∈ D, min (Y / (2 * d)) (Nat.sqrt (Y / 10))) ≤
      (u / 3 - 1) * Nat.sqrt (Y / 10) + ((v - u) / 3 + 1) * (Y / (2 * u)) +
        ((w - v) / 3 + 1) * (Y / (2 * v)) +
        ((x - w) / 3 + 1) * (Y / (2 * w)) + D.card * (Y / (2 * x)) := by
  intro D Y u v w x hu huv hvw hwx hcount_interval hcount_low_tight
  have hsum_band : ∀ a b : ℕ, 0 < a →
      (∑ d ∈ D.filter (fun d => a < d ∧ d ≤ b),
        min (Y / (2 * d)) (Nat.sqrt (Y / 10))) ≤
        ((b - a) / 3 + 1) * (Y / (2 * a)) := by
    intro a b ha
    apply le_trans _ (Nat.mul_le_mul_right (Y / (2 * a))
      (hcount_interval a b))
    calc (∑ d ∈ D.filter (fun d => a < d ∧ d ≤ b),
          min (Y / (2 * d)) (Nat.sqrt (Y / 10)))
        ≤ ∑ _d ∈ D.filter (fun d => a < d ∧ d ≤ b), Y / (2 * a) := by
          apply Finset.sum_le_sum
          intro d hd
          have had : a < d := (Finset.mem_filter.mp hd).2.1
          exact le_trans (min_le_left _ _)
            (EvenBandFiberCapAuxTerm Y a d ha had)
      _ = (D.filter (fun d => a < d ∧ d ≤ b)).card * (Y / (2 * a)) := by
          rw [Finset.sum_const, smul_eq_mul]
  have hsum_low : (∑ d ∈ D.filter (fun d => d ≤ u),
        min (Y / (2 * d)) (Nat.sqrt (Y / 10))) ≤
        (u / 3 - 1) * Nat.sqrt (Y / 10) := by
    apply le_trans _ (Nat.mul_le_mul_right (Nat.sqrt (Y / 10))
      (hcount_low_tight u))
    calc (∑ d ∈ D.filter (fun d => d ≤ u),
          min (Y / (2 * d)) (Nat.sqrt (Y / 10)))
        ≤ ∑ _d ∈ D.filter (fun d => d ≤ u), Nat.sqrt (Y / 10) :=
          Finset.sum_le_sum (fun d _ => min_le_right _ _)
      _ = (D.filter (fun d => d ≤ u)).card * Nat.sqrt (Y / 10) := by
          rw [Finset.sum_const, smul_eq_mul]
  have hsum_rest : (∑ d ∈ D.filter (fun d => x < d),
        min (Y / (2 * d)) (Nat.sqrt (Y / 10))) ≤
        D.card * (Y / (2 * x)) := by
    apply le_trans _ (Nat.mul_le_mul_right (Y / (2 * x))
      (Finset.card_filter_le D (fun d => x < d)))
    calc (∑ d ∈ D.filter (fun d => x < d),
          min (Y / (2 * d)) (Nat.sqrt (Y / 10)))
        ≤ ∑ _d ∈ D.filter (fun d => x < d), Y / (2 * x) := by
          apply Finset.sum_le_sum
          intro d hd
          have hxd : x < d := (Finset.mem_filter.mp hd).2
          exact le_trans (min_le_left _ _)
            (EvenBandFiberCapAuxTerm Y x d (by omega) hxd)
      _ = (D.filter (fun d => x < d)).card * (Y / (2 * x)) := by
          rw [Finset.sum_const, smul_eq_mul]
  have heq_gt : ∀ a : ℕ, D.filter (fun d => ¬ d ≤ a) =
      D.filter (fun d => a < d) := by
    intro a
    ext d
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hd, h⟩
      exact ⟨hd, by omega⟩
    · rintro ⟨hd, h⟩
      exact ⟨hd, by omega⟩
  have heq_band : ∀ a b : ℕ,
      (D.filter (fun d => a < d)).filter (fun d => d ≤ b) =
        D.filter (fun d => a < d ∧ d ≤ b) := by
    intro a b
    ext d
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hd, h1⟩, h2⟩
      exact ⟨hd, h1, h2⟩
    · rintro ⟨hd, h1, h2⟩
      exact ⟨⟨hd, h1⟩, h2⟩
  have heq_rest : ∀ a b : ℕ, a ≤ b →
      (D.filter (fun d => a < d)).filter (fun d => ¬ d ≤ b) =
        D.filter (fun d => b < d) := by
    intro a b hab
    ext d
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hd, -⟩, h⟩
      exact ⟨hd, by omega⟩
    · rintro ⟨hd, h⟩
      exact ⟨⟨hd, by omega⟩, by omega⟩
  have hsplit1 := Finset.sum_filter_add_sum_filter_not D (fun d => d ≤ u)
    (fun d => min (Y / (2 * d)) (Nat.sqrt (Y / 10)))
  rw [heq_gt u] at hsplit1
  have hsplit2 := Finset.sum_filter_add_sum_filter_not
    (D.filter (fun d => u < d)) (fun d => d ≤ v)
    (fun d => min (Y / (2 * d)) (Nat.sqrt (Y / 10)))
  rw [heq_band u v, heq_rest u v huv] at hsplit2
  have hsplit3 := Finset.sum_filter_add_sum_filter_not
    (D.filter (fun d => v < d)) (fun d => d ≤ w)
    (fun d => min (Y / (2 * d)) (Nat.sqrt (Y / 10)))
  rw [heq_band v w, heq_rest v w hvw] at hsplit3
  have hsplit4 := Finset.sum_filter_add_sum_filter_not
    (D.filter (fun d => w < d)) (fun d => d ≤ x)
    (fun d => min (Y / (2 * d)) (Nat.sqrt (Y / 10)))
  rw [heq_band w x, heq_rest w x hwx] at hsplit4
  have hb1 := hsum_low
  have hb2 := hsum_band u v hu
  have hb3 := hsum_band v w (by omega)
  have hb4 := hsum_band w x (by omega)
  have hb5 := hsum_rest
  omega

theorem EvenBandFiberCapAuxFiber : ∀ (L D : Finset ℕ) (f : ℕ → ℕ),
    (∀ d : ℕ, ∀ S : Finset ℕ, 0 < d → S ⊆ L →
      (∀ ℓ ∈ S, ℓ ∣ 2 ^ d + 1 ∧ 2 * d ∣ ℓ - 1) →
      (∏ ℓ ∈ S, ℓ) ∣ 2 ^ d + 1 ∧ 43 ^ S.card ≤ 2 ^ d + 1 ∧
      (2 * d + 1) ^ S.card ≤ 2 ^ d + 1 ∧ (d ≤ 10 → S.card ≤ 1) ∧
      (d ≤ 16 → S.card ≤ 2) ∧ (d ≤ 21 → S.card ≤ 3) ∧ (d ≤ 27 → S.card ≤ 4) ∧
      ∀ Y : ℕ, (∀ ℓ ∈ S, ℓ ≤ Y) → S.card ≤ Y / (2 * d)) →
    (∀ ℓ ∈ L, f ℓ ∈ D ∧ ℓ ∣ 2 ^ (f ℓ) + 1 ∧ 2 * f ℓ ∣ ℓ - 1) →
    (∀ d ∈ D, 7 ≤ d) →
    (∀ d ∈ D, d % 6 = 1 ∨ d % 6 = 5) →
    ∀ Y : ℕ, ∀ d ∈ D,
      10 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ^ 2 ≤ Y ∧
      ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤
        min (Y / (2 * d)) (Nat.sqrt (Y / 10)) ∧
      27 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤
        5 * d + 4 ∧
      65 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤
        12 * d + 11 ∧
      7 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤
        d + 6 ∧
      15 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤
        2 * d + 17 ∧
      8 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤
        d + 13 ∧
      (50 ≤ d →
        13 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤
          2 * d + 1) ∧
      (100 ≤ d →
        15 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤
          2 * d + 1) ∧
      (200 ≤ d →
        17 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤
          2 * d + 1) ∧
      (500 ≤ d →
        19 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤
          2 * d + 1) ∧
      (1000 ≤ d →
        21 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤
          2 * d + 1) := by
  intro L D f hgroup hfD hD7 hresD
  have hfiber : ∀ Y : ℕ, ∀ d ∈ D,
      10 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ^ 2 ≤ Y ∧
      ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤
        min (Y / (2 * d)) (Nat.sqrt (Y / 10)) ∧
      27 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤
        5 * d + 4 ∧
      65 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤
        12 * d + 11 ∧
      7 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤
        d + 6 ∧
      15 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤
        2 * d + 17 ∧
      8 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤
        d + 13 ∧
      (50 ≤ d →
        13 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤
          2 * d + 1) ∧
      (100 ≤ d →
        15 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤
          2 * d + 1) ∧
      (200 ≤ d →
        17 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤
          2 * d + 1) ∧
      (500 ≤ d →
        19 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤
          2 * d + 1) ∧
      (1000 ≤ d →
        21 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤
          2 * d + 1) := by
    intro Y d hd
    set S : Finset ℕ := L.filter (fun ℓ => ℓ ≤ Y) with hSdef
    have hd7 : 7 ≤ d := hD7 d hd
    set m := (S.filter (fun ℓ => f ℓ = d)).card with hm
    have hsub : S.filter (fun ℓ => f ℓ = d) ⊆ L := by
      intro ℓ hℓ
      have h1 := (Finset.mem_filter.mp hℓ).1
      rw [hSdef] at h1
      exact (Finset.mem_filter.mp h1).1
    have hprop : ∀ ℓ ∈ S.filter (fun ℓ => f ℓ = d), ℓ ∣ 2 ^ d + 1 ∧ 2 * d ∣ ℓ - 1 := by
      intro ℓ hℓ
      have hℓL : ℓ ∈ L := hsub hℓ
      have hfeq : f ℓ = d := (Finset.mem_filter.mp hℓ).2
      obtain ⟨-, h1, h2⟩ := hfD ℓ hℓL
      rw [hfeq] at h1 h2
      exact ⟨h1, h2⟩
    obtain ⟨-, h43, h2d, -, -, -, -, hcount⟩ :=
      hgroup d (S.filter (fun ℓ => f ℓ = d)) (by omega) hsub hprop
    have hmY : m ≤ Y / (2 * d) := by
      apply hcount
      intro ℓ hℓ
      have h1 := (Finset.mem_filter.mp hℓ).1
      rw [hSdef] at h1
      exact (Finset.mem_filter.mp h1).2
    have h5m : 5 * m ≤ d := by
      by_contra hcon
      push_neg at hcon
      have h32 : 32 ^ m ≤ 43 ^ m := Nat.pow_le_pow_left (by norm_num) m
      have hpow : (32 : ℕ) ^ m = 2 ^ (5 * m) := by
        rw [show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_mul]
      have hle : 2 ^ (d + 1) ≤ 2 ^ (5 * m) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have hpos : 128 ≤ 2 ^ d := by
        have h7 : (2 : ℕ) ^ 7 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd7
        norm_num at h7
        exact h7
      have hsucc : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; ring
      have hcontra : 2 ^ (d + 1) ≤ 2 ^ d + 1 :=
        le_trans hle (by rw [← hpow]; exact le_trans h32 h43)
      omega
    have hmY2 : m * (2 * d) ≤ Y :=
      (Nat.le_div_iff_mul_le (by omega : 0 < 2 * d)).mp hmY
    have h10 : 10 * m ^ 2 ≤ Y := by
      calc 10 * m ^ 2 = (5 * m) * (2 * m) := by ring
        _ ≤ d * (2 * m) := Nat.mul_le_mul_right (2 * m) h5m
        _ = m * (2 * d) := by ring
        _ ≤ Y := hmY2
    have hsqrt : m ≤ Nat.sqrt (Y / 10) := by
      apply Nat.le_sqrt.mpr
      rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 10)]
      have : m * m * 10 = 10 * m ^ 2 := by ring
      omega
    have h27 : 27 * m ≤ 5 * d + 4 := EvenBandFiberCapAux27 m d h43
    have h65 : 65 * m ≤ 12 * d + 11 := EvenBandFiberCapAux65 m d h43
    have hslope := EvenBandFiberCapAuxSlope m d (hresD d hd) h43 h2d
    have hcond50 : 50 ≤ d → 13 * m ≤ 2 * d + 1 := by
      intro hd50
      have h := EvenBandFiberCapAuxPow 101 m d 13 2 (by norm_num)
        (by norm_num)
        (le_trans (Nat.pow_le_pow_left (by omega : 101 ≤ 2 * d + 1) m) h2d)
        (by norm_num)
      omega
    have hcond100 : 100 ≤ d → 15 * m ≤ 2 * d + 1 := by
      intro hd100
      have h := EvenBandFiberCapAuxPow 201 m d 15 2 (by norm_num)
        (by norm_num)
        (le_trans (Nat.pow_le_pow_left (by omega : 201 ≤ 2 * d + 1) m) h2d)
        (by norm_num)
      omega
    have hcond200 : 200 ≤ d → 17 * m ≤ 2 * d + 1 := by
      intro hd200
      have h := EvenBandFiberCapAuxPow 401 m d 17 2 (by norm_num)
        (by norm_num)
        (le_trans (Nat.pow_le_pow_left (by omega : 401 ≤ 2 * d + 1) m) h2d)
        (by norm_num)
      omega
    have hcond500 : 500 ≤ d → 19 * m ≤ 2 * d + 1 := by
      intro hd500
      have h := EvenBandFiberCapAuxPow 1001 m d 19 2 (by norm_num)
        (by norm_num)
        (le_trans (Nat.pow_le_pow_left (by omega : 1001 ≤ 2 * d + 1) m) h2d)
        (by norm_num)
      omega
    have hcond1000 : 1000 ≤ d → 21 * m ≤ 2 * d + 1 := by
      intro hd1000
      have h := EvenBandFiberCapAuxPow 2001 m d 21 2 (by norm_num)
        (by norm_num)
        (le_trans (Nat.pow_le_pow_left (by omega : 2001 ≤ 2 * d + 1) m) h2d)
        (by norm_num)
      omega
    exact ⟨h10, le_min hmY hsqrt, h27, h65, hslope.1, hslope.2.1,
      hslope.2.2, hcond50, hcond100, hcond200, hcond500, hcond1000⟩
  exact hfiber

theorem EvenBandFiberCapAuxOldSmall : ∀ (t : ℕ) (L : Finset ℕ),
    (∀ ℓ ∈ L, 43 ≤ ℓ ∧ (ℓ % 24 = 1 ∨ ℓ % 24 = 11 ∨ ℓ % 24 = 17 ∨ ℓ % 24 = 19) ∧ ∃ d : ℕ, 7 ≤ d ∧ d ∣ 6 * t - 1 ∧ ¬ 3 ∣ d ∧ Odd d ∧ ℓ ∣ 2 ^ d + 1 ∧ 2 * d ∣ ℓ - 1 ∧ 2 * d + 1 ≤ ℓ) →
    ∀ Y : ℕ, (L.filter (fun ℓ => ℓ ≤ Y)).card ≤ (Y / 6 + 4) - 7 := by
  intro t L hstruct
  have hold_small : ∀ Y : ℕ, (L.filter (fun ℓ => ℓ ≤ Y)).card ≤ (Y / 6 + 4) - 7 := by
    intro Y
    set S : Finset ℕ := L.filter (fun ℓ => ℓ ≤ Y) with hSdef
    have hle := Finset.card_le_card_of_injOn
      (fun ℓ => (4 * (ℓ / 24) + (if ℓ % 24 = 1 then 0 else if ℓ % 24 = 11 then 1 else if ℓ % 24 = 17 then 2 else 3)) - 7)
      (s := S) (t := Finset.range ((Y / 6 + 4) - 7)) ?_ ?_
    · rwa [Finset.card_range] at hle
    · intro ℓ hℓ
      rw [hSdef] at hℓ
      have h := Finset.mem_filter.mp hℓ
      have h24 := (hstruct ℓ h.1).2.1
      have hge : 43 ≤ ℓ := (hstruct ℓ h.1).1
      rw [Finset.mem_coe, Finset.mem_range]
      show (4 * (ℓ / 24) + (if ℓ % 24 = 1 then 0 else if ℓ % 24 = 11 then 1 else if ℓ % 24 = 17 then 2 else 3)) - 7 < (Y / 6 + 4) - 7
      rcases h24 with h24 | h24 | h24 | h24 <;> simp [h24] <;> omega
    · intro a ha b hb hab
      rw [hSdef] at ha hb
      have haL := (Finset.mem_filter.mp ha).1
      have hbL := (Finset.mem_filter.mp hb).1
      have ha24 := (hstruct a haL).2.1
      have hb24 := (hstruct b hbL).2.1
      have hage : 43 ≤ a := (hstruct a haL).1
      have hbge : 43 ≤ b := (hstruct b hbL).1
      simp only [] at hab
      rcases ha24 with ha24 | ha24 | ha24 | ha24 <;> rcases hb24 with hb24 | hb24 | hb24 | hb24 <;>
        simp [ha24, hb24] at hab <;> omega
  exact hold_small

theorem EvenBandFiberCapAuxLarge : ∀ (t B : ℕ) (L : Finset ℕ), 0 < t →
    (∀ ℓ ∈ L, Nat.Prime ℓ ∧ ℓ ≠ 3 ∧ ℓ ≠ 11 ∧ ℓ ∣ 2 ^ (6 * t - 1) + 1) →
    (∏ ℓ ∈ L, ℓ) ∣ 2 ^ (6 * t - 1) + 1 →
    2 ^ (6 * t - 1) + 1 ≤ 3 ^ (B + 1) + 1 →
    (∀ s : Finset ℕ, ∀ c : ℕ, (∀ ℓ ∈ s, c ≤ ℓ) → c ^ s.card ≤ ∏ ℓ ∈ s, ℓ) →
    ∀ Y : ℕ, (Y + 1) ^ (L.filter (fun ℓ => Y < ℓ)).card ≤ 3 ^ B := by
  intro t B L ht hmem hprod_dvd hNle hpow_le_prod
  have h3dvd : 3 ∣ 2 ^ (6 * t - 1) + 1 := by
    have hexp : 6 * t - 1 = 2 * (3 * t - 1) + 1 := by omega
    have hpow : 2 ^ (6 * t - 1) = 2 * 4 ^ (3 * t - 1) := by
      rw [hexp, pow_succ, pow_mul]
      ring
    have hmod : 4 ^ (3 * t - 1) % 3 = 1 := by
      rw [Nat.pow_mod]
      norm_num
    rw [hpow]
    exact Nat.dvd_of_mod_eq_zero (by omega)
  intro Y
  have hprod_large_dvd : (∏ ℓ ∈ L.filter (fun ℓ => Y < ℓ), ℓ) ∣
      2 ^ (6 * t - 1) + 1 := by
    apply dvd_trans _ hprod_dvd
    exact ⟨∏ ℓ ∈ L.filter (fun ℓ => ¬ Y < ℓ), ℓ,
      (Finset.prod_filter_mul_prod_filter_not L (fun ℓ => Y < ℓ)
        (fun ℓ => ℓ)).symm⟩
  have hcop : Nat.Coprime 3 (∏ ℓ ∈ L.filter (fun ℓ => Y < ℓ), ℓ) := by
    rw [Nat.coprime_prod_right_iff]
    intro ℓ hℓ
    have hℓL : ℓ ∈ L := (Finset.mem_filter.mp hℓ).1
    have hprime : Nat.Prime ℓ := (hmem ℓ hℓL).1
    have hne : ℓ ≠ 3 := (hmem ℓ hℓL).2.1
    rw [Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 3)]
    intro hdvd
    rcases hprime.eq_one_or_self_of_dvd 3 hdvd with h | h
    · omega
    · exact hne h.symm
  have h3prod_dvd : 3 * (∏ ℓ ∈ L.filter (fun ℓ => Y < ℓ), ℓ) ∣
      2 ^ (6 * t - 1) + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h3dvd hprod_large_dvd
  have h3prod_le : 3 * (∏ ℓ ∈ L.filter (fun ℓ => Y < ℓ), ℓ) ≤
      3 ^ (B + 1) + 1 :=
    le_trans (Nat.le_of_dvd (by positivity) h3prod_dvd) hNle
  have hprod_le : (∏ ℓ ∈ L.filter (fun ℓ => Y < ℓ), ℓ) ≤ 3 ^ B := by
    have h3pow : 3 ^ (B + 1) = 3 * 3 ^ B := by
      rw [pow_succ]
      ring
    omega
  have hpow : (Y + 1) ^ (L.filter (fun ℓ => Y < ℓ)).card
      ≤ ∏ ℓ ∈ L.filter (fun ℓ => Y < ℓ), ℓ := by
    apply hpow_le_prod
    intro ℓ hℓ
    have h := (Finset.mem_filter.mp hℓ).2
    omega
  exact le_trans hpow hprod_le

theorem EvenBandFiberCapAuxTauPow : ∀ n : ℕ, 0 < n → ¬ 2 ∣ n → ¬ 3 ∣ n →
    ∀ u : ℕ, n < 5 ^ (u + 1) → n.divisors.card ≤ 2 ^ u := by
  intro n hn h2 h3 u hu
  have hcard : n.divisors.card =
      n.factorization.prod (fun p k => k + 1) :=
    Nat.card_divisors (by omega)
  have hsupp : ∀ p ∈ n.factorization.support, 5 ≤ p := by
    intro p hp
    rw [Nat.support_factorization] at hp
    have hmem := Nat.mem_primeFactors.mp hp
    have hprime : Nat.Prime p := hmem.1
    have hdvd : p ∣ n := hmem.2.1
    have hp2 : p ≠ 2 := by
      intro h
      rw [h] at hdvd
      exact h2 hdvd
    have hp3 : p ≠ 3 := by
      intro h
      rw [h] at hdvd
      exact h3 hdvd
    by_contra hcon
    push_neg at hcon
    have hpge : 2 ≤ p := hprime.two_le
    interval_cases p
    · exact hp2 rfl
    · exact hp3 rfl
    · norm_num at hprime
  have hle1 : n.factorization.prod (fun p k => k + 1) ≤
      ∏ p ∈ n.factorization.support, 2 ^ (n.factorization p) := by
    rw [Finsupp.prod]
    apply Finset.prod_le_prod'
    intro p hp
    have hpos : 0 < n.factorization p := by
      rw [Finsupp.mem_support_iff] at hp
      omega
    have h : ∀ e : ℕ, e + 1 ≤ 2 ^ e := by
      intro e
      induction e with
      | zero => norm_num
      | succ e ih =>
          have h2e : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by norm_num)
          rw [pow_succ]
          omega
    exact h (n.factorization p)
  have hle2 : ∏ p ∈ n.factorization.support, 2 ^ (n.factorization p) =
      2 ^ (∑ p ∈ n.factorization.support, n.factorization p) :=
    Finset.prod_pow_eq_pow_sum _ _ _
  have hle3 : 5 ^ (∑ p ∈ n.factorization.support, n.factorization p) ≤ n := by
    have hprod : n.factorization.prod (fun p k => p ^ k) = n :=
      Nat.prod_factorization_pow_eq_self (by omega)
    rw [Finsupp.prod] at hprod
    calc 5 ^ (∑ p ∈ n.factorization.support, n.factorization p)
        = ∏ p ∈ n.factorization.support, 5 ^ (n.factorization p) :=
          (Finset.prod_pow_eq_pow_sum _ _ _).symm
      _ ≤ ∏ p ∈ n.factorization.support, p ^ (n.factorization p) := by
          apply Finset.prod_le_prod'
          intro p hp
          exact Nat.pow_le_pow_left (hsupp p hp) _
      _ = n := hprod
  have hsum_le : (∑ p ∈ n.factorization.support, n.factorization p) ≤ u := by
    by_contra hcon
    push_neg at hcon
    have h5 : 5 ^ (u + 1) ≤
        5 ^ (∑ p ∈ n.factorization.support, n.factorization p) :=
      Nat.pow_le_pow_right (by norm_num) hcon
    omega
  rw [hle2] at hle1
  rw [hcard]
  exact le_trans hle1 (Nat.pow_le_pow_right (by norm_num) hsum_le)

theorem EvenBandFiberCapAuxTau : ∀ n : ℕ, 0 < n → n.divisors.card ≤ 2 * Nat.sqrt n := by
  have htau : ∀ n : ℕ, 0 < n → n.divisors.card ≤ 2 * Nat.sqrt n := by
    intro n hn
    set r : ℕ := Nat.sqrt n with hr
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := n.divisors) (fun d => d ≤ r)
    have hlow : (n.divisors.filter (fun d => d ≤ r)).card ≤ r := by
      have hsub : n.divisors.filter (fun d => d ≤ r) ⊆ Finset.Icc 1 r := by
        intro d hd
        have h := Finset.mem_filter.mp hd
        have hdpos : 0 < d := by
          by_contra hcon
          push_neg at hcon
          interval_cases d
          have hdvd := (Nat.mem_divisors.mp h.1).1
          simp at hdvd
          omega
        rw [Finset.mem_Icc]
        exact ⟨hdpos, h.2⟩
      calc (n.divisors.filter (fun d => d ≤ r)).card ≤ (Finset.Icc 1 r).card :=
            Finset.card_le_card hsub
        _ ≤ r := by
            rw [Nat.card_Icc]
            omega
    have hhigh : (n.divisors.filter (fun d => ¬ d ≤ r)).card ≤ r := by
      have hle := Finset.card_le_card_of_injOn (fun d => n / d)
        (s := n.divisors.filter (fun d => ¬ d ≤ r)) (t := Finset.Icc 1 r) ?_ ?_
      · rw [Nat.card_Icc] at hle
        omega
      · intro d hd
        have h := Finset.mem_filter.mp hd
        have hdvd := (Nat.mem_divisors.mp h.1).1
        obtain ⟨q, hq⟩ := hdvd
        have hdpos : 0 < d := by omega
        have hqpos : 0 < q := by
          by_contra hcon
          push_neg at hcon
          interval_cases q
          simp at hq
          omega
        have hdiv : n / d = q := by
          rw [hq]
          exact Nat.mul_div_cancel_left q hdpos
        have hqle : q ≤ r := by
          by_contra hcon
          push_neg at hcon
          have hmul : (r + 1) * (r + 1) ≤ d * q :=
            Nat.mul_le_mul (by omega) (by omega)
          have hle_sqrt : (r + 1) * (r + 1) ≤ n := by omega
          have hsqrt := Nat.le_sqrt.mpr hle_sqrt
          rw [← hr] at hsqrt
          omega
        rw [Finset.mem_coe, Finset.mem_Icc]
        change 1 ≤ n / d ∧ n / d ≤ r
        rw [hdiv]
        exact ⟨hqpos, hqle⟩
      · intro a ha b hb hab
        have ha1 := Finset.mem_filter.mp ha
        have hb1 := Finset.mem_filter.mp hb
        obtain ⟨qa, hqa⟩ := (Nat.mem_divisors.mp ha1.1).1
        obtain ⟨qb, hqb⟩ := (Nat.mem_divisors.mp hb1.1).1
        have hapos : 0 < a := by omega
        have hbpos : 0 < b := by omega
        have hqapos : 0 < qa := by
          by_contra hcon
          push_neg at hcon
          interval_cases qa
          simp at hqa
          omega
        have hdiva : n / a = qa := by
          rw [hqa]
          exact Nat.mul_div_cancel_left qa hapos
        have hdivb : n / b = qb := by
          rw [hqb]
          exact Nat.mul_div_cancel_left qb hbpos
        change n / a = n / b at hab
        rw [hdiva, hdivb] at hab
        have heq : a * qa = b * qa := by
          calc a * qa = n := hqa.symm
            _ = b * qb := hqb
            _ = b * qa := by rw [hab]
        exact Nat.mul_right_cancel hqapos heq
    omega
  exact htau

theorem EvenBandFiberCapAuxResidueCount : ∀ r : ℕ,
      ((Finset.Icc 1 r).filter (fun d => d % 6 = 1 ∨ d % 6 = 5)).card ≤
        r / 3 + 1 := by
  have hresidue_count : ∀ r : ℕ,
      ((Finset.Icc 1 r).filter (fun d => d % 6 = 1 ∨ d % 6 = 5)).card ≤
        r / 3 + 1 := by
    intro r
    have hle := Finset.card_le_card_of_injOn
      (fun d => if d % 6 = 1 then 2 * (d / 6) else 2 * (d / 6) + 1)
      (s := (Finset.Icc 1 r).filter (fun d => d % 6 = 1 ∨ d % 6 = 5))
      (t := Finset.range (r / 3 + 1)) ?_ ?_
    · rwa [Finset.card_range] at hle
    · intro d hd
      have h := Finset.mem_filter.mp hd
      have hIcc := Finset.mem_Icc.mp h.1
      rw [Finset.mem_coe, Finset.mem_range]
      show (if d % 6 = 1 then 2 * (d / 6) else 2 * (d / 6) + 1) < r / 3 + 1
      rcases h.2 with hres | hres <;> simp [hres] <;> omega
    · intro a ha b hb hab
      have ha2 := (Finset.mem_filter.mp ha).2
      have hb2 := (Finset.mem_filter.mp hb).2
      change (if a % 6 = 1 then 2 * (a / 6) else 2 * (a / 6) + 1) =
        (if b % 6 = 1 then 2 * (b / 6) else 2 * (b / 6) + 1) at hab
      rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2 <;>
        simp [ha2, hb2] at hab <;> omega
  exact hresidue_count

theorem EvenBandFiberCapAuxDMod6 : ∀ (t : ℕ) (D : Finset ℕ), 0 < t →
    (∀ d ∈ D, 7 ≤ d ∧ d ∣ 6 * t - 1 ∧ ¬ 3 ∣ d ∧ Odd d) →
    D.card ≤ 2 * (Nat.sqrt (6 * t - 1) / 3 + 1) := by
  intro t D ht hDprop
  have hresidue_count : ∀ r : ℕ,
      ((Finset.Icc 1 r).filter (fun d => d % 6 = 1 ∨ d % 6 = 5)).card ≤
        r / 3 + 1 := EvenBandFiberCapAuxResidueCount
  have hD_mod6 : D.card ≤ 2 * (Nat.sqrt (6 * t - 1) / 3 + 1) := by
    set r : ℕ := Nat.sqrt (6 * t - 1) with hr
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := D) (fun d => d ≤ r)
    have hres : ∀ d : ℕ, d ∣ 6 * t - 1 → d % 6 = 1 ∨ d % 6 = 5 := by
      intro d hdvd
      have hmod2 : d % 2 = 1 := by
        by_contra hcon
        have h2 : 2 ∣ d := by omega
        obtain ⟨u, hu⟩ := dvd_trans h2 hdvd
        omega
      have hmod3 : d % 3 ≠ 0 := by
        intro hcon
        have h3 : 3 ∣ d := Nat.dvd_of_mod_eq_zero hcon
        obtain ⟨u, hu⟩ := dvd_trans h3 hdvd
        omega
      omega
    have hlow : (D.filter (fun d => d ≤ r)).card ≤ r / 3 + 1 := by
      apply le_trans _ (hresidue_count r)
      apply Finset.card_le_card
      intro d hd
      have h := Finset.mem_filter.mp hd
      obtain ⟨hd7, hdvd, -, -⟩ := hDprop d h.1
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, h.2⟩, hres d hdvd⟩
    have hhigh : (D.filter (fun d => ¬ d ≤ r)).card ≤ r / 3 + 1 := by
      apply le_trans _ (hresidue_count r)
      have hle := Finset.card_le_card_of_injOn (fun d => (6 * t - 1) / d)
        (s := D.filter (fun d => ¬ d ≤ r))
        (t := (Finset.Icc 1 r).filter (fun d => d % 6 = 1 ∨ d % 6 = 5)) ?_ ?_
      · exact hle
      · intro d hd
        have h := Finset.mem_filter.mp hd
        obtain ⟨hd7, hdvd, -, -⟩ := hDprop d h.1
        obtain ⟨q, hq⟩ := hdvd
        have hdpos : 0 < d := by omega
        have hqpos : 0 < q := by
          by_contra hcon
          push_neg at hcon
          interval_cases q
          simp at hq
          omega
        have hdiv : (6 * t - 1) / d = q := by
          rw [hq]
          exact Nat.mul_div_cancel_left q hdpos
        have hqle : q ≤ r := by
          by_contra hcon
          push_neg at hcon
          have hmul : (r + 1) * (r + 1) ≤ d * q :=
            Nat.mul_le_mul (by omega) (by omega)
          have hle_sqrt : (r + 1) * (r + 1) ≤ 6 * t - 1 := by omega
          have hsqrt := Nat.le_sqrt.mpr hle_sqrt
          rw [← hr] at hsqrt
          omega
        have hqdvd : q ∣ 6 * t - 1 := ⟨d, by rw [hq]; ring⟩
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
        change (1 ≤ (6 * t - 1) / d ∧ (6 * t - 1) / d ≤ r) ∧
          ((6 * t - 1) / d % 6 = 1 ∨ (6 * t - 1) / d % 6 = 5)
        rw [hdiv]
        exact ⟨⟨hqpos, hqle⟩, hres q hqdvd⟩
      · intro a ha b hb hab
        have ha1 := Finset.mem_filter.mp ha
        have hb1 := Finset.mem_filter.mp hb
        obtain ⟨qa, hqa⟩ := (hDprop a ha1.1).2.1
        obtain ⟨qb, hqb⟩ := (hDprop b hb1.1).2.1
        have hapos : 0 < a := by
          have := (hDprop a ha1.1).1
          omega
        have hbpos : 0 < b := by
          have := (hDprop b hb1.1).1
          omega
        have hqapos : 0 < qa := by
          by_contra hcon
          push_neg at hcon
          interval_cases qa
          simp at hqa
          omega
        have hdiva : (6 * t - 1) / a = qa := by
          rw [hqa]
          exact Nat.mul_div_cancel_left qa hapos
        have hdivb : (6 * t - 1) / b = qb := by
          rw [hqb]
          exact Nat.mul_div_cancel_left qb hbpos
        change (6 * t - 1) / a = (6 * t - 1) / b at hab
        rw [hdiva, hdivb] at hab
        have heq : a * qa = b * qa := by
          calc a * qa = 6 * t - 1 := hqa.symm
            _ = b * qb := hqb
            _ = b * qa := by rw [hab]
        exact Nat.mul_right_cancel hqapos heq
    omega
  exact hD_mod6

theorem EvenBandFiberCapAuxBandSmall : ∀ (B : ℕ) (L D : Finset ℕ),
    (∀ Y : ℕ, (L.filter (fun ℓ => ℓ ≤ Y)).card ≤
      ∑ d ∈ D, min (Y / (2 * d)) (Nat.sqrt (Y / 10))) →
    D.card ≤ 2 * (Nat.sqrt ((8 * B + 11) / 5) / 3 + 1) →
    (∀ Y : ℕ, L.card = (L.filter (fun ℓ => ℓ ≤ Y)).card +
      (L.filter (fun ℓ => Y < ℓ)).card) →
    (∀ Y : ℕ, (Y + 1) ^ (L.filter (fun ℓ => Y < ℓ)).card ≤
      3 ^ B) →
    (∀ d ∈ D, d % 6 = 1 ∨ d % 6 = 5) →
    (∀ d ∈ D, 7 ≤ d) →
    (∀ r : ℕ, ((Finset.Icc 1 r).filter
      (fun d => d % 6 = 1 ∨ d % 6 = 5)).card ≤ r / 3 + 1) →
    (∀ Y u : ℕ, 0 < u →
      (L.filter (fun ℓ => ℓ ≤ Y)).card ≤
        (u / 3 + 1) * Nat.sqrt (Y / 10) + D.card * (Y / (2 * u))) ∧ (∀ Y u : ℕ, 0 < u →
      (L.filter (fun ℓ => ℓ ≤ Y)).card ≤
        (u / 3 + 1) * Nat.sqrt (Y / 10) +
          (2 * (Nat.sqrt ((8 * B + 11) / 5) / 3 + 1)) * (Y / (2 * u))) ∧ (∀ s k u : ℕ, 0 < u → 3 ^ k ≤ 10 * s ^ 2 + 1 →
      k * L.card ≤ k * ((u / 3 + 1) * s +
        (2 * (Nat.sqrt ((8 * B + 11) / 5) / 3 + 1)) * ((10 * s ^ 2) / (2 * u))) +
        B) := by
  intro B L D hmin_sum hD_tight_B hcard_parts hlarge hresidue_D hD7 hresidue_count
  have hband_sum : ∀ Y u : ℕ, 0 < u →
      (∑ d ∈ D, min (Y / (2 * d)) (Nat.sqrt (Y / 10))) ≤
        (u / 3 + 1) * Nat.sqrt (Y / 10) + D.card * (Y / (2 * u)) := by
    intro Y u hu
    have hsplit := Finset.sum_filter_add_sum_filter_not D (fun d => d ≤ u)
      (fun d => min (Y / (2 * d)) (Nat.sqrt (Y / 10)))
    have hlow_card : (D.filter (fun d => d ≤ u)).card ≤ u / 3 + 1 := by
      apply le_trans _ (hresidue_count u)
      apply Finset.card_le_card
      intro d hd
      have h := Finset.mem_filter.mp hd
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_Icc.mpr ⟨by have := hD7 d h.1; omega, h.2⟩,
        hresidue_D d h.1⟩
    have hlow : (∑ d ∈ D.filter (fun d => d ≤ u),
        min (Y / (2 * d)) (Nat.sqrt (Y / 10))) ≤
        (u / 3 + 1) * Nat.sqrt (Y / 10) := by
      apply le_trans _ (Nat.mul_le_mul_right (Nat.sqrt (Y / 10)) hlow_card)
      calc (∑ d ∈ D.filter (fun d => d ≤ u),
            min (Y / (2 * d)) (Nat.sqrt (Y / 10)))
          ≤ ∑ _d ∈ D.filter (fun d => d ≤ u), Nat.sqrt (Y / 10) :=
            Finset.sum_le_sum (fun d _ => min_le_right _ _)
        _ = (D.filter (fun d => d ≤ u)).card * Nat.sqrt (Y / 10) := by
            rw [Finset.sum_const, smul_eq_mul]
    have hhigh : (∑ d ∈ D.filter (fun d => ¬ d ≤ u),
        min (Y / (2 * d)) (Nat.sqrt (Y / 10))) ≤ D.card * (Y / (2 * u)) := by
      apply le_trans _ (Nat.mul_le_mul_right (Y / (2 * u))
        (Finset.card_filter_le D (fun d => ¬ d ≤ u)))
      calc (∑ d ∈ D.filter (fun d => ¬ d ≤ u),
            min (Y / (2 * d)) (Nat.sqrt (Y / 10)))
          ≤ ∑ _d ∈ D.filter (fun d => ¬ d ≤ u), Y / (2 * u) := by
            apply Finset.sum_le_sum
            intro d hd
            have hdu : u < d := by
              have h := (Finset.mem_filter.mp hd).2
              omega
            apply le_trans (min_le_left _ _)
            have h1 : Y / (2 * d) * (2 * d) ≤ Y := Nat.div_mul_le_self Y (2 * d)
            have h2 : Y / (2 * d) * (2 * u) ≤ Y / (2 * d) * (2 * d) :=
              Nat.mul_le_mul_left (Y / (2 * d)) (by omega)
            exact (Nat.le_div_iff_mul_le (by omega : 0 < 2 * u)).mpr
              (le_trans h2 h1)
        _ = (D.filter (fun d => ¬ d ≤ u)).card * (Y / (2 * u)) := by
            rw [Finset.sum_const, smul_eq_mul]
    omega
  have hband_small : ∀ Y u : ℕ, 0 < u →
      (L.filter (fun ℓ => ℓ ≤ Y)).card ≤
        (u / 3 + 1) * Nat.sqrt (Y / 10) + D.card * (Y / (2 * u)) :=
    fun Y u hu => le_trans (hmin_sum Y) (hband_sum Y u hu)
  have hband_small_B : ∀ Y u : ℕ, 0 < u →
      (L.filter (fun ℓ => ℓ ≤ Y)).card ≤
        (u / 3 + 1) * Nat.sqrt (Y / 10) +
          (2 * (Nat.sqrt ((8 * B + 11) / 5) / 3 + 1)) * (Y / (2 * u)) := by
    intro Y u hu
    have h := hband_small Y u hu
    have hmul : D.card * (Y / (2 * u)) ≤
        (2 * (Nat.sqrt ((8 * B + 11) / 5) / 3 + 1)) * (Y / (2 * u)) :=
      Nat.mul_le_mul_right (Y / (2 * u)) hD_tight_B
    omega
  have htradeoff_band : ∀ s k u : ℕ, 0 < u → 3 ^ k ≤ 10 * s ^ 2 + 1 →
      k * L.card ≤ k * ((u / 3 + 1) * s +
        (2 * (Nat.sqrt ((8 * B + 11) / 5) / 3 + 1)) * ((10 * s ^ 2) / (2 * u))) +
        B := by
    intro s k u hu hk
    have hsqrtY : Nat.sqrt (10 * s ^ 2 / 10) = s := by
      rw [Nat.mul_div_cancel_left (s ^ 2) (by norm_num : 0 < 10),
        show s ^ 2 = s * s by ring]
      apply le_antisymm
      · have h := Nat.sqrt_le (s * s)
        nlinarith [h]
      · exact Nat.le_sqrt.mpr le_rfl
    have hsmall0 : (L.filter (fun ℓ => ℓ ≤ 10 * s ^ 2)).card ≤
        (u / 3 + 1) * s +
          (2 * (Nat.sqrt ((8 * B + 11) / 5) / 3 + 1)) * ((10 * s ^ 2) / (2 * u)) := by
      have h := hband_small_B (10 * s ^ 2) u hu
      rw [hsqrtY] at h
      exact h
    have hke : k * (L.filter (fun ℓ => 10 * s ^ 2 < ℓ)).card ≤ B := by
      by_contra hcon
      push_neg at hcon
      have hlarge0 := hlarge (10 * s ^ 2)
      have h1 : (3 ^ k) ^ (L.filter (fun ℓ => 10 * s ^ 2 < ℓ)).card ≤
          (10 * s ^ 2 + 1) ^ (L.filter (fun ℓ => 10 * s ^ 2 < ℓ)).card :=
        Nat.pow_le_pow_left hk _
      have h2 : 3 ^ (B + 1) ≤
          3 ^ (k * (L.filter (fun ℓ => 10 * s ^ 2 < ℓ)).card) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : (3 ^ k) ^ (L.filter (fun ℓ => 10 * s ^ 2 < ℓ)).card =
          3 ^ (k * (L.filter (fun ℓ => 10 * s ^ 2 < ℓ)).card) := by
        rw [← pow_mul]
      have h4 : 3 ^ (B + 1) = 3 * 3 ^ B := by
        rw [pow_succ]
        ring
      have h5 : 1 ≤ 3 ^ B := Nat.one_le_pow B 3 (by norm_num)
      omega
    have hsplit0 := hcard_parts (10 * s ^ 2)
    calc k * L.card = k * (L.filter (fun ℓ => ℓ ≤ 10 * s ^ 2)).card +
            k * (L.filter (fun ℓ => 10 * s ^ 2 < ℓ)).card := by
          rw [hsplit0]
          ring
      _ ≤ k * ((u / 3 + 1) * s +
            (2 * (Nat.sqrt ((8 * B + 11) / 5) / 3 + 1)) *
              ((10 * s ^ 2) / (2 * u))) + B :=
          Nat.add_le_add (Nat.mul_le_mul_left k hsmall0) hke

  exact ⟨hband_small, hband_small_B, htradeoff_band⟩

theorem EvenBandFiberCapAuxDTight : ∀ (t B : ℕ) (D : Finset ℕ), 0 < t →
    (∀ d ∈ D, 7 ≤ d ∧ d ∣ 6 * t - 1 ∧ ¬ 3 ∣ d ∧ Odd d) →
    (∀ u : ℕ, (D.filter (fun d => d ≤ u)).card ≤ u / 3 - 1) →
    5 * (6 * t - 1) ≤ 8 * B + 11 →
    (D.card ≤ 2 * (Nat.sqrt (6 * t - 1) / 3) + 1) ∧ (D.card ≤
      2 * (Nat.sqrt ((8 * B + 11) / 5) / 3) + 1) := by
  intro t B D ht hDprop hcount_low_tight h6t5
  have hD_tight2 : D.card ≤ 2 * (Nat.sqrt (6 * t - 1) / 3) + 1 := by
    set r : ℕ := Nat.sqrt (6 * t - 1) with hr
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := D) (fun d => d ≤ r)
    have hlow : (D.filter (fun d => d ≤ r)).card ≤ r / 3 - 1 :=
      hcount_low_tight r
    have hhigh : (D.filter (fun d => ¬ d ≤ r)).card ≤ r / 3 + 1 := by
      have hqprop : ∀ d ∈ D.filter (fun d => ¬ d ≤ r),
          (6 * t - 1) / d ∣ 6 * t - 1 ∧ (6 * t - 1) / d ≤ r ∧
            ((6 * t - 1) / d % 6 = 1 ∨ (6 * t - 1) / d % 6 = 5) := by
        intro d hd
        have h := Finset.mem_filter.mp hd
        obtain ⟨hd7, hdvd, -, -⟩ := hDprop d h.1
        obtain ⟨q, hq⟩ := hdvd
        have hdpos : 0 < d := by omega
        have hqpos : 0 < q := by
          by_contra hcon
          push_neg at hcon
          interval_cases q
          simp at hq
          omega
        have hdiv : (6 * t - 1) / d = q := by
          rw [hq]
          exact Nat.mul_div_cancel_left q hdpos
        have hqle : q ≤ r := by
          by_contra hcon
          push_neg at hcon
          have hmul : (r + 1) * (r + 1) ≤ d * q :=
            Nat.mul_le_mul (by omega) (by omega)
          have hle_sqrt : (r + 1) * (r + 1) ≤ 6 * t - 1 := by omega
          have hsqrt := Nat.le_sqrt.mpr hle_sqrt
          rw [← hr] at hsqrt
          omega
        have hqdvd : q ∣ 6 * t - 1 := ⟨d, by rw [hq]; ring⟩
        have hqres : q % 6 = 1 ∨ q % 6 = 5 := by
          have hmod2 : q % 2 = 1 := by
            by_contra hcon
            have h2 : 2 ∣ q := by omega
            obtain ⟨u, hu⟩ := dvd_trans h2 hqdvd
            omega
          have hmod3 : q % 3 ≠ 0 := by
            intro hcon
            have h3 : 3 ∣ q := Nat.dvd_of_mod_eq_zero hcon
            obtain ⟨u, hu⟩ := dvd_trans h3 hqdvd
            omega
          omega
        rw [hdiv]
        exact ⟨hqdvd, hqle, hqres⟩
      have hle := Finset.card_le_card_of_injOn
        (fun d => ((6 * t - 1) / d) / 3)
        (s := D.filter (fun d => ¬ d ≤ r))
        (t := Finset.Icc 0 (r / 3)) ?_ ?_
      · rw [Nat.card_Icc] at hle
        omega
      · intro d hd
        have hq := hqprop d hd
        rw [Finset.mem_coe, Finset.mem_Icc]
        show 0 ≤ ((6 * t - 1) / d) / 3 ∧ ((6 * t - 1) / d) / 3 ≤ r / 3
        exact ⟨Nat.zero_le _, Nat.div_le_div_right hq.2.1⟩
      · intro p hp q hq hpq
        have hpq2 := hqprop p hp
        have hqq2 := hqprop q hq
        change ((6 * t - 1) / p) / 3 = ((6 * t - 1) / q) / 3 at hpq
        have hquot : (6 * t - 1) / p = (6 * t - 1) / q := by omega
        obtain ⟨qp, hqp⟩ := (hDprop p (Finset.mem_filter.mp hp).1).2.1
        obtain ⟨qq, hqq⟩ := (hDprop q (Finset.mem_filter.mp hq).1).2.1
        have hppos : 0 < p := by
          have := (hDprop p (Finset.mem_filter.mp hp).1).1
          omega
        have hqpos2 : 0 < q := by
          have := (hDprop q (Finset.mem_filter.mp hq).1).1
          omega
        have hqppos : 0 < qp := by
          by_contra hcon
          push_neg at hcon
          interval_cases qp
          simp at hqp
          omega
        have hdivp : (6 * t - 1) / p = qp := by
          rw [hqp]
          exact Nat.mul_div_cancel_left qp hppos
        have hdivq : (6 * t - 1) / q = qq := by
          rw [hqq]
          exact Nat.mul_div_cancel_left qq hqpos2
        rw [hdivp, hdivq] at hquot
        have heq : p * qp = q * qp := by
          calc p * qp = 6 * t - 1 := hqp.symm
            _ = q * qq := hqq
            _ = q * qp := by rw [hquot]
        exact Nat.mul_right_cancel hqppos heq
    omega
  have hD_tight2_B : D.card ≤
      2 * (Nat.sqrt ((8 * B + 11) / 5) / 3) + 1 := by
    have hnle : 6 * t - 1 ≤ (8 * B + 11) / 5 := by
      rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 5)]
      omega
    have hsqrt : Nat.sqrt (6 * t - 1) ≤ Nat.sqrt ((8 * B + 11) / 5) := by
      apply Nat.le_sqrt.mpr
      have h := Nat.sqrt_le (6 * t - 1)
      omega
    have hdiv : Nat.sqrt (6 * t - 1) / 3 ≤
        Nat.sqrt ((8 * B + 11) / 5) / 3 :=
      Nat.div_le_div_right hsqrt
    omega
  exact ⟨hD_tight2, hD_tight2_B⟩

theorem Conjectures.ArxivProblems.EvenBandBlockingSetFiberTauPowBandBound : (∀ t B : ℕ, ∀ L : Finset ℕ, 0 < t → 2 ^ (6 * t) ≤ 2 * 3 ^ (B + 1) + 1 → L = (2 ^ (6 * t - 1) + 1).divisors.filter (fun ℓ => Nat.Prime ℓ ∧ ℓ ≠ 3 ∧ ℓ ≠ 11 ∧ ℓ ≤ 2 * 3 ^ B + 1) → (∀ ℓ ∈ L, 43 ≤ ℓ ∧ (ℓ % 24 = 1 ∨ ℓ % 24 = 11 ∨ ℓ % 24 = 17 ∨ ℓ % 24 = 19) ∧ ∃ d : ℕ, 7 ≤ d ∧ d ∣ 6 * t - 1 ∧ ¬ 3 ∣ d ∧ Odd d ∧ ℓ ∣ 2 ^ d + 1 ∧ 2 * d ∣ ℓ - 1 ∧ 2 * d + 1 ≤ ℓ) ∧ 6 * t - 1 ≤ 2 * B + 2 ∧ 5 * (6 * t - 1) ≤ 8 * B + 11 ∧ ∀ Y : ℕ, ∃ D : Finset ℕ, ∃ f : ℕ → ℕ, D = (6 * t - 1).divisors.filter (fun d => 7 ≤ d ∧ ¬ 3 ∣ d ∧ Odd d) ∧ (∀ ℓ ∈ L, f ℓ ∈ D ∧ ℓ ∣ 2 ^ (f ℓ) + 1 ∧ 2 * f ℓ ∣ ℓ - 1) ∧ (L.filter (fun ℓ => ℓ ≤ Y)).card ≤ ∑ d ∈ D, min (Y / (2 * d)) (Nat.sqrt (Y / 10)) ∧ (L.filter (fun ℓ => ℓ ≤ Y)).card ≤ D.card * Nat.sqrt (Y / 10) ∧ D.card ≤ (6 * t - 1).divisors.card ∧ D.card ≤ 2 * Nat.sqrt (6 * t - 1) ∧ D.card ≤ 2 * Nat.sqrt (2 * B + 2) ∧ D.card ≤ 2 * (Nat.sqrt (6 * t - 1) / 3 + 1) ∧ D.card ≤ 2 * (Nat.sqrt ((8 * B + 11) / 5) / 3 + 1) ∧ (L.filter (fun ℓ => ℓ ≤ Y)).card ≤ (2 * Nat.sqrt (2 * B + 2)) * Nat.sqrt (Y / 10) ∧ (L.filter (fun ℓ => ℓ ≤ Y)).card ≤ (2 * (Nat.sqrt ((8 * B + 11) / 5) / 3 + 1)) * Nat.sqrt (Y / 10) ∧ (∀ d ∈ D, 10 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ^ 2 ≤ Y) ∧ L.card ≤ D.card * Nat.sqrt (Y / 10) + (L.filter (fun ℓ => Y < ℓ)).card ∧ L.card ≤ ((Y / 6 + 4) - 7) + (L.filter (fun ℓ => Y < ℓ)).card ∧ (Y + 1) ^ (L.filter (fun ℓ => Y < ℓ)).card ≤ 3 ^ B ∧ (∀ s k : ℕ, 3 ^ k ≤ 10 * s ^ 2 + 1 → k * L.card ≤ k * (2 * Nat.sqrt (2 * B + 2) * s) + B) ∧ (∀ s k : ℕ, 3 ^ k ≤ 10 * s ^ 2 + 1 → k * L.card ≤ k * ((2 * (Nat.sqrt ((8 * B + 11) / 5) / 3 + 1)) * s) + B) ∧ (∀ u : ℕ, 0 < u → (L.filter (fun ℓ => ℓ ≤ Y)).card ≤ (u / 3 + 1) * Nat.sqrt (Y / 10) + D.card * (Y / (2 * u))) ∧ (∀ u : ℕ, 0 < u → (L.filter (fun ℓ => ℓ ≤ Y)).card ≤ (u / 3 + 1) * Nat.sqrt (Y / 10) + (2 * (Nat.sqrt ((8 * B + 11) / 5) / 3 + 1)) * (Y / (2 * u))) ∧ (∀ s k u : ℕ, 0 < u → 3 ^ k ≤ 10 * s ^ 2 + 1 → k * L.card ≤ k * ((u / 3 + 1) * s + (2 * (Nat.sqrt ((8 * B + 11) / 5) / 3 + 1)) * ((10 * s ^ 2) / (2 * u))) + B) ∧ D.card ≤ 2 * (Nat.sqrt (6 * t - 1) / 3) + 1 ∧ D.card ≤ (2 * (Nat.sqrt ((8 * B + 11) / 5) / 3) + 1) ∧ (∀ u : ℕ, (8 * B + 11) / 5 < 5 ^ (u + 1) → D.card ≤ 2 ^ u - 1) ∧ (∀ u v w x : ℕ, 0 < u → u ≤ v → v ≤ w → w ≤ x → (L.filter (fun ℓ => ℓ ≤ Y)).card ≤ (u / 3 - 1) * Nat.sqrt (Y / 10) + ((v - u) / 3 + 1) * (Y / (2 * u)) + ((w - v) / 3 + 1) * (Y / (2 * v)) + ((x - w) / 3 + 1) * (Y / (2 * w)) + D.card * (Y / (2 * x))) ∧ (∀ u v w x : ℕ, 0 < u → u ≤ v → v ≤ w → w ≤ x → (L.filter (fun ℓ => ℓ ≤ Y)).card ≤ (u / 3 - 1) * Nat.sqrt (Y / 10) + ((v - u) / 3 + 1) * (Y / (2 * u)) + ((w - v) / 3 + 1) * (Y / (2 * v)) + ((x - w) / 3 + 1) * (Y / (2 * w)) + (2 * (Nat.sqrt ((8 * B + 11) / 5) / 3) + 1) * (Y / (2 * x))) ∧ (∀ a b : ℕ, (D.filter (fun d => a < d ∧ d ≤ b)).card ≤ (b - a) / 3 + 1) ∧ (∀ u : ℕ, (D.filter (fun d => d ≤ u)).card ≤ u / 3 - 1) ∧ (∀ d ∈ D, 27 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤ 5 * d + 4) ∧ (∀ d ∈ D, 65 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤ 12 * d + 11) ∧ ((L.filter (fun ℓ => ℓ ≤ Y)).card ≤ ∑ d ∈ D, min (min (Y / (2 * d)) (Nat.sqrt (Y / 10))) (min ((5 * d + 4) / 27) ((12 * d + 11) / 65))) ∧ (∀ d ∈ D, 7 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤ d + 6) ∧ (∀ d ∈ D, 15 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤ 2 * d + 17) ∧ (∀ d ∈ D, 8 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤ d + 13) ∧ (∀ d ∈ D, 50 ≤ d → 13 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤ 2 * d + 1) ∧ (∀ d ∈ D, 100 ≤ d → 15 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤ 2 * d + 1) ∧ (∀ d ∈ D, 200 ≤ d → 17 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤ 2 * d + 1) ∧ (∀ d ∈ D, 500 ≤ d → 19 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤ 2 * d + 1) ∧ (∀ d ∈ D, 1000 ≤ d → 21 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤ 2 * d + 1) ∧ ((L.filter (fun ℓ => ℓ ≤ Y)).card ≤ ∑ d ∈ D, min (min (Y / (2 * d)) (Nat.sqrt (Y / 10))) (min ((d + 6) / 7) (min ((2 * d + 17) / 15) ((d + 13) / 8)))) ∧ (∀ p1 p2 p3 p4 p5 p6 p7 : ℕ, 0 < p1 → p1 ≤ p2 → p2 ≤ p3 → p3 ≤ p4 → p4 ≤ p5 → p5 ≤ p6 → p6 ≤ p7 → (L.filter (fun ℓ => ℓ ≤ Y)).card ≤ (p1 / 3 - 1) * min (Nat.sqrt (Y / 10)) (min ((p1 + 6) / 7) (min ((2 * p1 + 17) / 15) ((p1 + 13) / 8))) + ((p2 - p1) / 3 + 1) * min (Y / (2 * p1)) (min ((p2 + 6) / 7) (min ((2 * p2 + 17) / 15) ((p2 + 13) / 8))) + ((p3 - p2) / 3 + 1) * min (Y / (2 * p2)) (min ((p3 + 6) / 7) (min ((2 * p3 + 17) / 15) ((p3 + 13) / 8))) + ((p4 - p3) / 3 + 1) * min (Y / (2 * p3)) (min ((p4 + 6) / 7) (min ((2 * p4 + 17) / 15) ((p4 + 13) / 8))) + ((p5 - p4) / 3 + 1) * min (Y / (2 * p4)) (min ((p5 + 6) / 7) (min ((2 * p5 + 17) / 15) ((p5 + 13) / 8))) + ((p6 - p5) / 3 + 1) * min (Y / (2 * p5)) (min ((p6 + 6) / 7) (min ((2 * p6 + 17) / 15) ((p6 + 13) / 8))) + ((p7 - p6) / 3 + 1) * min (Y / (2 * p6)) (min ((p7 + 6) / 7) (min ((2 * p7 + 17) / 15) ((p7 + 13) / 8))) + D.card * (Y / (2 * p7))) ∧ (∀ p1 p2 p3 p4 p5 p6 p7 : ℕ, 0 < p1 → p1 ≤ p2 → p2 ≤ p3 → p3 ≤ p4 → p4 ≤ p5 → p5 ≤ p6 → p6 ≤ p7 → (L.filter (fun ℓ => ℓ ≤ Y)).card ≤ (p1 / 3 - 1) * min (Nat.sqrt (Y / 10)) (min ((p1 + 6) / 7) (min ((2 * p1 + 17) / 15) ((p1 + 13) / 8))) + ((p2 - p1) / 3 + 1) * min (Y / (2 * p1)) (min ((p2 + 6) / 7) (min ((2 * p2 + 17) / 15) ((p2 + 13) / 8))) + ((p3 - p2) / 3 + 1) * min (Y / (2 * p2)) (min ((p3 + 6) / 7) (min ((2 * p3 + 17) / 15) ((p3 + 13) / 8))) + ((p4 - p3) / 3 + 1) * min (Y / (2 * p3)) (min ((p4 + 6) / 7) (min ((2 * p4 + 17) / 15) ((p4 + 13) / 8))) + ((p5 - p4) / 3 + 1) * min (Y / (2 * p4)) (min ((p5 + 6) / 7) (min ((2 * p5 + 17) / 15) ((p5 + 13) / 8))) + ((p6 - p5) / 3 + 1) * min (Y / (2 * p5)) (min ((p6 + 6) / 7) (min ((2 * p6 + 17) / 15) ((p6 + 13) / 8))) + ((p7 - p6) / 3 + 1) * min (Y / (2 * p6)) (min ((p7 + 6) / 7) (min ((2 * p7 + 17) / 15) ((p7 + 13) / 8))) + (2 * (Nat.sqrt ((8 * B + 11) / 5) / 3) + 1) * (Y / (2 * p7))) ∧ (∀ s k u p1 p2 p3 p4 p5 p6 p7 : ℕ, (8 * B + 11) / 5 < 5 ^ (u + 1) → 0 < p1 → p1 ≤ p2 → p2 ≤ p3 → p3 ≤ p4 → p4 ≤ p5 → p5 ≤ p6 → p6 ≤ p7 → 3 ^ k ≤ 10 * s ^ 2 + 1 → k * L.card ≤ k * ((p1 / 3 - 1) * min s (min ((p1 + 6) / 7) (min ((2 * p1 + 17) / 15) ((p1 + 13) / 8))) + ((p2 - p1) / 3 + 1) * min ((10 * s ^ 2) / (2 * p1)) (min ((p2 + 6) / 7) (min ((2 * p2 + 17) / 15) ((p2 + 13) / 8))) + ((p3 - p2) / 3 + 1) * min ((10 * s ^ 2) / (2 * p2)) (min ((p3 + 6) / 7) (min ((2 * p3 + 17) / 15) ((p3 + 13) / 8))) + ((p4 - p3) / 3 + 1) * min ((10 * s ^ 2) / (2 * p3)) (min ((p4 + 6) / 7) (min ((2 * p4 + 17) / 15) ((p4 + 13) / 8))) + ((p5 - p4) / 3 + 1) * min ((10 * s ^ 2) / (2 * p4)) (min ((p5 + 6) / 7) (min ((2 * p5 + 17) / 15) ((p5 + 13) / 8))) + ((p6 - p5) / 3 + 1) * min ((10 * s ^ 2) / (2 * p5)) (min ((p6 + 6) / 7) (min ((2 * p6 + 17) / 15) ((p6 + 13) / 8))) + ((p7 - p6) / 3 + 1) * min ((10 * s ^ 2) / (2 * p6)) (min ((p7 + 6) / 7) (min ((2 * p7 + 17) / 15) ((p7 + 13) / 8))) + (2 ^ u - 1) * ((10 * s ^ 2) / (2 * p7))) + B) ∧ ∀ s k u v w x : ℕ, 0 < u → u ≤ v → v ≤ w → w ≤ x → 3 ^ k ≤ 10 * s ^ 2 + 1 → k * L.card ≤ k * ((u / 3 - 1) * s + ((v - u) / 3 + 1) * ((10 * s ^ 2) / (2 * u)) + ((w - v) / 3 + 1) * ((10 * s ^ 2) / (2 * v)) + ((x - w) / 3 + 1) * ((10 * s ^ 2) / (2 * w)) + (2 * (Nat.sqrt ((8 * B + 11) / 5) / 3) + 1) * ((10 * s ^ 2) / (2 * x))) + B) := by
  intro t B L ht hmax hL
  have hNpos : 0 < 2 ^ (6 * t - 1) + 1 := by positivity
  have hmem : ∀ ℓ ∈ L, Nat.Prime ℓ ∧ ℓ ≠ 3 ∧ ℓ ≠ 11 ∧ ℓ ∣ 2 ^ (6 * t - 1) + 1 := by
    intro ℓ hℓ
    rw [hL] at hℓ
    have h := Finset.mem_filter.mp hℓ
    have hdvd := (Nat.mem_divisors.mp h.1).1
    exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, hdvd⟩
  have hprod_dvd : (∏ ℓ ∈ L, ℓ) ∣ 2 ^ (6 * t - 1) + 1 :=
    Finset.prod_primes_dvd (2 ^ (6 * t - 1) + 1) (fun ℓ hℓ => (hmem ℓ hℓ).1.prime) (fun ℓ hℓ => (hmem ℓ hℓ).2.2.2)
  have hprod_le : (∏ ℓ ∈ L, ℓ) ≤ 2 ^ (6 * t - 1) + 1 := Nat.le_of_dvd hNpos hprod_dvd
  have hNle : 2 ^ (6 * t - 1) + 1 ≤ 3 ^ (B + 1) + 1 := by
    have h2 : 2 ^ (6 * t - 1) * 2 = 2 ^ (6 * t) := by
      rw [← pow_succ]
      congr 1
      omega
    omega
  have hpow_le_prod : ∀ s : Finset ℕ, ∀ c : ℕ, (∀ ℓ ∈ s, c ≤ ℓ) → c ^ s.card ≤ ∏ ℓ ∈ s, ℓ := by
    intro s
    induction s using Finset.induction with
    | empty => intro c _; simp
    | insert a s ha ih =>
        intro c hc
        rw [Finset.card_insert_of_notMem ha, pow_succ', Finset.prod_insert ha]
        exact Nat.mul_le_mul (hc a (Finset.mem_insert_self a s))
          (ih c (fun ℓ hℓ => hc ℓ (Finset.mem_insert_of_mem hℓ)))
  have hodd : Odd (2 ^ (6 * t - 1) + 1) := by
    obtain ⟨k, hk⟩ : ∃ k, 6 * t - 1 = k + 1 := ⟨6 * t - 2, by omega⟩
    rw [hk, pow_succ]
    exact ⟨2 ^ k, by ring⟩
  have hstruct : ∀ ℓ ∈ L, 43 ≤ ℓ ∧ (ℓ % 24 = 1 ∨ ℓ % 24 = 11 ∨ ℓ % 24 = 17 ∨ ℓ % 24 = 19) ∧ ∃ d : ℕ, 7 ≤ d ∧ d ∣ 6 * t - 1 ∧ ¬ 3 ∣ d ∧ Odd d ∧ ℓ ∣ 2 ^ d + 1 ∧ 2 * d ∣ ℓ - 1 ∧ 2 * d + 1 ≤ ℓ :=
    EvenBandFiberCapAuxStruct t L ht hmem
  have hgroup : ∀ d : ℕ, ∀ S : Finset ℕ, 0 < d → S ⊆ L →
      (∀ ℓ ∈ S, ℓ ∣ 2 ^ d + 1 ∧ 2 * d ∣ ℓ - 1) →
      (∏ ℓ ∈ S, ℓ) ∣ 2 ^ d + 1 ∧ 43 ^ S.card ≤ 2 ^ d + 1 ∧
      (2 * d + 1) ^ S.card ≤ 2 ^ d + 1 ∧ (d ≤ 10 → S.card ≤ 1) ∧
      (d ≤ 16 → S.card ≤ 2) ∧ (d ≤ 21 → S.card ≤ 3) ∧ (d ≤ 27 → S.card ≤ 4) ∧
      ∀ Y : ℕ, (∀ ℓ ∈ S, ℓ ≤ Y) → S.card ≤ Y / (2 * d) :=
    EvenBandFiberCapAuxGroup t L hmem hstruct
  have hex : ∀ ℓ : ℕ, ∃ d : ℕ, ℓ ∈ L → 7 ≤ d ∧ d ∣ 6 * t - 1 ∧ ¬ 3 ∣ d ∧ Odd d ∧
      ℓ ∣ 2 ^ d + 1 ∧ 2 * d ∣ ℓ - 1 := by
    intro ℓ
    by_cases hℓ : ℓ ∈ L
    · obtain ⟨-, -, d, hd7, hdvd, hd3, hdodd, hℓd, h2d, -⟩ := hstruct ℓ hℓ
      exact ⟨d, fun _ => ⟨hd7, hdvd, hd3, hdodd, hℓd, h2d⟩⟩
    · exact ⟨7, fun h => (hℓ h).elim⟩
  choose f hf using hex
  set D : Finset ℕ := (6 * t - 1).divisors.filter (fun d => 7 ≤ d ∧ ¬ 3 ∣ d ∧ Odd d) with hD
  have hfD : ∀ ℓ ∈ L, f ℓ ∈ D ∧ ℓ ∣ 2 ^ (f ℓ) + 1 ∧ 2 * f ℓ ∣ ℓ - 1 := by
    intro ℓ hℓ
    obtain ⟨hd7, hdvd, hd3, hdodd, hℓd, h2d⟩ := hf ℓ hℓ
    refine ⟨?_, hℓd, h2d⟩
    rw [hD, Finset.mem_filter]
    exact ⟨Nat.mem_divisors.mpr ⟨hdvd, by omega⟩, hd7, hd3, hdodd⟩
  have hDprop : ∀ d ∈ D, 7 ≤ d ∧ d ∣ 6 * t - 1 ∧ ¬ 3 ∣ d ∧ Odd d := by
    intro d hd
    rw [hD, Finset.mem_filter] at hd
    exact ⟨hd.2.1, (Nat.mem_divisors.mp hd.1).1, hd.2.2.1, hd.2.2.2⟩
  have hfiber : ∀ Y : ℕ, ∀ d ∈ D,
      10 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ^ 2 ≤ Y ∧
      ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤
        min (Y / (2 * d)) (Nat.sqrt (Y / 10)) ∧
      27 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤
        5 * d + 4 ∧
      65 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤
        12 * d + 11 ∧
      7 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤
        d + 6 ∧
      15 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤
        2 * d + 17 ∧
      8 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤
        d + 13 ∧
      (50 ≤ d →
        13 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤
          2 * d + 1) ∧
      (100 ≤ d →
        15 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤
          2 * d + 1) ∧
      (200 ≤ d →
        17 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤
          2 * d + 1) ∧
      (500 ≤ d →
        19 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤
          2 * d + 1) ∧
      (1000 ≤ d →
        21 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤
          2 * d + 1) :=
    EvenBandFiberCapAuxFiber L D f hgroup hfD (fun d hd => (hDprop d hd).1)
      (fun d hd => by
        obtain ⟨-, -, hd3, hdodd⟩ := hDprop d hd
        have hmod2 : d % 2 = 1 := Nat.odd_iff.mp hdodd
        have hmod3 : d % 3 ≠ 0 := by
          intro hcon
          exact hd3 (Nat.dvd_of_mod_eq_zero hcon)
        omega)
  have hmin_sum : ∀ Y : ℕ, (L.filter (fun ℓ => ℓ ≤ Y)).card ≤
      ∑ d ∈ D, min (Y / (2 * d)) (Nat.sqrt (Y / 10)) := by
    intro Y
    have hsum : (L.filter (fun ℓ => ℓ ≤ Y)).card =
        ∑ d ∈ D, ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card := by
      apply Finset.card_eq_sum_card_fiberwise
      intro ℓ hℓ
      exact (hfD ℓ (Finset.mem_filter.mp hℓ).1).1
    rw [hsum]
    exact Finset.sum_le_sum (fun d hd => (hfiber Y d hd).2.1)
  have hsmall_card : ∀ Y : ℕ, (L.filter (fun ℓ => ℓ ≤ Y)).card ≤
      D.card * Nat.sqrt (Y / 10) := by
    intro Y
    apply le_trans (hmin_sum Y)
    calc (∑ d ∈ D, min (Y / (2 * d)) (Nat.sqrt (Y / 10)))
        ≤ ∑ _d ∈ D, Nat.sqrt (Y / 10) :=
          Finset.sum_le_sum (fun d _ => min_le_right _ _)
      _ = D.card * Nat.sqrt (Y / 10) := by
          rw [Finset.sum_const, smul_eq_mul]
  have hcard_parts : ∀ Y : ℕ, L.card = (L.filter (fun ℓ => ℓ ≤ Y)).card +
      (L.filter (fun ℓ => Y < ℓ)).card := by
    intro Y
    have h := Finset.card_filter_add_card_filter_not (s := L) (fun ℓ => Y < ℓ)
    have heq : L.filter (fun ℓ => ¬ Y < ℓ) = L.filter (fun ℓ => ℓ ≤ Y) := by
      apply Finset.filter_congr
      intro ℓ _
      omega
    rw [heq] at h
    omega
  have hold_small : ∀ Y : ℕ, (L.filter (fun ℓ => ℓ ≤ Y)).card ≤ (Y / 6 + 4) - 7 := EvenBandFiberCapAuxOldSmall t L hstruct
  have hlarge : ∀ Y : ℕ, (Y + 1) ^ (L.filter (fun ℓ => Y < ℓ)).card ≤
      3 ^ B :=
    EvenBandFiberCapAuxLarge t B L ht hmem hprod_dvd hNle hpow_le_prod
  have h6t : 6 * t - 1 ≤ 2 * B + 2 := by
    by_contra hcon
    push_neg at hcon
    have hle : 2 ^ (2 * B + 4) ≤ 2 ^ (6 * t) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h16 : 2 ^ (2 * B + 4) = 16 * 4 ^ B := by
      calc 2 ^ (2 * B + 4) = 2 ^ 4 * 2 ^ (2 * B) := by
            rw [show 2 * B + 4 = 4 + 2 * B by ring, pow_add]
        _ = 16 * 4 ^ B := by
            rw [pow_mul]
            norm_num
    have h34 : 3 ^ B ≤ 4 ^ B := Nat.pow_le_pow_left (by norm_num) B
    have hR : 2 * 3 ^ (B + 1) + 1 = 6 * 3 ^ B + 1 := by
      rw [pow_succ]
      ring
    have h3pos : 1 ≤ 3 ^ B := Nat.one_le_pow B 3 (by norm_num)
    omega
  have h6t5 : 5 * (6 * t - 1) ≤ 8 * B + 11 := by
    have h23 : 2 ^ (6 * t) ≤ 3 ^ (B + 2) := by
      have h1 : 1 ≤ 3 ^ (B + 1) := Nat.one_le_pow (B + 1) 3 (by norm_num)
      have h2 : 3 ^ (B + 2) = 3 * 3 ^ (B + 1) := by
        rw [show B + 2 = (B + 1) + 1 by ring, pow_succ]
        ring
      omega
    have h30 : 30 * t ≤ 8 * (B + 2) := by
      by_contra hcon
      push_neg at hcon
      have hpow5 : (2 ^ (6 * t)) ^ 5 ≤ (3 ^ (B + 2)) ^ 5 :=
        Nat.pow_le_pow_left h23 5
      have he1 : (2 ^ (6 * t)) ^ 5 = 2 ^ (30 * t) := by
        rw [← pow_mul]
        congr 1
        ring
      have he2 : (3 ^ (B + 2)) ^ 5 = 3 ^ (5 * (B + 2)) := by
        rw [← pow_mul]
        congr 1
        ring
      have hgt : 3 ^ (5 * (B + 2)) < 2 ^ (30 * t) := by
        calc 3 ^ (5 * (B + 2)) = 243 ^ (B + 2) := by
              rw [show (243 : ℕ) = 3 ^ 5 by norm_num, ← pow_mul]
          _ < 256 ^ (B + 2) :=
              Nat.pow_lt_pow_left (by norm_num) (by omega)
          _ = 2 ^ (8 * (B + 2)) := by
              rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]
          _ < 2 ^ (30 * t) :=
              Nat.pow_lt_pow_right (by norm_num) hcon
      omega
    omega
  have htau : ∀ n : ℕ, 0 < n → n.divisors.card ≤ 2 * Nat.sqrt n := EvenBandFiberCapAuxTau
  have hD_tau : D.card ≤ (6 * t - 1).divisors.card := by
    rw [hD]
    exact Finset.card_filter_le _ _
  have hD_sqrt_t : D.card ≤ 2 * Nat.sqrt (6 * t - 1) :=
    le_trans hD_tau (htau (6 * t - 1) (by omega))
  have hsqrt_mono : Nat.sqrt (6 * t - 1) ≤ Nat.sqrt (2 * B + 2) := by
    apply Nat.le_sqrt.mpr
    have h := Nat.sqrt_le (6 * t - 1)
    omega
  have hD_sqrt_B : D.card ≤ 2 * Nat.sqrt (2 * B + 2) :=
    le_trans hD_sqrt_t (Nat.mul_le_mul_left 2 hsqrt_mono)
  have hD_mod6 : D.card ≤ 2 * (Nat.sqrt (6 * t - 1) / 3 + 1) := EvenBandFiberCapAuxDMod6 t D ht hDprop
  have hD_tight_B : D.card ≤ 2 * (Nat.sqrt ((8 * B + 11) / 5) / 3 + 1) := by
    have hnle : 6 * t - 1 ≤ (8 * B + 11) / 5 := by
      rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 5)]
      omega
    have hsqrt : Nat.sqrt (6 * t - 1) ≤ Nat.sqrt ((8 * B + 11) / 5) := by
      apply Nat.le_sqrt.mpr
      have h := Nat.sqrt_le (6 * t - 1)
      omega
    have hdiv : Nat.sqrt (6 * t - 1) / 3 ≤ Nat.sqrt ((8 * B + 11) / 5) / 3 :=
      Nat.div_le_div_right hsqrt
    omega
  have hsmall_tight_B : ∀ Y : ℕ, (L.filter (fun ℓ => ℓ ≤ Y)).card ≤
      (2 * (Nat.sqrt ((8 * B + 11) / 5) / 3 + 1)) * Nat.sqrt (Y / 10) :=
    fun Y => le_trans (hsmall_card Y)
      (Nat.mul_le_mul_right (Nat.sqrt (Y / 10)) hD_tight_B)
  have hsmall_B : ∀ Y : ℕ, (L.filter (fun ℓ => ℓ ≤ Y)).card ≤
      (2 * Nat.sqrt (2 * B + 2)) * Nat.sqrt (Y / 10) :=
    fun Y => le_trans (hsmall_card Y)
      (Nat.mul_le_mul_right (Nat.sqrt (Y / 10)) hD_sqrt_B)
  have htradeoff_param : ∀ C : ℕ, D.card ≤ C → ∀ s k : ℕ,
      3 ^ k ≤ 10 * s ^ 2 + 1 → k * L.card ≤ k * (C * s) + B := by
    intro C hC s k hk
    have hsqrtY : Nat.sqrt (10 * s ^ 2 / 10) = s := by
      rw [Nat.mul_div_cancel_left (s ^ 2) (by norm_num : 0 < 10),
        show s ^ 2 = s * s by ring]
      apply le_antisymm
      · have h := Nat.sqrt_le (s * s)
        nlinarith [h]
      · exact Nat.le_sqrt.mpr le_rfl
    have hsmall0 : (L.filter (fun ℓ => ℓ ≤ 10 * s ^ 2)).card ≤ C * s := by
      have h := hsmall_card (10 * s ^ 2)
      rw [hsqrtY] at h
      exact le_trans h (Nat.mul_le_mul_right s hC)
    have hke : k * (L.filter (fun ℓ => 10 * s ^ 2 < ℓ)).card ≤ B := by
      by_contra hcon
      push_neg at hcon
      have hlarge0 := hlarge (10 * s ^ 2)
      have h1 : (3 ^ k) ^ (L.filter (fun ℓ => 10 * s ^ 2 < ℓ)).card ≤
          (10 * s ^ 2 + 1) ^ (L.filter (fun ℓ => 10 * s ^ 2 < ℓ)).card :=
        Nat.pow_le_pow_left hk _
      have h2 : 3 ^ (B + 1) ≤
          3 ^ (k * (L.filter (fun ℓ => 10 * s ^ 2 < ℓ)).card) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : (3 ^ k) ^ (L.filter (fun ℓ => 10 * s ^ 2 < ℓ)).card =
          3 ^ (k * (L.filter (fun ℓ => 10 * s ^ 2 < ℓ)).card) := by
        rw [← pow_mul]
      have h4 : 3 ^ (B + 1) = 3 * 3 ^ B := by
        rw [pow_succ]
        ring
      have h5 : 1 ≤ 3 ^ B := Nat.one_le_pow B 3 (by norm_num)
      omega
    have hsplit0 := hcard_parts (10 * s ^ 2)
    calc k * L.card = k * (L.filter (fun ℓ => ℓ ≤ 10 * s ^ 2)).card +
            k * (L.filter (fun ℓ => 10 * s ^ 2 < ℓ)).card := by
          rw [hsplit0]
          ring
      _ ≤ k * (C * s) + B :=
          Nat.add_le_add (Nat.mul_le_mul_left k hsmall0) hke
  have htradeoff : ∀ s k : ℕ, 3 ^ k ≤ 10 * s ^ 2 + 1 →
      k * L.card ≤ k * (2 * Nat.sqrt (2 * B + 2) * s) + B :=
    htradeoff_param (2 * Nat.sqrt (2 * B + 2)) hD_sqrt_B
  have htradeoff_tight : ∀ s k : ℕ, 3 ^ k ≤ 10 * s ^ 2 + 1 →
      k * L.card ≤
        k * ((2 * (Nat.sqrt ((8 * B + 11) / 5) / 3 + 1)) * s) + B :=
    htradeoff_param (2 * (Nat.sqrt ((8 * B + 11) / 5) / 3 + 1)) hD_tight_B
  have hresidue_D : ∀ d ∈ D, d % 6 = 1 ∨ d % 6 = 5 := by
    intro d hd
    obtain ⟨-, -, hd3, hdodd⟩ := hDprop d hd
    have hmod2 : d % 2 = 1 := Nat.odd_iff.mp hdodd
    have hmod3 : d % 3 ≠ 0 := by
      intro hcon
      exact hd3 (Nat.dvd_of_mod_eq_zero hcon)
    omega
  have hband_all := EvenBandFiberCapAuxBandSmall B L D hmin_sum
    hD_tight_B hcard_parts hlarge hresidue_D (fun d hd => (hDprop d hd).1)
    EvenBandFiberCapAuxResidueCount
  have hband_small : ∀ Y u : ℕ, 0 < u →
      (L.filter (fun ℓ => ℓ ≤ Y)).card ≤
        (u / 3 + 1) * Nat.sqrt (Y / 10) + D.card * (Y / (2 * u)) := hband_all.1
  have hband_small_B : ∀ Y u : ℕ, 0 < u →
      (L.filter (fun ℓ => ℓ ≤ Y)).card ≤
        (u / 3 + 1) * Nat.sqrt (Y / 10) +
          (2 * (Nat.sqrt ((8 * B + 11) / 5) / 3 + 1)) * (Y / (2 * u)) := hband_all.2.1
  have htradeoff_band : ∀ s k u : ℕ, 0 < u → 3 ^ k ≤ 10 * s ^ 2 + 1 →
      k * L.card ≤ k * ((u / 3 + 1) * s +
        (2 * (Nat.sqrt ((8 * B + 11) / 5) / 3 + 1)) * ((10 * s ^ 2) / (2 * u))) +
        B := hband_all.2.2
  have hcounts := EvenBandFiberCapAuxCount D
    (fun d hd => (hDprop d hd).1) hresidue_D
  have hcount_interval := hcounts.1
  have hcount_low_tight := hcounts.2
  have hDtight_all := EvenBandFiberCapAuxDTight t B D ht hDprop
    hcount_low_tight h6t5
  have hD_tight2 : D.card ≤ 2 * (Nat.sqrt (6 * t - 1) / 3) + 1 := hDtight_all.1
  have hD_tight2_B : D.card ≤
      2 * (Nat.sqrt ((8 * B + 11) / 5) / 3) + 1 := hDtight_all.2
  have hterm_le : ∀ Y a d : ℕ, 0 < a → a < d →
      Y / (2 * d) ≤ Y / (2 * a) := by
    intro Y a d ha had
    have h1 : Y / (2 * d) * (2 * d) ≤ Y := Nat.div_mul_le_self Y (2 * d)
    have h2 : Y / (2 * d) * (2 * a) ≤ Y / (2 * d) * (2 * d) :=
      Nat.mul_le_mul_left (Y / (2 * d)) (by omega)
    exact (Nat.le_div_iff_mul_le (by omega : 0 < 2 * a)).mpr
      (le_trans h2 h1)
  have hmulti_sum : ∀ Y u v w x : ℕ, 0 < u → u ≤ v → v ≤ w → w ≤ x →
      (∑ d ∈ D, min (Y / (2 * d)) (Nat.sqrt (Y / 10))) ≤
        (u / 3 - 1) * Nat.sqrt (Y / 10) + ((v - u) / 3 + 1) * (Y / (2 * u)) +
          ((w - v) / 3 + 1) * (Y / (2 * v)) +
          ((x - w) / 3 + 1) * (Y / (2 * w)) + D.card * (Y / (2 * x)) :=
    fun Y u v w x hu huv hvw hwx => EvenBandFiberCapAuxMulti D Y u v w x
      hu huv hvw hwx hcount_interval hcount_low_tight
  have hmulti_small : ∀ Y u v w x : ℕ, 0 < u → u ≤ v → v ≤ w → w ≤ x →
      (L.filter (fun ℓ => ℓ ≤ Y)).card ≤
        (u / 3 - 1) * Nat.sqrt (Y / 10) + ((v - u) / 3 + 1) * (Y / (2 * u)) +
          ((w - v) / 3 + 1) * (Y / (2 * v)) +
          ((x - w) / 3 + 1) * (Y / (2 * w)) + D.card * (Y / (2 * x)) :=
    fun Y u v w x hu huv hvw hwx =>
      le_trans (hmin_sum Y) (hmulti_sum Y u v w x hu huv hvw hwx)
  have hmulti_small_B : ∀ Y u v w x : ℕ, 0 < u → u ≤ v → v ≤ w → w ≤ x →
      (L.filter (fun ℓ => ℓ ≤ Y)).card ≤
        (u / 3 - 1) * Nat.sqrt (Y / 10) + ((v - u) / 3 + 1) * (Y / (2 * u)) +
          ((w - v) / 3 + 1) * (Y / (2 * v)) +
          ((x - w) / 3 + 1) * (Y / (2 * w)) +
          (2 * (Nat.sqrt ((8 * B + 11) / 5) / 3) + 1) * (Y / (2 * x)) := by
    intro Y u v w x hu huv hvw hwx
    have h := hmulti_small Y u v w x hu huv hvw hwx
    have hmul : D.card * (Y / (2 * x)) ≤
        (2 * (Nat.sqrt ((8 * B + 11) / 5) / 3) + 1) * (Y / (2 * x)) :=
      Nat.mul_le_mul_right (Y / (2 * x)) hD_tight2_B
    omega
  have htradeoff_of_small : ∀ (Csmall s k : ℕ),
      (L.filter (fun ℓ => ℓ ≤ 10 * s ^ 2)).card ≤ Csmall →
      3 ^ k ≤ 10 * s ^ 2 + 1 → k * L.card ≤ k * Csmall + B :=
    fun Csmall s k hsmall0 hk => EvenBandFiberCapAuxTradeoff L B Csmall s k
      hsmall0 hk hlarge hcard_parts
  have htradeoff_multi : ∀ s k u v w x : ℕ, 0 < u → u ≤ v → v ≤ w →
      w ≤ x → 3 ^ k ≤ 10 * s ^ 2 + 1 →
      k * L.card ≤ k * ((u / 3 - 1) * s + ((v - u) / 3 + 1) *
          ((10 * s ^ 2) / (2 * u)) + ((w - v) / 3 + 1) *
          ((10 * s ^ 2) / (2 * v)) + ((x - w) / 3 + 1) *
          ((10 * s ^ 2) / (2 * w)) +
          (2 * (Nat.sqrt ((8 * B + 11) / 5) / 3) + 1) *
          ((10 * s ^ 2) / (2 * x))) + B := by
    intro s k u v w x hu huv hvw hwx hk
    have hsqrtY : Nat.sqrt (10 * s ^ 2 / 10) = s := by
      rw [Nat.mul_div_cancel_left (s ^ 2) (by norm_num : 0 < 10),
        show s ^ 2 = s * s by ring]
      apply le_antisymm
      · have h := Nat.sqrt_le (s * s)
        nlinarith [h]
      · exact Nat.le_sqrt.mpr le_rfl
    have hsmall0 : (L.filter (fun ℓ => ℓ ≤ 10 * s ^ 2)).card ≤
        (u / 3 - 1) * s + ((v - u) / 3 + 1) * ((10 * s ^ 2) / (2 * u)) +
          ((w - v) / 3 + 1) * ((10 * s ^ 2) / (2 * v)) +
          ((x - w) / 3 + 1) * ((10 * s ^ 2) / (2 * w)) +
          (2 * (Nat.sqrt ((8 * B + 11) / 5) / 3) + 1) *
            ((10 * s ^ 2) / (2 * x)) := by
      have h := hmulti_small_B (10 * s ^ 2) u v w x hu huv hvw hwx
      rw [hsqrtY] at h
      exact h
    exact htradeoff_of_small _ s k hsmall0 hk
  have hmin3_sum : ∀ Y : ℕ, (L.filter (fun ℓ => ℓ ≤ Y)).card ≤
      ∑ d ∈ D, min (min (Y / (2 * d)) (Nat.sqrt (Y / 10))) (min ((5 * d + 4) / 27) ((12 * d + 11) / 65)) := by
    intro Y
    have hsum : (L.filter (fun ℓ => ℓ ≤ Y)).card =
        ∑ d ∈ D, ((L.filter (fun ℓ => ℓ ≤ Y)).filter
          (fun ℓ => f ℓ = d)).card := by
      apply Finset.card_eq_sum_card_fiberwise
      intro ℓ hℓ
      exact (hfD ℓ (Finset.mem_filter.mp hℓ).1).1
    rw [hsum]
    apply Finset.sum_le_sum
    intro d hd
    have h := hfiber Y d hd
    apply le_min h.2.1
    apply le_min
    · rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 27)]
      have h27 := h.2.2.1
      omega
    · rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 65)]
      have h65 := h.2.2.2.1
      omega
  have hcap7_sum : ∀ Y p1 p2 p3 p4 p5 p6 p7 : ℕ, 0 < p1 → p1 ≤ p2 → p2 ≤ p3 → p3 ≤ p4 → p4 ≤ p5 → p5 ≤ p6 → p6 ≤ p7 →
      (∑ d ∈ D, min (min (Y / (2 * d)) (Nat.sqrt (Y / 10))) (min ((5 * d + 4) / 27) ((12 * d + 11) / 65))) ≤
        (p1 / 3 - 1) * min (Nat.sqrt (Y / 10)) (min ((5 * p1 + 4) / 27) ((12 * p1 + 11) / 65)) +
        ((p2 - p1) / 3 + 1) * min (Y / (2 * p1)) (min ((5 * p2 + 4) / 27) ((12 * p2 + 11) / 65)) +
        ((p3 - p2) / 3 + 1) * min (Y / (2 * p2)) (min ((5 * p3 + 4) / 27) ((12 * p3 + 11) / 65)) +
        ((p4 - p3) / 3 + 1) * min (Y / (2 * p3)) (min ((5 * p4 + 4) / 27) ((12 * p4 + 11) / 65)) +
        ((p5 - p4) / 3 + 1) * min (Y / (2 * p4)) (min ((5 * p5 + 4) / 27) ((12 * p5 + 11) / 65)) +
        ((p6 - p5) / 3 + 1) * min (Y / (2 * p5)) (min ((5 * p6 + 4) / 27) ((12 * p6 + 11) / 65)) +
        ((p7 - p6) / 3 + 1) * min (Y / (2 * p6)) (min ((5 * p7 + 4) / 27) ((12 * p7 + 11) / 65)) +
        D.card * (Y / (2 * p7)) :=
    fun Y p1 p2 p3 p4 p5 p6 p7 hp1 h12 h23 h34 h45 h56 h67 =>
      EvenBandFiberCapAuxSeven D Y p1 p2 p3 p4 p5 p6 p7 hp1 h12 h23 h34
        h45 h56 h67 hcount_interval hcount_low_tight
  have hcap7_small : ∀ Y p1 p2 p3 p4 p5 p6 p7 : ℕ, 0 < p1 → p1 ≤ p2 → p2 ≤ p3 → p3 ≤ p4 → p4 ≤ p5 → p5 ≤ p6 → p6 ≤ p7 →
      (L.filter (fun ℓ => ℓ ≤ Y)).card ≤
        (p1 / 3 - 1) * min (Nat.sqrt (Y / 10)) (min ((5 * p1 + 4) / 27) ((12 * p1 + 11) / 65)) +
          ((p2 - p1) / 3 + 1) * min (Y / (2 * p1)) (min ((5 * p2 + 4) / 27) ((12 * p2 + 11) / 65)) +
          ((p3 - p2) / 3 + 1) * min (Y / (2 * p2)) (min ((5 * p3 + 4) / 27) ((12 * p3 + 11) / 65)) +
          ((p4 - p3) / 3 + 1) * min (Y / (2 * p3)) (min ((5 * p4 + 4) / 27) ((12 * p4 + 11) / 65)) +
          ((p5 - p4) / 3 + 1) * min (Y / (2 * p4)) (min ((5 * p5 + 4) / 27) ((12 * p5 + 11) / 65)) +
          ((p6 - p5) / 3 + 1) * min (Y / (2 * p5)) (min ((5 * p6 + 4) / 27) ((12 * p6 + 11) / 65)) +
          ((p7 - p6) / 3 + 1) * min (Y / (2 * p6)) (min ((5 * p7 + 4) / 27) ((12 * p7 + 11) / 65)) +
          D.card * (Y / (2 * p7)) :=
    fun Y p1 p2 p3 p4 p5 p6 p7 hp1 h12 h23 h34 h45 h56 h67 =>
      le_trans (hmin3_sum Y)
        (hcap7_sum Y p1 p2 p3 p4 p5 p6 p7 hp1 h12 h23 h34 h45 h56 h67)
  have hcap7_small_B : ∀ Y p1 p2 p3 p4 p5 p6 p7 : ℕ, 0 < p1 → p1 ≤ p2 → p2 ≤ p3 → p3 ≤ p4 → p4 ≤ p5 → p5 ≤ p6 → p6 ≤ p7 →
      (L.filter (fun ℓ => ℓ ≤ Y)).card ≤
        (p1 / 3 - 1) * min (Nat.sqrt (Y / 10)) (min ((5 * p1 + 4) / 27) ((12 * p1 + 11) / 65)) +
          ((p2 - p1) / 3 + 1) * min (Y / (2 * p1)) (min ((5 * p2 + 4) / 27) ((12 * p2 + 11) / 65)) +
          ((p3 - p2) / 3 + 1) * min (Y / (2 * p2)) (min ((5 * p3 + 4) / 27) ((12 * p3 + 11) / 65)) +
          ((p4 - p3) / 3 + 1) * min (Y / (2 * p3)) (min ((5 * p4 + 4) / 27) ((12 * p4 + 11) / 65)) +
          ((p5 - p4) / 3 + 1) * min (Y / (2 * p4)) (min ((5 * p5 + 4) / 27) ((12 * p5 + 11) / 65)) +
          ((p6 - p5) / 3 + 1) * min (Y / (2 * p5)) (min ((5 * p6 + 4) / 27) ((12 * p6 + 11) / 65)) +
          ((p7 - p6) / 3 + 1) * min (Y / (2 * p6)) (min ((5 * p7 + 4) / 27) ((12 * p7 + 11) / 65)) +
          (2 * (Nat.sqrt ((8 * B + 11) / 5) / 3) + 1) * (Y / (2 * p7)) := by
    intro Y p1 p2 p3 p4 p5 p6 p7 hp1 h12 h23 h34 h45 h56 h67
    have h := hcap7_small Y p1 p2 p3 p4 p5 p6 p7 hp1 h12 h23 h34 h45 h56 h67
    have hmul : D.card * (Y / (2 * p7)) ≤
        (2 * (Nat.sqrt ((8 * B + 11) / 5) / 3) + 1) * (Y / (2 * p7)) :=
      Nat.mul_le_mul_right (Y / (2 * p7)) hD_tight2_B
    omega
  have htradeoff_cap7 : ∀ s k p1 p2 p3 p4 p5 p6 p7 : ℕ, 0 < p1 → p1 ≤ p2 → p2 ≤ p3 → p3 ≤ p4 → p4 ≤ p5 → p5 ≤ p6 → p6 ≤ p7 →
      3 ^ k ≤ 10 * s ^ 2 + 1 →
      k * L.card ≤ k * ((p1 / 3 - 1) * min s (min ((5 * p1 + 4) / 27) ((12 * p1 + 11) / 65)) +
          ((p2 - p1) / 3 + 1) * min ((10 * s ^ 2) / (2 * p1)) (min ((5 * p2 + 4) / 27) ((12 * p2 + 11) / 65)) +
          ((p3 - p2) / 3 + 1) * min ((10 * s ^ 2) / (2 * p2)) (min ((5 * p3 + 4) / 27) ((12 * p3 + 11) / 65)) +
          ((p4 - p3) / 3 + 1) * min ((10 * s ^ 2) / (2 * p3)) (min ((5 * p4 + 4) / 27) ((12 * p4 + 11) / 65)) +
          ((p5 - p4) / 3 + 1) * min ((10 * s ^ 2) / (2 * p4)) (min ((5 * p5 + 4) / 27) ((12 * p5 + 11) / 65)) +
          ((p6 - p5) / 3 + 1) * min ((10 * s ^ 2) / (2 * p5)) (min ((5 * p6 + 4) / 27) ((12 * p6 + 11) / 65)) +
          ((p7 - p6) / 3 + 1) * min ((10 * s ^ 2) / (2 * p6)) (min ((5 * p7 + 4) / 27) ((12 * p7 + 11) / 65)) +
          (2 * (Nat.sqrt ((8 * B + 11) / 5) / 3) + 1) * ((10 * s ^ 2) / (2 * p7))) + B := by
    intro s k p1 p2 p3 p4 p5 p6 p7 hp1 h12 h23 h34 h45 h56 h67 hk
    have hsqrtY : Nat.sqrt (10 * s ^ 2 / 10) = s := by
      rw [Nat.mul_div_cancel_left (s ^ 2) (by norm_num : 0 < 10),
        show s ^ 2 = s * s by ring]
      apply le_antisymm
      · have h := Nat.sqrt_le (s * s)
        nlinarith [h]
      · exact Nat.le_sqrt.mpr le_rfl
    have hsmall0 : (L.filter (fun ℓ => ℓ ≤ 10 * s ^ 2)).card ≤
        (p1 / 3 - 1) * min s (min ((5 * p1 + 4) / 27) ((12 * p1 + 11) / 65)) +
          ((p2 - p1) / 3 + 1) * min ((10 * s ^ 2) / (2 * p1)) (min ((5 * p2 + 4) / 27) ((12 * p2 + 11) / 65)) +
          ((p3 - p2) / 3 + 1) * min ((10 * s ^ 2) / (2 * p2)) (min ((5 * p3 + 4) / 27) ((12 * p3 + 11) / 65)) +
          ((p4 - p3) / 3 + 1) * min ((10 * s ^ 2) / (2 * p3)) (min ((5 * p4 + 4) / 27) ((12 * p4 + 11) / 65)) +
          ((p5 - p4) / 3 + 1) * min ((10 * s ^ 2) / (2 * p4)) (min ((5 * p5 + 4) / 27) ((12 * p5 + 11) / 65)) +
          ((p6 - p5) / 3 + 1) * min ((10 * s ^ 2) / (2 * p5)) (min ((5 * p6 + 4) / 27) ((12 * p6 + 11) / 65)) +
          ((p7 - p6) / 3 + 1) * min ((10 * s ^ 2) / (2 * p6)) (min ((5 * p7 + 4) / 27) ((12 * p7 + 11) / 65)) +
          (2 * (Nat.sqrt ((8 * B + 11) / 5) / 3) + 1) * ((10 * s ^ 2) / (2 * p7)) := by
      have h := hcap7_small_B (10 * s ^ 2) p1 p2 p3 p4 p5 p6 p7
        hp1 h12 h23 h34 h45 h56 h67
      rw [hsqrtY] at h
      exact h
    exact htradeoff_of_small _ s k hsmall0 hk
  have hminSlope_sum := EvenBandFiberCapAuxMinSlope L D f hfD
    (fun Y d hd => ⟨(hfiber Y d hd).2.1, (hfiber Y d hd).2.2.2.2.1,
      (hfiber Y d hd).2.2.2.2.2.1, (hfiber Y d hd).2.2.2.2.2.2.1⟩)
  have hD_tau_pow : ∀ u : ℕ, (8 * B + 11) / 5 < 5 ^ (u + 1) →
      D.card ≤ 2 ^ u - 1 := by
    intro u hu
    have hnle : 6 * t - 1 ≤ (8 * B + 11) / 5 := by
      rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 5)]
      omega
    have hn : 6 * t - 1 < 5 ^ (u + 1) := lt_of_le_of_lt hnle hu
    have hnot2 : ¬ 2 ∣ 6 * t - 1 := by
      rintro ⟨q, hq⟩
      omega
    have hnot3 : ¬ 3 ∣ 6 * t - 1 := by
      rintro ⟨q, hq⟩
      omega
    have htau_pow := EvenBandFiberCapAuxTauPow (6 * t - 1) (by omega)
      hnot2 hnot3 u hn
    have hsub : D ⊆ (6 * t - 1).divisors := by
      rw [hD]
      exact Finset.filter_subset _ _
    have h1mem : 1 ∈ (6 * t - 1).divisors :=
      Nat.one_mem_divisors.mpr (by omega)
    have h1not : 1 ∉ D := by
      intro h
      have h7 := (hDprop 1 h).1
      omega
    have hcard : D.card + 1 ≤ (6 * t - 1).divisors.card := by
      have hle := Finset.card_le_card (Finset.insert_subset h1mem hsub)
      rwa [Finset.card_insert_of_notMem h1not] at hle
    omega
  have hSlope_pack := EvenBandFiberCapAuxSlopePack B L D hminSlope_sum
    hcount_interval hcount_low_tight hD_tight2_B hD_tau_pow hlarge
    hcard_parts
  have hSlope_small := hSlope_pack.1
  have hSlope_small_B := hSlope_pack.2.1
  have htradeoff_slope := hSlope_pack.2.2
  refine ⟨hstruct, h6t, h6t5, fun Y => ⟨D, f, rfl, hfD, hmin_sum Y,
    hsmall_card Y, hD_tau, hD_sqrt_t, hD_sqrt_B, hD_mod6, hD_tight_B,
    hsmall_B Y, hsmall_tight_B Y,
    fun d hd => (hfiber Y d hd).1, ?_, ?_, hlarge Y, htradeoff,
    htradeoff_tight, hband_small Y, hband_small_B Y, htradeoff_band,
    hD_tight2, hD_tight2_B, hD_tau_pow, hmulti_small Y,
    hmulti_small_B Y,
    hcount_interval, hcount_low_tight,
    fun d hd => (hfiber Y d hd).2.2.1,
    fun d hd => (hfiber Y d hd).2.2.2.1, hmin3_sum Y,
    fun d hd => (hfiber Y d hd).2.2.2.2.1,
    fun d hd => (hfiber Y d hd).2.2.2.2.2.1,
    fun d hd => (hfiber Y d hd).2.2.2.2.2.2.1,
    fun d hd => (hfiber Y d hd).2.2.2.2.2.2.2.1,
    fun d hd => (hfiber Y d hd).2.2.2.2.2.2.2.2.1,
    fun d hd => (hfiber Y d hd).2.2.2.2.2.2.2.2.2.1,
    fun d hd => (hfiber Y d hd).2.2.2.2.2.2.2.2.2.2.1,
    fun d hd => (hfiber Y d hd).2.2.2.2.2.2.2.2.2.2.2,
    hminSlope_sum Y, hSlope_small Y, hSlope_small_B Y,
    htradeoff_slope, htradeoff_multi⟩⟩
  · have h1 := hcard_parts Y
    have h2 := hsmall_card Y
    omega
  · have h1 := hcard_parts Y
    have h2 := hold_small Y
    omega
