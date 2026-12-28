import Mathlib
theorem EBProdBound : ∀ (s : Finset ℕ) (c : ℕ), (∀ ℓ ∈ s, c ≤ ℓ) → c ^ s.card ≤ ∏ ℓ ∈ s, ℓ := by
  intro s
  induction s using Finset.induction with
  | empty => intro c _; simp
  | insert a s ha ih =>
      intro c hc
      rw [Finset.card_insert_of_notMem ha, pow_succ', Finset.prod_insert ha]
      exact Nat.mul_le_mul (hc a (Finset.mem_insert_self a s)) (ih c (fun ℓ hℓ => hc ℓ (Finset.mem_insert_of_mem hℓ)))
theorem Conjectures.ArxivProblems.EvenBandBlockingSetMultiscaleTradeoffBound : (∀ t B : ℕ, ∀ L : Finset ℕ, 0 < t → 2 ^ (6 * t) ≤ 2 * 3 ^ (B + 1) + 1 → L = (2 ^ (6 * t - 1) + 1).divisors.filter (fun ℓ => Nat.Prime ℓ ∧ ℓ ≠ 3 ∧ ℓ ≠ 11 ∧ ℓ ≤ 2 * 3 ^ B + 1) → (∀ ℓ ∈ L, 43 ≤ ℓ) → (∏ ℓ ∈ L, ℓ) ≤ 3 ^ B ∧ ∀ Y1 Y2 Y3 Y4 k1 k2 k3 k4 C1 C2 C3 C4 : ℕ, Y1 ≤ Y2 → Y2 ≤ Y3 → Y3 ≤ Y4 → 3 ≤ k1 → k1 ≤ k2 → k2 ≤ k3 → k3 ≤ k4 → 3 ^ k1 ≤ Y1 + 1 → 3 ^ k2 ≤ Y2 + 1 → 3 ^ k3 ≤ Y3 + 1 → 3 ^ k4 ≤ Y4 + 1 → (L.filter (fun ℓ => ℓ ≤ Y1)).card ≤ C1 → (L.filter (fun ℓ => ℓ ≤ Y2)).card ≤ C2 → (L.filter (fun ℓ => ℓ ≤ Y3)).card ≤ C3 → (L.filter (fun ℓ => ℓ ≤ Y4)).card ≤ C4 → 3 * (L.filter (fun ℓ => ℓ ≤ Y1)).card + k1 * (L.filter (fun ℓ => Y1 < ℓ ∧ ℓ ≤ Y2)).card + k2 * (L.filter (fun ℓ => Y2 < ℓ ∧ ℓ ≤ Y3)).card + k3 * (L.filter (fun ℓ => Y3 < ℓ ∧ ℓ ≤ Y4)).card + k4 * (L.filter (fun ℓ => Y4 < ℓ)).card ≤ B ∧ k4 * L.card ≤ B + (k1 - 3) * C1 + (k2 - k1) * C2 + (k3 - k2) * C3 + (k4 - k3) * C4) := by
  intro t B L ht hmax hL h43
  have hmem : ∀ ℓ ∈ L, Nat.Prime ℓ ∧ ℓ ≠ 3 ∧ ℓ ≠ 11 ∧ ℓ ∣ 2 ^ (6 * t - 1) + 1 := by
    intro ℓ hℓ
    rw [hL] at hℓ
    have h := Finset.mem_filter.mp hℓ
    have hdvd := (Nat.mem_divisors.mp h.1).1
    exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, hdvd⟩
  have hprod_dvd : (∏ ℓ ∈ L, ℓ) ∣ 2 ^ (6 * t - 1) + 1 := Finset.prod_primes_dvd (2 ^ (6 * t - 1) + 1) (fun ℓ hℓ => (hmem ℓ hℓ).1.prime) (fun ℓ hℓ => (hmem ℓ hℓ).2.2.2)
  have hNle : 2 ^ (6 * t - 1) + 1 ≤ 3 ^ (B + 1) + 1 := by
    have h2 : 2 ^ (6 * t - 1) * 2 = 2 ^ (6 * t) := by
      rw [← pow_succ]
      congr 1
      omega
    omega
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
  have hcop : Nat.Coprime 3 (∏ ℓ ∈ L, ℓ) := by
    rw [Nat.coprime_prod_right_iff]
    intro ℓ hℓ
    have hprime : Nat.Prime ℓ := (hmem ℓ hℓ).1
    have hne : ℓ ≠ 3 := (hmem ℓ hℓ).2.1
    rw [Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 3)]
    intro hdvd
    rcases hprime.eq_one_or_self_of_dvd 3 hdvd with h | h
    · omega
    · exact hne h.symm
  have h3prod : 3 * (∏ ℓ ∈ L, ℓ) ∣ 2 ^ (6 * t - 1) + 1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h3dvd hprod_dvd
  have hprod_le : (∏ ℓ ∈ L, ℓ) ≤ 3 ^ B := by
    have hle : 3 * (∏ ℓ ∈ L, ℓ) ≤ 3 ^ (B + 1) + 1 := le_trans (Nat.le_of_dvd (by positivity) h3prod) hNle
    have h3pow : 3 ^ (B + 1) = 3 * 3 ^ B := by
      rw [pow_succ]
      ring
    omega
  refine ⟨hprod_le, ?_⟩
  intro Y1 Y2 Y3 Y4 k1 k2 k3 k4 C1 C2 C3 C4 hY12 hY23 hY34 hk1 hk12 hk23 hk34 hp1 hp2 hp3 hp4 hC1 hC2 hC3 hC4
  have hgt1 : L.filter (fun ℓ => ¬ ℓ ≤ Y1) = L.filter (fun ℓ => Y1 < ℓ) := by
    ext ℓ
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hℓ, h⟩
      exact ⟨hℓ, by omega⟩
    · rintro ⟨hℓ, h⟩
      exact ⟨hℓ, by omega⟩
  have hgt2 : (L.filter (fun ℓ => Y1 < ℓ)).filter (fun ℓ => ¬ ℓ ≤ Y2) = L.filter (fun ℓ => Y2 < ℓ) := by
    ext ℓ
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hℓ, -⟩, h⟩
      exact ⟨hℓ, by omega⟩
    · rintro ⟨hℓ, h⟩
      exact ⟨⟨hℓ, by omega⟩, by omega⟩
  have hgt3 : (L.filter (fun ℓ => Y2 < ℓ)).filter (fun ℓ => ¬ ℓ ≤ Y3) = L.filter (fun ℓ => Y3 < ℓ) := by
    ext ℓ
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hℓ, -⟩, h⟩
      exact ⟨hℓ, by omega⟩
    · rintro ⟨hℓ, h⟩
      exact ⟨⟨hℓ, by omega⟩, by omega⟩
  have hgt4 : (L.filter (fun ℓ => Y3 < ℓ)).filter (fun ℓ => ¬ ℓ ≤ Y4) = L.filter (fun ℓ => Y4 < ℓ) := by
    ext ℓ
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hℓ, -⟩, h⟩
      exact ⟨hℓ, by omega⟩
    · rintro ⟨hℓ, h⟩
      exact ⟨⟨hℓ, by omega⟩, by omega⟩
  have hband1 : (L.filter (fun ℓ => Y1 < ℓ)).filter (fun ℓ => ℓ ≤ Y2) = L.filter (fun ℓ => Y1 < ℓ ∧ ℓ ≤ Y2) := by
    ext ℓ
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hℓ, h1⟩, h2⟩
      exact ⟨hℓ, h1, h2⟩
    · rintro ⟨hℓ, h1, h2⟩
      exact ⟨⟨hℓ, h1⟩, h2⟩
  have hband2 : (L.filter (fun ℓ => Y2 < ℓ)).filter (fun ℓ => ℓ ≤ Y3) = L.filter (fun ℓ => Y2 < ℓ ∧ ℓ ≤ Y3) := by
    ext ℓ
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hℓ, h1⟩, h2⟩
      exact ⟨hℓ, h1, h2⟩
    · rintro ⟨hℓ, h1, h2⟩
      exact ⟨⟨hℓ, h1⟩, h2⟩
  have hband3 : (L.filter (fun ℓ => Y3 < ℓ)).filter (fun ℓ => ℓ ≤ Y4) = L.filter (fun ℓ => Y3 < ℓ ∧ ℓ ≤ Y4) := by
    ext ℓ
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hℓ, h1⟩, h2⟩
      exact ⟨hℓ, h1, h2⟩
    · rintro ⟨hℓ, h1, h2⟩
      exact ⟨⟨hℓ, h1⟩, h2⟩
  have hprod_split : (∏ ℓ ∈ L.filter (fun ℓ => ℓ ≤ Y1), ℓ) * (∏ ℓ ∈ L.filter (fun ℓ => Y1 < ℓ ∧ ℓ ≤ Y2), ℓ) * (∏ ℓ ∈ L.filter (fun ℓ => Y2 < ℓ ∧ ℓ ≤ Y3), ℓ) * (∏ ℓ ∈ L.filter (fun ℓ => Y3 < ℓ ∧ ℓ ≤ Y4), ℓ) * (∏ ℓ ∈ L.filter (fun ℓ => Y4 < ℓ), ℓ) = ∏ ℓ ∈ L, ℓ := by
    have s1 := Finset.prod_filter_mul_prod_filter_not L (fun ℓ => ℓ ≤ Y1) (fun ℓ => ℓ)
    rw [hgt1] at s1
    have s2 := Finset.prod_filter_mul_prod_filter_not (L.filter (fun ℓ => Y1 < ℓ)) (fun ℓ => ℓ ≤ Y2) (fun ℓ => ℓ)
    rw [hband1, hgt2] at s2
    have s3 := Finset.prod_filter_mul_prod_filter_not (L.filter (fun ℓ => Y2 < ℓ)) (fun ℓ => ℓ ≤ Y3) (fun ℓ => ℓ)
    rw [hband2, hgt3] at s3
    have s4 := Finset.prod_filter_mul_prod_filter_not (L.filter (fun ℓ => Y3 < ℓ)) (fun ℓ => ℓ ≤ Y4) (fun ℓ => ℓ)
    rw [hband3, hgt4] at s4
    rw [← s1, ← s2, ← s3, ← s4]
    ring
  have hcard_split : L.card = (L.filter (fun ℓ => ℓ ≤ Y1)).card + (L.filter (fun ℓ => Y1 < ℓ ∧ ℓ ≤ Y2)).card + (L.filter (fun ℓ => Y2 < ℓ ∧ ℓ ≤ Y3)).card + (L.filter (fun ℓ => Y3 < ℓ ∧ ℓ ≤ Y4)).card + (L.filter (fun ℓ => Y4 < ℓ)).card := by
    have s1 := Finset.card_filter_add_card_filter_not (s := L) (fun ℓ => ℓ ≤ Y1)
    rw [hgt1] at s1
    have s2 := Finset.card_filter_add_card_filter_not (s := L.filter (fun ℓ => Y1 < ℓ)) (fun ℓ => ℓ ≤ Y2)
    rw [hband1, hgt2] at s2
    have s3 := Finset.card_filter_add_card_filter_not (s := L.filter (fun ℓ => Y2 < ℓ)) (fun ℓ => ℓ ≤ Y3)
    rw [hband2, hgt3] at s3
    have s4 := Finset.card_filter_add_card_filter_not (s := L.filter (fun ℓ => Y3 < ℓ)) (fun ℓ => ℓ ≤ Y4)
    rw [hband3, hgt4] at s4
    omega
  have hcum2 : (L.filter (fun ℓ => ℓ ≤ Y1)).card + (L.filter (fun ℓ => Y1 < ℓ ∧ ℓ ≤ Y2)).card ≤ C2 := by
    have heq : L.filter (fun ℓ => ℓ ≤ Y2) = (L.filter (fun ℓ => ℓ ≤ Y1)) ∪ (L.filter (fun ℓ => Y1 < ℓ ∧ ℓ ≤ Y2)) := by
      ext ℓ
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hℓ, h⟩
        by_cases h1 : ℓ ≤ Y1
        · exact Or.inl ⟨hℓ, h1⟩
        · exact Or.inr ⟨hℓ, by omega, h⟩
      · rintro (⟨hℓ, h⟩ | ⟨hℓ, -, h⟩)
        · exact ⟨hℓ, by omega⟩
        · exact ⟨hℓ, h⟩
    have hdisj : Disjoint (L.filter (fun ℓ => ℓ ≤ Y1)) (L.filter (fun ℓ => Y1 < ℓ ∧ ℓ ≤ Y2)) := by
      rw [Finset.disjoint_left]
      intro ℓ hℓ1 hℓ2
      have h1 := (Finset.mem_filter.mp hℓ1).2
      have h2 := (Finset.mem_filter.mp hℓ2).2.1
      omega
    have hcard : (L.filter (fun ℓ => ℓ ≤ Y2)).card = (L.filter (fun ℓ => ℓ ≤ Y1)).card + (L.filter (fun ℓ => Y1 < ℓ ∧ ℓ ≤ Y2)).card := by
      rw [heq, Finset.card_union_of_disjoint hdisj]
    omega
  have hcum3 : (L.filter (fun ℓ => ℓ ≤ Y1)).card + (L.filter (fun ℓ => Y1 < ℓ ∧ ℓ ≤ Y2)).card + (L.filter (fun ℓ => Y2 < ℓ ∧ ℓ ≤ Y3)).card ≤ C3 := by
    have heq : L.filter (fun ℓ => ℓ ≤ Y3) = (L.filter (fun ℓ => ℓ ≤ Y2)) ∪ (L.filter (fun ℓ => Y2 < ℓ ∧ ℓ ≤ Y3)) := by
      ext ℓ
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hℓ, h⟩
        by_cases h1 : ℓ ≤ Y2
        · exact Or.inl ⟨hℓ, h1⟩
        · exact Or.inr ⟨hℓ, by omega, h⟩
      · rintro (⟨hℓ, h⟩ | ⟨hℓ, -, h⟩)
        · exact ⟨hℓ, by omega⟩
        · exact ⟨hℓ, h⟩
    have hdisj : Disjoint (L.filter (fun ℓ => ℓ ≤ Y2)) (L.filter (fun ℓ => Y2 < ℓ ∧ ℓ ≤ Y3)) := by
      rw [Finset.disjoint_left]
      intro ℓ hℓ1 hℓ2
      have h1 := (Finset.mem_filter.mp hℓ1).2
      have h2 := (Finset.mem_filter.mp hℓ2).2.1
      omega
    have hcard : (L.filter (fun ℓ => ℓ ≤ Y3)).card = (L.filter (fun ℓ => ℓ ≤ Y2)).card + (L.filter (fun ℓ => Y2 < ℓ ∧ ℓ ≤ Y3)).card := by
      rw [heq, Finset.card_union_of_disjoint hdisj]
    have hle2 : (L.filter (fun ℓ => ℓ ≤ Y1)).card + (L.filter (fun ℓ => Y1 < ℓ ∧ ℓ ≤ Y2)).card ≤ (L.filter (fun ℓ => ℓ ≤ Y2)).card := by
      have heq2 : L.filter (fun ℓ => ℓ ≤ Y2) = (L.filter (fun ℓ => ℓ ≤ Y1)) ∪ (L.filter (fun ℓ => Y1 < ℓ ∧ ℓ ≤ Y2)) := by
        ext ℓ
        simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hℓ, h⟩
          by_cases h1 : ℓ ≤ Y1
          · exact Or.inl ⟨hℓ, h1⟩
          · exact Or.inr ⟨hℓ, by omega, h⟩
        · rintro (⟨hℓ, h⟩ | ⟨hℓ, -, h⟩)
          · exact ⟨hℓ, by omega⟩
          · exact ⟨hℓ, h⟩
      have hdisj2 : Disjoint (L.filter (fun ℓ => ℓ ≤ Y1)) (L.filter (fun ℓ => Y1 < ℓ ∧ ℓ ≤ Y2)) := by
        rw [Finset.disjoint_left]
        intro ℓ hℓ1 hℓ2
        have h1 := (Finset.mem_filter.mp hℓ1).2
        have h2 := (Finset.mem_filter.mp hℓ2).2.1
        omega
      rw [heq2, Finset.card_union_of_disjoint hdisj2]
    omega
  have hcum4 : (L.filter (fun ℓ => ℓ ≤ Y1)).card + (L.filter (fun ℓ => Y1 < ℓ ∧ ℓ ≤ Y2)).card + (L.filter (fun ℓ => Y2 < ℓ ∧ ℓ ≤ Y3)).card + (L.filter (fun ℓ => Y3 < ℓ ∧ ℓ ≤ Y4)).card ≤ C4 := by
    have heq : L.filter (fun ℓ => ℓ ≤ Y4) = (L.filter (fun ℓ => ℓ ≤ Y3)) ∪ (L.filter (fun ℓ => Y3 < ℓ ∧ ℓ ≤ Y4)) := by
      ext ℓ
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hℓ, h⟩
        by_cases h1 : ℓ ≤ Y3
        · exact Or.inl ⟨hℓ, h1⟩
        · exact Or.inr ⟨hℓ, by omega, h⟩
      · rintro (⟨hℓ, h⟩ | ⟨hℓ, -, h⟩)
        · exact ⟨hℓ, by omega⟩
        · exact ⟨hℓ, h⟩
    have hdisj : Disjoint (L.filter (fun ℓ => ℓ ≤ Y3)) (L.filter (fun ℓ => Y3 < ℓ ∧ ℓ ≤ Y4)) := by
      rw [Finset.disjoint_left]
      intro ℓ hℓ1 hℓ2
      have h1 := (Finset.mem_filter.mp hℓ1).2
      have h2 := (Finset.mem_filter.mp hℓ2).2.1
      omega
    have hcard : (L.filter (fun ℓ => ℓ ≤ Y4)).card = (L.filter (fun ℓ => ℓ ≤ Y3)).card + (L.filter (fun ℓ => Y3 < ℓ ∧ ℓ ≤ Y4)).card := by
      rw [heq, Finset.card_union_of_disjoint hdisj]
    have hle3 : (L.filter (fun ℓ => ℓ ≤ Y1)).card + (L.filter (fun ℓ => Y1 < ℓ ∧ ℓ ≤ Y2)).card + (L.filter (fun ℓ => Y2 < ℓ ∧ ℓ ≤ Y3)).card ≤ (L.filter (fun ℓ => ℓ ≤ Y3)).card := by
      have heq3 : L.filter (fun ℓ => ℓ ≤ Y3) = (L.filter (fun ℓ => ℓ ≤ Y2)) ∪ (L.filter (fun ℓ => Y2 < ℓ ∧ ℓ ≤ Y3)) := by
        ext ℓ
        simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hℓ, h⟩
          by_cases h1 : ℓ ≤ Y2
          · exact Or.inl ⟨hℓ, h1⟩
          · exact Or.inr ⟨hℓ, by omega, h⟩
        · rintro (⟨hℓ, h⟩ | ⟨hℓ, -, h⟩)
          · exact ⟨hℓ, by omega⟩
          · exact ⟨hℓ, h⟩
      have hdisj3 : Disjoint (L.filter (fun ℓ => ℓ ≤ Y2)) (L.filter (fun ℓ => Y2 < ℓ ∧ ℓ ≤ Y3)) := by
        rw [Finset.disjoint_left]
        intro ℓ hℓ1 hℓ2
        have h1 := (Finset.mem_filter.mp hℓ1).2
        have h2 := (Finset.mem_filter.mp hℓ2).2.1
        omega
      have heq2 : L.filter (fun ℓ => ℓ ≤ Y2) = (L.filter (fun ℓ => ℓ ≤ Y1)) ∪ (L.filter (fun ℓ => Y1 < ℓ ∧ ℓ ≤ Y2)) := by
        ext ℓ
        simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hℓ, h⟩
          by_cases h1 : ℓ ≤ Y1
          · exact Or.inl ⟨hℓ, h1⟩
          · exact Or.inr ⟨hℓ, by omega, h⟩
        · rintro (⟨hℓ, h⟩ | ⟨hℓ, -, h⟩)
          · exact ⟨hℓ, by omega⟩
          · exact ⟨hℓ, h⟩
      have hdisj2 : Disjoint (L.filter (fun ℓ => ℓ ≤ Y1)) (L.filter (fun ℓ => Y1 < ℓ ∧ ℓ ≤ Y2)) := by
        rw [Finset.disjoint_left]
        intro ℓ hℓ1 hℓ2
        have h1 := (Finset.mem_filter.mp hℓ1).2
        have h2 := (Finset.mem_filter.mp hℓ2).2.1
        omega
      have hcard2 : (L.filter (fun ℓ => ℓ ≤ Y2)).card = (L.filter (fun ℓ => ℓ ≤ Y1)).card + (L.filter (fun ℓ => Y1 < ℓ ∧ ℓ ≤ Y2)).card := by
        rw [heq2, Finset.card_union_of_disjoint hdisj2]
      rw [heq3, Finset.card_union_of_disjoint hdisj3]
      omega
    omega
  have hweighted : 3 * (L.filter (fun ℓ => ℓ ≤ Y1)).card + k1 * (L.filter (fun ℓ => Y1 < ℓ ∧ ℓ ≤ Y2)).card + k2 * (L.filter (fun ℓ => Y2 < ℓ ∧ ℓ ≤ Y3)).card + k3 * (L.filter (fun ℓ => Y3 < ℓ ∧ ℓ ≤ Y4)).card + k4 * (L.filter (fun ℓ => Y4 < ℓ)).card ≤ B := by
    by_contra hcon
    push_neg at hcon
    have hpow_le : 3 ^ (3 * (L.filter (fun ℓ => ℓ ≤ Y1)).card + k1 * (L.filter (fun ℓ => Y1 < ℓ ∧ ℓ ≤ Y2)).card + k2 * (L.filter (fun ℓ => Y2 < ℓ ∧ ℓ ≤ Y3)).card + k3 * (L.filter (fun ℓ => Y3 < ℓ ∧ ℓ ≤ Y4)).card + k4 * (L.filter (fun ℓ => Y4 < ℓ)).card) ≤ ∏ ℓ ∈ L, ℓ := by
      have e0 : 3 ^ (3 * (L.filter (fun ℓ => ℓ ≤ Y1)).card) ≤ ∏ ℓ ∈ L.filter (fun ℓ => ℓ ≤ Y1), ℓ := by
        have h1 : (3 : ℕ) ^ (3 * (L.filter (fun ℓ => ℓ ≤ Y1)).card) = 27 ^ (L.filter (fun ℓ => ℓ ≤ Y1)).card := by
          rw [pow_mul]
          norm_num
        rw [h1]
        exact le_trans (Nat.pow_le_pow_left (by norm_num : (27 : ℕ) ≤ 43) _) (EBProdBound _ 43 (fun ℓ hℓ => h43 ℓ (Finset.mem_filter.mp hℓ).1))
      have e1 : 3 ^ (k1 * (L.filter (fun ℓ => Y1 < ℓ ∧ ℓ ≤ Y2)).card) ≤ ∏ ℓ ∈ L.filter (fun ℓ => Y1 < ℓ ∧ ℓ ≤ Y2), ℓ := by
        have h1 : (3 : ℕ) ^ (k1 * (L.filter (fun ℓ => Y1 < ℓ ∧ ℓ ≤ Y2)).card) = (3 ^ k1) ^ (L.filter (fun ℓ => Y1 < ℓ ∧ ℓ ≤ Y2)).card := by
          rw [pow_mul]
        rw [h1]
        exact le_trans (Nat.pow_le_pow_left hp1 _) (EBProdBound _ (Y1 + 1) (fun ℓ hℓ => by have h := (Finset.mem_filter.mp hℓ).2.1; omega))
      have e2 : 3 ^ (k2 * (L.filter (fun ℓ => Y2 < ℓ ∧ ℓ ≤ Y3)).card) ≤ ∏ ℓ ∈ L.filter (fun ℓ => Y2 < ℓ ∧ ℓ ≤ Y3), ℓ := by
        have h1 : (3 : ℕ) ^ (k2 * (L.filter (fun ℓ => Y2 < ℓ ∧ ℓ ≤ Y3)).card) = (3 ^ k2) ^ (L.filter (fun ℓ => Y2 < ℓ ∧ ℓ ≤ Y3)).card := by
          rw [pow_mul]
        rw [h1]
        exact le_trans (Nat.pow_le_pow_left hp2 _) (EBProdBound _ (Y2 + 1) (fun ℓ hℓ => by have h := (Finset.mem_filter.mp hℓ).2.1; omega))
      have e3 : 3 ^ (k3 * (L.filter (fun ℓ => Y3 < ℓ ∧ ℓ ≤ Y4)).card) ≤ ∏ ℓ ∈ L.filter (fun ℓ => Y3 < ℓ ∧ ℓ ≤ Y4), ℓ := by
        have h1 : (3 : ℕ) ^ (k3 * (L.filter (fun ℓ => Y3 < ℓ ∧ ℓ ≤ Y4)).card) = (3 ^ k3) ^ (L.filter (fun ℓ => Y3 < ℓ ∧ ℓ ≤ Y4)).card := by
          rw [pow_mul]
        rw [h1]
        exact le_trans (Nat.pow_le_pow_left hp3 _) (EBProdBound _ (Y3 + 1) (fun ℓ hℓ => by have h := (Finset.mem_filter.mp hℓ).2.1; omega))
      have e4 : 3 ^ (k4 * (L.filter (fun ℓ => Y4 < ℓ)).card) ≤ ∏ ℓ ∈ L.filter (fun ℓ => Y4 < ℓ), ℓ := by
        have h1 : (3 : ℕ) ^ (k4 * (L.filter (fun ℓ => Y4 < ℓ)).card) = (3 ^ k4) ^ (L.filter (fun ℓ => Y4 < ℓ)).card := by
          rw [pow_mul]
        rw [h1]
        exact le_trans (Nat.pow_le_pow_left hp4 _) (EBProdBound _ (Y4 + 1) (fun ℓ hℓ => by have h := (Finset.mem_filter.mp hℓ).2; omega))
      have hmul : 3 ^ (3 * (L.filter (fun ℓ => ℓ ≤ Y1)).card) * 3 ^ (k1 * (L.filter (fun ℓ => Y1 < ℓ ∧ ℓ ≤ Y2)).card) * 3 ^ (k2 * (L.filter (fun ℓ => Y2 < ℓ ∧ ℓ ≤ Y3)).card) * 3 ^ (k3 * (L.filter (fun ℓ => Y3 < ℓ ∧ ℓ ≤ Y4)).card) * 3 ^ (k4 * (L.filter (fun ℓ => Y4 < ℓ)).card) ≤ (∏ ℓ ∈ L.filter (fun ℓ => ℓ ≤ Y1), ℓ) * (∏ ℓ ∈ L.filter (fun ℓ => Y1 < ℓ ∧ ℓ ≤ Y2), ℓ) * (∏ ℓ ∈ L.filter (fun ℓ => Y2 < ℓ ∧ ℓ ≤ Y3), ℓ) * (∏ ℓ ∈ L.filter (fun ℓ => Y3 < ℓ ∧ ℓ ≤ Y4), ℓ) * (∏ ℓ ∈ L.filter (fun ℓ => Y4 < ℓ), ℓ) := by
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul e0 e1) e2) e3) e4
      rw [hprod_split] at hmul
      have hpow_eq : 3 ^ (3 * (L.filter (fun ℓ => ℓ ≤ Y1)).card + k1 * (L.filter (fun ℓ => Y1 < ℓ ∧ ℓ ≤ Y2)).card + k2 * (L.filter (fun ℓ => Y2 < ℓ ∧ ℓ ≤ Y3)).card + k3 * (L.filter (fun ℓ => Y3 < ℓ ∧ ℓ ≤ Y4)).card + k4 * (L.filter (fun ℓ => Y4 < ℓ)).card) = 3 ^ (3 * (L.filter (fun ℓ => ℓ ≤ Y1)).card) * 3 ^ (k1 * (L.filter (fun ℓ => Y1 < ℓ ∧ ℓ ≤ Y2)).card) * 3 ^ (k2 * (L.filter (fun ℓ => Y2 < ℓ ∧ ℓ ≤ Y3)).card) * 3 ^ (k3 * (L.filter (fun ℓ => Y3 < ℓ ∧ ℓ ≤ Y4)).card) * 3 ^ (k4 * (L.filter (fun ℓ => Y4 < ℓ)).card) := by
        rw [pow_add, pow_add, pow_add, pow_add]
      rw [hpow_eq]
      exact hmul
    have hge : 3 ^ (B + 1) ≤ 3 ^ (3 * (L.filter (fun ℓ => ℓ ≤ Y1)).card + k1 * (L.filter (fun ℓ => Y1 < ℓ ∧ ℓ ≤ Y2)).card + k2 * (L.filter (fun ℓ => Y2 < ℓ ∧ ℓ ≤ Y3)).card + k3 * (L.filter (fun ℓ => Y3 < ℓ ∧ ℓ ≤ Y4)).card + k4 * (L.filter (fun ℓ => Y4 < ℓ)).card) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3pow : 3 ^ (B + 1) = 3 * 3 ^ B := by
      rw [pow_succ]
      ring
    have hpos : 1 ≤ 3 ^ B := Nat.one_le_pow B 3 (by norm_num)
    omega
  refine ⟨hweighted, ?_⟩
  obtain ⟨a, rfl⟩ : ∃ a, k1 = 3 + a := ⟨k1 - 3, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, k2 = 3 + a + b := ⟨k2 - (3 + a), by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, k3 = 3 + a + b + c := ⟨k3 - (3 + a + b), by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, k4 = 3 + a + b + c + d := ⟨k4 - (3 + a + b + c), by omega⟩
  have hgoal_eq : (3 + a + b + c + d) * L.card = (3 * (L.filter (fun ℓ => ℓ ≤ Y1)).card + (3 + a) * (L.filter (fun ℓ => Y1 < ℓ ∧ ℓ ≤ Y2)).card + (3 + a + b) * (L.filter (fun ℓ => Y2 < ℓ ∧ ℓ ≤ Y3)).card + (3 + a + b + c) * (L.filter (fun ℓ => Y3 < ℓ ∧ ℓ ≤ Y4)).card + (3 + a + b + c + d) * (L.filter (fun ℓ => Y4 < ℓ)).card) + a * (L.filter (fun ℓ => ℓ ≤ Y1)).card + b * ((L.filter (fun ℓ => ℓ ≤ Y1)).card + (L.filter (fun ℓ => Y1 < ℓ ∧ ℓ ≤ Y2)).card) + c * ((L.filter (fun ℓ => ℓ ≤ Y1)).card + (L.filter (fun ℓ => Y1 < ℓ ∧ ℓ ≤ Y2)).card + (L.filter (fun ℓ => Y2 < ℓ ∧ ℓ ≤ Y3)).card) + d * ((L.filter (fun ℓ => ℓ ≤ Y1)).card + (L.filter (fun ℓ => Y1 < ℓ ∧ ℓ ≤ Y2)).card + (L.filter (fun ℓ => Y2 < ℓ ∧ ℓ ≤ Y3)).card + (L.filter (fun ℓ => Y3 < ℓ ∧ ℓ ≤ Y4)).card) := by
    rw [hcard_split]
    ring
  have hdiff1 : 3 + a - 3 = a := by omega
  have hdiff2 : 3 + a + b - (3 + a) = b := by omega
  have hdiff3 : 3 + a + b + c - (3 + a + b) = c := by omega
  have hdiff4 : 3 + a + b + c + d - (3 + a + b + c) = d := by omega
  rw [hdiff1, hdiff2, hdiff3, hdiff4, hgoal_eq]
  have t1 : a * (L.filter (fun ℓ => ℓ ≤ Y1)).card ≤ a * C1 := Nat.mul_le_mul_left a hC1
  have t2 : b * ((L.filter (fun ℓ => ℓ ≤ Y1)).card + (L.filter (fun ℓ => Y1 < ℓ ∧ ℓ ≤ Y2)).card) ≤ b * C2 := Nat.mul_le_mul_left b hcum2
  have t3 : c * ((L.filter (fun ℓ => ℓ ≤ Y1)).card + (L.filter (fun ℓ => Y1 < ℓ ∧ ℓ ≤ Y2)).card + (L.filter (fun ℓ => Y2 < ℓ ∧ ℓ ≤ Y3)).card) ≤ c * C3 := Nat.mul_le_mul_left c hcum3
  have t4 : d * ((L.filter (fun ℓ => ℓ ≤ Y1)).card + (L.filter (fun ℓ => Y1 < ℓ ∧ ℓ ≤ Y2)).card + (L.filter (fun ℓ => Y2 < ℓ ∧ ℓ ≤ Y3)).card + (L.filter (fun ℓ => Y3 < ℓ ∧ ℓ ≤ Y4)).card) ≤ d * C4 := Nat.mul_le_mul_left d hcum4
  omega
