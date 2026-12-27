import Mathlib

theorem Conjectures.ArxivProblems.EvenBandBlockingSetCardPrimorialSplitBound : (∀ t B : ℕ, ∀ L : Finset ℕ, 0 < t → 2 ^ (6 * t) ≤ 2 * 3 ^ (B + 1) + 1 → L = (2 ^ (6 * t - 1) + 1).divisors.filter (fun ℓ => Nat.Prime ℓ ∧ ℓ ≠ 3 ∧ ℓ ≠ 11 ∧ ℓ ≤ 2 * 3 ^ B + 1) → (∏ ℓ ∈ L, ℓ) ∣ 2 ^ (6 * t - 1) + 1 ∧ 5 ^ L.card ≤ 3 ^ (B + 1) + 1 ∧ ∀ Y : ℕ, L.card ≤ (Y + 1) + (L.filter (fun ℓ => Y < ℓ)).card ∧ (Y + 1) ^ (L.filter (fun ℓ => Y < ℓ)).card ≤ 3 ^ (B + 1) + 1) := by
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
  have hge5 : ∀ ℓ ∈ L, 5 ≤ ℓ := by
    intro ℓ hℓ
    have h := hmem ℓ hℓ
    have hne2 : ℓ ≠ 2 := by
      intro h2
      obtain ⟨q, hq⟩ := h.2.2.2
      rw [h2] at hq
      exact Nat.not_even_iff_odd.mpr hodd ⟨q, by omega⟩
    have h2le : 2 ≤ ℓ := h.1.two_le
    by_contra hlt
    push_neg at hlt
    interval_cases ℓ <;> simp_all
    norm_num at h
  have h5 : 5 ^ L.card ≤ 3 ^ (B + 1) + 1 :=
    le_trans (le_trans (hpow_le_prod L 5 hge5) hprod_le) hNle
  refine ⟨hprod_dvd, h5, fun Y => ⟨?_, ?_⟩⟩
  · have hcard := Finset.card_filter_add_card_filter_not (s := L) (fun ℓ => Y < ℓ)
    have hsmall : (L.filter (fun ℓ => ¬ Y < ℓ)).card ≤ Y + 1 := by
      have hsub : L.filter (fun ℓ => ¬ Y < ℓ) ⊆ Finset.range (Y + 1) := by
        intro ℓ hℓ
        have h := (Finset.mem_filter.mp hℓ).2
        rw [Finset.mem_range]
        omega
      exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_range])
    omega
  · have hlarge_prod : (∏ ℓ ∈ L.filter (fun ℓ => Y < ℓ), ℓ) ≤ ∏ ℓ ∈ L, ℓ := by
      have hprodpos : 0 < ∏ ℓ ∈ L, ℓ :=
        Finset.prod_pos (fun ℓ hℓ => (hmem ℓ hℓ).1.pos)
      apply Nat.le_of_dvd hprodpos
      refine ⟨∏ ℓ ∈ L.filter (fun ℓ => ¬ Y < ℓ), ℓ, ?_⟩
      exact (Finset.prod_filter_mul_prod_filter_not L (fun ℓ => Y < ℓ) (fun ℓ => ℓ)).symm
    have hpow : (Y + 1) ^ (L.filter (fun ℓ => Y < ℓ)).card
        ≤ ∏ ℓ ∈ L.filter (fun ℓ => Y < ℓ), ℓ := by
      apply hpow_le_prod
      intro ℓ hℓ
      have h := (Finset.mem_filter.mp hℓ).2
      omega
    exact le_trans (le_trans (le_trans hpow hlarge_prod) hprod_le) hNle
