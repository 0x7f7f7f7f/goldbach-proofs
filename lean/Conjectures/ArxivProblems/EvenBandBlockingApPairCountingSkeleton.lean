import Mathlib

theorem Conjectures.ArxivProblems.EvenBandBlockingApPairCountingSkeleton : (∀ B q β : ℕ, ∀ E L : Finset ℕ, ∀ m : ℕ → ℕ, ∀ f : ℕ → ℕ → ℕ, 0 < q → E ⊆ Finset.Icc 2 B → (∀ b ∈ E, b % q = β) → (∀ ℓ ∈ L, 0 < m ℓ) → (E ×ˢ E).card ≤ ((E ×ˢ E).filter (fun p => ∀ ℓ ∈ L, p.2 % m ℓ ≠ f ℓ (p.1 % m ℓ))).card + ∑ ℓ ∈ L, ((Finset.range (m ℓ)).filter (fun α => α % Nat.gcd q (m ℓ) = β % Nat.gcd q (m ℓ))).card * (B / Nat.lcm q (m ℓ) + 1) ^ 2 ∧ ((∑ ℓ ∈ L, ((Finset.range (m ℓ)).filter (fun α => α % Nat.gcd q (m ℓ) = β % Nat.gcd q (m ℓ))).card * (B / Nat.lcm q (m ℓ) + 1) ^ 2) < (E ×ˢ E).card → ∃ b ∈ E, ∃ d ∈ E, ∀ ℓ ∈ L, d % m ℓ ≠ f ℓ (b % m ℓ))) := by
  intro B q β E L m f hq hE hβ hm
  have hclass : ∀ ℓ ∈ L, ∀ γ : ℕ, (E.filter (fun b => b % m ℓ = γ)).card ≤
      B / Nat.lcm q (m ℓ) + 1 := by
    intro ℓ hℓ γ
    have hmℓ : 0 < m ℓ := hm ℓ hℓ
    have hpos : 0 < Nat.lcm q (m ℓ) := by
      rcases Nat.eq_zero_or_pos (Nat.lcm q (m ℓ)) with h | h
      · rw [Nat.lcm_eq_zero_iff] at h
        rcases h with h | h <;> omega
      · exact h
    calc (E.filter (fun b => b % m ℓ = γ)).card
        ≤ (Finset.range (B / Nat.lcm q (m ℓ) + 1)).card := by
          apply Finset.card_le_card_of_injOn (fun b => b / Nat.lcm q (m ℓ))
          · intro b hb
            rw [Finset.mem_coe, Finset.mem_filter] at hb
            have hbB : b ≤ B := (Finset.mem_Icc.mp (hE hb.1)).2
            have hdiv : b / Nat.lcm q (m ℓ) ≤ B / Nat.lcm q (m ℓ) :=
              Nat.div_le_div_right hbB
            rw [Finset.mem_coe, Finset.mem_range]
            show b / Nat.lcm q (m ℓ) < B / Nat.lcm q (m ℓ) + 1
            omega
          · intro b₁ hb₁ b₂ hb₂ hdiv
            rw [Finset.mem_coe, Finset.mem_filter] at hb₁ hb₂
            simp only [] at hdiv
            have key : ∀ x y : ℕ, x ∈ E → y ∈ E → x % m ℓ = γ → y % m ℓ = γ →
                x ≤ y → x / Nat.lcm q (m ℓ) = y / Nat.lcm q (m ℓ) → x = y := by
              intro x y hx hy hxm hym hxy hxydiv
              have hqx : x = q * (x / q) + β := by
                have h := Nat.mod_add_div x q
                rw [hβ x hx] at h
                omega
              have hqy : y = q * (y / q) + β := by
                have h := Nat.mod_add_div y q
                rw [hβ y hy] at h
                omega
              have hmx : x = m ℓ * (x / m ℓ) + γ := by
                have h := Nat.mod_add_div x (m ℓ)
                rw [hxm] at h
                omega
              have hmy : y = m ℓ * (y / m ℓ) + γ := by
                have h := Nat.mod_add_div y (m ℓ)
                rw [hym] at h
                omega
              have hdvdq : q ∣ y - x := by
                refine ⟨y / q - x / q, ?_⟩
                rw [mul_tsub]
                omega
              have hdvdm : m ℓ ∣ y - x := by
                refine ⟨y / m ℓ - x / m ℓ, ?_⟩
                rw [mul_tsub]
                omega
              obtain ⟨t, ht⟩ := Nat.lcm_dvd hdvdq hdvdm
              have hlx : x = Nat.lcm q (m ℓ) * (x / Nat.lcm q (m ℓ)) +
                  x % Nat.lcm q (m ℓ) := by
                have h := Nat.mod_add_div x (Nat.lcm q (m ℓ))
                omega
              have hly : y = Nat.lcm q (m ℓ) * (y / Nat.lcm q (m ℓ)) +
                  y % Nat.lcm q (m ℓ) := by
                have h := Nat.mod_add_div y (Nat.lcm q (m ℓ))
                omega
              have hmodx : x % Nat.lcm q (m ℓ) < Nat.lcm q (m ℓ) :=
                Nat.mod_lt x hpos
              have hmody : y % Nat.lcm q (m ℓ) < Nat.lcm q (m ℓ) :=
                Nat.mod_lt y hpos
              rcases Nat.eq_zero_or_pos t with ht0 | htpos
              · rw [ht0, mul_zero] at ht
                omega
              · have hge : Nat.lcm q (m ℓ) ≤ Nat.lcm q (m ℓ) * t :=
                  Nat.le_mul_of_pos_right _ htpos
                rw [hxydiv] at hlx
                omega
            rcases le_total b₁ b₂ with hle | hle
            · exact key b₁ b₂ hb₁.1 hb₂.1 hb₁.2 hb₂.2 hle hdiv
            · exact (key b₂ b₁ hb₂.1 hb₁.1 hb₂.2 hb₁.2 hle hdiv.symm).symm
      _ = B / Nat.lcm q (m ℓ) + 1 := Finset.card_range _
  have hblocked : ∀ ℓ ∈ L,
      ((E ×ˢ E).filter (fun p => p.2 % m ℓ = f ℓ (p.1 % m ℓ))).card ≤
      ((Finset.range (m ℓ)).filter
        (fun α => α % Nat.gcd q (m ℓ) = β % Nat.gcd q (m ℓ))).card *
        (B / Nat.lcm q (m ℓ) + 1) ^ 2 := by
    intro ℓ hℓ
    have hmℓ : 0 < m ℓ := hm ℓ hℓ
    calc ((E ×ˢ E).filter (fun p => p.2 % m ℓ = f ℓ (p.1 % m ℓ))).card
        ≤ (((Finset.range (m ℓ)).filter
            (fun α => α % Nat.gcd q (m ℓ) = β % Nat.gcd q (m ℓ))).biUnion
            (fun α => (E.filter (fun b => b % m ℓ = α)) ×ˢ
              (E.filter (fun d => d % m ℓ = f ℓ α)))).card := by
          apply Finset.card_le_card
          intro p hp
          obtain ⟨b, d⟩ := p
          rw [Finset.mem_filter, Finset.mem_product] at hp
          obtain ⟨⟨hbE, hdE⟩, hbd⟩ := hp
          simp only [] at hbd
          have hαlt : b % m ℓ < m ℓ := Nat.mod_lt b hmℓ
          have hαcompat : (b % m ℓ) % Nat.gcd q (m ℓ) =
              β % Nat.gcd q (m ℓ) := by
            have h1 : (b % m ℓ) % Nat.gcd q (m ℓ) = b % Nat.gcd q (m ℓ) :=
              Nat.mod_mod_of_dvd b (Nat.gcd_dvd_right q (m ℓ))
            have h2 : (b % q) % Nat.gcd q (m ℓ) = b % Nat.gcd q (m ℓ) :=
              Nat.mod_mod_of_dvd b (Nat.gcd_dvd_left q (m ℓ))
            rw [hβ b hbE] at h2
            omega
          apply Finset.mem_biUnion.mpr
          refine ⟨b % m ℓ, Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr hαlt, hαcompat⟩, ?_⟩
          rw [Finset.mem_product]
          exact ⟨Finset.mem_filter.mpr ⟨hbE, rfl⟩,
            Finset.mem_filter.mpr ⟨hdE, hbd⟩⟩
      _ ≤ ∑ α ∈ (Finset.range (m ℓ)).filter
            (fun α => α % Nat.gcd q (m ℓ) = β % Nat.gcd q (m ℓ)),
            ((E.filter (fun b => b % m ℓ = α)) ×ˢ
              (E.filter (fun d => d % m ℓ = f ℓ α))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ α ∈ (Finset.range (m ℓ)).filter
            (fun α => α % Nat.gcd q (m ℓ) = β % Nat.gcd q (m ℓ)),
            (B / Nat.lcm q (m ℓ) + 1) ^ 2 := by
          apply Finset.sum_le_sum
          intro α hα
          rw [Finset.card_product]
          have h1 := hclass ℓ hℓ α
          have h2 := hclass ℓ hℓ (f ℓ α)
          calc (E.filter (fun b => b % m ℓ = α)).card *
                (E.filter (fun d => d % m ℓ = f ℓ α)).card
              ≤ (B / Nat.lcm q (m ℓ) + 1) * (B / Nat.lcm q (m ℓ) + 1) :=
                Nat.mul_le_mul h1 h2
            _ = (B / Nat.lcm q (m ℓ) + 1) ^ 2 := by ring
      _ = ((Finset.range (m ℓ)).filter
            (fun α => α % Nat.gcd q (m ℓ) = β % Nat.gcd q (m ℓ))).card *
            (B / Nat.lcm q (m ℓ) + 1) ^ 2 := by
          rw [Finset.sum_const, smul_eq_mul]
  have hunion : ((E ×ˢ E).filter
        (fun p => ¬ ∀ ℓ ∈ L, p.2 % m ℓ ≠ f ℓ (p.1 % m ℓ))).card ≤
      ∑ ℓ ∈ L, ((Finset.range (m ℓ)).filter
        (fun α => α % Nat.gcd q (m ℓ) = β % Nat.gcd q (m ℓ))).card *
        (B / Nat.lcm q (m ℓ) + 1) ^ 2 := by
    calc ((E ×ˢ E).filter
          (fun p => ¬ ∀ ℓ ∈ L, p.2 % m ℓ ≠ f ℓ (p.1 % m ℓ))).card
        ≤ (L.biUnion (fun ℓ => (E ×ˢ E).filter
            (fun p => p.2 % m ℓ = f ℓ (p.1 % m ℓ)))).card := by
          apply Finset.card_le_card
          intro p hp
          rw [Finset.mem_filter] at hp
          obtain ⟨hpE, hpnot⟩ := hp
          push_neg at hpnot
          obtain ⟨ℓ, hℓ, he⟩ := hpnot
          exact Finset.mem_biUnion.mpr ⟨ℓ, hℓ,
            Finset.mem_filter.mpr ⟨hpE, he⟩⟩
      _ ≤ ∑ ℓ ∈ L, ((E ×ˢ E).filter
            (fun p => p.2 % m ℓ = f ℓ (p.1 % m ℓ))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ ℓ ∈ L, ((Finset.range (m ℓ)).filter
            (fun α => α % Nat.gcd q (m ℓ) = β % Nat.gcd q (m ℓ))).card *
            (B / Nat.lcm q (m ℓ) + 1) ^ 2 :=
          Finset.sum_le_sum hblocked
  have hsplit : ((E ×ˢ E).filter
        (fun p => ∀ ℓ ∈ L, p.2 % m ℓ ≠ f ℓ (p.1 % m ℓ))).card +
      ((E ×ˢ E).filter
        (fun p => ¬ ∀ ℓ ∈ L, p.2 % m ℓ ≠ f ℓ (p.1 % m ℓ))).card =
      (E ×ˢ E).card :=
    Finset.card_filter_add_card_filter_not _
  constructor
  · omega
  · intro hlt
    have hposcard : 0 < ((E ×ˢ E).filter
        (fun p => ∀ ℓ ∈ L, p.2 % m ℓ ≠ f ℓ (p.1 % m ℓ))).card := by omega
    obtain ⟨⟨b, d⟩, hp⟩ := Finset.card_pos.mp hposcard
    rw [Finset.mem_filter, Finset.mem_product] at hp
    exact ⟨b, hp.1.1, d, hp.1.2, hp.2⟩
