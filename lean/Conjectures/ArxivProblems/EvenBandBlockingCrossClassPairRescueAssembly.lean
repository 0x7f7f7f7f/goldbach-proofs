import Mathlib

theorem Conjectures.ArxivProblems.EvenBandBlockingCrossClassPairRescueAssembly : (∀ B β γ : ℕ, ∀ E F L : Finset ℕ, ∀ m : ℕ → ℕ, ∀ A : ℕ → Finset ℕ, E ⊆ Finset.Icc 2 B → F ⊆ Finset.Icc 2 B → (∀ b ∈ E, b % 5 = β) → (∀ d ∈ F, d % 5 = γ) → (∀ ℓ ∈ L, 0 < m ℓ) → (∀ ℓ ∈ L, 3 ^ m ℓ ≡ 1 [MOD ℓ]) → (∀ ℓ ∈ L, ∀ x y : ℕ, x < m ℓ → y < m ℓ → 3 ^ x ≡ 3 ^ y [MOD ℓ] → x = y) → (∀ ℓ ∈ L, ∀ b d : ℕ, b % 5 = β → d % 5 = γ → (1 + 3 ^ b + 3 ^ d) % ℓ = 0 → b % m ℓ ∈ A ℓ) → (E ×ˢ F).card ≤ ((E ×ˢ F).filter (fun p => ∀ ℓ ∈ L, (1 + 3 ^ p.1 + 3 ^ p.2) % ℓ ≠ 0)).card + ∑ ℓ ∈ L, (A ℓ).card * (B / Nat.lcm 5 (m ℓ) + 1) ^ 2 ∧ ((∑ ℓ ∈ L, (A ℓ).card * (B / Nat.lcm 5 (m ℓ) + 1) ^ 2) < (E ×ˢ F).card → ∃ b ∈ E, ∃ d ∈ F, ∀ ℓ ∈ L, (1 + 3 ^ b + 3 ^ d) % ℓ ≠ 0)) := by
  intro B β γ E F L m A hE hF hβ hγ hm hord hinj hA
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℕ → ℕ, ∀ ℓ ∈ L, ∀ b d : ℕ,
      ((1 + 3 ^ b + 3 ^ d) % ℓ = 0 ↔ d % m ℓ = f ℓ (b % m ℓ)) := by
    refine ⟨fun ℓ α => @dite ℕ (∃ γ, γ < m ℓ ∧ (1 + 3 ^ α + 3 ^ γ) % ℓ = 0)
      (Classical.propDecidable _) (fun h => Classical.choose h) (fun _ => m ℓ), ?_⟩
    intro ℓ hℓ b d
    have hmℓ : 0 < m ℓ := hm ℓ hℓ
    have hper : ∀ x : ℕ, 3 ^ x ≡ 3 ^ (x % m ℓ) [MOD ℓ] := by
      intro x
      have hdecomp : 3 ^ x = (3 ^ m ℓ) ^ (x / m ℓ) * 3 ^ (x % m ℓ) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        have h := Nat.div_add_mod x (m ℓ)
        omega
      rw [hdecomp]
      calc (3 ^ m ℓ) ^ (x / m ℓ) * 3 ^ (x % m ℓ)
          ≡ 1 ^ (x / m ℓ) * 3 ^ (x % m ℓ) [MOD ℓ] :=
            Nat.ModEq.mul (Nat.ModEq.pow (x / m ℓ) (hord ℓ hℓ)) (Nat.ModEq.refl _)
        _ = 3 ^ (x % m ℓ) := by simp
    have hred : (1 + 3 ^ b + 3 ^ d) % ℓ = 0 ↔
        (1 + 3 ^ (b % m ℓ) + 3 ^ (d % m ℓ)) % ℓ = 0 := by
      have hcong : 1 + 3 ^ b + 3 ^ d ≡ 1 + 3 ^ (b % m ℓ) + 3 ^ (d % m ℓ) [MOD ℓ] :=
        Nat.ModEq.add (Nat.ModEq.add (Nat.ModEq.refl 1) (hper b)) (hper d)
      rw [Nat.ModEq] at hcong
      constructor
      · intro h
        rw [h] at hcong
        exact hcong.symm
      · intro h
        rw [h] at hcong
        exact hcong
    constructor
    · intro hbd
      have hex : ∃ γ, γ < m ℓ ∧ (1 + 3 ^ (b % m ℓ) + 3 ^ γ) % ℓ = 0 :=
        ⟨d % m ℓ, Nat.mod_lt d hmℓ, hred.mp hbd⟩
      have hf_eq : @dite ℕ (∃ γ, γ < m ℓ ∧ (1 + 3 ^ (b % m ℓ) + 3 ^ γ) % ℓ = 0)
          (Classical.propDecidable _) (fun h => Classical.choose h) (fun _ => m ℓ) = Classical.choose hex := dif_pos hex
      obtain ⟨hγlt, hγeq⟩ := Classical.choose_spec hex
      have hcong : (1 + 3 ^ (b % m ℓ)) + 3 ^ Classical.choose hex ≡
          (1 + 3 ^ (b % m ℓ)) + 3 ^ (d % m ℓ) [MOD ℓ] := by
        rw [Nat.ModEq, hγeq, hred.mp hbd]
      have hpow : 3 ^ Classical.choose hex ≡ 3 ^ (d % m ℓ) [MOD ℓ] :=
        Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) hcong
      have heq : Classical.choose hex = d % m ℓ :=
        hinj ℓ hℓ _ _ hγlt (Nat.mod_lt d hmℓ) hpow
      show d % m ℓ = @dite ℕ (∃ γ, γ < m ℓ ∧ (1 + 3 ^ (b % m ℓ) + 3 ^ γ) % ℓ = 0)
        (Classical.propDecidable _) (fun h => Classical.choose h) (fun _ => m ℓ)
      rw [hf_eq, heq]
    · intro hfd
      by_cases hex : ∃ γ, γ < m ℓ ∧ (1 + 3 ^ (b % m ℓ) + 3 ^ γ) % ℓ = 0
      · have hf_eq : @dite ℕ (∃ γ, γ < m ℓ ∧ (1 + 3 ^ (b % m ℓ) + 3 ^ γ) % ℓ = 0)
            (Classical.propDecidable _) (fun h => Classical.choose h) (fun _ => m ℓ) = Classical.choose hex := dif_pos hex
        obtain ⟨hγlt, hγeq⟩ := Classical.choose_spec hex
        have hfd' : d % m ℓ = Classical.choose hex := by
          have h : d % m ℓ = @dite ℕ (∃ γ, γ < m ℓ ∧ (1 + 3 ^ (b % m ℓ) + 3 ^ γ) % ℓ = 0)
              (Classical.propDecidable _) (fun h => Classical.choose h) (fun _ => m ℓ) := hfd
          rw [hf_eq] at h
          exact h
        apply hred.mpr
        rw [← hfd'] at hγeq
        exact hγeq
      · have hf_eq : @dite ℕ (∃ γ, γ < m ℓ ∧ (1 + 3 ^ (b % m ℓ) + 3 ^ γ) % ℓ = 0)
            (Classical.propDecidable _) (fun h => Classical.choose h) (fun _ => m ℓ) = m ℓ := dif_neg hex
        have hfd' : d % m ℓ = m ℓ := by
          have h : d % m ℓ = @dite ℕ (∃ γ, γ < m ℓ ∧ (1 + 3 ^ (b % m ℓ) + 3 ^ γ) % ℓ = 0)
              (Classical.propDecidable _) (fun h => Classical.choose h) (fun _ => m ℓ) := hfd
          rw [hf_eq] at h
          exact h
        have hlt := Nat.mod_lt d hmℓ
        omega
  have hclass : ∀ ℓ ∈ L, ∀ S : Finset ℕ, S ⊆ Finset.Icc 2 B → ∀ β' : ℕ,
      (∀ b ∈ S, b % 5 = β') → ∀ γ' : ℕ, (S.filter (fun b => b % m ℓ = γ')).card ≤
      B / Nat.lcm 5 (m ℓ) + 1 := by
    intro ℓ hℓ S hS β' hβ' γ'
    have hmℓ : 0 < m ℓ := hm ℓ hℓ
    have hpos : 0 < Nat.lcm 5 (m ℓ) := by
      rcases Nat.eq_zero_or_pos (Nat.lcm 5 (m ℓ)) with h | h
      · rw [Nat.lcm_eq_zero_iff] at h
        rcases h with h | h <;> omega
      · exact h
    calc (S.filter (fun b => b % m ℓ = γ')).card
        ≤ (Finset.range (B / Nat.lcm 5 (m ℓ) + 1)).card := by
          apply Finset.card_le_card_of_injOn (fun b => b / Nat.lcm 5 (m ℓ))
          · intro b hb
            rw [Finset.mem_coe, Finset.mem_filter] at hb
            have hbB : b ≤ B := (Finset.mem_Icc.mp (hS hb.1)).2
            have hdiv : b / Nat.lcm 5 (m ℓ) ≤ B / Nat.lcm 5 (m ℓ) :=
              Nat.div_le_div_right hbB
            rw [Finset.mem_coe, Finset.mem_range]
            show b / Nat.lcm 5 (m ℓ) < B / Nat.lcm 5 (m ℓ) + 1
            omega
          · intro b₁ hb₁ b₂ hb₂ hdiv
            rw [Finset.mem_coe, Finset.mem_filter] at hb₁ hb₂
            simp only [] at hdiv
            have key : ∀ x y : ℕ, x ∈ S → y ∈ S → x % m ℓ = γ' → y % m ℓ = γ' →
                x ≤ y → x / Nat.lcm 5 (m ℓ) = y / Nat.lcm 5 (m ℓ) → x = y := by
              intro x y hx hy hxm hym hxy hxydiv
              have hqx : x = 5 * (x / 5) + β' := by
                have h := Nat.mod_add_div x 5
                rw [hβ' x hx] at h
                omega
              have hqy : y = 5 * (y / 5) + β' := by
                have h := Nat.mod_add_div y 5
                rw [hβ' y hy] at h
                omega
              have hmx : x = m ℓ * (x / m ℓ) + γ' := by
                have h := Nat.mod_add_div x (m ℓ)
                rw [hxm] at h
                omega
              have hmy : y = m ℓ * (y / m ℓ) + γ' := by
                have h := Nat.mod_add_div y (m ℓ)
                rw [hym] at h
                omega
              have hdvdq : 5 ∣ y - x := by
                refine ⟨y / 5 - x / 5, ?_⟩
                rw [mul_tsub]
                omega
              have hdvdm : m ℓ ∣ y - x := by
                refine ⟨y / m ℓ - x / m ℓ, ?_⟩
                rw [mul_tsub]
                omega
              obtain ⟨t, ht⟩ := Nat.lcm_dvd hdvdq hdvdm
              have hlx : x = Nat.lcm 5 (m ℓ) * (x / Nat.lcm 5 (m ℓ)) +
                  x % Nat.lcm 5 (m ℓ) := by
                have h := Nat.mod_add_div x (Nat.lcm 5 (m ℓ))
                omega
              have hly : y = Nat.lcm 5 (m ℓ) * (y / Nat.lcm 5 (m ℓ)) +
                  y % Nat.lcm 5 (m ℓ) := by
                have h := Nat.mod_add_div y (Nat.lcm 5 (m ℓ))
                omega
              have hmodx : x % Nat.lcm 5 (m ℓ) < Nat.lcm 5 (m ℓ) :=
                Nat.mod_lt x hpos
              have hmody : y % Nat.lcm 5 (m ℓ) < Nat.lcm 5 (m ℓ) :=
                Nat.mod_lt y hpos
              rcases Nat.eq_zero_or_pos t with ht0 | htpos
              · rw [ht0, mul_zero] at ht
                omega
              · have hge : Nat.lcm 5 (m ℓ) ≤ Nat.lcm 5 (m ℓ) * t :=
                  Nat.le_mul_of_pos_right _ htpos
                rw [hxydiv] at hlx
                omega
            rcases le_total b₁ b₂ with hle | hle
            · exact key b₁ b₂ hb₁.1 hb₂.1 hb₁.2 hb₂.2 hle hdiv
            · exact (key b₂ b₁ hb₂.1 hb₁.1 hb₂.2 hb₁.2 hle hdiv.symm).symm
      _ = B / Nat.lcm 5 (m ℓ) + 1 := Finset.card_range _
  have hblocked : ∀ ℓ ∈ L,
      ((E ×ˢ F).filter (fun p => (1 + 3 ^ p.1 + 3 ^ p.2) % ℓ = 0)).card ≤
      (A ℓ).card * (B / Nat.lcm 5 (m ℓ) + 1) ^ 2 := by
    intro ℓ hℓ
    calc ((E ×ˢ F).filter (fun p => (1 + 3 ^ p.1 + 3 ^ p.2) % ℓ = 0)).card
        ≤ ((A ℓ).biUnion
            (fun α => (E.filter (fun b => b % m ℓ = α)) ×ˢ
              (F.filter (fun d => d % m ℓ = f ℓ α)))).card := by
          apply Finset.card_le_card
          intro p hp
          obtain ⟨b, d⟩ := p
          rw [Finset.mem_filter, Finset.mem_product] at hp
          obtain ⟨⟨hbE, hdE⟩, hbd⟩ := hp
          simp only [] at hbd
          apply Finset.mem_biUnion.mpr
          refine ⟨b % m ℓ, hA ℓ hℓ b d (hβ b hbE) (hγ d hdE) hbd, ?_⟩
          rw [Finset.mem_product]
          exact ⟨Finset.mem_filter.mpr ⟨hbE, rfl⟩,
            Finset.mem_filter.mpr ⟨hdE, (hf ℓ hℓ b d).mp hbd⟩⟩
      _ ≤ ∑ α ∈ A ℓ,
            ((E.filter (fun b => b % m ℓ = α)) ×ˢ
              (F.filter (fun d => d % m ℓ = f ℓ α))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ α ∈ A ℓ, (B / Nat.lcm 5 (m ℓ) + 1) ^ 2 := by
          apply Finset.sum_le_sum
          intro α hα
          rw [Finset.card_product]
          have h1 := hclass ℓ hℓ E hE β hβ α
          have h2 := hclass ℓ hℓ F hF γ hγ (f ℓ α)
          calc (E.filter (fun b => b % m ℓ = α)).card *
                (F.filter (fun d => d % m ℓ = f ℓ α)).card
              ≤ (B / Nat.lcm 5 (m ℓ) + 1) * (B / Nat.lcm 5 (m ℓ) + 1) :=
                Nat.mul_le_mul h1 h2
            _ = (B / Nat.lcm 5 (m ℓ) + 1) ^ 2 := by ring
      _ = (A ℓ).card * (B / Nat.lcm 5 (m ℓ) + 1) ^ 2 := by
          rw [Finset.sum_const, smul_eq_mul]
  have hunion : ((E ×ˢ F).filter
        (fun p => ¬ ∀ ℓ ∈ L, (1 + 3 ^ p.1 + 3 ^ p.2) % ℓ ≠ 0)).card ≤
      ∑ ℓ ∈ L, (A ℓ).card * (B / Nat.lcm 5 (m ℓ) + 1) ^ 2 := by
    calc ((E ×ˢ F).filter
          (fun p => ¬ ∀ ℓ ∈ L, (1 + 3 ^ p.1 + 3 ^ p.2) % ℓ ≠ 0)).card
        ≤ (L.biUnion (fun ℓ => (E ×ˢ F).filter
            (fun p => (1 + 3 ^ p.1 + 3 ^ p.2) % ℓ = 0))).card := by
          apply Finset.card_le_card
          intro p hp
          rw [Finset.mem_filter] at hp
          obtain ⟨hpE, hpnot⟩ := hp
          push_neg at hpnot
          obtain ⟨ℓ, hℓ, he⟩ := hpnot
          exact Finset.mem_biUnion.mpr ⟨ℓ, hℓ,
            Finset.mem_filter.mpr ⟨hpE, he⟩⟩
      _ ≤ ∑ ℓ ∈ L, ((E ×ˢ F).filter
            (fun p => (1 + 3 ^ p.1 + 3 ^ p.2) % ℓ = 0)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ ℓ ∈ L, (A ℓ).card * (B / Nat.lcm 5 (m ℓ) + 1) ^ 2 :=
          Finset.sum_le_sum hblocked
  have hsplit : ((E ×ˢ F).filter
        (fun p => ∀ ℓ ∈ L, (1 + 3 ^ p.1 + 3 ^ p.2) % ℓ ≠ 0)).card +
      ((E ×ˢ F).filter
        (fun p => ¬ ∀ ℓ ∈ L, (1 + 3 ^ p.1 + 3 ^ p.2) % ℓ ≠ 0)).card =
      (E ×ˢ F).card :=
    Finset.card_filter_add_card_filter_not _
  constructor
  · omega
  · intro hlt
    have hposcard : 0 < ((E ×ˢ F).filter
        (fun p => ∀ ℓ ∈ L, (1 + 3 ^ p.1 + 3 ^ p.2) % ℓ ≠ 0)).card := by omega
    obtain ⟨⟨b, d⟩, hp⟩ := Finset.card_pos.mp hposcard
    rw [Finset.mem_filter, Finset.mem_product] at hp
    exact ⟨b, hp.1.1, d, hp.1.2, hp.2⟩