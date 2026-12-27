import Mathlib

theorem Conjectures.ArxivProblems.EvenBandDigitOnePoolJointBudget : (∀ B N : ℕ, ((Finset.Icc 2 B).filter (fun b => (N / 3 ^ b) % 3 = 1)).card = ((Finset.Icc 2 B).filter (fun b => (N / 3 ^ b) % 3 = 1 ∧ b % 5 = 0)).card + ((Finset.Icc 2 B).filter (fun b => (N / 3 ^ b) % 3 = 1 ∧ b % 5 = 1)).card + ((Finset.Icc 2 B).filter (fun b => (N / 3 ^ b) % 3 = 1 ∧ b % 5 = 2)).card + ((Finset.Icc 2 B).filter (fun b => (N / 3 ^ b) % 3 = 1 ∧ b % 5 = 3)).card + ((Finset.Icc 2 B).filter (fun b => (N / 3 ^ b) % 3 = 1 ∧ b % 5 = 4)).card ∧ (∀ β : ℕ, β < 5 → (Finset.Icc 2 B).filter (fun b => (N / 3 ^ b) % 3 = 1 ∧ b % 5 = β) ⊆ Finset.Icc 2 B ∧ ∀ b ∈ (Finset.Icc 2 B).filter (fun b => (N / 3 ^ b) % 3 = 1 ∧ b % 5 = β), b % 5 = β ∧ (N / 3 ^ b) % 3 = 1) ∧ ((50 * ((Finset.Icc 2 B).filter (fun b => (N / 3 ^ b) % 3 = 1 ∧ b % 5 = 0)).card ≤ B ∧ 50 * ((Finset.Icc 2 B).filter (fun b => (N / 3 ^ b) % 3 = 1 ∧ b % 5 = 1)).card ≤ B ∧ 50 * ((Finset.Icc 2 B).filter (fun b => (N / 3 ^ b) % 3 = 1 ∧ b % 5 = 3)).card ≤ B ∧ 50 * ((Finset.Icc 2 B).filter (fun b => (N / 3 ^ b) % 3 = 1 ∧ b % 5 = 4)).card ≤ B ∧ 12500 * (((Finset.Icc 2 B).filter (fun b => (N / 3 ^ b) % 3 = 1 ∧ b % 5 = 2)).card * ((Finset.Icc 2 B).filter (fun b => (N / 3 ^ b) % 3 = 1 ∧ b % 5 = 2)).card) ≤ 29 * (B * B)) → 10000 * ((Finset.Icc 2 B).filter (fun b => (N / 3 ^ b) % 3 = 1)).card ≤ 1282 * B) ∧ (1282 * B < 10000 * ((Finset.Icc 2 B).filter (fun b => (N / 3 ^ b) % 3 = 1)).card → B < 50 * ((Finset.Icc 2 B).filter (fun b => (N / 3 ^ b) % 3 = 1 ∧ b % 5 = 0)).card ∨ B < 50 * ((Finset.Icc 2 B).filter (fun b => (N / 3 ^ b) % 3 = 1 ∧ b % 5 = 1)).card ∨ B < 50 * ((Finset.Icc 2 B).filter (fun b => (N / 3 ^ b) % 3 = 1 ∧ b % 5 = 3)).card ∨ B < 50 * ((Finset.Icc 2 B).filter (fun b => (N / 3 ^ b) % 3 = 1 ∧ b % 5 = 4)).card ∨ 29 * (B * B) < 12500 * (((Finset.Icc 2 B).filter (fun b => (N / 3 ^ b) % 3 = 1 ∧ b % 5 = 2)).card * ((Finset.Icc 2 B).filter (fun b => (N / 3 ^ b) % 3 = 1 ∧ b % 5 = 2)).card))) := by
  intro B N
  have hcap2 : ∀ a : ℕ, 12500 * (a * a) ≤ 29 * (B * B) → 10000 * a ≤ 482 * B := by
    intro a ha
    by_contra hcon
    push_neg at hcon
    have ha' : (12500 : ℤ) * ((a : ℤ) * a) ≤ 29 * ((B : ℤ) * B) := by exact_mod_cast ha
    have h1' : (482 : ℤ) * B < 10000 * a := by exact_mod_cast hcon
    have hB : (0 : ℤ) ≤ B := by exact_mod_cast Nat.zero_le B
    have hpos : (0 : ℤ) < (10000 * a - 482 * B) * (10000 * a + 482 * B) :=
      mul_pos (by linarith) (by linarith)
    have hexp : (10000 * (a : ℤ) - 482 * B) * (10000 * a + 482 * B)
        = 100000000 * ((a : ℤ) * a) - 232324 * ((B : ℤ) * B) := by ring
    have hsq : (0 : ℤ) ≤ (B : ℤ) * B := mul_self_nonneg _
    linarith
  have hpart : ((Finset.Icc 2 B).filter (fun b => (N / 3 ^ b) % 3 = 1)).card
      = ∑ β ∈ Finset.range 5, ((Finset.Icc 2 B).filter
          (fun b => (N / 3 ^ b) % 3 = 1 ∧ b % 5 = β)).card := by
    have hfiber := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.Icc 2 B).filter (fun b => (N / 3 ^ b) % 3 = 1))
      (t := Finset.range 5) (f := fun b => b % 5)
      (fun b _ => Finset.mem_range.mpr (Nat.mod_lt b (by norm_num)))
    rw [hfiber]
    refine Finset.sum_congr rfl (fun β _ => ?_)
    congr 1
    ext b
    simp only [Finset.mem_filter]
    tauto
  have hsum : ((Finset.Icc 2 B).filter (fun b => (N / 3 ^ b) % 3 = 1)).card
      = ((Finset.Icc 2 B).filter (fun b => (N / 3 ^ b) % 3 = 1 ∧ b % 5 = 0)).card
        + ((Finset.Icc 2 B).filter (fun b => (N / 3 ^ b) % 3 = 1 ∧ b % 5 = 1)).card
        + ((Finset.Icc 2 B).filter (fun b => (N / 3 ^ b) % 3 = 1 ∧ b % 5 = 2)).card
        + ((Finset.Icc 2 B).filter (fun b => (N / 3 ^ b) % 3 = 1 ∧ b % 5 = 3)).card
        + ((Finset.Icc 2 B).filter (fun b => (N / 3 ^ b) % 3 = 1 ∧ b % 5 = 4)).card := by
    rw [hpart]
    norm_num [Finset.sum_range_succ]
  have hbudget : (50 * ((Finset.Icc 2 B).filter (fun b => (N / 3 ^ b) % 3 = 1 ∧ b % 5 = 0)).card ≤ B
      ∧ 50 * ((Finset.Icc 2 B).filter (fun b => (N / 3 ^ b) % 3 = 1 ∧ b % 5 = 1)).card ≤ B
      ∧ 50 * ((Finset.Icc 2 B).filter (fun b => (N / 3 ^ b) % 3 = 1 ∧ b % 5 = 3)).card ≤ B
      ∧ 50 * ((Finset.Icc 2 B).filter (fun b => (N / 3 ^ b) % 3 = 1 ∧ b % 5 = 4)).card ≤ B
      ∧ 12500 * (((Finset.Icc 2 B).filter (fun b => (N / 3 ^ b) % 3 = 1 ∧ b % 5 = 2)).card
          * ((Finset.Icc 2 B).filter (fun b => (N / 3 ^ b) % 3 = 1 ∧ b % 5 = 2)).card)
        ≤ 29 * (B * B))
      → 10000 * ((Finset.Icc 2 B).filter (fun b => (N / 3 ^ b) % 3 = 1)).card ≤ 1282 * B := by
    intro h
    obtain ⟨h0, h1, h3, h4, h2⟩ := h
    have hc2 := hcap2 _ h2
    omega
  refine ⟨hsum, ?_, hbudget, ?_⟩
  · intro β _
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro b hb
    simp only [Finset.mem_filter] at hb
    exact ⟨hb.2.2, hb.2.1⟩
  · intro hbig
    by_contra hcon
    push_neg at hcon
    obtain ⟨h0, h1, h3, h4, h2⟩ := hcon
    have := hbudget ⟨h0, h1, h3, h4, h2⟩
    omega
