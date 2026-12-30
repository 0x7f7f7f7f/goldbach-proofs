import Mathlib

theorem Conjectures.Goldbach.WheelTwoShiftPeriodTotient : (by
  classical
  exact ∀ W N : ℕ,
    let U := fun W n : ℕ => (Finset.range W).filter
      (fun a => Nat.Coprime a W ∧ Nat.Coprime (n + W - a) W)
    (U W (N + W) = U W N ∧ (U W N).card ≤ Nat.totient W)) := by
  intro W N U
  have hcop : ∀ x : ℕ, Nat.Coprime (x + W) W ↔ Nat.Coprime x W := by
    intro x
    constructor
    · intro h
      apply Nat.coprime_of_dvd
      intro p hp hpx hpW
      have h1 : Nat.Coprime p (x + W) := h.symm.coprime_dvd_left hpW
      exact (hp.coprime_iff_not_dvd.mp h1) (dvd_add hpx hpW)
    · intro h
      apply Nat.coprime_of_dvd
      intro p hp hpxW hpW
      have h1 : Nat.Coprime p x := h.symm.coprime_dvd_left hpW
      have h2 : p ∣ x := by
        have h3 := Nat.dvd_sub hpxW hpW
        have he : x + W - W = x := by omega
        rwa [he] at h3
      exact (hp.coprime_iff_not_dvd.mp h1) h2
  constructor
  · ext a
    constructor
    · intro h
      obtain ⟨ha, h1, h2⟩ := Finset.mem_filter.mp h
      have haW : a < W := Finset.mem_range.mp ha
      apply Finset.mem_filter.mpr
      refine ⟨ha, h1, ?_⟩
      have he : N + W + W - a = (N + W - a) + W := by omega
      rw [he] at h2
      exact (hcop _).mp h2
    · intro h
      obtain ⟨ha, h1, h2⟩ := Finset.mem_filter.mp h
      have haW : a < W := Finset.mem_range.mp ha
      apply Finset.mem_filter.mpr
      refine ⟨ha, h1, ?_⟩
      have he : N + W + W - a = (N + W - a) + W := by omega
      rw [he]
      exact (hcop _).mpr h2
  · have hsub : U W N ⊆ (Finset.range W).filter (fun a => Nat.Coprime a W) := by
      intro a ha
      obtain ⟨haW, h1, -⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨haW, h1⟩
    calc (U W N).card
        ≤ ((Finset.range W).filter (fun a => Nat.Coprime a W)).card :=
          Finset.card_le_card hsub
      _ = Nat.totient W := by
          rw [Nat.totient_eq_card_coprime]
          congr 1
          ext a
          simp only [Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨ha, h1⟩
            exact ⟨ha, h1.symm⟩
          · rintro ⟨ha, h1⟩
            exact ⟨ha, h1.symm⟩
