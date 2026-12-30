import Mathlib

theorem Conjectures.Goldbach.PacketWheelModelPeriodMean : (by
  classical
  exact ∀ k m : ℕ,
    let model := fun k : ℕ => if Nat.Coprime k 30 then (30 : ℝ) / 8 else 0
    (model (k + 30) = model k ∧
      (∑ j ∈ Finset.range 30, model j) = 30 ∧
      (∑ j ∈ Finset.range (30 * m), model j) = 30 * m)) := by
  intro k m model
  have hcop : ∀ k : ℕ, Nat.Coprime (k + 30) 30 ↔ Nat.Coprime k 30 := by
    intro k
    constructor
    · intro h
      apply Nat.coprime_of_dvd
      intro p hp hpk hp30
      have h1 : Nat.Coprime p (k + 30) := h.symm.coprime_dvd_left hp30
      exact (hp.coprime_iff_not_dvd.mp h1) (dvd_add hpk hp30)
    · intro h
      apply Nat.coprime_of_dvd
      intro p hp hpk hp30
      have h1 : Nat.Coprime p k := h.symm.coprime_dvd_left hp30
      have h2 : p ∣ k := by
        have h3 := Nat.dvd_sub hpk hp30
        rwa [show k + 30 - 30 = k by omega] at h3
      exact (hp.coprime_iff_not_dvd.mp h1) h2
  have hper : ∀ k : ℕ, model (k + 30) = model k := by
    intro k
    show (if Nat.Coprime (k + 30) 30 then (30 : ℝ) / 8 else 0) =
      if Nat.Coprime k 30 then (30 : ℝ) / 8 else 0
    by_cases h : Nat.Coprime k 30
    · rw [if_pos ((hcop k).mpr h), if_pos h]
    · rw [if_neg (fun hh => h ((hcop k).mp hh)), if_neg h]
  have hblock : (∑ j ∈ Finset.range 30, model j) = 30 := by
    show (∑ j ∈ Finset.range 30, if Nat.Coprime j 30 then (30 : ℝ) / 8 else 0) = 30
    norm_num [Finset.sum_range_succ, Nat.Coprime]
  have hper_mul : ∀ t j : ℕ, model (j + 30 * t) = model j := by
    intro t
    induction t with
    | zero => intro j; simp
    | succ t ih =>
        intro j
        have h1 : j + 30 * (t + 1) = (j + 30 * t) + 30 := by ring
        rw [h1, hper, ih]
  have hblocks : ∀ t : ℕ, (∑ j ∈ Finset.range (30 * t), model j) = 30 * t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
        have h1 : 30 * (t + 1) = 30 * t + 30 := by ring
        rw [h1, Finset.sum_range_add, ih]
        have h2 : (∑ j ∈ Finset.range 30, model (30 * t + j)) =
            ∑ j ∈ Finset.range 30, model j := by
          apply Finset.sum_congr rfl
          intro j _
          have h3 : 30 * t + j = j + 30 * t := by ring
          rw [h3, hper_mul]
        rw [h2, hblock]
        push_cast
        ring
  exact ⟨hper k, hblock, hblocks m⟩
