import Mathlib

theorem Conjectures.LanglandsBridges.DanusAlternatingSupportJumps : (by
  classical
  exact
    ∀ (k : Type) [Field k] (q s : ℕ → ℕ) (u : ℕ → PowerSeries k)
      (b : k) (l : ℕ),
      b ≠ 0 → s 0 = 0 →
      (∀ i < l, s (i+1) ≤ 2 * ∑ j ∈ Finset.range (i+1), q j) →
      (∀ i < l, PowerSeries.X ^ s (i+1) ∣
        PowerSeries.X ^ (s i + q i) * (u i + PowerSeries.C b * PowerSeries.X)) →
      (∀ i < l, (u i).order = 1 → s (i+1) ≤ 7) →
      let n := ∑ i ∈ Finset.range l, q i
      s l ≤ n+l+2 ∧ (6 ≤ q 0 → s l ≤ n+l)) := by
  intro k inst q s u b l hbne hs0 hbound hdivs horder7
  have claim : ∀ i : ℕ, i ≤ l →
      s i ≤ (∑ j ∈ Finset.range i, q j) + i + 2 ∧
        (6 ≤ q 0 → s i ≤ (∑ j ∈ Finset.range i, q j) + i) := by
    intro i
    induction i with
    | zero =>
      intro _
      constructor <;> simp [hs0]
    | succ i ih =>
      intro hi
      have hil : i < l := Nat.lt_of_succ_le hi
      obtain ⟨ih1, ih2⟩ := ih (le_of_lt hil)
      set P : ℕ := ∑ j ∈ Finset.range i, q j with hPdef
      have hPsucc : (∑ j ∈ Finset.range (i + 1), q j) = P + q i :=
        Finset.sum_range_succ q i
      have hle2 : s (i + 1) ≤ 2 * (P + q i) := by
        have hh := hbound i hil
        rw [hPsucc] at hh
        exact hh
      by_cases hex : s (i + 1) ≤ s i + q i + 1
      · constructor
        · show s (i + 1) ≤ (∑ j ∈ Finset.range (i + 1), q j) + (i + 1) + 2
          rw [hPsucc]
          omega
        · intro hq0
          show s (i + 1) ≤ (∑ j ∈ Finset.range (i + 1), q j) + (i + 1)
          rw [hPsucc]
          have hh := ih2 hq0
          omega
      · have hex2 : s i + q i + 2 ≤ s (i + 1) := by omega
        have hdiv := hdivs i hil
        obtain ⟨e, he, he2⟩ : ∃ e : ℕ, s (i + 1) = (s i + q i) + e ∧ 2 ≤ e :=
          ⟨s (i + 1) - (s i + q i), by omega, by omega⟩
        rw [he, pow_add] at hdiv
        have hXne : (PowerSeries.X : PowerSeries k) ^ (s i + q i) ≠ 0 :=
          pow_ne_zero _ PowerSeries.X_ne_zero
        have hedvd : (PowerSeries.X : PowerSeries k) ^ e ∣
            u i + PowerSeries.C b * PowerSeries.X :=
          (mul_dvd_mul_iff_left hXne).mp hdiv
        have hX2 : (PowerSeries.X : PowerSeries k) ^ 2 ∣
            u i + PowerSeries.C b * PowerSeries.X :=
          dvd_trans (pow_dvd_pow _ he2) hedvd
        have hcoeff0 : PowerSeries.coeff 0 (u i) = 0 := by
          have hh := (PowerSeries.X_pow_dvd_iff.mp hX2) 0 (by norm_num)
          simpa using hh
        have hcoeff1 : PowerSeries.coeff 1 (u i) + b = 0 := by
          have hh := (PowerSeries.X_pow_dvd_iff.mp hX2) 1 (by norm_num)
          simpa using hh
        have hcoeff1ne : PowerSeries.coeff 1 (u i) ≠ 0 := by
          intro hz
          apply hbne
          linear_combination hcoeff1 - hz
        have horder : (u i).order = 1 := by
          have hle : (u i).order ≤ 1 := by
            have hh := PowerSeries.order_le 1 hcoeff1ne
            simpa using hh
          have hge : 1 ≤ (u i).order := by
            have hh := PowerSeries.nat_le_order (u i) 1 (by
              intro j hj
              have hj0 : j = 0 := by omega
              rw [hj0]
              exact hcoeff0)
            simpa using hh
          exact le_antisymm hle hge
        have h7 : s (i + 1) ≤ 7 := horder7 i hil horder
        have hq0le : q 0 ≤ P + q i := by
          have hh : q 0 ≤ ∑ j ∈ Finset.range (i + 1), q j :=
            Finset.single_le_sum (fun j _ => Nat.zero_le (q j))
              (Finset.mem_range.mpr (Nat.succ_pos i))
          rw [hPsucc] at hh
          exact hh
        constructor
        · show s (i + 1) ≤ (∑ j ∈ Finset.range (i + 1), q j) + (i + 1) + 2
          rw [hPsucc]
          omega
        · intro hq0
          show s (i + 1) ≤ (∑ j ∈ Finset.range (i + 1), q j) + (i + 1)
          rw [hPsucc]
          omega
  obtain ⟨hmain, hstrong⟩ := claim l le_rfl
  exact ⟨hmain, hstrong⟩
