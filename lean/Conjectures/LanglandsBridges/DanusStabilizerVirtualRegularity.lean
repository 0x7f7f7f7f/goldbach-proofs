import Mathlib

theorem Conjectures.LanglandsBridges.DanusStabilizerVirtualRegularity : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharZero k] (n : ℕ) (ζ : k)
      (m : Fin n → ℤ), 0 < n → IsPrimitiveRoot ζ n →
      let t := fun r : ℕ => ∑ i, (m i : k) * ζ^(r*i.val)
      (∀ r, 0 < r → r < n → t r = 0) → t 0 ≠ 0 →
      (∃ c : ℤ, c ≠ 0 ∧ ∀ i, m i = c) ∧
        ∀ d : ℕ, ((∀ i, m i ≠ 0 → ζ^(d*i.val) = 1) ↔ (n ∣ d))) := by
  intro k _ _ n ζ m hn hζ t ht ht0
  have hzn : ζ^n = 1 := hζ.pow_eq_one
  have key : ∀ j : Fin n, (n:k) * (m j : k) = t 0 := by
    intro j
    have hjn := j.isLt
    have h1 : ∑ r ∈ Finset.range n, ζ^(r*(n - j.val)) * t r = t 0 := by
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hn)]
      · rw [zero_mul, pow_zero, one_mul]
      · intro r hr hr0
        rw [ht r (Nat.pos_of_ne_zero hr0) (Finset.mem_range.mp hr), mul_zero]
    rw [← h1]
    have h2 : ∀ r, ζ^(r*(n - j.val)) * t r = ∑ i, (m i : k) * (ζ^(i.val + (n - j.val)))^r := by
      intro r
      simp only [t]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← pow_mul, add_mul, pow_add, mul_comm i.val r, mul_comm (n - j.val) r]
      ring
    rw [Finset.sum_congr rfl fun r _ => h2 r, Finset.sum_comm]
    rw [Finset.sum_eq_single j]
    · rw [← Finset.mul_sum]
      have h3 : ζ^(j.val + (n - j.val)) = 1 := by rw [Nat.add_sub_cancel' hjn.le, hzn]
      rw [h3]
      simp [mul_comm]
    · intro i _ hij
      rw [← Finset.mul_sum]
      have h3 : ζ^(i.val + (n - j.val)) ≠ 1 := by
        intro h4
        have h5 := hζ.dvd_of_pow_eq_one _ h4
        have h6 := i.isLt
        have h7 : i.val ≠ j.val := fun h => hij (Fin.ext h)
        have h8 : i.val + (n - j.val) = n := by
          obtain ⟨q, hq⟩ := h5
          have : q < 2 := by
            by_contra hc
            have := Nat.mul_le_mul_left n (not_lt.mp hc)
            omega
          interval_cases q
          · omega
          · omega
        omega
      have h4 := geom_sum_mul (ζ^(i.val + (n - j.val))) n
      rw [← pow_mul, mul_comm _ n, pow_mul, hzn, one_pow, sub_self] at h4
      rw [(mul_eq_zero.mp h4).resolve_right (sub_ne_zero.mpr h3), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ j) h
  have hnk : (n:k) ≠ 0 := by exact_mod_cast hn.ne'
  have hconst : ∀ i, m i = m ⟨0, hn⟩ := by
    intro i
    have h1 := (key i).trans (key ⟨0, hn⟩).symm
    exact Int.cast_injective (mul_left_cancel₀ hnk h1)
  have hc0 : m ⟨0, hn⟩ ≠ 0 := by
    intro h
    apply ht0
    rw [← key ⟨0, hn⟩, h, Int.cast_zero, mul_zero]
  refine ⟨⟨m ⟨0, hn⟩, hc0, hconst⟩, fun d => ⟨fun h => ?_, fun h i _ => ?_⟩⟩
  · by_cases hn1 : n = 1
    · rw [hn1]
      exact one_dvd d
    · have h1 : (1:ℕ) < n := by omega
      have h2 := h ⟨1, h1⟩ (by rw [hconst]; exact hc0)
      have h3 : ζ^(d*1) = 1 := h2
      rw [mul_one] at h3
      exact hζ.dvd_of_pow_eq_one d h3
  · obtain ⟨e, rfl⟩ := h
    rw [mul_assoc, pow_mul, hzn, one_pow]
