import Mathlib

theorem Conjectures.LanglandsBridges.DanusCrossingSimpleChartRing : (∀ (k K : Type) [Field k] [Field K] [Algebra k K] (A : Subalgebra k K) (t w d : K),
    t ∈ A → w ∈ A → w⁻¹ ∈ A → d ∈ A → t ≠ 0 → d ≠ 0 → d + t*w^2 ≠ 0 → w ≠ 0 →
    Algebra.adjoin k ((A : Set K) ∪ {t^2*w/d, t^2*w/(d+t*w^2)}) =
      Algebra.adjoin k ((A : Set K) ∪ {t^2/d, t^2/(d+t*w^2), t^5/(d*(d+t*w^2))})) := by
  intro k K _ _ _ A t w d ht hw hwi _ _ _ _ hw0
  let e := d + t*w^2
  let L := Algebra.adjoin k ((A : Set K) ∪ {t^2*w/d, t^2*w/e})
  let R := Algebra.adjoin k ((A : Set K) ∪ {t^2/d, t^2/e, t^5/(d*e)})
  change L = R
  have l : A ≤ L := fun _ hx => Algebra.subset_adjoin (Or.inl hx)
  have r : A ≤ R := fun _ hx => Algebra.subset_adjoin (Or.inl hx)
  have he (z : K) : t^2*w/z = t^2/z*w := by ring
  have get (z : K) (h : t^2*w/z ∈ L) : t^2/z ∈ L := by
    rw [he] at h
    simpa only [mul_assoc, mul_inv_cancel₀ hw0, mul_one] using L.mul_mem h (l hwi)
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro x (hx | hx)
    · exact r hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · rw [he]
      exact R.mul_mem (Algebra.subset_adjoin (Or.inr (by simp))) (r hw)
    · rw [he]
      exact R.mul_mem (Algebra.subset_adjoin (Or.inr (by simp))) (r hw)
  · have h₁ := get d (Algebra.subset_adjoin (Or.inr (by simp)))
    have h₂ := get e (Algebra.subset_adjoin (Or.inr (by simp)))
    apply Algebra.adjoin_le
    rintro x (hx | hx)
    · exact l hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact h₁
    · exact h₂
    · rw [show t^5/(d*e) = t^2/d * (t^2/e) * t by rw [div_mul_div_comm, div_mul_eq_mul_div]; ring]
      exact L.mul_mem (L.mul_mem h₁ h₂) (l ht)
