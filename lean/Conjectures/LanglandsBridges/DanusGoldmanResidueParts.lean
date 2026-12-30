import Mathlib

set_option maxHeartbeats 400000 in
theorem Conjectures.LanglandsBridges.DanusGoldmanResidueParts : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharZero k] (F G : LaurentSeries k) (n : ℕ),
      let D := LaurentSeries.hasseDeriv k
      ((D n F) * G).coeff (-1) = (-1 : k)^n * (F * D n G).coeff (-1) ∧
        ∀ (m : ℕ) (a : k), (∑ i ∈ Finset.range (m+1), a^i • D i F).coeff (-1) =
          F.coeff (-1)) := by
  classical
  intro k _ _ F G n
  dsimp only
  constructor
  · have term (i j : ℤ) (h : i + j = -1) :
        (LaurentSeries.hasseDeriv k n F).coeff i * G.coeff j =
        (-1 : k)^n * (F.coeff (i + n) * (LaurentSeries.hasseDeriv k n G).coeff (j - n)) := by
      have hc : Ring.choose (i + n) n = (-1 : ℤ)^n * Ring.choose j n := by
        rw [show i + (n : ℤ) = -(j - n + 1) by omega, Ring.choose_neg,
          show j - (n : ℤ) + 1 + n - 1 = j by omega, Units.smul_def,
          Int.coe_negOnePow_natCast, smul_eq_mul]
      rw [LaurentSeries.hasseDeriv_coeff, LaurentSeries.hasseDeriv_coeff, sub_add_cancel,
        hc, zsmul_eq_mul, zsmul_eq_mul]
      push_cast
      ring
    rw [HahnSeries.coeff_mul, HahnSeries.coeff_mul, Finset.mul_sum]
    refine Finset.sum_bij' (fun x _ => (x.1 + n, x.2 - n))
      (fun x _ => (x.1 - n, x.2 + n)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨i,j⟩ h
      simp only [Finset.mem_antidiagonal, HahnSeries.mem_support] at h ⊢
      have u := mul_ne_zero h.1 h.2.1
      rw [term i j h.2.2] at u
      obtain ⟨v,w⟩ := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp u).2
      exact ⟨v,w,by omega⟩
    · rintro ⟨i,j⟩ h
      simp only [Finset.mem_antidiagonal, HahnSeries.mem_support] at h ⊢
      have t := term (i - n) (j + n) (by omega)
      rw [sub_add_cancel, add_sub_cancel_right] at t
      have u := mul_ne_zero (pow_ne_zero n (neg_ne_zero.mpr (one_ne_zero : (1 : k) ≠ 0)))
        (mul_ne_zero h.1 h.2.1)
      rw [← t] at u
      obtain ⟨v,w⟩ := mul_ne_zero_iff.mp u
      exact ⟨v,w,by omega⟩
    · rintro ⟨i,j⟩ _
      simp
    · rintro ⟨i,j⟩ _
      simp
    · intro x hx
      exact term _ _ (Finset.mem_antidiagonal.mp hx).2.2
  · intro m a
    rw [HahnSeries.coeff_sum, Finset.sum_eq_single 0]
    · simp
    · intro i hi hne
      cases i with
      | zero => contradiction
      | succ r =>
        rw [HahnSeries.coeff_smul, LaurentSeries.hasseDeriv_coeff,
          show (-1 : ℤ) + (↑(r+1) : ℤ) = (r : ℤ) by omega, Ring.choose_natCast,
          Nat.choose_eq_zero_of_lt (Nat.lt_succ_self r)]
        simp
    · simp

