import Mathlib

theorem Conjectures.ArxivProblems.CayleyFourSalemMinpolyReciprocalEven : ∀ α : ℂ, ‖α‖ = 1 → α ≠ 1 → α ≠ -1 → Polynomial.reverse (minpoly ℤ α) = minpoly ℤ α ∧ Even (minpoly ℤ α).natDegree := by
  intro α hnorm h1 hm1
  by_cases hint : IsIntegral ℤ α
  · set f := minpoly ℤ α with hf
    have hmonic : f.Monic := minpoly.monic hint
    have hirr : Irreducible f := minpoly.irreducible hint
    have hf0 : f ≠ 0 := hmonic.ne_zero
    have hα : Polynomial.aeval α f = 0 := minpoly.aeval ℤ α
    have hα0 : α ≠ 0 := by
      rintro rfl
      simp at hnorm
    have hinv : α⁻¹ = starRingEnd ℂ α := by
      have hns : Complex.normSq α = 1 := by
        rw [Complex.normSq_eq_norm_sq, hnorm]
        norm_num
      rw [Complex.inv_def, hns]
      simp
    have heval_cast : ∀ z : ℂ, Polynomial.eval₂ (Int.castRingHom ℂ) z f =
        Polynomial.aeval z f := by
      intro z
      simp [Polynomial.aeval_def]
    have hconj_root : Polynomial.aeval α⁻¹ f = 0 := by
      rw [hinv]
      have h1' : Polynomial.aeval (starRingEnd ℂ α) f =
          starRingEnd ℂ (Polynomial.aeval α f) := by
        rw [← heval_cast, ← heval_cast]
        simp only [Polynomial.eval₂_eq_sum_range, map_sum, map_mul, map_pow]
        apply Finset.sum_congr rfl
        intro i _
        simp
      rw [h1', hα]
      simp
    have hrev_root : Polynomial.aeval α (Polynomial.reverse f) = 0 := by
      haveI : Invertible α⁻¹ := invertibleOfNonzero (inv_ne_zero hα0)
      have h := Polynomial.eval₂_reverse_mul_pow (Int.castRingHom ℂ) α⁻¹ f
      rw [invOf_eq_inv, inv_inv] at h
      have h2 : Polynomial.eval₂ (Int.castRingHom ℂ) α (Polynomial.reverse f) *
          (α⁻¹) ^ f.natDegree = 0 := by
        rw [h]
        have h3 : Polynomial.eval₂ (Int.castRingHom ℂ) α⁻¹ f = 0 := by
          rw [heval_cast]
          exact hconj_root
        exact h3
      rcases mul_eq_zero.mp h2 with h0 | h0
      · have h3 : Polynomial.eval₂ (Int.castRingHom ℂ) α (Polynomial.reverse f) =
            Polynomial.aeval α (Polynomial.reverse f) := by
          simp [Polynomial.aeval_def]
        rw [h3] at h0
        exact h0
      · exact absurd h0 (pow_ne_zero _ (inv_ne_zero hα0))
    have hdvd : f ∣ Polynomial.reverse f :=
      minpoly.isIntegrallyClosed_dvd hint hrev_root
    obtain ⟨g, hg⟩ := hdvd
    have hrev_ne : Polynomial.reverse f ≠ 0 := by
      intro h0
      have h2 := congrArg (fun p : Polynomial ℤ => p.coeff 0) h0
      simp [Polynomial.coeff_reverse, hmonic.leadingCoeff] at h2
    have hg0 : g ≠ 0 := by
      rintro rfl
      simp at hg
      exact hf0 hg
    have hdeg_g : g.natDegree = 0 := by
      have h2 : (Polynomial.reverse f).natDegree =
          f.natDegree + g.natDegree := by
        rw [hg, Polynomial.natDegree_mul hf0 hg0]
      have h3 := Polynomial.reverse_natDegree_le f
      omega
    obtain ⟨c, hc⟩ : ∃ c : ℤ, g = Polynomial.C c :=
      ⟨g.coeff 0, Polynomial.eq_C_of_natDegree_eq_zero hdeg_g⟩
    rw [hc] at hg
    have hcoeff0 : f.coeff 0 * c = 1 := by
      have h2 := congrArg (fun p : Polynomial ℤ => p.coeff 0) hg
      simp [Polynomial.coeff_reverse, hmonic.leadingCoeff] at h2
      exact h2.symm
    have hcoeffd : f.coeff 0 = c := by
      have h2 := congrArg (fun p : Polynomial ℤ => p.coeff f.natDegree) hg
      simp [Polynomial.coeff_reverse, hmonic.leadingCoeff] at h2
      exact h2
    have hc2 : c * c = 1 := by
      rw [← hcoeff0, hcoeffd]
    have hcpm : c = 1 ∨ c = -1 := by
      have h2 : (c - 1) * (c + 1) = 0 := by
        have h3 : (c - 1) * (c + 1) = c * c - 1 := by ring
        rw [h3, hc2]
        norm_num
      rcases mul_eq_zero.mp h2 with h3 | h3
      · left
        omega
      · right
        omega
    have hnot1 : Polynomial.aeval (1 : ℂ) f ≠ 0 := by
      intro hroot
      have heval : f.eval 1 = 0 := by
        have h2 : Polynomial.aeval (1 : ℂ) f = ((f.eval (1 : ℤ) : ℤ) : ℂ) := by
          simp [Polynomial.aeval_def, Polynomial.eval₂_at_one]
        rw [h2] at hroot
        exact_mod_cast hroot
      obtain ⟨g1, hg1⟩ := (Polynomial.dvd_iff_isRoot).mpr heval
      rcases hirr.isUnit_or_isUnit hg1 with hu | hu
      · have h2 := Polynomial.natDegree_eq_zero_of_isUnit hu
        rw [Polynomial.natDegree_X_sub_C] at h2
        norm_num at h2
      · obtain ⟨u, huu, hug⟩ := Polynomial.isUnit_iff.mp hu
        have h2 : α - 1 = 0 ∨ u = 0 := by
          have h3 := hα
          rw [hg1, ← hug] at h3
          simp at h3
          exact h3
        rcases h2 with h3 | h3
        · exact h1 (sub_eq_zero.mp h3)
        · exact huu.ne_zero h3
    have hnotm1 : Polynomial.aeval (-1 : ℂ) f ≠ 0 := by
      intro hroot
      have heval : f.eval (-1) = 0 := by
        have h2 : Polynomial.aeval (-1 : ℂ) f = ((f.eval (-1 : ℤ) : ℤ) : ℂ) := by
          simp [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range,
            Polynomial.eval_eq_sum_range, map_sum]
        rw [h2] at hroot
        exact_mod_cast hroot
      obtain ⟨g1, hg1⟩ := (Polynomial.dvd_iff_isRoot).mpr heval
      rcases hirr.isUnit_or_isUnit hg1 with hu | hu
      · have h2 := Polynomial.natDegree_eq_zero_of_isUnit hu
        simp [Polynomial.natDegree_X_sub_C] at h2
      · obtain ⟨u, huu, hug⟩ := Polynomial.isUnit_iff.mp hu
        have h2 : α + 1 = 0 ∨ u = 0 := by
          have h3 := hα
          rw [hg1, ← hug] at h3
          simp at h3
          exact h3
        rcases h2 with h3 | h3
        · apply hm1
          linear_combination h3
        · exact huu.ne_zero h3
    have hc1 : c = 1 := by
      rcases hcpm with h2 | h2
      · exact h2
      · exfalso
        apply hnot1
        have hrev1 : Polynomial.aeval (1 : ℂ) (Polynomial.reverse f) =
            Polynomial.aeval (1 : ℂ) f := by
          haveI : Invertible (1 : ℂ) := invertibleOne
          have h3 := Polynomial.eval₂_reverse_mul_pow (Int.castRingHom ℂ) (1 : ℂ) f
          simp only [invOf_one, one_pow, mul_one] at h3
          have h4 : Polynomial.eval₂ (Int.castRingHom ℂ) (1 : ℂ)
              (Polynomial.reverse f) =
              Polynomial.aeval (1 : ℂ) (Polynomial.reverse f) := by
            simp [Polynomial.aeval_def]
          have h5 : Polynomial.eval₂ (Int.castRingHom ℂ) (1 : ℂ) f =
              Polynomial.aeval (1 : ℂ) f := by
            simp [Polynomial.aeval_def]
          rw [h4, h5] at h3
          exact h3
        have h3 := congrArg (Polynomial.aeval (1 : ℂ)) hg
        rw [h2] at h3
        simp [hrev1] at h3
        linear_combination h3 / 2
    have hrev_eq : Polynomial.reverse f = f := by
      rw [hg, hc1]
      simp
    refine ⟨hrev_eq, ?_⟩
    by_contra hodd
    have hodd' : Odd f.natDegree := Nat.not_even_iff_odd.mp hodd
    apply hnotm1
    haveI : Invertible (-1 : ℂ) := invertibleOfNonzero (by norm_num)
    have h3 := Polynomial.eval₂_reverse_mul_pow (Int.castRingHom ℂ) (-1 : ℂ) f
    rw [invOf_eq_inv] at h3
    simp only [inv_neg, inv_one] at h3
    have h4 : Polynomial.eval₂ (Int.castRingHom ℂ) (-1 : ℂ)
        (Polynomial.reverse f) =
        Polynomial.aeval (-1 : ℂ) (Polynomial.reverse f) := by
      simp [Polynomial.aeval_def]
    have h5 : Polynomial.eval₂ (Int.castRingHom ℂ) (-1 : ℂ) f =
        Polynomial.aeval (-1 : ℂ) f := by
      simp [Polynomial.aeval_def]
    rw [h4, h5, hrev_eq, hodd'.neg_one_pow] at h3
    linear_combination -h3 / 2
  · rw [minpoly.eq_zero hint]
    simp
