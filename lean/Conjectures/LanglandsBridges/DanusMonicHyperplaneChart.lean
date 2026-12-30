import Mathlib

open Polynomial in
theorem Conjectures.LanglandsBridges.DanusMonicHyperplaneChart : (by
  classical
  exact
    ∀ (R : Type) [CommRing R] (b c : R) (f : Polynomial R),
      ∃! u : R × R,
        (Polynomial.X^2 + Polynomial.C b * Polynomial.X + Polynomial.C c) ∣
          f - (Polynomial.C u.1 + Polynomial.C u.2 * Polynomial.X)) := by
  intro R _ b c f
  cases subsingleton_or_nontrivial R with
  | inl h =>
    refine ⟨(0,0), ?_, fun _ _ => Subsingleton.elim _ _⟩
    exact ⟨0, Subsingleton.elim _ _⟩
  | inr h =>
    let q : R[X] := X^2 + C b * X + C c
    have linear (a d : R) : (C a + C d * X).natDegree < 2 := by
      apply lt_of_le_of_lt (natDegree_add_le _ _)
      exact max_lt (by simp) ((natDegree_C_mul_le _ _).trans_lt (by simp))
    have low : (C b * X + C c).natDegree < (X^2 : R[X]).natDegree := by
      rw [add_comm, natDegree_X_pow]
      exact linear c b
    have mon : q.Monic := by
      unfold q
      rw [add_assoc]
      apply monic_X_pow_add
      simpa only [degree_X_pow] using degree_lt_degree low
    have deg : q.natDegree = 2 := by
      unfold q
      rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt low, natDegree_X_pow]
    let r := f %ₘ q
    have bound : r.natDegree < 2 := by
      rw [← deg]
      apply natDegree_modByMonic_lt f mon
      intro e
      simp [e] at deg
    have rep : C (r.coeff 0) + C (r.coeff 1) * X = r := by
      ext n
      match n with
      | 0 => simp
      | 1 => simp
      | n+2 =>
        rw [coeff_add, coeff_C, coeff_C_mul_X, coeff_eq_zero_of_natDegree_lt
          (show r.natDegree < n+2 by omega)]
        simp
    have dvd : q ∣ f - r := dvd_sub_comm.mp (dvd_modByMonic_sub f q)
    refine ⟨(r.coeff 0, r.coeff 1), ?_, ?_⟩
    · change q ∣ f - (C (r.coeff 0) + C (r.coeff 1) * X)
      rwa [rep]
    · rintro ⟨a,d⟩ hd
      let t := C a + C d * X
      change q ∣ f - t at hd
      have div : q ∣ t - r := by
        simpa only [sub_sub_sub_cancel_left] using dvd_sub dvd hd
      have eq : t = r := by
        apply sub_eq_zero.mp
        by_contra ne
        have le := mon.natDegree_le_of_dvd ne div
        rw [deg] at le
        exact (not_lt_of_ge le) ((natDegree_sub_le t r).trans_lt (max_lt (linear a d) bound))
      apply Prod.ext
      · simpa [t] using congrArg (fun p : R[X] => p.coeff 0) eq
      · simpa [t] using congrArg (fun p : R[X] => p.coeff 1) eq
