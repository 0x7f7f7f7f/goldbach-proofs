import Mathlib

theorem Conjectures.LanglandsBridges.V214Part10ResonantOperRecurrence : (by
  classical
  exact
    ∀ d : ℕ, 0 < d →
      ∃ P : MvPolynomial (Fin (d-1)) ℚ, ∀ (R : Type) [CommRing R] [Algebra ℚ R] (u : ℕ → R),
        let sol := fun a : ℕ → R => a 0 = 1 ∧ ∀ n : ℕ, 0 < n →
          (n : R) * ((n : R) - d) * a n =
            ∑ i ∈ Finset.range n, u i * a (n-1-i)
        let obs := u (d-1) + MvPolynomial.aeval (fun i : Fin (d-1) => u i) P
        ((∃ a, sol a) ↔ obs = 0) ∧
        (obs = 0 → ∀ c : R, ∃! a, sol a ∧ a d = c)) := by
  classical
  intro d hd
  have hcancel : ∀ (R : Type) [CommRing R] [Algebra ℚ R] (n : ℕ), 0 < n → n ≠ d →
      algebraMap ℚ R (((n : ℚ) * ((n : ℚ) - (d : ℚ)))⁻¹) * ((n : R) * ((n : R) - (d : R))) = 1 := by
    intro R _ _ n hn hnd
    have hq : (n : ℚ) * ((n : ℚ) - (d : ℚ)) ≠ 0 := by
      apply mul_ne_zero
      · exact_mod_cast hn.ne'
      · intro h
        apply hnd
        have : (n : ℚ) = (d : ℚ) := sub_eq_zero.mp h
        exact_mod_cast this
    have hmap : algebraMap ℚ R ((n : ℚ) * ((n : ℚ) - (d : ℚ))) = (n : R) * ((n : R) - (d : R)) := by
      simp [map_mul, map_sub]
    rw [← hmap, ← map_mul, inv_mul_cancel₀ hq, map_one]
  let Xof : ℕ → MvPolynomial (Fin (d - 1)) ℚ := fun i =>
    if hi : i < d - 1 then MvPolynomial.X ⟨i, hi⟩ else 0
  let A : ℕ → MvPolynomial (Fin (d - 1)) ℚ :=
    WellFounded.fix (r := (· < ·)) Nat.lt_wfRel.wf fun n rec =>
      if h0 : n = 0 then 1
      else if hlt : n < d then
        MvPolynomial.C (((n : ℚ) * ((n : ℚ) - (d : ℚ)))⁻¹) *
          ∑ i ∈ (Finset.range n).attach, Xof i.1 * rec (n - 1 - i.1) (by
            have := Finset.mem_range.mp i.2; omega)
      else 0
  have hA0 : A 0 = 1 := by
    show WellFounded.fix _ _ 0 = 1
    rw [WellFounded.fix_eq]
    simp
  have hA_step : ∀ n : ℕ, 0 < n → n < d →
      A n = MvPolynomial.C (((n : ℚ) * ((n : ℚ) - (d : ℚ)))⁻¹) *
        ∑ i ∈ Finset.range n, Xof i * A (n - 1 - i) := by
    intro n hn hlt
    show WellFounded.fix _ _ n = _
    rw [WellFounded.fix_eq]
    simp only [hn.ne', ↓reduceDIte, hlt]
    congr 1
    simpa [A] using (Finset.sum_attach (Finset.range n) (fun i => Xof i * A (n - 1 - i)))
  let P : MvPolynomial (Fin (d - 1)) ℚ :=
    ∑ i ∈ Finset.range (d - 1), Xof i * A (d - 1 - i)
  refine ⟨P, ?_⟩
  intro R _ _ u sol obs
  let φ : Fin (d - 1) → R := fun i => u i
  have hXof_eval : ∀ i : ℕ, i < d - 1 → MvPolynomial.aeval φ (Xof i) = u i := by
    intro i hi
    simp [Xof, hi, φ, MvPolynomial.aeval_X]
  have hP_eval : MvPolynomial.aeval φ P =
      ∑ i ∈ Finset.range (d - 1), u i * MvPolynomial.aeval φ (A (d - 1 - i)) := by
    dsimp [P]
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [map_mul, hXof_eval i (Finset.mem_range.mp hi)]
  have hmatch : ∀ a : ℕ → R, sol a → ∀ n : ℕ, n < d →
      a n = MvPolynomial.aeval φ (A n) := by
    intro a ha n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hlt
      by_cases h0 : n = 0
      · subst h0
        rw [ha.1, hA0, map_one]
      · have hn : 0 < n := Nat.pos_of_ne_zero h0
        have heq := ha.2 n hn
        have hmul := congrArg (fun x =>
          algebraMap ℚ R (((n : ℚ) * ((n : ℚ) - (d : ℚ)))⁻¹) * x) heq
        rw [← mul_assoc, hcancel R n hn hlt.ne, one_mul] at hmul
        rw [hmul, hA_step n hn hlt, map_mul, MvPolynomial.aeval_C, map_sum]
        congr 1
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hi_lt : i < n := Finset.mem_range.mp hi
        rw [map_mul, hXof_eval i (by omega), ih (n - 1 - i) (by omega) (by omega)]
  have hobs_eq : ∀ a : ℕ → R, sol a →
      ∑ i ∈ Finset.range d, u i * a (d - 1 - i) = obs := by
    intro a ha
    have hd_range : Finset.range d = Finset.range ((d - 1) + 1) := by
      rw [Nat.sub_add_cancel hd]
    rw [hd_range, Finset.sum_range_succ]
    have hlast : u (d - 1) * a (d - 1 - (d - 1)) = u (d - 1) := by
      rw [Nat.sub_self, ha.1, mul_one]
    rw [hlast]
    have hsum : ∑ i ∈ Finset.range (d - 1), u i * a (d - 1 - i) =
        MvPolynomial.aeval φ P := by
      rw [hP_eval]
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hi_lt : i < d - 1 := Finset.mem_range.mp hi
      rw [hmatch a ha (d - 1 - i) (by omega)]
    rw [hsum, add_comm]
  have hbuild : obs = 0 → ∀ c : R, ∃! a, sol a ∧ a d = c := by
    intro hobs c
    let a : ℕ → R :=
      WellFounded.fix (r := (· < ·)) Nat.lt_wfRel.wf fun n rec =>
        if h0 : n = 0 then 1
        else if hnd : n = d then c
        else algebraMap ℚ R (((n : ℚ) * ((n : ℚ) - (d : ℚ)))⁻¹) *
          ∑ i ∈ (Finset.range n).attach, u i.1 * rec (n - 1 - i.1) (by
            have := Finset.mem_range.mp i.2; omega)
    have ha0 : a 0 = 1 := by
      show WellFounded.fix _ _ 0 = 1
      rw [WellFounded.fix_eq]
      simp
    have had : a d = c := by
      dsimp only [a]
      rw [WellFounded.fix_eq]
      simp [hd.ne']
    have ha_step : ∀ n : ℕ, 0 < n → n ≠ d →
        a n = algebraMap ℚ R (((n : ℚ) * ((n : ℚ) - (d : ℚ)))⁻¹) *
          ∑ i ∈ Finset.range n, u i * a (n - 1 - i) := by
      intro n hn hnd
      show WellFounded.fix _ _ n = _
      rw [WellFounded.fix_eq]
      simp only [hn.ne', ↓reduceDIte, hnd]
      congr 1
      simpa [a] using (Finset.sum_attach (Finset.range n) (fun i => u i * a (n - 1 - i)))
    have ha_lt : ∀ n : ℕ, n < d → a n = MvPolynomial.aeval φ (A n) := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro hlt
        by_cases h0 : n = 0
        · subst h0
          rw [ha0, hA0, map_one]
        · have hn : 0 < n := Nat.pos_of_ne_zero h0
          rw [ha_step n hn hlt.ne, hA_step n hn hlt, map_mul, MvPolynomial.aeval_C, map_sum]
          congr 1
          refine Finset.sum_congr rfl ?_
          intro i hi
          have hi_lt : i < n := Finset.mem_range.mp hi
          rw [map_mul, hXof_eval i (by omega), ih (n - 1 - i) (by omega) (by omega)]
    have ha_sol : sol a := by
      refine ⟨ha0, ?_⟩
      intro n hn
      by_cases hnd : n = d
      · rw [hnd, sub_self, mul_zero, zero_mul]
        have hd_range : Finset.range d = Finset.range ((d - 1) + 1) := by
          rw [Nat.sub_add_cancel hd]
        rw [hd_range, Finset.sum_range_succ]
        have hlast : u (d - 1) * a (d - 1 - (d - 1)) = u (d - 1) := by
          rw [Nat.sub_self, ha0, mul_one]
        rw [hlast]
        have hsum : ∑ i ∈ Finset.range (d - 1), u i * a (d - 1 - i) =
            MvPolynomial.aeval φ P := by
          rw [hP_eval]
          refine Finset.sum_congr rfl ?_
          intro i hi
          have hi_lt : i < d - 1 := Finset.mem_range.mp hi
          rw [ha_lt (d - 1 - i) (by omega)]
        rw [hsum, add_comm]
        exact hobs.symm
      · rw [ha_step n hn hnd, ← mul_assoc, mul_comm ((n : R) * ((n : R) - (d : R))),
          hcancel R n hn hnd, one_mul]
    refine ⟨a, ⟨ha_sol, had⟩, ?_⟩
    rintro b ⟨hb_sol, hbd⟩
    funext n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases h0 : n = 0
      · subst h0
        rw [hb_sol.1, ha0]
      · by_cases hnd : n = d
        · rw [hnd, hbd, had]
        · have hn : 0 < n := Nat.pos_of_ne_zero h0
          have h1 := hb_sol.2 n hn
          have h2 := ha_sol.2 n hn
          have hrhs : ∑ i ∈ Finset.range n, u i * b (n - 1 - i) =
              ∑ i ∈ Finset.range n, u i * a (n - 1 - i) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            have hi_lt : i < n := Finset.mem_range.mp hi
            rw [ih (n - 1 - i) (by omega)]
          have heq : (n : R) * ((n : R) - (d : R)) * b n =
              (n : R) * ((n : R) - (d : R)) * a n := by
            rw [h1, h2, hrhs]
          have hmul := congrArg (fun x =>
            algebraMap ℚ R (((n : ℚ) * ((n : ℚ) - (d : ℚ)))⁻¹) * x) heq
          rw [← mul_assoc, hcancel R n hn hnd, one_mul,
            ← mul_assoc, hcancel R n hn hnd, one_mul] at hmul
          exact hmul
  refine ⟨⟨?_, ?_⟩, hbuild⟩
  · rintro ⟨a, ha⟩
    have h1 := ha.2 d hd
    rw [sub_self, mul_zero, zero_mul, hobs_eq a ha] at h1
    exact h1.symm
  · intro hobs
    obtain ⟨a, ha, _⟩ := hbuild hobs 0
    exact ⟨a, ha.1⟩
