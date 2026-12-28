import Mathlib
import Conjectures.ArxivProblems.CayleyFourMinpolySequenceFunctionalConstruction
import Conjectures.ArxivProblems.CayleyFourPeriodicAdditiveZmodStepColoringCriterion

set_option maxHeartbeats 400000 in
theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSixTwentyFiveLiftColoring : (∀ α : ℂ, IsIntegral ℤ α → ∀ U V : ℤ, ∀ q : Polynomial ℤ, minpoly ℤ α = (Polynomial.X ^ 2 - Polynomial.X + 1) * q + Polynomial.C V * Polynomial.X + Polynomial.C U → 25 ∣ U → 25 ∣ V → ∃ c : Algebra.adjoin ℤ ({α} : Set ℂ) → Fin 4, ∀ x y : Algebra.adjoin ℤ ({α} : Set ℂ), (∃ n : ℕ, (y : ℂ) - x = α ^ n ∨ (y : ℂ) - x = -(α ^ n)) → c x ≠ c y) := by
  -- Adapted from Conjectures.ArxivProblems.CayleyFourSalemPhiThreePrimeColoring.
  intro α hα U V q hf hu hv
  have key : ∀ m : ℕ, ∀ s : ℕ → ZMod m, (∀ j : ℕ, s (j + 2) - s (j + 1) + s j = 0) →
      (∀ j : ℕ, (U : ZMod m) * s j + (V : ZMod m) * s (j + 1) = 0) →
      ∃ ψ : Algebra.adjoin ℤ ({α} : Set ℂ) →+ ZMod m,
        ∀ n : ℕ, ψ ((⟨α, Algebra.self_mem_adjoin_singleton ℤ α⟩ :
          Algebra.adjoin ℤ ({α} : Set ℂ)) ^ n) = s n := by
    intro m s hs3 hrem
    apply Conjectures.ArxivProblems.CayleyFourMinpolySequenceFunctionalConstruction α hα m s
    let T : (ℕ → ZMod m) →ₗ[ℤ] (ℕ → ZMod m) :=
      { toFun := fun t j => t (j + 1)
        map_add' := fun t u => rfl
        map_smul' := fun a t => rfl }
    have hTpow : ∀ (n : ℕ) (t : ℕ → ZMod m) (j : ℕ), ((T ^ n) t) j = t (j + n) := by
      intro n
      induction n with
      | zero => intro t j; simp
      | succ n ih =>
        intro t j
        rw [pow_succ', Module.End.mul_apply]
        show ((T ^ n) t) (j + 1) = t (j + (n + 1))
        rw [ih]
        show t (j + 1 + n) = t (j + (n + 1))
        congr 1
        omega
    have hkill : Polynomial.aeval T ((Polynomial.X : Polynomial ℤ) ^ 2 - Polynomial.X + 1) s = 0 := by
      funext j
      have h1 : (Polynomial.aeval T ((Polynomial.X : Polynomial ℤ) ^ 2 - Polynomial.X + 1) s) j =
          s (j + 2) - s (j + 1) + s j := by
        simp only [map_sub, LinearMap.sub_apply, Pi.sub_apply, map_add, map_pow, Polynomial.aeval_X, map_one, LinearMap.add_apply,
          Module.End.one_apply, Pi.add_apply, pow_one]
        rw [hTpow 2 s j, show T s j = s (j + 1) from rfl]
      rw [h1]
      exact hs3 j
    have hrem0 : Polynomial.aeval T (Polynomial.C V * Polynomial.X + Polynomial.C U) s = 0 := by
      funext j
      have h1 : (Polynomial.aeval T (Polynomial.C V * Polynomial.X + Polynomial.C U) s) j =
          (V : ZMod m) * s (j + 1) + (U : ZMod m) * s j := by
        simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
          Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, LinearMap.add_apply,
          LinearMap.smul_apply, Module.End.mul_apply, Module.End.one_apply,
          Module.End.intCast_apply, Pi.add_apply, Pi.mul_apply, Pi.intCast_apply,
          Pi.smul_apply,
          zsmul_eq_mul]
        rw [show T s j = s (j + 1) from rfl]
      rw [h1, add_comm]
      exact hrem j
    have hprod : Polynomial.aeval T (((Polynomial.X : Polynomial ℤ) ^ 2 - Polynomial.X + 1) * q) s = 0 := by
      have hcomm : Polynomial.aeval T (((Polynomial.X : Polynomial ℤ) ^ 2 - Polynomial.X + 1) * q) s =
          Polynomial.aeval T q (Polynomial.aeval T ((Polynomial.X : Polynomial ℤ) ^ 2 - Polynomial.X + 1) s) := by
        rw [mul_comm, map_mul, Module.End.mul_apply]
      rw [hcomm, hkill, map_zero]
    have hfs : Polynomial.aeval T (minpoly ℤ α) s = 0 := by
      rw [hf, show (Polynomial.X ^ 2 - Polynomial.X + 1) * q + Polynomial.C V * Polynomial.X +
            Polynomial.C U = ((Polynomial.X ^ 2 - Polynomial.X + 1) * q) +
            (Polynomial.C V * Polynomial.X + Polynomial.C U) from by ring,
        map_add, LinearMap.add_apply, hprod, hrem0, add_zero]
    intro j
    have hj := congrFun hfs j
    rw [Polynomial.aeval_eq_sum_range] at hj
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply,
      Pi.zero_apply] at hj
    rw [← hj]
    apply Finset.sum_congr rfl
    intro i _
    rw [hTpow i s j, zsmul_eq_mul, add_comm j i]
  have hUV : (U : ZMod 25) = 0 ∧ (V : ZMod 25) = 0 :=
    ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd U 25).mpr hu, (ZMod.intCast_zmod_eq_zero_iff_dvd V 25).mpr hv⟩
  let s : ℕ → ZMod 25 := fun n => if n % 6 = 0 then 1 else if n % 6 = 1 then 2 else if n % 6 = 2 then 1 else if n % 6 = 3 then -1 else if n % 6 = 4 then -2 else -1
  obtain ⟨ψ,hψ⟩ := key 25 s (by
    intro j
    have hj := Nat.mod_lt j (by decide : 0 < 6)
    unfold s
    rw [show (j+1) % 6 = (j % 6 + 1) % 6 by omega, show (j+2) % 6 = (j % 6 + 2) % 6 by omega]
    generalize j % 6 = r at *
    interval_cases r <;> norm_num <;> ring) (by intro j; simp [hUV.1,hUV.2])
  let ℓ : ℕ := 25
  have hℓ3 : 3 ≤ ℓ := by decide
  have hℓ5 : ℓ ≠ 5 := by decide
  haveI : NeZero ℓ := ⟨by decide⟩
  set col : ZMod ℓ → Fin 4 :=
    fun t => ⟨if t.val = ℓ - 1 then 3 else if ℓ % 3 = 2 ∧ ℓ - 4 ≤ t.val then ℓ - 1 - t.val
      else t.val % 3, by
      split
      · norm_num
      · split
        · omega
        · omega⟩ with hcoldef
  have hcolval : ∀ t : ZMod ℓ,
      (col t).val = if t.val = ℓ - 1 then 3 else if ℓ % 3 = 2 ∧ ℓ - 4 ≤ t.val then
        ℓ - 1 - t.val else t.val % 3 := by
    intro t
    simp only [hcoldef]
  have hstepval : ∀ v w : ℕ, v < ℓ → w < ℓ →
      (w = v + 1 ∨ w = v + 2 ∨ v + 1 = w + ℓ ∨ v + 2 = w + ℓ) →
      (if v = ℓ - 1 then 3 else if ℓ % 3 = 2 ∧ ℓ - 4 ≤ v then ℓ - 1 - v else v % 3) ≠
      (if w = ℓ - 1 then 3 else if ℓ % 3 = 2 ∧ ℓ - 4 ≤ w then ℓ - 1 - w else w % 3) := by
    intro v w hv hw hrel heq
    repeat' split at heq
    all_goals omega
  have hvalcast : ∀ t : ZMod ℓ, ((t.val : ℕ) : ZMod ℓ) = t := by
    intro t
    simp
  have hplus : ∀ t : ZMod ℓ, ∀ d : ℕ, d = 1 ∨ d = 2 →
      col (t + (d : ZMod ℓ)) ≠ col t := by
    intro t d hd heq
    have hv := congrArg Fin.val heq
    rw [hcolval, hcolval] at hv
    have hlt : t.val < ℓ := ZMod.val_lt t
    have hcast : t + (d : ZMod ℓ) = ((t.val + d : ℕ) : ZMod ℓ) := by
      nth_rewrite 1 [← hvalcast t]
      push_cast
      ring
    have hvaleq : (t + (d : ZMod ℓ)).val = (t.val + d) % ℓ := by
      rw [hcast, ZMod.val_natCast]
    have hlt2 : (t + (d : ZMod ℓ)).val < ℓ := ZMod.val_lt _
    have hrel : (t + (d : ZMod ℓ)).val = t.val + 1 ∨
        (t + (d : ZMod ℓ)).val = t.val + 2 ∨
        t.val + 1 = (t + (d : ZMod ℓ)).val + ℓ ∨
        t.val + 2 = (t + (d : ZMod ℓ)).val + ℓ := by
      rw [hvaleq]
      by_cases hlt3 : t.val + d < ℓ
      · rw [Nat.mod_eq_of_lt hlt3]
        rcases hd with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · have hd2 : d ≤ 2 := by
          rcases hd with rfl | rfl <;> omega
        have hmod : (t.val + d) % ℓ = t.val + d - ℓ := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        rcases hd with rfl | rfl <;> omega
    exact hstepval _ _ hlt hlt2 hrel hv.symm
  have hplus1 : ∀ t : ZMod ℓ, col (t + 1) ≠ col t := by
    intro t
    have h := hplus t 1 (Or.inl rfl)
    simpa using h
  have hplus2 : ∀ t : ZMod ℓ, col (t + 2) ≠ col t := by
    intro t
    have h := hplus t 2 (Or.inr rfl)
    simpa using h
  have hminus1 : ∀ t : ZMod ℓ, col (t - 1) ≠ col t := by
    intro t heq
    have h := hplus1 (t - 1)
    rw [show t - 1 + 1 = t by ring] at h
    exact h heq.symm
  have hminus2 : ∀ t : ZMod ℓ, col (t - 2) ≠ col t := by
    intro t heq
    have h := hplus2 (t - 2)
    rw [show t - 2 + 2 = t by ring] at h
    exact h heq.symm
  refine Conjectures.ArxivProblems.CayleyFourPeriodicAdditiveZmodStepColoringCriterion α
    ⟨ℓ, ψ, col, 6, by norm_num, ?_, ?_⟩
  · intro n
    rw [hψ, hψ]
    simp [s]
  · intro t i hi
    rw [hψ]
    interval_cases i <;> norm_num [s, ← sub_eq_add_neg] <;> first | exact ⟨hplus1 t,hminus1 t⟩ | exact ⟨hplus2 t,hminus2 t⟩ | exact ⟨hminus1 t,hplus1 t⟩ | exact ⟨hminus2 t,hplus2 t⟩
