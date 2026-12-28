import Mathlib
import Conjectures.ArxivProblems.CayleyFourMinpolySequenceFunctionalConstruction
import Conjectures.ArxivProblems.CayleyFourPeriodicAdditiveZmodStepColoringCriterion

set_option maxHeartbeats 400000 in
theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSixPrimeColoring : (∀ α : ℂ, IsIntegral ℤ α → Polynomial.reverse (minpoly ℤ α) = minpoly ℤ α → Even (minpoly ℤ α).natDegree → ∀ U V : ℤ, ∀ q : Polynomial ℤ, minpoly ℤ α = (Polynomial.X ^ 2 - Polynomial.X + 1) * q + Polynomial.C V * Polynomial.X + Polynomial.C U → ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ℓ ≠ 5 → (ℓ : ℤ) ∣ U ^ 2 + U * V + V ^ 2 → ∃ c : Algebra.adjoin ℤ ({α} : Set ℂ) → Fin 4, ∀ x y : Algebra.adjoin ℤ ({α} : Set ℂ), (∃ n : ℕ, (y : ℂ) - x = α ^ n ∨ (y : ℂ) - x = -(α ^ n)) → c x ≠ c y) := by
  -- Adapted from Conjectures.ArxivProblems.CayleyFourSalemPhiThreePrimeColoring.
  intro α hα hrev hdeg U V q hf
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
  intro ℓ hℓprime hℓ2 hℓ5 hdiv
  have hℓ3 : 3 ≤ ℓ := by
    have h2 := hℓprime.two_le
    omega
  haveI : Fact ℓ.Prime := ⟨hℓprime⟩
  haveI : NeZero ℓ := ⟨by omega⟩
  let W : ℤ := -V
  have hd : (ℓ : ℤ) ∣ U ^ 2 - U * W + W ^ 2 := by
    convert hdiv using 1 <;> unfold W <;> ring
  obtain ⟨m, hm⟩ := hdeg
  have hdeg2 : (minpoly ℤ α).natDegree = 2 * m := by omega
  set E : ℂ → ℂ := fun z => Polynomial.eval₂ (Int.castRingHom ℂ) (-z) (minpoly ℤ α) with hE
  have hrevE : ∀ z : ℂ, z ≠ 0 → E z⁻¹ * z ^ (minpoly ℤ α).natDegree = E z := by
    intro z hz
    haveI : Invertible (-z) := invertibleOfNonzero (neg_ne_zero.mpr hz)
    have h := Polynomial.eval₂_reverse_mul_pow (Int.castRingHom ℂ) (-z) (minpoly ℤ α)
    rw [hrev, invOf_eq_inv] at h
    rw [inv_neg, hdeg2, pow_mul, neg_sq, ← pow_mul, ← hdeg2] at h
    exact h
  have hrem3 : ∀ z : ℂ, z ^ 2 + z + 1 = 0 → E z = (W : ℂ) * z + (U : ℂ) := by
    intro z hz
    have h1 : E z = ((-z) ^ 2 - (-z) + 1) * Polynomial.eval₂ (Int.castRingHom ℂ) (-z) q +
        (V : ℂ) * (-z) + (U : ℂ) := by
      simp only [hE, hf, Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
        Polynomial.eval₂_X, Polynomial.eval₂_one, Polynomial.eval₂_C]
      simp only [show ∀ n : ℤ, (Int.castRingHom ℂ) n = (n : ℂ) from fun n => rfl]
    rw [h1, neg_sq, sub_neg_eq_add, hz]
    simp [W]
  set w : ℂ := -1 / 2 + Complex.I * (Real.sqrt 3 / 2) with hwdef
  have hwre : w.re = -1 / 2 := by simp [hwdef]
  have hwim : w.im = Real.sqrt 3 / 2 := by simp [hwdef]
  have hw2w1 : w ^ 2 + w + 1 = 0 := by
    apply Complex.ext <;> simp [hwdef, pow_two] <;> ring_nf
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hw3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw2w1
  have hwne : w ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp [hwim] at him
  have hwinv : w⁻¹ = w ^ 2 := by
    apply inv_eq_of_mul_eq_one_left
    linear_combination hw3
  have hw2sq : (w ^ 2) ^ 2 + w ^ 2 + 1 = 0 := by
    linear_combination (w ^ 2 - w + 1) * hw2w1
  have hhelp : ∀ p q : ℤ, (p : ℂ) + (q : ℂ) * w = 0 → p = 0 ∧ q = 0 := by
    intro p q hpq
    have him := congrArg Complex.im hpq
    simp [Complex.add_im, Complex.mul_im, hwre, hwim] at him
    have hre := congrArg Complex.re hpq
    simp [Complex.add_re, Complex.mul_re, hwre, hwim, him] at hre
    refine ⟨?_, him⟩
    exact_mod_cast hre
  have hpat : U = 0 ∨ W = 0 ∨ U = W := by
    have h := hrevE w hwne
    rw [hwinv, hdeg2, hrem3 w hw2w1, hrem3 (w ^ 2) hw2sq] at h
    have hmod : (2 * m) % 3 = 0 ∨ (2 * m) % 3 = 1 ∨ (2 * m) % 3 = 2 := by
      have hlt : (2 * m) % 3 < 3 := Nat.mod_lt _ (by norm_num)
      omega
    rcases hmod with hmod | hmod | hmod
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, 2 * m = 3 * k + 0 := ⟨(2 * m) / 3, by omega⟩
      have hpow : w ^ (2 * m) = 1 := by
        rw [hk]
        simp [pow_add, pow_mul, hw3]
      rw [hpow] at h
      have hg : ((-W : ℤ) : ℂ) + ((-2 * W : ℤ) : ℂ) * w = 0 := by
        push_cast
        linear_combination h - (W : ℂ) * hw2w1
      obtain ⟨h1, -⟩ := hhelp _ _ hg
      right
      left
      omega
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, 2 * m = 3 * k + 1 := ⟨(2 * m) / 3, by omega⟩
      have hpow : w ^ (2 * m) = w := by
        rw [hk]
        simp [pow_add, pow_mul, hw3]
      rw [hpow] at h
      have hg : ((W - U : ℤ) : ℂ) + ((U - W : ℤ) : ℂ) * w = 0 := by
        push_cast
        linear_combination h - (W : ℂ) * (w - 1) * hw2w1
      obtain ⟨h1, -⟩ := hhelp _ _ hg
      right
      right
      omega
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, 2 * m = 3 * k + 2 := ⟨(2 * m) / 3, by omega⟩
      have hpow : w ^ (2 * m) = w ^ 2 := by
        rw [hk]
        simp [pow_add, pow_mul, hw3]
      rw [hpow] at h
      have hg : ((-2 * U : ℤ) : ℂ) + ((-U : ℤ) : ℂ) * w = 0 := by
        push_cast
        linear_combination h - ((W : ℂ) * (w ^ 2 - w) + (U : ℂ)) * hw2w1
      obtain ⟨h1, -⟩ := hhelp _ _ hg
      left
      omega
  have hℓprimeZ : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓprime
  have hUVint : (ℓ : ℤ) ∣ U ∧ (ℓ : ℤ) ∣ W := by
    rcases hpat with hU | hW | hUV
    · rw [hU] at hd
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
        sub_zero, zero_add] at hd
      exact ⟨by rw [hU]; exact dvd_zero _, Prime.dvd_of_dvd_pow hℓprimeZ hd⟩
    · rw [hW] at hd
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        sub_zero, add_zero] at hd
      exact ⟨Prime.dvd_of_dvd_pow hℓprimeZ hd, by rw [hW]; exact dvd_zero _⟩
    · have hd2 : (ℓ : ℤ) ∣ U ^ 2 := by
        have heq : U ^ 2 - U * W + W ^ 2 = U ^ 2 := by
          rw [← hUV]
          ring
        rw [heq] at hd
        exact hd
      have hU := Prime.dvd_of_dvd_pow hℓprimeZ hd2
      exact ⟨hU, by rw [← hUV]; exact hU⟩
  have hUV : (U : ZMod ℓ) = 0 ∧ (V : ZMod ℓ) = 0 := by
    constructor
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd U ℓ).mpr hUVint.1
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd V ℓ).mpr (by simpa [W] using hUVint.2)
  let s : ℕ → ZMod ℓ := fun n => if n % 6 = 0 then 1 else if n % 6 = 1 then 2 else if n % 6 = 2 then 1 else if n % 6 = 3 then -1 else if n % 6 = 4 then -2 else -1
  obtain ⟨ψ,hψ⟩ := key ℓ s (by
    intro j
    have hj := Nat.mod_lt j (by decide : 0 < 6)
    unfold s
    rw [show (j+1) % 6 = (j % 6 + 1) % 6 by omega, show (j+2) % 6 = (j % 6 + 2) % 6 by omega]
    generalize j % 6 = r at *
    interval_cases r <;> norm_num <;> ring) (by intro j; simp [hUV.1,hUV.2])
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
