import Mathlib

theorem Conjectures.Liuxiv.BinomialRootSubstitution : (∀ (K : Type) [Field K] [CharZero K] (n : ℕ), 0 < n →
  ∀ f : PowerSeries K, PowerSeries.constantCoeff f = 0 →
  ∀ g : PowerSeries K,
    (PowerSeries.constantCoeff g = 1 ∧ g ^ n = 1 + f) ↔
      g = PowerSeries.subst f (PowerSeries.binomialSeries K (1 / (n : ℚ)))) := by
  classical
  intro K _ _ n hn f hf g
  let B := PowerSeries.binomialSeries K (1/(n:ℚ))
  let y : PowerSeries K := PowerSeries.subst f B
  have ha : PowerSeries.HasSubst f :=
    PowerSeries.HasSubst.of_constantCoeff_zero (a:=f) hf
  have hB : ∀ m : ℕ, B ^ m = PowerSeries.binomialSeries K ((m:ℚ) * (1/(n:ℚ))) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, PowerSeries.binomialSeries_add]
  have h1 : PowerSeries.constantCoeff y = 1 := by
    have h := PowerSeries.constantCoeff_subst_of_constantCoeff_zero (a:=f) hf B
    dsimp only [B] at h
    rw [PowerSeries.binomialSeries_constantCoeff, map_one] at h
    exact h
  have hy : y ^ n = 1 + f := by
    have hn' : (n:ℚ) ≠ 0 := by positivity
    have h := PowerSeries.binomialSeries_nat (A:=K) (R:=ℚ) 1
    rw [Nat.cast_one, pow_one] at h
    have he : PowerSeries.subst f (1 : PowerSeries K) = (1 : PowerSeries K) := by
      simpa using PowerSeries.subst_C (a:=f) (1:K)
    unfold y
    rw [← PowerSeries.subst_pow ha, hB, mul_one_div_cancel hn', h,
        PowerSeries.subst_add ha, he, PowerSeries.subst_X ha]
  change _ ↔ g = y
  constructor
  · rintro ⟨hg, hgn⟩
    have h := geom_sum₂_mul g y n
    rw [hgn, hy, sub_self] at h
    apply sub_eq_zero.mp
    refine (mul_eq_zero.mp h).resolve_left ?_
    intro he
    have hu := congrArg (PowerSeries.constantCoeff (R:=K)) he
    simp [map_sum, hg, h1, hn.ne'] at hu
  · rintro rfl
    exact ⟨h1,hy⟩
