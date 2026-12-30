import Mathlib

theorem Conjectures.LanglandsBridges.V219Part6ConnectionDiscFreeness : (by
  classical
  exact
    ∀ (M : Type) [AddCommGroup M] [Module (PowerSeries ℂ) M]
      [Module.Finite (PowerSeries ℂ) M] (D : M →+ M),
      (∀ v : M, D ((PowerSeries.X : PowerSeries ℂ) • v) = (PowerSeries.X : PowerSeries ℂ) • D v + v) →
      Module.Free (PowerSeries ℂ) M) := by
  intro M _ _ _ D h
  let x : PowerSeries ℂ := PowerSeries.X
  have deriv (w : M) (n : ℕ) :
      D (x ^ (n+1) • w) = x ^ (n+1) • D w + (n+1) • (x ^ n • w) := by
    induction n with
    | zero => simpa using h w
    | succ n ih =>
      rw [pow_succ' x (n+1), mul_smul, h, ih, smul_add, smul_comm x (n+1),
        mul_smul, ← mul_smul x (x ^ n), ← pow_succ', add_assoc, succ_nsmul _ (n+1)]
  have hk (v : M) (hv : x • v = 0) : v = 0 := by
    have div (n : ℕ) : ∃ w : M, x ^ n • w = v := by
      induction n with
      | zero => exact ⟨v, by simp⟩
      | succ n ih =>
        obtain ⟨w, hw⟩ := ih
        have hx : x ^ (n+1) • w = 0 := by rw [pow_succ', mul_smul, hw, hv]
        have e := deriv w n
        rw [hx, map_zero, hw, ← Nat.cast_smul_eq_nsmul (PowerSeries ℂ)] at e
        have hu : IsUnit (↑(n+1 : ℕ) : PowerSeries ℂ) := by
          rw [PowerSeries.isUnit_iff_constantCoeff, map_natCast]
          exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
        obtain ⟨u, hu⟩ := hu
        refine ⟨(↑(u⁻¹) : PowerSeries ℂ) • (-D w), ?_⟩
        rw [smul_comm, smul_neg, ← eq_neg_of_add_eq_zero_right e.symm,
          ← hu, ← mul_smul, Units.inv_mul, one_smul]
    let I : Ideal (PowerSeries ℂ) := Ideal.span {x}
    have hI : I ≠ ⊤ := fun ht => PowerSeries.irreducible_X.not_isUnit
      (Ideal.span_singleton_eq_top.mp ht)
    apply (Submodule.mem_bot (R := PowerSeries ℂ)).mp
    rw [← I.iInf_pow_smul_eq_bot_of_isLocalRing hI]
    rw [Submodule.mem_iInf]
    intro n
    obtain ⟨w, hw⟩ := div n
    rw [← hw]
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_singleton x)) n)
      (Submodule.mem_top)
  have hp (n : ℕ) (v : M) (hv : x ^ n • v = 0) : v = 0 := by
    induction n with
    | zero => simpa using hv
    | succ n ih => rw [pow_succ', mul_smul] at hv; exact ih (hk _ hv)
  have : Module.IsTorsionFree (PowerSeries ℂ) M := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro a v hav
    by_cases ha : a = 0
    · exact Or.inl ha
    right
    apply (PowerSeries.isUnit_divided_by_X_pow_order ha).smul_eq_zero.mp
    apply hp a.order.toNat
    rw [← mul_smul, show x = PowerSeries.X from rfl, PowerSeries.X_pow_order_mul_divXPowOrder, hav]
  exact Module.free_of_finite_type_torsion_free'
