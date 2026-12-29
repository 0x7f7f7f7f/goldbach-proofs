import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.Common

noncomputable section
open scoped Classical
namespace EMF

variable {K σ : Type} [Field K]

-- Lift a simple square root in one variable before substituting the varying part.
private theorem sqrt_series {a : K} (ha : a ≠ 0) (h2 : (2 : K) ≠ 0) :
    ∃ y : PowerSeries K, y ^ 2 = PowerSeries.C (a ^ 2) + PowerSeries.X := by
  let I : Ideal (PowerSeries K) := Ideal.span {PowerSeries.X}
  let f : Polynomial (PowerSeries K) :=
    Polynomial.X ^ 2 - Polynomial.C (PowerSeries.C (a ^ 2) + PowerSeries.X)
  have hm : f.Monic := Polynomial.monic_X_pow_sub_C _ (by decide)
  have hr : f.eval (PowerSeries.C a) ∈ I := by
    have hX : PowerSeries.X ∈ I := Ideal.subset_span (Set.mem_singleton _)
    simpa [f, map_pow] using I.neg_mem hX
  have hu : IsUnit (f.derivative.eval (PowerSeries.C a)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    unfold f
    rw [map_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C, sub_zero]
    simpa [map_ofNat, one_add_one_eq_two] using mul_ne_zero h2 ha
  obtain ⟨y, hy, _⟩ := HenselianRing.is_henselian (I := I) f hm (PowerSeries.C a) hr
    (hu.map (Ideal.Quotient.mk I))
  exact ⟨y, by simpa [Polynomial.IsRoot.def, f, sub_eq_zero] using hy⟩

theorem unit_sqrt [IsAlgClosed K] [CharP K 3] {x : MvPowerSeries σ K} (hx : IsUnit x) :
    ∃ y, y ^ 2 = x := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (MvPowerSeries.constantCoeff x)
    (by decide : 0 < 2)
  have hn : a ≠ 0 := by
    intro h
    exact (MvPowerSeries.isUnit_iff_constantCoeff.mp hx).ne_zero (by simp [← ha, h])
  have h2 : (2 : K) ≠ 0 := by
    simpa using CharP.cast_ne_zero_of_ne_of_prime K Nat.prime_two (by decide : 3 ≠ 2)
  obtain ⟨y, hy⟩ := sqrt_series hn h2
  let z := x - MvPowerSeries.C (MvPowerSeries.constantCoeff x)
  have hz : PowerSeries.HasSubst z :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by simp [z])
  refine ⟨PowerSeries.subst z y, ?_⟩
  rw [← PowerSeries.subst_pow hz, hy, ha, PowerSeries.subst_add hz,
    PowerSeries.subst_C, PowerSeries.subst_X hz]
  exact add_sub_cancel _ _

end EMF
