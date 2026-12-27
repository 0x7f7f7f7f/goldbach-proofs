import Mathlib
open scoped Classical
open Filter

theorem Conjectures.Bsd.TrailingCoeffNormalFormApi : ∀ (L : ℂ → ℂ) (r : ℕ), Meromorphic L → meromorphicOrderAt L 1 = r → meromorphicTrailingCoeffAt L 1 ≠ 0 ∧ Filter.Tendsto (fun z => L z / (z - 1) ^ r) (nhdsWithin 1 {1}ᶜ) (nhds (meromorphicTrailingCoeffAt L 1)) ∧ ∃ g : ℂ → ℂ, AnalyticAt ℂ g 1 ∧ g 1 = meromorphicTrailingCoeffAt L 1 ∧ ∀ᶠ z in nhdsWithin 1 {1}ᶜ, L z = (z - 1) ^ r * g z := by
  intro L r hL hr
  have hAt : MeromorphicAt L 1 := hL 1
  have hrZ : meromorphicOrderAt L 1 = ((r : ℤ) : WithTop ℤ) := by
    rw [hr]
    simp
  obtain ⟨g, hg, hg0, hEq⟩ := (meromorphicOrderAt_eq_int_iff (n := (r : ℤ)) hAt).mp hrZ
  have hEq' : ∀ᶠ z in nhdsWithin 1 {1}ᶜ, L z = (z - 1) ^ r * g z := by
    filter_upwards [hEq] with z hz
    rw [hz]
    simp [zpow_natCast, smul_eq_mul]
  have htrail : meromorphicTrailingCoeffAt L 1 = g 1 := by
    rw [hg.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE (n := r) hg0]
    filter_upwards [hEq'] with z hz
    rw [hz]
    simp [smul_eq_mul]
  have htend : Filter.Tendsto (fun z => L z / (z - 1) ^ r) (nhdsWithin 1 {1}ᶜ)
      (nhds (meromorphicTrailingCoeffAt L 1)) := by
    refine hAt.tendsto_nhds_meromorphicTrailingCoeffAt.congr fun z => ?_
    simp only [hr, WithTop.untop₀_natCast, Pi.smul_apply', Pi.inv_apply, Pi.pow_apply, zpow_neg,
      zpow_natCast, smul_eq_mul, div_eq_inv_mul]
  exact ⟨by rw [htrail]; exact hg0, htend, g, hg, htrail.symm, hEq'⟩
