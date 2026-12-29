import Conjectures.TriangleLogSaving.Hd04.DCTheta

open Finset Filter Real

noncomputable section

namespace HD04.DC

theorem mass_nn (D : Finset ℕ) : 0 ≤ mass D :=
  sum_nonneg fun _ _ => by positivity

private theorem reciprocal {D : Finset ℕ} {r c : ℕ} (hr : 0 < r)
    (h : ∀ p ∈ D, r ≤ c*p) :
    mass D * (r:ℝ) ≤ (D.card:ℝ)*c := by
  rw [mass, sum_mul, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun p hp => ?_
  have h0 := h p hp
  have h1 : 0 < p := by by_contra! ht; rw [Nat.eq_zero_of_le_zero ht,mul_zero] at h0; omega
  rw [inv_mul_le_iff₀ (Nat.cast_pos.mpr h1),mul_comm]
  exact_mod_cast h0

theorem thin_mass :
    ∀ᶠ Y : ℕ in atTop, ∀ d : ℕ, ∀ D : Finset ℕ, 2*Y^125 ≤ d →
      Thin Y d D → mass D * log Y ≤ 8 := by
  filter_upwards [thin_card,eventually_ge_atTop (2:ℕ)] with Y hc hy
  intro d D hd hD
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hd
  have hlog : 0 < log Y := log_pos (by exact_mod_cast hy)
  have h1 := (le_div_iff₀ hlog).mp (hc d D hd hD)
  have h2 := reciprocal hd0 (D := D) (c := 2) (fun p hp => (hD.shape p hp).1.le)
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hd0 : 0 < (d:ℝ))
  push_cast at h2
  linarith [mul_le_mul_of_nonneg_right h2 hlog.le]

def band_primes (R : ℕ) : Finset ℕ := (Icc R (4*R)).filter Nat.Prime

theorem band_mass :
    ∀ᶠ R : ℕ in atTop, mass (band_primes R) * log R ≤ 16 := by
  filter_upwards [card_control,eventually_ge_atTop (2:ℕ)] with R hc hr
  have hd (p : ℕ) (hp : p ∈ band_primes R) : p.Prime ∧ R ≤ p ∧ p ≤ 4*R :=
    ⟨(mem_filter.mp hp).2, mem_Icc.mp (mem_filter.mp hp).1⟩
  have hlog : 0 < log R := log_pos (by exact_mod_cast hr)
  have hr0 : 0 < R := by omega
  have h1 := (le_div_iff₀ hlog).mp (hc (4*R) (by omega) _ hd)
  have h2 := reciprocal hr0 (D := band_primes R) (c := 1) (fun p hp => by
    simpa only [one_mul] using (hd p hp).2.1)
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hr0 : 0 < (R:ℝ))
  push_cast at h1 h2
  linarith [mul_le_mul_of_nonneg_right h2 hlog.le]

theorem band_small (c : ℝ) (hc : 0 < c) :
    ∀ᶠ R : ℕ in atTop, mass (band_primes R) ≤ c := by
  filter_upwards [band_mass,eventually_ge_atTop (2:ℕ),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (16/c))] with R hu hr hl
  have hlog : 0 < log R := log_pos (by exact_mod_cast hr)
  change 16/c ≤ log R at hl
  apply le_of_mul_le_mul_right _ hlog
  exact hu.trans (by rw [mul_comm]; exact (div_le_iff₀ hc).mp hl)

end HD04.DC
