import Conjectures.TriangleLogSaving.Hd04.FactorMass

open Finset Filter Real
noncomputable section
namespace HD04


/-- Primes at the cutoff, thinned only to cap their reciprocal mass. -/
structure Thin (Y d : ℕ) (D : Finset ℕ) : Prop where
  shape : ∀ t ∈ D, d < 2*t ∧ t ≤ d ∧ t.Prime
  lower : 1 / (200000000 * log Y) ≤ mass D
  upper : mass D ≤ 1

variable {Y d : ℕ} {D : Finset ℕ}

theorem Thin.pos (h : Thin Y d D) (hy : 2 ≤ Y) : 0 < mass D :=
  lt_of_lt_of_le (one_div_pos.mpr (mul_pos (by norm_num)
    (Real.log_pos (by exact_mod_cast hy)))) h.lower

theorem Thin.large (h : Thin Y d D) (hy : 2 ≤ Y) (hl : 2*Y^125 ≤ d)
    (t : ℕ) (ht : t ∈ D) : Y^52 < t := by
  have hpow : Y^52 ≤ Y^125 :=
    Nat.pow_le_pow_right (Nat.zero_lt_two.trans_le hy) (by decide)
  have hlt := hl.trans_lt (h.shape t ht).1
  omega

theorem thin_exists (hy : 2 ≤ Y) (hl : 2*Y^125 ≤ d) (hu : d ≤ Y^126)
    (hlog : 1 ≤ log Y) (hs : PrimeSupply Y) : ∃ D, Thin Y d D := by
  let S := win ((d : ℝ)/2)
  have shape : ∀ t ∈ S, d < 2*t ∧ t ≤ d ∧ t.Prime := by
    intro t ht
    obtain ⟨hp,h1,h2⟩ := (mem_win (x := (d : ℝ)/2) (by positivity) t).mp ht
    exact ⟨by exact_mod_cast (show (d:ℝ) < 2*t by linarith),
      by exact_mod_cast (show (t:ℝ) ≤ d by linarith),hp⟩
  have hlow : Y ≤ (d:ℝ)/2 := by
    have hh : 2*Y ≤ d := (Nat.mul_le_mul_left 2 (Nat.le_self_pow (by decide : 125 ≠ 0) Y)).trans hl
    rw [le_div_iff₀ (by norm_num), mul_comm]
    exact_mod_cast hh
  have hup : 2*((d:ℝ)/2) ≤ (Y:ℝ)^2000 := by
    have hbase : (1:ℝ) ≤ Y := by exact_mod_cast (show 1 ≤ Y by omega)
    have hd : (d:ℝ) ≤ (Y:ℝ)^126 := by exact_mod_cast hu
    have hh := hd.trans (pow_le_pow_right₀ hbase (by decide : 126 ≤ 2000))
    have he : 2*((d:ℝ)/2) = d := by ring
    exact he.trans_le hh
  have hh : 0 < log Y := by linarith
  have hmass : 1/(200000000 * log Y) ≤ mass S :=
    (one_div_le_one_div_of_le (by positivity : (0:ℝ) < 10000 * log Y)
      (by linarith)).trans (hs _ hlow hup)
  obtain ⟨D,hD,h1,h2⟩ := mass_cut (by positivity) (by
    rw [div_le_iff₀ (by positivity)];linarith) hmass (fun t ht => (shape t ht).2.2.one_lt)
  exact ⟨D,fun t ht => shape t (hD ht),h1,h2⟩

end HD04
