import Conjectures.TriangleLogSaving.Ek04.Bands

open Real Finset
noncomputable section
namespace EK04

variable {U R Y Z d P j k i : ℕ} {σ : ℤ} {D : Finset (ℕ × ℕ)}

theorem narrow_mass (a : Params U R Y Z d P) (l : Levels j k) (h : Marked R Y σ D)
    (hi : i ∈ beginSet Y d j D) :
    1 / (10000*(U:ℝ)^999) ≤ mass (narrow Y R i) := by
  obtain ⟨_,_,h₀,h₁⟩ := begin_bounds a.sc l h hi
  have hi' := (a.sc.ypow _).trans_le h₀
  apply a.narrow
  · apply (le_div_iff₀ (by positivity : (0:ℝ) < i)).mpr
    have he : Y^400*i ≤ Y^2000 := by
      refine (Nat.mul_le_mul_left _ (powUp h₁ a.sc.hy (by decide : 623 ≤ 1600))).trans_eq ?_
      rw [← pow_add]
    exact_mod_cast he
  · apply (div_le_iff₀ (by positivity : (0:ℝ) < i)).mpr
    have he : Y^2000 ≤ Y^1600*i := by
      refine le_trans ?_ (Nat.mul_le_mul_left _ h₀)
      rw [← pow_add]
    exact_mod_cast he

private lemma volume_algebra (u : ℝ) (hu : 10^20 ≤ u) :
    3200 * (1/u^99) ≤ u^1901 * (1/(10000*u^1000)) * smallC *
      (1/(10000*u^999)) := by
  have h : 0 < u := by linarith only [hu]
  rw [smallC]
  field_simp
  ring_nf
  nlinarith only [hu]

theorem roster_mass (a : Params U R Y Z d P) (l : Levels j k) (h : Marked R Y σ D)
    (hm : (U:ℝ)^1901 ≤ ∑ v ∈ D, (v.1:ℝ)⁻¹) :
    3200 * (1/(U:ℝ)^99) ≤ mass (roster R Y d j D) := by
  have hk (i : ℕ) (hi : i ∈ beginSet Y d j D) : 0 < i :=
    (a.sc.ypow _).trans_le (begin_bounds a.sc l h hi).2.2.1
  have he (i : ℕ) (hi : i ∈ beginSet Y d j D) (p : ℕ) (hp : p ∈ narrow Y R i) :
      p.Prime ∧ i < p := by
    obtain ⟨h₁,h₂⟩ := band_narrow a l h hi hp
    exact ⟨(mem_band.mp h₁).1,h₂⟩
  unfold roster
  rw [mass_appendPrimes _ _ hk he]
  refine (volume_algebra U (by exact_mod_cast a.huge)).trans ?_
  refine (mul_le_mul_of_nonneg_right (begin_mass a l h hm) (by positivity :
    0 ≤ 1/(10000*(U:ℝ)^999))).trans ?_
  rw [mass,sum_mul]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (narrow_mass a l h hi) (by positivity)

end EK04
