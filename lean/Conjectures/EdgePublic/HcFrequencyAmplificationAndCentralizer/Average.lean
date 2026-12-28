import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace Ampl

theorem average {K V:Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
    [AddCommGroup V] [Module ℂ V] (η:MeasureTheory.Measure K) [η.IsHaarMeasure] [MeasureTheory.IsProbabilityMeasure η]
    (h:K→V) (hl:IsLocallyConstant h) (c:K→ℂ) (hc:IsLocallyConstant c) :
    ∃ v:V, ∀ W:V →ₗ[ℂ] ℂ, W v = ∫ k:K, c k * W (h k) ∂η := by
  let S := hl.range_finite.toFinset
  let f (v : V) := c * ((fun u : V => if u = v then (1 : ℂ) else 0) ∘ h)
  refine ⟨∑ v ∈ S, (∫ k, f v k ∂η) • v, fun W => ?_⟩
  have hi (v : V) (_ : v ∈ S) : MeasureTheory.Integrable (fun k => f v k * W v) η := by
    have hv : IsLocallyConstant (f v) := hc.mul (hl.comp _)
    exact (hv.continuous.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, ← MeasureTheory.integral_mul_const]
  rw [← MeasureTheory.integral_finsetSum S hi]
  congr 1
  funext k
  rw [sum_eq_single_of_mem (h k) (show h k ∈ S by simp [S])]
  · simp [f]
  · intro v _ hv
    simp [f, Ne.symm hv]

theorem orth {K:Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
    (η:MeasureTheory.Measure K) [η.IsHaarMeasure] [MeasureTheory.IsProbabilityMeasure η]
    (χ ψ:K→*ℂˣ) (hu:∀ k,‖(χ k:ℂ)‖=1) (w:ℂ) :
    (∫ k:K, star (χ k:ℂ) * ((ψ k:ℂ) * w) ∂η) = if ψ=χ then w else 0 := by
  have unit (k : K) : star (χ k : ℂ) * (χ k : ℂ) = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hu]
    simp
  split
  · subst ψ
    simp only [← mul_assoc, unit, one_mul]
    simp
  · rename_i hne
    let F (k : K) := star (χ k : ℂ) * ((ψ k : ℂ) * w)
    change (∫ k, F k ∂η) = 0
    by_contra hn
    apply hne
    ext g
    have hg : star (χ g : ℂ) * (ψ g : ℂ) = 1 := by
      apply (mul_eq_right₀ hn).mp
      rw [← MeasureTheory.integral_const_mul]
      refine Eq.trans ?_ (MeasureTheory.integral_mul_left_eq_self F g)
      congr 1
      funext k
      simp only [F, map_mul, Units.val_mul, star_mul]
      ring
    exact mul_left_cancel₀ (left_ne_zero_of_mul (unit g ▸ one_ne_zero)) (hg.trans (unit g).symm)

end Ampl
