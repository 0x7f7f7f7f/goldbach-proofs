import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.WindowBase
-- SPDX-License-Identifier: Apache-2.0

/- Fourier bounds on the third dual. A linear character in the missing
corner of a third cube can be removed by one differencing and the
explicit formula for the second dual. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset OGPLongProof.High
open scoped BigOperators Classical

variable {N : ℕ} [NeZero N]

lemma two_expansion (f g : ZMod N → ℂ) :
    (𝔼 x, g x * dual 2 f x) =
      ∑ k, (star (coeff f k) * star (coeff f k) * coeff f k) * coeff g k := by
  simp_rw [dual_two_dft,mul_sum,av_sum]
  exact sum_congr rfl (fun k _ => by
    rw [show coeff g k = 𝔼 x, g x * character k x from rfl, mul_expect]
    exact expect_congr rfl fun x _ => by ring)

lemma cube_fourier (f : ZMod N → ℂ) :
    ‖cube 2 f‖ = ∑ k, ‖coeff f k‖^4 := by
  apply Complex.ofReal_injective
  rw [show 2=1+1 from rfl,cube_norm,cube_dual,two_expansion,Complex.ofReal_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [show 4=2*2 from rfl,pow_mul,Complex.ofReal_pow,square]
  ring

lemma cube_minor {f : ZMod N → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    {δ : ℝ} (hc : ∀ k, ‖coeff f k‖ ≤ δ) : ‖cube 2 f‖ ≤ δ^2 := by
  rw [cube_fourier]
  calc
    _ ≤ ∑ k, ‖coeff f k‖^2 * δ^2 := by
      exact sum_le_sum fun k _ => by rw [show 4=2+2 from rfl,pow_add]; gcongr; exact hc k
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_of_le_one_left (sq_nonneg _) (coeff_parseval hf)

lemma mean_two_dual (f : ZMod N → ℂ) :
    ‖𝔼 x, dual 2 f x‖ = ‖𝔼 x, f x‖^3 := by
  have he (k : ZMod N) : coeff (fun _ => 1) k = if k = 0 then 1 else 0 := by
    by_cases h : k = 0
    · simp [coeff,h,character]
    · simpa [coeff,h] using character_orthogonal h
  have h := two_expansion f (fun _ => 1)
  simp only [he,one_mul,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true] at h
  rw [h]
  have h₀ : coeff f 0 = 𝔼 x, f x := by simp [coeff,character]
  rw [h₀,norm_mul,norm_mul,norm_star]
  ring

lemma mean_cube_one (f : ZMod N → ℂ) : ‖cube 1 f‖ = ‖𝔼 x, f x‖^2 := by
  rw [show 1=0+1 from rfl,cube_real]
  simp only [full,Fintype.expect_const,Complex.norm_of_nonneg (sq_nonneg _)]

lemma dual_delta {f : ZMod N → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    (g : ZMod N → ℂ) (s : ℕ) :
    ‖𝔼 x, g x * dual (s+1) f x‖^2 ≤
      𝔼 y, ‖𝔼 x, delta y g x * dual s (delta y f) x‖ := by
  let X := (univ : Finset (Fin s → ZMod N))
  let c := fun h : Fin s → ZMod N => star (𝔼 y, full s f y h)
  let F := fun x : ZMod N => fun h : Fin s → ZMod N => g x * face s f x h
  have he (x) : g x * dual (s+1) f x = 𝔼 h ∈ X, c h * F x h := by
    rw [dual_step,mul_expect]
    exact expect_congr rfl fun h _ => by unfold F c; ring
  have h₁ : ‖𝔼 x, g x * dual (s+1) f x‖^2 ≤ 𝔼 h ∈ X, ‖𝔼 x, F x h‖^2 := by
    simp_rw [he]
    rw [expect_comm]
    simp_rw [← mul_expect]
    refine cs_weight X _ c (fun h _ => ?_)
    unfold c
    rw [norm_star]
    exact av_one fun _ _ => full_one hf _ _ _
  have h₂ (x y : ZMod N) :
      (𝔼 h ∈ X, F x h * star (F (x+y) h)) = delta y g x * dual s (delta y f) x := by
    rw [dual,mul_expect]
    refine expect_congr rfl (fun h _ => ?_)
    unfold F
    rw [face_delta,star_mul,delta]
    ring
  have h₃ : ((𝔼 h ∈ X, ‖𝔼 x, F x h‖^2 : ℝ):ℂ) =
      𝔼 y, 𝔼 x, delta y g x * dual s (delta y f) x := by
    rw [Complex.ofReal_expect]
    simp_rw [expand_sq]
    rw [expect_comm,expect_comm (univ : Finset (ZMod N)) (univ : Finset (ZMod N))
      (fun y x => delta y g x * dual s (delta y f) x)]
    refine expect_congr rfl (fun x _ => ?_)
    rw [expect_comm]
    symm
    exact Fintype.expect_equiv (Equiv.addLeft x) _ _ (fun y => (h₂ x y).symm)
  refine h₁.trans ?_
  rw [← Complex.norm_of_nonneg (expect_nonneg (fun _ _ => sq_nonneg _)),h₃]
  exact tri .. 

lemma dual_minor {f : ZMod N → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    (k : ZMod N) : ‖coeff (dual 3 f) k‖^2 ≤ ‖cube 2 f‖ := by
  have hh := dual_delta hf (character k) 2
  rw [coeff]
  simp_rw [mul_comm (dual 3 f _)]
  refine hh.trans ?_
  rw [cube_norm_delta (s:=1) le_rfl]
  refine expect_le_expect fun y _ => ?_
  have hc (x) : delta y (character k) x = star (character k y) := by
    rw [delta,character_add,star_mul',← mul_assoc,← square,character_norm]
    simp
  simp only [hc,← mul_expect,norm_mul,norm_star,character_norm,one_mul,mean_two_dual,mean_cube_one]
  rw [pow_succ]
  exact mul_le_of_le_one_right (sq_nonneg _) (av_one fun x _ => delta_one hf y x)

end Conjectures.Goldbach.Maynard11over21.Single
