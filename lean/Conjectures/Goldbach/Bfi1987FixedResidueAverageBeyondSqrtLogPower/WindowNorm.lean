import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.WindowLines
import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.PlaneNorm
import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.PlaneArc
-- SPDX-License-Identifier: Apache-2.0

/- Relate the dual test to the Gowers norm in the finite plane bound,
then complete a short progression at logarithmic cost. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset OGPLongProof.High Sampling.Cubes
open scoped BigOperators Classical

lemma moment_eq_cube {G : Type} [AddCommGroup G] [Fintype G] (s : ℕ) (f : G → ℂ) :
    gowersMoment s f = cube s f := by
  induction s generalizing f with
  | zero => simp [gowersMoment,cube,full]
  | succ s ih =>
    rw [gowersMoment,cube_delta]
    exact expect_congr rfl fun y _ => ih _

lemma norm_eq_cube {G : Type} [AddCommGroup G] [Fintype G] (s : ℕ) (f : G → ℂ) :
    gowersNorm (s+1) f ^ (2^(s+1)) = ‖cube (s+1) f‖ := by
  rw [gowersNorm_pow,← moment_eq_cube,norm_gowersMoment]

variable {N : ℕ} [NeZero N]

lemma dual_small {δ : ℝ} {f : ZMod N → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    (hc : ∀ k, ‖coeff f k‖ ≤ δ) (k : ZMod N) : ‖coeff (dual 3 f) k‖ ≤ δ :=
  le_of_sq_le_sq ((dual_minor hf k).trans (cube_minor hf hc)) ((norm_nonneg _).trans (hc k))

lemma coeff_dilation (a : (ZMod N)ˣ) (f : ZMod N → ℂ) (k : ZMod N) :
    coeff (fun x => f (a.val*x)) k = coeff f (k*(a⁻¹).val) := by
  let e : ZMod N ≃ ZMod N := ⟨fun x => a.val*x,fun x => (a⁻¹).val*x,
    fun x => by simp [← mul_assoc],fun x => by simp [← mul_assoc]⟩
  unfold coeff
  refine Fintype.expect_equiv e _ _ (fun x => ?_)
  change f (a.val*x) * character k x = f (a.val*x) * character (k*(a⁻¹).val) (a.val*x)
  simp [character,mul_assoc,← mul_assoc (a⁻¹).val a.val x]

open Sampling.Arc

lemma arc_sum (z : ZMod N) (l : ℕ) (f : ZMod N → ℂ) :
    (∑ j ∈ range l, f (z+j)) = ∑ h : ZMod N, coef z l h * ((N:ℂ) * coeff f (-h)) := by
  calc
    _ = ∑ x : ZMod N, Sampling.Arc.count z l x * f x := by
      simp only [Sampling.Arc.count,sum_mul,ite_mul,one_mul,zero_mul]
      rw [sum_comm]
      simp
    _ = _ := by
      simp_rw [inversion,sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun h _ => by
        simp only [coeff,expect_eq_sum_div_card,card_univ,ZMod.card,
          mul_div_cancel₀ _ (NeZero.ne (N:ℂ)),mul_sum]
        exact sum_congr rfl fun x _ => by rw [mode,character,neg_mul];ring

lemma arc_bound {δ : ℝ} {f : ZMod N → ℂ} (hc : ∀ k, ‖coeff f k‖ ≤ δ)
    (z : ZMod N) {l : ℕ} (hl : l ≤ N) :
    ‖∑ j ∈ range l, f (z+j)‖ ≤ fee N * (N * δ) := by
  have hδ := (norm_nonneg _).trans (hc 0)
  rw [arc_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ h, ‖coef z l h‖ * (N * δ) := sum_le_sum fun h _ => by
      rw [norm_mul,norm_mul,Complex.norm_natCast]; gcongr; exact hc _
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (mass z hl) (by positivity)

lemma progressions {δ : ℝ} {f : ZMod N → ℂ} (hc : ∀ k, ‖coeff f k‖ ≤ δ)
    {a : ℕ} (ha : IsUnit (a:ZMod N)) (lo hi : ℕ) (hl : hi+1-lo ≤ N) :
    ‖∑ b ∈ Icc lo hi, f (↑a*b)‖ ≤ fee N * (N * δ) := by
  let u := ha.unit
  have h := arc_bound (δ:=δ) (f:=fun x => f (u.val*x))
    (fun k => by rw [coeff_dilation u]; exact hc _) (lo:ZMod N) hl
  have he : Icc lo hi = (range (hi+1-lo)).image (lo+·) := by
    ext x
    simp only [mem_Icc,mem_image,mem_range]
    constructor
    · intro hx
      exact ⟨x-lo, by omega, by omega⟩
    · rintro ⟨j,hj,rfl⟩
      omega
  rw [he,sum_image (show Set.InjOn (lo+·) _ from fun _ _ _ _ h => Nat.add_left_cancel h)]
  rw [show u.val = (a:ZMod N) from ha.unit_spec] at h
  simpa only [Nat.cast_add] using h

end Conjectures.Goldbach.Maynard11over21.Single
