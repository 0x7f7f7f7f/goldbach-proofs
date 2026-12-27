import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.WindowDual
-- SPDX-License-Identifier: Apache-2.0

/- A quantitative balanced-product test for the third dual cube.
There is no upper bound of the form A^C ≤ N for the shorter factor.
The modulus N of the ambient additive group may be composite. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset OGPLongProof.High
open scoped BigOperators Classical

lemma energy_remainder {A B H Q K N : ℕ} {D E z : ℝ} (hd : 16 ≤ D)
    (hDE : D ≤ E) (hK : (K:ℝ) ≤ E) (ha : 0 < A) (hb : 0 < B)
    (hN : (N:ℝ) ≤ E*(A*B:ℝ)) (hh : 0 < H) (hH : (A*B:ℝ) ≤ E^126*H)
    (hQ : (Q:ℝ) ≤ E^31) (hz : 0 ≤ z) (hZ : z ≤ 1/E^165) :
    E^4 * (K*(N:ℝ)/(4*A*B:ℝ)*(Q*(((N:ℝ)/H)*z))) ≤ 1/D := by
  have hD : 0 < D := by linarith only [hd]
  have hE := hD.trans_le hDE
  have hs : K*(N:ℝ)/(4*A*B:ℝ) ≤ E^2 := by
    rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ E*(E*(A*B:ℝ)) := mul_le_mul hK hN (by positivity) hE.le
      _ = E^2*(A*B:ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith only [show 0 ≤ (A*B:ℝ) by positivity]) (by positivity)
  have ht : (N:ℝ)/H ≤ E^127 := by
    rw [div_le_iff₀ (by positivity)]
    exact (hN.trans (mul_le_mul_of_nonneg_left hH hE.le)).trans_eq (by ring)
  calc
    _ ≤ E^4*(E^2*(E^31*(E^127*(1/E^165)))) := by gcongr
    _ = 1/E := by field_simp
    _ ≤ _ := one_div_le_one_div_of_le hD hDE

variable {N : ℕ} [NeZero N]

lemma balanced_dual_sq {A B K : ℕ} {D E : ℝ}
    (hd : 16 ≤ D) (hDE : (8*D^2)^100 ≤ E)
    (hA : E^200 ≤ A) (hB : A ≤ B)
    (hN : 4*A*B ≤ N) (hN' : (N:ℝ) ≤ E*(A*B:ℝ))
    (hK : DivisorBound A B K) (hK' : (K:ℝ) ≤ E)
    {f : ZMod N → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    {β : ℕ → ℂ} (hβ : ∀ b, ‖β b‖ ≤ 1)
    (hu : ‖cube 2 f‖ ≤ 1/E^165) :
    (bi A B 3 (fun _ => f) β)^2 ≤ 6/D := by
  have hd0 : 0 < D := by linarith only [hd]
  have h8 : 8*D^2 ≤ E := (le_self_pow₀ (by nlinarith only [hd]) (by norm_num)).trans hDE
  have hE : 32 ≤ E := by nlinarith only [h8,hd]
  have hdE : D ≤ E := by nlinarith only [h8,hd]
  have heA : E ≤ A := (le_self_pow₀ (by linarith only [hE]) (by norm_num)).trans hA
  have ha : 2 ≤ A := by exact_mod_cast (show (2:ℝ) ≤ A by linarith only [hE,heA])
  have ha0 : 0 < A := by omega
  have hb0 := ha0.trans_le hB
  have hdb : D ≤ 2*B := by
    have hle : (A:ℝ) ≤ B := Nat.cast_le.mpr hB
    linarith only [hdE,heA,hle,hd]
  obtain ⟨H,hh,heH,hQ,hH⟩ := choose_energy_window hE hA hb0 hN
  have rem := energy_remainder hd hdE hK' ha0 hb0 hN' hh hH
    (Nat.floor_le (by have : 0 < E := hd0.trans_le hdE; positivity)) (norm_nonneg _) hu
  apply (dual_average_bound hd hDE hA ha hB hN hK hh heH le_rfl hQ hf hβ).trans
  have hsmall := one_div_le_one_div_of_le hd0 hdb
  have hrt : 2*(1/D+1/D+1/D)=6/D := by ring
  exact (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add le_rfl hsmall) rem) (by norm_num : (0:ℝ) ≤ 2)).trans_eq hrt

theorem balanced_dual {A B K : ℕ} {R E : ℝ}
    (hr : 2 ≤ R) (hRE : (8*(8*R^2)^2)^100 ≤ E)
    (hA : E^200 ≤ A) (hB : A ≤ B)
    (hN : 4*A*B ≤ N) (hN' : (N:ℝ) ≤ E*(A*B:ℝ))
    (hK : DivisorBound A B K) (hK' : (K:ℝ) ≤ E)
    {f : ZMod N → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    {β : ℕ → ℂ} (hβ : ∀ b, ‖β b‖ ≤ 1)
    (hu : ‖cube 2 f‖ ≤ 1/E^165) :
    bi A B 3 (fun _ => f) β ≤ 1/R := by
  have hR : 0 < R := by linarith only [hr]
  have he : 6/(8*R^2) ≤ (1/R)^2 := by
    rw [div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [sq_nonneg R]
  have h := balanced_dual_sq (by nlinarith only [hr]) hRE hA hB hN hN' hK hK' hf hβ hu
  exact le_of_sq_le_sq (h.trans he) (by positivity)

end Conjectures.Goldbach.Maynard11over21.Single
