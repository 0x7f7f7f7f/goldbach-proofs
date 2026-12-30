import Conjectures.Cuts.Refute7675d03a45357e2a3d7ad569.Stage

/-!
Adapted from the estimates in TriangleLogSaving.Gs02.Energy,
TriangleLogSaving.Gs02.Gap and TriangleLogSaving.Gs02.Peak.
Here the number of scales and the energy cutoff vary independently.
-/

namespace GS03
noncomputable section
open Finset TH GS03Support
open scoped Classical

variable {N q : ℕ} {w G g : Seq} {U : Finset ℕ}

lemma Stage.jz (s : Stage N q) :
    ((2*s.H:ℕ):ℝ) * s.Z^2 ≤ s.T^2 := by
  have h : 2*s.H*s.d ≤ N := (Nat.mul_le_mul_left (2*s.H)
    (show s.d ≤ s.L by have := s.hL; omega)).trans s.hN
  rw [s.hZd,s.hTN,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (sq_nonneg _)

lemma Code.dsq (e : Code N q w G U) (p : Bool) (h x : ℕ) :
    (D (value q (e.A p)) N h x)^2 ≤
      3*((D (dir N w p) N h x)^2 + (D G N h x)^2 + (4000*(q:ℝ))^2) := by
  apply GS03Support.dsq
  simp only [window]
  have h₁ := abs_le.mp (e.close p _ (min_le_right x N))
  have h₂ := abs_le.mp (e.close p _ (min_le_right (x-h) N))
  rw [abs_le]; constructor <;> linarith only [h₁,h₂]

lemma Code.energy (e : Code N q w G U) (s : Stage N q) (p : Bool)
    (hG : Slow s.m N s.T s.cap G) (he : ∀ h : ℕ, 1 ≤ h → h ≤ N →
      (∑ x ∈ Icc 1 (2*N), (D (dir N w p) N h x)^2) ≤
        1000000 * ((2*s.H:ℕ):ℝ) * s.Z^2 * min (h:ℝ) (s.d:ℝ)) :
    Energy (value q (e.A p)) N (10^21) := by
  intro h hh hn
  let u := min (h:ℝ) s.cap
  have h₀ : (1:ℝ) ≤ u :=
    le_min (by exact_mod_cast hh)
      ((show (1:ℝ) ≤ s.d by exact_mod_cast (show 1 ≤ s.d by have := s.hr; have := s.hbig; omega)).trans s.hcut)
  have h₁ : min (h:ℝ) (s.d:ℝ) ≤ u := min_le_min le_rfl s.hcut
  have h₂ : (∑ x ∈ Icc 1 (2*N), (D (dir N w p) N h x)^2) ≤ 1000000 * s.T^2 * u := by
    refine (he h hh hn).trans ?_
    rw [mul_assoc 1000000]
    exact mul_le_mul (mul_le_mul_of_nonneg_left s.jz (by norm_num)) h₁
      (le_min (by positivity) (by positivity)) (by positivity)
  have h₃ : (∑ x ∈ Icc 1 (2*N), (D G N h x)^2) ≤ 1000 * s.T^2 * u :=
    hG.en h hh _
  have h₄ : s.T^2 ≤ s.T^2 * u := le_mul_of_one_le_right (sq_nonneg _) h₀
  have h₅ : s.T^2 * u ≤ (N:ℝ) * (10^12 * h * Real.log (2*(N:ℝ)/h)^2) := by
    rw [s.hTN,mul_assoc]
    exact mul_le_mul_of_nonneg_left (s.absorb h hh hn) (Nat.cast_nonneg N)
  refine (sum_le_sum (fun x _ => e.dsq p h x)).trans ?_
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul]
  simp only [Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_mul,Nat.cast_ofNat]
  rw [s.hTN] at h₂ h₃ h₄ h₅
  linarith only [h₂,h₃,h₄,h₅,show 0 ≤ (N:ℝ)*(q:ℝ)^2 by positivity]

end
end GS03
