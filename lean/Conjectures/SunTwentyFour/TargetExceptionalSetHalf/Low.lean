import Conjectures.SunTwentyFour.TargetExceptionalSetHalf.Orbit
import Conjectures.SunTwentyFour.TargetExceptionalSetHalf.Push

-- Uses the rectangle and radical conventions of allezgavin in Sun24ExceptionalSet11Part16.
open Finset S24
open scoped Classical
namespace HalfSun
theorem low (ε : ℝ) (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧
    ∀ (q L Y a b : ℕ) [NeZero q], 1 ≤ Y → 1 ≤ L → 6*577 ∣ L → q.Coprime L → q ≤ Y^2 →
    ∀ (K : ℝ), 0 < K → ∀ w : ZMod q → ℂ, (∀ x, ‖w x‖ ≤ K/q) →
      mass (mix w (raw q (rect L a b Y Y))) ≤
        C * (q:ℝ)^ε * ((q:ℝ) / xvRad q) * K^2 * (Y:ℝ)^2 := by
  obtain ⟨P,hP,hp⟩ := push (ε/2) (by positivity)
  obtain ⟨T,hT,ht⟩ := orbit (ε/2) (by positivity)
  refine ⟨P*T,by positivity,?_⟩
  intro q L Y a b inst hY hL hd hc hs K hK w hw
  have hq : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have hr : (0:ℝ) < xvRad q := by exact_mod_cast xvRad_pos q
  let v : ZMod q → ℂ := fun x => (↑((q:ℝ)/K) : ℂ) * w x
  have hv (x : ZMod q) : ‖v x‖ ≤ 1 := by
    dsimp only [v]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos
      (div_pos hq hK)]
    exact (mul_le_mul_of_nonneg_left (hw x) (div_pos hq hK).le).trans_eq (by field_simp)
  have he (f : ZMod q → ℂ) : mass (mix v f) = ((q:ℝ)/K)^2 * mass (mix w f) := by
    have hm (x : ZMod q) : mix v f x = (↑((q:ℝ)/K) : ℂ) * mix w f x := by
      simp only [mix,v,mul_assoc,mul_sum]
    unfold mass
    simp_rw [hm,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (div_pos hq hK),
      mul_pow,←mul_sum]
  have hp' := (hp q (hc.of_dvd_right hd)).2 (seg L a Y) (seg L b Y) v hv
  have ht' := ht q L Y a b hY hL hc hs
  rw [he] at hp'
  apply le_of_mul_le_mul_left _ (show 0 < ((q:ℝ)/K)^2 by positivity)
  refine (hp'.trans (mul_le_mul_of_nonneg_left ht' (by positivity))).trans_eq ?_
  have he' : (q:ℝ)^ε = (q:ℝ)^(ε/2) * (q:ℝ)^(ε/2) := by
    rw [←Real.rpow_add hq, add_halves]
  rw [he']
  field_simp

end HalfSun
