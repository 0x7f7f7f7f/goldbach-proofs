import Conjectures.SunTwentyFour.TargetExceptionalSetHalf.OrbitSquare

-- Uses the Sun24ExceptionalSet11Part16 estimates of allezgavin.
open Finset S24
open scoped Classical
namespace HalfSun
theorem orbit (ε : ℝ) (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧
    ∀ (q L Y a b : ℕ) [NeZero q], 1 ≤ Y → 1 ≤ L → q.Coprime L → q ≤ Y^2 →
      (∑ h : XVPair q, (∑ c : (ZMod q)ˣ,
        ‖xvPairCoeff q (seg L a Y) (seg L b Y) ((c:ZMod q)*h.1,(c:ZMod q)*h.2)‖)^2) ≤
        C * (q:ℝ)^ε * (Y:ℝ)^2 / q := by
  obtain ⟨T,hT,hb⟩ := OrbitEst.budgets hε
  refine ⟨160*T^5,by positivity,?_⟩
  intro q L Y a b inst hY hL hc hs
  have hq := NeZero.pos q
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hm : (Fintype.card ((ZMod q)ˣ) : ℝ) ≤ q := by
    have h := Fintype.card_le_of_injective (fun x : (ZMod q)ˣ => (x:ZMod q))
      (fun _ _ h => Units.ext h)
    rw [ZMod.card] at h
    exact_mod_cast h
  rw [OrbitEst.square]
  refine (mul_le_mul_of_nonneg_left (OrbitEst.all_rows (hb q hq) hY hL hc hs a b)
    (Nat.cast_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_right hm (by positivity)).trans_eq ?_
  rw [mul_pow, ←Real.rpow_mul_natCast hq'.le,
      show ε / 5 * ((5:ℕ):ℝ) = ε by norm_num]
  unfold OrbitEst.cap
  field_simp
  ring

end HalfSun
