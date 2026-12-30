import Conjectures.SunTwentyFour.ManyShortHeadsWithPrescribedRoot.Base

open Finset
namespace Heads

private lemma log_size (D H X k T n : ℕ) (hh : 1000000 * 4^(2*D) ≤ H)
    (hd : 1 ≤ D) (ht : T = H^(D-1))
    (hl : (H:ℝ) ≤ Real.log X + 2) (hx : Nat.sqrt X ≤ 2*k^2)
    (hn : 128*k^2 ≤ n) (hp : 0 < k) :
    (300000:ℝ)*T^2 ≤ Real.log n ^ (2*D) := by
  have hh' : 1000000 ≤ H :=
    (Nat.le_mul_of_pos_right _ (by positivity : 0 < 4^(2*D))).trans hh
  have hnx : Nat.sqrt X < n := by
    have : 0 < k^2 := by positivity
    omega
  have hlog : (H:ℝ) ≤ 4 * Real.log n := by
    have hbig : (1000000:ℝ) ≤ H := by exact_mod_cast hh'
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    by_cases hz : X = 0
    · rw [hz,Nat.cast_zero,Real.log_zero] at hl
      linarith
    have hu : (X:ℝ) ≤ (n:ℝ)^2 := by
      exact_mod_cast (show X ≤ n^2 by simpa [sq] using (Nat.sqrt_lt.mp hnx).le)
    have h := Real.log_le_log (by positivity) hu
    rw [Real.log_pow] at h
    norm_num at h
    linarith
  have hs : 300000*T^2*4^(2*D) ≤ H^(2*D) := by
    calc
      _ = T^2*(300000*4^(2*D)) := by ring
      _ ≤ T^2*H^2 := by
        apply Nat.mul_le_mul_left
        exact (show 300000*4^(2*D) ≤ H by omega).trans (by nlinarith)
      _ = H^(2*D) := by
        rw [ht, ← pow_mul, ← pow_add, show (D-1)*2+2 = 2*D by omega]
  have hs' : (300000:ℝ)*T^2*4^(2*D) ≤ (H:ℝ)^(2*D) := by exact_mod_cast hs
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 4^(2*D))
  rw [mul_comm (Real.log n ^ _), ← mul_pow]
  exact hs'.trans (pow_le_pow_left₀ (by positivity) hlog _)

theorem sizes (D H X k T : ℕ) (hh : 1000000 * 4^(2*D) ≤ H) (hd : 1 ≤ D)
    (ht : T = H^(D-1)) (hk : 10000000000 * H^(2*D+3) ≤ k)
    (hl : (H:ℝ) ≤ Real.log X + 2) (hx : Nat.sqrt X ≤ 2*k^2)
    (n a r : ℕ) (hn : 128*k^2 ≤ n) (ha : a ∈ Icc 1 2) (hr : r ∈ range 96) :
    ∀ j < T, poly a r j ≤ k^2 ∧ step r j ≤ n ∧
      (yy a (step r j) : ℝ) ≤ Real.log n ^ (2*D) := by
  intro j hj
  have hH : 1 ≤ H := le_trans (by positivity : 0 < 1000000 * 4^(2*D)) hh
  have ha' := (mem_Icc.mp ha).2
  have hr' := mem_range.mp hr
  have hs : step r j ≤ 192*T := by unfold step; omega
  have hy : yy a (step r j) ≤ 300000*T^2 := by
    calc
      _ ≤ 192*T*(2+6*(192*T)) := by unfold yy; gcongr
      _ ≤ _ := by nlinarith [show 1 ≤ T by omega]
  have ht' : T^2 ≤ H^(2*D+3) := by
    rw [ht, ← pow_mul]
    exact Nat.pow_le_pow_right hH (by omega)
  have ht2 : 0 < T^2 := pow_pos (by omega) _
  have htk : 300000*T^2 + 4 ≤ k := by omega
  have hp : 0 < k := by omega
  refine ⟨?_,?_,?_⟩
  · have ha4 : a^4 ≤ 2^4 := by gcongr
    have hyk : yy a (step r j) + 4 ≤ k := by omega
    unfold poly
    nlinarith [Nat.pow_le_pow_left hyk 2]
  · have htT : T ≤ T^2 := by nlinarith
    have hkk : k ≤ k^2 := by nlinarith
    omega
  · exact le_trans (by exact_mod_cast hy) (log_size D H X k T n hh hd ht hl hx hn hp)

end Heads
