import Conjectures.GaussianBeal.QuarticSevenHigh.Forms

namespace GQ7H

namespace Est

private theorem castN (z : G) : (N z : ℝ) = ‖(z : ℂ)‖ ^ 2 := by
  have hz : (z.norm : ℝ) = ‖(z : ℂ)‖ ^ 2 := by
    rw [GaussianInt.intCast_real_norm, Complex.normSq_eq_norm_sq]
  calc
    (N z : ℝ) = |(z.norm : ℝ)| := by
      unfold N
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    _ = ‖(z : ℂ)‖ ^ 2 := by rw [hz, abs_of_nonneg (sq_nonneg _)]

private theorem cubeSum (u v : ℝ) :
    (u^3 + v^3)^2 ≤ (u^2 + v^2)^3 := by
  calc
    _ ≤ (u^3 + v^3)^2 + (u*v)^2 * ((u-v)^2 + 2*(u^2+v^2)) :=
      le_add_of_nonneg_right (by positivity)
    _ = _ := by ring

private theorem rootBound (w d : ℝ) (hd : 0 ≤ d) (h6 : d ≤ 18)
    (hw : w^3 ≤ 6100000000 + d^7) : w ≤ 1900 := by
  by_contra! h
  have h1 := pow_le_pow_left₀ (show (0:ℝ) ≤ 1900 by norm_num) h.le 3
  have h2 := pow_le_pow_left₀ hd h6 7
  norm_num at h1 h2
  linarith only [hw, h1, h2]

private theorem rootPair (y c : G) (δ A B : ℂ)
    (h6 : ‖δ‖ ≤ 18) (hy : N y < 2^65) (hd : δ^2 = (c : ℂ))
    (ha : A^3 = (y:ℂ)+(c:ℂ)^3*δ) (hb : B^3 = (y:ℂ)-(c:ℂ)^3*δ) :
    ‖A‖ ≤ 1900 ∧ ‖B‖ ≤ 1900 := by
  have hy2 : ‖(y:ℂ)‖^2 ≤ (2:ℝ)^65 := by
    rw [← castN]
    exact_mod_cast hy.le
  have hy1 : ‖(y:ℂ)‖ ≤ 6100000000 := by
    by_contra! hu
    have h1 := pow_le_pow_left₀ (show (0:ℝ) ≤ 6100000000 by norm_num) hu.le 2
    norm_num at h1 hy2
    linarith only [h1, hy2]
  have hterm : ‖(c:ℂ)^3*δ‖ = ‖δ‖^7 := by
    rw [← hd, norm_mul, norm_pow, norm_pow]
    ring
  constructor
  · apply rootBound _ ‖δ‖ (norm_nonneg _) h6
    rw [← norm_pow, ha]
    exact (norm_add_le _ _).trans (add_le_add hy1 hterm.le)
  · apply rootBound _ ‖δ‖ (norm_nonneg _) h6
    rw [← norm_pow, hb]
    exact (norm_sub_le _ _).trans (add_le_add hy1 hterm.le)

private theorem mBound (u v d : ℝ) (hl : (u^2+v^2)^2 ≤ 8*d^2) :
    ((u*v)^2)^2 ≤ 4*d^4 := by
  have h : (u*v)^2 ≤ 2*d^2 := by
    nlinarith only [hl, sq_nonneg (u^2-v^2)]
  calc
    _ ≤ (2*d^2)^2 := pow_le_pow_left₀ (sq_nonneg _) h 2
    _ = _ := by ring

private theorem aBound (u v d z : ℝ) (hd : 0 < d) (hz : 0 ≤ z)
    (hl : (u^2+v^2)^2 ≤ 8*d^2) (h3 : 2*d*z ≤ u^3+v^3) :
    (z^2)^4 ≤ 1024*d^4 := by
  have hu : z^2 ≤ 2*(u^2+v^2) := by
    apply le_of_mul_le_mul_left _ (show 0 < 4*d^2 by positivity)
    calc
      _ = (2*d*z)^2 := by ring
      _ ≤ (u^3+v^3)^2 := pow_le_pow_left₀ (by positivity) h3 2
      _ ≤ (u^2+v^2)^3 := cubeSum u v
      _ = (u^2+v^2)^2 * (u^2+v^2) := by ring
      _ ≤ 8*d^2 * (u^2+v^2) := mul_le_mul_of_nonneg_right hl (by positivity)
      _ = _ := by ring
  calc
    _ ≤ (2*(u^2+v^2))^4 := pow_le_pow_left₀ (sq_nonneg _) hu 4
    _ = 16*((u^2+v^2)^2)^2 := by ring
    _ ≤ 16*(8*d^2)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sq_nonneg _) hl 2) (by norm_num)
    _ = _ := by ring

private theorem sBound (u v d z : ℝ) (hd : 0 < d) (hd1 : 1 ≤ d^2)
    (hz : 0 ≤ z) (hl : (u^2+v^2)^2 ≤ 8*d^2)
    (ht : 2*d*z ≤ 1900*(u+v)) : z^2 ≤ 160000^2 := by
  have hL : u^2+v^2 ≤ 29/10*d^2 := by
    by_contra! h
    have h1 := pow_le_pow_left₀ (show (0:ℝ) ≤ 29/10*d^2 by positivity) h.le 2
    nlinarith only [h1, hd1, hl, mul_nonneg (sq_nonneg d) (sub_nonneg.mpr hd1)]
  apply le_of_mul_le_mul_left _ (show 0 < 4*d^2 by positivity)
  calc
    _ = (2*d*z)^2 := by ring
    _ ≤ (1900*(u+v))^2 := pow_le_pow_left₀ (by positivity) ht 2
    _ = 1900^2 * (u+v)^2 := mul_pow _ _ _
    _ ≤ 1900^2 * (2*(29/10*d^2)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith only [hL, sq_nonneg (u-v)]
    _ ≤ _ := by nlinarith only [sq_nonneg d]

private theorem sBoundSmall (u v d z : ℝ) (hd : 0 < d) (hd1 : 176 ≤ d^2)
    (hz : 0 ≤ z) (hl : (u^2+v^2)^2 ≤ 8*d^2)
    (ht : 2*d*z ≤ 1900*(u+v)) : z^2 ≤ 650^2 := by
  have hL : u^2+v^2 ≤ 11/50*d^2 := by
    by_contra! h
    have h1 := pow_le_pow_left₀ (show (0:ℝ) ≤ 11/50*d^2 by positivity) h.le 2
    nlinarith only [h1, hd1, hl, mul_nonneg (sq_nonneg d) (sub_nonneg.mpr hd1)]
  apply le_of_mul_le_mul_left _ (show 0 < 4*d^2 by positivity)
  calc
    _ = (2*d*z)^2 := by ring
    _ ≤ (1900*(u+v))^2 := pow_le_pow_left₀ (by positivity) ht 2
    _ = 1900^2 * (u+v)^2 := mul_pow _ _ _
    _ ≤ 1900^2 * (2*(11/50*d^2)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith only [hL, sq_nonneg (u-v)]
    _ ≤ _ := by nlinarith only [sq_nonneg d]

end Est

theorem estimates (x y c a m s : G) (h : Input x y c) (δ A B j k : ℂ)
    (hd : δ^2 = (c:ℂ)) (ha : A^3 = (y:ℂ)+(c:ℂ)^3*δ)
    (hb : B^3 = (y:ℂ)-(c:ℂ)^3*δ) (hj : A*j-B*k = 2*δ*(s:ℂ))
    (hl : (‖j‖^2+‖k‖^2)^2 ≤ 2*‖-2*δ‖^2)
    (hm : (m:ℂ) = j*k) (h3 : j^3-k^3 = 2*δ*(a:ℂ)) :
    N m ^ 2 ≤ 4 * N c ∧ N a ^ 4 ≤ 1024 * N c ∧ N (-s) ≤ 160000^2 ∧
      (31239 ≤ N c → N (-s) ≤ 650^2) := by
  have hc : (N c : ℝ) = ‖δ‖^4 := by
    rw [Est.castN, ← hd, norm_pow]
    ring
  have hc2 : 2 ≤ ‖δ‖^4 := by
    rw [← hc]
    exact_mod_cast h.hc
  have hc4 : ‖δ‖^4 ≤ 93000 := by
    rw [← hc]
    exact_mod_cast h.bound.1
  have hd1 : 1 ≤ ‖δ‖^2 := by
    by_contra! hlt
    nlinarith only [hc2, hlt, mul_nonneg (sq_nonneg ‖δ‖) (sub_nonneg.mpr hlt.le)]
  have hd0 : 0 < ‖δ‖ := by
    by_contra! hle
    have heq := le_antisymm hle (norm_nonneg δ)
    rw [heq] at hd1
    norm_num at hd1
  have h6 : ‖δ‖ ≤ 18 := by
    by_contra! hlt
    have hhi := pow_le_pow_left₀ (show (0:ℝ) ≤ 18 by norm_num) hlt.le 4
    norm_num at hhi
    linarith only [hhi, hc4]
  have htwo : ‖(2:ℂ)‖ = 2 := by norm_num
  have hL : (‖j‖^2+‖k‖^2)^2 ≤ 8*‖δ‖^2 := by
    refine hl.trans (le_of_eq ?_)
    rw [norm_mul, norm_neg, htwo]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hval : (N m : ℝ)^2 ≤ 4*(N c : ℝ) := by
      rw [Est.castN m, hm, norm_mul, hc]
      exact Est.mBound _ _ _ hL
    exact_mod_cast hval
  · have hval : (N a : ℝ)^4 ≤ 1024*(N c : ℝ) := by
      rw [Est.castN a, hc]
      apply Est.aBound ‖j‖ ‖k‖ _ _ hd0 (norm_nonneg _) hL
      have ht := norm_sub_le (j^3) (k^3)
      rw [h3, norm_mul, norm_mul, htwo, norm_pow, norm_pow] at ht
      exact ht
    exact_mod_cast hval
  · obtain ⟨hA, hB⟩ := Est.rootPair y c δ A B h6 h.hy hd ha hb
    have hval : (N (-s) : ℝ) ≤ 160000^2 := by
      rw [Est.castN, show ((-s : G) : ℂ) = -(s : ℂ) by simp, norm_neg]
      apply Est.sBound ‖j‖ ‖k‖ _ _ hd0 hd1 (norm_nonneg _) hL
      calc
        _ = ‖2*δ*(s:ℂ)‖ := by rw [norm_mul, norm_mul, htwo]
        _ = ‖A*j-B*k‖ := by rw [hj]
        _ ≤ ‖A*j‖ + ‖B*k‖ := norm_sub_le _ _
        _ = ‖A‖ * ‖j‖ + ‖B‖ * ‖k‖ := by rw [norm_mul, norm_mul]
        _ ≤ 1900*‖j‖ + 1900*‖k‖ :=
          by exact add_le_add (mul_le_mul_of_nonneg_right hA (norm_nonneg _)) (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
        _ = _ := by ring
    exact_mod_cast hval

  · intro hlarge
    have h31239 : (31239:ℝ) ≤ ‖δ‖^4 := by
      rw [← hc]
      exact_mod_cast hlarge
    have hd25 : 176 ≤ ‖δ‖^2 := by
      by_contra! hl'
      nlinarith only [h31239, mul_pos (sub_pos.mpr hl') (show 0 < (176:ℝ)+‖δ‖^2 by positivity)]
    obtain ⟨hA, hB⟩ := Est.rootPair y c δ A B h6 h.hy hd ha hb
    have hval : (N (-s) : ℝ) ≤ 650^2 := by
      rw [Est.castN, show ((-s : G) : ℂ) = -(s : ℂ) by simp, norm_neg]
      apply Est.sBoundSmall ‖j‖ ‖k‖ _ _ hd0 hd25 (norm_nonneg _) hL
      calc
        _ = ‖2*δ*(s:ℂ)‖ := by rw [norm_mul, norm_mul, htwo]
        _ = ‖A*j-B*k‖ := by rw [hj]
        _ ≤ ‖A*j‖ + ‖B*k‖ := norm_sub_le _ _
        _ = ‖A‖ * ‖j‖ + ‖B‖ * ‖k‖ := by rw [norm_mul, norm_mul]
        _ ≤ 1900*‖j‖ + 1900*‖k‖ :=
          by exact add_le_add (mul_le_mul_of_nonneg_right hA (norm_nonneg _)) (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
        _ = _ := by ring
    exact_mod_cast hval

end GQ7H
