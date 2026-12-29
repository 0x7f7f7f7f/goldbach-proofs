import Conjectures.TriangleLogSaving.Ek04.Params

open Real

namespace EK04

private theorem budget_count {w c z x v t : ℝ} (hp : 0 < w) (hc : 0 < c) (hz : 0 ≤ z)
    (hx : 0 < x) (hv : v ≤ 10*x*t)
    (hs : ((1/w)^4/c)*x^2 ≤ z*v*(1:ℝ)^2) :
    x ≤ 10*c*w^4*z*t := by
  have hu : 0 < w^4 := by positivity
  rw [one_pow,mul_one,div_pow,one_pow,div_mul_eq_mul_div,div_le_iff₀ hc,
    div_mul_eq_mul_div,one_mul,div_le_iff₀ hu] at hs
  apply le_of_mul_le_mul_right _ hx
  calc
    x*x = x^2 := (sq _).symm
    _ ≤ z*v*c*w^4 := hs
    _ ≤ z*(10*x*t)*c*w^4 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hz)
        hc.le) hu.le
    _ = _ := by ring

private theorem budget_factor {u z : ℝ} (hu : 10^20 ≤ u) (hz : z = u^800) :
    75*z*(10*(2*200000000^2)*(u^99)^4*z) ≤ (u^1000/2)^2 := by
  have h : 4*(75*10*(2*200000000^2)) ≤ u^4 :=
    le_trans (by norm_num : (4:ℝ)*(75*10*(2*200000000^2)) ≤ (10^20)^4)
      (pow_le_pow_left₀ (by norm_num) hu 4)
  have hu0 : 0 < u := by linarith
  rw [hz]
  calc
    _ = (4*(75*10*(2*200000000^2)))*(u^1996/4) := by ring
    _ ≤ u^4*(u^1996/4) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by ring

private theorem below_of_pow {Y n k : ℕ} (hk : k ≠ 0) (h : Y^k ≤ n) :
    Y ≤ n := (Nat.le_self_pow hk Y).trans h

theorem budget {U R Y Z d P N T n : ℕ} (s : Params U R Y Z d P)
    (hl : Y^2000 ≤ n) (hn : n ≤ 75*Z*Y^2000) (hf : N ≤ 10*Y^2000*T)
    (hs : ((1/(U:ℝ)^99)^4/(2*200000000^2)) * ((Y^2000:ℕ):ℝ)^2 ≤
      (Z:ℝ)*(N:ℝ)*(1:ℝ)^2) :
    (n:ℝ) ≤ (T:ℝ)*(1+Real.log n)^2 := by
  have hu : (10:ℝ)^20 ≤ U := by exact_mod_cast s.huge
  have hue : 0 < (U:ℝ) := Nat.cast_pos.mpr s.upos
  have hze : (Z:ℝ) = (U:ℝ)^800 := by exact_mod_cast s.zeq
  have hx : 0 < ((Y^2000:ℕ):ℝ) := Nat.cast_pos.mpr (s.sc.ypow 2000)
  have hy : 0 < (Y:ℝ) := Nat.cast_pos.mpr s.sc.ypos
  have hyl : Y ≤ n := below_of_pow (by decide) hl
  have hlog : (U:ℝ)^1000/2 ≤ 1+log n := by
    have h := s.llo.trans (log_le_log hy (Nat.cast_le.mpr hyl))
    exact h.trans (le_add_of_nonneg_left one_pos.le)
  have hf' : (N:ℝ) ≤ 10*((Y^2000:ℕ):ℝ)*T := by exact_mod_cast hf
  have hn' : (n:ℝ) ≤ 75*Z*((Y^2000:ℕ):ℝ) := by exact_mod_cast hn
  have hc : (0:ℝ) < 2*200000000^2 := by norm_num
  generalize hw' : (U:ℝ)^99 = w at hs
  have hw : 0 < w := by rw [← hw']; positivity
  generalize hc' : (2:ℝ)*200000000^2 = c at hc hs
  generalize hx' : ((Y^2000:ℕ):ℝ) = x at hx hs hf' hn'
  have hcnt := budget_count hw hc (Nat.cast_nonneg Z) hx hf' hs
  rw [← hw', ← hc'] at hcnt
  refine (hn'.trans (mul_le_mul_of_nonneg_left hcnt (by positivity))).trans ?_
  rw [← mul_assoc,mul_comm _ (T:ℝ)]
  exact mul_le_mul_of_nonneg_left ((budget_factor hu hze).trans
    (pow_le_pow_left₀ (by positivity) hlog 2)) (by positivity)

end EK04
