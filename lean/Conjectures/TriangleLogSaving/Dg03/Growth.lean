import Conjectures.TriangleLogSaving.Dg03.Core
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Dg03

open Filter
noncomputable section

lemma L_top : Tendsto L atTop atTop := by
  refine tendsto_atTop.mpr fun n => ?_
  filter_upwards [eventually_ge_atTop (2^n), eventually_ge_atTop 1] with m hm hm'
  exact (Nat.le_log_iff_pow_le Nat.one_lt_two (by omega : m ≠ 0)).mpr hm

lemma R_top : Tendsto R atTop atTop := L_top.comp L_top
lemma K_top : Tendsto K atTop atTop := L_top.comp R_top

lemma log_le (N : ℕ) (hn : 1 ≤ L N) : Real.log N ≤ 2 * (L N:ℝ) := by
  have h := Nat.lt_pow_succ_log_self Nat.one_lt_two N
  have hN := hn.trans (lN N)
  have t : (N:ℝ) ≤ (2:ℝ)^(L N+1) := by exact_mod_cast h.le
  have he := Real.log_le_log (by positivity) t
  rw [Real.log_pow] at he
  push_cast at he
  have hh : (1:ℝ) ≤ L N := by exact_mod_cast hn
  nlinarith [Real.log_two_lt_d9]

lemma poly_le_exp (k c : ℕ) :
    ∀ᶠ n : ℕ in atTop, c * n^k ≤ 2^n := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt k
    (show (1:ℝ) < 2 by norm_num)).const_mul (c:ℝ)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with n hn
  change (c:ℝ) * ((n:ℝ)^k / 2^n) < 1 at hn
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at hn
  exact_mod_cast hn.le

lemma factorial_growth (k : ℕ) (hk : 2 * 2^444 ≤ k) :
    2^(222*k) ≤ k.factorial := by
  let t : ℕ := 2^444
  let n := k - t
  have ht : 2*t ≤ k := hk
  have e : t+n = k := by unfold n; omega
  have l : 222*k ≤ 444*n := by omega
  calc
    _ ≤ (2:ℕ)^(444*n) := Nat.pow_le_pow_right (by decide) l
    _ = t^n := by rw [pow_mul]
    _ ≤ (t+1)^n := Nat.pow_le_pow_left (Nat.le_succ t) _
    _ ≤ t.factorial * (t+1)^n :=
      Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
    _ ≤ _ := by simpa only [e] using (Nat.factorial_mul_pow_le_factorial (m:=t) (n:=n))

lemma factorial_bound (N : ℕ) (hk : 2 * 2^444 ≤ K N) :
    (R N:ℝ)^110 * 3^(K N) ≤ ((K N).factorial:ℝ) := by
  have hr : R N ≤ 2^(K N+1) := (Nat.lt_pow_succ_log_self Nat.one_lt_two _).le
  have hk' : 1 ≤ K N := (Nat.mul_pos (by decide : 0 < 2) (pow_pos (by decide : 0 < 2) _)).trans_le hk
  have h : R N ^ 110 * (3:ℕ)^K N ≤ (K N).factorial := calc
    _ ≤ (2^(K N+1))^110 * (2^2)^K N :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hr _) (Nat.pow_le_pow_left (by decide) _)
    _ = 2^((K N+1)*110+2*K N) := by rw [← pow_mul, ← pow_mul, ← pow_add]
    _ ≤ 2^(222*K N) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := factorial_growth _ hk
  exact_mod_cast h

set_option maxRecDepth 4096 in
lemma C_bound (N : ℕ) (hk : 1 ≤ K N) (hr : 1 ≤ R N) (hl : 1 ≤ L N)
    (he : 200000 * K N^2 ≤ 2^(K N)) : C N ^ 100 ≤ (L N:ℝ) := by
  have ht : R N ≤ 2^(K N+1) := (Nat.lt_pow_succ_log_self Nat.one_lt_two _).le
  have h : (R N ^ (1000*K N)) ^ 100 ≤ L N := calc
    _ ≤ ((2^(K N+1))^(1000*K N))^100 :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_left ht _) _
    _ = 2^(((K N+1)*(1000*K N))*100) := by rw [← pow_mul,← pow_mul, Nat.mul_assoc (K N+1) (1000*K N) 100]
    _ ≤ 2^(200000*K N^2) := Nat.pow_le_pow_right (by decide) (by nlinarith)
    _ ≤ 2^(2^(K N)) := Nat.pow_le_pow_right (by decide) he
    _ ≤ 2^(R N) := Nat.pow_le_pow_right (by decide)
      (Nat.pow_log_le_self 2 (by omega : R N ≠ 0))
    _ ≤ L N := Nat.pow_log_le_self 2 (by omega)
  unfold C
  exact_mod_cast h

lemma large_eventually : ∀ᶠ N : ℕ in atTop, Large N := by
  filter_upwards [K_top.eventually (eventually_ge_atTop (2 * 2^444)),
    K_top.eventually (eventually_ge_atTop 1), R_top.eventually (eventually_ge_atTop 10),
    K_top.eventually (poly_le_exp 2 200000), L_top.eventually (poly_le_exp 10 1)] with
      N hf hk hr hg hl
  have hl' : 1 ≤ L N := by have := rL N; omega
  refine ⟨hk, ?_, hr, C_bound N hk (by omega) hl' hg, ?_, factorial_bound N hf⟩
  · apply le_trans _ (Nat.pow_log_le_self 2 (by omega : R N ≠ 0))
    apply le_trans _ hg
    have ht : K N ≤ K N^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ hk
    omega
  · rw [one_mul] at hl
    exact hl.trans (Nat.pow_log_le_self 2 (by have := lN N; omega))

end
end Dg03
