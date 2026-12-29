import Conjectures.TriangleLogSaving.Dg03.Defs

/-!
The spacing grows with the number of translates. Even at the last
differencing step the required range fits inside the original length.
-/

namespace Dg03.VdC
noncomputable section
open Filter

def trials (N : ℕ) : ℕ := L N ^ (R N ^ 6)
def scale (N : ℕ) : ℕ := L N ^ (R N ^ 6 + 4)

structure Large (N : ℕ) : Prop where
  hL : 64 ≤ L N
  hR : 10 ≤ R N
  room : scale N ^ (R N ^ 3 + 1) ≤ N

private lemma enough_exp {r : ℕ} (hr : 10 ≤ r) :
    (r+1) * ((r^6 + 4) * (r^3 + 1)) ≤ r^13 := by
  have h1 : r + 1 ≤ r^2 := by nlinarith
  have h2 : r^6 + 4 ≤ r^7 := by
    have h : 1 ≤ r^6 := one_le_pow₀ (by omega)
    nlinarith [Nat.mul_le_mul_right (r^6) hr]
  have h3 : r^3 + 1 ≤ r^4 := by
    have h : 1 ≤ r^3 := one_le_pow₀ (by omega)
    nlinarith [Nat.mul_le_mul_right (r^3) hr]
  exact (Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)).trans_eq (by ring)

theorem eventually_large : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Large N := by
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt 13 (show (1:ℝ) < 2 by norm_num)
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)))
  refine ⟨2 ^ (2 ^ (r₀ + 64)), fun N hN => ?_⟩
  have h1 : 2 ^ (r₀ + 64) ≤ L N := Nat.le_log_of_pow_le (by decide) hN
  have h2 : r₀ + 64 ≤ R N := Nat.le_log_of_pow_le (by decide) h1
  have h3 : R N ≤ L N := Nat.log_le_self _ _
  have h4 : L N ≤ N := Nat.log_le_self _ _
  have hL : 64 ≤ L N := by omega
  have hR : 10 ≤ R N := by omega
  have hp : (R N : ℝ)^13 / 2 ^ R N < 1 := hr₀ (R N) (by omega)
  have hpow : R N ^ 13 ≤ 2 ^ R N := by
    rw [div_lt_iff₀ (by positivity), one_mul] at hp
    exact_mod_cast hp.le
  refine ⟨hL, hR, ?_⟩
  rw [scale, ← pow_mul]
  calc
    _ ≤ (2 ^ (R N + 1)) ^ ((R N ^ 6 + 4) * (R N ^ 3 + 1)) :=
      Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (L N)).le _
    _ ≤ 2 ^ L N := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) ((enough_exp hR).trans
        (hpow.trans (Nat.pow_log_le_self 2 (by omega : L N ≠ 0))))
    _ ≤ N := Nat.pow_log_le_self _ (by omega)

variable {N : ℕ}

lemma Large.lp (h : Large N) : 0 < L N := lt_of_lt_of_le (by decide) h.hL
lemma Large.lreal (h : Large N) : 64 ≤ (L N : ℝ) := by exact_mod_cast h.hL
lemma Large.one (h : Large N) : 1 ≤ (L N : ℝ) := le_trans (by norm_num) h.lreal
lemma Large.tp (h : Large N) : 0 < trials N := pow_pos h.lp _
lemma Large.scale_four (h : Large N) : 4 ≤ scale N := by
  have h4 : 4 ≤ L N := le_trans (by decide) h.hL
  exact h4.trans (le_self_pow₀ h.lp (by omega : R N ^ 6 + 4 ≠ 0))

lemma Large.rad (h : Large N) {m : ℕ} (hm : m ≤ R N ^ 3) :
    4 * scale N ^ m ≤ N := by
  calc
    _ ≤ scale N * scale N ^ (R N ^ 3) := Nat.mul_le_mul h.scale_four
      (Nat.pow_le_pow_right (lt_of_lt_of_le (by decide) h.scale_four) hm)
    _ ≤ N := by rw [mul_comm, ← pow_succ]; exact h.room

lemma Large.depth (h : Large N) : 2 ^ (2 * K N + 1) ≤ R N ^ 3 := by
  have hR := h.hR
  have hk : 2 ^ K N ≤ R N := Nat.pow_log_le_self _ (by omega)
  rw [pow_succ, mul_comm 2 (K N), pow_mul, show R N ^ 3 = (R N)^2 * R N by ring]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hk _) (by omega)

def bound (N m : ℕ) : ℝ := (N : ℝ)^3 * L N / (L N : ℝ) ^ ((R N + 1) * m)
def diagonal (N m : ℕ) : ℝ := (N : ℝ)^3 * (L N : ℝ) ^ (6 * m)

lemma bound_nonneg (N m : ℕ) : 0 ≤ bound N m := by unfold bound; positivity

lemma Large.at_one (h : Large N) : bound N 1 = (N : ℝ)^3 / (L N : ℝ)^R N := by
  have hl : 0 < (L N : ℝ) := by exact_mod_cast h.lp
  rw [bound, mul_one, pow_succ (L N : ℝ) (R N), mul_div_mul_right _ _ hl.ne']

private lemma exp_le {r m : ℕ} (hr : 10 ≤ r) (hm : m ≤ r^3) :
    (r+1)*m + m ≤ r^5 ∧ 6*m + (r+1)*(2*m) ≤ r^6 := by
  have h1 : r+2 ≤ r^2 := by nlinarith
  have h2 : 6 + (r+1)*2 ≤ r^2 := by nlinarith
  constructor
  · calc
      _ = (r+2)*m := by ring
      _ ≤ r^2 * r^3 := Nat.mul_le_mul h1 hm
      _ = _ := by ring
  · calc
      _ = (6 + (r+1)*2)*m := by ring
      _ ≤ r^2 * r^3 := Nat.mul_le_mul h2 hm
      _ = r^5 := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

lemma Large.base {m : ℕ} (h : Large N) (hm : m ≤ R N ^ 3) :
    (2 : ℝ)^m * ((N : ℝ) / (L N : ℝ)^(R N^5)) * (N : ℝ)^2 ≤ bound N m := by
  have hl : 0 < (L N : ℝ) := by exact_mod_cast h.lp
  have he : (L N : ℝ) ^ ((R N + 1)*m) * 2^m ≤ (L N : ℝ) ^ (R N ^ 5) := by
    calc
      _ ≤ (L N : ℝ) ^ ((R N + 1)*m) * (L N : ℝ)^m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (le_trans (by norm_num)
          h.lreal) _) (by positivity)
      _ ≤ _ := by
        rw [← pow_add]
        exact pow_le_pow_right₀ h.one (exp_le h.hR hm).1
  rw [bound, le_div_iff₀ (by positivity)]
  calc
    _ = (N : ℝ)^3 * ((L N : ℝ)^((R N+1)*m) * 2^m) / (L N : ℝ)^(R N^5) := by ring
    _ ≤ (N : ℝ)^3 := by
      rw [div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) h.one

private lemma diag_le {m : ℕ} (h : Large N) (hm : m ≤ R N ^ 3) :
    diagonal N m ≤ (trials N : ℝ) * bound N (2*m) := by
  have hl : 0 < (L N : ℝ) := by exact_mod_cast h.lp
  have he : (L N : ℝ)^(6*m) * (L N : ℝ)^((R N+1)*(2*m)) ≤ (trials N : ℝ) := by
    rw [← pow_add, trials, Nat.cast_pow]
    exact pow_le_pow_right₀ h.one (exp_le h.hR hm).2
  rw [bound, ← mul_div_assoc, le_div_iff₀ (by positivity), diagonal, mul_assoc]
  calc
    _ ≤ (N : ℝ)^3 * trials N := mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ (N : ℝ)^3 * trials N * L N := le_mul_of_one_le_right (by positivity) h.one
    _ = _ := by ring

private lemma doubled (h : Large N) (m : ℕ) :
    (54 : ℝ) * N^3 * bound N (2*m) ≤ (bound N m)^2 := by
  rw [bound, bound, show (R N + 1)*(2*m) = ((R N+1)*m)*2 by ring, pow_mul]
  calc
    _ ≤ (L N : ℝ) * N^3 * ((N : ℝ)^3 * L N / ((L N : ℝ)^((R N+1)*m))^2) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_trans (by norm_num) h.lreal) (by positivity))
        (by positivity)
    _ = _ := by ring

lemma Large.finish {m : ℕ} (h : Large N) (hm : m ≤ R N ^ 3) {s : ℝ}
    (hs : ((trials N : ℝ) * s)^2 ≤
      (27 * (N : ℝ)^3) * (trials N * (diagonal N m + trials N * bound N (2*m)))) :
    |s| ≤ bound N m := by
  have ht : 0 < (trials N : ℝ) := by exact_mod_cast h.tp
  apply le_of_mul_le_mul_left _ ht
  rw [← abs_of_pos ht, ← abs_mul, abs_of_pos ht]
  apply abs_le_of_sq_le_sq _ (mul_nonneg ht.le (bound_nonneg N m))
  refine hs.trans ?_
  calc
    _ ≤ (27 * (N : ℝ)^3) *
        (trials N * (trials N * bound N (2*m) + trials N * bound N (2*m))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (add_le_add_left (diag_le h hm) _) ht.le) (by positivity)
    _ = (trials N : ℝ)^2 * (54 * N^3 * bound N (2*m)) := by ring
    _ ≤ (trials N : ℝ)^2 * (bound N m)^2 :=
      mul_le_mul_of_nonneg_left (doubled h m) (by positivity)
    _ = _ := by rw [mul_pow]

end
end Dg03.VdC
