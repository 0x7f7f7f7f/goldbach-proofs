import Conjectures.SampleCompression.QuadraticBound.Finish

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.Finish

open Real Finset RecordCount
open SampleCompression.Reduction (logD)

def root (d : ℕ) := (d:ℝ)^((1:ℝ)/1000)
def targetWidth (d : ℕ) (R : ℝ) := ⌈(d:ℝ)^2/R^((1:ℝ)/10)⌉₊
def buckets (d : ℕ) := ⌈root d ^ 1003⌉₊
def table (d : ℕ) := 1100 * buckets d
def survivors (d n : ℕ) (R : ℝ) :=
  ⌈(table d:ℝ) * targetWidth d R / n⌉₊

def threshold (C : ℝ) :=
  max ((4*C)^6) (1000*C^4*2000^13*(Nat.factorial 13:ℝ))

theorem room {C : ℝ} {d : ℕ} (hd : 1 ≤ d) (hc : 4096 ≤ C)
    (hh : threshold C ≤ logD d) :
    1000*C^4*logD d ^ 12 ≤ root d := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hl : 4 ≤ logD d :=
    (show (4:ℝ) ≤ 4*C by linarith).trans
      ((le_self_pow₀ (by linarith : 1 ≤ 4*C) (by decide : 6 ≠ 0)).trans ((le_max_left _ _).trans hh))
  have hp : 0 < logD d := by linarith
  have he : logD d = 2 + log d := by
    rw [logD, log_mul (exp_pos _).ne' hd'.ne', log_exp]
  have hb := (le_max_right _ _).trans hh
  calc
    _ ≤ (logD d / 2000)^13 / (Nat.factorial 13:ℝ) := by
      rw [le_div_iff₀ (by positivity), div_pow, le_div_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right hb (pow_pos hp 12).le]
    _ ≤ exp (logD d / 2000) := pow_div_factorial_le_exp _ (by positivity) _
    _ ≤ root d := by
      rw [root, rpow_def_of_pos hd', exp_le_exp]
      linarith only [hl,he]

set_option maxRecDepth 16000 in
theorem parameters {C R : ℝ} {d : ℕ} (hd : 1 ≤ d) (hc : 4096 ≤ C)
    (hh : threshold C ≤ logD d) (hr : 1 ≤ R)
    (hu : R ≤ C * log (exp 1*d)) :
    Scale C d (logD d) (root d) R (targetWidth d R) (table d) := by
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hd' : 0 < (d:ℝ) := zero_lt_one.trans_le hd1
  have ht : 1 ≤ root d := one_le_rpow hd1 (by norm_num)
  have hx : (d:ℝ) = root d ^ 1000 := by
    rw [root, ← rpow_mul_natCast hd'.le]
    norm_num
  have he : logD d = 2 + log d := by
    rw [logD, log_mul (exp_pos _).ne' hd'.ne', log_exp]
  have hg : R ≤ C * logD d := by
    apply hu.trans
    apply mul_le_mul_of_nonneg_left _ (by linarith only [hc])
    rw [he, log_mul (exp_pos _).ne' hd'.ne', log_exp]
    linarith
  have hb : 1 ≤ root d ^ 1003 := one_le_pow₀ ht
  have h1 : root d ^ 1003 ≤ (buckets d : ℝ) := Nat.le_ceil _
  have h2 : (buckets d : ℝ) < root d ^ 1003 + 1 :=
    Nat.ceil_lt_add_one (zero_le_one.trans hb)
  refine ⟨hc, (le_max_left _ _).trans hh, room hd hc hh, hx, ht, by linarith only [he],
    hr, hg, Nat.le_ceil _, ?_, ?_⟩
  · rw [table, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hb,h1]
  · rw [table, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hb,h2,mul_le_mul_of_nonneg_right hc (zero_le_one.trans hb)]

def tick (d N : ℝ) := 1 / (N*d^40)
def ticks (u T : ℝ) := ⌊T/u⌋₊
def windows (t u : ℝ) := ⌈(ticks u (1/t^880) : ℝ) / ticks u (1/t^1013)⌉₊

abbrev Common (d N : ℕ) := Fin (d^64) × (Fin N → Fin (d^64))
abbrev Skeleton (d N K : ℕ) := Fin K → Fin N → Fin (d^64)

namespace Scale

variable {C d L t R m N : ℝ} (h : Scale C d L t R m N)
include h

lemma floor_lower {k : ℕ} (hk : k ≤ 1013) :
    1 ≤ 2*t^k * ((ticks (tick d N) (1/t^k) : ℝ) * tick d N) := by
  have ht := h.tp
  have hd := h.dp
  have hn := h.np
  have hu : 0 < tick d N := by unfold tick; positivity
  have h2 : 2 ≤ (1/t^k) / tick d N := by
    rw [tick, le_div_iff₀ (by positivity), mul_one_div, div_le_div_iff₀ (by positivity)
      (by positivity), one_mul]
    calc
      2*t^k ≤ t*t^k := mul_le_mul_of_nonneg_right (by linarith only [h.t6]) (by positivity)
      _ ≤ d^40 := by
        rw [← pow_succ', h.root, ← pow_mul]
        exact pow_le_pow_right₀ h.tpos (by omega)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) h.size
  have aux : (1/t^k) / tick d N ≤ 2 * (ticks (tick d N) (1/t^k) : ℝ) := by
    unfold ticks
    linarith only [h2, Nat.lt_floor_add_one ((1/t^k)/tick d N)]
  rw [div_le_iff₀ hu,div_le_iff₀ (by positivity)] at aux
  linarith only [aux]

set_option maxRecDepth 16000 in
theorem count_windows : (windows t (tick d N) : ℝ) ≤ 3*t^133 := by
  have ht := h.tp
  have hd := h.dp
  have hn := h.np
  let u := tick d N
  have hu : 0 < u := by unfold u tick; positivity
  let x : ℝ := ticks u (1/t^880)
  let y : ℝ := ticks u (1/t^1013)
  have hx : 0 ≤ x := Nat.cast_nonneg _
  have hy : 0 ≤ y := Nat.cast_nonneg _
  have hb : 1 ≤ 2*t^1013 * (y*u) := h.floor_lower (by decide)
  have hyp : 0 < y := by
    rcases hy.eq_or_lt with he | hp
    · rw [← he] at hb; norm_num at hb
    · exact hp
  have ha : x ≤ (1/t^880)/u := Nat.floor_le (by positivity)
  rw [le_div_iff₀ hu, le_div_iff₀ (by positivity)] at ha
  have hc : x/y ≤ 2*t^133 := by
    rw [div_le_iff₀ hyp]
    apply le_of_mul_le_mul_right _ (show 0 < u*t^880 by positivity)
    linarith only [ha,hb]
  exact (Nat.ceil_lt_add_one (div_nonneg hx hy)).le.trans
    (by linarith only [hc,one_le_pow₀ (n := 133) h.tpos])

theorem list_width {j : ℕ} (hj : j ≤ ⌊(t^290 + log 2)/theta d L m⌋₊) :
    (j : ℝ) * (d*L) ≤ 2*t^290*m := by
  have hm := h.mp
  have ht := h.tp
  have hd := h.dp
  have hl := h.lp
  have hth : 0 < theta d L m := by unfold theta; positivity
  have h0 : 0 ≤ log 2 := log_nonneg (by norm_num)
  have h1 := (Nat.cast_le (α := ℝ) |>.mpr hj).trans (Nat.floor_le (by positivity))
  rw [le_div_iff₀ hth, theta, ← mul_div_assoc, div_le_iff₀ hm] at h1
  have h2 : t^290 + log 2 ≤ 2*t^290 := by
    linarith only [one_le_pow₀ (n := 290) h.tpos, log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  exact h1.trans (mul_le_mul_of_nonneg_right h2 hm.le)

end Scale

namespace Scale

variable {C L t R m : ℝ} {d N : ℕ} (h : Scale C d L t R m N)
include h

theorem common_alphabet :
    2 * ((d^3 : ℕ) : ℝ) * Fintype.card (Common d N) ≤ exp (C*N*L) := by
  have hd := h.dp
  have hl := h.lp
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,← log_le_iff_le_exp (by positivity)]
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow, log_pow]
  push_cast
  have h2 : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [h2,h.log_le,h.l1,mul_le_mul_of_nonneg_left h.log_le (Nat.cast_nonneg N),
    mul_le_mul_of_nonneg_right h.size hl.le,
    mul_le_mul_of_nonneg_right h.constant (mul_pos h.np hl).le]

theorem skeleton_alphabet {K : ℕ} (hk : (K:ℝ) ≤ 3*t^133) :
    (Fintype.card (Skeleton d N K) : ℝ) ≤ exp (C*t^133*N*L) := by
  have hd := h.dp
  have hl := h.lp
  have ht := h.tp
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,← log_le_iff_le_exp (by positivity),
    log_pow,log_pow,log_pow]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left h.log_le
      (show 0 ≤ (K:ℝ)*N by positivity),
    mul_le_mul_of_nonneg_right hk (mul_pos h.np hl).le,
    mul_le_mul_of_nonneg_right h.constant (by positivity : 0 ≤ t^133*N*L),
    (show 0 ≤ t^133*N*L by positivity)]

end Scale

end SampleCompression.Finish
end
