import Conjectures.TriangleLogSaving.Eu06.Common
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
open Finset Real Filter
open scoped Classical
noncomputable section

namespace EU6.Final

lemma growth {c : ℝ} (hc : 0 < c) :
    ∀ᶠ Y : ℕ in atTop, ∀ m : ℕ, c*(Y:ℝ)^2000/(log Y)^2 ≤ (m:ℝ) →
      Y ≤ m ∧ (Y:ℝ)^2000/(Y:ℝ)^(1/4:ℝ) ≤ (m:ℝ)^(1-1/20000:ℝ) := by
  have h := ((isLittleO_log_rpow_atTop (show (0:ℝ) < 1/20 by norm_num)).pow
    (show 0 < 2 by decide)).bound hc
  filter_upwards [eventually_ge_atTop 2, tendsto_natCast_atTop_atTop.eventually h] with Y hY hb
  intro m hm
  have hy : 1 < (Y:ℝ) := by exact_mod_cast (show 1 < Y by omega)
  have hy' : 0 < (Y:ℝ) := by positivity
  have hl := log_pos hy
  rw [Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (sq_nonneg _),
    ← Real.rpow_mul_natCast hy'.le,show (1/20:ℝ)*(↑(2:ℕ):ℝ) = 1/10 by norm_num] at hb
  have hbase : (Y:ℝ)^((↑(2000:ℕ):ℝ)-1/10) ≤ (m:ℝ) := by
    rw [Real.rpow_sub hy', Real.rpow_natCast]
    calc
      _ = c*(Y:ℝ)^2000 / (c*(Y:ℝ)^(1/10:ℝ)) := (mul_div_mul_left _ _ hc.ne').symm
      _ ≤ _ := (div_le_div_of_nonneg_left (by positivity) (by positivity) hb).trans hm
  constructor
  · apply (Nat.cast_le (α:=ℝ)).mp
    exact (Real.rpow_one (Y:ℝ)).symm.le.trans
      ((Real.rpow_le_rpow_of_exponent_le hy.le (by norm_num : (1:ℝ) ≤ ↑(2000:ℕ)-1/10)).trans hbase)
  · rw [← Real.rpow_natCast (Y:ℝ) 2000, ← Real.rpow_sub hy']
    refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hbase
      (by norm_num : (0:ℝ) ≤ 1-1/20000))
    rw [← Real.rpow_mul hy'.le]
    exact Real.rpow_le_rpow_of_exponent_le hy.le (by norm_num)

lemma numerical {δ c B X l L n : ℝ} (hd : 0 < δ) (hc : 0 < c) (hb : 0 < B)
    (hx : 0 < X) (hl : 0 < l) (hl' : l ≤ L) (hn : n ≤ 12*B*X) :
    δ*c/(24*B)*n/L^2 ≤ δ/2*(c*X/l^2) := by
  calc
    _ ≤ δ*c/(24*B)*(12*B*X)/l^2 := by
      gcongr
    _ = _ := by field_simp; ring

lemma density {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) {M Y n m a h : ℕ}
    (hM : 2 ≤ M) (hY : 2 ≤ Y) (hyn : Y ≤ n) (hn : n ≤ 12*M^16*Y^2000)
    (hm : c*(Y:ℝ)^2000/(log Y)^2 ≤ (m:ℝ)) (hh : δ*m ≤ (h:ℝ)) (ha : 2*a=h) :
    δ*c/(24*(M:ℝ)^16)*n/(1+log n)^2 ≤ (a:ℝ) := by
  have hy : 1 < (Y:ℝ) := by exact_mod_cast (show 1 < Y by omega)
  have hp := log_pos hy
  have hl : log Y ≤ 1 + log n := (log_le_log (by positivity : 0 < (Y:ℝ))
    (Nat.cast_le.mpr hyn)).trans (le_add_of_nonneg_left zero_le_one)
  have hnr : (n:ℝ) ≤ 12*(M:ℝ)^16*(Y:ℝ)^2000 := by exact_mod_cast hn
  have hhr : (2:ℝ)*a=h := by exact_mod_cast ha
  have hm' : 0 < (M:ℝ) := by positivity
  calc
    _ ≤ δ/2 * (c*(Y:ℝ)^2000/(log Y)^2) :=
      numerical hδ hc (by positivity) (by positivity) hp hl hnr
    _ ≤ δ/2 * (m:ℝ) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ ≤ _ := by linarith only [hh,hhr]

end EU6.Final
