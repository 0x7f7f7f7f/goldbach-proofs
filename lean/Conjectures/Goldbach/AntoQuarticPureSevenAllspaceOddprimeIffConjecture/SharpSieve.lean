import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.WindowTranslate
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.SieveRate

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the pure quartic seven development of the Goldbach mini-fleet
-- in gb_agoc_cayley_eis_twin_acct1.
-- The final rescaling follows @dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture (2e79e8c715).

/-! A uniform upper bound for the prime count in a moving logarithmic cell. -/
noncomputable section
open Finset NumberField Real Filter
open scoped Classical
namespace Quartic7.Sieve
open Quartic7.Field Supply Semi LogGrid

private lemma sharp_arith {a p k l v : ℝ} (hp : 0 < p) (hk : 0 < k) (hv : 0 ≤ v)
    (h : a*p*(0.999999*k*(1.9998*l)) ≤ 1.000005*v) :
    a*(4*l) ≤ 2.001*v/(p*k) := by
  apply (le_div_iff₀ (by positivity : 0 < p*k)).mpr
  linarith only [h,hv]

private lemma lower_volume {v u : Space} {Y δ : ℝ} (hy : 0 < Y) (hv : solid v)
    (hu : u ∈ square 0 1) (hδ : Y^(-0.00001:ℝ) ≤ δ) (hδ' : δ ≤ 1) :
    (Semi.weight v / covol) * Y^(3.99996:ℝ) ≤ vol (cell (chart v u) δ) * Y^4 := by
  have hc := covol_pos
  have hw := weight_pos hv
  have hd : 0 ≤ δ := le_trans (by positivity) hδ
  have hw' : Semi.weight v ≤ Semi.weight (chart v u) := by
    rw [weight_chart]
    apply le_mul_of_one_le_right hw.le
    apply one_le_exp_iff.mpr
    unfold Semi.rate
    linarith only [hu.1 0,hu.1 1,hu.1 2]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (cell_squeeze (solid_chart hv _) hd (by linarith)).1 (pow_nonneg hy.le 4))
  have hr : Y^(3.99996:ℝ) = (Y^(-0.00001:ℝ))^4 * Y^4 := by
    rw [show (3.99996:ℝ) = -0.00001 * (4:ℕ) + (4:ℕ) by norm_num,rpow_add hy,
      rpow_mul_natCast hy.le,rpow_natCast]
  rw [hr,← mul_assoc,div_mul_eq_mul_div,simpleVol]
  gcongr <;> exact weight_nonneg _

theorem sharp_count {t : ℝ} {v : Space} (ht : t^4 = 7) (hv : solid v)
    {D : Level} (hd : 0 < D) :
    ∀ᶠ Y : ℝ in atTop, ∀ (w : Residue.Ring D), ∀ u ∈ square 0 1, ∀ δ : ℝ,
      Y^(-0.00001:ℝ) ≤ δ → δ ≤ 1 →
      (∀ x ∈ primes t (cell (chart v u) δ) Y D w, Y^2 < nval x) →
      ((primes t (cell (chart v u) δ) Y D w).card:ℝ) * log (Y^4) ≤
        2.001 * vol (cell (chart v u) δ) * Y^4 / ((phiK D:ℝ) * dedekindZeta_residue K) := by
  obtain ⟨C,hC,h⟩ := uniform_sieve (α:=1.9998) (β:=1.99981) (γ:=0.99994) (d:=3.99996)
    (μ:=0.00001) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨A,hA,hU⟩ := uniform_angular ht hv hC
  have hc := div_pos (weight_pos hv) covol_pos
  filter_upwards [h _ _ hA hc,(tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.00001)).eventually
    (eventually_ge_atTop (idx D:ℝ)),eventually_ge_atTop (1:ℝ)] with Y hY hD h₁
  intro w u hu δ hδ hδ' hn
  have hy := zero_lt_one.trans_le h₁
  have hΔ : 0 ≤ δ := le_trans (by positivity) hδ
  have hh := hY.2 D hd hD _ _ (lower_volume hy hv hu hδ hδ')
    (hU Y _ (one_le_rpow h₁ (by norm_num)) hY.1 u hu δ (lt_of_lt_of_le (by positivity) hδ) hδ') w
    (primes t (cell (chart v u) δ) Y D w) (by
      intro x hx
      have hnx := hn x hx
      change x ∈ (lattice t (cell (chart v u) δ) Y).filter _ at hx
      rw [mem_filter] at hx
      refine ⟨hx.1,hx.2.2,hx.2.1,lt_of_le_of_lt ?_ hnx⟩
      rw [← rpow_two]
      exact rpow_le_rpow_of_exponent_le h₁ (by norm_num))
  rw [log_pow,Nat.cast_ofNat,mul_assoc (2.001:ℝ)]
  exact sharp_arith (by exact_mod_cast phi_pos hd) (dedekindZeta_residue_pos K)
    (mul_nonneg (vol_nonneg _) (by positivity)) hh

end Quartic7.Sieve
