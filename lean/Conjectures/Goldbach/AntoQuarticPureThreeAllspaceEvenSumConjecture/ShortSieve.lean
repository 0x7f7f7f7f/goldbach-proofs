import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.WindowSieve

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture.ShiftedSieve, revision 2e79e8c715 (Apache-2.0).

section

/-!
The sieve level is chosen just below Y² for a four-dimensional window.
The error estimate depends only on the uniform control of its boundary.
-/
open Finset NumberField Real Filter
open scoped Classical BigOperators
noncomputable section
namespace Quartic3.Sieve
open Quartic3.Field Supply Semi


private lemma absorb_real {a b : ℝ} (h : a < b) (C : ℝ) :
    ∀ᶠ L : ℝ in atTop, C * L^a ≤ L^b := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr h)).eventually (eventually_ge_atTop C),
    eventually_gt_atTop (0:ℝ)] with L hL h0
  change C ≤ L^(b-a) at hL
  rw [rpow_sub h0] at hL
  exact (le_div_iff₀ (by positivity)).mp hL

private lemma lower_log {α β : ℝ} (hα : 0 < α) (hab : α < β) :
    ∀ᶠ Y : ℝ in atTop, α * log Y ≤ log (⌊Y^β⌋₊ : ℕ) := by
  filter_upwards [absorb_real hab 2,eventually_ge_atTop (1:ℝ)] with Y hY h₁
  have hpos : 0 < Y := zero_lt_one.trans_le h₁
  have hv : 1 ≤ Y^α := one_le_rpow h₁ hα.le
  rw [← log_rpow hpos]
  apply log_le_log (by positivity)
  linarith only [hv,hY,Nat.lt_floor_add_one (Y^β)]


private lemma index_bound {m Y μ β γ : ℝ} (h : μ + 2*β ≤ 4*γ)
    (hy : 1 ≤ Y) (hm : 0 ≤ m) (hm' : m ≤ Y^μ) :
    m * (⌊Y^β⌋₊:ℝ)^2 ≤ (Y^γ)^4 := by
  have hy' := zero_lt_one.trans_le hy
  have hf := Nat.floor_le (show 0 ≤ Y^β by positivity)
  refine le_trans (b := Y^μ * (Y^β)^2) (by gcongr) ?_
  rw [← rpow_mul_natCast hy'.le,← rpow_mul_natCast hy'.le,← rpow_add hy']
  apply rpow_le_rpow_of_exponent_le hy
  push_cast
  linarith

private lemma error_bound {A B Y γ β V : ℝ} (hA : 0 < A) (hB : 0 < B) (hy : 0 < Y)
    (he : (200000*A*B) * Y^(3+γ+β*0.000003) ≤ V) :
    A*Y^γ*Y^3 * (B * (⌊Y^β⌋₊:ℝ)^(0.000003:ℝ)) ≤ 0.000005 * V := by
  have hf := Nat.floor_le (show 0 ≤ Y^β by positivity)
  refine le_trans (b:= A*Y^γ*Y^3 * (B * (Y^β)^(0.000003:ℝ))) (by gcongr) ?_
  rw [rpow_add hy,rpow_add hy,rpow_mul hy.le β,show Y^(3:ℝ)=Y^3 by norm_cast] at he
  linarith only [he]

theorem short_window_sieve {t C α β μ γ d : ℝ} (ht : t^4 = 3) (hC : 0 < C)
    (hα : 0 < α) (hab : α < β) (hγ : 0 < γ) (hγ' : γ < 1)
    (hidx : μ + 2*β ≤ 4*γ) (herr : 3 + γ + β*0.000003 < d) :
    ∀ᶠ Y : ℝ in atTop, ∀ M : Level, 0 < M → (idx M:ℝ) ≤ Y^μ →
      ∀ W : Set Space, Border C W → Y^d ≤ vol W * Y^4 →
      ∀ (r : Residue.Ring M) (P : Finset Quad),
      (∀ x ∈ P, Y⁻¹ • emb t x ∈ W ∧ Residue.res M x = r ∧ good x ∧ Y^β < nval x) →
      (P.card:ℝ) * phiK M * (0.999999 * dedekindZeta_residue K * (α * log Y)) ≤
        1.000005 * (vol W * Y^4) := by
  obtain ⟨A,hA,hw⟩ := window_real ht hC
  obtain ⟨B,hB,hb⟩ := window_sieve
  have htend := tendsto_nat_floor_atTop.comp (tendsto_rpow_atTop (hα.trans hab))
  filter_upwards [htend.eventually hb,absorb_real hγ' A,
    absorb_real herr (200000*A*B),lower_log hα hab,eventually_ge_atTop (1:ℝ)]
    with Y hY htranslate he hl h₁
  intro M hm hm' W hW hu r P hP
  simp only [Function.comp_apply] at hY
  rw [rpow_one] at htranslate
  have hpos := zero_lt_one.trans_le h₁
  have hvol : 0 ≤ vol W * Y^4 := mul_nonneg (vol_nonneg W) (by positivity)
  have hw' := hw M ⌊Y^β⌋₊ W Y (Y^γ) hW hm hpos (one_le_rpow h₁ hγ.le)
    (index_bound hidx h₁ (by positivity) hm') htranslate
  have hc := hY M hm _ _ _ hvol (by positivity) hw' r P (by
    intro x hx
    obtain ⟨hs,hr,hg,hn⟩ := hP x hx
    exact ⟨(mem_lattice ht hW.bd hpos).mpr hs,hr,hg,Nat.floor_lt (by positivity) |>.mpr hn⟩)
  have hk := dedekindZeta_residue_pos K
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl
    (by positivity : 0 ≤ 0.999999 * dedekindZeta_residue K)) (by positivity)) ?_
  refine hc.trans ?_
  have herr' := error_bound hA hB hpos (he.trans hu)
  linarith only [herr']

private lemma sharp_arith {a p k l v : ℝ} (hp : 0 < p) (hk : 0 < k) (hv : 0 ≤ v)
    (h : a*p*(0.999999*k*(1.9995*l)) ≤ 1.000005*v) :
    a*(4*l) ≤ 2.001*v/(p*k) := by
  apply (le_div_iff₀ (by positivity : 0 < p*k)).mpr
  linarith only [h,hv]

theorem sharp_count {t C : ℝ} (ht : t^4 = 3) (hC : 0 < C) (D : Level) (hd : 0 < D) :
    ∀ᶠ Y : ℝ in atTop, ∀ (w : Residue.Ring D) (W : Set Space), Border C W →
      Y^(-0.00005:ℝ) ≤ vol W →
      (∀ x ∈ primes t W Y D w, Y^2 < nval x) →
      ((primes t W Y D w).card:ℝ) * log (Y^4) ≤
        2.001 * vol W * Y^4 / ((phiK D:ℝ) * dedekindZeta_residue K) := by
  have h := short_window_sieve (α:=1.9995) (β:=1.9996) (γ:=0.9999) (d:=3.99995)
    (μ:=0.000001) ht hC (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [h,(tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.000001)).eventually
    (eventually_ge_atTop (idx D:ℝ)),eventually_ge_atTop (1:ℝ)] with Y hY hD h₁
  intro w W hW hs hn
  have hy := zero_lt_one.trans_le h₁
  have hv : Y^(3.99995:ℝ) ≤ vol W * Y^4 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ Y^4))
    rw [←rpow_natCast,←rpow_add hy]
    norm_num
  have hh := hY D hd hD W hW hv w (primes t W Y D w) (by
      intro x hx
      have hnx := hn x hx
      obtain ⟨ha,hg,hr⟩ := (mem_primes ht hW.bd hy).mp hx
      refine ⟨ha,hr,hg,lt_of_le_of_lt ?_ hnx⟩
      rw [← rpow_two]
      exact rpow_le_rpow_of_exponent_le h₁ (by norm_num))
  rw [log_pow,Nat.cast_ofNat,mul_assoc (2.001:ℝ)]
  exact sharp_arith (by exact_mod_cast phi_pos hd) (dedekindZeta_residue_pos K)
    (mul_nonneg (vol_nonneg W) (by positivity)) hh

end Quartic3.Sieve
end
end
