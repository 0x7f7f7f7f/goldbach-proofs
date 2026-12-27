import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.BlockRim
import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.SmallConductors

-- SPDX-License-Identifier: Apache-2.0
/- Adapted for a quartic field of signature (2,1) from ShiftedSieve in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/


open Finset
open scoped Classical
noncomputable section
namespace Qrt2.Semi

def primes (t : ℝ) (Ω : Set Space) (A : ℝ) (M : ℕ) (w : Residue.Ring M) : Finset Triple :=
  (points t ((fun s : Space => A⁻¹ • s) ⁻¹' Ω)).filter fun x => good x ∧ Residue.res M x = w

variable {t A H C ε r : ℝ} {m : ℕ} {Ω U : Set Space} {w : Residue.Ring m}

theorem mem_primes {v : Triple} (ht : Fejer.Root t) (hb : Bornology.IsBounded Ω)
    (hA : 0 < A) :
    v ∈ primes t Ω A m w ↔ A⁻¹ • emb t v ∈ Ω ∧ good v ∧ Residue.res m v = w := by
  change v ∈ (lattice t Ω A).filter _ ↔ _
  rw [mem_filter, mem_lattice ht hb hA]


end Qrt2.Semi
end

open Finset NumberField Real Filter
open scoped Classical BigOperators
noncomputable section
namespace Qrt2.Sieve
open Qrt2.Field Supply Semi

private lemma lower_log {α β : ℝ} (hα : 0 < α) (hab : α < β) :
    ∀ᶠ Y : ℝ in atTop, α * log Y ≤ log (⌊Y^β⌋₊ : ℕ) := by
  filter_upwards [cost_power hab 2,eventually_ge_atTop (1:ℝ)] with Y hY h₁
  have hpos : 0 < Y := zero_lt_one.trans_le h₁
  have hv : 1 ≤ Y^α := one_le_rpow h₁ hα.le
  rw [← log_rpow hpos]
  apply log_le_log (by positivity)
  linarith only [hv,hY,Nat.lt_floor_add_one (Y^β)]

private lemma index_bound {m Y μ β γ : ℝ} (h : 4*μ + 2*β ≤ 4*γ)
    (hy : 1 ≤ Y) (hm : 0 ≤ m) (hm' : m ≤ (Y^μ)^4) :
    m * (⌊Y^β⌋₊:ℝ)^2 ≤ (Y^γ)^4 := by
  have hy' := zero_lt_one.trans_le hy
  have hf := Nat.floor_le (show 0 ≤ Y^β by positivity)
  refine le_trans (b := (Y^μ)^4 * (Y^β)^2) (by gcongr) ?_
  rw [← rpow_mul_natCast hy'.le,← rpow_mul_natCast hy'.le,← rpow_mul_natCast hy'.le,
    ← rpow_add hy']
  apply rpow_le_rpow_of_exponent_le hy
  push_cast
  linarith


theorem shape_window {t L J b d H γ : ℝ} (ht : Fejer.Root t)
    (hJ : 0 < J) (hd : 0 < d) (hH : 1 ≤ H) (hγ : 0 ≤ γ) (hγ' : γ < 0.99999) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℝ in atTop, ∀ {M : Ideal O} {Z : ℕ} {δ : ℝ} {Ω : Set Space},
      M ≠ ⊥ → (M.absNorm:ℝ) * (Z:ℝ)^2 ≤ (H*Y^γ)^4 →
      Y^(-0.00001:ℝ) ≤ δ → Shape L J b d δ Ω →
      Window M Z (lattice t Ω Y) (vol Ω * Y^4) (C*Y^(3+γ)) := by
  obtain ⟨A,hA,hw⟩ := rim_window ht
  have ha := zero_lt_one.trans_le hA
  have hh := zero_lt_one.trans_le hH
  refine ⟨J*A*H,by positivity,?_⟩
  filter_upwards [cost_power hγ' (2*L*A*H),cost_power (by linarith : γ < 1) (A*H/d),
    eventually_ge_atTop (1:ℝ)] with Y hu hs hY M Z δ Ω hm hsize hδ h
  have hy := zero_lt_one.trans_le hY
  let ε := A*(H*Y^γ)/Y
  have he : ε ≤ d := by
    rw [rpow_one,div_mul_eq_mul_div,div_le_iff₀ hd] at hs
    unfold ε
    rw [div_le_iff₀ hy]
    linarith only [hs]
  have hl : 2*(L*ε) ≤ δ := by
    rw [show (0.99999:ℝ) = -0.00001+1 by norm_num,rpow_add hy,rpow_one] at hu
    apply le_trans _ hδ
    unfold ε
    rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hy]
    linarith only [hu]
  have heq : J*ε*Y^4 = J*A*H*Y^(3+γ) := by
    unfold ε
    rw [rpow_add hy, show Y^(3:ℝ) = Y^3 by norm_cast]
    field_simp
  rw [← heq]
  exact hw hm (one_le_mul_of_one_le_of_one_le hH (one_le_rpow hY hγ)) hsize hy
    (h.rim ε ⟨by unfold ε; positivity,he⟩ hl)

private lemma error_bound {A B b Y γ β δ V : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hb : 0 < b) (hy : 0 < Y)
    (hl : Y^(-0.00001:ℝ) ≤ δ) (hv : b*δ^4 ≤ V)
    (he : (200000*A*B/b)*Y^(3+γ+β*0.000003) ≤ Y^(3.99996:ℝ)) :
    A*Y^(3+γ) * (B * (⌊Y^β⌋₊:ℝ)^(0.000003:ℝ)) ≤ 0.000005 * (V * Y^4) := by
  have hf := Nat.floor_le (show 0 ≤ Y^β by positivity)
  refine le_trans (b:= A*Y^(3+γ) * (B * (Y^β)^(0.000003:ℝ))) (by gcongr) ?_
  have hh : b * Y^(3.99996:ℝ) ≤ V * Y^4 := by
    have hy' : Y^(3.99996:ℝ) = (Y^(-0.00001:ℝ))^4 * Y^4 := by
      rw [← rpow_mul_natCast hy.le,← rpow_natCast Y 4,← rpow_add hy]
      norm_num
    rw [hy',← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hl 4) hb.le).trans hv) (by positivity)
  rw [div_mul_eq_mul_div,div_le_iff₀ hb,rpow_add hy (3+γ), rpow_mul hy.le β] at he
  linarith only [hh,he]

theorem shape_sieve {t L J b d α β μ γ : ℝ} (ht : Fejer.Root t)
    (hJ : 0 < J) (hb : 0 < b) (hd : 0 < d)
    (hα : 0 < α) (hab : α < β) (hγ : 0 < γ) (hγ' : γ < 0.99999)
    (hidx : 4*μ + 2*β ≤ 4*γ) (herr : 3 + γ + β*0.000003 < 3.99996) :
    ∀ᶠ Y : ℝ in atTop, ∀ M : Ideal O, M ≠ ⊥ → (M.absNorm:ℝ) ≤ (Y^μ)^4 →
      ∀ (δ : ℝ) (Ω : Set Space), Y^(-0.00001:ℝ) ≤ δ → Shape L J b d δ Ω →
      ∀ (r : (O ⧸ M)) (P : Finset Triple),
      (∀ x ∈ P, Y⁻¹ • emb t x ∈ Ω ∧ classOf M x = r ∧ good x ∧ Y^β < nval x) →
      (P.card:ℝ) * sievePhi M * (0.999999 * dedekindZeta_residue K * (α * log Y)) ≤
        1.000005 * (vol Ω * Y^4) := by
  obtain ⟨A,hA,hw⟩ := shape_window (L:=L) (b:=b) ht hJ hd le_rfl hγ.le hγ'
  obtain ⟨B,hB,hbound⟩ := window_sieve
  have htend := tendsto_nat_floor_atTop.comp (tendsto_rpow_atTop (hα.trans hab))
  filter_upwards [htend.eventually hbound,hw,
    cost_power herr (200000*A*B/b),lower_log hα hab,eventually_ge_atTop (1:ℝ)]
    with Y hY hwin he hl h₁
  intro M hm hm' δ Ω hδ h r P hP
  simp only [Function.comp_apply] at hY
  have hpos := zero_lt_one.trans_le h₁
  have hvol : 0 ≤ vol Ω * Y^4 := mul_nonneg MeasureTheory.measureReal_nonneg (by positivity)
  have hw' := hwin (Z:=⌊Y^β⌋₊) hm (by rw [one_mul]; exact index_bound hidx h₁ (by positivity) hm') hδ h
  have hc := hY M hm _ _ _ hvol (by positivity) hw' r P (by
    intro x hx
    obtain ⟨hs,hr,hg,hn⟩ := hP x hx
    exact ⟨(mem_lattice ht h.bounded hpos).mpr hs,hr,hg,Nat.floor_lt (by positivity) |>.mpr hn⟩)
  have hk := dedekindZeta_residue_pos K
  have htφ : 0 ≤ sievePhi M := by
    exact mul_nonneg (Nat.cast_nonneg _) (primeDensity_pos (fun _ hh => factor_prime hm hh)).le
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl
    (by positivity : 0 ≤ 0.999999 * dedekindZeta_residue K)) (by positivity)) ?_
  refine hc.trans ?_
  have herr' := error_bound hA hB hb hpos hδ h.volume he
  linarith only [herr']
private lemma sharp_arith {a p k l v : ℝ} (hp : 0 < p) (hk : 0 < k) (hv : 0 ≤ v)
    (h : a*p*(0.999999*k*(1.9993*l)) ≤ 1.000005*v) :
    a*(4*l) ≤ 2.001*v/(p*k) := by
  apply (le_div_iff₀ (by positivity : 0 < p*k)).mpr
  linarith only [h,hv]


theorem sharp_count {t L J b d : ℝ} (ht : Fejer.Root t)
    (hJ : 0 < J) (hb : 0 < b) (hd : 0 < d) (D : ℕ) (hD : 0 < D) :
    ∀ᶠ Y : ℝ in atTop, ∀ (w : Residue.Ring D) (δ : ℝ) (Ω : Set Space),
      Y^(-0.00001:ℝ) ≤ δ → Shape L J b d δ Ω →
      (∀ x ∈ primes t Ω Y D w, Y^2 < nval x) →
      ((primes t Ω Y D w).card:ℝ) * log (Y^4) ≤
        2.001 * vol Ω * Y^4 / ((phiK D:ℝ) * dedekindZeta_residue K) := by
  have h := shape_sieve (L:=L) (α:=1.9993) (β:=1.9994) (γ:=0.9998)
    (μ:=0.000001) ht hJ hb hd (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [h,(tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.000001)).eventually
    (eventually_ge_atTop (Supply.period D:ℝ)),eventually_ge_atTop (1:ℝ)] with Y hY hM h₁
  intro w δ Ω hδ hs hn
  have hy := zero_lt_one.trans_le h₁
  have hp : (Supply.period D:ℝ) ≤ (Y^(0.000001:ℝ))^4 :=
    le_trans hM (le_self_pow₀ (one_le_rpow h₁ (by norm_num)) (by norm_num))
  have hh := hY (modulus D) (modulus_ne hD) hp δ Ω hδ hs w (primes t Ω Y D w) (by
    intro x hx
    have hnx := hn x hx
    obtain ⟨hmem,hg,hu⟩ := (mem_primes ht hs.bounded hy).mp hx
    refine ⟨hmem,hu,hg,lt_of_le_of_lt ?_ hnx⟩
    rw [← rpow_natCast Y 2]
    exact rpow_le_rpow_of_exponent_le h₁ (by norm_num))
  rw [sievePhi_main hD] at hh
  rw [log_pow,Nat.cast_ofNat,mul_assoc (2.001:ℝ)]
  refine sharp_arith (by exact_mod_cast phi_pos hD) (dedekindZeta_residue_pos K) ?_ hh
  unfold vol
  positivity

end Qrt2.Sieve
end
