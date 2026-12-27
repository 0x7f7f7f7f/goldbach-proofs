import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.WeightBand

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the pure quartic seven development of the Goldbach mini-fleet
-- in gb_agoc_cayley_eis_twin_acct1.
-- Adapted from @dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture
-- (2e79e8c715). Source notices for Seven and Twenty are retained.

section

open NumberField CMGold Finset Filter Real
open scoped Classical BigOperators
noncomputable section
namespace Quartic7.Semi
open Quartic7.Field Quartic7.Supply Quartic7.Orders Quartic7.Fejer Quartic7.Sieve

private def band (T : ℕ) := Seven.oneDegreeBand K (0.11*logSize T) (0.39*logSize T)

private lemma exp_scaled {T : ℕ} (ht : 0 < T) (a : ℝ) :
    exp (a * logSize T) = (T:ℝ) ^ (4*a) := by
  rw [logSize, rpow_def_of_pos (Nat.cast_pos.mpr ht)]
  congr 1
  ring

private lemma small_power : ∀ᶠ T : ℕ in atTop,
    exp ((logSize T)^(0.65:ℝ)) ≤ (T:ℝ)^(0.40:ℝ) := by
  filter_upwards [eventually_gt_atTop (0:ℕ), logSize_lim.eventually
    (cost_power (show (0.65:ℝ) < 1 by norm_num) 10)] with T hT h
  have heq : (4:ℝ)*0.1 = 0.40 := by norm_num
  rw [rpow_one] at h
  rw [← heq, ← exp_scaled hT]
  exact exp_le_exp.mpr (by linarith)

private lemma level_power {T : ℕ} (ht : 2 ≤ T) {a : ℝ} (ha : a ≤ 1) :
    (selLevel a T : ℝ) ≤ (T:ℝ)^(2.0:ℝ) := by
  refine (Nat.floor_le (exp_pos _).le).trans ?_
  rw [show (2.0:ℝ) = 4*0.5 by norm_num, ← exp_scaled (by omega)]
  apply exp_le_exp.mpr
  change a * logSize T / 2 ≤ 0.5 * logSize T
  have h := mul_le_mul_of_nonneg_right ha (logSize_pos ht).le
  linarith

private lemma band_bounds {T : ℕ} (ht : 2 ≤ T) {Q : Ideal O} (hQ : Q ∈ band T) :
    Q.absNorm.Prime ∧ (T:ℝ)^(0.44:ℝ) < Q.absNorm ∧ (Q.absNorm:ℝ) ≤ (T:ℝ)^(1.56:ℝ) := by
  have h := (Seven.mem_oneDegreeBand K).mp hQ
  rw [exp_scaled (by omega), exp_scaled (by omega),
    show (4:ℝ)*0.11 = 0.44 by norm_num, show (4:ℝ)*0.39 = 1.56 by norm_num] at h
  exact h

private lemma band_away (R : ℕ) : ∀ᶠ T : ℕ in atTop,
    ∀ Q ∈ band T, Q ∉ primesAbove (mainModulus R) := by
  filter_upwards [(tendsto_exp_atTop.comp (logSize_lim.const_mul_atTop
    (show (0:ℝ) < 0.11 by norm_num))).eventually
      (eventually_ge_atTop ((idx (mainModulus R):ℝ)))] with T h
  intro Q hQ hM
  have hd := Ideal.absNorm_dvd_absNorm_of_le (Covers.above_le (mainModulus_pos R) hM)
  rw [modulus_absNorm (mainModulus R)] at hd
  have hn : (Q.absNorm:ℝ) ≤ (idx (mainModulus R):ℝ) := by
    exact_mod_cast Nat.le_of_dvd (idx_pos (mainModulus_pos R)) hd
  exact ((Seven.mem_oneDegreeBand K).mp hQ).2.1.not_ge (hn.trans h)

private lemma good_band_cost {R T : ℕ} {ζ : ℝ}
    (hloss : orderLoss R ζ 0.0001) (hb : ∀ Q ∈ band T, Q ∉ primesAbove (mainModulus R))
    (hband : (1.15:ℝ) ≤ ∑ Q ∈ band T, 1 / (Q.absNorm:ℝ)) :
    (1.14:ℝ) ≤ ∑ Q ∈ (band T).filter (goodAt R ζ), selCost Q := by
  have hbad : (∑ Q ∈ (band T).filter (fun Q => ¬goodAt R ζ Q), 1 / (Q.absNorm:ℝ)) ≤ 0.0001 := by
    apply hloss
    intro Q hQ
    obtain ⟨hQ, hnot⟩ := mem_filter.mp hQ
    have hprime := ((Seven.mem_oneDegreeBand K).mp hQ).1
    exact ⟨hprime, hb Q hQ, lt_of_not_ge (fun h => hnot ⟨hprime, hb Q hQ,h⟩)⟩
  have hsum := sum_filter_add_sum_filter_not (s := band T) (p := goodAt R ζ)
    (f := fun Q => 1 / (Q.absNorm:ℝ))
  have hle : (∑ Q ∈ (band T).filter (goodAt R ζ), 1 / (Q.absNorm:ℝ)) ≤
      ∑ Q ∈ (band T).filter (goodAt R ζ), selCost Q :=
    sum_le_sum fun Q hQ => inv_le_cost (mem_filter.mp hQ).2.prime
  linarith only [hbad, hsum, hband, hle]

private lemma generator_prime {a : Quad} (ha : good a) :
    Prime (Ideal.span {ofQuad a}) := by
  apply Seven.prime_of_prime_norm K
  rw [Ideal.absNorm_span_singleton, norm_eq]
  exact ha

private lemma generator_eq {a : Quad} (ha : good a) {Q : Ideal O} (hQ : Prime Q)
    (h : ofQuad a ∈ Q) : Q = Ideal.span {ofQuad a} := by
  have ha' := generator_prime ha
  exact ((Ideal.isPrime_of_prime ha').isMaximal ha'.ne_zero).eq_of_le
    (Ideal.isPrime_of_prime hQ).ne_top (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h)) |>.symm

private lemma product_avoids {a b : Quad} (ha : good a) (hb : good b) {Q : Ideal O}
    (hQ : Prime Q) (hQa : Q.absNorm < nval a) (hQb : Q.absNorm < nval b) :
    ofQuad (prod a b) ∉ Q := by
  rw [ofQuad_mul, (Ideal.isPrime_of_prime hQ).mul_mem_iff_mem_or_mem]
  exact not_or.mpr ⟨avoids_small_prime hQ ha hQa, avoids_small_prime hQ hb hQb⟩

private lemma product_hit {A B : Finset (Ideal O)} {D : ℕ} {a b : Quad}
    (hp : ∀ Q ∈ A, Prime Q) (ha : good a) (hb : good b) (hD : D < nval b)
    (hB : B = hitPrimes A (ofQuad (prod a b))) {d : Finset (Ideal O)} (hd : d ∈ selPack A D)
    {Q : Ideal O} (hQ : Q ∈ d) :
    Q ∈ B ↔ Q = Ideal.span {ofQuad a} := by
  subst B
  have hQA := (pack_mem.mp hd).1 hQ
  have hqp := hp Q hQA
  have hno := avoids_small_prime hqp hb ((period_mem_le hp hd hQ).trans_lt hD)
  rw [hitPrimes, mem_filter, ofQuad_mul, (Ideal.isPrime_of_prime hqp).mul_mem_iff_mem_or_mem,
    and_iff_right hQA, or_iff_left hno]
  exact ⟨generator_eq ha hqp, fun h => h ▸ Ideal.subset_span (Set.mem_singleton _)⟩

theorem weight_late {ζ τ : ℝ} (hτ : 0 < τ) (hτ' : τ < 0.01) :
    ∀ᶠ R : ℕ in atTop, orderLoss R ζ 0.0001 →
      ∀ᶠ T : ℕ in atTop, ∀ {N : ℕ} [NeZero N], 32*T < N →
      ∀ a b : Quad, good a → good b →
      (T:ℝ)^(1.60:ℝ) ≤ mass a → mass a ≤ (T:ℝ)^(1.76:ℝ) →
      (T:ℝ)^(2.24:ℝ) ≤ mass b → prod a b ∈ box4 T →
      SievePair.sigma N R T ζ (Edge.reduce N (prod a b)) = (SievePair.density R T ζ)⁻¹ ∧
      1/2 ≤ SievePair.weight N R T ζ (1-τ) (Edge.reduce N (prod a b)) := by
  apply Eventually.of_forall
  intro R hloss
  filter_upwards [eventually_ge_atTop (21:ℕ), lower_band, band_away R, small_power,
    logSize_lim.eventually smoothed_small] with T ht hband haway hsmall hsmooth
  intro N hn hN a b ha hb ha₁ _ hb₁ hprod
  let A := SievePair.rough R T ζ
  let B := hitPrimes A (ofQuad (prod a b))
  let J := (band T).filter (goodAt R ζ)
  let D := selLevel (1-τ) T
  let P := Ideal.span {ofQuad a}
  have ht₂ : 2 ≤ T := by omega
  have ht' : 1 < (T:ℝ) := by exact_mod_cast (show 1 < T by omega)
  have hlower : (P.absNorm:ℝ) = mass a := by
    change ((Ideal.span {ofQuad a}).absNorm:ℝ) = mass a
    rw [Ideal.absNorm_span_singleton, norm_eq, mass, nval]
  have hhp (Q) (hQ : Q ∈ A) := SievePair.rough_prime Q hQ
  have hd : 1 ≤ D := SievePair.level_pos ht₂ (by linarith)
  have hd' : (D:ℝ) ≤ (T:ℝ)^(2.0:ℝ) := level_power ht₂ (by linarith)
  have hdb : D < nval b := by
    have h : (D:ℝ) < ((nval b:ℕ):ℝ) := hd'.trans_lt
      ((rpow_lt_rpow_of_exponent_lt ht' (by norm_num : (2.0:ℝ) < 2.24)).trans_le hb₁)
    exact_mod_cast h
  have hbox : prod a b ∈ box4 (5*T:ℝ) :=
    box_mem.mpr ((box_mem.mp hprod).trans (by linarith [Nat.cast_nonneg (α:=ℝ) T]))
  constructor
  · rw [SievePair.sigma, SievePair.pull_val hN _ hbox]
    have hsm := hsmooth (SievePair.small R T ζ)
      (fun Q hQ => (SievePair.small_good Q hQ).prime) SievePair.small_upper
    refine hsm.exact_on _ (fun Q hQ => product_avoids ha hb (SievePair.small_good Q hQ).prime ?_ ?_)
    · have ha' : (Q.absNorm:ℝ) < (nval a:ℝ) :=
        ((SievePair.small_upper Q hQ).trans hsmall).trans_lt
          ((rpow_lt_rpow_of_exponent_lt ht' (by norm_num : (0.40:ℝ) < 1.60)).trans_le ha₁)
      exact_mod_cast ha'
    · have hb' : (Q.absNorm:ℝ) < (nval b:ℝ) :=
        ((SievePair.small_upper Q hQ).trans hsmall).trans_lt
          ((rpow_lt_rpow_of_exponent_lt ht' (by norm_num : (0.40:ℝ) < 2.24)).trans_le hb₁)
      exact_mod_cast hb'
  rw [SievePair.weight, SievePair.pull_val hN _ hbox]
  change (1/2:ℝ) ≤ selWeight A D B
  have hit (d) (hd : d ∈ selPack A D) (Q) (hQ : Q ∈ d) : Q ∈ B ↔ Q = P :=
    product_hit hhp ha hb hdb rfl hd hQ
  by_cases hP : P ∈ A
  · have h21 : 21 ≤ P.absNorm := by
      have hbase : (21:ℝ) ≤ T := by exact_mod_cast ht
      have hpw : (T:ℝ) ≤ (T:ℝ)^(1.60:ℝ) := by
        calc
          (T:ℝ) = (T:ℝ)^(1:ℝ) := (rpow_one _).symm
          _ ≤ _ := rpow_le_rpow_of_exponent_le ht'.le (by norm_num)
      exact_mod_cast hbase.trans (hpw.trans (ha₁.trans_eq hlower.symm))
    have hdl : D < P.absNorm * P.absNorm := by
      have hmul := mul_le_mul (ha₁.trans_eq hlower.symm) (ha₁.trans_eq hlower.symm)
        (rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)
      rw [← rpow_add (zero_lt_one.trans ht'), show (1.60:ℝ) + 1.60 = 3.20 by norm_num] at hmul
      exact_mod_cast hd'.trans_lt ((rpow_lt_rpow_of_exponent_lt ht'
        (by norm_num : (2.0:ℝ) < 3.20)).trans_le hmul)
    have hgap : ((D/P.absNorm:ℕ):ℝ) ≤ (T:ℝ)^(0.40:ℝ) := by
      have hP' : (0:ℝ) < P.absNorm := by exact_mod_cast (show 0 < P.absNorm by omega)
      apply le_of_mul_le_mul_right _ hP'
      calc
        _ ≤ (D:ℝ) := by exact_mod_cast Nat.div_mul_le_self D P.absNorm
        _ ≤ (T:ℝ) ^ (2.0:ℝ) := hd'
        _ = (T:ℝ)^(0.40:ℝ) * (T:ℝ)^(1.60:ℝ) := by
          rw [← rpow_add (zero_lt_one.trans ht')]; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left (ha₁.trans_eq hlower.symm) (by positivity)
    apply selWeight_half hhp hd hP h21 hdl hit (J := J)
    · intro Q hQ
      obtain ⟨hQ, hgood⟩ := mem_filter.mp hQ
      have h := band_bounds ht₂ hQ
      apply mem_roughPrimes.mpr
      refine ⟨hgood, ?_, ?_⟩
      · exact_mod_cast ((Nat.floor_le (exp_pos _).le).trans hsmall).trans_lt
          ((rpow_lt_rpow_of_exponent_lt ht' (by norm_num : (0.40:ℝ) < 0.44)).trans_le h.2.1.le)
      · exact_mod_cast h.2.2.trans ((rpow_le_rpow_of_exponent_le ht'.le
          (by norm_num : (1.56:ℝ) ≤ 2)).trans_eq (rpow_natCast (T:ℝ) 2))
    · intro Q hQ
      have h := band_bounds ht₂ (mem_filter.mp hQ).1
      exact_mod_cast hgap.trans_lt ((rpow_lt_rpow_of_exponent_lt ht'
        (by norm_num : (0.40:ℝ) < 0.44)).trans_le h.2.1.le)
    · intro Q hQ
      have h := band_bounds ht₂ (mem_filter.mp hQ).1
      exact_mod_cast h.2.2.trans ((rpow_le_rpow_of_exponent_le ht'.le
        (by norm_num : (1.56:ℝ) ≤ 1.60)).trans (ha₁.trans_eq hlower.symm))
    · exact good_band_cost hloss haway hband
  · rw [selWeight_no_hit hhp hd]
    · norm_num
    · intro d hd Q hQ hh
      exact hP ((hit d hd Q hQ).mp hh ▸ (pack_mem.mp hd).1 hQ)

end Quartic7.Semi

end
end

section

/-! A semiprime witness with a single density constant for every sufficiently large modulus. -/

noncomputable section
namespace Quartic7.Semi

theorem supply {t d : ℝ} {Ω : Set Space} (ht : t^4 = 7) (h : GoodWindow t d Ω) :
    ∃ C : ℝ, 0 < C ∧ SupplyResult t d Ω C := by
  apply supply_of_weight ht h
  intro τ hτ ζ _
  exact weight_late hτ.1 (by linarith only [hτ.2])

end Quartic7.Semi

end
end
