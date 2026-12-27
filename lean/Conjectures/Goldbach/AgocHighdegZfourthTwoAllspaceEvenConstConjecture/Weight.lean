import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.PairLaw
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.IdealPrimeTheorem

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the pure quartic ring from TestProbability in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

open NumberField CMGold Finset
open scoped Classical BigOperators
noncomputable section
namespace Qrt2.Semi
open Qrt2.Field Qrt2.Sieve

private def cost (d : Finset (Ideal O)) : ℝ := ∏ P ∈ d, selCost P

lemma selWeight_no_hit {A B : Finset (Ideal O)} {D : ℕ}
    (hp : ∀ P ∈ A, Prime P) (hD : 1 ≤ D)
    (hn : ∀ d ∈ selPack A D, ∀ P ∈ d, P ∉ B) :
    selWeight A D B = 1 := by
  unfold selWeight
  rw [div_eq_iff (zero_lt_one.trans_le (selG_ge_one hp hD)).ne', one_mul]
  exact sum_congr rfl fun d hd => prod_congr rfl fun P hP => by
    simp [selAtom, hn d hd P hP]

lemma selWeight_one_hit {A B : Finset (Ideal O)} {D : ℕ} {P : Ideal O}
    (hp : ∀ Q ∈ A, Prime Q) (hD : 1 ≤ D) (hP : P ∈ A)
    (hD' : D < P.absNorm * P.absNorm)
    (hn : ∀ d ∈ selPack A D, ∀ Q ∈ d, Q ∈ B ↔ Q = P) :
    selWeight A D B = 1 - (1 + selCost P) * selG A (D/P.absNorm) / selG A D := by
  have hpos : 0 < P.absNorm := absNorm_pos (hp P hP).ne_zero
  have hsmall : D/P.absNorm < P.absNorm := (Nat.div_lt_iff_lt_mul hpos).mpr hD'
  have hnone {d} (hd : d ∈ selPack A (D/P.absNorm)) : P ∉ d :=
    fun h => hsmall.not_ge (period_mem_le hp hd h)
  have herase {d} (hd : d ∈ selPack A D) (hm : P ∈ d) :
      d.erase P ∈ selPack A (D/P.absNorm) := by
    refine pack_mem.mpr ⟨(erase_subset _ _).trans (pack_mem.mp hd).1, ?_⟩
    rw [Nat.le_div_iff_mul_le hpos, period, prod_erase_mul _ _ hm]
    exact (pack_mem.mp hd).2
  have hinsert {d} (hd : d ∈ selPack A (D/P.absNorm)) :
      insert P d ∈ selPack A D := by
    refine pack_mem.mpr ⟨insert_subset_iff.mpr ⟨hP, (pack_mem.mp hd).1⟩, ?_⟩
    rw [period, prod_insert (hnone hd), mul_comm]
    exact (Nat.le_div_iff_mul_le hpos).mp (pack_mem.mp hd).2
  have hsum : (∑ d ∈ (selPack A D).filter (fun d => P ∈ d), cost (d.erase P)) =
      selG A (D/P.absNorm) := by
    unfold selG
    refine sum_bij (fun d _ => d.erase P) (fun d hd => herase (mem_filter.mp hd).1
      (mem_filter.mp hd).2) ?_ ?_ (fun _ _ => rfl)
    · intro d hd e he h
      rw [← insert_erase (mem_filter.mp hd).2, h, insert_erase (mem_filter.mp he).2]
    · intro d hd
      exact ⟨insert P d, mem_filter.mpr ⟨hinsert hd, mem_insert_self _ _⟩,
        by simp [hnone hd]⟩
  have hbasis (d) (hd : d ∈ selPack A D) :
      selBasis d B = cost d - if P ∈ d then (1 + selCost P) * cost (d.erase P) else 0 := by
    by_cases hm : P ∈ d
    · rw [ite_eq_left hm]
      have hPB : P ∈ B := (hn d hd P hm).mpr rfl
      have hx : selBasis d B = -cost (d.erase P) := by
        rw [selBasis, ← prod_erase_mul _ _ hm, selAtom, ite_eq_left hPB, mul_neg_one]
        congr 1
        exact prod_congr rfl fun Q hQ => by
          have hne := (mem_erase.mp hQ).1
          simp [selAtom, (hn d hd Q (mem_of_mem_erase hQ)).not.mpr hne]
      rw [hx]
      have hc : cost d = cost (d.erase P) * selCost P := (prod_erase_mul _ _ hm).symm
      rw [hc]
      ring
    · rw [ite_eq_right hm, sub_zero]
      exact prod_congr rfl fun Q hQ => by
        have hne : Q ≠ P := fun h => hm (h ▸ hQ)
        simp [selAtom, (hn d hd Q hQ).not.mpr hne]
  have hG := zero_lt_one.trans_le (selG_ge_one hp hD)
  rw [selWeight, sum_congr rfl hbasis, sum_sub_distrib, ← sum_filter, ← mul_sum, hsum, sub_div,
    show (∑ d ∈ selPack A D, cost d) = selG A D from rfl, div_self hG.ne']

lemma selG_enlarge {A J : Finset (Ideal O)} {D W P : ℕ} (hp : ∀ Q ∈ A, Prime Q)
    (hJ : J ⊆ A) (hW : ∀ Q ∈ J, W < Q.absNorm)
    (hP : ∀ Q ∈ J, Q.absNorm ≤ P) (hWP : W * P ≤ D) (hWD : W ≤ D) :
    (1 + ∑ Q ∈ J, selCost Q) * selG A W ≤ selG A D := by
  let S := selPack A W
  let f (x : Finset (Ideal O) × Ideal O) := insert x.2 x.1
  let U := (S ×ˢ J).image f
  have hne {s} (hs : s ∈ S) {Q} (hQ : Q ∈ J) : Q ∉ s :=
    fun h => (hW Q hQ).not_ge (period_mem_le hp hs h)
  have hUS : Disjoint S U := by
    rw [Finset.disjoint_left]
    intro s hs hu
    obtain ⟨⟨d,Q⟩,hd,rfl⟩ := mem_image.mp hu
    exact hne hs (mem_product.mp hd).2 (mem_insert_self _ _)
  have hinj : Set.InjOn f (↑(S ×ˢ J)) := by
    rintro ⟨s,Q⟩ hs ⟨d,R⟩ hd he
    have hs' := mem_product.mp hs
    have hd' := mem_product.mp hd
    change insert Q s = insert R d at he
    have he' : Q = R := by
      apply (mem_insert.mp (he ▸ mem_insert_self Q s)).resolve_right (hne hd'.1 hs'.2)
    subst R
    have hh := congrArg (fun e : Finset (Ideal O) => e.erase Q) he
    simp [hne hs'.1 hs'.2, hne hd'.1 hd'.2] at hh
    subst d
    rfl
  have hsub : S ∪ U ⊆ selPack A D := by
    intro s hs
    rcases mem_union.mp hs with hd | hu
    · exact pack_mem.mpr ⟨(pack_mem.mp hd).1, (pack_mem.mp hd).2.trans hWD⟩
    obtain ⟨⟨d,Q⟩,hd,rfl⟩ := mem_image.mp hu
    obtain ⟨hd,hQ⟩ := mem_product.mp hd
    refine pack_mem.mpr ⟨insert_subset_iff.mpr ⟨hJ hQ, (pack_mem.mp hd).1⟩, ?_⟩
    change (∏ Q ∈ insert Q d, Q.absNorm) ≤ D
    rw [prod_insert (hne hd hQ), mul_comm]
    exact (Nat.mul_le_mul (pack_mem.mp hd).2 (hP Q hQ)).trans hWP
  have hsum : ∑ s ∈ U, cost s = (∑ Q ∈ J, selCost Q) * selG A W := by
    change (∑ s ∈ (S ×ˢ J).image f, cost s) = _
    rw [sum_image hinj, sum_product]
    calc
      _ = ∑ s ∈ S, (∑ Q ∈ J, selCost Q) * cost s := by
        refine sum_congr rfl fun s hs => ?_
        rw [sum_mul]
        exact sum_congr rfl fun Q hQ => prod_insert (hne hs hQ)
      _ = _ := by rw [← mul_sum]; rfl
  calc
    _ = ∑ s ∈ S ∪ U, cost s := by
      rw [sum_union hUS, hsum, add_mul, one_mul]
      rfl
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun s hs _ =>
      prod_nonneg fun Q hQ => (selCost_pos (hp Q ((pack_mem.mp hs).1 hQ))).le

lemma selWeight_half {A B J : Finset (Ideal O)} {D : ℕ} {P : Ideal O}
    (hp : ∀ Q ∈ A, Prime Q) (hD : 1 ≤ D) (hP : P ∈ A)
    (hlarge : 21 ≤ P.absNorm) (hD' : D < P.absNorm * P.absNorm)
    (hn : ∀ d ∈ selPack A D, ∀ Q ∈ d, Q ∈ B ↔ Q = P) (hJ : J ⊆ A)
    (hW : ∀ Q ∈ J, D/P.absNorm < Q.absNorm)
    (hJP : ∀ Q ∈ J, Q.absNorm ≤ P.absNorm)
    (hcost : (1.14:ℝ) ≤ ∑ Q ∈ J, selCost Q) :
    (1/2:ℝ) ≤ selWeight A D B := by
  rw [selWeight_one_hit hp hD hP hD' hn, le_sub_comm, div_le_iff₀
    (zero_lt_one.trans_le (selG_ge_one hp hD))]
  have hg := selG_enlarge hp hJ hW hJP (Nat.div_mul_le_self _ _) (Nat.div_le_self _ _)
  have hw : 0 ≤ selG A (D/P.absNorm) := sum_nonneg fun d hd =>
    prod_nonneg fun Q hQ => (selCost_pos (hp Q ((pack_mem.mp hd).1 hQ))).le
  have hl : (21:ℝ) ≤ P.absNorm := by exact_mod_cast hlarge
  have hc : selCost P ≤ 1 / 20 := by
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [hl])
  have hj : 1 + selCost P ≤ (1 - (1/2:ℝ)) * (1 + ∑ Q ∈ J, selCost Q) := by linarith
  exact (mul_le_mul_of_nonneg_right hj hw).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hg (by norm_num))

end Qrt2.Semi

end
end

section

/-!
Summation by parts for the one-degree prime ideals. The fixed
band used for the lower bound on the cutoff weight has ratio 39/11.
-/
open Finset Filter NumberField CMGold Real
open scoped Classical BigOperators Topology
noncomputable section
namespace Qrt2.Semi
open Qrt2.Field Fejer

private def degreeSet (n : ℕ) :=
  (idealBall K n).filter fun I => I.absNorm.Prime

private def primeMass (n : ℕ) := ∑ I ∈ degreeSet n, 1 / (I.absNorm:ℝ)
private def boundaryMass (n : ℕ) := ((degreeSet n).card:ℝ) / n
private def innerMass (n : ℕ) := primeMass n - boundaryMass n

private lemma degreeSet_sub {m n : ℕ} (h : m ≤ n) : degreeSet m ⊆ degreeSet n := by
  intro p hp
  obtain ⟨hp,hprime⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_idealBall.mpr ⟨(mem_idealBall.mp hp).1,
    (mem_idealBall.mp hp).2.trans h⟩,hprime⟩

private lemma mass_step (n : ℕ) (hn : 0 < n) :
    innerMass (n+1) - innerMass n = ((degreeSet n).card:ℝ) / n / (n+1) := by
  have hs := degreeSet_sub (Nat.le_succ n)
  have he (p) (hp : p ∈ degreeSet (n+1) \ degreeSet n) :
      1 / (p.absNorm:ℝ) = 1 / ((n:ℝ)+1) := by
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
    obtain ⟨ha,hp⟩ := mem_filter.mp ha
    obtain ⟨hu,hv⟩ := mem_idealBall.mp ha
    have hne : n < p.absNorm := lt_of_not_ge fun hh =>
      hb (mem_filter.mpr ⟨mem_idealBall.mpr ⟨hu,hh⟩,hp⟩)
    rw [show p.absNorm = n+1 by omega,Nat.cast_add,Nat.cast_one]
  have hc : ((degreeSet (n+1) \ degreeSet n).card:ℝ) + (degreeSet n).card =
      (degreeSet (n+1)).card := by exact_mod_cast card_sdiff_add_card_eq_card hs
  unfold innerMass primeMass boundaryMass
  rw [← sum_sdiff hs,sum_congr rfl he,sum_const,nsmul_eq_mul,← hc,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

private lemma loglog_step {u : ℝ} (hu : 1 < u) :
    log (log (u+1)) - log (log u) ≤ 1/u/log u := by
  have h₀ : 0 < u := zero_lt_one.trans hu
  have h₁ := log_pos hu
  have h₂ := log_pos (show 1 < u+1 by linarith)
  rw [← log_div h₂.ne' h₁.ne']
  refine (log_le_sub_one_of_pos (by positivity)).trans ?_
  have hh := log_le_sub_one_of_pos (div_pos (show 0 < u+1 by positivity) h₀)
  rw [log_div (by positivity) h₀.ne'] at hh
  rw [div_sub_one h₁.ne']
  exact div_le_div_of_nonneg_right (hh.trans_eq (by field_simp; ring)) h₁.le

private lemma mass_estimates :
    ∀ᶠ n : ℕ in atTop,
      0.98 * (log (log ((n:ℝ)+1)) - log (log n)) ≤ innerMass (n+1) - innerMass n ∧
      boundaryMass n ≤ 0.01 := by
  have hp := (MaynardIdealAnalytic.degree_one_prime_ideal_theorem K).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hp.eventually (lt_mem_nhds (by norm_num : (0.99:ℝ)<1)),
    hp.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2)),eventually_ge_atTop 100,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop 200)] with n hl hu hn hlog
  simp only [Function.comp_apply,Nat.floor_natCast] at hl hu hlog
  change 0.99 < ((degreeSet n).card:ℝ) * log n / n at hl
  change ((degreeSet n).card:ℝ) * log n / n < 2 at hu
  have hn' : 100 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n:ℝ) := by linarith
  have h₁ : 0 < log n := by linarith
  rw [lt_div_iff₀ hn₀] at hl
  constructor
  · rw [mass_step n (by omega)]
    refine (mul_le_mul_of_nonneg_left (loglog_step (by linarith : 1 < (n:ℝ)))
      (by norm_num : (0:ℝ) ≤ 0.98)).trans ?_
    field_simp
    linarith only [hl,hn']
  unfold boundaryMass
  rw [mul_div_right_comm] at hu
  exact le_of_mul_le_mul_right (by linarith only [hu,hlog]) h₁

private lemma partial_sum {m n : ℕ} (hmn : m ≤ n)
    (hh : ∀ k : ℕ, m ≤ k →
      0.98 * (log (log ((k:ℝ)+1)) - log (log k)) ≤ innerMass (k+1) - innerMass k ∧
      boundaryMass k ≤ 0.01) :
    0.98 * (log (log n) - log (log m)) - 0.01 ≤ primeMass n - primeMass m := by
  have hb : 0.98 * (log (log n) - log (log m)) ≤ innerMass n - innerMass m := by
    induction n,hmn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [Nat.cast_add,Nat.cast_one]
      linarith only [ih,(hh n hn).1]
  have hnn : 0 ≤ boundaryMass n := by unfold boundaryMass; positivity
  unfold innerMass at hb
  linarith only [hb,hnn,(hh m le_rfl).2]


private lemma log_ratio : (1.2:ℝ) ≤ log 3.5 := by
  have h := log_le_sub_one_of_pos (by norm_num : 0 < (4:ℝ)/3.5)
  rw [log_div (by norm_num) (by norm_num),
    show (4:ℝ) = 2*2 by norm_num,log_mul (by norm_num) (by norm_num)] at h
  linarith only [h,Real.log_two_gt_d9]

theorem lower_band_real :
    ∀ᶠ L : ℝ in atTop, (1.15:ℝ) ≤
      ∑ p ∈ Seven.oneDegreeBand K (0.11*L) (0.39*L), 1/(p.absNorm:ℝ) := by
  obtain ⟨m₀,h₀⟩ := eventually_atTop.mp mass_estimates
  have ht : Tendsto (fun L : ℝ => ⌊exp (0.11*L)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_exp_atTop.comp
      (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<0.11)))
  have hu : Tendsto (fun L : ℝ => 0.39*L) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [ht.eventually (eventually_ge_atTop m₀), ht.eventually (eventually_gt_atTop 1),
    hu.eventually (Sieve.floor_exp_log_lower (by norm_num : (0.99:ℝ)<1)),
    eventually_gt_atTop (0:ℝ)] with L hm₀ hm hn hl
  let m := ⌊exp (0.11*L)⌋₊
  let n := ⌊exp (0.39*L)⌋₊
  change 1 < m at hm
  change 0.99 * (0.39*L) ≤ log n at hn
  have hmn : m ≤ n := Nat.floor_mono (exp_le_exp.mpr (by linarith))
  have hm' : 1 < (m:ℝ) := by exact_mod_cast hm
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hm.trans_le hmn
  have hmax : log m ≤ 0.11*L := (log_le_iff_le_exp (by linarith)).mpr
    (Nat.floor_le (exp_pos _).le)
  have hgap : 1.2 ≤ log (log n) - log (log m) := by
    rw [← log_div (log_pos hn').ne' (log_pos hm').ne']
    exact log_ratio.trans (log_le_log (by norm_num) ((le_div_iff₀ (log_pos hm')).mpr
      (by linarith only [hl,hmax,hn])))
  have h := partial_sum hmn (fun k hk => h₀ k (le_trans hm₀ hk))
  change 1.15 ≤ ∑ p ∈ degreeSet n \ degreeSet m, 1 / (p.absNorm:ℝ)
  rw [sum_sdiff_eq_sub (degreeSet_sub hmn)]
  unfold primeMass at h
  linarith only [h,hgap]

theorem lower_band :
    ∀ᶠ T : ℕ in atTop, (1.15:ℝ) ≤
      ∑ p ∈ Seven.oneDegreeBand K (0.11*logSize T) (0.39*logSize T), 1/(p.absNorm:ℝ) :=
  logSize_lim.eventually lower_band_real

end Qrt2.Semi

end
end

section

open NumberField CMGold Finset Filter Real
open scoped Classical BigOperators
noncomputable section
namespace Qrt2.Semi
open Qrt2.Field Qrt2.Supply Qrt2.Orders Qrt2.Fejer Qrt2.Sieve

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
      (eventually_ge_atTop ((Supply.period (mainModulus R):ℝ)))] with T h
  intro Q hQ hM
  have hd := Ideal.absNorm_dvd_absNorm_of_le (Covers.above_le (mainModulus_pos R) hM)
  change Q.absNorm ∣ Supply.period (mainModulus R) at hd
  have hn : (Q.absNorm:ℝ) ≤ (Supply.period (mainModulus R):ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Supply.period_pos (mainModulus_pos R)) hd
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

private lemma generator_prime {a : Triple} (ha : good a) :
    Prime (Ideal.span {ofTriple a}) := by
  apply Seven.prime_of_prime_norm K
  rw [Ideal.absNorm_span_singleton, norm_eq]
  exact ha

private lemma generator_eq {a : Triple} (ha : good a) {Q : Ideal O} (hQ : Prime Q)
    (h : ofTriple a ∈ Q) : Q = Ideal.span {ofTriple a} := by
  have ha' := generator_prime ha
  exact ((Ideal.isPrime_of_prime ha').isMaximal ha'.ne_zero).eq_of_le
    (Ideal.isPrime_of_prime hQ).ne_top (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h)) |>.symm

private lemma product_avoids {a b : Triple} (ha : good a) (hb : good b) {Q : Ideal O}
    (hQ : Prime Q) (hQa : Q.absNorm < nval a) (hQb : Q.absNorm < nval b) :
    ofTriple (prod a b) ∉ Q := by
  rw [ofTriple_mul, (Ideal.isPrime_of_prime hQ).mul_mem_iff_mem_or_mem]
  exact not_or.mpr ⟨avoids_small_prime hQ ha hQa, avoids_small_prime hQ hb hQb⟩

private lemma product_hit {A B : Finset (Ideal O)} {D : ℕ} {a b : Triple}
    (hp : ∀ Q ∈ A, Prime Q) (ha : good a) (hb : good b) (hD : D < nval b)
    (hB : B = hitPrimes A (ofTriple (prod a b))) {d : Finset (Ideal O)} (hd : d ∈ selPack A D)
    {Q : Ideal O} (hQ : Q ∈ d) :
    Q ∈ B ↔ Q = Ideal.span {ofTriple a} := by
  subst B
  have hQA := (pack_mem.mp hd).1 hQ
  have hqp := hp Q hQA
  have hno := avoids_small_prime hqp hb ((period_mem_le hp hd hQ).trans_lt hD)
  rw [hitPrimes, mem_filter, ofTriple_mul, (Ideal.isPrime_of_prime hqp).mul_mem_iff_mem_or_mem,
    and_iff_right hQA, or_iff_left hno]
  exact ⟨generator_eq ha hqp, fun h => h ▸ Ideal.subset_span (Set.mem_singleton _)⟩

theorem weight_late {ζ τ : ℝ} (hτ : 0 < τ) (hτ' : τ < 0.01) :
    ∀ᶠ R : ℕ in atTop, orderLoss R ζ 0.0001 →
      ∀ᶠ T : ℕ in atTop, ∀ {N : ℕ} [NeZero N], 32*T < N →
      ∀ a b : Triple, good a → good b →
      (T:ℝ)^(1.60:ℝ) ≤ mass a → mass a ≤ (T:ℝ)^(1.76:ℝ) →
      (T:ℝ)^(2.24:ℝ) ≤ mass b → prod a b ∈ box3 T →
      SievePair.sigma N R T ζ (Edge.reduce N (prod a b)) = (SievePair.density R T ζ)⁻¹ ∧
      1/2 ≤ SievePair.weight N R T ζ (1-τ) (Edge.reduce N (prod a b)) := by
  apply Eventually.of_forall
  intro R hloss
  filter_upwards [eventually_ge_atTop (21:ℕ), lower_band, band_away R, small_power,
    logSize_lim.eventually smoothed_small] with T ht hband haway hsmall hsmooth
  intro N hn hN a b ha hb ha₁ _ hb₁ hprod
  let A := SievePair.rough R T ζ
  let B := hitPrimes A (ofTriple (prod a b))
  let J := (band T).filter (goodAt R ζ)
  let D := selLevel (1-τ) T
  let P := Ideal.span {ofTriple a}
  have ht₂ : 2 ≤ T := by omega
  have ht' : 1 < (T:ℝ) := by exact_mod_cast (show 1 < T by omega)
  have hlower : (P.absNorm:ℝ) = mass a := by
    change ((Ideal.span {ofTriple a}).absNorm:ℝ) = mass a
    rw [Ideal.absNorm_span_singleton, norm_eq, mass, nval]
  have hhp (Q) (hQ : Q ∈ A) := SievePair.rough_prime Q hQ
  have hd : 1 ≤ D := SievePair.level_pos ht₂ (by linarith)
  have hd' : (D:ℝ) ≤ (T:ℝ)^(2.0:ℝ) := level_power ht₂ (by linarith)
  have hdb : D < nval b := by
    have h : (D:ℝ) < ((nval b:ℕ):ℝ) := hd'.trans_lt
      ((rpow_lt_rpow_of_exponent_lt ht' (by norm_num : (2.0:ℝ) < 2.24)).trans_le hb₁)
    exact_mod_cast h
  have hbox : prod a b ∈ box3 (5*T:ℝ) :=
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

end Qrt2.Semi

end
end

section

/-! A semiprime witness with a single density constant for every sufficiently large modulus. -/

noncomputable section
namespace Qrt2.Semi

theorem supply {t d : ℝ} {Ω : Set Space} (ht : Fejer.Root t) (h : GoodWindow t d Ω) :
    ∃ C : ℝ, 0 < C ∧ SupplyResult t d Ω C := by
  apply supply_of_weight ht h
  intro τ hτ ζ _
  exact weight_late hτ.1 (by linarith only [hτ.2])

end Qrt2.Semi

end
end
