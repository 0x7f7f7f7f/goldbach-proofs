import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.ProductOutput
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.IdealPrimeTheorem

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the pure quartic seven development of the Goldbach mini-fleet
-- in gb_agoc_cayley_eis_twin_acct1.
-- Adapted from @dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture
-- (2e79e8c715). Source notices for Seven and Twenty are retained.

section

open NumberField CMGold Finset
open scoped Classical BigOperators
noncomputable section
namespace Quartic7.Semi
open Quartic7.Field Quartic7.Sieve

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

end Quartic7.Semi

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
namespace Quartic7.Semi
open Quartic7.Field Fejer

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

end Quartic7.Semi

end
end
