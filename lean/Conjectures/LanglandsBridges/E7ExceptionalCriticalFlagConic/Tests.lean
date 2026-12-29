import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Data
import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Skew
import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Grading

noncomputable section
open scoped Classical
namespace EFC

variable {K : Type} [Field K] {S : Finset L} {n : Space K} {a b : L}

private theorem first_coord (hn : top n) (ha : Rt a) (hb : Rt b) :
    coord (ad n (rv K a)) b = -(sign K a (b - a) * coord n (b - a)) := by
  rw [ad_rv_right n ha, coord_neg, coord_rootOp _ _ hb, hn.1, charge_zero, neg_zero,
    ite_self, zero_add]

private theorem first_nonneg (hn : top n) (ha : Rt a) (h₆ : -1 ≤ a 6)
    (b : L) (hb : b 6 < 0) : coord (ad n (rv K a)) b = 0 := by
  by_cases hr : Rt b
  · have he : ¬ out (b - a) := by
      rintro ⟨_, h⟩
      rw [Pi.sub_apply] at h
      omega
    rw [first_coord hn ha hr, hn.2 _ he, mul_zero, neg_zero]
  · exact coord_not _ hr

private theorem bracket_coord_zero (hn : top n) {v : Space K}
    (hv : ∀ c : L, c 6 < 0 → coord v c = 0) (hb : Rt b) (h₆ : b 6 ≤ 0) :
    coord (ad n v) b = 0 := by
  rw [ad, hn.1, torOp_zero, zero_add, LinearMap.sum_apply, coord_sum]
  refine Finset.sum_eq_zero ?_
  rintro ⟨a, ha⟩ _
  change coord ((n.2 ⟨a,ha⟩ • rootOp K a) v) b = 0
  rw [LinearMap.smul_apply, coord_smul, ← coord_rt n ha]
  by_cases he : out a
  · have hd := he.2
    have hne : b ≠ a := by rintro rfl; omega
    have hneg : (b - a) 6 < 0 := by rw [Pi.sub_apply]; omega
    rw [coord_rootOp _ _ hb, ite_eq_right hne, hv _ hneg, mul_zero, zero_add, mul_zero]
  · rw [hn.2 _ he, zero_mul]

private theorem exp_coord (hn : top n) (ha : Rt a) (ha₆ : -1 ≤ a 6)
    (hb : Rt b) (hb₆ : b 6 ≤ 0) :
    coord (expAct n (rv K a)) b =
      (if b = a then 1 else 0) - sign K a (b - a) * coord n (b - a) := by
  rw [expAct, coord_add, coord_add, coord_smul,
    bracket_coord_zero hn (first_nonneg hn ha ha₆) hb hb₆, mul_zero, add_zero,
    coord_rv K _ hb, first_coord hn ha hb, ← sub_eq_add_neg]

private theorem exp_neg (hn : top n) (ha : Rt a) (ha₆ : -1 ≤ a 6) (hb : out b) :
    coord (expAct n (rv K a)) (-b) = if -b = a then 1 else 0 := by
  have hd := hb.2
  have he : ¬ out (-b - a) := by
    rintro ⟨_, h⟩
    rw [Pi.sub_apply, Pi.neg_apply] at h
    omega
  rw [exp_coord hn ha ha₆ (rt_neg hb.1) (by rw [Pi.neg_apply, hd]; omega),
    hn.2 _ he, mul_zero, sub_zero]

private theorem point_sum (hS : table S) (l : L → K) (hn : top n) :
    (∑ a ∈ S, l a * coord (point n) (-a)) = l theta := by
  have ho : out theta := by unfold out; decide +kernel
  rw [Finset.sum_eq_single_of_mem theta ((hS theta).mpr ho)]
  · rw [point, start, exp_neg hn (rt_neg ho.1) (by decide +kernel) ho, ite_eq_left rfl, mul_one]
  · intro a ha he
    rw [point, start, exp_neg hn (rt_neg ho.1) (by decide +kernel) ((hS a).mp ha),
      ite_eq_right (neg_injective.ne he), mul_zero]

private theorem point_simple (hn : top n) (i : Fin 6) :
    coord (point n) (e i.castSucc) = 0 := by
  have ht : Rt (-theta) := by decide +kernel
  have he : ∀ j : Fin 6, e j.castSucc 6 ≤ 0 ∧ e j.castSucc ≠ -theta ∧
      ¬ Rt (e j.castSucc - -theta) := by decide +kernel
  obtain ⟨h₆, hne, hnr⟩ := he i
  rw [point, start, exp_coord hn ht (by decide +kernel) (rt_e _) h₆, ite_eq_right hne,
    coord_not n hnr, mul_zero, sub_zero]

theorem zeroTest_point (hS : table S) (l : L → K) (hn : top n) :
    zeroTest S l (point n) = l theta := by
  rw [zeroTest, point_sum hS l hn, Finset.sum_eq_zero (fun i _ => point_simple hn i), zero_add]

theorem jet_point (hS : table S) (u : L → K) (d : K) (hn : top n) :
    jet S u d (point n) = d * coord n low + u theta := by
  have ht : Rt (-theta) := by decide +kernel
  have hb : Rt (-beta) := by decide +kernel
  have he : -beta - -theta = low := by decide +kernel
  have hs : sign K (-theta) low = -1 := by
    rw [sign, ite_eq_right (by decide +kernel)]
  rw [jet, point_sum hS u hn, point, start,
    exp_coord hn ht (by decide +kernel) hb (by decide +kernel), he,
    ite_eq_right (by decide +kernel : -beta ≠ -theta), hs, neg_one_mul, sub_neg_eq_add, zero_add]

theorem jet_beta (hS : table S) (u : L → K) (d : K) (hn : top n) :
    jet S u d (expAct n (rv K (-beta))) = d := by
  have hb : Rt (-beta) := by decide +kernel
  have hd : -1 ≤ (-beta) 6 := by decide +kernel
  have hsum : (∑ a ∈ S, u a * coord (expAct n (rv K (-beta))) (-a)) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro a ha
    have ho := (hS a).mp ha
    have hne : a ≠ beta := by
      rintro rfl
      exact (by unfold out; decide +kernel : ¬ out beta) ho
    rw [exp_neg hn hb hd ho, ite_eq_right (neg_injective.ne hne), mul_zero]
  rw [jet, hsum, add_zero, exp_coord hn hb hd hb (by decide +kernel), ite_eq_left rfl, sub_self,
    hn.2 _ (by unfold out; decide +kernel : ¬ out 0), mul_zero, sub_zero, mul_one]

private theorem test_last_top (K : Type) [Field K] : top (last K) :=
  top_rv K ⟨rt_e 6, by decide +kernel⟩

theorem expAct_last (hn : top n) : expAct n (last K) = last K := by
  rw [expAct, ad_top hn (test_last_top K), map_zero, smul_zero, add_zero, add_zero]

theorem last_center (hS : table S) (l : L → K) : ad (A S l) (last K) = 0 := by
  rw [A, ad_add, LinearMap.add_apply, ad_top (top_rad hS l) (test_last_top K), add_zero,
    f, ad_sum, LinearMap.sum_apply]
  have he : ∀ j : Fin 6, e 6 ≠ - -e j.castSucc ∧ ¬ Rt (-e j.castSucc + e 6) :=
    by decide +kernel
  refine Finset.sum_eq_zero ?_
  intro i _
  have hr := rt_neg (rt_e i.castSucc)
  rw [last, ad_rv K hr, rootOp_rv K hr (rt_e 6), ite_eq_right (he i).1, ite_eq_right (he i).2]

end EFC
