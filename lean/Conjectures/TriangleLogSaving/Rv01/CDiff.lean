import Conjectures.TriangleLogSaving.Rv01.CRemote

section PartAllMean
noncomputable section
namespace TriangleRv01.Rising
open Osc Finset
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {T l : ℝ} {a j : ℤ}

namespace Hall
lemma one_group (h : Hall S b T l) (ha : a ∈ tiers) :
    Mom (law K) 2 (fun x => ∑ i ∈ S.group b T (halfStep l) a, S.alignMean i T l x)
      (b.w 1150000) := by
  by_cases hh : a = 100000
  · subst a
    refine b.rows (by decide) (h.size_group ha _ (half_le h.freq)) (j := -1799960) ?_ (by decide)
    intro i hi
    have he := common_level (group_common hi)
    exact (h.bench (group_mem hi)).align_good (h.step (group_mem hi)) h.large h.freq
      h.low h.cap he.1 he.2
  have hx := (tiers_iff.mp ha).1
  refine b.rows (by decide) (h.size_group ha _ (half_le h.freq)) (j := a-1259950) ?_
    (by unfold tierSize;split <;> omega)
  intro i hi
  have he := common_level (group_common hi)
  exact (h.bench (group_mem hi)).align_rest (h.step (group_mem hi)) h.large h.freq
    h.low h.cap (by omega) he.1 he.2

lemma grouped_mean (h : Hall S b T l) :
    Mom (law K) 2 (fun x => ∑ i ∈ common S S b T (halfStep l) 2280000, S.alignMean i T l x)
      (b.w 1150001) := by
  have hm := b.rows (by decide : 1 ≤ 2) (tier_count h.fund.toRich)
    (fun _ ha => h.one_group ha) (k := 1150001) le_rfl
  exact hm.eq_ae (Filter.Eventually.of_forall fun x => group_sum S b T (halfStep l)
    (fun i => S.alignMean i T l x))

lemma all_mean (h : Hall S b T l) :
    Mom (law K) 2 (S.meanTotal T l (indices T)) (b.w 1160000) := by
  have hx := b.rows (by decide : 1 ≤ 2) (h.discard_pair (halfStep l) (half_le h.freq))
    (fun _ hi => h.tiny_mean hi) (k := 1150000) (by decide)
  have hh := (hx.add h.grouped_mean).weak (b.add (k := 1160000) (by decide) (by decide))
  simp only [sum_sdiff (common_sub S S b T (halfStep l) 2280000)] at hh
  exact (hh.eq_ae h.align_eq).halve

lemma lose_cell (h : Hall S b T l) (hj : j ∈ indices T \ S.keep b T) :
    Mom (law K) 2 (S.cellWave T l j) (b.w (-500000)) :=
  (h.bench (mem_sdiff.mp hj).1).omit (h.tiny hj) h.large h.freq

lemma kept_mean (h : Hall S b T l) :
    Mom (law K) 2 (S.meanTotal T l (S.keep b T)) (b.w 1170000) := by
  have hx := b.rows (by decide : 1 ≤ 2) h.discard (f := S.cellMean T l)
    (fun j hj => (h.lose_cell hj).reduce _) (k := 1150000) (by decide)
  have hy := (h.all_mean.sub hx).weak (b.add (k := 1170000) (by decide) (by decide))
  unfold Spec.meanTotal at *
  simp only [sum_sdiff_eq_sub (keep_sub S b T),sub_sub_cancel] at hy
  exact hy
end Hall
end TriangleRv01.Rising
end
end PartAllMean

section PartIpSum
noncomputable section
namespace TriangleRv01.Rising
open Osc
open MeasureTheory Finset
open scoped ComplexConjugate
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {T l A : ℝ} {s : Finset ℤ}

lemma Hall.corr_eq (h : Hall S b T l) :
    S.corrSum b T l =
      avgSq (S.waveTotal T l (S.keep b T)) - avgSq (S.meanTotal T l (S.keep b T)) := by
  have hw := avgSq_sum (s := S.keep b T) (fun _ hj => h.wave (keep_mem hj))
  have hm := avgSq_sum (s := S.keep b T) (fun _ hj => h.mean (keep_mem hj))
  unfold Spec.waveTotal Spec.meanTotal
  rw [hw,hm]
  simp only [Spec.corrSum,Spec.entry,Spec.correlation,corr,sum_sub_distrib]
  rfl
end TriangleRv01.Rising
end
end PartIpSum

section PartTotalCost
noncomputable section
namespace TriangleRv01.Rising
open Osc
open Finset
open PrimeRows (X)
variable {K : ℕ} {S U : Spec K} {b : Base} {T l : ℝ}

namespace Hall
lemma keep_ip (h : Hall S b T l) :
    ‖avgSq (S.waveTotal T l (S.keep b T)) - S.corrSum b T l‖ ≤ b.w 2340000 := by
  rw [h.corr_eq,sub_sub_cancel]
  exact h.kept_mean.avgSq.trans ((b.pow _ 2).trans_le (b.le (by decide)))

lemma kept_wave (h : Hall S b T l) :
    Mom (law K) 2 (S.waveTotal T l (S.keep b T)) (b.w 1201000) := by
  refine (h.waves (keep_sub S b T)).avgSq_make (b.nn _) ?_
  rw [b.pow]
  exact (norm_le_norm_sub_add _ _).trans (b.add_le h.keep_ip h.corr_size (by decide) (by decide))

lemma lose (h : Hall S b T l) :
    Mom (law K) 2 (fun x => S.waveTotal T l (indices T) x -
      S.waveTotal T l (S.keep b T) x) (b.w 1150000) := by
  have hx := b.rows (by decide : 1 ≤ 2) h.discard
    (fun j hj => h.lose_cell hj) (k := 1150000) (by decide)
  simpa only [Spec.waveTotal,sum_sdiff_eq_sub (keep_sub S b T)] using hx

lemma full_wave (h : Hall S b T l) :
    Mom (law K) 2 (S.waveTotal T l (indices T)) (b.w 1201001) :=
  (h.kept_wave.via_diff h.lose).weak (b.add le_rfl (by decide))

lemma full_cost (h : Hall S b T l) :
    ‖avgSq (S.waveTotal T l (indices T)) - S.corrSum b T l‖ ≤ b.w 2370000 := by
  have h₀ := h.full_wave.ip_diff h.full_wave h.kept_wave h.kept_wave h.lose h.lose
  rw [b.prod,b.prod] at h₀
  have he := h₀.trans (b.add (k := 2360000) (by decide) (by decide))
  exact (norm_sub_le_norm_sub_add_norm_sub _ (avgSq (S.waveTotal T l (S.keep b T))) _).trans
    (b.add_le he h.keep_ip (by decide) (by decide))

lemma full_diff (h : Hall S b T l) (hu : Hall U b T l) :
    ‖avgSq (S.waveTotal T l (indices T)) - avgSq (U.waveTotal T l (indices T))‖ ≤
      b.w 2399500 :=
  b.thru h.full_cost (h.corr_diff hu) hu.full_cost (by decide) (by decide) (by decide)
end Hall
end TriangleRv01.Rising
end
end PartTotalCost

section PartScore
noncomputable section
namespace TriangleRv01.Rising
open Osc
open Finset MeasureTheory
open PrimeRows (X)
variable {K : ℕ} {S U : Spec K} {b : Base} {T l : ℝ}

def Spec.bill (S : Spec K) (T l : ℝ) :=
  score (S.waveTotal T l (indices T)) (S.diagTotal T l (indices T))

lemma Hall.bill_int (h : Hall S b T l) : Integrable (S.bill T l) (law K) :=
  score_int h.full_wave (h.diags (Subset.refl _))

lemma Hall.bill_diff (h : Hall S b T l) (hu : Hall U b T l) :
    |(∫ x, S.bill T l x ∂law K) - ∫ x, U.bill T l x ∂law K| ≤ b.w 2399600 := by
  unfold Spec.bill
  rw [score_ev h.full_wave (h.diags (Subset.refl _)),
    score_ev hu.full_wave (hu.diags (Subset.refl _)),← Complex.sub_re,sub_sub_sub_comm]
  exact (Complex.abs_re_le_norm _).trans
    (b.lift_sub (h.full_diff hu) (h.diag_diff hu) (by decide) (by decide))
end TriangleRv01.Rising
end
end PartScore
