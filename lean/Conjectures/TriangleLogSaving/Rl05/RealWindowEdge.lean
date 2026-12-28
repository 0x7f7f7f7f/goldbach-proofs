import Conjectures.TriangleLogSaving.Rl05.RealWindowChart

/- Compare the smoothed integral with the strictly clipped observation.
Only windows 0 and K - 1 can contribute a boundary term. -/
noncomputable section
namespace Twist.RL

open Osc Many Finset MeasureTheory
open PrimeRows (X)
open scoped Classical

variable {K : ℕ} (A : Arena K) {G : ℂ → ℂ} (hg : Rsv.IsLogGamma G)
variable {v : ℝ} {i : ℕ} {g : Many.Grid K}

def income (d : Tune) (i : ℕ) (v : ℝ) :=
  total (Arena.atIndex hg A.u d i) (radius K) A.R.L v -
    total (Arena.atIndex hg A.g d i) (radius K) A.R.L v

def profit (i : ℕ) (v : ℝ) := income A hg (drive A.D A.b) i v - income A hg 0 i v

def result (v : ℝ) := ∑ i ∈ range K, profit A hg i v

lemma income_int (hi : i < K) (d : Tune) : Integrable (income A hg d i) :=
  (total_integral (A.receive hg A.right hi d) A.R).1.sub
    (total_integral (A.receive hg A.left hi d) A.R).1

lemma profit_int (hi : i < K) : Integrable (profit A hg i) :=
  (income_int A hg hi _).sub (income_int A hg hi _)

lemma result_int : Integrable (result A hg) :=
  integrable_finsetSum _ fun _ hi => profit_int A hg (mem_range.mp hi)

lemma result_lower (h : ∀ i : ℕ, i < K → A.b.w 1678300 ≤ ∫ v, profit A hg i v) :
    (K:ℝ) * A.b.w 1678300 ≤ ∫ v, result A hg v := by
  unfold result
  rw [integral_finsetSum _ (fun i hi => profit_int A hg (mem_range.mp hi))]
  refine le_trans ?_ (sum_le_sum (s := range K) fun i hi => h i (mem_range.mp hi))
  rw [sum_const,card_range,nsmul_eq_mul]

lemma result_off (hv : v ∉ Set.Icc (1:ℝ) 2) : result A hg v = 0 := by
  simp [result,profit,income,total,bump_off hv]

lemma real_inner (hc : Chamber g A.b) (hv : v ∈ Set.Icc (1:ℝ) 2)
    (hi : 1 ≤ i) (hj : i+2 ≤ K) (d : Tune) :
    total (Arena.atIndex hg g d i) (radius K) A.R.L v =
      bump v * ∫ x, realAt G K g.Q (epoch K) (extent K) (A.probe v) d i x ∂law K := by
  have he := (A.pane hv).clear hi hj
  have hu : i < K := by omega
  rw [real_single (A.pane hv) hc hg (A.probe_cap hv) hu,A.probe_eq]
  rw [A.probe_eq] at he
  exact total_raw (A.receive hg hc hu d) A.R hv he

def edge (g : Many.Grid K) (d : Tune) (v : ℝ) (i : ℕ) :=
  total (Arena.atIndex hg g d i) (radius K) A.R.L v -
    bump v * ∫ x, realAt G K g.Q (epoch K) (extent K) (A.probe v) d i x ∂law K

lemma edge_bound (hc : Chamber g A.b) (hv : v ∈ Set.Icc (1:ℝ) 2) (hi : i < K) (d : Tune) :
    |edge A hg g d v i| ≤ A.b.w 4800021 := by
  have hs := A.receive hg hc hi d
  rw [edge,total_raw hs A.R hv (zero_clear _ _)]
  apply (abs_sub ..).trans
  exact A.b.add_le ((Arena.multiply v).trans (real_raw_bound (retune hs A.R.pulse hv) 0 0))
    ((Arena.multiply v).trans (realAt_bound (A.pane hv) hc hg (A.probe_cap hv) hi d)) le_rfl le_rfl

lemma edge_sum (hc : Chamber g A.b) (hv : v ∈ Set.Icc (1:ℝ) 2) (d : Tune) :
    |∑ i ∈ range K, edge A hg g d v i| ≤ A.b.w 4800022 := by
  let s : Finset ℕ := {0,K-1}
  have hs : s ⊆ range K := by
    intro j hj
    simp only [s,mem_insert,mem_singleton] at hj
    rw [mem_range]
    have := A.large
    omega
  have hm : (s.card:ℝ) ≤ A.b.w 1 := by
    apply le_trans _ A.b.w2
    exact_mod_cast (show s.card ≤ 2 from card_le_two)
  have he : (∑ i ∈ range K, edge A hg g d v i) = ∑ i ∈ s, edge A hg g d v i := by
    symm
    apply sum_subset hs
    intro i hi hn
    simp only [s,mem_insert,mem_singleton] at hn
    rw [mem_range] at hi
    rw [edge,real_inner A hg hc hv (i := i) (by omega) (by omega),sub_self]
  rw [he]
  exact (abs_sum_le_sum_abs ..).trans
    (A.b.sum_bound hm (fun _ hi => edge_bound A hg hc hv (mem_range.mp (hs hi)) d) le_rfl)

def average (G : ℂ → ℂ) (K Q : ℕ) (L : ℝ) (d : Tune) :=
  ∫ x, trueObs G K Q L d x ∂PrimeRows.μ K

def gain (G : ℂ → ℂ) (K : ℕ) (L : ℝ) (d : Tune) :=
  (average G K 3 L d - average G K 3 L 0) - (average G K 2 L d - average G K 2 L 0)

lemma edge_average (hc : Chamber g A.b) (hq : 2 ≤ g.Q) (hv : v ∈ Set.Icc (1:ℝ) 2)
    {d : Tune} (hd : d = drive A.D A.b ∨ d = 0) :
    (∑ i ∈ range K, edge A hg g d v i) =
      (∑ i ∈ range K, total (Arena.atIndex hg g d i) (radius K) A.R.L v) -
        bump v * average G K g.Q (A.probe v) d := by
  have he : Many.modify {2} d = d := by
    rcases hd with rfl | rfl
    · exact A.D.A.ready _ _ _
    exact adjust_zero
  unfold edge average
  rw [trueObs_eq hq,he,show PrimeRows.μ K = law K from cube_eq.symm]
  unfold realObs
  rw [
    integral_finsetSum _ (fun i hi =>
      realAt_int (A.pane hv) hc hg (A.probe_cap hv) (mem_range.mp hi) d),
    sum_sub_distrib,mul_sum]

lemma result_balance (hv : v ∈ Set.Icc (1:ℝ) 2) :
    |result A hg v - bump v * gain G K (A.probe v) (drive A.D A.b)| ≤ A.b.w 4800024 := by
  let d := drive A.D A.b
  let C (g : Many.Grid K) (u : Tune) := ∑ i ∈ range K, edge A hg g u v i
  have hu : 2 ≤ A.u.Q := by rw [A.sync.three];decide
  have ht : 2 ≤ A.g.Q := by rw [A.sync.two]
  have he : result A hg v - bump v * gain G K (A.probe v) d =
      (C A.u d - C A.u 0) - (C A.g d - C A.g 0) := by
    unfold C
    rw [edge_average A hg A.right hu hv (Or.inl rfl),edge_average A hg A.right hu hv (Or.inr rfl),
      edge_average A hg A.left ht hv (Or.inl rfl),edge_average A hg A.left ht hv (Or.inr rfl),
      A.sync.three,A.sync.two]
    simp only [d,result,profit,income,sum_sub_distrib,gain]
    ring
  rw [he]
  have hh (g : Many.Grid K) (hc : Chamber g A.b) :
      |C g d - C g 0| ≤ A.b.w 4800023 :=
    (abs_sub ..).trans (A.b.add_le (edge_sum A hg hc hv d) (edge_sum A hg hc hv 0) le_rfl le_rfl)
  exact (abs_sub ..).trans (A.b.add_le (hh _ A.right) (hh _ A.left) le_rfl le_rfl)

end Twist.RL
end
