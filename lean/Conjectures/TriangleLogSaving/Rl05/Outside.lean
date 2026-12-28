import Conjectures.TriangleLogSaving.Rl05.ThinFreq

/- Only the finitely many neighboring cells need the two-point comparison.
   Compare Z09Outside and Z32NetScore. -/
noncomputable section
namespace Twist.RL
open Osc Many Finset MeasureTheory
open PrimeRows (X)
open scoped Classical ComplexConjugate
variable {K : ℕ} {S U : Many.Spec K} {b : Base} {j k a : ℤ} {T l : ℝ}

lemma outer_diag (h : Many.Hall S b T l) (u : Many.Hall U b T l)
    (hS : ∀ j, Pointwise S b j) (hU : ∀ j, Pointwise U b j)
    (hj : j ∈ indices T) (R : Ruler b)
    (ha : Outside S b j a) (hc : Outside U b j a) :
    ‖meanDiagAt S T R.L j - meanDiagAt U T R.L j‖ ≤ b.w (outCost a-5) := by
  unfold meanDiagAt sample
  rw [← integral_sub (sample_int_on (diagAt_cont h hj R.pulse))
    (sample_int_on (diagAt_cont u hj R.pulse))]
  simp_rw [← mul_sub]
  apply sample_le
  intro v hv
  have hw := R.pulse.high hv
  have hl := narrow_freq R hv
  exact b.thru (thin_diag_cost h hS hj R hw hl)
    (ha.one hc (weigh_diag _ h.large hw hl) (narrow_hall h).cap)
    (thin_diag_cost u hU hj R hw hl)
    (by unfold outCost;omega) (by unfold outCost;omega) (by unfold outCost;omega)

lemma outer_pair (h : Many.Hall S b T l) (u : Many.Hall U b T l)
    (hS : ∀ j, Pointwise S b j) (hU : ∀ j, Pointwise U b j)
    (hj : j ∈ indices T) (hk : k ∈ neighbors T j) (R : Ruler b)
    (ha : Outside S b j a) (hc : Outside U b j a) :
    ‖meanPairAt S T R.L j k - meanPairAt U T R.L j k‖ ≤ b.w (outCost a-5) := by
  have hk' := (way hk).1
  have hd : distAt j k ≤ b.w 280000 :=
    (way hk).2.le.trans ((h.fund.num (by norm_num)).trans (b.le (by decide)))
  unfold meanPairAt sample
  rw [← integral_sub (sample_int_on (pairAt_cont h hj hk' R.pulse))
    (sample_int_on (pairAt_cont u hj hk' R.pulse))]
  simp_rw [← mul_sub]
  apply sample_le
  intro v hv
  have hw := R.pulse.high hv
  have hl := narrow_freq R hv
  exact b.thru (thin_pair_cost h hS hj hk' R hw hl)
    (ha.two hc (h.bench hk') (u.bench hk') (hS k).level (hU k).level hd
      (weigh_wave _ h.large hw hl) (weigh_wave _ h.large hw hl) (narrow_hall h).cap)
    (thin_pair_cost u hU hj hk' R hw hl)
    (by unfold outCost;omega) (by unfold outCost;omega) (by unfold outCost;omega)

def realNear (S : Many.Spec K) (T L : ℝ) (j : ℤ) :=
  (∑ k ∈ neighbors T j, (meanPairAt S T L j k).re) - (meanDiagAt S T L j).re

lemma outer_near (h : Many.Hall S b T l) (u : Many.Hall U b T l)
    (hS : ∀ j, Pointwise S b j) (hU : ∀ j, Pointwise U b j)
    (hj : j ∈ indices T) (R : Ruler b)
    (ha : Outside S b j a) (hc : Outside U b j a) :
    |realNear S T R.L j - realNear U T R.L j| ≤ b.w (outCost a-3) := by
  unfold realNear
  rw [← Complex.re_sum,← Complex.re_sum,← Complex.sub_re,← Complex.sub_re,
    ← Complex.sub_re,sub_sub_sub_comm,← sum_sub_distrib]
  apply (Complex.abs_re_le_norm _).trans
  exact b.lift_sub
    (b.sum_norm (neighbor_card R.rich T j) (fun _ hk => outer_pair h u hS hU hj hk R ha hc)
      (k := outCost a-4) (by omega))
    (outer_diag h u hS hU hj R ha hc) (by omega) (by omega)

lemma outer_row (h : Many.Hall S b T l) (u : Many.Hall U b T l)
    (hS : ∀ j, Pointwise S b j) (hU : ∀ j, Pointwise U b j)
    (hk : k ∈ indices T) (R : Ruler b) {a : ℤ}
    (ha : Outside S b k a) (hc : Outside U b k a) :
    |avgRow S T R.L k - avgRow U T R.L k| ≤ b.w (outCost a) := by
  have hs := near_decomposition h hk R
  have hu := near_decomposition u hk R
  have hn := outer_near h u hS hU hk R ha hc
  rw [← Real.norm_eq_abs] at hs hu hn ⊢
  exact b.thru hs hn hu (by unfold outCost;omega) (by omega) (by unfold outCost;omega)

end Twist.RL
end
