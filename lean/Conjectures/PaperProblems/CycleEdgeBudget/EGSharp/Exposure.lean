import Conjectures.PaperProblems.CycleEdgeBudget.EGSharp.Deviation
import Conjectures.PaperProblems.CycleEdgeBudget.EGSharp.Incidence

namespace CyclePartitionProof

/-!
# Revealing two sides of a fixed cut

The second exposure is needed only if at most C vertices were sampled
on the first side. Its weights are then bounded by C, which is crucial
to obtain an estimate linear in the sampling probability.
-/

open Finset SimpleGraph Real

namespace EGSharp

open Law

noncomputable section

variable {V T : Type*} [Fintype V] [Fintype T] [DecidableEq V] [DecidableEq T]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : Law T) (c : T)
    {p : ℝ} (hp : d.wt c = p)

include hp in
theorem expose_rows (X Y : Finset V) {K : ℝ}
    (hk : 0 < K) (hy : (Y.card : ℝ) ≤ K) :
    d.prob (fun f => flow G (X ∩ bucket c f) Y < 7/8*p*flow G X Y) ≤
      Real.exp (-(p*flow G X Y)/(256*K)) := by
  let w (v) := if v ∈ X then hit G Y v else 0
  have bound (v) : 0 ≤ w v ∧ w v ≤ K := by
    unfold w
    split
    · exact ⟨hit_nonneg G _ _, (hit_le G _ _).trans hy⟩
    · exact ⟨le_rfl,hk.le⟩
  have sum : ∑ v, w v = flow G X Y := by
    unfold w
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    rfl
  have eq (f) : value c w f = flow G (X ∩ bucket c f) Y := by
    rw [value,← sum_filter]
    change ∑ v ∈ bucket c f, w v = _
    unfold w
    rw [← sum_filter,filter_mem_eq_inter,inter_comm]
    rfl
  apply (d.deviation c w hk (show |(-1/16 : ℝ)| ≤ 1 by norm_num)
    bound _ (B := (-1/16)*(7/8*p*flow G X Y)) (fun f h => ?_)).trans
  · rw [hp,sum]
    exact le_of_eq (congrArg Real.exp (by ring))
  · rw [eq]
    exact mul_le_mul_of_nonpos_left h.le (by norm_num)

omit hp [Fintype T] in
private lemma first (X : Finset V) (f g : V → T) :
    X ∩ bucket c (mix X f g) = X ∩ bucket c f := by
  ext v
  simp only [bucket,mem_inter,mem_filter,mem_univ,true_and]
  exact and_congr_right fun h => by rw [mix,ite_eq_left h]

omit hp [Fintype T] in
private lemma second {X Y : Finset V} (h : Disjoint X Y) (f g : V → T) :
    Y ∩ bucket c (mix X f g) = Y ∩ bucket c g := by
  ext v
  simp only [bucket,mem_inter,mem_filter,mem_univ,true_and]
  exact and_congr_right fun hv => by rw [mix,ite_eq_right (fun e => Finset.disjoint_left.mp h e hv)]

include hp in
theorem expose_cut (X Y : Finset V) (hd : Disjoint X Y)
    {r C b : ℝ} (hr : 0 < r) (hC : 0 < C) (hy : (Y.card : ℝ) ≤ r) (hpos : 0 ≤ p)
    (h₁ : 256*r*b ≤ p*flow G X Y)
    (h₂ : 256*C*b ≤ 7/8*p^2*flow G X Y) :
    d.prob (fun f => ((bucket c f).card : ℝ) ≤ C ∧
      flow G (X ∩ bucket c f) (Y ∩ bucket c f) < (7/8)^2*p^2*flow G X Y)
      ≤ 2*Real.exp (-b) := by
  let A (f : V → T) := flow G (X ∩ bucket c f) Y < 7/8*p*flow G X Y
  rw [two_mul]
  refine le_trans (d.expose X _ A _ (Real.exp_pos (-b)).le ?_) (add_le_add ?_ le_rfl)
  · intro f hf
    have hX : 7/8*p*flow G X Y ≤ flow G (X ∩ bucket c f) Y := le_of_not_gt hf
    by_cases size : ((X ∩ bucket c f).card : ℝ) ≤ C
    · apply le_trans _ ((expose_rows G d c hp Y (X ∩ bucket c f) hC size).trans ?_)
      · refine d.mono fun g h => ?_
        have h' := h.2
        rw [first c X f g,second c hd f g,flow_comm] at h'
        rw [flow_comm G Y (X ∩ _)]
        exact h'.trans_le (by linarith only [mul_le_mul_of_nonneg_left hX hpos])
      · apply Real.exp_le_exp.mpr
        rw [flow_comm G Y,div_le_iff₀ (by positivity : 0 < 256*C)]
        linarith only [h₂,mul_le_mul_of_nonneg_left hX hpos]
    · have impossible (g : V → T) : ¬ ((bucket c (mix X f g)).card : ℝ) ≤ C := by
        intro hsize
        apply size
        rw [← first c X f g]
        exact (Nat.cast_le.mpr (card_le_card inter_subset_right)).trans hsize
      classical
      simp only [Law.prob,impossible,false_and,ite_false,sum_const_zero]
      exact (Real.exp_pos _).le
  · apply (expose_rows G d c hp X Y hr hy).trans
    rw [Real.exp_le_exp,div_le_iff₀ (by positivity : 0 < 256*r)]
    linarith only [h₁]

end
end EGSharp

end CyclePartitionProof
