import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.Translation
import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.Integral

noncomputable section
open scoped Classical
namespace ERL

variable {k : Type} [Field k] {S : Finset L}

private theorem psi_level {m : L} (hm : Small m) {c : O k} (hc : PowerSeries.order c = 1)
    (a : L) (ha : Rt a) : Level (ip m a) (coord (psi c) a) := by
  rw [psi, f, coord_add, coord_sum, coord_smul]
  apply Level.add
  · apply level_sum
    intro i _
    rw [coord_rv _ _ ha]
    split_ifs with he
    · rw [he, ip_neg_right]
      exact intg_one.level.mono (neg_nonpos.mpr (hm.1 i))
    · exact level_zero _
  · rw [coord_rv _ _ ha]
    split_ifs with he
    · rw [he, mul_one]
      exact (exact_order_one hc).mono hm.2
    · rw [mul_zero]
      exact level_zero _

theorem psi_integral {m : L} (hm : Small m) (hS : table S)
    {c : O k} (hc : PowerSeries.order c = 1) (l : L → F k) :
    Integral (dil k m (psi c + rad S l)) ↔ InLat m l := by
  rw [integral_dil]
  constructor
  · intro h a ha
    have hsum := h.2 a ha.1
    rw [coord_add, coord_rad hS l ha] at hsum
    simpa only [add_sub_cancel_left] using hsum.sub (psi_level hm hc a ha.1)
  · intro h
    constructor
    · intro i
      rw [Prod.fst_add, (top_rad hS l).1, add_zero]
      simpa [psi, f, Prod.fst_sum, rv] using (intg_zero (k := k))
    · intro a ha
      rw [coord_add]
      apply (psi_level hm hc a ha).add
      by_cases hmem : out a
      · rw [coord_rad hS l hmem]
        exact h a hmem
      · rw [(top_rad hS l).2 a hmem]
        exact level_zero _

theorem drift_theta (c : O k) (hc : PowerSeries.order c = 1) (n : L → F k)
    (hn : InLat 0 n) : Level 1 (drift (inc k c) n theta) := by
  have htop (i : Fin 6) : ¬ out (theta + e i.castSucc) := by
    intro h
    have hi := (coord_bound h.1 i.castSucc).2
    simp [e] at hi
  rw [drift, Finset.sum_eq_zero, zero_add]
  · apply (exact_order_one hc).level.mul_intg
    apply Intg.mul
    · unfold sign
      split
      · exact intg_one
      · exact intg_one.neg
    · unfold readOut
      split
      · rename_i h
        simpa only [ip_zero_left, level_zero_iff] using hn _ h
      · exact intg_zero
  · intro i _
    rw [readOut, ite_eq_right (htop i), mul_zero]

end ERL
