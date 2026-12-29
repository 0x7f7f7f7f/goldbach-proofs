import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Cell
import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Descent
import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Lowest
import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Orbit
import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Radical
import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Center
import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Tests
import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.OutsideDefs

noncomputable section
open scoped Classical
namespace EFC

variable {K : Type} [Field K] {S : Finset L} {l u : L → K} {d r : K} {n v : Space K}

private theorem flag_scale (hr : r ≠ 0) (hv : flag v) : flag (r • v) := by
  obtain ⟨w, t, ht, hw, he⟩ := hv
  exact ⟨w, r * t, mul_ne_zero hr ht, hw, by rw [he, smul_smul]⟩

private theorem crit_scale (hr : r ≠ 0) :
    crit S l u d (r • v) ↔ crit S l u d v := by
  have hf : flag (r • v) ↔ flag v := by
    refine ⟨fun hv => ?_, flag_scale hr⟩
    simpa only [inv_smul_smul₀ hr] using flag_scale (inv_ne_zero hr) hv
  have hz : zeroTest S l (r • v) = r * zeroTest S l v := by
    simp only [zeroTest, coord_smul, mul_add, Finset.mul_sum, mul_left_comm r]
  have hj : jet S u d (r • v) = r * jet S u d v := by
    simp only [jet, coord_smul, mul_add, Finset.mul_sum, mul_left_comm r]
  simp only [crit, hf, hz, hj, map_smul, smul_eq_zero, mul_eq_zero, hr, false_or]

private theorem last_off_degree (K : Type) [Field K] {a : L} (h : a 6 ≠ 1) :
    coord (last K) a = 0 := by
  by_cases ha : Rt a
  · have he : a ≠ e 6 := by rintro rfl; exact h rfl
    rw [last, coord_rv K _ ha, ite_eq_right he]
  · exact coord_not _ ha

variable [CharP K 3]

private theorem crit_last (hS : table S) (l u : L → K) (d : K) : crit S l u d (last K) := by
  have hb (a : L) (ha : a ∈ S) : coord (last K) (-a) = 0 := by
    apply last_off_degree
    rw [Pi.neg_apply, ((hS a).mp ha).2]
    decide
  refine ⟨last_flag K, ?_, last_center hS l, ?_⟩
  · have he : ∀ i : Fin 6, e i.castSucc 6 ≠ 1 := by decide +kernel
    unfold zeroTest
    rw [Finset.sum_eq_zero (fun i _ => last_off_degree K (he i)), zero_add]
    exact Finset.sum_eq_zero fun a ha => by rw [hb a ha, mul_zero]
  · unfold jet
    rw [last_off_degree K (a := -beta) (by decide +kernel), mul_zero, zero_add]
    exact Finset.sum_eq_zero fun a ha => by rw [hb a ha, mul_zero]

private theorem crit_point (hS : table S) (l u : L → K) (d : K) (hn : top n) :
    crit S l u d (point n) ↔
      l theta = 0 ∧ system l n ∧ d * coord n low + u theta = 0 := by
  rw [crit, and_iff_right (point_flag hS hn), zeroTest_point hS l hn,
    point_center hS l hn, jet_point hS u d hn]
  rfl

/-- The jet excludes the orbit of the negative highest root of the Levi.
The remaining flags lie on the last root line or in the chart at the starting root. -/
theorem crit_iff (hS : table S) (l u : L → K) (d : K) (hd : d ≠ 0) (v : Space K) :
    crit S l u d v ↔ (∃ r : K, r ≠ 0 ∧ v = r • last K) ∨
      (∃ (r : K) (n : Space K), r ≠ 0 ∧ top n ∧ l theta = 0 ∧ system l n ∧
        d * coord n low + u theta = 0 ∧ v = r • point n) := by
  constructor
  · intro hv
    obtain ⟨r, b, g, hr, hb, hg, rfl⟩ := flag_cell hv.1
    have hc := (crit_scale hr).mp hv
    have hl := (lowest_iff hb).mp (cell_lowest hS l hb hg hc.2.2.1)
    obtain ⟨n, hn, he⟩ := lower_orbit hb hl hg
    rw [he] at hc ⊢
    rcases hl with rfl | rfl | rfl
    · obtain ⟨hz, hs, hj⟩ := (crit_point hS l u d hn).mp hc
      exact Or.inr ⟨r, n, hr, hn, hz, hs, hj, rfl⟩
    · exact (hd ((jet_beta hS u d hn).symm.trans hc.2.2.2)).elim
    · exact Or.inl ⟨r, hr, congrArg (fun w : Space K => r • w) (expAct_last hn)⟩
  · rintro (⟨r, hr, rfl⟩ | ⟨r, n, hr, hn, hz, hs, hj, rfl⟩)
    · exact (crit_scale hr).mpr (crit_last hS l u d)
    · exact (crit_scale hr).mpr ((crit_point hS l u d hn).mpr ⟨hz, hs, hj⟩)

end EFC
