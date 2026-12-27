import Conjectures.TriangleLogSaving.Zb01.Basic
import Conjectures.TriangleLogSaving.Am110a

/- Keep multiplicities when restricting a zero table to a shorter interval. -/
open AM110Seed AnalyticNumberTheory.RiemannZeta
open scoped Real Classical
namespace ZeroWindow

private theorem crit_eq (y : ℝ) : rho y = critPt y := by
  rw [rho, critPt, mul_comm Complex.I]

private theorem mu_eq (y : ℝ) : mu y = ord y := by
  rw [mu, crit_eq, ord]

private theorem ord_pos (y : ℝ) : 0 < ord y ↔ riemannZeta (rho y) = 0 := by
  rw [ord_pos_iff, mem_criticalStripZeros, critPt_re, crit_eq]
  norm_num

private theorem ordinates_iff (hRH : RiemannHypothesis) (T y : ℝ) :
    y ∈ positiveOrdinates hRH T ↔ hit y ∧ y ≤ T := by
  rw [positiveOrdinates_spec, Set.mem_Ioc, ord_pos, hit]
  tauto

private theorem count_eq (hRH : RiemannHypothesis) {t T : ℝ} (ht : t ≤ T) :
    count (positiveOrdinates hRH T) t = (zeroCountUpTo t : ℝ) := by
  have h : (positiveOrdinates hRH T).filter (fun y => y ≤ t) = positiveOrdinates hRH t := by
    ext y
    rw [Finset.mem_filter, ordinates_iff, ordinates_iff]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans ht⟩, h.2⟩⟩
  rw [count, h, ← AM110Proof.ordinates_mass hRH t]
  exact Finset.sum_congr rfl fun y _ => by rw [mu_eq]

theorem tables (hRH : RiemannHypothesis) :
    ∃ A : ℝ, 0 < A ∧ ∀ T : ℝ, ∃ S : Finset ℝ, Data S A T := by
  obtain ⟨A, hA, hN⟩ := riemannVonMangoldt_asymptotic
  refine ⟨A, hA, fun T => ⟨positiveOrdinates hRH T, ordinates_iff hRH T, ?_, hA, ?_⟩⟩
  · intro y hy
    rw [mu_eq]
    exact ((positiveOrdinates_spec hRH T y).mp hy).2
  · intro t ht ht'
    rw [count_eq hRH ht']
    exact hN t ht

end ZeroWindow
