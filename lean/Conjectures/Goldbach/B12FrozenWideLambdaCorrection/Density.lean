import Conjectures.Goldbach.B12FrozenWideLambdaCorrection.DensityRam
import Conjectures.Goldbach.B12FrozenWideLambdaCorrection.DensityWide
import Conjectures.NegMoments.ExpsumUniformGrhClosure
import Main

open Finset Filter
noncomputable section
namespace FWL

theorem eventually_density :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ q : ℕ, 0 < q → q ≤ n →
      ‖D n (U n) (B n) q‖ ≤ (M n)⁻¹ ∧
      ‖D n (U n) (B n) q‖ ≤ L n ^ 5 / (q : ℝ) ∧
      ‖D n (B n) (Q n) q‖ ≤ L n ^ 5 / (q : ℝ) := by
  obtain ⟨C, x0, hc, _, hexp⟩ :=
    Conjectures.NegMoments.ExpsumUniformGrhClosure LFunction_eq_zero_re
  have hmu := density_mu_eventually (x0 := x0) hc (fun x α hx => (hexp x α hx).1)
  filter_upwards [good_eventually, hmu] with n h hm
  intro q hq hqn
  exact ⟨density_cancel h hq hm,
    h.density_trivial (U n) h.bpos (h.b_q.trans h.q_n) hq hqn,
    h.density_trivial (B n) h.qpos h.q_n hq hqn⟩

end FWL
