import Conjectures.LanglandsBridges.AdjointQuadraticInvariantAsymptotics.Estimates
import Conjectures.LanglandsBridges.AdjointQuadraticInvariantAsymptotics.FourierIntegral
import Conjectures.LanglandsBridges.AdjointQuadraticInvariantAsymptotics.WeylFormula

noncomputable section
open scoped Classical
open ACG EIC Filter
namespace AQ

variable {K : Type} [Field K] [CharZero K] {f : V8 K →ₗ[K] Space K}

theorem inv_weight (hf : Model K f) (n : ℕ) (hn : 1 ≤ n) :
    (Module.finrank K (inv K n) : ℝ) * W (fun _ => 1) = W (character hf n) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  exact inv_formula hf hn (homogeneous_basis hf j)

/-- Averaging the uniform error bound costs just the mass of the density.
The derivative in the word enumeration contributes the last power of n. -/
theorem inv_limit (hf : Model K f) :
    ∃ C : ℝ, 0 < C ∧ Tendsto
      (fun n : ℕ => (n : ℝ)^125 * (Module.finrank K (inv K n) : ℝ) / R^n)
      atTop (nhds C) := by
  obtain ⟨c,hc,hl⟩ := integral_limit
  have h := compare_limit (f := fun n => (n:ℝ) * W (character hf n))
    (g := fun n => W (fun t => Matrix.trace (twist t ^ n)))
    (C := W (fun _ => 1)) (m := 124) (W_trace_error hf) hl
  refine ⟨c / W (fun _ => 1), div_pos hc W_one_pos, ?_⟩
  refine (h.div_const _).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [← inv_weight hf n hn, ← mul_assoc, ← pow_succ, ← mul_assoc,
    mul_div_right_comm, mul_div_cancel_right₀ _ W_one_pos.ne']

theorem result (K : Type) [Field K] [CharZero K] :
    15 ≤ rate (h K (X8 K)) ∧
    (∀ a : ℕ, 1 ≤ a → 0 < Module.finrank K (ell K a)) ∧
    Tendsto (fun a : ℕ => (a : ℝ) * (Module.finrank K (ell K a) : ℝ) /
      (rate (h K (X8 K)))^a) atTop (nhds 1) ∧
    (∃ C : ℝ, 0 < C ∧
      Tendsto (fun a : ℕ => (a : ℝ)^125 * (Module.finrank K (inv K a) : ℝ) /
        (rate (h K (X8 K)))^a) atTop (nhds C)) := by
  rw [R_eq K]
  obtain ⟨g,hg⟩ := exists_model K
  exact ⟨le_trans (by norm_num : (15:ℝ) ≤ 40) R_ge, full_pos hg, full_limit hg, inv_limit hg⟩

end AQ
