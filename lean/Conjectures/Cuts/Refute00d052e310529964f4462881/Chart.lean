import Conjectures.Cuts.Refute00d052e310529964f4462881.Basic

noncomputable section
open Set Filter HalfLog Metric
open scoped Real Topology
namespace Mesh

def r (t : ℝ) := Real.exp (-π*t)

def seriesForm (T H : ℂ → ℂ) (P : Polynomial ℂ) (z : ℂ) : ℂ :=
  T (nome z) ^ 3 * P.eval (H (nome z) / nome z)

structure Chart (T H : ℂ → ℂ) : Prop where
  t0 : T 0 = 1
  h0 : H 0 = 1
  ta : AnalyticOnNhd ℂ T (ball 0 1)
  ha : AnalyticOnNhd ℂ H (ball 0 1)
  tn : ∀ q : ℂ, ‖q‖ < 1 → T q ≠ 0
  hn : ∀ q : ℂ, ‖q‖ < 1 → H q ≠ 0
  tmin : ∀ y : ℝ, 0 < y → ∀ q : ℂ, ‖q‖ ≤ r y → ‖T (-(r y:ℂ))‖ ≤ ‖T q‖
  hmin : ∀ y : ℝ, 0 < y → ∀ q : ℂ, ‖q‖ ≤ r y → ‖H (-(r y:ℂ))‖ ≤ ‖H q‖
  logbound : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → ∀ q : ℂ, ‖q‖ = r t →
    ‖1 - q * deriv H q / H q‖ ≤ C * (1+t⁻¹)^4
  decay : ∃ C c A : ℝ, 0 < C ∧ 0 < c ∧ 0 < A ∧ ∀ y t : ℝ, 0 < y → y < t → t ≤ 1 →
    (‖T (-(r y:ℂ))‖ / ‖T (-(r t:ℂ))‖)^3 ≤ C * Real.exp (A/t - c/y)
  flat : ∀ P : Polynomial ℂ, cusp (seriesForm T H P)
  trans : ∀ (P : Polynomial ℂ) (z : ℂ), 0 < z.im →
    seriesForm T H P (-1/z) = Modular.factor z ^ 3 * seriesForm T H P z

structure Principal (G : ℕ → ℂ → ℂ) : Prop where
  diff : ∀ (m : ℕ) (z : ℂ), 0 < z.im → DifferentiableAt ℂ (G m) z
  period : ∀ (m : ℕ) (z : ℂ), 0 < z.im → G m (2+z) = G m z
  flat : ∀ m : ℕ, cusp (G m)
  trans : ∀ (m : ℕ) (z : ℂ), 0 < z.im →
    G m (-1/z) = Modular.factor z ^ 3 * G m z
  high : ∀ m : ℕ, Tendsto (fun z => G m z - (nome z ^ m)⁻¹) Samples.high (𝓝 0)
  crude : ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, ∀ y : ℝ, 0 < y →
    ‖G m (wall y)‖ ≤ C * ((m:ℝ)+1)^5 * Real.exp (π*m*y)
  low : ∃ C c A : ℝ, 0 < C ∧ 0 < c ∧ 0 < A ∧
    ∀ m : ℕ, ∀ y t : ℝ, 0 < y → 2*y ≤ t → t ≤ 1 →
    ‖G m (wall y)‖ ≤ C * (1+t⁻¹)^5 * Real.exp (π*m*t + A/t - c/y)

end Mesh

end
