import Mathlib
import Conjectures.EdgePublic.TothInfinitelyManyInfiniteOrbits.InfiniteVolumeAndMain

theorem Conjectures.EdgePublic.TothInfinitelyManyInfiniteOrbits : (by
  classical
  exact (∀ (d : ℕ), 3 ≤ d → ∃ b c : ℝ, 0 < b ∧ 0 < c ∧ ∀ β : ℝ, b ≤ β →
∃ R₀ : ℕ,

let X := (Fin d → ℤ)
let E := X × Fin d
let tip := fun e : E => fun j : Fin d => e.1 j + (if j = e.2 then 1 else 0)
let touches := fun (e : E) (x : X) => x = e.1 ∨ x = tip e
∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
  (bells : E → Ω → Finset ℝ),
let count := fun (e : E) (s t : ℝ) (ω : Ω) =>
  ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card
(∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β) →
(∀ e s t, Measurable (count e s t)) →
(∀ (n : ℕ) (edge : Fin n → E) (a b : Fin n → ℝ) (k : Fin n → ℕ),
  (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
  (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
  (μ {ω | ∀ i, count (edge i) (a i) (b i) ω = k i}).toReal =
    ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))) →
let quiet := fun (ω : Ω) (x : X) (s t : ℝ) =>
  ∀ e, touches e x → ∀ u ∈ bells e ω, s < u → u < t → False
let step := fun (ω : Ω) (p r : ℝ × X) =>
  p.1 < r.1 ∧ quiet ω p.2 p.1 r.1 ∧
    ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tip e) ∨ (p.2 = tip e ∧ r.2 = e.1))
let endsAt := fun (ω : Ω) (x y : X) =>
  ∃ t : ℝ, Relation.ReflTransGen (step ω) (0,x) (t,y) ∧
    (∀ e, touches e y → ∀ u ∈ bells e ω, u ≤ t)

∃ π : Ω → Equiv.Perm X,
  (∀ x, Measurable (fun ω => π ω x)) ∧
  μ {ω | ¬ (∀ x y, π ω x = y ↔ endsAt ω x y)} = 0 ∧
  (
let walk := fun ω n (x : X) => Nat.iterate (π ω : X → X) n x
let free := fun ω x => ∀ n : ℕ, 0 < n → walk ω n x ≠ x
let separate := fun (ω : Ω) (k : ℕ) (z : Fin k → X) =>
  (∀ i, free ω (z i)) ∧
  (∀ i j, i ≠ j → ∀ m n : ℕ, walk ω m (z i) ≠ walk ω n (z j))

(∀ R : ℕ, R₀ ≤ R →
  let mass := c * β * (R : ℝ) ^ (d - 2)
  (μ {ω | ¬ (∃ k : ℕ, mass ≤ (k : ℝ) ∧ ∃ z : Fin k → X,
    (∀ i j, |z i j| ≤ (R : ℤ)) ∧ separate ω k z)}).toReal ≤ Real.exp (-mass)) ∧
μ {ω | ¬ (∀ k : ℕ, ∃ z : Fin k → X, separate ω k z)} = 0))) := by
  exact TothCapstone.main_theorem
