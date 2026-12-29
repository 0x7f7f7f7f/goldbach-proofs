import Conjectures.EdgePublic.GeoOptimalLatticeDegeneration.Trial
import Conjectures.EdgePublic.GeoOptimalLatticeDegeneration.Combine
import Conjectures.EdgePublic.GeoOptimalLatticeDegeneration.Slow
import Conjectures.EdgePublic.GeoOptimalLatticeDegeneration.Opt

theorem Conjectures.EdgePublic.GeoOptimalLatticeDegeneration : (by
  classical
  exact (let U := fun (a σ t y : ℝ) => ∑' n : ℤ,
 Complex.exp (Complex.I*((Real.pi*σ*(n:ℝ)^2+(n:ℝ)*t : ℝ) : ℂ) -
  ((Real.pi*(y+(n:ℝ)*Real.sqrt a)^2:ℝ):ℂ))
let I := fun (a σ p : ℝ) =>
 (∫ t in (0:ℝ)..(2*Real.pi), ∫ y in (-Real.sqrt a/2)..(Real.sqrt a/2),
    ‖U a σ t y‖^p)/(2*Real.pi*Real.sqrt a)
let G := fun (a σ p : ℝ) => I a σ p ^ 2 / I a σ (2*p)
let tri := Real.sqrt 3/2
let reduced := fun a σ : ℝ => 0 < a ∧ |σ| ≤ 1/2 ∧ 1 ≤ σ^2+a^2

let norm := fun β : ℝ => Real.sqrt (β*Real.log β/(4*Real.pi))
let opt := fun β => sSup {u : ℝ | ∃ a σ, reduced a σ ∧ u = G a σ β}
Filter.Tendsto (fun β => opt β*norm β) Filter.atTop (nhds 1) ∧
∀ a σ : ℕ → ℝ, (∀ n, reduced (a n) (σ n)) →
∀ p : ℕ → ℝ, Filter.Tendsto p Filter.atTop Filter.atTop →
 Filter.Tendsto (fun n => G (a n) (σ n) (p n)*norm (p n)) Filter.atTop (nhds 1) →
 Filter.Tendsto a Filter.atTop Filter.atTop)) := by
  intro U I G _tri
  exact Long173.Opt.conclude G Long173.Base.raw_eq Long173.Base.trial
    (Long173.Slow.finalBound Long173.Combine.upper Long173.Base.compact)
