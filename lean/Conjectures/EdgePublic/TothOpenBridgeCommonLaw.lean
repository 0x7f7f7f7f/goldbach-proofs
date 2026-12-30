import Mathlib
import Conjectures.EdgePublic.TothOpenBridgeCommonLaw.OpenBridgeMain

theorem Conjectures.EdgePublic.TothOpenBridgeCommonLaw : (by
  classical
  exact (∀ d : ℕ, 3 ≤ d → ∀ m : ℕ, ∃ C b : ℝ, 0 < C ∧ 1 < b ∧ ∀ β : ℝ, b ≤ β →

let s := (d : ℝ)/2
let err := if d = 3 then β^(-(1:ℝ)/4) else
 if d = 4 then β⁻¹ * Real.log (2*β) else β^(1-s)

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

∀ π : ℝ → Ω → Equiv.Perm X,
(∀ t x, Measurable (fun ω => π t ω x)) →
(∀ t : ℝ, 0 ≤ t → t ≤ β →
 μ {ω | ¬ (∀ x y, π t ω x = y ↔
   (∃ a : ℝ, a ≤ t ∧ Relation.ReflTransGen (step ω) (0,x) (a,y) ∧
    ∀ e, touches e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0) →
let orbit := fun ω n (x : X) => Nat.iterate (π β ω : X → X) n x
let hit := fun ω (T : Finset X) x y (j : ℕ) =>
  0 < j ∧ orbit ω j x = y ∧ ∀ k : ℕ, 0 < k → k < j → orbit ω k x ∉ T
let free := fun ω x => ∀ k : ℕ, 0 < k → orbit ω k x ≠ x

let Dir := Fin d × Bool
∀ (Ξ : Type) [MeasurableSpace Ξ] (ν : MeasureTheory.Measure Ξ) [MeasureTheory.IsProbabilityMeasure ν]
 (N : Dir → ℝ → Ξ → ℕ),
(∀ i, Measurable (N i 0)) → (∀ i t, Measurable (N i t)) →
(∀ i ξ, N i 0 ξ = 0) → (∀ i ξ, Monotone (fun t => N i t ξ)) →
(∀ (n : ℕ) (e : Fin n → Dir) (a b : Fin n → ℝ) (k : Fin n → ℕ),
 (∀ i, 0 ≤ a i ∧ a i < b i) →
 (∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) →
 (ν {ξ | ∀ i, N (e i) (b i) ξ - N (e i) (a i) ξ = k i}).toReal =
 ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)) →
let rw := fun (x : X) ξ t i => x i + (N (i,true) t ξ : ℤ) - N (i,false) t ξ
let G := fun (x y : X) => ∑' i : ℕ, (ν {ξ | rw x ξ (((i:ℝ)+1)*β) = y}).toReal

let A := ℕ × (ℚ → X)
let recX := fun (ω : Ω) (x : X) (j : ℕ) => (j,fun u : ℚ =>
 let t := min (j : ℝ) (max 0 (u:ℝ))
 π ((t - (⌊t⌋₊:ℝ))*β) ω (orbit ω ⌊t⌋₊ x))
let recY := fun (ξ : Ξ) (x : X) (j : ℕ) => (j,fun u : ℚ =>
 rw x ξ (min (j : ℝ) (max 0 (u:ℝ))*β))
let realM := fun (T : Finset X) x y (infOnly : Bool) (B : Set A) =>
 (μ {ω | (infOnly = true → free ω x) ∧
    ∃ j, hit ω T x y j ∧ recX ω x j ∈ B}).toReal
let refM := fun (x y : X) (B : Set A) => ∑' i : ℕ,
 (ν {ξ | rw x ξ (((i:ℝ)+1)*β) = y ∧ recY ξ x (i+1) ∈ B}).toReal

∀ (T : Finset X), T.card ≤ m → ∀ x ∈ T, ∀ y ∈ T, ∀ B : Set A, MeasurableSet B →
 |realM T x y false B - refM x y B| ≤ C*β^(-s)*err ∧
 (x ≠ y → T = {x,y} → |realM T x y true B - refM x y B| ≤ C*β^(-s)*err))) := by
  exact TothCapstone.open_bridge_common_law
