import Mathlib
import Conjectures.EdgePublic.TothSubsequentialDust.SubsequentialDustMain

theorem Conjectures.EdgePublic.TothSubsequentialDust : (by
  classical
  exact (∀ d : ℕ, 3 ≤ d → ∀ ε : ℝ, 0 < ε → ∃ b : ℝ, 1 < b ∧ ∀ β : ℝ, b ≤ β →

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

let η := (μ {ω | free ω 0}).toReal

let s := (d:ℝ)/2
let z := ∑' i : ℕ, ((i:ℝ)+1)^(-s)

let X := fun l : ℕ => Fin d → ZMod (l+3)
let E := fun l : ℕ => X l × Fin d
let V := fun l : ℕ => (l+3)^d
let step := fun (l : ℕ) (e : E l) =>
 Equiv.swap e.1 (fun i => e.1 i + if i = e.2 then 1 else 0)
let net := fun (l n : ℕ) (e : Fin n → E l) =>
 ((List.finRange n).map (fun i => step l (e i))).prod
let avg := fun (l : ℕ) (t : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 Real.exp (-(d:ℝ)*V l*t) * ∑' n : ℕ,
  t^n / (n.factorial:ℝ) * ∑ e : Fin n → E l, f (net l n e)
let len := fun (l : ℕ) (σ : Equiv.Perm (X l)) (x : X l) =>
 ((List.range (V l + 1)).filter (fun j => decide
  (0 < j ∧ Nat.iterate (σ : X l → X l) j x = x))).headD 0
let above := fun (l : ℕ) (σ : Equiv.Perm (X l)) (j : ℕ) =>
 ∑ x : X l, if j ≤ len l σ x then (1:ℝ) / len l σ x else 0
let ranks := fun (l : ℕ) (σ : Equiv.Perm (X l)) (i : ℕ) =>
 ((((Finset.range (V l+1)).filter (fun j => (i:ℝ) < above l σ j)).sup id : ℕ) : ℝ) / V l

∀ (Θ : Type) [MeasurableSpace Θ] (ν : MeasureTheory.Measure Θ) [MeasureTheory.IsProbabilityMeasure ν]
 (Y : Θ → ℕ → ℝ) (l : ℕ → ℕ), Measurable Y → StrictMono l →
 (∀ f : (ℕ → ℝ) → ℝ, Continuous f → (∃ M, ∀ x, |f x| ≤ M) →
  Filter.Tendsto (fun n => avg (l n) β (fun σ => f (ranks (l n) σ))) Filter.atTop
   (nhds (∫ θ, f (Y θ) ∂ν))) →
 ν {θ | let dust := 1 - ∑' i, Y θ i
        1-η ≤ dust ∧ β^s*dust ≤ (4*Real.pi)^(-s)*z+ε} = 1)) := by
  exact TothSubDust.toth_subsequential_dust_main
