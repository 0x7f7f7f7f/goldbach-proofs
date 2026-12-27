import Mathlib
import Conjectures.AiFoundations.SplitSignMeasurement.ContrastDetour

/-- 在已有顶点处将一次测量拆为两次独立测量，统一恢复概率不降。 -/
theorem Conjectures.AiFoundations.SplitSignMeasurement : (by
  classical
  exact
    ∀ (V : Type) [Fintype V] (m : ℕ) (p : ℝ) (a b : Fin m → V) (u v w : V),
    0 < p → 0 < 1-p-p →
    let put : ∀ k : ℕ, V → (Fin k → V) → Fin (k+1) → V :=
      fun _ x r => Fin.cons x r
    (∀ g : V → ℤ, (∀ i, g (put m v b i) = g (put m u a i)) → ∀ x y, g x = g y) →
    let law : Option Bool → ℝ := fun s =>
      match s with
      | none => 1-p-p
      | some true => p
      | some false => p
    let chance : ∀ k : ℕ, ((Fin k → Option Bool) → Prop) → ℝ :=
      fun k ok => ∑ s : Fin k → Option Bool, if ok s then ∏ i, law (s i) else 0
    let tag : ℤ → Option Bool :=
      fun x => if 0 < x then some true else if x < 0 then some false else none
    let allow : Option Bool → ℝ → Prop := fun s =>
      match s with
      | none => fun t => t = 0
      | some true => fun t => 0 ≤ t
      | some false => fun t => t ≤ 0
    let gradients : ∀ k : ℕ, (Fin k → V) → (Fin k → V) → Set (Fin k → ℝ) :=
      fun k c d => Set.range (fun g : V → ℝ => fun i : Fin k => g (d i) - g (c i))
    let old := gradients (m+1) (put m u a) (put m v b)
    let fresh := gradients (m+2) (put (m+1) w (put m w a)) (put (m+1) v (put m u b))
    ∃ f : (Fin (m+2) → ℝ) → (Fin (m+2) → ℝ),
    ∀ h : (Fin (m+1) → ℝ) → (Fin (m+1) → ℝ),
    chance (m+1) (fun s =>
      ∀ x : Fin (m+1) → ℤ, tag ∘ x = s →
      ∀ y ∈ old, h (y + (fun i => (x i : ℝ))) = (fun i => (x i : ℝ))) ≤
    chance (m+2) (fun s =>
      ∀ x : Fin (m+2) → ℝ, (∀ i, allow (s i) (x i)) →
      ∀ y ∈ fresh, f (y+x) = x)) := by
  intro V inst m p a b u v w hp hg
  exact fun old => ContrastDetour.detour (a := a) (b := b) (u := u) (v := v) (p := p) old hp hg w
