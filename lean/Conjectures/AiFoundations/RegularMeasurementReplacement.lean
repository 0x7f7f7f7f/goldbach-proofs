import Mathlib
import Conjectures.AiFoundations.RegularMeasurementReplacement.ContrastReplace

theorem Conjectures.AiFoundations.RegularMeasurementReplacement : (by
  classical
  exact
    ∀ (m k : ℕ) (p : ℝ) (U : Submodule ℝ (Fin m → ℝ))
      (V : Submodule ℝ (Fin (m+1) → ℝ)) (W : Submodule ℝ (Fin (k+m) → ℝ))
      (E : Set (Fin m → ℤ)) (D : Set (Fin (m+1) → ℤ)) (G : Set (Fin (k+m) → ℤ))
      (f : (Fin m → ℤ) →+ ℤ) (B : (Fin m → ℤ) →+ (Fin k → ℤ)),
    0 < p → 0 < 1-p-p →
    let cast : ∀ n : ℕ, (Fin n → ℤ) → Fin n → ℝ := fun _ x i => (x i : ℝ)
    let reg := fun (n : ℕ) (S : Submodule ℝ (Fin n → ℝ)) (H : Set (Fin n → ℤ)) =>
      (∀ d ∈ H, ∀ i, -1 ≤ d i ∧ d i ≤ 1) ∧
      (∀ d ∈ H, cast n d ∈ S) ∧
      (∀ d ∈ H, -d ∈ H) ∧
      (∀ v ∈ S, v ≠ 0 → ∃ d ∈ H, ∀ i, cast n d i = 0 ∨
        (cast n d i = 1 ∧ 0 < v i) ∨ (cast n d i = -1 ∧ v i < 0))
    reg m U E → (∀ d ∈ E, d ≠ 0) →
    reg (m+1) V D → (∀ d ∈ D, d ≠ 0) →
    reg (k+m) W G → (∀ d ∈ G, d ≠ 0) →
    let pack : (ℤ × (Fin m → ℤ)) ≃ (Fin (m+1) → ℤ) := Fin.consEquiv fun _ => ℤ
    let many : ((Fin k → ℤ) × (Fin m → ℤ)) ≃ (Fin (k+m) → ℤ) := Fin.appendEquiv k m
    (∀ s t x y, cast (m+1) (pack (s,x)) - cast (m+1) (pack (t,y)) ∈ V ↔
      cast m x - cast m y ∈ U ∧ s + f x = t + f y) →
    (∀ s t x y, cast (k+m) (many (s,x)) - cast (k+m) (many (t,y)) ∈ W ↔
      cast m x - cast m y ∈ U ∧ s + B x = t + B y) →
    (∀ d ∈ E, f d ≤ 1) →
    (∀ d ∈ E, f d = 1 → Even (∑ i, |d i|) → B d ≠ 0) →
    let law : ℝ → Option Bool → ℝ := fun p s =>
      match s with
      | none => 1-p-p
      | some true => p
      | some false => p
    let allow : Option Bool → ℝ → Prop := fun s =>
      match s with
      | none => fun t => t = 0
      | some true => fun t => 0 ≤ t
      | some false => fun t => t ≤ 0
    let chance : ∀ k : ℕ, ℝ → ((Fin k → Option Bool) → Prop) → ℝ :=
      fun _ p ok => ∑ s, if ok s then ∏ i, law p (s i) else 0
    let tag : ℤ → Option Bool :=
      fun x => if 0 < x then some true else if x < 0 then some false else none
    ∃ g : (Fin (k+m) → ℝ) → (Fin (k+m) → ℝ),
    ∀ h : (Fin (m+1) → ℝ) → (Fin (m+1) → ℝ),
    chance (m+1) p (fun s =>
      ∀ x : Fin (m+1) → ℤ, tag ∘ x = s → ∀ y ∈ V, h (y+cast (m+1) x) = cast (m+1) x) ≤
    chance (k+m) p (fun s =>
      ∀ x : Fin (k+m) → ℝ, (∀ i, allow (s i) (x i)) → ∀ y ∈ W, g (y+x) = x)) := by
  intro m k p U V W E D G f B hp hg
  refine fun a nz b nd c ng lo hi bound detect => ?_
  exact ContrastReplace.replace_one (U := U) (V := V) (W := W) (E := E) (D := D)
    (G := G) (f := f) (B := B) hp hg ⟨a.1,a.2.1,a.2.2.1,a.2.2.2⟩ nz
    ⟨b.1,b.2.1,b.2.2.1,b.2.2.2⟩ nd ⟨c.1,c.2.1,c.2.2.1,c.2.2.2⟩ ng lo hi bound detect
