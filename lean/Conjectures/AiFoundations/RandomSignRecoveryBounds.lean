import Mathlib
import Conjectures.AiFoundations.RandomSignRecoveryBounds.ContrastLabelRecovery
import Conjectures.AiFoundations.RandomSignRecoveryBounds.ContrastLower

/-!
随机符号下的统一恢复与解码极限。上界允许在看见所有标签后再挑选幅度和改动集合。
下界只用分组常数背景，并将非零幅度限制为三个绝对值。
-/

theorem Conjectures.AiFoundations.RandomSignRecoveryBounds : (by
  classical
  exact
    ∀ p b : ℝ, 0 ≤ p → 0 ≤ b → 0 < 1-p-b →
    let γ := 1-p-b
    let β := γ + min p b
    let w : Option Bool → ℝ := fun a =>
      match a with
      | none => γ
      | some true => p
      | some false => b
    let fits : Option Bool → ℝ → Prop := fun a =>
      match a with
      | none => fun v => v = 0
      | some true => fun v => 0 ≤ v
      | some false => fun v => v ≤ 0
    let discrete : Option Bool → ℝ → Prop := fun a =>
      match a with
      | none => fun v => v = 0
      | some true => fun v => v = 1 ∨ v = 2 ∨ v = 3
      | some false => fun v => v = -1 ∨ v = -2 ∨ v = -3
    (∀ (X : Type) [Fintype X] [DecidableEq X] [Nonempty X]
        (κ t : ℝ) (P : X → X → ℝ),
      0 < κ → 0 < t → t ≤ γ →
      (∀ i j, P i j = P j i) →
      (∀ i j, ∑ k, P i k * P k j = P i j) →
      (∀ i, (Fintype.card X : ℝ) * P i i ≤ κ) →
      let N := (Fintype.card X : ℝ)
      let L : (X → ℝ) → ℝ := fun v => ∑ i, (|v i| - (p-b) * v i)
      let bad : (X → Option Bool) → Prop := fun z =>
        ∃ (E : Finset X) (u d : X → ℝ),
          (∀ i, i ∉ E → fits (z i) (u i)) ∧
          (∀ i, d i = ∑ j, P i j * d j) ∧ d ≠ 0 ∧
          L (u-d) - L u ≤ (γ-t-2*κ*E.card/N) * ∑ i, |d i|
      (∑ z ∈ Finset.univ.filter bad, ∏ i, w (z i)) ≤
        2*κ*Real.exp (-(N*t^2/(17*κ*β)))) ∧
    (γ ≤ 1/2 →
      ∀ (G X : Type) [Fintype G] [Fintype X] [DecidableEq G] [DecidableEq X]
        [Nonempty G] [Nonempty X] (decode : (G → X → ℝ) → G → X → ℝ),
      let good : (G → X → Option Bool) → Prop := fun z =>
        ∀ (u : G → X → ℝ) (c : G → ℝ),
          (∀ i j, discrete (z i j) (u i j)) →
          decode (fun i j => u i j + c i) = u
      (1-(1-Real.exp (-4*(Fintype.card X : ℝ)*(γ^2/β))/2)^Fintype.card G)/2 ≤
        ∑ z ∈ Finset.univ.filter (fun z => ¬ good z), ∏ i, ∏ j, w (z i j))) := by
  classical
  intro p b hp hb hg γ β w fits discrete
  have hw (a : Option Bool) : w a = ContrastSigns.law p b a := by
    rcases a with _ | (_ | _) <;> rfl
  have hf (a : Option Bool) (v : ℝ) : fits a v ↔ ContrastLabelRecovery.fits a v := by
    rcases a with _ | (_ | _) <;> rfl
  have ha (a : Option Bool) (v : ℝ) : discrete a v ↔ ContrastLower.allowed a v := by
    rcases a with _ | (_ | _) <;> rfl
  constructor
  · intro X fx dx nx κ t P hk ht htγ hs hi hd N L bad
    refine le_trans (le_of_eq ?_) (ContrastLabelRecovery.projection_tail hp hb ht htγ hk hs hi hd)
    refine Finset.sum_congr ?_ ?_
    · apply Finset.filter_congr
      intro z _
      constructor
      · rintro ⟨E, u, d, hu, hP, ne, gap⟩
        exact ⟨E, u, d, fun i h => (hf _ _).mp (hu i h),
          (ContrastLabelRecovery.projected (P := P) (d := d)).mpr hP, ne, gap⟩
      · rintro ⟨E, u, d, hu, hP, ne, gap⟩
        exact ⟨E, u, d, fun i h => (hf _ _).mpr (hu i h),
          (ContrastLabelRecovery.projected (P := P) (d := d)).mp hP, ne, gap⟩
    · intro z _
      exact Finset.prod_congr rfl (fun i _ => hw (z i))
  · intro hγ G X fg fx dg dx ng nx decode good
    refine le_trans (ContrastLower.random_lower decode hp hb hg hγ) (le_of_eq ?_)
    refine Finset.sum_congr ?_ ?_
    · apply Finset.filter_congr
      intro z _
      apply not_congr
      constructor
      · intro h u c hu
        exact h u c (fun i j => (ha _ _).mp (hu i j))
      · intro h u c hu
        exact h u c (fun i j => (ha _ _).mpr (hu i j))
    · intro z _
      exact Finset.prod_congr rfl (fun i _ =>
        Finset.prod_congr rfl (fun j _ => (hw (z i j)).symm))
