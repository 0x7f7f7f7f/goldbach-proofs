import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Geo

noncomputable section
open scoped Classical
namespace MCV.Geo

theorem y_injective : Function.Injective y := by
  unfold Function.Injective
  decide +kernel

theorem y_ne_zero (j : Y) : y j ≠ 0 := by
  revert j
  decide +kernel

theorem bar_bar (j : Y) : bar (bar j) = j := by
  simp [bar]

theorem bar_ne (j : Y) : bar j ≠ j := by
  revert j
  decide +kernel

theorem tri_zero (i j : I) : tri 0 i j ↔ ∃ b : Y, i = y b ∧ j = y (bar b) := by
  revert i j
  decide +kernel

theorem tri_zero_rev (i j : I) : tri 0 i j ↔ ∃ b : Y, y b = i ∧ y (bar b) = j := by
  rw [tri_zero]
  exact exists_congr fun _ => and_congr eq_comm eq_comm

private theorem weight_injective : Function.Injective wt := by
  unfold Function.Injective
  decide +kernel

theorem tri_left_unique {i p j k : I} (h : tri i j k) (h' : tri p j k) : i = p := by
  apply weight_injective
  funext s
  have hs := h s
  have hs' := h' s
  omega

theorem tri_right_unique {i j a b : I} (ha : tri i j a) (hb : tri i j b) : a = b := by
  apply weight_injective
  funext s
  have hs := ha s
  have hs' := hb s
  omega

theorem tri_repeat (i j : I) : ¬ tri i i j := by
  revert i j
  decide +kernel

theorem adj_X {i : I} (hi : X i) : Adj i 0 ∧ Adj 0 i := by
  revert i
  decide +kernel

theorem adj_y (j : Y) : ∃ i, X i ∧ Adj i (y j) := by
  revert j
  decide +kernel

theorem adj_pair {i j : Y} (hne : i ≠ j) (hb : i ≠ bar j) : Adj (y i) (y j) := by
  revert i j
  decide +kernel

-- This linear functional has three levels, separating the origin, X and the five pairs.
private def level (i : I) : ℤ :=
  6 * wt i 0 + 3 * wt i 1 + 4 * wt i 2 + 2 * wt i 3 + 5 * wt i 4 + 4 * wt i 5

private theorem levels : ∀ i, (level i = 4 ↔ i = 0) ∧ (level i = 1 ↔ X i) ∧
    (level i = -2 ↔ ∃ j, i = y j) ∧ (level i = 4 ∨ level i = 1 ∨ level i = -2) := by
  decide +kernel

private theorem level_shift {r s p q : I} (h : Shift r s p q) :
    level r - level s = level p - level q := by
  unfold level
  linarith only [h 0, h 1, h 2, h 3, h 4, h 5]

theorem shift_X {i r s : I} (hi : X i) (h : Shift r s i 0) :
    (r = i ∧ s = 0) ∨ ((∃ j, r = y j) ∧ X s) := by
  have he := level_shift h
  rw [(levels i).2.1.mpr hi, (levels 0).1.mpr rfl] at he
  have hr := (levels r).2.2.2
  have hs := (levels s).2.2.2
  by_cases h₀ : level s = 4
  · have hz := (levels s).1.mp h₀
    refine Or.inl ⟨weight_injective ?_, hz⟩
    subst s
    funext j
    have hj := h j
    omega
  exact Or.inr ⟨(levels r).2.2.1.mp (by omega), (levels s).2.1.mp (by omega)⟩

theorem shift_zero {i r s : I} (hi : X i) (h : Shift r s 0 i) :
    (r = 0 ∧ s = i) ∨ (X r ∧ ∃ j, s = y j) := by
  have hs : Shift s r i 0 := by
    intro j
    have hj := h j
    omega
  exact (shift_X hi hs).imp And.symm And.symm

private theorem pair_test :
    ∀ i j r s : Y, i ≠ j → i ≠ bar j → Shift (y r) (y s) (y i) (y j) →
      (r = i ∧ s = j) ∨ (r = bar j ∧ s = bar i) := by
  decide +kernel

theorem shift_pair {i j : Y} {r s : I} (hne : i ≠ j) (hb : i ≠ bar j)
    (h : Shift r s (y i) (y j)) :
    (r = y i ∧ s = y j) ∨ (r = y (bar j) ∧ s = y (bar i)) ∨ (X r ∧ X s) := by
  have he := level_shift h
  rw [(levels (y i)).2.2.1.mpr ⟨i, rfl⟩, (levels (y j)).2.2.1.mpr ⟨j, rfl⟩] at he
  have hs : level s = level r := by omega
  rcases (levels r).2.2.2 with hr | hr | hr
  · have h₁ := (levels r).1.mp hr
    have h₂ := (levels s).1.mp (hs.trans hr)
    exfalso
    apply hne
    apply y_injective
    apply weight_injective
    funext k
    have hk := h k
    rw [h₁, h₂] at hk
    omega
  · exact Or.inr (Or.inr ⟨(levels r).2.1.mp hr, (levels s).2.1.mp (hs.trans hr)⟩)
  · obtain ⟨r', er⟩ := (levels r).2.2.1.mp hr
    obtain ⟨s', es⟩ := (levels s).2.2.1.mp (hs.trans hr)
    subst r s
    rcases pair_test i j r' s' hne hb h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)

end MCV.Geo
