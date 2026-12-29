import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Geo

noncomputable section
open scoped Classical
namespace MCV.Geo

private def grade (i : I) : ℤ :=
  6 * wt i 0 + 3 * wt i 1 + 4 * wt i 2 + 2 * wt i 3 + 5 * wt i 4 + 4 * wt i 5

private theorem grade_all : ∀ i : I, (grade i = 1 ↔ X i) ∧
    (grade i = -2 ↔ ∃ b, y b = i) := by
  unfold X
  decide +kernel

private theorem grade_tri {i j k : I} (ht : tri i j k) :
    grade i + grade j + grade k = 0 := by
  unfold grade
  linarith only [ht 0, ht 1, ht 2, ht 3, ht 4, ht 5]

theorem x_tri_y {i j : I} {b : Y} (hi : X i) (ht : tri i j (y b)) : X j := by
  have h := grade_tri ht
  rw [(grade_all i).1.mpr hi, (grade_all (y b)).2.mpr ⟨b, rfl⟩] at h
  exact (grade_all j).1.mp (by omega)

theorem x_tri_x {i j p : I} (hi : X i) (hp : X p) (ht : tri i j p) : ∃ b, y b = j := by
  have h := grade_tri ht
  rw [(grade_all i).1.mpr hi, (grade_all p).1.mpr hp] at h
  exact (grade_all j).2.mp (by omega)

-- Bit s records which member of pair s occurs on a line through i.
private def side (i : I) (s : Fin 5) : Bool :=
  Nat.testBit (![0, 31, 7, 11, 19, 13, 21, 14, 25, 22, 26, 1, 28, 2, 0, 4, 0, 8, 0, 16, 0, 0, 0, 0, 0, 0, 0] i) s.val

private theorem x_side_all : ∀ i : I, X i → ∀ b : Y,
    (∃ j, X j ∧ tri i j (y b)) ↔ b.2 = side i b.1 := by
  unfold X tri
  decide +kernel

-- The first four pairs distinguish all sixteen spin weights.
private theorem x_side_inj : ∀ i : I, X i → ∀ j : I, X j →
    i = j ∨ ∃ b : Fin 5, b ≠ 4 ∧ side i b ≠ side j b := by
  unfold X
  decide +kernel

theorem x_partner_exclusive (i : I) (hi : X i) (b : Y) :
    (∃ j, X j ∧ tri i j (y b)) ↔ ¬ ∃ j, X j ∧ tri i j (y (bar b)) := by
  rw [x_side_all i hi, x_side_all i hi]
  simp [bar]

theorem x_partner (i : I) (hi : X i) (b : Y) :
    (∃ j, X j ∧ tri i j (y b)) ∨ (∃ j, X j ∧ tri i j (y (bar b))) :=
  or_iff_not_imp_left.mpr fun h => by_contradiction fun h' =>
    h ((x_partner_exclusive i hi b).mpr h')

theorem x_separate {i j : I} (hi : X i) (hj : X j)
    (h : ∀ b : Y, b.1 ≠ 4 → (∃ p, X p ∧ tri j p (y b)) →
      (∃ q, X q ∧ tri i q (y b))) : j = i := by
  rcases x_side_inj j hj i hi with he|⟨b,hb,hh⟩
  · exact he
  · let t : Y := (b, side j b)
    have h' := h t hb ((x_side_all j hj t).mpr rfl)
    exact (hh ((x_side_all i hi t).mp h')).elim

end MCV.Geo
