import Conjectures.LanglandsBridges.AffineOppositionShiftObstruction.Graded
import Conjectures.LanglandsBridges.AffineOppositionShiftObstruction.Signed

noncomputable section
namespace Shift
open ECO

variable {k : Type} [Field k] {p r n : ℕ}

theorem lower_height {a : Fin n → Vec r} (ha : Good p a)
    {H : ℤ} (hH : 0 < H) (hw : ∀ i, (wt a i : ℤ) < H)
    (j : Slot r n) : 1-H ≤ ht (root a j) := by
  rcases j with q | ⟨s,i⟩
  · rw [root_cart,ht_zero]
    omega
  have hp := ht_pos ha i
  have h := hw i
  cases s <;> simp only [root_neg,root_pos,ht_neg,ht_wt ha] <;> omega

theorem residue {H h : ℤ} (hH : 0 < H) (hh : 1 - H ≤ h) (hu : h < H)
    (f : PowerSeries k) (hc : PowerSeries.coeff 0 f = if h = 1 then 1 else 0)
    (ht : h = 1 - H → PowerSeries.coeff 1 f ≠ 0) (m : ℤ)
    (hg : -1 ≤ m * H - h) :
    (HahnSeries.coeff (algebraMap (PowerSeries k) (LaurentSeries k) f) (-m) ≠ 0 ↔
      m * H - h = -1) := by
  change (HahnSeries.coeff (f : LaurentSeries k) (-m) ≠ 0 ↔ _)
  rw [PowerSeries.coeff_coe]
  rcases lt_trichotomy m 0 with hm | hm | hm
  · have h₁ := mul_le_mul_of_nonneg_right (show m ≤ -1 by omega) hH.le
    have h₂ : m = -1 := by
      by_contra! h
      have h₃ := mul_le_mul_of_nonneg_right (show m ≤ -2 by omega) hH.le
      omega
    have he : h = 1-H := by omega
    subst m
    simp only [neg_neg,show ¬ (1:ℤ) < 0 by decide,ite_false,Int.natAbs_one,ht he,ne_eq,not_false_eq_true,true_iff]
    omega
  · subst m
    simp only [neg_zero,lt_self_iff_false,ite_false,Int.natAbs_zero,hc,zero_mul]
    split <;> simp <;> omega
  · have h' := mul_le_mul_of_nonneg_right (show 1 ≤ m by omega) hH.le
    rw [ite_eq_left (by omega)]
    simp only [ne_eq,not_true_eq_false,false_iff]
    omega

theorem generic_of_pair {J : Type} (w : J → ℤ) (H d : ℤ) (hH : 0 < H)
    (y : J → LaurentSeries k)
    (hy : ∀ j m, -d ≤ m * H - w j → ((y j).coeff (-m) ≠ 0 ↔ m * H - w j = -d)) :
    Generic H d w y := by
  apply Generic.mk hH
  intro j m hm
  have h := hy j (-m) (by rw [neg_mul]; omega)
  rw [neg_neg,neg_mul] at h
  exact h.trans (by omega)

theorem shift_degree {J : Type} (w : J → ℤ) (H : ℤ) (hH : 0 < H)
    (z : J → LaurentSeries k) (c : LaurentSeries k) (hc : c ≠ 0)
    (hz : ∀ j m, 1 ≤ m * H - w j → ((c * z j).coeff (-m) ≠ 0 ↔ m * H - w j = 1)) :
    ∃ d, d % H = H-1 ∧ Generic H d w z := by
  have h := generic_of_pair w H (-1) hH (fun j => c * z j) (by simpa using hz)
  have h' := h.smul hH (inv_ne_zero hc)
  simp only [inv_mul_cancel_left₀ hc] at h'
  refine ⟨_,?_,h'⟩
  rw [Int.add_mul_emod_self_right]
  have he : (-1:ℤ) = H - 1 + (-1) * H := by ring
  conv_lhs => lhs; rw [he]
  rw [Int.add_mul_emod_self_right,Int.emod_eq_of_lt (by omega) (by omega)]

end Shift
