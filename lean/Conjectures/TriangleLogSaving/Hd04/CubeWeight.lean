import Conjectures.TriangleLogSaving.Hd04.CubeSmall
import Mathlib.Tactic.FieldSimp

open Finset

noncomputable section
namespace HD04
namespace Cube

variable {P : ℕ} [Fact P.Prime]


def good (D : Finset ℕ) (t : ℕ) : Finset ℕ := D.filter fun u => t.Coprime u

def bad (D : Finset ℕ) (t : ℕ) : Finset ℕ := D.filter fun u => ¬ t.Coprime u

theorem good_sub (D : Finset ℕ) (t : ℕ) : good D t ⊆ D := filter_subset _ _

/-- Count distinct positive multiples in a bounded set. -/
theorem multiples_le {S : Finset ℕ} {d t : ℕ} (ht : 0 < t)
    (h : ∀ m ∈ S, 0 < m ∧ m ≤ d ∧ t ∣ m) : S.card ≤ d / t := by
  have hs : S ⊆ (Icc 1 (d/t)).image (fun j => t*j) := by
    intro m hm
    obtain ⟨h1, h2, j, rfl⟩ := h m hm
    have hj : j ≠ 0 := by intro he; simp [he] at h1
    exact mem_image.mpr ⟨j, mem_Icc.mpr ⟨Nat.pos_of_ne_zero hj,
      (Nat.le_div_iff_mul_le ht).mpr (by rwa [Nat.mul_comm])⟩, rfl⟩
  have hc : S.card ≤ (Icc 1 (d/t)).card := (card_le_card hs).trans card_image_le
  simpa [Nat.card_Icc] using hc

theorem bad_card {Y d t : ℕ} {D : Finset ℕ} (hY : 2 ≤ Y) (h : Family Y d D)
    (ht : t ∈ D) : (bad D t).card ≤ 2 * (d / Y^52) := by
  have hp : 0 < Y^52 := Nat.pow_pos (by omega)
  obtain ⟨_, _, hpt, ht'⟩ := h t ht
  have hc : (bad D t).card ≤ d / t := by
    refine multiples_le hpt.pos ?_
    intro u hu
    obtain ⟨hu', hn⟩ := mem_filter.mp hu
    exact ⟨h.pos hu', (h u hu').2.1, by
      by_contra hdiv
      exact hn (hpt.coprime_iff_not_dvd.mpr hdiv)⟩
  exact (hc.trans (Nat.div_le_div_left ht'.le hp)).trans
    (Nat.le_mul_of_pos_left _ Nat.zero_lt_two)

/-- The dyadic range gives a uniform bound on the mass of excluded terms. -/
theorem bad_mass {Y d t : ℕ} {D : Finset ℕ} (hY : 2 ≤ Y) (hd : 1 ≤ d)
    (h : Family Y d D) (ht : t ∈ D) : mass (bad D t) ≤ 4 / (Y:ℝ)^52 := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d from hd)
  have hy : 0 < (Y:ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hc : ((bad D t).card : ℝ) * (Y:ℝ)^52 ≤ 2 * (d:ℝ) := by
    have hh : (bad D t).card * Y^52 ≤ 2*d := calc
      _ ≤ 2 * (d / Y^52) * Y^52 := Nat.mul_le_mul_right _ (bad_card hY h ht)
      _ ≤ 2*d := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    exact_mod_cast hh
  calc
    mass (bad D t) ≤ ∑ _u ∈ bad D t, 2 / (d:ℝ) := by
      apply sum_le_sum
      intro u hu
      have huD := (mem_filter.mp hu).1
      have hu' : 0 < (u:ℝ) := by exact_mod_cast (h.pos huD)
      rw [← one_div, div_le_div_iff₀ hu' hd', one_mul]
      exact_mod_cast (h u huD).1.le
    _ = ((bad D t).card : ℝ) * (2 / (d:ℝ)) := by simp
    _ ≤ 4 / (Y:ℝ)^52 := by
      rw [← mul_div_assoc, div_le_div_iff₀ hd' (by positivity)]
      linarith

end Cube
end HD04
