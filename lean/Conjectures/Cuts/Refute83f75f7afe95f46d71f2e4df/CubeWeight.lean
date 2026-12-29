import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.CubeSmall
import Mathlib.Tactic.FieldSimp

open Finset

noncomputable section
namespace EG02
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
  let M := fun i : ℕ => D.filter (fun u => i ∣ u)
  have hi : ∀ i, Y^52 < i → (M i).card ≤ d / Y^52 := by
    intro i hi
    refine (multiples_le (S := M i) (d := d) (hp.trans hi) ?_).trans ?_
    · intro u hu
      obtain ⟨hu', hdiv⟩ := mem_filter.mp hu
      exact ⟨h.pos hu', (h u hu').2.1, hdiv⟩
    · exact Nat.div_le_div_left hi.le hp
  obtain ⟨_, _, i, j, hpi, hpj, hi', hj, rfl⟩ := h t ht
  have he : bad D (i*j) ⊆ M i ∪ M j := by
    intro u hu
    obtain ⟨hu', hn⟩ := mem_filter.mp hu
    by_cases hi : i ∣ u
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hu', hi⟩))
    · have hd : j ∣ u := by
        by_contra hn'
        exact hn (Nat.coprime_mul_iff_left.mpr
          ⟨hpi.coprime_iff_not_dvd.mpr hi, hpj.coprime_iff_not_dvd.mpr hn'⟩)
      exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hu', hd⟩))
  rw [two_mul]
  exact (card_le_card he).trans ((card_union_le _ _).trans
    (Nat.add_le_add (hi _ hi') (hi _ (hi'.trans hj))))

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
end EG02
