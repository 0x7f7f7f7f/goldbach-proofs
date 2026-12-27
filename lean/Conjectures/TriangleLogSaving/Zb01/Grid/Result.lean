import Conjectures.TriangleLogSaving.Zb01.Basic
import Conjectures.TriangleLogSaving.Zb01.Grid.Angles
import Conjectures.TriangleLogSaving.Zb01.Grid.Blocks

noncomputable section
open Polynomial
open scoped Real
namespace ZeroWindow
namespace Grid

variable {S : Finset ℝ} {T y : ℝ} {n p j : ℕ}

/- Ceiling minus one implements the open left and closed right endpoints. -/
lemma cell_exists (ht : 0 < T) (hn : 0 < n) (hy : y ∈ S) (hy0 : 0 < y) (hyt : y ≤ T) :
    ∃ j ∈ Finset.range n, y ∈ cell S T n j := by
  let d := T / (n:ℝ)
  have hd : 0 < d := by unfold d; positivity
  have hend : (n:ℝ) * d = T := mul_div_cancel₀ T (by positivity : (n:ℝ) ≠ 0)
  have hu : ⌈y/d⌉₊ ≤ n := Nat.ceil_le.mpr ((div_le_iff₀ hd).mpr (hyt.trans_eq hend.symm))
  have hp : 0 < ⌈y/d⌉₊ := Nat.ceil_pos.mpr (div_pos hy0 hd)
  let j := ⌈y/d⌉₊ - 1
  have hj : j < ⌈y/d⌉₊ := Nat.sub_lt hp zero_lt_one
  have hceil : j + 1 = ⌈y/d⌉₊ := Nat.sub_add_cancel hp
  refine ⟨j, Finset.mem_range.mpr (hj.trans_le hu), Finset.mem_filter.mpr ⟨hy, ?_, ?_⟩⟩
  · exact (lt_div_iff₀ hd).mp (Nat.lt_ceil.mp hj)
  · have h := (div_le_iff₀ hd).mp (Nat.le_ceil (y/d))
    rw [← hceil, Nat.cast_add, Nat.cast_one] at h
    exact h

def pair (S : Finset ℝ) (T : ℝ) (n p j : ℕ) : ℂ[X] :=
  padded (cell S T n j) (π/T) p (fun y => -y) (leftRoot n j) *
    padded (cell S T n j) (π/T) p id (rightRoot n j)

lemma pair_match (ht : 0 < T) (hc : (∑ y ∈ cell S T n j, mu y) ≤ p) :
    Matched (π/n) (p+p) (pair S T n p j)
      ((X - C (leftRoot n j))^p * (X - C (rightRoot n j))^p) := by
  have hδ : 0 ≤ π / (n:ℝ) := by positivity
  exact (padded_match _ (π/T) p (fun y => -y) (leftRoot n j) hδ (norm_turn _) hc
    (fun _ hy => (distances ht hy).1)).mul
    (padded_match _ (π/T) p id (rightRoot n j) hδ (norm_turn _) hc
      (fun _ hy => (distances ht hy).2))

lemma pair_covers (p : ℕ) (hy : y ∈ cell S T n j) :
    factor (π/T) y ^ mu y ∣ pair S T n p j ∧
    factor (π/T) (-y) ^ mu y ∣ pair S T n p j := by
  unfold pair
  exact ⟨(padded_dvd hy (π/T) p id (rightRoot n j)).trans (dvd_mul_left _ _),
    (padded_dvd hy (π/T) p (fun u => -u) (leftRoot n j)).trans (dvd_mul_right _ _)⟩

end Grid

open Grid in
theorem matched_grid {S : Finset ℝ} {A T : ℝ} {n p : ℕ}
    (hd : Data S A T) (ht : 0 < T) (hn : 0 < n)
    (hc : ∀ j : ℕ, j < n → (∑ y ∈ cell S T n j, mu y) ≤ p) :
    ∃ P : ℂ[X], covers S (Real.pi/T) P ∧
      Matched (Real.pi/n) (2*n*p) P ((X^(2*n)-1)^p) := by
  refine ⟨∏ j ∈ Finset.range n, pair S T n p j, ?_, ?_⟩
  · intro y hy
    obtain ⟨⟨hy0, _⟩, hyt⟩ := (hd.spec y).mp hy
    obtain ⟨j, hj, hjy⟩ := cell_exists ht hn hy hy0 hyt
    have hdvd := Finset.dvd_prod_of_mem (pair S T n p) hj
    exact ⟨(pair_covers p hjy).1.trans hdvd, (pair_covers p hjy).2.trans hdvd⟩
  · have h := match_product (Finset.range n) (fun _ => p+p) (pair S T n p)
      (fun j => (X - C (leftRoot n j))^p * (X - C (rightRoot n j))^p)
      (fun j hj => pair_match ht (hc j (Finset.mem_range.mp hj)))
    rw [reference hn p, Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul,
      show n * (p+p) = 2*n*p by ring] at h
    exact h

end ZeroWindow
