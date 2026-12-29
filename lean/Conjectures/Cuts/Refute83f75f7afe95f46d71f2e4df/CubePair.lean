import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.CubeGood

open Finset
open scoped BigOperators

noncomputable section
namespace EG02
namespace Cube

variable {P : ℕ} [Fact P.Prime]

/-- Sum over the possible locations of a collision with the origin. -/
def shiftSum (g : ZMod P → ℝ) (i j x : ZMod P) := g (x+i) + g (x+j) + g (x+i+j)

theorem shift_expect (g : ZMod P → ℝ) (x : ZMod P) :
    (𝔼 i : ZMod P, 𝔼 j : ZMod P, shiftSum g i j x) = 3 * (𝔼 y : ZMod P, g y) := by
  simp only [shiftSum, expect_add_distrib, Fintype.expect_const, move_left]
  ring

theorem swap_three (F : ZMod P → ZMod P → ZMod P → ℝ) :
    (𝔼 i : ZMod P, 𝔼 j : ZMod P, 𝔼 x : ZMod P, F i j x) =
      𝔼 x : ZMod P, 𝔼 i : ZMod P, 𝔼 j : ZMod P, F i j x := by
  conv_rhs => rw [expect_comm]
  apply expect_congr rfl
  intro i _
  exact expect_comm _ _ _

theorem pair_expect (f g : ZMod P → ℝ) :
    (𝔼 i : ZMod P, 𝔼 j : ZMod P, 𝔼 x : ZMod P, f x * shiftSum g i j x) =
      (𝔼 x : ZMod P, f x) * (3 * (𝔼 y : ZMod P, g y)) := by
  rw [swap_three]
  simp only [← mul_expect, shift_expect]
  rw [expect_mul]

def err (D : Finset ℕ) (t : ℕ) (i j : ZMod P) : ℝ :=
  𝔼 x : ZMod P, |atom t x| * shiftSum (fun y => |combo (bad D t) y|) i j x

theorem err_expect {Y d t : ℕ} {D : Finset ℕ} (hY : 2 ≤ Y) (hd : 1 ≤ d)
    (h : Family Y d D) (ht : t ∈ D) :
    (𝔼 i : ZMod P, 𝔼 j : ZMod P, err D t i j) ≤
      (48 / (Y:ℝ)^52) * (t:ℝ)⁻¹ := by
  have ht' := expect_atom_abs (P := P) (h.pos ht)
  have he := expect_combo_abs (P := P) (S := bad D t)
    (fun _ hu => h.pos (mem_filter.mp hu).1)
  have hg := he.trans (mul_le_mul_of_nonneg_left (bad_mass hY hd h ht)
    (show (0:ℝ) ≤ 2 by norm_num))
  unfold err
  rw [pair_expect]
  have h0 : 0 ≤ 𝔼 y : ZMod P, |combo (bad D t) y| := expect_nonneg fun _ _ => abs_nonneg _
  calc
    _ ≤ (2 * (t:ℝ)⁻¹) * (3 * (2 * (4 / (Y:ℝ)^52))) := by
      exact mul_le_mul ht' (mul_le_mul_of_nonneg_left hg (by norm_num))
        (by positivity) (by positivity)
    _ = _ := by ring

end Cube
end EG02
