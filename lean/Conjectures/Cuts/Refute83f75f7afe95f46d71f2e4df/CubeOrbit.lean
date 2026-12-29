import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.CubeStep
import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.CubeFace

open Finset
open scoped BigOperators

noncomputable section
namespace EG02
namespace Cube

variable {P : ℕ} [Fact P.Prime]

/-- Replacing the point by an average of translates leaves the outer mean fixed. -/
theorem orbit {t : ℕ} (ht : 0 < t) (b : ℕ) (F : ZMod P → ℝ) :
    (𝔼 x : ZMod P, F x) =
      𝔼 x : ZMod P, 𝔼 j ∈ range t, F (x + ((j*b:ℕ) : ZMod P)) := by
  rw [expect_comm]
  simp only [move, expect_const (nonempty_range_iff.mpr ht.ne')]

def aligned (t u v w : ℕ) (h k : ZMod P) :=
  four (atom t) (atom u) (atom v) (atom w) h k

theorem aligned_abs {t u v w : ℕ} (ht : 0 < t) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (h k x : ZMod P) : |aligned t u v w h k x| ≤ 1 := by
  simpa only [one_pow, aligned, four] using
    (abs_prod4 (atom_abs ht x) (atom_abs hu (x+h)) (atom_abs hv (x+k))
      (atom_abs hw (x+h+k)))

theorem atom_stationary {y : ZMod P} {t b m u : ℕ}
    (hy : mark (t*b) y < 1) (hm : m < t) (hu : u ∣ b) :
    atom u (y + ((m*b : ℕ) : ZMod P)) = atom u y := by
  obtain ⟨h0,h1⟩ := mark_lt hy
  exact atom_keep h0 ((Nat.add_le_add le_rfl (Nat.mul_le_mul_right b hm.le)).trans_lt h1)
    (dvd_mul_of_dvd_right hu m)

/-- The first factor runs through a full period and the other three stay fixed. -/
theorem aligned_zero {t u v w b : ℕ} (ht : 0 < t) (htb : t.Coprime b)
    (hu : u ∣ b) (hv : v ∣ b) (hw : w ∣ b)
    {h k x : ZMod P} (hb : boundary (t*b) h k x < 1) :
    (𝔼 j ∈ range t, aligned t u v w h k (x + ((j*b : ℕ) : ZMod P))) = 0 := by
  obtain ⟨h0,h1,h2,h3⟩ := boundary_lt hb
  obtain ⟨hx,hy⟩ := mark_lt h0
  calc
    _ = 𝔼 j ∈ range t, atom t (x + ((j*b : ℕ) : ZMod P)) *
        atom u (x+h) * atom v (x+k) * atom w (x+h+k) := by
      apply expect_congr rfl
      intro j hj
      unfold aligned four
      rw [add_right_comm x ((j*b : ℕ) : ZMod P) h, add_right_comm x ((j*b : ℕ) : ZMod P) k, add_right_comm (x+h) ((j*b : ℕ) : ZMod P) k,
        atom_stationary h1 (mem_range.mp hj) hu, atom_stationary h2 (mem_range.mp hj) hv,
        atom_stationary h3 (mem_range.mp hj) hw]
    _ = 0 := by
      rw [← expect_mul, ← expect_mul, ← expect_mul, atom_period ht htb hx hy]
      simp

theorem aligned_mean {t u v w b : ℕ} (ht : 0 < t) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (htb : t.Coprime b) (hub : u ∣ b) (hvb : v ∣ b) (hwb : w ∣ b)
    (h k x : ZMod P) :
    |𝔼 j ∈ range t, aligned t u v w h k (x + ((j*b : ℕ) : ZMod P))| ≤ boundary (t*b) h k x := by
  by_cases hb : boundary (t*b) h k x < 1
  · rw [aligned_zero ht htb hub hvb hwb hb, abs_zero]
    exact boundary_nonneg _ _ _ _
  · refine (abs_expect_le _ _).trans ?_
    apply expect_le (nonempty_range_iff.mpr ht.ne')
    intro j _
    exact (aligned_abs ht hu hv hw _ _ _).trans (le_of_not_gt hb)

end Cube
end EG02
