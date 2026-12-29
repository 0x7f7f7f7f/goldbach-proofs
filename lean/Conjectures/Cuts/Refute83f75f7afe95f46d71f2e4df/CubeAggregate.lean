import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.CubeCompare

open Finset
open scoped BigOperators

noncomputable section
namespace EG02
namespace Cube

variable {P : ℕ} [Fact P.Prime]

theorem corr_mean {Y d t : ℕ} {D : Finset ℕ} (hY : 2 ≤ Y) (hd : 1 ≤ d) (hP : P ≤ Y^2010)
    (h : Family Y d D) (ht : t ∈ D) (hm : mass D ≤ 1)
    {Z : ℝ} {ρ : ZMod P → ℝ} (hZ : 1 ≤ Z) (hρ : ∀ x, |ρ x| ≤ Z)
    (hρ' : ∀ x, |ρ (x+1)-ρ x| ≤ 100*Z^2/P) :
    (𝔼 i : ZMod P, 𝔼 j : ZMod P, |corr ρ t D i j|) ≤
      408 * Z^5 * (d:ℝ)^7 / P + Z^4 * 1601^2 * (48 / (Y:ℝ)^52 * (t:ℝ)⁻¹) := by
  calc
    _ ≤ 𝔼 i : ZMod P, 𝔼 j : ZMod P,
        (408 * Z^5 * (d:ℝ)^7 / P + Z^4 * 1601^2 * err D t i j) := by
      apply expect_le_expect
      intro i _
      exact expect_le_expect fun j _ => corr_all hY hP h ht hm hZ hρ hρ' i j
    _ ≤ _ := by
      simp only [expect_add_distrib, Fintype.expect_const, ← mul_expect]
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (err_expect hY hd h ht) (by positivity))

theorem aggregate {Y d : ℕ} {D : Finset ℕ} (hY : 2 ≤ Y) (hd : 1 ≤ d) (hP : P ≤ Y^2010)
    (h : Family Y d D) (hm : mass D ≤ 1)
    {Z : ℝ} {ρ : ZMod P → ℝ} (hZ : 1 ≤ Z) (hρ : ∀ x, |ρ x| ≤ Z)
    (hρ' : ∀ x, |ρ (x+1)-ρ x| ≤ 100*Z^2/P) :
    (𝔼 i : ZMod P, 𝔼 j : ZMod P, |𝔼 x : ZMod P, face (fun y => ρ y * combo D y) i j x|) ≤
      408 * Z^5 * (d:ℝ)^8 / P + Z^4 * 1601^2 * (48 / (Y:ℝ)^52) := by
  have hz : 0 ≤ Z := zero_le_one.trans hZ
  have hc : (D.card:ℝ) ≤ d := by exact_mod_cast h.card_le
  calc
    _ ≤ 𝔼 i : ZMod P, 𝔼 j : ZMod P, ∑ t ∈ D, |corr ρ t D i j| := by
      apply expect_le_expect
      intro i _
      apply expect_le_expect
      intro j _
      rw [face_sum]
      exact abs_sum_le_sum_abs _ _
    _ = ∑ t ∈ D, 𝔼 i : ZMod P, 𝔼 j : ZMod P, |corr ρ t D i j| := by
      simp only [expect_sum_comm]
    _ ≤ ∑ t ∈ D, (408 * Z^5 * (d:ℝ)^7 / P + Z^4 * 1601^2 * (48 / (Y:ℝ)^52 * (t:ℝ)⁻¹)) :=
      sum_le_sum fun t ht => corr_mean hY hd hP h ht hm hZ hρ hρ'
    _ = (D.card:ℝ) * (408 * Z^5 * (d:ℝ)^7 / P) +
        Z^4 * 1601^2 * (48 / (Y:ℝ)^52 * mass D) := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← mul_sum]
      rfl
    _ ≤ (d:ℝ) * (408 * Z^5 * (d:ℝ)^7 / P) +
        Z^4 * 1601^2 * (48 / (Y:ℝ)^52 * 1) := by gcongr
    _ = _ := by ring

end Cube
end EG02
