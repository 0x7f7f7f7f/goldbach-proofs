import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.Transfer
import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.TransferSelect
import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.FreqKernel

/-!
Apply the transfer estimate to a whole finite set of slopes.
The field size keeps the four coefficients used as divisors nonzero.
-/

open Finset
open scoped BigOperators

noncomputable section
namespace EG02.Transfer

variable {P : ℕ} [Fact P.Prime]

private theorem valid_slope {Z z : ℕ} (hZ : 2 ≤ Z) (hp : 40 * Z ^ 2 < P)
    (hlo : Z ≤ z) (hhi : z ≤ 2 * Z) :
    (2 : ZMod P) ≠ 0 ∧ (3 : ZMod P) ≠ 0 ∧ (z : ZMod P) ≠ 0 ∧ (z : ZMod P) - 1 ≠ 0 := by
  have hz : Z ≤ Z ^ 2 := Nat.le_self_pow (by decide) _
  have hcast (x : ℕ) (hx : 0 < x) (hxp : x < P) : (x : ZMod P) ≠ 0 := by
    intro h
    exact hxp.not_ge (Nat.le_of_dvd hx ((ZMod.natCast_eq_zero_iff _ _).mp h))
  refine ⟨?_, ?_, hcast z (by omega) (by omega), sub_ne_zero.mpr ?_⟩
  · simpa using hcast 2 (by decide) (by omega)
  · simpa using hcast 3 (by decide) (by omega)
  · intro h
    have hh := congrArg ZMod.val h
    have h₁ := ZMod.val_natCast_of_lt (show 1 < P by omega)
    rw [Nat.cast_one] at h₁
    rw [ZMod.val_natCast_of_lt (show z < P by omega), h₁] at hh
    omega

theorem moment_bound {F G ν : ZMod P → ℝ} {B e : ℝ}
    (Z : ℕ) (S : Finset ℕ) (hZ : 2 ≤ Z) (hp : 40 * Z ^ 2 < P)
    (hS : ∀ z ∈ S, Z ≤ z ∧ z ≤ 2 * Z) (hB : 1 ≤ B) (he : 0 ≤ e)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 4 * ν x)
    (hG : ∀ x, 0 ≤ G x ∧ G x ≤ 4 * (kernel Z x * ν x))
    (heF : (𝔼 x, F x) ≤ 4) (heG : (𝔼 x, G x) ≤ 4)
    (hν : ∀ x, 0 ≤ ν x ∧ ν x ≤ B)
    (hu : cube (fun x => ν x - 1) ≤ e ^ 8)
    (hv : cube (fun x => kernel Z x * (ν x - 1)) ≤ e ^ 8)
    (ht : (S.card : ℝ) * (4 * B ^ 3 * (Z : ℝ) ^ 2 * e) ≤ 1)
    (H K : ZMod P → ℝ) (hH : ∀ x, |H x| ≤ 1) (hK : ∀ x, |K x| ≤ 1)
    (hbox : (∑ z ∈ S, box (kernel Z) (form H K z)) ≤ 11) :
    (∑ z ∈ S, count4 F G (form H K z) ^ 4) ≤ allowance := by
  have hZ' : 1 ≤ (Z : ℝ) := by exact_mod_cast (show 1 ≤ Z by omega)
  have hρ (x : ZMod P) : 0 ≤ kernel Z x ∧ kernel Z x ≤ (Z : ℝ) :=
    ⟨kernel_nonneg Z x, kernel_le Z x⟩
  have hbound (z : ℕ) (hz : z ∈ S) :
      count4 F G (form H K z) ^ 4 ≤
      4 ^ 8 * (box (kernel Z) (form H K z) + 4 * B ^ 3 * (Z : ℝ) ^ 2 * e) := by
    obtain ⟨h2, h3, hz₀, hz₁⟩ := valid_slope hZ hp (hS z hz).1 (hS z hz).2
    exact transfer h2 h3 hz₀ hz₁ (by norm_num) hB hZ' he
      hF hG heF heG hν hρ hH hK hu hv
  have total := sum_le_sum hbound
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul] at total
  exact total.trans (mul_le_mul_of_nonneg_left
    ((add_le_add hbox ht).trans (by norm_num : (11 : ℝ) + 1 ≤ 12)) (by positivity))

end EG02.Transfer
