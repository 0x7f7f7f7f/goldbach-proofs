import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.TransferEliminate

/-!
The fourfold average is controlled by the unweighted box average and the
two cube estimates. The leading constant does not use the kernel bound.
-/

open Finset
open scoped BigOperators

noncomputable section
namespace EG02

variable {P : ℕ} [Fact P.Prime]

theorem transfer {F G H K ν ρ : ZMod P → ℝ} {C B Z e : ℝ} {z : ZMod P}
    (h2 : (2 : ZMod P) ≠ 0) (h3 : (3 : ZMod P) ≠ 0) (hz : z ≠ 0) (hz1 : z - 1 ≠ 0)
    (hC : 0 ≤ C) (hB : 1 ≤ B) (hZ : 1 ≤ Z) (he : 0 ≤ e)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ C * ν x)
    (hG : ∀ x, 0 ≤ G x ∧ G x ≤ C * (ρ x * ν x))
    (heF : (𝔼 x, F x) ≤ C) (heG : (𝔼 x, G x) ≤ C)
    (hν : ∀ x, 0 ≤ ν x ∧ ν x ≤ B) (hρ : ∀ x, 0 ≤ ρ x ∧ ρ x ≤ Z)
    (hH : ∀ x, |H x| ≤ 1) (hK : ∀ x, |K x| ≤ 1)
    (hu : cube (fun x => ν x - 1) ≤ e ^ 8)
    (hv : cube (fun x => ρ x * (ν x - 1)) ≤ e ^ 8) :
    (count4 F G (form H K z)) ^ 4 ≤ C ^ 8 * (box ρ (form H K z) + 4 * B ^ 3 * Z ^ 2 * e) := by
  have h₁ := Transfer.weighted_corner (U := ν) (W := fun x => ρ x * ν x) (form H K z) hC
    (fun x => (hF x).1) (fun x => (hG x).1) heF heG (fun x => (hF x).2) (fun x => (hG x).2)
  have h₂ := Transfer.eliminate h2 h3 hz hz1 hB hZ he hν hρ hH hK hu hv
  exact h₁.trans <| mul_le_mul_of_nonneg_left
    (sub_le_iff_le_add'.mp ((le_abs_self _).trans h₂)) (by positivity)

end EG02
