import Conjectures.TriangleLogSaving.Ec03.Base
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

/-!
Real averages and the two weighted Cauchy--Schwarz steps.
The factors lost in the inequalities depend on the actual means.
-/

open Finset
open scoped BigOperators

noncomputable section
namespace EC03.Transfer

section Averages

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem avg_congr {f g : X → ℝ} (h : ∀ x, f x = g x) :
    (𝔼 x, f x) = 𝔼 x, g x :=
  expect_congr rfl (fun x _ => h x)

theorem avg_swap (f : X → Y → ℝ) :
    (𝔼 x, 𝔼 y, f x y) = 𝔼 y, 𝔼 x, f x y :=
  expect_comm _ _ _

theorem avg_pair (f : X × Y → ℝ) :
    (𝔼 q, f q) = 𝔼 x, 𝔼 y, f (x, y) := by
  rw [← univ_product_univ, expect_product]

theorem avg_sq (f : X → ℝ) :
    (𝔼 x, f x) ^ 2 = 𝔼 x, 𝔼 x', f x * f x' := by
  rw [sq, expect_mul_expect]

theorem weighted_cauchy (w f : X → ℝ) (hw : ∀ x, 0 ≤ w x) :
    (𝔼 x, w x * f x) ^ 2 ≤ (𝔼 x, w x) * (𝔼 x, w x * f x ^ 2) := by
  have h := expect_mul_sq_le_sq_mul_sq univ (fun x => Real.sqrt (w x))
    (fun x => Real.sqrt (w x) * f x)
  have hsq (x : X) : Real.sqrt (w x) ^ 2 = w x := Real.sq_sqrt (hw x)
  have hmul (x : X) : Real.sqrt (w x) * (Real.sqrt (w x) * f x) = w x * f x := by
    rw [← mul_assoc, ← sq, hsq]
  simpa only [hmul, mul_pow, hsq] using h

theorem avg_swap_pairs (f : X → X → Y → Y → ℝ) :
    (𝔼 x, 𝔼 x', 𝔼 y, 𝔼 y', f x x' y y') =
      𝔼 y, 𝔼 y', 𝔼 x, 𝔼 x', f x x' y y' := by
  simpa only [avg_pair] using avg_swap
    (fun (p : X × X) (q : Y × Y) => f p.1 p.2 q.1 q.2)

end Averages

section Corners

variable {X : Type} [Fintype X]

def corner (U V W S : X → ℝ) (A : X → X → ℝ) : ℝ :=
   𝔼 x, 𝔼 x', 𝔼 y, 𝔼 y',
     U x * V x' * (W y * S y') * ((A x y * A x y') * (A x' y * A x' y'))

theorem corner_flip (U V W S : X → ℝ) (A : X → X → ℝ) :
    corner U V W S A = corner W S U V (fun y x => A x y) := by
  unfold corner
  rw [avg_swap_pairs]
  refine avg_congr fun _ => avg_congr fun _ => avg_congr fun _ => avg_congr fun _ => ?_
  dsimp only
  ac_rfl

theorem corner_sq (U W S : X → ℝ) (A : X → X → ℝ) :
    corner U U W S A =
      𝔼 y, 𝔼 y', W y * S y' * (𝔼 x, U x * A x y * A x y') ^ 2 := by
  unfold corner
  rw [avg_swap_pairs]
  refine avg_congr fun y => avg_congr fun y' => ?_
  rw [avg_sq, mul_expect]
  exact avg_congr fun _ => by rw [mul_expect]; exact avg_congr fun _ => by ac_rfl

theorem sq_expand (U G : X → ℝ) (A : X → X → ℝ) :
    (𝔼 x, U x * (𝔼 y, G y * A x y) ^ 2) =
      𝔼 y, 𝔼 y', G y * G y' * (𝔼 x, U x * A x y * A x y') := by
  have h1 : (𝔼 x, U x * (𝔼 y, G y * A x y) ^ 2) =
      𝔼 x, 𝔼 y, 𝔼 y', U x * (G y * A x y * (G y' * A x y')) := by
    refine avg_congr fun x => ?_
    rw [avg_sq, mul_expect]
    exact avg_congr fun _ => by rw [mul_expect]
  rw [h1, avg_swap]
  refine avg_congr fun y => ?_
  rw [avg_swap]
  exact avg_congr fun _ => by rw [mul_expect]; exact avg_congr fun _ => by ac_rfl

end Corners

section Weighted

variable {P : ℕ} [Fact P.Prime]

theorem corner_unit (ρ : ZMod P → ℝ) (A : ZMod P → ZMod P → ℝ) :
    corner (fun _ => 1) (fun _ => 1) ρ ρ A = box ρ A := by
  rw [corner_flip, corner_sq]
  simp only [box, one_mul]

private theorem pair_major {G ρ : ZMod P → ℝ}
    (hG : ∀ y, 0 ≤ G y ∧ G y ≤ 4 * ρ y)
    (L : ZMod P × ZMod P → ℝ) :
    (𝔼 p : ZMod P × ZMod P, G p.1 * G p.2 * L p)^2 ≤
      (𝔼 y, G y)^2 * (16 * (𝔼 p : ZMod P × ZMod P, ρ p.1 * ρ p.2 * L p^2)) := by
  have hρ (y) : 0 ≤ 4 * ρ y := (hG y).1.trans (hG y).2
  have hc := weighted_cauchy (fun p : ZMod P × ZMod P => G p.1 * G p.2) L
    (fun p => mul_nonneg (hG p.1).1 (hG p.2).1)
  rw [avg_pair (fun p : ZMod P × ZMod P => G p.1 * G p.2), ← avg_sq] at hc
  refine hc.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  rw [mul_expect]
  refine expect_le_expect fun p _ => ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact (mul_le_mul (hG p.1).2 (hG p.2).2 (hG p.2).1 (hρ p.1)).trans_eq (by ring)

theorem weighted_corner {F G ρ : ZMod P → ℝ} (A : ZMod P → ZMod P → ℝ)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (hG : ∀ y, 0 ≤ G y ∧ G y ≤ 4 * ρ y) :
    (count4 F G A) ^ 4 ≤ 16 * (𝔼 x, F x)^2 * (𝔼 y, G y)^2 * box ρ A := by
  let L (p : ZMod P × ZMod P) := 𝔼 x, (1 : ℝ) * A x p.1 * A x p.2
  have htwo := pair_major hG L
  have hcorner : (𝔼 p : ZMod P × ZMod P, ρ p.1 * ρ p.2 * L p^2) = box ρ A := by
    rw [avg_pair, ← corner_unit, corner_sq]
  rw [hcorner] at htwo
  have hc : count4 F G A = 𝔼 x, F x * (𝔼 y, G y * A x y) := by
    unfold count4
    refine avg_congr fun x => ?_
    rw [mul_expect]
    exact avg_congr fun y => mul_assoc _ _ _
  have hone : (count4 F G A) ^ 2 ≤
      (𝔼 x, F x) * (𝔼 p : ZMod P × ZMod P, G p.1 * G p.2 * L p) := by
    rw [hc, avg_pair, ← sq_expand]
    refine (weighted_cauchy F (fun x => 𝔼 y, G y * A x y) (fun x => (hF x).1)).trans ?_
    refine mul_le_mul_of_nonneg_left (expect_le_expect fun x _ => ?_)
      (expect_nonneg fun x _ => (hF x).1)
    exact mul_le_mul_of_nonneg_right (hF x).2 (sq_nonneg _)
  calc
    _ = ((count4 F G A)^2)^2 := by ring
    _ ≤ ((𝔼 x, F x) * (𝔼 p : ZMod P × ZMod P, G p.1 * G p.2 * L p))^2 :=
      pow_le_pow_left₀ (sq_nonneg _) hone _
    _ = (𝔼 x, F x)^2 * (𝔼 p : ZMod P × ZMod P, G p.1 * G p.2 * L p)^2 := mul_pow _ _ _
    _ ≤ (𝔼 x, F x)^2 * ((𝔼 y, G y)^2 * (16 * box ρ A)) :=
      mul_le_mul_of_nonneg_left htwo (sq_nonneg _)
    _ = _ := by ring

end Weighted
end EC03.Transfer
