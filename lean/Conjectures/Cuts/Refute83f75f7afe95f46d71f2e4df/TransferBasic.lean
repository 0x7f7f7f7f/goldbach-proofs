import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.Base
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

/-!
Real averages and the two weighted Cauchy--Schwarz steps.
We keep the four weights separate so that the error is linear in each slot.
-/

open Finset
open scoped BigOperators

noncomputable section
namespace EG02.Transfer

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

theorem abs_avg_le [Nonempty X] (f : X → ℝ) {M : ℝ} (hf : ∀ x, |f x| ≤ M) :
    |𝔼 x, f x| ≤ M :=
  (abs_expect_le _ _).trans <| expect_le univ_nonempty (fun x _ => hf x)

theorem weighted_cauchy (w f : X → ℝ) (hw : ∀ x, 0 ≤ w x) :
    (𝔼 x, w x * f x) ^ 2 ≤ (𝔼 x, w x) * (𝔼 x, w x * f x ^ 2) := by
  have h := expect_mul_sq_le_sq_mul_sq univ (fun x => Real.sqrt (w x))
    (fun x => Real.sqrt (w x) * f x)
  have hsq (x : X) : Real.sqrt (w x) ^ 2 = w x := Real.sq_sqrt (hw x)
  have hmul (x : X) : Real.sqrt (w x) * (Real.sqrt (w x) * f x) = w x * f x := by
    rw [← mul_assoc, ← sq, hsq]
  simpa only [hmul, mul_pow, hsq] using h

theorem majorant_cauchy {w u : X → ℝ} {C : ℝ} (f : X → ℝ)
    (hC : 0 ≤ C) (hw : ∀ x, 0 ≤ w x) (he : (𝔼 x, w x) ≤ C)
    (hwu : ∀ x, w x ≤ C * u x) :
    (𝔼 x, w x * f x) ^ 2 ≤ C ^ 2 * (𝔼 x, u x * f x ^ 2) := by
  calc
    _ ≤ (𝔼 x, w x) * (𝔼 x, w x * f x ^ 2) := weighted_cauchy w f hw
    _ ≤ C * (𝔼 x, w x * f x ^ 2) :=
      mul_le_mul_of_nonneg_right he <| expect_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _)
    _ ≤ C * (𝔼 x, C * (u x * f x ^ 2)) := by
      refine mul_le_mul_of_nonneg_left (expect_le_expect fun x _ => ?_) hC
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hwu x) (sq_nonneg _)
    _ = _ := by rw [← mul_expect, sq, mul_assoc]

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

theorem corner_swap (U V W S : X → ℝ) (A : X → X → ℝ) :
    corner U V W S A = corner V U W S A := by
  unfold corner
  rw [avg_swap]
  exact avg_congr fun _ => avg_congr fun _ => avg_congr fun _ => avg_congr fun _ => by ac_rfl

theorem corner_flip (U V W S : X → ℝ) (A : X → X → ℝ) :
    corner U V W S A = corner W S U V (fun y x => A x y) := by
  unfold corner
  rw [avg_swap_pairs]
  refine avg_congr fun _ => avg_congr fun _ => avg_congr fun _ => avg_congr fun _ => ?_
  dsimp only
  ac_rfl

theorem corner_sub (U U' V W S : X → ℝ) (A : X → X → ℝ) :
    corner U V W S A - corner U' V W S A = corner (fun x => U x - U' x) V W S A := by
  simp only [corner, sub_mul, expect_sub_distrib]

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

theorem weighted_corner {F G U W : ZMod P → ℝ} (A : ZMod P → ZMod P → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hF : ∀ x, 0 ≤ F x) (hG : ∀ y, 0 ≤ G y)
    (heF : (𝔼 x, F x) ≤ C) (heG : (𝔼 y, G y) ≤ C)
    (hFU : ∀ x, F x ≤ C * U x) (hGW : ∀ y, G y ≤ C * W y) :
    (count4 F G A) ^ 4 ≤ C ^ 8 * corner U U W W A := by
  have hw (y : ZMod P) : 0 ≤ C * W y := (hG y).trans (hGW y)
  have hg : 0 ≤ 𝔼 y, G y := expect_nonneg fun y _ => hG y
  have hq : (𝔼 p : ZMod P × ZMod P, G p.1 * G p.2) ≤ C ^ 2 := by
    rw [avg_pair, ← avg_sq]
    exact pow_le_pow_left₀ hg heG _
  let L (p : ZMod P × ZMod P) := 𝔼 x, U x * A x p.1 * A x p.2
  have htwo := majorant_cauchy (w := fun p => G p.1 * G p.2)
    (u := fun p => W p.1 * W p.2) L (sq_nonneg C)
    (fun p => mul_nonneg (hG _) (hG _)) hq (fun p => by
      rw [sq, mul_mul_mul_comm C C]
      exact mul_le_mul (hGW _) (hGW _) (hG _) (hw _))
  have hc : count4 F G A = 𝔼 x, F x * (𝔼 y, G y * A x y) := by
    unfold count4
    refine avg_congr fun x => ?_
    rw [mul_expect]
    exact avg_congr fun y => mul_assoc _ _ _
  have hone : (count4 F G A) ^ 2 ≤
      C ^ 2 * (𝔼 p : ZMod P × ZMod P, G p.1 * G p.2 * L p) := by
    rw [hc, avg_pair, ← sq_expand]
    exact majorant_cauchy _ hC hF heF hFU
  calc
    (count4 F G A) ^ 4 = ((count4 F G A) ^ 2) ^ 2 := by ring
    _ ≤ (C ^ 2 * (𝔼 p : ZMod P × ZMod P, G p.1 * G p.2 * L p)) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) hone _
    _ = (C ^ 2) ^ 2 * (𝔼 p : ZMod P × ZMod P, G p.1 * G p.2 * L p) ^ 2 :=
      mul_pow _ _ _
    _ ≤ (C ^ 2) ^ 2 * ((C ^ 2) ^ 2 *
        (𝔼 p : ZMod P × ZMod P, W p.1 * W p.2 * L p ^ 2)) :=
      mul_le_mul_of_nonneg_left htwo (sq_nonneg _)
    _ = C ^ 8 * corner U U W W A := by
      rw [avg_pair, corner_sq, ← mul_assoc]
      congr 1
      ring

end Weighted
end EG02.Transfer
