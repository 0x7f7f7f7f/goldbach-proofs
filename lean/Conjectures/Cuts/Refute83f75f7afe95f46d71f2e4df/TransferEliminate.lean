import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.TransferDirections

/-!
Eliminate one row weight using the uniformity estimate, and then both row
weights by linearity. Exchanging the axes gives the column estimate.
-/

open Finset
open scoped BigOperators

noncomputable section
namespace EG02.Transfer

variable {P : ℕ} [Fact P.Prime]

private def other (V W S : ZMod P → ℝ) (A : ZMod P → ZMod P → ℝ)
    (x' y y' : ZMod P) : ℝ :=
  V x' * (W y * S y') * (A x' y * A x' y')

private theorem corner_corr (f V W S : ZMod P → ℝ) (A : ZMod P → ZMod P → ℝ) :
    corner f V W S A = 𝔼 x', correlation f (other V W S A x') A := by
  unfold corner correlation
  rw [avg_swap]
  refine avg_congr fun x' => ?_
  rw [avg_swap]
  refine avg_congr fun y => ?_
  rw [avg_swap]
  refine avg_congr fun y' => avg_congr fun x => ?_
  dsimp only [other]
  ac_rfl

theorem corner_error {f V W H K : ZMod P → ℝ} {M N e : ℝ}
    (a b c d : ZMod P) (hb : b ≠ 0) (hd : d ≠ 0)
    (hM : 0 ≤ M) (he : 0 ≤ e) (hf : cube f ≤ e ^ 8)
    (hH : ∀ x, |H x| ≤ 1) (hK : ∀ x, |K x| ≤ 1)
    (hV : ∀ x, |V x| ≤ M) (hW : ∀ x, |W x| ≤ N) :
    |corner f V W W (forms H K a b c d)| ≤ M * (N * N) * e := by
  rw [corner_corr]
  refine abs_avg_le _ fun x' => control_correlation _ a b c d hb hd
    (mul_nonneg hM (mul_self_nonneg N)) he hf hH hK ?_
  intro y y'
  have hw := pair_abs_le (hV x') (pair_abs_le (hW y) (hW y'))
  have ha := forms_unit a b c d hH hK x'
  simpa only [other, one_mul, mul_one] using pair_abs_le hw (pair_abs_le (ha y) (ha y'))

theorem replace_rows {U V W H K : ZMod P → ℝ} {M N e : ℝ}
    (a b c d : ZMod P) (hb : b ≠ 0) (hd : d ≠ 0)
    (hM : 0 ≤ M) (he : 0 ≤ e) (hf : cube (fun x => U x - V x) ≤ e ^ 8)
    (hH : ∀ x, |H x| ≤ 1) (hK : ∀ x, |K x| ≤ 1)
    (hU : ∀ x, |U x| ≤ M) (hV : ∀ x, |V x| ≤ M) (hW : ∀ x, |W x| ≤ N) :
    |corner U U W W (forms H K a b c d) - corner V V W W (forms H K a b c d)| ≤
      2 * (M * (N * N) * e) := by
  let A := forms H K a b c d
  change |corner U U W W A - corner V V W W A| ≤ _
  refine (abs_sub_le _ (corner V U W W A) _).trans ?_
  rw [two_mul, corner_sub, corner_swap V U, corner_sub]
  exact add_le_add (corner_error a b c d hb hd hM he hf hH hK hU hW)
    (corner_error a b c d hb hd hM he hf hH hK hV hW)

theorem eliminate {H K ν ρ : ZMod P → ℝ} {B Z e : ℝ} {z : ZMod P}
    (h2 : (2 : ZMod P) ≠ 0) (h3 : (3 : ZMod P) ≠ 0) (hz : z ≠ 0) (hz1 : z - 1 ≠ 0)
    (hB : 1 ≤ B) (hZ : 1 ≤ Z) (he : 0 ≤ e)
    (hν : ∀ x, 0 ≤ ν x ∧ ν x ≤ B) (hρ : ∀ x, 0 ≤ ρ x ∧ ρ x ≤ Z)
    (hH : ∀ x, |H x| ≤ 1) (hK : ∀ x, |K x| ≤ 1)
    (hu : cube (fun x => ν x - 1) ≤ e ^ 8)
    (hv : cube (fun x => ρ x * (ν x - 1)) ≤ e ^ 8) :
    |corner ν ν (fun x => ρ x * ν x) (fun x => ρ x * ν x) (form H K z) -
      box ρ (form H K z)| ≤ 4 * B ^ 3 * Z ^ 2 * e := by
  let W (x : ZMod P) := ρ x * ν x
  let I (_ : ZMod P) : ℝ := 1
  let A := forms H K 3 (z - 1) 2 z
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hZ₀ : 0 ≤ Z := zero_le_one.trans hZ
  have hBZ := mul_nonneg hB₀ hZ₀
  have hi (x : ZMod P) : |I x| ≤ B := by simpa only [I, abs_one] using hB
  have hnu (x : ZMod P) : |ν x| ≤ B := (abs_of_nonneg (hν x).1).trans_le (hν x).2
  have hrho (x : ZMod P) : |ρ x| ≤ Z := (abs_of_nonneg (hρ x).1).trans_le (hρ x).2
  have hW (x : ZMod P) : |W x| ≤ B * Z :=
    (pair_abs_le (hrho x) (hnu x)).trans_eq (mul_comm _ _)
  have hr (x : ZMod P) : |ρ x| ≤ B * Z :=
    (hrho x).trans (le_mul_of_one_le_left hZ₀ hB)
  have hv' : cube (fun x => W x - ρ x) ≤ e ^ 8 := by
    simpa only [W, mul_sub, mul_one] using hv
  have hrow : |corner ν ν W W A - corner I I W W A| ≤
      2 * (B * (B * Z * (B * Z)) * e) :=
    replace_rows 3 (z - 1) 2 z hz1 hz hB₀ he hu hH hK hnu hi hW
  have hcol : |corner I I W W A - box ρ A| ≤ 2 * (B * Z * (B * B) * e) := by
    rw [← corner_unit]
    dsimp only [I, A]
    rw [corner_flip, corner_flip (fun _ => 1) (fun _ => 1) ρ, forms_flip]
    exact replace_rows (z - 1) 3 z 2 h3 h2 hBZ he hv' hH hK hW hr hi
  change |corner ν ν W W A - box ρ A| ≤ _
  refine (abs_sub_le _ (corner I I W W A) _).trans ((add_le_add hrow hcol).trans ?_)
  calc
    _ ≤ 2 * (B * (B * Z * (B * Z)) * e) +
        2 * (B * Z * (B * B) * e) * Z := by
      exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hZ)
    _ = _ := by ring

end EG02.Transfer
