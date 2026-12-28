import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace Reg

theorem rounding {J:Type} [DecidableEq J] (K : Finset J) (i:J)
    (F B:J → J → ℕ) (N D m:ℕ) (r:ℝ)
    (hmem:i ∈ K) (hr:0 ≤ r) (hlt:(N:ℝ)*r^m < 1/2)
    (hvan:∀ j, j ∉ K → B j i = 0 ∧ F j i = 0) :
    let FM := Matrix.of fun j k : ↥K => (F j.val k.val : ℂ)
    let BM := Matrix.of fun j k : ↥K => (B j.val k.val : ℂ)
    let E := (((N:ℂ) / (D:ℂ)^m) • BM) - FM
    (∀ x : ↥K → ℂ, (∑ j, ‖(E.mulVec x) j‖^2) ≤
        ((N:ℝ)*r^m)^2 * ∑ j, ‖x j‖^2) →
    let δ := 1/2 - (N:ℝ)*r^m
    0 < δ ∧ ∀ j : J, let y := (N:ℝ)/(D:ℝ)^m * B j i
      |y-F j i| ≤ 1/2 - δ ∧
      ∀ z : ℤ, (|y-z| < 1/2 ↔ z = (F j i:ℤ)) := by
  intro FM BM E he δ
  refine ⟨sub_pos.mpr hlt, ?_⟩
  intro j y
  have hn : 0 ≤ (N : ℝ) * r^m := by positivity
  have hb : |y - F j i| ≤ (N : ℝ) * r^m := by
    by_cases hj : j ∈ K
    · let p : ↥K := ⟨i, hmem⟩
      let q : ↥K := ⟨j, hj⟩
      let x : ↥K → ℂ := fun k => if k = p then 1 else 0
      have hx : ∑ k, ‖x k‖ ^ 2 = (1 : ℝ) := by simp [x, apply_ite]
      have heq : (E.mulVec x) q = ((y - F j i : ℝ) : ℂ) := by
        simp [Matrix.mulVec, dotProduct, x, E, FM, BM, p, q, y]
      have hs := he x
      rw [hx, mul_one] at hs
      have hq : ‖(E.mulVec x) q‖ ^ 2 ≤ ((N : ℝ) * r^m)^2 :=
        le_trans (single_le_sum (f := fun k => ‖(E.mulVec x) k‖^2)
          (fun k _ => sq_nonneg _) (mem_univ q)) hs
      rw [heq, Complex.norm_real, Real.norm_eq_abs] at hq
      exact le_of_sq_le_sq hq hn
    · obtain ⟨hB, hF⟩ := hvan j hj
      simpa [y, hB, hF] using hn
  refine ⟨by simpa [δ] using hb, ?_⟩
  intro z
  have hf := hb.trans_lt hlt
  constructor
  · intro hz
    obtain ⟨hl, hu⟩ := abs_lt.mp hz
    obtain ⟨hl', hu'⟩ := abs_lt.mp hf
    have h1 : (z : ℝ) < (F j i : ℝ) + 1 := by linarith
    have h2 : (F j i : ℝ) < (z : ℝ) + 1 := by linarith
    have h3 : z < (F j i : ℤ) + 1 := by exact_mod_cast h1
    have h4 : (F j i : ℤ) < z + 1 := by exact_mod_cast h2
    omega
  · rintro rfl
    simpa using hf

end Reg
