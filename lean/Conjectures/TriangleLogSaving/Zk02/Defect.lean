import Conjectures.TriangleLogSaving.Zk02.Defs

noncomputable section
open MeasureTheory Filter ZE
open scoped Real Topology
namespace StableZ


private lemma fourth (x : ℝ) (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x^2/2 + x^4/24 := by
  have h := Real.sin_ge_sub_cube (show 0 ≤ x/2 by positivity)
  have h1 := Real.sin_sq_eq_half_sub (x/2)
  rw [show 2*(x/2)=x by ring] at h1
  linarith only [h1, mul_le_mul_of_nonneg_left h hx, sq_nonneg (Real.sin (x/2) - x/2)]

private lemma scaled (l : ℝ) (hl : 6 ≤ l) :
    l^2/(l-1)^2 ≤ 1+4/l := by
  have h : 0 < l-1 := by linarith
  field_simp
  nlinarith

lemma defect (l B u : ℝ) (hl : 6 ≤ l) (hB : 1 ≤ B) (hu : |u| ≤ 1)
    (hlo : 1 - 4*(π^2/8+B/l)/(l-1)^2 ≤ u) :
    |1-u| ≤ 24*B/l^2 ∧
    ∀ h : ℝ, h^2 ≤ 1/l^3 → Real.cos (π/l) - u*Real.cos h ≤ 100*B/l^3 := by
  have hl0 : 0 < l := by linarith
  have hh : 0 < l-1 := by linarith
  have hb : 0 < B := by linarith
  have hp : π^2 ≤ 16 := by nlinarith [Real.pi_lt_four,Real.pi_pos]
  have hc : π^4 ≤ 256 := by nlinarith [sq_nonneg π]
  have hA : (1-u)*l^2 ≤ π^2/2 + 48*B/l := by
    calc
      _ ≤ (4*(π^2/8+B/l)/(l-1)^2) * l^2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = (π^2/2+4*B/l)*(l^2/(l-1)^2) := by ring
      _ ≤ (π^2/2+4*B/l)*(1+4/l) :=
        mul_le_mul_of_nonneg_left (scaled l hl) (by positivity)
      _ ≤ _ := by
        have ha := mul_le_mul_of_nonneg_right (show π^2 ≤ 16*B by linarith) hl0.le
        field_simp
        nlinarith [mul_le_mul_of_nonneg_left hl hb.le]
  have hd : 48*B/l ≤ 8*B := by
    rw [div_le_iff₀ hl0]; nlinarith
  have ht : u ≤ 1 := (abs_le.mp hu).2
  constructor
  · rw [abs_of_nonneg (by linarith : 0 ≤ 1-u),le_div_iff₀ (by positivity)]
    linarith
  intro h hs
  have hh' : 1 - u*Real.cos h ≤ (1-u) + 1/l^3 := by
    nlinarith [mul_le_mul_of_nonneg_left (Real.cos_le_one h) (sub_nonneg.mpr ht),
      (Real.one_sub_sq_div_two_le_cos : 1-h^2/2 ≤ Real.cos h)]
  have hk : Real.cos (π/l) ≤ 1 - π^2/2/l^2 + 16/l^3 := by
    refine (fourth _ (by positivity)).trans ?_
    rw [div_pow, div_pow]
    field_simp
    linarith
  have hl' : 1-u ≤ π^2/2/l^2+48*B/l^3 := by
    apply le_of_mul_le_mul_right _ (show 0 < l^2 by positivity)
    exact hA.trans_eq (by field_simp)
  calc
    _ ≤ 1/l^3 + 16/l^3 + 48*B/l^3 := by linarith only [hh',hk,hl']
    _ = (17+48*B)/l^3 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)

end StableZ
