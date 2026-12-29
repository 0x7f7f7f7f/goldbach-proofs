import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.ChartMap
import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.ArcCalc

noncomputable section
open scoped Classical
namespace EMF

namespace ArcIdeal

variable {A K : Type} [CommRing A] [Field K]

private theorem qf_mem (J : Ideal A) {y : T → A} (hy : ∀ i, y i ∈ J) (i : H) :
    qf y i ∈ J ^ 2 := by
  let f := Ideal.Quotient.mk (J ^ 2)
  have hp (a b : T) : f (y a) * f (y b) = 0 := by
    rw [← map_mul]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [pow_two]
    exact Ideal.mul_mem_mul (hy a) (hy b)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change f (qf y i) = 0
  fin_cases i <;> simp [qf, neg_mul, hp]

/-- Every summand has two factors in the ideal. This holds for arbitrary coefficients. -/
private theorem chart_mem (J : Ideal A) (l : L → A) {x y : T → A}
    (hx : ∀ i, gl x i ∈ J) (hy : ∀ i, y i ∈ J) :
    chart l x y ∈ J ^ 2 := by
  have hp (z : T → A) : pair z y ∈ J := by
    unfold pair
    exact J.sum_mem fun i _ => J.mul_mem_left _ (hy i.castSucc)
  have hm {a b : A} (ha : a ∈ J) (hb : b ∈ J) : a * b ∈ J ^ 2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul ha hb
  unfold chart chartL chartQ
  exact (J ^ 2).add_mem
    ((J ^ 2).sum_mem fun i _ => hm (hx i) (hy i))
    ((J ^ 2).add_mem (hm (J.sub_mem (hy 16) (hp x))
      (J.add_mem (hp (lb l)) (J.mul_mem_left _ (hy 16))))
      ((J ^ 2).sum_mem fun i _ => (J ^ 2).mul_mem_left _ (qf_mem J hy i)))

private theorem sliceX_zero : sliceX (0 : J → A) = 0 := by
  simpa only [Pi.zero_def, zero_mul] using sliceX_scale (0 : J → A) 0

private theorem sliceY_zero : sliceY (0 : J → A) = 0 := by
  simpa only [Pi.zero_def, zero_mul] using sliceY_scale (0 : J → A) 0

private theorem lineX_zero : lineX (0 : A) = 0 := by
  funext i
  fin_cases i <;> simp [lineX]

private theorem map_uvar (x : O K) (i : U) :
    Ideal.Quotient.mk (axisIdeal x) (uvar i) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inl ⟨i, rfl⟩))

private theorem map_axis (x : O K) :
    Ideal.Quotient.mk (axisIdeal x) x = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr rfl))

/-- Reduction modulo either axis removes the transverse slice coordinates. -/
private theorem map_xpart (z : O K) (a : T → O K) (i : T) :
    let f := Ideal.Quotient.mk (axisIdeal z)
    f (xpart a i) = lineX (f leg) i + f chi * f (a i) := by
  let f := Ideal.Quotient.mk (axisIdeal z)
  have hv : f ∘ left uvar = 0 := funext fun j => map_uvar z (.inl j)
  have hs : f (sliceX (left uvar) i) = 0 := by
    have he := map_sliceX f (left uvar)
    rw [hv, sliceX_zero] at he
    exact congrFun he i
  have hl : f (lineX leg i) = lineX (f leg) i := congrFun (map_lineX f leg) i
  change f (xpart a i) = _
  rw [xpart, map_add, map_add, hl, hs, add_zero, map_mul]

private theorem map_ypart (z : O K) (b : T → O K) (i : T) :
    let f := Ideal.Quotient.mk (axisIdeal z)
    f (ypart b i) = f chi * lineN (f leg) i + f chi ^ 2 * f (b i) := by
  let f := Ideal.Quotient.mk (axisIdeal z)
  have hv : f ∘ right uvar = 0 := funext fun j => map_uvar z (.inr j)
  have hs : f (sliceY (right uvar) i) = 0 := by
    have he := map_sliceY f (right uvar)
    rw [hv, sliceY_zero] at he
    exact congrFun he i
  have hl : f (lineN leg i) = lineN (f leg) i := congrFun (map_lineN f leg) i
  change f (ypart b i) = _
  rw [ypart, map_add, map_add, hs, add_zero, map_mul, hl, map_mul, map_pow]

end ArcIdeal

open ArcIdeal

variable {K : Type} [Field K]

theorem moved_mem (l : L → PowerSeries K) (a b : T → O K) :
    moved l a b ∈ axisIdeal chi ^ 2 := by
  let f := Ideal.Quotient.mk (axisIdeal (chi : O K))
  have hx : f ∘ xpart a = lineX (f leg) := by
    funext i
    simp only [f, Function.comp_apply, map_xpart, map_axis, zero_mul, add_zero]
  unfold moved fibre
  apply chart_mem
  · intro i
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have he := map_gl f (xpart a)
    rw [hx, gl_line] at he
    exact congrFun he i
  · intro i
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simp [map_ypart, map_axis]

theorem moved_other (l : L → PowerSeries K) (a b : T → O K)
    (h : ∀ x y : T → O K, (∀ i, x i - chi * a i ∈ axisIdeal leg) →
      (∀ i, y i - (chi * lineN 0 i + chi ^ 2 * b i) ∈ axisIdeal leg) →
      fibre l x y ∈ axisIdeal leg ^ 2) :
    moved l a b ∈ axisIdeal leg ^ 2 := by
  apply h (xpart a) (ypart b)
  · intro i
    rw [← Ideal.Quotient.mk_eq_mk_iff_sub_mem, map_xpart, map_axis, lineX_zero,
      Pi.zero_apply, zero_add, map_mul]
  · intro i
    let f := Ideal.Quotient.mk (axisIdeal (leg : O K))
    have hl : f (lineN 0 i) = lineN 0 i := by
      simpa only [Function.comp_apply, map_zero] using congrFun (map_lineN f 0) i
    rw [← Ideal.Quotient.mk_eq_mk_iff_sub_mem, map_ypart, map_axis, map_add,
      map_mul, hl, map_mul, map_pow]

end EMF
