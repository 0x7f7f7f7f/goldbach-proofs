import Conjectures.TriangleLogSaving.Rv01.CConditional

noncomputable section
namespace TriangleRv01.Low
open Osc MeasureTheory

lemma exceptional {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f g : X → ℝ} {A R B : ℝ} (ha : 0 ≤ A) (hr : 0 < R)
    (hf : Mom μ 2 f B) (hb : B^2 ≤ R) (hgi : Integrable g μ) (hgn : ∀ x, 0 ≤ g x)
    (hg : (∫ x, g x ∂μ) ≤ R) (hc : ∀ x, g x ≤ R^2 → |f x| ≤ A) :
    |∫ x, f x ∂μ| ≤ A + 2 := by
  let u := fun x => A + (g x+‖f x‖^2)/R
  have hi : Integrable u μ :=
    (integrable_const _).add ((hgi.add hf.power_int).div_const _)
  have hd : ∀ x, |f x| ≤ u x := by
    intro x
    unfold u
    by_cases hx : g x ≤ R^2
    · exact le_add_of_le_of_nonneg (hc x hx) (div_nonneg
        (le_add_of_le_of_nonneg (hgn x) (sq_nonneg _)) hr.le)
    apply le_add_of_nonneg_of_le ha
    rw [Real.norm_eq_abs,le_div_iff₀ hr]
    nlinarith only [lt_of_not_ge hx,sq_nonneg (R-|f x|),sq_nonneg R,sq_nonneg |f x|]
  refine abs_integral_le_integral_abs.trans ((integral_mono hf.int.abs hi hd).trans ?_)
  unfold u
  have hj : Integrable (fun x => (g x+‖f x‖^2)/R) μ := (hgi.add hf.power_int).div_const _
  rw [integral_add (integrable_const _) hj,
    integral_div,integral_add hgi hf.power_int,integral_const,probReal_univ,one_smul]
  apply add_le_add le_rfl
  rw [div_le_iff₀ hr,two_mul]
  exact add_le_add hg (hf.power.trans hb)

variable {c : Case} {B : ℝ} {j : ℕ} {d : Room c}

lemma moment_charge (d : Room c) {m : ℕ} (hm : 10000000000000000 ≤ m) :
    (c.H^21+c.H^21)^2 ≤ d.b.x^m := by
  rw [d.scale,d.b.pow,← d.b.w1,d.b.pow]
  exact (pow_le_pow_left₀ (le_add_of_le_of_nonneg (d.b.nn _) (d.b.nn _))
    (d.b.add (k:=121000000000000) (by decide) (by decide)) 2).trans
      ((d.b.pow _ _).le.trans (d.b.le (by omega)))

lemma price_charge (d : Room c) {m : ℕ} (hm : 10000000000000000 ≤ m)
    (hcost : cost m ≤ Real.log d.b.x) (e u : Setup c) :
    (∫ x, e.total m x + u.total m x ∂cube (Small c)) ≤ d.b.x^m := by
  rw [integral_add (cube_int (e.total_ct m)) (cube_int (u.total_ct m)),← d.b.w1,d.b.pow]
  exact d.b.add_le (e.total_le (by omega) hcost) (u.total_le (by omega) hcost)
    (by omega) (by omega)

lemma averaging (s : Support.Screen c j B) (hr : c.Regular) (hj : c.inside j)
    (hs : Stock d) (sv : c.SieveLaw) {m : ℕ} (hm : 10000000000000000 ≤ m)
    (hcost : cost m ≤ Real.log d.b.x) {e u : Setup c}
    (he : e.center = center c j) (hu : u.center = center c j) :
    |c.resp j e.q e.twist e.α - c.resp j u.q u.twist u.α| ≤ c.b.w 2399700 := by
  have hk : j < c.K := (Nat.lt_succ_self _).trans hj.2
  have hf := e.conditional_mom s hr hk
  have hg := u.conditional_mom s hr hk
  rw [← e.conditional_mean s hr hk,← u.conditional_mean s hr hk,
    ← integral_sub hf.int hg.int]
  refine le_trans ?_ (c.b.add_le (le_refl (c.b.w 2399600)) c.b.w2 (by decide) (by decide))
  refine exceptional (c.b.nn _) (pow_pos d.b.pos m) (hf.sub hg) (moment_charge d hm)
    ((cube_int (e.total_ct m)).add (cube_int (u.total_ct m)))
    (fun x => le_add_of_le_of_nonneg (e.total_nn _ _) (u.total_nn _ _))
    (price_charge d hm hcost e u) ?_
  intro x hx
  change e.total m x + u.total m x ≤ _ at hx
  rw [← pow_mul] at hx
  have hp : 0 < m := by omega
  have hf' : e.Fit d x := e.fit hp ((le_add_of_nonneg_right (u.total_nn _ _)).trans hx)
  have hg' : u.Fit d x := u.fit hp ((le_add_of_nonneg_left (e.total_nn _ _)).trans hx)
  exact hf'.compare hg' hs sv hj he hu

end TriangleRv01.Low
