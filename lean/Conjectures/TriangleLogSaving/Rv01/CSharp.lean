import Conjectures.TriangleLogSaving.Rv01.CRapid

noncomputable section
namespace TriangleRv01.Low
open Finset Osc Real
open scoped Classical
variable {c : Case} {e : Setup c} {d : Room c} {x : Point c}
    {F : ℝ → Vec} {B : ℝ}

lemma expand_sum {D : Type} [Fintype D] (A : Many.Sound D)
    (s v H : ℝ) (F : ℝ → Vec) (u : Vec) :
    (∑ i, A.term s i • F (v-A.rate i/H)) - A.val s • F v =
    (∑ i, A.term s i • excess F v u (v-A.rate i/H)) - ((A.first s)/(H:ℂ)) • u := by
  rw [Many.Sound.val,Many.Sound.first,Finset.sum_smul,Finset.sum_div,Finset.sum_smul,
    ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [excess,sub_right_comm v (A.rate i/H) v,sub_self,zero_sub,Complex.ofReal_neg,
    Complex.ofReal_div,neg_smul,sub_neg_eq_add,smul_add,smul_sub,smul_smul,
    ← mul_div_assoc,add_sub_cancel_right]

namespace Setup.Fit
variable (h : e.Fit d x)
include h

lemma sharp_slope (j : ℝ) (hb : 0 ≤ B) {u : Vec} (hu : ‖u‖ ≤ B) :
    ‖((e.main.short x).first (slide c j)/(c.H:ℂ)) • u‖ ≤
      ‖e.slopeAt x j‖ / c.H * B + B / c.H^2 := by
  let s := slide c j
  have h₁ : ‖(e.main.short x).first s‖ ≤ ‖e.slopeAt x j‖ + (c.H^2)⁻¹ := by
    have he : (e.main.short x).first s = e.slopeAt x j - (e.main.tail x).first s := by
      rw [slopeAt,e.main.split_first]
      exact (add_sub_cancel_right _ _).symm
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (h.tail_unit j).2)
  rw [norm_smul,norm_div,Complex.norm_real,Real.norm_of_nonneg d.H_pos.le]
  refine (mul_le_mul (div_le_div_of_nonneg_right h₁ d.H_pos.le) hu (norm_nonneg _)
    (by have := d.H_pos;positivity)).trans ?_
  rw [add_div,add_mul]
  refine add_le_add le_rfl ?_
  rw [div_eq_inv_mul B]
  exact mul_le_mul_of_nonneg_right
    (div_le_self (by positivity) d.H_one) hb

lemma sharp (g : Rising.Grid c.K) (j : ℝ) {r : ℕ} (hr : 0 < r) (hu : r < stop c)
    (hf : Tame 1 B F) (hF : Many.Rapid B F) :
    ‖Rising.translate g (support c) (e.coeff x) j r F - e.mainAt x j • F (freq c.H r)‖ ≤
      d.b.w 1000 * (B/c.H^2) + ‖e.slopeAt x j‖ / c.H * B := by
  obtain ⟨hv,hw⟩ := d.start_freq hr hu
  have h₀ : 0 ≤ 2*c.Z := by linarith [d.zlo]
  have hz : freq c.H r ∈ Osc.interval := ⟨(div_nonneg h₀ d.H_pos.le).trans hv,hw⟩
  obtain ⟨u,hu',hu''⟩ := hF _ hz
  have he := d.expanded (h.main.moving (slide_bd c j)) (fun _ hi => d.range_short hi)
    hF hf.nn hv hw (u:=u) hu''
  have ht : ‖(e.main.tail x).val (slide c j) • F (freq c.H r)‖ ≤ B / c.H^2 := by
    rw [norm_smul,div_eq_inv_mul]
    exact mul_le_mul (h.tail_unit j).1 (hf.val _ hz) (norm_nonneg _) (by positivity)
  rw [e.trans_low x d g j hr hu,mainAt,e.main.split_val,add_smul,← sub_sub]
  have hx := expand_sum (e.main.short x) (slide c j) (freq c.H r) c.H F u
  refine (norm_sub_le _ _).trans ((add_le_add (le_trans (le_of_eq (congrArg norm hx))
    ((norm_sub_le _ _).trans (add_le_add he (h.sharp_slope j hf.nn hu')))) ht).trans ?_)
  have hcap : d.b.w 22 + 2 ≤ d.b.w 1000 := d.b.add_le le_rfl d.b.w2 (by decide) (by decide)
  have h1 := mul_le_mul_of_nonneg_right hcap
    (div_nonneg hf.nn (sq_nonneg c.H))
  linarith only [h1]

end Setup.Fit
end TriangleRv01.Low
