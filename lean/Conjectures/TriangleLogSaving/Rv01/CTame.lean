import Conjectures.TriangleLogSaving.Rv01.CTag

noncomputable section
namespace TriangleRv01.Low
open Finset Osc Real
open scoped Classical
variable {c : Case} {e : Setup c} {d : Room c} {x : Point c}
    {F : ℝ → Vec} {B : ℝ}

lemma Room.compare (d : Room c) {a : Index c → ℂ} (h : Prefix Many.part a (d.b.w 12))
    {L v z : ℝ} (hL : 0 ≤ L) (hl : L ≤ 2*c.Z) (hv : L/c.H ≤ v) (hu : v ≤ 1)
    (hs : ∀ i, a i ≠ 0 → Real.log (Many.part i) ≤ L)
    (hz : z = v ∨ z = 0 ∧ v = L/c.H) (hf : Tame 1 B F) :
    ‖(∑ i, a i • F (v-Real.log (Many.part i)/c.H)) - (∑ i, a i) • F z‖ ≤
      d.b.w 17 * (B/c.H) := by
  rw [Finset.sum_smul,← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]
  refine d.weighted h hL hl (div_nonneg hf.nn d.H_pos.le) hs
    (fun t => F (v-t/c.H)-F z) ?_ (d.shift_lip hf hv hu _)
  intro t ht
  have hg := d.segment hv hu ht
  have hu' : z ∈ Osc.interval := by
    rcases hz with rfl|⟨rfl,_⟩
    · exact ⟨(div_nonneg hL d.H_pos.le).trans hv,hu⟩
    exact ⟨le_rfl,zero_le_one⟩
  have ha : |v-t/c.H-z| ≤ 2*c.Z/c.H := by
    rcases hz with rfl|⟨rfl,hh⟩
    · rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg
        (div_nonneg ht.1 d.H_pos.le)]
      exact div_le_div_of_nonneg_right (ht.2.trans hl) d.H_pos.le
    rw [sub_zero,abs_of_nonneg hg.1]
    exact (sub_le_self _ (div_nonneg ht.1 d.H_pos.le)).trans
      (hh.le.trans (div_le_div_of_nonneg_right hl d.H_pos.le))
  refine (hf.lip _ hg _ hu').trans ?_
  rw [one_mul,mul_comm (2*c.Z),div_mul_eq_mul_div,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ha hf.nn

namespace Setup.Fit
variable (h : e.Fit d x)
include h

lemma top (g : Rising.Grid c.K) (j : ℝ) {r : ℕ} (hr : r ∈ e.right)
    (hf : Tame 1 B F) :
    ‖e.spin j r • Rising.translate g (support c) (e.coeff x) j r F -
        e.tag x j r • F 0‖ ≤ d.b.w 1000 * (d.b.w 20/c.H) * B := by
  obtain ⟨hm,hl⟩ := mem_filter.mp hr
  obtain ⟨hp,hk,_⟩ := Many.axes_mem.mp hm
  have hr' := zero_lt_one.trans hp
  obtain ⟨h₁,h₂,h₃⟩ := d.late hk hl hr'
  rw [e.trans_component x g j hr',tag,mul_smul,← smul_sub,norm_smul,e.spin_norm,one_mul]
  refine (d.compare (h.component_prefix j r) h₁ h₂ h₃.ge ?_
    (fun _ hi => (component_support hr' hi d).2) (Or.inr ⟨rfl,h₃⟩) hf).trans
    (d.ratio_cap le_rfl (by decide) hf.nn)
  rw [freq,loc]
  exact sub_le_self _ (div_nonneg (Real.log_natCast_nonneg _) d.H_pos.le)

lemma tail_unit (j : ℝ) :
    ‖(e.main.tail x).val (slide c j)‖ ≤ (c.H^2)⁻¹ ∧
    ‖(e.main.tail x).first (slide c j)‖ ≤ (c.H^2)⁻¹ := by
  have hb := h.main.tail_le (slide_bd c j)
  have hv : d.b.w (-8800000000000000000) ≤ (c.H^2)⁻¹ := by
    rw [d.scale,d.b.pow,d.b.inv]
    exact d.b.le (by decide)
  exact ⟨hb.val.trans hv,hb.first.trans hv⟩

lemma basic (g : Rising.Grid c.K) (j : ℝ) {r : ℕ} (hr : 0 < r) (hu : r < stop c)
    (hf : Tame 1 B F) :
    ‖Rising.translate g (support c) (e.coeff x) j r F - e.mainAt x j • F (freq c.H r)‖ ≤
      d.b.w 1000 * (d.b.w 20/c.H) * B := by
  obtain ⟨hv,hw⟩ := d.start_freq hr hu
  have h₀ : 0 ≤ 2*c.Z := by linarith [d.zlo]
  have hz : freq c.H r ∈ Osc.interval := ⟨(div_nonneg h₀ d.H_pos.le).trans hv,hw⟩
  rw [e.trans_low x d g j hr hu,mainAt,e.main.split_val,add_smul,← sub_sub]
  have hf' := d.compare (h.main.moving (slide_bd c j)) h₀ le_rfl hv hw
    (fun _ hi => d.range_short hi) (Or.inl rfl) hf
  have ht : ‖(e.main.tail x).val (slide c j) • F (freq c.H r)‖ ≤ B/c.H := by
    rw [norm_smul,div_eq_inv_mul]
    have hu : (c.H^2)⁻¹ ≤ c.H⁻¹ := inv_anti₀ d.H_pos (by nlinarith [d.H_one])
    exact mul_le_mul ((h.tail_unit j).1.trans hu) (hf.val _ hz)
      (norm_nonneg _) (inv_pos.mpr d.H_pos).le
  refine (norm_sub_le _ _).trans ((add_le_add hf' ht).trans ?_)
  rw [← add_one_mul]
  exact d.ratio_cap (d.b.add_le le_rfl d.b.w0.ge (k:=18) le_rfl (by decide))
    (by decide) hf.nn

end Setup.Fit
end TriangleRv01.Low
