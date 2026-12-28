import Conjectures.TriangleLogSaving.Rv01.CharInterp
import Conjectures.TriangleLogSaving.Rv01.Scale

noncomputable section
namespace TriangleRv01
open Finset

namespace Case
variable (c : Case)

/-- The complex extension is taken after projection to the real axis. -/
def Extension (g : ℝ → ℂ) : Prop :=
  ∃ f : ℂ → ℂ, (∀ t : ℝ, g t = f t) ∧ Differentiable ℂ f ∧
    f 0 = 0 ∧ deriv f 0 = 0 ∧
    ∀ z ∈ Metric.sphere (0:ℂ) (c.b.w (-3)), ‖f z‖ ≤ c.b.w 2

def DiskControl : Prop :=
  ∀ j, c.inside j → ∀ d, ∀ z ∈ c.sheetAt j, ∀ w ∈ c.sheetAt j,
    ∀ u v : ℂ, ‖u‖ ≤ c.H ^ 100000 → ‖v‖ ≤ c.H ^ 100000 →
    c.Extension (c.charGap d z w u v)

end Case

def DiskGoal : Prop := EventuallyFor Case.DiskControl

namespace Interp

private lemma half (b : Osc.Base) {i : ℤ} (hi : i ≤ -1) : b.w i ≤ 1/2 := by
  refine (b.le hi).trans ?_
  rw [← b.inv, one_div, b.w1]
  exact inv_anti₀ (by norm_num) b.large

private lemma err {c : Case} (hc : c.Legal) {n : ℕ} (hn : (24000000000:ℤ) ≤ n)
    {s : ℝ} (hs : s ≤ c.b.w 1) :
    (1+s) * (c.b.w 2 * (c.b.w (-10) / c.b.w (-3))^(n+2) /
      (1 - c.b.w (-10) / c.b.w (-3))) ≤ (c.H ^ 10000)⁻¹ := by
  let b := c.b
  rw [hc.scale, b.pow, b.inv, b.div, b.pow, div_eq_mul_inv]
  have hu : (1-b.w (-10 - -3))⁻¹ ≤ b.w 1 := by
    have h : 1/2 ≤ 1 - b.w (-10 - -3) := by linarith only [half b (i:=-10 - -3) (by decide)]
    refine (inv_anti₀ (by norm_num) h).trans ?_
    simpa using b.w2
  have hv : 0 ≤ (1-b.w (-10 - -3))⁻¹ := inv_nonneg.mpr <|
    sub_nonneg.mpr <| b.small (by decide)
  have ha : 1+s ≤ b.w 2 := b.add_le (b.ge (i:=0) (by decide)) hs (by decide) (by decide)
  rw [b.prod]
  exact b.mul_le ha (b.mul_le le_rfl hu hv le_rfl) (mul_nonneg (b.nn _) hv) (by omega)

private lemma valid_lo {c : Case} (hc : c.Legal) {s : ℝ}
    (hs : s ≤ c.b.w 1 * (c.actual / c.b.w (-10))^2) : s ≤ c.b.w 30 / c.p := by
  refine hs.trans ?_
  rw [div_pow, hc.actual_sq, c.b.pow, div_eq_mul_inv, c.b.inv, div_eq_mul_inv,
    mul_comm ((c.p:ℝ)⁻¹), ← mul_assoc, c.b.prod]
  exact mul_le_mul_of_nonneg_right (c.b.le (by decide)) (by positivity)

private lemma valid_hi {c : Case} (hc : c.Legal) (h : c.b.w (-10) ≤ c.actual) :
    1 ≤ c.b.w 30 / c.p :=
  valid_lo hc <| one_le_mul_of_one_le_of_one_le (c.b.ge (by decide))
    (one_le_pow₀ ((one_le_div (c.b.p _)).mpr h))

theorem rule : EventuallyFor fun c => ∃ r : Rule, c.valid r ∧
    ∀ g : ℝ → ℂ, c.Extension g → ‖r.residual c.actual g‖ ≤ (c.H ^ 10000)⁻¹ := by
  obtain ⟨n,hn⟩ : ∃ n : ℕ, (24000000000:ℤ) ≤ n := ⟨24000000000,by decide⟩
  obtain ⟨A,_,hw⟩ := weights n
  refine (EventuallyFor.base A).imp ?_
  intro c hc hA
  by_cases ht : c.b.w (-10) ≤ c.actual
  · let r : Rule := ⟨1, fun _ => c.actual, fun _ => 1⟩
    refine ⟨r, ⟨fun _ _ => ⟨hc.actual_pos.le,hc.actual_le⟩, ?_⟩, ?_⟩
    · simpa only [r,sum_range_one,abs_one] using valid_hi hc ht
    · intro g _
      simp only [Rule.residual,r,sum_range_one,one_smul,sub_self,norm_zero]
      rw [hc.scale]
      exact inv_nonneg.mpr (pow_nonneg (c.b.nn _) _)
  let t := c.b.w (-10)
  let y := c.actual / t
  have hpos : 0 < t := c.b.p _
  have hy : y ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg hc.actual_pos.le hpos.le, (div_le_one hpos).mpr (le_of_not_ge ht)⟩
  obtain ⟨v,a,hv,ha,he⟩ := hw y hy
  let r : Rule := ⟨n, fun i => t * v i, a⟩
  have hs : (∑ i ∈ range n, |a i|) ≤ c.b.w 1 * y ^ 2 := ha.trans
    (mul_le_mul_of_nonneg_right (hA.trans_eq c.b.w1.symm) (sq_nonneg _))
  refine ⟨r, ⟨?_, valid_lo hc hs⟩, ?_⟩
  · intro i _
    refine ⟨mul_nonneg hpos.le (hv i).1,(mul_le_of_le_one_right hpos.le (hv i).2).trans ?_⟩
    exact (half c.b (by decide)).trans (by norm_num)
  intro g hg
  obtain ⟨f,hgf,hf,h₀,h₁,hb⟩ := hg
  have hrR : t / c.b.w (-3) < 1 := by
    unfold t
    rw [c.b.div]
    exact (half c.b (by decide)).trans_lt (by norm_num)
  have hv' : (∑ i ∈ range n, |a i|) ≤ c.b.w 1 :=
    hs.trans (mul_le_of_le_one_right (c.b.nn _) (pow_le_one₀ hy.1 hy.2))
  have h := (identity hv hy he (c.b.p _) hpos hrR hf h₀ h₁ hb).trans (err hc hn hv')
  rw [show t*y = c.actual from mul_div_cancel₀ _ hpos.ne'] at h
  simp only [Rule.residual,r,hgf]
  exact h

end Interp

theorem interpolate (hd : DiskGoal) : CharGoal := by
  refine (Interp.rule.and hd).imp ?_
  rintro c _ ⟨⟨r,hr,he⟩,hc⟩
  exact ⟨r,hr,fun j hj d z hz w hw u v hu hv =>
    he _ (hc j hj d z hz w hw u v hu hv)⟩
end TriangleRv01
