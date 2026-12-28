import Mathlib.Analysis.Real.Pi.Bounds
import Conjectures.TriangleLogSaving.Rl05.Core

noncomputable section
namespace Twist.RL
open Osc Real Set Filter
variable {D : Device} {b : Base} {K : ℕ}

structure Arc (D : Device) where
  a : ℝ
  zeros : Finset ℝ
  origin : 0 ∈ zeros
  hits : ∀ r, r ∈ zeros ↔ r ∈ Icc a (a+2*π) ∧ D.A.sum 0 r = 0
  inner : ∀ r ∈ zeros, r ∈ Ioo a (a+2*π)

lemma hasArc (D : Device) : Nonempty (Arc D) := by
  obtain ⟨a,⟨ha,hb⟩,he⟩ := (Ioo_infinite (by norm_num : (-3:ℝ) < -2)).exists_notMem_finite
    (D.A.finite.union (D.A.finite.image fun t => t - 2*π))
  have hc : Icc a (a+2*π) ⊆ Icc (-10:ℝ) 10 :=
    Icc_subset_Icc (by linarith) (by linarith [pi_lt_four])
  have hf : (Icc a (a+2*π) ∩ {t | D.A.sum 0 t = 0}).Finite :=
    D.A.finite.subset (fun _ h => ⟨hc h.1,h.2⟩)
  refine ⟨⟨a,hf.toFinset,hf.mem_toFinset.mpr ⟨⟨by linarith,by linarith [pi_gt_three]⟩,
    D.A.zero⟩,fun _ => hf.mem_toFinset,?_⟩⟩
  intro r hr
  obtain ⟨hm,hz⟩ := hf.mem_toFinset.mp hr
  have hd : r ∈ D.A.locus := ⟨hc hm,hz⟩
  constructor
  · exact hm.1.lt_of_ne (fun h => he (Or.inl (h.symm ▸ hd)))
  · exact hm.2.lt_of_ne (fun h => he (Or.inr ⟨r,hd,by dsimp;linarith⟩))

namespace Arc
variable (P : Arc D)
lemma ordered : P.a ≤ P.a+2*π := le_add_of_nonneg_right (by positivity)
lemma at_zero {r : ℝ} (hr : r ∈ P.zeros) : D.A.sum 0 r = 0 := ((P.hits _).mp hr).2
lemma vec_pos {r : ℝ} (hr : r ∈ P.zeros) : 0 < ‖D.A.vec r‖ :=
  norm_pos_iff.mpr (Angles.vec_ne (P.at_zero hr))

structure Calibrated (b : Base) : Prop where
  count : (P.zeros.card:ℝ) ≤ b.w 1
  coeff : ∀ r ∈ P.zeros, b.w (-1) ≤ ‖D.A.vec r‖/2 ∧ ‖D.A.vec r‖ ≤ b.w 1
  margin : ∀ r ∈ P.zeros, b.w (-1) ≤ r-P.a ∧ b.w (-1) ≤ P.a+2*π-r
  cover : ∀ t ∈ Icc P.a (P.a+2*π), b.w (-1) ≤ ‖D.A.sum 0 t‖ ∨
    ∃ r ∈ P.zeros, b.w (-1) * |t-r|^(D.A.order r) ≤ ‖D.A.sum 0 t‖

lemma uniform :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc P.a (P.a+2*π), c ≤ ‖D.A.sum 0 t‖ ∨
      ∃ r ∈ P.zeros, ‖D.A.vec r‖/2 * |t-r|^(D.A.order r) ≤ ‖D.A.sum 0 t‖ := by
  let s := Icc P.a (P.a+2*π) ∩ ⋂ r ∈ P.zeros, {t | ‖D.A.vec r‖ ≤ 200000*|t-r|}
  have hp : ∃ c : ℝ, 0 < c ∧ ∀ t ∈ s, c ≤ ‖D.A.sum 0 t‖ := by
    by_cases hs : s.Nonempty
    · have hq : IsCompact s := isCompact_Icc.inter_right (isClosed_iInter fun r =>
        isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop))
      obtain ⟨t,ht,hmin⟩ := hq.exists_isMinOn hs D.A.ct.norm.continuousOn
      refine ⟨_,norm_pos_iff.mpr ?_,fun _ hu => hmin hu⟩
      intro hz
      have hr := (P.hits t).mpr ⟨ht.1,hz⟩
      have hz' : ‖D.A.vec t‖ ≤ 200000*|t-t| := mem_iInter₂.mp ht.2 t hr
      simp only [sub_self,abs_zero,mul_zero] at hz'
      exact (P.vec_pos hr).not_ge hz'
    exact ⟨1,one_pos,fun t ht => False.elim (hs ⟨t,ht⟩)⟩
  obtain ⟨c,hc,h⟩ := hp
  refine ⟨c,hc,fun t ht => ?_⟩
  by_cases hu : t ∈ s
  · exact Or.inl (h t hu)
  have he : ∃ r ∈ P.zeros, 200000*|t-r| < ‖D.A.vec r‖ := by
    by_contra! hbad
    exact hu ⟨ht,mem_iInter₂.mpr hbad⟩
  obtain ⟨r,hr,hd⟩ := he
  refine Or.inr ⟨r,hr,?_⟩
  have ha := (abs_norm_sub_norm_le _ _).trans (Angles.expansion (P.at_zero hr) t)
  rw [Angles.power_norm] at ha
  have hb := mul_le_mul_of_nonneg_right (show 100000*|t-r| ≤ ‖D.A.vec r‖/2 by linarith)
    (pow_nonneg (abs_nonneg (t-r)) (D.A.order r))
  linarith [(abs_le.mp ha).1]

lemma prepare : ∃ B : ℝ, ∀ b : Base, B ≤ b.x → P.Calibrated b := by
  obtain ⟨c,hc,hcover⟩ := P.uniform
  have hf : ∀ᶠ x : ℝ in atTop, ∀ r ∈ P.zeros, (‖D.A.vec r‖/2)⁻¹ ≤ x ∧
      ‖D.A.vec r‖ ≤ x ∧ (r-P.a)⁻¹ ≤ x ∧ (P.a+2*π-r)⁻¹ ≤ x := by
    rw [eventually_all_finset]
    intro r _
    exact (eventually_ge_atTop _).and ((eventually_ge_atTop _).and
      ((eventually_ge_atTop _).and (eventually_ge_atTop _)))
  obtain ⟨B,hB⟩ := eventually_atTop.mp
    (hf.and ((eventually_ge_atTop (P.zeros.card:ℝ)).and (eventually_ge_atTop c⁻¹)))
  refine ⟨B,fun b hb => ?_⟩
  obtain ⟨h,hn,hc'⟩ := hB b.x hb
  have inv {y : ℝ} (hy : 0 < y) (h : y⁻¹ ≤ b.x) : b.w (-1) ≤ y := by
    rw [← b.inv 1,b.w1]
    exact (inv_le_comm₀ b.pos hy).mpr h
  have hv : ∀ r ∈ P.zeros, b.w (-1) ≤ ‖D.A.vec r‖/2 :=
    fun r hr => inv (half_pos (P.vec_pos hr)) (h r hr).1
  refine ⟨by rwa [b.w1],fun r hr => ⟨hv r hr,by rw [b.w1]; exact (h r hr).2.1⟩,
    fun r hr => ⟨inv (sub_pos.mpr (P.inner r hr).1) (h r hr).2.2.1,
      inv (sub_pos.mpr (P.inner r hr).2) (h r hr).2.2.2⟩,fun t ht => ?_⟩
  rcases hcover t ht with h0 | ⟨r,hr,h0⟩
  · exact Or.inl ((inv hc hc').trans h0)
  exact Or.inr ⟨r,hr,(mul_le_mul_of_nonneg_right (hv r hr) (by positivity)).trans h0⟩

end Arc
end Twist.RL
end
