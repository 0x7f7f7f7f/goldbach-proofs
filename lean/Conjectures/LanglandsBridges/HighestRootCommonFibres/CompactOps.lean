import Conjectures.LanglandsBridges.HighestRootCommonFibres.RankOne
import Conjectures.LanglandsBridges.HighestRootCommonFibres.Scale

noncomputable section
open scoped Classical
namespace HRC
open EIC
open ERL (F O Intg Exact tau tau_ne exact_one intg_inc)
variable {k : Type} [Field k] {a : L} {z : F k}

theorem x_mem_Kgrp (ha : Rt a) (hz : Intg z) : x a z ∈ Kgrp k :=
  Submonoid.subset_closure ⟨a, ha, z, hz, rfl⟩

theorem rep_mem_Kgrp (ha : Rt a) (hz : Exact 0 z) : rep a z ∈ Kgrp k := by
  have h := x_mem_Kgrp ha (hz.intg_iff.mpr le_rfl)
  have h' := x_mem_Kgrp (rt_neg ha) (hz.inv.intg_iff.mpr (by simp))
  exact (Kgrp k).mul_mem ((Kgrp k).mul_mem h h') h

theorem tor_mem_Kgrp (ha : Rt a) (hz : Exact 0 z) : tor a z ∈ Kgrp k := by
  have he := rep_mul ha hz.ne (neg_ne_zero.mpr (one_ne_zero (α := F k)))
  rw [neg_div_neg_eq, div_one] at he
  rw [← he]
  exact (Kgrp k).mul_mem (rep_mem_Kgrp ha hz) (rep_mem_Kgrp ha exact_one.neg)

theorem scale_rep (m : L) (ha : Rt a) (hz : z ≠ 0) :
    scale k m * rep a z = rep a z * scale k (EIC.refl a m) := by
  have h : EIC.refl a (-m) = -EIC.refl a m := by
    rw [EIC.refl, EIC.refl, ip_neg_right, neg_smul]
    abel
  rw [scale, tor_rep _ (tau_ne k) ha hz, h]
  rfl

theorem Kgrp_inv {g : Op (F k)} (hg : g ∈ Kgrp k) :
    ∃ f ∈ Kgrp k, g * f = 1 ∧ f * g = 1 := by
  induction hg using Submonoid.closure_induction with
  | mem g h =>
    obtain ⟨a,ha,z,hz,rfl⟩ := h
    refine ⟨x a (-z), x_mem_Kgrp ha hz.neg, ?_, ?_⟩
    · rw [x_add _ ha, add_neg_cancel, x_zero]
    · rw [x_add _ ha, neg_add_cancel, x_zero]
  | one => exact ⟨1, (Kgrp k).one_mem, mul_one _, mul_one _⟩
  | mul g h _ _ ig ih =>
    obtain ⟨u,hu,hgu,hug⟩ := ig
    obtain ⟨v,hv,hhv,hvh⟩ := ih
    refine ⟨v * u, (Kgrp k).mul_mem hv hu, ?_, ?_⟩
    · rw [mul_assoc, ← mul_assoc h, hhv, one_mul, hgu]
    · rw [mul_assoc, ← mul_assoc u, hug, one_mul, hvh]

end HRC
