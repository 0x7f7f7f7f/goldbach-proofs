import Conjectures.LanglandsBridges.HighestRootCommonFibres.StepSlide
import Conjectures.LanglandsBridges.HighestRootCommonFibres.StepFinite

noncomputable section
open scoped Classical
namespace HRC.Step
open EIC (L I Rt Op x ip weyl ht e sign)
open ERL (F O Intg inc tau Level Exact)

variable {k : Type} [Field k] {a b : L} {z u v : F k} {g f : Op (F k)}
    {l : List I}

private theorem scale_own_rep (ha : Rt a) (hz : Exact 1 z) :
    scale k a * rep a z = rep a (z / tau k) := by
  have ht := ERL.tau_ne k
  have h := rep_mul ha (div_ne_zero hz.ne ht) hz.neg.ne
  have he : -(z / tau k) / -z = (tau k) ^ (-1 : ℤ) := by
    have := hz.ne
    rw [zpow_neg_one]
    field_simp
  rw [he, tor_zpow a ht, neg_one_smul] at h
  have hj := rep_inverse ha (-z)
  rw [neg_neg] at hj
  rw [scale, ← h, mul_assoc, hj, mul_one]

variable [NeZero (2 : F k)]

/-- The translation cancels the valuation in the representative, leaving
a single parameter of level minus one in the opposite root direction. -/
private theorem collapse (ha : Rt a) (hz : Exact 1 z) :
    ∃ c ∈ Kgrp k, scale k a * x a z = c * x (-a) (-z⁻¹) := by
  have h1 := rep_x_self ha hz.ne (-z)
  have hs : -z * z ^ (-2 : ℤ) = -z⁻¹ := by
    have := hz.ne
    rw [zpow_neg, zpow_ofNat]
    field_simp
  rw [hs] at h1
  have hex : x a z = x (-a) (-z⁻¹) * rep a z * x (-a) (-z⁻¹) := by
    rw [← h1, rep, mul_assoc _ (x a z), EIC.x_add _ ha, add_neg_cancel, EIC.x_zero,
      mul_one, mul_assoc, EIC.x_add _ (EIC.rt_neg ha), add_neg_cancel, EIC.x_zero, mul_one]
  have hv : Level (ip a (-a)) (-z⁻¹) := by
    rw [EIC.ip_neg_right, EIC.ip_self ha]
    exact hz.inv.neg.mono (by decide)
  obtain ⟨c, hc, he⟩ := absorb_x (EIC.rt_neg ha) hv
  have hq : Exact 0 (z / tau k) := by simpa using hz.div (ERL.exact_tau k)
  refine ⟨_, (Kgrp k).mul_mem hc (rep_mem_Kgrp ha hq), ?_⟩
  rw [hex, ← mul_assoc, ← mul_assoc, he, mul_assoc c, scale_own_rep ha hz]

private theorem prepared (l : List I) (hg : g ∈ Kgrp k) :
    ∃ c ∈ Kgrp k, ∃ b, Rt b ∧ ∃ z, Level 1 z ∧ ∃ u ∈ upper k l,
      scale k theta * g = c * (scale k b * x b z) * u := by
  obtain ⟨f, hf, q, hq, rfl⟩ := reduce hg
  obtain ⟨p, hp, n, hn, u, hu, rfl⟩ := finite_split l hq
  obtain ⟨c, hc, z, hz, he⟩ := through_lower hf hp
  obtain ⟨hn', b, hb, t, ht', hj⟩ := through_normal theta_rt hz hn
  refine ⟨_, (Kgrp k).mul_mem hc hn', b, hb, t, ht', u, hu, ?_⟩
  rw [← mul_assoc f, ← mul_assoc f, ← mul_assoc, ← mul_assoc, he, mul_assoc c, hj,
    ← mul_assoc c]

/-- Retraction of one highest-root step. Every nonzero displacement has
an integral positive tail. Only a zero displacement can leave a pole. -/
theorem retract (l : List I) (hg : g ∈ Kgrp k) :
    ∃ c ∈ Kgrp k, ∃ b, (Rt b ∨ b = 0) ∧ ∃ u ∈ up k l,
      scale k theta * g = c * scale k b * u ∧ (Rt b → u ∈ upper k l) := by
  obtain ⟨c, hc, b, hb, z, hz, u, hu, he⟩ := prepared l hg
  by_cases hp : ht (weyl l b) < 0
  · have ht' := (upper k l).mul_mem (upper_x hb hp (hz.intg (by decide))) hu
    exact ⟨c, hc, b, Or.inl hb, _, upper_le ht',
      by rw [he]; simp only [mul_assoc], fun _ => ht'⟩
  by_cases hh : Level 2 z
  · have hv : Level (ip b b) z := by rwa [EIC.ip_self hb]
    obtain ⟨d, hd, hj⟩ := absorb_x hb hv
    exact ⟨_, (Kgrp k).mul_mem hc hd, b, Or.inl hb, u, upper_le hu,
      by rw [he, hj, ← mul_assoc c], fun _ => hu⟩
  have hn : ht (weyl l (-b)) < 0 := by
    rw [EIC.weyl_neg, EIC.ht_neg]
    have := EIC.bruhatRoots.ht_ne _ (EIC.weyl_rt l hb)
    omega
  obtain ⟨d, hd, hj⟩ := collapse hb (show Exact 1 z from ⟨hz, hh⟩)
  have hm : x (-b) (-z⁻¹) ∈ up k l :=
    Submonoid.subset_closure ⟨_, EIC.rt_neg hb, hn, _, rfl⟩
  exact ⟨_, (Kgrp k).mul_mem hc hd, 0, Or.inr rfl, _, (up k l).mul_mem hm (upper_le hu),
    by rw [he, hj, scale_zero, mul_one]; simp only [mul_assoc],
    fun h => False.elim (EIC.rt_ne_zero h rfl)⟩

end HRC.Step
