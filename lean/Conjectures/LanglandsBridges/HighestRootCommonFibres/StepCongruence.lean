import Conjectures.LanglandsBridges.HighestRootCommonFibres.StepBasic
import Conjectures.LanglandsBridges.HighestRootCommonFibres.RankOne

noncomputable section
open scoped Classical
namespace HRC.Step
open EIC (L I Rt Op x ip weyl ht e sign)
open ERL (F O Intg inc tau Level Exact)

variable {k : Type} [Field k] {a b : L} {z u v : F k} {g f : Op (F k)}
    {l : List I}

theorem x_tor (ha : Rt a) (b : L) (hu : u ≠ 0) (z : F k) :
    x a z * tor b u = tor b u * x a (z * u ^ (-ip b a)) := by
  rw [tor_x b hu ha, zpow_neg, mul_left_comm, mul_inv_cancel₀ (zpow_ne_zero _ hu), mul_one]

private theorem principal_tor_slide (ha : Rt a) (hz : Intg z) (hb : Rt b) (hu : Near u) :
    ∃ f ∈ principal k, x a z * tor b u = f * x a z := by
  have hv := (hu.zpow (-ip b a)).difference hz
  refine ⟨_, (principal k).mul_mem (principal_tor hb hu) (principal_x ha hv), ?_⟩
  rw [x_tor ha b hu.exact.ne, mul_assoc, EIC.x_add _ ha, sub_add_cancel]

variable [NeZero (2 : F k)]

private theorem principal_opp_slide (hb : Rt b) (hz : Intg z) (hu : Level 1 u) :
    ∃ f ∈ principal k, x (-b) z * x b u = f * x (-b) z := by
  have hw := near_one_sub (hz.mul_level hu)
  have hi := hw.inv
  have hx : Level 1 (u / (1 - z*u)) := by
    rw [div_eq_mul_inv]
    exact hu.mul_intg (hi.exact.intg_iff.mpr le_rfl)
  have hy : Level 1 (z / (1 - z*u) - z) := by
    rw [div_eq_mul_inv]
    exact hi.difference hz
  refine ⟨_, (principal k).mul_mem ((principal k).mul_mem (principal_x hb hx)
    (principal_tor hb hi)) (principal_x (EIC.rt_neg hb) hy), ?_⟩
  rw [gauss hb _ _ hw.exact.ne, mul_assoc _ (x (-b) _), EIC.x_add _ (EIC.rt_neg hb),
    sub_add_cancel]

private theorem principal_x_slide (ha : Rt a) (hz : Intg z) (hb : Rt b) (hu : Level 1 u) :
    ∃ f ∈ principal k, x a z * x b u = f * x a z := by
  by_cases hn : b = -a
  · have he : a = -b := by rw [hn, neg_neg]
    rw [he]
    exact principal_opp_slide hb hz hu
  rcases x_comm ha hb hn z u with he | ⟨hc, he⟩
  · exact ⟨_, principal_x hb hu, he⟩
  · exact ⟨_, (principal k).mul_mem (principal_x hb hu)
      (principal_x hc (hu.mul_intg (hz.mul (intg_sign _ _)))), he⟩

theorem principal_slide (ha : Rt a) (hz : Intg z) (hg : g ∈ principal k) :
    ∃ f ∈ principal k, x a z * g = f * x a z := by
  unfold principal at hg
  induction hg using Submonoid.closure_induction with
  | mem g hg =>
    rcases hg with ⟨b, hb, u, hu, rfl⟩ | ⟨b, hb, u, hu, rfl⟩
    · exact principal_x_slide ha hz hb hu
    · exact principal_tor_slide ha hz hb hu
  | one => exact ⟨1, (principal k).one_mem, by rw [one_mul, mul_one]⟩
  | mul g f _ _ hg hf =>
    obtain ⟨c, hc, he⟩ := hg
    obtain ⟨d, hd, hj⟩ := hf
    exact ⟨c*d, (principal k).mul_mem hc hd, by rw [← mul_assoc, he, mul_assoc, hj, mul_assoc]⟩

/-- Reduction of an integral root word to a constant one, with the
congruence factor kept on the left. -/
theorem reduce (hg : g ∈ Kgrp k) :
    ∃ f ∈ principal k, ∃ c ∈ EIC.rootWords (cx (k := k)), g = f * c := by
  unfold Kgrp at hg
  induction hg using Submonoid.closure_induction_left with
  | one => exact ⟨1, (principal k).one_mem, 1, (EIC.rootWords _).one_mem, by rw [mul_one]⟩
  | mul_left g hg f _ ih =>
    obtain ⟨a, ha, z, hz, rfl⟩ := hg
    obtain ⟨p, hp, c, hc, rfl⟩ := ih
    obtain ⟨q, hq, he⟩ := principal_slide ha hz hp
    obtain ⟨u, t, hu, ht⟩ := lift_split hz
    have hw : cx a t ∈ EIC.rootWords (cx (k := k)) :=
      Submonoid.subset_closure ⟨a, ha, t, rfl⟩
    refine ⟨_, (principal k).mul_mem hq (principal_x ha hu), _,
      (EIC.rootWords _).mul_mem hw hc, ?_⟩
    rw [← mul_assoc, he, ht, ← EIC.x_add _ ha, cx]
    simp only [mul_assoc]

end HRC.Step
