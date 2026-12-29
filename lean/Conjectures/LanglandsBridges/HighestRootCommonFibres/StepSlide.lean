import Conjectures.LanglandsBridges.HighestRootCommonFibres.StepCongruence
import Conjectures.LanglandsBridges.HighestRootCommonFibres.CompactOps
import Conjectures.LanglandsBridges.HighestRootCommonFibres.Orientation

noncomputable section
open scoped Classical
namespace HRC.Step
open EIC (L I Rt Op x ip weyl ht e sign)
open ERL (F O Intg inc tau Level Exact)

variable {k : Type} [Field k] {a b : L} {z u v : F k} {g f : Op (F k)}
    {l : List I}

/-- A factor absorbed on the left after translating by a. -/
def Absorb (a : L) (g : Op (F k)) : Prop :=
  ∃ c ∈ Kgrp k, scale k a * g = c * scale k a

theorem Absorb.one : Absorb a (1 : Op (F k)) :=
  ⟨1, (Kgrp k).one_mem, by rw [mul_one, one_mul]⟩

theorem Absorb.mul (hg : Absorb a g) (hf : Absorb a f) : Absorb a (g*f) := by
  obtain ⟨c, hc, he⟩ := hg
  obtain ⟨d, hd, hh⟩ := hf
  exact ⟨_, (Kgrp k).mul_mem hc hd, by rw [← mul_assoc, he, mul_assoc, hh, mul_assoc]⟩

theorem absorb_x (hb : Rt b) (hz : Level (ip a b) z) : Absorb a (x b z) :=
  ⟨_, x_mem_Kgrp hb hz, scale_x a hb z⟩

private theorem absorb_tor (hb : Rt b) (hz : Exact 0 z) : Absorb a (tor b z) :=
  ⟨_, tor_mem_Kgrp hb hz, scale_tor a b z⟩

/-- After crossing the translation, the only noncompact parameter which
may remain is in the highest root direction, at level one. -/
private def Slide (g : Op (F k)) : Prop :=
  ∀ z : F k, Level 1 z → ∃ c ∈ Kgrp k, ∃ v, Level 1 v ∧
    scale k theta * x theta z * g = c * (scale k theta * x theta v)

private theorem Slide.one : Slide (1 : Op (F k)) :=
  fun z hz => ⟨1, (Kgrp k).one_mem, z, hz, by rw [one_mul, mul_one]⟩

private theorem Slide.mul (hg : Slide g) (hf : Slide f) : Slide (g*f) := by
  intro z hz
  obtain ⟨c, hc, u, hu, he⟩ := hg z hz
  obtain ⟨d, hd, v, hv, hj⟩ := hf u hu
  exact ⟨_, (Kgrp k).mul_mem hc hd, v, hv,
    by rw [← mul_assoc, he, mul_assoc, hj, mul_assoc]⟩

private theorem slide_single (hg : Absorb theta g) (hv : Level 1 v)
    (hj : x theta z * f = g * x theta v) :
    ∃ c ∈ Kgrp k, ∃ w, Level 1 w ∧
      scale k theta * x theta z * f = c * (scale k theta * x theta w) := by
  obtain ⟨c, hc, he⟩ := hg
  exact ⟨c, hc, v, hv, by rw [mul_assoc, hj, ← mul_assoc, he, mul_assoc]⟩

private theorem slide_tor (hb : Rt b) (hu : Exact 0 u) : Slide (tor b u) := by
  intro z hz
  have hi : Intg (u ^ (-ip b theta)) := (hu.zpow _).intg_iff.mpr (by simp)
  exact slide_single (absorb_tor hb hu) (hz.mul_intg hi) (x_tor theta_rt b hu.ne z)

private theorem slide_self (hu : Level 1 u) : Slide (x theta u) := by
  intro z hz
  exact ⟨1, (Kgrp k).one_mem, _, hz.add hu, by rw [mul_assoc, EIC.x_add _ theta_rt, one_mul]⟩

variable [NeZero (2 : F k)]

private theorem slide_opp (hu : Intg u) : Slide (x (-theta) u) := by
  intro z hz
  have hd := near_one_sub (hz.mul_intg hu)
  have hi := hd.inv.exact.intg_iff.mpr le_rfl
  have hv : Level 1 (z / (1 - z*u)) := by rw [div_eq_mul_inv]; exact hz.mul_intg hi
  have hw : Level (ip theta (-theta)) (u / (1 - z*u)) := by
    rw [EIC.ip_neg_right, EIC.ip_self theta_rt, div_eq_mul_inv]
    exact (hu.mul hi).level.mono (by decide)
  have hb := EIC.rt_neg theta_rt
  have he := gauss hb z u hd.exact.ne
  rw [neg_neg] at he
  exact slide_single ((absorb_x hb hw).mul (absorb_tor hb hd.inv.exact)) hv he

private theorem slide_root (hb : Rt b) (hu : Intg u) (hv : Level (ip theta b) u) :
    Slide (x b u) := by
  by_cases hn : b = -theta
  · subst b
    exact slide_opp hu
  intro z hz
  rcases x_comm theta_rt hb hn z u with he | ⟨hr, he⟩
  · exact slide_single (absorb_x hb hv) hz he
  · have hip := (EIC.rt_add_iff theta_rt hb).mp hr
    have hpos : ip theta (theta + b) = 1 := by
      rw [EIC.ip_add_right, EIC.ip_self theta_rt, hip]
      decide
    have hw : Level (ip theta (theta+b)) (u * (z * sign (F k) theta b)) := by
      rw [hpos]
      exact hu.mul_level (hz.mul_intg (intg_sign _ _))
    exact slide_single ((absorb_x hb hv).mul (absorb_x hr hw)) hz he

private theorem slide_principal (hg : g ∈ principal k) : Slide g := by
  unfold principal at hg
  induction hg using Submonoid.closure_induction with
  | one => exact Slide.one
  | mul g f _ _ hg hf => exact hg.mul hf
  | mem g hg =>
    rcases hg with ⟨b, hb, u, hu, rfl⟩ | ⟨b, hb, u, hu, rfl⟩
    · by_cases hs : b = theta
      · subst b
        exact slide_self hu
      by_cases hn : b = -theta
      · subst b
        exact slide_opp (hu.intg (by decide))
      exact slide_root hb (hu.intg (by decide)) (hu.mono (EIC.ip_bound theta_rt hb hs hn).2)
    · exact slide_tor hb hu.exact

private theorem slide_lower (hg : g ∈ EIC.lower (cx (k := k))) : Slide g := by
  unfold EIC.lower at hg
  induction hg using Submonoid.closure_induction with
  | one => exact Slide.one
  | mul g f _ _ hg hf => exact hg.mul hf
  | mem g hg =>
    obtain ⟨b, hb, hh, u, rfl⟩ := hg
    exact slide_root hb (lift_intg u) ((lift_intg u).level.mono (theta_negative hb hh))

theorem through_lower (hg : g ∈ principal k) (hf : f ∈ EIC.lower (cx (k := k))) :
    ∃ c ∈ Kgrp k, ∃ v, Level 1 v ∧
      scale k theta * (g * f) = c * (scale k theta * x theta v) := by
  simpa only [EIC.x_zero, mul_one] using
    (slide_principal hg).mul (slide_lower hf) 0 (ERL.level_zero _)

end HRC.Step
