import Conjectures.LanglandsBridges.HighestRootCommonFibres.StepSlide

noncomputable section
open scoped Classical
namespace HRC.Step
open EIC (L I Rt Op x ip weyl ht e sign)
open ERL (F O Intg inc tau Level Exact)

variable {k : Type} [Field k] {a b : L} {z u v : F k} {g f : Op (F k)}
    {l : List I}

variable {n : ℕ} {i j s t : Fin n}

/-- On the exposed face the only roots that cannot be absorbed at every
vertex are the differences between two of the vertices. -/
private def Quiet (i : Fin n) (b : L) : Prop :=
  ∀ j : Fin n, ip (gamma i j) b ≤ 0

private theorem Quiet.not_neg (hb : Quiet i b) (hn : n = 2 ∨ n = 3) (hst : s ≠ t) :
    b ≠ -Aroot s t := by
  intro he
  have h := hb t
  rw [he, EIC.ip_neg_right, gamma_Aroot hn, ite_eq_right (Ne.symm hst), ite_eq_left rfl] at h
  omega

private theorem Quiet.add (hb : Quiet i b) (hn : n = 2 ∨ n = 3)
    (hr : Rt b) (hst : s ≠ t) (hsum : Rt (Aroot s t + b)) :
    Quiet i (Aroot s t + b) := by
  have hp := (EIC.rt_add_iff (Aroot_rt hn hst) hr).mp hsum
  rw [← gamma_sub hn i s t, EIC.ip_sub_left] at hp
  intro j
  rw [EIC.ip_add_right, gamma_Aroot hn]
  by_cases he : j = s
  · subst j
    rw [ite_eq_left rfl, ite_eq_right hst]
    have := hb t
    omega
  · rw [ite_eq_right he]
    have := hb j
    split <;> omega

private def radical (i : Fin n) (k : Type) [Field k] : Submonoid (Op (F k)) :=
  Submonoid.closure {g | ∃ b, Rt b ∧ Quiet i b ∧ ∃ z : F k, Intg z ∧ g = x b z}

private theorem rad_x (hr : Rt b) (hb : Quiet i b) (hz : Intg z) :
    x b z ∈ radical i k :=
  Submonoid.subset_closure ⟨b, hr, hb, z, hz, rfl⟩

private theorem absorb_rad (hg : g ∈ radical i k) (j : Fin n) : Absorb (gamma i j) g := by
  unfold radical at hg
  induction hg using Submonoid.closure_induction with
  | one => exact Absorb.one
  | mul g f _ _ hg hf => exact hg.mul hf
  | mem g hg =>
    obtain ⟨b, hr, hb, z, hz, rfl⟩ := hg
    exact absorb_x hr (hz.level.mono (hb j))

variable [NeZero (2 : F k)]

private theorem rad_slide (hn : n = 2 ∨ n = 3) (hst : s ≠ t) (hz : Intg z)
    (hg : g ∈ radical i k) :
    ∃ c ∈ radical i k, x (Aroot s t) z * g = c * x (Aroot s t) z := by
  unfold radical at hg
  induction hg using Submonoid.closure_induction with
  | one => exact ⟨1, (radical i k).one_mem, by rw [one_mul, mul_one]⟩
  | mul g f _ _ hg hf =>
    obtain ⟨c, hc, he⟩ := hg
    obtain ⟨d, hd, hh⟩ := hf
    exact ⟨_, (radical i k).mul_mem hc hd, by rw [← mul_assoc, he, mul_assoc, hh, mul_assoc]⟩
  | mem g hg =>
    obtain ⟨b, hr, hb, w, hw, rfl⟩ := hg
    rcases x_comm (Aroot_rt hn hst) hr (hb.not_neg hn hst) z w with he | ⟨hs, he⟩
    · exact ⟨_, rad_x hr hb hw, he⟩
    · exact ⟨_, (radical i k).mul_mem (rad_x hr hb hw)
        (rad_x hs (hb.add hn hr hst hs) (hw.mul (hz.mul (intg_sign _ _)))), he⟩

private theorem face_split (hn : n = 2 ∨ n = 3) (i : Fin n)
    (hl : ∀ b, Rt b → ht (weyl l b) < 0 → ip (lam i) b ≤ 0) (hg : g ∈ upper k l) :
    ∃ c ∈ radical i k, ∃ u ∈ Agroup n k, u ∈ up k l ∧ g = c * u := by
  unfold upper at hg
  induction hg using Submonoid.closure_induction_left with
  | one =>
    exact ⟨1, (radical i k).one_mem, 1, (Agroup n k).one_mem, (up k l).one_mem, by rw [one_mul]⟩
  | mul_left g hg f _ ih =>
    obtain ⟨b, hr, hh, z, hz, rfl⟩ := hg
    obtain ⟨c, hc, u, hu, hu', rfl⟩ := ih
    by_cases hb : Quiet i b
    · exact ⟨_, (radical i k).mul_mem (rad_x hr hb hz) hc, u, hu, hu', (mul_assoc _ _ _).symm⟩
    unfold Quiet at hb
    push Not at hb
    obtain ⟨s, hs⟩ := hb
    obtain ⟨t, hst, rfl⟩ := lam_extreme hn i s hr (hl b hr hh) hs
    obtain ⟨d, hd, he⟩ := rad_slide hn hst hz hc
    have hx : x (Aroot s t) z ∈ Agroup n k :=
      Submonoid.subset_closure ⟨s, t, hst, z, hz, rfl⟩
    have hy := upper_le (upper_x hr hh hz)
    exact ⟨d, hd, _, (Agroup n k).mul_mem hx hu, (up k l).mul_mem hy hu',
      by rw [← mul_assoc, he, mul_assoc]⟩

theorem extreme (hn : n = 2 ∨ n = 3) (i : Fin n)
    (hl : ∀ b, Rt b → ht (weyl l b) < 0 → ip (lam i) b ≤ 0)
    (hr : Rt b ∨ b = 0) (hb : ip (lam i) b = (n : ℤ) + 1)
    (hg : Rt b → g ∈ upper k l) :
    ∃ c ∈ Kgrp k, ∃ u ∈ Agroup n k, u ∈ up k l ∧ scale k b * g = c * scale k b * u := by
  obtain ⟨j, rfl⟩ := (lam_eq_iff hn i hr).mp hb
  obtain ⟨f, hf, u, hu, hu', rfl⟩ := face_split hn i hl (hg (gamma_rt hn i j))
  obtain ⟨c, hc, he⟩ := absorb_rad hf j
  exact ⟨c, hc, u, hu, hu', by rw [← mul_assoc, he]⟩

end HRC.Step
