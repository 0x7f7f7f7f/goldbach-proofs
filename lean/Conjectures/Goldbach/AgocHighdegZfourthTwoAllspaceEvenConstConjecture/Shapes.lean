import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.MarkTheory
import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.OrderBase

-- SPDX-License-Identifier: Apache-2.0
/- Adapted for a quartic field of signature (2,1) from GraphTransfer and SpectralLink in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/


section

/-!
Affine tests for the shared root mean square and individual edges.
-/

open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Qrt2.Budget

open Cell Balance Fejer Fejer.Marked

variable {H : Type} [CommGroup H] {q : Expo →* H}

theorem larger {c g : (H → ℂ) → ℝ} (hc : Cost q c) (hg : Cost q g) :
    Cost q (fun b => max (c b) (g b)) := by
  refine ⟨hc.cont.max hg.cont,fun b d h => max_le (hc.bound b d h) (hg.bound b d h),?_⟩
  intro b d hd ε hε
  rcases le_total (g b) (c b) with h|h
  · obtain ⟨L,hL,ha,hb,he⟩ := hc.support b d hd ε hε
    refine ⟨L,hL,ha,fun w u hu => (hb w u hu).trans (le_max_left _ _),?_⟩
    simpa only [max_eq_left h] using he
  · obtain ⟨L,hL,ha,hb,he⟩ := hg.support b d hd ε hε
    refine ⟨L,hL,ha,fun w u hu => (hb w u hu).trans (le_max_right _ _),?_⟩
    simpa only [max_eq_right h] using he

theorem one_label (q : Expo →* H) (h : H) : Cost q (fun b => ‖b h‖) := by
  refine ⟨(continuous_apply h).norm, fun _ _ hd => hd.bound h, ?_⟩
  intro b d hd ε he
  let L : (H → ℂ) → ℝ := fun a => pair (a h) (b h) / ‖b h‖
  refine ⟨L,?_,?_,?_,?_⟩
  · unfold L pair
    fun_prop
  · intro x y a e _ _ _
    simp only [L,Pi.add_apply,Pi.smul_apply,scalar_pair]
    ring
  · intro a _ _
    show pair (a h) (b h) / ‖b h‖ ≤ ‖a h‖
    rcases (norm_nonneg (b h)).eq_or_lt with ht|ht
    · rw [← ht, div_zero]; exact norm_nonneg _
    · exact (div_le_iff₀ ht).mpr ((le_abs_self _).trans (pair_bound _ _))
  · have hl : L b = ‖b h‖ := by
      rw [show L b = pair (b h) (b h) / ‖b h‖ from rfl,diagonal_pair,sq]
      by_cases hz : ‖b h‖ = 0
      · simp [hz]
      · exact mul_div_cancel_right₀ _ hz
    rw [hl]
    linarith

variable [Fintype H]

theorem quadratic (q : Expo →* H) : Cost q rms := by
  refine ⟨rms_cont,fun _ _ hd => rms_limit hd.pos hd.bound,?_⟩
  intro b d hd ε he
  refine ⟨plane b,plane_cont b,fun x y a t _ _ _ => plane_mix _ x y a t,
    fun x _ _ => plane_bound _ x,?_⟩
  rw [plane_self]
  linarith

theorem half_quadratic (q : Expo →* H) : Cost q (fun b => rms b / 2) := by
  refine ⟨rms_cont.div_const _,fun b d hd => ?_,?_⟩
  · have := rms_limit hd.pos hd.bound
    linarith only [this,hd.pos]
  intro b d hd ε he
  refine ⟨fun a => plane b a / 2, (plane_cont b).div_const _,?_,?_,?_⟩
  · intro x y a t _ _ _
    simp only [plane_mix]
    ring
  · intro x _ _
    exact div_le_div_of_nonneg_right (plane_bound b x) (by norm_num)
  · simp only [plane_self]
    linarith only [he]

def single (h : H) (b : H → ℂ) : ℝ := max (rms b / 2) ‖b h‖

theorem single_cost (q : Expo →* H) (h : H) : Cost q (single h) :=
  larger (half_quadratic q) (one_label q h)

end Qrt2.Budget

end
end
section

/-! Uniform costs and the gain from transverse sampling. -/

noncomputable section
namespace Qrt2.Fejer

variable {L : Type} [Fintype L]

def Shape (c : (L → ℂ) → ℝ) : Prop :=
  (∃ h, c = Budget.single h) ∨ c = Cell.rms

theorem Shape.major {c : (L → ℂ) → ℝ} (hc : Shape c) (b : L → ℂ) :
    Cell.rms b / 2 ≤ c b := by
  rcases hc with ⟨_,rfl⟩ | rfl
  · exact le_max_left _ _
  · linarith only [Cell.rms_nonneg b]

theorem Shape.nonneg {c : (L → ℂ) → ℝ} (hc : Shape c) (b : L → ℂ) : 0 ≤ c b :=
  (div_nonneg (Cell.rms_nonneg b) (by norm_num)).trans (hc.major b)

def lift (x : ℝ) := x + (1/100000)*x*(1-x)^2

lemma le_lift {x : ℝ} (hx : 0 ≤ x) : x ≤ lift x :=
  le_add_of_nonneg_right (by positivity)

lemma lift_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ lift x := hx.trans (le_lift hx)

lemma lift_le_one {x : ℝ} (hx : 0 ≤ x) (hle : x ≤ 1) : lift x ≤ 1 := by
  have h : (1-x)^2 ≤ 1-x := by nlinarith only [mul_nonneg hx (sub_nonneg.mpr hle)]
  unfold lift
  linarith only [hle,h,mul_le_mul_of_nonneg_right hle (sq_nonneg (1-x))]

lemma continuous_lift : Continuous lift := by unfold lift; fun_prop

end Qrt2.Fejer

end
end
