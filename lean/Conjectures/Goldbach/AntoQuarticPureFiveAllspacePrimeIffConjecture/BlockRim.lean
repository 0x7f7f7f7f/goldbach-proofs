import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.CellsCM
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.RimCM
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Adapted from lllpoiuy, AgfHighdegZzetaNineAllspaceBinaryConjecture (daf065f678).

/- An inner and outer estimate using the image of a thin box difference.
Only the difference is charged at the upper bound on the Jacobian. -/

open Finset Metric MeasureTheory
open scoped Classical
noncomputable section
namespace Quartic5.LogGrid
open Semi Sieve

def padded (a : Space) (h : ℝ) := fun i => a i - h

variable {a x : Space} {δ h : ℝ}

lemma pad_mem (hx : x ∈ blockBox a δ) {y : Space} (hy : ‖y-x‖ ≤ h) :
    y ∈ blockBox (padded a h) (δ+2*h) := by
  apply block_iff.mpr
  intro i
  have h₁ := (norm_le_pi_norm _ i).trans hy
  rw [Pi.sub_apply, Real.norm_eq_abs,abs_le] at h₁
  obtain ⟨h₂,h₃⟩ := block_iff.mp hx i
  dsimp [padded]
  constructor <;> linarith only [h₁.1,h₁.2,h₂,h₃]

lemma pad_sub (hh : 0 ≤ h) : blockBox a δ ⊆ blockBox (padded a h) (δ+2*h) :=
  fun x hx => pad_mem hx (by simpa using hh)

lemma pad_cancel (a : Space) (δ h : ℝ) :
    blockBox (padded (padded a (-h)) h) (δ-2*h+2*h) = blockBox a δ := by
  have e : padded (padded a (-h)) h = a := by funext i; simp [padded]
  rw [e,sub_add_cancel]
private lemma incr (hδ : 0 ≤ δ) (hδ' : δ ≤ 4) (hh : 0 ≤ h) (hh' : 2*h ≤ 4) :
    (δ+2*h)^4 - δ^4 ≤ 400000*h := by
  have hu := abs_pow_sub_pow_le (δ+2*h) δ 4
  rw [add_sub_cancel_left,abs_of_nonneg (by positivity : 0 ≤ 2*h),
    abs_of_nonneg (by positivity : 0 ≤ δ+2*h),abs_of_nonneg hδ] at hu
  have hmax : max (δ+2*h) δ ≤ 8 := max_le (by linarith) (by linarith)
  calc
    _ ≤ _ := (le_abs_self _).trans hu
    _ ≤ 2*h*(4:ℕ)*(8:ℝ)^(4-1:ℕ) := by gcongr
    _ ≤ _ := by push_cast; linarith

private lemma image_incr {f : Space → Space} {J : ℝ}
    (hj : 0 ≤ J) (hδ : 0 ≤ δ) (hδ' : δ ≤ 4) (hh : 0 ≤ h) (hh' : 2*h ≤ 4)
    (hf : ∀ S ⊆ blockBox (padded a h) (δ+2*h), MeasurableSet S →
      vol (f '' S) ≤ J * vol S) :
    vol (f '' blockBox (padded a h) (δ+2*h)) ≤ vol (f '' blockBox a δ) + 400000*J*h := by
  let A := blockBox a δ
  let B := blockBox (padded a h) (δ+2*h)
  have hs : A ⊆ B := pad_sub hh
  have he : vol (B \ A) ≤ 400000*h := by
    rw [vol,measureReal_sdiff hs (block_measurable _ _) (block_bounded _ _).measure_lt_top.ne]
    change vol B - vol A ≤ _
    rw [block_measure _ (by positivity),block_measure _ hδ]
    exact incr hδ hδ' hh hh'
  have hq : vol (f '' (B \ A)) ≤ 400000*J*h :=
    (hf (B \ A) Set.sdiff_subset ((block_measurable ..).diff (block_measurable ..))).trans
      ((mul_le_mul_of_nonneg_left he hj).trans_eq (by ring))
  have he' : f '' B = f '' A ∪ f '' (B \ A) := by
    rw [← Set.image_union,Set.union_sdiff_cancel hs]
  change vol (f '' B) ≤ vol (f '' A) + _
  rw [he']
  exact (measureReal_union_le _ _).trans (add_le_add le_rfl hq)

theorem image_rim (f : Space → Space) {J L ε : ℝ} (hJ : 0 ≤ J)
    (hε : 0 ≤ ε) (hL : 0 ≤ L) (hδ : 2*(L*ε) ≤ δ) (hδ' : δ ≤ 4)
    (hb : ∀ S : Set Space, Bornology.IsBounded S → Bornology.IsBounded (f '' S))
    (hf : ∀ S ⊆ blockBox (padded a (L*ε)) (δ+2*(L*ε)), MeasurableSet S →
      vol (f '' S) ≤ J * vol S)
    (hi : ∀ x ∈ blockBox a δ, ∀ y, dist y (f x) < ε+ε →
      ∃ u : Space, f u = y ∧ ‖u-x‖ ≤ L*ε) :
    Rim (f '' blockBox a δ) ε (400000*J*L*ε) := by
  let h := L*ε
  have hh : 0 ≤ h := mul_nonneg hL hε
  have h₀ : 0 ≤ δ := (by positivity : 0 ≤ 2*(L*ε)).trans hδ
  have h₁ := hδ.trans hδ'
  rw [mul_assoc (400000*J)]
  refine ⟨hb _ (block_bounded ..),?_,f '' blockBox (padded a (-h)) (δ-2*h),
    hb _ (block_bounded ..),?_⟩
  · apply le_trans _ (image_incr (a:=a) hJ h₀ hδ' hh h₁ hf)
    apply vol_mono (hb _ (block_bounded ..))
    intro y hy
    obtain ⟨_,⟨x,hx,rfl⟩,hd⟩ := mem_thickening_iff.mp hy
    obtain ⟨u,hu,hu'⟩ := hi x hx y hd
    exact ⟨u,pad_mem hx hu',hu⟩
  have hs : blockBox (padded a (-h)) (δ-2*h) ⊆ blockBox a δ := by
    have hp := pad_sub (a:=padded a (-h)) (δ:=δ-2*h) hh
    rwa [pad_cancel] at hp
  constructor
  · intro y hy
    obtain ⟨_,⟨x,hx,rfl⟩,hd⟩ := mem_thickening_iff.mp hy
    obtain ⟨u,hu,hu'⟩ := hi x (hs hx) y hd
    exact ⟨u,by have ha := pad_mem hx hu'; rwa [pad_cancel] at ha,hu⟩
  have hu := image_incr (f:=f) (a:=padded a (-h)) hJ (sub_nonneg.mpr hδ)
    ((sub_le_self δ (by positivity : 0 ≤ 2*h)).trans hδ') hh h₁ (by
      rw [pad_cancel]
      exact fun S hS => hf S (hS.trans (pad_sub hh)))
  rw [pad_cancel] at hu
  exact sub_le_iff_le_add.mpr hu

end Quartic5.LogGrid
end
