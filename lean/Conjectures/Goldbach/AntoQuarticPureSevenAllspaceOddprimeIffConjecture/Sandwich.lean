import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.SieveWindow
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.Boundary

-- SPDX-License-Identifier: Apache-2.0
-- Uses the translation argument of ShiftedSieve by dhw1225, 2e79e8c715,
-- AntoCubicCosTwoPiNineAllspaceUniversalConjecture, Apache-2.0.
/-!
# Counting arbitrary lattice cosets inside a region with controlled boundary
-/
noncomputable section
open Finset Filter MeasureTheory Metric
open scoped Classical
namespace Quartic7.Semi

lemma emb_add (t : ℝ) (x y : Quad) : emb t (x+y) = emb t x + emb t y := by
  apply space_ext <;> simp

variable {t Y r C ε : ℝ} {Ω U : Set Space}

lemma lattice_translate (ht : t^4 = 7) (hy : 0 < Y)
    (hb : Bornology.IsBounded Ω) (hu : Bornology.IsBounded U)
    (h : thickening r Ω ⊆ U) {z : Quad} (hz : ‖emb t z‖ < r*Y) :
    ∀ x ∈ lattice t Ω Y, x+z ∈ lattice t U Y := by
  intro x hx
  apply (mem_lattice ht hu hy).mpr
  apply h
  exact mem_thickening_iff.mpr ⟨_,(mem_lattice ht hb hy).mp hx,
    dist_small hy (by rwa [emb_add,add_sub_cancel_left])⟩

theorem BoundaryEstimate.count {G : Type*} [AddCommGroup G] [Fintype G]
    (h : BoundaryEstimate Ω C ε) (ht : t^4 = 7)
    (hy : 0 < Y) (hr : 0 < r) (hr' : 2*r < ε)
    (hfee : radius ht 1 ≤ r*Y) (π : Quad →+ G)
    (hrep : ∀ w, ∃ z : Quad, π z = w ∧ ‖emb t z‖ < r*Y) (w : G) :
    |(Fintype.card G:ℝ)*(((lattice t Ω Y).filter (fun x => π x = w)).card:ℝ)
      - vol Ω*Y^4| ≤ C*(2*r)*Y^4 := by
  have hr2 : 0 < 2*r := by positivity
  have hsum (S : Set Space) : thickening r (thickening r S) ⊆ thickening (2*r) S := by
    rw [two_mul]
    exact thickening_thickening_subset _ _ _
  have hu : Bornology.IsBounded (thickening r Ω) := h.bounded.thickening
  rw [abs_sub_le_iff]
  constructor
  · have hc := (Sieve.translate_card π (lattice t Ω Y) (lattice t (thickening r Ω) Y)
      (fun g => by
        obtain ⟨z,hz,hz'⟩ := hrep g
        exact ⟨z,hz,lattice_translate ht hy h.bounded hu (Set.Subset.refl _) hz'⟩) w).1
    have hcr := Nat.cast_le (α:=ℝ) |>.mpr hc
    rw [Nat.cast_mul] at hcr
    have hb := (lattice_bounds ht hu hy hfee).1
    have hc' := (vol_mono (hsum Ω) h.bounded.thickening).trans (h.outer _ hr2 hr')
    have hm := hcr.trans (hb.trans (mul_le_mul_of_nonneg_right hc' (by positivity)))
    linarith only [hm]
  obtain ⟨Q,hQ,hv⟩ := h.inner _ hr2 hr'
  have he := (hsum Q).trans hQ
  have hb := h.bounded.subset ((thickening_mono
    (show r ≤ 2*r by linarith) Q).trans hQ)
  have hc := (Sieve.translate_card π (lattice t (thickening r Q) Y) (lattice t Ω Y)
    (fun g => by
      obtain ⟨z,hz,hz'⟩ := hrep g
      exact ⟨z,hz,lattice_translate ht hy hb h.bounded he hz'⟩) w).2
  have hcr := Nat.cast_le (α:=ℝ) |>.mpr hc
  rw [Nat.cast_mul] at hcr
  have hl := (lattice_bounds ht hb hy hfee).2 Q (Set.Subset.refl _)
  have hm := (mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ Y^4)).trans (hl.trans hcr)
  linarith only [hm]

open Field Supply

theorem count_class {D : Level} (hd : 0 < D) (ht : t^4 = 7) (hC : 0 < C) (he : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ Y : ℝ in atTop, ∀ Ω, BoundaryEstimate Ω C ε →
      ∀ w : Residue.Ring D, vol Ω * Y^4 / (idx D:ℝ) - K * Y^3 ≤
        (((lattice t Ω Y).filter fun x => Residue.res D x = w).card:ℝ) := by
  let _ : Finite (O ⧸ modulus D) :=
    (modulus D).finiteQuotientOfFreeOfNeBot (modulus_ne hd)
  let _ := Fintype.ofFinite (O ⧸ modulus D)
  choose z hz using Residue.res_onto D
  let H := (∑ w : Residue.Ring D, ‖emb t (z w)‖) + radius ht 1
  have hpos := radius_pos ht 1
  have hn : 0 ≤ ∑ w : Residue.Ring D, ‖emb t (z w)‖ := sum_nonneg (fun _ _ => norm_nonneg _)
  have hh : 0 < H := add_pos_of_nonneg_of_pos hn hpos
  have hD : 0 < (idx D:ℝ) := by exact_mod_cast idx_pos hd
  refine ⟨C*(2*H)/(idx D:ℝ),by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (2*H/ε),eventually_gt_atTop 0] with Y hY hy Ω ho w
  have h₁ : 2*(H/Y) < ε := by
    rw [← mul_div_assoc]
    exact (div_lt_iff₀' hy).mpr ((div_lt_iff₀ he).mp hY)
  have h₂ : radius ht 1 ≤ H/Y*Y := by rw [div_mul_cancel₀ _ hy.ne'];exact le_add_of_nonneg_left hn
  have hrep (g : Residue.Ring D) : ∃ a, Residue.res D a = g ∧ ‖emb t a‖ < H/Y*Y := by
    refine ⟨z g,hz g,?_⟩
    rw [div_mul_cancel₀ _ hy.ne']
    exact lt_of_le_of_lt (single_le_sum (f:=fun g => ‖emb t (z g)‖)
      (fun _ _ => norm_nonneg _) (mem_univ g)) (lt_add_of_pos_right _ hpos)
  have h := (abs_sub_le_iff.mp (ho.count ht hy (by positivity) h₁ h₂ _ hrep w)).2
  rw [show Fintype.card (Residue.Ring D) = idx D from Sieve.level_card D] at h
  have hf : C*(2*(H/Y))*Y^4 = C*(2*H)*Y^3 := by field_simp
  rw [hf] at h
  rw [div_mul_eq_mul_div,← sub_div,div_le_iff₀ hD]
  linarith only [h]

end Quartic7.Semi
