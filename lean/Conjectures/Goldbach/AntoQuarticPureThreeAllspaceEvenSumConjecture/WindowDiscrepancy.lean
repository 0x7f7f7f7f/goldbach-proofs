import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.WindowBoundary

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture.ShiftedSieve, revision 2e79e8c715 (Apache-2.0).

/-! Uniform discrepancy in a residue class from short representatives. -/

noncomputable section
open Finset Metric
open scoped Classical
namespace Quartic3.Semi

private lemma translate_card {G : Type*} [AddCommGroup G] [Fintype G]
    (π : Quad →+ G) (s u : Finset Quad)
    (ht : ∀ g, ∃ z, π z = g ∧ ∀ x ∈ s, x+z ∈ u) (w : G) :
    Fintype.card G * (s.filter fun x => π x = w).card ≤ u.card ∧
    s.card ≤ Fintype.card G * (u.filter fun x => π x = w).card := by
  have hb (v w : G) :
      (s.filter fun x => π x = v).card ≤ (u.filter fun x => π x = w).card := by
    obtain ⟨z,hz,hs⟩ := ht (w-v)
    refine card_le_card_of_injOn (fun x => x+z) ?_ (add_left_injective z).injOn
    intro x hx
    obtain ⟨hxs,hxv⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hs x hxs, by rw [map_add,hxv,hz,add_sub_cancel]⟩
  constructor
  · have he := card_eq_sum_card_fiberwise (s:=u) (t:=univ) (f:=π) (fun _ _ => mem_univ _)
    rw [he]
    simpa only [sum_const,card_univ,smul_eq_mul] using
      sum_le_sum (s:=univ) (fun v _ => hb w v)
  have he := card_eq_sum_card_fiberwise (s:=s) (t:=univ) (f:=π) (fun _ _ => mem_univ _)
  rw [he]
  simpa only [sum_const,card_univ,smul_eq_mul] using
    sum_le_sum (s:=univ) (fun v _ => hb v w)


private lemma translate_window {t r Y : ℝ} (ht : t^4 = 3) (hY : 0 < Y)
    {U V : Set Space} (hU : Bornology.IsBounded U) (hV : Bornology.IsBounded V)
    (huv : thickening r U ⊆ V) {z : Quad} (hz : ‖emb t z‖ < r*Y)
    (x : Quad) (hx : x ∈ lattice t U Y) : x+z ∈ lattice t V Y := by
  rw [mem_lattice ht hU hY] at hx
  rw [mem_lattice ht hV hY]
  apply huv
  exact mem_thickening_iff.mpr ⟨_,hx,dist_small hY (by rwa [emb_add,add_sub_cancel_left])⟩

theorem Border.discrepancy {t C r Y : ℝ} {W : Set Space} (hw : Border C W)
    (ht : t^4 = 3) (hY : 0 < Y) (hr : 0 < r) (hc : C*(r+r) ≤ 1) (hl : radius ht ≤ r*Y)
    {G : Type*} [AddCommGroup G] [Fintype G] (π : Quad →+ G)
    (hn : ∀ g, ∃ z, π z = g ∧ ‖emb t z‖ < r*Y) (w : G) :
    |(Fintype.card G:ℝ) * (((lattice t W Y).filter (fun x => π x = w)).card:ℝ) -
      vol W * Y^4| ≤ C*(r+r)*Y^4 := by
  let U := thickening r W
  have hb : Bornology.IsBounded U := hw.bd.thickening
  obtain ⟨ho,K,hK,hi⟩ := hw.bounds _ (add_pos hr hr) hc
  have hb' : Bornology.IsBounded K := hw.bd.subset
    ((self_subset_thickening (add_pos hr hr) K).trans hK)
  let V := thickening r K
  have hV : Bornology.IsBounded V := hb'.thickening
  have h₁ : (Fintype.card G:ℝ) * (((lattice t W Y).filter (fun x => π x = w)).card:ℝ) ≤
      (lattice t U Y).card := by
    norm_cast
    refine (translate_card π _ _ ?_ w).1
    intro g
    obtain ⟨z,hz,hz'⟩ := hn g
    exact ⟨z,hz,translate_window ht hY hw.bd hb (Set.Subset.refl _) hz'⟩
  have h₂ : ((lattice t V Y).card:ℝ) ≤
      Fintype.card G * (((lattice t W Y).filter (fun x => π x = w)).card:ℝ) := by
    norm_cast
    refine (translate_card π _ _ ?_ w).2
    intro g
    obtain ⟨z,hz,hz'⟩ := hn g
    exact ⟨z,hz,translate_window ht hY hV hw.bd
      ((thickening_thickening_subset r r K).trans hK) hz'⟩
  have h₃ := (lattice_bounds ht hV hY hl).2 K (Set.Subset.refl _)
  have h₄ := (lattice_bounds ht hb hY hl).1
  have h₅ : vol (thickening r U) ≤ vol W + C*(r+r) :=
    (vol_mono hw.bd.thickening (thickening_thickening_subset r r W)).trans ho
  rw [abs_le]
  constructor
  · linarith only [h₂,h₃,mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ Y^4)]
  linarith only [h₁,h₄,mul_le_mul_of_nonneg_right h₅ (by positivity : 0 ≤ Y^4)]

theorem Border.approximation {t C R Y : ℝ} {W : Set Space} (hw : Border C W)
    (ht : t^4 = 3) (hY : 0 < Y) (hR : radius ht ≤ R) (hc : C*(R+R) ≤ Y)
    {G : Type*} [AddCommGroup G] [Fintype G] (π : Quad →+ G)
    (hn : ∀ g, ∃ z, π z = g ∧ ‖emb t z‖ < R) (w : G) :
    |(Fintype.card G:ℝ) * (((lattice t W Y).filter (fun x => π x = w)).card:ℝ) -
      vol W * Y^4| ≤ C*(R+R)*Y^3 := by
  let r := R/Y
  have hr : 0 < r := div_pos ((radius_pos ht).trans_le hR) hY
  have he : r*Y = R := div_mul_cancel₀ R hY.ne'
  have hs : C*(r+r) ≤ 1 := by
    rw [←mul_le_mul_iff_left₀ hY,one_mul,mul_assoc,add_mul,he]
    exact hc
  have h := hw.discrepancy ht hY hr hs (by rwa [he]) π (by rwa [he]) w
  refine h.trans_eq ?_
  rw [←he]
  ring

theorem class_card {t C : ℝ} (ht : t^4 = 3) (hC : 0 < C) (D : Level) [NeZero D] :
    ∃ A : ℝ, 0 < A ∧ ∀ Y : ℝ, A ≤ Y → ∀ W : Set Space, Border C W → ∀ w : Residue.Ring D,
      |(Supply.idx D:ℝ)*(((lattice t W Y).filter fun x => Residue.res D x = w).card:ℝ) -
        vol W * Y^4| ≤ A*Y^3 := by
  let _ : Finite (Residue.Ring D) := Residue.finite D
  let _ : Fintype (Residue.Ring D) := Fintype.ofFinite _
  choose z hz using Residue.res_onto D
  let R := radius ht + ∑ w, ‖emb t (z w)‖
  have hp := radius_pos ht
  have hR : radius ht ≤ R := le_add_of_nonneg_right (sum_nonneg fun _ _ => norm_nonneg _)
  have hR' := hp.trans_le hR
  have hn (g : Residue.Ring D) : ∃ y, Residue.res D y = g ∧ ‖emb t y‖ < R := by
    refine ⟨z g,hz g,?_⟩
    exact (single_le_sum (f:=fun i => ‖emb t (z i)‖) (fun _ _ => norm_nonneg _)
      (mem_univ g)).trans_lt (lt_add_of_pos_left _ hp)
  have ha : 0 < C*(R+R) := by positivity
  refine ⟨C*(R+R),ha,?_⟩
  intro Y hY W hw w
  have h := hw.approximation ht (ha.trans_le hY) hR hY (Residue.res D) hn w
  rw [← Nat.card_eq_fintype_card,Residue.ring_card] at h
  exact h

end Quartic3.Semi
end
