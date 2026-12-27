import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup018

-- SPDX-License-Identifier: Apache-2.0

section
-- Slab
open Seven
open Finset
open scoped Classical BigOperators
namespace Sixteen.Three
noncomputable section

def Slab (R : ℝ) (s : Finset I) : Prop := 1 ≤ R ∧ ((s.image Prod.snd).card : ℝ) ≤ R

lemma Slab.mono {R : ℝ} {s t : Finset I} (hs : Slab R s) (ht : t ⊆ s) : Slab R t :=
  ⟨hs.1, (Nat.cast_le.mpr (card_le_card (image_mono _ ht))).trans hs.2⟩

def slice (s : Finset I) (j : ℤ) := (s.filter (fun i => i.2 = j)).image Prod.fst

lemma mem_slice {s : Finset I} {j : ℤ} {i : ℤ × ℤ} :
    i ∈ slice s j ↔ (i,j) ∈ s := by
  constructor
  · intro hi
    obtain ⟨⟨u,y⟩,hu,rfl⟩ := mem_image.mp hi
    obtain ⟨hu,hy⟩ := mem_filter.mp hu
    change y = j at hy
    subst y
    exact hu
  · exact fun hi => mem_image.mpr ⟨(i,j), mem_filter.mpr ⟨hi,rfl⟩,rfl⟩

lemma slice_size (s : Finset I) (j : ℤ) :
    (slice s j).card = (s.filter (fun i => i.2 = j)).card := by
  apply card_image_of_injOn
  intro i hi u hu he
  exact Prod.ext he ((mem_filter.mp hi).2.trans (mem_filter.mp hu).2.symm)

lemma Slab.count {R B : ℝ} {s : Finset I} (hs : Slab R s)
    (hb : 0 ≤ B) (hB : ∀ j, ((slice s j).card : ℝ) ≤ B) :
    (s.card : ℝ) ≤ R * B := by
  have hx : ∑ j ∈ s.image Prod.snd, (slice s j).card = s.card := by
    simp_rw [slice_size]
    rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem
      (fun _ hi => mem_image_of_mem Prod.snd hi)]
  calc
    _ = ∑ j ∈ s.image Prod.snd, ((slice s j).card : ℝ) := by rw [← Nat.cast_sum, hx]
    _ ≤ ∑ _j ∈ s.image Prod.snd, B := sum_le_sum (fun j _ => hB j)
    _ ≤ _ := by rw [sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hs.2 hb

def layerC (R : ℝ) := 2 * (unitLayerC + 1) * R

lemma layerC_pos {R : ℝ} (hR : 1 ≤ R) : 0 < layerC R := by
  have hc := unitLayerC_pos
  have hr := zero_lt_one.trans_le hR
  unfold layerC
  positivity

lemma slab_rect {m : ℕ} (hm : 0 < m) (s : Finset I) {R : ℝ} (hs : Slab R s)
    {a b G H : ℝ} (hG : 1 ≤ G) (hGH : G ≤ H)
    (h₁ : ∀ i ∈ s, uLog₁ m i ∈ Set.Icc a (a + G))
    (h₂ : ∀ i ∈ s, uLog₂ m i ∈ Set.Icc b (b + H)) :
    (s.card : ℝ) ≤ R * (unitLayerC * G * H) := by
  have hC := unitLayerC_pos
  have hp : 0 < G := zero_lt_one.trans_le hG
  have hh := hp.trans_le hGH
  apply hs.count (by positivity)
  intro j
  apply unit_rectangle_card (a := a - j * logGamma) (b := b + j * logGamma)
    hm (slice s j) hG hGH
  · intro i hi
    have h := h₁ (i,j) (mem_slice.mp hi)
    rw [uLog₁_eq, Set.mem_Icc] at h
    dsimp only at h
    exact ⟨by linarith, by linarith⟩
  · intro i hi
    have h := h₂ (i,j) (mem_slice.mp hi)
    rw [uLog₂_eq, Set.mem_Icc] at h
    dsimp only at h
    exact ⟨by linarith, by linarith⟩

theorem unit_layer_card {m : ℕ} (hm : 0 < m) (s : Finset I) {R : ℝ} (hs : Slab R s)
    {b G H : ℝ} (hG : 1 ≤ G) (hGH : G ≤ 3 * H)
    (h₁ : ∀ i ∈ s, uLog₁ m i ∈ Set.Icc b (b + G))
    (hH : ∀ i ∈ s, Box m i H) :
    (s.card : ℝ) ≤ 3 * layerC R * G * H := by
  have h₂ : ∀ i ∈ s, uLog₂ m i ∈ Set.Icc (-2 * H) (-2 * H + 3 * H) := by
    rw [show -2 * H + 3 * H = H by ring]
    exact fun i hi => (hH _ hi).2.2
  refine (slab_rect hm s hs hG hGH h₁ h₂).trans ?_
  have hc := unitLayerC_pos
  have hr := zero_lt_one.trans_le hs.1
  have hp := zero_lt_one.trans_le hG
  have hh : 0 < H := by linarith
  rw [show 3 * layerC R * G * H = R * (2 * (unitLayerC+1) * G * (3*H)) by
    unfold layerC; ring]
  gcongr
  linarith

theorem unit_layer_moment {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]
    {m : ℕ} (hm : 0 < m) (s : Finset I) {R : ℝ} (hs : Slab R s)
    {b G : ℝ} (hG : 1 ≤ G)
    (h₁ : ∀ u ∈ s, uLog₁ m u ∈ Set.Icc b (b + G))
    (x : I → Γ)
    (hinj : ∀ p ⊆ s, ∀ n ⊆ s, (∑ i ∈ p, x i) = ∑ i ∈ n, x i →
      (∑ i ∈ p, Real.exp (uLog₂ m i)) = ∑ i ∈ n, Real.exp (uLog₂ m i))
    (a : I → ℂ) {A : ℝ} (ha : ∀ i ∈ s, ‖a i‖ ≤ A) (k : ℕ) :
    (𝔼 χ : AddChar Γ ℂ, sparseRe s x a χ ^ (2 * k)) ≤
      (48 * (k : ℝ) * (layerC R * G * ((s.card : ℝ) * A ^ 2))) ^ k := by
  refine strip_layer_moment s (uLog₂ m) (B := R * (unitLayerC * G)) ?_ ?_ x hinj a ha k
  · intro d
    let t := stripBin s (uLog₂ m) d
    have ht : t ⊆ s := filter_subset _ _
    have he : ∀ i ∈ t, uLog₂ m i ∈ Set.Icc (d : ℝ) (d + 1) := fun _ hi => strip_bin_mem hi
    have hx := Sixteen.unitLayerC_pos
    have hp := zero_lt_one.trans_le hG
    apply (hs.mono ht).count (by positivity)
    intro j
    let v := (slice t j).image unitTurn
    have hf : ∀ i ∈ slice t j, Sixteen.uLog₁ m i ∈ Set.Icc
        (b - j * logGamma) (b - j * logGamma + G) := by
      intro i hi
      have h := h₁ (i,j) (ht (mem_slice.mp hi))
      rw [uLog₁_eq, Set.mem_Icc] at h
      dsimp only at h
      exact ⟨by linarith, by linarith⟩
    have hg : ∀ i ∈ slice t j, Sixteen.uLog₂ m i ∈ Set.Icc
        ((d:ℝ)+j * logGamma) ((d:ℝ)+j * logGamma+1) := by
      intro i hi
      have h := he (i,j) (mem_slice.mp hi)
      rw [uLog₂_eq, Set.mem_Icc] at h
      dsimp only at h
      exact ⟨by linarith, by linarith⟩
    rw [← card_image_of_injective _ unitTurn_injective]
    rw [← mul_one unitLayerC]
    apply Sixteen.unit_rectangle_card (a := (d:ℝ)+j*logGamma)
      (b := -(b-j*logGamma+G)) hm v le_rfl hG
    · intro i hi
      obtain ⟨i,hi2,rfl⟩ := mem_image.mp hi
      rw [uLog₁_turn]
      exact hg i hi2
    · intro i hi
      obtain ⟨i,hi2,rfl⟩ := mem_image.mp hi
      rw [uLog₂_turn, Sixteen.uLog₃_eq]
      obtain ⟨h,h'⟩ := hf i hi2
      exact ⟨by linarith, by linarith⟩
  · unfold layerC
    linarith only [one_le_mul_of_one_le_of_one_le hs.1 hG]

end
end Sixteen.Three

end

section
-- TripleLayer
/- Adapted from @zhengjieji, Seven, 2 (108bb05fa).
   Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
   Modified for conductor 16, degree eight and four positions. -/
open Seven

-- UnitRatio
section
open scoped BigOperators ComplexConjugate

/- Adapted for conductor 16 from the Goldbach community's conductor 20 proof,
   AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture (commit d6fe13e96, Apache-2.0),
   https://github.com/CGandGameEngineLearner/goldbach-proofs .
   This file also credits the sources used by that proof. -/
namespace Sixteen.Three

noncomputable section

def unitFrequency (m : ℕ) (z : O) (i : I) : O := z * (unitScale m i : O)

/-- For a fixed nonzero exponent displacement the unit ratio is constant. -/
def unitRatioStarts (s : Finset I) (h : I) :=
  s.filter fun i => i + h ∈ s

theorem unit_ratio_frequency (m : ℕ) (z : O) (h i : I) :
    unitFrequency m z (i + h) - unitFrequency m z i =
      unitFrequency m (z * ((unitScale m h : O) - 1)) i := by
  rw [unitFrequency, unitFrequency, unitFrequency, unitScale_mul, Units.val_mul]
  ring

theorem unit_ratio_nonzero {m : ℕ} (hm : 0 < m) {z : O} (hz : z ≠ 0)
    {h : I} (hh : h ≠ 0) : z * ((unitScale m h : O) - 1) ≠ 0 := by
  refine mul_ne_zero hz (sub_ne_zero.mpr fun he => hh ?_)
  apply unitScale_injective hm
  rw [unitScale_zero]
  exact Units.ext he

theorem unit_ratio_subset_mem (m : ℕ) (z : O) (s : Finset I) (h : I)
    (p : Finset I) (hp : p ⊆ unitRatioStarts s h) :
    (∑ i ∈ p, unitFrequency m (z * ((unitScale m h : O) - 1)) i) ∈
        sparseDifferences s (unitFrequency m z) := by
  refine ⟨p.image (fun i => i + h), ?_, p, ?_, ?_⟩
  · intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    exact (Finset.mem_filter.mp (hp hi)).2
  · exact fun i hi => (Finset.mem_filter.mp (hp hi)).1
  · rw [Finset.sum_image (fun _ _ _ _ he => add_right_cancel he),
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => (unit_ratio_frequency m z h i).symm

variable {Γ : Type*} [AddCommGroup Γ]

theorem unit_frequency_subset_lift (q : O →+ Γ) (m : ℕ) {z : O} (hz : z ≠ 0)
    (W : Set O) (hq : Set.InjOn q W) (s : Finset I)
    (hW : ∀ p ⊆ s, (∑ i ∈ p, unitFrequency m z i) ∈ W)
    (p : Finset I) (hp : p ⊆ s) (n : Finset I) (hn : n ⊆ s)
    (he : (∑ i ∈ p, q (unitFrequency m z i)) = ∑ i ∈ n, q (unitFrequency m z i)) :
    (∑ i ∈ p, (unitScale m i : O)) = ∑ i ∈ n, (unitScale m i : O) := by
  rw [← map_sum, ← map_sum] at he
  have h := hq (hW p hp) (hW n hn) he
  unfold unitFrequency at h
  rw [← Finset.mul_sum, ← Finset.mul_sum] at h
  exact mul_left_cancel₀ hz h

def unitAmplitude (q : O →+ Γ) (m : ℕ) (z : O) (a : I → ℂ)
    (χ : AddChar Γ ℂ) (i : I) : ℂ :=
  a i * χ (q (unitFrequency m z i))

def unitRatioSum (q : O →+ Γ) (m : ℕ) (z : O) (a : I → ℂ)
    (s : Finset I) (h : I) (χ : AddChar Γ ℂ) : ℝ :=
  ∑ i ∈ unitRatioStarts s h,
    (unitAmplitude q m z a χ (i + h) * conj (unitAmplitude q m z a χ i)).re

theorem unit_ratio_sum_as_sparse [Fintype Γ] (q : O →+ Γ) (m : ℕ) (z : O)
    (a : I → ℂ) (s : Finset I) (h : I) (χ : AddChar Γ ℂ) :
    unitRatioSum q m z a s h χ =
      sparseRe (unitRatioStarts s h)
        (fun i => q (unitFrequency m (z * ((unitScale m h : O) - 1)) i))
        (fun i => a (i + h) * conj (a i)) χ := by
  unfold unitRatioSum sparseRe
  refine Finset.sum_congr rfl fun i _ => ?_
  apply congrArg Complex.re
  unfold unitAmplitude
  dsimp only
  rw [← unit_ratio_frequency, map_sub, AddChar.map_sub_eq_div, div_eq_mul_inv,
    AddChar.inv_apply_eq_conj, map_mul]
  ac_rfl

theorem unit_ratio_sum_pairs (q : O →+ Γ) (m : ℕ) (z : O) (a : I → ℂ)
    (s : Finset I) (h : I) (χ : AddChar Γ ℂ) :
    unitRatioSum q m z a s h χ =
      ∑ p ∈ (s ×ˢ s).filter (fun p => p.1 - p.2 = h),
        (unitAmplitude q m z a χ p.1 * conj (unitAmplitude q m z a χ p.2)).re := by
  refine Finset.sum_bij (fun i _ => (i + h, i)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    obtain ⟨hi, hih⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hih, hi⟩, add_sub_cancel_left i h⟩
  · intro i _ j _ he
    exact congrArg Prod.snd he
  · rintro ⟨i, j⟩ hij
    obtain ⟨hmem, he⟩ := Finset.mem_filter.mp hij
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hmem
    change i - j = h at he
    have hsum : j + h = i := by rw [← he, add_sub_cancel]
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, by rw [hsum]; exact hi⟩, Prod.ext hsum rfl⟩

end

end Sixteen.Three
end

-- UnitOrthogonality
section
open scoped BigOperators ComplexConjugate
namespace Sixteen.Three
noncomputable section

variable {ι Γ : Type*} [AddCommGroup Γ]

private lemma map_unit_frequency (m : ℕ) (z : O) (p : Multiset I) :
    embedO (p.map (unitFrequency m z)).sum = embedO z *
      (↑(p.map (fun i => Real.exp (uLog₁ m i))).sum : ℂ) := by
  induction p using Multiset.induction_on with
  | empty => simp
  | @cons i p ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, map_add, ih, unitFrequency, map_mul,
      unitScale_embedded₁, Multiset.map_cons, Multiset.sum_cons, Complex.ofReal_add, mul_add]

theorem unit_preserves (q : O →+ Γ) (m : ℕ) {z : O} (hz : z ≠ 0)
    (S : Finset I) (D : ℕ) (hq : Set.InjOn q (shortWindow S (unitFrequency m z) D)) :
    shortPreserves S (fun i => q (unitFrequency m z i)) (fun i => Real.exp (uLog₁ m i)) D := by
  intro p n hp hn hpd hnd he
  have heq : q (p.map (unitFrequency m z)).sum = q (n.map (unitFrequency m z)).sum := by
    rw [map_multiset_sum, map_multiset_sum, Multiset.map_map, Multiset.map_map]
    exact he
  have h := congrArg embedO (hq ⟨p,hp,hpd,rfl⟩ ⟨n,hn,hnd,rfl⟩ heq)
  rw [map_unit_frequency, map_unit_frequency] at h
  have hz' : embedO z ≠ 0 := fun h₀ => hz (embedO_injective (h₀.trans (map_zero _).symm))
  exact Complex.ofReal_injective (mul_left_cancel₀ hz' h)

private lemma exp_leave {a b c w : ℝ} (hb : c ≤ b) (hw : 0 ≤ w)
    (hab : w < a - b) : w * Real.exp c ≤ Real.exp a - Real.exp b := by
  have he : (a - b + 1) * Real.exp b ≤ Real.exp a := by
    apply (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_pos b).le).trans
    rw [← Real.exp_add, sub_add_cancel]
  have h : w * Real.exp c ≤ (a - b) * Real.exp b :=
    mul_le_mul hab.le (Real.exp_le_exp.mpr hb) (Real.exp_pos _).le (hw.trans hab.le)
  linarith

private lemma exp_separated {a b c w : ℝ} (ha : c ≤ a) (hb : c ≤ b)
    (hw : 0 ≤ w) (hab : w < |a - b|) : w * Real.exp c ≤ |Real.exp a - Real.exp b| := by
  rcases lt_abs.mp hab with h | h
  · exact (exp_leave hb hw h).trans (le_abs_self _)
  · rw [abs_sub_comm]
    exact (exp_leave ha hw (by linarith)).trans (le_abs_self _)

theorem unit_layer_away {S s t : Finset I} {m D : ℕ} {x : I → Γ}
    (hpres : shortPreserves S x (fun i => Real.exp (uLog₁ m i)) (D + 2))
    (hs : s ⊆ S) (ht : t ⊆ S) {b G w : ℝ}
    (hh : ∀ i ∈ s, b ≤ uLog₁ m i) (hl : ∀ i ∈ t, uLog₁ m i ≤ b - G)
    (hw : w ≤ 1) (hgap : (D : ℝ) * Real.exp (-G) < w) :
    (∀ i ∈ s, lowFree t x D (x i)) ∧
    (∀ i ∈ s, ∀ j ∈ s, lowFree t x D (x i + x j)) ∧
    (∀ i ∈ s, ∀ j ∈ s, (i,j) ∉ unitNearPairs m s w → lowFree t x D (x i - x j)) := by
  have hw₀ : 0 ≤ w := le_trans (by positivity) hgap.le
  have hx (i) (hi : i ∈ t) :
      0 ≤ Real.exp (uLog₁ m i) ∧ Real.exp (uLog₁ m i) ≤ Real.exp (b - G) :=
    ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr (hl _ hi)⟩
  have h0 : (D : ℝ) * Real.exp (b - G) < w * Real.exp b := by
    rw [sub_eq_neg_add, Real.exp_add, ← mul_assoc]
    exact mul_lt_mul_of_pos_right hgap (Real.exp_pos b)
  have hb (i) (hi : i ∈ s) : (D : ℝ) * Real.exp (b - G) < Real.exp (uLog₁ m i) :=
    h0.trans_le ((mul_le_of_le_one_left (Real.exp_pos b).le hw).trans
      (Real.exp_le_exp.mpr (hh i hi)))
  have hu : 0 ≤ Real.exp (b - G) := (Real.exp_pos _).le
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have hi' : ∀ j ∈ ({i} : Multiset I), j ∈ S := by simpa using hs hi
    simpa only [Multiset.map_singleton, Multiset.sum_singleton, Multiset.map_zero,
      Multiset.sum_zero, sub_zero] using
      lowFree_of_projection (d := D) hpres ht hu hx {i} 0 hi' (by simp)
        (by simp; omega) (by simp) (by simpa [abs_of_pos (Real.exp_pos _)] using hb i hi)
  · intro i hi j hj
    have hi' : ∀ l ∈ (i ::ₘ {j} : Multiset I), l ∈ S := by
      simp [hs hi, hs hj]
    have hbig : (D : ℝ) * Real.exp (b - G) <
        |Real.exp (uLog₁ m i) + Real.exp (uLog₁ m j)| :=
      ((hb i hi).trans (lt_add_of_pos_right _ (Real.exp_pos _))).trans_le (le_abs_self _)
    simpa only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton,
      Multiset.sum_singleton, Multiset.map_zero, Multiset.sum_zero, sub_zero] using
      lowFree_of_projection (d := D) hpres ht hu hx (i ::ₘ {j}) 0 hi' (by simp)
        (by simp; omega) (by simp) (by simpa using hbig)
  · intro i hi j hj hne
    have hdist : w < |uLog₁ m i - uLog₁ m j| := lt_of_not_ge fun h =>
      hne (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi,hj⟩, h⟩)
    have hbig := h0.trans_le (exp_separated (hh i hi) (hh j hj) hw₀ hdist)
    simpa only [Multiset.map_singleton, Multiset.sum_singleton] using
      lowFree_of_projection (d := D) hpres ht hu hx {i} {j}
        (by simpa using hs hi) (by simpa using hs hj)
        (by simp; omega) (by simp; omega) (by simpa using hbig)


end
end Sixteen.Three
end
-- MaskDifference
section
open scoped BigOperators ComplexConjugate
namespace Sixteen.Three
noncomputable section

variable {ι Γ : Type*} [AddCommGroup Γ]
variable [DecidableEq Γ]
variable [Fintype Γ]
lemma mask_unit_move (m : ℕ) (z : O) (a : I) {k : ℕ} (w : MaskWord I k) :
    maskDiff (unitFrequency m z) (maskMove (fun i => i + a) w) =
      maskDiff (unitFrequency m z) w * unitScale m a := by
  simp only [maskDiff, maskMove, Function.comp_apply, unitFrequency, unitScale_mul, Units.val_mul,
    sub_mul, Finset.sum_mul, mul_assoc]

/-- The enlarged box contains all products.  Distinctness after reduction follows
from short sums of length twice the word length on that box. -/
theorem mask_unit_gain (q : O →+ Γ) {m : ℕ} (hm : 0 < m) (z : O)
    {s t U : Finset I} (hs : s ⊆ t) (hU : ∀ a ∈ U, ∀ i ∈ s, i + a ∈ t)
    {k : ℕ} (hq : Set.InjOn q (shortWindow t (unitFrequency m z) (2*k)))
    {d : Γ} (hd : d ≠ 0) :
    (U.card : ℝ) * maskCount s (q ∘ unitFrequency m z) k d ^ 2 ≤
      𝔼 χ : AddChar Γ ℂ, ‖∑ i ∈ t, χ (q (unitFrequency m z i))‖ ^ (2*(2*k)) := by
  let x := unitFrequency m z
  by_cases hw : ∃ w ∈ maskWords s k, maskDiff (q ∘ x) w = d
  case neg =>
    have hzero : maskCount s (q ∘ x) k d = 0 := by
      have hempty : ((maskWords s k).filter fun w => maskDiff (q ∘ x) w = d) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        exact fun w h => hw ⟨w, Finset.mem_filter.mp h⟩
      rw [maskCount, hempty, Finset.card_empty, Nat.cast_zero]
    change (U.card : ℝ) * maskCount s (q ∘ x) k d ^ 2 ≤ _
    rw [hzero, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact Finset.expect_nonneg fun _ _ => by positivity
  obtain ⟨w, hw, he⟩ := hw
  have hn : maskDiff x w ≠ 0 := by
    intro hz
    rw [mask_diff_map, hz, map_zero] at he
    exact hd he.symm
  let δ := fun a : I => maskDiff (q ∘ x) (maskMove (fun i => i + a) w)
  have hinj : Set.InjOn δ U := by
    intro a ha b hb hab
    have h := mask_diff_lift q hq (maskMove_mem (hU a ha) hw) (maskMove_mem (hU b hb) hw) hab
    rw [mask_unit_move, mask_unit_move] at h
    exact unitScale_injective hm (Units.ext (mul_left_cancel₀ hn h))
  have hext {v : MaskWord I k} (hv : v ∈ maskWords s k) : v ∈ maskWords t k := by
    obtain ⟨hp, hn⟩ := mem_maskWords.mp hv
    exact mem_maskWords.mpr ⟨fun i => hs (hp i), fun i => hs (hn i)⟩
  refine mask_count_gain U δ hinj ?_
  intro a ha
  refine mask_count_move (fun i => i + a) (fun _ _ h => add_right_cancel h) (hU a ha) ?_
  intro v hv he'
  have hvw := mask_diff_lift q hq (hext hv) (hext hw) (he'.trans he.symm)
  dsimp only [δ, x]
  rw [mask_diff_map, mask_diff_map, mask_unit_move, mask_unit_move, hvw]

end
end Sixteen.Three
end

-- UnitRatioMoment
section
open scoped BigOperators ComplexConjugate

namespace Sixteen.Three

noncomputable section

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

/-- The same embedded frequency estimate works for any nonzero common factor. -/
theorem unit_common_moment (q : O →+ Γ) {m : ℕ} (hm : 0 < m)
    {z : O} (hz : z ≠ 0) (W : Set O) (hq : Set.InjOn q W) (s : Finset I) {R : ℝ} (hsR : Slab R s)
    (hW : ∀ p ⊆ s, (∑ i ∈ p, unitFrequency m z i) ∈ W)
    {b G : ℝ} (hG : 1 ≤ G) (h₁ : ∀ u ∈ s, uLog₁ m u ∈ Set.Icc b (b + G))
    (a : I → ℂ) {A : ℝ} (ha : ∀ i ∈ s, ‖a i‖ ≤ A) (k : ℕ) :
    (𝔼 χ : AddChar Γ ℂ, sparseRe s (fun i => q (unitFrequency m z i)) a χ ^ (2 * k)) ≤
      (48 * (k : ℝ) * ((layerC R) * G * ((s.card : ℝ) * A ^ 2))) ^ k := by
  refine unit_layer_moment hm s hsR hG h₁ _ ?_ a ha k
  intro p hp n hn he
  have hs := unit_frequency_subset_lift q m hz W hq s hW p hp n hn he
  have h := congrArg (embedO.comp periodRotate) hs
  apply Complex.ofReal_injective
  simpa only [map_sum, unitScale_embedded₂, Complex.ofReal_sum] using h

theorem unit_quotient_moment (q : O →+ Γ) {m : ℕ} (hm : 0 < m)
    {z : O} (hz : z ≠ 0) (s : Finset I) {R : ℝ} (hsR : Slab R s)
    (hq : Set.InjOn q (sparseDifferences s (unitFrequency m z)))
    {b G : ℝ} (hG : 1 ≤ G) (h₁ : ∀ u ∈ s, uLog₁ m u ∈ Set.Icc b (b + G))
    (a : I → ℂ) {A : ℝ} (ha : ∀ i ∈ s, ‖a i‖ ≤ A) (k : ℕ) :
    (𝔼 χ : AddChar Γ ℂ, sparseRe s (fun i => q (unitFrequency m z i)) a χ ^ (2 * k)) ≤
      (48 * (k : ℝ) * ((layerC R) * G * ((s.card : ℝ) * A ^ 2))) ^ k :=
  unit_common_moment q hm hz _ hq s hsR (sparse_subset_sum_mem s _) hG h₁ a ha k

/-- The common direction for a ratio r is z times r minus z. The original
    quotient hypothesis therefore covers all nonidentity ratios at once. -/
theorem unit_ratio_moment (q : O →+ Γ) {m : ℕ} (hm : 0 < m)
    {z : O} (hz : z ≠ 0) (s : Finset I) {R : ℝ} (hsR : Slab R s)
    (hq : Set.InjOn q (sparseDifferences s (unitFrequency m z)))
    {b G : ℝ} (hG : 1 ≤ G) (h₁ : ∀ u ∈ s, uLog₁ m u ∈ Set.Icc b (b + G))
    (a : I → ℂ) {A : ℝ} (ha : ∀ i ∈ s, ‖a i‖ ≤ A)
    {h : I} (hh : h ≠ 0) (k : ℕ) :
    (𝔼 χ : AddChar Γ ℂ, unitRatioSum q m z a s h χ ^ (2 * k)) ≤
      (48 * (k : ℝ) * ((layerC R) * G * ((s.card : ℝ) * (A ^ 2) ^ 2))) ^ k := by
  have ha' (i : I) (hi : i ∈ unitRatioStarts s h) :
      ‖a (i + h) * conj (a i)‖ ≤ A ^ 2 := by
    obtain ⟨hi, hj⟩ := Finset.mem_filter.mp hi
    rw [norm_mul, Complex.norm_conj, sq]
    exact mul_le_mul (ha _ hj) (ha _ hi) (norm_nonneg _) ((norm_nonneg _).trans (ha _ hi))
  have hsub : unitRatioStarts s h ⊆ s := Finset.filter_subset _ _
  simp_rw [unit_ratio_sum_as_sparse]
  refine (unit_common_moment q hm (unit_ratio_nonzero hm hz hh) _ hq _
    (hsR.mono hsub) (unit_ratio_subset_mem m z s h) hG (fun i hi => h₁ i (hsub hi))
    (fun i => a (i + h) * conj (a i)) ha' k).trans ?_
  have hg : 0 < G := zero_lt_one.trans_le hG
  have hc := (layerC_pos hsR.1)
  refine pow_le_pow_left₀ (by positivity) ?_ k
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (by positivity)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) (by positivity)

theorem unit_ratio_zero (q : O →+ Γ) (m : ℕ) (z : O) (a : I → ℂ)
    (s : Finset I) (χ : AddChar Γ ℂ) :
    unitRatioSum q m z a s 0 χ = ∑ i ∈ s, ‖a i‖ ^ 2 := by
  have hstarts : unitRatioStarts s 0 = s := by simp [unitRatioStarts]
  rw [unitRatioSum, hstarts]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_zero, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
    unitAmplitude, norm_mul, AddChar.norm_apply, mul_one]

theorem unit_near_filter (m : ℕ) (s : Finset I) (w : ℝ) :
    (s ×ˢ s).filter (fun p => p.1 - p.2 ∈ unitNearDiffs m s w) = unitNearPairs m s w := by
  ext p
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hp, hd⟩
    obtain ⟨v, hv, he⟩ := Finset.mem_image.mp hd
    have hv' := (Finset.mem_filter.mp hv).2
    change v.1 - v.2 = p.1 - p.2 at he
    rw [← uLog₁_sub, he, uLog₁_sub] at hv'
    exact Finset.mem_filter.mpr ⟨hp, hv'⟩
  · intro hp
    exact ⟨(Finset.mem_filter.mp hp).1, Finset.mem_image_of_mem _ hp⟩

omit [Fintype Γ] in
theorem unit_near_decompose (q : O →+ Γ) (m : ℕ) (z : O) (a : I → ℂ)
    (s : Finset I) (w : ℝ) (χ : AddChar Γ ℂ) :
    (∑ p ∈ unitNearPairs m s w,
      (unitAmplitude q m z a χ p.1 * conj (unitAmplitude q m z a χ p.2)).re) =
      ∑ h ∈ unitNearDiffs m s w, unitRatioSum q m z a s h χ := by
  simp_rw [unit_ratio_sum_pairs]
  rw [Finset.sum_fiberwise_eq_sum_filter (s ×ˢ s) (unitNearDiffs m s w)
    (fun p => p.1 - p.2), unit_near_filter]

theorem unit_near_mixed (q : O →+ Γ) (m : ℕ) (z : O) (a : I → ℂ)
    (s : Finset I) (w : ℝ) (Y : AddChar Γ ℂ → ℝ) :
    (∑ p ∈ unitNearPairs m s w, 𝔼 χ : AddChar Γ ℂ,
      (unitAmplitude q m z a χ p.1 * conj (unitAmplitude q m z a χ p.2)).re * Y χ) =
      ∑ h ∈ unitNearDiffs m s w, 𝔼 χ, unitRatioSum q m z a s h χ * Y χ := by
  rw [← Finset.expect_sum_comm, ← Finset.expect_sum_comm]
  simp_rw [← Finset.sum_mul, unit_near_decompose]

end

end Sixteen.Three
end

-- UnitQuadratic
section
open scoped BigOperators ComplexConjugate

namespace Sixteen.Three

noncomputable section

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

/-- Diagonal and off-diagonal parts of the mixed quadratic term.
    Each nonzero displacement pays one factor F, regardless of the number of pairs. -/
theorem unit_near_le (q : O →+ Γ) (m : ℕ) (z : O) (a : I → ℂ)
    (s : Finset I) (w : ℝ) (k : ℕ) (hk : 0 < k)
    (X : AddChar Γ ℂ → ℝ) (H : ℝ) (hH : 0 < H)
    (hX : (𝔼 χ, X χ ^ (2*k)) ≤ H ^ (2*k)) (F : ℝ) (hF : 0 < F)
    (hY : ∀ h ≠ 0, (𝔼 χ, unitRatioSum q m z a s h χ ^ (2*k)) ≤ F ^ (2*k)) :
    (∑ p ∈ unitNearPairs m s w, 𝔼 χ : AddChar Γ ℂ,
      (unitAmplitude q m z a χ p.1 * conj (unitAmplitude q m z a χ p.2)).re *
        X χ ^ (2*k-2)) ≤
      ((∑ i ∈ s, ‖a i‖ ^ 2) + ((unitNearDiffs m s w).card : ℝ) * F) * H ^ (2*k-2) := by
  let V := ∑ i ∈ s, ‖a i‖ ^ 2
  have hV : 0 ≤ V := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hn : 0 < 2*k := by omega
  have hdiag : (𝔼 χ, X χ ^ (2*k-2)) ≤ H ^ (2*k-2) := by
    simpa using sparse_mixed_product X X hn (even_two_mul k) 0 (2*k-2)
      (by omega) hH hH hX hX
  have hpt (h : I) : (𝔼 χ, unitRatioSum q m z a s h χ * X χ ^ (2*k-2)) ≤
      ((if h = 0 then V else 0) + F) * H ^ (2*k-2) := by
    by_cases he : h = 0
    · subst h
      simp_rw [unit_ratio_zero, ← Finset.mul_expect]
      rw [ite_eq_left True.intro]
      exact (mul_le_mul_of_nonneg_left hdiag hV).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hF.le) (pow_pos hH _).le)
    · rw [ite_eq_right he, zero_add]
      simpa only [pow_one] using sparse_mixed_product (unitRatioSum q m z a s h) X hn
        (even_two_mul k) 1 (2*k-2) (by omega) hF hH (hY h he) hX
  rw [unit_near_mixed q m z a s w (fun χ => X χ ^ (2*k-2))]
  refine (Finset.sum_le_sum fun h _ => hpt h).trans ?_
  rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (add_le_add ?_ le_rfl) (pow_pos hH _).le
  rw [Finset.sum_ite_eq']
  split
  · exact le_rfl
  · exact hV

abbrev unitQ (q : O →+ Γ) (m : ℕ) (z : O) (i : I) : Γ :=
  q (unitFrequency m z i)

/-- The quadratic input to the layer recurrence, with the variance term kept exact. -/
theorem unit_quadratic_le (q : O →+ Γ) {m : ℕ} (hm : 0 < m)
    {z : O} (hz : z ≠ 0) (s t : Finset I) {R : ℝ} (hsR : Slab R s)
    (hq : Set.InjOn q (sparseDifferences s (unitFrequency m z)))
    {b₀ G : ℝ} (hG : 1 ≤ G) (h₁ : ∀ u ∈ s, uLog₁ m u ∈ Set.Icc b₀ (b₀ + G))
    (a : I → ℂ) {A : ℝ} (ha : ∀ i ∈ s, ‖a i‖ ≤ A)
    (b : I → ℂ) (k : ℕ) (hk : 0 < k) (w : ℝ)
    (hadd : ∀ i ∈ s, ∀ j ∈ s,
      lowFree t (unitQ q m z) (2*k-2) (unitQ q m z i + unitQ q m z j))
    (hsub : ∀ i ∈ s, ∀ j ∈ s, (i,j) ∉ unitNearPairs m s w →
      lowFree t (unitQ q m z) (2*k-2) (unitQ q m z i - unitQ q m z j))
    (H : ℝ) (hH : 0 < H)
    (hX : (𝔼 χ : AddChar Γ ℂ, sparseRe t (unitQ q m z) b χ ^ (2*k)) ≤ H ^ (2*k))
    (F : ℝ) (hF : 0 < F)
    (hFbound : 48 * (k : ℝ) * ((layerC R) * G * ((s.card : ℝ) * (A ^ 2) ^ 2)) ≤ F ^ 2) :
    (𝔼 χ : AddChar Γ ℂ, sparseRe s (unitQ q m z) a χ ^ 2 *
        sparseRe t (unitQ q m z) b χ ^ (2*k-2)) ≤
      (1 / 2 * ((∑ i ∈ s, ‖a i‖ ^ 2) + ((unitNearDiffs m s w).card : ℝ) * F)) *
        H ^ (2*k-2) := by
  rw [sparse_quadratic_reduce s t (unitQ q m z) a b _ (unitNearPairs m s w)
    (Finset.filter_subset _ _) hadd hsub, mul_assoc]
  refine mul_le_mul_of_nonneg_left (unit_near_le q m z a s w k hk (sparseRe t (unitQ q m z) b)
    H hH hX F hF ?_) (by norm_num)
  intro h hh
  have hg : 0 < G := zero_lt_one.trans_le hG
  have hc := (layerC_pos hsR.1)
  rw [pow_mul F]
  exact (unit_ratio_moment q hm hz s hsR hq hG h₁ a ha hh k).trans
    (pow_le_pow_left₀ (by positivity) hFbound k)

end

end Sixteen.Three
end
-- UnitMoments
section
open scoped BigOperators
namespace Sixteen.Three
noncomputable section
variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

lemma unitNearDiffs_mono {s t : Finset I} (hst : s ⊆ t) (m : ℕ) (w : ℝ) :
    unitNearDiffs m s w ⊆ unitNearDiffs m t w := by
  apply Finset.image_mono
  intro v hv
  obtain ⟨h,hv⟩ := Finset.mem_filter.mp hv
  obtain ⟨h1,h2⟩ := Finset.mem_product.mp h
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hst h1, hst h2⟩, hv⟩

set_option maxHeartbeats 800000 in
lemma unit_one_color (q : O →+ Γ) {m : ℕ} (hm : 0 < m)
    {z : O} (hz : z ≠ 0) (s : Finset I) {R : ℝ} (hsR : Slab R s)
    (hq : Set.InjOn q (sparseDifferences s (unitFrequency m z)))
    {k : ℕ} (hk : 0 < k) (c N : ℕ)
    (ht : Set.InjOn q (shortWindow s (unitFrequency m z) (2*k+2)))
    {G w b : ℝ} (hG : 1 ≤ G) (hw : w ≤ 1) (hgap : (2*k:ℝ) * Real.exp (-G) < w)
    (hx : ∀ u ∈ s, b ≤ uLog₁ m u)
    (a : I → ℂ) {A : ℝ} (hA : 1 ≤ A) (ha : ∀ u ∈ s, ‖a u‖ ≤ A)
    {D F : ℝ} (hd : 0 < D) (hf : 0 < F) (hsmall : 4*k*F ≤ D)
    (hF : ∀ t ⊆ s, ∀ e : ℝ, (∀ u ∈ t, uLog₁ m u ∈ Set.Icc e (e+G)) →
      48 * (k:ℝ) * ((layerC R) * G * ((t.card : ℝ) * (A^2)^2)) ≤ F^2) :
    (𝔼 ξ, sparseRe (belowBand s (levels (uLog₁ m) b G) c N) (unitQ q m z) a ξ ^ (2*k)) ≤
      bandBudget k N D F (∑ u ∈ s, ‖a u‖^2) ((unitNearDiffs m s w).card * F) ^ k := by
  let l := levels (uLog₁ m) b G
  let T := band s l c
  let P := belowBand s l c
  have hs (j) : T j ⊆ s := Finset.filter_subset _ _
  have hp (j) : P j ⊆ s := Finset.filter_subset _ _
  have hg : 0 < G := zero_lt_one.trans_le hG
  have hu (j) (u) (h : u ∈ T j) :
      uLog₁ m u ∈ Set.Icc (b + j * G) (b + j * G + G) :=
    band_bounds s _ hg hx c j u h
  have hmixed (j : ℕ) (hne : (T j).Nonempty) :=
    unit_layer_away (unit_preserves q m hz s (2*k+2) ht) (hs j) (hp j)
      (fun i hi => (hu j i hi).1) (band_separation s _ hg hx c j hne)
      hw (by simpa using hgap)
  have hq' (j : ℕ) := hq.mono (sparseDifferences_mono (hs j) (unitFrequency m z))
  apply color_moment _ _ _ _ hk c N hd hf (by positivity) hsmall
  · intro j _
    have hc := (layerC_pos hsR.1)
    have ha2 : A^2 ≤ (A^2)^2 := by
      have : 1 ≤ A^2 := one_le_pow₀ hA
      nlinarith
    rw [pow_mul F]
    refine (unit_quotient_moment q hm hz (T j) (hsR.mono (hs j)) (hq' j) hG (hu j) a
      (fun i hi => ha i (hs j hi)) k).trans (pow_le_pow_left₀ (by positivity) ?_ k)
    exact le_trans (by gcongr) (hF _ (hs j) _ (hu j))
  · intro j _
    by_cases hne : (T j).Nonempty
    · exact sparse_linear_vanish (T j) (P j) _ _ _ _
        (fun i hi => ((hmixed j hne).1 i hi).mono (Nat.sub_le _ _))
    change (𝔼 ξ, sparseRe (T j) (unitQ q m z) a ξ * _ ) = 0
    simp [sparseRe, Finset.not_nonempty_iff_eq_empty.mp hne]
  · intro j _ H hH hprev
    by_cases hne : (T j).Nonempty
    · obtain ⟨_,hadd,hsub⟩ := hmixed j hne
      have he := unit_quadratic_le q hm hz (T j) (P j) (hsR.mono (hs j)) (hq' j) hG (hu j) a
        (fun i hi => ha i (hs j hi)) a k hk w
        (fun i hi t ht => (hadd i hi t ht).mono (Nat.sub_le _ _))
        (fun i hi t ht h => (hsub i hi t ht h).mono (Nat.sub_le _ _))
        H hH hprev F hf (hF _ (hs j) _ (hu j))
      apply he.trans
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply le_trans (mul_le_of_le_one_left (by positivity) (by norm_num : (1:ℝ)/2 ≤ 1))
      exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        (Finset.card_le_card (unitNearDiffs_mono (hs j) m w))) hf.le) _
    have hzero : band s (levels (uLog₁ m) b G) c j = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hne
    simp only [hzero, sparseRe, Finset.sum_empty, zero_pow (by decide : 2 ≠ 0),
      zero_mul, Finset.expect_const_zero, zero_add]
    positivity

set_option maxHeartbeats 800000 in
theorem unit_moment (q : O →+ Γ) {m : ℕ} (hm : 0 < m)
    {z : O} (hz : z ≠ 0) (s : Finset I) {R : ℝ} (hsR : Slab R s)
    (hq : Set.InjOn q (sparseDifferences s (unitFrequency m z)))
    {k N : ℕ} (hk : 0 < k) (hn : 0 < N)
    (ht : Set.InjOn q (shortWindow s (unitFrequency m z) (2*k+2)))
    {G w H : ℝ} (hG : 1 ≤ G) (hGH : G ≤ 3 * H) (hnG : 3 * H < N * G)
    (hw : w ≤ 1) (hgap : (2*k:ℝ) * Real.exp (-G) < w)
    (hx : ∀ u ∈ s, Box m u H)
    (a : I → ℂ) {A : ℝ} (hA : 1 ≤ A) (ha : ∀ u ∈ s, ‖a u‖ ≤ A)
    {D F : ℝ} (hd : 0 < D) (hf : 0 < F) (hsmall : 4*k*F ≤ D)
    (hbig : 32 * N * (k:ℝ)^2 * F^3 ≤ D^3)
    (hF : 144 * k * (layerC R)^2 * G^2 * H * A^4 ≤ F^2) :
    (𝔼 ξ, sparseRe s (unitQ q m z) a ξ ^ (2*k)) ≤
      (16 * D^2 + 32 * k * ((∑ u ∈ s, ‖a u‖^2) +
        N * ((unitNearDiffs m s w).card * F)))^k := by
  have hg := zero_lt_one.trans_le hG
  have hC := (layerC_pos hsR.1)
  have hlo (u) (hu : u ∈ s) := (hx u hu).2.1.1
  have hF' (t : Finset I) (hs : t ⊆ s) (e : ℝ)
      (hv : ∀ u ∈ t, uLog₁ m u ∈ Set.Icc e (e+G)) :
      48 * (k:ℝ) * ((layerC R) * G * ((t.card : ℝ) * (A^2)^2)) ≤ F^2 := by
    have hcard := unit_layer_card hm t (hsR.mono hs) hG hGH hv (fun i hi => hx i (hs hi))
    apply le_trans _ hF
    calc
      _ ≤ 48 * (k:ℝ) * ((layerC R) * G * ((3 * (layerC R) * G * H) *
          (A^2)^2)) := by gcongr
      _ = _ := by ring
  have hb (c : ℕ) := unit_one_color q hm hz s hsR hq hk c N ht hG hw hgap
    hlo a hA ha hd hf hsmall hF'
  have hu := levels_limit s (uLog₁ m) (b := -2 * H) hg hn (fun i hi => by
    linarith only [(hx i hi).2.1.2, hnG])
  have he (ξ : AddChar Γ ℂ) :
      sparseRe s (unitQ q m z) a ξ =
        sparseRe (belowBand s (levels (uLog₁ m) (-2*H) G) 0 N) (unitQ q m z) a ξ +
        sparseRe (belowBand s (levels (uLog₁ m) (-2*H) G) 1 N) (unitQ q m z) a ξ :=
    band_sum_colors s _ hu (fun i => (a i * ξ (unitQ q m z i)).re)
  simp_rw [he]
  have hv : 0 ≤ ∑ u ∈ s, ‖a u‖^2 := by positivity
  have hr : 0 ≤ (unitNearDiffs m s w).card * F := by positivity
  have hp := bandBudget_nonneg (k := k) (N := N) hd hf hv hr
  exact (add_two_moments hk hp _ _ (hb 0) (hb 1)).trans
    (pow_le_pow_left₀ (by positivity) (bandBudget_bound hd hbig) k)

end
end Sixteen.Three
end

end

section
-- TripleMom
/- Adapted from @zhengjieji, Seven, 3 (108bb05fa).
   Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
   Modified for conductor 16, degree eight and four positions. -/
open Seven

-- SmallMoment

section
open scoped BigOperators
/- Adapted for conductor 16 from the Goldbach community's conductor 20 proof,
   AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture (commit d6fe13e96, Apache-2.0),
   https://github.com/CGandGameEngineLearner/goldbach-proofs .
   This file also credits the sources used by that proof. -/
namespace Sixteen.Three
noncomputable section

set_option maxRecDepth 4096 in
structure Thin (t C A : ℝ) : Prop extends MomentScale t C A where
  strong : 144 * (2*(unitLayerC+1))^2 * C * A^4 ≤ t

open Filter

theorem thin_eventually (C A : ℝ) :
    ∀ᶠ t : ℝ in atTop, Thin t C A := by
  filter_upwards [moment_scale_eventually C A,
    eventually_ge_atTop (144*(2*(unitLayerC+1))^2*C*A^4)] with t h h'
  exact ⟨h,h'⟩

lemma slab_ratios {R : ℝ} {m : ℕ} {w : ℝ} {s : Finset I} (hs : Slab R s) :
    Slab (R^2) (unitNearDiffs m s w) := by
  refine ⟨one_le_pow₀ hs.1, ?_⟩
  let t := s.image Prod.snd
  have hu : (unitNearDiffs m s w).image Prod.snd ⊆ (t ×ˢ t).image (fun p => p.1-p.2) := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hij).1
    exact Finset.mem_image.mpr ⟨(i.2,j.2),Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ hi,Finset.mem_image_of_mem _ hj⟩,rfl⟩
  apply (Nat.cast_le.mpr ((Finset.card_le_card hu).trans Finset.card_image_le)).trans
  rw [Finset.card_product, Nat.cast_mul, ← sq]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hs.2 2

lemma ratios_rectangle {r : ℚ}
    (hr : |logBeta / logAlpha - (r : ℝ)| < 1 / (r.den : ℝ)^2)
    {m : ℕ} (hm : 0 < m) (s : Finset I) (j : ℤ) {w H : ℝ}
    (hw : 0 ≤ w) (hwH : w ≤ 3 * H)
    (hH : ∀ u ∈ s, Box m u H) :
    ((slice (unitNearDiffs m s w) j).card : ℝ) ≤ unitStripBound m r.den (2 * w) (6 * H) := by
  apply unitStrip_count₁ (a := -w - j * logGamma) (b := -3 * H) hr hm _
    (by positivity) (by linarith)
  · intro i hi
    have he : |uLog₁ m (i,j)| ≤ w := by
      obtain ⟨⟨u,v⟩,huv,he⟩ := Finset.mem_image.mp (mem_slice.mp hi)
      rw [← he, uLog₁_sub]
      exact (Finset.mem_filter.mp huv).2
    rw [uLog₁_eq] at he
    obtain ⟨hu,hv⟩ := abs_le.mp he
    dsimp only at hu hv
    exact ⟨by linarith, by linarith⟩
  · intro i hi
    obtain ⟨⟨u,v⟩,huv,he⟩ := Finset.mem_image.mp (mem_slice.mp hi)
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp (Finset.mem_filter.mp huv).1
    have he' : u.1 - v.1 = i := congrArg Prod.fst he
    rw [← he', Sixteen.uLog₂_sub]
    obtain ⟨h₁,h₂⟩ := (cubicHeight_box (hH _ hu).1).2
    obtain ⟨h₃,h₄⟩ := (cubicHeight_box (hH _ hv).1).2
    exact ⟨by linarith, by linarith⟩

set_option maxRecDepth 4096 in
theorem ratio_slice {r : ℚ} {t : ℝ} (h₀ : 1 ≤ t)
    (hden : Aligned r t)
    (hr : |logBeta / logAlpha - (r : ℝ)| < 1 / (r.den : ℝ)^2)
    {m : ℕ} (hm : 0 < m) (s : Finset I) (j : ℤ) {C : ℝ} (hC : 1 ≤ C)
    (hH : ∀ u ∈ s, Box m u (C * t^100)) :
    ((slice (unitNearDiffs m s (1 / (t^100) ^ 3)) j).card : ℝ) ≤
      3 * unitStripC * (1 + 6 * C) * t^2 := by
  let L := t^100
  have hq : 0 < (r.den : ℝ) := by exact_mod_cast r.pos
  have hq₁ : 1 ≤ (r.den : ℝ) := by exact_mod_cast r.pos
  have hm₁ : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hL : (r.den : ℝ) ≤ L := hden.2.trans (pow_le_pow_right₀ h₀ (by decide))
  have hL₁ := hq₁.trans hL
  have hL₀ := hq.trans_le hL
  have hC₀ : 0 < C := by linarith
  have h₃ : L ≤ L ^ 3 := by simpa using pow_le_pow_right₀ hL₁ (show 1 ≤ 3 by decide)
  have hw : 1 / L ^ 3 ≤ 3 * (C * L) := by
    have hc := mul_le_mul_of_nonneg_right hC hL₀.le
    have hd := (div_le_one (by positivity : 0 < L ^ 3)).mpr (hL₁.trans h₃)
    linarith
  apply le_trans (ratios_rectangle hr hm s j (by positivity) hw hH)
  have ha : 1 + r.den * (2 * (1 / L ^ 3)) / m ≤ (3 : ℝ) := by
    have hb : (r.den : ℝ) * (1 / L ^ 3) ≤ 1 := by
      rw [← mul_div_assoc, mul_one, div_le_one (by positivity)]
      exact hL.trans h₃
    have ht : (r.den : ℝ) * (2 * (1 / L ^ 3)) / m ≤ 2 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have hb : 1 + 6 * (C * L) / (m * r.den) ≤ (1 + 6 * C) * (L / r.den) := by
    have ht : 6 * (C * L) / (m * r.den) ≤ 6 * (C * L) / r.den := by
      apply div_le_div_of_nonneg_left (by positivity) hq
      simpa using mul_le_mul_of_nonneg_right hm₁ hq.le
    have h₁ := (one_le_div hq).mpr hL
    calc
      _ ≤ L / r.den + 6 * (C * L) / r.den := add_le_add h₁ ht
      _ = _ := by ring
  have hratio : L / r.den ≤ t^2 := by
    rw [div_le_iff₀ hq]
    exact le_trans (le_of_eq (show L = t^2*t^98 by rw [← pow_add]))
      (mul_le_mul_of_nonneg_left hden.1 (sq_nonneg _))
  apply le_trans _ (mul_le_mul_of_nonneg_left hratio
    (show 0 ≤ 3 * unitStripC * (1 + 6 * C) by have := unitStripC_pos; positivity))
  rw [unitStripBound, mul_comm 3 unitStripC,
    mul_assoc (unitStripC * 3)]
  have hpos := unitStripC_pos
  exact mul_le_mul (mul_le_mul_of_nonneg_left ha hpos.le) hb
    (by positivity) (by positivity)


def Narrow (t : ℝ) (s : Finset I) : Prop := Slab (Real.sqrt t) s

lemma Narrow.mono {s s' : Finset I} {t : ℝ} (a : Narrow t s) (h : s' ⊆ s) : Narrow t s' :=
  Slab.mono a h

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

set_option maxRecDepth 4096 in
lemma moment_ratio_bound {r : ℚ}
    (hr : |logBeta / logAlpha - (r : ℝ)| < 1 / (r.den : ℝ)^2)
    {t C A : ℝ} (h : Thin t C A) (ht : Aligned r t)
    {m : ℕ} (hm : 0 < m) (s : Finset I) (hs : Narrow t s) (hC : 1 ≤ C)
    (hx : ∀ u ∈ s, Box m u (C*t^100)) :
    ((unitNearDiffs m s (1 / (t^100)^3)).card : ℝ) ≤ t^4 := by
  have ht0 : 0 < t := zero_lt_one.trans_le h.toMomentScale.one
  have hu := slab_ratios (m := m) (w := 1/(t^100)^3) hs
  rw [Real.sq_sqrt ht0.le] at hu
  apply le_trans _ (show t * t^3 ≤ t^4 by exact le_of_eq (by ring))
  apply hu.count (by positivity)
  intro j
  have hb := ratio_slice h.toMomentScale.one ht hr hm s j hC hx
  exact hb.trans ((mul_le_mul_of_nonneg_right h.ratios (sq_nonneg _)).trans (le_of_eq (by ring)))

lemma Thin.layer_bound {t C A : ℝ} (h : Thin t C A) (k : ℕ) :
    144 * k * (layerC (Real.sqrt t))^2 * t^2 * (C * t^100) * A^4 ≤
      (t^52 * Real.sqrt k)^2 := by
  have ht := h.toMomentScale.one
  have ht0 : 0 < t := by linarith
  rw [mul_pow (t^52), Real.sq_sqrt (Nat.cast_nonneg k), layerC, mul_pow,
    Real.sq_sqrt ht0.le]
  calc
    _ = 144*(2*(unitLayerC+1))^2*C*A^4 * (k * t^103) := by ring
    _ ≤ t * (k * t^103) := mul_le_mul_of_nonneg_right h.strong (by positivity)
    _ = _ := by ring
set_option maxRecDepth 4096 in
lemma Thin.error {t C A : ℝ} (h : Thin t C A)
    {k N : ℕ} (hk : (k:ℝ) ≤ t^20) (hn : (N:ℝ) ≤ t^101)
    {J : ℝ} (hj0 : 0 ≤ J) (hj : J ≤ t^4) :
    N * (J * (t^52 * Real.sqrt k)) ≤ (t^100)^2 := by
  have ht := h.toMomentScale.one
  have ht0 : 0 < t := by linarith
  have hk' : Real.sqrt k ≤ t^10 :=
    (Real.sqrt_le_iff.mpr ⟨by positivity, by rw [← pow_mul]; exact hk⟩)
  calc
    _ ≤ t^101 * (t^4 * (t^52 * t^10)) := by gcongr
    _ = t^167 := by ring
    _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ ht (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem unit_small_moment (q : O →+ Γ) {r : ℚ}
    (hr : |logBeta / logAlpha - (r : ℝ)| < 1 / (r.den : ℝ)^2)
    {t C A : ℝ} (h : Thin t C A) (ht : Aligned r t)
    {m : ℕ} (hm : 0 < m) {z : O} (hz : z ≠ 0) (s : Finset I) (hsN : Narrow t s)
    (hC : 1 ≤ C) (hx : ∀ u ∈ s, Box m u (C*t^100))
    (hq : Set.InjOn q (sparseDifferences s (unitFrequency m z)))
    {k : ℕ} (hk : 0 < k) (hkt : (k:ℝ) ≤ t^20)
    (hp : Set.InjOn q (shortWindow s (unitFrequency m z) (2*k+2)))
    (a : I → ℂ) (hA : 1 ≤ A) (ha : ∀ u ∈ s, ‖a u‖ ≤ A) :
    (𝔼 ξ, sparseRe s (unitQ q m z) a ξ ^ (2*k)) ≤
      (48 * k * ((t^100)^2 + ∑ u ∈ s, ‖a u‖^2))^k := by
  let N := ⌊3 * (C*t^100)⌋₊ + 1
  have ht1 := h.toMomentScale.one
  have ht0 : 0 < t := by linarith
  have hc : 0 < C := zero_lt_one.trans_le hC
  have hGH : t ≤ 3 * (C * t^100) := by
    have hv : t ≤ t^100 := by simpa using pow_le_pow_right₀ ht1 (show 1 ≤ 100 by decide)
    have hm' := mul_le_mul_of_nonneg_right hC (pow_nonneg ht0.le 100)
    linarith
  have hN : (N:ℝ) ≤ t^101 := by simpa [N] using h.toMomentScale.layers_bound hC
  have hnG : 3 * (C*t^100) < N * t := by
    have hb : 3 * (C*t^100) < (N:ℝ) := by simpa [N] using Nat.lt_floor_add_one (3 * (C*t^100))
    exact hb.trans_le (le_mul_of_one_le_right (by positivity) ht1)
  have hw : 1 / (t^100)^3 ≤ 1 := (div_le_one (by positivity)).mpr
    (one_le_pow₀ (one_le_pow₀ ht1))
  have he := unit_moment q hm hz s hsN hq hk (show 0 < N from Nat.succ_pos _) hp ht1 hGH
    hnG hw (h.toMomentScale.gap hkt) hx a hA ha (by positivity) (by positivity) (h.toMomentScale.small hkt)
    (h.toMomentScale.big hkt hN) (h.layer_bound k)
  have hvar : 0 ≤ ∑ u ∈ s, ‖a u‖^2 := by positivity
  have hj := moment_ratio_bound hr h ht hm s hsN hC hx
  have herr := h.error hkt hN (Nat.cast_nonneg _) hj
  apply he.trans
  apply pow_le_pow_left₀ (by positivity)
  rw [mul_pow (t^100), Real.sq_sqrt (Nat.cast_nonneg k)]
  linarith only [mul_le_mul_of_nonneg_left herr (Nat.cast_nonneg k),
    mul_nonneg (Nat.cast_nonneg k) hvar]

set_option maxRecDepth 4096 in
theorem unit_complex_moment (q : O →+ Γ) {r : ℚ}
    (hr : |logBeta / logAlpha - (r : ℝ)| < 1 / (r.den : ℝ)^2)
    {t C A : ℝ} (h : Thin t C A) (ht : Aligned r t)
    {m : ℕ} (hm : 0 < m) {z : O} (hz : z ≠ 0) (s : Finset I) (hsN : Narrow t s)
    (hC : 1 ≤ C) (hx : ∀ u ∈ s, Box m u (C*t^100))
    (hq : Set.InjOn q (sparseDifferences s (unitFrequency m z)))
    {k : ℕ} (hk : 0 < k) (hkt : (k:ℝ) ≤ t^20)
    (hp : Set.InjOn q (shortWindow s (unitFrequency m z) (2*k+2)))
    (a : I → ℂ) (hA : 1 ≤ A) (ha : ∀ u ∈ s, ‖a u‖ ≤ A) :
    (𝔼 ξ : AddChar Γ ℂ, ‖∑ i ∈ s, a i * ξ (unitQ q m z i)‖^(2*k)) ≤
      (8 * (48 * k * ((t^100)^2 + ∑ u ∈ s, ‖a u‖^2)))^k := by
  apply complex_moment _ hk (by positivity)
  · simp only [Complex.re_sum]
    exact unit_small_moment q hr h ht hm hz s hsN hC hx hq hk hkt hp a hA ha
  let a' (i : I) := -Complex.I * a i
  have hh (i) : ‖a' i‖ = ‖a i‖ := by simp [a']
  have hi := unit_small_moment q hr h ht hm hz s hsN hC hx hq hk hkt hp a' hA
    (fun u hu => (hh u).trans_le (ha u hu))
  have he (i) (ξ : AddChar Γ ℂ) :
      (a' i * ξ (unitQ q m z i)).re = (a i * ξ (unitQ q m z i)).im := by
    unfold a'
    rw [mul_assoc]
    simp
  simp only [hh, sparseRe, he] at hi
  simpa only [Complex.im_sum] using hi


set_option maxRecDepth 4096 in
theorem unit_small_tail (q : O →+ Γ) {r : ℚ}
    (hr : |logBeta / logAlpha - (r : ℝ)| < 1 / (r.den : ℝ)^2)
    {t C A : ℝ} (h : Thin t C A) (ht : Aligned r t)
    {m : ℕ} (hm : 0 < m) {z : O} (hz : z ≠ 0) (s : Finset I) (hsN : Narrow t s)
    (hC : 1 ≤ C) (hx : ∀ u ∈ s, Box m u (C*t^100))
    (hq : Set.InjOn q (sparseDifferences s (unitFrequency m z)))
    {k : ℕ} (hk : 0 < k) (hkt : (k:ℝ) ≤ t^20)
    (hp : Set.InjOn q (shortWindow s (unitFrequency m z) (2*k+2)))
    (a : I → ℂ) (hA : 1 ≤ A) (ha : ∀ u ∈ s, ‖a u‖ ≤ A)
    {T : ℝ} (hT : 0 < T)
    (hsize : 1536 * k * ((t^100)^2 + ∑ u ∈ s, ‖a u‖^2) ≤ T^2) :
    chance (fun ξ : AddChar Γ ℂ => T ≤ ‖∑ i ∈ s, a i * ξ (unitQ q m z i)‖) ≤
      (1/4 : ℝ)^k :=
  moment_chance (unit_complex_moment q hr h ht hm hz s hsN hC hx hq hk hkt hp a hA ha)
    hT (by positivity) (by linarith only [hsize])

end
end Sixteen.Three
end

-- MaskMoment
section
open scoped BigOperators
namespace Sixteen.Three
noncomputable section

variable {ι Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ] [Fintype Γ]


/-- Unnormalised coefficient bounds on the same enlarged box. -/
theorem mask_unit_coefficients (q : O →+ Γ) {r : ℚ}
    (hr : |logBeta / logAlpha - (r : ℝ)| < 1 / (r.den : ℝ)^2)
    {t C A : ℝ} (h : Thin t C A) (ht : Aligned r t)
    {m : ℕ} (hm : 0 < m) {z : O} (hz : z ≠ 0)
    {s T U : Finset I} (hs : s ⊆ T) (hsN : Narrow t T)
    (hU : ∀ a ∈ U, ∀ i ∈ s, i + a ∈ T)
    (hC : 1 ≤ C) (hx : ∀ u ∈ T, Box m u (C*t^100))
    (hq : Set.InjOn q (sparseDifferences T (unitFrequency m z)))
    {k : ℕ} (hk : 0 < k) (hkt : ((2*k:ℕ):ℝ) ≤ t^20)
    (hp : Set.InjOn q (shortWindow T (unitFrequency m z) (2*(2*k)+2)))
    (hA : 1 ≤ A) :
    let M := (8 * (48 * ((2*k:ℕ):ℝ) * ((t^100)^2 + T.card)))^k
    maskCount s (unitQ q m z) k 0 ≤ M ∧
    ∀ d ≠ 0, Real.sqrt U.card * maskCount s (unitQ q m z) k d ≤ M := by
  let M := (8 * (48 * ((2*k:ℕ):ℝ) * ((t^100)^2 + T.card)))^k
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hbound : (𝔼 χ : AddChar Γ ℂ, ‖∑ i ∈ T, χ (unitQ q m z i)‖ ^ (2*(2*k))) ≤
      M ^ 2 := by
    have he := unit_complex_moment q hr h ht hm hz T hsN hC hx hq (by omega) hkt hp
      (fun _ => 1) hA (fun _ _ => by simpa using hA)
    dsimp only [M]
    rw [← pow_mul, mul_comm k 2]
    simpa using he
  have hshort : Set.InjOn q (shortWindow T (unitFrequency m z) (2*k)) := by
    refine hp.mono ?_
    rintro y ⟨p, hi, hd, he⟩
    exact ⟨p, hi, by omega, he⟩
  refine ⟨(sq_le_sq₀ (mask_count_nonneg _ _ _ _) hM).mp
    ((mask_count_single hs _ k 0).trans hbound), ?_⟩
  intro d hd
  apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (mask_count_nonneg _ _ _ _)) hM).mp
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact (mask_unit_gain q hm z hs hU hshort hd).trans hbound


end
end Sixteen.Three
end

end

section
-- TripleSignal
/- Adapted from @zhengjieji, Seven, 13 (108bb05fa).
   Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
   Modified for conductor 16, degree eight and four positions. -/
open Seven
-- MaskUnit
section
open scoped Classical BigOperators
/- Adapted for conductor 16 from the Goldbach community's conductor 20 proof,
   AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture (commit d6fe13e96, Apache-2.0),
   https://github.com/CGandGameEngineLearner/goldbach-proofs .
   This file also credits the sources used by that proof. -/
namespace Sixteen.Three
noncomputable section

variable {γ P Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]

/- The estimates on a sector use the real cubic height for the two Fourier
moments and the absolute size of all conjugates for the exceptional ideals.
The latter can have a much larger constant in the exponent. -/
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem mask_unit_sector [Fintype P] (F : P → Type*) [∀ p, AddCommGroup (F p)]
    [∀ p, Fintype (F p)] [∀ p, Nontrivial (F p)]
    (π : ∀ p, Γ →+ F p) (q : O →+ Γ) (κ : AddChar Γ ℂ)
    (J : P → Ideal O) (hcop : ∀ p r, p ≠ r → IsCoprime (J p) (J r))
    (hsize : ∀ p, 2 ≤ (J p).absNorm)
    (hπ : ∀ p y, π p (q y) = 0 → y ∈ J p)
    {α : ℚ} (hα : |logBeta / logAlpha - (α : ℝ)| < 1 / (α.den : ℝ)^2)
    {t C A ℓ δ r c v τ W R V : ℝ} (ht : Thin t C A)
    (hL : Aligned α t)
    {M : ℕ} (hM : 0 < M) {z : O} (hz : z ≠ 0)
    {s T U : Finset I} (hs : s ⊆ T) (hTN : Narrow t T)
    (hU : ∀ a ∈ U, ∀ i ∈ s, i + a ∈ T)
    (hC : 1 ≤ C) (hx : ∀ u ∈ T, Box M u (C*t^100))
    (hW : 0 ≤ W) (hb : ∀ σ : K →+* ℂ, ∀ i ∈ s, ‖σ (unitFrequency M z i)‖ ≤ W)
    {H m k n h N : ℕ} (hj : 100*H ≤ m) (hmt : ((2*m:ℕ):ℝ) ≤ t^20)
    (hq : Set.InjOn q (sparseDifferences T (unitFrequency M z)))
    (hp : Set.InjOn q (shortWindow T (unitFrequency M z) (2*(2*m)+2)))
    (g : SectorScale (t^100) ℓ (sieveB F) δ (Real.sqrt U.card) c v τ H s.card h k m n)
    (hN : (4 * (m:ℝ) * W)^8 ≤ 2^N) (hB : 0 < sieveB F)
    (hR : 0 ≤ R) (hw : ∀ p, sieveW F p ≤ R)
    (hd : (N * R + R * sieveB F) / sieveB F ≤ δ)
    (hr : 0 < r) (hδ : δ = r^2) (hd' : δ ≤ 1/2)
    (hrh : 2 * h * r ≤ 1) (hn : h < n)
    (hk : 3 * ((s.card:ℝ)^(2*(100*H)) + (s.card:ℝ)^(2*m) + 1) * r^k ≤ δ)
    (hc : 8 * (48 * ((2*(100*H):ℕ):ℝ) * ((t^100)^2 + T.card)) ≤ c)
    (hv : 8 * (48 * ((2*m:ℕ):ℝ) * ((t^100)^2 + V)) ≤ v)
    (S : Finset γ) (u : γ → I → ℂ)
    (hA : 1 ≤ A) (hu : ∀ d ∈ S, ∀ i ∈ s, ‖u d i‖ ≤ A)
    (hV : ∀ d ∈ S, ∑ i ∈ s, ‖u d i‖^2 ≤ V)
    (hS : S.card ≤ ℓ) (ha : A^200 ≤ ℓ)
    {f : Sector (SieveLabel F) h}
    (hf : ∀ w, (∀ d ∈ S, ‖∑ i ∈ s, u d i *
      maskFrequency (sieveLift F π) κ w (unitQ q M z i)‖ < τ) → f w = 0)
    {b : ℕ} (hb' : 0 < b) (hbH : b ≤ H) :
    sieveB F ^ b * sectorEnergy (sieveAmplitude F) b f ≤ (ℓ^(20*H))⁻¹ * ‖f‖^2 := by
  have hH := g.order
  have hm : 0 < m := by omega
  have hsieve := sieve_arith_coordinates F (Fin h) π q J hcop hsize hπ hW hb
    (j := 100*H) (m := m) (N := N) (by rwa [max_eq_right hj]) hB hR hw hd κ
  have hshort := hp.mono (short_window_mono (Finset.Subset.refl T)
    (show 2*(2*(100*H))+2 ≤ 2*(2*m)+2 by omega))
  obtain ⟨hzero,hoff⟩ := mask_unit_coefficients q hα ht hL hM hz hs hTN hU hC hx hq
    (show 0 < 100*H by omega) ((Nat.cast_le.mpr (Nat.mul_le_mul_left 2 hj)).trans hmt)
    hshort hA
  have hc' := pow_le_pow_left₀ (by positivity) hc (100*H)
  have hcard : ((maskDifferences s (q ∘ unitFrequency M z) (100*H) m).card:ℝ) ≤
      (s.card:ℝ)^(2*(100*H)) + (s.card:ℝ)^(2*m) + 1 := by
    exact_mod_cast maskDifferences_card s (q ∘ unitFrequency M z) (100*H) m
  refine mask_table_small (sieve_amplitude_norm F hB) g hsieve hr hδ hd' hrh hn
    (le_trans (by gcongr) hk) (maskDifferences_low _ _ _ _) (maskDifferences_high _ _ _ _)
    (hzero.trans hc') (fun d hd => (hoff d hd).trans hc') S u hA hu
    (mask_table_size hH g.one S hS ha) ?_ hf hb' hbH
  intro d hds
  have high := unit_complex_moment q hα ht hL hM hz s (hTN.mono hs) hC (fun i hi => hx i (hs hi))
    (hq.mono (sparseDifferences_mono hs _)) (show 0 < 2*m by omega) hmt
    (hp.mono (short_window_mono hs le_rfl)) (u d) hA (hu d hds)
  refine high.trans ?_
  rw [← pow_mul v, mul_comm m 2]
  exact pow_le_pow_left₀ (by positivity) (le_trans (by gcongr; exact hV d hds) hv) _

end
end Sixteen.Three
end
-- TableSignal
section
open scoped Classical BigOperators
open CMGold NumberField Finset
namespace Sixteen.Three
noncomputable section
variable {α : Type} {n : ℕ}

def waveSum (s : Finset I) (m : ℕ) (z : O)
    (u : I → ℂ) (ξ : AddChar (GridGroup n) ℂ) : ℂ :=
  ∑ j ∈ s, u j * ξ (unitQ (gridMap n) m z j)

def tableSignal (s : Finset I) (m : ℕ) (z : O)
    (S : Finset α) (u : α → I → ℂ) (τ : ℝ) (ξ : AddChar (GridGroup n) ℂ) : ℝ :=
  upperValue S (fun d => ‖waveSum s m z (u d) ξ‖ / τ)

variable {s : Finset I} {m : ℕ} {z : O} {S : Finset α}
    {u : α → I → ℂ} {τ : ℝ}

lemma signal_some (ht : 0 < τ) {ξ : AddChar (GridGroup n) ℂ} {b : ℝ} (hb : 0 < b)
    (he : b ≤ tableSignal s m z S u τ ξ) :
    ∃ d ∈ S, b * τ ≤ ‖waveSum s m z (u d) ξ‖ := by
  unfold tableSignal at he
  obtain ⟨d,hd,hd'⟩ := upper_some (hb.trans_le he)
  exact ⟨d,hd,(le_div_iff₀ ht).mp (he.trans_eq hd')⟩

lemma signal_support {ξ : AddChar (GridGroup n) ℂ} (ht : 0 < τ)
    (h : 1 ≤ tableSignal s m z S u τ ξ) :
    ¬ ∀ d ∈ S, ‖waveSum s m z (u d) ξ‖ < τ := by
  intro hh
  obtain ⟨d,hd,he⟩ := signal_some ht zero_lt_one h
  rw [one_mul] at he
  exact he.not_gt (hh _ hd)

lemma signal_chance [Fintype (GridGroup n)] (ht : 0 < τ) {b : ℝ}
    (h : ∀ d ∈ S, chance (fun ξ : AddChar (GridGroup n) ℂ =>
      τ/4 ≤ ‖waveSum s m z (u d) ξ‖) ≤ b) :
    chance (fun ξ : AddChar (GridGroup n) ℂ => 1/4 ≤ tableSignal s m z S u τ ξ) ≤ S.card * b := by
  refine chance_cover _ S (fun d ξ => τ/4 ≤ ‖waveSum s m z (u d) ξ‖) ?_ h
  intro ξ hx
  obtain ⟨d,hd,he⟩ := signal_some ht (by norm_num : (0:ℝ)<1/4) hx
  exact ⟨d,hd,(by linarith : τ/4 ≤ 1/4*τ).trans he⟩

variable [NeZero n] [Fintype (GridGroup n)]

lemma wave_step (u : I → ℂ) (i : Idx K) (ξ : AddChar (GridGroup n) ℂ) :
    ‖waveSum s m z u ξ - waveSum s m z u (ξ+gridStep n i)‖ ≤
      (∑ j ∈ s, ‖u j‖ * (2*Real.pi*ht (unitFrequency m z j))) / n := by
  rw [waveSum,waveSum,← sum_sub_distrib,sum_div]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun j _ => ?_
  rw [AddChar.add_apply,← mul_sub,← mul_one_sub,norm_mul,norm_mul,AddChar.norm_apply,one_mul,
    norm_sub_rev,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (grid_step_small i _) (norm_nonneg _)

lemma signal_step (ht : 0 < τ) {L : ℝ} (hl : 0 ≤ L)
    (hs : ∀ d ∈ S, (∑ j ∈ s, ‖u d j‖ * (2*Real.pi*CMGold.ht (unitFrequency m z j))) ≤ L*τ)
    (i : Idx K) (ξ : AddChar (GridGroup n) ℂ) :
    |tableSignal s m z S u τ ξ - tableSignal s m z S u τ (ξ+gridStep n i)| ≤ L/n := by
  refine upper_lip (div_nonneg hl (Nat.cast_nonneg _)) fun d hd => ?_
  rw [← sub_div,abs_div,abs_of_pos ht,div_le_iff₀ ht]
  apply (abs_norm_sub_norm_le _ _).trans
  apply (wave_step (u d) i ξ).trans
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (hs d hd) (Nat.cast_nonneg _)


omit [NeZero n] in
set_option maxRecDepth 4096 in
theorem signal_tail {a : ℚ} (ha : |logBeta / logAlpha - (a : ℝ)| < 1 / (a.den : ℝ)^2)
    {t C A : ℝ} (h : Thin t C A) (ht : Aligned a t)
    (hm : 0 < m) (hz : z ≠ 0) (hsN : Narrow t s) (hC : 1 ≤ C)
    (hx : ∀ i ∈ s, Box m i (C*t^100))
    (hq : Set.InjOn (gridMap n) (sparseDifferences s (unitFrequency m z)))
    {k : ℕ} (hk : 0 < k) (hkt : (k:ℝ) ≤ t^20)
    (hp : Set.InjOn (gridMap n) (shortWindow s (unitFrequency m z) (2*k+2)))
    (hA : 1 ≤ A) (hu : ∀ d ∈ S, ∀ i ∈ s, ‖u d i‖ ≤ A)
    (hτ : 0 < τ) {V : ℝ} (hV : ∀ d ∈ S, ∑ i ∈ s, ‖u d i‖^2 ≤ V)
    (hsize : 1536 * k * ((t^100)^2 + V) ≤ (τ/4)^2) :
    chance (fun ξ : AddChar (GridGroup n) ℂ => 1/4 ≤ tableSignal s m z S u τ ξ) ≤
      S.card * (1/4:ℝ)^k := by
  refine signal_chance hτ fun d hd => ?_
  exact unit_small_tail (gridMap n) ha h ht hm hz s hsN hC hx hq hk hkt hp (u d) hA (hu d hd)
    (by positivity) (le_trans (by gcongr; exact hV d hd) hsize)


variable {P : Type*} [Fintype P] (F : P → Type*) [∀ p, AddCommGroup (F p)]
    [∀ p, Fintype (F p)] [∀ p, Nontrivial (F p)]
    (π : ∀ p, GridGroup n →+ F p)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
omit [NeZero n] in
theorem signal_sector (J : P → Ideal O) (hcop : ∀ p r, p ≠ r → IsCoprime (J p) (J r))
    (hsize : ∀ p, 2 ≤ (J p).absNorm) (hπ : ∀ p y, π p (gridMap n y) = 0 → y ∈ J p)
    {a : ℚ} (ha : |logBeta / logAlpha - (a : ℝ)| < 1 / (a.den : ℝ)^2)
    {t C A ℓ δ r c v W R V : ℝ} (ht : Thin t C A)
    (hL : Aligned a t)
    (hm : 0 < m) (hz : z ≠ 0)
    {T U : Finset I} (hs : s ⊆ T) (hTN : Narrow t T)
    (hU : ∀ b ∈ U, ∀ i ∈ s, i + b ∈ T)
    (hC : 1 ≤ C) (hx : ∀ j ∈ T, Box m j (C*t^100))
    (hW : 0 ≤ W) (hb : ∀ σ : K →+* ℂ, ∀ i ∈ s, ‖σ (unitFrequency m z i)‖ ≤ W)
    {k M j l H N : ℕ} (hj : 100*k ≤ M) (hmt : ((2*M:ℕ):ℝ) ≤ t^20)
    (hq : Set.InjOn (gridMap n) (sparseDifferences T (unitFrequency m z)))
    (hp : Set.InjOn (gridMap n) (shortWindow T (unitFrequency m z) (2*(2*M)+2)))
    (g : ∀ h ≤ H, SectorScale (t^100) ℓ (sieveB F) δ (Real.sqrt U.card) c v τ k s.card h j M l)
    (hN : (4 * (M:ℝ) * W)^8 ≤ 2^N) (hB : 0 < sieveB F)
    (hR : 0 ≤ R) (hw : ∀ p, sieveW F p ≤ R)
    (hd : (N * R + R * sieveB F) / sieveB F ≤ δ)
    (hr : 0 < r) (hδ : δ = r^2) (hd' : δ ≤ 1/2)
    (hrh : 2 * H * r ≤ 1) (hn : H < l)
    (hk : 3 * ((s.card:ℝ)^(2*(100*k)) + (s.card:ℝ)^(2*M) + 1) * r^j ≤ δ)
    (hc : 8 * (48 * ((2*(100*k):ℕ):ℝ) * ((t^100)^2 + T.card)) ≤ c)
    (hv : 8 * (48 * ((2*M:ℕ):ℝ) * ((t^100)^2 + V)) ≤ v)
    (hA : 1 ≤ A) (hu : ∀ d ∈ S, ∀ i ∈ s, ‖u d i‖ ≤ A)
    (hV : ∀ d ∈ S, ∑ i ∈ s, ‖u d i‖^2 ≤ V)
    (hS : S.card ≤ ℓ) (ha' : A^200 ≤ ℓ) (β : AddChar (GridGroup n) ℂ) :
    SectorEstimate F π (fun x => 1 ≤ tableSignal s m z S u τ x) β H k (ℓ^(10*k))⁻¹ := by
  intro h hh f hf b h1 h2
  have hh' : 2 * h * r ≤ 1 := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh) (by norm_num : (0:ℝ) ≤ 2)) hr.le).trans hrh
  rw [inv_pow, ← pow_mul, show 10*k*2 = 20*k by omega]
  refine mask_unit_sector F π (gridMap n) β J hcop hsize hπ ha ht hL hm hz hs hTN hU hC hx
    hW hb hj hmt hq hp (g h hh) hN hB hR hw hd hr hδ hd' hh' (hh.trans_lt hn)
    hk hc hv S u hA hu hV hS ha' ?_ h1 h2
  intro w hzero
  by_contra he
  exact signal_support (g h hh).positive (hf w he) hzero

end
end Sixteen.Three

end
