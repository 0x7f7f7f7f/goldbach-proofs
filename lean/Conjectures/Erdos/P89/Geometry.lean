import Mathlib

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- Basic -/
section
noncomputable section

open Filter Finset Asymptotics
open scoped Classical

namespace Erdos89

set_option maxHeartbeats 2000000 in
abbrev Plane := EuclideanSpace ℝ (Fin 2)

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

set_option maxHeartbeats 2000000 in
def distanceSet (P : Finset X) : Finset ℝ :=
  P.offDiag.image fun p => dist p.1 p.2

set_option maxHeartbeats 2000000 in
def distinctDistances (P : Finset X) : ℕ :=
  (distanceSet P).card

set_option maxHeartbeats 2000000 in
def minimalDistinctDistances (X : Type*) [MetricSpace X] (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ P : Finset X, P.card = n ∧ distinctDistances P = m}

set_option maxHeartbeats 2000000 in
def ErdosBound : Prop :=
  (fun n : ℕ => (n : ℝ) / (Real.log n).sqrt) =O[atTop]
    (fun n => (minimalDistinctDistances Plane n : ℝ))

set_option maxHeartbeats 2000000 in
def GridBound : Prop :=
  (fun n => (minimalDistinctDistances Plane n : ℝ)) =O[atTop]
    (fun n : ℕ => (n : ℝ) / (Real.log n).sqrt)

set_option maxHeartbeats 2000000 in
def PlanarBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ P : Finset Plane, 2 ≤ P.card →
    c * P.card / Real.sqrt (Real.log P.card) ≤ (distinctDistances P : ℝ)

set_option maxHeartbeats 2000000 in
theorem mem_distanceSet {P : Finset X} {r : ℝ} :
    r ∈ distanceSet P ↔ ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ dist x y = r := by
  constructor
  · intro hr
    obtain ⟨⟨x,y⟩, hp, e⟩ := mem_image.mp hr
    obtain ⟨hx,hy,h⟩ := mem_offDiag.mp hp
    exact ⟨x,hx,y,hy,h,e⟩
  · rintro ⟨x,hx,y,hy,h,rfl⟩
    exact mem_image.mpr ⟨(x,y), mem_offDiag.mpr ⟨hx,hy,h⟩, rfl⟩

set_option maxHeartbeats 2000000 in
theorem distanceSet_pos {P : Finset X} {r : ℝ} (h : r ∈ distanceSet P) : 0 < r := by
  obtain ⟨x,_,y,_,hne,rfl⟩ := mem_distanceSet.mp h
  exact dist_pos.mpr hne

set_option maxHeartbeats 2000000 in
theorem distanceSet_mono {P Q : Finset X} (h : Q ⊆ P) :
    distanceSet Q ⊆ distanceSet P := by
  intro d hd
  obtain ⟨x,hx,y,hy,hne,rfl⟩ := mem_distanceSet.mp hd
  exact mem_distanceSet.mpr ⟨x,h hx,y,h hy,hne,rfl⟩

set_option maxHeartbeats 2000000 in
theorem distinctDistances_mono {P Q : Finset X} (h : Q ⊆ P) :
    distinctDistances Q ≤ distinctDistances P :=
  card_le_card (distanceSet_mono h)

set_option maxHeartbeats 2000000 in
theorem distinctDistances_pos {P : Finset X} (h : 2 ≤ P.card) :
    0 < distinctDistances P := by
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp h
  exact card_pos.mpr ⟨dist x y, mem_distanceSet.mpr ⟨x,hx,y,hy,hxy,rfl⟩⟩

set_option maxHeartbeats 2000000 in
theorem minimal_le (P : Finset X) :
    minimalDistinctDistances X P.card ≤ distinctDistances P :=
  Nat.sInf_le (s := {m : ℕ | ∃ Q : Finset X, Q.card = P.card ∧ distinctDistances Q = m})
    ⟨P,rfl,rfl⟩

set_option maxHeartbeats 2000000 in
theorem exists_minimal (X : Type*) [MetricSpace X] [Infinite X] (n : ℕ) :
    ∃ P : Finset X, P.card = n ∧ distinctDistances P = minimalDistinctDistances X n := by
  obtain ⟨P,hP⟩ := Infinite.exists_subset_card_eq X n
  exact Nat.sInf_mem (s := {m : ℕ | ∃ Q : Finset X, Q.card = n ∧ distinctDistances Q = m})
    ⟨_,P,hP,rfl⟩

set_option maxHeartbeats 2000000 in
theorem distanceSet_image_isometry [DecidableEq Y] {f : X → Y} (hf : Isometry f) (P : Finset X) :
    distanceSet (P.image f) = distanceSet P := by
  ext d
  simp only [mem_distanceSet]
  constructor
  · rintro ⟨a,ha,b,hb,h,e⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    exact ⟨x,hx,y,hy,fun hxy => h (congrArg _ hxy), (hf.dist_eq x y).symm.trans e⟩
  · rintro ⟨x,hx,y,hy,h,rfl⟩
    exact ⟨_,mem_image_of_mem f hx,_,mem_image_of_mem f hy, hf.injective.ne h,hf.dist_eq x y⟩

set_option maxHeartbeats 2000000 in
theorem distinctDistances_isometry [DecidableEq Y] {f : X → Y} (hf : Isometry f) (P : Finset X) :
    distinctDistances (P.image f) = distinctDistances P := by
  rw [distinctDistances, distanceSet_image_isometry hf]
  rfl

set_option maxHeartbeats 2000000 in
abbrev toComplex : Plane ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

set_option maxHeartbeats 2000000 in
def ComplexBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ P : Finset ℂ, 2 ≤ P.card →
    c * P.card / Real.sqrt (Real.log P.card) ≤ (distinctDistances P : ℝ)

set_option maxHeartbeats 2000000 in
theorem planar_iff_complex : PlanarBound ↔ ComplexBound := by
  constructor
  · rintro ⟨c,hc,h⟩
    refine ⟨c,hc,fun P hp => ?_⟩
    have e := card_image_of_injective P toComplex.symm.injective
    have q := h (P.image toComplex.symm) (e.symm ▸ hp)
    rw [e] at q
    exact q.trans_eq (congrArg Nat.cast (distinctDistances_isometry toComplex.symm.isometry P))
  · rintro ⟨c,hc,h⟩
    refine ⟨c,hc,fun P hp => ?_⟩
    have e := card_image_of_injective P toComplex.injective
    have q := h (P.image toComplex) (e.symm ▸ hp)
    rw [e] at q
    exact q.trans_eq (congrArg Nat.cast (distinctDistances_isometry toComplex.isometry P))

end Erdos89
end
end

/- Boxes -/
section
noncomputable section
open Filter Finset Real NumberField
open scoped Classical ComplexConjugate nonZeroDivisors

namespace Erdos89

set_option maxHeartbeats 2000000 in
def L (n : ℕ) : ℝ := Real.log (2 * (n : ℝ))
set_option maxHeartbeats 2000000 in
def W (n : ℕ) : ℝ := Real.log (L n)

set_option maxHeartbeats 2000000 in
def ratio (P : Finset ℂ) : ℝ :=
  (distinctDistances P : ℝ) * Real.sqrt (L P.card) / P.card

structure StableField where
  K : Subfield ℂ
  [nf : NumberField K]
  stable : ∀ z ∈ K, conj z ∈ K

set_option maxHeartbeats 2000000 in
instance (F : StableField) : NumberField F.K := F.nf

set_option maxHeartbeats 2000000 in
def StableField.degree (F : StableField) : ℕ := Module.finrank ℚ F.K

structure Realization (P : Finset ℂ) (F : StableField) where
  u : ℂ
  v : ℂ
  hu : u ≠ 0
  image : ∀ z ∈ P, u * z + v ∈ F.K

set_option maxHeartbeats 2000000 in
def FieldModel (P : Finset ℂ) (d : ℝ) : Prop :=
  ∃ F : StableField, (F.degree : ℝ) ≤ d ∧ Nonempty (Realization P F)

structure BoxData (P : Finset ℂ) (F : StableField) (T : ℝ) extends Realization P F where
  lattice : FractionalIdeal (𝓞 F.K)⁰ F.K
  nonzero : lattice ≠ 0
  R : (F.K →+* ℂ) → ℝ
  pos : ∀ σ, 0 < R σ
  paired : ∀ σ τ, (∀ z, τ z = conj (σ z)) → R σ = R τ
  discr : Real.log |(NumberField.discr F.K : ℝ)| ≤ T
  volume : (∏ σ, R σ) ≤ (P.card : ℝ) * Real.exp T * (FractionalIdeal.absNorm lattice : ℝ)
  bounded : ∀ z (hz : z ∈ P) (σ : F.K →+* ℂ), ‖σ ⟨u*z+v, image z hz⟩‖ ≤ R σ
  clears : ∀ z (hz : z ∈ P), ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ Real.exp T ∧
    (m : F.K) * (⟨u*z+v, image z hz⟩ : F.K) ∈ lattice

set_option maxHeartbeats 2000000 in
def InBox (P : Finset ℂ) (T d : ℝ) : Prop :=
  ∃ F : StableField, (F.degree : ℝ) ≤ d ∧ Nonempty (BoxData P F T)

set_option maxHeartbeats 2000000 in
theorem InBox.fieldModel {P : Finset ℂ} {T d : ℝ} (h : InBox P T d) : FieldModel P d := by
  obtain ⟨F,hF,⟨b⟩⟩ := h
  exact ⟨F,hF,⟨b.toRealization⟩⟩

set_option maxHeartbeats 2000000 in
theorem InBox.mono {P : Finset ℂ} {T T' d d' : ℝ} (h : InBox P T d)
    (ht : T ≤ T') (hd : d ≤ d') : InBox P T' d' := by
  obtain ⟨F,hF,⟨b⟩⟩ := h
  refine ⟨F,hF.trans hd,⟨{ b with discr := b.discr.trans ht, volume := ?_, clears := ?_ }⟩⟩
  · apply b.volume.trans
    have hn : 0 ≤ (FractionalIdeal.absNorm b.lattice : ℝ) := by
      exact_mod_cast FractionalIdeal.absNorm_nonneg b.lattice
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht) (Nat.cast_nonneg _)) hn
  · intro z hz
    obtain ⟨m,hm,hmt,hz'⟩ := b.clears z hz
    exact ⟨m,hm,hmt.trans (Real.exp_le_exp.mpr ht),hz'⟩

set_option maxHeartbeats 2000000 in
def BadSequence (P : ℕ → Finset ℂ) : Prop :=
  Tendsto (fun i => (P i).card) atTop atTop ∧ Tendsto (fun i => ratio (P i)) atTop (nhds 0)

set_option maxHeartbeats 2000000 in
def Degree : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℂ, P.card = n → ratio P ≤ 1 →
    FieldModel P (100 * W n ^ 2)

set_option maxHeartbeats 2000000 in
def FirstBox : Prop :=
  ∀ P : ℕ → Finset ℂ, BadSequence P →
    (∀ᶠ i in atTop, FieldModel (P i) (100 * W (P i).card ^ 2)) →
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ →
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ i in atTop, ∃ Q ⊆ P i,
      c * (P i).card ≤ (Q.card : ℝ) ∧ InBox Q (Real.exp (δ * W (P i).card)) (100 * W (P i).card ^ 2)

set_option maxHeartbeats 2000000 in
def Admissible (P : Finset ℂ) (δ₀ t : ℝ) : Prop :=
  2 ≤ P.card ∧ t ≤ δ₀ * W P.card ∧ InBox P (Real.exp t) (t ^ 3)

set_option maxHeartbeats 2000000 in
def Improvement (δ₀ C : ℝ) : Prop :=
  ∀ᶠ t : ℝ in atTop, ∀ P : Finset ℂ, Admissible P δ₀ t → ratio P ≤ 1/2 →
    ∃ Q ⊆ P, (P.card : ℝ) * (1 - C / t ^ 4) ≤ Q.card ∧
      InBox Q (Real.exp (t / 2)) ((t / 2) ^ 3)

set_option maxHeartbeats 2000000 in
def Terminal (δ₀ : ℝ) : Prop :=
  ∀ᶠ t : ℝ in atTop, ∀ P : Finset ℂ, Admissible P δ₀ t →
    Real.exp (-(Real.exp t) ^ 110) ≤ ratio P

end Erdos89
end
end

/- Comparisons -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89

variable {α β : Type*} [DecidableEq β]

set_option maxHeartbeats 2000000 in
def comparisons (S : Finset α) (f : α → β) : Finset (α × α) :=
  (S ×ˢ S).filter fun z => f z.1 = f z.2

set_option maxHeartbeats 2000000 in
theorem mem_comparisons {S : Finset α} {f : α → β} {z : α × α} :
    z ∈ comparisons S f ↔ z.1 ∈ S ∧ z.2 ∈ S ∧ f z.1 = f z.2 := by
  simp only [comparisons, mem_filter, mem_product, and_assoc]

set_option maxHeartbeats 2000000 in
theorem comparisons_mono {S T : Finset α} (h : S ⊆ T) (f : α → β) :
    comparisons S f ⊆ comparisons T f := by
  intro z hz
  obtain ⟨hx,hy,e⟩ := mem_comparisons.mp hz
  exact mem_comparisons.mpr ⟨h hx,h hy,e⟩

set_option maxHeartbeats 2000000 in
theorem comparisons_fiber (S : Finset α) (f : α → β) (b : β) :
    ((comparisons S f).filter fun z => f z.1 = b) =
      (S.filter (fun x => f x = b)) ×ˢ (S.filter (fun x => f x = b)) := by
  ext z
  simp only [mem_filter,mem_comparisons,mem_product]
  exact ⟨fun ⟨⟨hx,hy,e⟩,h⟩ => ⟨⟨hx,h⟩,hy,e.symm.trans h⟩,
    fun ⟨⟨hx,h⟩,hy,h'⟩ => ⟨⟨hx,hy,h.trans h'.symm⟩,h⟩⟩

set_option maxHeartbeats 2000000 in
theorem comparisons_card {S : Finset α} {f : α → β} {B : Finset β}
    (h : ∀ x ∈ S, f x ∈ B) :
    (comparisons S f).card = ∑ b ∈ B, (S.filter fun x => f x = b).card ^ 2 := by
  rw [card_eq_sum_card_fiberwise (f := fun z => f z.1) (t := B)
    (s := comparisons S f) (fun z hz => h z.1 (mem_comparisons.mp hz).1)]
  exact sum_congr rfl fun b _ => by rw [comparisons_fiber, card_product, sq]

set_option maxHeartbeats 2000000 in
theorem comparisons_cs {S : Finset α} {f : α → β} {B : Finset β}
    (h : ∀ x ∈ S, f x ∈ B) :
    S.card ^ 2 ≤ B.card * (comparisons S f).card := by
  rw [comparisons_card h, card_eq_sum_card_fiberwise (f := f) (s := S) (t := B) h]
  exact sq_sum_le_card_mul_sum_sq

set_option maxHeartbeats 2000000 in
theorem comparisons_sum {S : Finset α} {f : α → β} {B : Finset β}
    (h : ∀ x ∈ S, f x ∈ B) (w : β → ℝ) :
    ∑ z ∈ comparisons S f, w (f z.1) =
      ∑ b ∈ B, ((S.filter fun x => f x = b).card : ℝ) ^ 2 * w b := by
  have hm : ∀ z ∈ comparisons S f, (fun z : α × α => f z.1) z ∈ B :=
    fun z hz => h _ (mem_comparisons.mp hz).1
  rw [← sum_fiberwise_of_maps_to' hm w]
  refine sum_congr rfl fun b _ => ?_
  rw [comparisons_fiber, sum_const, nsmul_eq_mul, card_product,Nat.cast_mul,sq]

set_option maxHeartbeats 2000000 in
def labelWeight (S : Finset α) (f : α → β) (b : β) : ℝ :=
  ((S.card : ℝ) * (S.filter fun x => f x = b).card)⁻¹

set_option maxHeartbeats 2000000 in
def prob (S : Finset α) (f : α → β) (z : α × α) : ℝ :=
  labelWeight S f (f z.1)

set_option maxHeartbeats 2000000 in
theorem prob_nonneg (S : Finset α) (f : α → β) (z : α × α) :
    0 ≤ prob S f z := by
  unfold prob labelWeight
  positivity

set_option maxHeartbeats 2000000 in
theorem prob_swap {S : Finset α} {f : α → β} {z : α × α}
    (h : z ∈ comparisons S f) : prob S f z.swap = prob S f z := by
  simp only [prob, Prod.fst_swap,(mem_comparisons.mp h).2.2]

set_option maxHeartbeats 2000000 in
theorem prob_fst (S : Finset α) (f : α → β) {x : α} (hx : x ∈ S) :
    ∑ z ∈ (comparisons S f).filter (fun z => z.1 = x), prob S f z =
      (S.card : ℝ)⁻¹ := by
  have hpos : (0 : ℝ) < (S.filter fun y => f y = f x).card := by
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩)
  have h : ((comparisons S f).filter fun z => z.1 = x) =
      ({x} : Finset α) ×ˢ (S.filter fun y => f y = f x) := by
    ext z
    simp only [mem_filter,mem_comparisons,mem_product,mem_singleton]
    constructor
    · rintro ⟨⟨_,hy,e⟩,hx'⟩
      exact ⟨hx',hy,e.symm.trans (congrArg f hx')⟩
    · rintro ⟨hx',hy,e⟩
      exact ⟨⟨hx' ▸ hx,hy,(congrArg f hx').trans e.symm⟩,hx'⟩
  rw [h,sum_product,sum_singleton]
  simp only [prob,labelWeight,sum_const,nsmul_eq_mul,mul_inv_rev]
  rw [← mul_assoc, mul_inv_cancel₀ hpos.ne',one_mul]

set_option maxHeartbeats 2000000 in
theorem prob_total {S : Finset α} (hS : S.Nonempty) (f : α → β) :
    ∑ z ∈ comparisons S f, prob S f z = 1 := by
  have h : ∀ z ∈ comparisons S f, z.1 ∈ S := fun _ hz => (mem_comparisons.mp hz).1
  rw [← sum_fiberwise_of_maps_to (g := Prod.fst) h]
  calc
    _ = ∑ _x ∈ S, (S.card : ℝ)⁻¹ := sum_congr rfl fun _ hx => prob_fst S f hx
    _ = 1 := by
      rw [sum_const,nsmul_eq_mul,mul_inv_cancel₀]
      exact_mod_cast (card_pos.mpr hS).ne'

set_option maxHeartbeats 2000000 in
theorem prob_sq_sum (S : Finset α) (f : α → β) :
    ∑ z ∈ comparisons S f, prob S f z ^ 2 = ((S.image f).card : ℝ) / (S.card : ℝ)^2 := by
  have h : ∀ x ∈ S, f x ∈ S.image f := fun _ hx => mem_image_of_mem f hx
  unfold prob
  rw [comparisons_sum h (fun b => labelWeight S f b ^ 2)]
  calc
    _ = ∑ _b ∈ S.image f, ((S.card : ℝ)^2)⁻¹ := by
      refine sum_congr rfl fun b hb => ?_
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
      have hp : (0 : ℝ) < (S.filter fun y => f y = f x).card := by
        exact Nat.cast_pos.mpr (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩)
      unfold labelWeight
      rw [inv_pow, mul_pow,mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (by positivity),one_mul]
    _ = _ := by rw [sum_const,nsmul_eq_mul,div_eq_mul_inv]

set_option maxHeartbeats 2000000 in
theorem prob_event {S : Finset α} {f : α → β} {E : Finset (α × α)}
    (hE : E ⊆ comparisons S f) :
    (∑ z ∈ E, prob S f z) ^ 2 ≤
      (E.card : ℝ) * (((S.image f).card : ℝ) / (S.card : ℝ)^2) := by
  rw [← prob_sq_sum]
  apply le_trans (sq_sum_le_card_mul_sum_sq (s := E) (f := prob S f))
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hE (fun _ _ _ => sq_nonneg _)) (by positivity)

set_option maxHeartbeats 2000000 in
theorem prob_both {S A : Finset α} (h : A ⊆ S) (f : α → β) :
    ((A.card : ℝ) / S.card) ^ 2 ≤ ∑ z ∈ comparisons A f, prob S f z := by
  by_cases he : S.Nonempty
  · have hn : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr he
    let B := S.image f
    let N : ℝ := S.card
    let M : ℝ := A.card
    let s (b : β) : ℝ := (S.filter fun x => f x = b).card
    let a (b : β) : ℝ := (A.filter fun x => f x = b).card
    have hs : ∀ x ∈ S, f x ∈ B := fun _ hx => mem_image_of_mem f hx
    have ha : ∀ x ∈ A, f x ∈ B := fun _ hx => mem_image_of_mem f (h hx)
    have hsumS : ∑ b ∈ B, s b = N := by
      unfold s N
      exact_mod_cast (card_eq_sum_card_fiberwise (s := S) (f := f) (t := B) hs).symm
    have hsumA : ∑ b ∈ B, a b = M := by
      unfold a M
      exact_mod_cast (card_eq_sum_card_fiberwise (s := A) (f := f) (t := B) ha).symm
    have hn' : 0 < N := hn
    unfold prob
    rw [comparisons_sum ha (labelWeight S f)]
    calc
      (M / N)^2 = ∑ b ∈ B, ((2 * M / N^2) * a b - (M^2 / N^3) * s b) := by
        rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hsumS,hsumA]
        field_simp
        ring
      _ ≤ _ := by
        apply sum_le_sum
        intro b hb
        have hp : 0 < s b := by
          obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
          unfold s
          exact Nat.cast_pos.mpr (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩)
        change _ ≤ (a b)^2 * (N * s b)⁻¹
        field_simp
        nlinarith only [sq_nonneg (N * a b - M * s b)]
  · have h0 := not_nonempty_iff_eq_empty.mp he
    subst S
    have ha0 := subset_empty.mp h
    subst A
    simp [comparisons]

section Distances

variable {X : Type*} [MetricSpace X]

set_option maxHeartbeats 2000000 in
def lengthOf (p : X × X) : ℝ := dist p.1 p.2

set_option maxHeartbeats 2000000 in
def energy (P : Finset X) : ℕ := (comparisons P.offDiag lengthOf).card

set_option maxHeartbeats 2000000 in
theorem energy_eq (P : Finset X) :
    energy P = ∑ d ∈ distanceSet P, (P.offDiag.filter fun p => dist p.1 p.2 = d).card ^ 2 :=
  comparisons_card (f := lengthOf) (fun _ hx => mem_image_of_mem _ hx)

set_option maxHeartbeats 2000000 in
theorem energy_inequality (P : Finset X) :
    P.offDiag.card ^ 2 ≤ distinctDistances P * energy P :=
  comparisons_cs (f := lengthOf) (B := distanceSet P) (fun _ hx => mem_image_of_mem _ hx)

set_option maxHeartbeats 2000000 in
theorem segment_prob_sq (P : Finset X) :
    ∑ z ∈ comparisons P.offDiag lengthOf, prob P.offDiag lengthOf z ^ 2 =
      (distinctDistances P : ℝ) / (P.offDiag.card : ℝ) ^ 2 :=
  prob_sq_sum _ _

end Distances
end Erdos89
end
end

/- Motions -/
section
noncomputable section

open Finset
open scoped Classical ComplexConjugate

namespace Erdos89

set_option maxHeartbeats 2000000 in
abbrev Segment := ℂ × ℂ
set_option maxHeartbeats 2000000 in
abbrev Comparison := Segment × Segment

set_option maxHeartbeats 2000000 in
def vec (p : Segment) : ℂ := p.2 - p.1

set_option maxHeartbeats 2000000 in
@[simp] theorem norm_vec (p : Segment) : ‖vec p‖ = lengthOf p :=
  (dist_eq_norm p.2 p.1).symm.trans (dist_comm _ _)

set_option maxHeartbeats 2000000 in
theorem vec_ne_zero {P : Finset ℂ} {p : Segment} (hp : p ∈ P.offDiag) : vec p ≠ 0 :=
  sub_ne_zero.mpr (mem_offDiag.mp hp).2.2.symm

structure Motion where
  u : ℂ
  v : ℂ
  deriving DecidableEq

namespace Motion

set_option maxHeartbeats 2000000 in
def act (g : Motion) (z : ℂ) : ℂ := g.u * z + g.v

set_option maxHeartbeats 2000000 in
def domain (P : Finset ℂ) (g : Motion) : Finset ℂ :=
  P.filter fun z => g.act z ∈ P

set_option maxHeartbeats 2000000 in
def k (P : Finset ℂ) (g : Motion) : ℕ := (domain P g).card

set_option maxHeartbeats 2000000 in
theorem mem_domain {P : Finset ℂ} {g : Motion} {z : ℂ} :
    z ∈ domain P g ↔ z ∈ P ∧ g.act z ∈ P := mem_filter

set_option maxHeartbeats 2000000 in
theorem k_le (P : Finset ℂ) (g : Motion) : k P g ≤ P.card :=
  card_le_card (filter_subset ..)

set_option maxHeartbeats 2000000 in
theorem isometry {g : Motion} (hu : ‖g.u‖ = 1) : Isometry g.act := by
  apply Isometry.of_dist_eq
  intro x y
  change dist (g.u*x + g.v) (g.u*y + g.v) = dist x y
  rw [dist_eq_norm, add_sub_add_right_eq_sub, ← mul_sub, norm_mul, hu, one_mul, dist_eq_norm]

set_option maxHeartbeats 2000000 in
theorem eq_of_agree {g h : Motion} {x y : ℂ} (hxy : x ≠ y)
    (hx : g.act x = h.act x) (hy : g.act y = h.act y) : g = h := by
  have du : g.u = h.u := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hxy)
    rw [mul_sub,mul_sub]
    unfold act at hx hy
    linear_combination hx - hy
  have dv : g.v = h.v := by
    unfold act at hx
    rw [du] at hx
    exact add_left_cancel hx
  cases g
  cases h
  exact Motion.mk.injEq _ _ _ _ |>.mpr ⟨du,dv⟩

set_option maxHeartbeats 2000000 in
def ofPair (z : Comparison) : Motion :=
  ⟨vec z.2 / vec z.1, z.2.1 - (vec z.2 / vec z.1) * z.1.1⟩

set_option maxHeartbeats 2000000 in
theorem first (z : Comparison) : (ofPair z).act z.1.1 = z.2.1 := by
  unfold act ofPair
  simp

set_option maxHeartbeats 2000000 in
theorem second {z : Comparison} (h : vec z.1 ≠ 0) : (ofPair z).act z.1.2 = z.2.2 := by
  have he := div_mul_cancel₀ (vec z.2) h
  change vec z.2 / vec z.1 * z.1.2 + (z.2.1 - vec z.2 / vec z.1 * z.1.1) = _
  unfold vec at he ⊢
  linear_combination he

set_option maxHeartbeats 2000000 in
theorem unit {P : Finset ℂ} {z : Comparison} (h : z ∈ comparisons P.offDiag lengthOf) :
    ‖(ofPair z).u‖ = 1 := by
  obtain ⟨h₁,h₂,e⟩ := mem_comparisons.mp h
  have hp : lengthOf z.1 ≠ 0 := by rw [← norm_vec]; exact norm_ne_zero_iff.mpr (vec_ne_zero h₁)
  change ‖vec z.2 / vec z.1‖ = 1
  rw [norm_div, norm_vec, norm_vec, ← e, div_self hp]

set_option maxHeartbeats 2000000 in
theorem source_matches {P : Finset ℂ} {z : Comparison}
    (h : z ∈ comparisons P.offDiag lengthOf) :
    z.1 ∈ (domain P (ofPair z)).offDiag := by
  obtain ⟨h₁,h₂,_⟩ := mem_comparisons.mp h
  obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp h₁
  obtain ⟨hx',hy',_⟩ := mem_offDiag.mp h₂
  rw [mem_offDiag,mem_domain,mem_domain,first,second (vec_ne_zero h₁)]
  exact ⟨⟨hx,hx'⟩,⟨hy,hy'⟩,hne⟩

set_option maxHeartbeats 2000000 in
theorem k_ge_two {P : Finset ℂ} {z : Comparison} (h : z ∈ comparisons P.offDiag lengthOf) :
    2 ≤ k P (ofPair z) := by
  obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp (source_matches h)
  exact one_lt_card.mpr ⟨_,hx,_,hy,hne⟩

set_option maxHeartbeats 2000000 in
theorem swap_target {z : Comparison} :
    (ofPair (z.1,z.2.swap)).u = -(ofPair z).u := by
  change (z.2.1-z.2.2) / vec z.1 = -((z.2.2-z.2.1) / vec z.1)
  rw [← neg_div,neg_sub]

set_option maxHeartbeats 2000000 in
theorem source_injective {P : Finset ℂ} {E : Finset Comparison}
    (he : E ⊆ comparisons P.offDiag lengthOf) (g : Motion) :
    Set.InjOn Prod.fst (↑(E.filter fun z => ofPair z = g) : Set Comparison) := by
  rintro z hz w hw hzw
  obtain ⟨hz,ez⟩ := mem_filter.mp hz
  obtain ⟨hw,ew⟩ := mem_filter.mp hw
  have hz' := vec_ne_zero (mem_comparisons.mp (he hz)).1
  have hw' := vec_ne_zero (mem_comparisons.mp (he hw)).1
  exact Prod.ext hzw (Prod.ext (by rw [← first z, ← first w,ez,ew,hzw])
    (by rw [← second hz', ← second hw',ez,ew,hzw]))

set_option maxHeartbeats 2000000 in
theorem fiber_le {P : Finset ℂ} {E : Finset Comparison}
    (he : E ⊆ comparisons P.offDiag lengthOf) (g : Motion) (S : Finset Segment)
    (hs : ∀ z ∈ E, z.1 ∈ S) :
    (E.filter fun z => ofPair z = g).card ≤ (S ∩ (domain P g).offDiag).card := by
  apply card_le_card_of_injOn Prod.fst _ (source_injective he g)
  intro z hz
  obtain ⟨hz,e⟩ := mem_filter.mp hz
  exact mem_inter.mpr ⟨hs z hz, e ▸ source_matches (he hz)⟩

set_option maxHeartbeats 2000000 in
theorem first_moment (P : Finset ℂ) (G : Finset Motion) (u : ℂ)
    (hu : ∀ g ∈ G, g.u = u) : ∑ g ∈ G, k P g ≤ P.card ^ 2 := by
  unfold k
  rw [← card_sigma, sq, ← card_product]
  apply card_le_card_of_injOn (fun x : Σ _g : Motion, ℂ => (x.2,x.1.act x.2))
  · intro x hx
    exact mem_product.mpr (mem_domain.mp (mem_sigma.mp hx).2)
  · rintro ⟨g,x⟩ hx ⟨h,y⟩ hy e
    change (x,g.act x) = (y,h.act y) at e
    obtain ⟨rfl,ev⟩ := Prod.mk.inj e
    have eu := (hu g (mem_sigma.mp hx).1).trans (hu h (mem_sigma.mp hy).1).symm
    unfold act at ev
    rw [eu] at ev
    have egh : g = h := by
      cases g
      cases h
      exact (Motion.mk.injEq _ _ _ _).mpr ⟨eu,add_left_cancel ev⟩
    subst h
    rfl

set_option maxHeartbeats 2000000 in
theorem first_moment_list (P : Finset ℂ) (G : Finset Motion) (U : Finset ℂ)
    (hu : ∀ g ∈ G, g.u ∈ U) :
    ∑ g ∈ G, k P g ≤ U.card * P.card ^ 2 := by
  rw [← sum_fiberwise_of_maps_to (g := Motion.u) (t := U) hu]
  calc
    _ ≤ ∑ _u ∈ U, P.card ^ 2 :=
      sum_le_sum fun u _ => first_moment P _ u fun _ hg => (mem_filter.mp hg).2
    _ = _ := by rw [sum_const,smul_eq_mul]

end Motion

end Erdos89
end
end

/- Asymptotics -/
section
noncomputable section

open Filter Finset Asymptotics
open scoped Topology Classical

namespace Erdos89

set_option maxHeartbeats 2000000 in
theorem log_pos {n : ℕ} (hn : 2 ≤ n) : 0 < Real.log (n : ℝ) := by
  apply Real.log_pos
  exact_mod_cast (show 1 < n from hn)

set_option maxHeartbeats 2000000 in
theorem log_le_L {n : ℕ} (hn : 1 ≤ n) : Real.log (n : ℝ) ≤ L n := by
  exact Real.log_le_log (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])

set_option maxHeartbeats 2000000 in
theorem L_pos {n : ℕ} (hn : 1 ≤ n) : 0 < L n := by
  apply Real.log_pos
  have : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

set_option maxHeartbeats 2000000 in
theorem L_mono {n m : ℕ} (hn : 1 ≤ n) (h : n ≤ m) : L n ≤ L m := by
  unfold L
  apply Real.log_le_log (by positivity)
  gcongr

set_option maxHeartbeats 2000000 in
theorem L_le_log {n : ℕ} (hn : 2 ≤ n) : L n ≤ 2 * Real.log (n : ℝ) := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold L
  rw [Real.log_mul (by norm_num) (by positivity), two_mul]
  exact add_le_add_left (Real.log_le_log (by norm_num) h) _

set_option maxHeartbeats 2000000 in
theorem sqrt_L_le {n : ℕ} (hn : 2 ≤ n) :
    Real.sqrt (L n) ≤ 2 * Real.sqrt (Real.log n) := by
  have hp := log_pos hn
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt hp.le]
  linarith [L_le_log hn]

set_option maxHeartbeats 2000000 in
theorem tendsto_L : Tendsto L atTop atTop :=
  Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (show (0 : ℝ) < 2 by norm_num))

set_option maxHeartbeats 2000000 in
theorem tendsto_W : Tendsto W atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_L

set_option maxHeartbeats 2000000 in
theorem ratio_nonneg (P : Finset ℂ) : 0 ≤ ratio P := by
  unfold ratio
  positivity

set_option maxHeartbeats 2000000 in
theorem ratio_le_iff {P : Finset ℂ} (hp : 1 ≤ P.card) (b : ℝ) :
    ratio P ≤ b ↔ (distinctDistances P : ℝ) ≤ b * P.card / Real.sqrt (L P.card) := by
  unfold ratio
  rw [div_le_iff₀ (by positivity), le_div_iff₀ (Real.sqrt_pos.2 (L_pos hp))]

set_option maxHeartbeats 2000000 in
theorem le_ratio_iff {P : Finset ℂ} (hp : 1 ≤ P.card) (b : ℝ) :
    b ≤ ratio P ↔ b * P.card / Real.sqrt (L P.card) ≤ (distinctDistances P : ℝ) := by
  unfold ratio
  rw [le_div_iff₀ (by positivity), div_le_iff₀ (Real.sqrt_pos.2 (L_pos hp))]

set_option maxHeartbeats 2000000 in
theorem ratio_subset {P Q : Finset ℂ} (hs : Q ⊆ P) (hQ : 1 ≤ Q.card) :
    ratio Q * (Q.card : ℝ) ≤ ratio P * P.card := by
  have hc := card_le_card hs
  have hp := hQ.trans hc
  unfold ratio
  rw [div_mul_cancel₀ _ (by positivity), div_mul_cancel₀ _ (by positivity)]
  exact mul_le_mul (by exact_mod_cast distinctDistances_mono hs)
    (Real.sqrt_le_sqrt (L_mono hQ hc)) (Real.sqrt_nonneg _) (by positivity)

set_option maxHeartbeats 2000000 in
theorem ratio_subset_lt {P Q : Finset ℂ} {a b : ℝ} (hs : Q ⊆ P)
    (hQ : 1 ≤ Q.card) (ha : a * P.card ≤ (Q.card : ℝ))
    (hb : 0 ≤ b) (hr : ratio P < a * b) : ratio Q < b := by
  have hp := hQ.trans (card_le_card hs)
  apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg Q.card : (0 : ℝ) ≤ _)
  calc
    _ ≤ _ := ratio_subset hs hQ
    _ < (a*b) * P.card := mul_lt_mul_of_pos_right hr (by positivity)
    _ = b * (a * P.card) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ha hb

set_option maxHeartbeats 2000000 in
theorem uniform_of_eventual {X : Type*} [MetricSpace X] {b : ℝ} (hb : 0 < b)
    (h : ∀ᶠ n : ℕ in atTop, ∀ P : Finset X, P.card = n →
      b * n / Real.sqrt (Real.log n) ≤ (distinctDistances P : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : Finset X, 2 ≤ P.card →
      c * P.card / Real.sqrt (Real.log P.card) ≤ (distinctDistances P : ℝ) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  let a := Real.sqrt (Real.log 2) / ((N : ℝ) + 1)
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨min b a, lt_min hb ha, fun P hp => ?_⟩
  have hs : 0 < Real.sqrt (Real.log P.card) := Real.sqrt_pos.mpr (log_pos hp)
  by_cases he : N ≤ P.card
  · exact le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left b a) (Nat.cast_nonneg P.card)) hs.le)
      (hN _ he P rfl)
  · have hd : (1 : ℝ) ≤ distinctDistances P := by
      exact_mod_cast (show 1 ≤ distinctDistances P from distinctDistances_pos hp)
    apply le_trans _ hd
    rw [div_le_iff₀ hs, one_mul]
    calc
      _ ≤ a * ((N : ℝ) + 1) :=
        mul_le_mul (min_le_right _ _) (by
          have hle : (P.card : ℝ) ≤ N := by exact_mod_cast (Nat.le_of_not_ge he)
          linarith) (by positivity) ha.le
      _ = Real.sqrt (Real.log 2) := div_mul_cancel₀ _ (by positivity)
      _ ≤ _ := Real.sqrt_le_sqrt (Real.log_le_log (by norm_num) (by exact_mod_cast hp))

set_option maxHeartbeats 2000000 in
theorem planar_iff_bigO : PlanarBound ↔ ErdosBound := by
  constructor
  · rintro ⟨c,hc,h⟩
    refine IsBigO.of_bound c⁻¹ ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    obtain ⟨P,hP,hD⟩ := exists_minimal Plane n
    have hpos := log_pos hn
    simp only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (n : ℝ) /
      Real.sqrt (Real.log n) by positivity), Nat.abs_cast]
    rw [le_inv_mul_iff₀ hc, ← mul_div_assoc, ← hD, ← hP]
    exact h P (hP.symm ▸ hn)
  · intro h
    obtain ⟨C,hC,h⟩ := Asymptotics.IsBigO.exists_pos h
    apply uniform_of_eventual (inv_pos.mpr hC)
    filter_upwards [h.bound, eventually_ge_atTop (2 : ℕ)] with n hh hn
    intro P hP
    have hpos := log_pos hn
    simp only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (n : ℝ) /
      Real.sqrt (Real.log n) by positivity), Nat.abs_cast] at hh
    rw [mul_div_assoc, inv_mul_le_iff₀ hC]
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ hC.le
    rw [← hP]
    exact_mod_cast minimal_le P

set_option maxHeartbeats 2000000 in
theorem complex_of_ratio {b : ℝ} (hb : 0 < b)
    (h : ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℂ, P.card = n → b ≤ ratio P) :
    ComplexBound := by
  apply uniform_of_eventual (half_pos hb)
  filter_upwards [h, eventually_ge_atTop (2 : ℕ)] with n hh hn
  intro P hP
  have hc := hh P hP
  subst n
  have hs := Real.sqrt_pos.mpr (log_pos hn)
  rw [div_le_iff₀ hs]
  have h' := (le_div_iff₀ (show 0 < (P.card : ℝ) by positivity)).mp hc
  have hh' := mul_le_mul_of_nonneg_left (sqrt_L_le hn) (Nat.cast_nonneg (distinctDistances P))
  linarith only [h',hh']

set_option maxHeartbeats 2000000 in
theorem counterexamples (h : ¬ComplexBound) : ∃ P : ℕ → Finset ℂ, BadSequence P := by
  have bad (i : ℕ) : ∃ P : Finset ℂ, i ≤ P.card ∧ ratio P < ((i : ℝ) + 1)⁻¹ := by
    by_contra! hi
    apply h
    apply complex_of_ratio (show (0 : ℝ) < ((i : ℝ)+1)⁻¹ by positivity)
    filter_upwards [eventually_ge_atTop i] with n hn
    exact fun P hp => hi P (hp.symm ▸ hn)
  choose P hP hr using bad
  refine ⟨P,tendsto_atTop_mono hP tendsto_id, ?_⟩
  have hu : Tendsto (fun i : ℕ => ((i : ℝ)+1)⁻¹) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun i => ratio_nonneg (P i)) (fun i => (hr i).le)

end Erdos89
end
end
