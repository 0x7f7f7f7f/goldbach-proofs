import Mathlib
import Conjectures.Erdos.P89.Cut

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- SumSupport -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89
open Motion

namespace Cells

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (d : Cells ι κ)
variable {P : Finset ℂ} {C b T : ℝ} {G : Finset Motion} {g : Motion} {c : ι × κ}

set_option maxHeartbeats 2000000 in
def total [Add ι] (p : Segment) : ι := d.X p.1 + d.X p.2
set_option maxHeartbeats 2000000 in
def conv [Add ι] (s : ι) := freq (d.U ×ˢ d.U) d.total s

set_option maxHeartbeats 2000000 in
def allowance (L : ι × κ → Finset ι) (s : ι) : ℝ :=
  ∑ c ∈ d.rows ×ˢ d.cols, if s ∈ L c then d.area c else 0

set_option maxHeartbeats 2000000 in
theorem allowance_le {L : ι × κ → Finset ι} (hl : ∀ c ∈ d.rows ×ˢ d.cols, ((L c).card:ℝ) ≤ b)
    (Z : Finset ι) :
    (∑ s ∈ Z, d.allowance L s) ≤ b * (d.U.card:ℝ)^2 := by
  unfold allowance
  rw [sum_comm,← sum_area,mul_sum]
  apply sum_le_sum
  intro c h
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hc : (Z.filter fun s => s ∈ L c) ⊆ L c := fun _ h => (mem_filter.mp h).2
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card hc)).trans (hl c h))
    (d.area_nonneg c)

set_option maxHeartbeats 2000000 in
theorem volume_le_allowance {L : ι × κ → Finset ι} {s : ι}
    (h : ∀ c ∈ d.edges g, s ∈ L c) : d.volume g ≤ d.allowance L s := by
  unfold allowance
  rw [← sum_filter]
  apply sum_le_sum_of_subset_of_nonneg _ (fun c _ _ => d.area_nonneg c)
  exact fun c hc => mem_filter.mpr ⟨d.edges_sub g hc,h c hc⟩

set_option maxHeartbeats 2000000 in
def kept (P : Finset ℂ) (T : ℝ) (g : Motion) :=
  (d.hits g).filter fun a => d.Regular P T g (d.labels a)

set_option maxHeartbeats 2000000 in
def rowLabel (a : Segment) := d.X a.1

variable {d}

set_option maxHeartbeats 2000000 in
theorem rowLabel_mem {a : Segment} (ha : a ∈ d.kept P T g) : d.rowLabel a ∈ d.rows :=
  mem_image_of_mem _ (mem_product.mp (mem_matchesOf.mp (mem_filter.mp ha).1).1).1

set_option maxHeartbeats 2000000 in
theorem kept_count_le (ht : 1 ≤ T) (hk : 0 < mass P g) (h : d.Valence b g)
    (i : ι) (hi : i ∈ d.rows) :
    freq (d.kept P T g) d.rowLabel i * P.card ≤ b * mass P g * T^3 * d.sizeX i := by
  let A := (d.kept P T g).filter fun a => d.rowLabel a = i
  let B := (d.edges g).filter fun c => c.1 = i
  have hp := d.sizeX_pos hi
  have hh : ∀ x ∈ A, d.labels x ∈ B := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp h₁).1,h₂⟩
  have ht' : 0 < T := by linarith
  change (A.card:ℝ)*_ ≤ _
  rw [← freq_sum hh, sum_mul]
  apply le_trans (b := ∑ _ ∈ B, mass P g * T^3 * d.sizeX i)
  · apply sum_le_sum
    intro c hc
    obtain ⟨he,hi⟩ := mem_filter.mp hc
    by_cases hr : d.Regular P T g c
    · apply le_trans _ (hi ▸ (hr.compare hk ht he).2.2.1 :
        d.count g c * P.card ≤ mass P g * T^3 * d.sizeX i)
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      unfold count pop
      rw [← hits_fiber]
      apply Nat.cast_le.mpr
      apply card_le_card
      intro a ha
      obtain ⟨h₁,h₂⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h₁).1).1,h₂⟩
    · have he' : A.filter (fun a => d.labels a = c) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro a ha
        have hai : a ∈ A := (mem_filter.mp ha).1
        have hkept : a ∈ d.kept P T g := (mem_filter.mp hai).1
        exact hr ((mem_filter.mp ha).2 ▸ (mem_filter.mp hkept).2)
      rw [freq,he',card_empty,Nat.cast_zero,zero_mul]
      positivity
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (h.row _ hi) (by positivity :
    0 ≤ mass P g * T^3 * d.sizeX i)).trans_eq (by ring)

set_option maxHeartbeats 2000000 in
theorem kept_sum_bound [Add ι] (ht : 1 ≤ T) (hb : 1 ≤ b) (hk : 0 < mass P g) (h : d.Valence b g)
    (s : ι) :
    freq (d.kept P T g ×ˢ d.kept P T g)
      (fun p => d.rowLabel p.1 + d.rowLabel p.2) s * (P.card:ℝ)^2 ≤
      (b * mass P g * T^3)^2 * d.conv s := by
  have hp : 0 < T := by linarith
  have hb' : 0 < b := by linarith
  exact freq_pair_bound (fun _ => rowLabel_mem) (fun _ hx => mem_image_of_mem d.X hx)
    (Nat.cast_nonneg _) (by positivity) (kept_count_le ht hk h) (fun p => p.1 + p.2) s

end Cells
end Erdos89
end
end


/- Uncommon -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89
open Motion

namespace Cells

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (d : Cells ι κ)
variable {P : Finset ℂ} {C b T : ℝ} {G : Finset Motion} {g : Motion} {c : ι × κ}

variable [Add ι]

set_option maxHeartbeats 2000000 in
def Popular (P : Finset ℂ) (T : ℝ) (p : Segment) : Prop :=
  P.card * d.sizeX (d.X p.1) ≤ T^12 * d.conv (d.total p)

set_option maxHeartbeats 2000000 in
def Lists (b : ℝ) (S : Finset Comparison) : Prop :=
  ∃ L : ι × κ → Finset ι, (∀ c ∈ d.rows ×ˢ d.cols, ((L c).card:ℝ) ≤ b) ∧
    ∀ z ∈ S, ∀ c ∈ d.edges (ofPair (opposite z)), d.total z.1 ∈ L c

variable {d} {S : Finset Comparison}

set_option maxHeartbeats 2000000 in
theorem Lists.mono {U : Finset Comparison} (h : d.Lists b S) (hu : U ⊆ S) : d.Lists b U := by
  obtain ⟨L,hL,he⟩ := h
  exact ⟨L,hL,fun _ hz => he _ (hu hz)⟩

set_option maxHeartbeats 2000000 in
theorem allowance_conv (ht : 1 ≤ T) (hL : d.Lists b S)
    (hopp : ∀ z ∈ S, d.Good P T (opposite z))
    (hbad : ∀ z ∈ S, ¬d.Popular P T z.1) :
    T^8 * (∑ s ∈ S.image (fun z => d.total z.1), d.conv s) ≤ b * (d.U.card:ℝ)^2 := by
  obtain ⟨L,hl,he⟩ := hL
  rw [mul_sum]
  apply le_trans _ (d.allowance_le hl (S.image (fun z => d.total z.1)))
  apply sum_le_sum
  intro s hs
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hs
  have h₁ : P.card * d.sizeX (d.X z.1.1) ≤ T^4 * d.volume (ofPair (opposite z)) :=
    (hopp z hz).coverage
  have h₂ := d.volume_le_allowance (he _ hz)
  have h₃ := lt_of_not_ge (hbad z hz)
  have ht' : 0 < T := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < T^4 by positivity)
  exact le_trans (by linarith) (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ T^4))

set_option maxHeartbeats 2000000 in
theorem uncommon_one (ht : 1 ≤ T) (hb : 1 ≤ b) (hn : 0 < P.card) (hd : d.U ⊆ P)
    (hs : S ⊆ all d.U) (hk : 0 < mass P g) (hv : d.Valence b g)
    (hg : ∀ z ∈ S, ofPair z = g)
    (hL : d.Lists b S) (hx : ∀ z ∈ S, d.Good P T z)
    (hy : ∀ z ∈ S, d.Good P T (backwards z))
    (hopp : ∀ z ∈ S, d.Good P T (opposite z))
    (hbad : ∀ z ∈ S, ¬d.Popular P T z.1) :
    (S.card:ℝ)*T^2 ≤ b^3 * (mass P g)^2 := by
  let f := fun z : Comparison => d.total z.1
  let A := d.kept P T g
  let B := S.image f
  have hf : ∀ z ∈ S, f z ∈ B := fun _ h => mem_image_of_mem _ h
  have h₁ (s : ι) : freq S f s * (P.card:ℝ)^2 ≤ (b * mass P g * T^3)^2 * d.conv s := by
    apply le_trans _ (kept_sum_bound ht hb hk hv s)
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun z => (left z,right z))
    · intro z hz
      obtain ⟨hz',he⟩ := mem_filter.mp hz
      have hz : z ∈ S := hz'
      have hm := hg z hz
      subst g
      have h' := hy z hz
      unfold Good at h'
      rw [backwards_motion (hs hz)] at h'
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨left_mem (hs hz),hx z hz⟩,
        mem_filter.mpr ⟨right_mem (hs hz),h'⟩⟩,he⟩
    · exact fun _ _ _ _ h => congrArg (fun z => (left z,right z)) h
  have h₂ := sum_le_sum (s:=B) (fun s _ => h₁ s)
  rw [← sum_mul,← mul_sum,freq_sum hf] at h₂
  have h₃ : T^8 * (∑ s ∈ B, d.conv s) ≤ b * (P.card:ℝ)^2 := by
    apply (allowance_conv ht hL hopp hbad).trans
    have hb' : 0 < b := by linarith
    gcongr
  have hn' : (0:ℝ) < P.card := by exact_mod_cast hn
  have hT : 0 < T := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < (P.card:ℝ)^2 by positivity)
  linarith [mul_le_mul_of_nonneg_left h₂ (sq_nonneg T),
    mul_le_mul_of_nonneg_left h₃ (sq_nonneg (b*mass P g))]

end Cells
end Erdos89
end
end


/- Qualified -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89
open Motion

namespace Cells

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (d : Cells ι κ)
variable {P : Finset ℂ} {C b T : ℝ} {G : Finset Motion} {g : Motion} {c : ι × κ}

variable [Add ι]

structure Qualified (P : Finset ℂ) (b T : ℝ) (S : Finset Comparison) : Prop where
  subset : S ⊆ all d.U
  ready : ∀ z ∈ S, d.Ready P b T (ofPair z)
  rev : ∀ z ∈ S, d.Ready P b T (ofPair (opposite z))
  lists : ∀ g, d.Lists b (S.filter fun z => ofPair z = g)

set_option maxHeartbeats 2000000 in
def Frequent (P : Finset ℂ) (T : ℝ) (p : Segment) : Prop :=
  d.sizeX (d.X p.1) ≤ T^8 * d.sizeX (d.X p.2) ∧
  d.sizeX (d.X p.2) ≤ T^8 * d.sizeX (d.X p.1) ∧ d.Popular P T p

variable {d} {S : Finset Comparison}

set_option maxHeartbeats 2000000 in
theorem Qualified.mono {A : Finset Comparison} (h : d.Qualified P b T S)
    (ha : A ⊆ S) : d.Qualified P b T A :=
  ⟨ha.trans h.subset, fun _ hz => h.ready _ (ha hz),fun _ hz => h.rev _ (ha hz),
    fun g => (h.lists g).mono (filter_subset_filter _ ha)⟩

omit [Add ι] in
set_option maxHeartbeats 2000000 in
theorem Good.population (ht : 1 ≤ T) (hd : d.U ⊆ P)
    {z : Comparison} (hz : z ∈ all d.U) (h : d.Good P T z) :
    d.sizeX (d.X z.1.1) ≤ T^4 * d.sizeY (d.Y z.2.1) ∧
    d.sizeY (d.Y z.2.1) ≤ T^4 * d.sizeX (d.X z.1.1) := by
  have hk := k_ge_two (comparisons_mono (offDiag_mono hd) _ hz)
  have hg : 0 < mass P (ofPair z) := Nat.cast_pos.mpr (by omega)
  have he := h.compare hg ht (mem_image_of_mem _ (left_mem hz))
  exact ⟨he.1,he.2.1⟩

set_option maxHeartbeats 2000000 in
theorem frequent_of_regular (ht : 1 ≤ T) (hd : d.U ⊆ P)
    {z : Comparison} (hz : z ∈ all d.U)
    (hy : d.Good P T (backwards z)) (ho : d.Good P T (opposite z))
    (hp : d.Popular P T z.1) : d.Frequent P T z.1 := by
  have h₁ := hy.population ht hd (backwards_mem hz)
  have h₂ := ho.population ht hd (opposite_mem hz)
  simp only [backwards,opposite,Prod.fst_swap] at h₁ h₂
  have ht' : 0 < T := by linarith
  refine ⟨?_,?_,hp⟩
  · exact h₂.1.trans ((mul_le_mul_of_nonneg_left h₁.2 (by positivity : 0 ≤ T^4)).trans_eq (by ring))
  exact h₁.1.trans ((mul_le_mul_of_nonneg_left h₂.2 (by positivity : 0 ≤ T^4)).trans_eq (by ring))

set_option maxHeartbeats 2000000 in
theorem uncommon_all (hC : SparseCount C) (hc : 0 ≤ C) (ht : 1 ≤ T) (hb : 1 ≤ b)
    (hn : 0 < P.card) (hd : d.U ⊆ P)
    (hs : d.Qualified P b T S) (hx : ∀ z ∈ S, d.Good P T z)
    (hy : ∀ z ∈ S, d.Good P T (backwards z))
    (hopp : ∀ z ∈ S, d.Good P T (opposite z))
    (hbad : ∀ z ∈ S, ¬d.Frequent P T z.1) :
    (S.card:ℝ)*T ≤ 16 * b^3 * C * L P.card * P.card^3 := by
  let G := S.image ofPair
  have h := image_scale (hs.subset.trans (comparisons_mono (offDiag_mono hd) _))
  have hb' : 0 < b := by linarith
  have hu : ∀ g ∈ G, ‖g.u‖ = 1 := fun g hg => (h g hg).1
  apply le_trans (b := (S.card:ℝ)*T^2)
  · exact mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)
  apply le_trans (b := b^3 * (∑ g ∈ G, mass P g ^ 2))
  · have hG : Set.MapsTo ofPair (↑S : Set Comparison) (↑G : Set Motion) :=
      fun _ hz => mem_image_of_mem _ hz
    rw [card_eq_sum_card_fiberwise hG,Nat.cast_sum,sum_mul,mul_sum]
    apply sum_le_sum
    intro g hg
    have hk : 0 < mass P g := lt_of_lt_of_le (by norm_num) (h g hg).2
    have hv : d.Valence b g := by
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
      exact (hs.ready z hz).1
    refine uncommon_one ht hb hn hd ((filter_subset _ _).trans hs.subset) hk hv
      (fun _ hz => (mem_filter.mp hz).2) (hs.lists g)
      (fun _ hz => hx _ (mem_filter.mp hz).1) (fun _ hz => hy _ (mem_filter.mp hz).1)
      (fun _ hz => hopp _ (mem_filter.mp hz).1) ?_
    intro z hz hp
    have hz' := (mem_filter.mp hz).1
    exact hbad _ hz' (frequent_of_regular ht hd (hs.subset hz') (hy _ hz') (hopp _ hz') hp)
  exact (mul_le_mul_of_nonneg_left (hC.second hc hu (fun _ hg => (h _ hg).2))
    (by positivity : 0 ≤ b^3)).trans_eq (by ring)

set_option maxHeartbeats 2000000 in
theorem comparison_cost (hC : SparseCount C) (hc : 0 ≤ C) (ht : 1 ≤ T) (hb : 1 ≤ b)
    (hn : 0 < P.card) (hd : d.U ⊆ P)
    (hs : d.Qualified P b T S) (hbad : ∀ z ∈ S, ¬d.Frequent P T z.1) :
    (S.card:ℝ)*T ≤ 304 * b^3 * C * L P.card * P.card^3 := by
  let A := S.filter fun z => ¬d.Good P T z
  let B := S.filter fun z => ¬d.Good P T (backwards z)
  let D := S.filter fun z => ¬d.Good P T (opposite z)
  let E := S.filter fun z => d.Good P T z ∧ d.Good P T (backwards z) ∧ d.Good P T (opposite z)
  have hE := uncommon_all hC hc ht hb hn hd (hs.mono (show E ⊆ S from filter_subset _ _))
    (fun _ hz => (mem_filter.mp hz).2.1) (fun _ hz => (mem_filter.mp hz).2.2.1)
    (fun _ hz => (mem_filter.mp hz).2.2.2) (fun _ hz => hbad _ (mem_filter.mp hz).1)
  let R := 96 * b * C * L P.card * P.card^3
  have hA : (A.card:ℝ)*T ≤ R :=
    rejected hC hc ht hb hn hd ((filter_subset _ _).trans hs.subset)
      (fun _ hz => hs.ready _ (mem_filter.mp hz).1) (fun _ hz => (mem_filter.mp hz).2)
  have hB : (B.card:ℝ)*T ≤ R := by
    rw [← card_image_of_injective B backwards_injective]
    apply rejected hC hc ht hb hn hd
    · intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      exact backwards_mem (hs.subset (mem_filter.mp hw).1)
    · intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      have h := (mem_filter.mp hw).1
      rw [backwards_motion (hs.subset h)]
      exact hs.ready _ h
    · intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp hw).2
  have hD : (D.card:ℝ)*T ≤ R := by
    rw [← card_image_of_injective D opposite_injective]
    apply rejected hC hc ht hb hn hd
    · intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      exact opposite_mem (hs.subset (mem_filter.mp hw).1)
    · intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      exact hs.rev _ (mem_filter.mp hw).1
    · intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp hw).2
  have hcov : S ⊆ (A ∪ B) ∪ (D ∪ E) := by
    intro z hz
    simp only [A,B,D,E,mem_union,mem_filter,hz,true_and]
    tauto
  have hc' := ((card_le_card hcov).trans (card_union_le _ _)).trans
    (Nat.add_le_add (card_union_le A B) (card_union_le D E))
  have ht' : 0 < T := by linarith
  have hl := log_scale_nonneg P.card
  have hh := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hc') ht'.le
  push_cast at hh
  have hq : b ≤ b^3 := by nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ hb (n:=2)) (by linarith : 0 ≤ b)]
  unfold R at hA hB hD
  linarith [mul_le_mul_of_nonneg_right hq (show 0 ≤ C*L P.card*P.card^3 by positivity)]

end Cells
end Erdos89
end
end


/- Retention -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89
open Motion

namespace Cells

variable {ι κ : Type*} [DecidableEq ι] (d : Cells ι κ)
variable {P : Finset ℂ} {C b T : ℝ} {G : Finset Motion} {g : Motion} {c : ι × κ}

variable [Add ι]

set_option maxHeartbeats 2000000 in
def poor (P : Finset ℂ) (T : ℝ) :=
  (d.U ×ˢ d.U).filter fun p => ¬ d.Frequent P T p

set_option maxHeartbeats 2000000 in
def neighbors (P : Finset ℂ) (T : ℝ) (x : ℂ) :=
  d.U.filter fun y => d.Frequent P T (x,y)

set_option maxHeartbeats 2000000 in
def retain (P : Finset ℂ) (T : ℝ) :=
  d.U.filter fun x => 3 * d.U.card ≤ 4 * (d.neighbors P T x).card

set_option maxHeartbeats 2000000 in
theorem retain_sub (P : Finset ℂ) (T : ℝ) : d.retain P T ⊆ d.U := filter_subset _ _

set_option maxHeartbeats 2000000 in
theorem poor_sum (P : Finset ℂ) (T : ℝ) :
    (d.poor P T).card = ∑ x ∈ d.U, (d.U.card - (d.neighbors P T x).card) := by
  have hf : Set.MapsTo (@Prod.fst ℂ ℂ) (↑(d.poor P T) : Set Segment) (↑d.U : Set ℂ) := by
    intro p hp
    have hp' : p ∈ d.poor P T := hp
    exact (mem_product.mp (mem_filter.mp hp').1).1
  rw [card_eq_sum_card_fiberwise hf]
  apply sum_congr rfl
  intro x hx
  have he : (d.poor P T).filter (fun a => a.1 = x) =
      ({x} : Finset ℂ) ×ˢ d.U.filter (fun y => ¬ d.Frequent P T (x,y)) := by
    ext ⟨u,v⟩
    simp only [mem_filter,poor,mem_product,mem_singleton]
    grind
  rw [he,card_product,card_singleton,one_mul]
  unfold neighbors
  have h := card_filter_add_card_filter_not (s:=d.U) (fun y => d.Frequent P T (x,y))
  omega

set_option maxHeartbeats 2000000 in
theorem retention_loss (P : Finset ℂ) (T : ℝ) :
    (d.U \ d.retain P T).card * d.U.card ≤ 4 * (d.poor P T).card := by
  rw [poor_sum,mul_sum,← smul_eq_mul,← sum_const]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show d.U \ d.retain P T ⊆ d.U from sdiff_subset) (fun _ _ _ => Nat.zero_le _))
  apply sum_le_sum
  intro x hx
  obtain ⟨hu,hh⟩ := mem_sdiff.mp hx
  have hn : ¬ 3 * d.U.card ≤ 4 * (d.neighbors P T x).card :=
    fun h => hh (mem_filter.mpr ⟨hu,h⟩)
  omega

set_option maxHeartbeats 2000000 in
theorem retain_fiber (P : Finset ℂ) (T : ℝ) (i : ι)
    (hi : i ∈ (d.retain P T).image d.X) :
    (d.retain P T).filter (fun x => d.X x = i) = d.src i := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  ext y
  constructor
  · intro h
    exact mem_filter.mpr ⟨d.retain_sub P T (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  intro h
  obtain ⟨hy,hxy⟩ := mem_filter.mp h
  have he : d.neighbors P T y = d.neighbors P T x := by
    ext z
    rw [neighbors,neighbors,mem_filter,mem_filter]
    simp only [Frequent,Popular,total,hxy]
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hy,he.symm ▸ (mem_filter.mp hx).2⟩, hxy⟩

set_option maxHeartbeats 2000000 in
theorem retain_sum (P : Finset ℂ) (T : ℝ) :
    ∑ i ∈ (d.retain P T).image d.X, d.sizeX i = ((d.retain P T).card:ℝ) := by
  apply Eq.trans _ (freq_sum (f:=d.X) (fun _ h => mem_image_of_mem _ h))
  apply sum_congr rfl
  intro i hi
  rw [freq,retain_fiber _ _ _ _ hi]
  rfl

variable {d}

set_option maxHeartbeats 2000000 in
theorem common_card {x y : ℂ} (hx : x ∈ d.retain P T) (hy : y ∈ d.retain P T) :
    d.U.card ≤ 2 * (d.neighbors P T x ∩ d.neighbors P T y).card := by
  have hx' := (mem_filter.mp hx).2
  have hy' := (mem_filter.mp hy).2
  have h := card_inter_add_card_union (d.neighbors P T x) (d.neighbors P T y)
  have he : d.neighbors P T x ∪ d.neighbors P T y ⊆ d.U :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have hu := card_le_card he
  omega

set_option maxHeartbeats 2000000 in
theorem retained_ratio {x y : ℂ} (hx : x ∈ d.retain P T) (hy : y ∈ d.retain P T) :
    d.sizeX (d.X x) ≤ T^16 * d.sizeX (d.X y) := by
  have hn := card_pos.mpr (show d.U.Nonempty from ⟨x,d.retain_sub _ _ hx⟩)
  have hc := common_card hx hy
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (d.neighbors P T x ∩ d.neighbors P T y).card by omega)
  obtain ⟨hxw,hyw⟩ := mem_inter.mp hw
  have h₁ := (mem_filter.mp hxw).2.1
  have h₂ := (mem_filter.mp hyw).2.2.1
  exact h₁.trans ((mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ T^8)).trans_eq (by ring))

end Cells
end Erdos89
end
end


/- Broad -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89
open Motion

namespace Cells

variable {ι κ : Type*} [DecidableEq ι] (d : Cells ι κ)
variable [AddCommGroup ι]
open scoped Pointwise
variable {P : Finset ℂ} {C b T : ℝ} {G : Finset Motion} {g : Motion} {c : ι × κ}

set_option maxHeartbeats 2000000 in
def broad (P : Finset ℂ) (T : ℝ) := (d.retain P T).image d.X
set_option maxHeartbeats 2000000 in
def width (P : Finset ℂ) (T : ℝ) := ((d.broad P T).card:ℝ)

set_option maxHeartbeats 2000000 in
def largeSums (P : Finset ℂ) (T : ℝ) :=
  ((d.U ×ˢ d.U).image d.total).filter
    fun s => (P.card:ℝ)^2 ≤ 4*T^28*d.width P T*d.conv s

set_option maxHeartbeats 2000000 in
theorem width_nonneg (P : Finset ℂ) (T : ℝ) : 0 ≤ d.width P T := Nat.cast_nonneg _

variable {d}

set_option maxHeartbeats 2000000 in
theorem retained_upper (hd : d.U ⊆ P) {x : ℂ} (hx : x ∈ d.retain P T) :
    d.width P T * d.sizeX (d.X x) ≤ T^16 * P.card := by
  rw [width,← nsmul_eq_mul,← sum_const]
  apply le_trans (b := T^16 * ((d.retain P T).card:ℝ))
  · rw [← retain_sum,mul_sum]
    apply sum_le_sum
    intro i hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    exact retained_ratio hx hy
  exact mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_card ((d.retain_sub _ _).trans hd))) (by positivity)

set_option maxHeartbeats 2000000 in
theorem retained_lower (hn : P.card ≤ 4*(d.retain P T).card)
    {x : ℂ} (hx : x ∈ d.retain P T) :
    (P.card:ℝ) ≤ 4*T^16*d.width P T * d.sizeX (d.X x) := by
  have he : ((d.retain P T).card:ℝ) ≤ d.width P T * (T^16 * d.sizeX (d.X x)) := by
    rw [width,← nsmul_eq_mul,← sum_const,← retain_sum]
    apply sum_le_sum
    intro i hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    exact retained_ratio hy hx
  have h' : (P.card:ℝ) ≤ 4*((d.retain P T).card:ℝ) := by exact_mod_cast hn
  linarith

set_option maxHeartbeats 2000000 in
theorem largeSums_card (hd : d.U ⊆ P) (hn : 0 < P.card) :
    ((d.largeSums P T).card:ℝ) ≤ 4*T^28*d.width P T := by
  have hw := d.width_nonneg P T
  have h₁ : (∑ s ∈ d.largeSums P T, d.conv s) ≤ (P.card:ℝ)^2 := by
    have hh : (∑ s ∈ (d.U ×ˢ d.U).image d.total, d.conv s) = (d.U.card:ℝ)^2 := by
      unfold conv
      rw [freq_sum (fun _ h => mem_image_of_mem _ h),card_product,Nat.cast_mul,sq]
    apply le_trans (b := (d.U.card:ℝ)^2)
    · rw [← hh]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => freq_nonneg ..)
    gcongr
  apply le_of_mul_le_mul_right _ (show 0 < (P.card:ℝ)^2 by positivity)
  rw [← nsmul_eq_mul,← sum_const]
  apply le_trans _ (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 4*T^28*d.width P T))
  rw [mul_sum]
  exact sum_le_sum fun _ h => (mem_filter.mp h).2

set_option maxHeartbeats 2000000 in
theorem largeSums_mem (hn : P.card ≤ 4*(d.retain P T).card)
    {x y : ℂ} (hx : x ∈ d.retain P T) (hy : y ∈ d.neighbors P T x) :
    d.X x + d.X y ∈ d.largeSums P T := by
  have hp : (P.card:ℝ)*d.sizeX (d.X x) ≤ T^12*d.conv (d.X x+d.X y) :=
    (mem_filter.mp hy).2.2.2
  have hw := d.width_nonneg P T
  refine mem_filter.mpr ⟨mem_image.mpr ⟨(x,y),mem_product.mpr
    ⟨d.retain_sub _ _ hx,(mem_filter.mp hy).1⟩,rfl⟩,?_⟩
  have h₁ := mul_le_mul_of_nonneg_left (retained_lower hn hx) (Nat.cast_nonneg P.card)
  have h₂ := mul_le_mul_of_nonneg_left hp (show 0 ≤ 4*T^16*d.width P T by positivity)
  linarith

end Cells
end Erdos89
end
end


/- SmallDoubling -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89
open Motion

namespace Cells

variable {ι κ : Type*} [DecidableEq ι] (d : Cells ι κ)
variable [AddCommGroup ι]
open scoped Pointwise
variable {P : Finset ℂ} {C b T : ℝ} {G : Finset Motion} {g : Motion} {c : ι × κ}

variable {d}

set_option maxHeartbeats 2000000 in
theorem common_labels (hd : d.U ⊆ P) (hu : P.card ≤ 2*d.U.card) (hp : 0 < P.card)
    {x y : ℂ} (hx : x ∈ d.retain P T) (hy : y ∈ d.retain P T) :
    d.width P T ≤ 4*T^24 * (((d.neighbors P T x ∩ d.neighbors P T y).image d.X).card:ℝ) := by
  let V := d.neighbors P T x ∩ d.neighbors P T y
  have hv : (P.card:ℝ) ≤ 4 * V.card := by
    have hc := common_card hx hy
    exact_mod_cast (show P.card ≤ 4 * V.card by unfold V; omega)
  have h₁ : (V.card:ℝ) * d.width P T ≤ ((V.image d.X).card : ℝ) * (T^24 * P.card) := by
    rw [← freq_sum (show ∀ z ∈ V, d.X z ∈ V.image d.X from fun _ hz => mem_image_of_mem _ hz),
      sum_mul,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    have hh := (mem_filter.mp (mem_inter.mp hz).1).2.2.1
    have hs : freq V d.X (d.X z) ≤ d.sizeX (d.X z) := by
      apply Nat.cast_le.mpr
      exact card_le_card (filter_subset_filter _ (inter_subset_left.trans (filter_subset _ _)))
    calc
      _ ≤ T^8 * d.sizeX (d.X x) * d.width P T :=
        mul_le_mul_of_nonneg_right (hs.trans hh) (d.width_nonneg _ _)
      _ = T^8 * (d.width P T * d.sizeX (d.X x)) := by ring
      _ ≤ T^8 * (T^16 * P.card) := mul_le_mul_of_nonneg_left (retained_upper hd hx) (by positivity)
      _ = _ := by ring
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < P.card by positivity)
  change _ ≤ _ * (_ * ((V.image d.X).card:ℝ))
  linarith [mul_le_mul_of_nonneg_right hv (d.width_nonneg P T)]

set_option maxHeartbeats 2000000 in
theorem difference_reps (hd : d.U ⊆ P) (hu : P.card ≤ 2*d.U.card) (hp : 0 < P.card)
    (hn : P.card ≤ 4*(d.retain P T).card)
    {a : ι} (ha : a ∈ d.broad P T - d.broad P T) :
    d.width P T ≤ 4*T^24 *
      freq (d.largeSums P T ×ˢ d.largeSums P T) (fun z => z.1-z.2) a := by
  obtain ⟨i,hi,j,hj,rfl⟩ := mem_sub.mp ha
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
  apply (common_labels hd hu hp hx hy).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun k => (d.X x + k,d.X y + k))
  · intro k hk
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hk
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hz
    exact mem_filter.mpr ⟨mem_product.mpr ⟨largeSums_mem hn hx h₁,largeSums_mem hn hy h₂⟩, add_sub_add_right_eq_sub _ _ _⟩
  intro a _ b _ e
  exact add_left_cancel (congrArg Prod.fst e)

set_option maxHeartbeats 2000000 in
theorem small_doubling (hd : d.U ⊆ P) (hu : P.card ≤ 2*d.U.card) (hp : 0 < P.card)
    (hn : P.card ≤ 4*(d.retain P T).card) :
    ((d.broad P T - d.broad P T).card:ℝ) ≤ 64*T^80*d.width P T := by
  let S := d.largeSums P T
  let X := d.broad P T
  let f := fun z : ι × ι => z.1-z.2
  have hs : (∑ a ∈ X-X, freq (S ×ˢ S) f a) ≤ (S.card:ℝ)^2 := by
    have hf : ∀ x ∈ S ×ˢ S, f x ∈ (X-X) ∪ (S ×ˢ S).image f :=
      fun _ hx => mem_union_right _ (mem_image_of_mem _ hx)
    apply (sum_le_sum_of_subset_of_nonneg subset_union_left (fun _ _ _ => freq_nonneg ..)).trans
    rw [freq_sum hf,card_product,Nat.cast_mul,sq]
  have hw : 0 < d.width P T := by
    have hc := card_pos.mp (show 0 < (d.retain P T).card by omega)
    exact Nat.cast_pos.mpr (card_pos.mpr (hc.image _))
  apply le_of_mul_le_mul_right _ hw
  rw [← nsmul_eq_mul,← sum_const]
  apply (sum_le_sum fun a ha => difference_reps hd hu hp hn ha).trans
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (hs.trans (pow_le_pow_left₀ (by positivity)
    (largeSums_card hd hp) 2)) (by positivity : 0 ≤ 4*T^24)).trans_eq
  ring

end Cells
end Erdos89
end
end


/- PoorPairs -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89
open Motion

set_option maxHeartbeats 2000000 in
theorem poor_via_CS {P : Finset ℂ} {R : Finset Segment}
    (h : R ⊆ P.offDiag) :
    (R.card:ℝ)^2 ≤ (distinctDistances P : ℝ) * (comparisons R lengthOf).card := by
  have hc := comparisons_cs (S:=R) (f:=lengthOf) (B:=distanceSet P)
    (fun _ hx => mem_image_of_mem (fun p => dist p.1 p.2) (h hx))
  exact_mod_cast hc

namespace Cells

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (d : Cells ι κ)
variable {P : Finset ℂ} {C b T : ℝ} {G : Finset Motion} {g : Motion} {c : ι × κ}

variable [Add ι]

set_option maxHeartbeats 2000000 in
def restricted (P : Finset ℂ) (T : ℝ) (E : Finset Segment) :=
  (d.U.offDiag \ E).filter fun p => ¬d.Frequent P T p

omit [DecidableEq κ] in
set_option maxHeartbeats 2000000 in
theorem poor_sub (P : Finset ℂ) (T : ℝ) (E : Finset Segment) :
    (d.poor P T).card ≤ d.U.card + E.card + (d.restricted P T E).card := by
  apply le_trans (b := ((d.U.diag ∪ E) ∪ d.restricted P T E).card)
  · apply card_le_card
    intro p hp
    obtain ⟨h,hh⟩ := mem_filter.mp hp
    rw [← diag_union_offDiag] at h
    by_cases h' : p ∈ E
    · exact mem_union_left _ (mem_union_right _ h')
    rcases mem_union.mp h with he|he
    · exact mem_union_left _ (mem_union_left _ he)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨he,h'⟩,hh⟩)
  apply (card_union_le _ _).trans
  have he := card_union_le d.U.diag E
  rw [diag_card] at he
  exact Nat.add_le_add_right he _

structure Cover (P : Finset ℂ) (b T : ℝ) (E : Finset Segment) (B N : ℝ) : Prop where
  witness : ∃ (J : Finset (ℂ → κ)) (A : (ℂ → κ) → Finset Comparison)
      (F : Finset Comparison), (J.card:ℝ) ≤ B ∧ (F.card:ℝ) ≤ N ∧
      (∀ y ∈ J, (Cells.mk d.U d.X y).Qualified P b T (A y)) ∧
      comparisons (d.U.offDiag \ E) lengthOf ⊆ F ∪ J.biUnion A

variable {d} {E : Finset Segment} {B N : ℝ}

set_option maxHeartbeats 2000000 in
theorem Cover.estimate (h : d.Cover P b T E B N) (hC : SparseCount C)
    (hc : 0 ≤ C) (ht : 1 ≤ T) (hb : 1 ≤ b) (hn : 0 < P.card) (hd : d.U ⊆ P) :
    ((comparisons (d.restricted P T E) lengthOf).card : ℝ) * T ≤
      N * T + B * (304 * b^3 * C * L P.card * P.card^3) := by
  obtain ⟨J,A,F,hJ,hF,hA,hcov⟩ := h.witness
  let S := comparisons (d.restricted P T E) lengthOf
  let R := fun y => A y ∩ S
  have hsub : S ⊆ F ∪ J.biUnion R := by
    intro z hz
    have h' := hcov (comparisons_mono (filter_subset _ _) _ hz)
    rcases mem_union.mp h' with h|h
    · exact mem_union_left _ h
    obtain ⟨y,hy,hz'⟩ := mem_biUnion.mp h
    exact mem_union_right _ (mem_biUnion.mpr ⟨y,hy,mem_inter.mpr ⟨hz',hz⟩⟩)
  have he := ((card_le_card hsub).trans (card_union_le _ _)).trans
    (Nat.add_le_add_left card_biUnion_le _)
  have ht' : 0 < T := by linarith
  have he' := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr he) ht'.le
  push_cast at he'
  apply he'.trans
  rw [add_mul,sum_mul]
  apply add_le_add (mul_le_mul_of_nonneg_right hF ht'.le)
  have hl := log_scale_nonneg P.card
  have hb' : 0 < b := by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_right hJ (by positivity))
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro y hy
  apply comparison_cost (d:=Cells.mk d.U d.X y) (S:=R y) hC hc ht hb hn hd
    ((hA y hy).mono inter_subset_left)
  intro z hz
  have hmem : z ∈ S := (mem_inter.mp hz).2
  exact (mem_filter.mp (mem_comparisons.mp hmem).1).2

set_option maxHeartbeats 2000000 in
theorem Cover.poor_le (h : d.Cover P b T E B N) (hC : SparseCount C)
    (hc : 0 ≤ C) (ht : 1 ≤ T) (hb : 1 ≤ b) (hn : 0 < P.card) (hd : d.U ⊆ P) :
    ((d.poor P T).card : ℝ) ≤ P.card + (E.card:ℝ) +
      Real.sqrt ((distinctDistances P:ℝ) * (N + B * (304 * b^3 * C * L P.card * P.card^3) / T)) := by
  have he := h.estimate hC hc ht hb hn hd
  have ht' : 0 < T := by linarith
  have hsub : d.restricted P T E ⊆ P.offDiag :=
    (filter_subset _ _).trans (sdiff_subset.trans (offDiag_mono hd))
  have hp := Nat.cast_le (α:=ℝ) |>.mpr (d.poor_sub P T E)
  push_cast at hp
  apply hp.trans
  apply add_le_add (add_le_add_left (Nat.cast_le.mpr (card_le_card hd)) _)
  apply Real.le_sqrt_of_sq_le
  apply (poor_via_CS hsub).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← sub_le_iff_le_add',le_div_iff₀ ht']
  linarith

end Cells
end Erdos89
end
end


/- GridLabels -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89
open Motion

variable {V ι : Type*} [NormedAddCommGroup V] [Fintype ι] [DecidableEq ι]

structure Axes (V ι : Type*) [NormedAddCommGroup V] where
  coord : ι → (V →+ ℝ)
  proj : ∀ i x, |coord i x| ≤ ‖x‖
  norm : ∀ x r, 0 ≤ r → (∀ i, |coord i x| ≤ r) → ‖x‖ ≤ 2*r

namespace Axes
variable (e : Axes V ι)

set_option maxHeartbeats 2000000 in
def plane : Axes ℂ Bool where
  coord i := if i then Complex.reCLM.toLinearMap.toAddMonoidHom
             else Complex.imCLM.toLinearMap.toAddMonoidHom
  proj i x := by cases i <;> first | exact Complex.abs_im_le_norm x | exact Complex.abs_re_le_norm x
  norm x r _ h := by
    have hr : |x.re| ≤ r := h true
    have hi : |x.im| ≤ r := h false
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)

set_option maxHeartbeats 2000000 in
def realAxes (ι : Type*) [Fintype ι] : Axes (ι → ℝ) ι where
  coord i := AddMonoidHom.mk' (fun x => x i) (fun _ _ => rfl)
  proj i x := by simpa using norm_le_pi_norm x i
  norm x r hr h := (pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ 2*r)).mpr
    fun i => by have ht : |x i| ≤ r := h i; rw [Real.norm_eq_abs]; linarith

set_option maxHeartbeats 2000000 in
def cell (x : V) : ι → ℤ := fun i => ⌊e.coord i x⌋

omit [DecidableEq ι] [Fintype ι] in
set_option maxHeartbeats 2000000 in
theorem near {x y : V} (h : e.cell x = e.cell y) : ‖x-y‖ ≤ 2 := by
  apply (e.norm _ 1 zero_le_one ?_).trans_eq (mul_one _)
  intro i
  rw [map_sub,abs_le]
  have he : ⌊e.coord i x⌋ = ⌊e.coord i y⌋ := congrFun h i
  have h₁ := Int.lt_floor_add_one (e.coord i x)
  have h₂ := Int.floor_le (e.coord i x)
  rw [he] at h₁ h₂
  constructor <;> linarith [Int.lt_floor_add_one (e.coord i y),Int.floor_le (e.coord i y)]

omit [DecidableEq ι] [Fintype ι] in
set_option maxHeartbeats 2000000 in
theorem gap (x y : V) (i : ι) : |((e.cell x i - e.cell y i:ℤ):ℝ)| ≤ ‖x-y‖ + 1 := by
  have ht := e.proj i (x-y)
  rw [map_sub,abs_le] at ht
  rw [Int.cast_sub,abs_le]
  unfold cell
  constructor <;> linarith [Int.lt_floor_add_one (e.coord i y),Int.floor_le (e.coord i y),
    Int.lt_floor_add_one (e.coord i x),Int.floor_le (e.coord i x)]

omit [DecidableEq ι] [Fintype ι] in
set_option maxHeartbeats 2000000 in
theorem sum_gap (x y z t : V) (i : ι) :
    |(((e.cell x+e.cell y) i - (e.cell z+e.cell t) i:ℤ):ℝ)| ≤ ‖x+y-(z+t)‖ + 2 := by
  have ht := e.proj i (x+y-(z+t))
  rw [map_sub,map_add,map_add,abs_le] at ht
  simp only [Int.cast_sub,Pi.add_apply,Int.cast_add,abs_le,cell]
  constructor <;> linarith [Int.lt_floor_add_one (e.coord i y),Int.floor_le (e.coord i y),
    Int.lt_floor_add_one (e.coord i x),Int.floor_le (e.coord i x),
    Int.lt_floor_add_one (e.coord i z),Int.floor_le (e.coord i z),
    Int.lt_floor_add_one (e.coord i t),Int.floor_le (e.coord i t)]

end Axes

set_option maxHeartbeats 2000000 in
def gridCount (ι : Type*) [Fintype ι] (m : ℕ) : ℝ := (2*(m:ℝ)+1)^(Fintype.card ι)

set_option maxHeartbeats 2000000 in
theorem gridCount_one (ι : Type*) [Fintype ι] (m : ℕ) : 1 ≤ gridCount ι m :=
  one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) m])

set_option maxHeartbeats 2000000 in
theorem grid_card {A : Finset (ι → ℤ)} {m : ℕ}
    (h : ∀ x ∈ A, ∀ y ∈ A, ∀ i, |((x i - y i:ℤ):ℝ)| ≤ m) :
    (A.card:ℝ) ≤ gridCount ι m := by
  rcases eq_empty_or_nonempty A with he | ⟨y,hy⟩
  · rw [he,card_empty,Nat.cast_zero]
    exact zero_le_one.trans (gridCount_one _ _)
  let I := fun i => Icc (y i - (m:ℤ)) (y i + m)
  have hs : A ⊆ Fintype.piFinset I := by
    intro x hx
    apply Fintype.mem_piFinset.mpr
    intro i
    have he : |x i-y i| ≤ (m:ℤ) := by exact_mod_cast h x hx y hy i
    have := abs_le.mp he
    apply mem_Icc.mpr
    omega
  have hc (i) : (I i).card = 2*m+1 := by
    unfold I
    rw [Int.card_Icc]
    omega
  apply (Nat.cast_le.mpr (card_le_card hs)).trans_eq
  rw [Fintype.card_piFinset]
  simp only [hc,prod_const,card_univ,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  rfl

end Erdos89
end
end


/- Shrink -/
section
noncomputable section
open Finset
open scoped Classical ComplexConjugate InnerProductSpace

namespace Erdos89.Beck

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V]

set_option maxHeartbeats 2000000 in
theorem det_update (x : V) (f : V →ₗ[ℂ] ℂ) :
    LinearMap.det (LinearMap.id + f.smulRight x) = 1 + f x := by
  let b := Module.finBasis ℂ V
  let u := fun i => b.repr x i
  let v := fun i => f (b i)
  have he : LinearMap.toMatrix b b (f.smulRight x) =
      Matrix.replicateCol Unit u * Matrix.replicateRow Unit v := by
    ext i j
    simp [u,v,LinearMap.toMatrix_apply,Matrix.mul_apply,mul_comm]
  have h : v ⬝ᵥ u = f x := by
    have h' := congrArg f (b.sum_repr x)
    rw [map_sum] at h'
    simpa [v,u,dotProduct,mul_comm] using h'
  rw [← LinearMap.det_toMatrix b,map_add,LinearMap.toMatrix_id,he,
    Matrix.det_one_add_replicateCol_mul_replicateRow,h]

set_option maxHeartbeats 2000000 in
def shrink (x : V) : V →ₗ[ℂ] V := LinearMap.id +
  (innerₛₗ ℂ x).smulRight ((-1/2 : ℂ) • x)

set_option maxHeartbeats 2000000 in
theorem det_shrink {x : V} (hx : ‖x‖ = 1) :
    LinearMap.det (shrink x) = 1/2 := by
  rw [shrink,det_update,map_smul,smul_eq_mul]
  change 1 + -1 / 2 * inner ℂ x x = (1:ℂ) / 2
  rw [inner_self_eq_norm_sq_to_K,hx]
  norm_num

omit [FiniteDimensional ℂ V] in
set_option maxHeartbeats 2000000 in
theorem shrink_norm {x : V} (hx : ‖x‖ = 1) (y : V) :
    ‖shrink x y‖^2 = ‖y‖^2 - 3/4 * ‖inner ℂ x y‖^2 := by
  have he : shrink x y = y - (inner ℂ x y / 2) • x := by
    change y + inner ℂ x y • ((-1/2:ℂ) • x) = _
    rw [smul_smul,sub_eq_add_neg,← neg_smul,show inner ℂ x y * (-1/2) =
      -(inner ℂ x y/2) by ring]
  rw [he,norm_sub_sq (𝕜:=ℂ),inner_smul_right,← inner_conj_symm y x,norm_smul,hx,mul_one,
    div_mul_eq_mul_div,RCLike.mul_conj,norm_div]
  simp [← Complex.ofReal_pow]
  ring

set_option maxHeartbeats 2000000 in
def rescale (d : ℕ) : ℝ := 2 ^ ((d:ℝ)⁻¹)

set_option maxHeartbeats 2000000 in
theorem rescale_one (d : ℕ) : 1 ≤ rescale d :=
  Real.one_le_rpow (by norm_num) (by positivity)

set_option maxHeartbeats 2000000 in
def step (x : V) : V →ₗ[ℂ] V := (rescale (Module.finrank ℂ V) : ℂ) • shrink x

set_option maxHeartbeats 2000000 in
theorem step_det {x : V} (hx : ‖x‖ = 1) (hd : 0 < Module.finrank ℂ V) :
    LinearMap.det (step x) = 1 := by
  rw [step,LinearMap.det_smul,det_shrink hx,← Complex.ofReal_pow,rescale,
    Real.rpow_inv_natCast_pow (by norm_num) hd.ne']
  norm_num

set_option maxHeartbeats 2000000 in
def direction (y : V) := ((‖y‖:ℂ)⁻¹) • y

omit [FiniteDimensional ℂ V] in
set_option maxHeartbeats 2000000 in
theorem norm_direction {y : V} (hy : 1 ≤ ‖y‖) : ‖direction y‖ = 1 := by
  rw [direction,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (one_pos.trans_le hy).ne']

set_option maxHeartbeats 2000000 in
def cost (y : V) := Real.log (1 + ‖y‖^2)

omit [FiniteDimensional ℂ V] [InnerProductSpace ℂ V] in
set_option maxHeartbeats 2000000 in
theorem cost_nonneg (y : V) : 0 ≤ cost y :=
  Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _))

omit [FiniteDimensional ℂ V] in
set_option maxHeartbeats 2000000 in
theorem shrink_cost {x : V} (hx : ‖x‖ = 1) (y : V) :
    cost (shrink x y) - cost y ≤
      -(if 1 ≤ ‖y‖ then ‖inner ℂ x (direction y)‖^2 else 0)/4 := by
  unfold cost
  rw [← Real.log_div (by positivity) (by positivity)]
  apply (Real.log_le_sub_one_of_pos (by positivity)).trans
  rw [shrink_norm hx,sub_le_iff_le_add,div_le_iff₀ (by positivity)]
  split
  · rename_i hy
    have hy' := one_pos.trans_le hy
    rw [direction,inner_smul_right,norm_mul,norm_inv,Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _)]
    field_simp
    nlinarith only [sq_nonneg ‖inner ℂ x y‖,
      mul_nonneg (show 0 ≤ ‖y‖^2-1 by nlinarith) (sq_nonneg ‖inner ℂ x y‖)]
  · linarith [sq_nonneg ‖inner ℂ x y‖]

omit [FiniteDimensional ℂ V] in
set_option maxHeartbeats 2000000 in
theorem step_cost {x : V} (hx : ‖x‖ = 1) (y : V) :
    cost (step x y) - cost y ≤ 2 / (Module.finrank ℂ V:ℝ) -
      (if 1 ≤ ‖y‖ then ‖inner ℂ x (direction y)‖^2 else 0)/4 := by
  let d := Module.finrank ℂ V
  have r := rescale_one d
  have hr := one_pos.trans_le r
  have hh : cost (step x y) ≤ 2/(d:ℝ) + cost (shrink x y) := by
    have h₁ : 1 + ‖step x y‖^2 ≤ (rescale d)^2 * (1 + ‖shrink x y‖^2) := by
      rw [step,LinearMap.smul_apply,norm_smul,Complex.norm_real,Real.norm_of_nonneg hr.le,
        mul_pow]
      nlinarith
    unfold cost
    apply (Real.log_le_log (by positivity) h₁).trans
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,rescale,
      Real.log_rpow (by norm_num)]
    apply add_le_add _ le_rfl
    push_cast
    rw [div_eq_mul_inv]
    nlinarith [Real.log_two_lt_d9,inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) d)]
  unfold d at hh
  linarith only [hh,shrink_cost hx y]

end Erdos89.Beck
end
end


/- Isotropy -/
section
noncomputable section
open Finset
open scoped Classical ComplexConjugate InnerProductSpace

namespace Erdos89.Beck

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
set_option maxHeartbeats 2000000 in
theorem bounded_in_span {S : Set V} {x : V} (h : x ∈ Submodule.span ℂ S) :
    ∃ R : ℝ, ∀ A : V →ₗ[ℂ] V, (∀ y ∈ S, ‖A y‖ ≤ 1) → ‖A x‖ ≤ R := by
  induction h using Submodule.span_induction with
  | mem x hx => exact ⟨1,fun _ ha => ha x hx⟩
  | zero => exact ⟨0,fun _ _ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    refine ⟨a+b,fun A hA => ?_⟩
    rw [map_add]
    exact (norm_add_le ..).trans (add_le_add (ha _ hA) (hb _ hA))
  | smul c x _ hx =>
    obtain ⟨a,ha⟩ := hx
    refine ⟨‖c‖*a,fun A hA => ?_⟩
    rw [map_smul,norm_smul]
    exact mul_le_mul_of_nonneg_left (ha A hA) (norm_nonneg _)

set_option maxHeartbeats 2000000 in
theorem det_bound (S : Set V) :
    ∃ R : ℝ, ∀ A : V →ₗ[ℂ] V, (∀ y ∈ S, ‖A y‖ ≤ 1) → Submodule.span ℂ S = ⊤ →
    ‖LinearMap.det A‖ ≤ R := by
  by_cases hs : Submodule.span ℂ S = ⊤
  · let b := stdOrthonormalBasis ℂ V
    have h (i) : b i ∈ Submodule.span ℂ S := by rw [hs]; exact Submodule.mem_top
    choose f hf using fun i => bounded_in_span (h i)
    obtain ⟨R,hR⟩ := Finite.exists_le f
    refine ⟨(Fintype.card (Fin (Module.finrank ℂ V))).factorial • R^Fintype.card
      (Fin (Module.finrank ℂ V)),fun A ha _ => ?_⟩
    rw [← LinearMap.det_toMatrix b.toBasis]
    apply Matrix.det_le (abv:=NormedField.toAbsoluteValue ℂ)
    intro i j
    rw [LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply,OrthonormalBasis.coe_toBasis]
    change ‖inner ℂ (b i) (A (b j))‖ ≤ R
    apply (norm_inner_le_norm (𝕜:=ℂ) _ _).trans
    rw [b.norm_eq_one,one_mul]
    exact (hf j A ha).trans (hR j)
  · exact ⟨0,fun _ _ h => (hs h).elim⟩

variable {ι : Type}

set_option maxHeartbeats 2000000 in
theorem exceptional_bound (P : Finset ι) (v : ι → V) :
    ∃ R : ℝ, ∀ A : V →ₗ[ℂ] V, R < ‖LinearMap.det A‖ →
    Submodule.span ℂ (v '' (↑(P.filter fun i => ¬1 ≤ ‖A (v i)‖) : Set ι)) ≠ ⊤ := by
  choose f hf using (fun Q : ↥P.powerset => det_bound (v '' (Q.val : Set ι)))
  obtain ⟨R,hR⟩ := Finite.exists_le f
  refine ⟨R,?_⟩
  intro A ha hs
  let Q : ↥P.powerset := ⟨P.filter (fun i => ¬1 ≤ ‖A (v i)‖),mem_powerset.mpr (filter_subset ..)⟩
  apply ha.not_ge
  apply le_trans _ (hR Q)
  apply hf Q A _ hs
  rintro _ ⟨i,hi,rfl⟩
  exact le_of_not_ge (mem_filter.mp hi).2

set_option maxHeartbeats 2000000 in
theorem radial (P : Finset ι) (v : ι → V) (hd : 0 < Module.finrank ℂ V)
    (hp : P.Nonempty) :
    ∃ (A : V →ₗ[ℂ] V) (G : Finset ι), G ⊆ P ∧
      Submodule.span ℂ (v '' (↑(P \ G) : Set ι)) ≠ ⊤ ∧
      (∀ i ∈ G, ‖direction (A (v i))‖ = 1) ∧
      ∀ x : V, ‖x‖ = 1 → (∑ i ∈ G, ‖inner ℂ x (direction (A (v i)))‖^2) ≤
        12 * P.card / (Module.finrank ℂ V : ℝ) := by
  let d := Module.finrank ℂ V
  obtain ⟨R,hR⟩ := exceptional_bound P v
  let Φ (A : V →ₗ[ℂ] V) := ∑ i ∈ P, cost (A (v i))
  let S := Φ '' {A | R < ‖LinearMap.det A‖}
  have he : S.Nonempty := by
    let r := max R 1 + 1
    have hr : 1 ≤ r := by unfold r; linarith [le_max_right R 1]
    refine ⟨_,⟨(r:ℂ) • LinearMap.id,?_,rfl⟩⟩
    change R < ‖LinearMap.det ((r:ℂ) • LinearMap.id : V →ₗ[ℂ] V)‖
    rw [LinearMap.det_smul,LinearMap.det_id,mul_one,norm_pow,Complex.norm_real,
      Real.norm_of_nonneg (zero_le_one.trans hr)]
    have hr' : R < r := by unfold r; linarith [le_max_left R 1]
    exact hr'.trans_le (by simpa using pow_le_pow_right₀ hr (show 1 ≤ Module.finrank ℂ V from hd))
  have hb : BddBelow S := by
    refine ⟨0,?_⟩
    rintro _ ⟨A,_,rfl⟩
    exact sum_nonneg (fun i _ => cost_nonneg _)
  have hε : 0 < (P.card:ℝ) / d := div_pos (Nat.cast_pos.mpr (card_pos.mpr hp)) (Nat.cast_pos.mpr hd)
  obtain ⟨_,⟨A,ha,rfl⟩,hA⟩ := exists_lt_of_csInf_lt he (lt_add_of_pos_right _ hε)
  let G := P.filter fun i => 1 ≤ ‖A (v i)‖
  refine ⟨A,G,filter_subset ..,?_,fun _ hi => norm_direction (mem_filter.mp hi).2,?_⟩
  · have h : P \ G = P.filter fun i => ¬1 ≤ ‖A (v i)‖ := by
      ext i
      simp [G]
      tauto
    rw [h]
    exact hR A ha
  intro x hx
  let B := (step x).comp A
  have hB : sInf S ≤ Φ B := by
    apply csInf_le hb
    refine ⟨B,?_,rfl⟩
    change R < ‖LinearMap.det ((step x).comp A)‖
    rw [LinearMap.det_comp,step_det hx hd,one_mul]
    exact ha
  have hh := sum_le_sum (s:=P) (fun i _ => step_cost hx (A (v i)))
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_div,← sum_filter] at hh
  change Φ B - Φ A ≤ (P.card:ℝ)*(2/d) -
    (∑ i ∈ G, ‖inner ℂ x (direction (A (v i)))‖^2)/4 at hh
  change _ ≤ 12 * P.card / (d:ℝ)
  simp only [div_eq_mul_inv] at hA hh ⊢
  linarith only [hh,hA,hB]

end Erdos89.Beck
end
end


/- Welch -/
section
noncomputable section
open Finset
open scoped Classical ComplexConjugate InnerProductSpace

namespace Erdos89.Beck

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V]

variable {ι : Type}

set_option maxHeartbeats 2000000 in
def frame (S : Finset ι) (v : ι → V) (x : V) : V :=
  ∑ i ∈ S, inner ℂ (v i) x • v i

omit [FiniteDimensional ℂ V] in
set_option maxHeartbeats 2000000 in
theorem mul_inner (x y : V) : inner ℂ x y * inner ℂ y x = (‖inner ℂ x y‖:ℂ)^2 := by
  rw [← inner_conj_symm y x,RCLike.mul_conj]
  rfl

omit [FiniteDimensional ℂ V] in
set_option maxHeartbeats 2000000 in
theorem frame_diag (S : Finset ι) (v : ι → V) (x : V) :
    ‖inner ℂ (frame S v x) x‖ = ∑ i ∈ S, ‖inner ℂ (v i) x‖^2 := by
  have he : inner ℂ (frame S v x) x = (↑(∑ i ∈ S, ‖inner ℂ (v i) x‖^2) : ℂ) := by
    rw [frame,sum_inner,Complex.ofReal_sum]
    apply sum_congr rfl
    intro i _
    rw [inner_smul_left,inner_conj_symm,mul_comm,mul_inner,Complex.ofReal_pow]
  rw [he,Complex.norm_real,Real.norm_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]

omit [FiniteDimensional ℂ V] in
set_option maxHeartbeats 2000000 in
theorem frame_sum (S : Finset ι) (v : ι → V) {α : Type} [Fintype α]
    (b : OrthonormalBasis α ℂ V) :
    (∑ j, ‖frame S v (b j)‖^2) = ∑ i ∈ S, ∑ k ∈ S, ‖inner ℂ (v i) (v k)‖^2 := by
  apply Complex.ofReal_injective
  have hn (x : V) : (‖x‖:ℂ)^2 = inner ℂ x x := (inner_self_eq_norm_sq_to_K x).symm
  simp_rw [Complex.ofReal_sum,Complex.ofReal_pow,hn]
  simp_rw [frame,sum_inner,inner_sum,inner_smul_right,inner_smul_left,inner_conj_symm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  calc
    _ = (∑ j, inner ℂ (v k) (b j) * inner ℂ (b j) (v i)) * inner ℂ (v i) (v k) := by
      rw [sum_mul]
      exact sum_congr rfl fun j _ => by ring
    _ = _ := by rw [b.sum_inner_mul_inner,mul_comm,mul_inner]

set_option maxHeartbeats 2000000 in
theorem welch (S : Finset ι) (v : ι → V) (hv : ∀ i ∈ S, ‖v i‖ = 1) :
    (S.card:ℝ)^2 ≤ (Module.finrank ℂ V:ℝ) * (∑ i ∈ S, ∑ k ∈ S, ‖inner ℂ (v i) (v k)‖^2) := by
  let b := stdOrthonormalBasis ℂ V
  have ht : (S.card:ℝ) = ∑ j, ‖inner ℂ (frame S v (b j)) (b j)‖ := by
    simp_rw [frame_diag]
    rw [sum_comm]
    simp_rw [b.sum_sq_norm_inner_left]
    rw [sum_congr rfl (g:= fun _ => (1:ℝ)) (fun i hi => by rw [hv i hi,one_pow])]
    simp
  conv_lhs => rw [ht]
  apply sq_sum_le_card_mul_sum_sq.trans
  rw [card_univ,Fintype.card_fin,← frame_sum S v b]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _)
    ((norm_inner_le_norm _ _).trans_eq (by rw [b.norm_eq_one,mul_one])) 2

set_option maxHeartbeats 2000000 in
theorem welch_subspace (S : Finset ι) (v : ι → V) (hv : ∀ i ∈ S, ‖v i‖ = 1)
    (W : Submodule ℂ V) (hw : ∀ i ∈ S, v i ∈ W) :
    (S.card:ℝ)^2 ≤ (Module.finrank ℂ W:ℝ) * (∑ i ∈ S, ∑ k ∈ S, ‖inner ℂ (v i) (v k)‖^2) := by
  let u : ι → W := fun i => if h : i ∈ S then ⟨v i,hw i h⟩ else 0
  have he (i) (hi : i ∈ S) : (u i : V) = v i := by simp [u,hi]
  have hh := welch S u (fun i hi => by change ‖(u i : V)‖ = _; rw [he i hi,hv i hi])
  apply hh.trans_eq
  congr 1
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro k hk
  change ‖inner ℂ (u i : V) (u k : V)‖^2 = _
  rw [he i hi,he k hk]

set_option maxHeartbeats 2000000 in
def correlation (v : ι → V) (a : ι × ι) : ℝ := ‖inner ℂ (v a.1) (v a.2)‖^2

set_option maxHeartbeats 2000000 in
theorem welch_pairs (S : Finset ι) (v : ι → V) (hv : ∀ i ∈ S, ‖v i‖ = 1)
    (W : Submodule ℂ V) (hw : ∀ i ∈ S, v i ∈ W) {r : ℕ}
    (hr : Module.finrank ℂ W ≤ r) (hs : 2*r ≤ S.card) :
    (S.card:ℝ)^2 ≤ 2*r*∑ a ∈ S.offDiag, correlation v a := by
  have h₁ := welch_subspace S v hv W hw
  have he : (∑ i ∈ S, ∑ k ∈ S, ‖inner ℂ (v i) (v k)‖^2) =
      S.card + ∑ a ∈ S.offDiag, correlation v a := by
    have he' : (∑ i ∈ S, ∑ k ∈ S, ‖inner ℂ (v i) (v k)‖^2) =
        ∑ a ∈ S ×ˢ S, correlation v a := (sum_product S S (correlation v)).symm
    rw [he',← diag_union_offDiag,sum_union (disjoint_diag_offDiag _),sum_diag]
    congr 1
    rw [sum_congr rfl (g:=fun _ => (1:ℝ)) (by
      intro i hi
      simp [correlation,inner_self_eq_norm_sq_to_K,hv i hi])]
    simp
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hr)
    (sum_nonneg (fun i _ => sum_nonneg (fun k _ => sq_nonneg _))))
  rw [he] at h₂
  have hs' : 2*(r:ℝ) ≤ S.card := by exact_mod_cast hs
  linarith only [h₂,mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg S.card)]

omit [FiniteDimensional ℂ V] in
set_option maxHeartbeats 2000000 in
theorem correlation_total (S : Finset ι) (v : ι → V) (hv : ∀ i ∈ S, ‖v i‖ = 1)
    {c : ℝ} (h : ∀ x : V, ‖x‖ = 1 → (∑ i ∈ S, ‖inner ℂ x (v i)‖^2) ≤ c) :
    ∑ a ∈ S ×ˢ S, correlation v a ≤ S.card * c := by
  rw [sum_product]
  exact (sum_le_card_nsmul S _ c (fun i hi => h _ (hv _ hi))).trans_eq (nsmul_eq_mul ..)

end Erdos89.Beck
end
end


/- Lift -/
section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Erdos89.Beck

set_option maxHeartbeats 2000000 in
abbrev Idx (t : ℕ) := Fin t × Fin t
set_option maxHeartbeats 2000000 in
abbrev Space (t : ℕ) := EuclideanSpace ℂ (Idx t)

variable {t : ℕ}

set_option maxHeartbeats 2000000 in
def basis (t : ℕ) := (EuclideanSpace.basisFun (Idx t) ℂ).toBasis

set_option maxHeartbeats 2000000 in
theorem dim_space (t : ℕ) : Module.finrank ℂ (Space t) = t^2 := by
  rw [Module.finrank_eq_card_basis (basis t)]
  simp [Idx,sq]

set_option maxHeartbeats 2000000 in
def lift (t : ℕ) (x y : ℂ) : Space t :=
  ∑ i : Idx t, (x^i.1.val * y^i.2.val) • basis t i

set_option maxHeartbeats 2000000 in
def linePoly (g : Motion) (i : Idx t) : ℂ[X] := X^i.1.val * (C g.u * X+C g.v)^i.2.val

set_option maxHeartbeats 2000000 in
theorem line_degree (g : Motion) (i : Idx t) : (linePoly g i).natDegree < 2*t := by
  have h : (C g.u * X+C g.v).natDegree ≤ 1 := by
    apply natDegree_add_le_of_degree_le
    · apply natDegree_mul_le.trans
      simp
    · simp
  refine lt_of_le_of_lt natDegree_mul_le ?_
  rw [natDegree_X_pow,natDegree_pow]
  have := Nat.mul_le_mul_left i.2.val h
  omega

set_option maxHeartbeats 2000000 in
@[simp] theorem line_eval (g : Motion) (i : Idx t) (x : ℂ) :
    (linePoly g i).eval x = x^i.1.val * (g.act x)^i.2.val := by
  simp [linePoly,Motion.act]

set_option maxHeartbeats 2000000 in
def col (t : ℕ) (g : Motion) (k : ℕ) : Space t :=
  ∑ i : Idx t, (linePoly g i).coeff k • basis t i

set_option maxHeartbeats 2000000 in
theorem expand (g : Motion) (x : ℂ) :
    lift t x (g.act x) = ∑ k ∈ range (2*t), x^k • col t g k := by
  unfold col lift
  simp_rw [Finset.smul_sum]
  rw [sum_comm (s:=range (2*t))]
  apply sum_congr rfl
  intro i _
  rw [← line_eval,eval_eq_sum_range' (line_degree g i),sum_smul]
  apply sum_congr rfl
  intro k _
  rw [smul_smul,mul_comm]

set_option maxHeartbeats 2000000 in
theorem line_space (A : Space t →ₗ[ℂ] Space t) (g : Motion) :
    ∃ W : Submodule ℂ (Space t), Module.finrank ℂ W ≤ 2*t ∧
      ∀ x : ℂ, direction (A (lift t x (g.act x))) ∈ W := by
  let S := (range (2*t)).image (fun k => A (col t g k))
  let W := Submodule.span ℂ (S : Set (Space t))
  have hs : S.card ≤ 2*t := card_image_le.trans (card_range _).le
  refine ⟨W,(finrank_span_finset_le_card _).trans hs,?_⟩
  intro x
  unfold direction
  apply W.smul_mem
  rw [expand,map_sum]
  apply W.sum_mem
  intro k hk
  rw [map_smul]
  exact W.smul_mem _ (Submodule.subset_span (mem_image_of_mem _ hk))

set_option maxHeartbeats 2000000 in
def testPoly (a : Space t →ₗ[ℂ] ℂ) (g : Motion) :=
  ∑ i : Idx t, C (a (basis t i)) * linePoly g i

set_option maxHeartbeats 2000000 in
theorem test_degree (a : Space t →ₗ[ℂ] ℂ) (g : Motion) (ht : 0 < t) :
    (testPoly a g).natDegree < 2*t := by
  apply lt_of_le_of_lt (b:=2*t-1) _ (by omega)
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply natDegree_mul_le.trans
  rw [natDegree_C,zero_add]
  have := line_degree g i
  omega

set_option maxHeartbeats 2000000 in
theorem test_eval (a : Space t →ₗ[ℂ] ℂ) (g : Motion) (x : ℂ) :
    (testPoly a g).eval x = a (lift t x (g.act x)) := by
  simp [testPoly,lift,eval_finsetSum,mul_comm]

set_option maxHeartbeats 2000000 in
theorem identically_zero (a : Space t →ₗ[ℂ] ℂ) (g : Motion)
    {S : Finset ℂ} (h : 2*t < S.card) (ht : 0 < t)
    (hS : ∀ x ∈ S, a (lift t x (g.act x)) = 0) (z : ℂ) : a (lift t z (g.act z)) = 0 := by
  have he := eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (testPoly a g) S
    (fun x hx => by rw [test_eval,hS x hx]) ((test_degree a g ht).trans h)
  rw [← test_eval,he,eval_zero]

set_option maxHeartbeats 2000000 in
def series (f : Fin t → ℂ) : ℂ[X] := ∑ i, C (f i) * X^i.val

set_option maxHeartbeats 2000000 in
theorem series_degree (f : Fin t → ℂ) : (series f).natDegree ≤ t := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply natDegree_mul_le.trans
  rw [natDegree_C,zero_add,natDegree_X_pow]
  exact i.isLt.le

set_option maxHeartbeats 2000000 in
theorem series_coeff {f : Fin t → ℂ} (h : series f = 0) (i : Fin t) : f i = 0 := by
  have hh := congrArg (fun p : ℂ[X] => p.coeff i.val) h
  simp only [series,finsetSum_coeff,coeff_C_mul_X_pow,coeff_zero] at hh
  rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ hji =>
    if_neg (fun e => hji (Fin.ext e.symm))),if_pos rfl] at hh
  exact hh

set_option maxHeartbeats 2000000 in
def rowPoly (a : Space t →ₗ[ℂ] ℂ) (j : Fin t) : ℂ[X] :=
  series (fun i => a (basis t (i,j)))

set_option maxHeartbeats 2000000 in
def vertical (a : Space t →ₗ[ℂ] ℂ) (x : ℂ) : ℂ[X] :=
  series (fun j => (rowPoly a j).eval x)

set_option maxHeartbeats 2000000 in
theorem vertical_eval (a : Space t →ₗ[ℂ] ℂ) (x y : ℂ) :
    (vertical a x).eval y = a (lift t x y) := by
  simp only [vertical,rowPoly,series,lift,eval_finsetSum,eval_mul,eval_C,eval_pow,
    eval_X,map_sum,map_smul,smul_eq_mul,Fintype.sum_prod_type]
  rw [sum_comm (f:= fun i : Fin t => fun j : Fin t =>
    x^i.val * y^j.val * a (basis t (i,j)))]
  apply sum_congr rfl
  intro j _
  rw [sum_mul]
  exact sum_congr rfl fun i _ => by ring

set_option maxHeartbeats 2000000 in
theorem few_lines_through (a : Space t →ₗ[ℂ] ℂ) (ha : a ≠ 0)
    {x y : ℂ} (G : Finset Motion) (hg : ∀ g ∈ G, g.act x = y)
    (hz : ∀ g ∈ G, ∀ z, a (lift t z (g.act z)) = 0) : G.card ≤ t := by
  by_contra! ht
  have hv (z : ℂ) (hzx : z ≠ x) : vertical a z = 0 := by
    let f (g : G) := g.val.act z
    have hinj : Function.Injective f := by
      intro g h he
      exact Subtype.ext (Motion.eq_of_agree hzx he
        ((hg g.val g.property).trans (hg h.val h.property).symm))
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hinj
    · intro g
      rw [vertical_eval]
      exact hz _ g.property z
    · rw [Fintype.card_coe]
      exact lt_of_le_of_lt (series_degree _) ht
  have hr (j : Fin t) : rowPoly a j = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.finite_singleton x).infinite_compl.mono
    intro z hzx
    rw [Set.mem_ofPred,eval_zero]
    exact series_coeff (hv z hzx) j
  apply ha
  apply (basis t).ext
  rintro ⟨i,j⟩
  exact series_coeff (hr j) i

end Erdos89.Beck
end
end


/- RichLines -/
section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Erdos89.Beck

set_option maxHeartbeats 2000000 in
def sectionOf (P : Finset ℂ) (f : ℂ → ℂ) (g : Motion) :=
  P.filter fun x => g.act x = f x

variable {P G : Finset ℂ} {f : ℂ → ℂ} {g : Motion} {x : ℂ} {t m : ℕ}

set_option maxHeartbeats 2000000 in
@[simp] theorem mem_section {x} : x ∈ sectionOf P f g ↔ x ∈ P ∧ g.act x = f x := mem_filter

set_option maxHeartbeats 2000000 in
theorem many_good (A : Space t →ₗ[ℂ] Space t)
    (h : ∀ x ∈ G, ‖direction (A (lift t x (f x)))‖ = 1)
    (hsize : 8*t ≤ (sectionOf P f g).card)
    (hb : (sectionOf (P \ G) f g).card ≤ 2*t) :
    ((sectionOf P f g).card:ℝ)^2 ≤ 16*t * ∑ a ∈ (sectionOf G f g).offDiag,
      correlation (fun x => direction (A (lift t x (f x)))) a := by
  have hh : sectionOf P f g ⊆ sectionOf (P \ G) f g ∪ sectionOf G f g := by
    intro x hx
    obtain ⟨hx,he⟩ := mem_section.mp hx
    by_cases hg : x ∈ G
    · exact mem_union_right _ (mem_section.mpr ⟨hg,he⟩)
    exact mem_union_left _ (mem_section.mpr ⟨mem_sdiff.mpr ⟨hx,hg⟩,he⟩)
  have hc := (card_le_card hh).trans (card_union_le ..)
  have hs : ((sectionOf P f g).card:ℝ) ≤ 2*(sectionOf G f g).card := by
    exact_mod_cast (show (sectionOf P f g).card ≤ 2*(sectionOf G f g).card by omega)
  obtain ⟨W,hw,hmem⟩ := line_space A g
  let u (x : ℂ) := direction (A (lift t x (f x)))
  have he (x) (hx : x ∈ sectionOf G f g) : u x ∈ W := by
    unfold u
    rw [← (mem_section.mp hx).2]
    exact hmem x
  have hp := welch_pairs (sectionOf G f g) u (fun x hx => h _ (mem_section.mp hx).1)
    W he hw (by omega)
  push_cast at hp
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hs 2).trans
  unfold u at hp
  linarith only [hp]

set_option maxHeartbeats 2000000 in
theorem line_sums (U : Finset Motion) (G : Finset ℂ) (f : ℂ → ℂ)
    (w : Segment → ℝ) (hw : ∀ a, 0 ≤ w a) :
    (∑ g ∈ U, ∑ a ∈ (sectionOf G f g).offDiag, w a) ≤ ∑ a ∈ G ×ˢ G, w a := by
  have hd : (U : Set Motion).PairwiseDisjoint (fun g => (sectionOf G f g).offDiag) := by
    intro g _ h _ hne
    apply disjoint_left.mpr
    intro a ha ha'
    obtain ⟨hx,hy,hne'⟩ := mem_offDiag.mp ha
    obtain ⟨hx',hy',-⟩ := mem_offDiag.mp ha'
    exact hne (Motion.eq_of_agree hne'
      ((mem_section.mp hx).2.trans (mem_section.mp hx').2.symm)
      ((mem_section.mp hy).2.trans (mem_section.mp hy').2.symm))
  rw [← sum_biUnion hd]
  apply sum_le_sum_of_subset_of_nonneg _ (fun a _ _ => hw a)
  apply biUnion_subset.mpr
  intro g _ a ha
  obtain ⟨hx,hy,-⟩ := mem_offDiag.mp ha
  exact mem_product.mpr ⟨(mem_section.mp hx).1,(mem_section.mp hy).1⟩

set_option maxHeartbeats 2000000 in
theorem bad_sums (U : Finset Motion) (ht : 0 < t)
    (a : Space t →ₗ[ℂ] ℂ) (ha : a ≠ 0) (hz : ∀ x ∈ P \ G, a (lift t x (f x)) = 0)
    (hu : ∀ g ∈ U, 2*t < (sectionOf (P \ G) f g).card)
    (hm : ∀ g ∈ U, (sectionOf P f g).card ≤ m) :
    (∑ g ∈ U, (sectionOf P f g).card ^ 2) ≤ m * (P.card * t) := by
  have hzero (g) (hg : g ∈ U) (z) : a (lift t z (g.act z)) = 0 := by
    apply identically_zero a g (hu g hg) ht _ z
    intro y hy
    obtain ⟨hy,he⟩ := mem_section.mp hy
    rw [he]
    exact hz y hy
  have hn : ∑ g ∈ U, (sectionOf P f g).card ≤ P.card*t := by
    unfold sectionOf
    simp_rw [card_filter]
    rw [sum_comm]
    apply (sum_le_card_nsmul P _ t ?_).trans_eq (smul_eq_mul ..)
    intro x _
    rw [← card_filter]
    exact few_lines_through a ha _ (fun _ h => (mem_filter.mp h).2)
      (fun _ h => hzero _ (mem_filter.mp h).1)
  apply le_trans _ (Nat.mul_le_mul_left m hn)
  rw [mul_sum]
  exact sum_le_sum fun g hg => by rw [sq]; exact Nat.mul_le_mul_right _ (hm g hg)

set_option maxHeartbeats 2000000 in
theorem rich_lines (hp : P.Nonempty) (ht : 0 < t) (U : Finset Motion)
    (hu : ∀ g ∈ U, 8*t ≤ (sectionOf P f g).card)
    (hm : ∀ g ∈ U, (sectionOf P f g).card ≤ m) :
    (∑ g ∈ U, ((sectionOf P f g).card:ℝ)^2) ≤
      192 * P.card^2 / t + m * ((P.card:ℝ)*t) := by
  obtain ⟨A,G,hG,hbad,h₁,h₂⟩ := radial P (fun x => lift t x (f x))
    (by rw [dim_space]; positivity) hp
  let d (g : Motion) := (sectionOf (P \ G) f g).card ≤ 2*t
  let I := U.filter d
  let J := U.filter (fun g => ¬d g)
  let u (x) := direction (A (lift t x (f x)))
  have hi : ∑ g ∈ I, ((sectionOf P f g).card:ℝ)^2 ≤ 192 * P.card^2 / t := by
    have hw := correlation_total G u h₁ h₂
    rw [dim_space,Nat.cast_pow] at hw
    have hle : (G.card:ℝ) ≤ P.card := Nat.cast_le.mpr (card_le_card hG)
    have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
    calc
      _ ≤ ∑ g ∈ I, 16*t * ∑ a ∈ (sectionOf G f g).offDiag, correlation u a :=
        sum_le_sum fun g h => many_good A h₁ (hu g (mem_filter.mp h).1) (mem_filter.mp h).2
      _ ≤ 16*t * ((G.card:ℝ) * (12*P.card/(t:ℝ)^2)) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left
          ((line_sums I G f _ (fun _ => sq_nonneg _)).trans hw) (by positivity)
      _ ≤ _ := by
        apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle
          (by positivity : 0 ≤ 12*P.card/(t:ℝ)^2)) (by positivity : 0 ≤ 16*(t:ℝ))).trans_eq
        field_simp
        ring
  obtain ⟨a,ha,hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hbad)
  have hj : ∑ g ∈ J, ((sectionOf P f g).card:ℝ)^2 ≤ m * ((P.card:ℝ)*t) := by
    have hj' : ∑ g ∈ J, (sectionOf P f g).card^2 ≤ m * (P.card*t) :=
      bad_sums (G:=G) J ht a ha (fun x hx => hker (Submodule.subset_span ⟨x,hx,rfl⟩))
        (fun g h => lt_of_not_ge (mem_filter.mp h).2) (fun g h => hm g (mem_filter.mp h).1)
    exact_mod_cast hj'
  rw [← sum_filter_add_sum_filter_not U d]
  exact add_le_add hi hj

set_option maxHeartbeats 2000000 in
def join (f : ℂ → ℂ) (p : Segment) := Motion.ofPair (p,(f p.1,f p.2))

set_option maxHeartbeats 2000000 in
theorem join_hits {p : Segment} (h : p ∈ P.offDiag) (f : ℂ → ℂ) :
    p ∈ (sectionOf P f (join f p)).offDiag := by
  obtain ⟨hx,hy,hxy⟩ := mem_offDiag.mp h
  exact mem_offDiag.mpr ⟨mem_section.mpr ⟨hx,Motion.first (p,(f p.1,f p.2))⟩,
    mem_section.mpr ⟨hy,Motion.second (z:=(p,(f p.1,f p.2))) (vec_ne_zero h)⟩,hxy⟩

set_option maxHeartbeats 2000000 in
theorem rich_pairs (hp : P.Nonempty) (ht : 0 < t)
    (hm : ∀ g, (sectionOf P f g).card ≤ m) :
    (((P.offDiag.filter fun p => 8*t ≤ (sectionOf P f (join f p)).card).card):ℝ) ≤
      192 * P.card^2 / t + m * ((P.card:ℝ)*t) := by
  let S := P.offDiag.filter fun p => 8*t ≤ (sectionOf P f (join f p)).card
  let U := S.image (join f)
  have hu (g) (hg : g ∈ U) : 8*t ≤ (sectionOf P f g).card := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hg
    exact (mem_filter.mp hp).2
  apply le_trans _ (rich_lines hp ht U hu (fun g _ => hm g))
  rw [card_eq_sum_card_fiberwise (s:=S) (t:=U) (f:=join f)
    (fun _ h => mem_image_of_mem _ h),Nat.cast_sum]
  apply sum_le_sum
  intro g _
  have he : S.filter (fun p => join f p = g) ⊆ (sectionOf P f g).offDiag := by
    intro p h
    obtain ⟨hp,rfl⟩ := mem_filter.mp h
    exact join_hits (mem_filter.mp hp).1 f
  have hc := card_le_card he
  rw [offDiag_card] at hc
  exact_mod_cast hc.trans (show _ ≤ (sectionOf P f g).card^2 by rw [sq]; omega)

end Erdos89.Beck
end
end


/- FullCut -/
section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology ComplexConjugate

namespace Erdos89.Shade

variable {x y : ℂ} {r u v a b : ℝ} {z : ℝ × ℝ} {E : Finset ℂ}

open Finset Spin

variable {S : Finset Segment} {d : ℕ}

set_option maxHeartbeats 2000000 in
def wedge (v w : ℂ) : ℝ := v.im*w.re - v.re*w.im
set_option maxHeartbeats 2000000 in
def Tube (p : Segment) (x : ℂ) (b : ℝ) : Prop :=
  |wedge (vec p) (x - p.1)| ≤ b * ‖vec p‖

set_option maxHeartbeats 2000000 in
def massStrip (E : Finset ℂ) (p : Segment) (b : ℝ) :=
  (E.filter fun x => Tube p x b).card

set_option maxHeartbeats 2000000 in
def Thick (E : Finset ℂ) (r a : ℝ) (p : Segment) : Prop :=
  p ∈ E.offDiag ∧ (E.card:ℝ) * (4*r) ≤ a * massStrip E p (r/8)

set_option maxHeartbeats 2000000 in
theorem tube_mark {p : Segment} (hr : 0 < r) (ha : r ≤ a)
    (ht : Thick E r a p) (h : |(vec p).re| ≤ |(vec p).im|) :
    ∃ w, Mark E r a p.1 p.2 w := by
  have hm := (Complex.norm_le_abs_re_add_abs_im (vec p)).trans
    (show _ ≤ 2*|(vec p).im| by linarith only [h])
  have hp : 0 < |(vec p).im| := by linarith [norm_pos_iff.mpr (vec_ne_zero ht.1)]
  let t := -(vec p).re/(vec p).im
  let w : Param := (t,-(p.1.re+t*p.1.im))
  have he (x : ℂ) : proj x w * (vec p).im = wedge (vec p) (x - p.1) := by
    simp only [proj,w,t,wedge,Complex.sub_re,Complex.sub_im]
    field_simp [abs_pos.mp hp]
    ring
  have hx : proj p.1 w = 0 := by simp [proj,w]
  have hy : proj p.2 w = 0 := (mul_eq_zero.mp (show proj p.2 w * (vec p).im = 0 by
    rw [he]; unfold wedge vec; ring)).resolve_right (abs_pos.mp hp)
  have hu := mem_offDiag.mp ht.1
  refine ⟨w,?_,mem_filter.mpr ⟨hu.1,by rw [hx,abs_zero]; positivity⟩,
    mem_filter.mpr ⟨hu.2.1,by rw [hy,abs_zero]; positivity⟩,ht.2.trans ?_⟩
  · change |t| ≤ 1
    unfold t
    rw [abs_div,abs_neg,div_le_iff₀ hp,one_mul]
    exact h
  · apply mul_le_mul_of_nonneg_left _ (hr.trans_le ha).le
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hx,?_⟩
    apply le_of_mul_le_mul_right _ hp
    rw [← abs_mul, he]
    exact hx'.trans (by nlinarith only [mul_le_mul_of_nonneg_left hm hr.le])

set_option maxHeartbeats 2000000 in
def turn (p : Segment) : Segment := (p.1 * Complex.I,p.2 * Complex.I)

set_option maxHeartbeats 2000000 in
theorem turn_inj : Function.Injective turn := fun _ _ h => Prod.ext
  (mul_right_cancel₀ Complex.I_ne_zero (Prod.mk.inj h).1)
  (mul_right_cancel₀ Complex.I_ne_zero (Prod.mk.inj h).2)

set_option maxHeartbeats 2000000 in
theorem turn_thick {p : Segment} (hr : 0 < r) (ha : r ≤ a) (ht : Thick E r a p) :
    Thick (E.image (· * Complex.I)) r a (turn p) := by
  have hi : Function.Injective (fun x : ℂ => x*Complex.I) :=
    fun _ _ => mul_right_cancel₀ Complex.I_ne_zero
  obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp ht.1
  refine ⟨mem_offDiag.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hy,hi.ne hn⟩,?_⟩
  rw [card_image_of_injective _ hi]
  apply ht.2.trans
  apply mul_le_mul_of_nonneg_left _ (hr.trans_le ha).le
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn _ _ hi.injOn
  intro x h
  obtain ⟨hx,he⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨mem_image_of_mem _ hx,?_⟩
  change Tube (turn p) (x*Complex.I) _
  have ev : vec (turn p) = vec p * Complex.I := (sub_mul ..).symm
  unfold Tube
  rw [ev,norm_mul,Complex.norm_I,mul_one,
    show x*Complex.I - (turn p).1 = (x-p.1)*Complex.I by rw [sub_mul]; rfl,
    show wedge (vec p * Complex.I) ((x-p.1)*Complex.I) = wedge (vec p) (x-p.1) by
      simp only [wedge,Complex.mul_I_re,Complex.mul_I_im]; ring]
  exact he

end Erdos89.Shade

end

noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology ComplexConjugate

namespace Erdos89.Shade

variable {x y : ℂ} {r u v a b : ℝ} {z : ℝ × ℝ} {E : Finset ℂ}

open Finset Spin

variable {S : Finset Segment} {d : ℕ}

set_option maxHeartbeats 2000000 in
def energy (E : Finset ℂ) (r a : ℝ) :=
  ∑ x ∈ E, ∑ y ∈ E, toll a (max r ‖y-x‖)

set_option maxHeartbeats 2000000 in
theorem turn_energy (E : Finset ℂ) (r a : ℝ) :
    energy (E.image (· * Complex.I)) r a = energy E r a := by
  have hi : Function.Injective (fun x : ℂ => x*Complex.I) :=
    fun _ _ => mul_right_cancel₀ Complex.I_ne_zero
  rw [energy,energy,sum_image hi.injOn]
  apply sum_congr rfl
  intro x _
  rw [sum_image hi.injOn]
  simp only [← sub_mul,norm_mul,Complex.norm_I,mul_one]

set_option maxHeartbeats 2000000 in
theorem thick_cost (hr : 0 < r) (hr' : r ≤ 1) (ha : r ≤ a) (he : ∀ x ∈ E, ‖x‖ ≤ 2)
    (ht : ∀ p ∈ S, Thick E r a p) : (S.card:ℝ) ≤ 60000000*energy E r a := by
  let P (p : Segment) := |(vec p).re| ≤ |(vec p).im|
  let A := S.filter P
  let T := S.filter fun p => ¬P p
  have h₁ : (A.card:ℝ) ≤ 30000000*energy E r a := crowded hr hr' ha he
    (fun p hp => tube_mark hr ha (ht p (mem_filter.mp hp).1) (mem_filter.mp hp).2)
  have h₂ : (T.card:ℝ) ≤ 30000000*energy E r a := by
    rw [← turn_energy,← card_image_of_injective _ turn_inj]
    apply crowded hr hr' ha
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      simpa using he x hx
    intro p hp
    obtain ⟨p,hp',rfl⟩ := mem_image.mp hp
    obtain ⟨hp,h⟩ := mem_filter.mp hp'
    apply tube_mark hr ha (turn_thick hr ha (ht _ hp))
    rw [show vec (turn p) = vec p * Complex.I from (sub_mul ..).symm,
      Complex.mul_I_re,Complex.mul_I_im,abs_neg]
    exact le_of_not_ge h
  have eq : A.card + T.card = S.card := card_filter_add_card_filter_not ..
  rw [← eq,Nat.cast_add]
  linarith

set_option maxHeartbeats 2000000 in
theorem toll_nonneg (ha : 0 ≤ a) (hr : 0 < r) : 0 ≤ toll a r := by
  unfold toll; positivity

set_option maxHeartbeats 2000000 in
theorem toll_anti (ha : 0 ≤ a) (hr : 0 < r) (h : r ≤ u) : toll a u ≤ toll a r := by
  unfold toll; gcongr

set_option maxHeartbeats 2000000 in
theorem energy_le (E : Finset ℂ) (hr : 0 < r) (ha : 0 ≤ a) (hv : 0 < v) (h : v ≤ r) :
    energy E r a ≤ (E.card:ℝ) / r + ∑ p ∈ E.offDiag, toll a (max v (lengthOf p)) := by
  let f (p : Segment) := toll a (max r (lengthOf p))
  have e : energy E r a = ∑ p ∈ E ×ˢ E, f p := by
    rw [sum_product,energy]; simp only [f,lengthOf,dist_eq_norm,norm_sub_rev]
  rw [e,← diag_union_offDiag, sum_union (disjoint_diag_offDiag _)]
  apply add_le_add
  · apply le_trans (b := ∑ _ ∈ E.diag, (1:ℝ)/r)
    · apply sum_le_sum
      intro p _
      exact (min_le_left ..).trans (one_div_le_one_div_of_le hr (le_max_left ..))
    rw [sum_const,nsmul_eq_mul,diag_card,mul_one_div]
  · apply sum_le_sum
    intro p _
    exact toll_anti ha (hv.trans_le (le_max_left _ _)) (max_le_max h le_rfl)

end Erdos89.Shade

end

noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology ComplexConjugate

namespace Erdos89.Shade

variable {x y : ℂ} {r u v a b : ℝ} {z : ℝ × ℝ} {E : Finset ℂ}

open Finset Spin

variable {S : Finset Segment} {d : ℕ}

set_option maxHeartbeats 2000000 in
theorem wedge_norm (x y : ℂ) : ‖y*conj x - conj y*x‖ = 2*|wedge x y| := by
  have he : y*conj x - conj y*x = -2*Complex.I*(wedge x y:ℂ) := by
    apply Complex.ext <;> simp [wedge,Complex.mul_re,Complex.mul_im]; ring
  rw [he,norm_mul,norm_mul,norm_neg,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  norm_num

set_option maxHeartbeats 2000000 in
theorem wedge_twist (i : Bool) (x y : ℂ) :
    |wedge (twist i x) (twist i y)| = |wedge x y| := by
  cases i
  · rfl
  simp only [twist,if_true]
  rw [show wedge (conj x) (conj y) = -wedge x y by simp [wedge]; ring,abs_neg]

variable {p : Comparison} {P : Finset ℂ} {i : Bool} {m : ℕ}

set_option maxHeartbeats 2000000 in
theorem agree_tube (hr : p ∈ All P) (i : Bool) (x : ℂ) :
    ‖send i (move i p) x - send (!i) (move (!i) p) x‖ * ‖vec p.1‖ =
      2*|wedge (vec p.1) (x-p.1.1)| := by
  let u := (move i p).u
  let v := (move (!i) p).u
  let a := twist i (vec p.1)
  let b := twist i (x-p.1.1)
  have he : u*a = v*conj a := by
    rw [show u*a = vec p.2 from (send_vec i hr).symm,send_vec (!i) hr,twist_neg]
  have hd : send i (move i p) x - send (!i) (move (!i) p) x = u*b-v*conj b := by
    have hm := (send_fst i p).trans (send_fst (!i) p).symm
    simp only [send,Motion.act,twist_neg] at hm ⊢
    dsimp only [u,v,b]
    rw [twist_sub,map_sub]
    linear_combination hm
  have ht : ‖vec p.1‖ = ‖conj a‖ := by simp [a]
  rw [hd,ht,← norm_mul, show (u*b - v*conj b)*conj a = u*(b*conj a - conj b*a) by
    linear_combination conj b * he,norm_mul,show ‖u‖ = 1 from unit_move i hr,one_mul,
    wedge_norm,wedge_twist]

set_option maxHeartbeats 2000000 in
theorem strip_subset (hr : p ∈ All P) (hw : 24/(d:ℝ) ≤ r) :
    strip i P p d ⊆ (dom (!i) P (move (!i) p)).filter fun x => Tube p.1 x (r/8) := by
  intro x hx
  obtain ⟨hm,hc⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hm,?_⟩
  have h : 6/(d:ℝ) ≤ 2*(r/8) := by simp only [div_eq_mul_inv] at hw ⊢; linarith only [hw]
  unfold Tube
  linarith only [agree_tube hr i x,mul_le_mul_of_nonneg_right (hc.trans h) (norm_nonneg (vec p.1))]

set_option maxHeartbeats 2000000 in
theorem thick_of_strip (hr : p ∈ All P) (hw : 24/(d:ℝ) ≤ r) (ha : 0 < a)
    (hm : m ≤ (strip i P p d).card)
    (he : (Spin.freq (!i) P (move (!i) p):ℝ)*(4*r) ≤ a*m) :
    Thick (dom (!i) P (move (!i) p)) r a p.1 := by
  exact ⟨mem_offDiag.mpr ⟨fst_mem _ hr,snd_mem _ hr,(mem_offDiag.mp (mem_comparisons.mp hr).1).2.2⟩,
    he.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hm.trans
      (Finset.card_le_card (strip_subset hr hw)))) ha.le)⟩

end Erdos89.Shade

end

noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Erdos89.Spin

open Wall Motion

variable {i : Bool} {P T : Finset ℂ} {g h : Motion} {x y u s : ℂ}
  {A E : Finset Comparison} {r z : Comparison} {d b B n k' U : ℕ}

variable {v a l C η F : ℝ}

open Shade

set_option maxHeartbeats 2000000 in
def fiber (i : Bool) (A : Finset Comparison) (g : Motion) :=
  A.filter fun r => move i r = g

set_option maxHeartbeats 2000000 in
theorem mem_fiber : r ∈ fiber i A g ↔ r ∈ A ∧ move i r = g := mem_filter

set_option maxHeartbeats 2000000 in
theorem source_fiber (ha : A ⊆ All P) (hi : r ∈ fiber i A g) :
    r.1 ∈ (dom i P g).offDiag := by
  obtain ⟨hr,rfl⟩ := mem_fiber.mp hi
  exact mem_offDiag.mpr ⟨fst_mem i (ha hr),snd_mem i (ha hr),
    (mem_offDiag.mp (mem_comparisons.mp (ha hr)).1).2.2⟩

set_option maxHeartbeats 2000000 in
theorem source_inj (ha : A ⊆ All P) (i : Bool) (g : Motion) :
    Set.InjOn Prod.fst (↑(fiber i A g) : Set Comparison) := by
  intro r hr z hz e
  obtain ⟨hr,he⟩ := mem_fiber.mp hr
  obtain ⟨hz,hg⟩ := mem_fiber.mp hz
  exact move_ext i (ha hr) (ha hz) (he.trans hg.symm) (congrArg Prod.fst e) (congrArg Prod.snd e)

set_option maxHeartbeats 2000000 in
def twin (i : Bool) (g : Motion) (p : Segment) : Segment :=
  (send i g p.1,send i g p.2)

set_option maxHeartbeats 2000000 in
theorem twin_mem {p : Segment} (hp : p ∈ (dom i P g).offDiag) (hg : ‖g.u‖ = 1) :
    (p,twin i g p) ∈ fiber i (All P) g := by
  obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp hp
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  have hm : (p,twin i g p) ∈ All P :=
    mem_comparisons.mpr ⟨mem_offDiag.mpr ⟨hx,hy,hne⟩,mem_offDiag.mpr
      ⟨hx',hy',((Motion.isometry hg).comp (twist_iso i)).injective.ne hne⟩,
      (send_dist _ hg _ _).symm⟩
  exact mem_fiber.mpr ⟨hm, Motion.eq_of_agree ((twist_iso i).injective.ne hne)
    (send_fst i _) (send_snd i hm)⟩

set_option maxHeartbeats 2000000 in
theorem fiber_source (P : Finset ℂ) (i : Bool) (hg : ‖g.u‖ = 1) :
    (fiber i (All P) g).image Prod.fst = (dom i P g).offDiag := by
  ext p
  exact ⟨fun h => by
    obtain ⟨r,hr,rfl⟩ := mem_image.mp h
    exact source_fiber Subset.rfl hr, fun h => mem_image.mpr ⟨_,twin_mem h hg,rfl⟩⟩

set_option maxHeartbeats 2000000 in
theorem fiber_count (P : Finset ℂ) (i : Bool) (hg : ‖g.u‖ = 1) :
    (fiber i (All P) g).card = freq i P g * (freq i P g - 1) := by
  rw [← card_image_iff.mpr (source_inj (P := P) Subset.rfl i g),fiber_source P i hg,
    offDiag_card, Nat.mul_sub, Nat.mul_one, freq]

set_option maxHeartbeats 2000000 in
theorem fiber_sq (P : Finset ℂ) (i : Bool) (hg : ‖g.u‖ = 1) (h : 2 ≤ freq i P g) :
    (freq i P g:ℝ)^2 ≤ 2*(fiber i (All P) g).card := by
  rw [fiber_count P i hg]
  exact_mod_cast (show freq i P g ^ 2 ≤ 2*(freq i P g*(freq i P g-1)) by
    rw [sq]
    nlinarith only [Nat.mul_le_mul_left (freq i P g) (show freq i P g ≤ 2*(freq i P g-1) by omega)])

end Erdos89.Spin

end

noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Erdos89.Spin

open Wall Motion

variable {i : Bool} {P T : Finset ℂ} {g h : Motion} {x y u s : ℂ}
  {A E : Finset Comparison} {r z : Comparison} {d b B n k' U : ℕ}

variable {v a l C η F : ℝ}

open Shade

set_option maxHeartbeats 2000000 in
def tollSum (A : Finset Comparison) (v a : ℝ) :=
  ∑ r ∈ A, toll a (max v (lengthOf r.1))

set_option maxHeartbeats 2000000 in
theorem fiber_toll (P : Finset ℂ) (i : Bool) (hg : ‖g.u‖ = 1) (v a : ℝ) :
    tollSum (fiber i (All P) g) v a =
      ∑ p ∈ (dom i P g).offDiag, toll a (max v (lengthOf p)) := by
  rw [← fiber_source P i hg, sum_image (source_inj (P := P) Subset.rfl i g)]
  rfl

set_option maxHeartbeats 2000000 in
theorem fiberwise_toll (P : Finset ℂ) (i : Bool) (v a : ℝ) :
    ∑ g ∈ (All P).image (move i), tollSum (fiber i (All P) g) v a =
      tollSum (All P) v a :=
  sum_fiberwise_of_maps_to (fun _ hr => mem_image_of_mem (move i) hr) _

set_option maxHeartbeats 2000000 in
theorem unhappy_fiber (ha : A ⊆ All P) (hp : ∀ y ∈ P, ‖y‖ ≤ 2)
    (hv : 0 < v) (hl : 0 < l) (ha' : 0 < a) (hm : l ≤ U)
    (hU : 4*l ≤ a*U) (hb : k'*v ≤ l)
    (hd : (k':ℝ)*(24/d) ≤ l)
    (hA : ∀ r ∈ A, U < (strip i P r d).card ∧ freq (!i) P (move (!i) r) ≤ k')
    (hg : ‖g.u‖ = 1) :
    ((fiber (!i) A g).card:ℝ) ≤ 60000000 *
      (2*((fiber (!i) (All P) g).card:ℝ) / l + tollSum (fiber (!i) (All P) g) v a) := by
  rw [fiber_toll P (!i) hg]
  rcases eq_empty_or_nonempty (fiber (!i) A g) with he|⟨r,hr⟩
  · rw [he,card_empty,Nat.cast_zero]
    have h : 0 ≤ ∑ p ∈ (dom (!i) P g).offDiag, toll a (max v (lengthOf p)) :=
      sum_nonneg fun _ _ => toll_nonneg ha'.le (hv.trans_le (le_max_left ..))
    positivity
  obtain ⟨hr',he⟩ := mem_fiber.mp hr
  let m : ℝ := freq (!i) P g
  have h2 : 2 ≤ freq (!i) P g := he ▸ freq_two (!i) (ha hr')
  have hm' : 0 < m := by dsimp only [m]; positivity
  have hk : m ≤ k' := by
    unfold m; rw [← he]; exact_mod_cast (hA r hr').2
  have h₀ : l ≤ m := hm.trans (Nat.cast_le.mpr (by
    rw [← he]
    exact (hA r hr').1.le.trans (card_filter_le ..)))
  have hv' : v ≤ l/m := (le_div_iff₀ hm').mpr (by nlinarith)
  have hw : 24/(d:ℝ) ≤ l/m := (le_div_iff₀ hm').mpr (by
    nlinarith [show 0 ≤ 24/(d:ℝ) by positivity])
  have hw' : l/m ≤ a := by
    rw [div_le_iff₀ hm']
    have hu : (U:ℝ) ≤ m := by
      unfold m; rw [← he]; exact_mod_cast (hA r hr').1.le.trans (card_filter_le ..)
    nlinarith
  have ht : ∀ p ∈ (fiber (!i) A g).image Prod.fst, Thick (dom (!i) P g) (l/m) a p := by
    intro p hp
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
    obtain ⟨hz,ez⟩ := mem_fiber.mp hz
    have hh : (freq (!i) P (move (!i) z):ℝ)*(4*(l/m)) ≤ a*U := by
      rw [ez,show (freq (!i) P g:ℝ) = m from rfl]
      convert hU using 1; try rfl
      field_simp
    exact ez ▸ thick_of_strip (ha hz) hw ha' (hA z hz).1.le hh
  rw [← card_image_iff.mpr (source_inj ha (!i) g)]
  have he' : ∀ y ∈ dom (!i) P g, ‖y‖ ≤ 2 := fun y hy => hp _ (mem_filter.mp hy).1
  apply (thick_cost (div_pos hl hm') ((div_le_one hm').mpr h₀) hw' he' ht).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (energy_le _ (div_pos hl hm') ha'.le hv hv').trans
  apply add_le_add_left
  change m / (l/m) ≤ _
  rw [div_div_eq_mul_div,← sq]
  exact div_le_div_of_nonneg_right (fiber_sq P _ hg h2) hl.le

end Erdos89.Spin

end

noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Erdos89.Spin

open Wall Motion

variable {i : Bool} {P T : Finset ℂ} {g h : Motion} {x y u s : ℂ}
  {A E : Finset Comparison} {r z : Comparison} {d b B n k' U : ℕ}

variable {v a l C η F : ℝ}

set_option maxHeartbeats 2000000 in
theorem unhappy (ha : A ⊆ All P) (hp : ∀ y ∈ P, ‖y‖ ≤ 2)
    (hv : 0 < v) (hl : 0 < l) (ha' : 0 < a) (hm : l ≤ U)
    (hU : 4*l ≤ a*U) (hb : k'*v ≤ l) (hd : (k':ℝ)*(24/d) ≤ l)
    (hA : ∀ r ∈ A, U < (strip i P r d).card ∧ freq (!i) P (move (!i) r) ≤ k') :
    (A.card:ℝ) ≤ 60000000 * (2*((All P).card:ℝ)/l + tollSum (All P) v a) := by
  let G := (All P).image (move (!i))
  have hu (g : Motion) (hg : g ∈ G) : ‖g.u‖ = 1 := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
    exact unit_move _ hz
  have hf {S : Finset Comparison} (h : S ⊆ All P) :
      (S.card:ℝ) = ∑ g ∈ G, ((fiber (!i) S g).card:ℝ) := by
    exact_mod_cast card_eq_sum_card_fiberwise (s := S) (t := G)
      (f := move (!i)) (fun _ hr => mem_image_of_mem _ (h hr))
  rw [hf ha,hf Subset.rfl, ← fiberwise_toll P (!i), mul_sum,sum_div,
    ← sum_add_distrib, mul_sum]
  exact sum_le_sum fun g hg => unhappy_fiber ha hp hv hl ha' hm hU hb hd hA (hu g hg)

set_option maxHeartbeats 2000000 in
def Cuts (C : ℕ) : Prop :=
  ∀ {P : Finset ℂ} {A : Finset Comparison} {i : Bool} {d b B U n : ℕ}, P.card ≤ n →
    (∀ y ∈ P, ‖y‖ ≤ 1) → 0 < d → b*d ≤ n → U ≤ b → CutSet A P i d b B U →
    A.card ≤ C*(B+1)*(Nat.log 2 U+1)*n^3

set_option maxHeartbeats 2000000 in
theorem cuts : ∃ C, Cuts C := strip_cut

set_option maxHeartbeats 2000000 in
theorem Cuts.double {D : ℕ} (hD : Cuts D) (ha : A ⊆ All P) (hn : P.card ≤ n)
    (hp : ∀ y ∈ P, ‖y‖ ≤ 1) (hv : 0 < v) (hl : 0 < l) (ha' : 0 < a) (hm : l ≤ U)
    (hU : 4*l ≤ a*U) (hb : k'*v ≤ l) (hd : (k':ℝ)*(24/d) ≤ l)
    (hd' : 0 < d) (hbd : b*d ≤ n) (hu : U ≤ b)
    (hc : ∀ r ∈ A, LineCap P B r.1)
    (h : ∀ r ∈ A, freq i P (move i r) ≤ b ∧ freq (!i) P (move (!i) r) ≤ k') :
    (A.card:ℝ) ≤ (D:ℝ)*(B+1)*((Nat.log 2 U:ℝ)+1)*n^3 +
      60000000 * (2*((All P).card:ℝ)/l + tollSum (All P) v a) := by
  let T (r : Comparison) := (strip i P r d).card ≤ U
  have hT : CutSet (A.filter T) P i d b B U :=
    ⟨(filter_subset ..).trans ha,fun r hr => hc r (mem_filter.mp hr).1,
      fun r hr => (h r (mem_filter.mp hr).1).1,fun _ hr => (mem_filter.mp hr).2⟩
  rw [← card_filter_add_card_filter_not (s:=A) T,Nat.cast_add]
  apply add_le_add
  · exact_mod_cast hD hn hp hd' hbd hu hT
  · exact unhappy (i := i) ((filter_subset ..).trans ha) (fun y hy => (hp y hy).trans (by norm_num))
      hv hl ha' hm hU hb hd fun r hr =>
        ⟨lt_of_not_ge (mem_filter.mp hr).2,(h r (mem_filter.mp hr).1).2⟩

end Erdos89.Spin

end
end
