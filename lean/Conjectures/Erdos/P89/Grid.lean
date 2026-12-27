import Mathlib
import Conjectures.Erdos.P89.Support

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- Cap -/
section
noncomputable section
open Real

namespace Erdos89

structure Cap (x a : ℝ) : Prop where
  nonneg : 0 ≤ x
  le : x ≤ exp a

namespace Cap
variable {x y a b c : ℝ}

set_option maxHeartbeats 2000000 in
theorem mono (h : Cap x a) (ha : a ≤ b) : Cap x b := ⟨h.nonneg,h.le.trans (exp_le_exp.mpr ha)⟩

set_option maxHeartbeats 2000000 in
theorem lt (h : Cap x a) (ha : a < b) : x < exp b := h.le.trans_lt (exp_lt_exp.mpr ha)

set_option maxHeartbeats 2000000 in
theorem out (h : Cap x a) (ha : a ≤ b) : x ≤ exp b := (h.mono ha).le

set_option maxHeartbeats 2000000 in
theorem unit (x : ℝ) : Cap (exp x) x := ⟨(exp_pos x).le,le_rfl⟩

set_option maxHeartbeats 2000000 in
theorem one : Cap 1 0 := ⟨zero_le_one,by simp⟩

set_option maxHeartbeats 2000000 in
theorem small (hx : 0 ≤ x) (hx' : x ≤ 10^24) : Cap x 100 := by
  refine ⟨hx,hx'.trans ?_⟩
  calc
    (10:ℝ)^24 ≤ 2^100 := by norm_num
    _ ≤ exp 1 ^ 100 := pow_le_pow_left₀ (by norm_num)
      (by linarith [Real.exp_one_gt_d9]) _
    _ = exp 100 := by rw [← Real.exp_nat_mul];norm_num

set_option maxHeartbeats 2000000 in
theorem mul (hx : Cap x a) (hy : Cap y b) : Cap (x*y) (a+b) :=
  ⟨mul_nonneg hx.nonneg hy.nonneg, (mul_le_mul hx.le hy.le hy.nonneg (exp_pos _).le).trans_eq
    (exp_add _ _).symm⟩

set_option maxHeartbeats 2000000 in
theorem pow (hx : Cap x a) (n : ℕ) : Cap (x^n) (n*a) :=
  ⟨pow_nonneg hx.nonneg _, (pow_le_pow_left₀ hx.nonneg hx.le n).trans_eq (exp_nat_mul _ _).symm⟩

set_option maxHeartbeats 2000000 in
theorem neg (a : ℝ) : Cap (exp a)⁻¹ (-a) := by rw [← exp_neg];exact unit _

set_option maxHeartbeats 2000000 in
theorem div (hx : Cap x a) (b : ℝ) : Cap (x / exp b) (a-b) := by
  rw [div_eq_mul_inv,sub_eq_add_neg]
  exact hx.mul (neg b)

set_option maxHeartbeats 2000000 in
theorem div_pow (hx : Cap x a) (b : ℝ) (n : ℕ) : Cap (x / exp b ^ n) (a-n*b) := by
  rw [← Real.exp_nat_mul]
  exact hx.div _

set_option maxHeartbeats 2000000 in
theorem sqrt (hx : Cap x a) : Cap (√x) (a/2) :=
  ⟨Real.sqrt_nonneg _, (Real.sqrt_le_sqrt hx.le).trans_eq (Real.exp_half _).symm⟩

set_option maxHeartbeats 2000000 in
theorem add (hx : Cap x a) (hy : Cap y b) : Cap (x+y) (max a b+1) := by
  refine ⟨add_nonneg hx.nonneg hy.nonneg,?_⟩
  apply (add_le_add (hx.mono (le_max_left a b)).le (hy.mono (le_max_right a b)).le).trans
  rw [← mul_two,Real.exp_add]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.exp_one_gt_d9]) (exp_pos _).le

set_option maxHeartbeats 2000000 in
theorem ceil (hx : Cap x a) (ha : 0 ≤ a) : Cap (⌈x⌉₊:ℝ) (a+1) := by
  have h := hx.add one
  rw [max_eq_left ha] at h
  exact ⟨Nat.cast_nonneg _,(Nat.ceil_lt_add_one hx.nonneg).le.trans h.le⟩

end Cap





end Erdos89
end
end


/- Partition -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Motion

variable {ι : Type*} [DecidableEq ι] {C H δ D : ℝ}
    {P : Finset ℂ} {G : Finset Motion} {E : Finset Segment} {g : Motion}

set_option maxHeartbeats 2000000 in
def loadPart (P : Finset ℂ) (H : ℝ) (E : Finset Segment) :=
  Real.sqrt E.card + 2*(P.card/H)

set_option maxHeartbeats 2000000 in
def largePart (P : Finset ℂ) (H : ℝ) (E : Finset Segment) (g : Motion) :=
  if H ≤ pop E g then pop E g ^ 2 / loadPart P H E else 0

set_option maxHeartbeats 2000000 in
theorem load_pos (hp : 0 < P.card) (hH : 2 ≤ H) (E : Finset Segment) :
    0 < loadPart P H E := by
  have h : 0 < H := by linarith
  unfold loadPart
  positivity

set_option maxHeartbeats 2000000 in
theorem SparseCount.large_bound (hC : SparseCount C) (hc : 0 ≤ C)
    (hH : 2 ≤ H) (hp : 0 < P.card)
    (hg : ∀ g ∈ G, Middle P H g) (he : E ⊆ P ×ˢ P) :
    ∑ g ∈ G, largePart P H E g ≤ 16*C*L P.card * E.card := by
  unfold largePart
  rw [← sum_filter,← sum_div,div_le_iff₀ (load_pos hp hH E)]
  exact (hC.middle_high hc hH (fun _ hx => hg _ (mem_filter.mp hx).1) he
    (fun _ hx => (mem_filter.mp hx).2)).trans_eq (by unfold loadPart; ring)

set_option maxHeartbeats 2000000 in
theorem low_load (hH : 2 ≤ H) (hp : 0 < P.card) (hg : Middle P H g) (h : pop E g < H) :
    pop E g * P.card ≤ loadPart P H E * mass P g := by
  have h₁ : 0 < H := by linarith
  calc
    _ ≤ H * P.card := mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg _)
    _ = (P.card/H) * H^2 := by field_simp
    _ ≤ _ := mul_le_mul (by unfold loadPart; linarith [Real.sqrt_nonneg (E.card:ℝ),
      show 0 ≤ (P.card:ℝ)/H by positivity]) hg.2.1 (sq_nonneg _) (load_pos hp hH _).le

set_option maxHeartbeats 2000000 in
theorem part_moment {I J : Finset ι} (A : ι → Finset Segment)
    (hH : 2 ≤ H) (hp : 0 < P.card) (hg : Middle P H g)
    (hs : I ⊆ J)
    (hb : ∑ i ∈ I, loadPart P H (A i) ≤ D*P.card) (hd : 0 ≤ D) :
    (∑ i ∈ I, pop (A i) g)^2 ≤
      2*(D*mass P g)^2 + 2*(D*P.card)*∑ i ∈ J, largePart P H (A i) g := by
  let R := I.filter fun i => H ≤ pop (A i) g
  let S := I.filter fun i => ¬ H ≤ pop (A i) g
  have hw : ∀ B ⊆ I, ∑ i ∈ B, loadPart P H (A i) ≤ D*P.card := by
    intro B h
    exact (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => (load_pos hp hH _).le)).trans hb
  have hl : ∑ i ∈ S, pop (A i) g ≤ D*mass P g := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < P.card by positivity)
    rw [sum_mul]
    apply (sum_le_sum fun _ hi => low_load hH hp hg (lt_of_not_ge (mem_filter.mp hi).2)).trans
    rw [← sum_mul,mul_right_comm D]
    exact mul_le_mul_of_nonneg_right (hw S (filter_subset _ _)) (mass_nonneg ..)
  have hn (i) : 0 ≤ largePart P H (A i) g := by
    unfold largePart
    split
    · exact div_nonneg (sq_nonneg _) (load_pos hp hH _).le
    exact le_rfl
  have hu : (∑ i ∈ R, pop (A i) g)^2 ≤ (D*P.card)*∑ i ∈ J, largePart P H (A i) g := by
    rcases eq_empty_or_nonempty R with he|he
    · rw [he,sum_empty,zero_pow (by decide)]
      exact mul_nonneg (by positivity) (sum_nonneg fun i _ => hn i)
    have h₁ := sq_sum_div_le_sum_sq_div R (fun i => pop (A i) g)
      (g:=fun i => loadPart P H (A i)) (fun _ _ => load_pos hp hH _)
    have h₂ : 0 < ∑ i ∈ R, loadPart P H (A i) :=
      sum_pos (fun _ _ => load_pos hp hH _) he
    apply ((div_le_iff₀ h₂).mp h₁).trans
    rw [mul_comm]
    apply mul_le_mul (hw R (filter_subset _ _)) _ _
      (mul_nonneg hd (Nat.cast_nonneg _))
    · apply le_trans _ (sum_le_sum_of_subset_of_nonneg ((show R ⊆ I from filter_subset _ _).trans hs)
        (fun i _ _ => hn i))
      exact sum_le_sum fun i hi => by rw [largePart,if_pos (mem_filter.mp hi).2]
    exact sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (load_pos hp hH _).le
  rw [← sum_filter_add_sum_filter_not I (fun i => H ≤ pop (A i) g)]
  change ((∑ i ∈ R, pop (A i) g) + ∑ i ∈ S, pop (A i) g)^2 ≤ _
  have hl' := pow_le_pow_left₀ (sum_nonneg (s:=S) (fun i _ => pop_nonneg (A i) g)) hl 2
  linarith [sq_nonneg ((∑ i ∈ R, pop (A i) g) - ∑ i ∈ S, pop (A i) g)]

set_option maxHeartbeats 2000000 in
def part (E : Finset Segment) (f : Segment → ι) (i : ι) := E.filter fun x => f x = i

set_option maxHeartbeats 2000000 in
theorem pop_decomp (E : Finset Segment) (f : Segment → ι) (g : Motion) :
    pop E g = ∑ i ∈ (matchesOf E g).image f, pop (part E f i) g := by
  have hh (i) : matchesOf (part E f i) g = (matchesOf E g).filter fun x => f x = i := by
    ext x
    simp [part,mem_matchesOf,and_assoc,and_left_comm,and_comm]
  simp_rw [pop,hh]
  rw [← Nat.cast_sum,← card_eq_sum_card_fiberwise (fun _ hx => mem_image_of_mem _ hx)]

set_option maxHeartbeats 2000000 in
theorem SparseCount.partition (hC : SparseCount C) (hc : 0 ≤ C)
    (hH : 2 ≤ H) (hp : 0 < P.card)
    (hg : ∀ g ∈ G, Middle P H g) (he : E ⊆ P ×ˢ P)
    (f : Segment → ι) (hd : 0 ≤ D) (hd' : D ≤ 1)
    (hb : ∀ g ∈ G, ∑ i ∈ (matchesOf E g).image f, loadPart P H (part E f i) ≤ D*P.card) :
    ∑ g ∈ G, pop E g ^ 2 ≤ 64*D*C*L P.card*P.card^3 := by
  let J := E.image f
  have hh (g) (h : g ∈ G) : pop E g ^ 2 ≤ 2*(D*mass P g)^2 +
      2*(D*P.card)*∑ i ∈ J, largePart P H (part E f i) g := by
    rw [pop_decomp E f]
    exact part_moment _ hH hp (hg _ h) (image_mono f (filter_subset _ _)) (hb _ h) hd
  apply (sum_le_sum hh).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_comm (s:=G) (t:=J)]
  have hq := hC.second hc (fun g h => (hg g h).unit)
    (fun g h => (show 2 ≤ H^2 by nlinarith).trans (hg g h).2.1)
  have hl := log_scale_nonneg P.card
  have hs : (∑ i ∈ J, ∑ g ∈ G, largePart P H (part E f i) g) ≤
      16*C*L P.card * (P.card:ℝ)^2 := by
    apply (sum_le_sum fun i _ => hC.large_bound hc hH hp hg
      (show part E f i ⊆ P ×ˢ P from (filter_subset _ _).trans he)).trans
    rw [← mul_sum,← Nat.cast_sum]
    unfold part
    rw [← card_eq_sum_card_fiberwise (show ∀ a ∈ E, f a ∈ J from fun _ hx => mem_image_of_mem _ hx)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact_mod_cast (card_le_card he).trans_eq (by rw [card_product,sq])
  simp_rw [mul_pow D,← mul_sum]
  have hu := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*(D*P.card) by positivity)
  have hv := mul_le_mul (show D^2 ≤ D by nlinarith) hq
    (sum_nonneg (fun _ _ => sq_nonneg _)) hd
  linarith

end Erdos89.Motion
end
end


/- ManyMarks -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Motion

variable {ι : Type*} [DecidableEq ι] {C H δ D : ℝ}
    {P : Finset ℂ} {G : Finset Motion} {E : Finset Segment} {g : Motion}

omit [DecidableEq ι] in
set_option maxHeartbeats 2000000 in
theorem enumerate_marks [Nonempty ι] {m : ℕ} (I : Finset ι) (hi : I.card ≤ m) :
    ∃ f : Fin m → ι, ∀ i ∈ I, ∃ j, f j = i := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (Fin m) by simpa)
  by_cases hn : I.Nonempty
  · have : Nonempty I := hn.to_subtype
    exact ⟨fun j => (Function.invFun e j).val,fun i h =>
      ⟨e ⟨i,h⟩,congrArg Subtype.val (Function.leftInverse_invFun e.injective ⟨i,h⟩)⟩⟩
  exact ⟨fun _ => Classical.arbitrary _,fun i h => (hn ⟨i,h⟩).elim⟩

variable {S : Finset Comparison}
set_option maxHeartbeats 2000000 in
def seen (S : Finset Comparison) (f : Segment → ι) (g : Motion) :=
  (S.filter fun x => ofPair x = g).image (f ∘ left)

set_option maxHeartbeats 2000000 in
theorem SparseCount.many_marks [Nonempty ι] (hC : SparseCount C) (hc : 0 ≤ C)
    (hH : 2 ≤ H) (hs : S ⊆ all P) (hg : ∀ z ∈ S, Middle P H (ofPair z))
    (f : Segment → ι) {m : ℕ} (hm : ∀ g, (seen S f g).card ≤ m)
    (hd : 1/H ≤ δ^2) (hd' : 0 ≤ δ)
    (he : ∀ x ∈ S, ((part (P ×ˢ P) f (f (left x))).card:ℝ) ≤ (δ^2*P.card)^2) :
    (S.card:ℝ) ≤ m * (32*δ*C*P.card^3*L P.card) := by
  choose F hF using fun g => enumerate_marks (seen S f g) (hm g)
  let R := fun j => S.filter fun x => F (ofPair x) j = f (left x)
  let E := part (P ×ˢ P) f
  let I := S.image (f ∘ left)
  have hi : ∑ i ∈ I, (E i).card ≤ P.card^2 := by
    have hh : I ⊆ (P ×ˢ P).image f := by
      intro i hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      exact mem_image_of_mem f (mem_matchesOf.mp (left_mem (hs hx))).1
    apply (sum_le_sum_of_subset_of_nonneg hh (fun _ _ _ => Nat.zero_le _)).trans
    unfold E part
    rw [← card_eq_sum_card_fiberwise (fun _ hx => mem_image_of_mem _ hx),card_product,sq]
  have hr (j : Fin m) : ((R j).card:ℝ) ≤ 32*δ*C*P.card^3*L P.card := by
    refine hC.marked hc hH ((filter_subset _ _).trans hs) (fun _ hx => hg _ (mem_filter.mp hx).1)
      E (fun _ _ => filter_subset _ _) (fun g => F g j) ?_ hi hd hd' ?_
    · intro x hx
      obtain ⟨hx',h⟩ := mem_filter.mp hx
      rw [h]
      exact ⟨mem_image_of_mem (f ∘ left) hx',mem_filter.mpr
        ⟨(mem_matchesOf.mp (left_mem (hs hx'))).1,rfl⟩⟩
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact he _ hx
  have ht : S ⊆ univ.biUnion R := by
    intro x hx
    have hi : f (left x) ∈ seen S f (ofPair x) :=
      mem_image_of_mem (f ∘ left) (mem_filter.mpr ⟨hx,rfl⟩)
    obtain ⟨j,hj⟩ := hF _ _ hi
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨hx,hj⟩⟩
  apply (Nat.cast_le.mpr ((card_le_card ht).trans card_biUnion_le)).trans
  rw [Nat.cast_sum]
  apply (sum_le_sum fun j _ => hr j).trans_eq
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]

end Erdos89.Motion
end
end


/- Net -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

set_option maxHeartbeats 2000000 in
def ball (P : Finset ℂ) (z : ℂ → ℂ) (x : ℂ) (r : ℝ) :=
  P.filter fun y => dist (z x) (z y) ≤ r

set_option maxHeartbeats 2000000 in
theorem quantile {α : Type*} (A : Finset α) (f : α → ℝ)
    {u : ℝ} (hp : 0 < u) (ha : u ≤ A.card) :
    ∃ x ∈ A, u ≤ ((A.filter fun y => f y ≤ f x).card:ℝ) ∧
      ((A.filter fun y => f y < f x).card:ℝ) < u := by
  have hn := card_pos.mp (Nat.cast_pos.mp (hp.trans_le ha))
  let B := A.filter fun x => u ≤ ((A.filter fun y => f y ≤ f x).card:ℝ)
  have hb : B.Nonempty := by
    obtain ⟨x,hx,hm⟩ := exists_max_image A f hn
    refine ⟨x,mem_filter.mpr ⟨hx,?_⟩⟩
    rwa [filter_true_of_mem hm]
  obtain ⟨x,hx,hm⟩ := exists_min_image B f hb
  obtain ⟨hx',hu⟩ := mem_filter.mp hx
  refine ⟨x,hx',hu,?_⟩
  by_contra! hs
  obtain ⟨y,hy,ht⟩ := exists_max_image _ f (card_pos.mp (Nat.cast_pos.mp (hp.trans_le hs)))
  obtain ⟨hy',hxy⟩ := mem_filter.mp hy
  refine hxy.not_ge (hm _ (mem_filter.mpr ⟨hy',hs.trans (Nat.cast_le.mpr (card_le_card ?_))⟩))
  exact fun a ha => mem_filter.mpr ⟨(mem_filter.mp ha).1,ht a ha⟩

structure Radii (P : Finset ℂ) (z : ℂ → ℂ) (ρ : ℝ) (r : ℂ → ℝ) : Prop where
  pos : ∀ x ∈ P, 0 ≤ r x
  large : ∀ x ∈ P, ρ * P.card ≤ ((ball P z x (r x)).card:ℝ)
  small : ∀ x ∈ P, ((P.filter fun y => dist (z x) (z y) < r x).card:ℝ) ≤ ρ * P.card

set_option maxHeartbeats 2000000 in
theorem get_radii (z : ℂ → ℂ) (hp : 0 < P.card) (hr : 0 < ρ) (hr' : ρ ≤ 1) :
    ∃ r, Radii P z ρ r := by
  have h (x) := quantile P (fun y => dist (z x) (z y)) (show 0 < ρ * P.card by positivity)
    (mul_le_of_le_one_left (Nat.cast_nonneg _) hr')
  choose f hf using h
  exact ⟨fun x => dist (z x) (z (f x)),fun _ _ => dist_nonneg,
    fun x _ => (hf x).2.1,fun x _ => (hf x).2.2.le⟩

variable {r : ℂ → ℝ}

set_option maxHeartbeats 2000000 in
theorem Radii.pack (h : Radii P z ρ r) (S : Finset ℂ) (hs : S ⊆ P)
    (R : Finset ℂ) (hb : ∀ x ∈ S, ball P z x (r x) ⊆ R) :
    ∃ A ⊆ S, (A.card:ℝ) * (ρ * P.card) ≤ R.card ∧
      ∀ y ∈ S, ∃ x ∈ A, dist (z x) (z y) ≤ 2 * r y := by
  induction S using Finset.strongInductionOn generalizing R with
  | _ S ih =>
    rcases eq_empty_or_nonempty S with h₀|hn
    · exact ⟨∅,empty_subset _,by simp,by simp [h₀]⟩
    obtain ⟨x,hx,hm⟩ := exists_min_image S r hn
    let D := ball P z x (r x)
    let T := S.filter fun y => 2 * r y < dist (z x) (z y)
    have ht : T ⊆ S := filter_subset _ _
    have hx' : x ∉ T := by
      intro he
      have hh := (mem_filter.mp he).2
      rw [dist_self] at hh
      linarith [h.pos x (hs hx)]
    have ht' : T ⊂ S := ⟨ht,fun he => hx' (he hx)⟩
    have hs' : ∀ y ∈ T, ball P z y (r y) ⊆ R \ D := by
      intro y hy t ht'
      refine mem_sdiff.mpr ⟨hb y (ht hy) ht',?_⟩
      intro he
      have hh := (mem_filter.mp hy).2
      linarith [dist_triangle_right (z x) (z y) (z t),(mem_filter.mp he).2,
        (mem_filter.mp ht').2,hm y (ht hy)]
    obtain ⟨A,ha,hc,hh⟩ := ih T ht' (ht.trans hs) _ hs'
    refine ⟨insert x A,insert_subset hx (ha.trans ht),?_,?_⟩
    · rw [card_insert_of_notMem (fun hx => hx' (ha hx)),Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      apply (add_le_add hc (h.large _ (hs hx))).trans_eq
      rw [← Nat.cast_add,card_sdiff_add_card_eq_card (hb x hx)]
    intro y hy
    by_cases he : y ∈ T
    · obtain ⟨a,ha,hb⟩ := hh y he
      exact ⟨a,mem_insert_of_mem ha,hb⟩
    exact ⟨x,mem_insert_self _ _,le_of_not_gt (fun hu => he (mem_filter.mpr ⟨hy,hu⟩))⟩

set_option maxHeartbeats 2000000 in
theorem Radii.net (h : Radii P z ρ r) (hp : 0 < P.card) :
    ∃ A ⊆ P, (A.card:ℝ)*ρ ≤ 1 ∧ ∀ y ∈ P, ∃ x ∈ A, dist (z x) (z y) ≤ 2*r y := by
  obtain ⟨A,ha,hc,hh⟩ := h.pack P Subset.rfl P (fun x _ => filter_subset _ _)
  refine ⟨A,ha,?_,hh⟩
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < P.card by positivity)
  rw [mul_assoc,one_mul]
  exact hc

end Erdos89.Scale
end
end


/- LightBins -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

set_option maxHeartbeats 2000000 in
def length (z : ℂ → ℂ) (p : Segment) := dist (z p.1) (z p.2)

set_option maxHeartbeats 2000000 in
def bin (x : ℝ) : ℤ := ⌊log x⌋

set_option maxHeartbeats 2000000 in
theorem bin_near {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h₁ : x ≤ 8*y) (h₂ : y ≤ 8*x) : |bin x - bin y| ≤ 9 := by
  have hh : log 8 ≤ 8 := log_le_self (by norm_num)
  have h₃ := log_le_log hx h₁
  have h₄ := log_le_log hy h₂
  rw [log_mul (by norm_num) hy.ne'] at h₃
  rw [log_mul (by norm_num) hx.ne'] at h₄
  suffices |((⌊log x⌋ - ⌊log y⌋:ℤ):ℝ)| ≤ 9 by exact_mod_cast this
  rw [Int.cast_sub,abs_le]
  constructor <;> linarith [Int.floor_le (log x),Int.lt_floor_add_one (log x),
    Int.floor_le (log y),Int.lt_floor_add_one (log y)]

set_option maxHeartbeats 2000000 in
theorem bin_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |bin (x*y) - bin x - bin y| ≤ 2 := by
  suffices |((⌊log (x*y)⌋ - ⌊log x⌋ - ⌊log y⌋:ℤ):ℝ)| ≤ 2 by exact_mod_cast this
  rw [log_mul hx.ne' hy.ne',Int.cast_sub,Int.cast_sub,abs_le]
  constructor <;> linarith [Int.floor_le (log x),Int.lt_floor_add_one (log x),
    Int.floor_le (log y),Int.lt_floor_add_one (log y),
    Int.floor_le (log x+log y),Int.lt_floor_add_one (log x+log y)]

set_option maxHeartbeats 2000000 in
def Light (P : Finset ℂ) (f : ℂ → ℤ) (δ : ℝ) (x : ℂ) :=
  freq P f (f x) ≤ δ^4 * P.card

set_option maxHeartbeats 2000000 in
def heavy (P : Finset ℂ) (f : ℂ → ℤ) (δ : ℝ) :=
  (P.image f).filter fun i => δ^4 * P.card < freq P f i

set_option maxHeartbeats 2000000 in
theorem heavy_card (hp : 0 < P.card) (f : ℂ → ℤ) (δ : ℝ) :
    ((heavy P f δ).card:ℝ) * δ^4 ≤ 1 := by
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < P.card by positivity)
  rw [mul_assoc,one_mul,← nsmul_eq_mul,← sum_const]
  apply (sum_le_sum fun i hi => (mem_filter.mp hi).2.le).trans
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => freq_nonneg ..)).trans_eq
    (freq_sum (fun _ h => mem_image_of_mem _ h))

set_option maxHeartbeats 2000000 in
def lightPairs (P : Finset ℂ) (f : ℂ → ℤ) (δ : ℝ) :=
  (P ×ˢ P).filter fun p => Light P f δ p.1

set_option maxHeartbeats 2000000 in
def mark (f : ℂ → ℤ) (p : Segment) : ℤ := f p.2 - f p.1

set_option maxHeartbeats 2000000 in
def slice (P : Finset ℂ) (f : ℂ → ℤ) (δ : ℝ) (i : ℤ) :=
  (lightPairs P f δ).filter fun p => mark f p = i

set_option maxHeartbeats 2000000 in
theorem slice_card (P : Finset ℂ) (f : ℂ → ℤ) (δ : ℝ) (i : ℤ) :
    ((slice P f δ i).card:ℝ) ≤ (δ^2*P.card)^2 := by
  let E := slice P f δ i
  have hs (x) (hx : x ∈ E) := mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1
  have hh (y) : (((E.filter fun p => p.2 = y).card):ℝ) ≤ δ^4*P.card := by
    rcases eq_empty_or_nonempty (E.filter fun p => p.2 = y) with he|⟨p,hp⟩
    · rw [he,card_empty,Nat.cast_zero]
      positivity
    obtain ⟨hp',hpy⟩ := mem_filter.mp hp
    have hl : Light P f δ p.1 := (mem_filter.mp (mem_filter.mp hp').1).2
    apply le_trans _ hl
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn Prod.fst
    · intro a ha
      obtain ⟨ha',hay⟩ := mem_filter.mp ha
      refine mem_filter.mpr ⟨(hs _ ha').1,?_⟩
      have he := (mem_filter.mp ha').2.trans (mem_filter.mp hp').2.symm
      unfold mark at he
      rw [hay,hpy] at he
      exact sub_right_injective he
    intro a ha b hb hab
    exact Prod.ext hab ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  rw [card_eq_sum_card_fiberwise (s:=E) (t:=P) (f:=Prod.snd) (fun x hx => (hs x hx).2),Nat.cast_sum]
  apply (sum_le_sum (fun y _ => hh y)).trans_eq
  rw [sum_const,nsmul_eq_mul]
  ring

end Erdos89.Scale
end
end


/- LightPairs -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

structure Coordinate (P : Finset ℂ) where
  val : ℂ → ℂ
  inj : Set.InjOn val (P : Set ℂ)
  slope : Motion → ℂ
  rel : ∀ g, ∀ x ∈ matchesOf (P ×ˢ P) g, ∀ y ∈ matchesOf (P ×ˢ P) g,
    val x.2 - val y.2 = slope g * (val x.1 - val y.1)

variable {a : Coordinate P} {x : Comparison} {S : Finset Comparison} {f : ℂ → ℤ}

set_option maxHeartbeats 2000000 in
theorem Coordinate.positive (a : Coordinate P) {p : Segment} (hp : p ∈ P.offDiag) :
    0 < length a.val p := by
  obtain ⟨hx,hy,he⟩ := mem_offDiag.mp hp
  exact dist_pos.mpr (fun eq => he (a.inj hx hy eq))

set_option maxHeartbeats 2000000 in
theorem Coordinate.eq (a : Coordinate P) (hx : x ∈ all P) :
    a.val x.2.1 - a.val x.2.2 = a.slope (ofPair x) * (a.val x.1.1 - a.val x.1.2) :=
  a.rel _ _ (left_mem hx) _ (right_mem hx)

set_option maxHeartbeats 2000000 in
theorem Coordinate.dist (a : Coordinate P) (hx : x ∈ all P) :
    length a.val x.2 = ‖a.slope (ofPair x)‖ * length a.val x.1 := by
  rw [length,length,dist_eq_norm,dist_eq_norm,a.eq hx,norm_mul]

set_option maxHeartbeats 2000000 in
theorem Coordinate.nonzero (a : Coordinate P) (hx : x ∈ all P) :
    0 < ‖a.slope (ofPair x)‖ := by
  have hi := a.positive (mem_comparisons.mp hx).2.1
  rw [a.dist hx] at hi
  exact pos_of_mul_pos_left hi (dist_nonneg)

set_option maxHeartbeats 2000000 in
theorem Coordinate.neg (a : Coordinate P) (hx : x ∈ all P) :
    a.slope (ofPair (opposite x)) = -a.slope (ofPair x) := by
  have h' := a.positive (mem_comparisons.mp hx).1
  unfold length at h'
  apply mul_right_cancel₀ (sub_ne_zero.mpr (dist_pos.mp h'))
  rw [neg_mul,← a.eq hx,neg_sub]
  exact (a.eq (opposite_mem hx)).symm

set_option maxHeartbeats 2000000 in
theorem light_bound (hC : SparseCount C) (hc : 0 ≤ C) (hH : 2 ≤ H)
    (hd : 1/H ≤ δ^2) (hd' : 0 ≤ δ) (hs : S ⊆ all P)
    (hh : ∀ x ∈ S, Middle P H (ofPair x))
    (hl : ∀ x ∈ S, Light P f δ x.1.1)
    (j : Motion → ℤ) (hj : ∀ x ∈ S, mark f (left x) = j (ofPair x)) :
    (S.card:ℝ) ≤ 32 * δ*C*P.card^3*L P.card := by
  let I := (lightPairs P f δ).image (mark f)
  have h (x) (hx : x ∈ S) : left x ∈ lightPairs P f δ :=
    mem_filter.mpr ⟨(mem_matchesOf.mp (left_mem (hs hx))).1,hl x hx⟩
  apply hC.marked hc hH hs hh (I:=I) (slice P f δ)
    (fun _ _ => (filter_subset _ _).trans (filter_subset _ _)) j ?_ ?_ hd hd'
    (fun _ _ => slice_card ..)
  · intro x hx
    exact ⟨(hj _ hx) ▸ mem_image_of_mem _ (h _ hx),mem_filter.mpr ⟨h _ hx,hj _ hx⟩⟩
  unfold slice
  have he : ∀ x ∈ lightPairs P f δ, mark f x ∈ I := fun _ hx => mem_image_of_mem _ hx
  rw [← card_eq_sum_card_fiberwise he]
  exact (card_le_card (filter_subset _ _)).trans_eq (by rw [card_product,sq])

set_option maxHeartbeats 2000000 in
theorem mark_bound (hC : SparseCount C) (hc : 0 ≤ C) (hH : 2 ≤ H)
    (hd : 1/H ≤ δ^2) (hd' : 0 ≤ δ) (hs : S ⊆ all P)
    (hl : ∀ x ∈ S, Light P f δ x.1.1)
    (j : Motion → ℤ) (hj : ∀ x ∈ S, |mark f (left x) - j (ofPair x)| ≤ 20) :
    (S.card:ℝ) ≤ 64*C*P.card^3*Real.log H + 41*(32*δ*C*P.card^3*L P.card) := by
  let R := S.filter fun x => Middle P H (ofPair x)
  let F := S.filter fun x => ¬Middle P H (ofPair x)
  have he : R.card + F.card = S.card := card_filter_add_card_filter_not _
  rw [← he,add_comm,Nat.cast_add]
  refine add_le_add (hC.outside hc hH ((filter_subset _ _).trans hs)
      (fun _ hx => (mem_filter.mp hx).2)) ?_
  let I := Icc (-20:ℤ) 20
  let t := fun x => mark f (left x) - j (ofPair x)
  have ht : ∀ x ∈ R, t x ∈ I :=
    fun _ hx => mem_Icc.mpr (abs_le.mp (hj _ (mem_filter.mp hx).1))
  rw [card_eq_sum_card_fiberwise ht,Nat.cast_sum]
  have hh (i : ℤ) : ((R.filter fun x => t x = i).card:ℝ) ≤ 32*δ*C*P.card^3*L P.card := by
    refine light_bound hC hc hH hd hd'
      ((filter_subset _ _).trans ((filter_subset _ _).trans hs))
      (fun x hx => (mem_filter.mp (mem_filter.mp hx).1).2)
      (fun x hx => hl _ (mem_filter.mp (mem_filter.mp hx).1).1)
      (fun g => i + j g) ?_
    exact fun _ hx => sub_eq_iff_eq_add.mp (mem_filter.mp hx).2
  apply (sum_le_sum fun i _ => hh i).trans_eq
  rw [sum_const,nsmul_eq_mul,show I.card = 41 by decide]
  norm_num

end Erdos89.Scale
end
end


/- ScaleLists -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open scoped Pointwise

set_option maxHeartbeats 2000000 in
def thin (P : Finset ℂ) (z : ℂ → ℂ) (f : ℂ → ℤ) (δ : ℝ) :=
  P.offDiag.filter fun p => Light P f δ p.1 ∧ |bin (length z p) - f p.1| ≤ 9

set_option maxHeartbeats 2000000 in
def short (P : Finset ℂ) (z : ℂ → ℂ) (r : ℂ → ℝ) :=
  P.offDiag.filter fun p => length z p < r p.1

set_option maxHeartbeats 2000000 in
def lightCost (n : ℕ) (C H δ : ℝ) :=
  64*C*n^3*Real.log H + 41*(32*δ*C*n^3*L n)

set_option maxHeartbeats 2000000 in
theorem Coordinate.thin_bound (a : Coordinate P) (hC : SparseCount C) (hc : 0 ≤ C)
    (hH : 2 ≤ H) (hd : 1/H ≤ δ^2) (hd' : 0 ≤ δ) (f : ℂ → ℤ) :
    ((thin P a.val f δ).card:ℝ) ≤
      √((distinctDistances P:ℝ) * lightCost P.card C H δ) := by
  let A := thin P a.val f δ
  have ha : A ⊆ P.offDiag := filter_subset _ _
  apply Real.le_sqrt_of_sq_le
  apply (poor_via_CS ha).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hs := comparisons_mono ha lengthOf
  apply mark_bound hC hc hH hd hd' hs
    (fun x hx => (mem_filter.mp (mem_comparisons.mp hx).1).2.1) (fun g => bin ‖a.slope g‖)
  intro x hx
  obtain ⟨hx',hy,_⟩ := mem_comparisons.mp hx
  have h₁ := abs_le.mp (mem_filter.mp hx').2.2
  have h₂ := abs_le.mp (mem_filter.mp hy).2.2
  have h₃ := bin_mul (a.nonzero (hs hx)) (a.positive (ha hx'))
  rw [← a.dist (hs hx),abs_le] at h₃
  change |f x.2.1 - f x.1.1 - bin ‖a.slope (ofPair x)‖| ≤ 20
  rw [abs_le]
  omega

variable {r : ℂ → ℝ}

set_option maxHeartbeats 2000000 in
theorem Radii.short_card (h : Radii P z ρ r) :
    ((short P z r).card:ℝ) ≤ ρ * P.card^2 := by
  have hh : ∀ x ∈ short P z r, x.1 ∈ P :=
    fun _ hx => (mem_offDiag.mp (mem_filter.mp hx).1).1
  rw [card_eq_sum_card_fiberwise hh,Nat.cast_sum]
  have hb (x) (hx : x ∈ P) :
      (((short P z r).filter fun p => p.1 = x).card:ℝ) ≤ ρ*P.card := by
    apply le_trans _ (h.small x hx)
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn Prod.snd
    · intro a ha
      obtain ⟨ha',rfl⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨(mem_offDiag.mp (mem_filter.mp ha').1).2.1,(mem_filter.mp ha').2⟩
    intro a ha b hb e
    exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) e
  apply (sum_le_sum hb).trans_eq
  rw [sum_const,nsmul_eq_mul]
  ring

set_option maxHeartbeats 2000000 in
def exception (P : Finset ℂ) (z : ℂ → ℂ) (r : ℂ → ℝ) (δ : ℝ) :=
  let D := short P z r ∪ thin P z (bin ∘ r) δ
  D ∪ D.image Prod.swap

set_option maxHeartbeats 2000000 in
theorem Coordinate.ex_card (a : Coordinate P) (hC : SparseCount C) (hc : 0 ≤ C)
    (hH : 2 ≤ H) (hd : 1/H ≤ δ^2) (hd' : 0 ≤ δ) (h : Radii P a.val ρ r) :
    ((exception P a.val r δ).card:ℝ) ≤
      2*(ρ * P.card^2 + √((distinctDistances P:ℝ)*lightCost P.card C H δ)) := by
  let D := short P a.val r ∪ thin P a.val (bin ∘ r) δ
  have hh := (card_union_le D (D.image Prod.swap)).trans
    (Nat.add_le_add (card_union_le _ _) (card_image_le.trans (card_union_le _ _)))
  have ht := Nat.cast_le (α:=ℝ) |>.mpr hh
  push_cast at ht
  apply ht.trans
  rw [two_mul]
  exact add_le_add (add_le_add h.short_card (a.thin_bound hC hc hH hd hd' _))
    (add_le_add h.short_card (a.thin_bound hC hc hH hd hd' _))

set_option maxHeartbeats 2000000 in
theorem classified {a : Coordinate P} {p : Segment}
    (h : p ∈ P.offDiag) (hs : p ∉ short P a.val r ∪ thin P a.val (bin ∘ r) δ)
    (hb : length a.val p ≤ 8*r p.1) :
    ∃ i ∈ heavy P (bin ∘ r) δ, |bin (length a.val p) - i| ≤ 9 := by
  have he : 0 < length a.val p := a.positive h
  have hl : r p.1 ≤ length a.val p :=
    le_of_not_gt (fun ht => hs (mem_union_left _ (mem_filter.mpr ⟨h,ht⟩)))
  have hh := bin_near he (by linarith : 0 < r p.1) hb (by linarith)
  refine ⟨_,mem_filter.mpr ⟨mem_image_of_mem _ (mem_offDiag.mp h).1,?_⟩,hh⟩
  exact lt_of_not_ge fun hv => hs (mem_union_right _ (mem_filter.mpr ⟨h,hv,hh⟩))

set_option maxHeartbeats 2000000 in
def scaleList (A : Finset ℂ) (P : Finset ℂ) (z : ℂ → ℂ) (r : ℂ → ℝ) (δ : ℝ) :=
  (heavy P (bin ∘ r) δ ∪ (A ×ˢ A).image (bin ∘ length z)) + Icc (-9) 9

set_option maxHeartbeats 2000000 in
theorem in_scaleList {a : Coordinate P} {A : Finset ℂ}
    (hA : ∀ y ∈ P, ∃ x ∈ A, dist (a.val x) (a.val y) ≤ 2*r y)
    {p : Segment} (hp : p ∈ P.offDiag \ exception P a.val r δ) :
    bin (length a.val p) ∈ scaleList A P a.val r δ := by
  obtain ⟨hp,hu⟩ := mem_sdiff.mp hp
  have hi : ∃ i ∈ heavy P (bin ∘ r) δ ∪ (A ×ˢ A).image (bin ∘ length a.val),
      |bin (length a.val p)-i| ≤ 9 := by
    by_cases h : length a.val p ≤ 8*r p.1
    · obtain ⟨i,hi,he⟩ := classified hp (fun hh => hu (mem_union_left _ hh)) h
      exact ⟨i,mem_union_left _ hi,he⟩
    by_cases h' : length a.val p ≤ 8*r p.2
    · have hm : p.swap ∈ P.offDiag := by
        obtain ⟨hx,hy,he⟩ := mem_offDiag.mp hp
        exact mem_offDiag.mpr ⟨hy,hx,he.symm⟩
      have hs : length a.val p.swap = length a.val p := dist_comm _ _
      obtain ⟨i,hi,he⟩ := classified (a:=a) hm
        (fun hh => hu (mem_union_right _ (mem_image.mpr ⟨p.swap,hh,Prod.swap_swap p⟩)))
        (hs.symm ▸ h' : length a.val p.swap ≤ 8*r p.swap.1)
      exact ⟨i,mem_union_left _ hi,hs ▸ he⟩
    obtain ⟨x,hx,hx'⟩ := hA p.1 (mem_offDiag.mp hp).1
    obtain ⟨y,hy,hy'⟩ := hA p.2 (mem_offDiag.mp hp).2.1
    refine ⟨_,mem_union_right _ (mem_image_of_mem _ (mem_product.mpr ⟨hx,hy⟩ : (x,y) ∈ A ×ˢ A)),?_⟩
    have h₁ := dist_triangle4_right (a.val p.1) (a.val p.2) (a.val x) (a.val y)
    have h₂ := dist_triangle4_right (a.val x) (a.val y) (a.val p.1) (a.val p.2)
    rw [dist_comm (a.val p.1) (a.val x),dist_comm (a.val p.2) (a.val y)] at h₁
    have he := a.positive hp
    unfold length at h h' he
    apply bin_near he (y:=dist (a.val x) (a.val y)) <;> linarith
  obtain ⟨i,hi,he⟩ := hi
  exact mem_add.mpr ⟨i,hi,_,mem_Icc.mpr (abs_le.mp he),add_sub_cancel ..⟩

structure Listed (P : Finset ℂ) (z : ℂ → ℂ) (B N : ℝ) : Prop where
  witness : ∃ (E : Finset Segment) (J : Finset ℤ), (E.card:ℝ) ≤ N ∧
    (J.card:ℝ) ≤ B ∧ ∀ p ∈ P.offDiag \ E, bin (length z p) ∈ J

set_option maxHeartbeats 2000000 in
theorem Coordinate.listed (a : Coordinate P) (hC : SparseCount C) (hc : 0 ≤ C)
    (hp : 0 < P.card) (hH : 2 ≤ H) (hd : 1/H ≤ δ^2) (hd' : 0 < δ)
    (hr : 0 < ρ) (hr' : ρ ≤ 1) :
    Listed P a.val ((1/δ^4 + (1/ρ)^2)*19)
      (2*(ρ * P.card^2 + √((distinctDistances P:ℝ)*lightCost P.card C H δ))) := by
  obtain ⟨r,h⟩ := get_radii a.val hp hr hr'
  obtain ⟨A,_,ha,hA⟩ := h.net hp
  refine ⟨_,_,a.ex_card hC hc hH hd hd'.le h,?_,fun _ => in_scaleList (a:=a) hA⟩
  unfold scaleList
  apply (Nat.cast_le.mpr card_add_le).trans
  rw [show (Icc (-9:ℤ) 9).card = 19 by decide,Nat.cast_mul,Nat.cast_ofNat]
  apply mul_le_mul_of_nonneg_right _ (by norm_num)
  apply (Nat.cast_le.mpr ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))).trans
  rw [card_product,Nat.cast_add,Nat.cast_mul,← sq]
  exact add_le_add ((le_div_iff₀ (by positivity)).mpr (heavy_card hp _ _))
    (pow_le_pow_left₀ (Nat.cast_nonneg _) ((le_div_iff₀ hr).mpr ha) _)

end Erdos89.Scale
end
end


/- AffineGrid -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89
open Motion

variable {V ι : Type*} [NormedAddCommGroup V] [Fintype ι] [DecidableEq ι]

namespace Axes

variable {e : Axes V ι} {z w : ℂ → V} {U P : Finset ℂ} {g : Motion}
  {M : V →+ V} {K T : ℝ} {m : ℕ}

set_option maxHeartbeats 2000000 in
def data (e : Axes V ι) (U : Finset ℂ) (z w : ℂ → V) :=
  Cells.mk U (e.cell ∘ z) (e.cell ∘ w)

structure Acts (U : Finset ℂ) (z w : ℂ → V) (g : Motion) (M : V →+ V) (K : ℝ) : Prop where
  pos : 0 ≤ K
  upper : ∀ x, ‖M x‖ ≤ K * ‖x‖
  lower : ∀ x, ‖x‖ ≤ K * ‖M x‖
  diff : ∀ a ∈ matchesOf (U ×ˢ U) g, ∀ b ∈ matchesOf (U ×ˢ U) g,
    w a.2 - w b.2 = M (z a.1 - z b.1)

omit [DecidableEq ι] [Fintype ι] in
set_option maxHeartbeats 2000000 in
theorem Acts.close (h : Acts U z w g M K) {a b : Segment}
    (ha : a ∈ matchesOf (U ×ˢ U) g) (hb : b ∈ matchesOf (U ×ˢ U) g) :
    (e.cell (z a.1) = e.cell (z b.1) → ‖w a.2 - w b.2‖ ≤ K * 2) ∧
    (e.cell (w a.2) = e.cell (w b.2) → ‖z a.1 - z b.1‖ ≤ K * 2) := by
  constructor
  · intro he
    rw [h.diff a ha b hb]
    exact (h.upper _).trans (mul_le_mul_of_nonneg_left (e.near he) h.pos)
  intro he
  apply (h.lower _).trans
  rw [← h.diff a ha b hb]
  exact mul_le_mul_of_nonneg_left (e.near he) h.pos

set_option maxHeartbeats 2000000 in
theorem Acts.valence (h : Acts U z w g M K) (e : Axes V ι) (hm : K * 2 + 1 ≤ m) :
    (e.data U z w).Valence (gridCount ι m) g := by
  let d := e.data U z w
  constructor
  · intro i _
    let A := (d.edges g).filter fun c => c.1 = i
    have hi : Set.InjOn Prod.snd (A : Set ((ι → ℤ) × (ι → ℤ))) := by
      intro x hx y hy he
      exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he
    rw [← card_image_iff.mpr hi]
    apply grid_card
    intro x hx y hy j
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    obtain ⟨hp',he⟩ := mem_filter.mp hp
    obtain ⟨hq',hf⟩ := mem_filter.mp hq
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp'
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hq'
    have hc := (h.close (e:=e) ha hb).1 (he.trans hf.symm)
    exact (e.gap _ _ j).trans ((add_le_add_left hc 1).trans hm)
  intro i _
  let A := (d.edges g).filter fun c => c.2 = i
  have hi : Set.InjOn Prod.fst (A : Set ((ι → ℤ) × (ι → ℤ))) := by
    intro x hx y hy he
    exact Prod.ext he ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  rw [← card_image_iff.mpr hi]
  apply grid_card
  intro x hx y hy j
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
  obtain ⟨hp',he⟩ := mem_filter.mp hp
  obtain ⟨hq',hf⟩ := mem_filter.mp hq
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hp'
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hq'
  have hc := (h.close (e:=e) ha hb).2 (he.trans hf.symm)
  exact (e.gap _ _ j).trans ((add_le_add_left hc 1).trans hm)

end Axes
end Erdos89
end
end


/- OppositeGrid -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89
open Motion

variable {V ι : Type*} [NormedAddCommGroup V] [Fintype ι] [DecidableEq ι]

namespace Axes

variable {e : Axes V ι} {z w : ℂ → V} {U P : Finset ℂ} {g : Motion}
  {M : V →+ V} {K T : ℝ} {m : ℕ}

set_option maxHeartbeats 2000000 in
def source (z : ℂ → V) (x : Comparison) (a : Segment) := z x.1.1 + z x.1.2 - z a.1

set_option maxHeartbeats 2000000 in
theorem source_identity {x : Comparison} {a : Segment}
    (hx : x ∈ all U) (h : Acts U z w (ofPair (opposite x)) (-M) K)
    (ha : a ∈ matchesOf (U ×ˢ U) (ofPair (opposite x))) :
    w a.2 - w x.2.1 = M (source z x a - z x.1.1) := by
  have hh := h.diff _ ha _ (right_mem (opposite_mem hx))
  change w a.2 - w x.2.1 = - M (z a.1 - z x.1.2) at hh
  rw [hh,← map_neg]
  congr 1
  unfold source
  abel

set_option maxHeartbeats 2000000 in
theorem source_compare {x y : Comparison} {a b : Segment}
    (hx : x ∈ all U) (hy : y ∈ all U)
    (h : Acts U z w (ofPair x) M K) (he : ofPair y = ofPair x)
    (h₁ : Acts U z w (ofPair (opposite x)) (-M) K)
    (h₂ : Acts U z w (ofPair (opposite y)) (-M) K)
    (ha : a ∈ matchesOf (U ×ˢ U) (ofPair (opposite x)))
    (hb : b ∈ matchesOf (U ×ˢ U) (ofPair (opposite y))) :
    w a.2 - w b.2 = M (source z x a - source z y b) := by
  have h₃ := h.diff _ (left_mem hx) _ (he ▸ left_mem hy : left y ∈ matchesOf (U ×ˢ U) (ofPair x))
  change w x.2.1 - w y.2.1 = M (z x.1.1 - z y.1.1) at h₃
  have h₄ := source_identity hx h₁ ha
  have h₅ := source_identity hy h₂ hb
  rw [map_sub] at h₃ h₄ h₅ ⊢
  rw [sub_eq_iff_eq_add.mp h₄,sub_eq_iff_eq_add.mp h₅,sub_eq_iff_eq_add.mp h₃]
  abel

set_option maxHeartbeats 2000000 in
theorem grid_lists {S : Finset Comparison} (hs : S ⊆ all U)
    (h : Acts U z w g M K)
    (he : ∀ x ∈ S, ofPair x = g)
    (h' : ∀ x ∈ S, Acts U z w (ofPair (opposite x)) (-M) K)
    (e : Axes V ι) (hm : 2*K + 4 ≤ m) :
    (e.data U z w).Lists (gridCount ι m) S := by
  let d := e.data U z w
  let R := fun c => S.filter fun x => c ∈ d.edges (ofPair (opposite x))
  let L := fun c => (R c).image fun x => d.total x.1
  refine ⟨L,?_,fun x hx c hc => mem_image_of_mem _ (mem_filter.mpr ⟨hx,hc⟩)⟩
  intro c _
  apply grid_card
  intro i hi j hj t
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hi
  obtain ⟨y,hy',rfl⟩ := mem_image.mp hj
  obtain ⟨hx,hcx⟩ := mem_filter.mp hx'
  obtain ⟨hy,hcy⟩ := mem_filter.mp hy'
  obtain ⟨a,ha,hac⟩ := mem_image.mp hcx
  obtain ⟨b,hb,hbc⟩ := mem_image.mp hcy
  have hl := hac.trans hbc.symm
  have h₁ : ‖z a.1 - z b.1‖ ≤ 2 := e.near (congrArg Prod.fst hl)
  have h₂ : ‖w a.2 - w b.2‖ ≤ 2 := e.near (congrArg Prod.snd hl)
  have h₃ := source_compare (hs hx) (hs hy) ((he _ hx).symm ▸ h : Acts U z w (ofPair x) M K)
    ((he y hy).trans (he x hx).symm) (h' _ hx) (h' _ hy) ha hb
  have h₄ : ‖source z x a - source z y b‖ ≤ K*2 :=
    (h.lower _).trans (mul_le_mul_of_nonneg_left (h₃ ▸ h₂) h.pos)
  have heq : z x.1.1 + z x.1.2 - (z y.1.1 + z y.1.2) =
      (source z x a - source z y b) + (z a.1 - z b.1) := by unfold source; abel
  apply (e.sum_gap (z x.1.1) (z x.1.2) (z y.1.1) (z y.1.2) t).trans
  rw [heq]
  linarith [norm_add_le (source z x a - source z y b) (z a.1 - z b.1)]

set_option maxHeartbeats 2000000 in
theorem grid_qualified {S : Finset Comparison} (hs : S ⊆ all U)
    (F : Motion → (V →+ V))
    (h : ∀ x ∈ S, Acts U z w (ofPair x) (F (ofPair x)) K ∧
      Acts U z w (ofPair (opposite x)) (-(F (ofPair x))) K)
    (e : Axes V ι) (hm : 2*K + 4 ≤ m)
    (hk : ∀ x ∈ S, ∀ g ∈ ({ofPair x,ofPair (opposite x)} : Finset Motion),
      gridCount ι m * (e.data U z w).rows.card * T ≤ mass P g) :
    (e.data U z w).Qualified P (gridCount ι m) T S := by
  have hm' : K * 2 + 1 ≤ m := by linarith
  refine ⟨hs,fun x hx => ⟨(h x hx).1.valence e hm',hk _ hx _ (by simp)⟩,
    fun x hx => ⟨(h x hx).2.valence e hm',hk _ hx _ (by simp)⟩,?_⟩
  intro g
  rcases eq_empty_or_nonempty (S.filter fun x => ofPair x = g) with he|⟨x,hx⟩
  · rw [he]
    exact ⟨fun _ => ∅,fun c _ => by simpa using zero_le_one.trans (gridCount_one ι m),by simp⟩
  obtain ⟨hx',rfl⟩ := mem_filter.mp hx
  refine grid_lists ((filter_subset _ _).trans hs) (h x hx').1
    (fun _ hy => (mem_filter.mp hy).2) ?_ _ hm
  intro y hy
  rw [← (mem_filter.mp hy).2]
  exact (h y (mem_filter.mp hy).1).2

end Axes
end Erdos89
end
end


/- SlopeBins -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open scoped Pointwise

variable {a : Coordinate P} {U : Finset ℂ} {s : ℝ} {g : Motion} {i : ℤ}

set_option maxHeartbeats 2000000 in
def scaleBy (s : ℝ) (z : ℂ → ℂ) := fun x => (s:ℂ) * z x

set_option maxHeartbeats 2000000 in
def grid (z : ℂ → ℂ) : ℂ → Bool → ℤ := Axes.plane.cell ∘ z

set_option maxHeartbeats 2000000 in
def target (z : ℂ → ℂ) (s : ℝ) (i : ℤ) := scaleBy (s / exp i) z

set_option maxHeartbeats 2000000 in
def scaledSlope (u : ℂ) (i : ℤ) := u / (exp (i:ℝ):ℂ)

set_option maxHeartbeats 2000000 in
def times (u : ℂ) : ℂ →+ ℂ := AddMonoidHom.mk' (u * ·) (mul_add u)

set_option maxHeartbeats 2000000 in
theorem scaled_bounds {u : ℂ} (hu : 0 < ‖u‖) (hi : bin ‖u‖ = i) :
    1 ≤ ‖scaledSlope u i‖ ∧ ‖scaledSlope u i‖ ≤ 3 := by
  rw [scaledSlope,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  subst i
  have he : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
  constructor
  · rw [le_div_iff₀ (by positivity),one_mul]
    exact (exp_le_exp.mpr (Int.floor_le (log ‖u‖))).trans_eq (exp_log hu)
  rw [div_le_iff₀ (by positivity),mul_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left he (exp_pos _).le)
  rw [← Real.exp_add]
  exact (exp_log hu).symm.le.trans (exp_le_exp.mpr (Int.lt_floor_add_one _).le)

set_option maxHeartbeats 2000000 in
theorem Coordinate.acts (a : Coordinate P) (hu : U ⊆ P) (s : ℝ)
    (hp : 0 < ‖a.slope g‖) (hi : bin ‖a.slope g‖ = i) :
    Axes.Acts U (scaleBy s a.val) (target a.val s i) g (times (scaledSlope (a.slope g) i)) 4 := by
  obtain ⟨h₁,h₂⟩ := scaled_bounds hp hi
  refine ⟨by norm_num,?_,?_,?_⟩
  · intro x
    change ‖scaledSlope (a.slope g) i * x‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  · intro x
    change _ ≤ 4 * ‖scaledSlope (a.slope g) i * x‖
    rw [norm_mul]
    nlinarith [norm_nonneg x]
  have hm : matchesOf (U ×ˢ U) g ⊆ matchesOf (P ×ˢ P) g :=
    filter_subset_filter _ (product_subset_product hu hu)
  intro x hx y hy
  change ((s / exp (i:ℝ):ℝ):ℂ) * a.val x.2 - ((s / exp (i:ℝ):ℝ):ℂ) * a.val y.2 =
    (a.slope g / (exp (i:ℝ):ℂ)) * ((s:ℂ) * a.val x.1 - s * a.val y.1)
  rw [Complex.ofReal_div,← mul_sub,a.rel _ _ (hm hx) _ (hm hy)]
  ring

set_option maxHeartbeats 2000000 in
theorem Coordinate.opposite_acts (a : Coordinate P) (hu : U ⊆ P) (s : ℝ)
    {x : Comparison} (hx : x ∈ all P) (hi : bin ‖a.slope (ofPair x)‖ = i) :
    Axes.Acts U (scaleBy s a.val) (target a.val s i) (ofPair (opposite x))
      (-(times (scaledSlope (a.slope (ofPair x)) i))) 4 := by
  have he : times (scaledSlope (a.slope (ofPair (opposite x))) i) =
      -times (scaledSlope (a.slope (ofPair x)) i) := by
    rw [a.neg hx]
    ext w
    change (-a.slope (ofPair x) / (exp (i:ℝ):ℂ)) * w =
      -(a.slope (ofPair x) / (exp (i:ℝ):ℂ) * w)
    rw [neg_div,neg_mul]
  rw [← he]
  exact a.acts hu s (a.nonzero (opposite_mem hx)) (by rw [a.neg hx,norm_neg,hi])

set_option maxHeartbeats 2000000 in
def indices (J : Finset ℤ) := J - J + Icc (-2) 2

set_option maxHeartbeats 2000000 in
theorem Coordinate.index_mem {J : Finset ℤ} {x : Comparison} (hx : x ∈ all P)
    (h₁ : bin (length a.val x.1) ∈ J) (h₂ : bin (length a.val x.2) ∈ J) :
    bin ‖a.slope (ofPair x)‖ ∈ indices J := by
  have ht := bin_mul (a.nonzero hx) (a.positive (mem_comparisons.mp hx).1)
  rw [← a.dist hx,abs_le] at ht
  refine mem_add.mpr ⟨_,sub_mem_sub h₂ h₁,bin ‖a.slope (ofPair x)‖ -
    (bin (length a.val x.2) - bin (length a.val x.1)),mem_Icc.mpr ?_,add_sub_cancel ..⟩
  omega

end Erdos89.Scale
end
end


/- IndexCover -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89
open Motion

set_option maxHeartbeats 2000000 in
theorem end_cost {C H : ℝ} {P : Finset ℂ} (hC : SparseCount C)
    (hc : 0 ≤ C) (hH : 2 ≤ H) :
    ∃ F : Finset Comparison, (F.card:ℝ) ≤ 128*C*P.card^3*Real.log H ∧
      ∀ x ∈ all P, x ∉ F → Middle P H (ofPair x) ∧ Middle P H (ofPair (opposite x)) := by
  let E := (all P).filter fun x => ¬Middle P H (ofPair x)
  have he : (E.card:ℝ) ≤ 64*C*P.card^3*Real.log H :=
    hC.outside hc hH (filter_subset _ _) (fun x hx => (mem_filter.mp hx).2)
  refine ⟨E ∪ E.image opposite,?_,?_⟩
  · have ht := Nat.cast_le (α:=ℝ) |>.mpr
      ((card_union_le E (E.image opposite)).trans (Nat.add_le_add_left card_image_le _))
    rw [Nat.cast_add] at ht
    linarith
  intro x hx hn
  constructor
  · by_contra hm
    exact hn (mem_union_left _ (mem_filter.mpr ⟨hx,hm⟩))
  by_contra hm
  exact hn (mem_union_right _ (mem_image.mpr
    ⟨opposite x,mem_filter.mpr ⟨opposite_mem hx,hm⟩,rfl⟩))

namespace Cells

set_option maxHeartbeats 2000000 in
theorem Cover.by_index {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α] [Add ι]
    {d : Cells ι κ} {E : Finset Segment} {P : Finset ℂ} {b T B N : ℝ}
    {F : Finset Comparison} (hF : (F.card:ℝ) ≤ N)
    {J : Finset α} (hJ : (J.card:ℝ) ≤ B) (Y : α → ℂ → κ) (j : Motion → α)
    (hj : ∀ x ∈ comparisons (d.U.offDiag \ E) lengthOf \ F, j (ofPair x) ∈ J)
    (hq : ∀ i ∈ J, (Cells.mk d.U d.X (Y i)).Qualified P b T
      ((comparisons (d.U.offDiag \ E) lengthOf \ F).filter fun x => j (ofPair x) = i)) :
    d.Cover P b T E B N := by
  classical
  let S := comparisons (d.U.offDiag \ E) lengthOf \ F
  let A := fun y => S.filter fun x => Y (j (ofPair x)) = y
  have hh (y) (x) (hx : x ∈ A y) :
      (Cells.mk d.U d.X y).Qualified P b T (S.filter fun w => j (ofPair w) = j (ofPair x)) := by
    obtain ⟨hx',rfl⟩ := mem_filter.mp hx
    exact hq _ (hj _ hx')
  refine ⟨⟨J.image Y,A,F,(Nat.cast_le.mpr card_image_le).trans hJ,hF,?_,?_⟩⟩
  · intro y hy
    have hm (x) (hx : x ∈ A y) : x ∈ S.filter fun w => j (ofPair w) = j (ofPair x) :=
      mem_filter.mpr ⟨(mem_filter.mp hx).1,rfl⟩
    refine ⟨fun x hx => (hh _ _ hx).subset (hm _ hx),
      fun x hx => (hh _ _ hx).ready _ (hm _ hx),
      fun x hx => (hh _ _ hx).rev _ (hm _ hx),?_⟩
    intro g
    rcases eq_empty_or_nonempty ((A y).filter fun x => ofPair x = g) with he|⟨x,hx⟩
    · rw [he]
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (show y ∈ J.image Y by assumption)
      exact ((hq _ hi).lists g).mono (empty_subset _)
    obtain ⟨hxa,rfl⟩ := mem_filter.mp hx
    apply ((hh _ _ hxa).lists _).mono
    intro w hw
    obtain ⟨hwa,he⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hwa).1,congrArg j he⟩,he⟩
  intro x hx
  by_cases he : x ∈ F
  · exact mem_union_left _ he
  have hs := mem_sdiff.mpr ⟨hx,he⟩
  exact mem_union_right _ (mem_biUnion.mpr
    ⟨_,mem_image_of_mem Y (hj x hs),mem_filter.mpr ⟨hs,rfl⟩⟩)

end Cells
end Erdos89
end
end


/- GridCover -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open scoped Pointwise

set_option maxHeartbeats 2000000 in
def planeCells (U : Finset ℂ) (z : ℂ → ℂ) (s : ℝ) :=
  Axes.plane.data U (scaleBy s z) (scaleBy s z)

set_option maxHeartbeats 2000000 in
theorem plane_count : gridCount Bool 12 = 625 := by norm_num [gridCount]

set_option maxHeartbeats 2000000 in
theorem indices_card {J : Finset ℤ} {B : ℝ} (hj : (J.card:ℝ) ≤ B) :
    ((indices J).card:ℝ) ≤ B^2 * 5 := by
  have hh := Nat.cast_le (α:=ℝ) |>.mpr
      ((card_add_le (s:=J-J) (t:=Icc (-2:ℤ) 2)).trans
        (Nat.mul_le_mul_right _ card_sub_le))
  rw [show (Icc (-2:ℤ) 2).card = 5 by decide] at hh
  push_cast at hh
  rw [← sq] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hj 2) (by norm_num))

set_option maxHeartbeats 2000000 in
theorem Coordinate.cover {a : Coordinate P} {B N T : ℝ} {U : Finset ℂ} (s : ℝ)
    (hl : Listed P a.val B N)
    (hC : SparseCount C) (hc : 0 ≤ C) (hH : 2 ≤ H) (hu : U ⊆ P)
    (hr : 625 * ((planeCells U a.val s).rows.card:ℝ) * T ≤ H^2) :
    ∃ E : Finset Segment, (E.card:ℝ) ≤ N ∧
      (planeCells U a.val s).Cover P 625 T E (B^2*5) (128*C*P.card^3*Real.log H) := by
  obtain ⟨E,J,he,hj,h⟩ := hl.witness
  obtain ⟨F,hF,hf⟩ := end_cost (P:=P) hC hc hH
  let S := comparisons (U.offDiag \ E) lengthOf \ F
  have hs : S ⊆ all P := sdiff_subset.trans
    (comparisons_mono (sdiff_subset.trans (offDiag_mono hu)) _)
  have hd : ∀ p ∈ U.offDiag \ E, bin (length a.val p) ∈ J := by
    intro p hp
    exact h p (mem_sdiff.mpr ⟨offDiag_mono hu (mem_sdiff.mp hp).1,(mem_sdiff.mp hp).2⟩)
  refine ⟨E,he,Cells.Cover.by_index hF (indices_card hj)
    (fun i => grid (target a.val s i)) (fun g => bin ‖a.slope g‖) ?_ ?_⟩
  · intro x hx
    obtain ⟨hx₁,hx₂,_⟩ := mem_comparisons.mp (mem_sdiff.mp hx).1
    exact Coordinate.index_mem (a:=a) (hs hx) (hd _ hx₁) (hd _ hx₂)
  intro i _
  let A := S.filter fun x => bin ‖a.slope (ofPair x)‖ = i
  have ha : A ⊆ all U := (filter_subset _ _).trans (sdiff_subset.trans
    (comparisons_mono sdiff_subset _))
  rw [← plane_count]
  change (Axes.plane.data U (scaleBy s a.val) (target a.val s i)).Qualified P (gridCount Bool 12) T A
  apply Axes.grid_qualified (m:=12) (K:=4) (P:=P) (T:=T) (z:=scaleBy s a.val) (w:=target a.val s i) ha
    (fun g => times (scaledSlope (a.slope g) i)) _ Axes.plane (by norm_num)
  · intro x hx g hg
    rw [plane_count]
    have hm := hf _ (hs (mem_filter.mp hx).1) (mem_sdiff.mp (mem_filter.mp hx).1).2
    rcases mem_insert.mp hg with rfl|hg
    · exact hr.trans hm.1.2.1
    rw [mem_singleton] at hg
    exact hg.symm ▸ hr.trans hm.2.2.1
  intro x hx
  obtain ⟨hx',hi⟩ := mem_filter.mp hx
  exact ⟨a.acts hu _ (a.nonzero (hs hx')) hi,a.opposite_acts hu _ (hs hx') hi⟩

end Erdos89.Scale
end
end


/- HeavyMismatch -/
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
def Skew (P : Finset ℂ) (T : ℝ) (g : Motion) (c : ι × κ) :=
  P.card*T ≤ mass P g * (d.sizeX c.1 + d.sizeY c.2) ∧
    ¬(d.sizeX c.1 ≤ T^4 * d.sizeY c.2 ∧ d.sizeY c.2 ≤ T^4 * d.sizeX c.1)

set_option maxHeartbeats 2000000 in
def skewed (P : Finset ℂ) (T : ℝ) (g : Motion) :=
  (d.hits g).filter fun a => d.Skew P T g (d.labels a)

variable {d}

set_option maxHeartbeats 2000000 in
theorem skew_one (ht : 1 ≤ T) (hn : 0 < P.card) (hk : 0 < mass P g)
    (he : c ∈ d.edges g) (h : d.Skew P T g c) :
    d.count g c * mass P g * T ≤
      (mass P g)^2/P.card * (d.sizeX c.1 + d.sizeY c.2) +
        P.card * charge (d.src c.1) (d.tgt c.2) g := by
  have hp : (0:ℝ) < P.card := by exact_mod_cast hn
  have ht' : 0 < T := by linarith
  have hc := charge_nonneg (d.src c.1) (d.tgt c.2) g
  obtain ⟨hx,hy⟩ := d.pos_of_edge he
  by_cases ha : d.count g c * P.card * T ≤ mass P g * (d.sizeX c.1 + d.sizeY c.2)
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [div_mul_eq_mul_div,le_div_iff₀ hp]
    linarith [mul_le_mul_of_nonneg_left ha hk.le]
  have hm : 1 < d.count g c := by
    by_contra! hl
    exact ha ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl hp.le) ht'.le).trans
      (by rw [one_mul]; exact h.1))
  have hm' : 2 ≤ d.count g c := by
    unfold count pop at hm ⊢
    have hh : 1 < (matchesOf (d.rect c) g).card := by exact_mod_cast hm
    exact_mod_cast hh
  have hi : mass P g*T*Real.sqrt (d.area c) < d.count g c*P.card := by
    by_contra! hh
    have hu := Regular.compare_of_bounds hk hx hy ht (n:=(P.card:ℝ)) (l:=d.count g c)
      (by nlinarith) (by nlinarith) hh
    exact h.2 ⟨hu.1,hu.2.1⟩
  apply le_add_of_nonneg_of_le (by positivity)
  change _ ≤ (P.card:ℝ) * ((if 2 ≤ d.count g c then d.count g c ^ 2 else 0) / Real.sqrt (d.area c))
  rw [if_pos hm',← mul_div_assoc,le_div_iff₀ (Real.sqrt_pos.mpr (show 0 < d.area c from mul_pos hx hy))]
  linarith [mul_le_mul_of_nonneg_left hi.le (d.count_nonneg g c)]

set_option maxHeartbeats 2000000 in
theorem skewed_le (ht : 1 ≤ T) (hb : 1 ≤ b) (hn : 0 < P.card) (hd : d.U ⊆ P)
    (hk : 0 < mass P g) (h : d.Valence b g) :
    ((d.skewed P T g).card:ℝ) * mass P g * T ≤
      4*b*(mass P g)^2 + P.card * d.cost g := by
  have ht' : 0 < T := by linarith
  have hb' : 0 < b := by linarith
  have hp : (0:ℝ) < P.card := by exact_mod_cast hn
  let E := d.skewed P T g
  have he : ∀ a ∈ E, d.labels a ∈ d.edges g :=
    fun _ ha => mem_image_of_mem _ (mem_filter.mp ha).1
  let v := fun c : ι × κ => (mass P g)^2/P.card * (d.sizeX c.1 + d.sizeY c.2) +
        P.card * charge (d.src c.1) (d.tgt c.2) g
  have hh : ∀ c ∈ d.edges g, ∑ _a ∈ E with d.labels _a = c, mass P g * T ≤ v c := by
    intro c hc
    obtain ⟨hx,hy⟩ := d.pos_of_edge hc
    have hch := charge_nonneg (d.src c.1) (d.tgt c.2) g
    rcases eq_empty_or_nonempty (E.filter fun a => d.labels a = c) with hf | ⟨a,ha⟩
    · rw [hf,sum_empty]
      unfold v
      positivity
    obtain ⟨ha',rfl⟩ := mem_filter.mp ha
    rw [sum_const,nsmul_eq_mul,← mul_assoc]
    have hu : E.filter (fun x => d.labels x = d.labels a) ⊆ matchesOf (d.rect (d.labels a)) g := by
      rw [← hits_fiber]
      exact filter_subset_filter _ (filter_subset _ _)
    apply le_trans _ (skew_one ht hn hk hc (mem_filter.mp ha').2)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hu)) hk.le) ht'.le
  have hs := sum_fiber_bound he hh
  rw [sum_const,nsmul_eq_mul,← mul_assoc] at hs
  apply hs.trans
  unfold v
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib]
  apply add_le_add_left
  have h' := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hd)) hb'.le
  apply (mul_le_mul_of_nonneg_left
    (add_le_add (h.sizeX.trans h') (h.sizeY.trans h')) (by positivity : 0 ≤ mass P g^2/P.card)).trans
  field_simp
  nlinarith

set_option maxHeartbeats 2000000 in
theorem skewed_count {S : Finset Comparison} (hC : SparseCount C) (hc : 0 ≤ C) (ht : 1 ≤ T) (hb : 1 ≤ b)
    (hn : 0 < P.card) (hd : d.U ⊆ P)
    (hs : S ⊆ all d.U) (he : ∀ z ∈ S, d.Valence b (ofPair z))
    (hr : ∀ z ∈ S, d.Skew P T (ofPair z) (d.labels (left z))) :
    (S.card:ℝ) * T ≤ 96 * b * C * L P.card * P.card^3 := by
  let G := S.image ofPair
  have hs' : S ⊆ all P := hs.trans (comparisons_mono (offDiag_mono hd) _)
  have hg := image_scale hs'
  have hu : ∀ g ∈ G, ‖g.u‖ = 1 := fun g h => (hg g h).1
  have ht' : 0 < T := by linarith
  have hb' : 0 < b := by linarith
  have h := motion_fibers hs' (G:=G) (fun _ h => mem_image_of_mem _ h)
    (d.skewed P T) (fun _ => P ×ˢ P)
    (fun _ h => mem_filter.mpr ⟨left_mem (hs h),hr _ h⟩)
    (fun _ h => (mem_matchesOf.mp (right_mem (hs' h))).1)
  simp_rw [pop_full] at h
  apply (mul_le_mul_of_nonneg_right h ht'.le).trans
  rw [sum_mul]
  apply le_trans (b := ∑ g ∈ G, (4*b*(mass P g)^2 + P.card*d.cost g))
  · apply sum_le_sum
    intro g h
    have hk : 0 < mass P g := lt_of_lt_of_le (by norm_num) (hg g h).2
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    have hv := he z hz
    apply le_trans _ (skewed_le ht hb hn hd hk hv)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_filter_le _ _)) hk.le) ht'.le
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have hl := log_scale_nonneg P.card
  have ht₁ := hC.second hc hu (fun g h => (hg g h).2)
  have ht₂ := d.cost_bound hC hc hd hu
  have hx := mul_le_mul_of_nonneg_left ht₁ (show 0 ≤ 4*b by positivity)
  have hy := mul_le_mul_of_nonneg_left ht₂ (Nat.cast_nonneg P.card)
  have hz := mul_le_mul_of_nonneg_right hb (show 0 ≤ C*L P.card*P.card^3 by positivity)
  linarith

end Cells
end Erdos89
end
end


/- Unequal -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89
open Motion

namespace Cells

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (d : Cells ι κ)
variable {P : Finset ℂ} {C b T : ℝ} {G : Finset Motion} {g : Motion} {c : ι × κ}

variable {H : ℝ}

set_option maxHeartbeats 2000000 in
def Unequal (P : Finset ℂ) (H T : ℝ) (p : Segment) :=
  P.card * T^5 ≤ H^2 * d.sizeX (d.X p.1) ∧
    T^8 * d.sizeX (d.X p.2) < d.sizeX (d.X p.1)

set_option maxHeartbeats 2000000 in
def Mismatch (P : Finset ℂ) (T : ℝ) (z : Comparison) :=
  d.Skew P T (ofPair z) (d.labels (left z))

set_option maxHeartbeats 2000000 in
def flip (x : Comparison) := backwards (opposite x)

set_option maxHeartbeats 2000000 in
theorem flip_inj : Function.Injective flip := backwards_injective.comp opposite_injective

variable {d} {S : Finset Comparison}

set_option maxHeartbeats 2000000 in
theorem skew_aux {n k l a y u : ℝ} (ht : 1 ≤ T) (hn : 0 ≤ n)
    (ha : 0 ≤ a) (hy : 0 ≤ y) (hu : 0 ≤ u)
    (hk : H^2 ≤ k) (hl : H^2 ≤ l) (hh : n*T^5 ≤ H^2*a) (he : T^8*y < a) :
    (n*T ≤ k*(a+u) ∧ ¬(a ≤ T^4*u ∧ u ≤ T^4*a)) ∨
    (n*T ≤ l*(y+u) ∧ ¬(y ≤ T^4*u ∧ u ≤ T^4*y)) := by
  have ht' : 0 < T := by linarith
  have hk₀ := (sq_nonneg H).trans hk
  have hl₀ := (sq_nonneg H).trans hl
  have h₁ : n*T ≤ k*(a+u) := calc
    _ ≤ n*T^5 := by gcongr; exact le_self_pow₀ ht (by decide)
    _ ≤ _ := hh.trans (mul_le_mul hk (by linarith) ha (by positivity))
  by_cases h : a ≤ T^4*u
  · refine Or.inr ⟨?_,fun hz => he.not_ge (h.trans ?_)⟩
    · apply le_of_mul_le_mul_left _ (show 0 < T^4 by positivity)
      calc
        _ = n*T^5 := by ring
        _ ≤ H^2*a := hh
        _ ≤ l*(T^4*u) := mul_le_mul hl h ha (by positivity)
        _ ≤ T^4*(l*(y+u)) := by nlinarith [mul_nonneg (by positivity : 0 ≤ T^4*l) hy]
    exact (mul_le_mul_of_nonneg_left hz.2 (by positivity : 0 ≤ T^4)).trans_eq (by ring)
  exact Or.inl ⟨h₁,fun hx => h hx.1⟩

set_option maxHeartbeats 2000000 in
theorem unequal_skew {x : Comparison} (ht : 1 ≤ T) (hx : d.Unequal P H T x.1)
    (hg : Middle P H (ofPair x)) (hr : Middle P H (ofPair (opposite x)))
    (he : x ∈ all P) : d.Mismatch P T x ∨ d.Mismatch P T (flip x) := by
  have hh := skew_aux (u:=d.sizeY (d.Y x.2.1)) ht (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hg.2.1 hr.2.1 hx.1 hx.2
  unfold Mismatch flip
  rw [backwards_motion (opposite_mem he)]
  exact hh

set_option maxHeartbeats 2000000 in
theorem unequal_cost (hC : SparseCount C) (hc : 0 ≤ C) (ht : 1 ≤ T) (hb : 1 ≤ b)
    (hn : 0 < P.card) (hd : d.U ⊆ P)
    (hs : S ⊆ all d.U)
    (h₁ : ∀ x ∈ S, d.Valence b (ofPair x) ∧ Middle P H (ofPair x))
    (h₂ : ∀ x ∈ S, d.Valence b (ofPair (opposite x)) ∧ Middle P H (ofPair (opposite x)))
    (hu : ∀ x ∈ S, d.Unequal P H T x.1) :
    (S.card:ℝ)*T ≤ 192*b*C*L P.card*P.card^3 := by
  let A := S.filter fun x => d.Mismatch P T x
  let B := S.filter fun x => d.Mismatch P T (flip x)
  have ha : (A.card:ℝ)*T ≤ 96*b*C*L P.card*P.card^3 :=
    skewed_count hC hc ht hb hn hd ((filter_subset _ _).trans hs)
      (fun x hx => (h₁ x (mem_filter.mp hx).1).1) (fun _ hx => (mem_filter.mp hx).2)
  have hh : (B.card:ℝ)*T ≤ 96*b*C*L P.card*P.card^3 := by
    rw [← card_image_of_injective B flip_inj]
    apply skewed_count (d:=d) hC hc ht hb hn hd
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact backwards_mem (opposite_mem (hs (mem_filter.mp hy).1))
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      have he := (mem_filter.mp hy).1
      rw [flip,backwards_motion (opposite_mem (hs he))]
      exact (h₂ _ he).1
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hy).2
  have he : S ⊆ A ∪ B := by
    intro x hx
    have h := unequal_skew ht (hu x hx) (h₁ x hx).2 (h₂ x hx).2
      (comparisons_mono (offDiag_mono hd) _ (hs hx))
    exact mem_union.mpr (h.imp (fun h => mem_filter.mpr ⟨hx,h⟩) (fun h => mem_filter.mpr ⟨hx,h⟩))
  have hu' := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card he).trans (card_union_le _ _))
  rw [Nat.cast_add] at hu'
  linarith [mul_le_mul_of_nonneg_right hu' (show 0 ≤ T by linarith)]

end Cells
end Erdos89
end
end


/- GridError -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89
open Motion

namespace Cells

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (d : Cells ι κ)
variable {P : Finset ℂ} {C b T : ℝ} {G : Finset Motion} {g : Motion} {c : ι × κ}

variable {H B N : ℝ} {E : Finset Segment} [Add ι]

set_option maxHeartbeats 2000000 in
def test (P : Finset ℂ) (H T : ℝ) (E : Finset Segment) :=
  (d.U.offDiag \ E).filter fun p => d.Unequal P H T p

set_option maxHeartbeats 2000000 in
def unequalPairs (P : Finset ℂ) (H T : ℝ) :=
  (d.U ×ˢ d.U).filter fun p => d.Unequal P H T p

variable {d}

set_option maxHeartbeats 2000000 in
theorem Cover.unequal_estimate (h : d.Cover P b 0 E B N) (hC : SparseCount C)
    (hc : 0 ≤ C) (ht : 1 ≤ T) (hb : 1 ≤ b) (hn : 0 < P.card) (hd : d.U ⊆ P) (hH : 2 ≤ H) :
    ((comparisons (d.test P H T E) lengthOf).card : ℝ) * T ≤
      (N + 128*C*P.card^3*Real.log H) * T + B * (192 * b * C * L P.card * P.card^3) := by
  obtain ⟨J,A,F,hJ,hF,hA,hcov⟩ := h.witness
  let S := comparisons (d.test P H T E) lengthOf
  obtain ⟨F₀,hF₀,hh⟩ := end_cost (P:=P) hC hc hH
  let R := fun y => A y ∩ (S \ F₀)
  have hsub : S ⊆ (F ∪ F₀) ∪ J.biUnion R := by
    intro z hz
    by_cases he : z ∈ F₀
    · exact mem_union_left _ (mem_union_right _ he)
    have h' := hcov (comparisons_mono (filter_subset _ _) _ hz)
    rcases mem_union.mp h' with h|h
    · exact mem_union_left _ (mem_union_left _ h)
    obtain ⟨y,hy,hz'⟩ := mem_biUnion.mp h
    exact mem_union_right _ (mem_biUnion.mpr ⟨y,hy,mem_inter.mpr ⟨hz',mem_sdiff.mpr ⟨hz,he⟩⟩⟩)
  have he := ((card_le_card hsub).trans (card_union_le _ _)).trans
    (Nat.add_le_add_left card_biUnion_le _)
  have ht' : 0 < T := by linarith
  have he' := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr he) ht'.le
  push_cast at he'
  apply he'.trans
  rw [add_mul,sum_mul]
  have hv := Nat.cast_le (α:=ℝ) |>.mpr (card_union_le F F₀)
  rw [Nat.cast_add] at hv
  apply add_le_add (mul_le_mul_of_nonneg_right (hv.trans (add_le_add hF hF₀)) ht'.le)
  have hl := log_scale_nonneg P.card
  have hb' : 0 < b := by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_right hJ (by positivity))
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro y hy
  have hs : R y ⊆ all d.U := inter_subset_left.trans (hA y hy).subset
  have hm (x) (hx : x ∈ R y) := hh x (comparisons_mono (offDiag_mono hd) _ (hs hx))
    (mem_sdiff.mp (mem_inter.mp hx).2).2
  apply unequal_cost (H:=H) (d:=Cells.mk d.U d.X y) (S:=R y) hC hc ht hb hn hd hs
    (fun x hx => ⟨((hA y hy).ready x (mem_inter.mp hx).1).1,(hm x hx).1⟩)
    (fun x hx => ⟨((hA y hy).rev x (mem_inter.mp hx).1).1,(hm x hx).2⟩)
  intro z hz
  have hmem : z ∈ S := (mem_sdiff.mp (mem_inter.mp hz).2).1
  exact (mem_filter.mp (mem_comparisons.mp hmem).1).2

set_option maxHeartbeats 2000000 in
theorem Cover.unequal (h : d.Cover P b 0 E B N) (hC : SparseCount C)
    (hc : 0 ≤ C) (ht : 1 ≤ T) (hb : 1 ≤ b) (hn : 0 < P.card) (hd : d.U ⊆ P) (hH : 2 ≤ H) :
    ((d.unequalPairs P H T).card:ℝ) ≤ P.card + (E.card:ℝ) +
      Real.sqrt ((distinctDistances P:ℝ) * (N + 128*C*P.card^3*Real.log H +
        B * (192*b*C*L P.card*P.card^3) / T)) := by
  have hu : d.unequalPairs P H T ⊆ (d.U.diag ∪ E) ∪ d.test P H T E := by
    intro p hp
    obtain ⟨h,hh⟩ := mem_filter.mp hp
    rw [← diag_union_offDiag] at h
    by_cases h' : p ∈ E
    · exact mem_union_left _ (mem_union_right _ h')
    rcases mem_union.mp h with he|he
    · exact mem_union_left _ (mem_union_left _ he)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨he,h'⟩,hh⟩)
  have he := h.unequal_estimate hC hc ht hb hn hd hH
  have ht' : 0 < T := by linarith
  have hsub : d.test P H T E ⊆ P.offDiag :=
    (filter_subset _ _).trans (sdiff_subset.trans (offDiag_mono hd))
  have hp := Nat.cast_le (α:=ℝ) |>.mpr (((card_le_card hu).trans (card_union_le _ _)).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  rw [diag_card] at hp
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


/- GridBudget -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {C H T B N : ℝ}

set_option maxHeartbeats 2000000 in
def budget (n D : ℕ) (C H T B N : ℝ) :=
  n + N + sqrt (D * (256*C*n^3*Real.log H + B^2*5*(304*625^3*C*L n*n^3)/T))

structure Budget (P : Finset ℂ) (z : ℂ → ℂ) (H T R : ℝ) : Prop where
  unequal : ∀ s : ℝ, (((planeCells P z s).unequalPairs P H T).card:ℝ) ≤ R
  poor : ∀ (s : ℝ), ∀ U ⊆ P, 625*((planeCells U z s).rows.card:ℝ)*T ≤ H^2 →
    (((planeCells U z s).poor P T).card:ℝ) ≤ R

set_option maxHeartbeats 2000000 in
theorem Coordinate.to_budget {a : Coordinate P} (hl : Listed P a.val B N)
    (hC : SparseCount C) (hc : 0 ≤ C) (hH : 2 ≤ H) (ht : 1 ≤ T) (hn : 0 < P.card) :
    Budget P a.val H T (budget P.card (distinctDistances P) C H T B N) := by
  have hv := Real.log_nonneg (show 1 ≤ H by linarith)
  have hh := log_scale_nonneg P.card
  constructor
  · intro s
    obtain ⟨E,he,h⟩ := Coordinate.cover (a:=a) (T:=0) s hl hC hc hH
      (Subset.rfl : P ⊆ P) (by rw [mul_zero]; exact sq_nonneg _)
    apply (h.unequal hC hc ht (by norm_num) hn Subset.rfl hH).trans
    unfold budget
    apply add_le_add (add_le_add le_rfl he)
    apply Real.sqrt_monotone
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply add_le_add
    · exact le_of_eq (by ring)
    gcongr <;> norm_num
  intro s U hu hr
  obtain ⟨E,he,h⟩ := Coordinate.cover (a:=a) s hl hC hc hH hu hr
  apply (h.poor_le hC hc ht (by norm_num) hn hu).trans
  unfold budget
  apply add_le_add (add_le_add le_rfl he)
  apply Real.sqrt_monotone
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  gcongr
  norm_num

end Erdos89.Scale
end
end


/- MedianGrid -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

set_option maxHeartbeats 2000000 in
def coarse (z : ℂ → ℂ) (s : ℝ) := grid (scaleBy s z)

set_option maxHeartbeats 2000000 in
theorem scale_dist {s : ℝ} (hs : 0 ≤ s) (z : ℂ → ℂ) (x y : ℂ) :
    ‖scaleBy s z x - scaleBy s z y‖ = s * dist (z x) (z y) := by
  rw [scaleBy,scaleBy,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hs,dist_eq_norm]

set_option maxHeartbeats 2000000 in
theorem local_labels {s R : ℝ} {m : ℕ} (hs : 0 ≤ s) (hm : 2*s*R+1 ≤ m)
    (x : ℂ) :
    (((ball P z x R).image (coarse z s)).card:ℝ) ≤ gridCount Bool m := by
  apply grid_card
  intro i hi j hj t
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
  apply (Axes.plane.gap (scaleBy s z a) (scaleBy s z b) t).trans
  rw [scale_dist hs]
  have h₁ : dist (z a) (z b) ≤ 2*R := by
    linarith [dist_triangle_left (z a) (z b) (z x),(mem_filter.mp ha).2,(mem_filter.mp hb).2]
  linarith [mul_le_mul_of_nonneg_left h₁ hs]

set_option maxHeartbeats 2000000 in
def low (P : Finset ℂ) (z : ℂ → ℂ) (s v : ℝ) :=
  P.filter fun x => freq P (coarse z s) (coarse z s x) < v

set_option maxHeartbeats 2000000 in
def high (P : Finset ℂ) (z : ℂ → ℂ) (s v : ℝ) :=
  P.filter fun x => v ≤ freq P (coarse z s) (coarse z s x)

variable {r : ℂ → ℝ} {R s v : ℝ}

set_option maxHeartbeats 2000000 in
theorem Radii.positive (h : Radii P z ρ r) (hi : Set.InjOn z (P : Set ℂ))
    (hv : 1 < ρ * P.card) {x} (hx : x ∈ P) : 0 < r x := by
  by_contra! hh
  have hs : ball P z x (r x) ⊆ {x} := by
    intro y hy
    obtain ⟨hy',he⟩ := mem_filter.mp hy
    have he' : z x = z y := dist_le_zero.mp (he.trans hh)
    exact mem_singleton.mpr (hi hx hy' he').symm
  have hl := (h.large x hx).trans (Nat.cast_le.mpr (card_le_card hs))
  simpa using hv.trans_le hl

set_option maxHeartbeats 2000000 in
theorem Radii.low (h : Radii P z ρ r) (hr : 0 < R) (hs : s*R = 4)
    {x} (hx : x ∈ P) (hh : R ≤ r x) :
    x ∈ low P z s (2*ρ*P.card) := by
  have hp : 0 < s := pos_of_mul_pos_left (by linarith : 0 < s*R) hr.le
  have hu : P.filter (fun y => coarse z s y = coarse z s x) ⊆
      P.filter (fun y => dist (z x) (z y) < r x) := by
    intro y hy
    obtain ⟨hy',he⟩ := mem_filter.mp hy
    have h₁ := Axes.plane.near (x:=scaleBy s z x) (y:=scaleBy s z y) he.symm
    rw [scale_dist hp.le] at h₁
    refine mem_filter.mpr ⟨hy',lt_of_lt_of_le (lt_of_mul_lt_mul_left ?_ hp.le) hh⟩
    linarith
  have hv : 0 < ρ * P.card := by
    have hu' : x ∈ P.filter (fun y => dist (z x) (z y) < r x) :=
      mem_filter.mpr ⟨hx,by rw [dist_self];exact hr.trans_le hh⟩
    exact (Nat.cast_pos.mpr (card_pos.mpr ⟨_,hu'⟩)).trans_le (h.small _ hx)
  exact mem_filter.mpr ⟨hx,((Nat.cast_le.mpr (card_le_card hu)).trans
    (h.small x hx)).trans_lt (by linarith)⟩

set_option maxHeartbeats 2000000 in
theorem local_tiny (hv : 0 ≤ v) (hs : 0 ≤ s) (he : s*R = 4) (x : ℂ) :
    (((ball (low P z s v) z x R).card):ℝ) ≤ 361 * v := by
  let A := ball (low P z s v) z x R
  let f := coarse z s
  have h₁ : (A.image f).card ≤ (361:ℝ) := by
    have h₀ := local_labels (P:=low P z s v) (z:=z) (m:=9) hs (by push_cast; linarith) x
    norm_num [gridCount] at h₀
    exact_mod_cast h₀
  change (A.card:ℝ) ≤ _
  rw [← freq_sum (show ∀ y ∈ A, f y ∈ A.image f from fun _ hy => mem_image_of_mem _ hy)]
  apply le_trans _ (mul_le_mul_of_nonneg_right h₁ hv)
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i hi
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
  have h₂ := (mem_filter.mp (mem_filter.mp hy).1).2
  exact le_trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter _
    (show A ⊆ P from (filter_subset _ _).trans (filter_subset _ _))))) h₂.le

set_option maxHeartbeats 2000000 in
theorem Radii.few_tiny (h : Radii P z ρ r) (hr : 0 < R) (he : s*R = 4)
    (hp : 0 < ρ*P.card) :
    (((P.filter fun x => r x ≤ R) \ high P z s (ρ*P.card/2048)).card:ℝ) ≤ P.card/4 := by
  let v := ρ*P.card/2048
  let X := (P.filter fun x => r x ≤ R) \ high P z s v
  let A := (X ×ˢ P).filter fun p => dist (z p.1) (z p.2) ≤ R
  have hs : 0 < s := pos_of_mul_pos_left (by linarith : 0 < s*R) hr.le
  have hl : (X.card:ℝ) * (ρ*P.card) ≤ A.card := by
    have ha : ∀ p ∈ A, p.1 ∈ X := fun _ ha => (mem_product.mp (mem_filter.mp ha).1).1
    rw [card_eq_sum_card_fiberwise ha,Nat.cast_sum,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro x hx
    obtain ⟨hx',hr'⟩ := mem_filter.mp (mem_sdiff.mp hx).1
    apply (h.large _ hx').trans
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun y => (x,y))
    · intro y hy
      obtain ⟨hy',hh⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy'⟩,hh.trans hr'⟩,rfl⟩
    exact fun u _ w _ eq => congrArg Prod.snd eq
  have hu : (A.card:ℝ) ≤ P.card * (361 * v) := by
    have ha : ∀ p ∈ A, p.2 ∈ P := fun _ ha => (mem_product.mp (mem_filter.mp ha).1).2
    rw [card_eq_sum_card_fiberwise ha,Nat.cast_sum,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro y _
    apply le_trans _ (local_tiny (P:=P) (z:=z) (v:=v) (by unfold v; positivity) hs.le he y)
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn Prod.fst
    · intro p hp'
      obtain ⟨h₁,rfl⟩ := mem_filter.mp hp'
      obtain ⟨h₂,h₃⟩ := mem_filter.mp h₁
      obtain ⟨hx,hx'⟩ := mem_sdiff.mp (mem_product.mp h₂).1
      have hx'' := (mem_filter.mp hx).1
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hx'',lt_of_not_ge
        (fun e => hx' (mem_filter.mpr ⟨hx'',e⟩))⟩,(dist_comm ..).le.trans h₃⟩
    exact fun a ha b hb eq => Prod.ext eq ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  apply le_of_mul_le_mul_right _ hp
  apply (hl.trans hu).trans
  unfold v
  linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) P.card) hp.le]

set_option maxHeartbeats 2000000 in
theorem median (hi : Set.InjOn z (P : Set ℂ)) (hn : 0 < P.card)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hv : 1 < ρ*P.card) :
    ∃ s : ℝ, 0 < s ∧
      (P.card:ℝ)/4 ≤ (high P z s (ρ*P.card/2048)).card ∧
      (P.card:ℝ)/2 ≤ (low P z s (2*ρ*P.card)).card := by
  obtain ⟨r,h⟩ := get_radii z hn hρ hρ'
  have hp : (0:ℝ) < P.card := by exact_mod_cast hn
  obtain ⟨x,hx,ha,hb⟩ := quantile P r (show 0 < (P.card:ℝ)/2 by positivity) (by linarith)
  let s := 4/r x
  have hr := h.positive hi hv hx
  have he : s*r x = 4 := div_mul_cancel₀ _ hr.ne'
  refine ⟨s,by unfold s; positivity,?_,?_⟩
  · let A := P.filter fun y => r y ≤ r x
    let B := high P z s (ρ*P.card/2048)
    have hl : (A.card:ℝ) ≤ ((A \ B).card:ℝ) + B.card := by
      have hu : A ⊆ (A \ B) ∪ B := by grind
      exact_mod_cast (card_le_card hu).trans (card_union_le _ _)
    have hu : ((A \ B).card:ℝ) ≤ P.card/4 := h.few_tiny hr he (by linarith)
    change _ ≤ (B.card:ℝ)
    change _ ≤ (A.card:ℝ) at ha
    linarith
  have hh : P ⊆ (P.filter fun y => r y < r x) ∪ low P z s (2*ρ*P.card) := by
    intro y hy
    rcases lt_or_ge (r y) (r x) with ht|ht
    · exact mem_union_left _ (mem_filter.mpr ⟨hy,ht⟩)
    exact mem_union_right _ (h.low hr he hy ht)
  have hl := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hh).trans (card_union_le _ _))
  rw [Nat.cast_add] at hl
  linarith

end Erdos89.Scale
end
end


/- RichCells -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

variable {R T s v : ℝ}

set_option maxHeartbeats 2000000 in
theorem high_sub : high P z s v ⊆ P := filter_subset _ _

set_option maxHeartbeats 2000000 in
theorem low_sub : low P z s v ⊆ P := filter_subset _ _

set_option maxHeartbeats 2000000 in
theorem high_count : (((high P z s v).image (coarse z s)).card:ℝ) * v ≤ P.card := by
  let A := high P z s v
  let f := coarse z s
  rw [← nsmul_eq_mul,← sum_const]
  apply le_trans (b:= ∑ i ∈ A.image f, freq P f i)
  · apply sum_le_sum
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp hx).2
  apply (sum_le_sum_of_subset_of_nonneg (image_mono f high_sub) (fun _ _ _ => freq_nonneg ..)).trans_eq
  exact freq_sum fun _ h => mem_image_of_mem _ h

set_option maxHeartbeats 2000000 in
theorem low_count (hv : 0 ≤ v) {U : Finset ℂ} (hu : U ⊆ P) :
    ((low P z s v ∩ U).card:ℝ) ≤ ((U.image (coarse z s)).card:ℝ)*v := by
  let A := low P z s v ∩ U
  let f := coarse z s
  have hi : ∀ x ∈ A, f x ∈ U.image f := fun _ hx => mem_image_of_mem _ (mem_inter.mp hx).2
  have hp : A ⊆ P := inter_subset_right.trans hu
  rw [← freq_sum hi,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i _
  by_cases he : i ∈ A.image f
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hp))).trans
      (mem_filter.mp (mem_inter.mp hx).1).2.le
  have he' : A.filter (fun x => f x = i) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact he (mem_image.mpr ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)
  change ((A.filter _).card:ℝ) ≤ _
  rw [he',card_empty,Nat.cast_zero]
  exact hv

set_option maxHeartbeats 2000000 in
theorem Budget.cut (h : Budget P z H T R) (ht : 1 ≤ T)
    (hv : P.card * T^5 ≤ H^2 * v)
    (hc : (P.card:ℝ)/4 ≤ (high P z s v).card) :
    ((P \ high P z s (v/T^8)).card:ℝ) * P.card ≤ 4 * R := by
  let A := high P z s v
  let B := P \ high P z s (v/T^8)
  have hs : A ×ˢ B ⊆ (planeCells P z s).unequalPairs P H T := by
    intro p hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    obtain ⟨hx',hh⟩ := mem_filter.mp hx
    obtain ⟨hy',he⟩ := mem_sdiff.mp hy
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hx',hy'⟩,hv.trans
      (mul_le_mul_of_nonneg_left hh (sq_nonneg _)),?_⟩
    have hl : freq P (coarse z s) (coarse z s p.2) < v/T^8 :=
      lt_of_not_ge fun e => he (mem_filter.mpr ⟨hy',e⟩)
    have ht' : 0 < T := by linarith
    rw [lt_div_iff₀ (by positivity),mul_comm] at hl
    exact hl.trans_le hh
  have he := (Nat.cast_le.mpr (card_le_card hs)).trans (h.unequal s)
  rw [card_product,Nat.cast_mul] at he
  change _ ≤ (A.card:ℝ) at hc
  change (B.card:ℝ) * P.card ≤ _
  linarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg B.card)]

end Erdos89.Scale
end
end
