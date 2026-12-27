import Mathlib
import Conjectures.Erdos.P89.FreePartners

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- RoadArea -/
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Small
open Erdos89.Lattice Motion Local FinitePlace

variable {P U V W S U' V' : Finset ℂ} {F : StableField}
    {C H R Y J N K Q Z B M T L₀ u v w : ℝ} {k m n a l : ℕ}
    {b : Bool} {p : Place F.K} {X : Axis P F b} {x y : ℂ}
    {D E : Finset Segment} {A : Finset Comparison} {g : Motion} {s : Segment} {z : Comparison}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I O O' : Finset ι} {i : ι}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma traded (hz : z ∈ all P) : z.swap ∈ all P := by
  obtain ⟨h₁,h₂,h₃⟩ := mem_comparisons.mp hz
  exact mem_comparisons.mpr ⟨h₂,h₁,h₃.symm⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma trade_motion (hz : z ∈ all P) : ofPair z.swap = Classes.back false (ofPair z) := by
  obtain ⟨h₁,h₂,_⟩ := mem_comparisons.mp hz
  apply eq_of_agree (mem_offDiag.mp h₂).2.2
  · have he := (first z).symm
    have hh : (ofPair z.swap).act z.2.1 = z.1.1 := first z.swap
    rw [hh,he]
    exact (Classes.back_left false (unit hz) z.1.1).symm
  · have he := (second (z:=z) (vec_ne_zero h₁)).symm
    have hh : (ofPair z.swap).act z.2.2 = z.1.2 := second (z:=z.swap) (vec_ne_zero h₂)
    rw [hh,he]
    exact (Classes.back_left false (unit hz) z.1.2).symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma trade_middle (hz : z ∈ all P) (hm : Middle P H (ofPair z)) :
    Middle P H (ofPair z.swap) := by
  rw [trade_motion hz]
  have h : mass P (Classes.back false (ofPair z)) = mass P (ofPair z) :=
    Classes.back_num false P P (unit hz)
  exact ⟨Classes.back_unit false (unit hz),by rw [h]; exact hm.2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma trade_both (h : Both P H A) : Both P H (A.image Prod.swap) := by
  constructor
  · constructor
    · intro z hz
      obtain ⟨z,hz',rfl⟩ := mem_image.mp hz
      exact traded (h.direct.all hz')
    intro z hz
    obtain ⟨z,hz',rfl⟩ := mem_image.mp hz
    exact trade_middle (h.direct.all hz') (h.direct.mid z hz')
  constructor
  · intro z hz
    obtain ⟨z,hz',rfl⟩ := mem_image.mp hz
    obtain ⟨z,hz'',rfl⟩ := mem_image.mp hz'
    exact traded (z:=Cells.flip z) (h.flip.all (mem_image_of_mem Cells.flip hz''))
  intro z hz
  obtain ⟨z,hz',rfl⟩ := mem_image.mp hz
  obtain ⟨z,hz'',rfl⟩ := mem_image.mp hz'
  have he := mem_image_of_mem Cells.flip hz''
  exact trade_middle (z:=Cells.flip z) (h.flip.all he) (h.flip.mid _ he)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma switch_both (h : Both P H A) : Both P H (A.image opposite) := by
  refine ⟨h.other,?_⟩
  rw [image_image,show opposite ∘ opposite = id by rfl,image_id]
  exact h.direct

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma ordered_compare (h : Many P H T D D) (f : ℂ → ℝ) :
    ∃ A, Both P H A ∧ (∀ z ∈ A, z.1 ∈ D ∧ z.2 ∈ D ∧ f z.1.1 ≤ f z.2.1) ∧
      T < 2*(A.card:ℝ) := by
  obtain ⟨A,ha,h₁,h₂,hh⟩ := h
  let q (z : Comparison) := f z.1.1 ≤ f z.2.1
  by_cases hq : T < 2*((A.filter q).card:ℝ)
  · refine ⟨_,ha.mono (filter_subset q A),?_,hq⟩
    intro z hz
    obtain ⟨hz,hq⟩ := mem_filter.mp hz
    exact ⟨h₁ _ hz,h₂ _ hz,hq⟩
  let E := A.filter fun z => ¬q z
  have he : ((A.filter q).card:ℝ) + E.card = A.card := by
    exact_mod_cast card_filter_add_card_filter_not (s:=A) q
  refine ⟨_,trade_both (ha.mono (show E ⊆ A from filter_subset ..)),?_,?_⟩
  · intro z hz
    obtain ⟨z,hz',rfl⟩ := mem_image.mp hz
    obtain ⟨hz'',hl⟩ := mem_filter.mp hz'
    exact ⟨h₂ _ hz'',h₁ _ hz'',le_of_not_ge hl⟩
  rw [card_image_of_injective _ Prod.swap_injective]
  linarith
end Erdos89.Small

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Small
open Erdos89.Lattice Motion Local FinitePlace

variable {P U V W S U' V' : Finset ℂ} {F : StableField}
    {C H R Y J N K Q Z B M T L₀ u v w : ℝ} {k m n a l : ℕ}
    {b : Bool} {p : Place F.K} {X : Axis P F b} {x y : ℂ}
    {D E : Finset Segment} {A : Finset Comparison} {g : Motion} {s : Segment} {z : Comparison}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I O O' : Finset ι} {i : ι}

variable {L : ℂ → Finset ι} {f : ℂ → ℝ} {T₀ : Finset (Finset ι)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def outliers (axes : ι → Pair P F) (ps : ι → Place F.K) (I : Finset ι) (x : ℂ) :=
  I.filter fun i => x ∈ (axes i).bad (ps i) P

structure Ranked (axes : ι → Pair P F) (ps : ι → Place F.K) (I : Finset ι) (k : ℕ)
    (x : ℂ) (O : Finset ι) (v : ℝ) : Prop where
  size : O.card = k
  sub : O ⊆ I
  out : Out axes ps O x
  low : ∀ i ∈ O, (prime (ps i):ℝ) ≤ v
  fill : ∀ i ∈ I, x ∈ (axes i).bad (ps i) P → (prime (ps i):ℝ) ≤ v → i ∈ O

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma initial (hp : Set.InjOn (prime ∘ ps) ↑I) (hk : 0 < k)
    (hx : k ≤ (outliers axes ps I x).card) :
    ∃ O v, Ranked axes ps I k x O v := by
  let S := outliers axes ps I x
  let q (i : ι) : ℝ := prime (ps i)
  obtain ⟨O,hO,hmin⟩ := exists_min_image (S.powersetCard k) (fun D => ∑ i ∈ D, q i)
    (powersetCard_nonempty.mpr hx)
  obtain ⟨hs,ho⟩ := mem_powersetCard.mp hO
  obtain ⟨j,hj,hmax⟩ := exists_max_image O q (card_pos.mp (ho.symm ▸ hk))
  have hsub : O ⊆ I := hs.trans (filter_subset ..)
  refine ⟨O,q j,ho,hsub,fun i hi => (mem_filter.mp (hs hi)).2,hmax,?_⟩
  intro i hi he hle
  by_contra hn
  have h' : i ∉ O.erase j := notMem_mono (erase_subset ..) hn
  have ht : insert i (O.erase j) ∈ S.powersetCard k := by
    refine mem_powersetCard.mpr ⟨insert_subset (mem_filter.mpr ⟨hi,he⟩)
      ((erase_subset ..).trans hs),?_⟩
    rw [card_insert_of_notMem h',card_erase_of_mem hj,ho]
    omega
  have hm := hmin _ ht
  rw [sum_insert h'] at hm
  have hl : q i ≤ q j := hle
  have heq : q i = q j := by linarith [sum_erase_add O q hj]
  have heq' : prime (ps i) = prime (ps j) := Nat.cast_injective (R:=ℝ) heq
  exact hn ((hp hi (hsub hj) heq').symm ▸ hj)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma first_lists (hp : Set.InjOn (prime ∘ ps) ↑I) (hk : 0 < k)
    (h : ∀ x ∈ U, k ≤ (outliers axes ps I x).card) :
    ∃ (L : ℂ → Finset ι) (f : ℂ → ℝ), ∀ x ∈ U, Ranked axes ps I k x (L x) (f x) := by
  have h' (x) : ∃ O v, x ∈ U → Ranked axes ps I k x O v := by
    by_cases hx : x ∈ U
    · obtain ⟨O,v,hv⟩ := initial hp hk (h x hx)
      exact ⟨O,v,fun _ => hv⟩
    · exact ⟨∅,0,fun hu => (hx hu).elim⟩
  choose L f hf using h'
  exact ⟨L,f,hf⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma large_product (hx : s.1 ∈ (axes i).bad (ps i) P)
    (hy : s.2 ∈ partner axes ps O M s.1) (hi : i ∈ O) :
    1 < (axes i).product (ps i) s := by
  obtain ⟨_,b,hb⟩ := Pair.bad_iff.mp hx
  have hm (b : Bool) := inside_axis hi b s.2 (safe_inside (partner_safe hy))
  rw [Pair.both (axes i) (ps i) b]
  have hq : 1 ≤ val (ps i) ((axes i (!b)).delta s) := by
    by_cases h : val (ps i) ((axes i (!b)).atPt s.1) ≤ 1
    · exact le_of_not_gt fun he => partner_ne hy hi (!b)
        ((red_iff (hm (!b)) h).mpr he).symm
    exact (far_delta (lt_of_not_ge h) (hm (!b))).le
  have he := mul_le_mul_right hq (val (ps i) ((axes i b).delta s))
  rw [mul_one] at he
  exact lt_of_lt_of_le (far_delta hb (hm b)) he

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def SortedPair (L : ℂ → Finset ι) (f : ℂ → ℝ) (axes : ι → Pair P F) (ps : ι → Place F.K)
    (M : ℝ) (U : Finset ℂ) (s : Segment) :=
  s.1 ∈ U ∧ s.2 ∈ U ∧ f s.1 ≤ f s.2 ∧ s.2 ∈ partner axes ps (L s.1) M s.1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Ordered (L : ℂ → Finset ι) (f : ℂ → ℝ) (axes : ι → Pair P F) (ps : ι → Place F.K)
    (M : ℝ) (U : Finset ℂ) (z : Comparison) :=
  SortedPair L f axes ps M U z.1 ∧ SortedPair L f axes ps M U z.2 ∧ f z.1.1 ≤ f z.2.1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Ordered.overlap (h : Ordered L f axes ps M U z)
    (hl : ∀ x ∈ U, Ranked axes ps I k x (L x) (f x))
    (hz : z ∈ all P) (hi : i ∈ L z.1.1) :
    i ∈ L z.2.1 ∨ i ∈ L z.2.2 := by
  have h₁ := hl _ h.1.1
  have h₂ := hl _ h.2.1.1
  have h₃ := hl _ h.2.1.2.1
  have he := large_product (s:=z.1) (h₁.out i hi) h.1.2.2.2 hi
  rw [Pair.product_eq _ _ hz] at he
  have hf := (h₁.low _ hi).trans h.2.2
  obtain ⟨ha,hb,-⟩ := mem_offDiag.mp (mem_comparisons.mp hz).2.1
  by_contra! hh
  exact he.not_ge (Pair.product_le (mem_product.mpr
    ⟨Classical.byContradiction fun h' => hh.1 (h₂.fill _ (h₁.sub hi) (mem_sdiff.mpr ⟨ha,h'⟩) hf),
      Classical.byContradiction fun h' => hh.2 (h₃.fill _ (h₁.sub hi) (mem_sdiff.mpr ⟨hb,h'⟩)
        (hf.trans h.2.1.2.2.1))⟩))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Ordered.one_inside (h : Ordered L f axes ps M U z)
    (hl : ∀ x ∈ U, Ranked axes ps I k x (L x) (f x))
    (hz : z ∈ all P) (hi : i ∈ L z.1.1) :
    z.2.1 ∈ (axes i).common (ps i) P ∨ z.2.2 ∈ (axes i).common (ps i) P := by
  refine or_iff_not_imp_left.mpr fun he => ?_
  have hx := (mem_offDiag.mp (mem_comparisons.mp hz).2.1).1
  have h₁ := hl _ h.1.1
  have hi' := (hl _ h.2.1.1).fill i (h₁.sub hi) (mem_sdiff.mpr ⟨hx,he⟩)
    ((h₁.low _ hi).trans h.2.2)
  exact (mem_filter.mp (safe_inside (partner_safe h.2.1.2.2.2))).2 _ hi'
end Erdos89.Small

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Small
open Erdos89.Lattice Motion Local FinitePlace

variable {P U V W S U' V' : Finset ℂ} {F : StableField}
    {C H R Y J N K Q Z B M T L₀ u v w : ℝ} {k m n a l : ℕ}
    {b : Bool} {p : Place F.K} {X : Axis P F b} {x y : ℂ}
    {D E : Finset Segment} {A : Finset Comparison} {g : Motion} {s : Segment} {z : Comparison}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I O O' : Finset ι} {i : ι}

variable {L : ℂ → Finset ι} {f : ℂ → ℝ} {T₀ : Finset (Finset ι)}

structure Budget (I : Finset ι) (n : ℕ) (u v R B N : ℝ) : Prop where
  places : (I.card:ℝ) ≤ B
  list : (n:ℝ)+1 ≤ B
  count : B^(n+1)*B^(2*n) ≤ N
  slack : 1000*overhead n*v ≤ u
  save : 16 ≤ v
  gain : u^4 ≤ R

namespace Budget
variable (q : Budget I n u v R B N)
include q

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma b1 : 1 ≤ B := by linarith [q.list,Nat.cast_nonneg (α:=ℝ) n]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma bp : 0 < B := by linarith [q.b1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma vp : 0 < v := by linarith [q.save]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma ample : 1000*v ≤ u :=
  (mul_le_mul_of_nonneg_right (show 1000 ≤ 1000*overhead n by linarith [overhead_one n])
    q.vp.le).trans q.slack

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma area : 32*v^2 ≤ R := by
  have h : 1 ≤ u := by linarith [q.save,q.ample]
  have := q.vp
  have ht := pow_le_pow_left₀ (by positivity) q.ample 2
  exact (show 32*v^2 ≤ u^2 by nlinarith).trans
    ((pow_le_pow_right₀ h (by decide)).trans q.gain)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma range_bound (h : ∀ x ∈ U, L x ⊆ I ∧ (L x).card ≤ n) :
    ((U.image L).card:ℝ) ≤ B^(n+1) := by
  have hs : U.image L ⊆ Classes.shortLists I n := by
    intro D hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    exact Classes.mem_shortLists (h x hx).1 (Nat.cast_le.mpr (h x hx).2)
  have ht := Classes.card_shortLists q.b1 q.places (n:ℝ)
  rw [Nat.floor_natCast,Nat.cast_add,Nat.cast_one] at ht
  apply (Nat.cast_le.mpr (card_le_card hs)).trans (ht.trans ?_)
  rw [pow_succ',mul_comm B]
  have := q.bp
  exact (mul_le_mul_of_nonneg_right q.list (by positivity)).trans_eq (mul_comm ..)

variable (c : Campaign P I ps C H R Y J N K Q Z B M k m n)
include c

local instance resCount (p : Place F.K) : Fintype (Res p) := Fintype.ofFinite _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma label_bound (ho : O ⊆ I) (hn : O.card ≤ n) :
    (Fintype.card (∀ i : O × Bool, Res (ps i.1)):ℝ) ≤ B^(2*n) := by
  have := q.bp
  rw [Fintype.card_pi,Nat.cast_prod]
  apply (Finset.prod_le_prod₀ (g:=fun _ => B) (fun _ _ => Nat.cast_nonneg _) ?_).trans
  · rw [prod_const,card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_coe]
    exact pow_le_pow_right₀ q.b1 (by omega)
  intro i hi
  rw [← Nat.card_eq_fintype_card,FinitePlace.card_res]
  exact c.norm _ (ho i.1.property)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma partner_count (h : ∀ x ∈ U, L x ⊆ I ∧ (L x).card ≤ n) :
    ((U.image (fun x => partner axes ps (L x) M x)).card:ℝ) ≤ N := by
  have := q.bp
  apply (Spatial.image_by _ (q.range_bound h) (by positivity : 0 ≤ B^(2*n)) ?_).trans q.count
  intro W hw he
  obtain rfl|⟨x,hx⟩ := eq_empty_or_nonempty W
  · rw [image_empty,card_empty,Nat.cast_zero]; positivity
  let O := L x
  let g (x : ℂ) (i : O × Bool) := (axes i.1 (i.2)).residue (ps i.1) x
  have hg := (Nat.cast_le.mpr (card_le_univ (W.image g))).trans
    (q.label_bound c (h _ (hw hx)).1 (h _ (hw hx)).2)
  apply (Spatial.image_by _ hg (by norm_num : (0:ℝ) ≤ 1) ?_).trans_eq (mul_one _)
  intro S hs hf
  apply Nat.cast_le_one.mpr
  apply card_le_one.mpr
  intro p hp p' hp'
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hp
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hp'
  rw [he y (hs hy) x hx,he z (hs hz) x hx]
  have hm (i) (hi : i ∈ O) (b) :
      (axes i b).residue (ps i) y = (axes i b).residue (ps i) z :=
    congrFun (hf y hy z hz) (⟨i,hi⟩,b)
  ext w
  simp only [partner,mem_filter]
  refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi =>
    forall_congr' fun b => ?_
  rw [hm i hi b]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def roads (axes : ι → Pair P F) (ps : ι → Place F.K) (L : ℂ → Finset ι)
    (M : ℝ) (U V : Finset ℂ) :=
  (U ×ˢ V).filter fun s => s.2 ∈ partner axes ps (L s.1) M s.1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma tiles (h : ∀ x ∈ U, L x ⊆ I ∧ (L x).card ≤ n) :
    Tiled (roads axes ps L M U V) N := by
  convert (Tiled.by_first (V:=V) (fun x => partner axes ps (L x) M x) (fun E y => y ∈ E)).mono
    (q.partner_count c h) using 1
  ext
  simp [roads]

end Budget
end Erdos89.Small

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Small
open Erdos89.Lattice Motion Local FinitePlace

variable {P U V W S U' V' : Finset ℂ} {F : StableField}
    {C H R Y J N K Q Z B M T L₀ u v w : ℝ} {k m n a l : ℕ}
    {b : Bool} {p : Place F.K} {X : Axis P F b} {x y : ℂ}
    {D E : Finset Segment} {A : Finset Comparison} {g : Motion} {s : Segment} {z : Comparison}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I O O' : Finset ι} {i : ι}

variable {L : ℂ → Finset ι} {f : ℂ → ℝ} {T₀ : Finset (Finset ι)}

namespace Budget
variable (q : Budget I n u v R B N) (c : Campaign P I ps C H R Y J N K Q Z B M k m n)
    (d : GoodList I ps axes u n)
include q c d

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma missing (hv : V ⊆ P) (hv' : (P.card:ℝ) ≤ 4*v*V.card)
    (ho : O ⊆ I) (hn : O.card ≤ n) (x : ℂ) :
    ((V \ partner axes ps O M x).card:ℝ) ≤ V.card/2 := by
  have hu := d.up
  have hf := c.partner_loss d ho hn q.gain x
  have hm : V \ partner axes ps O M x ⊆ P \ partner axes ps O M x :=
    sdiff_subset_sdiff hv (Subset.refl _)
  apply (Nat.cast_le.mpr (card_le_card hm)).trans (hf.trans ?_)
  rw [← mul_div_assoc,div_le_iff₀ hu]
  have hh : 0 ≤ overhead n := by linarith [overhead_one n]
  calc
    _ ≤ 5*overhead n*(4*v*V.card) := by gcongr
    _ = V.card/2*(40*overhead n*v) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [q.vp,q.slack]) (by positivity)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma many (hu : U ⊆ P) (hv : V ⊆ P) (hu' : (P.card:ℝ) ≤ 4*v*U.card)
    (hv' : (P.card:ℝ) ≤ 4*v*V.card) (h : ∀ x ∈ U, L x ⊆ I ∧ (L x).card ≤ n) :
    Many P H (Local.scale P C/Y) (roads axes ps L M U V) (roads axes ps L M U V) := by
  let D := roads axes ps L M U V
  have hd : D ⊆ U ×ˢ V := filter_subset ..
  have he : (((U ×ˢ V) \ D).card:ℝ) ≤ U.card*((V.card:ℝ)/2) := by
    apply Spatial.count_by (f:=Prod.fst) (I:=U) (fun _ hs =>
      (mem_product.mp (mem_sdiff.mp hs).1).1) le_rfl (by positivity)
    intro W hw hf
    obtain rfl|⟨s,hs⟩ := eq_empty_or_nonempty W
    · rw [card_empty,Nat.cast_zero]; positivity
    have hx := (mem_product.mp (mem_sdiff.mp (hw hs)).1).1
    apply le_trans _ (q.missing c d hv hv' (h _ hx).1 (h _ hx).2 s.1)
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn Prod.snd
    · intro y hy
      obtain ⟨hy',hne⟩ := mem_sdiff.mp (hw hy)
      apply mem_sdiff.mpr
      refine ⟨(mem_product.mp hy').2,?_⟩
      rw [← hf _ hy _ hs]
      exact fun h' => hne (mem_filter.mpr ⟨hy',h'⟩)
    exact fun _ ha _ hb h => Prod.ext (hf _ ha _ hb) h
  have ht : (((U ×ˢ V) \ D).card:ℝ) + D.card = (U.card:ℝ)*V.card := by
    exact_mod_cast (card_sdiff_add_card_eq_card hd).trans (card_product ..)
  have hl : (U.card:ℝ)*V.card ≤ 2*D.card := by linarith
  apply c.stage.compare (q.tiles c h) (hd.trans (product_subset_product hu hv))
  have hv₀ := q.vp
  calc
    _ ≤ 4*v*U.card*(4*v*V.card) := by rw [sq]; gcongr
    _ = 16*v^2*((U.card:ℝ)*V.card) := by ring
    _ ≤ 16*v^2*(2*D.card) := by gcongr
    _ = 32*v^2*D.card := by ring
    _ ≤ R*D.card := mul_le_mul_of_nonneg_right q.area (by positivity)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma ordered (hu : U ⊆ P) (hu' : (P.card:ℝ) ≤ 2*v*U.card)
    (hl : ∀ x ∈ U, Ranked axes ps I a x (L x) (f x)) (hn : a ≤ n) :
    ∃ A, Both P H A ∧ (∀ z ∈ A, Ordered L f axes ps M U z) ∧
      Local.scale P C/Y < 2*(A.card:ℝ) := by
  have hv := q.vp
  have hU : U.Nonempty := by
    by_contra h'
    rw [not_nonempty_iff_eq_empty.mp h',card_empty,Nat.cast_zero,mul_zero] at hu'
    exact c.stage.np.not_ge hu'
  obtain ⟨t,ht⟩ := exists_median hU f
  let X := U.filter fun x => f x ≤ t
  let Y₁ := U.filter fun x => t ≤ f x
  have hs : X ⊆ U := filter_subset ..
  have ht' : Y₁ ⊆ U := filter_subset ..
  have hX : (P.card:ℝ) ≤ 4*v*X.card := hu'.trans
    ((mul_le_mul_of_nonneg_left ht.below (by positivity)).trans_eq (by unfold X;ring))
  have hY : (P.card:ℝ) ≤ 4*v*Y₁.card := hu'.trans
    ((mul_le_mul_of_nonneg_left ht.above (by positivity)).trans_eq (by unfold Y₁;ring))
  have h (x) (hx : x ∈ X) : L x ⊆ I ∧ (L x).card ≤ n :=
    ⟨(hl _ (hs hx)).sub, (hl _ (hs hx)).size.le.trans hn⟩
  have he (s) (h : s ∈ roads axes ps L M X Y₁) : SortedPair L f axes ps M U s := by
    obtain ⟨h,h'⟩ := mem_filter.mp h
    obtain ⟨ha,hb⟩ := mem_product.mp h
    exact ⟨hs ha,ht' hb,(mem_filter.mp ha).2.trans (mem_filter.mp hb).2,h'⟩
  obtain ⟨A,ha,hA,hc⟩ := ordered_compare (q.many c d (hs.trans hu) (ht'.trans hu) hX hY h) f
  exact ⟨A,ha,fun z hz => ⟨he _ (hA z hz).1,he _ (hA z hz).2.1,(hA z hz).2.2⟩,hc⟩

end Budget
end Erdos89.Small

end
end


/- BoundedOutliers -/
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Small
open Erdos89.Lattice Motion Local FinitePlace

variable {P U V W S U' V' : Finset ℂ} {F : StableField}
    {C H R Y J N K Q Z B M T L₀ u v w : ℝ} {k m n a l : ℕ}
    {b : Bool} {p : Place F.K} {X : Axis P F b} {x y : ℂ}
    {D E : Finset Segment} {A : Finset Comparison} {g : Motion} {s : Segment} {z : Comparison}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I O O' : Finset ι} {i : ι}

variable {L : ℂ → Finset ι} {f : ℂ → ℝ} {T₀ : Finset (Finset ι)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def records (P U : Finset ℂ) (L : ℂ → Finset ι) (I : Finset ι) (l : ℕ) (Y : ℝ) :=
  (I.powersetCard l).filter fun D => P.card/Y^40 ≤ ((U.filter fun x => D ⊆ L x).card:ℝ)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def noted (T : Finset (Finset ι)) (L : ℂ → Finset ι) (x : ℂ) := ∃ D ∈ T, D ⊆ L x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma record_count (hp : 0 < P.card) (hu : U ⊆ P)
    (hl : ∀ x ∈ U, (L x).card ≤ n) (hy : overhead n ≤ Y) (I : Finset ι) (l : ℕ) :
    ((records P U L I l Y).card:ℝ) ≤ Y^41 := by
  let T := records P U L I l Y
  have hy' : 0 < Y := by linarith [overhead_one n]
  have hp' : 0 < (P.card:ℝ) := by exact_mod_cast hp
  have hb : (T.card:ℝ)*(P.card/Y^40) ≤ (P.card:ℝ)*Y := by
    calc
      _ = ∑ _ ∈ T, (P.card:ℝ)/Y^40 := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ D ∈ T, ((U.filter fun x => D ⊆ L x).card:ℝ) :=
        sum_le_sum fun _ hd => (mem_filter.mp hd).2
      _ = ∑ x ∈ U, ((T.filter fun D => D ⊆ L x).card:ℝ) := by
        convert Spatial.swap_counts T U (fun D x => D ⊆ L x) using 1 <;> congr!
      _ ≤ ∑ _ ∈ U, Y := by
        refine sum_le_sum fun x hx => ?_
        have hs : (T.filter fun D => D ⊆ L x) ⊆ (L x).powerset :=
          fun _ h => mem_powerset.mpr (mem_filter.mp h).2
        apply (Nat.cast_le.mpr (card_le_card hs)).trans
        rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat]
        exact (choices_le (hl _ hx)).trans hy
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hu)) hy'.le
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (P.card:ℝ)/Y^40)
  exact hb.trans_eq (by field_simp)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma two_overhead (n : ℕ) : (2:ℝ)^n ≤ overhead n :=
  (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show n ≤ 2*n by omega)).trans
    (pow_le_pow_left₀ (by norm_num) (by norm_num) _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def shares (L : ℂ → Finset ι) (l : ℕ) (s : Segment) :=
  ∃ D ∈ (L s.1).powersetCard l, D ⊆ L s.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma shares_bound (hu : U ⊆ V) (hv : V ⊆ P)
    (hl : ∀ x ∈ U, L x ⊆ I ∧ (L x).card ≤ n)
    (hn : ∀ x ∈ U, ¬noted (records P V L I l Y) L x) (hy : overhead n ≤ Y) :
    (((U ×ˢ U).filter (shares L l)).card:ℝ)*(Y^2)^8 ≤ (P.card:ℝ)^2 := by
  have hy₁ : 1 ≤ Y := (overhead_one n).trans hy
  have hy' := zero_lt_one.trans_le hy₁
  have hb : (((U ×ˢ U).filter (shares L l)).card:ℝ) ≤ P.card*(Y*(P.card/Y^40)) := by
    apply Spatial.count_by (f:=Prod.fst) (I:=P)
      (fun _ hs => hv (hu (mem_product.mp (mem_filter.mp hs).1).1)) le_rfl (by positivity)
    intro B hb hf
    obtain rfl|⟨s,hs⟩ := eq_empty_or_nonempty B
    · rw [card_empty,Nat.cast_zero]; positivity
    have hx := (mem_product.mp (mem_filter.mp (hb hs)).1).1
    have he := hl _ hx
    apply (Classes.by_options (I:=(L s.1).powersetCard l) (D:=B)
      (X:=P.card/Y^40) (fun t D => D ⊆ L t.2) ?_ ?_).trans
    · exact mul_le_mul_of_nonneg_right ((sublists_card he.2 l).trans
        (two_overhead n |>.trans hy)) (by positivity)
    · intro t ht
      rw [← hf _ ht _ hs]
      exact (mem_filter.mp (hb ht)).2
    intro D hd W hw h
    obtain ⟨hd₁,hd₂⟩ := mem_powersetCard.mp hd
    have hc : ((V.filter fun x => D ⊆ L x).card:ℝ) ≤ P.card/Y^40 :=
      le_of_not_ge fun h' => hn s.1 hx ⟨D,mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨hd₁.trans he.1,hd₂⟩,h'⟩,hd₁⟩
    apply le_trans _ hc
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn Prod.snd
    · exact fun t ht => mem_filter.mpr
        ⟨hu (mem_product.mp (mem_filter.mp (hb (hw ht))).1).2,h t ht⟩
    exact fun _ h₁ _ h₂ h => Prod.ext (hf _ (hw h₁) _ (hw h₂)) h
  apply (mul_le_mul_of_nonneg_right hb (by positivity)).trans
  calc
    _ = (P.card:ℝ)^2 * (Y^17/Y^40) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity)
      ((div_le_one (by positivity)).mpr (pow_le_pow_right₀ hy₁ (by decide)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma rare_records (r : Regular P C H) (ha : Both P H A)
    (hl : ∀ x ∈ U, Ranked axes ps I (8*a) x (L x) (f x))
    (ho : ∀ z ∈ A, Ordered L f axes ps M U z)
    (hu : U ⊆ V) (hv : V ⊆ P) (hn : 8*a ≤ n)
    (hf : ∀ x ∈ U, ¬noted (records P V L I (4*a) Y) L x)
    (hl₀ : overhead n ≤ Y) (hy : 1024 ≤ Y) (hh : (Y^2)^4 ≤ H) :
    (A.card:ℝ) ≤ 2*(Local.scale P C/Y^2) := by
  let D := (U ×ˢ U).filter (shares L (4*a))
  have hs : D ⊆ P ×ˢ P :=
    (filter_subset ..).trans (product_subset_product (hu.trans hv) (hu.trans hv))
  have hD := shares_bound hu hv (fun x hx => ⟨(hl x hx).sub,(hl x hx).size.le.trans hn⟩) hf hl₀
  have hY : 1024 ≤ Y^2 := hy.trans (le_self_pow₀ (by linarith) (by decide))
  have he (z) (hz : z ∈ A) : left z ∈ D ∨ left (opposite z) ∈ D := by
    have h := ho _ hz
    have h' : 2*(4*a) ≤ (L z.1.1).card := by rw [(hl _ h.1.1).size]; omega
    obtain ⟨O,hd,hO|hO⟩ := dichotomy h' _ _ (fun i hi => h.overlap hl (ha.direct.all hz) hi)
    · exact Or.inl (mem_filter.mpr ⟨mem_product.mpr ⟨h.1.1,h.2.1.1⟩,O,hd,fun i hi => hO i hi⟩)
    · exact Or.inr (mem_filter.mpr ⟨mem_product.mpr ⟨h.1.1,h.2.1.2.1⟩,O,hd,fun i hi => hO i hi⟩)
  rw [two_mul]
  apply Classes.card_or _ _ he
  · exact fun _ hb h => single_part r (ha.direct.mono hb) hs h hY hh hD
  intro B hb h
  rw [← card_image_of_injective _ opposite_injective]
  apply single_part r (ha.mono hb).other hs _ hY hh hD
  intro z hz
  obtain ⟨z,hz',rfl⟩ := mem_image.mp hz
  exact h z hz'
end Erdos89.Small

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Small
open Erdos89.Lattice Motion Local FinitePlace

variable {P U V W S U' V' : Finset ℂ} {F : StableField}
    {C H R Y J N K Q Z B M T L₀ u v w : ℝ} {k m n a l : ℕ}
    {b : Bool} {p : Place F.K} {X : Axis P F b} {x y : ℂ}
    {D E : Finset Segment} {A : Finset Comparison} {g : Motion} {s : Segment} {z : Comparison}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I O O' : Finset ι} {i : ι}

variable {L : ℂ → Finset ι} {f : ℂ → ℝ} {T₀ : Finset (Finset ι)}

set_option maxRecDepth 110000 in
structure Cutoffs (I : Finset ι) (ps : ι → Place F.K) (M Y H : ℝ) (n a : ℕ) : Prop where
  base : 1024 ≤ Y
  factor : overhead n ≤ Y
  length : 8*a ≤ n
  pos : 0 < a
  height : ((Y^64)^17)^4 ≤ H
  prices : ∀ D ⊆ I, D.card = a → 2*M^9204*((Y^64)^17)^8 ≤ Classes.prodP ps D

namespace Cutoffs

variable (t : Cutoffs I ps M Y H n a)
include t

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma yp : 0 < Y := by linarith [t.base]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma y1 : 1 ≤ Y := by linarith [t.base]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma small_height : (Y^2)^4 ≤ H := by
  have hy := t.yp
  have h : Y^2 ≤ Y^64 := pow_le_pow_right₀ t.y1 (by decide)
  exact (pow_le_pow_left₀ (by positivity)
    (h.trans (le_self_pow₀ (one_le_pow₀ t.y1) (by decide))) _).trans t.height

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma cost (r : Regular P C H) (ha : Both P H A)
    (ho : O ⊆ I) (hn : O.card = 2*a)
    (hs : ∀ z ∈ A, Ends axes ps O M z) (hx : ∀ z ∈ A, Out axes ps O z.1.1) :
    (A.card:ℝ) ≤ Y*(4*(Local.scale P C/Y^64)) := by
  have hp (D) (hd : D ∈ O.powersetCard a) :=
    t.prices D ((mem_powersetCard.mp hd).1.trans ho) (mem_powersetCard.mp hd).2
  have hh : 1024 ≤ Y^64 := t.base.trans (le_self_pow₀ t.y1 (by decide))
  have h := t.length
  have hy := t.yp
  have he := scale_nn P r.pos
  exact (prescribed (n:=n) r ha hh t.height hp hn.ge (by omega) hs hx).trans
    (mul_le_mul_of_nonneg_right t.factor (by positivity))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma either (r : Regular P C H) (ha : Both P H A)
    (ho : O ⊆ I) (hn : O.card = 2*a)
    (hs : ∀ z ∈ A, Ends axes ps O M z ∨ Ends axes ps O M (opposite z))
    (hx : ∀ z ∈ A, Out axes ps O z.1.1) :
    (A.card:ℝ) ≤ 2*(Y*(4*(Local.scale P C/Y^64))) := by
  rw [two_mul]
  apply Classes.card_or _ _ hs
  · exact fun _ hb h => t.cost r (ha.mono hb) ho hn h (fun z hz => hx _ (hb hz))
  intro B hb h
  rw [← card_image_of_injective _ opposite_injective]
  apply t.cost r (switch_both (ha.mono hb)) (axes:=axes) ho hn
  · intro z hz
    obtain ⟨z,hz',rfl⟩ := mem_image.mp hz
    exact h z hz'
  intro z hz
  obtain ⟨z,hz',rfl⟩ := mem_image.mp hz
  exact hx z (hb hz')

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma on_record (r : Regular P C H) (ha : Both P H A)
    (hl : ∀ x ∈ U, Ranked axes ps I (8*a) x (L x) (f x))
    (ho : ∀ z ∈ A, Ordered L f axes ps M U z)
    (hs : O ⊆ I) (hn : O.card = 4*a) (hx : ∀ z ∈ A, O ⊆ L z.1.1) :
    (A.card:ℝ) ≤ Y*(2*(Y*(4*(Local.scale P C/Y^64)))) := by
  apply (Classes.by_options (D:=A) (I:=O.powersetCard (2*a))
    (X:=2*(Y*(4*(Local.scale P C/Y^64))))
    (fun z D => Ends axes ps D M z ∨ Ends axes ps D M (opposite z)) ?_ ?_).trans
  · have h := t.length
    have hy := t.yp
    have he := scale_nn P r.pos
    exact mul_le_mul_of_nonneg_right ((sublists_card (n:=n) (O:=O) (by omega) _).trans
      ((two_overhead n).trans t.factor)) (by positivity)
  · intro z hz
    have h := ho z hz
    have hp : 2*(2*a) ≤ O.card := by omega
    have he (D : Finset ι) (hD : D ∈ O.powersetCard (2*a)) :=
      safe_anti ((mem_powersetCard.mp hD).1.trans (hx z hz)) (partner_safe h.1.2.2.2)
    obtain ⟨D,hd,hD|hD⟩ := dichotomy hp _ _
      (fun i hi => h.one_inside hl (ha.direct.all hz) (hx z hz hi))
    · have hy := (mem_offDiag.mp (mem_comparisons.mp (ha.direct.all hz)).2.1).1
      exact ⟨D,hd,Or.inr ⟨he D hd,mem_filter.mpr ⟨hy,hD⟩⟩⟩
    · have hy := (mem_offDiag.mp (mem_comparisons.mp (ha.direct.all hz)).2.1).2.1
      exact ⟨D,hd,Or.inl ⟨he D hd,mem_filter.mpr ⟨hy,hD⟩⟩⟩
  intro D hd B hb he
  obtain ⟨hd',hn'⟩ := mem_powersetCard.mp hd
  apply t.either r (ha.mono hb) (hd'.trans hs) hn' he
  exact fun z hz => (hl _ (ho z (hb hz)).1.1).out.sub (hd'.trans (hx z (hb hz)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma popular (r : Regular P C H) (ha : Both P H A)
    (hl : ∀ x ∈ U, Ranked axes ps I (8*a) x (L x) (f x))
    (ho : ∀ z ∈ A, Ordered L f axes ps M U z)
    (hs : (T₀.card:ℝ) ≤ Y^41) (hn : T₀ ⊆ I.powersetCard (4*a))
    (hx : ∀ x ∈ U, noted T₀ L x) :
    (A.card:ℝ) ≤ 2*(Local.scale P C/Y^2) := by
  have hy := t.yp
  have he := scale_nn P r.pos
  apply (Classes.by_options (D:=A) (I:=T₀)
    (X:=Y*(2*(Y*(4*(Local.scale P C/Y^64)))))
    (fun z D => D ⊆ L z.1.1) (fun z hz => hx _ (ho z hz).1.1) ?_).trans
  · apply (mul_le_mul_of_nonneg_right hs (by positivity)).trans
    have hh : 4 ≤ Y^19 := (show 4 ≤ Y by linarith [t.base]).trans
      (le_self_pow₀ t.y1 (by decide))
    calc
      _ = 2*(Local.scale P C/Y^2)*(4/Y^19) := by field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr hh)
  intro D hd B hb h'
  obtain ⟨h₁,h₂⟩ := mem_powersetCard.mp (hn hd)
  exact t.on_record r (ha.mono hb) hl (fun z hz => ho _ (hb hz)) h₁ h₂ h'

end Cutoffs
end Erdos89.Small

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Small
open Erdos89.Lattice Motion Local FinitePlace

variable {P U V W S U' V' : Finset ℂ} {F : StableField}
    {C H R Y J N K Q Z B M T L₀ u v w : ℝ} {k m n a l : ℕ}
    {b : Bool} {p : Place F.K} {X : Axis P F b} {x y : ℂ}
    {D E : Finset Segment} {A : Finset Comparison} {g : Motion} {s : Segment} {z : Comparison}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I O O' : Finset ι} {i : ι}

variable {L : ℂ → Finset ι} {f : ℂ → ℝ} {T₀ : Finset (Finset ι)}

namespace Budget
variable (q : Budget I n u v R B N) (c : Campaign P I ps C H R Y J N K Q Z B M k m n)
    (d : GoodList I ps axes u n)
include q c d

variable (t : Cutoffs I ps M Y H n a)
include t

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma few (hu : U ⊆ P)
    (hl : ∀ x ∈ U, Ranked axes ps I (8*a) x (L x) (f x))
    (hc : ∀ A, Both P H A → (∀ z ∈ A, Ordered L f axes ps M U z) →
      (A.card:ℝ) ≤ 2*(Local.scale P C/Y^2)) :
    (U.card:ℝ) ≤ P.card/(2*v) := by
  have hv := q.vp
  have hy := t.yp
  rw [le_div_iff₀ (by positivity),mul_comm]
  by_contra! hh
  obtain ⟨A,hA,he,hgt⟩ := q.ordered c d hu hh.le hl t.length
  have hl' := scale_nn P c.stage.pos
  have hY : 4 ≤ Y := by linarith [t.base]
  apply hgt.not_ge
  calc
    _ ≤ 2*(2*(Local.scale P C/Y^2)) := by gcongr; exact hc A hA he
    _ = (Local.scale P C/Y)*(4/Y) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one hy).mpr hY)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma few_total (hv : V ⊆ P)
    (hl : ∀ x ∈ V, Ranked axes ps I (8*a) x (L x) (f x)) : (V.card:ℝ) ≤ P.card/v := by
  let T := records P V L I (4*a) Y
  have hc : (T.card:ℝ) ≤ Y^41 := record_count c.stage.nonempty hv
    (fun x hx => (hl x hx).size.le.trans t.length) t.factor I (4*a)
  have hs : T ⊆ I.powersetCard (4*a) := filter_subset ..
  have he : (V.card:ℝ) ≤ P.card/(2*v) + P.card/(2*v) := by
    apply Classes.card_or (fun x => noted T L x) (fun x => ¬noted T L x)
      (fun x _ => Classical.em _)
    · intro U hu h
      have hl' := fun x hx => hl x (hu hx)
      apply q.few c d t (hu.trans hv) hl'
      exact fun A ha ho => t.popular c.stage.toRegular ha hl' ho hc hs h
    intro U hu h
    have hl' := fun x hx => hl x (hu hx)
    apply q.few c d t (hu.trans hv) hl'
    exact fun A ha ho => rare_records c.stage.toRegular ha hl' ho hu hv t.length
      h t.factor t.base t.small_height
  exact he.trans_eq (by ring)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem bounded_outliers :
    ∃ S ⊆ P, ((P \ S).card:ℝ) ≤ P.card/v ∧
      ∀ x ∈ S, (outliers axes ps I x).card ≤ 8*a := by
  let S := P.filter fun x => (outliers axes ps I x).card ≤ 8*a
  refine ⟨S,filter_subset ..,?_,fun _ hx => (mem_filter.mp hx).2⟩
  have hx (x) (h : x ∈ P \ S) : 8*a ≤ (outliers axes ps I x).card := by
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp h
    exact le_of_not_ge fun he => hx' (mem_filter.mpr ⟨hx,he⟩)
  obtain ⟨L,f,hl⟩ := first_lists c.ip (Nat.mul_pos (by decide) t.pos) hx
  exact q.few_total c d t sdiff_subset hl

end Budget
end Erdos89.Small

end
end


/- HeavyTarget -/
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Small
open Erdos89.Lattice Motion Local FinitePlace

variable {P U V W S U' V' : Finset ℂ} {F : StableField}
    {C H R Y J N K Q Z B M T L₀ u v w : ℝ} {k m n a l : ℕ}
    {b : Bool} {p : Place F.K} {X : Axis P F b} {x y : ℂ}
    {D E : Finset Segment} {A : Finset Comparison} {g : Motion} {s : Segment} {z : Comparison}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I O O' : Finset ι} {i : ι}

namespace Energy
open Classes
variable {G : Finset Motion} {o : Bool} {α β : Type*} [DecidableEq α] [DecidableEq β]
    {X₁ : ℂ → α} {X₂ : ℂ → β} {r e : ℝ} {σ : α → β}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma area_thin (hu : U ⊆ P) (hr : 0 < r) (hz : 0 < Z)
    (hs : ((U.image X₁).card:ℝ) ≤ r)
    (ht : ∀ b, ((Classes.bin V X₂ b).card:ℝ) ≤ P.card/(r*Z^16)) (σ : α → β) :
    area U V X₁ X₂ σ ≤ P.card/Z^8 := by
  have hm : (U.card:ℝ) ≤ P.card := Nat.cast_le.mpr (card_le_card hu)
  have hh : area U V X₁ X₂ σ ^ 2 ≤ (U.image X₁).card *
      ∑ a ∈ U.image X₁, ((Classes.bin U X₁ a).card:ℝ) * (Classes.bin V X₂ (σ a)).card := by
    unfold area
    apply le_trans sq_sum_le_card_mul_sum_sq
    simp_rw [sq_sqrt (by positivity : 0 ≤ ((Classes.bin U X₁ _).card:ℝ) *
      (Classes.bin V X₂ _).card)]
    exact le_rfl
  apply le_of_sq_le_sq _ (by positivity)
  apply hh.trans
  calc
    _ ≤ r * ∑ a ∈ U.image X₁, ((Classes.bin U X₁ a).card:ℝ) * (P.card/(r*Z^16)) := by
      gcongr
      apply ht
    _ = r * (U.card*(P.card/(r*Z^16))) := by rw [← sum_mul,bin_sum]
    _ ≤ r * (P.card*(P.card/(r*Z^16))) := by gcongr
    _ = _ := by field_simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma aligns_sq (h : Aligns o U V X₁ X₂ g σ)
    (hu : U ⊆ P) (hv : V ⊆ P) (hr : 0 < r) (hz : 0 < Z)
    (hs : ((U.image X₁).card:ℝ) ≤ r)
    (ht : ∀ b, ((Classes.bin V X₂ b).card:ℝ) ≤ P.card/(r*Z^16)) :
    num o U V g ^ 2 ≤ 4*r*num o P P g + tax o U V X₁ X₂ g*(P.card/Z^8) := by
  have hw := area_thin hu hr hz hs ht σ
  have hn := num_nn o U V g
  have hm := num_mono hu hv o g
  have hp := tax_nonneg o U V X₁ X₂ g
  have hq : 0 ≤ area U V X₁ X₂ σ := sum_nonneg fun _ _ => sqrt_nonneg _
  let x := tax o U V X₁ X₂ g * area U V X₁ X₂ σ
  have hh : 2*num o U V g * √x ≤ num o U V g ^ 2 + x := by
    have hx : 0 ≤ x := mul_nonneg hp hq
    nlinarith [sq_sqrt hx,sq_nonneg (num o U V g-√x)]
  unfold x at hh
  linarith only [mul_le_mul_of_nonneg_left h.sqrt hn,hh,mul_le_mul_of_nonneg_left hw hp,
    mul_le_mul hs hm hn hr.le]

variable (j : Board P P C Z w H o G)
include j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma align_energy (hu : U ⊆ P) (hv : V ⊆ P) (hr : 0 < r)
    (hh : r*Z^8 ≤ H) (hs : ((U.image X₁).card:ℝ) ≤ r)
    (ht : ∀ b, ((Classes.bin V X₂ b).card:ℝ) ≤ P.card/(r*Z^16))
    (h : ∀ g ∈ G, ∃ σ, Aligns o U V X₁ X₂ g σ) :
    ∑ g ∈ G, num o U V g ^ 2 ≤ 1024*Local.scale P C / (Z^4)^2 := by
  have hz := j.zp; have hc := j.cp; have hl := j.lpos; have hn := j.np
  have he (g) (hg : g ∈ G) := aligns_sq (h g hg).choose_spec hu hv hr hz hs ht
  apply (sum_le_sum he).trans
  rw [sum_add_distrib,← mul_sum,← sum_mul]
  have hx := j.scale_pos
  have hm := ((le_div_iff₀ j.hp).mpr j.singletons).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hh)
  calc
    _ ≤ 4*r*(128*Local.scale P C/(r*Z^8)) +
        64*C*L P.card*(P.card:ℝ)^2*(P.card/Z^8) := add_le_add (mul_le_mul_of_nonneg_left hm (by positivity))
        (mul_le_mul_of_nonneg_right (j.tax_bound hu hv X₁ X₂) (by positivity))
    _ = 576*Local.scale P C/(Z^4)^2 := by unfold Local.scale; field_simp; ring
    _ ≤ _ := by gcongr; norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma back_energy (hu : U ⊆ P) (hv : V ⊆ P) (hr : 0 < r)
    (hh : r*Z^8 ≤ H) (hs : ((U.image X₁).card:ℝ) ≤ r)
    (ht : ∀ b, ((Classes.bin V X₂ b).card:ℝ) ≤ P.card/(r*Z^16))
    (h : ∀ g ∈ G, ∃ σ, Aligns o U V X₁ X₂ (back o g) σ) :
    ∑ g ∈ G, num o V U g ^ 2 ≤ 1024*Local.scale P C / (Z^4)^2 := by
  have he (g) (hg : g ∈ G.image (back o)) : ∃ σ, Aligns o U V X₁ X₂ g σ := by
    obtain ⟨g,hg',rfl⟩ := mem_image.mp hg
    exact h g hg'
  have hh' := align_energy j.reverse hu hv hr hh hs ht he
  rw [sum_image (back_inj o j.unit)] at hh'
  exact le_trans (le_of_eq (sum_congr rfl fun g hg => by rw [back_num o U V (j.unit g hg)])) hh'

end Energy
end Erdos89.Small

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Small
open Erdos89.Lattice Motion Local FinitePlace

variable {P U V W S U' V' : Finset ℂ} {F : StableField}
    {C H R Y J N K Q Z B M T L₀ u v w : ℝ} {k m n a l : ℕ}
    {b : Bool} {p : Place F.K} {X : Axis P F b} {x y : ℂ}
    {D E : Finset Segment} {A : Finset Comparison} {g : Motion} {s : Segment} {z : Comparison}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I O O' : Finset ι} {i : ι}

namespace Energy
open Classes
variable {G : Finset Motion} {o : Bool} {α β : Type*} [DecidableEq α] [DecidableEq β]
    {X₁ : ℂ → α} {X₂ : ℂ → β} {r e : ℝ} {σ : α → β}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma match_count (ha : A ⊆ Motion.all P)
    (hs : ∀ z ∈ A, z.1.1 ∈ S ∧ z.2.1 ∈ W ∧ z.1.2 ∈ U ∧ z.2.2 ∈ V) :
    (A.card:ℝ) ≤ ∑ g ∈ A.image ofPair, num false S W g * num false U V g := by
  rw [card_eq_sum_card_fiberwise (f:=ofPair) (t:=A.image ofPair)
    (fun _ hx => mem_image_of_mem _ hx),Nat.cast_sum]
  apply sum_le_sum
  intro g hg
  have hh : Set.MapsTo (Prod.fst : Comparison → Segment) (A.filter fun z => ofPair z = g)
      (hit false S W g ×ˢ hit false U V g : Finset Segment) := by
    intro z hz
    obtain ⟨hz',he⟩ := mem_filter.mp hz
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hs z hz'
    have h₅ := vec_ne_zero (mem_comparisons.mp (ha hz')).1
    rw [← he]
    apply mem_product.mpr
    constructor
    · exact mem_filter.mpr ⟨h₁,show (ofPair z).act z.1.1 ∈ W by rw [first]; exact h₂⟩
    · exact mem_filter.mpr ⟨h₃,show (ofPair z).act z.1.2 ∈ V by rw [second h₅]; exact h₄⟩
  apply (Nat.cast_le.mpr (card_le_card_of_injOn Prod.fst hh (source_injective ha g))).trans
  rw [card_product,Nat.cast_mul]
  exact le_rfl

variable (j : Board P P C Z w H o G)
include j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma press (hs : S ⊆ P) (hw : W ⊆ P) (hu : U ⊆ P) (hv : V ⊆ P)
    (hS : P.card * Z^2 ≤ S.card * H)
    (hg : ∀ g ∈ G, Forced o S W g X₁)
    (he : 0 < e)
    (hm : ∀ b, ((Classes.bin W X₁ b).card:ℝ) ≤ S.card * (e^2/Z^4)^2)
    (h : ∑ g ∈ G, num o U V g ^ 2 ≤ 1024*Local.scale P C/e^2) :
    ∑ g ∈ G, num o S W g * num o U V g ≤ pay P C S.card/Z := by
  have hh := j.forced_simple hs hw hg (by positivity) hm
  have hz := j.zp; have hc := j.cp; have hl := j.lpos; have hn := j.np
  have hk := j.pay_nn (Nat.cast_nonneg S.card)
  have ha : ∑ g ∈ G, rep o S W g * num o U V g ≤ 256*pay P C S.card/Z^2 := by
    apply le_of_sq_le_sq _ (by positivity)
    apply (Board.weight_cs hh h).trans
    rw [show (S.card:ℝ)*(S.card*(e^2/Z^4)^2) = (S.card*(e^2/Z^4))^2 by ring,
      Real.sqrt_sq (by positivity)]
    unfold pay Local.scale
    exact le_of_eq (by field_simp; ring)
  have hb : 2*∑ g ∈ G, num o U V g ≤ 256*pay P C S.card/Z^2 := by
    have hh := ((le_div_iff₀ j.hp).mpr j.singletons)
    apply (mul_le_mul_of_nonneg_left ((sum_le_sum fun g _ => num_mono hu hv o g).trans hh)
      (by norm_num : (0:ℝ) ≤ 2)).trans
    have h' := j.hp
    unfold Local.scale pay
    rw [← mul_div_assoc, div_le_div_iff₀ h' (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hS
      (by positivity : 0 ≤ 256*C*L P.card*(P.card:ℝ)^2)]
  have hsum (g) (hg : g ∈ G) := mul_le_mul_of_nonneg_right (num_le_rep o S W g) (num_nn o U V g)
  apply (sum_le_sum hsum).trans
  simp_rw [add_mul,sum_add_distrib,← mul_sum]
  apply (add_le_add ha hb).trans
  rw [← add_div, div_le_div_iff₀ (by positivity) hz]
  nlinarith only [mul_le_mul_of_nonneg_right (show 512 ≤ Z by linarith [j.base])
    (mul_nonneg hk hz.le)]

end Energy
end Erdos89.Small

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Small
open Erdos89.Lattice Motion Local FinitePlace

variable {P U V W S U' V' : Finset ℂ} {F : StableField}
    {C H R Y J N K Q Z B M T L₀ u v w : ℝ} {k m n a l : ℕ}
    {b : Bool} {p : Place F.K} {X : Axis P F b} {x y : ℂ}
    {D E : Finset Segment} {A : Finset Comparison} {g : Motion} {s : Segment} {z : Comparison}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I O O' : Finset ι} {i : ι}

variable {r : Comparison} {t : O → Bool}

structure Across (axes : ι → Pair P F) (ps : ι → Place F.K) (O : Finset ι)
    (M : ℝ) (z : Comparison) : Prop where
  first : z.1.1 ∈ inside axes ps O
  last : z.1.2 ∈ partner axes ps O M z.1.1
  target : z.2.1 ∈ inside axes ps O
  other : z.2.2 ∈ inside axes ps O

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Across.swapped (h : Across axes ps O M z) : Across axes ps O M (opposite z) :=
  ⟨h.first,h.last,h.other,h.target⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Across.flat (h : Across axes ps O M z) (hz : z ∈ all P) (hi : i ∈ O) :
    Classes.Straight (axes i) (ps i) false (ofPair z) := by
  have hu (b : Bool) : val (ps i) ((axes i b).delta z.1) = 1 :=
    (inside_axis hi b).unit h.first (safe_inside (partner_safe h.last)) (partner_ne h.last hi b)
  have he : (axes i).product (ps i) z.1 = 1 := by
    rw [Pair.both _ _ true,hu,hu,one_mul]
  have ht : z.2 ∈ (axes i).common (ps i) P ×ˢ (axes i).common (ps i) P :=
    mem_product.mpr ⟨(mem_filter.mp h.target).2 i hi,(mem_filter.mp h.other).2 i hi⟩
  exact fun b => (axes i b).coeff_unit _ hz (hu b) (Pair.is_unit b hz ht he)

structure MovesClass (D : Finset ℂ) {α : Type*} (X : ℂ → α) (g : Motion) : Prop where
  iff : ∀ x ∈ Classes.hit false D D g, ∀ y ∈ Classes.hit false D D g,
    X x = X y ↔ X (Spin.send false g x) = X (Spin.send false g y)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Across.moves (h : Across axes ps O M z) (hz : z ∈ all P) (t : O → Bool) :
    MovesClass (inside axes ps O) (code axes ps O t) (ofPair z) := by
  constructor
  intro x hx y hy
  have he (i : O) : (axes i (t i)).residue (ps i) x = (axes i (t i)).residue (ps i) y ↔
      (axes i (t i)).residue (ps i) (Spin.send false (ofPair z) x) =
      (axes i (t i)).residue (ps i) (Spin.send false (ofPair z) y) := by
    have hv := inside_axis (axes:=axes) (ps:=ps) i.property (t i)
    have hh := Classes.tilt_scale (axes i) (ps i) (movable hz) (Subset.refl _) (t i)
      (Classes.hit_sub inside_sub_P hx) (Classes.hit_sub inside_sub_P hy)
    rw [h.flat hz i.property (t i),one_mul] at hh
    unfold Axis.residue
    rw [red_iff (hv _ (mem_filter.mp hx).1) (hv _ (mem_filter.mp hy).1),
      red_iff (hv _ (mem_filter.mp hx).2) (hv _ (mem_filter.mp hy).2)]
    exact (congrArg (· < 1) hh).symm.to_iff
  exact ⟨fun h => funext fun i => (he i).mp (congrFun h i),
    fun h => funext fun i => (he i).mpr (congrFun h i)⟩

namespace MovesClass
variable {α : Type*} [DecidableEq α] [Nonempty α] {X : ℂ → α}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma forces (h : MovesClass U X g) (ha : S ⊆ U) (hb : V ⊆ U)
    (hs : ∀ x ∈ S, ∀ y ∈ S, X x = X y) :
    Classes.Forced false S V g X := by
  have he (x) (hx : x ∈ Classes.hit false S V g) : x ∈ Classes.hit false U U g :=
    mem_filter.mpr ⟨ha (mem_filter.mp hx).1,hb (mem_filter.mp hx).2⟩
  obtain h'|⟨x,hx⟩ := eq_empty_or_nonempty (Classes.hit false S V g)
  · exact ⟨Classical.arbitrary α,by simp [h']⟩
  exact ⟨X (Spin.send false g x),fun y hy => (h.iff _ (he y hy) _ (he x hx)).mp
    (hs _ (mem_filter.mp hy).1 _ (mem_filter.mp hx).1)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma inverse (h : MovesClass U X g) (hg : ‖g.u‖ = 1) (ha : S ⊆ U) (hb : V ⊆ U) :
    ∃ σ, Classes.Aligns false S V X X (Classes.back false g) σ := by
  let D := Classes.hit false S V (Classes.back false g)
  let j := Spin.send false (Classes.back false g)
  have he (x) (hx : x ∈ D) : j x ∈ Classes.hit false U U g := by
    apply mem_filter.mpr
    refine ⟨hb (mem_filter.mp hx).2,?_⟩
    unfold j
    rw [Classes.back_right false hg]
    exact ha (mem_filter.mp hx).1
  have hf (a : α) : ∃ b, ∀ x ∈ D, X x = a → X (j x) = b := by
    by_cases h' : ∃ x ∈ D, X x = a
    · obtain ⟨x,hx,rfl⟩ := h'
      refine ⟨X (j x),fun y hy h' => (h.iff _ (he y hy) _ (he x hx)).mpr ?_⟩
      unfold j
      rwa [Classes.back_right false hg,Classes.back_right false hg]
    exact ⟨Classical.arbitrary α,fun x hx he => (h' ⟨x,hx,he⟩).elim⟩
  choose σ hs using hf
  exact ⟨σ, fun x hx => hs _ x hx rfl⟩

end MovesClass
end Erdos89.Small

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Small
open Erdos89.Lattice Motion Local FinitePlace

variable {P U V W S U' V' : Finset ℂ} {F : StableField}
    {C H R Y J N K Q Z B M T L₀ u v w : ℝ} {k m n a l : ℕ}
    {b : Bool} {p : Place F.K} {X : Axis P F b} {x y : ℂ}
    {D E : Finset Segment} {A : Finset Comparison} {g : Motion} {s : Segment} {z : Comparison}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I O O' : Finset ι} {i : ι}

variable {α : Type} [DecidableEq α] [Nonempty α] {X₁ : ℂ → α} {r : ℝ} {G : Finset Motion}

set_option maxRecDepth 20000 in
structure Contest (P : Finset ℂ) (C H Z : ℝ) : Prop extends Regular P C H where
  one : 1 ≤ C
  base : 1024 ≤ Z
  room : (Z^1024)^80 ≤ P.card
  height : (Z^1024)^40 ≤ H

namespace Contest
variable (j : Contest P C H Z)
include j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma z1 : 1 ≤ Z := by linarith [j.base]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma zp : 0 < Z := by linarith [j.base]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma board (h : Good P H A) : Classes.Board P P C Z (Z^1024) H false (A.image ofPair) := by
  have hg (g) (hg : g ∈ A.image ofPair) : Middle P H g := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
    exact h.mid z hz
  have he (g) : Classes.num false P P g = Motion.mass P g := rfl
  have hh : H ≤ H^2 := le_self_pow₀ (by linarith [j.size]) (by decide)
  refine ⟨j.sparse,j.one,j.base,le_rfl,j.room,j.height,Subset.refl _,
    fun g h => (hg g h).1,fun g h => hh.trans ((hg g h).2.1.trans_eq (he g).symm),?_⟩
  intro g h
  have := j.zp
  rw [he]
  exact (hg g h).2.2.trans (div_le_div_of_nonneg_left (by positivity)
    (by positivity) (j.height.trans hh))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma low (h : Good P H A) (hs : S ⊆ U) (hu : U ⊆ P) (hw : W ⊆ U)
    (hc : ∀ x ∈ S, ∀ y ∈ S, X₁ x = X₁ y)
    (hS : P.card * Z^2 ≤ S.card * H)
    (hm : ∀ b, ((Classes.bin W X₁ b).card:ℝ) ≤ S.card/Z^8)
    (ht : ∀ z ∈ A, z.1.1 ∈ S ∧ z.2.1 ∈ W ∧ MovesClass U X₁ (ofPair z)) :
    (A.card:ℝ) ≤ Classes.pay P C S.card/Z := by
  have b := j.board h
  have hf (g) (hg : g ∈ A.image ofPair) : Classes.Forced false S W g X₁ := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
    exact (ht z hz).2.2.forces hs hw hc
  have h' (z) (hz : z ∈ A) := h.back.sides.inside _ (mem_image_of_mem backwards hz)
  apply (Energy.match_count h.all (fun z hz =>
    ⟨(ht z hz).1,(ht z hz).2.1,(h' z hz).1,(h' z hz).2⟩)).trans
  apply Energy.press b (hs.trans hu) (hw.trans hu) (Subset.refl _) (Subset.refl _) hS hf
    (by norm_num : (0:ℝ) < 1)
  · intro a
    exact (hm a).trans_eq (by ring)
  · have := b.scale_pos
    rw [one_pow,div_one]
    exact b.energy.trans (by gcongr; norm_num)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma high (h : Good P H A) (hs : S ⊆ U) (hu : U ⊆ P) (hw : W ⊆ U)
    (hv : V ⊆ U) (hv' : V' ⊆ U)
    (hc : ∀ x ∈ S, ∀ y ∈ S, X₁ x = X₁ y)
    (hS : P.card * Z^2 ≤ S.card * H)
    (hm : ∀ b, ((Classes.bin W X₁ b).card:ℝ) ≤ S.card * Z^8)
    (hr : 0 < r) (hh : r*Z^8 ≤ H) (hi : ((V'.image X₁).card:ℝ) ≤ r)
    (hd : ∀ b, ((Classes.bin V X₁ b).card:ℝ) ≤ P.card/(r*Z^16))
    (ht : ∀ z ∈ A, z.1.1 ∈ S ∧ z.2.1 ∈ W ∧ z.1.2 ∈ V ∧ z.2.2 ∈ V' ∧
      MovesClass U X₁ (ofPair z)) :
    (A.card:ℝ) ≤ Classes.pay P C S.card/Z := by
  have b := j.board h
  have hf (g) (hg : g ∈ A.image ofPair) : MovesClass U X₁ g := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
    exact (ht z hz).2.2.2.2
  have hz := j.zp
  apply (Energy.match_count h.all (fun z hz =>
    ⟨(ht z hz).1,(ht z hz).2.1,(ht z hz).2.2.1,(ht z hz).2.2.2.1⟩)).trans
  apply Energy.press b (hs.trans hu) (hw.trans hu) (hv.trans hu) (hv'.trans hu) hS
    (fun g hg => (hf g hg).forces hs hw hc) (by positivity : 0 < Z^4)
  · intro a
    exact (hm a).trans_eq (by field_simp)
  exact Energy.back_energy b (hv'.trans hu) (hv.trans hu) hr hh hi hd
    (fun g hg => (hf g hg).inverse (b.unit g hg) hv' hv)

end Contest
end Erdos89.Small

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Small
open Erdos89.Lattice Motion Local FinitePlace

variable {P U V W S U' V' : Finset ℂ} {F : StableField}
    {C H R Y J N K Q Z B M T L₀ u v w : ℝ} {k m n a l : ℕ}
    {b : Bool} {p : Place F.K} {X : Axis P F b} {x y : ℂ}
    {D E : Finset Segment} {A : Finset Comparison} {g : Motion} {s : Segment} {z : Comparison}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I O O' : Finset ι} {i : ι}

variable {α : Type} [DecidableEq α] [Nonempty α] {X₁ : ℂ → α} {r : ℝ} {G : Finset Motion}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma bin_cap {E : Finset ℂ} (hM : 0 ≤ M)
    (h : ∀ x ∈ U, freq E X₁ (X₁ x) ≤ M) (hs : U ⊆ E) (a : α) :
    ((Classes.bin U X₁ a).card:ℝ) ≤ M := by
  obtain he|⟨x,hx⟩ := eq_empty_or_nonempty (Classes.bin U X₁ a)
  · rw [he,card_empty,Nat.cast_zero]; exact hM
  obtain ⟨hx',rfl⟩ := Classes.mem_bin.mp hx
  exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hs))).trans (h x hx')

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Contest.cell (j : Contest P C H Z)
    (h : Both P H A) (hs : S ⊆ U) (hu : U ⊆ P) (hw : W ⊆ U) (hv : V ⊆ U)
    (hc : ∀ x ∈ S, ∀ y ∈ S, X₁ x = X₁ y)
    (hm : ∀ b, ((Classes.bin W X₁ b).card:ℝ) ≤ S.card * Z^8)
    (hr : 0 < r) (hh : r*Z^8 ≤ H) (hS : P.card * Z^8 ≤ S.card * r)
    (hd : ∀ b, ((Classes.bin V X₁ b).card:ℝ) ≤ P.card/(r*Z^16))
    (ht : ∀ z ∈ A, z.1.1 ∈ S ∧ z.1.2 ∈ V ∧ z.2.1 ∈ U ∧ z.2.2 ∈ W ∧
      MovesClass U X₁ (ofPair z) ∧ MovesClass U X₁ (ofPair (opposite z))) :
    (A.card:ℝ) ≤ 2*(Classes.pay P C S.card/Z) := by
  have hz := j.zp
  have hl : (P.card:ℝ)*Z^2 ≤ S.card*H := by
    have he : r ≤ H := (le_mul_of_one_le_right hr.le (one_le_pow₀ j.z1)).trans hh
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ j.z1 (by decide))
      (Nat.cast_nonneg _)).trans (hS.trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)))
  let W₂ := U.filter fun x => (P.card:ℝ) ≤ freq U X₁ (X₁ x)*r
  let W₀ := U \ W₂
  have hs₀ : W₀ ⊆ U := sdiff_subset
  have hs₂ : W₂ ⊆ U := filter_subset ..
  have hc₀ (a : α) : ((Classes.bin W₀ X₁ a).card:ℝ) ≤ S.card/Z^8 := by
    apply bin_cap (by positivity) _ hs₀
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    have he : freq U X₁ (X₁ x)*r ≤ P.card :=
      le_of_not_ge fun h' => hx' (mem_filter.mpr ⟨hx,h'⟩)
    rw [le_div_iff₀ (by positivity : 0 < Z^8)]
    apply le_of_mul_le_mul_right _ hr
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right he (by positivity)).trans hS
  have hi : ((W₂.image X₁).card:ℝ) ≤ r := by
    apply supported_card (f:=X₁) (by exact_mod_cast j.nonempty : 0 < (P.card:ℝ))
      (Nat.cast_le.mpr (card_le_card hu)) hr.le
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp hx).2
  rw [two_mul]
  have he (z) (hz : z ∈ A) : z.2.1 ∈ W₀ ∨ z.2.1 ∈ W₂ := by
    by_cases h' : z.2.1 ∈ W₂
    · exact Or.inr h'
    exact Or.inl (mem_sdiff.mpr ⟨(ht z hz).2.2.1,h'⟩)
  apply Classes.card_or _ _ he
  · intro B hb h'
    exact j.low (h.direct.mono hb) hs hu hs₀ hc hl hc₀ fun z hz =>
      ⟨(ht z (hb hz)).1,h' z hz,(ht z (hb hz)).2.2.2.2.1⟩
  intro B hb h'
  rw [← card_image_of_injective _ opposite_injective]
  apply j.high (h.mono hb).other hs hu hw hv hs₂ hc hl hm hr hh hi hd
  intro z hz
  obtain ⟨z,hz',rfl⟩ := mem_image.mp hz
  obtain ⟨h₁,h₂,_,h₃,_,h₄⟩ := ht z (hb hz')
  exact ⟨h₁,h₃,h₂,h' z hz',h₄⟩
end Erdos89.Small

end
end
