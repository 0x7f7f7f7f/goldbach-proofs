import Mathlib
import Conjectures.Erdos.P89.LastScale

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- LabelAction -/
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

variable {f : Segment → ι} {I : Finset ι}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem bins_pop (hi : I ⊆ D.image f) (g : Motion) :
    ∑ i ∈ I, pop (bin D f i) g ≤ pop D g := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => pop_nonneg _ g)) ?_
  unfold pop
  rw [card_eq_sum_card_fiberwise (s:=matchesOf D g) (t:=D.image f)
    (f:=f) (fun _ h => mem_image_of_mem f (mem_filter.mp h).1),Nat.cast_sum]
  exact sum_le_sum fun _ _ => Nat.cast_le.mpr (card_le_card
    (fun _ h => by simpa [matchesOf,bin,and_assoc,and_left_comm,and_comm] using h))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem square_cell (r : Regular P C H) (hb : 1 ≤ B * H)
    (he : √(E.card) ≤ B*P.card) (g : Motion) :
    pop E g^2 ≤ 3*B*P.card * paid P H E g + H*pop E g := by
  have hp : 0 < H := by linarith [r.size]
  have hn := pop_nonneg E g
  have hh : (P.card:ℝ)/H ≤ B*P.card := by
    rw [div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) P.card)]
  unfold paid
  split
  · apply le_add_of_le_of_nonneg _ (by positivity)
    have h : weight P H E ≤ 3*B*P.card := by unfold weight; linarith
    nth_rw 1 [← mul_div_cancel₀ (pop E g^2) (weight_pos r.nonempty hp E).ne']
    exact mul_le_mul_of_nonneg_right h (div_nonneg (sq_nonneg _) (weight_pos r.nonempty hp E).le)
  · rw [mul_zero,zero_add,sq]
    exact mul_le_mul_of_nonneg_right (by linarith) hn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
def cells_sq (D : Finset Segment) (f : Segment → ι) (I : Finset ι) (g : Motion) :=
  ∑ i ∈ I, pop (bin D f i) g ^2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem cells_sq_nn (D : Finset Segment) (f : Segment → ι) (I : Finset ι) (g : Motion) :
    0 ≤ cells_sq D f I g := sum_nonneg fun _ _ => sq_nonneg _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem square_bins (r : Regular P C H) (hb : 1 ≤ B * H)
    (hd : D ⊆ P ×ˢ P) (hi : I ⊆ D.image f)
    (he : ∀ i ∈ I, √(freq D f i) ≤ B*P.card) (hg : Middle P H g) :
    cells_sq D f I g ≤ 3*B*(P.card * (∑ i ∈ D.image f, paid P H (bin D f i) g) + mass P g^2) := by
  have hp : 0 < H := by linarith [r.size]
  have hB : 0 ≤ B := nonneg_of_mul_nonneg_left (by linarith : 0 ≤ B*H) hp
  have hm : H ≤ B * mass P g := by
    linarith only [mul_le_mul_of_nonneg_right hb hp.le, mul_le_mul_of_nonneg_left hg.2.1 hB]
  have hl := (bins_pop hi g).trans ((pop_mono hd g).trans_eq (pop_full ..))
  unfold cells_sq
  refine le_trans (sum_le_sum fun i h => square_cell (E:=bin D f i) r hb (he _ h) g) ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,mul_add,← mul_assoc]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hi
      (fun _ _ _ => paid_nn r.nonempty hp _ _)) (by positivity)
  · have ht := (mul_le_mul_of_nonneg_left hl hp.le).trans
      (mul_le_mul_of_nonneg_right hm (by unfold mass; positivity))
    linarith only [ht, mul_nonneg hB (sq_nonneg (mass P g))]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem square_total (r : Regular P C H) (hb : 1 ≤ B * H)
    (hd : D ⊆ P ×ˢ P) (I : Motion → Finset ι)
    (hG : ∀ g ∈ G, Middle P H g) (hi : ∀ g ∈ G, I g ⊆ D.image f)
    (he : ∀ g ∈ G, ∀ i ∈ I g, √(freq D f i) ≤ B*P.card) :
    ∑ g ∈ G, cells_sq D f (I g) g ≤ 96*B*scale P C := by
  have hp : 0 < H := by linarith [r.size]
  have hB : 0 ≤ B := nonneg_of_mul_nonneg_left (by linarith : 0 ≤ B*H) hp
  have hs := r.sparse.second r.pos (fun _ h => (hG _ h).1)
    (fun _ h => (r.size.trans (middle_num r.size (hG _ h)).1).trans (hG _ h).2.1)
  have ht := pay_total r.sparse r.pos r.nonempty r.size hG hd f
  refine (sum_le_sum fun g h => square_bins r hb hd (hi _ h) (he _ h) (hG _ h)).trans ?_
  rw [← mul_sum,sum_add_distrib,← mul_sum]
  exact (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ht
    (Nat.cast_nonneg P.card)) hs) (by positivity : 0 ≤ 3*B)).trans_eq (by unfold scale; ring)

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
def groupAt (A : Finset Comparison) (g : Motion) := A.filter fun z => ofPair z = g

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
def patterns (A : Finset Comparison) (g : Motion) (f : Segment → ι) (k : Segment → κ) :=
  (groupAt A g).image fun z => (f (left z),k (right z))

variable {f : Segment → ι} {k : Segment → κ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem pattern_cost (a : A ⊆ Motion.all P)
    (hl : ∀ z ∈ A, left z ∈ D) (hr : ∀ z ∈ A, right z ∈ E) (g : Motion) :
    ((groupAt A g).card:ℝ)^2 ≤ (patterns A g f k).card *
    (cells_sq D f (marked A f g) g *
      cells_sq E k ((groupAt A g).image fun z => k (right z)) g) := by
  let I := marked A f g
  let J := (groupAt A g).image fun z => k (right z)
  let F := fun z => (f (left z),k (right z))
  let M := patterns A g f k
  have h₀ : M ⊆ I ×ˢ J := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    exact mem_product.mpr ⟨mem_image_of_mem (fun z => f (left z)) hz,mem_image_of_mem _ hz⟩
  have h₁ : ((groupAt A g).card:ℝ) ≤
      ∑ i ∈ M, pop (bin D f i.1) g * pop (bin E k i.2) g := by
    rw [card_eq_sum_card_fiberwise (s:=groupAt A g) (t:=M) (f:=F)
      (fun _ h => mem_image_of_mem F h),Nat.cast_sum]
    apply sum_le_sum
    intro i hi
    unfold pop
    rw [← Nat.cast_mul,← card_product]
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun z => (left z,right z))
    · intro z hz
      obtain ⟨hz₀,hz₁⟩ := mem_filter.mp hz
      obtain ⟨hz₂,rfl⟩ := mem_filter.mp hz₀
      subst i
      exact mem_product.mpr
        ⟨mem_matchesOf.mpr ⟨mem_filter.mpr ⟨hl _ hz₂,rfl⟩,(mem_matchesOf.mp (left_mem (a hz₂))).2⟩,
         mem_matchesOf.mpr ⟨mem_filter.mpr ⟨hr _ hz₂,rfl⟩,(mem_matchesOf.mp (right_mem (a hz₂))).2⟩⟩
    · intro z _ w _ he
      simp only [left,right,Prod.mk.injEq] at he
      exact Prod.ext (Prod.ext he.1.1 he.2.1) (Prod.ext he.1.2 he.2.2)
  have h₂ := sum_sq_le_sum_mul_sum_of_sq_le_mul M
    (r:=fun i => pop (bin D f i.1) g * pop (bin E k i.2) g)
    (f:=fun _ => (1:ℝ)) (g:=fun i => pop (bin D f i.1) g^2 * pop (bin E k i.2) g^2)
    (fun _ _ => zero_le_one) (fun _ _ => by positivity) (fun _ _ => by rw [one_mul,mul_pow])
  rw [sum_const,nsmul_eq_mul,mul_one] at h₂
  refine ((pow_le_pow_left₀ (by positivity) h₁ 2).trans h₂).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold cells_sq
  rw [sum_mul_sum,← sum_product']
  exact sum_le_sum_of_subset_of_nonneg h₀ (fun _ _ _ => by positivity)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem patterns_cost (r : Regular P C H) (a : Good P H A)
    (hb : 1 ≤ B * H) (hd : 0 ≤ δ)
    (hs : D ⊆ P ×ˢ P) (ht : E ⊆ P ×ˢ P)
    (hl : ∀ z ∈ A, left z ∈ D) (hr : ∀ z ∈ A, right z ∈ E)
    (he : ∀ z ∈ A, √(freq D f (f (left z))) ≤ B*P.card)
    (he' : ∀ z ∈ A, √(freq E k (k (right z))) ≤ B*P.card)
    (hm : ∀ g ∈ A.image ofPair, ((patterns A g f k).card:ℝ) * B^2 ≤ δ^2) :
    (A.card:ℝ) ≤ 96*δ*scale P C := by
  have hp : 0 < H := by linarith [r.size]
  have hB : 0 < B := pos_of_mul_pos_left (by linarith : 0 < B*H) hp.le
  let G := A.image ofPair
  let I := marked A f
  let J := fun g => (groupAt A g).image fun z => k (right z)
  let X := fun g => cells_sq D f (I g) g
  let Y := fun g => cells_sq E k (J g) g
  have h₀ : ∑ g ∈ G, X g ≤ 96*B*scale P C := by
    apply square_total r hb hs I a.mid_image
    · intro g _ i hi
      obtain ⟨z,hz,-,rfl⟩ := marked_iff.mp hi
      exact mem_image_of_mem _ (hl z hz)
    · intro g _ i hi
      obtain ⟨z,hz,-,rfl⟩ := marked_iff.mp hi
      exact he z hz
  have h₁ : ∑ g ∈ G, Y g ≤ 96*B*scale P C := by
    apply square_total r hb ht J a.mid_image
    · intro g _ i hi
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
      exact mem_image_of_mem _ (hr z (mem_filter.mp hz).1)
    · intro g _ i hi
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
      exact he' z (mem_filter.mp hz).1
  have hn := scale_nn P r.pos
  have h₂ : (A.card:ℝ)^2 ≤ (∑ g ∈ G, δ^2/B^2 * X g) * ∑ g ∈ G, Y g := by
    rw [card_eq_sum_card_fiberwise (s:=A) (f:=ofPair) (t:=G)
      (fun _ h => mem_image_of_mem _ h),Nat.cast_sum]
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul _
      (fun _ _ => mul_nonneg (by positivity) (cells_sq_nn ..)) (fun _ _ => cells_sq_nn ..)
    intro g hg
    rw [mul_assoc]
    exact (pattern_cost (f:=f) (k:=k) a.all hl hr g).trans (mul_le_mul_of_nonneg_right
      ((le_div_iff₀ (by positivity : 0 < B^2)).mpr (hm _ hg))
      (mul_nonneg (cells_sq_nn ..) (cells_sq_nn ..)))
  rw [← mul_sum] at h₂
  apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
  apply h₂.trans
  exact (mul_le_mul (mul_le_mul_of_nonneg_left h₀ (by positivity)) h₁
    (sum_nonneg fun _ _ => cells_sq_nn ..) (by positivity)).trans_eq (by field_simp)

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem retain {β : Type*} {F : Finset β} {d : ℝ} (p : β → Prop)
    (h : ∀ B ⊆ F, (∀ z ∈ B, ¬p z) → (B.card:ℝ) ≤ d) :
    ∃ B ⊆ F, (∀ z ∈ B, p z) ∧ (F.card:ℝ) ≤ B.card + d := by
  refine ⟨F.filter p,filter_subset ..,fun _ hz => (mem_filter.mp hz).2,?_⟩
  have hs := h (F.filter fun z => ¬p z) (filter_subset ..) fun _ hz => (mem_filter.mp hz).2
  have he := congrArg Nat.cast (α:=ℕ) (β:=ℝ) (card_filter_add_card_filter_not (s:=F) p)
  rw [Nat.cast_add] at he
  exact he.symm.le.trans (add_le_add le_rfl hs)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem retain_image {β γ : Type*} [DecidableEq γ] {F : Finset β} {d : ℝ}
    {φ : β → γ} (hi : Function.Injective φ) (p : γ → Prop)
    (h : ∀ B ⊆ F.image φ, (∀ z ∈ B, ¬p z) → (B.card:ℝ) ≤ d) :
    ∃ B ⊆ F, (∀ z ∈ B, p (φ z)) ∧ (F.card:ℝ) ≤ B.card + d := by
  apply retain
  intro B hb hp
  rw [← card_image_of_injective B hi]
  apply h _ (image_mono _ hb)
  intro z hz
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
  exact hp _ hy

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem Good.back (h : Good P H A) : Good P H (A.image backwards) := by
  constructor <;> intro z hz <;> obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
  · exact backwards_mem (h.all ht)
  · rw [backwards_motion (h.all ht)]
    exact h.mid _ ht

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem Good.sides (h : Good P H A) : Sides P P P A :=
  ⟨Subset.rfl,Subset.rfl,fun _ hz => mem_product.mp (mem_matchesOf.mp (left_mem (h.all hz))).1⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
def comparable (Z a b : ℝ) := a ≤ Z^4*b ∧ b ≤ Z^4*a

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem skew_of_not_comparable {x y : ℝ} (h : ¬comparable Z x y) (hz : 0 < Z) :
    skew Z⁻¹ x y := by
  unfold skew
  rw [inv_pow]
  by_cases h₀ : x ≤ Z^4 * y
  · exact Or.inl ((le_inv_mul_iff₀ (by positivity)).mpr (le_of_not_ge fun h₁ => h ⟨h₀,h₁⟩))
  · exact Or.inr ((le_inv_mul_iff₀ (by positivity)).mpr (le_of_not_ge h₀))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem allowance {x y m : ℝ} (r : Regular P C H) (hz : 0 < Z)
    (he : 2*P.card*Z^2 ≤ H*m) (hm : m ≤ x+y) :
    2*(P.card/H) ≤ (Z⁻¹)^2 * (x+y) := by
  have hp : 0 < H := by linarith [r.size]
  rw [inv_pow,le_inv_mul_iff₀ (by positivity),← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hp]
  linarith only [he,mul_le_mul_of_nonneg_left hm hp.le]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem Zsmall (hz : 2 ≤ Z) : 2*Z⁻¹ ≤ 1 := by
  have : 0 < Z := by linarith
  rwa [← div_eq_mul_inv,div_le_iff₀ this,one_mul]

variable {X : ℂ → ι} {Y : ℂ → κ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
def fit (U V : Finset ℂ) (X : ℂ → ι) (Y : ℂ → κ) (Z : ℝ) (z : Comparison) :=
  comparable Z (freq U X (X z.1.1)) (freq V Y (Y z.2.1))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem fit_exceptions (r : Regular P C H) (a : Good P H A)
    (s : Sides P U V A) (b : aligned A X Y) (hz : 2 ≤ Z)
    (hm : ∀ z ∈ A, 2*P.card*Z^2 ≤ H * freq U X (X z.1.1))
    (he : ∀ z ∈ A, ¬fit U V X Y Z z) :
    (A.card:ℝ) ≤ 64*Z⁻¹*scale P C := by
  have hp : 0 < Z := by linarith
  exact skew_cost r a s b (by positivity) (Zsmall hz)
    (fun _ h => skew_of_not_comparable (he _ h) hp)
    (fun _ h => allowance r hp (hm _ h) (le_add_of_nonneg_right (freq_nonneg ..)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem trim_fit (r : Regular P C H) (a : Good P H A)
    (s : Sides P U V A) (b : aligned A X Y) (hz : 2 ≤ Z)
    (hm : ∀ z ∈ A, 2*P.card*Z^2 ≤ H * freq U X (X z.1.1)) :
    ∃ D ⊆ A, (∀ z ∈ D, fit U V X Y Z z) ∧ (A.card:ℝ) ≤ D.card + 64*Z⁻¹*scale P C :=
  retain _ fun _ h => fit_exceptions r (a.mono h) (s.mono h) (b.mono h) hz (fun _ t => hm _ (h t))

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

structure Range (P : Finset ℂ) (H R Z : ℝ) : Prop where
  base : 2 ≤ Z
  pos : 0 < R
  size : 2*R*Z^3 ≤ H
  card : 0 < P.card

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
def balanced (R Z n a : ℝ) : Prop := n ≤ a*(R*Z) ∧ R*a ≤ n*Z

variable {X : ℂ → ι} {Y : ℂ → κ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem Range.zpos (h : Range P H R Z) : 0 < Z := by linarith [h.base]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem Range.alloc (h : Range P H R Z) {x : ℝ} (hx : balanced R Z P.card x) :
    2*P.card*Z^2 ≤ H * x := by
  have hr := h.pos
  have hz := h.zpos
  have hx' : 0 ≤ x := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hx.1) (by positivity)
  linarith only [mul_le_mul_of_nonneg_right hx.1 (sq_nonneg Z),
    mul_le_mul_of_nonneg_right h.size hx']

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem Range.transfer (h : Range P H R Z) {x y : ℝ} (hx : balanced R Z P.card x)
    (he : comparable Z x y) : balanced R (Z^5) P.card y := by
  have hr := h.pos
  have hz := h.zpos
  constructor
  · linarith only [hx.1,mul_le_mul_of_nonneg_right he.1 (by positivity : 0 ≤ R*Z)]
  · linarith only [mul_le_mul_of_nonneg_left he.2 hr.le,
      mul_le_mul_of_nonneg_right hx.2 (by positivity : 0 ≤ Z^4)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem Range.cell_small (h : Range P H R Z) (h₀ : balanced R Z P.card (freq U X (X z.1.1)))
    (he : fit U V X Y Z z) :
    √(freq (U ×ˢ V) (table X Y) (table X Y (left z))) ≤ Z^5/R * P.card := by
  have hz := h.zpos
  have hr := h.pos
  have h₁ := h.transfer h₀ he
  have hx : ∀ {a}, R*a ≤ (P.card:ℝ)*Z^5 → a ≤ Z^5/R * P.card := by
    intro a ha
    rw [div_mul_eq_mul_div,le_div_iff₀ hr]
    linarith
  apply le_trans (Real.sqrt_le_sqrt (joint_le _))
  apply (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
  rw [sq]
  exact mul_le_mul (hx (h₀.2.trans (mul_le_mul_of_nonneg_left
    (le_self_pow₀ (by linarith [h.base] : 1 ≤ Z) (by decide)) (Nat.cast_nonneg _)))) (hx h₁.2)
    (freq_nonneg ..) (by positivity)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem Range.bins (h : Range P H R Z) : 1 ≤ Z^5/R * H := by
  have hr := h.pos
  have hz := h.zpos
  have h₂ : R ≤ H := by
    linarith [mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith [h.base] : 1 ≤ Z) (n:=3)) hr.le,
      h.size]
  rw [div_mul_eq_mul_div,one_le_div hr]
  exact h₂.trans (le_mul_of_one_le_left (hr.le.trans h₂)
    (one_le_pow₀ (by linarith [h.base] : 1 ≤ Z)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem Range.thin (h : Range P H R Z)
    (r : Regular P C H) (a : Good P H A)
    (s : Sides P U V A) (b : aligned A X Y)
    (hm : ∀ z ∈ A, balanced R Z P.card (freq U X (X z.1.1)))
    (he : ∀ g ∈ A.image ofPair, ((marked A (table X Y) g).card:ℝ) * Z^5 ≤ R) :
    (A.card:ℝ) ≤ 64*Z⁻¹*scale P C := by
  have hr := h.pos
  have hz := h.zpos
  have hp := h.base
  rw [show 64*Z⁻¹ = 32*(2*Z⁻¹) by ring]
  apply marked_cost r.sparse r.pos r.nonempty r.size a.all a.mid s.sub s.left_mem (table X Y)
    _ (by positivity) (Zsmall hp)
  intro g hg
  obtain ⟨i,j⟩ := b.table_inj g
  have ht := he g hg
  apply weight_sum P r.size
  · refine few_rows (B:=P.card*Z/R) s.src s.tgt i j ?_ ?_ (sq_nonneg Z⁻¹)
    · rw [← pow_mul,inv_pow,← mul_div_assoc,le_inv_mul_iff₀ (by positivity),← mul_div_assoc,
        div_le_iff₀ hr]
      norm_num
      linarith only [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) P.card)]
    · intro l hl
      obtain ⟨z,hz,-,rfl⟩ := marked_iff.mp hl
      apply (le_div_iff₀ hr).mpr
      rw [mul_comm]
      exact (hm _ hz).2
  · rw [inv_pow,le_inv_mul_iff₀ (by positivity)]
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (by linarith : 1 ≤ Z) (show (2:ℕ) ≤ 5 by decide))
      (Nat.cast_nonneg (α:=ℝ) (marked A (table X Y) g).card)
    linarith [h.size, mul_le_mul_of_nonneg_left (one_le_pow₀
      (by linarith : 1 ≤ Z) (n:=3)) hr.le]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem Range.dense (h : Range P H R Z)
    (r : Regular P C H) (a : Good P H A)
    (s : Sides P U V A) (b : aligned A X Y)
    (hm : ∀ z ∈ A, balanced R Z P.card (freq U X (X z.1.1))) :
    ∃ D ⊆ A, (∀ z ∈ D, R ≤ ((marked A (table X Y) (ofPair z)).card:ℝ) * Z^5) ∧
      (A.card:ℝ) ≤ D.card + 64*Z⁻¹*scale P C := by
  apply retain
  intro B hb he
  apply h.thin r (a.mono hb) (s.mono hb) (b.mono hb) (fun _ hx => hm _ (hb hx))
  intro g hg
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
  have := h.zpos
  apply le_trans _ (le_of_not_ge (he z hz))
  gcongr
  exact image_mono _ (filter_subset_filter _ hb)

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem supported_card {β : Type*} {F : Finset β} {f : β → ι} {J : Finset ι} {N : ℝ}
    (hn : 0 < N) (hF : (F.card:ℝ) ≤ N) (hr : 0 ≤ R)
    (he : ∀ i ∈ J, N ≤ freq F f i * R) :
    (J.card:ℝ) ≤ R := by
  apply le_of_mul_le_mul_right _ hn
  have h := (freq_sum_le (U:=F) (f:=f) J (u:=id) (by exact Set.injOn_id _)).trans hF
  have hs := sum_le_sum he
  rw [sum_const,nsmul_eq_mul,← sum_mul] at hs
  exact hs.trans ((mul_le_mul_of_nonneg_right h hr).trans_eq (mul_comm _ _))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem priced_image {β γ : Type*} {F : Finset β} {i : β → ι} {keys : β → Finset γ}
    {J : Finset γ} (h : ∀ x ∈ F, keys x ⊆ J) (h₁ : ∀ x ∈ F, B ≤ ((keys x).card:ℝ))
    (h₂ : ∀ x ∈ F, ∀ y ∈ F, ∀ k ∈ keys x, k ∈ keys y → i x = i y) :
    ((F.image i).card:ℝ) * B ≤ J.card := by
  rw [← mul_one (J.card:ℝ)]
  let p := fun x k => k ∈ keys x
  apply Spatial.pay_count F J i p
  · intro x hx
    refine (h₁ _ hx).trans (Nat.cast_le.mpr (card_le_card ?_))
    intro k hk
    exact (@mem_filter _ (p x) (fun a => Classical.propDecidable _) J k).mpr ⟨h _ hx hk,hk⟩
  · intro k _ T ht hin ho
    exact_mod_cast card_le_one.mpr (fun x hx y hy => hin hx hy
      (h₂ x (ht hx) y (ht hy) k (ho _ hx) (ho _ hy)))

variable {X : ℂ → ι} {Y : ℂ → κ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
def available (A : Finset Comparison) (X : ℂ → ι) (Y : ℂ → κ) :=
  A.image (fun z => table X Y (left z))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem marked.available (A : Finset Comparison) (X : ℂ → ι) (Y : ℂ → κ) (g : Motion) :
    marked A (table X Y) g ⊆ Local.available A X Y := image_mono _ (filter_subset ..)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem Range.support (h : Range P H R Z) (s : Sides P U V A)
    (hm : ∀ z ∈ A, balanced R Z P.card (freq U X (X z.1.1)))
    (he : ∀ z ∈ A, fit U V X Y Z z) :
    ((available A X Y).card:ℝ) ≤ (R*Z)*(R*Z^5) := by
  let I := A.image (fun z => X z.1.1)
  let J := A.image (fun z => Y z.2.1)
  have hr := h.pos
  have hz := h.zpos
  have hI : (I.card:ℝ) ≤ R*Z := by
    apply supported_card (f:=X) (Nat.cast_pos.mpr h.card)
      (Nat.cast_le.mpr (card_le_card s.src)) (by positivity)
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    exact (hm _ hz).1
  have hJ : (J.card:ℝ) ≤ R*Z^5 := by
    apply supported_card (f:=Y) (Nat.cast_pos.mpr h.card)
      (Nat.cast_le.mpr (card_le_card s.tgt)) (by positivity)
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    exact (h.transfer (hm _ hz) (he _ hz)).1
  have hv : available A X Y ⊆ (I ×ˢ J) ×ˢ {()} := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    exact mem_product.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ hz,mem_image_of_mem _ hz⟩,
      mem_singleton_self _⟩
  apply (Nat.cast_le.mpr (card_le_card hv)).trans
  rw [card_product,card_product,card_singleton,mul_one,Nat.cast_mul]
  gcongr

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
def assigns (A : Finset Comparison) (X : ℂ → ι) (Y : ℂ → κ)
    (t : Comparison → α) : Prop :=
  ∀ z ∈ A, ∀ w ∈ A, ofPair z = ofPair w →
    ∀ a ∈ A, ofPair (opposite a) = ofPair (opposite z) →
    ∀ b ∈ A, ofPair (opposite b) = ofPair (opposite w) →
    X a.1.1 = X b.1.1 → Y a.2.2 = Y b.2.2 → t z = t w

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem Range.keys (h : Range P H R Z)
    {F D : Finset Comparison} {t : Comparison → α}
    (s : Sides P U V D) (d : D ⊆ A.image opposite)
    (hm : ∀ z ∈ D, balanced R Z P.card (freq U X (X z.1.1)))
    (he : ∀ z ∈ D, fit U V X Y Z z)
    (ht : assigns A X Y t) (hf : F ⊆ A)
    (hg : ∀ z ∈ F, ∀ w ∈ F, ofPair z = ofPair w)
    (hh : ∀ z ∈ F, R ≤ ((marked D (table X Y) (ofPair (opposite z))).card:ℝ) * Z^5) :
    ((F.image t).card:ℝ) ≤ R*Z^11 := by
  have hr := h.pos
  have hz := h.zpos
  have hp : ((F.image t).card:ℝ) * (R/Z^5) ≤ (R*Z)*(R*Z^5) := by
    apply le_trans _ (h.support s hm he)
    apply priced_image (keys:=fun z => marked D (table X Y) (ofPair (opposite z)))
      (fun _ _ => marked.available ..) (fun _ hx => (div_le_iff₀ (by positivity)).mpr (hh _ hx))
    intro z h₀ w h₁ i hi hj
    obtain ⟨a,ha,h₂,rfl⟩ := marked_iff.mp hi
    obtain ⟨b,hb,h₃,h₄⟩ := marked_iff.mp hj
    obtain ⟨a',ha',rfl⟩ := mem_image.mp (d ha)
    obtain ⟨b',hb',rfl⟩ := mem_image.mp (d hb)
    exact ht _ (hf h₀) _ (hf h₁) (hg _ h₀ _ h₁) _ ha' h₂ _ hb' h₃
      (congrArg (fun i => i.1.1) h₄.symm) (congrArg (fun i => i.1.2) h₄.symm)
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at hp
  exact le_of_mul_le_mul_right (by linarith only [hp]) hr

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

variable {X : ℂ → ι} {Y : ℂ → κ}

structure Both (P : Finset ℂ) (H : ℝ) (A : Finset Comparison) : Prop where
  direct : Good P H A
  other : Good P H (A.image opposite)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem Both.mono (b : Both P H A) {F} (hf : F ⊆ A) : Both P H F :=
  ⟨b.direct.mono hf,b.other.mono (image_mono _ hf)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem Both.flip (b : Both P H A) : Good P H (A.image Cells.flip) := by
  rw [show A.image Cells.flip = (A.image opposite).image backwards by rw [image_image]; rfl]
  exact b.other.back

structure Link (A : Finset Comparison) (X : ℂ → ι) (Y : ℂ → κ) : Prop where
  direct : aligned A X Y
  back : aligned (A.image backwards) X Y
  other : aligned (A.image opposite) X Y
  flip : aligned (A.image Cells.flip) X Y

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem Link.mono (b : Link A X Y) {F} (hf : F ⊆ A) : Link F X Y :=
  ⟨b.direct.mono hf,b.back.mono (image_mono _ hf),b.other.mono (image_mono _ hf),
    b.flip.mono (image_mono _ hf)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem Link.inj (b : Link A X Y) (ha : A ⊆ Motion.all P)
    {F : Finset Comparison} (hf : F ⊆ A)
    (hg : ∀ z ∈ F, ∀ w ∈ F, ofPair z = ofPair w) :
    (F.image (fun z => (table X Y (left z), table X Y (right z)))).card ≤
      (F.image (fun z => (X z.1.1,X z.1.2))).card := by
  apply card_le_card_of_injOn (fun i => (i.1.1.1,i.2.1.1))
  · intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    exact mem_image_of_mem _ hz
  · intro i hi j hj he
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hj
    change (X z.1.1,X z.1.2) = (X w.1.1,X w.1.2) at he
    obtain ⟨ex,ey⟩ := Prod.mk.inj he
    have h₀ := (b.direct _ (hf hz) _ (hf hw) (hg _ hz _ hw)).mp ex
    have h₁ := (b.back _ (mem_image_of_mem _ (hf hz)) _ (mem_image_of_mem _ (hf hw))
      (by rw [backwards_motion (ha (hf hz)),backwards_motion (ha (hf hw)),hg _ hz _ hw])).mp
      ey
    exact Prod.ext (Prod.ext (Prod.ext ex h₀) rfl)
      (Prod.ext (Prod.ext ey h₁) rfl)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
def rare (A : Finset Comparison) (X : ℂ → ι) (t : Comparison → α) (M : ℝ) :=
  ∀ F ⊆ A, (∀ x ∈ F, ∀ y ∈ F, t x = t y) →
    ((F.image (fun z => (X z.1.1,X z.1.2))).card:ℝ) ≤ M

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem pattern_mass_bound (hr : 0 < R) (hz : 0 < Z) :
    R*Z^11 * (R/Z^23) * (Z^5/R)^2 ≤ (Z⁻¹)^2 := by
  exact le_of_eq (by field_simp)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem Link.pattern_count {J : Finset Comparison} {t : Comparison → α}
    (b : Link A X Y) (a : A ⊆ Motion.all P)
    (hj : J ⊆ A) (hs : ∀ z ∈ J, ∀ w ∈ J, ofPair z = ofPair w)
    (hr : 0 < R) (hz : 0 < Z) (hi : ((J.image t).card:ℝ) ≤ R*Z^11)
    (hw : rare A X t (R/Z^23)) :
    ((J.image fun z => (table X Y (left z),table X Y (right z))).card:ℝ) *
      (Z^5/R)^2 ≤ (Z⁻¹)^2 := by
  have hu : ∀ T ⊆ J, (∀ x ∈ T, ∀ y ∈ T, t x = t y) →
      ((T.image (fun z => (X z.1.1,X z.1.2))).card:ℝ) ≤ R/Z^23 := by
    intro T hT he
    exact hw T (hT.trans hj) he
  have hk := Spatial.image_by (T:=J) (f:=t) (M:=R/Z^23)
    (fun z : Comparison => (X z.1.1,X z.1.2)) hi (by positivity) hu
  have hl := (Nat.cast_le.mpr (b.inj a hj hs)).trans hk
  exact (mul_le_mul_of_nonneg_right hl (sq_nonneg (Z^5/R))).trans (pattern_mass_bound hr hz)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem groupAt_facts (F : Finset Comparison) (g : Motion) :
    groupAt F g ⊆ F ∧ ∀ z ∈ groupAt F g, ∀ w ∈ groupAt F g, ofPair z = ofPair w :=
  ⟨filter_subset ..,fun _ hx _ hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem Range.patterns (h : Range P H R Z) (a : Good P H A)
    {F D : Finset Comparison} {t : Comparison → α} (b : Link A X Y)
    (s : Sides P U V D) (d : D ⊆ A.image opposite)
    (hm : ∀ z ∈ D, balanced R Z P.card (freq U X (X z.1.1)))
    (he : ∀ z ∈ D, fit U V X Y Z z)
    (ht : assigns A X Y t) (hf : F ⊆ A)
    (hh : ∀ z ∈ F, R ≤ ((marked D (table X Y) (ofPair (opposite z))).card:ℝ) * Z^5)
    (hw : rare A X t (R/Z^23)) (g : Motion) :
    ((Local.patterns F g (table X Y) (table X Y)).card:ℝ) * (Z^5/R)^2 ≤ (Z⁻¹)^2 := by
  have hr := h.pos
  have hz := h.zpos
  obtain ⟨hj,h₁⟩ := groupAt_facts F g
  have hs := hj.trans hf
  have hi := h.keys s d hm he ht hs h₁ (fun z hz => hh z (hj hz))
  exact b.pattern_count a.all hs h₁ hr hz hi hw

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

variable {X : ℂ → ι} {Y : ℂ → κ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem retain_sub {β γ : Type*} [DecidableEq γ] {F : Finset β} {J : Finset γ} {d : ℝ}
    {φ : β → γ} (hi : Function.Injective φ) (hj : J ⊆ F.image φ)
    (hb : ((F.image φ).card:ℝ) ≤ J.card + d) :
    ∃ T ⊆ F, (∀ z ∈ T, φ z ∈ J) ∧ (F.card:ℝ) ≤ T.card + d := by
  refine ⟨F.filter fun x => φ x ∈ J,filter_subset ..,fun _ hz => (mem_filter.mp hz).2,?_⟩
  rw [← card_image_of_injective F hi]
  apply hb.trans
  rw [← card_image_of_injective _ hi]
  gcongr
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (hj hy)
  exact mem_image_of_mem _ (mem_filter.mpr ⟨hx,hy⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem Range.rare_cost (h : Range P H R Z) (r : Regular P C H)
    (a : Both P H A) (b : Link A X Y)
    (hl : ∀ z ∈ A, balanced R Z P.card (freq P X (X z.1.1)))
    (hr : ∀ z ∈ A, balanced R Z P.card (freq P X (X z.1.2)))
    {t : Comparison → α} (ht : assigns A X Y t) (hw : rare A X t (R/Z^23)) :
    (A.card:ℝ) ≤ 352*Z⁻¹*scale P C := by
  have hz := h.zpos
  obtain ⟨D,hd,he,h₀⟩ := trim_fit r a.other a.other.sides b.other h.base
    (fun z hz => by
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      exact h.alloc (hl w hw))
  have hm : ∀ z ∈ D, balanced R Z P.card (freq P X (X z.1.1)) := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp (hd hz)
    exact hl w hw
  obtain ⟨J,hj,hh,h₁⟩ := h.dense r (a.other.mono hd) (a.other.sides.mono hd) (b.other.mono hd) hm
  obtain ⟨T,hT,ht',h₂⟩ := retain_sub opposite_injective (hj.trans hd) (h₀.trans ((add_le_add h₁ le_rfl).trans_eq (add_assoc ..)))
  obtain ⟨E,hE,h₃,h₄⟩ := trim_fit r (a.direct.mono hT) (a.direct.sides.mono hT)
    (b.direct.mono hT) h.base (fun _ hx => h.alloc (hl _ (hT hx)))
  have ha := a.direct.mono (hE.trans hT)
  obtain ⟨F,hF,h₅,h₆⟩ := retain_image (F:=E) backwards_injective (fit P P X Y Z)
    (d:=64*Z⁻¹*scale P C) fun _ hs =>
      fit_exceptions r (ha.back.mono hs) (ha.back.sides.mono hs)
        (b.back.mono (hs.trans (image_mono _ (hE.trans hT)))) h.base (by
          intro z hz
          obtain ⟨w,hw,rfl⟩ := mem_image.mp (hs hz)
          exact h.alloc (hr _ (hT (hE hw))))
  have hf := hF.trans (hE.trans hT)
  have h₇ : (F.card:ℝ) ≤ 96*Z⁻¹*scale P C := by
    have h₈ := (ha.mono hF).sides
    apply patterns_cost (f:=table X Y) (k:=table X Y) r (ha.mono hF) h.bins (by positivity)
      h₈.sub h₈.sub h₈.left_mem (fun _ hx =>
        (mem_matchesOf.mp (right_mem (a.direct.all (hf hx)))).1)
    · exact fun _ hx => h.cell_small (hl _ (hf hx)) (h₃ _ (hF hx))
    · exact fun z hx => h.cell_small (z:=backwards z) (hr _ (hf hx)) (h₅ _ hx)
    · exact fun g _ => h.patterns a.direct b (a.other.sides.mono hd) hd hm he ht hf
        (fun _ hx => hh _ (ht' _ (hE (hF hx)))) hw g
  linarith only [h₂,h₄,h₆,h₇]

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

variable [AddCommGroup ι] {X Y : ℂ → ι}

structure Affine (A : Finset Comparison) (X Y : ℂ → ι) where
  linear : Motion → ι ≃+ ι
  shift : Motion → ι
  first : ∀ z ∈ A, Y z.2.1 = linear (ofPair z) (X z.1.1) + shift (ofPair z)
  last : ∀ z ∈ A, Y z.2.2 = linear (ofPair z) (X z.1.2) + shift (ofPair z)
  across : ∀ z ∈ A, Y z.2.2 = -linear (ofPair z) (X z.1.1) + shift (ofPair (opposite z))
  cross : ∀ z ∈ A, Y z.2.1 = -linear (ofPair z) (X z.1.2) + shift (ofPair (opposite z))
  same : ∀ z ∈ A, ∀ w ∈ A, ofPair (opposite z) = ofPair (opposite w) →
    linear (ofPair z) = linear (ofPair w)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem Affine.link (a : Affine A X Y) (h : A ⊆ Motion.all P) : Link A X Y := by
  constructor
  · intro z hz w hw he
    rw [a.first _ hz,a.first _ hw,he,add_left_inj,EmbeddingLike.apply_eq_iff_eq]
  · intro z hz w hw he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
    rw [backwards_motion (h hx),backwards_motion (h hy)] at he
    change X x.1.2 = X y.1.2 ↔ Y x.2.2 = Y y.2.2
    rw [a.last _ hx,a.last _ hy,he,add_left_inj,EmbeddingLike.apply_eq_iff_eq]
  · intro z hz w hw he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
    change X x.1.1 = X y.1.1 ↔ Y x.2.2 = Y y.2.2
    rw [a.across _ hx,a.across _ hy,a.same _ hx _ hy he,he,add_left_inj,
      neg_inj,EmbeddingLike.apply_eq_iff_eq]
  · intro z hz w hw he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
    rw [Cells.flip,Cells.flip,backwards_motion (opposite_mem (h hx)),
      backwards_motion (opposite_mem (h hy))] at he
    change X x.1.2 = X y.1.2 ↔ Y x.2.1 = Y y.2.1
    rw [a.cross _ hx,a.cross _ hy,a.same _ hx _ hy he,he,add_left_inj,
      neg_inj,EmbeddingLike.apply_eq_iff_eq]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
def sumLabel (X : ℂ → ι) (z : Comparison) := X z.1.1 + X z.1.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem Affine.sum (a : Affine A X Y) (hz : z ∈ A) :
    a.linear (ofPair z) (sumLabel X z) =
      a.shift (ofPair (opposite z)) - a.shift (ofPair z) := by
  unfold sumLabel
  rw [map_add]
  have h := (a.first _ hz).symm.trans (a.cross _ hz)
  linear_combination (norm:=abel) h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem Affine.assigned (a : Affine A X Y) : assigns A X Y (sumLabel X) := by
  intro z hz w hw he u hu hu' v hv hv' hx hy
  rw [a.across _ hu,a.across _ hv,a.same _ hu _ hz hu',a.same _ hv _ hw hv',hu',hv',he,hx, add_right_inj] at hy
  apply (a.linear (ofPair z)).injective
  rw [a.sum hz,he,a.sum hw,hy]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
def popular (D E : Finset ι) (M : ℝ) :=
  (D + E).filter fun t => M ≤ freq (D ×ˢ E) (fun p => p.1+p.2) t

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem rare_of_avoids {D E : Finset ι} {M : ℝ}
    (hx : ∀ z ∈ A, X z.1.1 ∈ D) (hy : ∀ z ∈ A, X z.1.2 ∈ E)
    (ht : ∀ z ∈ A, sumLabel X z ∉ popular D E M) (hm : 0 ≤ M) :
    rare A X (sumLabel X) M := by
  intro F hf h
  rcases F.eq_empty_or_nonempty with hF|⟨z,hz⟩
  · simpa [hF]
  have hh : freq (D ×ˢ E) (fun p => p.1+p.2) (sumLabel X z) ≤ M :=
    le_of_not_ge fun he => ht _ (hf hz) (mem_filter.mpr ⟨add_mem_add (hx _ (hf hz))
      (hy _ (hf hz)),he⟩)
  apply le_trans _ hh
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hi
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hx _ (hf hw),hy _ (hf hw)⟩,h _ hw _ hz⟩

end Erdos89.Local

end
end


/- PopulationBand -/
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

inductive Tiled : Finset Segment → ℝ → Prop where
  | rect (U V : Finset ℂ) : Tiled (U ×ˢ V) 1
  | empty : Tiled ∅ 0
  | join {D E : Finset Segment} {x y : ℝ} :
      Tiled D x → Tiled E y → Disjoint D E → Tiled (D ∪ E) (x+y)
  | mono {D : Finset Segment} {x y : ℝ} : Tiled D x → x ≤ y → Tiled D y

variable {M K Q W d J : ℝ} {I : Finset ι} {F : ι → Finset Segment}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem Tiled.biUnion (ho : (I:Set ι).PairwiseDisjoint F)
    (h : ∀ i ∈ I, Tiled (F i) K) : Tiled (I.biUnion F) (I.card*K) := by
  induction I using Finset.induction_on with
  | empty => simpa using Tiled.empty
  | @insert i I hi ih =>
    rw [biUnion_insert,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    apply Tiled.join (h i (mem_insert_self ..))
      (ih (fun _ hx _ hy => ho (mem_insert_of_mem hx) (mem_insert_of_mem hy)) (fun _ hx => h _ (mem_insert_of_mem hx)))
    rw [disjoint_biUnion_right]
    exact fun j hj => ho (mem_insert_self ..) (mem_insert_of_mem hj) (by rintro rfl; exact hi hj)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem Tiled.by_first (X : ℂ → ι) (p : ι → ℂ → Prop) :
    Tiled ((U ×ˢ V).filter fun t => p (X t.1) t.2) (U.image X).card := by
  let F := fun i => (U.filter fun u => X u = i) ×ˢ V.filter (p i)
  have ho : (U.image X : Set ι).PairwiseDisjoint F := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro t ht ht'
    exact hij (((mem_filter.mp (mem_product.mp ht).1).2).symm.trans
      (mem_filter.mp (mem_product.mp ht').1).2)
  have he : ((U ×ˢ V).filter fun t => p (X t.1) t.2) = (U.image X).biUnion F := by
    ext t
    simp only [F,mem_filter,mem_product,mem_biUnion]
    exact ⟨fun h => ⟨_,mem_image_of_mem _ h.1.1,⟨h.1.1,rfl⟩,h.1.2,h.2⟩,
      by rintro ⟨i,-,⟨hx,rfl⟩,hy,hp⟩; exact ⟨⟨hx,hy⟩,hp⟩⟩
  rw [he]
  simpa only [mul_one] using Tiled.biUnion ho (fun _ _ => Tiled.rect _ _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem Tiled.sum {w : Segment → ℝ} (h : Tiled D K) (hs : D ⊆ P ×ˢ P)
    (hm : 0 ≤ M) (hb : ∀ U ⊆ P, ∀ V ⊆ P, |∑ p ∈ U ×ˢ V, w p| ≤ M) :
    |∑ p ∈ D, w p| ≤ K*M := by
  induction h with
  | rect U V =>
    rw [one_mul]
    rcases U.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · simpa
    rcases V.eq_empty_or_nonempty with rfl|⟨y,hy⟩
    · simpa
    exact hb U (fun u hu => (mem_product.mp (hs (mem_product.mpr ⟨hu,hy⟩ : (u,y) ∈ _))).1)
      V (fun v hv => (mem_product.mp (hs (mem_product.mpr ⟨hx,hv⟩ : (x,v) ∈ _))).2)
  | empty => simp
  | mono _ h ih => exact (ih hs).trans (mul_le_mul_of_nonneg_right h hm)
  | join _ _ h ih jh =>
    rw [sum_union h,add_mul]
    exact (abs_add_le _ _).trans (add_le_add (ih (union_subset_iff.mp hs).1)
      (jh (union_subset_iff.mp hs).2))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
def Many (P : Finset ℂ) (H d : ℝ) (D E : Finset Segment) :=
  ∃ A : Finset Comparison, Both P H A ∧ (∀ z ∈ A, z.1 ∈ D) ∧
    (∀ z ∈ A, z.2 ∈ E) ∧ d < A.card

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
def RectLaw (P : Finset ℂ) (H K W d : ℝ) : Prop :=
  ∀ D ⊆ P ×ˢ P, Tiled D K → (P.card:ℝ)^2 ≤ W * D.card → Many P H d D D

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
def Tests (P : Finset ℂ) (H K Q d : ℝ) (D : Finset Segment)
    (I : Finset ι) (F : ι → Finset Segment) :=
  ∀ E ⊆ D, Tiled E K → (D.card:ℝ) ≤ Q * E.card → ∃ j ∈ I, Many P H d E (F j)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem Both.target (b : Both P H A) {E F : Finset Segment}
    (hs : ∀ z ∈ A, z.1 ∈ E) (ht : ∀ z ∈ A, z.2 ∈ F)
    (h : ¬Many P H d E F) : (A.card:ℝ) ≤ d :=
  le_of_not_gt fun he => h ⟨A,b,hs,ht,he⟩

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

variable {M K Q W d J : ℝ} {I : Finset ι} {F F' : ι → Finset Segment}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem cover_cost {β : Type*} {T : Finset β}
    (p : ι → β → Prop) (hi : ∀ x ∈ T, ∃ i ∈ I, p i x)
    (he : ∀ i ∈ I, ∀ E ⊆ T, (∀ x ∈ E, p i x) → (E.card:ℝ) ≤ d) :
    (T.card:ℝ) ≤ I.card * d := by
  let G i := T.filter (p i)
  have hs : T ⊆ I.biUnion G := by
    intro x hx
    obtain ⟨i,hj,hk⟩ := hi x hx
    exact mem_biUnion.mpr ⟨i,hj,mem_filter.mpr ⟨hx,hk⟩⟩
  apply (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)).trans
  rw [Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun i h => he i h _ (filter_subset ..) (fun _ ht => (mem_filter.mp ht).2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem Many.localize (h : Many P H M (I.biUnion F) (I.biUnion F'))
    (hm : (I.card:ℝ)^2 * d ≤ M) :
    ∃ i ∈ I, ∃ j ∈ I, Many P H d (F i) (F' j) := by
  obtain ⟨A,a,hs,ht,ha⟩ := h
  by_contra! h
  apply ha.not_ge
  apply le_trans _ hm
  rw [sq,mul_assoc]
  apply cover_cost (fun i z => z.1 ∈ F i) (fun _ hz => mem_biUnion.mp (hs _ hz))
  intro i hi B hb he
  apply cover_cost (fun j z => z.2 ∈ F' j) (fun _ hz => mem_biUnion.mp (ht _ (hb hz)))
  intro j hj E hE h'
  exact (a.mono (hE.trans hb)).target (fun _ hz => he _ (hE hz)) h' (h _ hi _ hj)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem RectLaw.select (l : RectLaw P H K W M)
    (ho : (I:Set ι).PairwiseDisjoint F)
    (hu : ∀ i ∈ I, F i ⊆ P ×ˢ P)
    (hd : 0 ≤ d) (hk : 0 ≤ J) (hw : 0 ≤ W) (hq : 0 < Q)
    (h₁ : (I.card:ℝ)^2 * d ≤ M) (h₂ : (I.card:ℝ)*J ≤ K)
    (hm : 0 ≤ B)
    (h₃ : (P.card:ℝ)^2 * Q ≤ W * (∑ i ∈ I, ((F i).card:ℝ)) - W*I.card*B) :
    ∃ i ∈ I, B ≤ (F i).card ∧ Tests P H J Q d (F i) I F := by
  by_contra! h
  have h₀ : ∀ i ∈ I, ∃ E ⊆ F i, Tiled E J ∧ (↑(F i).card:ℝ) ≤ Q * E.card+B ∧
      ∀ j ∈ I, ¬Many P H d E (F j) := by
    intro i hi
    by_cases hb : B ≤ (F i).card
    · have hh := h i hi hb
      unfold Tests at hh
      push Not at hh
      obtain ⟨E,hE,ht,he,hj⟩ := hh
      exact ⟨E,hE,ht,he.trans (le_add_of_nonneg_right hm),hj⟩
    · refine ⟨∅,empty_subset _,Tiled.empty.mono hk,by simpa using (le_of_not_ge hb),?_⟩
      rintro j _ ⟨A,-,he,-,hA⟩
      have := eq_empty_of_forall_notMem (s:=A) fun z hz => notMem_empty _ (he z hz)
      rw [this,card_empty,Nat.cast_zero] at hA
      exact hd.not_gt hA
  choose! E he ht ha hj using h₀
  have ho' : (I:Set ι).PairwiseDisjoint E := ho.mono_on fun _ hi => he _ hi
  have hs : I.biUnion E ⊆ P ×ˢ P :=
    biUnion_subset.mpr fun _ hi => (he _ hi).trans (hu _ hi)
  have hx := l _ hs ((Tiled.biUnion ho' ht).mono h₂)
  have ha' := sum_le_sum ha
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at ha'
  have hf : (P.card:ℝ)^2 ≤ W*(I.biUnion E).card := by
    rw [card_biUnion ho',Nat.cast_sum]
    exact le_of_mul_le_mul_right (by linarith only [h₃,mul_le_mul_of_nonneg_left ha' hw]) hq
  have hl : Many P H M (I.biUnion E) (I.biUnion F) := by
    obtain ⟨A,a,hu,hv,hA⟩ := hx hf
    exact ⟨A,a,hu,fun _ hz => biUnion_mono he (hv _ hz),hA⟩
  obtain ⟨i,hi,j,hj',hij⟩ := hl.localize h₁
  exact hj i hi j hj' hij

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

variable {M K Q W d J : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem Regular.trim (r : Regular P C H) (ha : A ⊆ Motion.all P) :
    ∃ B ⊆ A, Both P H B ∧ (A.card:ℝ) ≤ B.card + 128*C*P.card^3*log H := by
  obtain ⟨F,hf,hf',hf''⟩ := retain (F:=A) (fun z => Middle P H (ofPair z))
    (d:=64*C*P.card^3*log H) fun _ h => r.sparse.outside r.pos r.size (h.trans ha)
  obtain ⟨B,hb,hb',hb''⟩ := retain_image (F:=F) opposite_injective
    (fun z => Middle P H (ofPair z)) (d:=64*C*P.card^3*log H)
    (fun _ h => r.sparse.outside r.pos r.size
      (fun _ hz => by obtain ⟨z,hz',rfl⟩ := mem_image.mp (h hz); exact opposite_mem (ha (hf hz'))))
  refine ⟨B,hb.trans hf,⟨⟨(hb.trans hf).trans ha,fun _ h => hf' _ (hb h)⟩,?_⟩,
    by linarith only [hf'',hb'']⟩
  constructor <;> intro z hz <;> obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
  · exact opposite_mem (ha (hf (hb ht)))
  · exact hb' _ ht

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
def Inner (P : Finset ℂ) (D : Finset Segment) := D ∩ P.offDiag

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem many_of_bound (r : Regular P C H)
    (h : d + 128*C*P.card^3*log H < (comparisons (Inner P D) lengthOf).card) :
    Many P H d D D := by
  obtain ⟨A,ha,hb,hs⟩ := r.trim (comparisons_mono (inter_subset_right (s₁:=D) (s₂:=P.offDiag)) _)
  exact ⟨A,hb,fun _ hz => (mem_inter.mp (mem_comparisons.mp (ha hz)).1).1,
    fun _ hz => (mem_inter.mp (mem_comparisons.mp (ha hz)).2.1).1,by unfold Inner at h; linarith⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem card_inner (hs : D ⊆ P ×ˢ P) :
    (D.card:ℝ) ≤ (Inner P D).card + P.card := by
  have hh : D \ P.offDiag ⊆ P.diag := by
    intro p hp
    obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp (hs hp)
    exact mem_diag.mpr ⟨hx,by_contra fun he => hn (mem_offDiag.mpr ⟨hx,hy,he⟩)⟩
  have h := card_le_card hh
  rw [diag_card] at h
  unfold Inner
  have he := card_sdiff_add_card_inter D P.offDiag
  exact_mod_cast (show D.card ≤ (D ∩ P.offDiag).card + P.card by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem rectangle_cs (hn : 0 < P.card) (hp : ratio P ≤ 1)
    (hs : D ⊆ P ×ˢ P) (hw : 0 ≤ W)
    (ha : (P.card:ℝ)^2 ≤ W * D.card) (hb : 2*W ≤ P.card) :
    (P.card:ℝ)^3 * √(L P.card) ≤ 4*W^2*(comparisons (Inner P D) lengthOf).card := by
  have h₀ : (P.card:ℝ)^2 ≤ 2*W*(Inner P D).card := by
    linarith only [ha,mul_le_mul_of_nonneg_left (card_inner hs) hw,
      mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α:=ℝ) P.card)]
  have h₁ := comparisons_cs (S:=Inner P D) (f:=lengthOf) (B:=distanceSet P)
    fun p h => mem_image_of_mem _ (mem_inter.mp h).2
  have h₂ : ((Inner P D).card:ℝ)^2 ≤
      distinctDistances P * (comparisons (Inner P D) lengthOf).card := by exact_mod_cast h₁
  unfold ratio at hp
  rw [div_le_iff₀ (by positivity),one_mul] at hp
  have h₃ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) h₀ 2) (sqrt_nonneg (L P.card))
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn : (0:ℝ) < P.card)
  linarith only [h₃,mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ W^2*√(L P.card)),
    mul_le_mul_of_nonneg_right hp
      (by positivity : 0 ≤ W^2*(comparisons (Inner P D) lengthOf).card)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem Regular.first (r : Regular P C H) (hp : ratio P ≤ 1)
    (hw : 0 ≤ W) (hb : 2*W ≤ P.card)
    (he : 4*W^2*(d+128*C*P.card^3*log H) < (P.card:ℝ)^3 * √(L P.card)) :
    RectLaw P H K W d := by
  intro D hs _ ha
  apply many_of_bound r
  exact lt_of_mul_lt_mul_left (he.trans_le (rectangle_cs r.nonempty hp hs hw ha hb)) (by positivity)

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

variable {X : ℂ → ι} {Y : ℂ → κ} {x y t v d : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
def shield (P : Finset ℂ) (H Z x y : ℝ) :=
  2*P.card*Z^2 ≤ H*(x+y) → comparable Z x y

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
def near (P : Finset ℂ) (H Z x y : ℝ) :=
  2*P.card*Z^6 ≤ H*x → x ≤ Z^8 * y

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem shield.near (r : Regular P C H) (hz : 2 ≤ Z) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : 0 ≤ t) (h : shield P H Z x t) (h' : shield P H Z y t) : near P H Z x y := by
  have hp : 0 < Z := by linarith
  have hh : 0 < H := by linarith [r.size]
  intro ha
  have h₁ := (h (by
    linarith only [ha,mul_nonneg hh.le ht,
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith : 1 ≤ Z) (show (2:ℕ) ≤ 6 by decide))
        (Nat.cast_nonneg (α:=ℝ) P.card)])).1
  have h₂ := (h' (by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < Z^4)
    linarith only [ha,mul_le_mul_of_nonneg_left h₁ hh.le,
      mul_nonneg (by positivity : 0 ≤ Z^4 * H) hy])).2
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ Z^4)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
def protect (P : Finset ℂ) (H Z : ℝ) (X : ℂ → ι) (Y : ℂ → κ) (z : Comparison) :=
  shield P H Z (freq P X (X z.1.1)) (freq P Y (Y z.2.1))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem protection_cost (r : Regular P C H) (a : Good P H A)
    (b : aligned A X Y) (hz : 2 ≤ Z)
    (he : ∀ z ∈ A, ¬protect P H Z X Y z) :
    (A.card:ℝ) ≤ 64*Z⁻¹*scale P C := by
  have hp : 0 < Z := by linarith
  apply skew_cost r a a.sides b (by positivity) (Zsmall hz)
  · exact fun _ hx => skew_of_not_comparable (fun h => he _ hx (fun _ => h)) hp
  · intro z hx
    apply allowance r hp _ le_rfl
    exact of_not_not fun h => he _ hx fun hc => False.elim (h hc)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
def close (P : Finset ℂ) (H Z : ℝ) (X : ℂ → ι) (p : Segment) :=
  near P H Z (freq P X (X p.1)) (freq P X (X p.2)) ∧
  near P H Z (freq P X (X p.2)) (freq P X (X p.1))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem some_close (r : Regular P C H) (a : Both P H A) (b : Link A X Y)
    (hz : 2 ≤ Z) (h : 128*Z⁻¹*scale P C < A.card) :
    ∃ z ∈ A, close P H Z X z.1 := by
  obtain ⟨F,hF,he,h₀⟩ := retain (protect P H Z X Y) (F:=A)
    (d:=64*Z⁻¹*scale P C) fun _ hs =>
      protection_cost r (a.direct.mono hs) (b.direct.mono hs) hz
  obtain ⟨B,hB,hf,h₁⟩ := retain_image
    (F:=F) Cells.flip_inj (protect P H Z X Y)
    (d:=64*Z⁻¹*scale P C) fun _ hs => protection_cost r
      (a.flip.mono (hs.trans (image_mono _ hF))) (b.flip.mono (hs.trans (image_mono _ hF))) hz
  have hp : 0 < (B.card:ℝ) := by linarith only [h,h₀,h₁]
  obtain ⟨z,hz'⟩ := card_pos.mp (Nat.cast_pos.mp hp)
  exact ⟨z,hF (hB hz'),shield.near r hz (freq_nonneg ..) (freq_nonneg ..) (freq_nonneg ..)
    (he _ (hB hz')) (hf _ hz'),shield.near r hz (freq_nonneg ..) (freq_nonneg ..)
      (freq_nonneg ..) (hf _ hz') (he _ (hB hz'))⟩

variable {K Q : ℝ} {I : Finset α} {F : α → Finset Segment}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
def AlignedOn (P : Finset ℂ) (H : ℝ) (D : Finset Segment) (X : ℂ → ι)
    (I : Finset α) (F : α → Finset Segment) :=
  ∀ i ∈ I, ∀ A : Finset Comparison, Both P H A → (∀ z ∈ A, z.1 ∈ D) →
    (∀ z ∈ A, z.2 ∈ F i) → ∃ Y : ℂ → ι, Link A X Y

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem Tests.near (r : Regular P C H) (test : Tests P H K Q d D I F)
    (hb : AlignedOn P H D X I F) (hz : 2 ≤ Z) (h : 128*Z⁻¹*scale P C ≤ d)
    (he : E ⊆ D) (ht : Tiled E K) (ha : (D.card:ℝ) ≤ Q * E.card) :
    ∃ p ∈ E, close P H Z X p := by
  obtain ⟨i,hi,A,a,hl,hr,h₀⟩ := test E he ht ha
  obtain ⟨Y,b⟩ := hb i hi A a (fun _ hx => he (hl _ hx)) hr
  obtain ⟨z,hz,hc⟩ := some_close r a b hz (h.trans_lt h₀)
  exact ⟨_,hl _ hz,hc⟩

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

variable {K Q M d x : ℝ} {f : ι → ℝ} {I J : Finset ι}

structure Median (I : Finset ι) (f : ι → ℝ) (x : ℝ) : Prop where
  value : x ∈ I.image f
  below : (I.card:ℝ) ≤ 2*((I.filter fun i => f i ≤ x).card:ℝ)
  above : (I.card:ℝ) ≤ 2*((I.filter fun i => x ≤ f i).card:ℝ)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem exists_median (hi : I.Nonempty) (f : ι → ℝ) : ∃ x, Median I f x := by
  let T := I.filter fun i => (I.card:ℝ) ≤ 2*((I.filter fun j => f i ≤ f j).card:ℝ)
  have ht : T.Nonempty := by
    obtain ⟨a,ha,h⟩ := I.exists_min_image f hi
    exact ⟨a,mem_filter.mpr ⟨ha,by rw [filter_true_of_mem h]; linarith [Nat.cast_nonneg (α:=ℝ) I.card]⟩⟩
  obtain ⟨a,ha,h⟩ := T.exists_max_image f ht
  refine ⟨f a,mem_image_of_mem _ (mem_filter.mp ha).1,?_,(mem_filter.mp ha).2⟩
  by_contra! h'
  let J := I.filter fun i => ¬f i ≤ f a
  have hj : (I.card:ℝ) < 2*(J.card:ℝ) := by
    have he := congrArg (Nat.cast (R:=ℝ)) (card_filter_add_card_filter_not (s:=I) fun i => f i ≤ f a)
    rw [Nat.cast_add] at he
    unfold J
    linarith
  have hp : 0 < (J.card:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) I.card]
  obtain ⟨b,hb,h₀⟩ := J.exists_min_image f (card_pos.mp (Nat.cast_pos.mp hp))
  apply (mem_filter.mp hb).2
  apply h
  apply mem_filter.mpr
  refine ⟨(mem_filter.mp hb).1,hj.le.trans ?_⟩
  gcongr
  exact fun j hj => mem_filter.mpr ⟨(mem_filter.mp hj).1,h₀ _ hj⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem Median.low (h : Median I f x) {T : ℝ} (hx : x < T) :
    (I.card:ℝ) ≤ 2*((I.filter fun i => f i < T).card:ℝ) := by
  apply h.below.trans
  gcongr

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem Median.high (h : Median I f x) {T : ℝ} (hx : T ≤ x) :
    (I.card:ℝ) ≤ 2*((I.filter fun i => T ≤ f i).card:ℝ) := by
  apply h.above.trans
  gcongr

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
def Few (I : Finset ι) (Q M : ℝ) (p : ι → Prop) :=
  ∀ J ⊆ I, (∀ i ∈ J, p i) → Q*J.card ≤ M*I.card

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
def Most (I : Finset ι) (Q M : ℝ) (p : ι → Prop) :=
  Few I Q M (fun i => ¬p i)

variable {p₁ p₂ : ι → Prop}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem Few.mono (h : Few I Q M p₁) (he : ∀ i ∈ I, p₂ i → p₁ i) : Few I Q M p₂ :=
  fun J hj ht => h J hj fun i hi => he i (hj hi) (ht i hi)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem Most.mono (h : Most I Q M p₁) (he : ∀ i ∈ I, p₁ i → p₂ i) : Most I Q M p₂ :=
  Few.mono h fun i hi hn h => hn (he _ hi h)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem Few.union (h : Few I Q M p₁) (h' : Few I Q K p₂) :
    Few I Q (M+K) (fun i => p₁ i ∨ p₂ i) := by
  intro J hj h₀
  have ha := h _ ((filter_subset p₁ J).trans hj) fun _ hx => (mem_filter.mp hx).2
  have hb := h' _ ((filter_subset (fun i => ¬p₁ i) J).trans hj)
    fun _ hx => (h₀ _ (mem_filter.mp hx).1).resolve_left (mem_filter.mp hx).2
  rw [← card_filter_add_card_filter_not (s:=J) p₁,Nat.cast_add,mul_add,add_mul]
  exact add_le_add ha hb

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem Most.inter (h : Most I Q M p₁) (h' : Most I Q K p₂) :
    Most I Q (M+K) (fun i => p₁ i ∧ p₂ i) :=
  (Few.union h h').mono fun _ _ hn => or_iff_not_imp_left.mpr fun he h' => hn ⟨of_not_not he,h'⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem Most.size (h : Most I Q M p₁) [DecidablePred p₁] :
    (Q-M) * I.card ≤ Q*(I.filter p₁).card := by
  have hb := h _ (filter_subset (fun i => ¬p₁ i) I) fun _ hx => (mem_filter.mp hx).2
  have hh := congrArg (Nat.cast (R:=ℝ)) (card_filter_add_card_filter_not (s:=I) p₁)
  rw [Nat.cast_add] at hh
  linarith only [hb,congrArg (Q * ·) hh]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem Most.half (h : Most I Q M p₁) [DecidablePred p₁] (hq : 0 < Q) (he : 2*M ≤ Q) :
    (I.card:ℝ) ≤ 2*((I.filter p₁).card:ℝ) :=
  le_of_mul_le_mul_left (by linarith only [h.size,mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) I.card)]) hq

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

variable {f : ℂ → ℝ} {K Q d x v y : ℝ} {X : ℂ → ι} {I : Finset α} {F : α → Finset Segment}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
def hits (P U V : Finset ℂ) (H Z Q : ℝ) (f : ℂ → ℝ) :=
  ∀ E ⊆ U, (U.card:ℝ) ≤ Q*E.card →
    ∀ T ⊆ V, (V.card:ℝ) ≤ Q*T.card →
    ∃ u ∈ E, ∃ v ∈ T, near P H Z (f u) (f v) ∧ near P H Z (f v) (f u)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
def loads (P : Finset ℂ) (X : ℂ → ι) (x : ℂ) := freq P X (X x)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem Tests.hits (r : Regular P C H) (test : Tests P H K (Q^2) d (U ×ˢ V) I F)
    (hb : AlignedOn P H (U ×ˢ V) X I F) (hz : 2 ≤ Z) (h : 128*Z⁻¹*scale P C ≤ d)
    (hk : 1 ≤ K) (hq : 0 ≤ Q) :
    Local.hits P U V H Z Q (loads P X) := by
  intro E he he' T ht ht'
  have ha : ((U ×ˢ V).card:ℝ) ≤ Q^2*(E ×ˢ T).card := by
    simp only [card_product,Nat.cast_mul]
    exact (mul_le_mul he' ht' (by positivity) (by positivity)).trans_eq (by ring)
  obtain ⟨⟨x,y⟩,hp,hc⟩ := test.near r hb hz h (product_subset_product he ht)
    ((Tiled.rect E T).mono hk) ha
  exact ⟨x,(mem_product.mp hp).1,y,(mem_product.mp hp).2,hc⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem hits.symm (h : hits P U V H Z Q f) : hits P V U H Z Q f := by
  intro E he he' T ht ht'
  obtain ⟨x,hx,y,hy,h₀,h₁⟩ := h T ht ht' E he he'
  exact ⟨y,hy,x,hx,h₁,h₀⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
def Band (Z v x : ℝ) := v ≤ Z*x ∧ x ≤ Z*v

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem hits.limits (h : hits P U V H Z Q f) (hh : 0 < H)
    {E T : Finset ℂ} (he : E ⊆ U) (he' : (U.card:ℝ) ≤ Q*E.card)
    (ht : T ⊆ U) (ht' : (U.card:ℝ) ≤ Q*T.card)
    (hx : ∀ u ∈ E, f u ≤ x) (hy : ∀ u ∈ T, y ≤ f u)
    (hy' : 2*P.card*Z^6 ≤ H*y) (hx' : 2*P.card*Z^6 ≤ H*(Z^8*x)) :
    Most V Q 2 (fun u => y ≤ Z^8*f u ∧ f u ≤ Z^8*x) := by
  have ha : Most V Q 1 (fun u => y ≤ Z^8*f u) := by
    intro D hd hd'
    rw [one_mul]
    by_contra! ha
    obtain ⟨a,ha,b,hb,h₁,-⟩ := h T ht ht' D hd ha.le
    have h₂ := hy _ ha
    exact hd' _ hb (h₂.trans (h₁ (hy'.trans (mul_le_mul_of_nonneg_left h₂ hh.le))))
  have hb : Most V Q 1 (fun u => f u ≤ Z^8*x) := by
    intro D hd hd'
    rw [one_mul]
    by_contra! hb
    obtain ⟨a,ha,b,hb,-,h₁⟩ := h E he he' D hd hb.le
    have h₂ := le_of_not_ge (hd' _ hb)
    exact hd' _ hb ((h₁ (hx'.trans (mul_le_mul_of_nonneg_left h₂ hh.le))).trans
      (mul_le_mul_of_nonneg_left (hx _ ha) (by positivity)))
  simpa only [one_add_one_eq_two] using ha.inter hb

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem hits.bands (h : hits P U V H Z Q f) (hh : 0 < H) (hz : 2 ≤ Z)
    (hq : 4 ≤ Q) (hf : Median U f v) (hv : 2*P.card*Z^14 ≤ H*v) :
    Most U Q 2 (fun u => Band (Z^16) v (f u)) ∧
    Most V Q 2 (fun u => Band (Z^16) v (f u)) := by
  have hp : 0 < Z := by linarith
  have hv' : 0 ≤ v := nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ 2*P.card*Z^14).trans hv) hh
  have hz' : 1 ≤ Z := by linarith
  have hx : 2*P.card*Z^6 ≤ H*v := le_trans (by gcongr; norm_num) hv
  have ht : ∀ (k : ℕ), 2*P.card*Z^6 ≤ H*(Z^k*v) := fun k =>
    hx.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hv' (one_le_pow₀ hz')) hh.le)
  have he : Most V Q 2 (fun u => Band (Z^8) v (f u)) :=
    h.limits hh (filter_subset ..)
      (hf.below.trans (mul_le_mul_of_nonneg_right (by linarith : 2 ≤ Q) (Nat.cast_nonneg _)))
      (filter_subset ..) (hf.above.trans
        (mul_le_mul_of_nonneg_right (by linarith : 2 ≤ Q) (Nat.cast_nonneg _)))
      (fun _ hx => (mem_filter.mp hx).2) (fun _ hx => (mem_filter.mp hx).2) hx (ht 8)
  have hV := (he.half (by linarith) (by linarith)).trans
    (mul_le_mul_of_nonneg_right (by linarith : 2 ≤ Q) (Nat.cast_nonneg _))
  have hx' : 2*P.card*Z^6 ≤ H*(v/Z^8) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [hv]
  have ht' : 2*P.card*Z^6 ≤ H*(Z^8*(Z^8*v)) := by rw [← mul_assoc (Z^8),← pow_add]; exact ht _
  have h' := h.symm.limits hh (filter_subset ..) hV (filter_subset ..) hV
    (fun _ hx => (mem_filter.mp hx).2.2)
    (fun _ hx => (div_le_iff₀ (by positivity : 0 < Z^8)).mpr
      (by rw [mul_comm]; exact (mem_filter.mp hx).2.1)) hx' ht'
  constructor
  · apply h'.mono
    intro u _ hu
    exact ⟨by linarith only [(div_le_iff₀ (by positivity : 0 < Z^8)).mp hu.1],
      by linarith only [hu.2]⟩
  · apply he.mono
    intro u _ hu
    have hp' := pow_le_pow_right₀ hz' (show (8:ℕ) ≤ 16 by decide)
    have hn := nonneg_of_mul_nonneg_right (hv'.trans hu.1) (by positivity : 0 < Z^8)
    exact ⟨hu.1.trans (mul_le_mul_of_nonneg_right hp' hn),
      hu.2.trans (mul_le_mul_of_nonneg_right hp' hv')⟩

end Erdos89.Local

end
end
