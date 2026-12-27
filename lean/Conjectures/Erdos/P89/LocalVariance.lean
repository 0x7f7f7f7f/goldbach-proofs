import Mathlib
import Conjectures.Erdos.P89.PureShift

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- LocalVariance -/
section
noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {U V : Finset F} {x y a b : F}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def ways (D : Finset (Aff1 F)) (a b x y : F) : ℝ :=
  (D.filter (fun g => g • a = b ∧ g • x = y)).card

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def affineBase (F : Type*) [Field F] [Fintype F] : Finset (Aff1 F) :=
  univ.filter fun g => g.slope ∈ (⊥ : Subfield F)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma base_match {s : F} (hs : s ∈ (⊥ : Subfield F)) (hs' : s ≠ 0) (a b : F) :
    ∃ g ∈ affineBase F, g.slope = s ∧ g • a = b := by
  let g : Aff1 F := ⟨Units.mk0 _ hs',b-s*a⟩
  exact ⟨g,mem_filter.mpr ⟨mem_univ _,hs⟩,rfl,by change s*a+(b-s*a) = b; ring⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma ways_same (a b : F) : ways (affineBase F) a b a b = (ringChar F:ℝ)-1 := by
  let D := (affineBase F).filter fun g => g • a = b ∧ g • a = b
  have hd : D.card = ((base F).erase 0).card := by
    refine card_bij (fun g _ => g.slope) ?_ ?_ ?_
    · intro g hg
      exact mem_erase.mpr ⟨g.slope_ne,in_base.mpr (mem_filter.mp (mem_filter.mp hg).1).2⟩
    · intro g hg h hh he
      exact Aff1.eq_of_image he ((mem_filter.mp hg).2.1.trans (mem_filter.mp hh).2.1.symm)
    · intro s hs
      obtain ⟨hs,hb⟩ := mem_erase.mp hs
      obtain ⟨g,hg,he,h⟩ := base_match (in_base.mp hb) hs a b
      exact ⟨g,mem_filter.mpr ⟨hg,h,h⟩,he⟩
  change (D.card:ℝ) = _
  have hh := card_erase_add_one (show (0:F) ∈ base F from in_base.mpr (zero_mem _))
  rw [← hd,base_card] at hh
  rw [← hh,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma ways_one (h : Ray V) (ha : x-a ∈ V) (hb : y-b ∈ V)
    (hx : a ≠ x) (hy : b ≠ y) : ways (affineBase F) a b x y = 1 := by
  let s := (y-b)/(x-a)
  have hn : s ≠ 0 := div_ne_zero (sub_ne_zero.mpr hy.symm) (sub_ne_zero.mpr hx.symm)
  obtain ⟨g,hg,he,he'⟩ := base_match (h.det ha (sub_ne_zero.mpr hx.symm) hb) hn a b
  have he'' : g • x = y := by
    rw [Aff1.smul_def] at he' ⊢
    have he₂ : g.slope * (x-a) = y-b := by rw [he,div_mul_cancel₀ _ (sub_ne_zero.mpr hx.symm)]
    linear_combination he' + he₂
  unfold ways
  rw [Nat.cast_eq_one]
  refine card_eq_one.mpr ⟨g,?_⟩
  ext k
  rw [mem_singleton]
  refine ⟨fun hk => ?_,by rintro rfl; exact mem_filter.mpr ⟨hg,he',he''⟩⟩
  obtain ⟨_,hk₁,hk₂⟩ := mem_filter.mp hk
  exact Aff1.eq_of_two hx (hk₁.trans he'.symm) (hk₂.trans he''.symm)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def delta {α : Type*} [DecidableEq α] (x y : α) : ℝ := if x = y then 1 else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem ways_formula (h : Ray V) (ha : x-a ∈ V) (hb : y-b ∈ V) :
    ways (affineBase F) a b x y =
      (ringChar F:ℝ) * delta a x * delta b y - delta a x - delta b y + 1 := by
  by_cases hx : a = x
  · subst x
    by_cases hy : b = y
    · subst y
      rw [ways_same]
      simp [delta]
    · have he : ((affineBase F).filter fun g => g • a = b ∧ g • a = y) = ∅ := by
        exact eq_empty_iff_forall_notMem.mpr fun _ hg =>
          hy ((mem_filter.mp hg).2.1.symm.trans (mem_filter.mp hg).2.2)
      simp [ways,delta,he,hy]
  · by_cases hy : b = y
    · subst y
      have he : ((affineBase F).filter fun g => g • a = b ∧ g • x = b) = ∅ := by
        exact eq_empty_iff_forall_notMem.mpr fun g hg => hx ((MulAction.toPerm g).injective
          ((mem_filter.mp hg).2.1.trans (mem_filter.mp hg).2.2.symm))
      simp [ways,delta,he,hx]
    · simp [ways_one h ha hb hx hy,delta,hx,hy]

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {B H S : Finset (Moves F)} {g h z : Moves F} {s t x y : Space F}
    {i j : ι} {r T L K M : ℝ} {m n k : ℕ}

variable {D : Finset (Space F)} {a b f : Space F → ℝ} {W Z : ℝ}

variable {I J : Finset ι} {V : ∀ i, Finset (F i)} {c : Space F} {X Y : Finset (Space F)}

variable {U : ∀ i, Finset (Aff1 (F i))} {p q : Space F × Space F}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def countAt (U : ∀ i, Finset (Aff1 (F i))) (p q : Space F × Space F) (i : ι) :=
  ways (U i) (p.1 i) (p.2 i) (q.1 i) (q.2 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def joint (a b : Space F → ℝ) (p : Space F × Space F) := a p.1 * b p.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def earned (a b : Space F → ℝ) (p : Space F × Space F) (g : Moves F) :=
  if g • p.1 = p.2 then joint a b p else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma sum_earned (a b : Space F → ℝ) (g : Moves F) :
    ∑ p, earned a b p g = corr b a g := by
  rw [Fintype.sum_prod_type]
  simp [earned,joint,corr,mul_comm]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma path_count (U : ∀ i, Finset (Aff1 (F i))) (p q : Space F × Space F) :
    (((Fintype.piFinset U).filter fun g => g • p.1 = p.2 ∧ g • q.1 = q.2).card:ℝ)
      = ∏ i, countAt U p q i := by
  let D := fun i => (U i).filter (fun g => g • p.1 i = p.2 i ∧ g • q.1 i = q.2 i)
  have he : ((Fintype.piFinset U).filter fun g => g • p.1 = p.2 ∧ g • q.1 = q.2) =
      Fintype.piFinset D := by
    ext g
    simp only [D,mem_filter,Fintype.mem_piFinset,funext_iff,act_coord]
    exact ⟨fun h i => ⟨h.1 i,h.2.1 i,h.2.2 i⟩,fun h =>
      ⟨fun i => (h i).1,fun i => (h i).2.1,fun i => (h i).2.2⟩⟩
  rw [he,Fintype.card_piFinset,Nat.cast_prod]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma sum_earned_pair (a b : Space F → ℝ) (U : ∀ i, Finset (Aff1 (F i)))
    (p q : Space F × Space F) :
    ∑ g ∈ Fintype.piFinset U, earned a b p g * earned a b q g =
      joint a b p * (joint a b q * ∏ i, countAt U p q i) := by
  rw [← path_count,← sum_boole,mul_sum,mul_sum]
  refine sum_congr rfl fun g _ => ?_
  by_cases hp : g • p.1 = p.2 <;> by_cases hq : g • q.1 = q.2 <;> simp [earned,hp,hq]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem product_moment (a b : Space F → ℝ) (U : ∀ i, Finset (Aff1 (F i))) :
    ∑ g ∈ Fintype.piFinset U, corr b a g ^ 2 =
      ∑ p, joint a b p * ∑ q, joint a b q * ∏ i, countAt U p q i := by
  calc
    _ = ∑ g ∈ Fintype.piFinset U, ∑ p, ∑ q, earned a b p g * earned a b q g := by
      refine sum_congr rfl fun g _ => ?_
      simp_rw [← mul_sum,← sum_mul,sum_earned,sq]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      rw [sum_comm,mul_sum]
      exact sum_congr rfl fun q _ => sum_earned_pair _ _ _ _ _

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {B H S : Finset (Moves F)} {g h z : Moves F} {s t x y : Space F}
    {i j : ι} {r T L K M : ℝ} {m n k : ℕ}

variable {D : Finset (Space F)} {a b f : Space F → ℝ} {W Z : ℝ}

variable {I J : Finset ι} {V : ∀ i, Finset (F i)} {c : Space F} {X Y : Finset (Space F)}

variable {U : ∀ i, Finset (Aff1 (F i))} {p q : Space F × Space F}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Center (f : Space F → ℝ) (i : ι) (U : Finset (F i)) :=
  ∀ x, (∑ t ∈ U, f (x+Pi.single i t)) = 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def OnBlock (f : Space F → ℝ) (X : Finset (Space F)) :=
  ∀ x, f x ≠ 0 → x ∈ X

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def restrictTo (X : Finset (Space F)) (f : Space F → ℝ) (x : Space F) :=
  if x ∈ X then f x else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma on_restrict (X : Finset (Space F)) (f : Space F → ℝ) : OnBlock (restrictTo X f) X := by
  intro x hx
  by_contra h
  exact hx (if_neg h)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Bands.restrict_center (d : Bands H I V c T n) (hX : X ∈ cells V)
    (ha : Center a i (V i)) : Center (restrictTo X a) i (V i) := by
  intro x
  have he : (∑ t ∈ V i, restrictTo X a (x+Pi.single i t)) =
      ∑ t ∈ V i, if x ∈ X then a (x+Pi.single i t) else 0 := by
    refine sum_congr rfl fun t ht => ?_
    simp only [restrictTo,d.axis_set ht x hX]
  rw [he,sum_ite_irrel,ha,sum_const_zero,ite_self]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Center.cancel {W : Finset (F i)} (h : Center f i W) (hw : W.Nonempty)
    (k : Space F → ℝ) (hk : ∀ x, ∀ t ∈ W, k (x + Pi.single i t) = k x) :
    (∑ x, f x * k x) = 0 := by
  have hm : (W.card:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr hw).ne'
  apply mul_left_cancel₀ hm
  rw [← nsmul_eq_mul,← sum_const,mul_zero]
  have he (t) (ht : t ∈ W) :
      (∑ x, f x * k x) = ∑ x, f (x+Pi.single i t) * k x := by
    rw [← Equiv.sum_comp (Equiv.addRight (Pi.single i t)) (fun x => f x * k x)]
    exact sum_congr rfl fun x _ => congrArg _ (hk _ _ ht)
  rw [sum_congr rfl he,sum_comm]
  exact sum_eq_zero fun x _ => by rw [← sum_mul,h x,zero_mul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Center.first {W : Finset (F i)} (h : Center a i W) (hw : W.Nonempty)
    (k : Space F × Space F → ℝ)
    (hk : ∀ x y, ∀ t ∈ W, k (x + Pi.single i t,y) = k (x,y)) :
    (∑ q, joint a b q * k q) = 0 := by
  rw [Fintype.sum_prod_type,sum_comm]
  exact sum_eq_zero fun y _ => by
    simp only [joint,mul_assoc]
    exact h.cancel hw (fun x => b y * k (x,y)) (fun _ _ ht => by rw [hk _ _ _ ht])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Center.second {W : Finset (F i)} (h : Center b i W) (hw : W.Nonempty)
    (k : Space F × Space F → ℝ)
    (hk : ∀ x y, ∀ t ∈ W, k (x,y + Pi.single i t) = k (x,y)) :
    (∑ q, joint a b q * k q) = 0 := by
  rw [Fintype.sum_prod_type]
  exact sum_eq_zero fun x _ => by
    simp only [joint,mul_comm (a x),mul_assoc]
    exact h.cancel hw (fun y => k (x,y) * a x) (fun _ _ ht => by rw [hk _ _ _ ht])

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {B H S : Finset (Moves F)} {g h z : Moves F} {s t x y : Space F}
    {i j : ι} {r T L K M : ℝ} {m n k : ℕ}

variable {D : Finset (Space F)} {a b f : Space F → ℝ} {W Z : ℝ}

variable {I J : Finset ι} {V : ∀ i, Finset (F i)} {c : Space F} {X Y : Finset (Space F)}

variable {U : ∀ i, Finset (Aff1 (F i))} {p q : Space F × Space F}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def diagAt (p q : Space F × Space F) (i : ι) :=
  (ringChar (F i):ℝ) * delta (p.1 i) (q.1 i) * delta (p.2 i) (q.2 i)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def ker (U : ∀ i, Finset (Aff1 (F i))) (J : Finset ι) (p q : Space F × Space F) (i : ι) :=
  if i ∈ J then diagAt p q i else countAt U p q i
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def rest (U : ∀ i, Finset (Aff1 (F i))) (J : Finset ι) (p : Space F × Space F)
    (i : ι) (q : Space F × Space F) := ∏ j ∈ univ.erase i, ker U J p q j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma rest_eq {q' : Space F × Space F}
    (h : ∀ j, j ≠ i → q.1 j = q'.1 j ∧ q.2 j = q'.2 j) :
    rest U J p i q = rest U J p i q' := by
  refine prod_congr rfl fun j hj => ?_
  obtain ⟨h₁,h₂⟩ := h j (mem_erase.mp hj).1
  rw [ker,ker,diagAt,diagAt,countAt,countAt,h₁,h₂]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma rest_left (U : ∀ i, Finset (Aff1 (F i))) (J : Finset ι)
    (p : Space F × Space F) (x y : Space F) (v : F i) :
    rest U J p i (x+Pi.single i v,y) = rest U J p i (x,y) := by
  refine rest_eq (fun j hj => ?_)
  exact ⟨by simp [Pi.single_eq_of_ne hj],rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma rest_right (U : ∀ i, Finset (Aff1 (F i))) (J : Finset ι)
    (p : Space F × Space F) (x y : Space F) (v : F i) :
    rest U J p i (x,y+Pi.single i v) = rest U J p i (x,y) := by
  refine rest_eq (fun j hj => ?_)
  exact ⟨rfl,by simp [Pi.single_eq_of_ne hj]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma ker_insert (U : ∀ i, Finset (Aff1 (F i))) (J : Finset ι)
    (p q : Space F × Space F) (i : ι) :
    (∏ j, ker U (insert i J) p q j) = diagAt p q i * rest U J p i q := by
  rw [← mul_prod_erase _ _ (mem_univ i),show ker U (insert i J) p q i = diagAt p q i by
    simp [ker]]
  exact congrArg _ (prod_congr rfl fun j hj => by
    simp only [ker,mem_insert,(mem_erase.mp hj).1,false_or])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma cancel_ways (p : Space F × Space F) (J : Finset ι) (hi : i ∉ J)
    (U : ∀ i, Finset (Aff1 (F i))) (ha : Center a i (V i)) (hb : Center b i (V i))
    (hv : Ray (V i)) (hu : U i = affineBase (F i))
    (h : ∀ q, joint a b q ≠ 0 → q.1 i - p.1 i ∈ V i ∧ q.2 i - p.2 i ∈ V i) :
    (∑ q, joint a b q * ∏ j, ker U J p q j) =
      ∑ q, joint a b q * ∏ j, ker U (insert i J) p q j := by
  let w := rest U J p i
  have hw : (V i).Nonempty := ⟨0,hv.zero⟩
  have hc := ha.first (b:=b) hw w (fun _ _ _ _ => rest_left _ _ _ _ _ _)
  have hd := ha.first (b:=b) hw (fun q => delta (p.2 i) (q.2 i) * w q)
    (fun x y v _ => by unfold w; rw [rest_left])
  have he := hb.second (a:=a) hw (fun q => delta (p.1 i) (q.1 i) * w q)
    (fun x y v _ => by unfold w; rw [rest_right])
  nth_rw 1 [← sub_zero (∑ q, joint a b q * ∏ j, ker U (insert i J) p q j)]
  rw [← he]
  conv_rhs => rw [← sub_zero (_ - _), ← hd, ← add_zero (_ - _), ← hc]
  rw [← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  by_cases hq : joint a b q = 0
  · simp [hq]
  rw [ker_insert,← mul_prod_erase _ _ (mem_univ i),ker,if_neg hi,countAt,hu,
    ways_formula hv (h q hq).1 (h q hq).2]
  unfold w rest diagAt
  ring

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {B H S : Finset (Moves F)} {g h z : Moves F} {s t x y : Space F}
    {i j : ι} {r T L K M : ℝ} {m n k : ℕ}

variable {D : Finset (Space F)} {a b f : Space F → ℝ} {W Z : ℝ}

variable {I J : Finset ι} {V : ∀ i, Finset (F i)} {c : Space F} {X Y : Finset (Space F)}

variable {U : ∀ i, Finset (Aff1 (F i))} {p q : Space F × Space F}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def allowance (H : Finset (Moves F)) (I : Finset ι) (i : ι) :=
  if i ∈ I then affineBase (F i) else projected H i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Bands.in_product (d : Bands H I V c T n) :
    H ⊆ Fintype.piFinset (allowance H I) := by
  intro g hg
  refine Fintype.mem_piFinset.mpr fun i => ?_
  by_cases hi : i ∈ I
  · rw [allowance,if_pos hi]
    exact mem_filter.mpr ⟨mem_univ _,(d.on _ hi).prime _ hg⟩
  · rw [allowance,if_neg hi]
    exact mem_image_of_mem (fun g => g i) hg

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Bands.local_diag (d : Bands H I V c T n) (p : Space F × Space F)
    (h : GoodInput c I p.1) :
    ∏ i, ker (allowance H I) I p p i ≤ vol V * (T^2)^Fintype.card ι := by
  have he : vol V * (T^2)^Fintype.card ι = ∏ i, (V i).card * T^2 := by
    rw [prod_mul_distrib,prod_const,card_univ,vol,blockSet,Fintype.card_piFinset,Nat.cast_prod]
  rw [he]
  have hi (i) : 0 ≤ ker (allowance H I) I p p i := by
    by_cases h : i ∈ I
    · simp [ker,h,diagAt,delta]
    · rw [ker,if_neg h,countAt,ways]
      exact Nat.cast_nonneg _
  refine prod_le_prod₀ (fun i _ => hi i) fun i _ => ?_
  by_cases h' : i ∈ I
  · rw [ker,if_pos h',diagAt,(d.on _ h').line.card]
    simp only [delta,if_true,mul_one]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by nlinarith [d.large])
  · rw [ker,if_neg h',countAt,allowance,if_neg h',ways,(d.off _ h').1]
    simpa using (d.off _ h').2 _ (h i h') (p.2 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Bands.local_zero (d : Bands H I V c T n) (hX : X ∈ cells V) (hY : Y ∈ cells V)
    (hp : p.1 ∈ X ∧ p.2 ∈ Y) (hq : q.1 ∈ X ∧ q.2 ∈ Y) (he : q ≠ p) :
    ∏ i, ker U I p q i = 0 := by
  by_contra hn
  apply he
  have hv (i) : q.1 i = p.1 i ∧ q.2 i = p.2 i := by
    by_cases hi : i ∈ I
    · by_contra hu
      apply hn
      refine prod_eq_zero (mem_univ i) ?_
      rw [ker,if_pos hi,diagAt]
      rcases not_and_or.mp hu with hh | hh <;> simp [delta,Ne.symm hh]
    · exact ⟨d.same_off hX hq.1 hp.1 hi,d.same_off hY hq.2 hp.2 hi⟩
  exact Prod.ext (funext fun i => (hv i).1) (funext fun i => (hv i).2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma joint_mem (ha : OnBlock a X) (hb : OnBlock b Y) (hp : joint a b p ≠ 0) :
    p.1 ∈ X ∧ p.2 ∈ Y := by
  rw [joint,mul_ne_zero_iff] at hp
  exact ⟨ha _ hp.1,hb _ hp.2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Bands.diagonalize (d : Bands H I V c T n) (hX : X ∈ cells V) (hY : Y ∈ cells V)
    (ha : OnBlock a X) (hb : OnBlock b Y) (ca : ∀ i ∈ I, Center a i (V i))
    (cb : ∀ i ∈ I, Center b i (V i)) (hp : p.1 ∈ X ∧ p.2 ∈ Y) :
    (∑ q, joint a b q * ∏ i, countAt (allowance H I) p q i) =
      joint a b p * ∏ i, ker (allowance H I) I p p i := by
  let D := allowance H I
  have h (J : Finset ι) (hj : J ⊆ I) :
      (∑ q, joint a b q * ∏ i, countAt D p q i) =
      ∑ q, joint a b q * ∏ i, ker D J p q i := by
    induction J using Finset.induction_on with
    | empty => simp only [ker,notMem_empty,if_false]
    | @insert i J hi ih =>
      obtain ⟨hi',hj⟩ := insert_subset_iff.mp hj
      refine (ih hj).trans (cancel_ways p J hi D (ca _ hi') (cb _ hi')
        (d.on _ hi').line (if_pos hi') ?_)
      intro q hq
      obtain ⟨hx,hy⟩ := joint_mem ha hb hq
      exact ⟨mem_block.mp (d.parallel hX hx hp.1) _,mem_block.mp (d.parallel hY hy hp.2) _⟩
  rw [h I Subset.rfl]
  refine sum_eq_single_of_mem p (mem_univ _) fun q _ he => ?_
  by_cases hq : joint a b q = 0
  · exact mul_eq_zero_of_left hq _
  · exact mul_eq_zero_of_right _ (d.local_zero hX hY hp (joint_mem ha hb hq) he)

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {B H S : Finset (Moves F)} {g h z : Moves F} {s t x y : Space F}
    {i j : ι} {r T L K M : ℝ} {m n k : ℕ}

variable {D : Finset (Space F)} {a b f : Space F → ℝ} {W Z : ℝ}

variable {I J : Finset ι} {V : ∀ i, Finset (F i)} {c : Space F} {X Y : Finset (Space F)}

variable {U : ∀ i, Finset (Aff1 (F i))} {p q : Space F × Space F}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma joint_mass (a b : Space F → ℝ) :
    (∑ p, joint a b p ^ 2) = sqMass a * sqMass b := by
  rw [Fintype.sum_prod_type]
  simp_rw [joint,mul_pow,← mul_sum,← sum_mul]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Bands.pair_variance (d : Bands H I V c T n) (hX : X ∈ cells V) (hY : Y ∈ cells V)
    (ha : OnBlock a X) (hb : OnBlock b Y) (ca : ∀ i ∈ I, Center a i (V i))
    (cb : ∀ i ∈ I, Center b i (V i)) (hx : ∀ x ∈ X, GoodInput c I x) :
    ∑ g ∈ H, corr b a g ^ 2 ≤ sqMass a * sqMass b * (vol V * (T^2)^Fintype.card ι) := by
  apply le_trans (sum_le_sum_of_subset_of_nonneg d.in_product (fun _ _ _ => sq_nonneg _))
  rw [product_moment,← joint_mass,sum_mul]
  refine sum_le_sum fun p _ => ?_
  by_cases he : joint a b p = 0
  · simp [he]
  obtain hp := joint_mem ha hb he
  rw [d.diagonalize hX hY ha hb ca cb hp,← mul_assoc,← sq]
  exact mul_le_mul_of_nonneg_left (d.local_diag p (hx _ hp.1)) (sq_nonneg _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma sqMass_restrict (f : Space F → ℝ) (X : Finset (Space F)) :
    sqMass (restrictTo X f) = ∑ x ∈ X, f x ^ 2 := by
  simp [sqMass,restrictTo,ite_pow]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Bands.sqMass_sum (d : Bands H I V c T n) (f : Space F → ℝ) :
    (∑ X ∈ cells V, sqMass (restrictTo X f)) = sqMass f := by
  simp_rw [sqMass_restrict]
  exact d.split_sum _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Bands.restrict_split (d : Bands H I V c T n) (hX : X ∈ cells V) (ha : OnBlock a X)
    (b : Space F → ℝ) (hg : g ∈ H) :
    corr b a g ^ 2 = ∑ Y ∈ cells V, corr (restrictTo Y b) a g ^ 2 := by
  obtain ⟨x,hx⟩ : X.Nonempty := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hX
    exact ⟨x,d.own _⟩
  let Y := cell V (g • x)
  rw [sum_eq_single_of_mem Y (mem_image_of_mem _ (mem_univ _))]
  · congr 1
    refine sum_congr rfl fun u _ => ?_
    by_cases hu : a u = 0
    · simp [hu]
    · have h : g • u ∈ Y := mem_cell.mpr (d.act_parallel hg hX (ha _ hu) hx)
      rw [restrictTo,if_pos h]
  · intro Z hZ he
    suffices hh : corr (restrictTo Z b) a g = 0 by rw [hh,zero_pow (by decide)]
    refine sum_eq_zero fun u _ => ?_
    by_cases hu : a u = 0
    · simp [hu]
    · have h : g • u ∉ Z := fun h => he (((d.within hZ).mp h).symm.trans
        (d.transport hg hX (ha _ hu) hx))
      rw [restrictTo,if_neg h,zero_mul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Bands.variance (d : Bands H I V c T n) (hX : X ∈ cells V)
    (ca : ∀ i ∈ I, Center a i (V i)) (cb : ∀ i ∈ I, Center b i (V i))
    (hx : ∀ x ∈ X, GoodInput c I x) :
    ∑ g ∈ H, corr b (restrictTo X a) g ^ 2 ≤
      sqMass (restrictTo X a) * sqMass b * (vol V * (T^2)^Fintype.card ι) := by
  rw [sum_congr rfl (fun g hg => d.restrict_split hX (on_restrict X a) b hg),sum_comm,
    ← d.sqMass_sum b,mul_sum,sum_mul]
  exact sum_le_sum fun Y hY => d.pair_variance hX hY (on_restrict _ _) (on_restrict _ _)
    (fun _ hi => d.restrict_center hX (ca _ hi))
    (fun _ hi => d.restrict_center hY (cb _ hi)) hx

end Erdos89.Symmetry

end
end


/- GuardCount -/
section
noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {B H S : Finset (Moves F)} {g h z : Moves F} {s t x y : Space F}
    {i j : ι} {r T L K M : ℝ} {m n k : ℕ}

variable {D : Finset (Space F)} {a b f : Space F → ℝ} {W Z : ℝ}

variable {I J : Finset ι} {V : ∀ i, Finset (F i)} {c : Space F} {X Y : Finset (Space F)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def blockMass (f : Space F → ℝ) (X : Finset (Space F)) := ∑ x ∈ X, |f x|

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def dense (a : Space F → ℝ) (V : ∀ i, Finset (F i)) (T : ℝ) (c : Space F)
    (I : Finset ι) := (cells V).filter fun X =>
  vol V / T^6 ≤ blockMass a X ∧ ∀ x ∈ X, GoodInput c I x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def sparse (a : Space F → ℝ) (V : ∀ i, Finset (F i)) (T : ℝ) (x : Space F) :=
  if blockMass a (cell V x) < vol V / T^6 then a x else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def mainPay (a b : Space F → ℝ) (V : ∀ i, Finset (F i)) (T : ℝ) (c : Space F)
    (I : Finset ι) (g : Moves F) :=
  ∑ X ∈ dense a V T c I, corr b (restrictTo X a) g

namespace Bands
variable (d : Bands H I V c T n)
include d

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma dense_card (a : Space F → ℝ) :
    (dense a V T c I).card * (vol V / T^6) ≤ mass a := by
  rw [← nsmul_eq_mul,← sum_const]
  refine le_trans (sum_le_sum (g:=blockMass a) (fun _ h => (mem_filter.mp h).2.1)) ?_
  apply le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ =>
    sum_nonneg fun _ _ => abs_nonneg _))
  exact (d.split_sum fun x => |a x|).le

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma sparse_bound (a : Space F → ℝ) (x : Space F) :
    ∑ t ∈ blockSet V, |sparse a V T (x+t)| ≤ vol V / T^6 := by
  rw [shifts_sum V (fun x => |sparse a V T x|)]
  by_cases h : blockMass a (cell V x) < vol V / T^6
  · refine le_trans (sum_le_sum (g:=fun y => |a y|) ?_) h.le
    exact fun y hy => by rw [sparse,d.cell_eq hy,if_pos h]
  · have hh : (∑ y ∈ cell V x, |sparse a V T y|) = 0 :=
      sum_eq_zero fun y hy => by rw [sparse,d.cell_eq hy,if_neg h,abs_zero]
    rw [hh]
    exact div_nonneg d.vol_pos.le (by positivity)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma pay_eq (a b : Space F → ℝ) (g : Moves F) :
    mainPay a b V T c I g =
      ∑ x, if cell V x ∈ dense a V T c I then b (g • x)*a x else 0 := by
  rw [← d.split_sum (fun x => if cell V x ∈ dense a V T c I then b (g • x)*a x else 0)]
  unfold mainPay
  have he (X) (hX : X ∈ cells V) :
      (∑ x ∈ X, if cell V x ∈ dense a V T c I then b (g • x)*a x else 0) =
      if X ∈ dense a V T c I then corr b (restrictTo X a) g else 0 := by
    rw [show corr b (restrictTo X a) g = ∑ x ∈ X, b (g • x)*a x by
      simp [corr,restrictTo,mul_ite]]
    calc
      _ = ∑ x ∈ X, if X ∈ dense a V T c I then b (g • x)*a x else 0 :=
        sum_congr rfl fun x hx => by rw [(d.within hX).mp hx]
      _ = _ := by rw [sum_ite_irrel,sum_const_zero]
  rw [sum_congr rfl he,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (show dense a V T c I ⊆ cells V from filter_subset _ _)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma pay_lower (ha : Thin a r T) (hb : Thin b r T) (g : Moves F) :
    corr b a g ≤ mainPay a b V T c I g + absCorr b (sparse a V T) g + r/T^6 := by
  refine le_trans ?_ (add_le_add le_rfl (ha.omit g b hb.bound c))
  rw [d.pay_eq,corr,absCorr,corr,sum_filter,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : cell V x ∈ dense a V T c I
  · rw [if_pos hx]
    apply le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity))
    split <;> positivity
  rw [if_neg hx,zero_add]
  have he : b (g • x)*a x ≤ |b (g • x)| * |a x| := (le_abs_self _).trans (abs_mul _ _).le
  by_cases h : Different x c
  · have h' : blockMass a (cell V x) < vol V / T^6 := by
      by_contra! h'
      have hm : cell V x ∈ cells V := mem_image_of_mem _ (mem_univ _)
      exact hx (mem_filter.mpr ⟨hm,h',fun y hy => d.good hm (d.own x) hy (fun i _ => h i)⟩)
    rw [sparse,if_pos h',if_neg (not_not.mpr h),add_zero]
    exact he
  · rw [if_pos h]
    exact he.trans (le_add_of_nonneg_left (by positivity))

end Bands

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {B H S : Finset (Moves F)} {g h z : Moves F} {s t x y : Space F}
    {i j : ι} {r T L K M : ℝ} {m n k : ℕ}

variable {D : Finset (Space F)} {a b f : Space F → ℝ} {W Z : ℝ}

variable {I J : Finset ι} {V : ∀ i, Finset (F i)} {c : Space F} {X Y : Finset (Space F)}

structure Guard (H B : Finset (Moves F)) (z : Moves F) (K T : ℝ) (n : ℕ)
    (I : Finset ι) (V : ∀ i, Finset (F i)) (c : Space F) (a b : Space F → ℝ) (r : ℝ)
    : Prop where
  w : Control H B z K T n
  d : Bands H I V c T n
  ha : Thin a r T
  hb : Thin b r T
  ca : ∀ i ∈ I, Center a i (V i)
  cb : ∀ i ∈ I, Center b i (V i)
  sa : sqMass a ≤ r*T
  sb : sqMass b ≤ r*T
  work : ∀ g ∈ B, r/T ≤ corr b a (z⁻¹*g)

namespace Guard
variable (u : Guard H B z K T n I V c a b r)
include u

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma sparse_cost :
    ∑ g ∈ B, absCorr b (sparse a V T) (z⁻¹*g) ≤ B.card * (r/T^4) := by
  have hv := u.d.vol_pos
  have hr := u.ha.pos
  have ht := u.ha.positive
  let p := fun g => absCorr b (sparse a V T) (z⁻¹*g)
  have hh (g) :
      ∑ t ∈ blockSet V, p (g * (trans t)⁻¹) ≤ vol V / T^6 * (r*T) := by
    unfold p
    simp_rw [← mul_assoc z⁻¹ g]
    exact (sum_absCorr b _ _ (u.d.sparse_bound a)).trans
      (mul_le_mul_of_nonneg_left u.hb.total (by positivity))
  have hm := u.w.average (Bands.product_limit _ ι) (fun _ => u.d.block_move)
    p (fun _ => absCorr_nn _ _ _) (by positivity) hh
  apply le_of_mul_le_mul_left _ hv
  refine hm.trans (le_of_eq ?_)
  field_simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma main_cost :
    B.card * (r/T^2) ≤ ∑ g ∈ B, mainPay a b V T c I (z⁻¹*g) := by
  have hh : ∀ g ∈ B, r/T ≤ mainPay a b V T c I (z⁻¹*g) +
      absCorr b (sparse a V T) (z⁻¹*g) + r/T^6 := fun g hg =>
    (u.work g hg).trans (u.d.pay_lower u.ha u.hb _)
  have hc := sum_le_sum hh
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul] at hc
  have ht := u.ha.positive
  have hr := u.ha.pos
  have hl := u.ha.large
  have h' : r/T^2 + r/T^4 + r/T^6 ≤ r/T := by
    field_simp
    have hp : 1 ≤ T^4 := one_le_pow₀ (by linarith)
    have hq : T^2 ≤ T^4 := pow_le_pow_right₀ (by linarith) (by decide)
    nlinarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ T^4 by positivity)]
  linarith only [hc,u.sparse_cost,mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg B.card)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma second :
    (∑ g ∈ B, ∑ X ∈ dense a V T c I, corr b (restrictTo X a) (z⁻¹*g) ^ 2) ≤
      (r*T)*(r*T)*(vol V * (T^2)^Fintype.card ι) := by
  have hv := u.d.vol_pos
  have ht := u.ha.positive
  have hr := u.ha.pos
  have he (X) (hX : X ∈ dense a V T c I) :
      ∑ g ∈ B, corr b (restrictTo X a) (z⁻¹*g) ^ 2 ≤
      sqMass (restrictTo X a) * sqMass b * (vol V * (T^2)^Fintype.card ι) := by
    obtain ⟨hX,_,hx⟩ := mem_filter.mp hX
    refine le_trans ?_ (u.d.variance hX u.ca u.cb hx)
    exact inject_sum _ (fun g hg => u.w.c.sub _ hg) (mul_right_injective z⁻¹).injOn
      (fun g => corr b (restrictTo X a) g ^ 2) (fun _ => sq_nonneg _)
  rw [sum_comm]
  refine (sum_le_sum he).trans ?_
  rw [← sum_mul,← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine mul_le_mul ?_ u.sb (sqMass_nn b) (by positivity)
  exact (sum_le_sum_of_subset_of_nonneg (show dense a V T c I ⊆ cells V from filter_subset _ _)
    (fun _ _ _ => sqMass_nn _)).trans ((u.d.sqMass_sum _).le.trans u.sa)

end Guard

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {B H S : Finset (Moves F)} {g h z : Moves F} {s t x y : Space F}
    {i j : ι} {r T L K M : ℝ} {m n k : ℕ}

variable {D : Finset (Space F)} {a b f : Space F → ℝ} {W Z : ℝ}

variable {I J : Finset ι} {V : ∀ i, Finset (F i)} {c : Space F} {X Y : Finset (Space F)}

namespace Guard
variable (u : Guard H B z K T n I V c a b r)
include u

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem bound (hp : 0 < (B.card:ℝ)) : (B.card:ℝ) ≤ r * T^(13+2*Fintype.card ι) := by
  have hv := u.d.vol_pos
  have ht := u.ha.positive
  have hr := u.ha.pos
  let D := dense a V T c I
  let p := fun v : Moves F × Finset (Space F) => corr b (restrictTo v.2 a) (z⁻¹*v.1)
  let Q := (r*T)*(r*T)*(vol V*(T^2)^Fintype.card ι)
  have hd : (D.card:ℝ) ≤ r*T^7 / vol V := by
    rw [le_div_iff₀ hv]
    have h := (u.d.dense_card a).trans u.ha.total
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at h
    exact h.trans (by rw [pow_succ' T 6,mul_assoc])
  have hc := sum_mul_sq_le_sq_mul_sq (B ×ˢ D) (fun _ => (1:ℝ)) p
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,card_product,Nat.cast_mul,
    sum_product] at hc
  have hu : (B.card * (r/T^2))^2 ≤ B.card * (r*T^7 / vol V) * Q := by
    refine le_trans (pow_le_pow_left₀ (by positivity) u.main_cost 2) ?_
    refine hc.trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left hd hp.le) u.second
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < (B.card:ℝ)*(r/T^2)^2 by positivity)
  rw [show (B.card:ℝ)*(r/T^2)^2*B.card = (B.card*(r/T^2))^2 by ring]
  refine hu.trans (le_of_eq ?_)
  unfold Q
  rw [pow_add,pow_mul]
  field_simp

end Guard

end Erdos89.Symmetry

end
end


/- CenterAll -/
section
noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {B H S : Finset (Moves F)} {g h z : Moves F} {s t x y : Space F}
    {i j : ι} {r T L K M : ℝ} {m n k : ℕ}

variable {D : Finset (Space F)} {a b f : Space F → ℝ} {W Z : ℝ}

variable {I J : Finset ι} {V : ∀ i, Finset (F i)} {c : Space F} {X Y : Finset (Space F)}

variable {P A C : ℝ} {D₀ : Finset (F i)} {R : Finset (Finset (F i))}

inductive Test (r P : ℝ) (X : Finset (Space F)) : ℝ → Prop
  | any : Test r P X r
  | one (h : ∀ x ∈ X, ∀ y ∈ X, x = y) : Test r P X 1
  | fix (i : ι) (h : ∀ x ∈ X, ∀ y ∈ X, x i = y i) : Test r P X (r/P)
  | rest (i : ι) (h : ∀ x ∈ X, ∀ y ∈ X, ∀ j, i ≠ j → x j = y j) :
      Test r P X (ringChar (F i))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Caps (a : Space F → ℝ) (r P A : ℝ) :=
  ∀ X M, Test r P X M → blockMass a X ≤ M*A

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def pull (g : Moves F) (a : Space F → ℝ) (x : Space F) := a (g • x)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma block_nn (a : Space F → ℝ) (X : Finset (Space F)) : 0 ≤ blockMass a X :=
  sum_nonneg fun _ _ => abs_nonneg _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Test.move (h : Test r P X M) (g : Moves F) : Test r P (X.image (g • ·)) M := by
  cases h with
  | any => exact .any
  | one h =>
    apply Test.one
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    rw [h _ ha _ hb]
  | fix i h =>
    apply Test.fix
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    rw [act_coord,act_coord,h _ ha _ hb]
  | rest i h =>
    apply Test.rest
    intro x hx y hy j hj
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    rw [act_coord,act_coord,h _ ha _ hb j hj]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Test.nn (h : Test r P X M) (hr : 0 < r) (hp : 0 < P) : 0 ≤ M := by
  cases h <;> positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Caps.up (h : Caps a r P A) (hr : 0 < r) (hp : 0 < P) (ha : A ≤ C) : Caps a r P C :=
  fun _ _ ht => (h _ _ ht).trans (mul_le_mul_of_nonneg_left ha (ht.nn hr hp))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Caps.move (h : Caps a r P A) (g : Moves F) : Caps (pull g a) r P A := by
  intro X M ht
  have he := h _ _ (ht.move g)
  unfold blockMass at he
  rw [sum_image (show Function.Injective (fun x : Space F => g • x) from (MulAction.toPerm g).injective).injOn] at he
  exact he

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Caps.total (h : Caps a r P A) : mass a ≤ r*A := h univ r .any

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Caps.bound (h : Caps a r P A) (x : Space F) : |a x| ≤ A := by
  simpa [blockMass] using h {x} 1 (.one (by simp))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Caps.slice (h : Caps a r P A) (i : ι) : SliceBound a i (ringChar (F i)*A) := by
  intro x
  let e := fun y : F i => x+Pi.single i y
  have hi : Function.Injective e := (add_right_injective x).comp (Pi.single_injective i)
  have he := h (univ.image e) _ (.rest i (by
    intro a ha b hb j hj
    obtain ⟨u,_,rfl⟩ := mem_image.mp ha
    obtain ⟨v,_,rfl⟩ := mem_image.mp hb
    simp [e,Pi.single_eq_of_ne hj.symm]))
  unfold blockMass at he
  rw [sum_image hi.injOn] at he
  exact he

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma mass_sq (a : Space F → ℝ) (h : ∀ x, |a x| ≤ M) : sqMass a ≤ mass a * M := by
  unfold mass
  rw [sum_mul]
  refine sum_le_sum fun x _ => ?_
  rw [← sq_abs,sq]
  exact mul_le_mul_of_nonneg_left (h _) (abs_nonneg _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Caps.energy (h : Caps a r P A) (ha : 0 ≤ A) : sqMass a ≤ r*A^2 := by
  rw [sq,← mul_assoc]
  exact (mass_sq _ h.bound).trans (mul_le_mul_of_nonneg_right h.total ha)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Caps.thin (h : Caps a r P A) (hr : 0 < r) (ht : 10 ≤ T)
    (hd : (Fintype.card ι:ℝ) ≤ T) (hp : T^9 ≤ P) (ha : A ≤ T) :
    Thin a r T := by
  have ht' : 0 < T := by linarith
  have hh := h.up hr (lt_of_lt_of_le (by positivity) hp) ha
  refine ⟨ht,hd,hr,hh.total,hh.bound,fun i c => ?_⟩
  refine le_trans (hh _ _ (.fix i (fun _ hx _ hy =>
    (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm))) ?_
  calc
    _ ≤ r/T^9*T := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hr.le
      (by positivity) hp) ht'.le
    _ = _ := by field_simp

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {B H S : Finset (Moves F)} {g h z : Moves F} {s t x y : Space F}
    {i j : ι} {r T L K M : ℝ} {m n k : ℕ}

variable {D : Finset (Space F)} {a b f : Space F → ℝ} {W Z : ℝ}

variable {I J : Finset ι} {V : ∀ i, Finset (F i)} {c : Space F} {X Y : Finset (Space F)}

variable {P A C : ℝ} {D₀ : Finset (F i)} {R : Finset (Finset (F i))}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def mean (i : ι) (V : Finset (F i)) (f : Space F → ℝ) (x : Space F) :=
  (∑ t ∈ V, f (x+Pi.single i t)) / V.card

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def cut (i : ι) (R : Finset (Finset (F i))) (a : Space F → ℝ) (x : Space F) :=
  a x - ∑ U ∈ R, mean i U a x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Ray.pos (h : Ray D₀) : 0 < (D₀.card:ℝ) :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨0,h.zero⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma mean_abs (i : ι) (D₀ : Finset (F i)) (f : Space F → ℝ) (x : Space F) :
    |mean i D₀ f x| ≤ mean i D₀ (fun x => |f x|) x := by
  simp only [mean,abs_div,Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Caps.average (h : Caps a r P A) (h₀ : Ray D₀) : Caps (mean i D₀ a) r P A := by
  intro X M ht
  unfold blockMass
  refine (sum_le_sum (fun x _ => mean_abs _ _ _ x)).trans ?_
  unfold Symmetry.mean
  rw [← sum_div,sum_comm,div_le_iff₀ h₀.pos,mul_comm (M*A),← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun t _ => ?_
  have hh := (h.move (trans (Pi.single i t))) _ _ ht
  simpa only [blockMass,pull,trans_act] using hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Caps.cut (h : Caps a r P A) (hR : ∀ U ∈ R, Ray U) :
    Caps (cut i R a) r P (A*(1+R.card)) := by
  intro X M ht
  have h₁ (x : Space F) :
      |Symmetry.cut i R a x| ≤ |a x| + ∑ U ∈ R, |mean i U a x| :=
    (abs_sub _ _).trans (add_le_add le_rfl (abs_sum_le_sum_abs _ _))
  unfold blockMass
  refine (sum_le_sum fun x _ => h₁ x).trans ?_
  rw [sum_add_distrib,sum_comm (s:=X) (t:=R)]
  have he : (∑ U ∈ R, ∑ x ∈ X, |mean i U a x|) ≤ R.card * (M*A) := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun U hU => h.average (hR _ hU) _ _ ht
  exact (add_le_add (h _ _ ht) he).trans (by apply le_of_eq; ring)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma mean_comm (U : Finset (F i)) (W : Finset (F j)) (a : Space F → ℝ) :
    mean i U (mean j W a) = mean j W (mean i U a) := by
  ext x
  simp only [mean,← sum_div]
  rw [div_right_comm,sum_comm]
  simp only [add_right_comm]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma mean_cut (U : Finset (F i)) (Q : Finset (Finset (F j))) (a : Space F → ℝ) :
    mean i U (cut j Q a) = cut j Q (mean i U a) := by
  ext x
  unfold cut
  simp_rw [← mean_comm U]
  simp only [mean,sum_sub_distrib,sub_div]
  rw [sum_comm (s:=U) (t:=Q),sum_div Q]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma mean_invariant (hv : Ray D₀) {v : F i} (h : v ∈ D₀) (a : Space F → ℝ) (x : Space F) :
    mean i D₀ a (x+Pi.single i v) = mean i D₀ a x := by
  have hh : D₀.image (fun z => v+z) = D₀ := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr ?_)
      (by rw [card_image_of_injOn (add_right_injective _).injOn])
    intro z hz
    simpa using hv.sub h (hv.sub hv.zero hz)
  unfold mean
  congr 1
  conv_rhs => rw [← hh, sum_image (add_right_injective v).injOn]
  simp only [Pi.single_add,add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma mean_mean (hv : Ray D₀) (a : Space F → ℝ) :
    mean i D₀ (mean i D₀ a) = mean i D₀ a := by
  ext x
  rw [mean,sum_congr rfl (fun _ h => mean_invariant hv h a x),sum_const,nsmul_eq_mul,
    mul_div_cancel_left₀ _ hv.pos.ne']

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma center_iff (hv : Ray D₀) : Center a i D₀ ↔ mean i D₀ a = 0 := by
  simp only [Center,funext_iff,mean,Pi.zero_apply,div_eq_zero_iff,hv.pos.ne',or_false]

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {B H S : Finset (Moves F)} {g h z : Moves F} {s t x y : Space F}
    {i j : ι} {r T L K M : ℝ} {m n k : ℕ}

variable {D : Finset (Space F)} {a b f : Space F → ℝ} {W Z : ℝ}

variable {I J : Finset ι} {V : ∀ i, Finset (F i)} {c : Space F} {X Y : Finset (Space F)}

variable {P A C : ℝ} {D₀ : Finset (F i)} {R : Finset (Finset (F i))}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def dot (a b : Space F → ℝ) := ∑ x, a x*b x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma dot_self (a : Space F → ℝ) : dot a a = sqMass a := by simp [dot,sqMass,sq]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma dot_symm (a b : Space F → ℝ) : dot a b = dot b a :=
  sum_congr rfl fun _ _ => mul_comm _ _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma mean_adjoint (hv : Ray D₀) (a b : Space F → ℝ) :
    dot (mean i D₀ a) b = dot a (mean i D₀ b) := by
  have hn : D₀.image Neg.neg = D₀ := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr ?_)
      (by rw [card_image_of_injOn neg_injective.injOn])
    exact fun x hx => by simpa using hv.sub hv.zero hx
  unfold dot mean
  simp only [div_mul_eq_mul_div,mul_div_assoc',sum_mul,mul_sum,← sum_div]
  rw [sum_comm,sum_comm (s:=(univ : Finset (Space F))) (t:=D₀)]
  congr 1
  conv_rhs => rw [← hn,sum_image neg_injective.injOn]
  refine sum_congr rfl fun t _ => ?_
  apply Fintype.sum_equiv (Equiv.addRight (Pi.single i t))
  intro x
  simp [Pi.single_neg]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma mean_project (hv : Ray D₀) (a : Space F → ℝ) :
    dot a (mean i D₀ a) = sqMass (mean i D₀ a) := by
  rw [← dot_self,mean_adjoint hv,mean_mean hv]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma remove_square (a b : Space F → ℝ) :
    sqMass (fun x => a x-b x) = sqMass a - 2 * dot a b + sqMass b := by
  unfold sqMass dot
  rw [mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma energy_drop (hv : Ray D₀) (a : Space F → ℝ) :
    sqMass (cut i {D₀} a) = sqMass a - sqMass (mean i D₀ a) := by
  have he : cut i {D₀} a = fun x => a x - mean i D₀ a x := by ext; simp [cut]
  rw [he,remove_square,mean_project hv]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma mean_drop (hv : Ray D₀) (a : Space F → ℝ) : sqMass (mean i D₀ a) ≤ sqMass a := by
  linarith [sqMass_nn (cut i {D₀} a),energy_drop hv a]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma drop_le (hv : Ray D₀) (a : Space F → ℝ) : sqMass (cut i {D₀} a) ≤ sqMass a := by
  rw [energy_drop hv]
  exact sub_le_self _ (sqMass_nn _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma drop_center (hv : Ray D₀) (a : Space F → ℝ) : Center (cut i {D₀} a) i D₀ := by
  rw [center_iff hv,mean_cut]
  ext x
  simp [cut,mean_mean hv]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Center.cut_further {Q : Finset (Finset (F j))} (hv : Ray D₀)
    (h : Center a i D₀) : Center (cut j Q a) i D₀ := by
  rw [center_iff hv,mean_cut,(center_iff hv).mp h]
  ext
  simp [cut,mean]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma sqMass_move (g : Moves F) (f : Space F → ℝ) : sqMass (pull g f) = sqMass f :=
  perm_sum g (fun x => f x ^ 2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma dot_bound (a b : Space F → ℝ) (h : ∀ x, |b x| ≤ M) : dot a b ≤ mass a * M := by
  unfold mass
  rw [sum_mul]
  refine sum_le_sum fun x _ => (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h _) (abs_nonneg _)

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {B H S : Finset (Moves F)} {g h z : Moves F} {s t x y : Space F}
    {i j : ι} {r T L K M : ℝ} {m n k : ℕ}

variable {D : Finset (Space F)} {a b f : Space F → ℝ} {W Z : ℝ}

variable {I J : Finset ι} {V : ∀ i, Finset (F i)} {c : Space F} {X Y : Finset (Space F)}

variable {P A C : ℝ} {D₀ : Finset (F i)} {R : Finset (Finset (F i))}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma tilt_diff (g : Moves F) (x : Space F) (i : ι) (t : F i) :
    g • (x+Pi.single i t) = g • x + Pi.single i ((g i).slope*t) := by
  ext j
  by_cases hj : j = i
  · subst j
    rw [act_coord,Pi.add_apply,Pi.single_eq_same,Pi.add_apply,act_coord,Pi.single_eq_same,
      Aff1.smul_def,Aff1.smul_def]
    ring
  · rw [act_coord,Pi.add_apply,Pi.single_eq_of_ne hj,Pi.add_apply,Pi.single_eq_of_ne hj,
      act_coord,add_zero,add_zero]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Ray.tilt (hv : Ray D₀) (g : Moves F) :
    Ray (D₀.image fun t => (g i).slope*t) := by
  obtain ⟨v,hv,rfl⟩ := hv
  refine ⟨_,mul_ne_zero (g i).slope_ne hv,?_⟩
  unfold line
  rw [image_image]
  exact image_congr (fun _ _ => by simp [mul_left_comm])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma mean_tilt (D₀ : Finset (F i)) (g : Moves F) (a : Space F → ℝ) :
    mean i D₀ (pull g a) =
      pull g (mean i (D₀.image fun t => (g i).slope*t) a) := by
  have hh := (mul_right_injective₀ (g i).slope_ne).injOn (s:=↑D₀)
  ext x
  simp only [pull,mean,card_image_of_injOn hh,sum_image hh,tilt_diff]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def SmallMean (f : Space F → ℝ) (i : ι) (D₀ : Finset (F i)) (r Z : ℝ) : Prop :=
  sqMass (mean i D₀ f) ≤ r/Z^8

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Quiet (f : Space F → ℝ) (r Z : ℝ) : Prop :=
  ∀ i U, Ray U → SmallMean f i U r Z

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Quiet.pullback (h : Quiet a r Z) (g : Moves F) : Quiet (pull g a) r Z := by
  intro i U hU
  unfold SmallMean
  rw [mean_tilt,sqMass_move]
  exact h _ _ (hU.tilt g)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma SmallMean.further {U : Finset (F j)} (h : SmallMean a i D₀ r Z) (hu : Ray U) :
    SmallMean (cut j {U} a) i D₀ r Z := by
  unfold SmallMean
  rw [mean_cut]
  exact (drop_le hu _).trans h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma loss_corr (ha : sqMass a ≤ r*Z) (hb : sqMass b ≤ r/Z^8)
    (hr : 0 < r) (hz : 10 ≤ Z) (g : Moves F) : corr b a g ≤ r/Z^3 := by
  have hz' : 0 < Z := by linarith
  have hh : corr b a g ^ 2 ≤ (r/Z^3)^2 := by
    refine (corr_cs _ _ _).trans ((mul_le_mul hb ha (sqMass_nn _) (by positivity)).trans ?_)
    calc
      _ ≤ r/Z^8 * (r*Z^2) := by gcongr; nlinarith
      _ = _ := by field_simp
  nlinarith [show 0 < r/Z^3 by positivity]

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {B H S : Finset (Moves F)} {g h z : Moves F} {s t x y : Space F}
    {i j : ι} {r T L K M : ℝ} {m n k : ℕ}

variable {D : Finset (Space F)} {a b f : Space F → ℝ} {W Z : ℝ}

variable {I J : Finset ι} {V : ∀ i, Finset (F i)} {c : Space F} {X Y : Finset (Space F)}

variable {P A C : ℝ} {D₀ : Finset (F i)} {R : Finset (Finset (F i))}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem center_all (I : Finset ι) (hv : ∀ i ∈ I, Ray (V i))
    (hc : Caps f r P A) (hr : 0 < r) (hz : 10 ≤ Z)
    (he : sqMass f ≤ r*Z) (hq : ∀ i ∈ I, SmallMean f i (V i) r Z) :
    ∃ a : Space F → ℝ, Caps a r P (A*2^I.card) ∧ sqMass a ≤ r*Z ∧
      (∀ i ∈ I, Center a i (V i)) ∧
      (∀ b : Space F → ℝ, sqMass b ≤ r*Z → ∀ g : Moves F,
        corr f b g ≤ corr a b g + I.card*(r/Z^3)) ∧
      (∀ j U, Ray U → SmallMean f j U r Z → SmallMean a j U r Z) := by
  induction I using Finset.induction_on with
  | empty =>
    exact ⟨f,by simpa using hc,he,by simp,by simp,fun _ _ _ => id⟩
  | @insert i I hi ih =>
    obtain ⟨hv',hv⟩ := (forall_mem_insert _ _ _).mp hv
    obtain ⟨hq',hq⟩ := (forall_mem_insert _ _ _).mp hq
    obtain ⟨a,ha,he',h₁,h₂,h₃⟩ := ih hv hq
    let d := cut i {V i} a
    refine ⟨d,?_,(drop_le hv' _).trans he',?_,?_,
      fun j U hu h => (h₃ j U hu h).further hv'⟩
    · have hh := ha.cut (R:={V i}) (by simpa using hv')
      rw [card_insert_of_notMem hi,pow_succ,← mul_assoc]
      simpa only [card_singleton,Nat.cast_one,one_add_one_eq_two] using hh
    · exact (forall_mem_insert _ _ _).mpr ⟨drop_center hv' _,fun j hj =>
        Center.cut_further (hv _ hj) (h₁ _ hj)⟩
    · intro b hb g
      have hh := loss_corr hb (h₃ i (V i) hv' hq') hr hz g
      have hd : corr d b g = corr a b g - corr (mean i (V i) a) b g := by
        simp only [d,corr,cut,sum_singleton,sub_mul,sum_sub_distrib]
      rw [hd,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
      linarith [h₂ b hb g]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma corr_pull (f : Space F → ℝ) (z g : Moves F) :
    corr (pull z f) f (z⁻¹*g) = corr f f g := by
  simp only [corr,pull,← mul_smul,mul_inv_cancel_left]

structure Prepared (f : Space F → ℝ) (r P A Z : ℝ) : Prop where
  pos : 0 < r
  floor : 10 ≤ Z
  dim : (Fintype.card ι:ℝ) ≤ Z
  cap : Caps f r P A
  energy : sqMass f ≤ r*Z

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Prepared.guard (u : Prepared f r P A Z)
    (w : Control H B z K T n) (d : Bands H I V c T n) (hb : B ⊆ rich (Moves F) f r Z)
    (hq : I.Nonempty → Quiet f r Z)
    (ha : 0 ≤ A) (hA : A*2^Fintype.card ι ≤ T) (ht : Z^2 ≤ T) (hp : T^9 ≤ P) :
    ∃ a b, Guard H B z K T n I V c a b r := by
  have hv (i) (hi : i ∈ I) := (d.on i hi).line
  obtain ⟨a,ca,ea,ha',ma,_⟩ := center_all I hv u.cap u.pos u.floor u.energy
    (fun i hi => hq ⟨i,hi⟩ _ _ (hv _ hi))
  have he : sqMass (pull z f) ≤ r*Z := by rw [sqMass_move]; exact u.energy
  obtain ⟨b,cb,eb,hb',mb,_⟩ := center_all I hv (u.cap.move z) u.pos u.floor he
    (fun i hi => (hq ⟨i,hi⟩).pullback z _ _ (hv _ hi))
  have ht' : Z ≤ T := by nlinarith [u.floor]
  have hd := u.dim.trans ht'
  have h₁ : A*2^I.card ≤ T := le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (card_le_univ I)) ha) hA
  have hr := u.pos
  have h₂ := mul_le_mul_of_nonneg_left ht' hr.le
  refine ⟨a,b,w,d,ca.thin hr w.scale hd hp h₁,cb.thin hr w.scale hd hp h₁,
    ha',hb',ea.trans h₂,eb.trans h₂,?_⟩
  intro g hg
  have h₃ := mb f u.energy (z⁻¹*g)
  rw [corr_pull] at h₃
  have h₄ := ma b eb (z⁻¹*g)⁻¹
  rw [corr_inv,corr_inv] at h₄
  have h₅ := mem_rich.mp (hb hg)
  have hz := u.floor
  have hz' : 0 < Z := by linarith
  have hi : (I.card:ℝ) ≤ Z := (Nat.cast_le.mpr (card_le_univ _)).trans u.dim
  have h₆ : r/T + 2*(I.card*(r/Z^3)) ≤ r/Z := by
    calc
      _ ≤ r/Z^2 + 2*(Z*(r/Z^3)) := by gcongr
      _ ≤ _ := by field_simp; linarith
  linarith only [h₃,h₄,h₅,h₆]

end Erdos89.Symmetry

end
end


/- CountQuiet -/
section
noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

variable {G X : Type*} [Group G] [DecidableEq G] [Fintype X] [MulAction G X]
    {A B S H : Finset G} {g h : G} {f a b : X → ℝ} {r K L M Z : ℝ} {n : ℕ}

variable [Fintype G]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Cluster.include_subgroup (U : Subgroup G) {H B : Finset U} {x : U}
    (c : Cluster H B x K) :
    Cluster (H.image U.subtype) (B.image U.subtype) x.val K := by
  refine ⟨mem_image.mpr ⟨_,c.unit,rfl⟩,?_,?_,?_⟩
  · intro g hg
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hg
    exact mem_image.mpr ⟨_,c.symm _ hu,rfl⟩
  · intro g hg
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hg
    exact mem_image.mpr ⟨_,c.sub _ hu,rfl⟩
  · intro n
    rw [← image_pow,card_image_of_injOn U.subtype_injective.injOn,
      card_image_of_injOn U.subtype_injective.injOn]
    exact c.size n

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem sub_corr_group (U : Subgroup G) (hU : ∀ g ∈ S, g ∈ U)
    (hr : 0 < r) (hk : 10 ≤ K) (hf : sqMass f ≤ r*K) (hb : sqMass b ≤ r*K)
    (hs : ∀ g ∈ S, r/K ≤ corr b f g) (hs' : r ≤ (S.card:ℝ)) (hz : Z ≤ L)
    (hu : ((rich G f r Z).card:ℝ) ≤ r^2 * L^10) (n : ℕ)
    (hK : K^(6^(n+1)) ≤ Z) (hm : r*L^11 < L^n) :
    ∃ B ⊆ rich G f r Z, (S.card:ℝ)/L^69 ≤ B.card ∧
      ∃ H x, Cluster H B x (L^96) ∧ ∀ g ∈ H, g ∈ U := by
  let D := (univ : Finset U).filter (fun u => u.val ∈ S)
  have hd : D.card = S.card := by
    refine card_bij (fun u _ => u.val) (fun _ h => (mem_filter.mp h).2)
      (fun _ _ _ _ h => Subtype.ext h) ?_
    intro g hg
    exact ⟨⟨g,hU _ hg⟩,mem_filter.mpr ⟨mem_univ _,hg⟩,rfl⟩
  have he : ∀ g ∈ D, r/K ≤ corr b f g := fun _ h => hs _ (mem_filter.mp h).2
  have hu' : ((rich U f r Z).card:ℝ) ≤ r^2*L^10 := by
    refine le_trans (Nat.cast_le.mpr (card_le_card_of_injOn U.subtype ?_
      U.subtype_injective.injOn)) hu
    exact fun _ h => mem_rich.mpr ((mem_rich (G:=U)).mp h)
  obtain ⟨B,hB,hb,H,x,c⟩ := corr_group hr hk hf hb he (by rwa [hd]) hz hu' n hK hm
  refine ⟨B.image U.subtype,?_,?_,H.image U.subtype,x.val,c.include_subgroup U,?_⟩
  · intro g hg
    obtain ⟨u,hh,rfl⟩ := mem_image.mp hg
    exact mem_rich.mpr ((mem_rich (G:=U)).mp (hB hh))
  · rwa [card_image_of_injOn U.subtype_injective.injOn,← hd]
  · intro g hg
    obtain ⟨u,_,rfl⟩ := mem_image.mp hg
    exact u.property

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {B H S : Finset (Moves F)} {g h z : Moves F} {s t x y : Space F}
    {i j : ι} {r T L K M : ℝ} {m n k : ℕ}

variable {D : Finset (Space F)} {a b f : Space F → ℝ} {W Z : ℝ}

variable {I J : Finset ι} {V : ∀ i, Finset (F i)} {c : Space F} {X Y : Finset (Space F)}

variable {P A C : ℝ} {D₀ : Finset (F i)} {R : Finset (Finset (F i))}

variable {l : ℕ}

structure Costs (m n l : ℕ) (P T L Z K A r : ℝ) : Prop where
  base : 10 ≤ K
  dim : (m:ℝ) ≤ Z
  pos : 0 < r
  nonneg : 0 ≤ A
  iter : K^(6^(l+1)) ≤ Z
  small : Z ≤ L
  middle : A ≤ L
  main : L^2 ≤ T
  lift : A*2^m ≤ T
  thin : T^9 ≤ P
  step : r*L^11 < L^l
  budget : (L^96)^(total n m+1) ≤ T
  limit : r^2 * L^10 ≤ T^n

variable (u : Costs (Fintype.card ι) n l P T L Z K A r)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Costs.kz (u : Costs m n l P T L Z K A r) : K ≤ Z :=
  le_trans (le_self_pow₀ (by linarith [u.base]) (by positivity)) u.iter
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Costs.z_floor (u : Costs m n l P T L Z K A r) : 10 ≤ Z := u.base.trans u.kz
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Costs.big (u : Costs m n l P T L Z K A r) : 10 ≤ L := u.z_floor.trans u.small
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Costs.lt (u : Costs m n l P T L Z K A r) : L ≤ T :=
  le_trans (le_self_pow₀ (by linarith [u.big]) (by decide)) u.main
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Costs.zt (u : Costs m n l P T L Z K A r) : Z^2 ≤ T :=
  (pow_le_pow_left₀ (by linarith [u.z_floor]) u.small _).trans u.main
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Costs.top (u : Costs m n l P T L Z K A r) : 10 ≤ T := u.big.trans u.lt

include u

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Costs.extract (U : Subgroup (Moves F)) (hU : ∀ g ∈ S, g ∈ U)
    (hc : Caps f r P A) (hf : sqMass f ≤ r*K) (hb : sqMass b ≤ r*K)
    (hS : ∀ g ∈ S, r/K ≤ corr b f g) (hS' : r ≤ (S.card:ℝ)) :
    ∃ B H z, (S.card:ℝ)/L^69 ≤ B.card ∧ B ⊆ rich (Moves F) f r Z ∧
      Strong H B z (L^96) T n f r ∧ ∀ g ∈ H, g ∈ U := by
  have hl : 1 ≤ L := by linarith [u.big]
  have hl' : 0 < L := by linarith
  have hr := u.pos
  have ht : L^9 ≤ P := (pow_le_pow_left₀ hl'.le u.lt _).trans u.thin
  have hh := hc.thin hr u.big (u.dim.trans u.small) ht u.middle
  have hz : 0 < Z := by linarith [u.z_floor]
  have hu := hh.rich_upper u.small hz
  obtain ⟨B,hB,hs,H,z,c,hH⟩ := sub_corr_group U hU hr u.base hf hb hS hS'
    u.small hu l u.iter u.step
  have he : (B.card:ℝ) ≤ T^n := (Nat.cast_le.mpr (card_le_card hB)).trans (hu.trans u.limit)
  have hp : 0 < (B.card:ℝ) := lt_of_lt_of_le (div_pos (hr.trans_le hS') (by positivity)) hs
  refine ⟨B,H,z,hs,hB,⟨⟨c,u.top,he,?_⟩,?_,hr,hp,?_⟩,hH⟩
  · intro k hk
    exact (c.size k).trans (mul_le_mul_of_nonneg_left
      ((pow_le_pow_right₀ (one_le_pow₀ hl) (Nat.add_le_add_right hk _)).trans u.budget) hp.le)
  · exact fun _ hg => mem_rich.mpr ((div_le_div_of_nonneg_left hr.le hz
      (u.small.trans u.lt)).trans (mem_rich.mp (hB hg)))
  · exact hh.total.trans (mul_le_mul_of_nonneg_left u.lt hr.le)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Costs.count (U : Subgroup (Moves F)) (hU : ∀ g ∈ S, g ∈ U)
    (hc : Caps f r P A) (hf : sqMass f ≤ r*K) (hb : sqMass b ≤ r*K)
    (hS : ∀ g ∈ S, r/K ≤ corr b f g)
    (hd : ∀ H B z, Strong H B z (L^96) T n f r → (∀ g ∈ H, g ∈ U) →
      ∃ I V c, Bands H I V c T n ∧ (I.Nonempty → Quiet f r Z)) :
    (S.card:ℝ) ≤ r*T^(82+2*Fintype.card ι) := by
  have hl : 0 < L := by linarith [u.big]
  have ht : 1 ≤ T := by linarith [u.top]
  have hr := u.pos
  by_cases hS' : r ≤ (S.card:ℝ)
  · obtain ⟨B,H,z,hs,hB,w,hH⟩ := u.extract U hU hc hf hb hS hS'
    obtain ⟨I,V,c,d,hq⟩ := hd H B z w hH
    have h : Prepared f r P A Z :=
      ⟨hr,u.z_floor,u.dim,hc,hf.trans (mul_le_mul_of_nonneg_left u.kz hr.le)⟩
    obtain ⟨a,b,v⟩ := h.guard w.toControl d hB hq u.nonneg u.lift u.zt u.thin
    have hh := (div_le_iff₀ (by positivity)).mp (hs.trans (v.bound w.many))
    apply hh.trans
    calc
      _ ≤ r*T^(13+2*Fintype.card ι) * T^69 := by gcongr; exact u.lt
      _ = _ := by rw [mul_assoc,← pow_add,show 13+2*Fintype.card ι+69 =
          82+2*Fintype.card ι by omega]
  · exact (le_of_not_ge hS').trans (le_mul_of_one_le_right hr.le (one_le_pow₀ ht))

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {B H S : Finset (Moves F)} {g h z : Moves F} {s t x y : Space F}
    {i j : ι} {r T L K M : ℝ} {m n k : ℕ}

variable {D : Finset (Space F)} {a b f : Space F → ℝ} {W Z : ℝ}

variable {I J : Finset ι} {V : ∀ i, Finset (F i)} {c : Space F} {X Y : Finset (Space F)}

variable {P A C : ℝ} {D₀ : Finset (F i)} {R : Finset (Finset (F i))}

variable {l : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Costs.quiet_count (u : Costs (Fintype.card ι) n l P T L Z K A r)
    (hc : Caps f r P A) (hf : sqMass f ≤ r*K) (hb : sqMass b ≤ r*K)
    (hS : ∀ g ∈ S, r/K ≤ corr b f g)
    (hp : ∀ i, T^4 < (ringChar (F i):ℝ))
    (hd : Function.Injective (fun i => ringChar (F i)))
    (hq : Quiet f r Z) : (S.card:ℝ) ≤ r*T^(82+2*Fintype.card ι) := by
  refine u.count ⊤ (fun _ _ => Subgroup.mem_top _) hc hf hb hS ?_
  intro H B z w _
  have ht : 0 < T := by linarith [u.top]
  have ha := u.middle.trans u.lt
  have h' := hc.up u.pos (lt_of_lt_of_le (by positivity) u.thin) ha
  have h (i) (hi : Active H T i) : ∃ V, Direction H n i V := by
    refine w.direction hi (w.toControl.distinct hd) (by positivity) (h'.slice i) ?_
    have hv := (hp i)
    have hv' : 0 < (ringChar (F i):ℝ) := lt_trans (by positivity) hv
    linarith only [mul_lt_mul_of_pos_right hv hv']
  obtain ⟨I,V,c,d⟩ := w.frame h
  exact ⟨I,V,c,d,fun _ => hq⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Costs.twin_count {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {f b : Space (Twin E) → ℝ} {S : Finset (Moves (Twin E))}
    (u : Costs 2 n l P T L Z K A r)
    (hc : Caps f r P A) (hf : sqMass f ≤ r*K) (hb : sqMass b ≤ r*K)
    (hS : ∀ g ∈ S, r/K ≤ corr b f g) (hU : ∀ g ∈ S, Reciprocal g)
    (hp : T^4 < (ringChar E:ℝ)) (hr : T^3 * (r*T) < (ringChar E:ℝ)^2)
    (hs : ∀ i, SliceBound f i T) : (S.card:ℝ) ≤ r*T^86 := by
  have u' : Costs (Fintype.card Bool) n l P T L Z K A r := by simpa
  change (S.card:ℝ) ≤ r*T^(82+2*Fintype.card Bool)
  refine u'.count (reciprocal E) hU hc hf hb hS ?_
  intro H B z w h
  have he := w.reciprocal_inactive h hr hp hs
  choose c hc using fun i => inactive_few (he i) w.scale
  exact ⟨∅,fun _ => {0},c,⟨w.scale,w.c.unit,by simp,fun i _ => ⟨rfl,hc i⟩⟩,by simp⟩

end Erdos89.Symmetry

end
end
