import Mathlib
import Conjectures.Erdos.P89.MaxProjection

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- ThinMatches -/
section
noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

variable {α β : Type*} [DecidableEq α] [DecidableEq β]
    {X : ℂ → α} {Y : ℂ → β} {x y : ℂ} {a : α} {b : β}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def pay (P : Finset ℂ) (C : ℝ) (m : ℝ) := C*L P.card*(P.card:ℝ)^2*m

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def work (o : Bool) (G : Finset Motion) (A E : Finset ℂ) :=
  ∑ g ∈ G, rep o A E g * rep o E E g

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def pile (E : Finset ℂ) (Y : ℂ → β) (m Z : ℝ) :=
  E.filter fun x => m/Z^10 ≤ (bin E Y (Y x)).card

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma pay_id (P : Finset ℂ) (C : ℝ) : pay P C P.card = Local.scale P C := by
  unfold pay Local.scale; ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma work_nn (o : Bool) (G : Finset Motion) (A E : Finset ℂ) : 0 ≤ work o G A E :=
  sum_nonneg fun _ _ => mul_nonneg (rep_nn ..) (rep_nn ..)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma pile_sum (E : Finset ℂ) (Y : ℂ → β) (m Z : ℝ) :
    ∑ b ∈ (E.image Y).filter (fun b => m/Z^10 ≤ (bin E Y b).card),
      ((bin E Y b).card:ℝ) = (pile E Y m Z).card := by
  unfold bin pile
  rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter]
  congr 2
  exact filter_congr fun x hx => by simp [bin,mem_image_of_mem Y hx]

namespace Board
variable (v : Board P U C Z w H o G)
include v

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma pay_nn (h : 0 ≤ M) : 0 ≤ pay P C M := by
  have := v.cp; have := v.lpos
  unfold pay; positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma pay_mono {m : ℝ} (h : M ≤ m) : pay P C M ≤ pay P C m := by
  have := v.cp; have := v.lpos
  unfold pay; gcongr

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma work_bound {a b : ℝ}
    (ha : ∑ g ∈ G, rep o A E g^2 ≤ a) (hb : ∑ g ∈ G, rep o E E g^2 ≤ b)
    (hm : a*b ≤ (256*pay P C A.card/Z^2)^2) :
    work o G A E ≤ 256*pay P C A.card/Z^2 := by
  have := v.pay_nn (Nat.cast_nonneg A.card)
  exact le_of_sq_le_sq ((weight_cs ha hb).trans hm) (by positivity)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma pile_bound (he : E ⊆ U)
    (hb : ∀ b, ((bin E Y b).card:ℝ) ≤ A.card)
    (hp : ((pile E Y A.card Z).card:ℝ) ≤ P.card/Z^4) :
    ∑ b ∈ E.image Y, (bin E Y b).card * √((A.card:ℝ)*(bin E Y b).card) ≤
      P.card * (2*(A.card:ℝ)/Z^4) := by
  have hz := v.zp
  let p := fun b => (A.card:ℝ)/Z^10 ≤ (bin E Y b).card
  let u := fun b => ((bin E Y b).card:ℝ)
  have hh : ∑ b ∈ (E.image Y).filter p, u b ≤ P.card/Z^4 := (pile_sum ..).le.trans hp
  have hl : ∑ b ∈ (E.image Y).filter (fun b => ¬p b), u b ≤ P.card :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)).trans
      ((bin_sum ..).le.trans (v.size he))
  rw [← sum_filter_add_sum_filter_not (E.image Y) p]
  calc
    _ ≤ (∑ b ∈ (E.image Y).filter p, u b)*(A.card:ℝ) +
        (∑ b ∈ (E.image Y).filter (fun b => ¬p b), u b)*(A.card/Z^5) := by
      rw [sum_mul,sum_mul]
      refine add_le_add (sum_le_sum fun b _ => ?_) (sum_le_sum fun b h => ?_)
      · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        rw [sqrt_le_iff,sq]
        exact ⟨Nat.cast_nonneg _,mul_le_mul_of_nonneg_left (hb _) (Nat.cast_nonneg _)⟩
      · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
        refine (mul_le_mul_of_nonneg_left (le_of_not_ge (mem_filter.mp h).2)
          (Nat.cast_nonneg A.card (α:=ℝ))).trans ?_
        exact le_of_eq (by field_simp)
    _ ≤ P.card/Z^4*A.card + P.card*(A.card/Z^4) := by
      refine add_le_add (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _))
        (mul_le_mul hl (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
          (pow_le_pow_right₀ v.z1 (by decide))) (by positivity) (Nat.cast_nonneg _))
    _ = _ := by ring

end Board
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

variable {α β : Type*} [DecidableEq α] [DecidableEq β]
    {X : ℂ → α} {Y : ℂ → β} {x y : ℂ} {a : α} {b : β}

namespace Board
variable (v : Board P U C Z w H o G)
include v

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma small_forced (ha : A ⊆ E) (he : E ⊆ U)
    (hb : ∀ b, ((bin E Y b).card:ℝ) ≤ A.card)
    (hp : ((pile E Y A.card Z).card:ℝ) ≤ P.card/Z^4)
    (hg : ∀ g ∈ G, Forced o A E g Y) :
    work o G A E ≤ 256*pay P C A.card/Z^2 := by
  have hz := v.zp; have hc := v.cp; have hl := v.lpos; have hn := v.np
  have hh := v.pile_bound he hb hp
  refine v.work_bound (v.one_target (ha.trans he) he hg (by positivity) hh) (v.rep_energy he) ?_
  unfold Local.scale pay
  calc
    _ = (128*(C*L P.card*(P.card:ℝ)^2*A.card)/Z^2)^2 := by field_simp; ring
    _ ≤ _ := by gcongr; norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma nonunit_full (he : E ⊆ U)
    (hx : ∀ a, ((bin E X a).card:ℝ) ≤ P.card/w^80)
    (hy : ∀ b, ((bin E Y b).card:ℝ) ≤ P.card/w^80)
    (hg : ∀ g ∈ G, FixedInput o E g X ∧ Forced o E E g Y) :
    ∑ g ∈ G, rep o E E g ^ 2 ≤ 64*Local.scale P C/w^80 := by
  have hw := v.wp
  exact (v.two_forced he hg (by positivity) hx hy).trans (le_of_eq (by unfold Local.scale; ring))

set_option maxRecDepth 8192 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma nonunit_pair (ha : A ⊆ E) (he : E ⊆ U) (hs : (P.card:ℝ) ≤ A.card*w^210)
    (hx : ∀ a, ((bin E X a).card:ℝ) ≤ P.card/w^80)
    (hy : ∀ b, ((bin E Y b).card:ℝ) ≤ P.card/w^80)
    (hg : ∀ g ∈ G, FixedInput o E g X ∧ Forced o E E g Y) :
    work o G A E ≤ 256*pay P C A.card/Z^2 := by
  have hz := v.zp; have hc := v.cp; have hl := v.lpos; have hn := v.np; have hw := v.wp
  have hh : ∀ g ∈ G, Forced o A E g Y := by
    intro g h
    obtain ⟨b,hb⟩ := (hg g h).2
    exact ⟨b,fun _ hx => hb _ (mem_filter.mpr ⟨ha (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)⟩
  have hq : √(A.card * ((P.card:ℝ)/w^80)) ≤ A.card*w^65 := by
    refine sqrt_le_iff.mpr ⟨mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hw.le _),?_⟩
    refine le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hs
      (by positivity : 0 ≤ w^80)) (Nat.cast_nonneg _)) ?_
    exact le_of_eq (by field_simp)
  refine v.work_bound (v.forced_simple (ha.trans he) he hh (by positivity) hy)
    (v.nonunit_full he hx hy hg) ?_
  calc
    _ ≤ (64*C*L P.card*A.card*P.card*(A.card*w^65)) *
        (64*Local.scale P C/w^80) := by have := v.scale_pos; gcongr
    _ = (64*pay P C A.card)^2/w^15 := by unfold Local.scale pay; field_simp
    _ ≤ (256*pay P C A.card)^2/(Z^2)^2 := by
      have := v.pay_nn (Nat.cast_nonneg A.card)
      have hf : (Z^2)^2 ≤ w^15 := by
        rw [← pow_mul]; exact (v.zpow (by decide)).trans (le_self_pow₀ v.w1 (by decide))
      exact div_le_div₀ (by positivity) (by gcongr; norm_num) (by positivity) hf
    _ = _ := (div_pow _ _ _).symm

end Board
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

variable {α β : Type*} [DecidableEq α] [DecidableEq β]
    {X : ℂ → α} {Y : ℂ → β} {x y : ℂ} {a : α} {b : β}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def tax (o : Bool) (A E : Finset ℂ) (X : ℂ → α) (Y : ℂ → β) (g : Motion) :=
  ∑ a ∈ A.image X, ∑ b ∈ E.image Y, due o (bin A X a) (bin E Y b) g

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma tax_nonneg (o : Bool) (A E : Finset ℂ) (X : ℂ → α) (Y : ℂ → β) (g : Motion) :
    0 ≤ tax o A E X Y g :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => due_nn ..

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma due_sum (o : Bool) (A E : Finset ℂ) (X : ℂ → α) (Y : ℂ → β) (g : Motion)
    (σ : α → β) :
    ∑ a ∈ A.image X, due o (bin A X a) (bin E Y (σ a)) g ≤ tax o A E X Y g := by
  refine sum_le_sum fun a _ => ?_
  by_cases h : σ a ∈ E.image Y
  · exact single_le_sum (f:=fun b => due o (bin A X a) (bin E Y b) g)
      (fun _ _ => due_nn ..) h
  · have hh : bin E Y (σ a) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
      exact h (mem_image.mpr ⟨x,(mem_bin.mp hx).1,(mem_bin.mp hx).2⟩)
    have he (D : Finset ℂ) : due o D ∅ g = 0 := by simp [due,charge]
    rw [hh,he]
    exact sum_nonneg fun _ _ => due_nn ..

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Board.tax_bound (v : Board P U C Z w H o G) (ha : A ⊆ U) (he : E ⊆ U)
    (X : ℂ → α) (Y : ℂ → β) :
    (∑ g ∈ G, tax o A E X Y g) ≤ 64*C*L P.card*(P.card:ℝ)^2 := by
  unfold tax
  rw [sum_comm]
  have hc := v.cp; have hl := v.lpos
  calc
    _ ≤ ∑ a ∈ A.image X, ∑ b ∈ E.image Y,
        64*C*L P.card*((bin A X a).card*(bin E Y b).card) := by
      refine sum_le_sum fun a _ => ?_
      rw [sum_comm]
      exact sum_le_sum fun b _ => v.due_total ((bin_sub _ _ _).trans ha) ((bin_sub _ _ _).trans he)
    _ = 64*C*L P.card*((A.card:ℝ)*E.card) := by
      simp_rw [← mul_sum,bin_sum]
      rw [← sum_mul,bin_sum]
    _ ≤ _ := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (v.size ha) (v.size he)
        (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Aligns (o : Bool) (A E : Finset ℂ) (X : ℂ → α) (Y : ℂ → β)
    (g : Motion) (σ : α → β) :=
  ∀ x ∈ hit o A E g, Y (send o g x) = σ (X x)

variable {σ : α → β}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Aligns.sum (h : Aligns o A E X Y g σ) :
    (∑ a ∈ A.image X, num o (bin A X a) (bin E Y (σ a)) g) = num o A E g := by
  have hh : (hit o A E g).image X ⊆ A.image X := image_mono _ (filter_subset _ _)
  have he (a) : hit o (bin A X a) (bin E Y (σ a)) g =
      (hit o A E g).filter fun x => X x = a := by
    ext x
    simp only [hit,mem_filter,mem_bin]
    exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2⟩,
      fun ⟨he,hx⟩ => ⟨⟨he.1,hx⟩,he.2,(h _ (mem_filter.mpr he)).trans (congrArg _ hx)⟩⟩
  simp only [num,he]
  exact freq_sum (fun _ h => hh (mem_image_of_mem _ h))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def area (A E : Finset ℂ) (X : ℂ → α) (Y : ℂ → β) (σ : α → β) :=
  ∑ a ∈ A.image X, √((bin A X a).card*(bin E Y (σ a)).card:ℝ)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Aligns.sqrt (h : Aligns o A E X Y g σ) :
    num o A E g ≤ 2*(A.image X).card + √(tax o A E X Y g * area A E X Y σ) := by
  let p := fun a => due o (bin A X a) (bin E Y (σ a)) g
  let q := fun a => √((bin A X a).card*(bin E Y (σ a)).card:ℝ)
  have hp (a) : 0 ≤ p a := due_nn ..
  have hq (a) : 0 ≤ q a := sqrt_nonneg _
  have hb (a) : num o (bin A X a) (bin E Y (σ a)) g ≤ 2 + √(p a)*√(q a) := by
    rw [← Real.sqrt_mul (hp a)]
    rw [show p a * q a = _ from (due_eq _ _ _ _).symm,sqrt_sq (rep_nn ..),add_comm]
    exact num_le_rep ..
  rw [← h.sum]
  refine (sum_le_sum (fun a _ => hb a)).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm _ (2:ℝ)]
  apply add_le_add le_rfl
  apply Real.le_sqrt_of_sq_le
  have hh := sum_mul_sq_le_sq_mul_sq (A.image X) (fun a => √(p a)) (fun a => √(q a))
  simp only [sq_sqrt (hp _),sq_sqrt (hq _)] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (due_sum o A E X Y g σ) (sum_nonneg fun _ _ => hq _))
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

variable {α β : Type*} [DecidableEq α] [DecidableEq β]
    {X : ℂ → α} {Y : ℂ → β} {x y : ℂ} {a : α} {b : β}

variable {σ : α → β}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def relation (E : Finset ℂ) (X : ℂ → α) (Y : ℂ → β) (σ : α → β) :=
  (E ×ˢ E).filter fun p => σ (X p.1) = Y p.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma area_sq (ha : A ⊆ E) (X : ℂ → α) (Y : ℂ → β) (σ : α → β) :
    area A E X Y σ ^ 2 ≤ (A.image X).card * ((relation E X Y σ).card:ℝ) := by
  apply le_trans sq_sum_le_card_mul_sum_sq
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have he (a : α) :
      bin A X a ×ˢ bin E Y (σ a) ⊆ (relation E X Y σ).filter (fun p => X p.1 = a) := by
    intro p hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    obtain ⟨hx,hx'⟩ := mem_bin.mp hx
    obtain ⟨hy,hy'⟩ := mem_bin.mp hy
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ha hx,hy⟩,by rw [hx',hy']⟩,hx'⟩
  have hh := sum_le_sum (s:=A.image X) (fun a _ => card_le_card (he a))
  rw [sum_card_fiberwise_eq_card_filter] at hh
  have ht := hh.trans (card_filter_le _ _)
  simp_rw [sq_sqrt (by positivity : 0 ≤ ((bin A X _).card:ℝ)*(bin E Y _).card)]
  simpa only [card_product,Nat.cast_sum,Nat.cast_mul] using (Nat.cast_le (α:=ℝ)).mpr ht

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Aligns.cost (h : Aligns o A E X Y g σ) (ha : A ⊆ E)
    (hn : 0 < N) (hz : 0 < Z) (hr : 0 < r)
    (hs : ((A.image X).card:ℝ) ≤ r*Z^10)
    (ht : ((relation E X Y σ).card:ℝ) ≤ N^2/(r*Z^200)) :
    num o A E g ^ 2 ≤ 4*(r*Z^10)*num o E E g + tax o A E X Y g*(N/Z^95) := by
  have hw : area A E X Y σ ≤ N/Z^95 := by
    apply le_of_sq_le_sq _ (by positivity)
    refine (area_sq ha X Y σ).trans ((mul_le_mul hs ht
      (Nat.cast_nonneg _) (by positivity)).trans ?_)
    exact le_of_eq (by field_simp)
  have hn' := num_nn o A E g
  have hn'' := num_mono (B:=E) ha Subset.rfl o g
  have hp := tax_nonneg o A E X Y g
  have hq : 0 ≤ area A E X Y σ := sum_nonneg fun _ _ => sqrt_nonneg _
  let x := tax o A E X Y g * area A E X Y σ
  have hh : 2*num o A E g * √x ≤ num o A E g ^ 2 + x := by
    have he : 0 ≤ x := mul_nonneg hp hq
    nlinarith [sq_sqrt he,sq_nonneg (num o A E g-√x)]
  unfold x at hh
  linarith only [mul_le_mul_of_nonneg_left h.sqrt hn',hh,mul_le_mul_of_nonneg_left hw hp,
    mul_le_mul hs hn'' hn' (by positivity)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma pile_card (hr : 0 < r) (hz : 0 < Z) (hn : 0 < N)
    (hm : (E.card:ℝ) ≤ N) (X : ℂ → α) :
    (((pile E X (N/r) Z).image X).card:ℝ) ≤ r*Z^10 := by
  have he : ((pile E X (N/r) Z).image X).card * (N/r/Z^10) ≤ (E.card:ℝ) := by
    rw [← nsmul_eq_mul,← sum_const]
    refine le_trans ?_ (bin_sum E X).le
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (image_mono X
      (filter_subset (fun x => N/r/Z^10 ≤ (bin E X (X x)).card) E))
      (fun _ _ _ => Nat.cast_nonneg _))
    refine sum_le_sum fun a ha => ?_
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp hx).2
  apply le_of_mul_le_mul_right _ (show 0 < N/r/Z^10 by positivity)
  exact (he.trans hm).trans (le_of_eq (by field_simp))
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

variable {α β : Type*} [DecidableEq α] [DecidableEq β]
    {X : ℂ → α} {Y : ℂ → β} {x y : ℂ} {a : α} {b : β}

namespace Board
variable (v : Board P U C Z w H o G)
include v

set_option maxRecDepth 8192 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma low_cost (ha : A ⊆ E) (he : E ⊆ U)
    (hr : 0 < r) (hH : r*Z^200 ≤ H)
    (hs : ((A.image X).card:ℝ) ≤ r*Z^10)
    (h : ∀ g ∈ G, ∃ σ, Aligns o A E X Y g σ ∧
      ((relation E X Y σ).card:ℝ) ≤ (P.card:ℝ)^2/(r*Z^200)) :
    ∑ g ∈ G, num o A E g^2 ≤ 576*Local.scale P C/Z^95 := by
  have hz := v.zp; have hc := v.cp; have hl := v.lpos; have hn := v.np
  have hh (g) (hg : g ∈ G) :
      num o A E g^2 ≤ 4*(r*Z^10)*num o U U g + tax o A E X Y g*(P.card/Z^95) := by
    obtain ⟨σ,hg₁,hg₂⟩ := h _ hg
    exact (hg₁.cost ha hn hz hr hs hg₂).trans (add_le_add
      (mul_le_mul_of_nonneg_left (num_mono he he _ _) (by positivity)) le_rfl)
  refine (sum_le_sum hh).trans ?_
  rw [sum_add_distrib,← mul_sum,← sum_mul]
  have ht := v.tax_bound (ha.trans he) he X Y
  have hs := v.scale_pos
  have hm := ((le_div_iff₀ v.hp).mpr v.singletons).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hH)
  calc
    _ ≤ 4*(r*Z^10)*(128*Local.scale P C/(r*Z^200)) +
        64*C*L P.card*(P.card:ℝ)^2*(P.card/Z^95) := add_le_add (mul_le_mul_of_nonneg_left hm (by positivity))
        (mul_le_mul_of_nonneg_right ht (by positivity))
    _ = 512*Local.scale P C/Z^190 + 64*Local.scale P C/Z^95 := by
      unfold Local.scale; field_simp; ring
    _ ≤ 512*Local.scale P C/Z^95 + 64*Local.scale P C/Z^95 := by
      exact add_le_add (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ v.z1 (by decide))) le_rfl
    _ = _ := by ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma heavy_cs (ha : A ⊆ E) (he : E ⊆ U) (hp : (P.card:ℝ)/Z^4 ≤ A.card)
    (h : ∑ g ∈ G, rep o A E g ^ 2 ≤ 512*Local.scale P C/Z^12) :
    work o G A E ≤ 256*pay P C A.card/Z^2 := by
  have hs := v.scale_pos; have hz := v.zp
  have hl := v.lpos; have hc := v.cp
  have hh : pay P C P.card/Z^4 ≤ pay P C A.card := by
    unfold pay; rw [mul_div_assoc]; gcongr
  rw [pay_id] at hh
  refine v.work_bound h (v.rep_energy he) ?_
  calc
    _ ≤ (256*(Local.scale P C/Z^4)/Z^2)^2 := by
      field_simp <;> norm_num
    _ ≤ _ := by gcongr

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma low_work (ha : A ⊆ E) (he : E ⊆ U)
    (hr : 0 < r) (hH : r*Z^200 ≤ H)
    (hp : (P.card:ℝ)/Z^4 ≤ A.card)
    (hs : ((A.image X).card:ℝ) ≤ r*Z^10)
    (h : ∀ g ∈ G, ∃ σ, Aligns o A E X Y g σ ∧
      ((relation E X Y σ).card:ℝ) ≤ (P.card:ℝ)^2/(r*Z^200)) :
    work o G A E ≤ 256*pay P C A.card/Z^2 := by
  have hz := v.zp; have hs' := v.scale_pos
  refine v.heavy_cs ha he hp ((sum_le_sum (fun _ _ => pow_le_pow_left₀
    (rep_nn ..) (rep_le ..) 2)).trans ((v.low_cost ha he hr hH hs h).trans ?_))
  rw [div_le_div_iff₀ (by positivity : 0 < Z ^ 95) (by positivity : 0 < Z ^ 12)]
  have hq : 576 * Z^12 ≤ 512 * Z^95 := by
    calc
      _ ≤ 512 * Z * Z^12 := by gcongr; linarith [v.base]
      _ = 512 * Z^13 := by ring
      _ ≤ _ := by gcongr; exact v.z1; norm_num
  linarith [mul_le_mul_of_nonneg_right hq hs'.le]

end Board
end Erdos89.Classes

end
end


/- PileTest -/
section
noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

variable {α β : Type*} [DecidableEq α] [DecidableEq β]
    {X : ℂ → α} {Y : ℂ → β} {x y : ℂ} {a : α} {b : β}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma rep_mono (ha : A ⊆ D) (hb : B ⊆ E) (o : Bool) (g : Motion) :
    rep o A B g ≤ rep o D E g := by
  have h := num_mono ha hb o g
  by_cases hm : 2 ≤ num o A B g
  · simpa [rep,hm,hm.trans h] using h
  · simpa [rep,hm] using rep_nn o D E g

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Light (P U E A : Finset ℂ) (Z w H : ℝ) :=
  ∀ {C o G}, Board P U C Z w H o G →
    ∑ g ∈ G, num o A E g * num o E E g ≤ pay P C A.card/Z

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Movable (o : Bool) (U : Finset ℂ) (g : Motion) :=
  ‖g.u‖ = 1 ∧ 2 ≤ num o U U g

namespace Board
variable (v : Board P U C Z w H o G)
include v

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma movable (hg : g ∈ G) : Movable o U g :=
  ⟨v.unit _ hg,v.band_ok.1.trans (v.start.trans (v.lo _ hg))⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma heavy_bad (ha : A ⊆ E) (he : E ⊆ U) (hp : (P.card:ℝ)/Z^4 ≤ A.card)
    (hx : ∀ a, ((bin E X a).card:ℝ) ≤ P.card/w^80)
    (hy : ∀ b, ((bin E Y b).card:ℝ) ≤ P.card/w^80)
    (hg : ∀ g ∈ G, FixedInput o E g X ∧ Forced o E E g Y) :
    work o G A E ≤ 256*pay P C A.card/Z^2 := by
  have hs := v.scale_pos; have hz := v.zp
  refine v.heavy_cs ha he hp ((sum_le_sum (fun g _ => pow_le_pow_left₀
    (rep_nn ..) (rep_mono ha (Subset.refl E) o g) 2)).trans
    ((v.nonunit_full he hx hy hg).trans ?_))
  exact div_le_div₀ (by positivity) (by gcongr; norm_num) (by positivity)
    ((v.zpow (by decide)).trans (le_self_pow₀ v.w1 (by decide)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma heavy_good (ha : A ⊆ E) (he : E ⊆ U) (hp : (P.card:ℝ)/Z^4 ≤ A.card)
    (hH : w^50 ≤ H) (hL : Lists E P.card w L₀)
    (hg : ∀ g ∈ G, ∃ J ∈ L₀, Captures o E J g) :
    work o G A E ≤ 256*pay P C A.card/Z^2 := by
  have hs := v.scale_pos; have hz := v.zp
  refine v.heavy_cs ha he hp ((sum_le_sum (fun g _ => pow_le_pow_left₀
    (rep_nn ..) ((rep_le ..).trans (num_mono ha (Subset.refl E) o g)) 2)).trans
    ((v.all_lists he hH hL hg).trans ?_))
  exact div_le_div₀ (by positivity) (by gcongr; norm_num) (by positivity)
    ((v.zpow (by decide)).trans (le_self_pow₀ v.w1 (by decide)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma replace_rep (ha : A ⊆ E) (he : E ⊆ U) :
    ∑ g ∈ G, num o A E g * num o E E g ≤ work o G A E + 2 * ∑ g ∈ G, num o U U g := by
  unfold work
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun g _ => ?_
  have h := num_mono he he o g
  by_cases hm : 2 ≤ num o E E g
  · calc
      _ ≤ (rep o A E g + 2) * num o E E g :=
        mul_le_mul_of_nonneg_right (num_le_rep ..) (num_nn ..)
      _ ≤ _ := by rw [add_mul,show rep o E E g = num o E E g by simp [rep,hm]]; gcongr
  · have hh := (num_mono ha (Subset.refl E) o g).trans (le_of_not_ge hm)
    exact (mul_le_mul hh h (num_nn ..) (by norm_num)).trans
      (le_add_of_nonneg_left (mul_nonneg (rep_nn ..) (rep_nn ..)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma cases_bound {δ : Type*} {I : Finset δ} (q : Motion → δ → Prop)
    (h : ∀ g ∈ G, ∃ i ∈ I, q g i)
    (h' : ∀ i ∈ I, ∀ {G' : Finset Motion}, Board P U C Z w H o G' →
      (∀ g ∈ G', q g i) → work o G' A E ≤ 256*pay P C A.card/Z^2) :
    work o G A E ≤ I.card * (256*pay P C A.card/Z^2) := by
  rw [← nsmul_eq_mul,← sum_const]
  refine (sum_cover q (fun _ => mul_nonneg (rep_nn ..) (rep_nn ..)) h).trans
    (sum_le_sum fun i hi => ?_)
  exact h' i hi (v.subset (filter_subset _ _)) fun g hg => (mem_filter.mp hg).2

end Board
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

namespace Board
variable (v : Board P U C Z w H o G)
include v

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma split_work (q q' : Motion → Prop) (h : ∀ g ∈ G, q g ∨ q' g) {u t : ℝ}
    (hq : ∀ {D}, Board P U C Z w H o D → (∀ g ∈ D, q g) → work o D A E ≤ u)
    (hq' : ∀ {D}, Board P U C Z w H o D → (∀ g ∈ D, q' g) → work o D A E ≤ t) :
    work o G A E ≤ u+t := by
  unfold work
  rw [← sum_filter_add_sum_filter_not G q]
  exact add_le_add (hq (v.subset (filter_subset _ _)) fun _ hg => (mem_filter.mp hg).2)
    (hq' (v.subset (filter_subset _ _)) fun g hg =>
      (h g (mem_filter.mp hg).1).resolve_left (mem_filter.mp hg).2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma cheap (ha : A ⊆ E) (he : E ⊆ U) (hH : P.card*Z^2 ≤ A.card*H)
    (h : work o G A E ≤ (Z/512)*(256*pay P C A.card/Z^2)) :
    ∑ g ∈ G, num o A E g * num o E E g ≤ pay P C A.card/Z := by
  have hz := v.zp; have hh := v.hp; have hs := v.scale_pos
  have hC := v.cp; have hl := v.lpos
  have hq : Local.scale P C * Z^2 ≤ pay P C A.card * H := by
    rw [← pay_id]
    unfold pay
    rw [mul_assoc,mul_assoc (C*L P.card*(P.card:ℝ)^2)]
    exact mul_le_mul_of_nonneg_left hH (by positivity)
  have hu := (le_div_iff₀ hh).mpr v.singletons
  refine (v.replace_rep ha he).trans ((add_le_add h
    (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2))).trans ?_)
  have he' : 2*(128*Local.scale P C/H) ≤ pay P C A.card/(2*Z) := by
    field_simp
    have he := mul_le_mul_of_nonneg_left (show 512*Z ≤ Z^2 by nlinarith [v.base]) hs.le
    linarith
  refine (add_le_add le_rfl he').trans ?_
  exact le_of_eq (by field_simp; ring)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma small_total {δ : Type*} {I : Finset δ} (q : Motion → δ → Prop)
    (h : ∀ g ∈ G, ∃ i ∈ I, q g i) (hi : (I.card:ℝ) ≤ Z/1024)
    (h' : ∀ i ∈ I, ∀ {G' : Finset Motion}, Board P U C Z w H o G' →
      (∀ g ∈ G', q g i) → work o G' A E ≤ 256*pay P C A.card/Z^2) :
    work o G A E ≤ (Z/1024)*(256*pay P C A.card/Z^2) := by
  have := v.pay_nn (Nat.cast_nonneg A.card)
  exact (v.cases_bound q h h').trans (mul_le_mul_of_nonneg_right hi (by positivity))

end Board
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {X Y : ℂ → Space F} {Good : Moves F → Prop}
    {q : Motion → Prop}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Exceptions (o : Bool) (E : Finset ℂ) (N Z w : ℝ) (q : Motion → Prop) : Prop :=
  ∃ (δ : Type) (_ : Fintype δ) (V : δ → Type) (S T : ∀ i, ℂ → V i),
    (Fintype.card δ:ℝ) ≤ Z/1024 ∧
    (∀ i a, ((bin E (S i) a).card:ℝ) ≤ N/w^80) ∧
    (∀ i a, ((bin E (T i) a).card:ℝ) ≤ N/w^80) ∧
    ∀ g, q g → ∃ i, FixedInput o E g (S i) ∧ Forced o E E g (T i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Exceptions.bound (hq : Exceptions o E P.card Z w q)
    (v : Board P U C Z w H o G) (ha : A ⊆ E) (he : E ⊆ U)
    (hp : (P.card:ℝ) ≤ A.card*w^210)
    (hg : ∀ g ∈ G, q g) :
    work o G A E ≤ Z/1024 * (256*pay P C A.card/Z^2) := by
  obtain ⟨δ,inst,V,S,T,hi,hS,hT,h⟩ := hq
  refine v.small_total (I:=univ)
    (fun g i => FixedInput o E g (S i) ∧ Forced o E E g (T i)) ?_
    (by simpa using hi) ?_
  · simpa only [mem_univ,true_and] using fun g h' => h g (hg g h')
  · intro i _ G' v' h'
    exact v'.nonunit_pair ha he hp (hS i) (hT i) h'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma RestrictedCover.estimate (h : RestrictedCover E X Y P.card r (Z^200) w Good)
    (v : Board P U C Z w H o G) (ha : A ⊆ E) (he : E ⊆ U)
    (hZ : 2048 ≤ Z) (hr : 0 < r) (hH : r*Z^200 ≤ H) (hw : w^50 ≤ H)
    (hp : (P.card:ℝ)/Z^4 ≤ A.card)
    (hs : ((A.image X).card:ℝ) ≤ r*Z^10)
    (hg : ∀ g ∈ G, ∃ ρ : Moves F, Good ρ ∧ Aligns o E E X Y g (ρ • ·)) :
    work o G A E ≤ Z/1024 * (256*pay P C A.card/Z^2) := by
  obtain ⟨L₀,hL,hh⟩ := h
  let u := fun g => ∃ J ∈ L₀, Captures o E J g
  let t := fun g => ∃ σ, Aligns o A E X Y g σ ∧
    ((relation E X Y σ).card:ℝ) ≤ (P.card:ℝ)^2/(r*Z^200)
  have hov (g) (h' : g ∈ G) : u g ∨ t g := by
    obtain ⟨ρ,hρ,heq⟩ := hg g h'
    rcases le_total ((P.card:ℝ)^2/(r*Z^200)) ((fit E X Y ρ univ).card:ℝ) with hm|hm
    · obtain ⟨J,hJ,hsub⟩ := hh ρ hρ hm
      left; refine ⟨J,hJ,fun x hx => hsub ?_⟩
      rw [fit_all,compatible_empty]
      exact ⟨mem_product.mpr (mem_filter.mp hx),(heq x hx).symm⟩
    right; refine ⟨(ρ • ·),fun x hx => heq x (mem_filter.mpr
      ⟨ha (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩),?_⟩
    rw [fit_all] at hm
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hm
    exact fun _ h' => compatible_empty.mpr (mem_filter.mp h')
  have h1 : 2 ≤ Z/1024 := by linarith [hZ]
  have := v.pay_nn (Nat.cast_nonneg A.card)
  refine (v.split_work u t hov (fun v' h' => v'.heavy_good ha he hp hw hL h')
    fun v' h' => v'.low_work ha he hr hH hp hs h').trans ?_
  rw [← two_mul]
  exact mul_le_mul_of_nonneg_right h1 (by positivity)
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {X Y : ℂ → Space F} {Good : Moves F → Prop}
    {q : Motion → Prop}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Lifted (o : Bool) (U E : Finset ℂ) (X : ℂ → Space F) (N r Z w : ℝ) : Prop :=
  ∃ (Y : ℂ → Space F) (Good : Moves F → Prop) (q : Motion → Prop),
    RestrictedCover E X Y N r (Z^200) w Good ∧ Exceptions o E N Z w q ∧
    ∀ g, Movable o U g → q g ∨ ∃ ρ : Moves F, Good ρ ∧ Aligns o E E X Y g (ρ • ·)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma split_price (p z : ℝ) : z/1024*p + z/1024*p = z/512*p := by ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem pile_light (he : E ⊆ U) (hZ : 2048 ≤ Z) (hr : 0 < r)
    (hH : r*Z^200 ≤ H) (hw : w^50 ≤ H)
    (hp : (P.card:ℝ)/Z^4 ≤ (pile E X (P.card/r) Z).card)
    (h : ∀ o, Lifted o U E X P.card r Z w) :
    Light P U E (pile E X (P.card/r) Z) Z w H := by
  intro C o G v
  let A := pile E X (P.card/r) Z
  have ha : A ⊆ E := filter_subset .. 
  have hz := v.zp
  have hv : P.card*Z^2 ≤ A.card*H := by
    calc
      _ = ((P.card:ℝ)/Z^4)*Z^6 := by field_simp
      _ ≤ (A.card:ℝ)*H := mul_le_mul hp ((v.zpow (by decide)).trans
        ((le_self_pow₀ v.w1 (by decide)).trans hw)) (by positivity) (Nat.cast_nonneg _)
  have hp' : (P.card:ℝ) ≤ A.card*w^210 :=
    ((div_le_iff₀ (by positivity : 0 < Z^4)).mp hp).trans
      (mul_le_mul_of_nonneg_left ((v.zpow (by decide)).trans
        (le_self_pow₀ v.w1 (by decide))) (Nat.cast_nonneg _))
  have hs := pile_card hr hz v.np (v.size he) X
  obtain ⟨Y,Good,q,hcov,hex,hg⟩ := h o
  apply v.cheap ha he hv
  rw [← split_price]
  exact v.split_work q _ (fun g hg' => hg g (v.movable hg'))
    (fun v' hq => hex.bound v' ha he hp' hq)
    (fun v' hq => hcov.estimate v' ha he hZ hr hH hw hp hs hq)

variable {τ : Type*} [Fintype τ] {S : τ → ℂ → Space F}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Routes (o : Bool) (U E A : Finset ℂ) (S : τ → ℂ → Space F) (N Z w : ℝ) : Prop :=
  ∃ q, Exceptions o E N Z w q ∧
    ∀ g, Movable o U g →
      (q g ∧ N ≤ A.card*w^210) ∨ ∃ i, Forced o A E g (S i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem bin_light (he : E ⊆ U) (ha : A ⊆ E)
    (hH : P.card*Z^2 ≤ A.card*H) (hi : (Fintype.card τ:ℝ) ≤ Z/1024)
    (hb : ∀ i a, ((bin E (S i) a).card:ℝ) ≤ A.card)
    (hp : ∀ i, ((pile E (S i) A.card Z).card:ℝ) ≤ P.card/Z^4)
    (h : ∀ o, Routes o U E A S P.card Z w) :
    Light P U E A Z w H := by
  intro C o G v
  obtain ⟨q,hex,hg⟩ := h o
  apply v.cheap ha he hH
  rw [← split_price]
  apply v.split_work (fun g => q g ∧ (P.card:ℝ) ≤ A.card*w^210)
    (fun g => ∃ i, Forced o A E g (S i)) (fun g hg' => hg g (v.movable hg'))
  · intro D v' hq
    rcases D.eq_empty_or_nonempty with h0|⟨g,hg⟩
    · have := v.pay_nn (Nat.cast_nonneg A.card); have := v.zp
      simp only [work,h0,sum_empty]; positivity
    exact hex.bound v' ha he (hq _ hg).2 (fun g h' => (hq g h').1)
  · intro D v' hq
    apply v'.small_total (I:=univ) (fun g i => Forced o A E g (S i))
    · simpa only [mem_univ,true_and] using hq
    · simpa using hi
    · exact fun i _ {_} v'' hh => v''.small_forced ha he (hb i) (hp i) hh
end Erdos89.Classes

end
end


/- ForcedResidues -/
section
noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {X Y : ℂ → Space F} {Good : Moves F → Prop}
    {q : Motion → Prop}

variable {τ : Type*} [Fintype τ] {S : τ → ℂ → Space F} {k c : ℝ}

structure Top (E : Finset ℂ) (S : τ → ℂ → Space F) (N r : ℝ) : Prop where
  pos : 0 < r
  full : ∀ i, Limited E (S i) univ r N
  major : ∃ i A, A ⊆ E ∧ Constant (S i) A univ ∧ (A.card:ℝ) = N/r

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma take_largest (hn : 0 < N) (hc : 0 < c) (hk : 0 ≤ k)
    (h : ¬ ∀ i, Limited E (S i) univ k (N*c)) :
    ∃ r, Top E S N r ∧ r*c < k := by
  unfold Limited at h
  push Not at h
  obtain ⟨j,D,hD,hj,hbad⟩ := h
  let L := E.powerset.filter fun A => ∃ i, Constant (S i) A univ
  have hd : D ∈ L := mem_filter.mpr ⟨mem_powerset.mpr hD,j,hj⟩
  obtain ⟨A,ha,hmax⟩ := exists_max_image L card ⟨D,hd⟩
  obtain ⟨ha',i,hi⟩ := mem_filter.mp ha
  have hh : N*c < (A.card:ℝ)*k :=
    hbad.trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hmax D hd)) hk)
  have hp : 0 < (A.card:ℝ) := by
    by_contra! h0; exact (not_lt_of_ge ((mul_nonpos_of_nonpos_of_nonneg h0 hk).trans
      (mul_pos hn hc).le)) hh
  refine ⟨N/A.card,⟨by positivity,?_,i,A,mem_powerset.mp ha',hi,by field_simp⟩,?_⟩
  · intro j B hb heq
    have h1 : (B.card:ℝ) ≤ A.card := Nat.cast_le.mpr
      (hmax B (mem_filter.mpr ⟨mem_powerset.mpr hb,j,heq⟩))
    exact (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ N/A.card)).trans
      (by field_simp; exact le_rfl)
  · rw [div_mul_eq_mul_div,div_lt_iff₀ hp]; rwa [mul_comm k]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Step (P U E : Finset ℂ) (Z w H : ℝ) :=
  ∃ A, A ⊆ E ∧ A.Nonempty ∧ Light P U E A Z w H

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Top.card (h : Top E S N r) (i) (a) :
    ((bin E (S i) a).card:ℝ) ≤ N/r := by
  apply (le_div_iff₀ h.pos).mpr
  refine h.full i _ (bin_sub ..) ?_
  exact fun _ hx _ hy j _ => congrFun ((mem_bin.mp hx).2.trans (mem_bin.mp hy).2.symm) j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Top.step (h : Top E S P.card r) (hn : 0 < (P.card:ℝ))
    (he : E ⊆ U) (hZ : 2048 ≤ Z) (hw : w^50 ≤ H)
    (hH : r*Z^200 ≤ H) (hi : (Fintype.card τ:ℝ) ≤ Z/1024)
    (hl : ∀ i o, Lifted o U E (S i) P.card r Z w)
    (hf : ∀ i A, A ⊆ E → Constant (S i) A univ → (A.card:ℝ) = P.card/r →
      ∀ o, Routes o U E A S P.card Z w) :
    Step P U E Z w H := by
  have hz : 1 ≤ Z := by linarith
  have hr := h.pos
  by_cases hp : ∃ i, (P.card:ℝ)/Z^4 ≤ (pile E (S i) (P.card/r) Z).card
  · obtain ⟨i,hp⟩ := hp
    refine ⟨_,filter_subset ..,?_,pile_light he hZ h.pos hH hw hp (hl i)⟩
    exact card_pos.mp (Nat.cast_pos.mp ((by positivity : 0 < (P.card:ℝ)/Z^4).trans_le hp))
  push Not at hp
  obtain ⟨i,A,ha,hf',heq⟩ := h.major
  have h₀ : 0 < (A.card:ℝ) := heq.symm ▸ div_pos hn hr
  refine ⟨A,ha,card_pos.mp (Nat.cast_pos.mp h₀),bin_light he ha ?_ hi ?_ ?_ (hf i A ha hf' heq)⟩
  · rw [heq]
    calc
      _ ≤ ((P.card:ℝ)/r)*(r*Z^200) := by
        rw [← mul_assoc,div_mul_cancel₀ _ hr.ne']
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz (by decide)) hn.le
      _ ≤ _ := mul_le_mul_of_nonneg_left hH (div_pos hn hr).le
  · rw [heq]; exact h.card
  · rw [heq]; exact fun j => (hp j).le
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma num_cut (hd : D ⊆ E) (A : Finset ℂ) (o : Bool) (g : Motion) :
    num o D D g ≤ num o (D ∩ (E \ A)) (D ∩ (E \ A)) g + num o A E g + num o E A g := by
  have hh : hit o D D g ⊆ (hit o (D ∩ (E \ A)) (D ∩ (E \ A)) g ∪ hit o A E g) ∪ hit o E A g := by
    intro x hx
    obtain ⟨hx,hy⟩ := mem_filter.mp hx
    by_cases h : send o g x ∈ A
    · exact mem_union_right _ (mem_filter.mpr ⟨hd hx,h⟩)
    refine mem_union_left _ ?_
    by_cases h' : x ∈ A
    · exact mem_union_right _ (mem_filter.mpr ⟨h',hd hy⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_inter.mpr ⟨hx,mem_sdiff.mpr ⟨hd hx,h'⟩⟩,
      mem_inter.mpr ⟨hy,mem_sdiff.mpr ⟨hd hy,h⟩⟩⟩)
  unfold num
  exact_mod_cast (card_le_card hh).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma num_cut_sq (hd : D ⊆ E) (A : Finset ℂ) (o : Bool) (g : Motion) :
    num o D D g ^ 2 ≤ num o (D ∩ (E \ A)) (D ∩ (E \ A)) g ^ 2 +
      2*(num o A E g * num o E E g + num o E A g * num o E E g) := by
  have hh := num_cut hd A o g
  have hk := num_mono hd hd o g
  have hl := num_mono (inter_subset_left (s₁:=D) (s₂:=E \ A)) (inter_subset_left (s₁:=D) (s₂:=E \ A)) o g
  have hn := num_nn o D D g
  have hm := num_nn o (D ∩ (E \ A)) (D ∩ (E \ A)) g
  nlinarith [mul_le_mul_of_nonneg_right hh (add_nonneg hn hm),
    mul_le_mul_of_nonneg_left (add_le_add hk (hl.trans hk))
      (add_nonneg (num_nn o A E g) (num_nn o E A g))]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Reduced (P U E B : Finset ℂ) (Z w H : ℝ) :=
  B ⊆ E ∧ ∀ {C o G}, Board P U C Z w H o G → ∀ D ⊆ E,
    ∑ g ∈ G, num o D D g ^ 2 ≤ ∑ g ∈ G, num o (D ∩ B) (D ∩ B) g ^ 2 +
      4 * pay P C (E.card - (B.card:ℝ))/Z

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Light.reduce (h : Light P U E A Z w H) (ha : A ⊆ E) :
    Reduced P U E (E \ A) Z w H := by
  refine ⟨sdiff_subset,?_⟩
  intro C o G v D hd
  have h1 := h v
  have h2 := h v.reverse
  rw [sum_image (back_inj _ v.unit)] at h2
  have h3 : ∑ g ∈ G, num o E A g * num o E E g ≤ pay P C A.card/Z := by
    refine le_trans (sum_le_sum fun g hg => ?_) h2
    rw [back_num _ _ _ (v.unit _ hg),back_num _ _ _ (v.unit _ hg)]
  refine (sum_le_sum (fun g (_ : g ∈ G) => num_cut_sq hd A o g)).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_add_distrib]
  have he : (E.card:ℝ) - (E \ A).card = A.card := by
    rw [sub_eq_iff_eq_add',← Nat.cast_add,card_sdiff_add_card_eq_card ha]
  rw [he,mul_div_assoc]
  linarith
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Reduced.refl : Reduced P U E E Z w H := by
  refine ⟨Subset.refl _,?_⟩
  intro C o G v D hd
  simp [inter_eq_left.mpr hd,pay]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Reduced.trans (h : Reduced P U E A Z w H) (h' : Reduced P U A B Z w H) :
    Reduced P U E B Z w H := by
  refine ⟨h'.1.trans h.1,?_⟩
  intro C o G v D hd
  refine (h.2 v D hd).trans ?_
  have hh := h'.2 v (D ∩ A) inter_subset_right
  rw [inter_assoc,inter_eq_right.mpr h'.1] at hh
  exact (add_le_add_left hh _).trans_eq (by unfold pay; ring)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Reduced.raise (h : Reduced P U E A Z w H) (hw : Z^1024 ≤ w) (hR : w ≤ R) :
    Reduced P U E A Z R H := by
  refine ⟨h.1,?_⟩
  intro C o G v D hd
  have hz := v.zp
  have hp : 0 < w := (pow_pos hz _).trans_le hw
  refine h.2 ⟨v.sparse,v.one,v.base,hw,?_,?_,v.sub,v.unit,v.lo,?_⟩ _ hd
  · exact (pow_le_pow_left₀ hp.le hR _).trans v.room
  · exact (pow_le_pow_left₀ hp.le hR _).trans v.start
  · exact fun g hg => (v.hi g hg).trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      (by positivity) (pow_le_pow_left₀ hp.le hR _))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Reduced.saving (h : Reduced P U E A Z w H) (he : E ⊆ U) (v : Board P U C Z w H o G) :
    ∑ g ∈ G, num o (E \ A) (E \ A) g ^ 2 ≤ 4 * Local.scale P C/Z := by
  have hh := h.2 v (E \ A) sdiff_subset
  rw [sdiff_inter_self] at hh
  have h0 (g : Motion) : num o ∅ ∅ g = 0 := by simp [num,hit]
  simp only [h0,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sum_const_zero,zero_add] at hh
  have hz := v.zp
  refine hh.trans ?_
  rw [← pay_id]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (v.pay_mono
    ((sub_le_self _ (Nat.cast_nonneg _)).trans (v.size he))) (by norm_num)) hz.le

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem finish_tests (Q : Finset ℂ → Prop)
    (h : ∀ D ⊆ E, ¬ Q D → Step P U D Z w H) :
    ∃ B, Reduced P U E B Z w H ∧ Q B := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    by_cases he : Q E
    · exact ⟨E,.refl,he⟩
    obtain ⟨A,ha,hne,hl⟩ := h E (Subset.refl _) he
    obtain ⟨B,hb,hQ⟩ := ih (E \ A) (sdiff_ssubset ha hne) fun D hd => h D (hd.trans sdiff_subset)
    exact ⟨B,(hl.reduce ha).trans hb,hQ⟩
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

open FinitePlace Erdos89.Lattice

variable {F : StableField} {p : Place F.K} {T : Pair P F}
    {b : Bool} {x y : ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma hit_sub (he : E ⊆ U) (hx : x ∈ hit o E E g) : x ∈ hit o U U g :=
  mem_filter.mpr ⟨he (mem_filter.mp hx).1,he (mem_filter.mp hx).2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Movable.freq (h : Movable o U g) (hu : U ⊆ P) : 2 ≤ Spin.freq o P g := by
  have hh := h.2.trans (num_mono hu hu o g)
  rw [num_self,Spatial.mass] at hh
  exact_mod_cast hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def mult (T : Pair P F) (o : Bool) (g : Motion) (b : Bool) : F.K :=
  (T b).slope (T (side o b)) g

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def tilt (T : Pair P F) (p : Place F.K) (o : Bool) (g : Motion) (b : Bool) :=
  val p (mult T o g b)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Straight (T : Pair P F) (p : Place F.K) (o : Bool) (g : Motion) :=
  ∀ b, tilt T p o g b = 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma mult_pair (T : Pair P F) (h : Movable o U g) (hu : U ⊆ P) (b : Bool) :
    mult T o g b * mult T o g (!b) = 1 := by
  apply Subtype.ext
  rw [show (↑(1 : F.K) : ℂ) = 1 from rfl]
  unfold mult
  rw [Axis.prod_slope _ _ _ _ h.1 (h.freq hu)]
  have h0 := (T false).nz; have h1 := (T true).nz
  cases o <;> cases b
  · change (T false).ratio / (T false).ratio * ((T true).ratio / (T true).ratio) = 1
    field_simp
  · change (T true).ratio / (T true).ratio * ((T false).ratio / (T false).ratio) = 1
    field_simp
  · change (T true).ratio / (T false).ratio * ((T false).ratio / (T true).ratio) = 1
    field_simp
  · change (T false).ratio / (T true).ratio * ((T true).ratio / (T false).ratio) = 1
    field_simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma tilt_pair (T : Pair P F) (p : Place F.K) (h : Movable o U g) (hu : U ⊆ P) (b : Bool) :
    tilt T p o g b * tilt T p o g (!b) = 1 := by
  unfold tilt
  rw [← map_mul,mult_pair T h hu,map_one]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma tilt_scale (T : Pair P F) (p : Place F.K) (h : Movable o U g) (hu : U ⊆ P) (b : Bool)
    (hx : x ∈ hit o U U g) (hy : y ∈ hit o U U g) :
    val p ((T (side o b)).atPt (send o g x) - (T (side o b)).atPt (send o g y)) =
      tilt T p o g b * val p ((T b).atPt x - (T b).atPt y) := by
  rw [Axis.scale _ _ (h.freq hu) (hit_sub hu hx) (hit_sub hu hy),map_mul]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma tilt_cases (h : Movable o U g) (hu : U ⊆ P) (ht : ¬ Straight T p o g) :
    ∃ b, 1 < tilt T p o g b ∧ tilt T p o g (!b) < 1 := by
  unfold Straight at ht
  push Not at ht
  obtain ⟨b,hb⟩ := ht
  have he := tilt_pair T p h hu b
  rcases lt_or_gt_of_ne hb with hl|hl
  · refine ⟨!b,?_,by simpa using hl⟩
    by_contra! h'
    have := mul_le_mul_right h' (tilt T p o g b)
    rw [he,mul_one] at this
    exact hl.not_ge this
  · refine ⟨b,hl,?_⟩
    by_contra! h'
    have := mul_le_mul_right h' (tilt T p o g b)
    rw [he,mul_one] at this
    exact hl.not_ge this

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma red_diff {a c : F.K} (ha : val p a ≤ 1) (hc : val p c ≤ 1) :
    red p (a-c) = red p a - red p c := by
  rw [eq_sub_iff_add_eq,← red_add ((val p).map_sub_le ha hc) hc,sub_add_cancel]
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

open FinitePlace Erdos89.Lattice

variable {F : StableField} {p : Place F.K} {T : Pair P F}
    {b : Bool} {x y : ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Movable.point (h : Movable o U g) : (hit o U U g).Nonempty :=
  card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by norm_num) h.2))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma tilt_force (h : Movable o U g) (hu : U ⊆ P) (he : E ⊆ U)
    (hi : U ⊆ T.common p P) (ht : ¬ Straight T p o g) :
    ∃ b, FixedInput o E g ((T b).residue p) ∧ Forced o E E g ((T (side o (!b))).residue p) := by
  obtain ⟨b,hb,hb'⟩ := tilt_cases h hu ht
  obtain ⟨y,hy⟩ := h.point
  have hv := Pair.within hi
  refine ⟨b,⟨(T b).residue p y,?_⟩,(T (side o (!b))).residue p (send o g y),?_⟩
  · intro x hx
    have hx' := hit_sub he hx
    refine (red_iff (hv b _ (mem_filter.mp hx').1) (hv b _ (mem_filter.mp hy).1)).mpr ?_
    have hq := (val p).map_sub_le (hv (side o b) _ (mem_filter.mp hx').2)
      (hv (side o b) _ (mem_filter.mp hy).2)
    rw [tilt_scale T p h hu b hx' hy] at hq
    by_contra! h0
    have := mul_le_mul_right h0 (tilt T p o g b)
    rw [mul_one] at this
    exact hb.not_ge (this.trans hq)
  · intro x hx
    have hx' := hit_sub he hx
    refine (red_iff (hv _ _ (mem_filter.mp hx').2) (hv _ _ (mem_filter.mp hy).2)).mpr ?_
    rw [tilt_scale T p h hu (!b) hx' hy]
    have hq := (val p).map_sub_le (hv (!b) _ (mem_filter.mp hx').1)
      (hv (!b) _ (mem_filter.mp hy).1)
    exact (mul_le_mul_right hq (tilt T p o g (!b))).trans_lt (by rw [mul_one]; exact hb')

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Straight.affine (ht : Straight T p o g) (h : Movable o U g) (hu : U ⊆ P)
    (hi : U ⊆ T.common p P) (b : Bool) :
    ∃ ρ : Aff1 (Res p), ρ.slope = red p (mult T o g b) ∧
      Aligns o U U ((T b).residue p) ((T (side o b)).residue p) g (ρ • ·) := by
  obtain ⟨y,hy⟩ := h.point
  let X := T b
  let Y := T (side o b)
  let m := mult T o g b
  have hm : val p m = 1 := ht b
  refine ⟨⟨Units.mk0 _ (red_ne hm),Y.residue p (send o g y) - red p m * X.residue p y⟩,rfl,?_⟩
  intro x hx
  have hX := Pair.within hi b
  have hY := Pair.within hi (side o b)
  have hh : Y.atPt (send o g x) - Y.atPt (send o g y) = m * (X.atPt x - X.atPt y) :=
    Axis.scale _ _ (h.freq hu) (hit_sub hu hx) (hit_sub hu hy)
  have hx' := hX _ (mem_filter.mp hx).1; have hy' := hX _ (mem_filter.mp hy).1
  have hr := congrArg (red p) hh
  rw [red_diff (hY _ (mem_filter.mp hx).2) (hY _ (mem_filter.mp hy).2),
    red_mul hm.le ((val p).map_sub_le hx' hy'),red_diff hx' hy'] at hr
  change red p (Y.atPt (send o g x)) = red p m * red p (X.atPt x) +
    (red p (Y.atPt (send o g y)) - red p m * red p (X.atPt y))
  linear_combination hr
end Erdos89.Classes

end
end
