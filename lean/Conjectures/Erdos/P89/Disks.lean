import Mathlib
import Conjectures.Erdos.P89.Grid
import Conjectures.Erdos.P89.Sanders

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- GridExtraction -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open scoped Pointwise
variable {R T s v : ℝ}

structure Extraction (P : Finset ℂ) (z : ℂ → ℂ) (ρ R T s : ℝ) (E : Finset ℂ) : Prop where
  pos : 0 < s
  sub : E ⊆ P
  loss : ((P \ E).card:ℝ)*P.card ≤ 12*R
  upper : ((E.image (coarse z s)).card:ℝ)*ρ ≤ 2048*T^8
  lower : 1 ≤ 8 * ((E.image (coarse z s)).card:ℝ) * ρ
  diff : let X := E.image (coarse z s)
         ((X-X).card:ℝ) ≤ 64*T^80*X.card
  size : ∀ x ∈ E, ((E.image (coarse z s)).card:ℝ)*freq E (coarse z s) (coarse z s x) ≤
    T^16 * P.card

set_option maxHeartbeats 2000000 in
theorem loss_card {E : Finset ℂ} (h : E ⊆ P) :
    ((P \ E).card:ℝ) + E.card = P.card := by exact_mod_cast card_sdiff_add_card_eq_card h

set_option maxHeartbeats 2000000 in
theorem small_loss {E : Finset ℂ} {k : ℝ} (h : E ⊆ P) (hn : (0:ℝ) < P.card)
    (he : ((P \ E).card:ℝ)*P.card ≤ k) (hk : k ≤ (P.card:ℝ)^2/4) :
    3 * P.card ≤ 4 * E.card := by
  have hh : ((P \ E).card:ℝ) ≤ P.card/4 := by
    apply le_of_mul_le_mul_right _ hn
    linarith
  have ha : 3 * (P.card:ℝ) ≤ 4 * E.card := by linarith [loss_card h]
  exact_mod_cast ha

set_option maxHeartbeats 2000000 in
theorem Budget.extract (h : Budget P z H T R) (hi : Set.InjOn z (P : Set ℂ))
    (hn : 0 < P.card) (hr : 0 < ρ) (hr' : ρ ≤ 1) (hv : 1 < ρ*P.card)
    (ht : 1 ≤ T) (hd : 2048000*T^9 ≤ H^2 * ρ) (he : 100*R ≤ (P.card:ℝ)^2) :
    ∃ s E, Extraction P z ρ R T s E := by
  obtain ⟨s,hs,ha,hb⟩ := median hi hn hr hr' hv
  let v := ρ*P.card/2048
  let U := high P z s (v/T^8)
  let d := planeCells U z s
  let E := d.retain P T
  have hp : (0:ℝ) < P.card := by exact_mod_cast hn
  have ht' : 0 < T := by linarith
  have hu : U ⊆ P := high_sub
  have hcut : ((P \ U).card:ℝ) * P.card ≤ 4*R := by
    apply h.cut ht _ ha
    have h₁ : T^5 ≤ T^9 := pow_le_pow_right₀ ht (by decide)
    linarith [mul_le_mul_of_nonneg_right hd hp.le,mul_le_mul_of_nonneg_left h₁ hp.le,
      mul_nonneg hp.le (pow_nonneg ht'.le 9)]
  have hr₀ : 0 ≤ R := (Nat.cast_nonneg _).trans (h.unequal s)
  have hul := small_loss hu hp hcut (by linarith)
  have h₁ : P.card ≤ 2 * U.card := by omega
  have h₂ : (d.rows.card:ℝ)*ρ ≤ 2048*T^8 := by
    have hc : (d.rows.card:ℝ) * (ρ*P.card/2048/T^8) ≤ P.card := high_count
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at hc
    apply le_of_mul_le_mul_right _ hp
    linarith
  have h₃ : 625 * (d.rows.card:ℝ)*T ≤ H^2 := by
    apply le_of_mul_le_mul_right _ hr
    linarith [mul_le_mul_of_nonneg_right h₂ ht'.le,pow_nonneg ht'.le 9]
  have h₄ := h.poor s _ hu h₃
  have h₅ : ((U \ E).card:ℝ) * U.card ≤ 4*R := by
    apply le_trans _ (mul_le_mul_of_nonneg_left h₄ (by norm_num : (0:ℝ) ≤ 4))
    exact_mod_cast d.retention_loss P T
  have h₆ : E ⊆ U := d.retain_sub P T
  have h₇ : E ⊆ P := h₆.trans hu
  have h₈ : ((P \ E).card:ℝ)*P.card ≤ 12*R := by
    have h₉ : ((P \ E).card:ℝ) = ((P \ U).card:ℝ) + (U \ E).card := by
      linarith [loss_card hu,loss_card h₆,loss_card h₇]
    rw [h₉,add_mul]
    have h₁' : (P.card:ℝ) ≤ 2 * U.card := by exact_mod_cast h₁
    linarith [mul_le_mul_of_nonneg_left h₁' (Nat.cast_nonneg (U \ E).card)]
  have h₉ := small_loss h₇ hp h₈ (by linarith)
  refine ⟨s,E,hs,h₇,h₈,?_,?_,Cells.small_doubling (d:=d) hu h₁ hn (show P.card ≤ 4*E.card by omega),?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (card_le_card (image_mono (coarse z s) h₆))) hr.le) h₂
  · let D := low P z s (2*ρ*P.card)
    have hc : (P.card:ℝ) ≤ 4 * (D ∩ E).card := by
      have hu' : D ∪ E ⊆ P := union_subset low_sub h₇
      have ht₁ := card_inter_add_card_union D E
      have ht₂ := card_le_card hu'
      have ht₃ : P.card ≤ 2 * D.card := by
        have ht₄ : (P.card:ℝ) ≤ 2 * D.card := by unfold D; linarith
        exact_mod_cast ht₄
      exact_mod_cast (show P.card ≤ 4 * (D ∩ E).card by omega)
    apply le_of_mul_le_mul_right _ hp
    linarith [low_count (z:=z) (s:=s) (v:=2*ρ*P.card) (by positivity) h₇]
  intro x hx
  have hh := Cells.retained_upper (d:=d) hu hx
  have hh' := d.retain_fiber P T _ (mem_image_of_mem d.X hx)
  change d.width P T * ((E.filter fun y => d.X y = d.X x).card:ℝ) ≤ _
  unfold E
  rw [hh']
  exact hh

end Erdos89.Scale
end
end


/- GridLevels -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

set_option maxHeartbeats 2000000 in
abbrev Label := Bool → ℤ

set_option maxHeartbeats 2000000 in
theorem fibers {α β : Type*} [DecidableEq β] {A : Finset α} {B : Finset β}
    {f : α → β} {D : ℝ}
    (h : ∀ x ∈ A, f x ∈ B) (he : ∀ y ∈ B, ((A.filter fun x => f x = y).card:ℝ) ≤ D) :
    (A.card:ℝ) ≤ B.card * D := by
  rw [card_eq_sum_card_fiberwise h,Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum he

set_option maxHeartbeats 2000000 in
theorem label_gap {s : ℝ} (hs : 0 ≤ s) (z : ℂ → ℂ) (x y : ℂ) (i : Bool) :
    |((coarse z s x i - coarse z s y i:ℤ):ℝ)| ≤ s*dist (z x) (z y) + 1 := by
  rw [← scale_dist hs]
  exact Axes.plane.gap _ _ i

set_option maxHeartbeats 2000000 in
theorem label_dist {s : ℝ} (hs : 0 ≤ s) (z : ℂ → ℂ) (x y : ℂ)
    {D : ℝ} (hd : 0 ≤ D)
    (h : ∀ i, |((coarse z s x i - coarse z s y i:ℤ):ℝ)| ≤ D) :
    s * dist (z x) (z y) ≤ 2 * (D+1) := by
  rw [← scale_dist hs]
  apply Axes.plane.norm _ _ (by linarith)
  intro i
  rw [map_sub]
  let a := Axes.plane.coord i (scaleBy s z x)
  let b := Axes.plane.coord i (scaleBy s z y)
  have h' : |((⌊a⌋-⌊b⌋:ℤ):ℝ)| ≤ D := h i
  rw [Int.cast_sub,abs_le] at h'
  change |a-b| ≤ _
  rw [abs_le]
  constructor <;> linarith [Int.floor_le a,Int.lt_floor_add_one a,
    Int.floor_le b,Int.lt_floor_add_one b]

set_option maxHeartbeats 2000000 in
theorem few_labels {s : ℝ} {m : ℕ} {U : Finset ℂ} (hs : 0 ≤ s)
    (h : ∀ x ∈ U, ∀ y ∈ U, s * dist (z x) (z y) + 1 ≤ m) :
    ((U.image (coarse z s)).card:ℝ) ≤ gridCount Bool m := by
  apply grid_card
  intro a ha b hb i
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  exact (label_gap hs _ _ _ _).trans (h x hx y hy)

set_option maxHeartbeats 2000000 in
theorem representatives {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → β) :
    ∃ A ⊆ S, A.card = (S.image f).card ∧ Set.InjOn f (A : Set α) := by
  obtain ⟨A,ha,he,hf⟩ := exists_subset_injOn_image_eq_of_surjOn (f:=f) S (S.image f)
    (fun _ hx => mem_image.mp hx)
  exact ⟨A,ha,(card_image_iff.mpr he).symm.trans (congrArg Finset.card hf),he⟩

set_option maxHeartbeats 2000000 in
theorem fewer {s t : ℝ} {U : Finset ℂ} (z : ℂ → ℂ) (ht : 0 ≤ t) (ht' : t ≤ s) :
    ((U.image (coarse z t)).card:ℝ) ≤ (U.image (coarse z s)).card * (49:ℝ) := by
  obtain ⟨A,ha,hc,hi⟩ := representatives U (coarse z t)
  rw [← hc]
  apply fibers (f:=coarse z s) (fun x hx => mem_image_of_mem _ (ha hx))
  intro i _
  let R := A.filter fun x => coarse z s x = i
  have he := card_image_iff.mpr (hi.mono (show (R:Set ℂ) ⊆ A from filter_subset _ _))
  rw [← he]
  apply le_trans _ (show gridCount Bool 3 ≤ 49 by norm_num [gridCount])
  apply few_labels ht
  intro x hx y hy
  have h₁ := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  have h₂ := Axes.plane.near (x:=scaleBy s z x) (y:=scaleBy s z y) h₁
  rw [scale_dist (ht.trans ht')] at h₂
  push_cast
  linarith [mul_le_mul_of_nonneg_right ht' (dist_nonneg (x:=z x) (y:=z y))]

end Erdos89.Scale
end
end


/- Steps -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open scoped Pointwise

set_option maxHeartbeats 2000000 in
def widthAt (v : Label) (j : Bool) : ℝ := |(v j:ℝ)|

set_option maxHeartbeats 2000000 in
def maxWidth (v : Label) : ℝ := max (widthAt v false) (widthAt v true)

set_option maxHeartbeats 2000000 in
theorem width_le (v : Label) (i : Bool) : widthAt v i ≤ maxWidth v := by
  cases i
  · exact le_max_left _ _
  exact le_max_right _ _

set_option maxHeartbeats 2000000 in
theorem width_eq (v : Label) : ∃ i, widthAt v i = maxWidth v := by
  rcases le_total (widthAt v false) (widthAt v true) with h|h
  · exact ⟨true,(max_eq_right h).symm⟩
  exact ⟨false,(max_eq_left h).symm⟩

set_option maxHeartbeats 2000000 in
theorem maxWidth_one {v : Label} (hv : v ≠ 0) : 1 ≤ maxWidth v := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  apply le_trans _ (width_le v i)
  change v i ≠ 0 at hi
  unfold widthAt
  exact_mod_cast (show (1:ℤ) ≤ |v i| from Int.one_le_abs hi)

variable {M n : ℕ} {v : Label}

set_option maxHeartbeats 2000000 in
def stride (M n : ℕ) := ⌈(M:ℝ)/n⌉₊
set_option maxHeartbeats 2000000 in
def step (M n : ℕ) (v : Label) (i : ℕ) := (i * stride M n) • v

set_option maxHeartbeats 2000000 in
theorem stride_scale (hn : 1 ≤ n) (hm : n ≤ M) :
    (M:ℝ) ≤ n * (stride M n:ℝ) ∧ n * (stride M n:ℝ) ≤ 2*M := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have ht : (n:ℝ) ≤ M := by exact_mod_cast hm
  refine ⟨(div_le_iff₀' hp).mp (Nat.le_ceil _),?_⟩
  have hs : (stride M n:ℝ) < (M:ℝ)/n + 1 := Nat.ceil_lt_add_one (by positivity)
  have he := (lt_div_iff₀ hp).mp ((sub_lt_iff_lt_add.mpr hs) :
    (stride M n:ℝ)-1 < (M:ℝ)/n)
  linarith

set_option maxHeartbeats 2000000 in
theorem step_valid (hn : 1 ≤ n) (hm : n ≤ M) {i : ℕ} (hi : i ∈ range n) :
    i * stride M n ≤ 2*M := by
  have h := (stride_scale hn hm).2
  exact (Nat.mul_le_mul_right _ (mem_range.mp hi).le).trans (by exact_mod_cast h)

set_option maxHeartbeats 2000000 in
theorem step_dist (v : Label) (i j : ℕ) (t : Bool) :
    |(((step M n v i) t - (step M n v j) t:ℤ):ℝ)| =
      |((i:ℝ)-j)| * (stride M n:ℝ) * widthAt v t := by
  simp only [step,Pi.smul_apply,nsmul_eq_mul,Int.cast_sub,Int.cast_mul,Int.cast_natCast,
    Nat.cast_mul,widthAt]
  rw [← sub_mul,← sub_mul,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (stride M n))]

set_option maxHeartbeats 2000000 in
theorem step_diam (hn : 1 ≤ n) (hm : n ≤ M) {i j : ℕ}
    (hi : i ∈ range n) (hj : j ∈ range n) (t : Bool) :
    |(((step M n v i) t - (step M n v j) t:ℤ):ℝ)| ≤ 2*M * maxWidth v := by
  rw [step_dist]
  have he : |(i:ℝ) - j| ≤ n := by
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i,Nat.cast_nonneg (α:=ℝ) j,
      Nat.cast_le (α:=ℝ) |>.mpr (mem_range.mp hi).le,Nat.cast_le (α:=ℝ) |>.mpr (mem_range.mp hj).le]
  apply mul_le_mul _ (width_le _ _) (abs_nonneg _) (by positivity)
  exact (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)).trans (stride_scale hn hm).2

set_option maxHeartbeats 2000000 in
theorem step_sep (hn : 1 ≤ n) (hm : n ≤ M) (hv : v ≠ 0) {i j : ℕ} (he : i ≠ j) :
    ∃ t, (M:ℝ)*maxWidth v ≤ n * |(((step M n v i) t - (step M n v j) t:ℤ):ℝ)| := by
  obtain ⟨t,ht⟩ := width_eq v
  have hp : 1 ≤ |(i:ℝ)-j| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr (show (i:ℤ) ≠ j by exact_mod_cast he))
  have h₁ := maxWidth_one hv
  refine ⟨t,?_⟩
  rw [step_dist,ht,← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by linarith)
  exact (stride_scale hn hm).1.trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hp) (by positivity))

end Erdos89.Scale
end
end


/- Placement -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open scoped Pointwise

variable {M n : ℕ} {v : Label} {s : ℝ} {A Y : Finset ℂ} {B : Finset Label}

set_option maxHeartbeats 2000000 in
def spanLen (M : ℕ) (v : Label) : ℝ := M * maxWidth v

set_option maxHeartbeats 2000000 in
def parent (z : ℂ → ℂ) (s : ℝ) (M : ℕ) (v : Label) :=
  coarse z (s / spanLen M v)

set_option maxHeartbeats 2000000 in
def Narrow (B : Finset Label) (D : ℝ) (n : ℕ) :=
  ∀ b ∈ B, ∀ c ∈ B, ∀ t, (n:ℝ) * |((b t-c t:ℤ):ℝ)| ≤ D/2

set_option maxHeartbeats 2000000 in
theorem span_ge (hv : v ≠ 0) (M : ℕ) : (M:ℝ) ≤ spanLen M v :=
  le_mul_of_one_le_right (Nat.cast_nonneg _) (maxWidth_one hv)

set_option maxHeartbeats 2000000 in
theorem narrow (hs : 0 < s) (hv : v ≠ 0) (hm : 4*n ≤ M)
    (h : ∀ x ∈ Y, ∀ y ∈ Y, (n:ℝ)*s*dist (z x) (z y) ≤ spanLen M v/4) :
    Narrow (Y.image (coarse z s)) (spanLen M v) n := by
  intro a ha b hb t
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  apply (mul_le_mul_of_nonneg_left (label_gap hs.le z x y t) (Nat.cast_nonneg n)).trans
  have h₁ : 4*(n:ℝ) ≤ M := by exact_mod_cast hm
  linarith [span_ge hv M,h x hx y hy]

set_option maxHeartbeats 2000000 in
abbrev Triple := ℂ × ℕ × Label

set_option maxHeartbeats 2000000 in
def place (z : ℂ → ℂ) (s : ℝ) (M n : ℕ) (v : Label) (p : Triple) : Label :=
  coarse z s p.1 + step M n v p.2.1 + p.2.2

set_option maxHeartbeats 2000000 in
theorem placement_parent {p q : Triple} (hn : 1 ≤ n) (hm : n ≤ M)
    (hv : v ≠ 0) (hs : 0 < s)
    (hb : Narrow B (spanLen M v) n)
    (hp : p ∈ A ×ˢ range n ×ˢ B) (hq : q ∈ A ×ˢ range n ×ˢ B)
    (he : place z s M n v p = place z s M n v q) (t : Bool) :
    |(((parent z s M v p.1 t - parent z s M v q.1 t):ℤ):ℝ)| ≤ 9 := by
  have h₀ := span_ge hv M
  have h₁ : 1 ≤ spanLen M v := (show 1 ≤ (M:ℝ) by exact_mod_cast hn.trans hm).trans h₀
  have hd : 0 < spanLen M v := by linarith
  have hh (i) : |((coarse z s p.1 i - coarse z s q.1 i:ℤ):ℝ)| ≤ 3*spanLen M v := by
    obtain ⟨hi,ha⟩ := mem_product.mp (mem_product.mp hp).2
    obtain ⟨hj,hc⟩ := mem_product.mp (mem_product.mp hq).2
    have hl := step_diam (v:=v) hn hm hi hj i
    rw [mul_assoc] at hl
    have hl' : |(((step M n v p.2.1) i - (step M n v q.2.1) i:ℤ):ℝ)| ≤ 2*spanLen M v := hl
    have hr := hb _ ha _ hc i
    have hr' : |((p.2.2 i-q.2.2 i:ℤ):ℝ)| ≤ spanLen M v/2 :=
      (le_mul_of_one_le_left (abs_nonneg _) (show 1 ≤ (n:ℝ) by exact_mod_cast hn)).trans hr
    have ht := congrArg (fun l : Label => (l i:ℝ)) he
    simp only [place,Pi.add_apply,Int.cast_add] at ht
    rw [Int.cast_sub,abs_le] at hl' hr' ⊢
    constructor <;> linarith
  have h₂ := label_dist hs.le z _ _ (by positivity) hh
  apply (label_gap (div_pos hs hd).le z p.1 q.1 t).trans
  rw [div_mul_eq_mul_div]
  have h₃ := (div_le_iff₀ hd).mpr
    (show s*dist (z p.1) (z q.1) ≤ 8*spanLen M v by linarith)
  linarith

set_option maxHeartbeats 2000000 in
theorem placement_inj (hn : 1 ≤ n) (hm : n ≤ M) (hv : v ≠ 0)
    (hb : Narrow B (spanLen M v) n) (ha : Set.InjOn (parent z s M v) (A : Set ℂ))
    (l : Label) :
    Set.InjOn (fun p : Triple => parent z s M v p.1)
      (↑((A ×ˢ range n ×ˢ B).filter fun p => place z s M n v p = l) : Set Triple) := by
  rintro ⟨x,i,a⟩ hp ⟨y,j,b⟩ hq he
  obtain ⟨hp',hp''⟩ := mem_filter.mp hp
  obtain ⟨hq',hq''⟩ := mem_filter.mp hq
  have hxy : x = y := ha (mem_product.mp hp').1 (mem_product.mp hq').1 he
  subst y
  have hh := hp''.trans hq''.symm
  simp only [place,add_assoc,add_right_inj] at hh
  have hij : i = j := by
    by_contra hne
    obtain ⟨t,ht⟩ := step_sep hn hm hv hne
    have h₁ := hb _ (mem_product.mp (mem_product.mp hp').2).2
      _ (mem_product.mp (mem_product.mp hq').2).2 t
    have h₂ : step M n v i t - step M n v j t = b t - a t := by
      have h₃ := congrFun hh t
      simp only [Pi.add_apply] at h₃
      omega
    rw [h₂,Int.cast_sub,abs_sub_comm,← Int.cast_sub] at ht
    have h₄ : 1 ≤ (M:ℝ) := by exact_mod_cast hn.trans hm
    change (n:ℝ) * |((a t-b t:ℤ):ℝ)| ≤ spanLen M v / 2 at h₁
    change spanLen M v ≤ _ at ht
    linarith [span_ge hv M]
  subst j
  rw [add_left_cancel hh]

end Erdos89.Scale
end
end


/- Dispersion -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open scoped Pointwise

variable {M n : ℕ} {v : Label} {s : ℝ} {A Y : Finset ℂ} {B : Finset Label}

open Erdos89.Additive

set_option maxHeartbeats 2000000 in
theorem place_bound (hn : 1 ≤ n) (hm : n ≤ M) (hv : v ≠ 0) (hs : 0 < s)
    (hb : Narrow B (spanLen M v) n) (ha : Set.InjOn (parent z s M v) (A : Set ℂ))
    (l : Label) :
    (((A ×ˢ range n ×ˢ B).filter fun p => place z s M n v p = l).card:ℝ) ≤ 361 := by
  rw [← card_image_iff.mpr (placement_inj hn hm hv hb ha l)]
  apply le_trans _ (show gridCount Bool 9 ≤ 361 by norm_num [gridCount])
  apply grid_card
  intro a hx b hy i
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
  rw [Nat.cast_ofNat]
  exact placement_parent hn hm hv hs hb (mem_filter.mp hp).1 (mem_filter.mp hq).1
    ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) i

set_option maxHeartbeats 2000000 in
theorem place_mem {X : Finset Label} {p : Triple}
    (hn : 1 ≤ n) (hm : n ≤ M) (ha : A.image (coarse z s) ⊆ X) (hb : B ⊆ X)
    (h : ∀ i : ℕ, i ≤ 2*M → i • v ∈ 4 • X - 4 • X)
    (hp : p ∈ A ×ˢ range n ×ˢ B) : place z s M n v p ∈ 6 • X - 4 • X := by
  obtain ⟨hx,hi,hb'⟩ := by simpa only [mem_product] using hp
  obtain ⟨a,h₁,b,h₂,he⟩ := mem_sub.mp (h _ (step_valid hn hm hi))
  have h₃ := ha (mem_image_of_mem _ hx)
  unfold place step
  rw [← he]
  refine mem_sub.mpr ⟨a + coarse z s p.1 + p.2.2,?_,b,h₂,by abel⟩
  rw [show (6:ℕ) = (4+1)+1 by decide,succ_nsmul,succ_nsmul]
  exact add_mem_add (add_mem_add h₁ h₃) (hb hb')

variable {E : Finset ℂ} {k : ℕ} {R T : ℝ}

set_option maxHeartbeats 2000000 in
def parents (E : Finset ℂ) (z : ℂ → ℂ) (s : ℝ) (M : ℕ) (v : Label) :=
  ((E.image (parent z s M v)).card:ℝ)

set_option maxHeartbeats 2000000 in
theorem label_dispersion (hn : 1 ≤ n) (hm : 4*n ≤ M) (hv : v ≠ 0) (hs : 0 < s)
    (hk : Small (E.image (coarse z s)) k)
    (h : ∀ i : ℕ, i ≤ 2*M → i • v ∈ 4 • E.image (coarse z s) - 4 • E.image (coarse z s))
    (hy : Y ⊆ E) (hl : ∀ x ∈ Y, ∀ y ∈ Y, (n:ℝ)*s*dist (z x) (z y) ≤ spanLen M v/4) :
    parents E z s M v * (n:ℝ) * (Y.image (coarse z s)).card ≤
      361*exp (10*k)*(E.image (coarse z s)).card := by
  obtain ⟨A,ha,hA,hi⟩ := representatives E (parent z s M v)
  let X := E.image (coarse z s)
  let D := 6 • X - 4 • X
  let B := Y.image (coarse z s)
  have hm' : n ≤ M := by omega
  have h₁ : ∀ p ∈ A ×ˢ range n ×ˢ B, place z s M n v p ∈ D := fun _ hp =>
    place_mem hn hm' (image_mono _ ha) (image_mono _ hy) h hp
  have h₂ := fibers h₁ (fun l _ => place_bound hn hm' hv hs (narrow hs hv hm hl) hi l)
  have h₃ : (D.card:ℝ) ≤ exp (10*k)*X.card := by
    simpa only [Nat.cast_ofNat,show (6:ℝ)+4 = 10 by norm_num] using hk.growth 6 4
  rw [card_product,card_product,card_range,hA] at h₂
  push_cast at h₂
  unfold parents
  change _ * _ * (B.card:ℝ) ≤ _ * (X.card:ℝ)
  linarith

set_option maxHeartbeats 2000000 in
theorem Extraction.dispersion (he : Extraction P z ρ R T s E)
    (hn : 1 ≤ n) (hm : 4*n ≤ M) (hv : v ≠ 0) (hk : Small (E.image (coarse z s)) k)
    (h : ∀ i : ℕ, i ≤ 2*M → i • v ∈ 4 • E.image (coarse z s) - 4 • E.image (coarse z s))
    (hy : Y ⊆ E) (hl : ∀ x ∈ Y, ∀ y ∈ Y, (n:ℝ)*s*dist (z x) (z y) ≤ spanLen M v/4) :
    parents E z s M v * (n:ℝ) * Y.card ≤ 361*exp (10*k)*T^16*P.card := by
  let X := E.image (coarse z s)
  let B := Y.image (coarse z s)
  have ht : (X.card:ℝ)*Y.card ≤ B.card*(T^16*P.card) := by
    have hi : ∀ x ∈ Y, coarse z s x ∈ B := fun _ hx => mem_image_of_mem _ hx
    rw [← freq_sum hi,mul_sum,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    exact le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (card_le_card (filter_subset_filter _ hy))) (Nat.cast_nonneg _)) (he.size x (hy hx))
  have h₁ := label_dispersion hn hm hv he.pos hk h hy hl
  have hp : 0 ≤ parents E z s M v := Nat.cast_nonneg _
  have h₂ := mul_le_mul_of_nonneg_left ht (show 0 ≤ parents E z s M v * n by positivity)
  have h₃ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ T^16*P.card by positivity)
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<X.card from Nat.cast_pos.mpr (card_pos.mpr hk.nonempty))
  unfold X B at *
  linarith

end Erdos89.Scale
end
end


/- Spread -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open scoped Pointwise

variable {M n : ℕ} {v : Label} {s : ℝ} {A Y : Finset ℂ} {B : Finset Label}

open Erdos89.Additive
variable {E : Finset ℂ} {k : ℕ} {R T D : ℝ}

set_option maxHeartbeats 2000000 in
def rowCount (E : Finset ℂ) (z : ℂ → ℂ) : ℝ := (E.image (grid z)).card

structure Spread (E : Finset ℂ) (z : ℂ → ℂ) (M : ℕ) (D : ℝ) (N : ℕ) : Prop where
  nonempty : E.Nonempty
  bound : ∀ n : ℕ, 1 ≤ n → 4*n ≤ M → ∀ Y ⊆ E,
    (∀ x ∈ Y, ∀ y ∈ Y, (n:ℝ)*dist (z x) (z y) ≤ 1/4) →
    rowCount E z * n * Y.card ≤ D*N

set_option maxHeartbeats 2000000 in
theorem Extraction.spread (he : Extraction P z ρ R T s E)
    (hr : 0 < ρ) (hk : 64*T^80 ≤ exp k) (hk' : 0 < k) (hm : 1 ≤ M)
    (h : 8 * ρ * exp (Additive.loss k) * (4*(M:ℝ)+1)^(rankBound k) < 1) :
    ∃ t : ℝ, 0 < t ∧ rowCount E (scaleBy t z)*ρ ≤ 100352*T^8 ∧
      Spread E (scaleBy t z) M (361*exp (10*k)*T^16) P.card := by
  let X := E.image (coarse z s)
  have hp : (0:ℝ) < X.card := by
    by_contra! hu
    have h₁ : 1 ≤ 8 * (X.card:ℝ) * ρ := he.lower
    linarith [mul_nonpos_of_nonpos_of_nonneg hu hr.le]
  have h₁ : Small X k := ⟨hk',card_pos.mp (Nat.cast_pos.mp hp),
    he.diff.trans (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _))⟩
  have h₂ : exp (Additive.loss k) * (2*((2*M:ℕ):ℝ)+1)^rankBound k < X.card := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 8*ρ by positivity)
    have hh : 1 ≤ 8 * (X.card:ℝ) * ρ := he.lower
    push_cast
    rw [show (2:ℝ)*(2*M) = 4*M by ring]
    linarith
  obtain ⟨v,hv,h₃⟩ := h₁.long (detects_grid _) h₂
  have hs := he.pos
  have h₄ : 1 ≤ spanLen M v := (show (1:ℝ) ≤ M by exact_mod_cast hm).trans (span_ge hv M)
  have h₅ : 0 < spanLen M v := by linarith
  let t := s/spanLen M v
  have ht : 0 < t := by unfold t; positivity
  refine ⟨t,ht,?_,image_nonempty.mp h₁.nonempty,?_⟩
  · have hf := fewer (U:=E) z ht.le (div_le_self hs.le h₄)
    have h₆ := mul_le_mul_of_nonneg_right hf hr.le
    have h₇ := he.upper
    change ((E.image (coarse z (s/spanLen M v))).card:ℝ)*ρ ≤ _
    linarith
  intro n hn hn' Y hy hl
  apply he.dispersion hn hn' hv h₁ h₃ hy
  intro x hx y hy'
  have h₆ := hl _ hx _ hy'
  rw [dist_eq_norm,scale_dist ht.le] at h₆
  unfold t at h₆
  linarith [mul_le_mul_of_nonneg_right (show (n:ℝ)*s*dist (z x) (z y) / spanLen M v ≤ 1/4 by
     convert h₆ using 1; ring) h₅.le,
    div_mul_cancel₀ ((n:ℝ)*s*dist (z x) (z y)) h₅.ne']

set_option maxHeartbeats 2000000 in
theorem Coordinate.scale (a : Coordinate P) (hs : 0 < s) :
    ∃ b : Coordinate P, b.val = scaleBy s a.val ∧ b.slope = a.slope := by
  have hs' : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  refine ⟨⟨scaleBy s a.val,?_,a.slope,?_⟩,rfl,rfl⟩
  · exact fun x hx y hy e => a.inj hx hy (mul_left_cancel₀ hs' e)
  intro g x hx y hy
  simp only [scaleBy,← mul_sub,a.rel g x hx y hy]
  ring

end Erdos89.Scale
end
end


/- SlopeMarks -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

variable {E : Finset ℂ} {a : Coordinate P} {u : ℂ} {n M : ℕ}
    {g : Motion} {D : ℝ} {p q : Segment}

set_option maxHeartbeats 2000000 in
abbrev Tag := Label × Label

set_option maxHeartbeats 2000000 in
def output (z : ℂ → ℂ) (u : ℂ) (y : ℂ) := z y / u

set_option maxHeartbeats 2000000 in
def res (z : ℂ → ℂ) (u : ℂ) (p : Segment) := output z u p.2 - z p.1

set_option maxHeartbeats 2000000 in
def tag (z : ℂ → ℂ) (u : ℂ) (n : ℕ) (p : Segment) : Tag :=
  (grid (output z u) p.2,Axes.plane.cell ((8*(n:ℂ)) * res z u p))

set_option maxHeartbeats 2000000 in
def Close (a : Coordinate P) (u : ℂ) (n : ℕ) (g : Motion) : Prop :=
  32*(n:ℝ)*‖a.slope g/u - 1‖ ≤ 1

set_option maxHeartbeats 2000000 in
theorem tag_sep (h : tag z u n p = tag z u n q) (he : p.2 = q.2) :
    (n:ℝ)*dist (z p.1) (z q.1) ≤ 1/4 := by
  have hi : Axes.plane.cell ((8*(n:ℂ)) * res z u p) =
      Axes.plane.cell ((8*(n:ℂ)) * res z u q) := congrArg Prod.snd h
  have hh := Axes.plane.near hi
  rw [← mul_sub,res,res,he,sub_sub_sub_cancel_left,norm_mul,norm_mul,Complex.norm_natCast,
    Complex.norm_ofNat,← dist_eq_norm,dist_comm] at hh
  linarith

set_option maxHeartbeats 2000000 in
theorem out_rel (he : E ⊆ P)
    (hp : p ∈ matchesOf (E ×ˢ E) g) (hq : q ∈ matchesOf (E ×ˢ E) g) (a : Coordinate P) (u : ℂ) :
    output a.val u p.2 - output a.val u q.2 = (a.slope g / u) * (a.val p.1 - a.val q.1) := by
  have hs : matchesOf (E ×ˢ E) g ⊆ matchesOf (P ×ˢ P) g :=
    filter_subset_filter _ (product_subset_product he he)
  rw [output,output,← sub_div,a.rel _ _ (hs hp) _ (hs hq),div_mul_eq_mul_div]

set_option maxHeartbeats 2000000 in
theorem Close.norms (h : Close a u n g) (hn : 1 ≤ n) :
    1/2 ≤ ‖a.slope g/u‖ ∧ ‖a.slope g/u‖ ≤ 2 := by
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  unfold Close at h
  have hs : ‖a.slope g/u-1‖ ≤ 1/2 := by nlinarith [norm_nonneg (a.slope g/u-1)]
  have h₁ := abs_le.mp ((abs_norm_sub_norm_le (a.slope g/u) 1).trans hs)
  rw [norm_one] at h₁
  constructor <;> linarith

set_option maxHeartbeats 2000000 in
theorem Close.targets (h : Close a u n g) (hn : 1 ≤ n) (he : E ⊆ P)
    (hp : p ∈ matchesOf (E ×ˢ E) g) (hq : q ∈ matchesOf (E ×ˢ E) g)
    (hs : grid a.val p.1 = grid a.val q.1) :
    ‖output a.val u p.2 - output a.val u q.2‖ ≤ 4 := by
  have ht := Axes.plane.near (x:=a.val p.1) (y:=a.val q.1) hs
  rw [out_rel he hp hq,norm_mul]
  exact (mul_le_mul (h.norms hn).2 ht (norm_nonneg _) (by norm_num)).trans (by norm_num)

set_option maxHeartbeats 2000000 in
theorem Close.residual (h : Close a u n g) (hn : 1 ≤ n) (he : E ⊆ P)
    (hp : p ∈ matchesOf (E ×ˢ E) g) (hq : q ∈ matchesOf (E ×ˢ E) g)
    (ht : grid (output a.val u) p.2 = grid (output a.val u) q.2) :
    ‖(8*(n:ℂ)) * res a.val u p - (8*(n:ℂ)) * res a.val u q‖ ≤ 1 := by
  have hs := Axes.plane.near (x:=output a.val u p.2) (y:=output a.val u q.2) ht
  rw [out_rel he hp hq,norm_mul] at hs
  have h₁ : ‖a.val p.1 - a.val q.1‖ ≤ 4 := by
    nlinarith [(h.norms hn).1,norm_nonneg (a.val p.1 - a.val q.1)]
  have h₂ : res a.val u p - res a.val u q =
      (a.slope g/u - 1) * (a.val p.1-a.val q.1) := by
    rw [res,res,sub_sub_sub_comm,out_rel he hp hq,sub_mul,one_mul]
  rw [← mul_sub,h₂,norm_mul,norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_ofNat]
  unfold Close at h
  linarith [mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ (n:ℝ)*‖a.slope g/u - 1‖ by positivity)]

end Erdos89.Scale
end
end


/- TagCount -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

variable {E : Finset ℂ} {a : Coordinate P} {u : ℂ} {n M : ℕ}
    {g : Motion} {D : ℝ} {p q : Segment}

set_option maxHeartbeats 2000000 in
theorem planar_fiber {α : Type*} {A : Finset α} {f : α → ℂ}
    (h : ∀ p ∈ A, ∀ q ∈ A, ‖f p - f q‖ ≤ 4) :
    ((A.image (Axes.plane.cell ∘ f)).card:ℝ) ≤ 121 := by
  apply le_trans _ (show gridCount Bool 5 ≤ 121 by norm_num [gridCount])
  apply grid_card
  intro x hx y hy i
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
  apply (Axes.plane.gap (f p) (f q) i).trans
  push_cast
  linarith [h p hp q hq]

set_option maxHeartbeats 2000000 in
def visible (E : Finset ℂ) (g : Motion) (z : ℂ → ℂ) (u : ℂ) (n : ℕ) :=
  (matchesOf (E ×ˢ E) g).image (tag z u n)

set_option maxHeartbeats 2000000 in
theorem Close.visible_targets (h : Close a u n g) (hn : 1 ≤ n) (he : E ⊆ P) :
    (((visible E g a.val u n).image Prod.fst).card:ℝ) ≤ rowCount E a.val * 121 := by
  let A := matchesOf (E ×ˢ E) g
  let f := fun p : Segment => grid a.val p.1
  let b := fun p : Segment => output a.val u p.2
  let F := Axes.plane.cell ∘ b
  let R := E.image (grid a.val)
  have hs : (visible E g a.val u n).image Prod.fst ⊆
      R.biUnion (fun i => (A.filter (fun p => f p = i)).image F) := by
    intro i hi
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hc
    have hm : f p ∈ R := mem_image_of_mem _ (mem_product.mp (mem_matchesOf.mp hp).1).1
    exact mem_biUnion.mpr ⟨_,hm,mem_image_of_mem _ (mem_filter.mpr ⟨hp,rfl⟩)⟩
  apply (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)).trans
  unfold rowCount
  rw [Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i _
  apply planar_fiber (f:=b)
  intro p hp q hq
  exact h.targets hn he (mem_filter.mp hp).1 (mem_filter.mp hq).1
    ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)

set_option maxHeartbeats 2000000 in
theorem Close.visible_fiber (h : Close a u n g) (hn : 1 ≤ n) (he : E ⊆ P) (i : Label) :
    (((visible E g a.val u n).filter fun t => t.1 = i).card:ℝ) ≤ 121 := by
  let S := (visible E g a.val u n).filter fun t => t.1 = i
  let A := (matchesOf (E ×ˢ E) g).filter fun p => grid (output a.val u) p.2 = i
  let f := fun p => (8*(n:ℂ)) * res a.val u p
  have hi : Set.InjOn Prod.snd (S : Set Tag) :=
    fun _ hp _ hq eq => Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) eq
  have hs : S.image Prod.snd ⊆ A.image (Axes.plane.cell ∘ f) := by
    intro b hb
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hb
    obtain ⟨hc',heq⟩ := mem_filter.mp hc
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hc'
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hp,heq⟩)
  rw [← card_image_iff.mpr hi]
  apply (Nat.cast_le.mpr (card_le_card hs)).trans
  apply planar_fiber
  intro p hp q hq
  exact (h.residual hn he (mem_filter.mp hp).1 (mem_filter.mp hq).1
    ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)).trans (by norm_num)

set_option maxHeartbeats 2000000 in
theorem Close.visible_count (h : Close a u n g) (hn : 1 ≤ n) (he : E ⊆ P) :
    ((visible E g a.val u n).card:ℝ) ≤ rowCount E a.val * 14641 := by
  apply le_trans (b:=(((visible E g a.val u n).image Prod.fst).card:ℝ)*121)
  · exact fibers (fun _ hp => mem_image_of_mem _ hp) (fun i _ => h.visible_fiber hn he i)
  linarith [h.visible_targets hn he]

set_option maxHeartbeats 2000000 in
theorem Close.visible_sum (h : Close a u n g) (hn : 1 ≤ n) (he : E ⊆ P) :
    ∑ c ∈ visible E g a.val u n, freq E (grid (output a.val u)) c.1 ≤
    121 * P.card := by
  let F := grid (output a.val u)
  let B := E.image F
  have hs : ∀ c ∈ visible E g a.val u n, c.1 ∈ B := by
    intro c hc
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hc
    exact mem_image_of_mem F (mem_product.mp (mem_matchesOf.mp hp).1).2
  apply (sum_weight_le hs (fun i _ => h.visible_fiber hn he i) (freq E F)
    (fun _ _ => freq_nonneg ..)).trans
  rw [freq_sum (show ∀ x ∈ E, F x ∈ B from fun _ hx => mem_image_of_mem _ hx)]
  gcongr

end Erdos89.Scale
end
end


/- TagWeights -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

variable {E : Finset ℂ} {a : Coordinate P} {u : ℂ} {n M : ℕ}
    {g : Motion} {D : ℝ} {p q : Segment}

set_option maxHeartbeats 2000000 in
theorem Spread.row_pos {N : ℕ} (h : Spread E z M D N) : 0 < rowCount E z :=
  Nat.cast_pos.mpr (card_pos.mpr (h.nonempty.image _))

set_option maxHeartbeats 2000000 in
theorem Spread.tag_size {N : ℕ} (h : Spread E z M D N) (hn : 1 ≤ n) (hm : 4*n ≤ M)
    (u : ℂ) (c : Tag) :
    rowCount E z * n * (part (E ×ˢ E) (tag z u n) c).card ≤
      D*N*freq E (grid (output z u)) c.1 := by
  let S := part (E ×ˢ E) (tag z u n) c
  let A := E.filter fun y => grid (output z u) y = c.1
  have hs : ∀ p ∈ S, p.2 ∈ A := by
    intro p hp
    obtain ⟨hx,he⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_product.mp hx).2,congrArg Prod.fst he⟩
  change _ * _ * (S.card:ℝ) ≤ D * N * (A.card:ℝ)
  rw [card_eq_sum_card_fiberwise hs,Nat.cast_sum,mul_sum,mul_comm (D*N),← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro y _
  let B := S.filter fun p => p.2 = y
  have hi : Set.InjOn Prod.fst (B : Set Segment) :=
    fun _ hp _ hq eq => Prod.ext eq ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  rw [← card_image_iff.mpr hi]
  apply h.bound n hn hm
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  intro x hx x' hx'
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hx'
  obtain ⟨hp',ep⟩ := mem_filter.mp hp
  obtain ⟨hq',eq⟩ := mem_filter.mp hq
  exact tag_sep ((mem_filter.mp hp').2.trans (mem_filter.mp hq').2.symm) (ep.trans eq.symm)

set_option maxHeartbeats 2000000 in
theorem Spread.tag_load (h : Spread E z M D P.card) (hn : 1 ≤ n) (hm : 4*n ≤ M)
    (hd : 0 < δ) (hδ : D ≤ δ^2*n) (hH : 2 ≤ H) (hr : rowCount E z ≤ δ*H)
    (u : ℂ) (c : Tag) :
    loadPart P H (part (E ×ˢ E) (tag z u n) c) ≤
      3*δ*((P.card:ℝ)/rowCount E z + freq E (grid (output z u)) c.1) := by
  let W := freq E (grid (output z u)) c.1
  let V := (P.card:ℝ)/rowCount E z
  let A := part (E ×ˢ E) (tag z u n) c
  have hp := h.row_pos
  have hv : 0 ≤ V := by unfold V; positivity
  have hw : 0 ≤ W := freq_nonneg ..
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have ha : (A.card:ℝ) ≤ δ^2 * (V*W) := by
    have h₁ : rowCount E z * n * A.card ≤ D*P.card*W := h.tag_size hn hm u c
    have h₂ := h₁.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _)) hw)
    apply le_of_mul_le_mul_left _ (show 0 < rowCount E z * n by positivity)
    apply h₂.trans_eq
    unfold V
    field_simp
  have hb : √(A.card:ℝ) ≤ δ * (V+W) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,ha.trans ?_⟩
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
  have hh : (P.card:ℝ)/H ≤ δ*V := by
    have hh' : 0 < H := by linarith
    unfold V
    rw [← mul_div_assoc,div_le_div_iff₀ hh' hp]
    linarith [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α:=ℝ) P.card)]
  change √(A.card:ℝ)+2*(P.card/H) ≤ 3*δ*(V+W)
  linarith [mul_nonneg hd.le hw]

set_option maxHeartbeats 2000000 in
theorem Spread.total_load (h : Spread E a.val M D P.card) (he : E ⊆ P)
    (hn : 1 ≤ n) (hm : 4*n ≤ M) (hd : 0 < δ) (hδ : D ≤ δ^2*n)
    (hH : 2 ≤ H) (hr : rowCount E a.val ≤ δ*H) (hg : Close a u n g) :
    ∑ c ∈ visible E g a.val u n, loadPart P H (part (E ×ˢ E) (tag a.val u n) c) ≤
      (50000*δ)*P.card := by
  apply (sum_le_sum fun c _ => h.tag_load hn hm hd hδ hH hr u c).trans
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
  have hc := hg.visible_count hn he
  have hs := hg.visible_sum hn he
  have hp := h.row_pos
  have he' := mul_le_mul_of_nonneg_right hc (show 0 ≤ (P.card:ℝ)/rowCount E a.val by positivity)
  rw [show rowCount E a.val * 14641 * ((P.card:ℝ)/rowCount E a.val) = 14641 * P.card by field_simp] at he'
  apply (mul_le_mul_of_nonneg_left (add_le_add he' hs) (by positivity : 0 ≤ 3*δ)).trans
  linarith [mul_nonneg hd.le (Nat.cast_nonneg (α:=ℝ) P.card)]

end Erdos89.Scale
end
end


/- SlopeBound -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

variable {E : Finset ℂ} {a : Coordinate P} {u : ℂ} {n M : ℕ}
    {g : Motion} {D : ℝ} {p q : Segment}

set_option maxHeartbeats 2000000 in
def SlopeBound (a : Coordinate P) (E : Finset ℂ) (H : ℝ) (n : ℕ) (η : ℝ) :=
  ∀ u : ℂ, u ≠ 0 → ∀ G : Finset Motion,
    (∀ g ∈ G, Middle P H g ∧ Close a u n g) →
      ∑ g ∈ G, mass E g ^ 2 ≤ η * P.card^3

set_option maxHeartbeats 2000000 in
theorem SlopeBound.mono {η η' : ℝ} {U : Finset ℂ} (h : SlopeBound a E H n η)
    (hu : U ⊆ E) (he : η ≤ η') : SlopeBound a U H n η' := by
  intro u h₀ G hg
  apply le_trans _ ((h u h₀ G hg).trans (mul_le_mul_of_nonneg_right he (by positivity)))
  apply sum_le_sum
  intro g _
  rw [← pop_full,← pop_full]
  exact pow_le_pow_left₀ (pop_nonneg ..) (pop_mono (product_subset_product hu hu) _) _

set_option maxHeartbeats 2000000 in
theorem Spread.slope (h : Spread E a.val M D P.card) (he : E ⊆ P)
    (hC : SparseCount C) (hc : 0 ≤ C) (hH : 2 ≤ H)
    (hn : 1 ≤ n) (hm : 4*n ≤ M) (hd : 0 < δ) (hd' : 50000*δ ≤ 1)
    (hδ : D ≤ δ^2*n) (hr : rowCount E a.val ≤ δ*H) :
    SlopeBound a E H n (3200000*δ*C*L P.card) := by
  intro u _ G hg
  simp_rw [← pop_full]
  have hp := card_pos.mpr (h.nonempty.mono he)
  apply (hC.partition hc hH hp (fun g h => (hg g h).1) (product_subset_product he he)
    (tag a.val u n) (by positivity : 0 ≤ 50000*δ) hd'
    (fun g h' => h.total_load he hn hm hd hδ hH hr (hg g h').2)).trans_eq
  ring

open Erdos89.Additive
variable {T R : ℝ} {k : ℕ}

set_option maxHeartbeats 2000000 in
theorem Budget.slopes (h : Budget P a.val H T R)
    (hC : SparseCount C) (hc : 0 ≤ C) (hH : 2 ≤ H)
    (hp : 0 < P.card) (hr : 0 < ρ) (hr' : ρ ≤ 1) (hv : 1 < ρ*P.card)
    (ht : 1 ≤ T) (hd : 2048000*T^9 ≤ H^2 * ρ) (he : 100*R ≤ (P.card:ℝ)^2)
    (hk : 64*T^80 ≤ exp k) (hk' : 0 < k) (hm : 1 ≤ M)
    (hM : 8 * ρ * exp (Additive.loss k) * (4*(M:ℝ)+1)^(rankBound k) < 1) :
    ∃ s E, Extraction P a.val ρ R T s E ∧
      ∀ n : ℕ, 1 ≤ n → 4*n ≤ M →
      ∀ δ : ℝ, 0 < δ → 50000*δ ≤ 1 → 361*exp (10*k)*T^16 ≤ δ^2*n →
      100352*T^8 ≤ δ*H*ρ → SlopeBound a E H n (3200000*δ*C*L P.card) := by
  obtain ⟨s,E,hE⟩ := h.extract a.inj hp hr hr' hv ht hd he
  obtain ⟨t,ht',hr₁,hs⟩ := hE.spread hr hk hk' hm hM
  obtain ⟨b,hb,hb'⟩ := a.scale ht'
  rw [← hb] at hs hr₁
  refine ⟨s,E,hE,?_⟩
  intro n hn hn' δ hδ hδ' hh hR
  have hu := hs.slope hE.sub hC hc hH hn hn' hδ hδ' hh
    (le_of_mul_le_mul_right (hr₁.trans hR) hr)
  simpa only [SlopeBound,Close,hb'] using hu

end Erdos89.Scale
end
end


/- SlopeClasses -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

variable {E : Finset ℂ} {a : Coordinate P} {u : ℂ} {n M : ℕ}
    {g : Motion} {D : ℝ} {p q : Segment}

variable {ι : Type*} [DecidableEq ι] {η : ℝ} {S : Finset Comparison}

set_option maxHeartbeats 2000000 in
theorem SlopeBound.comparisons (h : SlopeBound a E H n η)
    (hs : S ⊆ all E) (hu : u ≠ 0)
    (hg : ∀ x ∈ S, Middle P H (ofPair x) ∧ Close a u n (ofPair x)) :
    (S.card:ℝ) ≤ η * P.card^3 := by
  apply (count_motions hs).trans
  apply h _ hu
  intro g hm
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
  exact hg x hx

set_option maxHeartbeats 2000000 in
theorem SlopeBound.classes (h : SlopeBound a E H n η)
    (hs : S ⊆ all E) (hg : ∀ x ∈ S, Middle P H (ofPair x))
    (f : Comparison → ι)
    (hf : ∀ x ∈ S, ∃ u : ℂ, u ≠ 0 ∧ ∀ y ∈ S, f y = f x → Close a u n (ofPair y)) :
    (S.card:ℝ) ≤ (S.image f).card * (η * P.card^3) := by
  rw [card_eq_sum_card_fiberwise (f:=f) (t:=S.image f)
    (fun _ hx => mem_image_of_mem _ hx),Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i hi
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨u,hu,hh⟩ := hf x hx
  exact h.comparisons ((filter_subset _ _).trans hs) hu (fun _ hy =>
    ⟨hg _ (mem_filter.mp hy).1,hh _ (mem_filter.mp hy).1 (mem_filter.mp hy).2⟩)

set_option maxHeartbeats 2000000 in
theorem SlopeBound.first [Nonempty ι] (h : SlopeBound a E H n η)
    (hC : SparseCount C) (hc : 0 ≤ C) (hH : 2 ≤ H) (hn : 0 < P.card)
    (he : E ⊆ P) (hs : S ⊆ all E) (hg : ∀ x ∈ S, Middle P H (ofPair x))
    (f : Segment → ι) {m : ℕ} (hm : ∀ g, (seen S f g).card ≤ m)
    (hf : ∀ x ∈ S, ∃ u : ℂ, u ≠ 0 ∧ ∀ y ∈ S, f (left y) = f (left x) → Close a u n (ofPair y))
    (hd : 1/H ≤ δ^2) (hd' : 0 < δ) (hη : 0 ≤ η) :
    (S.card:ℝ) ≤ m*(32*δ*C*P.card^3*L P.card) + 1/δ^4*(η * P.card^3) := by
  let T := fun x => ((part (P ×ˢ P) f (f (left x))).card:ℝ) ≤ (δ^2*P.card)^2
  let A := S.filter T
  let B := S.filter fun x => ¬T x
  have h₀ : A.card+B.card = S.card := card_filter_add_card_filter_not _
  have hs' : S ⊆ all P := hs.trans (comparisons_mono (offDiag_mono he) _)
  rw [← h₀,Nat.cast_add]
  apply add_le_add
  · apply hC.many_marks hc hH ((filter_subset _ _).trans hs') (fun x hx => hg _ (mem_filter.mp hx).1)
      f _ hd hd'.le (fun _ hx => (mem_filter.mp hx).2)
    exact fun g => (card_le_card (image_mono _ (filter_subset_filter _ (filter_subset _ _)))).trans (hm g)
  let I := B.image (f ∘ left)
  have hb : B ⊆ S := filter_subset _ _
  have hs₁ := h.classes (hb.trans hs) (fun x hx => hg _ (hb hx)) (f ∘ left)
    (fun x hx => by
      obtain ⟨u,hu,hh⟩ := hf x (hb hx)
      exact ⟨u,hu,fun y hy => hh y (hb hy)⟩)
  apply hs₁.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hi : I ⊆ (P ×ˢ P).image f := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact mem_image_of_mem _ (mem_matchesOf.mp (left_mem (hs' (hb hx)))).1
  have hv : (I.card:ℝ)*(δ^2*P.card)^2 ≤ (P.card:ℝ)^2 := by
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans (b:=∑ i ∈ I, freq (P ×ˢ P) f i)
    · apply sum_le_sum
      intro i hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      exact le_of_not_ge (mem_filter.mp hx).2
    apply (sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => freq_nonneg ..)).trans_eq
    rw [freq_sum (fun _ hx => mem_image_of_mem _ hx),card_product,Nat.cast_mul,sq]
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < (P.card:ℝ)^2 by positivity)
  change (I.card:ℝ) * δ^4 * _ ≤ _
  linarith

end Erdos89.Scale
end
end


/- Relative -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

variable {E : Finset ℂ} {a : Coordinate P} {u : ℂ} {n M : ℕ}
    {g : Motion} {D : ℝ} {p q : Segment}

variable {v t : ℂ}

set_option maxHeartbeats 2000000 in
def Approx (n : ℕ) (u t : ℂ) := u ≠ 0 ∧ 1024*(n:ℝ)*‖t-u‖ ≤ ‖u‖

set_option maxHeartbeats 2000000 in
def stretch (n : ℕ) (i : ℤ) (u : ℂ) := (256*(n:ℂ)) * scaledSlope u i

set_option maxHeartbeats 2000000 in
def chart (n : ℕ) (u : ℂ) : ℤ × Label :=
  (bin ‖u‖,Axes.plane.cell (stretch n (bin ‖u‖) u))

set_option maxHeartbeats 2000000 in
theorem chart_dist (n : ℕ) (i : ℤ) (u v : ℂ) :
    ‖stretch n i v - stretch n i u‖ = 256*(n:ℝ)*‖v-u‖/exp i := by
  rw [stretch,stretch,← mul_sub,scaledSlope,scaledSlope,← sub_div,norm_mul,norm_mul,
    Complex.norm_natCast,Complex.norm_ofNat,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (exp_pos _),mul_div_assoc]

set_option maxHeartbeats 2000000 in
theorem Approx.level (h : Approx n u t) (hn : 1 ≤ n) :
    |bin ‖u‖ - bin ‖t‖| ≤ 9 := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hu : 0 < ‖u‖ := norm_pos_iff.mpr h.1
  have hb : 2 * ‖t-u‖ ≤ ‖u‖ := by nlinarith [h.2,norm_nonneg (t-u)]
  have he := abs_le.mp (abs_norm_sub_norm_le t u)
  exact bin_near hu (by linarith) (by linarith) (by linarith)

set_option maxHeartbeats 2000000 in
theorem level_bounds (hu : u ≠ 0) :
    exp (bin ‖u‖) ≤ ‖u‖ ∧ ‖u‖ ≤ 3*exp (bin ‖u‖) := by
  have h := scaled_bounds (norm_pos_iff.mpr hu) rfl
  rw [scaledSlope,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),
    le_div_iff₀ (by positivity),one_mul,div_le_iff₀ (by positivity)] at h
  exact h

set_option maxHeartbeats 2000000 in
theorem Approx.unit (h : Approx n u t) :
    ‖stretch n (bin ‖u‖) t - stretch n (bin ‖u‖) u‖ ≤ 1 := by
  rw [chart_dist,div_le_iff₀ (by positivity)]
  linarith [h.2,(level_bounds h.1).2,exp_pos (bin ‖u‖:ℝ)]

set_option maxHeartbeats 2000000 in
theorem Approx.close (h : Approx n u (a.slope g)) (hv : v ≠ 0)
    (he : chart n u = chart n v) : Close a v n g := by
  have hi : bin ‖u‖ = bin ‖v‖ := congrArg Prod.fst he
  have hx := Axes.plane.near (x:=stretch n (bin ‖u‖) u) (y:=stretch n (bin ‖v‖) v)
    (congrArg Prod.snd he)
  have hy := h.unit
  rw [hi] at hx hy
  have hh := (norm_sub_le_norm_sub_add_norm_sub (stretch n (bin ‖v‖) (a.slope g))
    (stretch n (bin ‖v‖) u) (stretch n (bin ‖v‖) v)).trans (add_le_add hy hx)
  rw [chart_dist,div_le_iff₀ (by positivity)] at hh
  unfold Close
  rw [div_sub_one hv,norm_div,← mul_div_assoc,div_le_iff₀ (norm_pos_iff.mpr hv)]
  linarith [(level_bounds hv).1,norm_nonneg v]

set_option maxHeartbeats 2000000 in
theorem chart_count {I : Finset (ℤ × Label)} (hn : 1 ≤ n)
    (h : ∀ c ∈ I, ∃ u, Approx n u t ∧ chart n u = c) :
    I.card ≤ 2299 := by
  let J := Icc (bin ‖t‖-9) (bin ‖t‖+9)
  have hj : ∀ c ∈ I, c.1 ∈ J := by
    intro c hc
    obtain ⟨u,hu,rfl⟩ := h c hc
    have hh := abs_le.mp (hu.level hn)
    change bin ‖u‖ ∈ Icc _ _
    exact mem_Icc.mpr (by omega)
  have he (i) : (((I.filter fun c => c.1 = i).card):ℝ) ≤ 121 := by
    let S := I.filter fun c => c.1 = i
    have hs : Set.InjOn Prod.snd (S:Set (ℤ × Label)) :=
      fun _ hx _ hy eq => Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) eq
    rw [← card_image_iff.mpr hs]
    apply le_trans _ (show gridCount Bool 5 ≤ 121 by norm_num [gridCount])
    apply grid_card
    intro a ha b hb j
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    obtain ⟨u,hu,rfl⟩ := h x (mem_filter.mp hx).1
    obtain ⟨v,hv,rfl⟩ := h y (mem_filter.mp hy).1
    have h₁ : bin ‖u‖ = i := (mem_filter.mp hx).2
    have h₂ : bin ‖v‖ = i := (mem_filter.mp hy).2
    have hu' := hu.unit
    have hv' := hv.unit
    rw [h₁,norm_sub_rev] at hu'
    rw [h₂] at hv'
    have hh := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hu' hv')
    simp only [chart,h₁,h₂]
    apply (Axes.plane.gap _ _ j).trans
    push_cast
    linarith
  have hc := fibers hj (fun i _ => he i)
  rw [show J.card = 19 by unfold J;rw [Int.card_Icc];omega] at hc
  norm_num at hc
  exact_mod_cast hc

end Erdos89.Scale
end
end


/- Gap -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

variable {E : Finset ℂ} {a : Coordinate P} {u : ℂ} {n M : ℕ}
    {g : Motion} {D : ℝ} {p q : Segment}

set_option maxHeartbeats 2000000 in
theorem approx_div {z w x y t : ℂ} {r : ℝ} (hr : 0 < r) (hn : 1 ≤ n)
    (hz : 4096*n*r ≤ ‖z‖) (hw : 4096*n*r ≤ ‖w‖) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r)
    (he : w-y = t*(z-x)) : Approx n (w/z) t := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := by linarith
  have hz' := norm_pos_iff.mp ((show 0 < 4096*(n:ℝ)*r by positivity).trans_le hz)
  have hw' := norm_pos_iff.mp ((show 0 < 4096*(n:ℝ)*r by positivity).trans_le hw)
  refine ⟨div_ne_zero hw' hz',?_⟩
  have h₁ : t-w/z = (t*x-y)/z := by
    apply (eq_div_iff hz').mpr
    rw [sub_mul,div_mul_cancel₀ _ hz']
    linear_combination -he
  have h₂ : ‖t*x-y‖ ≤ ‖t‖*r+r := by
    apply (norm_sub_le ..).trans
    rw [norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hx (norm_nonneg _)) hy
  have h₃ : 4095*n*r ≤ ‖z-x‖ := by
    linarith [(abs_le.mp (abs_norm_sub_norm_le z x)).2,le_mul_of_one_le_left hr.le hn']
  have h₄ := norm_sub_le w y
  rw [he,norm_mul] at h₄
  rw [h₁,norm_div,norm_div,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  apply (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 1024*(n:ℝ))).trans
  linarith [mul_le_mul_of_nonneg_left h₃ (norm_nonneg t),le_mul_of_one_le_left hr.le hn']

set_option maxHeartbeats 2000000 in
def gapCost (N : ℕ) (C H δ η : ℝ) :=
  64*C*Real.log H + 2299*(32*δ*C*L N) + 1/δ^4*η

set_option maxHeartbeats 2000000 in
theorem SlopeBound.approx_count {η : ℝ} {S : Finset Comparison}
    (h : SlopeBound a E H n η) (hn : 1 ≤ n)
    (hC : SparseCount C) (hc : 0 ≤ C) (hH : 2 ≤ H) (hp : 0 < P.card)
    (he : E ⊆ P) (hs : S ⊆ all E) (w : Segment → ℂ)
    (hw : ∀ x ∈ S, Approx n (w (left x)) (a.slope (ofPair x)))
    (hd : 1/H ≤ δ^2) (hd' : 0 < δ) (hη : 0 ≤ η) :
    (S.card:ℝ) ≤ gapCost P.card C H δ η * P.card^3 := by
  let F := fun x => Middle P H (ofPair x)
  let A := S.filter F
  let B := S.filter fun x => ¬F x
  have ha : A ⊆ S := filter_subset _ _
  have hh : A.card + B.card = S.card := card_filter_add_card_filter_not _
  have hb : B ⊆ all P := (show B ⊆ S from filter_subset _ _).trans
    (hs.trans (comparisons_mono (offDiag_mono he) _))
  have h₁ := hC.outside hc hH hb (fun _ hx => (mem_filter.mp hx).2)
  have h₂ : (A.card:ℝ) ≤ 2299*(32*δ*C*P.card^3*L P.card) + 1/δ^4*(η*P.card^3) := by
    apply h.first (m:=2299) hC hc hH hp he (ha.trans hs) (fun _ hx => (mem_filter.mp hx).2)
      (chart n ∘ w) _ _ hd hd' hη
    · intro g
      apply chart_count (t:=a.slope g) hn
      intro c h'
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h'
      obtain ⟨hx',rfl⟩ := mem_filter.mp hx
      exact ⟨_,hw _ (ha hx'),rfl⟩
    intro x hx
    exact ⟨_,(hw x (ha hx)).1,fun y hy heq =>
      (hw y (ha hy)).close (hw x (ha hx)).1 heq⟩
  rw [← hh,Nat.cast_add]
  unfold gapCost
  linarith

set_option maxHeartbeats 2000000 in
theorem SlopeBound.gap {η r w : ℝ} {c : ℂ} (h : SlopeBound a E H n η) (hn : 1 ≤ n)
    (hC : SparseCount C) (hc : 0 ≤ C) (hH : 2 ≤ H) (hp : 0 < P.card)
    (he : E ⊆ P) (hr : 0 < r) (hw : 0 < w)
    (hd : 1/H ≤ δ^2) (hd' : 0 < δ) (hη : 0 ≤ η)
    (hcost : (distinctDistances P:ℝ) * gapCost P.card C H δ η < w^4 * P.card)
    (hin : w*P.card ≤ ((E.filter fun x => ‖a.val x-c‖ ≤ r).card:ℝ)) :
    ((E.filter fun x => 4096*n*r ≤ ‖a.val x-c‖).card:ℝ) < w*P.card := by
  let A := E.filter fun x => 4096*n*r ≤ ‖a.val x-c‖
  let B := E.filter fun x => ‖a.val x-c‖ ≤ r
  let T := A ×ˢ B
  by_contra! hout
  have h₁ : T ⊆ E.offDiag := by
    intro p ht
    obtain ⟨hx,hy⟩ := mem_product.mp ht
    obtain ⟨hx',hx''⟩ := mem_filter.mp hx
    obtain ⟨hy',hy''⟩ := mem_filter.mp hy
    refine mem_offDiag.mpr ⟨hx',hy',?_⟩
    intro eq
    rw [eq] at hx''
    linarith [le_mul_of_one_le_left hr.le (show 1 ≤ (n:ℝ) by exact_mod_cast hn)]
  have h₂ : ((Erdos89.comparisons T lengthOf).card:ℝ) ≤ gapCost P.card C H δ η * P.card^3 := by
    apply h.approx_count hn hC hc hH hp he (comparisons_mono h₁ _)
      (fun p => (a.val p.2-c)/(a.val p.1-c)) _ hd hd' hη
    intro x hx
    obtain ⟨hx₁,hx₂,_⟩ := mem_comparisons.mp hx
    obtain ⟨hx',hy'⟩ := mem_product.mp hx₁
    obtain ⟨hx'',hy''⟩ := mem_product.mp hx₂
    apply approx_div hr hn (mem_filter.mp hx').2 (mem_filter.mp hx'').2
      (mem_filter.mp hy').2 (mem_filter.mp hy'').2
    rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
    exact a.eq (comparisons_mono (offDiag_mono he) _ (comparisons_mono h₁ _ hx))
  have h₃ := (poor_via_CS (h₁.trans (offDiag_mono he))).trans
    (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _))
  have h₄ : (w*P.card)*(w*P.card) ≤ (T.card:ℝ) := by
    unfold T
    rw [card_product,Nat.cast_mul]
    exact mul_le_mul hout hin (by positivity) (by positivity)
  linarith [pow_le_pow_left₀ (by positivity) h₄ 2,
    mul_lt_mul_of_pos_right hcost (by positivity : 0 < (P.card:ℝ)^3)]

end Erdos89.Scale
end
end


/- Anchor -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

variable {E : Finset ℂ} {a : Coordinate P} {u : ℂ} {n M : ℕ}
    {g : Motion} {D : ℝ} {p q : Segment}

set_option maxHeartbeats 2000000 in
def Centered (P E : Finset ℂ) (z : ℂ → ℂ) (w : ℝ) :=
  ∀ x ∈ E, ((E.filter fun y => Dist.dist (z x) (z y) < 1).card:ℝ) ≤ w*P.card

set_option maxHeartbeats 2000000 in
theorem Coordinate.center (a : Coordinate P) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ b : Coordinate P, b.slope = a.slope ∧
      (∀ x, ‖b.val x‖ = ‖a.val x-c‖/r) ∧
      (∀ x y, Dist.dist (b.val x) (b.val y) = Dist.dist (a.val x) (a.val y)/r) ∧
      ∀ x, b.val x = (a.val x-c)/(r:ℂ) := by
  let f := fun x => (a.val x-c)/(r:ℂ)
  have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hd (x y) : Dist.dist (f x) (f y) = Dist.dist (a.val x) (a.val y)/r := by
    rw [dist_eq_norm,dist_eq_norm]
    unfold f
    rw [← sub_div,sub_sub_sub_cancel_right,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hr]
  have hi : Set.InjOn f (P : Set ℂ) := by
    intro x hx y hy h
    apply a.inj hx hy
    apply sub_left_injective (b:=c)
    exact (div_left_inj' hr').mp h
  have he : ∀ g, ∀ x ∈ matchesOf (P ×ˢ P) g, ∀ y ∈ matchesOf (P ×ˢ P) g,
      f x.2 - f y.2 = a.slope g * (f x.1 - f y.1) := by
    intro g x hx y hy
    unfold f
    rw [← sub_div,← sub_div,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,
      a.rel g x hx y hy,mul_div_assoc]
  refine ⟨⟨f,hi,a.slope,he⟩,rfl,?_,hd,fun _ => rfl⟩
  intro x
  change ‖f x‖ = _
  unfold f
  rw [norm_div,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]

set_option maxHeartbeats 2000000 in
theorem SlopeBound.anchor {η w : ℝ} (h : SlopeBound a E H n η) (hn : 1 ≤ n)
    (hC : SparseCount C) (hc : 0 ≤ C) (hH : 2 ≤ H) (hp : 0 < P.card)
    (he : E ⊆ P) (hw : 1 < w*P.card) (hw' : w * P.card ≤ E.card)
    (hd : 1/H ≤ δ^2) (hd' : 0 < δ) (hη : 0 ≤ η)
    (hcost : (distinctDistances P:ℝ) * gapCost P.card C H δ η < w^4 * P.card) :
    ∃ b : Coordinate P, b.slope = a.slope ∧ Centered P E b.val w ∧
      (((E.filter fun y => 4096*n ≤ ‖b.val y‖).card):ℝ) < w*P.card ∧
      ∃ r : ℝ, 0 < r ∧ ∃ c : ℂ, ∀ x, b.val x = (a.val x-c)/(r:ℂ) := by
  have hv := zero_lt_one.trans hw
  have hu := hv.trans_le hw'
  have hen := Nat.cast_pos.mp hu
  have hw₀ : 0 < w := pos_of_mul_pos_left hv (Nat.cast_nonneg _)
  let ρ := w*P.card/E.card
  have hρ := div_pos hv hu
  obtain ⟨r,hr⟩ := get_radii a.val hen hρ ((div_le_one hu).mpr hw')
  have hrho : ρ * E.card = w*P.card := div_mul_cancel₀ _ hu.ne'
  obtain ⟨x,hx,hm⟩ := exists_min_image E r (card_pos.mp hen)
  have hr' := hr.positive (a.inj.mono (show (E:Set ℂ) ⊆ P from he)) (hrho.symm ▸ hw) hx
  obtain ⟨b,hb,hb',hh,hq⟩ := a.center (a.val x) hr'
  refine ⟨b,hb,?_,?_,r x,hr',_,hq⟩
  · intro y hy
    rw [← hrho]
    apply le_trans _ (hr.small y hy)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro u hu
    obtain ⟨hu',hd⟩ := mem_filter.mp hu
    rw [hh,div_lt_iff₀ hr',one_mul] at hd
    exact mem_filter.mpr ⟨hu',hd.trans_le (hm _ hy)⟩
  have hin : w*P.card ≤ ((E.filter fun y => ‖a.val y-a.val x‖ ≤ r x).card:ℝ) := by
    simp_rw [← dist_eq_norm,dist_comm _ (a.val x)]
    rw [← hrho]
    exact hr.large _ hx
  have hout := h.gap hn hC hc hH hp he hr' hw₀ hd hd' hη hcost hin
  simpa only [hb',le_div_iff₀ hr'] using hout

end Erdos89.Scale
end
end


/- ProjectedCells -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open scoped Pointwise
variable {Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ]
  {E Y : Finset ℂ} {f : ℂ → Γ} {T R s : ℝ}

set_option maxHeartbeats 2000000 in
def Compatible (E : Finset ℂ) (f : ℂ → Γ) (z : ℂ → ℂ) :=
  ∀ x ∈ E, ∀ y ∈ E, ∀ u ∈ E, ∀ v ∈ E,
    f x - f y = f u - f v → ‖z x - z y - (z u - z v)‖ ≤ 2

set_option maxHeartbeats 2000000 in
theorem Compatible.count (h : Compatible E f z) (hy : Y ⊆ E)
    (hd : ∀ x ∈ Y, ∀ y ∈ Y, ‖z x-z y‖ ≤ 2) :
    ((E.image (grid z)).card:ℝ)*(Y.image f).card ≤
      ((E.image f-E.image f).card:ℝ)*121 := by
  obtain ⟨A,ha,ha',hi⟩ := representatives E (grid z)
  obtain ⟨B,hb,hb',hj⟩ := representatives Y f
  let F := fun p : Segment => f p.1-f p.2
  have hs : ∀ p ∈ A ×ˢ B, F p ∈ E.image f-E.image f := by
    intro p hp
    obtain ⟨hx,hy'⟩ := mem_product.mp hp
    exact sub_mem_sub (mem_image_of_mem _ (ha hx)) (mem_image_of_mem _ (hy (hb hy')))
  rw [← ha',← hb',← Nat.cast_mul,← card_product]
  apply fibers hs
  intro i _
  let S := (A ×ˢ B).filter fun p => F p = i
  have hp (p) (hh : p ∈ S) := mem_product.mp (mem_filter.mp hh).1
  have hi' : Set.InjOn (fun p => grid z p.1) (S : Set Segment) := by
    intro p hp' q hq' e
    obtain ⟨ha₁,hb₁⟩ := hp p hp'
    obtain ⟨ha₂,hb₂⟩ := hp q hq'
    have h₁ := hi ha₁ ha₂ e
    have h₂ := (mem_filter.mp hp').2.trans (mem_filter.mp hq').2.symm
    unfold F at h₂
    rw [h₁] at h₂
    exact Prod.ext h₁ (hj hb₁ hb₂ (sub_right_injective h₂))
  rw [← card_image_iff.mpr hi']
  apply le_trans _ (show gridCount Bool 5 ≤ 121 by norm_num [gridCount])
  apply grid_card
  intro a ha' b hb' j
  obtain ⟨p,hp',rfl⟩ := mem_image.mp ha'
  obtain ⟨q,hq',rfl⟩ := mem_image.mp hb'
  obtain ⟨ha₁,hb₁⟩ := hp p hp'
  obtain ⟨ha₂,hb₂⟩ := hp q hq'
  have h₁ := h _ (ha ha₁) _ (hy (hb hb₁)) _ (ha ha₂) _ (hy (hb hb₂))
    ((mem_filter.mp hp').2.trans (mem_filter.mp hq').2.symm)
  rw [sub_sub_sub_comm] at h₁
  have h₂ := hd _ (hb hb₁) _ (hb hb₂)
  apply (Axes.plane.gap (z p.1) (z q.1) j).trans
  push_cast
  linarith [norm_le_norm_sub_add (z p.1 - z q.1) (z p.2 - z q.2)]

set_option maxHeartbeats 2000000 in
theorem Extraction.count (he : Extraction P z ρ R T s E) (hy : Y ⊆ E) :
    ((E.image (coarse z s)).card:ℝ)*Y.card ≤ (Y.image (coarse z s)).card * (T^16*P.card) := by
  let B := Y.image (coarse z s)
  have hi : ∀ x ∈ Y, coarse z s x ∈ B := fun _ hx => mem_image_of_mem _ hx
  rw [← freq_sum hi,mul_sum,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro b hb
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  exact le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (card_le_card (filter_subset_filter _ hy))) (Nat.cast_nonneg _)) (he.size x (hy hx))

set_option maxHeartbeats 2000000 in
theorem Extraction.project {w : ℂ → ℂ} (he : Extraction P z ρ R T s E) (hy : Y ⊆ E)
    (h : Compatible E (coarse z s) w) (hd : ∀ x ∈ Y, ∀ y ∈ Y, ‖w x-w y‖ ≤ 2) :
    ((E.image (grid w)).card:ℝ)*Y.card ≤ 7744*T^96*P.card := by
  let X := E.image (coarse z s)
  have hp : (0:ℝ) < X.card := by
    by_contra! hn
    have he' : (X.card:ℝ) = 0 := le_antisymm hn (Nat.cast_nonneg _)
    have h' : 1 ≤ 8*(X.card:ℝ)*ρ := he.lower
    rw [he',mul_zero,zero_mul] at h'
    norm_num at h'
  have ht := h.count hy hd
  have hh := mul_le_mul_of_nonneg_left (he.count hy) (Nat.cast_nonneg (α:=ℝ) (E.image (grid w)).card)
  have hu := ht.trans (mul_le_mul_of_nonneg_right he.diff (by norm_num : (0:ℝ) ≤ 121))
  apply le_of_mul_le_mul_right _ hp
  unfold X
  linarith [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ T^16*P.card)]

end Erdos89.Scale
end
end


/- Compatible -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

variable {E Y : Finset ℂ} {w : ℂ → ℂ} {T R s t r ε : ℝ} {c : ℂ}

set_option maxHeartbeats 2000000 in
theorem diff_error (z : ℂ → ℂ) {s : ℝ} (hs : 0 < s) {x y u v : ℂ}
    (h : coarse z s x-coarse z s y = coarse z s u-coarse z s v) :
    s * ‖z x-z y - (z u-z v)‖ ≤ 4 := by
  have hh : scaleBy s z x-scaleBy s z y-(scaleBy s z u-scaleBy s z v) =
      (s:ℂ) * (z x-z y-(z u-z v)) := by simp only [scaleBy,mul_sub]
  have hm : ‖scaleBy s z x-scaleBy s z y-(scaleBy s z u-scaleBy s z v)‖ ≤ 2*2 := by
    apply Axes.plane.norm _ _ (by norm_num)
    intro i
    let F := fun a => Axes.plane.coord i (scaleBy s z a)
    have he : ⌊F x⌋-⌊F y⌋ = ⌊F u⌋-⌊F v⌋ := congrFun h i
    have he' : (⌊F x⌋:ℝ)-⌊F y⌋ = (⌊F u⌋:ℝ)-⌊F v⌋ := by exact_mod_cast he
    simp only [map_sub]
    change |F x-F y-(F u-F v)| ≤ 2
    rw [abs_le]
    constructor <;> linarith [Int.floor_le (F x),Int.lt_floor_add_one (F x),
      Int.floor_le (F y),Int.lt_floor_add_one (F y),Int.floor_le (F u),
      Int.lt_floor_add_one (F u),Int.floor_le (F v),Int.lt_floor_add_one (F v)]
  rw [hh,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs] at hm
  linarith

set_option maxHeartbeats 2000000 in
theorem regrid (hw : ∀ x, w x = (z x-c)/(r:ℂ)) (hr : 0 < r) (ht : 0 < t)
    (hs : 0 < s) (hh : 2*t ≤ s*r) :
    Compatible E (coarse z s) (scaleBy t w) := by
  intro x _ y _ u _ v _ he
  have h := diff_error z hs he
  simp only [scaleBy,hw,← mul_sub,← sub_div,sub_sub_sub_cancel_right,norm_mul,norm_div,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,abs_of_pos ht]
  rw [← mul_div_assoc,div_le_iff₀ hr]
  linarith [mul_le_mul_of_nonneg_right hh (norm_nonneg (z x-z y-(z u-z v))),
    mul_le_mul_of_nonneg_right h hr.le]

set_option maxHeartbeats 2000000 in
theorem Extraction.cluster (he : Extraction P z ρ R T s E) (hy : Y ⊆ E)
    (hw : ∀ x, w x = (z x-c)/(r:ℂ)) (hr : 0 < r) (ht : 0 < t)
    (hd : ∀ x ∈ Y, ∀ y ∈ Y, t * dist (w x) (w y) ≤ 2)
    (hp : 0 < P.card) (hm : ε*P.card ≤ Y.card)
    (h₁ : 1000*ρ*T^16 < ε) (hρ : 0 < ρ) :
    ((E.image (coarse w t)).card:ℝ)*ε ≤ 7744*T^96 := by
  have hs : 2*t ≤ s*r := by
    by_contra! h
    have h₂ : ((Y.image (coarse z s)).card:ℝ) ≤ 121 := by
      apply le_trans _ (show gridCount Bool 5 ≤ 121 by norm_num [gridCount])
      apply few_labels he.pos.le
      intro x hx y hy'
      have h₃ := hd x hx y hy'
      rw [hw,hw,dist_eq_norm,← sub_div,sub_sub_sub_cancel_right,norm_div,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos hr,← dist_eq_norm,← mul_div_assoc,div_le_iff₀ hr] at h₃
      have h₄ : s * dist (z x) (z y) ≤ 4 := by
        apply le_of_mul_le_mul_right _ hr
        linarith [mul_le_mul_of_nonneg_right h.le (dist_nonneg (x:=z x) (y:=z y))]
      push_cast
      linarith
    have h₃ := (he.count hy).trans
      (mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ T^16*P.card))
    have h₄ := mul_le_mul_of_nonneg_right he.lower (Nat.cast_nonneg Y.card)
    have h₅ := mul_le_mul_of_nonneg_left h₃ hρ.le
    linarith [mul_lt_mul_of_pos_right h₁ (show (0:ℝ) < P.card by positivity),
      mul_nonneg (mul_nonneg hρ.le (pow_nonneg (sq_nonneg T) 8)) (Nat.cast_nonneg (α:=ℝ) P.card)]
  have h₂ := he.project (w:=scaleBy t w) hy (regrid hw hr ht he.pos hs)
    (fun x hx y hy => by rw [scale_dist ht.le]; exact hd x hx y hy)
  apply le_of_mul_le_mul_right _ (show 0 < (P.card:ℝ) by positivity)
  rw [mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)) h₂

end Erdos89.Scale
end
end


/- FarPairs -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

variable {E : Finset ℂ} {a : Coordinate P} {u : ℂ} {n M : ℕ}
    {g : Motion} {D : ℝ} {p q : Segment}

variable {t w η : ℝ}

set_option maxHeartbeats 2000000 in
def far (E : Finset ℂ) (z : ℂ → ℂ) :=
  E.offDiag.filter fun p => 1 ≤ length z p

set_option maxHeartbeats 2000000 in
theorem Centered.far_size (h : Centered P E z w)
    (he : 3*P.card ≤ 4*E.card) (hw : w ≤ 1/4) :
    (P.card:ℝ)^2/4 ≤ (far E z).card := by
  have hp : (3:ℝ)*P.card ≤ 4*E.card := by exact_mod_cast he
  have hs : ∀ p ∈ far E z, p.1 ∈ E := fun _ hx => (mem_offDiag.mp (mem_filter.mp hx).1).1
  have h₁ : (E.card:ℝ)*(P.card/2) ≤ (far E z).card := by
    rw [card_eq_sum_card_fiberwise hs,Nat.cast_sum,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro x hx
    let U := E.filter fun y => ¬ dist (z x) (z y) < 1
    have hu := card_filter_add_card_filter_not (s:=E) (fun y => dist (z x) (z y) < 1)
    have hu' : ((E.filter fun y => dist (z x) (z y) < 1).card:ℝ) + U.card = E.card :=
      by exact_mod_cast hu
    apply le_trans (b:=(U.card:ℝ))
    · linarith [h x hx,mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α:=ℝ) P.card)]
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun y => (x,y))
    · intro y hy
      obtain ⟨hy',hl⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_offDiag.mpr ⟨hx,hy',?_⟩,le_of_not_gt hl⟩,rfl⟩
      intro he
      change x = y at he
      exact hl (by rw [he,dist_self]; norm_num)
    exact fun _ _ _ _ e => congrArg Prod.snd e
  nlinarith [Nat.cast_nonneg (α:=ℝ) P.card]

set_option maxHeartbeats 2000000 in
theorem rounding {p q : Segment} (ht : 0 < t)
    (h₁ : coarse z t p.1 = coarse z t q.1)
    (h₂ : coarse z t p.2 = coarse z t q.2) :
    t*‖z p.1-z p.2 - (z q.1-z q.2)‖ ≤ 4 :=
  diff_error z ht (by rw [h₁,h₂])

set_option maxHeartbeats 2000000 in
theorem relative_slope {x y X Y α β : ℂ} (hn : 1 ≤ n)
    (ht : 512*n ≤ t) (hx : 1 ≤ ‖x‖) (hy : 1 ≤ ‖y‖) (hX : 1 ≤ ‖X‖)
    (hd : t*‖x-X‖ ≤ 4) (hd' : t*‖y-Y‖ ≤ 4)
    (h : y = α*x) (h' : Y = β*X) :
    32*(n:ℝ)*‖β/α-1‖ ≤ 1 := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have ht' : 0 < t := by linarith
  have hx' := norm_pos_iff.mp (by linarith : 0 < ‖x‖)
  have hy' := norm_pos_iff.mp (by linarith : 0 < ‖y‖)
  have hX' := norm_pos_iff.mp (by linarith : 0 < ‖X‖)
  have h₁ : ‖x‖ ≤ 2*‖X‖ := by
    have hq : ‖x-X‖ ≤ 1 := le_of_mul_le_mul_left (by linarith) ht'
    linarith [norm_le_norm_sub_add x X]
  have h₂ : β/α-1 = ((Y-y)*x + y*(x-X))/(y*X) := by
    rw [show β = Y/X from (eq_div_iff hX').mpr h'.symm,
      show α = y/x from (eq_div_iff hx').mpr h.symm]
    field_simp
    ring
  rw [h₂,norm_div,norm_mul y X,← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity : 0 ≤ 32*(n:ℝ))).trans
  rw [norm_mul,norm_mul,norm_sub_rev Y y]
  have h₃ : 32*(n:ℝ)*‖x-X‖ ≤ 1/4 := by
    linarith [mul_le_mul_of_nonneg_right ht (norm_nonneg (x-X))]
  have h₄ : 32*(n:ℝ)*‖y-Y‖ ≤ 1/4 := by
    linarith [mul_le_mul_of_nonneg_right ht (norm_nonneg (y-Y))]
  have h₅ := mul_le_mul_of_nonneg_right h₃ (norm_nonneg y)
  have h₆ := mul_le_mul_of_nonneg_right h₄ (norm_nonneg x)
  linarith [le_mul_of_one_le_left (norm_nonneg X) hy,le_mul_of_one_le_right (norm_nonneg y) hX]

set_option maxHeartbeats 2000000 in
def four (z : ℂ → ℂ) (t : ℝ) (x : Comparison) :=
  ((coarse z t x.1.1,coarse z t x.1.2),(coarse z t x.2.1,coarse z t x.2.2))

set_option maxHeartbeats 2000000 in
theorem Coordinate.same_four {x y : Comparison} (a : Coordinate P)
    (he : E ⊆ P) (hn : 1 ≤ n) (ht : 512*n ≤ t)
    (hx : x ∈ comparisons (far E a.val) lengthOf)
    (hy : y ∈ comparisons (far E a.val) lengthOf)
    (hf : four a.val t y = four a.val t x) :
    Close a (a.slope (ofPair x)) n (ofPair y) := by
  have h₁ := comparisons_mono (show far E a.val ⊆ P.offDiag from (filter_subset _ _).trans (offDiag_mono he)) lengthOf
  have ht' : 0 < t := by linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]
  obtain ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩ := (Prod.mk.inj hf.symm).imp Prod.mk.inj Prod.mk.inj
  obtain ⟨hx₁,hx₂,_⟩ := mem_comparisons.mp hx
  obtain ⟨hy₁,_,_⟩ := mem_comparisons.mp hy
  have hl {p} (hp : p ∈ far E a.val) : 1 ≤ ‖a.val p.1 - a.val p.2‖ := by
    rw [← dist_eq_norm]
    exact (mem_filter.mp hp).2
  exact relative_slope hn ht (hl hx₁) (hl hx₂) (hl hy₁)
    (rounding (p:=x.1) (q:=y.1) ht' ha hb) (rounding (p:=x.2) (q:=y.2) ht' hc hd)
    (a.eq (h₁ hx)) (a.eq (h₁ hy))

end Erdos89.Scale
end
end


/- Disk -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

variable {E : Finset ℂ} {a : Coordinate P} {u : ℂ} {n M : ℕ}
    {g : Motion} {D : ℝ} {p q : Segment}

variable {w η t K ε r T R s : ℝ} {c : ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem card_four {S : Finset Comparison} (hs : S ⊆ all E)
    (hk : ((E.image (coarse z t)).card:ℝ) ≤ K) :
    ((S.image (four z t)).card:ℝ) ≤ K^4 := by
  let X := E.image (coarse z t)
  have h₁ {p : Segment} (hp : p ∈ E.offDiag) :
      (coarse z t p.1,coarse z t p.2) ∈ X ×ˢ X := mem_product.mpr
    ⟨mem_image_of_mem _ (mem_offDiag.mp hp).1,mem_image_of_mem _ (mem_offDiag.mp hp).2.1⟩
  have h₂ : S.image (four z t) ⊆ (X ×ˢ X) ×ˢ (X ×ˢ X) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨hx₁,hx₂,_⟩ := mem_comparisons.mp (hs hx)
    exact mem_product.mpr ⟨h₁ hx₁,h₁ hx₂⟩
  apply (Nat.cast_le.mpr (card_le_card h₂)).trans
  rw [card_product,card_product,Nat.cast_mul,Nat.cast_mul]
  apply le_trans _ (pow_le_pow_left₀ (by positivity) hk 4)
  unfold X
  exact le_of_eq (by ring)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Centered.many_cells (h : Centered P E a.val w) (hw : w ≤ 1/4)
    (hp : 0 < P.card) (he : E ⊆ P) (hl : 3*P.card ≤ 4*E.card)
    (hC : SparseCount C) (hc : 0 ≤ C) (hH : 2 ≤ H)
    (hb : SlopeBound a E H n η) (hn : 1 ≤ n) (ht : 512*n ≤ t) (hη : 0 ≤ η)
    (hd : (distinctDistances P:ℝ)*(64*C*Real.log H + K^4*η) < P.card/16) :
    K < ((E.image (coarse a.val t)).card:ℝ) := by
  by_contra! hk
  let S := comparisons (far E a.val) lengthOf
  let A := S.filter fun x => Middle P H (ofPair x)
  let B := S.filter fun x => ¬Middle P H (ofPair x)
  have hf : far E a.val ⊆ E.offDiag := filter_subset _ _
  have hs : S ⊆ all E := comparisons_mono hf _
  have hs' : S ⊆ all P := hs.trans (comparisons_mono (offDiag_mono he) _)
  have ha : A ⊆ S := filter_subset _ _
  have hA : (A.card:ℝ) ≤ K^4 * (η*P.card^3) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (card_four (ha.trans hs) hk) (by positivity))
    apply hb.classes (ha.trans hs) (fun _ hx => (mem_filter.mp hx).2)
    intro x hx
    exact ⟨_,norm_pos_iff.mp (a.nonzero (hs' (ha hx))),
      fun _ hy hxy => a.same_four he hn ht (ha hx) (ha hy) hxy⟩
  have hB := hC.outside hc hH ((show B ⊆ S from filter_subset _ _).trans hs')
    (fun _ hx => (mem_filter.mp hx).2)
  have hS : (S.card:ℝ) ≤ (64*C*Real.log H + K^4*η)*P.card^3 := by
    rw [← (show A.card+B.card = S.card from card_filter_add_card_filter_not _),Nat.cast_add]
    linarith
  have h₁ := (poor_via_CS (hf.trans (offDiag_mono he))).trans
    (mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg _))
  have h₂ := pow_le_pow_left₀ (by positivity) (h.far_size hl hw) 2
  linarith [mul_lt_mul_of_pos_right hd (by positivity : 0 < (P.card:ℝ)^3)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Extraction.disk (h : Extraction P z ρ R T s E)
    (hw : ∀ x, a.val x = (z x-c)/(r:ℂ)) (hr : 0 < r)
    (ha : Centered P E a.val w) (hw' : w ≤ 1/4)
    (hp : 0 < P.card) (hl : 3*P.card ≤ 4*E.card)
    (hC : SparseCount C) (hc : 0 ≤ C) (hH : 2 ≤ H)
    (hb : SlopeBound a E H n η) (hn : 1 ≤ n) (ht : 512*n ≤ t) (hη : 0 ≤ η)
    (hd : (distinctDistances P:ℝ)*(64*C*Real.log H + (7744*T^96/ε)^4*η) < P.card/16)
    (h₁ : 1000*ρ*T^16 < ε) (hρ : 0 < ρ) (x : ℂ) :
    ((E.filter fun y => t * ‖a.val y-x‖ ≤ 1).card:ℝ) < ε*P.card := by
  by_contra! hm
  have ht' : 0 < t := by linarith [show 1 ≤ (n:ℝ) by exact_mod_cast hn]
  have he := ha.many_cells hw' hp h.sub hl hC hc hH hb hn ht hη hd
  have hε : 0 < ε := lt_of_le_of_lt (by positivity) h₁
  apply he.not_ge
  rw [le_div_iff₀ hε]
  apply h.cluster (filter_subset _ _) hw hr ht' _ hp hm h₁ hρ
  intro u hu v hv
  have hh := dist_triangle_right (a.val u) (a.val v) x
  rw [dist_eq_norm (a.val u) x,dist_eq_norm (a.val v) x] at hh
  linarith [mul_le_mul_of_nonneg_left hh ht'.le,(mem_filter.mp hu).2,(mem_filter.mp hv).2]

end Erdos89.Scale
end
end
