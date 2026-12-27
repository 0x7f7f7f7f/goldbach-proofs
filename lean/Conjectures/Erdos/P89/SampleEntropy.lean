import Mathlib
import Conjectures.Erdos.P89.FourOrbit

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- SampleEntropy -/
section
noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Scale
open Motion

variable {P S E : Finset ℂ} {R U : Finset Comparison} {q C v H : ℝ}
    {A : Finset Motion} {z : Comparison} {g : Motion}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def heavyMatches (P : Finset ℂ) (q : ℝ) (R : Finset Comparison) :=
  (P ×ˢ P).filter fun a => exp (1000*q)*P.card < ((R.filter (fun z => left z = a)).card:ℝ)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem heavy_size (hr : Regime P q C) (hR : R ⊆ all P) :
    ((heavyMatches P q R).card:ℝ) ≤ (exp (-200*q)^2 * P.card)^2 := by
  let T := heavyMatches P q R
  have hb : T.card * (exp (1000*q)*P.card) ≤ (R.card:ℝ) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans (sum_le_sum fun a ha => (mem_filter.mp (show a ∈ heavyMatches P q R from ha)).2.le)
    rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter]
    exact Nat.cast_le.mpr (card_le_card (filter_subset ..))
  have hn : 0 < (P.card:ℝ) := Nat.cast_pos.mpr hr.pos
  have hu := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hR)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < exp (1000*q)*P.card)
  apply hb.trans
  apply (hu.trans (hr.incidences.energy_le hr.const.nonneg _)).trans
  rw [hr.log]
  have he : 16*C*exp (100*q) ≤ exp (-200*q)^4 * exp (1000*q) := by
    rw [← exp_nat_mul,← exp_add]
    have hc := hr.const
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [hr.size]
  convert mul_le_mul_of_nonneg_right he (pow_nonneg hn.le 3) using 1 <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem heavy_count (hr : Regime P q C) (hR : R ⊆ all P)
    (hG : ∀ z ∈ R, Middle P (middle q) (ofPair z)) :
    ((R.filter (fun z => left z ∈ heavyMatches P q R)).card:ℝ) ≤ toll P / 2 := by
  let T := heavyMatches P q R
  have ht : T ⊆ P ×ˢ P := filter_subset .. 
  have hc : T.card ≤ P.card^2 := by simpa [sq] using card_le_card ht
  let U := R.filter fun z => left z ∈ T
  have hu : U ⊆ R := filter_subset .. 
  have hb := hr.incidences.marked hr.const.nonneg hr.middle_ge (hu.trans hR)
    (fun _ hz => hG _ (hu hz)) (I:={Unit.unit}) (fun _ => T)
    (fun _ _ => ht) (fun _ => ()) (fun _ hz => ⟨by simp,(mem_filter.mp hz).2⟩)
    (by simpa) hr.Hδ (exp_pos _).le (fun _ _ => heavy_size hr hR)
  apply hb.trans
  rw [hr.log,toll]
  have he : 32 * exp (-200*q)*C * exp (100*q) ≤ 1/2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
    apply le_trans _ exp_zero.le
    have hc' := hr.const
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [hr.size]
  convert mul_le_mul_of_nonneg_right he (pow_nonneg (Nat.cast_nonneg P.card) 3) using 1 <;> ring

structure Sample (P E : Finset ℂ) (q : ℝ) (A : Finset Motion) (R : Finset Comparison) : Prop where
  all_mem : R ⊆ all E
  motions : ∀ z ∈ R, ofPair z ∈ A
  large : toll P / 2 < R.card
  light : ∀ a, ((R.filter (fun z => left z = a)).card:ℝ) ≤ exp (1000*q) * P.card

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem trim (hr : Regime P q C) (hp : E ⊆ P) (hR : R ⊆ all E)
    (hG : ∀ z ∈ R, ofPair z ∈ A) (hm : ∀ g ∈ A, Middle P (middle q) g)
    (hb : toll P < R.card) : ∃ U, Sample P E q A U := by
  let U := R.filter (fun z => left z ∉ heavyMatches P q R)
  have hu : U ⊆ R := filter_subset .. 
  refine ⟨U,hu.trans hR,fun _ hz => hG _ (hu hz),?_,?_⟩
  · have hR' := hR.trans (comparisons_mono (offDiag_mono hp) _)
    have hh := heavy_count hr hR' (fun _ hz => hm _ (hG _ hz))
    have ht := congrArg (Nat.cast (R:=ℝ))
      (card_filter_add_card_filter_not (s:=R) (fun z => left z ∈ heavyMatches P q R))
    rw [Nat.cast_add] at ht
    unfold U
    linarith
  intro a
  by_cases h : ∃ z ∈ U, left z = a
  · obtain ⟨z,hz,rfl⟩ := h
    have hl := (mem_matchesOf.mp (left_mem (hR (hu hz)))).1
    refine (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hu))).trans (le_of_not_gt ?_)
    intro he
    exact (mem_filter.mp hz).2 (mem_filter.mpr ⟨product_subset_product hp hp hl,he⟩)
  push Not at h
  rw [filter_false_of_mem h,card_empty,Nat.cast_zero]
  positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem RealGrid.sample (D : RealGrid P q) (hr : Regime P q C) :
    ∃ R, Sample P D.E q D.A R := by
  obtain ⟨v,hs,hv⟩ := D.supply
  obtain ⟨R,hR,hA,hb⟩ := hs.rich hr hv D.sub (by have := D.many;omega)
  exact trim hr D.sub hR hA D.mid hb

end Erdos89.Scale

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89

variable {Ω α β γ δ : Type*}

structure Law (Ω : Type*) where
  space : Finset Ω
  wt : Ω → ℝ
  pos : ∀ x ∈ space, 0 < wt x
  total : ∑ x ∈ space, wt x = 1

namespace Law

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def uniform (s : Finset Ω) (h : s.Nonempty) : Law Ω where
  space := s
  wt _ := (s.card:ℝ)⁻¹
  pos _ _ := inv_pos.mpr (Nat.cast_pos.mpr (card_pos.mpr h))
  total := by rw [sum_const,nsmul_eq_mul,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (card_pos.mpr h).ne')]

variable (p : Law Ω) {f g : Ω → ℝ} {X : Ω → α} {x : Ω}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def avg (f : Ω → ℝ) := ∑ x ∈ p.space, p.wt x * f x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def values (X : Ω → α) := p.space.image X

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def fiber (X : Ω → α) (i : α) := p.space.filter (fun x => X x = i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def mass (X : Ω → α) (i : α) := ∑ x ∈ p.fiber X i, p.wt x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem nonempty : p.space.Nonempty := by
  by_contra! he
  have hh := p.total
  simp [he] at hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem avg_mono (h : ∀ x ∈ p.space, f x ≤ g x) : p.avg f ≤ p.avg g :=
  sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h _ hx) (p.pos x hx).le

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem avg_congr (h : ∀ x ∈ p.space, f x = g x) : p.avg f = p.avg g :=
  sum_congr rfl fun x hx => by rw [h _ hx]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem avg_const (r : ℝ) : p.avg (fun _ => r) = r := by rw [avg,← sum_mul,p.total,one_mul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem avg_le {r : ℝ} (h : ∀ x ∈ p.space, f x ≤ r) : p.avg f ≤ r :=
  (p.avg_mono h).trans_eq (p.avg_const _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem le_avg {r : ℝ} (h : ∀ x ∈ p.space, r ≤ f x) : r ≤ p.avg f :=
  (p.avg_const _).symm.trans_le (p.avg_mono h)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem avg_nonneg (h : ∀ x ∈ p.space, 0 ≤ f x) : 0 ≤ p.avg f := p.le_avg h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem avg_add (f g : Ω → ℝ) :
    p.avg (fun x => f x + g x) = p.avg f + p.avg g := by simp only [avg,mul_add,sum_add_distrib]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem avg_neg (f : Ω → ℝ) :
    p.avg (fun x => -f x) = -p.avg f := by simp only [avg,mul_neg,sum_neg_distrib]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem avg_sub (f g : Ω → ℝ) :
    p.avg (fun x => f x - g x) = p.avg f - p.avg g := by simp only [avg,mul_sub,sum_sub_distrib]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem avg_mul (r : ℝ) (f : Ω → ℝ) :
    p.avg (fun x => r * f x) = r * p.avg f := by
  rw [avg,avg,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm .. 

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem avg_div (r : ℝ) (f : Ω → ℝ) :
    p.avg (fun x => f x / r) = p.avg f / r := by simp only [avg,← mul_div_assoc,sum_div]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem avg_sum (s : Finset α) (f : Ω → α → ℝ) :
    p.avg (fun x => ∑ i ∈ s, f x i) = ∑ i ∈ s, p.avg (fun x => f x i) := by
  simp only [avg,mul_sum]
  rw [sum_comm]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem mem_values {i : α} : i ∈ p.values X ↔ ∃ x ∈ p.space, X x = i := mem_image

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem mem_fiber {i : α} : x ∈ p.fiber X i ↔ x ∈ p.space ∧ X x = i := mem_filter

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem val_mem (X : Ω → α) (hx : x ∈ p.space) : X x ∈ p.values X :=
  mem_image_of_mem _ hx

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fiber_mem (X : Ω → α) (hx : x ∈ p.space) : x ∈ p.fiber X (X x) :=
  mem_filter.mpr ⟨hx,rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem mass_nonneg (X : Ω → α) (i : α) : 0 ≤ p.mass X i :=
  sum_nonneg fun _ h => (p.pos _ (p.mem_fiber.mp h).1).le

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem mass_pos {i : α} (hi : i ∈ p.values X) : 0 < p.mass X i := by
  obtain ⟨x,hx,rfl⟩ := p.mem_values.mp hi
  exact sum_pos (fun _ h => p.pos _ (p.mem_fiber.mp h).1) ⟨x,p.fiber_mem X hx⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem observed (X : Ω → α) (hx : x ∈ p.space) : 0 < p.mass X (X x) :=
  p.mass_pos (p.val_mem X hx)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sum_fibers (X : Ω → α) (f : Ω → ℝ) :
    ∑ i ∈ p.values X, ∑ x ∈ p.fiber X i, f x = ∑ x ∈ p.space, f x :=
  sum_fiberwise_of_maps_to (fun _ hx => p.val_mem X hx) f

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem mass_total (X : Ω → α) : ∑ i ∈ p.values X, p.mass X i = 1 :=
  (p.sum_fibers X p.wt).trans p.total

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem avg_factors (X : Ω → α) (f : α → ℝ) :
    p.avg (fun x => f (X x)) = ∑ i ∈ p.values X, p.mass X i * f i := by
  rw [avg,← p.sum_fibers X]
  apply sum_congr rfl
  intro i _
  rw [mass,sum_mul]
  exact sum_congr rfl fun x hx => by rw [(p.mem_fiber.mp hx).2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem uniform_mass {s : Finset Ω} (h : s.Nonempty) (X : Ω → α) (i : α) :
    (uniform s h).mass X i = ((s.filter fun x => X x = i).card:ℝ) / s.card := by
  simp only [mass,fiber,uniform,sum_const,nsmul_eq_mul,div_eq_mul_inv]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem log_mean {B : ℝ} (hB : 0 < B) (hf : ∀ x ∈ p.space, 0 < f x)
    (hb : p.avg f ≤ B) : p.avg (fun x => log (f x)) ≤ log B := by
  have hh : p.avg (fun x => log (f x)-log B) ≤ p.avg (fun x => f x / B - 1) := by
    apply p.avg_mono
    intro x hx
    rw [← log_div (hf _ hx).ne' hB.ne']
    exact log_le_sub_one_of_pos (div_pos (hf _ hx) hB)
  rw [avg_sub,avg_const,avg_sub,avg_const,avg_div] at hh
  linarith [(div_le_one hB).mpr hb]

end Law
end Erdos89

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89

variable {Ω α β γ δ : Type*}

namespace Law

variable (p : Law Ω) {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {W : Ω → δ}
    {x : Ω} {i : α} {r : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def joint (X : Ω → α) (Y : Ω → β) := fun x => (X x,Y x)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def ent (X : Ω → α) : ℝ := p.avg (fun x => -log (p.mass X (X x)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def cond (X : Ω → α) (Y : Ω → β) : ℝ := p.ent (joint X Y) - p.ent Y

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def info (X : Ω → α) (Y : Ω → β) : ℝ := p.ent X + p.ent Y - p.ent (joint X Y)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Determines (X : Ω → α) (Y : Ω → β) :=
  ∀ x ∈ p.space, ∀ y ∈ p.space, X x = X y → Y x = Y y

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fiber_joint (X : Ω → α) (Y : Ω → β) (i : α) (j : β) :
    p.fiber (joint X Y) (i,j) = (p.fiber X i).filter (fun x => Y x = j) := by
  ext x
  simp [fiber,joint,and_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem mass_subset {j : β} (hs : p.fiber X i ⊆ p.fiber Y j) : p.mass X i ≤ p.mass Y j :=
  sum_le_sum_of_subset_of_nonneg hs (fun _ h _ => (p.pos _ (p.mem_fiber.mp h).1).le)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ent_mono (h : p.Determines X Y) : p.ent Y ≤ p.ent X := by
  apply p.avg_mono
  intro x hx
  apply neg_le_neg
  apply log_le_log (p.observed X hx)
  apply p.mass_subset
  intro y hy
  obtain ⟨hy,he⟩ := p.mem_fiber.mp hy
  exact p.mem_fiber.mpr ⟨hy,h y hy x hx he⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ent_congr (h : ∀ x ∈ p.space, ∀ y ∈ p.space, X x = X y ↔ Y x = Y y) :
    p.ent X = p.ent Y :=
  le_antisymm (p.ent_mono (fun _ ha _ hb => (h _ ha _ hb).mpr))
    (p.ent_mono (fun _ ha _ hb => (h _ ha _ hb).mp))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ent_map (X : Ω → α) (g : α → β) : p.ent (fun x => g (X x)) ≤ p.ent X :=
  p.ent_mono fun _ _ _ _ h => congrArg g h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ent_const (i : α) : p.ent (fun _ => i) = 0 := by
  have he : p.mass (fun _ => i) i = 1 := by simp [mass,fiber,p.total]
  simp only [ent,he,log_one,neg_zero,avg_const]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ent_nonneg (X : Ω → α) : 0 ≤ p.ent X :=
  (p.ent_const ()).symm.trans_le (p.ent_map X fun _ => ())

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ent_swap (X : Ω → α) (Y : Ω → β) : p.ent (joint X Y) = p.ent (joint Y X) :=
  p.ent_congr (by simp [joint,and_comm])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ent_assoc (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    p.ent (joint (joint X Y) Z) = p.ent (joint X (joint Y Z)) :=
  p.ent_congr (by simp [joint,and_assoc])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cond_nonneg (X : Ω → α) (Y : Ω → β) : 0 ≤ p.cond X Y :=
  sub_nonneg.mpr (p.ent_mono fun _ _ _ _ h => congrArg Prod.snd h)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem chain (X : Ω → α) (Y : Ω → β) : p.ent (joint X Y) = p.ent Y + p.cond X Y :=
  by rw [cond,add_sub_cancel]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem chain_cond (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    p.cond (joint X Y) Z = p.cond Y Z + p.cond X (joint Y Z) := by
  simp only [cond,ent_assoc]
  abel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cond_avg (X : Ω → α) (Y : Ω → β) :
    p.cond X Y = p.avg (fun x => log (p.mass Y (Y x)) - log (p.mass (joint X Y) (X x,Y x))) := by
  rw [cond,avg_sub,ent,ent,avg_neg,avg_neg]
  unfold joint
  abel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem coding {B : ℝ} {F : α → ℝ} (hB : 0 < B)
    (hf : ∀ i ∈ p.values X, 0 < F i) (hb : ∑ i ∈ p.values X, F i ≤ B) :
    p.ent X ≤ log B + p.avg (fun x => -log (F (X x))) := by
  let u (i : α) := F i / p.mass X i
  have hu (i) (hi : i ∈ p.values X) : 0 < u i := div_pos (hf _ hi) (p.mass_pos hi)
  have ht : p.avg (fun x => u (X x)) ≤ B := by
    rw [avg_factors]
    apply le_trans _ hb
    exact sum_le_sum fun i hi => le_of_eq (mul_div_cancel₀ _ (p.mass_pos hi).ne')
  have hv := p.log_mean hB (fun x hx => hu _ (p.val_mem _ hx)) ht
  have he : p.avg (fun x => log (u (X x))) = p.avg (fun x => log (F (X x))) + p.ent X := by
    rw [ent,← avg_add]
    apply p.avg_congr
    intro x hx
    exact log_div (hf _ (p.val_mem X hx)).ne' (p.observed X hx).ne'
  rw [he] at hv
  rw [avg_neg]
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ent_bound (X : Ω → α) : p.ent X ≤ log (p.values X).card := by
  obtain ⟨x,hx⟩ := p.nonempty
  have hn : 0 < ((p.values X).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_,p.val_mem _ hx⟩)
  simpa [avg_const] using p.coding (X:=X) (F:=fun _ => 1) hn (by simp) (by simp)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ent_lower (h : ∀ x ∈ p.space, p.mass X (X x) ≤ exp (-r)) : r ≤ p.ent X := by
  apply p.le_avg
  intro x hx
  exact le_neg.mpr ((log_le_iff_le_exp (p.observed _ hx)).mpr (h _ hx))

end Law
end Erdos89

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89

variable {Ω α β γ δ : Type*}

namespace Law

variable (p : Law Ω) {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {W : Ω → δ}
    {x : Ω} {i : α} {r : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def after (X : Ω → α) (Y : Ω → β) (j : β) := (p.fiber Y j).image X

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem mem_after {j : β} :
    i ∈ p.after X Y j ↔ ∃ x ∈ p.space, Y x = j ∧ X x = i := by
  simp only [after,mem_image,mem_fiber,and_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem after_sub (X : Ω → α) (Y : Ω → β) (j) : p.after X Y j ⊆ p.values X :=
  image_subset_image (filter_subset ..)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sub_after {j : β} {k : γ} (h : p.fiber Y j ⊆ p.fiber Z k) (X : Ω → α) :
    p.after X Y j ⊆ p.after X Z k := image_subset_image h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem after_fiber (X : Ω → α) (Y : Ω → β) (j : β) :
    (p.values (joint X Y)).filter (fun a => a.2 = j) =
      (p.after X Y j).image (fun i => (i,j)) := by
  ext ⟨i,l⟩
  simp only [mem_filter,mem_values,joint,Prod.mk.injEq,mem_image,mem_after]
  aesop

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem total_after (X : Ω → α) (Y : Ω → β) (j : β) :
    ∑ i ∈ p.after X Y j, p.mass (joint X Y) (i,j) = p.mass Y j := by
  simp only [mass]
  have he (i) : p.fiber (joint X Y) (i,j) = (p.fiber Y j).filter fun x => X x = i := by
    ext x
    simp [joint,fiber,and_comm,and_assoc]
  simp_rw [he]
  exact sum_fiberwise_of_maps_to (fun _ hx => mem_image_of_mem _ hx) _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem by_second (X : Ω → α) (Y : Ω → β) (F : α → β → ℝ) :
    ∑ a ∈ p.values (joint X Y), F a.1 a.2 =
      ∑ j ∈ p.values Y, ∑ i ∈ p.after X Y j, F i j := by
  have hm : ∀ a ∈ p.values (joint X Y), Prod.snd a ∈ p.values Y := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := p.mem_values.mp ha
    exact p.val_mem _ hx
  rw [← sum_fiberwise_of_maps_to hm]
  apply sum_congr rfl
  intro j _
  rw [p.after_fiber, sum_image (fun i _ l _ h => (Prod.mk.inj h).1)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cond_coding {F : α → β → ℝ} {B : ℝ} (hB : 0 < B)
    (hf : ∀ x ∈ p.space, 0 < F (X x) (Y x))
    (hb : ∀ j ∈ p.values Y, ∑ i ∈ p.after X Y j, F i j ≤ B) :
    p.cond X Y ≤ log B + p.avg (fun x => -log (F (X x) (Y x))) := by
  let G (a : α × β) := F a.1 a.2 * p.mass Y a.2
  have hg : ∑ a ∈ p.values (joint X Y), G a ≤ B := by
    unfold G
    rw [p.by_second X Y (fun i j => F i j * p.mass Y j)]
    apply le_trans _ (show ∑ j ∈ p.values Y, B*p.mass Y j = B by
      rw [← mul_sum,p.mass_total,mul_one]).le
    apply sum_le_sum
    intro j hj
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hb j hj) (p.mass_nonneg _ _)
  have ht (a) (ha : a ∈ p.values (joint X Y)) : 0 < G a := by
    obtain ⟨x,hx,rfl⟩ := p.mem_values.mp ha
    exact mul_pos (hf x hx) (p.observed _ hx)
  have he : p.avg (fun x => -log (G (joint X Y x))) =
      p.avg (fun x => -log (F (X x) (Y x))) + p.ent Y := by
    rw [ent,← avg_add]
    apply p.avg_congr
    intro x hx
    simp only [G,joint,log_mul (hf _ hx).ne' (p.observed Y hx).ne',neg_add]
  have hu := p.coding hB ht hg
  rw [he] at hu
  unfold cond
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cond_card {B : ℝ} (hB : 0 < B)
    (hb : ∀ j ∈ p.values Y, ((p.after X Y j).card:ℝ) ≤ B) :
    p.cond X Y ≤ log B := by
  simpa [avg_const] using p.cond_coding (X:=X) (Y:=Y) (F:=fun _ _ => 1)
    hB (by simp) (fun j hj => by simpa using hb j hj)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cond_le (X : Ω → α) (Y : Ω → β) : p.cond X Y ≤ p.ent X := by
  have ht (j) (_ : j ∈ p.values Y) : ∑ i ∈ p.after X Y j, p.mass X i ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (p.after_sub _ _ _) (fun _ _ _ => p.mass_nonneg _ _)).trans_eq
      (p.mass_total X)
  simpa [ent] using p.cond_coding (X:=X) (Y:=Y) (F:=fun i _ => p.mass X i)
    zero_lt_one (fun _ hx => p.observed _ hx) ht

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem subadd (X : Ω → α) (Y : Ω → β) : p.ent (joint X Y) ≤ p.ent X + p.ent Y :=
  sub_le_iff_le_add.mp (p.cond_le _ _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem info_nonneg (X : Ω → α) (Y : Ω → β) : 0 ≤ p.info X Y :=
  sub_nonneg.mpr (p.subadd ..)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem info_swap (X : Ω → α) (Y : Ω → β) : p.info X Y = p.info Y X := by
  rw [info,info,p.ent_swap,add_comm]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cond_mono (X : Ω → α) (h : p.Determines Y Z) : p.cond X Y ≤ p.cond X Z := by
  obtain ⟨g,hg⟩ : ∃ g : β → γ, ∀ x ∈ p.space, Z x = g (Y x) := by
    obtain ⟨x,hx⟩ := p.nonempty
    have : Nonempty Ω := ⟨x⟩
    choose! f hf he using fun i hi => (p.mem_values (X:=Y) (i:=i)).mp hi
    exact ⟨fun i => Z (f i),fun y hy =>
      h y hy _ (hf _ (p.val_mem Y hy)) (he _ (p.val_mem Y hy)).symm⟩
  let F (i : α) (j : β) := p.mass (joint X Z) (i,g j) / p.mass Z (g j)
  have hf (x) (hx : x ∈ p.space) : 0 < F (X x) (Y x) := by
    unfold F
    rw [← hg _ hx]
    exact div_pos (p.observed (joint X Z) hx) (p.observed Z hx)
  have ht (j) (hj : j ∈ p.values Y) : ∑ i ∈ p.after X Y j, F i j ≤ 1 := by
    obtain ⟨x,hx,rfl⟩ := p.mem_values.mp hj
    unfold F
    rw [← sum_div,← hg _ hx,div_le_one (p.observed Z hx),← p.total_after X Z (Z x)]
    have hs : p.fiber Y (Y x) ⊆ p.fiber Z (Z x) := by
      intro y hy
      obtain ⟨hy,he⟩ := p.mem_fiber.mp hy
      exact p.mem_fiber.mpr ⟨hy,h _ hy _ hx he⟩
    exact sum_le_sum_of_subset_of_nonneg (p.sub_after hs X) (fun _ _ _ => p.mass_nonneg _ _)
  apply (p.cond_coding zero_lt_one hf ht).trans_eq
  rw [log_one,zero_add,p.cond_avg]
  apply p.avg_congr
  intro x hx
  unfold F
  rw [← hg _ hx,log_div (show p.mass (joint X Z) (X x,Z x) ≠ 0 from (p.observed (joint X Z) hx).ne') (p.observed Z hx).ne',neg_sub]

end Law
end Erdos89

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89

variable {Ω α β γ δ : Type*}

namespace Law

variable (p : Law Ω) {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {W : Ω → δ}
    {x : Ω} {i : α} {r : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem info_cond (X : Ω → α) (Y : Ω → β) : p.info X Y = p.ent X - p.cond X Y := by
  unfold info cond
  abel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem info_mono (h : p.Determines X Z) (h' : p.Determines Y W) :
    p.info Z W ≤ p.info X Y := by
  calc
    _ ≤ p.info Z Y := by
      rw [p.info_cond,p.info_cond]
      exact sub_le_sub_left (p.cond_mono _ h') _
    _ ≤ _ := by
      rw [p.info_swap,p.info_swap X,p.info_cond,p.info_cond]
      exact sub_le_sub_left (p.cond_mono _ h) _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem joint_lower (h : p.Determines X Z) (h' : p.Determines Y W) :
    p.ent Z + p.ent W - p.info X Y ≤ p.ent (joint Z W) := by
  have := p.info_mono h h'
  unfold info at *
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cond_eq (X : Ω → α) (h : p.Determines Y Z) (h' : p.Determines Z Y) :
    p.cond X Y = p.cond X Z := le_antisymm (p.cond_mono X h) (p.cond_mono X h')

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cond_refine (h : p.Determines X Y) : p.cond X Y = p.ent X - p.ent Y := by
  rw [cond]
  congr 1
  apply p.ent_congr
  intro x hx y hy
  exact ⟨fun he => congrArg Prod.fst he,fun he => Prod.ext he (h _ hx _ hy he)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cond_join (h : p.Determines X Y) (Z : Ω → γ) :
    p.cond X (joint Y Z) = p.cond X Z - p.cond Y Z := by
  have he : p.ent (joint (joint X Y) Z) = p.ent (joint X Z) := by
    apply p.ent_congr
    intro x hx y hy
    simp only [joint,Prod.mk.injEq]
    exact ⟨fun e => ⟨e.1.1,e.2⟩,fun e => ⟨⟨e.1,h _ hx _ hy e.1⟩,e.2⟩⟩
  rw [cond,cond,cond,← p.ent_assoc,he]
  abel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ent_upper {s : Finset α} (h : ∀ x ∈ p.space, X x ∈ s) : p.ent X ≤ log s.card := by
  obtain ⟨x,hx⟩ := p.nonempty
  apply (p.ent_bound _).trans
  apply log_le_log (Nat.cast_pos.mpr (card_pos.mpr ⟨_,p.val_mem X hx⟩))
  apply Nat.cast_le.mpr (card_le_card _)
  intro i hi
  obtain ⟨x,hx,rfl⟩ := p.mem_values.mp hi
  exact h _ hx

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cond_upper {s : β → Finset α}
    (h : ∀ x ∈ p.space, X x ∈ s (Y x)) (hb : ∀ j ∈ p.values Y, ((s j).card:ℝ) ≤ exp r) :
    p.cond X Y ≤ r := by
  apply le_trans _ (log_exp r).le
  apply p.cond_card (exp_pos _)
  intro j hj
  apply le_trans _ (hb j hj)
  apply Nat.cast_le.mpr (card_le_card _)
  intro i hi
  obtain ⟨x,hx,rfl,rfl⟩ := p.mem_after.mp hi
  exact h _ hx

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ent_cost (h : ∀ j ∈ p.values Y, ((p.after X Y j).card:ℝ) ≤ exp r) :
    p.ent X ≤ p.ent Y + r := by
  have hu := p.ent_mono (Y:=X) (X:=joint X Y) fun _ _ _ _ e => congrArg Prod.fst e
  rw [p.chain] at hu
  exact hu.trans (add_le_add le_rfl ((p.cond_card (exp_pos _) h).trans_eq (log_exp _)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ent_uniform {s : Finset Ω} (hs : s.Nonempty) :
    (uniform s hs).ent id = log s.card := by
  have hh : ∀ x ∈ (uniform s hs).space, -log ((uniform s hs).mass id (id x)) = log s.card := by
    intro x hx
    have he : s.filter (fun y => id y = id x) = {x} := by
      exact filter_eq' _ _ |>.trans (if_pos (show x ∈ s from hx))
    rw [uniform_mass,he,card_singleton,Nat.cast_one,one_div,log_inv,neg_neg]
  exact ((uniform s hs).avg_congr hh).trans ((uniform s hs).avg_const _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem from_fibers {s : Finset Ω} (hs : s.Nonempty) (X : Ω → α)
    (h : ∀ i, ((s.filter fun x => X x = i).card:ℝ) ≤ exp r) :
    log s.card - r ≤ (uniform s hs).ent X := by
  apply (uniform s hs).ent_lower
  intro x hx
  rw [uniform_mass,neg_sub,exp_sub,exp_log (Nat.cast_pos.mpr (card_pos.mpr hs))]
  exact div_le_div_of_nonneg_right (h _) (Nat.cast_nonneg _)

end Law
end Erdos89

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Scale
open Motion

variable {P S E : Finset ℂ} {R U : Finset Comparison} {q C v H : ℝ}
    {A : Finset Motion} {z : Comparison} {g : Motion}

open Law

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem adjust_filter {α : Type*} {t : Finset α} {p : α → Prop}
    {d₁ d₂ : DecidablePred p} {b : ℝ} (h : ((@Finset.filter _ p d₁ t).card:ℝ) ≤ b) :
    ((@Finset.filter _ p d₂ t).card:ℝ) ≤ b := by
  rw [Subsingleton.elim d₂ d₁]
  exact h

namespace Sample

variable (s : Sample P E q A R)

include s in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem nonempty : R.Nonempty := by
  have hh : 0 ≤ toll P / 2 := by unfold toll; positivity
  exact card_pos.mp (Nat.cast_pos (α:=ℝ) |>.mp (hh.trans_lt s.large))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def law := Law.uniform R s.nonempty

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def source (z : Comparison) := z.1.1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def target (z : Comparison) := z.2.1

include s in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem left_mem (hz : z ∈ R) : left z ∈ E ×ˢ E :=
  (mem_matchesOf.mp (Motion.left_mem (s.all_mem hz))).1

include s in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem full (hr : Large P.card q C) : 3 * log P.card - q ≤ log R.card := by
  have hn : 0 < (P.card:ℝ) := Nat.cast_pos.mpr hr.pos
  have hh : 0 < toll P / 2 := by unfold toll; positivity
  apply le_trans _ (log_le_log hh s.large.le)
  rw [toll,log_div (by positivity) (by norm_num),log_pow]
  push_cast
  linarith [hr.size,Real.log_two_lt_d9]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pair (hr : Large P.card q C) : 2 * log P.card - 1001*q ≤ s.law.ent left := by
  have hn : 0 < (P.card:ℝ) := Nat.cast_pos.mpr hr.pos
  apply le_trans _ (from_fibers (r:=1000*q+log P.card) s.nonempty left ?_)
  · linarith [s.full hr]
  intro a
  rw [exp_add,exp_log hn]
  exact adjust_filter (s.light a)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem dependence (hr : Large P.card q C) (he : E ⊆ P) :
    s.law.info source target ≤ 1001*q := by
  have h₁ : s.law.ent source ≤ log P.card :=
    s.law.ent_upper fun _ hz => he (mem_product.mp (s.left_mem hz)).1
  have h₂ : s.law.ent target ≤ log P.card :=
    s.law.ent_upper fun _ hz => he (mem_product.mp (s.left_mem hz)).2
  have h₃ : 2 * log P.card - 1001*q ≤ s.law.ent (joint source target) := s.pair hr
  unfold Law.info
  linarith

variable {α : Type*}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem entropy_of_cells (hr : Large P.card q C) (X : ℂ → α) {d : ℝ}
    (hb : ∀ a, ((E.filter fun x => X x = a).card:ℝ) ≤ exp (-d) * P.card) :
    2*d - 1001*q ≤ s.law.ent (joint (X ∘ source) (X ∘ target)) := by
  let Y := joint (X ∘ source) (X ∘ target)
  have hn : 0 < (P.card:ℝ) := Nat.cast_pos.mpr hr.pos
  have he : ∀ j ∈ s.law.values Y,
      ((s.law.after left Y j).card:ℝ) ≤ exp (2*(-d+log P.card)) := by
    rintro ⟨a,b⟩ _
    have hs : s.law.after left Y (a,b) ⊆
        (E.filter fun x => X x = a) ×ˢ (E.filter fun x => X x = b) := by
      intro m hm
      obtain ⟨z,hz,hy,rfl⟩ := s.law.mem_after.mp hm
      have hh := mem_product.mp (s.left_mem hz)
      exact mem_product.mpr ⟨mem_filter.mpr ⟨hh.1,(Prod.mk.inj hy).1⟩,
        mem_filter.mpr ⟨hh.2,(Prod.mk.inj hy).2⟩⟩
    apply (Nat.cast_le.mpr (card_le_card hs)).trans
    rw [card_product,Nat.cast_mul,two_mul,exp_add,exp_add,exp_log hn]
    exact mul_le_mul (hb _) (hb _) (Nat.cast_nonneg _) (by positivity)
  have hh := (s.pair hr).trans (s.law.ent_cost he)
  change _ ≤ s.law.ent Y
  linarith

end Sample

open Sample

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem RealGrid.pair_entropy (D : RealGrid P q) (hr : Large P.card q C)
    (s : Sample P D.E q D.A R) :
    2 * Fintype.card (D.γ × D.β) * D.T - 4*(D.T/level q 60) - 1001*q ≤
      s.law.ent (joint (stamps D.z D.T ∘ source) (stamps D.z D.T ∘ Sample.target)) := by
  have hv := s.entropy_of_cells hr (stamps D.z D.T)
    (d:=Fintype.card (D.γ × D.β) * D.T - 2*(D.T/level q 60))
    (fun a => by
      rw [neg_sub]
      exact adjust_filter (D.population a))
  linarith

end Erdos89.Scale

end
end


/- ChooseStep -/
section
noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Scale
open Law Motion

namespace Mesh

variable {Ω α β ι : Type*} [Fintype ι] {p : Law Ω}
    {X : Ω → ι → ℝ} {Y : Ω → α} {V : Ω → β}
    {u v : ι → ℝ} {t s b r ρ w T a q C : ℝ} {n m N : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def bin (t a : ℝ) (x : ι → ℝ) (i : ι) := ⌊exp t*x i + a⌋

omit [Fintype ι] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem gap (u v : ι → ℝ) (i : ι) (t a : ℝ) :
    |((bin t a u i - bin t a v i : ℤ):ℝ)| ≤ exp t * |u i - v i| + 1 := by
  simp only [bin,Int.cast_sub]
  have hh : |exp t * u i - exp t * v i| = exp t * |u i - v i| := by
    rw [← mul_sub,abs_mul,abs_of_pos (exp_pos _)]
  rw [← hh,abs_le]
  constructor <;> linarith [Int.floor_le (exp t*u i+a),Int.lt_floor_add_one (exp t*u i+a),
    Int.floor_le (exp t*v i+a),Int.lt_floor_add_one (exp t*v i+a),
    le_abs_self (exp t*u i-exp t*v i),neg_le_abs (exp t*u i-exp t*v i)]

omit [Fintype ι] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem same_bin (h : bin t a u = bin t a v) (i : ι) :
    exp t * |u i - v i| ≤ 1 := by
  have he : ⌊exp t*u i+a⌋ = ⌊exp t*v i+a⌋ := congrFun h i
  have h₁ := Int.floor_le (exp t*u i+a)
  have h₂ := Int.lt_floor_add_one (exp t*u i+a)
  rw [he] at h₁ h₂
  rw [← abs_of_pos (exp_pos t),← abs_mul,abs_le]
  constructor <;> linarith [Int.floor_le (exp t*v i+a),Int.lt_floor_add_one (exp t*v i+a)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cardinal {A : Finset (ι → ℤ)} (hr : 0 ≤ r)
    (h : ∀ x ∈ A, ∀ y ∈ A, ∀ i, |((x i-y i:ℤ):ℝ)| ≤ exp r+1) :
    (A.card:ℝ) ≤ exp (Fintype.card ι * (r+10)) := by
  let m := ⌈exp r+1⌉₊
  have hm : 2*(m:ℝ)+1 ≤ exp (r+10) := by
    rw [exp_add]
    have he : 7 ≤ exp 10 := by linarith [add_one_le_exp 10]
    unfold m
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ exp r+1),
      one_le_exp hr,mul_le_mul_of_nonneg_left he (exp_pos r).le]
  rw [exp_nat_mul]
  apply le_trans _ (pow_le_pow_left₀ (by positivity) hm (Fintype.card ι))
  exact grid_card (fun x hx y hy i => (h x hx y hy i).trans (Nat.le_ceil _))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem bound (hr : 0 ≤ r)
    (hx : ∀ x ∈ p.space, ∀ y ∈ p.space, ∀ i, exp t * |X x i-X y i| ≤ exp r) (a : ℝ) :
    p.ent (bin t a ∘ X) ≤ Fintype.card ι * (r+10) := by
  have hh : ((p.values (bin t a ∘ X)).card:ℝ) ≤ exp (Fintype.card ι * (r+10)) := by
    apply cardinal hr
    intro i hi j hj k
    obtain ⟨x,hx',rfl⟩ := p.mem_values.mp hi
    obtain ⟨y,hy',rfl⟩ := p.mem_values.mp hj
    exact (gap ..).trans (add_le_add (hx x hx' y hy' k) le_rfl)
  obtain ⟨x,hx⟩ := p.nonempty
  exact (p.ent_bound _).trans ((log_le_iff_le_exp
    (Nat.cast_pos.mpr (card_pos.mpr ⟨_,p.val_mem _ hx⟩))).mpr hh)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem change (p : Law Ω) (X : Ω → ι → ℝ) (ht : t ≤ s) (a b : ℝ) :
    p.ent (bin t a ∘ X) ≤ p.ent (bin s b ∘ X) + Fintype.card ι * (0+10:ℝ) := by
  apply p.ent_cost
  intro j _
  apply cardinal le_rfl
  intro i hi l hl k
  obtain ⟨x,_,hx,rfl⟩ := p.mem_after.mp hi
  obtain ⟨y,_,hy,rfl⟩ := p.mem_after.mp hl
  have he : bin s b (X x) = bin s b (X y) := hx.trans hy.symm
  rw [exp_zero]
  exact (gap ..).trans (add_le_add ((mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr ht) (abs_nonneg _)).trans (same_bin he k)) le_rfl)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem efficient (p : Law Ω) (V : Ω → β) (D : ℕ → Ω → α)
    (hm : 0 < m)
    (hh : m*r ≤ p.ent (D m) - p.ent (D 0) - p.ent V) :
    ∃ i < m, r ≤ p.cond (D (i+1)) (joint (D i) V) := by
  have ht : ∑ _i ∈ range m, r ≤ ∑ i ∈ range m, p.cond (D (i+1)) (joint (D i) V) := by
    rw [sum_const,card_range,nsmul_eq_mul]
    apply hh.trans
    have he : p.ent (D m) ≤ p.ent (joint (D m) V) :=
      p.ent_mono fun _ _ _ _ h => congrArg Prod.fst h
    apply le_trans _ (show ∑ i ∈ range m, (p.ent (joint (D (i+1)) V) -
        p.ent (joint (D i) V)) ≤ _ from ?_)
    · rw [sum_range_sub (fun i => p.ent (joint (D i) V))]
      linarith [p.subadd (D 0) V]
    apply sum_le_sum
    intro i _
    rw [Law.cond]
    apply sub_le_sub_right
    apply p.ent_mono
    exact fun _ _ _ _ e => Prod.ext (Prod.mk.inj e).1 (Prod.mk.inj (Prod.mk.inj e).2).2
  obtain ⟨i,hi,hv⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr hm.ne') ht
  exact ⟨i,mem_range.mp hi,hv⟩

end Mesh
end Erdos89.Scale

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Scale
open Law Motion

namespace Mesh

variable {Ω α β ι : Type*} [Fintype ι] {p : Law Ω}
    {X : Ω → ι → ℝ} {Y : Ω → α} {V : Ω → β}
    {u v : ι → ℝ} {t s b r ρ w T a q C : ℝ} {n m N : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def edge (ρ x : ℝ) : Prop := ∃ z : ℤ, |x-z| < ρ

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def nearEdge (ρ t a : ℝ) (u : ι → ℝ) : Prop := ∃ i, edge ρ (exp t*u i + a)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem edge_unique (hρ : 0 ≤ ρ) (hN : 2*ρ*N ≤ 1) (x : ℝ) :
    ((range N).filter fun i : ℕ => edge ρ (x+2*ρ*i)).card ≤ 1 := by
  have hn {i j : ℕ} (hi : i < j) (hj : j < N) :
      2*ρ ≤ 2*ρ*j - 2*ρ*i ∧ 2*ρ*j - 2*ρ*i ≤ 1 - 2*ρ := by
    have h₁ : (i:ℝ)+1 ≤ j := by exact_mod_cast hi
    have h₂ : (j:ℝ)+1 ≤ N := by exact_mod_cast hj
    constructor <;> nlinarith [mul_nonneg hρ (Nat.cast_nonneg (α:=ℝ) i)]
  have he {i j : ℕ} (hi : i < j) (hj : j < N)
      (he : edge ρ (x+2*ρ*i)) (he' : edge ρ (x+2*ρ*j)) : False := by
    obtain ⟨z,hz⟩ := he
    obtain ⟨w,hw⟩ := he'
    obtain ⟨h₁,h₂⟩ := hn hi hj
    rw [abs_lt] at hz hw
    have h₃ : z < w := Int.cast_lt (R:=ℝ) |>.mp (by linarith)
    have h₄ : w < z+1 := Int.cast_lt (R:=ℝ) |>.mp (by push_cast;linarith)
    omega
  rw [card_le_one]
  intro i hi j hj
  obtain ⟨hi,he₁⟩ := mem_filter.mp hi
  obtain ⟨hj,he₂⟩ := mem_filter.mp hj
  exact le_antisymm (le_of_not_gt fun h => he h (mem_range.mp hi) he₂ he₁)
    (le_of_not_gt fun h => he h (mem_range.mp hj) he₁ he₂)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem bad_count (hρ : 0 ≤ ρ) (hN : 2*ρ*N ≤ 1) (t : ℝ) (u : ι → ℝ) :
    ∑ j ∈ range N, (if nearEdge ρ t (2*ρ*j) u then (1:ℝ) else 0) ≤ Fintype.card ι := by
  rw [sum_boole]
  apply Nat.cast_le.mpr
  let B := fun i => (range N).filter fun j : ℕ => edge ρ (exp t*u i + 2*ρ*j)
  apply le_trans (b:= (univ.biUnion B).card)
  · apply card_le_card
    intro j hj
    obtain ⟨hj,i,he⟩ := mem_filter.mp hj
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hj,he⟩⟩
  apply card_biUnion_le.trans
  simpa [B] using (sum_le_sum (s:=univ) (fun i _ => edge_unique hρ hN (exp t*u i)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem shift (p : Law Ω) (X : Ω → ι → ℝ) (hρ : 0 ≤ ρ)
    (hn : 0 < N) (hN : 2*ρ*N ≤ 1) (t : ℝ) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧
    p.avg (fun x => if nearEdge ρ t a (X x) then 1 else 0) ≤ Fintype.card ι / (N:ℝ) := by
  have hh := p.avg_le (f:=fun x => ∑ j ∈ range N,
    (if nearEdge ρ t (2*ρ*j) (X x) then (1:ℝ) else 0)) (fun x _ => bad_count hρ hN t (X x))
  rw [p.avg_sum] at hh
  have he : (Fintype.card ι:ℝ) = ∑ _j ∈ range N, (Fintype.card ι:ℝ) / (N:ℝ) := by
    rw [sum_const,nsmul_eq_mul,card_range,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
  obtain ⟨j,hj,hj'⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr hn.ne') (hh.trans_eq he)
  exact ⟨_,by positivity,(mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_range.mp hj).le)
    (by positivity : 0 ≤ 2*ρ)).trans hN,hj'⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem stable {x y : ℝ} (hx : ¬edge ρ x) (hy : |y-x| < ρ) : ⌊y⌋ = ⌊x⌋ := by
  have h (n : ℤ) : ρ ≤ |x-n| := le_of_not_gt fun e => hx ⟨n,e⟩
  have h₁ := h ⌊x⌋
  have h₂ := h (⌊x⌋ + 1)
  rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))] at h₁
  rw [Int.cast_add,Int.cast_one,abs_of_neg (sub_neg.mpr (Int.lt_floor_add_one _))] at h₂
  rw [abs_lt] at hy
  exact Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩

end Mesh
end Erdos89.Scale

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Scale
open Law Motion

namespace Mesh

variable {Ω α β ι : Type*} [Fintype ι] {p : Law Ω}
    {X : Ω → ι → ℝ} {Y : Ω → α} {V : Ω → β}
    {u v : ι → ℝ} {t s b r ρ w T a q C : ℝ} {n m N : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def coeff (A : Module.End ℝ (ι → ℝ)) (i : ι × ι) := A (Pi.single i.2 1) i.1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def code (w : ℝ) (A : Module.End ℝ (ι → ℝ)) := bin (2*w) 0 (coeff A)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem from_coeff (A : Module.End ℝ (ι → ℝ)) (u : ι → ℝ) (i : ι) :
    A u i = ∑ j, u j * coeff A (i,j) := by
  have he : u = ∑ j, u j • (Pi.single j 1 : ι → ℝ) := by
    simp only [← Pi.single_smul',smul_eq_mul,mul_one,univ_sum_single]
  conv => lhs; rw [he]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,coeff]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem code_close {A B : Module.End ℝ (ι → ℝ)}
    (hd : (Fintype.card ι:ℝ) ≤ exp w) (he : code w A = code w B) (u : ι → ℝ) :
    ‖(A-B) u‖ ≤ exp (-w)*‖u‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ exp (-w)*‖u‖)).mpr
  intro i
  rw [LinearMap.sub_apply,Pi.sub_apply,from_coeff,from_coeff,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (sum_le_card_nsmul _ _ (‖u‖ * exp (-(2*w))) ?_).trans
  · rw [card_univ,nsmul_eq_mul,mul_left_comm]
    apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd (exp_pos _).le)
      (norm_nonneg _))
    rw [← exp_add,show w + -(2*w) = -w by ring,mul_comm]
  intro j _
  rw [← mul_sub,norm_mul]
  apply mul_le_mul (norm_le_pi_norm u j) _ (norm_nonneg _) (norm_nonneg _)
  rw [Real.norm_eq_abs,exp_neg,← one_div,le_div_iff₀ (exp_pos _)]
  rw [mul_comm]
  exact same_bin he _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem code_size {A : Ω → Module.End ℝ (ι → ℝ)} (h : Large N q C)
    (hp : ∀ x ∈ p.space, ∀ u, ‖A x u‖ ≤ distortion q * ‖u‖)
    (hd : Size q ι) :
    p.ent (fun x => code (level q 30) (A x)) ≤ level q 40 := by
  have he (x) (hx : x ∈ p.space) (i : ι × ι) :
      |coeff (A x) i| ≤ distortion q := by
    rw [← Real.norm_eq_abs,coeff]
    apply (norm_le_pi_norm _ _).trans
    apply (hp x hx _).trans
    apply mul_le_of_le_one_right (distortion_pos _).le
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    rw [Pi.single_apply]
    split <;> simp
  have hc (x) (hx : x ∈ p.space) (y) (hy : y ∈ p.space) (i) :
      exp (2*level q 30)*|coeff (A x) i - coeff (A y) i| ≤ exp (level q 31) := by
    apply (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (he _ hx i) (he _ hy i)))
      (exp_pos _).le).trans
    unfold distortion
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    rw [max_self]
    linarith [h.step (show (30:ℝ)+1 ≤ 31 by norm_num),
      h.level_mono (show (1:ℝ) ≤ 30 by norm_num),h.tall (le_refl 1)]
  apply (bound (p:=p) (X:=fun x => coeff (A x)) (t:=2*level q 30)
    (level_pos q 31).le hc 0).trans
  rw [Fintype.card_prod,Nat.cast_mul]
  have hs := Layers.Size_level hd
  apply (mul_le_mul (mul_le_mul hs hs (Nat.cast_nonneg _) (level_pos ..).le)
    (show level q 31 + 10 ≤ level q 32 by
      linarith [h.step (show (31:ℝ)+1 ≤ 32 by norm_num),h.tall (show (1:ℝ) ≤ 31 by norm_num)])
    (by linarith [level_pos q 31]) (by exact mul_nonneg (level_pos ..).le (level_pos ..).le)).trans
  rw [← level_add,← level_add]
  exact h.level_mono (by norm_num)

end Mesh
end Erdos89.Scale

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Scale
open Law Motion

namespace Mesh

variable {Ω α β ι : Type*} [Fintype ι] {p : Law Ω}
    {X : Ω → ι → ℝ} {Y : Ω → α} {V : Ω → β}
    {u v : ι → ℝ} {t s b r ρ w T a q C : ℝ} {n m N : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem spare (h : Large N q C) (ht : level q 400 ≤ T)
    (hd : r ≤ level q 2) :
    r*(level q 30 + 20 + T/level q 100) + 4*(T/level q 60) + 1001*q +
      level q 40 ≤ T / level q 30 := by
  have hp := (level_pos ..).trans_le ht
  have h₁ : level q 40 ≤ T/level q 60 := by
    rw [le_div_iff₀ (level_pos ..),← level_add]
    exact (h.level_mono (by norm_num)).trans ht
  have h₂ : r * (level q 30 + 20) ≤ T/level q 60 := by
    apply le_trans _ h₁
    apply (mul_le_mul hd (show level q 30+20 ≤ level q 31 by
      linarith [h.step (show (30:ℝ)+1 ≤ 31 by norm_num),h.tall (show (1:ℝ) ≤ 30 by norm_num)])
      (by linarith [level_pos q 30]) (level_pos ..).le).trans
    rw [← level_add]
    exact h.level_mono (by norm_num)
  have h₃ : r*(T/level q 100) ≤ T/level q 60 := by
    rw [← mul_div_assoc,div_le_div_iff₀ (level_pos ..) (level_pos ..)]
    rw [mul_comm r,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hp.le
    apply (mul_le_mul_of_nonneg_right hd (level_pos ..).le).trans
    rw [← level_add]
    exact h.level_mono (by norm_num)
  have h₄ : 1001*q ≤ level q 40 := by
    linarith [h.level_ge (show (1:ℝ) ≤ 40 by norm_num),h.ge]
  have h₅ : 8*(T/level q 60) ≤ T/level q 30 := by
    rw [← mul_div_assoc,div_le_div_iff₀ (level_pos ..) (level_pos ..),mul_comm 8,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hp.le
    linarith [h.step (show (30:ℝ)+1 ≤ 60 by norm_num),level_pos q 30]
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem steps (h : Large N q C) (ht : level q 400 ≤ T)
    (hd : r ≤ level q 2) (hr : 0 ≤ r) :
    (⌈T / level q 30⌉₊:ℝ) * (r*level q 30-1) ≤
      (r*T - 4*(T/level q 60) - 1001*q - r*10) -
        r*(T/level q 100+10) - level q 40 := by
  have hp := (level_pos ..).trans_le ht
  have hh := Nat.ceil_lt_add_one (div_nonneg hp.le (level_pos q 30).le)
  have hv := mul_le_mul_of_nonneg_right hh.le (level_pos q 30).le
  rw [add_mul,div_mul_cancel₀ _ (level_pos ..).ne',one_mul] at hv
  linarith [spare h ht hd,mul_le_mul_of_nonneg_left hv hr,Nat.le_ceil (T/level q 30)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem shifts (p : Law Ω) (X : Ω → ι → ℝ) (h : Large N q C)
    (hd : (Fintype.card ι:ℝ) ≤ level q 2) (t : ℝ) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧
      p.avg (fun x => if nearEdge (exp (-level q 30/4)) t a (X x) then 1 else 0)
        ≤ exp (-level q 30/8) := by
  let m := ⌈exp (level q 30/6)⌉₊
  have hm : 0 < m := Nat.ceil_pos.mpr (exp_pos _)
  have hv := h.tall (show (1:ℝ) ≤ 30 by norm_num)
  have hu : 2 * exp (-level q 30/4) * m ≤ 1 := by
    apply le_trans _ exp_zero.le
    have he : Cap (m:ℝ) (level q 30/6+1) :=
      (Cap.unit _).ceil (by linarith)
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith
  obtain ⟨a,ha,ha',ht⟩ := shift p X (exp_pos _).le hm hu t
  refine ⟨a,ha,ha',ht.trans ?_⟩
  rw [div_le_iff₀ (Nat.cast_pos.mpr hm)]
  apply hd.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (Nat.le_ceil (exp (level q 30/6))) (exp_pos _).le)
  rw [← exp_add,show level q 2 = exp (2*q/10000) from rfl,exp_le_exp]
  linarith [h.level_ge (show (1:ℝ) ≤ 30 by norm_num),h.ge]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def GoodStep (p : Law Ω) (X : Ω → ι → ℝ) (V : Ω → β)
    (T w t a b : ℝ) : Prop :=
  0 ≤ t ∧ t < T ∧ 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧
  p.avg (fun x => if nearEdge (exp (-w/4)) t a (X x) then 1 else 0) ≤ exp (-w/8) ∧
  Fintype.card ι * w - 1 ≤ p.cond (bin (t+w) b ∘ X) (joint (bin t a ∘ X) V)

end Mesh
end Erdos89.Scale

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Scale
open Law Motion

namespace Mesh

variable {Ω α β ι : Type*} [Fintype ι] {p : Law Ω}
    {X : Ω → ι → ℝ} {Y : Ω → α} {V : Ω → β}
    {u v : ι → ℝ} {t s b r ρ w T a q C : ℝ} {n m N : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem choose_step (h : Large N q C) (hT : level q 400 ≤ T)
    (hd : (Fintype.card ι:ℝ) ≤ level q 2)
    (hx : ∀ x ∈ p.space, ∀ y ∈ p.space, ∀ i, |X x i-X y i| ≤ exp (T/level q 100))
    (hv : p.ent V ≤ level q 40)
    (hl : Fintype.card ι * T - 4*(T/level q 60) - 1001*q ≤ p.ent (bin T 0 ∘ X)) :
    ∃ t a b, GoodStep p X V T (level q 30) t a b := by
  let w := level q 30
  have hw : 0 < w := level_pos ..
  have ht := (level_pos ..).trans_le hT
  let m := ⌈T/w⌉₊
  have hm : 0 < m := Nat.ceil_pos.mpr (div_pos ht hw)
  choose a h₁ h₂ he using fun j : ℕ => shifts p X h hd (j*w)
  let D := fun j : ℕ => bin (j*w) (a j) ∘ X
  have hb : p.ent (D 0) ≤ Fintype.card ι * (T/level q 100 + 10) := by
    apply bound (div_nonneg ht.le (level_pos ..).le)
    intro x hx' y hy' i
    rw [Nat.cast_zero,zero_mul,exp_zero,one_mul]
    exact hx _ hx' _ hy' _
  have hh := change p X (t:=T) (s:=m*w)
    ((div_le_iff₀ hw).mp (Nat.le_ceil _)) 0 (a m)
  have he' : Fintype.card ι * T - 4*(T/level q 60) - 1001*q -
      Fintype.card ι * 10 ≤ p.ent (D m) := by
    rw [zero_add] at hh
    exact sub_le_iff_le_add.mpr (hl.trans hh)
  have hk : (m:ℝ) * (Fintype.card ι * w - 1) ≤ p.ent (D m) - p.ent (D 0) - p.ent V :=
    (steps h hT hd (Nat.cast_nonneg _)).trans (sub_le_sub (sub_le_sub he' hb) hv)
  obtain ⟨i,hi,hi'⟩ := efficient p V D hm hk
  refine ⟨i*w,a i,a (i+1),mul_nonneg (Nat.cast_nonneg _) hw.le,
    (lt_div_iff₀ hw).mp (Nat.lt_ceil.mp hi),h₁ _,h₂ _,h₁ _,h₂ _,he i,?_⟩
  unfold D at hi'
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul] at hi'
  exact hi'

end Mesh

open Mesh

namespace RealGrid

variable {P : Finset ℂ} {q C : ℝ} {R : Finset Comparison} (D : RealGrid P q)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
abbrev Space := D.γ × D.β

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def point (z : Comparison) : D.Space ⊕ D.Space → ℝ :=
  Sum.elim (D.z (Sample.source z)) (D.z (Sample.target z))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def motionCode (z : Comparison) := Mesh.code (level q 30) (D.M (ofPair z))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem terminal_entropy (h : Large P.card q C) (s : Sample P D.E q D.A R) :
    Fintype.card (D.Space ⊕ D.Space) * D.T - 4*(D.T/level q 60) - 1001*q ≤
      s.law.ent (Mesh.bin D.T 0 ∘ D.point) := by
  rw [Fintype.card_sum,Nat.cast_add,← two_mul]
  apply (D.pair_entropy h s).trans
  apply s.law.ent_mono
  intro x _ y _ he
  apply Prod.ext
  · ext1 i
    change ⌊exp D.T * D.z (Sample.source x) i⌋ = ⌊exp D.T * D.z (Sample.source y) i⌋
    simpa only [Function.comp_apply,Mesh.bin,point,Sum.elim_inl,add_zero] using
      congrFun he (Sum.inl i)
  ext1 i
  change ⌊exp D.T * D.z (Sample.target x) i⌋ = ⌊exp D.T * D.z (Sample.target y) i⌋
  simpa only [Function.comp_apply,Mesh.bin,point,Sum.elim_inr,add_zero] using
    congrFun he (Sum.inr i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem grid_step (h : Large P.card q C) (s : Sample P D.E q D.A R) :
    ∃ t a b, GoodStep s.law D.point D.motionCode D.T (level q 30) t a b := by
  have ht : level q 400 ≤ D.T := by
    rw [D.resolution]
    exact h.level_mono (by linarith [D.shape.bounds.1])
  have hd : (Fintype.card (D.Space ⊕ D.Space):ℝ) ≤ level q 2 := by
    rw [Fintype.card_sum,Nat.cast_add]
    have hn : (Fintype.card D.Space:ℝ) ≤ level q 1 := Layers.Size_level D.size
    linarith [h.step (show (1:ℝ)+1 ≤ 2 by norm_num),level_pos q 1]
  refine choose_step h ht hd ?_ ?_ (D.terminal_entropy h s)
  · intro x hx y hy i
    have hx' := mem_product.mp (s.left_mem hx)
    have hy' := mem_product.mp (s.left_mem hy)
    rw [← Real.norm_eq_abs]
    cases i with
    | inl j =>
      exact (norm_le_pi_norm (D.z _ - D.z _) j).trans (D.diameter _ hx'.1 _ hy'.1)
    | inr j =>
      exact (norm_le_pi_norm (D.z _ - D.z _) j).trans (D.diameter _ hx'.2 _ hy'.2)
  exact code_size (A:=fun x => D.M (ofPair x)) h
    (fun x hx => (D.acts _ (s.motions _ hx)).upper) D.size

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem close (h : Large P.card q C) {x y : Comparison}
    (he : D.motionCode x = D.motionCode y) (u : D.Space → ℝ) :
    ‖(D.M (ofPair x) - D.M (ofPair y)) u‖ ≤ exp (-level q 30)*‖u‖ := by
  apply code_close _ he
  exact D.size.out (by linarith [h.level_ge (show (1:ℝ) ≤ 30 by norm_num),h.ge])

end RealGrid
end Erdos89.Scale

end
end
