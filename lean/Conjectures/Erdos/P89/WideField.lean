import Mathlib
import Conjectures.Erdos.P89.ScaleTuple
import Conjectures.Erdos.P89.UniformMertens

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- WideField -/
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Progress
open Motion Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

open Growth
variable {a b c d δ ρ W₀ Z : ℝ} {l : ℕ}

structure Layout (P : Finset ℂ) (Y : ℝ) where
  k : ℕ
  r : ℕ
  chart : Chart P (Fin r)
  small : Additive.Small P k
  doubling : (k:ℝ) ≤ Y
  rank : (r:ℝ) ≤ Y
  cover : (chart.A.card:ℝ) ≤ exp Y
  size : (P.card:ℝ) ≤ exp Y * chart.U.card
  upper : (chart.U.card:ℝ) ≤ exp Y * P.card

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem layout (h : Additive.Small P k) (hs : 9*k+Additive.loss k ≤ Y)
    (hr : (rankBound k:ℝ) ≤ Y) : Nonempty (Layout P Y) := by
  obtain ⟨r,hr',a,ht,ha⟩ := proper_cover h
  have hh : 0 ≤ Additive.loss k := by unfold Additive.loss; positivity
  refine ⟨k,r,a,h,by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)],
    (Nat.cast_le.mpr hr').trans hr,ha.trans (exp_le_exp.mpr hs),
    ht.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith
      [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])) (by positivity)),?_⟩
  refine (Nat.cast_le.mpr (card_le_card a.inside)).trans ((h.growth 4 4).trans ?_)
  gcongr
  push_cast
  linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Whole.add (h : Whole F x H) (h' : Whole F y J) : Whole F (x+y) (H+J) :=
  ⟨h.1.add h'.1,h.2.add h'.2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Whole.nsmul (h : ∀ x ∈ P, Whole F x H) (hy : y ∈ n • P) :
    Whole F y (n*H) := by
  induction n generalizing y with
  | zero =>
    rw [zero_smul,Finset.mem_zero] at hy
    subst y
    exact ⟨isIntegral_zero,0,by simp,fun σ => by simp⟩
  | succ n ih =>
    rw [succ_nsmul] at hy
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hy
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (ih ha).add (h b hb)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Chart.whole (a : Chart P ι) (h : ∀ x ∈ P, Whole F x H) (hy : y ∈ a.U) :
    Whole F y (8*H) := by
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_sub.mp (a.inside hy)
  convert (Whole.nsmul h hu).sub (Whole.nsmul h hv) using 1
  push_cast
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Chart.coeff_whole (a : Chart P ι) (h : ∀ x ∈ P, Whole F x H) (i : ι) :
    Whole F (a.β i) (8*H) := a.whole h (a.proper.mem i)

structure Prepared (P : Finset ℂ) (F : StableField) (Y : ℝ) extends Layout P Y where
  degree : (F.degree:ℝ) ≤ 100 * W P.card ^ 2
  minimal : Minimal P F
  whole : ∀ x ∈ P, Whole F x (exp (exp Y))
end Erdos89.Progress

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Progress
open Motion Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

open Growth
variable {a b c d δ ρ W₀ Z : ℝ} {l : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem spread_four (b x : ℝ) : 4*big b x ≤ exp (spreadIndex b x) := by
  have h : 4 ≤ exp 2 := by
    rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
    nlinarith [add_one_le_exp 1]
  rw [big,mul_comm]
  exact (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans
    ((exp_add ..).symm.le.trans (exp_le_exp.mpr (Nat.le_ceil _)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem spread_small_four (h : 0 < P.card) (hn : n ≤ 4*P.card)
    (hp : ((P-P).card:ℝ) ≤ n * big b W₀) :
    Additive.Small P (spreadIndex b W₀) := by
  refine ⟨spread_pos .., card_pos.mp h,hp.trans ?_⟩
  have ht : (n:ℝ) ≤ 4*P.card := by exact_mod_cast hn
  calc
    _ ≤ 4 * P.card * big b W₀ := mul_le_mul_of_nonneg_right ht (exp_pos _).le
    _ = 4 * big b W₀ * P.card := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (spread_four ..) (by positivity)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem fresh_layout (hb : 0 < b) (hρ : 20*b < ρ) :
    ∀ᶠ n in atTop, ∀ P : Finset ℂ, n ≤ 4*P.card → ((P-P).card:ℝ) ≤ n*big b (W n) →
      Nonempty (Layout P (exp (ρ * W P.card))) := by
  filter_upwards [eventually_gt_atTop 0,W_fraction 4,tendsto_W.eventually (eventually_ge_atTop 2),
    tendsto_W.eventually ((loss_rate hb).le (b := 10*b) (by linarith)),
    tendsto_W.eventually ((rank_rate hb).le (b := 10*b) (by linarith))]
    with n hn hw hm hs ht P hp hd
  have hu : exp (10*b*W n) ≤ exp (ρ * W P.card) := by
    rw [exp_le_exp]
    nlinarith [hw _ hp]
  exact layout (spread_small_four (by omega) hp hd) (hs.trans hu) (ht.trans hu)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def copy (P : Finset ℂ) (u v : ℂ) := P.image fun x => u*x+v

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem copy_card (P : Finset ℂ) (hu : x ≠ 0) (y : ℂ) : (copy P x y).card = P.card :=
  card_image_of_injective _ (affine_inj hu y)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem copy_diff (P : Finset ℂ) (x y : ℂ) : (copy P x y - copy P x y).card ≤ (P-P).card := by
  unfold copy
  rw [image_difference]
  exact card_image_le

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem fresh_model (hb : 0 < b) (hd : 0 < d) (hρ : 20*b < ρ) (hρ' : 2*d ≤ ρ) :
    ∀ᶠ n in atTop, ∀ P : Finset ℂ, n ≤ 4*P.card → ((P-P).card:ℝ) ≤ n*big b (W n) →
      Low P (exp (big d (W n))) →
      ∃ (u v : ℂ) (F : StableField), u ≠ 0 ∧
        Nonempty (Prepared (copy P u v) F (exp (ρ * W P.card))) := by
  filter_upwards [fresh_layout hb hρ,W_fraction 4,tendsto_W.eventually (eventually_ge_atTop 2)]
    with n hn hw hm P hp ht hh
  obtain ⟨F,u,v,hu,hf,hmin,hwhole⟩ := hh
  have he := copy_card P hu v
  obtain ⟨a⟩ := hn (copy P u v) (by rwa [he]) ((Nat.cast_le.mpr (copy_diff P u v)).trans ht)
  have hl : big d (W n) ≤ big ρ (W P.card) :=
    exp_le_exp.mpr (exp_le_exp.mpr (by nlinarith [hw _ hp]))
  rw [he] at a
  refine ⟨u,v,F,hu,⟨a,by rwa [he],hmin.affine hu v,?_⟩⟩
  intro x hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  exact (hwhole _ hz).mono (exp_le_exp.mpr hl)
end Erdos89.Progress

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Progress
open Motion Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

open Growth
variable {a b c d δ ρ W₀ Z : ℝ} {l : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem compress (hρ : 0 < ρ) :
    ∀ᶠ n in atTop, ∀ P : Finset ℂ, P.card = n → ratio P ≤ 1/4 →
      ∃ Q ⊆ P, n ≤ 4*Q.card ∧ ∃ (u v : ℂ) (F : StableField), u ≠ 0 ∧
        ratio (copy Q u v) ≤ 4*ratio P ∧
        Nonempty (Prepared (copy Q u v) F (exp (ρ * W (copy Q u v).card))) := by
  let b := min (ρ/1000) 0.0001
  have hb : 0 < b := by unfold b; positivity
  have hb₁ : b ≤ ρ/1000 := min_le_left ..
  have hb₂ : b ≤ 0.0001 := min_le_right ..
  filter_upwards [height_reduction hb (by linarith) (show 200*b < ρ/2 by linarith),
    fresh_model hb (half_pos hρ) (show 20*b < ρ by linarith) (by linarith)]
    with n hn hf P he hp
  obtain ⟨Q,hq,hm,ht,hu,hv⟩ := hn P he hp
  obtain ⟨u,v,F,h,u'⟩ := hf Q hm hu hv
  refine ⟨Q,hq,hm,u,v,F,h,(scaled_ratio Q h v).trans ht,?_⟩
  rwa [copy_card Q h v]
end Erdos89.Progress

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Progress
open Motion Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

open Growth
variable {a b c d δ ρ W₀ Z : ℝ} {l : ℕ}

variable {E₀ : Subfield ℂ} {α : Type} [DecidableEq α] {T : Finset α}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem multiplier_by_labels (f : ℂ → α) (ht : ∀ x ∈ P, f x ∈ T)
    (hz : z ≠ 0) (he : ∀ x ∈ P, ∀ y ∈ P, f x = f y → (x-y)/z ∈ E₀)
    (hg : T.card ^ 2 < (domain P g).card) : g.u ∈ E₀ := by
  have hs : (T ×ˢ T).card < (domain P g).card := by rwa [card_product,← sq]
  obtain ⟨p,hp,q,hq,hpq,hh⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hs
    (f := fun p => (f p,f (g.act p))) (fun p hp => mem_product.mpr
      ⟨ht _ (mem_domain.mp hp).1,ht _ (mem_domain.mp hp).2⟩)
  obtain ⟨h,h'⟩ := Prod.mk.inj hh
  obtain ⟨ha,hb⟩ := mem_domain.mp hp
  obtain ⟨hc,hd⟩ := mem_domain.mp hq
  have hu := E₀.div_mem (he _ hb _ hd h') (he _ ha _ hc h)
  rwa [div_div_div_cancel_right₀ hz,act,act,add_sub_add_right_eq_sub,← mul_sub,
    mul_div_cancel_right₀ _ (sub_ne_zero.mpr hpq)] at hu

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem by_labels (h : Minimal P F) (ho : Over P (coord P H))
    (f : ℂ → α) (ht : ∀ x ∈ P, f x ∈ T)
    (hz : z ≠ 0) (he : ∀ x ∈ P, ∀ y ∈ P, f x = f y → (x-y)/z ∈ E₀)
    (hh : (T.card:ℝ) < H) : F.K ≤ E₀ := by
  refine (h _ ho).trans (Subfield.closure_le.mpr ?_)
  rintro _ ⟨c,_,hc,rfl⟩
  apply multiplier_by_labels f ht hz he
  apply Nat.cast_lt (α := ℝ) |>.mp
  rw [Nat.cast_pow]
  exact (pow_lt_pow_left₀ hh (Nat.cast_nonneg _) (by decide : 2 ≠ 0)).trans_le hc.2.1

namespace Chart
variable (a : Chart P ι)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def frozen (Z : ℝ) (i : ι) : ℕ := if (a.M i:ℝ) < exp Z then 2*a.M i else 0
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def lowPart (Z : ℝ) (x : ℂ) (i : ι) : ℤ :=
  if (a.M i:ℝ) < exp Z then a.coeff x i else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem low_mem (Z : ℝ) (hx : x ∈ P) : a.lowPart Z x ∈ sides (a.frozen Z) := by
  apply Fintype.mem_piFinset.mpr
  intro i
  unfold lowPart frozen
  split
  · apply mem_Icc.mpr
    exact_mod_cast abs_le.mp (a.bound _ hx i)
  · simp [interval]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem low_size (hZ : 0 ≤ Z) : ((sides (a.frozen Z)).card:ℝ) ≤ (5*exp Z)^Fintype.card ι := by
  rw [card_sides,Nat.cast_prod]
  have ht := one_le_exp_iff.mpr hZ
  rw [← card_univ,← prod_const]
  apply prod_le_prod₀ (fun _ _ => by positivity)
  intro i _
  unfold frozen
  split <;> push_cast <;> linarith
end Chart
end Erdos89.Progress

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Progress
open Motion Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

open Growth
variable {a b c d δ ρ W₀ Z : ℝ} {l : ℕ}

namespace Chart
variable (a : Chart P ι) {E₀ : Subfield ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem frozen_diff (he : ∀ i, exp Z ≤ a.M i → a.β i / z ∈ E₀)
    (hx : x ∈ P) (hy : y ∈ P) (hl : a.label x = a.label y)
    (hh : a.lowPart Z x = a.lowPart Z y) : (x-y)/z ∈ E₀ := by
  have h : x-y = form a.β (a.coeff x-a.coeff y) := by
    rw [form_sub]
    exact (congrArg₂ (· - ·) (a.value _ hx) (a.value _ hy)).trans (by rw [hl,add_sub_add_left_eq_sub])
  rw [h,form,sum_div]
  apply E₀.sum_mem
  intro i _
  by_cases hi : (a.M i:ℝ) < exp Z
  · have ht := congrFun hh i
    simp only [lowPart,hi,if_true] at ht
    simp [ht]
  rw [mul_div_assoc]
  exact E₀.mul_mem (E₀.intCast_mem _) (he i (le_of_not_gt hi))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem generate (h : Minimal P F) (ho : Over P (coord P H))
    (hZ : 0 ≤ Z) (hh : a.A.card*(5*exp Z)^Fintype.card ι < H)
    (hz : z ≠ 0) (he : ∀ i, exp Z ≤ a.M i → a.β i / z ∈ E₀) :
    F.K ≤ E₀ := by
  apply by_labels h ho (fun x => (a.label x,a.lowPart Z x))
    (fun x hx => mem_product.mpr ⟨a.mem _ hx,a.low_mem Z hx⟩) hz
  · intro x hx y hy h₀
    exact a.frozen_diff he hx hy (Prod.mk.inj h₀).1 (Prod.mk.inj h₀).2
  rw [card_product,Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left (a.low_size hZ) (by positivity)).trans_lt hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem wide (hZ : 0 ≤ Z) (h : (5*exp Z)^Fintype.card ι < (a.U.card:ℝ)) :
    ∃ i, exp Z ≤ (a.M i:ℝ) := by
  by_contra! hn
  apply h.not_ge
  rw [← a.proper.size,card_sides,Nat.cast_prod,← card_univ,← prod_const]
  refine prod_le_prod₀ (fun _ _ => by positivity) ?_
  intro i _
  push_cast
  linarith [hn i,one_le_exp_iff.mpr hZ]

end Chart

namespace Layout
variable (a : Layout P Y)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem labels (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
    a.chart.A.card * (5 * exp Z)^Fintype.card (Fin a.r) ≤ exp (Y * (101+Z)) := by
  have hc : Cap (a.chart.A.card:ℝ) Y := ⟨by positivity,a.cover⟩
  rw [Fintype.card_fin]
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  nlinarith [a.rank,mul_le_mul_of_nonneg_right a.rank hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem wide (hy : 0 ≤ Y) (hz : 0 ≤ Z) (h : exp (Y * (101+Z)) < P.card) :
    ∃ i, exp Z ≤ (a.chart.M i:ℝ) := by
  apply a.chart.wide hz
  apply lt_of_mul_lt_mul_left _ (exp_pos Y).le
  refine lt_of_le_of_lt ?_ (h.trans_le a.size)
  rw [Fintype.card_fin]
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  nlinarith [a.rank,mul_le_mul_of_nonneg_right a.rank hz]

end Layout
end Erdos89.Progress

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Progress
open Motion Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

open Growth
variable {a b c d δ ρ W₀ Z : ℝ} {l : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem below_card (ha : a < 1) :
    ∀ᶠ n : ℕ in atTop, big a (W n) < n := by
  have ht : ∀ᶠ x in atTop, exp (a*x) + 1 < exp (1*x) := by
    ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
    all_goals grind
  filter_upwards [tendsto_W.eventually ht,eventually_gt_atTop 0] with n hn hp
  rw [one_mul,W,exp_log (L_pos hp)] at hn
  have he : exp (a*W n) < log n := by
    rw [L,log_mul (by norm_num) (by positivity)] at hn
    unfold W L
    rw [log_mul (by norm_num) (by positivity)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  exact (exp_lt_exp.mpr he).trans_eq (exp_log (by positivity))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem side_estimate (ha : 0 < a) (hb : ρ+a < b) :
    ∀ᶠ x in atTop, exp (exp (ρ*x)*(101+exp (a*x))) < big b x := by
  unfold big
  simp_rw [exp_lt_exp]
  ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  all_goals grind

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem long_side (ha : 0 < a) (hb : ρ+a < 1) :
    ∀ᶠ n in atTop, ∀ P : Finset ℂ, P.card = n → ∀ l : Layout P (exp (ρ*W n)),
      ∃ i, big a (W n) ≤ (l.chart.M i:ℝ) := by
  obtain ⟨b,hb,hb'⟩ := exists_between hb
  filter_upwards [below_card hb',tendsto_W.eventually (side_estimate ha hb)]
    with n hn he P hp l
  exact l.wide (exp_pos _).le (exp_pos _).le (by rw [hp]; exact he.trans hn)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem wide_field (ha : 0 < a) (hb : ρ+a < 0.08) :
    ∀ᶠ n in atTop, ∀ P : Finset ℂ, P.card = n → ratio P ≤ 1 →
      ∀ {F : StableField} (l : Prepared P F (exp (ρ*W n))) (z : ℂ), z ≠ 0 →
        ∀ E : Subfield ℂ, (∀ i, big a (W n) ≤ l.chart.M i → l.chart.β i / z ∈ E) →
        F.K ≤ E := by
  obtain ⟨C,hc,hC⟩ := Motion.sparse_count
  filter_upwards [Scale.eventually_large C (by linarith),tendsto_W.eventually (side_estimate ha hb)]
    with n hn he
  rintro P rfl hp F l z hz E h
  have hr : Scale.Regime P (W P.card / 100) C := ⟨hn,hp,hC⟩
  have ht := (l.toLayout.labels (exp_pos _).le (exp_pos (a*W P.card)).le).trans_lt he
  rw [show big 0.08 (W P.card) = Scale.middle (W P.card/100) by
    unfold big Scale.middle; congr 2; ring] at ht
  exact l.chart.generate l.minimal hr.over (exp_pos _).le ht hz h
end Erdos89.Progress

end
end


/- DifferenceOverlap -/
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Limited (F : StableField) (u : ℂ) (a : ℝ) :=
  ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ exp a ∧ Whole F ((m:ℂ)*u) (exp a)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Limited.mono (h : Limited F u a) (he : a ≤ b) : Limited F u b := by
  obtain ⟨m,hm,hb,hc⟩ := h
  exact ⟨m,hm,hb.trans (exp_le_exp.mpr he),hc.mono (exp_le_exp.mpr he)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Limited.mul (h : Limited F u a) (k : Limited F v b) : Limited F (u*v) (a+b) := by
  obtain ⟨m,hm,hb,hc⟩ := h
  obtain ⟨n,hn,ht,hd⟩ := k
  refine ⟨m*n,by positivity,?_,?_⟩
  · rw [Nat.cast_mul,exp_add]
    exact mul_le_mul hb ht (by positivity) (by positivity)
  rw [Nat.cast_mul,mul_mul_mul_comm,exp_add]
  exact hc.mul hd

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Limited.one : Limited F 1 0 :=
  ⟨1,by exact one_pos,by simp,by simpa [Whole] using
    (show Whole F 1 1 from ⟨isIntegral_one,1,by simp,fun σ => by simp⟩)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Limited.mem (h : Limited F u a) : u ∈ F.K := by
  obtain ⟨m,hm,_,_,hk⟩ := h
  simpa [hm.ne'] using F.K.div_mem hk.mem (show (m:ℂ) ∈ F.K by simpa using F.K.intCast_mem (m:ℤ))

open Polynomial

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem limited_of_polynomial (hu : u ∈ F.K) {p : ℤ[X]} (hp : p ≠ 0)
    (hz : p.eval₂ (Int.castRingHom ℂ) u = 0) (hh : ∀ k, |(p.coeff k:ℝ)| ≤ H)
    (ht : H*(H+1) ≤ exp a) : Limited F u a := by
  have hs : ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ H ∧ IsIntegral ℤ ((m:ℂ)*u) := by
    refine ⟨p.leadingCoeff.natAbs,Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hp),?_,?_⟩
    · rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
      exact hh _
    have hu : aeval u p = 0 := hz
    have hi := isIntegral_leadingCoeff_smul _ _ hu
    rw [zsmul_eq_mul] at hi
    rcases Int.natAbs_eq p.leadingCoeff with h | h
    · rwa [h,Int.cast_natCast] at hi
    · rwa [h,Int.cast_neg,Int.cast_natCast,neg_mul,IsIntegral.neg_iff] at hi
  obtain ⟨m,hm,hb,hi⟩ := hs
  have hh₀ := (abs_nonneg _).trans (hh 0)
  refine ⟨m,hm,hb.trans ((by nlinarith : H ≤ H*(H+1)).trans ht),hi,?_⟩
  suffices hc : Capped F u (H+1) from
    (hc.scale m).mono ((mul_le_mul_of_nonneg_right hb (by positivity)).trans ht)
  refine ⟨⟨u,hu⟩,rfl,fun τ => ?_⟩
  let z : F.K := ⟨u,hu⟩
  let q := p.map (Int.castRingHom ℂ)
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have hq : q ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hp
  have hr : q.IsRoot (τ z) := by
    unfold q
    rw [IsRoot,eval_map]
    have he : p.eval₂ (Int.castRingHom F.K) (⟨u,hu⟩:F.K) = 0 := by
      apply F.K.subtype.injective
      rw [hom_eval₂,map_zero]
      convert hz using 2
      · exact Subsingleton.elim _ _
      rfl
    have hy := congrArg τ he
    rw [hom_eval₂,map_zero] at hy
    convert hy using 2
    exact Subsingleton.elim _ _
  have hx := hr.norm_lt_cauchyBound hq
  have h₁ : (1:ℝ) ≤ ‖q.leadingCoeff‖ := by
    unfold q
    rw [leadingCoeff_map_of_injective hinj,
      Int.coe_castRingHom,Complex.norm_intCast,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact_mod_cast Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hp)
  have h₂ : (↑((range q.natDegree).sup fun i => ‖q.coeff i‖₊):ℝ) ≤ H := by
    have hh₀ := (abs_nonneg _).trans (hh 0)
    rw [← Real.coe_toNNReal H hh₀,NNReal.coe_le_coe]
    apply Finset.sup_le
    intro i _
    unfold q
    rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ hh₀,coe_nnnorm,coeff_map,Int.coe_castRingHom,
      Complex.norm_intCast]
    exact hh _
  refine (NNReal.coe_le_coe.mpr hx.le).trans ?_
  rw [cauchyBound,NNReal.coe_add,NNReal.coe_div,NNReal.coe_one,coe_nnnorm]
  exact add_le_add_left ((div_le_self (by positivity) h₁).trans h₂) _
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open Polynomial

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def digits (f : Fin n → Fin k) : ℤ[X] :=
  ∑ i : Fin n, Polynomial.monomial i ((f i).val:ℤ)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def series (u : ℂ) (f : Fin n → Fin k) :=
  ∑ i, (↑(f i).val:ℂ) * u ^ (i:ℕ)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem digit_coeff (f : Fin n → Fin k) (i : Fin n) :
    (digits f).coeff i = ↑(f i).val := by
  rw [digits,finsetSum_coeff,sum_eq_single_of_mem i (mem_univ _)]
  · simp
  intro j hj h
  simp [coeff_monomial,show j.val ≠ i.val from fun he => h (Fin.ext he)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem high_coeff (f : Fin n → Fin k) (h : n ≤ j) : (digits f).coeff j = 0 := by
  rw [digits,finsetSum_coeff]
  apply sum_eq_zero
  intro i _
  simp [coeff_monomial,ne_of_lt (i.isLt.trans_le h)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem digit_eval (f : Fin n → Fin k) (u : ℂ) :
    (digits f).eval₂ (Int.castRingHom ℂ) u = series u f := by
  simp [series,digits,eval₂_finsetSum,eval₂_monomial]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem series_succ (f : Fin (n+1) → Fin k) (u : ℂ) :
    series u f = ↑(f 0).val + u * series u (fun i => f i.succ) := by
  rw [series,Fin.sum_univ_succ,series,mul_sum]
  simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ]
  congr 1
  apply sum_congr rfl
  intros
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem series_injective (hu : u ∈ F.K) (ht : (k:ℝ)*(k+1) ≤ exp a)
    (hx : ¬Limited F u a) (n : ℕ) : Function.Injective (series (n := n) (k := k) u) := by
  intro f g he
  by_contra h
  apply hx
  apply limited_of_polynomial hu (p := digits f - digits g) _ _ _ ht
  · intro h'
    apply h
    funext i
    have hb := congrArg (fun p : ℤ[X] => p.coeff i) (sub_eq_zero.mp h')
    simp only [digit_coeff,Int.natCast_inj] at hb
    exact Fin.ext hb
  · rw [eval₂_sub,digit_eval,digit_eval,he,sub_self]
  intro j
  rw [coeff_sub]
  by_cases hj : j < n
  · let i : Fin n := ⟨j,hj⟩
    change |(↑((digits f).coeff i - (digits g).coeff i):ℝ)| ≤ k
    rw [digit_coeff,digit_coeff]
    push_cast
    apply abs_sub_le_iff.mpr
    constructor <;> refine (sub_le_self _ (by positivity)).trans ?_ <;> exact_mod_cast (Fin.isLt _).le
  · rw [high_coeff _ (le_of_not_gt hj),high_coeff _ (le_of_not_gt hj)]
    simp
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Run (P : Finset ℂ) (k : ℕ) := ∃ γ : ℂ, γ ≠ 0 ∧ ∀ i : Fin k, (i.val:ℂ)*γ ∈ P

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Run.mono (h : Run P k) (hk : m ≤ k) (hp : P ⊆ Q) : Run Q m := by
  obtain ⟨γ,hγ,ht⟩ := h
  exact ⟨γ,hγ,fun i => hp (ht (i.castLE hk))⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem series_cover (h : ∀ i : Fin k, (i.val:ℂ)*γ ∈ B)
    (hs : B + u • U ⊆ A + U) (h₀ : 0 ∈ U) (n : ℕ) :
    ∃ D : Finset ℂ, D.card ≤ A.card^n ∧
      ∀ f : Fin n → Fin k, series u f * γ ∈ D + U := by
  induction n with
  | zero =>
    refine ⟨{0},by simp,fun f => ?_⟩
    exact mem_add.mpr ⟨0,by simp,0,h₀,by simp [series]⟩
  | succ n ih =>
    obtain ⟨D,hD,hd⟩ := ih
    refine ⟨A + u • D,?_,fun f => ?_⟩
    · rw [pow_succ']
      exact card_add_le.trans (Nat.mul_le_mul_left _ (card_smul_finset_le.trans hD))
    obtain ⟨a,ha,b,hb,he⟩ := mem_add.mp (hd fun i => f i.succ)
    obtain ⟨d,h₁,e,h₂,h₃⟩ := mem_add.mp (hs (mem_add.mpr
      ⟨_,h (f 0),_,mem_smul_finset.mpr ⟨_,hb,rfl⟩,rfl⟩))
    refine mem_add.mpr ⟨_,mem_add.mpr ⟨_,h₁,_,mem_smul_finset.mpr ⟨_,ha,rfl⟩,rfl⟩,_,h₂,?_⟩
    simp only [smul_eq_mul] at h₃ ⊢
    rw [series_succ,add_mul,mul_assoc,← he]
    linear_combination h₃

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem le_power_aux (h : ∀ n : ℕ, k^n ≤ l^n*m) : k ≤ l := by
  by_contra! hn
  have hk : (0:ℝ) < k := by exact_mod_cast (Nat.zero_le _).trans_lt hn
  have hu : (l:ℝ)/k < 1 := (div_lt_one hk).mpr (by exact_mod_cast hn)
  obtain ⟨n,h₁⟩ := exists_pow_lt_of_lt_one
    (show 0 < ((m:ℝ)+1)⁻¹ by positivity) hu
  rw [div_pow,← one_div,div_lt_div_iff₀ (by positivity) (by positivity)] at h₁
  have hv : (k:ℝ)^n ≤ (l:ℝ)^n*m := by exact_mod_cast h n
  nlinarith [pow_nonneg (Nat.cast_nonneg l : (0:ℝ) ≤ l) n]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Run.height_or_short (h : Run B k) (hs : B + u • U ⊆ A + U) (h₀ : 0 ∈ U)
    (hu : u ∈ F.K) (ht : (k:ℝ)*(k+1) ≤ exp a) (hx : ¬Limited F u a) : k ≤ A.card := by
  obtain ⟨γ,hγ,h⟩ := h
  apply le_power_aux (m := U.card)
  intro n
  obtain ⟨D,hD,hh⟩ := series_cover h hs h₀ n
  have hi : Function.Injective (fun f : Fin n → Fin k => series u f * γ) :=
    fun _ _ he => series_injective hu ht hx n (mul_right_cancel₀ hγ he)
  have hq := card_le_card_of_injOn (s := univ) _ (fun f _ => hh f) hi.injOn
  simpa [Fintype.card_fun] using hq.trans (card_add_le.trans (Nat.mul_le_mul_right _ hD))
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def region (P : Finset ℂ) (j : ℕ) := j • P - j • P

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem left_cost (ht : V ⊆ P) (hb : B ⊆ region P j) :
    (V - (B + P)).card ≤ (region P (j+1)).card := by
  apply card_le_card
  intro z hz
  obtain ⟨v,hv,_,hu,rfl⟩ := mem_sub.mp hz
  obtain ⟨b,hb',p,hp,rfl⟩ := mem_add.mp hu
  obtain ⟨a,ha,b',hb'',rfl⟩ := mem_sub.mp (hb hb')
  rw [region,succ_nsmul]
  exact mem_sub.mpr ⟨_,mem_add.mpr ⟨_,hb'',_,ht hv,rfl⟩,
    _,mem_add.mpr ⟨_,ha,_,hp,rfl⟩,by ring⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem right_cost (ht : V ⊆ copy P u v) :
    (V + u • (P-P)).card ≤ (2 • P-P).card := by
  apply le_trans _ (card_image_le (s := 2 • P-P) (f := fun x => u*x+v))
  apply card_le_card
  intro z hz
  obtain ⟨a,ha,_,hb,rfl⟩ := mem_add.mp hz
  obtain ⟨p,hp,rfl⟩ := mem_image.mp (ht ha)
  obtain ⟨x,hx,rfl⟩ := mem_smul_finset.mp hb
  obtain ⟨b,hb',c,hc,rfl⟩ := mem_sub.mp hx
  rw [two_smul]
  refine mem_image.mpr ⟨_,mem_sub.mpr ⟨_,mem_add.mpr ⟨_,hp,_,hb',rfl⟩,_,hc,rfl⟩,?_⟩
  simp only [smul_eq_mul]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem rotation_cost (hp : Additive.Small P k) (hb : B ⊆ region P j)
    (hs : V ⊆ P) (ht : V ⊆ copy P u v) :
    (V.card:ℝ) * ((B + u • (P-P) + P).card:ℝ) ≤ exp ((2*j+5)*k) * P.card^2 := by
  have h₁ := (Nat.cast_le (α := ℝ) |>.mpr (left_cost hs hb)).trans (hp.growth _ _)
  have hh := hp.growth 2 1
  rw [one_smul] at hh
  have h₂ := (Nat.cast_le (α := ℝ) |>.mpr (right_cost ht)).trans hh
  have h₃ := (Nat.cast_le (α := ℝ)).mpr (ruzsa_triangle_inequality_add_sub_add
    (B+P) V (u • (P-P)))
  rw [Nat.cast_mul,Nat.cast_mul] at h₃
  rw [add_right_comm]
  refine h₃.trans ((mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq ?_)
  rw [mul_mul_mul_comm,← exp_add,sq]
  push_cast
  congr 2 <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Run.match_bound (hp : Additive.Small P k) (h : Run (region P j) m)
    (hs : V ⊆ P) (ht : V ⊆ copy P u v) (hu : u ∈ F.K)
    (he : (m:ℝ)*(m+1) ≤ exp a) (hx : ¬Limited F u a) :
    (V.card:ℝ) * m ≤ exp ((2*j+5)*k) * P.card := by
  by_cases hv : V.Nonempty
  · have hz : 0 ∈ P-P := by
      obtain ⟨p,h⟩ := hp.nonempty
      exact mem_sub.mpr ⟨p,h,p,h,sub_self _⟩
    have hv' : (0:ℝ) < V.card := by exact_mod_cast card_pos.mpr hv
    have hc : ((region P j + u • (P-P) + P).card:ℝ) ≤
        (exp ((2*j+5)*k) * P.card / V.card) * P.card := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hv',mul_comm _ (V.card:ℝ),mul_assoc,← sq]
      exact rotation_cost hp (Subset.refl _) hs ht
    obtain ⟨A,_,ha,hb⟩ := ruzsa_covering_add hp.nonempty hc
    have hd := (Nat.cast_le.mpr (h.height_or_short hb hz hu he hx)).trans ha
    rw [mul_comm]
    exact (le_div_iff₀ hv').mp hd
  · rw [not_nonempty_iff_eq_empty.mp hv,card_empty,Nat.cast_zero,zero_mul]
    positivity
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem run_length (M : ℕ) (ha : 10 ≤ a) (hm : exp (a/4) ≤ M) :
    ∃ m : ℕ, m ≤ M ∧ exp (a/4) ≤ m ∧ (m:ℝ)*(m+1) ≤ exp a := by
  refine ⟨⌈exp (a/4)⌉₊,Nat.ceil_le.mpr hm,Nat.le_ceil _,?_⟩
  have h := Nat.ceil_lt_add_one (exp_pos (a/4)).le
  have h' : 1 ≤ exp (a/4) := one_le_exp_iff.mpr (by linarith)
  have hx : 6 ≤ exp (a/2) := by linarith [add_one_le_exp (a/2)]
  calc
    _ ≤ (2 * exp (a/4)) * (3 * exp (a/4)) := by gcongr <;> linarith
    _ = 6 * (exp (a/4) * exp (a/4)) := by ring
    _ ≤ exp (a/2) * (exp (a/4) * exp (a/4)) := by gcongr
    _ = _ := by rw [← exp_add,← exp_add]; congr 1; ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem copy_on (hu : u ≠ 0) (V : Finset ℂ) (v : ℂ) (h : V ⊆ P)
    (he : ∀ x ∈ V, u*x+v ∈ P) :
    copy V u v ⊆ P ∧ copy V u v ⊆ copy P u v ∧ (copy V u v).card = V.card := by
  refine ⟨?_,image_mono _ h,copy_card _ hu _⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact he x hx

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem overlap (hp : Additive.Small P k) (h : Run (region P j) m)
    (hs : V ⊆ P) (ht : ∀ x ∈ V, u*x+v ∈ P) (hu : u ∈ F.K) (hu' : u ≠ 0)
    (ha : 10 ≤ a) (hm : exp (a/4) ≤ m) (hx : ¬Limited F u a) :
    (V.card:ℝ) ≤ exp ((2*j+5)*k - a/4) * P.card := by
  obtain ⟨l,hl,hl',hl''⟩ := run_length _ ha hm
  obtain ⟨h₁,h₂,h₃⟩ := copy_on hu' _ _ hs ht
  have ht₀ := (h.mono hl (Subset.refl _)).match_bound hp h₁ h₂ hu hl'' hx
  rw [h₃] at ht₀
  rw [exp_sub,div_mul_eq_mul_div,le_div_iff₀ (exp_pos _)]
  exact (mul_le_mul_of_nonneg_left hl' (Nat.cast_nonneg _)).trans ht₀

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem chart_run (p : Chart P ι) (i : ι) : Run (region P 4) (p.M i) := by
  refine ⟨p.β i,p.proper.nonzero i,fun t => p.inside ?_⟩
  rw [← p.proper.image,← Int.cast_natCast,← form_single]
  apply mem_image_of_mem
  apply Fintype.mem_piFinset.mpr
  intro l
  by_cases he : l = i
  · subst l
    simp [interval,t.isLt.le]
  · simp [Pi.single_eq_of_ne he,interval]
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem region_eq (P : Finset ℂ) (m : ℕ) : region P m = m • (P-P) := by
  induction m with
  | zero =>
    ext z
    simp [region,Finset.mem_sub]
  | succ m ih =>
    rw [region,succ_nsmul,succ_nsmul,← ih,region]
    ext z
    constructor
    · intro hz
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hz
      obtain ⟨c,hc,x,hx,rfl⟩ := mem_add.mp ha
      obtain ⟨d,hd,y,hy,rfl⟩ := mem_add.mp hb
      exact mem_add.mpr ⟨_,mem_sub.mpr ⟨_,hc,_,hd,rfl⟩,_,mem_sub.mpr ⟨_,hx,_,hy,rfl⟩,by ring⟩
    · intro hz
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
      obtain ⟨c,hc,d,hd,rfl⟩ := mem_sub.mp ha
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hb
      exact mem_sub.mpr ⟨_,mem_add.mpr ⟨_,hc,_,hx,rfl⟩,_,mem_add.mpr ⟨_,hd,_,hy,rfl⟩,by ring⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem diff_self (P : Finset ℂ) : (P-P)-(P-P) = region P 2 := by
  rw [region_eq,two_smul]
  ext z
  constructor
  · intro hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hb
    exact mem_add.mpr ⟨a,ha,_,mem_sub.mpr ⟨_,hy,_,hx,rfl⟩,by ring⟩
  · intro hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hb
    exact mem_sub.mpr ⟨a,ha,_,mem_sub.mpr ⟨_,hy,_,hx,rfl⟩,by ring⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem diff_small (hp : Additive.Small P k) : Additive.Small (P-P) (4*k) := by
  refine ⟨Nat.mul_pos (by decide) hp.pos,hp.nonempty.sub hp.nonempty,?_⟩
  rw [diff_self]
  apply (hp.growth 2 2).trans
  push_cast
  have hs := card_le_card_sub_right (s := P) hp.nonempty
  rw [show (2:ℝ)+2=4 by norm_num]
  gcongr

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem diff_region (hp : P.Nonempty) (j : ℕ) : region P j ⊆ region (P-P) j := by
  have hz : 0 ∈ P-P := by
    obtain ⟨x,hx⟩ := hp
    exact mem_sub.mpr ⟨_,hx,_,hx,sub_self _⟩
  have hs : P-P ⊆ (P-P)-(P-P) := fun x hx =>
    mem_sub.mpr ⟨x,hx,_,hz,sub_zero _⟩
  rw [region_eq,region_eq]
  exact nsmul_subset_nsmul hs (hs hz) le_rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem diff_overlap (hp : Additive.Small P k) (h : Run (region P 4) m)
    (hs : V ⊆ P-P) (ht : ∀ x ∈ V, u*x+v ∈ P-P) (hu : u ∈ F.K) (hu' : u ≠ 0)
    (ha : 10 ≤ a) (hm : exp (a/4) ≤ m) (hx : ¬Limited F u a) :
    (V.card:ℝ) ≤ exp (53*k - a/4) * P.card := by
  have hb := overlap (diff_small hp) (h.mono le_rfl (diff_region hp.nonempty 4)) hs ht
    hu hu' ha hm hx
  refine hb.trans ((mul_le_mul_of_nonneg_left hp.diff (exp_pos _).le).trans_eq ?_)
  rw [← mul_assoc,← exp_add]
  push_cast
  congr 2
  ring
end Erdos89.Rotation

end
end


/- OrderEstimate -/
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def inc (F : StableField) : 𝓞 F.K →+* ℂ := F.K.subtype.comp (algebraMap (𝓞 F.K) F.K)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem inc_inj (F : StableField) : Function.Injective (inc F) := by
  intro x y he
  apply Subtype.ext
  exact F.K.subtype.injective he

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
@[simp] theorem inc_mem (F : StableField) (z : 𝓞 F.K) : inc F z ∈ F.K :=
  (z:F.K).property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem whole_box (F : StableField) (u : ℂ) (H : ℝ) :
    Whole F u H ↔ ∃ v ∈ Lattice.box F.K H, inc F v = u := by
  have he (x : F.K) : IsIntegral ℤ (x:ℂ) ↔ IsIntegral ℤ x :=
    isIntegral_algHom_iff F.K.subtype.toIntAlgHom F.K.subtype.injective
  constructor
  · rintro ⟨hi,x,rfl,hx⟩
    exact ⟨⟨x,(he x).mp hi⟩,Lattice.mem_box.mpr hx,rfl⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨(he _).mpr v.property,v,rfl,Lattice.mem_box.mp hv⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def pick (F : StableField) (x : ℂ) : F.K := if hx : x ∈ F.K then ⟨x,hx⟩ else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem pick_spec (hx : x ∈ F.K) : (pick F x:ℂ) = x := by simp [pick,hx]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
@[simp] theorem pick_coe (x : F.K) : pick F (x:ℂ) = x := by simp [pick,x.property]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
@[simp] theorem pick_inc (x : 𝓞 F.K) : pick F (inc F x) = x := pick_coe (x:F.K)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem pick_add (hx : x ∈ F.K) (hy : y ∈ F.K) : pick F (x+y) = pick F x + pick F y := by
  apply Subtype.ext
  rw [pick_spec (F.K.add_mem hx hy),Subfield.coe_add,pick_spec hx,pick_spec hy]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem pick_sub (hx : x ∈ F.K) (hy : y ∈ F.K) : pick F (x-y) = pick F x - pick F y := by
  apply Subtype.ext
  rw [pick_spec (F.K.sub_mem hx hy),Subfield.coe_sub,pick_spec hx,pick_spec hy]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem pick_mul (hx : x ∈ F.K) (hy : y ∈ F.K) : pick F (x*y) = pick F x * pick F y := by
  apply Subtype.ext
  rw [pick_spec (F.K.mul_mem hx hy),Subfield.coe_mul,pick_spec hx,pick_spec hy]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem pick_div (hx : x ∈ F.K) (hy : y ∈ F.K) : pick F (x/y) = pick F x / pick F y := by
  apply Subtype.ext
  rw [pick_spec (F.K.div_mem hx hy),Subfield.coe_div,pick_spec hx,pick_spec hy]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem pick_ne (hx : x ∈ F.K) (hz : x ≠ 0) : pick F x ≠ 0 := by
  intro he
  exact hz ((pick_spec hx).symm.trans (by rw [he]; rfl))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem picked (h : Capped F x H) (σ : F.K →+* ℂ) : ‖σ (pick F x)‖ ≤ H := by
  obtain ⟨z,rfl,hz⟩ := h
  simpa using hz σ
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem cofactor_bound {x : 𝓞 L₀} (hx : x ∈ Lattice.box L₀ H) (hH : 1 ≤ H)
    (σ : L₀ →+* ℂ) :
    (Ideal.absNorm (principal x):ℝ) ≤ H ^ Module.finrank ℚ L₀ * ‖emb σ x‖ := by
  rw [integral_norm,← prod_erase_mul univ _ (mem_univ σ)]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc
    _ ≤ ∏ _ ∈ univ.erase σ, H :=
      prod_le_prod₀ (fun _ _ => norm_nonneg _) fun τ _ => Lattice.mem_box.mp hx τ
    _ ≤ _ := by
      rw [prod_const,card_erase_of_mem (mem_univ _),card_univ,Embeddings.card]
      exact pow_le_pow_right₀ hH (Nat.sub_le _ _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem cofactor {x : 𝓞 L₀} (hx : x ∈ Lattice.box L₀ H) (hH : 1 ≤ H) (hz : x ≠ 0) :
    ∃ z ∈ Lattice.box L₀ (H ^ Module.finrank ℚ L₀),
      x*z = (Ideal.absNorm (principal x) : 𝓞 L₀) := by
  obtain ⟨z,he⟩ := Ideal.mem_span_singleton.mp (Ideal.absNorm_mem (principal x))
  refine ⟨z,Lattice.mem_box.mpr fun σ => ?_,he.symm⟩
  have hp : 0 < ‖emb σ x‖ := norm_pos_iff.mpr (by
    change σ (x:L₀) ≠ 0
    exact (map_ne_zero σ).mpr (fun h => hz (Subtype.ext h)))
  have ht := cofactor_bound hx hH σ
  have hu := congrArg (fun y => ‖emb σ y‖) he
  simp only [map_natCast,Complex.norm_natCast,map_mul,norm_mul] at hu
  rw [hu,mul_comm] at ht
  exact le_of_mul_le_mul_right ht hp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem whole_inverse (h : Whole F x H) (hz : x ≠ 0) (hH : 1 ≤ H) :
    ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ H^F.degree ∧ Whole F ((m:ℂ)*x⁻¹) (H^F.degree) := by
  obtain ⟨v,hv,rfl⟩ := (whole_box F x H).mp h
  have h₀ : v ≠ 0 := fun h => hz (by rw [h,map_zero])
  obtain ⟨z,ht,he⟩ := cofactor hv hH h₀
  refine ⟨_,norm_pos h₀,principal_bound hv,(whole_box ..).mpr ⟨z,ht,?_⟩⟩
  rw [← div_eq_mul_inv,eq_div_iff hz,mul_comm,← map_mul,he,map_natCast]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem whole_const (F : StableField) (m : ℕ) : Whole F (m:ℂ) m :=
  ⟨isIntegral_natCast _,(m:F.K),by simp,fun σ => by simp⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem whole_scale (h : Whole F x H) (m : ℕ) : Whole F ((m:ℂ)*x) (m*H) :=
  (whole_const ..).mul h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem limited_lower (h : Limited F u a) : 0 ≤ a := by
  obtain ⟨m,hm,h₁,_⟩ := h
  exact one_le_exp_iff.mp ((by exact_mod_cast hm : (1:ℝ) ≤ m).trans h₁)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem limited_inverse (h : Limited F u a) (hu : u ≠ 0) :
    Limited F u⁻¹ ((F.degree+1)*a) := by
  have ha := limited_lower h
  obtain ⟨m,hm,h₁,h₂⟩ := h
  obtain ⟨n,hn,h₃,h₄⟩ := whole_inverse h₂ (mul_ne_zero (by exact_mod_cast hm.ne') hu)
    (one_le_exp_iff.mpr ha)
  rw [Limited,add_mul,one_mul,exp_add,exp_nat_mul]
  refine ⟨n,hn,h₃.trans (le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr ha)),?_⟩
  have ht := whole_scale h₄ m
  have h₀ : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [show (m:ℂ)*(n*((m:ℂ)*u)⁻¹) = n*u⁻¹ by field_simp] at ht
  rw [mul_comm _ (exp a)]
  exact ht.mono (mul_le_mul_of_nonneg_right h₁ (by positivity))
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def countBound (F : StableField) (a : ℝ) := exp a * (2 * exp a + 1)^F.degree

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem count_limited (h : ∀ u ∈ U, Limited F u a) : (U.card:ℝ) ≤ countBound F a := by
  let I := Icc 1 ⌊exp a⌋₊
  let B := Lattice.box F.K (exp a)
  have hs : U ⊆ (I ×ˢ B).image fun z => inc F z.2 / z.1 := by
    intro u hu
    obtain ⟨m,hm,hh,ht⟩ := h _ hu
    obtain ⟨x,hx,he⟩ := (whole_box ..).mp ht
    have hz : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    exact mem_image.mpr ⟨(m,x),mem_product.mpr ⟨mem_Icc.mpr ⟨hm,Nat.le_floor hh⟩,hx⟩,
      by simp only [he,mul_div_cancel_left₀ _ hz]⟩
  refine (Nat.cast_le.mpr ((card_le_card hs).trans card_image_le)).trans ?_
  rw [card_product,Nat.cast_mul]
  have hh : (I.card:ℝ) ≤ exp a := by
    simpa [I] using Nat.floor_le (exp_pos a).le
  exact mul_le_mul hh (Lattice.card_box F.K (exp_pos _).le) (by positivity) (exp_pos _).le

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem count_estimate (h : ∀ u ∈ U, Limited F u a) (ha : 0 ≤ a) :
    (U.card:ℝ) ≤ exp ((F.degree+1)*(a+101)) := by
  apply (count_limited h).trans
  unfold countBound
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  rw [max_eq_left (by linarith : 0 ≤ 100+a)]
  nlinarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem limited_cap (h : Limited F u a) : Capped F u (exp a) := by
  have hu := h.mem
  obtain ⟨m,hm,hb,_,hc⟩ := h
  refine ⟨⟨u,hu⟩,rfl,fun σ => ?_⟩
  have he : (↑((m:F.K)*(⟨u,hu⟩:F.K)):ℂ) = m*u := by simp
  rw [← he] at hc
  obtain ⟨z,hz,hz'⟩ := hc
  have hh : z = (m:F.K)*⟨u,hu⟩ := Subtype.ext hz
  have ht := hz' σ
  rw [hh,map_mul,map_natCast,norm_mul,Complex.norm_natCast] at ht
  exact (le_mul_of_one_le_left (by positivity) (show (1:ℝ) ≤ m by exact_mod_cast hm)).trans ht

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem limited_log (h : Limited F u a) (hu : u ≠ 0) (σ : F.K →+* ℂ) :
    |log ‖σ (pick F u)‖| ≤ (F.degree+1)*a := by
  have hz : 0 < ‖σ (pick F u)‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr (pick_ne h.mem hu))
  have ht := log_le_log hz (picked (limited_cap h) σ)
  rw [log_exp] at ht
  have he : pick F u⁻¹ = (pick F u)⁻¹ := by
    apply Subtype.ext
    rw [pick_spec (F.K.inv_mem h.mem),Subfield.coe_inv,pick_spec h.mem]
  have hh := picked (limited_cap (limited_inverse h hu)) σ
  rw [he,map_inv₀,norm_inv] at hh
  have hl := log_le_log (inv_pos.mpr hz) hh
  rw [log_inv,log_exp] at hl
  exact abs_le.mpr ⟨by linarith,ht.trans (le_mul_of_one_le_left (limited_lower h) (by simp))⟩
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

open IsDedekindDomain FinitePlace

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def rates (F : StableField) (x : ℂ) (p : Place F.K) := val p (pick F x)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def logs (F : StableField) (x : ℂ) (σ : F.K →+* ℂ) := log ‖σ (pick F x)‖

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def flags (F : StableField) (x : ℂ) (σ : F.K →+* ℂ) := ⌊logs F x σ⌋

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem log_ratio (hu : u ∈ F.K) (hv : v ∈ F.K) (hu' : u ≠ 0) (hv' : v ≠ 0)
    (he : flags F u = flags F v) (σ : F.K →+* ℂ) :
    ‖σ (pick F u / pick F v)‖ ≤ exp 1 := by
  have ht := congrFun he σ
  have h : logs F u σ ≤ 1 + logs F v σ := by
    unfold flags at ht
    linarith [Int.floor_le (logs F v σ),Int.lt_floor_add_one (logs F u σ),congrArg (Int.cast (R:=ℝ)) ht]
  have hp : 0 < ‖σ (pick F u)‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr (pick_ne hu hu'))
  have hq : 0 < ‖σ (pick F v)‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr (pick_ne hv hv'))
  rw [map_div₀,norm_div,div_le_iff₀ hq,← log_le_log_iff hp (by positivity),log_mul (by positivity) hq.ne',log_exp]
  exact h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem order_flag_size (hh : ∀ u ∈ U, u ∈ F.K ∧ u ≠ 0)
    (hr : ∀ u ∈ U, ∀ v ∈ U, rates F u = rates F v)
    (hf : ∀ u ∈ U, ∀ v ∈ U, flags F u = flags F v) :
    (U.card:ℝ) ≤ (2*exp 1+1)^F.degree := by
  obtain rfl|⟨v,hv⟩ := U.eq_empty_or_nonempty
  · simp only [card_empty,Nat.cast_zero]
    positivity
  obtain ⟨hm,hz⟩ := hh _ hv
  have hs : U ⊆ (Lattice.box F.K (exp 1)).image (fun x => inc F x * v) := by
    intro u hu
    obtain ⟨hn,hq⟩ := hh _ hu
    have ht (p : Place F.K) : val p (pick F u / pick F v) ≤ 1 := by
      have he : val p (pick F u) = val p (pick F v) := congrFun (hr _ hu _ hv) p
      rw [map_div₀,he,div_self (show val p (pick F v) ≠ 0 by
        exact (map_ne_zero _).mpr (pick_ne hm hz))]
    obtain ⟨x,hx⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R:=𝓞 F.K) _ _ ht
    refine mem_image.mpr ⟨x,Lattice.mem_box.mpr fun σ => ?_,?_⟩
    · change ‖σ (algebraMap _ F.K x)‖ ≤ _
      rw [hx]
      exact log_ratio hn hm hq hz (hf _ hu _ hv) σ
    change (↑(algebraMap _ F.K x):ℂ)*v = u
    rw [hx,Subfield.coe_div,pick_spec hn,pick_spec hm,div_mul_cancel₀ _ hz]
  exact (Nat.cast_le.mpr ((card_le_card hs).trans card_image_le)).trans (Lattice.card_box _ (exp_pos _).le)
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def flagLimit (F : StableField) (a : ℝ) := ⌈(F.degree+1)*a+1⌉₊

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem flag_card (ha : 0 ≤ a) (h : ∀ u ∈ U, u ≠ 0 ∧ Limited F u a) :
    ((U.image (flags F)).card:ℝ) ≤ (2*((F.degree+1)*a+2)+1)^F.degree := by
  let m := flagLimit F a
  have hs : U.image (flags F) ⊆ sides (fun _ => m) := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    apply Fintype.mem_piFinset.mpr
    intro σ
    apply mem_Icc.mpr
    have hb : (F.degree+1)*a+1 ≤ (m:ℝ) := Nat.le_ceil _
    have hx : |logs F u σ| ≤ (F.degree+1)*a := limited_log (h _ hu).2 (h _ hu).1 σ
    unfold flags
    have he := abs_le.mp hx
    have hh := Int.lt_floor_add_one (logs F u σ)
    have hl := Int.floor_le (logs F u σ)
    exact_mod_cast (show -(m:ℝ) ≤ (⌊logs F u σ⌋:ℝ) ∧ (⌊logs F u σ⌋:ℝ) ≤ m from ⟨by linarith,by linarith⟩)
  apply (Nat.cast_le.mpr (card_le_card hs)).trans
  rw [card_sides,prod_const,card_univ,NumberField.Embeddings.card]
  push_cast
  have ht : (m:ℝ) ≤ (F.degree+1)*a+2 := by
    unfold m flagLimit
    linarith [Nat.ceil_lt_add_one (show 0 ≤ (F.degree+1)*a+1 by positivity)]
  unfold StableField.degree at *
  gcongr

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def orderLimit (F : StableField) (a : ℝ) :=
  (2*((F.degree+1)*a+2)+1)^F.degree * (2*exp 1+1)^F.degree

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem order_size (ha : 0 ≤ a) (h : ∀ u ∈ U, u ≠ 0 ∧ Limited F u a)
    (hr : ∀ u ∈ U, ∀ v ∈ U, rates F u = rates F v) :
    (U.card:ℝ) ≤ orderLimit F a := by
  refine Spatial.count_by (fun x hx => mem_image_of_mem (flags F) hx) (flag_card ha h)
    (by positivity) ?_
  intro B hb ht
  exact order_flag_size (fun u hu => ⟨(h _ (hb hu)).2.mem,(h _ (hb hu)).1⟩)
    (fun u hu v hv => hr _ (hb hu) _ (hb hv)) ht

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem order_count (ha : 0 ≤ a) (h : ∀ u ∈ U, u ≠ 0 ∧ Limited F u a) :
    (U.card:ℝ) ≤ (U.image (rates F)).card * orderLimit F a := by
  refine Spatial.count_by (fun x hx => mem_image_of_mem (rates F) hx) le_rfl
    (by unfold orderLimit; positivity) ?_
  exact fun _ hb => order_size ha (fun _ hu => h _ (hb hu))
end Erdos89.Rotation

end
end
