import Mathlib
import Conjectures.Erdos.P89.LargeCase

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- SieveWeights -/
section
noncomputable section
open Finset Real Filter NumberField
open scoped Classical Pointwise nonZeroDivisors

namespace Erdos89.Rotation.Signal.Wide.Terminal.Rebox

open Erdos89.Progress Erdos89.Lattice Erdos89.FinitePlace Growth Descent Initial
open Bonferroni

variable {P U V : Finset ℂ} {D : Finset Segment} {X : ℝ} {F : StableField}
    {S₀ T₀ : Finset (Place F.K)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def topWeight (F : StableField) (T : Finset (Place F.K)) (X : ℝ) (s : Segment) :=
  upper (truncation X) 1 T (mark F s)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def tailWeight (F : StableField) (T : Finset (Place F.K)) (X : ℝ) (s : Segment) :=
  tail (truncation X) 1 T (mark F s)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem mark_range (F : StableField) (s : Segment) (p : Place F.K) :
    mark F s p ∈ Set.Icc (0:ℝ) 1 := by
  unfold mark
  split <;> simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem weights_point (F : StableField) (T : Finset (Place F.K)) (X : ℝ) (s : Segment) :
    0 ≤ value F 1 T s ∧ value F 1 T s ≤ topWeight F T X s ∧
    topWeight F T X s ≤ value F 1 T s + tailWeight F T X s :=
  upper_sandwich (fun p _ => mark_range F s p) zero_le_one le_rfl _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem weight_nonneg (F : StableField) (T : Finset (Place F.K)) (X : ℝ) (s : Segment) :
    0 ≤ topWeight F T X s ∧ 0 ≤ tailWeight F T X s := by
  obtain ⟨h₀,h₁,h₂⟩ := weights_point F T X s
  exact ⟨h₀.trans h₁,by linarith only [h₁,h₂]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem weights_sum (F : StableField) (T : Finset (Place F.K)) (X : ℝ) (D : Finset Segment) :
    (∑ s ∈ D, value F 1 T s) ≤ ∑ s ∈ D, topWeight F T X s ∧
    (∑ s ∈ D, topWeight F T X s) ≤
      (∑ s ∈ D, value F 1 T s) + ∑ s ∈ D, tailWeight F T X s := by
  rw [← sum_add_distrib]
  exact ⟨sum_le_sum fun s _ => (weights_point F T X s).2.1,
    sum_le_sum fun s _ => (weights_point F T X s).2.2⟩

structure Means (P U V : Finset ℂ) (F : StableField) (T : Finset (Place F.K)) (X : ℝ) : Prop where
  top : |(∑ s ∈ U ×ˢ V, topWeight F T X s) - (U.card:ℝ)*V.card*passingRate T| ≤
    7*lowCost P U V X
  tail : (∑ s ∈ U ×ˢ V, tailWeight F T X s) ≤ 2*lowCost P U V X

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem low_means :
    ∀ᶠ X : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} {a₁ : WindowData P F X}
      {T₀ : Finset (Place F.K)} {U V : Finset ℂ}, Medium a₁ T₀ → U ⊆ P → V ⊆ P →
      Means P U V F T₀ X := by
  filter_upwards [low_moments,trunc_price,medium_rates]
    with X hh hp hr P F a₁ T₀ U V hm hu hv
  obtain ⟨h₁,h₂,h₃⟩ := hr hm
  have he : totalError (fun _ => 1) (mark F) ((U.card:ℝ)*V.card) chance
      (chunks (Wide.order (truncation X)+1) T₀) (U ×ˢ V) ≤ lowCost P U V X := by
    apply (hh a₁ hm (filter_subset _ _) (hp hm) hu hv).trans
    have := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ basicCost P U V by unfold basicCost; positivity)
    unfold WindowData.pointBill lowCost basicCost
    unfold basicCost at this
    linarith only [this]
  have hn : 0 ≤ (U.card:ℝ)*V.card := by positivity
  have h₄ := mul_le_mul h₂ (area_le hu V) hn (dust_pos 0.4 X).le
  have h₅ := mul_le_mul h₃ (area_le hu V) hn (dust_pos 0.4 X).le
  have hl := level_bound (fun _ _ => (chance_pos _).le) zero_le_one le_rfl hn he
  have ht : (∑ s ∈ U ×ˢ V, tailWeight F T₀ X s) ≤ 2*lowCost P U V X := by
    apply le_trans (by simpa only [one_mul,tailWeight,Wide.tail,volume] using hl :
      (∑ s ∈ U ×ˢ V, tailWeight F T₀ X s) ≤ (U.card:ℝ)*V.card*
        exp (exp 1*volume T₀ - Wide.order (truncation X)) + lowCost P U V X)
    unfold lowCost
    linarith only [h₄]
  have ht' := exponential_model (fun _ _ => chance_range _) zero_le_one le_rfl hn
    (fun _ _ => zero_le_one) (fun s _ p _ => mark_range F s p) he
  have hq : |(∑ s ∈ U ×ˢ V, value F 1 T₀ s) - (U.card:ℝ)*V.card*passingRate T₀| ≤
      5*lowCost P U V X := by
    simp only [one_mul] at ht'
    apply ht'.trans
    unfold volume at h₄
    unfold lowCost
    linarith only [h₄,h₅]
  obtain ⟨hs,hs'⟩ := weights_sum F T₀ X (U ×ˢ V)
  refine ⟨abs_le.mpr ?_,ht⟩
  have hc : 0 ≤ lowCost P U V X := mul_nonneg (dust_pos ..).le (hn.trans (area_le hu V))
  constructor <;> linarith only [hs,hs',ht,hc,(abs_le.mp hq).1,(abs_le.mp hq).2]

end Erdos89.Rotation.Signal.Wide.Terminal.Rebox
end
end


/- JointSieve -/
section
noncomputable section
open Finset Real Filter NumberField
open scoped Classical Pointwise nonZeroDivisors

namespace Erdos89.Rotation.Signal.Wide.Terminal.Rebox

open Erdos89.Progress Erdos89.Lattice Erdos89.FinitePlace Growth Descent Initial
open Bonferroni

variable {P U V : Finset ℂ} {D : Finset Segment} {X : ℝ} {F : StableField}
    {S₀ T₀ : Finset (Place F.K)}
    {H : ℝ} {a₁ : WindowData P F X}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Means.mass (h : Means P U V F T₀ X) (hu : U ⊆ P) :
    (∑ s ∈ U ×ˢ V, topWeight F T₀ X s) ≤ 10*basicCost P U V ∧
    (∑ s ∈ U ×ˢ V, tailWeight F T₀ X s) ≤ 10*basicCost P U V := by
  have hp : 0 ≤ (U.card:ℝ)*V.card := by positivity
  have h₀ := area_le hu V
  have hr := (mul_le_of_le_one_right hp (omega_le T₀)).trans h₀
  have he : lowCost P U V X ≤ basicCost P U V :=
    mul_le_of_le_one_left (hp.trans h₀) (exp_le_one_iff.mpr (neg_nonpos.mpr (exp_pos _).le))
  constructor <;> linarith only [h₀,hp,hr,he,(abs_le.mp h.top).2,h.tail]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem regular_weights (rm : Room P F H) (hh : Ample P H)
    (ht : UnitDen rm (T₀ ∪ S₀)) (hd : Disjoint T₀ S₀) (hu : U ⊆ P) (hv : V ⊆ P)
    (hp : ∀ T ∈ chunks (Wide.order (truncation X)+1) T₀, price T ≤ L P.card/32)
    (hm : Means P U V F T₀ X) :
    let valid (w : Segment → ℝ) :=
      Wide.Regular (U ×ˢ V) (mark F) S₀ (L P.card/32)
        (allCost H P U V * exp (volume T₀)) w
    valid (topWeight F T₀ X) ∧ valid (tailWeight F T₀ X) := by
  have hf := flat_box rm hh ht hu hv
  have hc : 0 ≤ allCost H P U V := by unfold allCost sheetCost; positivity
  have he := (allCost_lower rm hh U V).trans
    (le_mul_of_one_le_right hc (one_le_exp_iff.mpr (volume_nonneg T₀)))
  have ht' (T) (hT : T ∈ chunks (Wide.order (truncation X)+1) T₀) :
      price T + L P.card/32 ≤ L P.card/16 := by linarith only [hp _ hT]
  refine ⟨⟨?_, fun s _ => (weight_nonneg F T₀ X s).1, (hm.mass hu).1.trans he,
    fun s _ p _ => mark_range _ _ _⟩,⟨?_,fun s _ => (weight_nonneg F T₀ X s).2,
    (hm.mass hu).2.trans he,fun s _ p _ => mark_range _ _ _⟩⟩
  · have h := hf.weigh hd hc (by norm_num : |-(1:ℝ)| ≤ 1)
      (filter_subset _ _ : chunks (Wide.order (truncation X)) T₀ ⊆ T₀.powerset)
      (fun T h => ht' T (mem_chunks.mpr ⟨(mem_chunks.mp h).1,
        (mem_chunks.mp h).2.trans (Nat.lt_succ_self _)⟩)) le_rfl
    have hw : topWeight F T₀ X = fun s =>
        poly (chunks (Wide.order (truncation X)) T₀) (Bonferroni.scale (-1) (mark F s)) :=
      funext fun s => upper_poly _ _ _ _
    rw [hw]
    simp only [one_mul] at h
    exact h
  · have h := hf.weigh hd hc (by norm_num : |(1:ℝ)| ≤ 1)
      (𝒟:=T₀.powersetCard (Wide.order (truncation X)))
      (fun _ h => mem_powerset.mpr (mem_powersetCard.mp h).1)
      (fun T h => ht' T (mem_chunks.mpr ⟨(mem_powersetCard.mp h).1,
        by rw [(mem_powersetCard.mp h).2]; exact Nat.lt_succ_self _⟩)) le_rfl
    simp only [one_mul] at h
    exact h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem weight_estimates :
    ∀ᶠ X : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} (a₁ : WindowData P F X)
      {S₀ T₀ : Finset (Place F.K)} {U V : Finset ℂ},
      Half F (Main P F (old X)) S₀ → Medium a₁ T₀ → Disjoint T₀ S₀ →
      U ⊆ P → V ⊆ P → Means P U V F T₀ X →
      let estimated (w : Segment → ℝ) :=
        Estimate (∑ s ∈ U ×ˢ V, w s * value F 1 S₀ s)
          (∑ s ∈ U ×ˢ V, w s) (passingRate S₀) (lowCost P U V X)
      estimated (topWeight F T₀ X) ∧ estimated (tailWeight F T₀ X) := by
  have h₁ : ∀ᶠ X : ℝ in atTop, 32*exp (1100000*X) ≤ exp (10000000000000000*X) :=
    by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  have h₂ : ∀ᶠ X : ℝ in atTop, 3*(2000000*X+exp (0.4*X)) ≤ exp (1000000*X) :=
    by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [old_top.eventually abundant,trunc_price,h₁,h₂]
    with X ha hp h₁ h₂ P F a₁ S₀ T₀ U V hs hm hd hu hv hl
  let rm := reducedRoom a₁
  let Y := exp (100*old X)
  have sc := (ha a₁.ctx).scale
  have hr := half_range (swap_range _ _ _) hs
  have hl₁ : exp (1100000*X) ≤ L P.card/32 := by
    have h := a₁.ctx.space
    rw [old,← mul_assoc,show (1000000000000:ℝ)*10000 = 10000000000000000 by norm_num] at h
    linarith only [h,h₁]
  have hh := regular_weights rm sc.ample (reduced_units hm sc.high hr) hd hu hv
    (fun T hT => (hp hm _ hT).trans hl₁) hl
  have ht : exp (-Y/3)*exp (volume T₀) ≤ dust 0.4 X := by
    rw [← exp_add,dust,exp_le_exp]
    unfold Y
    rw [high_eq,highMark]
    linarith only [h₂,hm.volume,a₁.large]
  have hcost : exp (-Y/2) * (allCost (exp (3*old X)) P U V * exp (volume T₀)) ≤
      lowCost P U V X := by
    rw [← mul_assoc]
    apply (mul_le_mul_of_nonneg_right (allCost_upper rm sc.ample sc.high U V) (exp_pos _).le).trans
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right ht (by unfold basicCost; positivity)
  have finish (w : Segment → ℝ)
      (h : Wide.Regular (U ×ˢ V) (mark F) S₀ (L P.card/32)
        (allCost (exp (3*old X)) P U V * exp (volume T₀)) w) :
      Estimate (∑ s ∈ U ×ˢ V, w s * value F 1 S₀ s)
          (∑ s ∈ U ×ˢ V, w s) (passingRate S₀) (lowCost P U V X) := by
    have h' := (h.sieve (rm.interval sc.high hr) a₁.ctx.Lpos.le zero_le_one le_rfl).weaken
      (model_pos ..).le hcost
    simpa only [measure,value,model,one_mul,passingRate] using h'
  exact ⟨finish _ hh.1,finish _ hh.2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem joint_hits (hs : D ⊆ P ×ˢ P) :
    Passing.hits (joint F S₀ T₀ P) D =
      ∑ s ∈ D, value F 1 T₀ s * value F 1 S₀ s := by
  have hk : kept F T₀ D ⊆ P ×ˢ P := (filter_subset _ _).trans hs
  rw [Passing.hits,joint,inter_assoc,pass_inter hs,pass_inter hk,← value_sum,kept,sum_filter]
  exact sum_congr rfl fun s _ => by rw [value_pass F T₀,ite_mul,one_mul,zero_mul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem joint_sandwich (hs : D ⊆ P ×ˢ P) (X : ℝ) :
    Passing.hits (joint F S₀ T₀ P) D ≤ (∑ s ∈ D, topWeight F T₀ X s * value F 1 S₀ s) ∧
    (∑ s ∈ D, topWeight F T₀ X s * value F 1 S₀ s) ≤
      Passing.hits (joint F S₀ T₀ P) D + ∑ s ∈ D, tailWeight F T₀ X s * value F 1 S₀ s := by
  rw [joint_hits hs,← sum_add_distrib]
  refine ⟨sum_le_sum fun s _ => ?_,sum_le_sum fun s _ => ?_⟩
  · exact mul_le_mul_of_nonneg_right (weights_point F T₀ X s).2.1 (weights_point F S₀ X s).1
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (weights_point F T₀ X s).2.2 (weights_point F S₀ X s).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem absorb_low :
    ∀ᶠ X : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} {a₁ : WindowData P F X}
      {T₀ : Finset (Place F.K)}, Medium a₁ T₀ →
      ∀ U V : Finset ℂ, 20 * lowCost P U V X ≤
        passingRate T₀ * (Bounds.error X*Bounds.error X * basicCost P U V) := by
  have hh : ∀ᶠ X : ℝ in atTop, 20 + 2000000*X + 2*exp (0.27*X) ≤ exp (0.4*X) :=
    by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [hh] with X h P F a₁ T₀ hm U V
  unfold lowCost
  rw [← mul_assoc 20,← mul_assoc (passingRate T₀)]
  apply mul_le_mul_of_nonneg_right _ (by unfold basicCost; positivity)
  apply (mul_le_mul_of_nonneg_right (show (20:ℝ) ≤ exp 20 by linarith [add_one_le_exp 20])
    (dust_pos 0.4 X).le).trans
  rw [passingRate,Bounds.error,dust,← exp_add,← exp_add,← exp_add,exp_le_exp]
  linarith only [h,hm.volume,a₁.large]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem combine_estimates {n t r z q b u v j₀ : ℝ}
    (h₀ : 0 ≤ n) (ht : 0 ≤ t) (hr : 0 ≤ r) (hz : 0 ≤ z)
    (hc : 20*z ≤ t*b) (hm : |u - n*t| ≤ 7*z) (hl : v ≤ 2*z)
    (he : Estimate q u r z) {w : ℝ} (he' : Estimate w v r z)
    (hs : j₀ ≤ q ∧ q ≤ j₀ + w) :
    j₀ ≤ r*t*(4*n+b) ∧ r*t*(1/4*n) ≤ j₀ + r*t*b := by
  have hp := mul_nonneg h₀ ht
  constructor
  · apply hs.1.trans (he.upper.trans _)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hr
    linarith only [hp,hz,hc,(abs_le.mp hm).2]
  · have hh : r*t*(1/4*n) ≤ r*(0.95*u-z) - r*(1.05*v+z) + r*t*b := by
      rw [mul_assoc,mul_assoc r t b,← mul_sub,← mul_add]
      apply mul_le_mul_of_nonneg_left _ hr
      linarith only [hp,hz,hc,(abs_le.mp hm).1,hl]
    linarith only [hh,hs.2,he.lower,he'.upper]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem joint_estimate :
    ∀ᶠ X : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} (a₁ : WindowData P F X)
      {S₀ T₀ : Finset (Place F.K)}, Half F (Main P F (old X)) S₀ →
      Medium a₁ T₀ → Disjoint T₀ S₀ →
      approximate P (joint F S₀ T₀ P) (passingRate S₀*passingRate T₀) X := by
  filter_upwards [low_means,weight_estimates,absorb_low]
    with X hm he h P F a₁ S₀ T₀ hs ht hd
  have both (U V : Finset ℂ) (hu : U ⊆ P) (hv : V ⊆ P) :
      let r := passingRate S₀ * passingRate T₀
      let b := Bounds.error X * Bounds.error X * basicCost P U V
      let n := (U.card:ℝ)*V.card
      let j := Passing.hits (joint F S₀ T₀ P) (U ×ˢ V)
      j ≤ r*(4*n+b) ∧ r*(1/4*n) ≤ j + r*b := by
    have hl := hm ht hu hv
    obtain ⟨hq,hr⟩ := he a₁ hs ht hd hu hv hl
    exact combine_estimates (by positivity : 0 ≤ (U.card:ℝ)*V.card) (omega_pos T₀).le
      (omega_pos S₀).le (mul_nonneg (dust_pos ..).le (by unfold basicCost; positivity))
      (h ht U V) hl.top hl.tail hq hr (joint_sandwich (product_subset_product hu hv) X)
  constructor
  · intro U hu V hv
    simpa only [basicCost,mul_assoc] using (both U V hu hv).1
  · intro U hu V hv
    simpa only [basicCost,mul_assoc] using (both U V hu hv).2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem rebox :
    ∀ᶠ X : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} (_ : BlockData P F X),
      Bounds.Yields P F X (1 - exp (-0.03*X)) := by
  filter_upwards [windows,large_case,medium_event,joint_estimate,joint_data,model_transfer]
    with X hw hl hm he hd ht P F q
  obtain ⟨a₁⟩ := hw q
  rcases le_total (exp (0.8*X)) (delta F.K) with h|h
  · exact hl a₁ h
  obtain ⟨S₀,hs⟩ := Terminal.select F (L P.card) (exp (100*old X))
  obtain ⟨T₀,hT⟩ := a₁.choice
  have hc := hm a₁ hT h
  exact ht a₁ hs (hd a₁ hs hT hc (he a₁ hs hc (a₁.supplement_disjoint hs hT)))

end Erdos89.Rotation.Signal.Wide.Terminal.Rebox
end
end


/- BoxImprovement -/
section
noncomputable section
open Finset Real Filter NumberField
open scoped Classical Pointwise ComplexConjugate nonZeroDivisors

namespace Erdos89.Rotation.Signal.Wide.Terminal.Rebox

open Erdos89.Progress Growth Descent Initial

variable {P Q V : Finset ℂ} {t d : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def innerScale (t : ℝ) := (1/10000)*t

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem innerScale_top : Tendsto innerScale atTop atTop :=
  Tendsto.const_mul_atTop (by norm_num) Filter.tendsto_id

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem old_inner (t : ℝ) : old (innerScale t) = t := by unfold old innerScale; ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem layout_bound :
    ∀ᶠ t : ℝ in atTop, ∀ (V : Finset ℂ) (n : ℕ), 0 < V.card → n ≤ 2*V.card →
      ((V-V).card:ℝ) ≤ n*big 0.00000000001 t →
      Nonempty (Layout V (exp (0.00001 * innerScale t))) := by
  have hb : (0:ℝ) < 0.00000000001 := by norm_num
  filter_upwards [(loss_rate hb).le (b:=0.000000001) (by norm_num),
    (rank_rate hb).le (b:=0.000000001) (by norm_num)] with t hs hr V n hv hn hd
  rw [innerScale,← mul_assoc,show (0.00001:ℝ)*(1/10000) = 0.000000001 by norm_num]
  exact layout (spread_small hv hn hd) hs hr

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem loss_rates (hd : 0 < d) :
    ∀ᶠ t : ℝ in atTop, exp (-d*t) ≤ 1/2 ∧
      exp (-d*t) + exp (-0.03*innerScale t) ≤ 1 / t^4 := by
  have ha : ∀ᶠ t : ℝ in atTop, 2*t^4 ≤ exp (d*t) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  have hb : ∀ᶠ t : ℝ in atTop, 2*t^4 ≤ exp (0.000003*t) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [ha,hb,eventually_ge_atTop 1] with t h₁ h₂ ht
  have hp : 0 < t := by linarith
  have hh : 1 ≤ t^4 := one_le_pow₀ ht
  rw [neg_mul,exp_neg,innerScale,← mul_assoc (-0.03),
    show (-0.03:ℝ)*(1/10000) = -0.000003 by norm_num,neg_mul,exp_neg]
  have he : (exp (d*t))⁻¹ ≤ 1/(2*t^4) := by
    rw [one_div]; exact (inv_le_inv₀ (exp_pos _) (by positivity)).mpr h₁
  have he' : (exp (0.000003*t))⁻¹ ≤ 1/(2*t^4) := by
    rw [one_div]; exact (inv_le_inv₀ (exp_pos _) (by positivity)).mpr h₂
  refine ⟨he.trans (one_div_le_one_div_of_le (by norm_num) (by linarith)),?_⟩
  exact (add_le_add he he').trans_eq (by field_simp; ring)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem new_block :
    ∀ᶠ t : ℝ in atTop, ∀ {P V : Finset ℂ} {F : StableField}, Start P F t →
      ratio P ≤ 1/2 → V ⊆ P → P.card ≤ 2*V.card →
      ((V-V).card:ℝ) ≤ P.card * big 0.00000000001 t →
      Nonempty (BlockData V F (innerScale t)) := by
  have hd : ∀ᶠ t : ℝ in atTop, t^3 ≤ exp (0.000000001*t) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [hd,layout_bound,innerScale_top.eventually (eventually_ge_atTop 1)]
    with t hd hL ht P V F s hr hv hn hΔ
  have h₀ := s.many
  obtain ⟨l⟩ := hL V P.card (by omega) hn hΔ
  have h₁ : ratio V ≤ 1 :=
    (ratio_half hv (by omega) hn hr (by norm_num)).trans (by norm_num)
  obtain ⟨ctx⟩ := s.conditions hv hn h₁
  have hh : Nonempty (Conditions V F (old (innerScale t))) := by
    rw [old_inner]
    exact ⟨ctx⟩
  obtain ⟨ctx'⟩ := hh
  refine ⟨l,ctx',s.deg.trans ?_,ht⟩
  rw [innerScale,← mul_assoc,show (0.00001:ℝ)*(1/10000) = 0.000000001 by norm_num]
  exact hd

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem retained (hv : V ⊆ P) (hx : ((P \ V).card:ℝ) ≤ exp (-d*t)*P.card)
    (hs : (1-exp (-0.03*innerScale t))*V.card ≤ (Q.card:ℝ))
    (hl : exp (-d*t) + exp (-0.03*innerScale t) ≤ 1/t^4) :
    (P.card:ℝ)*(1-1/t^4) ≤ Q.card := by
  rw [card_sdiff_of_subset hv,Nat.cast_sub (card_le_card hv)] at hx
  have hn := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hv))
    (exp_pos (-0.03*innerScale t)).le
  have hp := mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) P.card)
  linarith only [hx,hs,hn,hp]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem improve_normalized :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField}, Start P F t → ratio P ≤ 1/2 →
      ∃ Q ⊆ P, (P.card:ℝ)*(1-1/t^4) ≤ Q.card ∧ InBox Q (exp (t/2)) ((t/2)^3) := by
  obtain ⟨d,hd,hset⟩ := Orders.difference_set (b:=0.00000000001) (by norm_num)
  filter_upwards [hset,Obstruction.inner_degree,new_block,innerScale_top.eventually rebox,
    loss_rates hd] with t hset hdeg hB hmodel hl P F s hr
  obtain ⟨ctx⟩ := s.conditions Subset.rfl (by omega) (hr.trans (by norm_num))
  obtain ⟨V,hv,hx,hΔ⟩ := hset ctx
  have hn := retain_half hv (hx.trans (mul_le_mul_of_nonneg_right hl.1 (Nat.cast_nonneg _)))
  obtain ⟨q⟩ := hB s hr hv hn hΔ
  obtain ⟨Q,hq,hs,G,_,hG,hbox⟩ := hmodel q
  have hg : (G.degree:ℝ) ≤ (t/2)^3 := (Nat.cast_le.mpr hG).trans (hdeg ctx)
  have hb : InBox Q (exp (20*innerScale t)) ((t/2)^3) := ⟨G,hg,hbox⟩
  exact ⟨Q,hq.trans hv,retained hv hx hs hl.2,hb.mono
    (exp_le_exp.mpr (by unfold innerScale; linarith [s.large])) le_rfl⟩

end Erdos89.Rotation.Signal.Wide.Terminal.Rebox

namespace Erdos89
open Rotation.Signal.Wide.Terminal.Rebox

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem box_improvement : Improvement exponent 1 := by
  filter_upwards [normalize_admissible,improve_normalized] with t hn hi P ha hr
  obtain ⟨u,v,F,hu,⟨s⟩⟩ := hn P ha (hr.trans (by norm_num))
  obtain ⟨Q,hQ,hc,hb⟩ := hi s ((Progress.scaled_ratio P hu v).trans hr)
  obtain ⟨V,hV,he,hbox⟩ := Rotation.Signal.Initial.lift_box hu hQ hb
  rw [Progress.copy_card P hu] at hc
  exact ⟨V,hV,by rwa [he],hbox⟩

end Erdos89
end
end
