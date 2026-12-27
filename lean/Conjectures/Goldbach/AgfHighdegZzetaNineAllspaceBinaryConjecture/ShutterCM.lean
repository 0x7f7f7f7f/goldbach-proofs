import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.Rays
import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.HeightCM

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from SignedBlocks in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/


variable (Ω : Set NineCM.Triple)
section

/-!
Bounds for the sliding-window error. The choice of window radius is cubic
in the size of the unshifted patch.
-/

open Finset Real Filter
open scoped Classical BigOperators
noncomputable section
namespace NineCM.Mid
open NineCM.Field Supply Edge

variable {L A η θ : ℝ} {T M : ℕ}

lemma prime_card_simple (T : ℕ) : ((pruned Ω T).card:ℝ) ≤ (2*(T:ℝ)+1)^6 :=
  (Nat.cast_le.mpr (card_le_card (prime_sub Ω T))).trans_eq (cube_card T)

lemma prime_card_late :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℕ in atTop,
      ((pruned Ω T).card:ℝ) ≤ K * log T * mass T := by

  refine ⟨primeCap,primeCap_pos,?_⟩
  filter_upwards [prime_upper,eventually_gt_atTop 1] with T hh ht
  have hl : 0 < log T := log_pos (by exact_mod_cast ht)
  apply (Nat.cast_le.mpr (card_le_card (pruned_sub Ω T))).trans
  refine hh.trans_eq ?_
  unfold mass Supply.volume
  field_simp

def shutter (T : ℕ) (θ : ℝ) := ⌈((T:ℝ)^θ)^3⌉₊

lemma shutter_limits (hT : 1 ≤ (T:ℝ)) (hθ : 0 ≤ θ) :
    ((T:ℝ)^θ)^3 ≤ (shutter T θ:ℝ) ∧ (shutter T θ:ℝ) ≤ 2*((T:ℝ)^θ)^3 := by
  have hA := one_le_rpow hT hθ
  unfold shutter
  exact ⟨Nat.le_ceil _,by
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ ((T:ℝ)^θ)^3),
      one_le_pow₀ (n:=3) hA]⟩

lemma shutter_time (hθ : 0 < θ) :
    ∀ᶠ T : ℕ in atTop, 1000000*(log T)^3 ≤ (T:ℝ)^θ := by
  have ht := (tendsto_rpow_atTop hθ).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually (log_power 3 (1000000/θ^3)),eventually_gt_atTop 0] with T h hT
  change 1000000/θ^3 * log ((T:ℝ)^θ)^3 ≤ _ at h
  rw [log_rpow (by positivity),mul_pow,← mul_assoc,div_mul_cancel₀ _ (by positivity)] at h
  exact h

lemma shutter_fits (hθ : 0 < θ) (hs : θ ≤ 1/10000000) (he : θ ≤ η/10) :
    ∀ᶠ T : ℕ in atTop, shutter T θ ≤ T ∧
      ∀ γ : Triple, ‖γ‖ ≤ (T:ℝ)^(1-η) → ∀ w ∈ box3 (shutter T θ), ‖prod γ w‖ ≤ T := by
  obtain ⟨C,hC,h⟩ := product_ceiling
  have ht := (tendsto_rpow_atTop hθ).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 1,ht.eventually (eventually_ge_atTop (2*C))]
    with T hT hA
  have hT' : 1 ≤ (T:ℝ) := by exact_mod_cast hT
  have ht' : 0 < (T:ℝ) := zero_lt_one.trans_le hT'
  change 2*C ≤ (T:ℝ)^θ at hA
  have hm := (shutter_limits hT' hθ.le).2
  have ha : C * (shutter T θ:ℝ) ≤ (T:ℝ)^(θ * 4) := by
    rw [show (4:ℝ)=↑(4:ℕ) by norm_num,rpow_mul_natCast (by positivity),pow_succ']
    apply (mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ C)).trans
    rw [← mul_assoc,mul_comm C]
    exact mul_le_mul_of_nonneg_right hA (by positivity)
  constructor
  · exact (Nat.cast_le (α:=ℝ)).mp ((le_mul_of_one_le_left (by positivity) hC).trans
      (ha.trans ((rpow_le_rpow_of_exponent_le hT' (by linarith : θ*4 ≤ 1)).trans_eq
        (rpow_one _))))
  intro γ hγ w hw
  refine (h γ w).trans ?_
  rw [mul_right_comm C]
  refine (mul_le_mul ((mul_le_mul_of_nonneg_left (box_mem.mp hw)
    (by linarith : 0 ≤ C)).trans ha) hγ (norm_nonneg _) (by positivity)).trans ?_
  rw [← rpow_add ht']
  exact (rpow_le_rpow_of_exponent_le hT' (by linarith : θ*4+(1-η) ≤ 1)).trans_eq (rpow_one _)

lemma shutter_damp (hT : 1 ≤ (T:ℝ)) (hs : θ ≤ 1/10000000) :
    ((T:ℝ)^θ)^19 ≤ exp (0.018*allowance (log T)) := by
  rw [rpow_def_of_pos (zero_lt_one.trans_le hT),← exp_nat_mul,exp_le_exp,allowance]
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_left hs (log_nonneg hT),log_nonneg hT]

lemma shutter_ratio (hA : 1 ≤ A) (hM : A^3 ≤ M) :
    sqrt (24*A/(2*M+1)) ≤ 4/A := by
  have ha := zero_lt_one.trans_le hA
  apply (sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  field_simp
  linarith only [hM,pow_nonneg ha.le 3]

lemma shutter_first (hA : 1 ≤ A) (hM : A^3 ≤ M)
    (hL : 0 < L) (ht : 1000000*L^3 ≤ A) :
    8*L * sqrt (24*A/(2*M+1)) * (pruned Ω T).card ≤ (2*(T:ℝ)+1)^6/L^2 := by
  have ha := zero_lt_one.trans_le hA
  calc
    _ ≤ 8*L * (4/A) * (2*(T:ℝ)+1)^6 := by
      gcongr
      · exact shutter_ratio hA hM
      · exact prime_card_simple Ω T
    _ ≤ _ := by
      rw [div_eq_inv_mul _ (L^2)]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      field_simp
      linarith only [ht,pow_nonneg hL.le 3]

lemma shutter_second (hA : 1 ≤ A) (hM : (M:ℝ) ≤ 2*A^3)
    (hL : 1 ≤ L) (ht : 1000000*L^3 ≤ A) (hd : A^19 ≤ exp (0.018*allowance L)) :
    (box3 M).card * ((box3 (2*T)).card:ℝ) * exp (-0.018*allowance L) ≤
      (2*(T:ℝ)+1)^6/L^2 := by
  have ha := zero_lt_one.trans_le hA
  have hl := zero_lt_one.trans_le hL
  have he : ((box3 M).card:ℝ) ≤ 15625*A^18 := by
    rw [cube_card,show 15625*A^18 = (5*A^3)^6 by ring]
    gcongr
    linarith only [hM,one_le_pow₀ (n:=3) hA]
  have hf : ((box3 (2*T)).card:ℝ) ≤ 64*(2*(T:ℝ)+1)^6 := by
    rw [show (2:ℝ)*T=↑(2*T:ℕ) by push_cast; rfl,cube_card]
    push_cast
    rw [show 64*(2*(T:ℝ)+1)^6=(2*(2*(T:ℝ)+1))^6 by ring]
    gcongr
    linarith
  rw [neg_mul,exp_neg]
  calc
    _ ≤ 15625*A^18 * (64*(2*(T:ℝ)+1)^6) * (A^19)⁻¹ := by gcongr
    _ ≤ _ := by
      field_simp
      linarith only [ht,pow_le_pow_right₀ hL (by decide : 2 ≤ 3)]

lemma lost_late (hθ : 0 < θ) (hs : θ ≤ 1/10000000) :
    ∀ᶠ T : ℕ in atTop, lost Ω T (shutter T θ) (log T) θ ≤ 2*mass T := by
  filter_upwards [shutter_time hθ,eventually_ge_atTop 1,
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)]
    with T ht hT hL
  have hT' : 1 ≤ (T:ℝ) := by exact_mod_cast hT
  have hA := one_le_rpow hT' hθ.le
  have hm := shutter_limits hT' hθ.le
  rw [lost,two_mul (mass T)]
  exact add_le_add (shutter_first Ω hA hm.1 (zero_lt_one.trans_le hL) ht)
    (shutter_second hA hm.2 hL ht (shutter_damp hT' hs))

end NineCM.Mid

end
end

section

/-!
A bound for the union of translates of a single level set, after applying
the charged sieve to a block of units.
-/

open Finset Filter Real
open scoped Classical BigOperators
noncomputable section
namespace NineCM.Mid
open NineCM.Field Supply Edge

variable {T N : ℕ} [NeZero N] {b C η θ v L S D E K : ℝ} {z γ : Triple} {U : Finset Triple}

lemma transfer_num (h : Height L v S E) (hL : L = log T)
    (hk : ((pruned Ω T).card:ℝ) ≤ K * L * mass T)
    (hw : lost Ω T (shutter T θ) L θ ≤ 2*mass T) :
    (64*exp E * start L / S)*(pruned Ω T).card + lost Ω T (shutter T θ) L θ ≤
      (64*exp E*K+2) * (start L*L/S) * mass T := by
  have hs := h.spos
  have he := h.start_pos
  have hu : 1 ≤ start L*L/S := by
    apply (one_le_div hs).mpr
    exact h.sle.trans (le_mul_of_one_le_left h.positive.le
      (by linarith only [h.start_lower,h.time]))
  have hm := mass_pos (T:=T) (by rw [← hL]; linarith only [h.large])
  refine (add_le_add (mul_le_mul_of_nonneg_left hk (by positivity)) hw).trans ?_
  calc
    _ ≤ 64*exp E * start L / S * (K * L * mass T) + 2 * (start L*L/S) * mass T := add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by norm_num) hu) hm.le)
    _ = _ := by ring

def Transfer (N : ℕ) [NeZero N] (T : ℕ) (L D E X : ℝ) (z γ : Triple)
    (U : Finset Triple) : Prop :=
  ∀ v S : ℝ, Height L v S E → Haar N L v S D z U →
  ∀ W : Finset (Freq N), (W.card:ℝ) ≤ exp (widthBound L v) →
    region (pruned Ω T) (fun ξ => ∃ χ ∈ W, v/L/2 ≤ |symbol z (Piece.shift γ U) (ξ-χ)|) ≤
      X * (start L*L/S) * mass T

theorem transfer_late (hb : 0 < b) (C : ℝ) (hθ : 0 < θ) (hs : θ ≤ 1/10000000)
    (he : θ ≤ η/10) :
    ∃ D E X : ℝ, 0 < D ∧ 0 < E ∧ 0 < X ∧ ∀ᶠ T : ℕ in atTop,
      ∀ {t : ℝ} {z γ : Triple} {q : ℕ} {U : Finset Triple}, z ≠ 0 →
      Piece t b C η θ z T q γ U → ∀ {N : ℕ} [NeZero N], 6*T < N → T.factorial ∣ N →
      Transfer Ω N T (log T) D E X z γ U := by
  obtain ⟨D,E,hD,hE,hj⟩ := tariff_late
  obtain ⟨K,hK,hk⟩ := prime_card_late Ω
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨D,E,64*exp E*K+2,hD,hE,by positivity,?_⟩
  filter_upwards [ht.eventually hj,hk,probe_late hb C (by linarith : θ < 1),
    residues_late,lip_price hs,shutter_fits hθ hs he,lost_late Ω hθ hs,eventually_gt_atTop 0]
    with T hj' hk' hprobe hq hcost hw hl hT t z γ q U hz hp N inst hN hn v S h hhaar W hW
  have ht' : 0 < (T:ℝ) := by positivity
  have hpr := hprobe hz hp
  have hL := h.positive
  have hu : U.Nonempty := card_pos.mp ((Nat.cast_pos (α:=ℝ)).mp
    (lt_of_lt_of_le (by positivity) hp.lower))
  exact (recover Ω h hD hpr (hj' S h.early hpr) hn rfl ht' hp.center (by omega) hw.1
    (hw.2 _ hp.bound) hW hu hp.small hcost hhaar (hq hn (select_grid h.sle rfl ht'))).trans
    (transfer_num Ω h rfl hk' hl)

end NineCM.Mid

end
end

section

/-!
The two auxiliary prime cutoffs for the two Haar estimates.
-/

open Finset Filter Real
open scoped Classical BigOperators
noncomputable section
namespace NineCM.Mid
open NineCM.Field Supply Edge

variable {L v a d E : ℝ}

def shelf (L v : ℝ) := start L * (v * (log v)^2)
def tower (L a d : ℝ) := d * sqrt a * L

lemma shelf_ceiling (hL : 0 < L) (ht : 10000000000000 ≤ log L)
    (hv : v ≤ L/(log L)^400) (hh : 1 ≤ log v) (hp : 0 < v) :
    shelf L v ≤ allowance L/1000 := by
  have hl : 1 ≤ log L := by linarith only [ht]
  have he := hv.trans (div_le_div_of_nonneg_left hL.le (by positivity)
    (pow_le_pow_right₀ hl (by decide : 5 ≤ 400)))
  have hu := log_le_log hp (hv.trans (div_le_self hL.le (one_le_pow₀ hl)))
  calc
    _ ≤ start L * (L/(log L)^5 * (log L)^2) := by
      unfold shelf
      have : 0 ≤ start L := by unfold start; positivity
      gcongr
    _ ≤ _ := by
      unfold start allowance
      field_simp
      linarith only [ht]

lemma shelf_height_late (E : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ v : ℝ, (log L)^3 ≤ v → v ≤ L/(log L)^400 →
      Height L v (shelf L v) E := by
  obtain ⟨R,hr⟩ := eventually_atTop.mp (log_power 1 4)
  filter_upwards [eventually_gt_atTop 0,log_power 1 1000000000,
    tendsto_log_atTop.eventually (eventually_ge_atTop 10000000000000),
    tendsto_log_atTop.eventually (tendsto_log_atTop.eventually (eventually_ge_atTop R)),
    tendsto_log_atTop.eventually (tendsto_log_atTop.eventually (eventually_ge_atTop (6+2*E))),
    tendsto_log_atTop.eventually (tendsto_log_atTop.eventually (eventually_ge_atTop (6+E)))]
    with L hL hs ht hR hE hE' v hv hu
  rw [pow_one] at hs
  have hl : 1 ≤ log L := by linarith only [ht]
  have hv' := (le_self_pow₀ hl (by decide : 3 ≠ 0)).trans hv
  have hp : 0 < v := by linarith only [hv',ht]
  have ht' := log_le_log (zero_lt_one.trans_le hl) hv'
  have hk := hr (log v) (hR.trans ht')
  rw [pow_one] at hk
  have hh : 1 ≤ log v := (le_log_iff_exp_le hp).mpr
    (exp_one_lt_three.le.trans (by linarith only [ht,hv']))
  have hh' := zero_lt_one.trans_le hh
  have hx : 0 < start L := by unfold start; positivity
  have hy : start L ≤ shelf L v :=
    le_mul_of_one_le_right hx.le (one_le_mul_of_one_le_of_one_le
      (hl.trans hv') (one_le_pow₀ hh))
  have hq : log (shelf L v/start L) = log v + 2 * log (log v) := by
    rw [shelf,mul_div_cancel_left₀ _ hx.ne',log_mul hp.ne' (by positivity),log_pow]
    push_cast
    rfl
  exact ⟨⟨by linarith only [ht],hs,hv,hu.trans (div_le_self hL.le (one_le_pow₀ hl)),hy,
      shelf_ceiling hL ht hu hh hp⟩,
    by rw [hq]; linarith only [log_nonneg hh,hE',ht'],
    by rw [hq]; linarith only [hk,hE,ht']⟩

lemma tower_value (hL : 0 < L) (hl : 100 ≤ log L)
    (hs : 3200*log (log L) ≤ log L)
    (ha : 1/(log L)^400/10 ≤ a) :
    3*log L/4 ≤ log (a*L) ∧ (log L)^3 ≤ a*L := by
  have ha' : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hh := log_le_log (by positivity) ha
  rw [log_div (by positivity) (by norm_num),log_div one_ne_zero (by positivity),log_one,
    log_pow] at hh
  push_cast at hh
  have hu : 3*log L/4 ≤ log (a*L) := by
    rw [log_mul ha'.ne' hL.ne']
    linarith only [hh,hl,hs,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]
  refine ⟨hu,(log_le_log_iff (by positivity) (by positivity)).mp ?_⟩
  rw [log_pow]
  push_cast
  linarith only [hu,hs,hl]

lemma tower_early (hd : 0 < d) (hL : 0 < L) (ht : 100 ≤ log L)
    (hs : 3200*log (log L) ≤ log L) (ha : 0 < a) (hu : a ≤ 1)
    (hv : 3*log L/4 ≤ log (a*L)) (he : 4*(6+E-log d+log 10000000) ≤ log L) :
    6 + E ≤ log (tower L a d / start L) := by
  have hx : 0 < start L := by unfold start; positivity
  have ha' : a ≤ sqrt a := le_sqrt_of_sq_le (by nlinarith only [ha,hu])
  have h : d*(a*L) ≤ tower L a d := by
    unfold tower
    rw [← mul_assoc]
    gcongr
  rw [log_div ((show 0 < d*(a*L) by positivity).trans_le h).ne' hx.ne']
  have hl := log_le_log (by positivity) h
  rw [log_mul hd.ne' (by positivity)] at hl
  rw [start,log_mul (by norm_num) (by positivity),log_pow]
  push_cast
  linarith only [ht,hs,he,hv,hl]

lemma tower_height_late (E : ℝ) (hE : 0 < E) (hd : 0 < d) (hd' : d ≤ 3/1000000) :
    ∀ᶠ L : ℝ in atTop, ∀ a : ℝ, 1/(log L)^400/10 ≤ a → a ≤ 1 →
      Height L (a*L) (tower L a d) E ∧ (log L)^2 ≤ widthBound L (a*L) := by
  filter_upwards [eventually_gt_atTop 0,log_power 1 1000000000,
    tendsto_log_atTop.eventually (eventually_ge_atTop 100),
    tendsto_log_atTop.eventually (log_power 1 3200),
    tendsto_log_atTop.eventually (eventually_ge_atTop (4*(6+E-log d+log 10000000))),
    tendsto_log_atTop.eventually (eventually_ge_atTop (2*E))]
    with L hL hspare ht hs he hE' a ha hu
  rw [pow_one] at hspare hs
  have ha' : 0 < a := lt_of_lt_of_le (by positivity) ha
  obtain ⟨hv,ht'⟩ := tower_value hL ht hs ha
  have h₁ := tower_early hd hL ht hs ha' hu hv he
  have hx : 1 ≤ start L := by unfold start; nlinarith only [ht]
  have hx' := zero_lt_one.trans_le hx
  have hy : 0 < tower L a d := by unfold tower; positivity
  have h₂ : tower L a d ≤ allowance L / 1000 := by
    apply (mul_le_mul_of_nonneg_right
      (mul_le_mul hd' (sqrt_le_one.mpr hu) (by positivity) (by norm_num)) hL.le).trans
    unfold allowance
    exact le_of_eq (by ring)
  have h₃ : start L ≤ tower L a d :=
    (one_le_div hx').mp ((log_nonneg_iff (by positivity)).mp
      (by linarith only [h₁,hE]))
  have h₄ := log_le_log (div_pos hy hx') ((div_le_self hy.le hx).trans
    (h₂.trans (by unfold allowance; linarith only [hL] : allowance L/1000 ≤ L)))
  refine ⟨⟨⟨ht,hspare,ht',mul_le_of_le_one_left hL.le hu,h₃,h₂⟩,h₁,
    by linarith only [h₄,hv,hE']⟩,?_⟩
  unfold widthBound
  nlinarith only [mul_le_mul_of_nonneg_left hv (by linarith only [ht] : 0 ≤ log L),
    sq_nonneg (log L)]

end NineCM.Mid

end
end
