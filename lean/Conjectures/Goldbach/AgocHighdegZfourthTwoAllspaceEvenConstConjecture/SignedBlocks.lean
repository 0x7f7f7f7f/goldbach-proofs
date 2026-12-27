import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.ShutterCost
import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.SignedPieces
import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.LowPowers

-- SPDX-License-Identifier: Apache-2.0
/- Adapted for a quartic field of signature (2,1) from SignedBlocks and Decomposition in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

/-!
Bounds for the sliding-window error. The choice of window radius is cubic
in the size of the unshifted patch.
-/

open Finset Real Filter
open scoped Classical BigOperators
noncomputable section
namespace Qrt2.Mid
open Qrt2.Field Supply Edge

variable {L A η θ : ℝ} {T M : ℕ}

lemma product_ceiling : ∃ C : ℝ, 1 ≤ C ∧ ∀ x y : Triple, ‖prod x y‖ ≤ C * ‖x‖ * ‖y‖ := by
  obtain ⟨C,hC,hu,hl,_⟩ := coordinates_bound
  have hc : 0 ≤ C := zero_le_one.trans hC
  refine ⟨C^3,one_le_pow₀ hC,fun x y => ?_⟩
  apply (hl _).trans
  rw [ofTriple_mul,CMGold.emb_mul]
  refine (mul_le_mul_of_nonneg_left (norm_mul_le _ _) hc).trans ?_
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul (hu x) (hu y) (norm_nonneg _) (by positivity)) hc).trans_eq (by ring)

lemma prime_card_simple (T : ℕ) : ((primeBox T).card:ℝ) ≤ (2*(T:ℝ)+1)^4 :=
  (Nat.cast_le.mpr (card_le_card (prime_sub T))).trans_eq (cube_card T)

lemma prime_card_late :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℕ in atTop,
      ((primeBox T).card:ℝ) ≤ K * log T * mass T := by

  refine ⟨primeCap,primeCap_pos,?_⟩
  filter_upwards [prime_upper,eventually_gt_atTop 1] with T hh ht
  have hl : 0 < log T := log_pos (by exact_mod_cast ht)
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
    ∀ᶠ T : ℕ in atTop, 10000*(log T)^3 ≤ (T:ℝ)^θ := by
  have ht := (tendsto_rpow_atTop hθ).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually (log_power 3 (10000/θ^3)),eventually_gt_atTop 0] with T h hT
  change 10000/θ^3 * log ((T:ℝ)^θ)^3 ≤ _ at h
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
    ((T:ℝ)^θ)^13 ≤ exp (0.018*allowance (log T)) := by
  rw [rpow_def_of_pos (zero_lt_one.trans_le hT),← exp_nat_mul,exp_le_exp,allowance]
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_left hs (log_nonneg hT),log_nonneg hT]

lemma shutter_ratio (hA : 1 ≤ A) (hM : A^3 ≤ M) :
    sqrt (16*A/(2*M+1)) ≤ 4/A := by
  have ha := zero_lt_one.trans_le hA
  apply (sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  field_simp
  linarith only [hM,pow_nonneg ha.le 3]

lemma shutter_first (hA : 1 ≤ A) (hM : A^3 ≤ M)
    (hL : 0 < L) (ht : 10000*L^3 ≤ A) :
    8*L * sqrt (16*A/(2*M+1)) * (primeBox T).card ≤ (2*(T:ℝ)+1)^4/L^2 := by
  have ha := zero_lt_one.trans_le hA
  calc
    _ ≤ 8*L * (4/A) * (2*(T:ℝ)+1)^4 := by
      gcongr
      · exact shutter_ratio hA hM
      · exact prime_card_simple T
    _ ≤ _ := by
      rw [div_eq_inv_mul _ (L^2)]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      field_simp
      linarith only [ht,pow_nonneg hL.le 3]

lemma shutter_second (hA : 1 ≤ A) (hM : (M:ℝ) ≤ 2*A^3)
    (hL : 1 ≤ L) (ht : 10000*L^3 ≤ A) (hd : A^13 ≤ exp (0.018*allowance L)) :
    (box3 M).card * ((box3 (2*T)).card:ℝ) * exp (-0.018*allowance L) ≤
      (2*(T:ℝ)+1)^4/L^2 := by
  have ha := zero_lt_one.trans_le hA
  have hl := zero_lt_one.trans_le hL
  have he : ((box3 M).card:ℝ) ≤ 625*A^12 := by
    rw [cube_card,show 625*A^12 = (5*A^3)^4 by ring]
    gcongr
    linarith only [hM,one_le_pow₀ (n:=3) hA]
  have hf : ((box3 (2*T)).card:ℝ) ≤ 16*(2*(T:ℝ)+1)^4 := by
    rw [show (2:ℝ)*T=↑(2*T:ℕ) by push_cast; rfl,cube_card]
    push_cast
    rw [show 16*(2*(T:ℝ)+1)^4=(2*(2*(T:ℝ)+1))^4 by ring]
    gcongr
    linarith
  rw [neg_mul,exp_neg]
  calc
    _ ≤ 625*A^12 * (16*(2*(T:ℝ)+1)^4) * (A^13)⁻¹ := by gcongr
    _ ≤ _ := by
      field_simp
      linarith only [ht,pow_le_pow_right₀ hL (by decide : 2 ≤ 3)]

lemma lost_late (hθ : 0 < θ) (hs : θ ≤ 1/10000000) :
    ∀ᶠ T : ℕ in atTop, lost T (shutter T θ) (log T) θ ≤ 2*mass T := by
  filter_upwards [shutter_time hθ,eventually_ge_atTop 1,
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)]
    with T ht hT hL
  have hT' : 1 ≤ (T:ℝ) := by exact_mod_cast hT
  have hA := one_le_rpow hT' hθ.le
  have hm := shutter_limits hT' hθ.le
  rw [lost,two_mul (mass T)]
  exact add_le_add (shutter_first hA hm.1 (zero_lt_one.trans_le hL) ht)
    (shutter_second hA hm.2 hL ht (shutter_damp hT' hs))

end Qrt2.Mid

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
namespace Qrt2.Mid
open Qrt2.Field Supply Edge

variable {T N : ℕ} [NeZero N] {b C η θ v L S D E K : ℝ} {z γ : Triple} {U : Finset Triple}

lemma transfer_num (h : Height L v S E) (hL : L = log T)
    (hk : ((primeBox T).card:ℝ) ≤ K * L * mass T)
    (hw : lost T (shutter T θ) L θ ≤ 2*mass T) :
    (64*exp E * start L / S)*(primeBox T).card + lost T (shutter T θ) L θ ≤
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
    region (primeBox T) (fun ξ => ∃ χ ∈ W, v/L/2 ≤ |symbol z (Piece.shift γ U) (ξ-χ)|) ≤
      X * (start L*L/S) * mass T

theorem transfer_late (hb : 0 < b) (C : ℝ) (hθ : 0 < θ) (hs : θ ≤ 1/10000000)
    (he : θ ≤ η/10) :
    ∃ D E X : ℝ, 0 < D ∧ 0 < E ∧ 0 < X ∧ ∀ᶠ T : ℕ in atTop,
      ∀ {t : ℝ} {z γ : Triple} {q : ℕ} {U : Finset Triple}, z ≠ 0 →
      Piece t b C η θ z T q γ U → ∀ {N : ℕ} [NeZero N], 6*T < N → T.factorial ∣ N →
      Transfer N T (log T) D E X z γ U := by
  obtain ⟨D,E,hD,hE,hj⟩ := tariff_late
  obtain ⟨K,hK,hk⟩ := prime_card_late
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨D,E,64*exp E*K+2,hD,hE,by positivity,?_⟩
  filter_upwards [ht.eventually hj,hk,probe_late hb C (by linarith : θ < 1),
    residues_late,lip_price hs,shutter_fits hθ hs he,lost_late hθ hs,eventually_gt_atTop 0]
    with T hj' hk' hprobe hq hcost hw hl hT t z γ q U hz hp N inst hN hn v S h hhaar W hW
  have ht' : 0 < (T:ℝ) := by positivity
  have hpr := hprobe hz hp
  have hL := h.positive
  have hu : U.Nonempty := card_pos.mp ((Nat.cast_pos (α:=ℝ)).mp
    (lt_of_lt_of_le (by positivity) hp.lower))
  exact (recover h hD hpr (hj' S h.early hpr) hn rfl ht' hp.center (by omega) hw.1
    (hw.2 _ hp.bound) hW hu hp.small hcost hhaar (hq hn (select_grid h.sle rfl ht'))).trans
    (transfer_num h rfl hk' hl)

end Qrt2.Mid

end
end

section

/-!
The two auxiliary prime cutoffs for the two Haar estimates.
-/

open Finset Filter Real
open scoped Classical BigOperators
noncomputable section
namespace Qrt2.Mid
open Qrt2.Field Supply Edge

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

end Qrt2.Mid

end
end

section

/-!
Weighted level-set bounds in the moderate and large ranges.
-/

open Finset Filter Real
open Seven.Aux (fourthRoot)
open scoped Classical BigOperators
noncomputable section
namespace Qrt2.Mid
open Qrt2.Field Supply Edge

variable {T N : ℕ} [NeZero N] {b C η θ v L a D E X d e : ℝ} {z γ : Triple}
  {P U : Finset Triple}

lemma tail_le_zero (ha : 0 ≤ a) :
    tail N P U z a ≤
      region P (fun ξ : Freq N => ∃ χ ∈ ({0} : Finset (Freq N)), a/2 ≤ |symbol z U (ξ-χ)|) := by
  unfold tail region
  refine expect_le_expect fun ξ _ => ?_
  simp only [mem_singleton,exists_eq_left,sub_zero]
  split_ifs with h₁ h₂ <;> first | exact le_rfl | positivity | linarith

lemma shelf_bound (h : Transfer N T L D E X z γ U) (hh : Height L v (shelf L v) E)
    (hh' : Seven.chance (fun ξ : Freq N => 1/16*v/L ≤ |symbol z U ξ|) ≤
      exp (-((2*D+60)*10000000) * (log L)^2 * v * (log v)^2)) :
    v/L * tail N (primeBox T) (Piece.shift γ U) z (v/L) ≤ X * mass T/(log v)^2 := by
  have hL := hh.positive
  have hv := hh.vpos
  have ht := hh.log_one
  have he := hh.vlog
  have hs := hh.start_pos
  have hhaar : Haar N L v (shelf L v) D z U := by
    unfold Haar
    rw [show v/(16*L) = 1/16*v/L by ring]
    exact hh'.trans_eq (by unfold shelf start; congr 1; ring)
  have hW : (({0}:Finset (Freq N)).card:ℝ) ≤ exp (widthBound L v) := by
    rw [card_singleton,Nat.cast_one]
    exact one_le_exp (by unfold widthBound; positivity)
  refine (mul_le_mul_of_nonneg_left
    ((tail_le_zero (by positivity)).trans (h v _ hh hhaar _ hW)) (by positivity)).trans_eq ?_
  unfold shelf
  field_simp

lemma tower_bound (h : Transfer N T L D E X z γ U)
    (hh : Height L (a*L) (tower L a e) E) (hw : (log L)^2 ≤ widthBound L (a*L))
    (he : 0 < e) (ha : 0 < a) (hd : (2*D+60)*e ≤ d)
    (hh' : Seven.chance (fun ξ : Freq N => 1/16*a ≤ |symbol z U ξ|) ≤ exp (-d*sqrt a*L)) :
    WaveWide N (primeBox T) (Piece.shift γ U) z a ((log L)^2)
      (X*10000000/e*(log L)^2/sqrt a*mass T) := by
  have hL := hh.positive
  have hhaar : Haar N L (a*L) (tower L a e) D z U := by
    unfold Haar
    rw [show a*L/(16*L) = 1/16*a by field_simp]
    apply hh'.trans
    apply exp_le_exp.mpr
    rw [tower,neg_mul,neg_mul,neg_mul,neg_le_neg_iff,← mul_assoc,← mul_assoc]
    gcongr
  intro W hW
  have hi := h _ _ hh hhaar W (hW.trans (exp_le_exp.mpr hw))
  rw [mul_div_cancel_right₀ _ hL.ne'] at hi
  refine hi.trans_eq ?_
  unfold start tower
  field_simp

def Shelves (N : ℕ) [NeZero N] (T : ℕ) (z : Triple) (Y : Finset Triple) (X : ℝ) :=
  ∀ v : ℝ, (log (log T))^3 ≤ v → v ≤ log T/(log (log T))^400 →
    v/log T * tail N (primeBox T) Y z (v/log T) ≤ X * mass T / (log v)^2

def Towers (N : ℕ) [NeZero N] (T : ℕ) (z : Triple) (Y : Finset Triple) (X : ℝ) :=
  ∀ a : ℝ, 1/(log (log T))^400/10 ≤ a → a ≤ 1 →
    a * tail N (primeBox T) Y z a ≤ X * mass T * fourthRoot a


theorem levels_late (hb : 0 < b) (hc : 0 < C) (hθ : 0 < θ) (hs : θ ≤ 1/10000000)
    (he : θ ≤ η/10) (hz : z ≠ 0) :
    ∃ X Y : ℝ, 0 < X ∧ 0 < Y ∧ ∀ᶠ T : ℕ in atTop,
      ∀ {t : ℝ} {q : ℕ} {γ : Triple} {U : Finset Triple}, Piece t b C η θ z T q γ U →
      ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], T.factorial ∣ N →
      Shelves N T z (Piece.shift γ U) X ∧ Towers N T z (Piece.shift γ U) Y := by
  obtain ⟨D,E,X,hD,hE,hX,h⟩ := transfer_late hb C hθ hs he
  obtain ⟨d,hd,hhaar⟩ := BandHaar.haar_tails b (1/16) ((2*D+60)*10000000)
    hb (by norm_num) (by positivity)
  let e := min (3/1000000) (d/(2*D+60))
  have he' : 0 < e := by unfold e; positivity
  have hd' : (2*D+60)*e ≤ d :=
    (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
  obtain ⟨Y,hY,hy⟩ := pre_piece_late hb hc (by linarith : 0 < η) hz
    (by positivity : 0 < X*10000000/e)
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨X,Y,hX,hY,?_⟩
  filter_upwards [h,hy,ht.eventually hhaar,ht.eventually (shelf_height_late E),
    ht.eventually (tower_height_late E hE he' (min_le_left _ _)),
    (tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1)]
    with T hT hy' hhaar' hh hw hL t q γ U hp
  filter_upwards [eventually_gt_atTop (6*T),hhaar' hp.window hp.scale hp.q_le hp.lower hz]
    with N hN hr inst hn
  change 1 ≤ log (log T) at hL
  have htr := hT hz hp hN hn
  obtain ⟨hm,hw'⟩ := hr
  refine ⟨fun v hv h₁ => shelf_bound htr (hh v hv h₁) (hm v hv h₁),?_⟩
  intro a ha h₁
  obtain ⟨hh',h₀⟩ := hw a ha h₁
  exact hy' hp hN hn a ha h₁ (tower_bound htr hh' h₀ he'
    (lt_of_lt_of_le (by positivity) ha) hd' (hw' a ha h₁))

end Qrt2.Mid

end
end

section

/-!
Summation of weighted tails. The lower sum telescopes against 1/log v.
The upper sum uses the fourth-root summation inequality of Seven.
-/

open Finset Filter Real
open Seven.Aux (fourthRoot bridge_sequence)
open scoped Classical BigOperators
noncomputable section
namespace Qrt2.Mid
open Qrt2.Field Supply Edge

variable {N T : ℕ} [NeZero N] {P U : Finset Triple} {z : Triple}
  {u v a d p B r X Y : ℝ}

lemma tail_nonneg : 0 ≤ tail N P U z a :=
  expect_nonneg fun _ _ => by split <;> positivity

lemma slice_zero (h : r ≤ a) : slice N P U z a r = 0 := by
  have hh (x : ℝ) : ¬ (a ≤ x ∧ x < r) := fun hx => (not_lt.mpr (h.trans hx.1)) hx.2
  simp [slice,hh]

lemma slice_split :
    slice N P U z a r ≤ slice N P U z a d + slice N P U z d r := by
  unfold slice
  rw [← expect_add_distrib]
  refine expect_le_expect fun ξ _ => ?_
  split_ifs with h h₁ h₂
  all_goals try first | exact le_add_of_nonneg_left (by positivity)
                      | exact le_add_of_nonneg_right (by positivity)
                      | positivity
  rename_i h₂
  exact False.elim ((lt_or_ge |symbol z U ξ| d).elim (fun h' => h₁ ⟨h.1,h'⟩)
    fun h' => h₂ ⟨h',h.2⟩)

lemma slice_step (hu : 0 ≤ u) (hv : v ≤ 2*u) :
    slice N P U z u r ≤ slice N P U z v r + 2*(u*tail N P U z u) := by
  unfold slice tail region
  rw [← mul_assoc,mul_expect,← expect_add_distrib]
  refine expect_le_expect fun ξ _ => ?_
  split_ifs with h h₁ h₂
  all_goals try first | exact le_add_of_nonneg_right (by positivity)
                      | positivity
  swap
  · rename_i h₂
    exact False.elim (h₂ h.1)
  rw [zero_add]
  exact mul_le_mul_of_nonneg_right
    ((lt_of_not_ge fun hx => h₁ ⟨hx,h.2⟩).le.trans hv) (sq_nonneg _)

lemma log_gain (hd : 0 < d) (hl : 1 ≤ log d) (hB : 0 ≤ B) :
    8*B/log (2*d) + 2*B/(log d)^2 ≤ 8*B/log d := by
  have h₁ : (1:ℝ)/2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
    rw [log_inv] at h
    linarith only [h]
  have h₂ : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have he : log 2 + log d ≤ 4 * (log 2 * log d) := by
    nlinarith only [h₁,h₂,hl]
  have h₃ : 0 < log 2 := by linarith only [h₁]
  rw [log_mul (by norm_num) hd.ne']
  field_simp
  linarith only [mul_le_mul_of_nonneg_left he hB]

lemma shelf_sequence (f : ℝ → ℝ) (hd : 0 < d) (hl : 1 ≤ log d) (hB : 0 ≤ B)
    (hm : ∀ u, d ≤ u → u ≤ p → f u ≤ f (2*u) + 2*B/(log u)^2)
    (he : ∀ u, p ≤ u → f u ≤ 0) (n : ℕ) (hn : p ≤ d*2^n) :
    f d ≤ 8*B/log d := by
  induction n generalizing d with
  | zero =>
    rw [pow_zero,mul_one] at hn
    exact (he d hn).trans (by positivity)
  | succ n ih =>
    rcases le_total p d with h|h
    · exact (he d h).trans (by positivity)
    have hu : d ≤ 2*d := by linarith only [hd]
    have hi := ih (d:=2*d) (by positivity) (hl.trans (log_le_log hd hu))
      (fun u hu' => hm u (hu.trans hu')) (hn.trans_eq (by rw [pow_succ]; ring))
    exact (hm d le_rfl h).trans ((add_le_add hi le_rfl).trans (log_gain hd hl hB))

lemma reach_bound (hd : 0 < d) (p : ℝ) : ∃ n : ℕ, p ≤ d*2^n := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (p/d) (by norm_num : (1:ℝ)<2)
  exact ⟨n,((div_lt_iff₀' hd).mp hn).le⟩

lemma shelf_slice (h : Shelves N T z U X) (hX : 0 < X) (hL : 1 ≤ log T)
    (ht : 3 ≤ log (log T)) :
    slice N (primeBox T) U z ((log (log T))^3/log T) (1/(log (log T))^400) ≤
      8 * (X * mass T) / log ((log (log T))^3) := by
  let t := log (log T)
  let p := log T / t^400
  have hl := zero_lt_one.trans_le hL
  have hm := mass_pos hL
  have ht' : 1 ≤ t := by unfold t; linarith only [ht]
  have hd : 0 < t^3 := by positivity
  have hh : 1 ≤ log (t^3) := (le_log_iff_exp_le hd).mpr
    (exp_one_lt_three.le.trans (ht.trans (le_self_pow₀ ht' (by decide))))
  obtain ⟨n,hc⟩ := reach_bound hd p
  refine shelf_sequence (fun u => slice N (primeBox T) U z (u/log T) (1/t^400))
    hd hh (by positivity) ?_ ?_ n hc
  · intro u hu hp
    have hu' := hd.trans_le hu
    have he := slice_step (N:=N) (P:=primeBox T) (U:=U) (z:=z) (r:=1/t^400)
      (div_pos hu' hl).le (v:=2*u/log T) (le_of_eq (by ring))
    refine he.trans (add_le_add le_rfl ?_)
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h u hu hp) (by norm_num)
  intro u hu
  apply le_of_eq
  apply slice_zero
  exact (le_div_iff₀ hl).mpr ((le_of_eq (by unfold p; ring : 1/t^400*log T = p)).trans hu)

lemma tower_slice (h : Towers N T z U Y) (hY : 0 < Y) (hL : 1 ≤ log T)
    (hd' : 0 < d) (hp : 1/(log (log T))^400/10 ≤ d) (hd : d ≤ r) (hr : r ≤ 1) :
    slice N (primeBox T) U z d r ≤
      8640 * (Y * mass T) * fourthRoot r := by
  have hb : 0 ≤ Y * mass T := mul_nonneg hY.le (mass_pos hL).le
  obtain ⟨n,hc⟩ := reach_bound hd' r
  refine (bridge_sequence (fun u => slice N (primeBox T) U z u r) hd'.le hb
    ?_ hd n hc).trans ?_
  · intro u v hu huv hv hv'
    refine (slice_step (hd'.le.trans hu) hv').trans (add_le_add le_rfl ?_)
    have hh := h u (hp.trans hu)
      ((huv.trans hv).trans hr)
    exact (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hb (sqrt_nonneg _)))
  rw [slice_zero le_rfl]
  linarith only [mul_nonneg hb (show 0 ≤ fourthRoot d from sqrt_nonneg _)]

lemma tower_tail (h : Towers N T z U Y) (ht : 1 ≤ log (log T))
    (hr : 0 < r) (hd : 1/(log (log T))^400 ≤ r) (hr' : r ≤ 1) :
    tail N (primeBox T) U z r ≤ (Y * fourthRoot r / r) * mass T := by
  apply (mul_le_mul_iff_right₀ hr).mp
  exact (h r ((div_le_self (by positivity) (by norm_num : (1:ℝ) ≤ 10)).trans hd)
    hr').trans_eq (by field_simp)

end Qrt2.Mid

end
end

section

/-!
The middle part of the spectral sum and the bare tail above its upper endpoint.
-/

open Finset Filter Real
open Seven.Aux (fourthRoot fourthRoot_mono)
open scoped Classical BigOperators
noncomputable section
namespace Qrt2.Mid
open Qrt2.Field Supply Edge

variable {N T : ℕ} [NeZero N] {U : Finset Triple} {z : Triple}
  {b C η θ r X Y ε : ℝ}

lemma small_end (hY : 0 < Y) (hε : 0 < ε) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1/2 ∧
      ∀ r : ℝ, r ≤ r₀ → 8640 * Y * fourthRoot r ≤ ε/2 := by
  let u := ε/2/(8640*Y)
  have hu : 0 < u := by unfold u; positivity
  refine ⟨min (1/2) (u^4),by positivity,min_le_left _ _,?_⟩
  intro r hr
  have he : fourthRoot (u^4) = u := by
    rw [fourthRoot,show 4=2*2 by rfl,pow_mul,sqrt_sq (by positivity),sqrt_sq hu.le]
  exact (le_div_iff₀' (by positivity)).mp
    ((fourthRoot_mono (hr.trans (min_le_right _ _))).trans_eq he)

lemma end_late (X : ℝ) (hε : 0 < ε) (hr : 0 < r) :
    ∀ᶠ T : ℕ in atTop, 1 ≤ log T ∧ 3 ≤ log (log T) ∧
      1/(log (log T))^400 ≤ r ∧ 8*X / log ((log (log T))^3) ≤ ε/2 := by
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht := tendsto_log_atTop.comp hl
  have hx := tendsto_log_atTop.comp ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp ht)
  filter_upwards [hl.eventually (eventually_ge_atTop 1),ht.eventually (eventually_ge_atTop 3),
    ht.eventually (eventually_ge_atTop (1/r)),hx.eventually (eventually_ge_atTop (8*X/(ε/2))),
    hx.eventually (eventually_gt_atTop 0)] with T hL hT hv hu hp
  change 3 ≤ log (log T) at hT
  change 1/r ≤ log (log T) at hv
  change 0 < log ((log (log T))^3) at hp
  refine ⟨hL,hT,?_,(div_le_iff₀ hp).mpr ((div_le_iff₀' (by positivity)).mp hu)⟩
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact (div_le_iff₀ hr).mp (hv.trans (le_self_pow₀ (by linarith only [hT]) (by decide)))

lemma middle_slice (hX : 0 < X) (hY : 0 < Y) (hL : 1 ≤ log T)
    (ht : 3 ≤ log (log T)) (hd : 1/(log (log T))^400 ≤ r) (hr : r ≤ 1)
    (hx : 8*X / log ((log (log T))^3) ≤ ε/2) (hy : 8640 * Y * fourthRoot r ≤ ε/2)
    (h : Shelves N T z U X) (g : Towers N T z U Y) :
    slice N (primeBox T) U z ((log (log T))^3/log T) r ≤ ε * mass T := by
  have hm := mass_pos hL
  have he := tower_slice (d:=1/(log (log T))^400) g hY hL (by positivity)
    (div_le_self (by positivity) (by norm_num : (1:ℝ) ≤ 10)) hd hr
  refine (slice_split.trans (add_le_add (shelf_slice h hX hL ht) he)).trans ?_
  calc
    _ = (8*X/log ((log (log T))^3) + 8640*Y*fourthRoot r) * mass T := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hx,hy]) hm.le

theorem middle (hb : 0 < b) (hc : 0 < C) (hθ : 0 < θ) (hs : θ ≤ 1/10000000)
    (he : θ ≤ η/10) (hz : z ≠ 0) : Estimate b C η θ z := by
  obtain ⟨X,Y,hX,hY,h⟩ := levels_late hb hc hθ hs he hz
  intro ε hε
  obtain ⟨r₀,hr₀,hr₁,hr₂⟩ := small_end hY hε
  refine ⟨r₀,hr₀,hr₁,?_⟩
  intro r hr hr'
  have hr₃ : r ≤ 1 := by linarith only [hr',hr₁]
  refine ⟨Y * fourthRoot r / r,by unfold fourthRoot; positivity,?_⟩
  filter_upwards [h,end_late X hε hr] with T hT hs t q γ U hp
  obtain ⟨hL,ht,hd,hx⟩ := hs
  filter_upwards [hT hp] with N hn inst hN
  obtain ⟨ha,hw⟩ := hn hN
  exact ⟨middle_slice hX hY hL ht hd hr₃ hx (hr₂ r hr') ha hw,
    tower_tail hw (by linarith only [ht]) hr hd hr₃⟩

end Qrt2.Mid

end
end
section

/-!
Signed low-frequency input, in the scale of one prime.
-/

open Finset Filter Real
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Qrt2.Blend

open Supply Edge

def LowResult (t b C η θ : ℝ) (z : Triple) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℕ in atTop, ∀ {q : ℕ} {γ : Triple} {U : Finset Triple},
    Piece t b C η θ z T q γ U →
    ∀ (N : ℕ) [NeZero N], 6*T < N → T.factorial ∣ N →
    |𝔼 ξ : Freq N,
      Small.clip ((log (log T))^3) (log T * symbol z (Piece.shift γ U) ξ) *
        ‖wave (primeBox T) ξ‖^2| ≤ ε * (volume T / log T)

end Qrt2.Blend

end
end
section

/-!
Pointwise combination of signed low values, middle slices and exceptional tails.
-/

open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Qrt2.Blend

open Balance

def trim (L C x : ℝ) : ℝ := Small.clip C (L*x) / L

def middle (s r x : ℝ) : ℝ := if s ≤ |x| ∧ |x| < r then |x| else 0

def tail (r x : ℝ) : ℝ := if r ≤ |x| then 1 else 0

variable {ι Ω : Type*} {C L r δ x : ℝ}

lemma middle_nonneg (s r x : ℝ) : 0 ≤ middle s r x := by
  unfold middle
  split <;> positivity

lemma tail_nonneg (r x : ℝ) : 0 ≤ tail r x := by
  unfold tail
  split <;> norm_num

lemma trim_le (hL : 0 < L) (hC : 0 ≤ C) (x : ℝ) : trim L C x ≤ C/L :=
  div_le_div_of_nonneg_right
    ((le_abs_self _).trans (Small.clip_radius hC _)) hL.le

lemma trim_gap (hL : 0 < L) (hC : 0 ≤ C) (hx : |x| < r) :
    trim L C x - middle (C/L) r x ≤ x := by
  unfold trim middle
  split
  · have hn := (le_abs_self _).trans (Small.clip_diff hC (L*x))
    rw [abs_mul,abs_of_pos hL] at hn
    apply sub_le_iff_le_add.mpr
    rw [div_le_iff₀ hL]
    linarith
  · rename_i hn
    have ht : |L*x| ≤ C := by
      rw [abs_mul,abs_of_pos hL,mul_comm]
      exact (le_div_iff₀ hL).mp (le_of_not_ge fun he => hn ⟨he,hx⟩)
    rw [Small.clip_mem ht,sub_zero,mul_div_cancel_left₀ _ hL.ne']

lemma bound_average {I : Finset ι} {w f : ι → ℝ} {a : ℝ}
    (hw : ∀ i ∈ I, 0 ≤ w i) (ha : ∑ i ∈ I, w i = 1)
    (hf : ∀ i ∈ I, f i ≤ a) : (∑ i ∈ I, w i * f i) ≤ a := by
  refine (sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hf i hi) (hw i hi))).trans_eq ?_
  rw [← sum_mul,ha,one_mul]

theorem point {I : Finset ι} {w f : ι → ℝ} {g m : ℝ}
    (hw : ∀ i ∈ I, 0 ≤ w i) (ha : ∑ i ∈ I, w i = 1)
    (hm : m = ∑ i ∈ I, w i * f i) (hg : (g = 0 ∧ |m| ≤ δ) ∨ g = 1)
    (hL : 0 < L) (hC : 0 ≤ C) (hd : 0 ≤ δ) (r : ℝ) :
    (∑ i ∈ I, w i * (trim L C (f i) - middle (C/L) r (f i))) -
      (C/L)*g - (δ+C/L)*(∑ i ∈ I, tail r (f i)) ≤ (1-g)*m := by
  have ht : (∑ i ∈ I, w i * (trim L C (f i) - middle (C/L) r (f i))) ≤ C/L :=
    bound_average hw ha fun i _ => (sub_le_self _ (middle_nonneg _ _ _)).trans (trim_le hL hC _)
  have hp : 0 ≤ δ+C/L := by positivity
  have hq : 0 ≤ ∑ i ∈ I, tail r (f i) := sum_nonneg fun _ _ => tail_nonneg _ _
  have hh := mul_nonneg hp hq
  rcases hg with ⟨rfl,hδ⟩|rfl
  · rw [mul_zero,sub_zero,sub_zero,one_mul]
    by_cases he : ∀ i ∈ I, |f i| < r
    · refine (sub_le_self _ hh).trans ?_
      rw [hm]
      exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (trim_gap hL hC (he i hi)) (hw i hi)
    · push Not at he
      obtain ⟨i,hi,hy⟩ := he
      have ge : 1 ≤ ∑ j ∈ I, tail r (f j) := by
        have e := single_le_sum (f:=fun j => tail r (f j)) (fun _ _ => tail_nonneg _ _) hi
        simpa only [tail,ite_eq_left hy] using e
      linarith only [ht,(abs_le.mp hδ).1,mul_le_mul_of_nonneg_left ge hp]
  · rw [mul_one,sub_self,zero_mul]
    linarith only [ht,hh]

end Qrt2.Blend

end
end

section

/-!
Combine integrals with the actual block weights. No equality between the sizes of different blocks is required.
-/

open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Qrt2.Blend

open Balance

variable {ι Ω : Type*} [Fintype Ω]

lemma charge_add (a b : Ω → ℝ) (F : Ω → ℂ) :
    charge (fun ξ => a ξ - b ξ) F = charge a F - charge b F := by
  simp only [charge,sub_mul,expect_sub_distrib]

lemma charge_factor (s : ℝ) (a : Ω → ℝ) (F : Ω → ℂ) :
    charge (fun ξ => s * a ξ) F = s * charge a F := by
  simp only [charge,mul_assoc,mul_expect]

lemma charge_sum (I : Finset ι) (a : ι → Ω → ℝ) (F : Ω → ℂ) :
    charge (fun ξ => ∑ i ∈ I, a i ξ) F = ∑ i ∈ I, charge (a i) F := by
  simp only [charge,sum_mul,expect_sum_comm]

lemma combine {I : Finset ι} {w : ι → ℝ} {f : ι → Ω → ℝ}
    {m g : Ω → ℝ} {L C r δ : ℝ} (F : Ω → ℂ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (ha : ∑ i ∈ I, w i = 1)
    (hm : ∀ ξ, m ξ = ∑ i ∈ I, w i * f i ξ)
    (hg : ∀ ξ, (g ξ = 0 ∧ |m ξ| ≤ δ) ∨ g ξ = 1)
    (hL : 0 < L) (hC : 0 ≤ C) (hd : 0 ≤ δ) :
    (∑ i ∈ I, w i * (charge (fun ξ => trim L C (f i ξ)) F -
      charge (fun ξ => middle (C/L) r (f i ξ)) F)) -
      (C/L)*charge g F - (δ+C/L)*(∑ i ∈ I, charge (fun ξ => tail r (f i ξ)) F) ≤
        charge ((1-g)*m) F := by
  let a i ξ := trim L C (f i ξ) - middle (C/L) r (f i ξ)
  let b i ξ := tail r (f i ξ)
  have h : charge (fun ξ => (∑ i ∈ I, w i*a i ξ) - C/L*g ξ -
      (δ+C/L)*(∑ i ∈ I, b i ξ)) F ≤ charge ((1-g)*m) F :=
    expect_le_expect fun ξ _ => mul_le_mul_of_nonneg_right
      (point (f:=fun i => f i ξ) hw ha (hm ξ) (hg ξ) hL hC hd r) (sq_nonneg _)
  rw [charge_add,charge_add,charge_factor,charge_factor,charge_sum I
    (fun i ξ => w i*a i ξ),charge_sum I b] at h
  simp only [a,b,charge_factor,charge_add] at h
  exact h

theorem integral {I : Finset ι} {w : ι → ℝ} {f : ι → Ω → ℝ}
    {m g : Ω → ℝ} {L C r δ H D K Y e d : ℝ} (F : Ω → ℂ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (ha : ∑ i ∈ I, w i = 1)
    (hm : ∀ ξ, m ξ = ∑ i ∈ I, w i * f i ξ)
    (hg : ∀ ξ, (g ξ = 0 ∧ |m ξ| ≤ δ) ∨ g ξ = 1)
    (hL : 0 < L) (hC : 0 ≤ C) (hd : 0 ≤ δ) (hH : 0 ≤ H) (hK : 0 ≤ K) (hI : (I.card:ℝ) ≤ D)
    (hcap : charge g F ≤ Y*H)
    (hl : ∀ i ∈ I, -d*H ≤ charge (fun ξ => trim L C (f i ξ)) F)
    (hb : ∀ i ∈ I, charge (fun ξ => middle (C/L) r (f i ξ)) F ≤ d*H ∧
        charge (fun ξ => tail r (f i ξ)) F ≤ K*H)
    (hpay : 2*d + C/L*Y + (δ+C/L)*(D*K) ≤ e) :
    -e*H ≤ charge ((1-g)*m) F := by
  refine le_trans ?_ (combine (r:=r) F hw ha hm hg hL hC hd)
  have hs : -(2*d)*H ≤ ∑ i ∈ I, w i * (charge (fun ξ => trim L C (f i ξ)) F -
      charge (fun ξ => middle (C/L) r (f i ξ)) F) := by
    have hi : -(2*d)*H = ∑ i ∈ I, w i * (-(2*d)*H) := by rw [← sum_mul,ha,one_mul]
    rw [hi]
    exact sum_le_sum fun i h => mul_le_mul_of_nonneg_left
      (by linarith only [hl i h,(hb i h).1]) (hw i h)
  have hu : ∑ i ∈ I, charge (fun ξ => tail r (f i ξ)) F ≤ D*(K*H) := by
    refine (sum_le_sum (fun i h => (hb i h).2)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hI (mul_nonneg hK hH)
  linarith only [hs,mul_le_mul_of_nonneg_right hpay hH,
    mul_le_mul_of_nonneg_left hcap (div_nonneg hC hL.le),
    mul_le_mul_of_nonneg_left hu (show 0 ≤ δ+C/L by positivity)]

end Qrt2.Blend

end
end

section

/-!
Put the signed and absolute estimates in the same normalization.
-/

open Finset Filter Real
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Qrt2.Blend

open Supply Edge Balance Fejer
open scoped Topology

variable {t b C η θ δ : ℝ} {z : Triple} {T N E : ℕ} [NeZero N]

def cutoff (T : ℕ) : ℝ := (log (log T))^3 / log T

lemma cutoff_zero : Tendsto cutoff atTop (𝓝 0) :=
  (Real.isLittleO_pow_log_id_atTop (n:=3)).tendsto_div_nhds_zero.comp
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))

lemma gate_cases (t η : ℝ) (z : Triple) (δ : ℝ) (E : ℕ) [NeZero E] (T : ℕ) (ξ : Freq N) :
    (indicator t η δ z E T ξ = 0 ∧ |symbol z (pool3 t η T) ξ| ≤ δ) ∨
    indicator t η δ z E T ξ = 1 := by
  unfold indicator Cell.gate
  split
  · exact Or.inr rfl
  · rename_i h
    exact Or.inl ⟨rfl,(Cell.major _ _ _ _).trans (le_of_not_ge h)⟩

theorem low_charge {U : Finset Triple} {d : ℝ} (hT : 1 < T)
    (hl : |𝔼 ξ : Freq N,
      Small.clip ((log (log T))^3) (log T * symbol z U ξ) *
        ‖wave (primeBox T) ξ‖^2| ≤ d * (volume T / log T)) :
    -d * sizeTwo T ≤ charge (fun ξ => trim (log T) ((log (log T))^3) (symbol z U ξ))
      (wave (N:=N) (primeBox T)) := by
  have h := div_le_div_of_nonneg_right (abs_le.mp hl).1
    (log_pos (by exact_mod_cast hT : (1:ℝ) < T)).le
  unfold charge trim
  simp only [div_mul_eq_mul_div,← expect_div]
  refine le_trans (le_of_eq ?_) h
  unfold sizeTwo
  ring

lemma mid_charge (U P : Finset Triple) (z : Triple) (s r : ℝ) :
    charge (fun ξ => middle s r (symbol z U ξ)) (wave (N:=N) P) = Mid.slice N P U z s r := by
  unfold charge Mid.slice middle
  refine expect_congr rfl fun ξ _ => ?_
  split <;> simp_all only [true_and,ite_true,ite_false,zero_mul]

lemma tail_charge (U P : Finset Triple) (z : Triple) (r : ℝ) :
    charge (fun ξ => tail r (symbol z U ξ)) (wave (N:=N) P) = Mid.tail N P U z r := by
  unfold charge Mid.tail Mid.region tail
  refine expect_congr rfl fun ξ _ => ?_
  split <;> simp_all only [ite_true,ite_false,zero_mul,one_mul]

lemma choose_gate {D K e : ℝ} (hD : 0 < D) (hK : 0 < K) (he : 0 < e) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ ∀ Y : ℝ,
      ∀ᶠ T : ℕ in atTop, 2*(e/8) + cutoff T*Y + (δ+cutoff T)*(D*K) ≤ e := by
  let δ := min (1/2) (e/(4*(D*K)))
  have hd : 0 < δ := by unfold δ; positivity
  have hk : δ ≤ e/(4*(D*K)) := min_le_right _ _
  have h := (le_div_iff₀ (by positivity)).mp hk
  refine ⟨δ,hd,min_le_left _ _,fun Y => ?_⟩
  have lim := ((cutoff_zero.mul_const Y).const_add (2*(e/8))).add
    ((cutoff_zero.const_add δ).mul_const (D*K))
  exact lim.eventually (ge_mem_nhds (by linarith))

end Qrt2.Blend

end
end

section

/-!
Combine the signed low estimate with both middle ranges and take a single subsequence.
-/

open Finset Filter Real
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Qrt2.Blend

open Edge Supply Fejer Balance

variable {t η θ b C D δ d e r K Y : ℝ} {z : Triple} {T : ℕ}

def BoundAt (T : ℕ) (z : Triple) (A : Finset Triple) (d K r : ℝ) :=
  ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], T.factorial ∣ N →
    (-d*sizeTwo T ≤ charge
      (fun ξ => trim (log T) ((log (log T))^3) (symbol z A ξ))
      (Edge.wave (N:=N) (primeBox T))) ∧
    charge (fun ξ => middle (cutoff T) r (symbol z A ξ))
      (Edge.wave (N:=N) (primeBox T)) ≤ d*sizeTwo T ∧
    charge (fun ξ => tail r (symbol z A ξ))
      (Edge.wave (N:=N) (primeBox T)) ≤ K*sizeTwo T

theorem bound_at {A : Finset Triple} (ht : 1 < T)
    (hl : ∀ (N : ℕ) [NeZero N], 6*T < N → T.factorial ∣ N →
      |𝔼 ξ : Freq N, Small.clip ((log (log T))^3) (log T * symbol z A ξ) *
        ‖Edge.wave (primeBox T) ξ‖^2| ≤ d * (volume T / log T))
    (hm : ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], T.factorial ∣ N →
      Mid.slice N (primeBox T) A z (cutoff T) r ≤ d * Mid.mass T ∧
      Mid.tail N (primeBox T) A z r ≤ K * Mid.mass T) :
    BoundAt T z A d K r := by
  unfold BoundAt
  filter_upwards [hm, eventually_gt_atTop (6*T)] with N h hN _ hn
  rw [mid_charge,tail_charge]
  exact ⟨low_charge ht (hl N hN hn), h hn⟩

theorem pool_bound {I : Finset Index} (hi : Distribution t b C η θ D z T I)
    (hT : 1 < T) (hl : 1 ≤ log T) (hd : 0 < δ) (hK : 0 < K)
    (ht : ∀ i ∈ I, BoundAt T z (block t i) d K r)
    (hp : 2*d + cutoff T*Y + (δ+cutoff T)*(D*K) ≤ e)
    (E : ℕ) [NeZero E] :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], T.factorial ∣ N →
      charge (indicator t η δ z E T) (Edge.wave (N:=N) (primeBox T)) ≤ Y * sizeTwo T →
      -e * sizeTwo T ≤ Supply.remainder t η δ z E T N := by
  obtain ⟨hI,hw,hm,_⟩ := hi
  have hlog : 0 ≤ log (log T) := log_nonneg hl
  have hall := I.eventually_all.mpr ht
  filter_upwards [hall] with N h _ hn hc
  unfold Supply.remainder
  exact integral (I:=I) (d:=d) (r:=r) (C:=(log (log T))^3)
    (f:=fun i => symbol z (block t i)) _
    (fun _ _ => weight_nonneg _ _ _ _) hw (hm N)
    (gate_cases t η z δ E T) (zero_lt_one.trans_le hl) (by positivity) hd.le
    (sizeTwo_pos hT).le hK.le hI hc
    (fun i hi => (h i hi hn).1) (fun i hi => (h i hi hn).2) hp

theorem lower_from_blocks (hs : Blocks t b C η θ D z) (hD : 0 < D)
    (low : LowResult t b C η θ z) (mid : Mid.Estimate b C η θ z) (he : 0 < e) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ Lower t η δ e z := by
  have hd : 0 < e/8 := by positivity
  obtain ⟨r,hr,_,ha⟩ := mid _ hd
  obtain ⟨K,hK,hb⟩ := ha r hr le_rfl
  obtain ⟨δ,hδ,hδ',hp⟩ := choose_gate hD hK he
  refine ⟨δ,hδ,hδ',?_⟩
  intro E _ Y _
  have hl := log_lim.eventually (eventually_ge_atTop 1)
  refine (hs.and_eventually ((low _ hd).and (hb.and ((hp Y).and
    ((eventually_gt_atTop 1).and hl))))).mono ?_
  rintro T ⟨⟨I,hi⟩,l,m,hp',hT,hlog⟩
  refine pool_bound (r:=r) (d:=e/8) hi hT hlog hδ hK ?_ hp' E
  intro i h
  obtain ⟨q,γ,U,hp₀,heq⟩ := hi.2.2.2 i h
  rw [← heq]
  exact bound_at hT (l hp₀) (m hp₀)

def Signed (t : ℝ) (z : Triple) :=
  ∀ {b C η θ : ℝ}, 0 < b → 0 < C → regular η → 0 < θ → θ ≤ 1/10000000 →
    θ ≤ η/10 → LowResult t b C η θ z

theorem lower (ht : Root t) (hz : z ≠ 0) (h : Signed t z) : LowerResult t z := by
  intro η hη e he
  let θ := min (1/10000000) (η/10)
  have hp := hη.1
  have hθ : 0 < θ := by unfold θ; positivity
  have h₁ : θ ≤ 1/10000000 := min_le_left _ _
  have h₂ : θ ≤ η/10 := min_le_right _ _
  obtain ⟨b,C,D,hb,hC,hD,hS⟩ := blocks_exist ht hη hθ h₂ h₁ z
  exact lower_from_blocks hS hD (h hb hC hη hθ h₁ h₂) (Mid.middle hb hC hθ h₁ h₂ hz) he

end Qrt2.Blend

end
end
