import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.WindowStatistics
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.BandsReal
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.BoxControl
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.Separation
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.TriangularLattice
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.LowPowers
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.LocalWave

-- SPDX-License-Identifier: Apache-2.0
-- Adapted for the pure quartic field of radicand seven from the Goldbach mini-fleet
-- AgocHighdegZfourthTwoAllspaceEvenConstConjecture development.
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture (2e79e8c715).

section

/-!
Bounds for the sliding-window error. The choice of window radius is cubic
in the size of the unshifted patch.
-/

open Finset Real Filter
open scoped Classical BigOperators
noncomputable section
namespace Quartic7.Mid
open Quartic7.Field Supply Edge

variable {L A η θ : ℝ} {T M : ℕ}

lemma product_ceiling : ∃ C : ℝ, 1 ≤ C ∧ ∀ x y : Quad, ‖prod x y‖ ≤ C * ‖x‖ * ‖y‖ := by
  obtain ⟨C,hC,hu,hl,_⟩ := coordinates_bound
  have hc : 0 ≤ C := zero_le_one.trans hC
  refine ⟨C^3,one_le_pow₀ hC,fun x y => ?_⟩
  apply (hl _).trans
  rw [ofQuad_mul,CMGold.emb_mul]
  refine (mul_le_mul_of_nonneg_left (norm_mul_le _ _) hc).trans ?_
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul (hu x) (hu y) (norm_nonneg _) (by positivity)) hc).trans_eq (by ring)

lemma prime_card_simple (T : ℕ) : ((primeBox T).card:ℝ) ≤ (2*(T:ℝ)+1)^4 :=
  (Nat.cast_le.mpr (card_le_card (prime_sub T))).trans_eq (cube_card T)

lemma prime_card_late :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℕ in atTop,
      ((primeBox T).card:ℝ) ≤ K * log T * mass T := by
  let K := density / phiK 1 + 1
  have hk : 0 < K := by
    have := density_pos
    unfold K
    positivity
  refine ⟨K,hk,?_⟩
  filter_upwards [eventually_gt_atTop 1,uniform_density (m:=1) Supply.one_pos zero_lt_one]
    with T ht hh
  have hl : 0 < log T := log_pos (by exact_mod_cast ht)
  have ht' : 0 < (T:ℝ) := by positivity
  have hh' : scaledCount 1 0 T ≤ K := by
    unfold K
    linarith only [(abs_lt.mp (hh 0 (isUnit_residue (by rw [idx_one]; exact Nat.coprime_one_right _)))).2]
  have hp := (div_le_iff₀ (pow_pos ht' 4)).mp hh'
  refine (Nat.cast_le.mpr (card_le_card (primeBox_sub T))).trans ?_
  calc
    _ ≤ K * T^4 / log T := (le_div_iff₀ hl).mpr hp
    _ ≤ K*(2*(T:ℝ)+1)^4/log T := by gcongr; linarith
    _ = K * log T * mass T := by unfold mass; field_simp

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
      ∀ γ : Quad, ‖γ‖ ≤ (T:ℝ)^(1-η) → ∀ w ∈ box4 (shutter T θ), ‖prod γ w‖ ≤ T := by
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
    (box4 M).card * ((box4 (2*T)).card:ℝ) * exp (-0.018*allowance L) ≤
      (2*(T:ℝ)+1)^4/L^2 := by
  have ha := zero_lt_one.trans_le hA
  have hl := zero_lt_one.trans_le hL
  have he : ((box4 M).card:ℝ) ≤ 625*A^12 := by
    rw [cube_card,show 625*A^12 = (5*A^3)^4 by ring]
    gcongr
    linarith only [hM,one_le_pow₀ (n:=3) hA]
  have hf : ((box4 (2*T)).card:ℝ) ≤ 16*(2*(T:ℝ)+1)^4 := by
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

end Quartic7.Mid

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
namespace Quartic7.Mid
open Quartic7.Field Supply Edge

variable {T N : ℕ} [NeZero N] {b C η θ v L S D E K : ℝ} {z γ : Quad} {U : Finset Quad}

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

def Transfer (N : ℕ) [NeZero N] (T : ℕ) (L D E X : ℝ) (z γ : Quad)
    (U : Finset Quad) : Prop :=
  ∀ v S : ℝ, Height L v S E → Haar N L v S D z U →
  ∀ W : Finset (Freq N), (W.card:ℝ) ≤ exp (widthBound L v) →
    region (primeBox T) (fun ξ => ∃ χ ∈ W, v/L/2 ≤ |symbol z (Piece.shift γ U) (ξ-χ)|) ≤
      X * (start L*L/S) * mass T

theorem transfer_late (hb : 0 < b) (C : ℝ) (hθ : 0 < θ) (hs : θ ≤ 1/10000000)
    (he : θ ≤ η/10) :
    ∃ D E X : ℝ, 0 < D ∧ 0 < E ∧ 0 < X ∧ ∀ᶠ T : ℕ in atTop,
      ∀ {t : ℝ} {z γ : Quad} {q : ℕ} {U : Finset Quad}, z ≠ 0 →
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

end Quartic7.Mid

end
end

section

/-!
The two auxiliary prime cutoffs for the two Haar estimates.
-/

open Finset Filter Real
open scoped Classical BigOperators
noncomputable section
namespace Quartic7.Mid
open Quartic7.Field Supply Edge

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

lemma tower_height_late (E : ℝ) (hE : 0 < E) (hd : 0 < d) (hd' : d ≤ 4/1000000) :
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

end Quartic7.Mid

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
namespace Quartic7.Mid
open Quartic7.Field Supply Edge

variable {T N : ℕ} [NeZero N] {b C η θ v L a D E X d e : ℝ} {z γ : Quad}
  {P U : Finset Quad}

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

def Shelves (N : ℕ) [NeZero N] (T : ℕ) (z : Quad) (Y : Finset Quad) (X : ℝ) :=
  ∀ v : ℝ, (log (log T))^3 ≤ v → v ≤ log T/(log (log T))^400 →
    v/log T * tail N (primeBox T) Y z (v/log T) ≤ X * mass T / (log v)^2

def Towers (N : ℕ) [NeZero N] (T : ℕ) (z : Quad) (Y : Finset Quad) (X : ℝ) :=
  ∀ a : ℝ, 1/(log (log T))^400/10 ≤ a → a ≤ 1 →
    a * tail N (primeBox T) Y z a ≤ X * mass T * fourthRoot a


theorem levels_late (hb : 0 < b) (hc : 0 < C) (hθ : 0 < θ) (hs : θ ≤ 1/10000000)
    (he : θ ≤ η/10) (hz : z ≠ 0) :
    ∃ X Y : ℝ, 0 < X ∧ 0 < Y ∧ ∀ᶠ T : ℕ in atTop,
      ∀ {t : ℝ} {q : ℕ} {γ : Quad} {U : Finset Quad}, Piece t b C η θ z T q γ U →
      ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], T.factorial ∣ N →
      Shelves N T z (Piece.shift γ U) X ∧ Towers N T z (Piece.shift γ U) Y := by
  obtain ⟨D,E,X,hD,hE,hX,h⟩ := transfer_late hb C hθ hs he
  obtain ⟨d,hd,hhaar⟩ := BandHaar.haar_tails b (1/16) ((2*D+60)*10000000)
    hb (by norm_num) (by positivity)
  let e := min (4/1000000) (d/(2*D+60))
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

end Quartic7.Mid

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
namespace Quartic7.Mid
open Quartic7.Field Supply Edge

variable {N T : ℕ} [NeZero N] {P U : Finset Quad} {z : Quad}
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

end Quartic7.Mid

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
namespace Quartic7.Mid
open Quartic7.Field Supply Edge

variable {N T : ℕ} [NeZero N] {U : Finset Quad} {z : Quad}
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

end Quartic7.Mid

end
end

section

/-! Choose physical scales on the simultaneous separation subsequence. -/
namespace Quartic7.Fock
open Filter
open Real (log exp exp_pos exp_log exp_le_exp)

theorem scales {t : ℝ} (r : Fejer.Root t) :
    ∃ᶠ T : ℕ in atTop, ∃ q : ℕ, Word.scaleGood t q ∧
      log T ≤ (q:ℝ) ∧ (q:ℝ) ≤ 20 * log T := by
  rw [frequently_atTop]
  intro m
  obtain ⟨q,hq,hgood⟩ := Word.scaleGood_exists r.quart (10*m+9)
  have hq' : 10*(m:ℝ) + 10 ≤ q := by exact_mod_cast (by omega : 10*m + 10 ≤ q)
  have hq0 : 10 ≤ (q:ℝ) := by linarith only [hq',show 0 ≤ (m:ℝ) from Nat.cast_nonneg _]
  let T := ⌈exp (q/10)⌉₊
  have h1 : exp (q/10) ≤ T := Nat.le_ceil _
  have h2 : (T:ℝ) < exp (q/10) + 1 := Nat.ceil_lt_add_one (exp_pos _).le
  have h3 := Real.add_one_le_exp ((q:ℝ)/10)
  have hp := (exp_pos _).trans_le h1
  refine ⟨T,?_,q,hgood,?_,?_⟩
  · exact Nat.cast_le (α := ℝ) |>.mp (by linarith only [h1,h3,hq'])
  · rw [← exp_le_exp,exp_log hp]
    have he : 2 ≤ exp (q - q/10) := by linarith only [Real.add_one_le_exp ((q:ℝ)-q/10),hq0]
    have hh := mul_le_mul_of_nonneg_right he (exp_pos (q/10)).le
    rw [← Real.exp_add,sub_add_cancel] at hh
    linarith only [h2,h3,hq0,hh]
  have he : (q:ℝ)/10 ≤ log T := by rw [← exp_le_exp,exp_log hp]; exact h1
  linarith only [he,hq0]

end Quartic7.Fock

end

section

namespace Quartic7.Fock
open Finset Filter Fejer Rank
open Real (exp log exp_pos log_pos)
open scoped Classical BigOperators Topology
noncomputable section

/-! Recentering in logarithmic coordinates and the inverse lattice bound. -/

variable {t θ : ℝ}

theorem log_recenter (r : Root t) (u c : Expo) (i : Axis) :
    logPlace t (c⁻¹*u) i = logPlace t u i - logPlace t c i := by
  have h := r.log_mul c (c⁻¹*u) i
  rw [mul_inv_cancel_left] at h
  linarith

theorem source_size (r : Root t) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 0 ≤ L → ∀ u : Expo,
      (∀ i, |logPlace t u i| ≤ L) →
      |(u.toAdd.1:ℝ)| ≤ C * L ∧ |(u.toAdd.2.1:ℝ)| ≤ C * L := by
  have hs := r.step_pos
  have hd := r.depth_pos
  let g := logPlace t grow 2 / Fejer.step t
  let B := (1 + |g|) / depth t
  let A := (1 + B * |logPlace t turn 0|) / Fejer.step t
  have hB : 0 < B := by unfold B; positivity
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A+B,add_pos hA hB,?_⟩
  intro L hL u hu
  obtain ⟨a,b,s,rfl⟩ := expo_split u
  change |(a:ℝ)| ≤ (A+B) * L ∧ |(b:ℝ)| ≤ (A+B) * L
  have heb : (b:ℝ)*depth t =
      logPlace t (expo a b s) 2 - logPlace t (expo a b s) 0 * g := by
    rw [r.log_expo, r.log_expo, depth, cross, Fejer.slope]
    change (b:ℝ)*(logPlace t turn 2 - logPlace t turn 0 / Fejer.step t * logPlace t grow 2) =
      a * logPlace t grow 2 + b * logPlace t turn 2 -
        (a * Fejer.step t + b * logPlace t turn 0) * (logPlace t grow 2 / Fejer.step t)
    field_simp
    ring
  have hb : |(b:ℝ)| ≤ B * L := by
    apply (mul_le_mul_iff_left₀ hd).mp
    rw [← abs_of_pos hd, ← abs_mul, abs_of_pos hd, heb]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    refine (add_le_add (hu 2) (mul_le_mul_of_nonneg_right (hu 0) (abs_nonneg g))).trans ?_
    unfold B
    rw [mul_right_comm, div_mul_cancel₀ _ hd.ne']
    exact le_of_eq (by ring)
  have hea : (a:ℝ)*Fejer.step t =
      logPlace t (expo a b s) 0 - b * logPlace t turn 0 := by
    rw [r.log_expo,add_sub_cancel_right]
    rfl
  have ha : |(a:ℝ)| ≤ A * L := by
    apply (mul_le_mul_iff_left₀ hs).mp
    rw [← abs_of_pos hs, ← abs_mul, abs_of_pos hs, hea]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    refine (add_le_add (hu 0) (mul_le_mul_of_nonneg_right hb (abs_nonneg _))).trans ?_
    unfold A
    rw [mul_right_comm (_ / _) L (Fejer.step t), div_mul_cancel₀ _ hs.ne']
    exact le_of_eq (by ring)
  exact ⟨ha.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB.le) hL),
    hb.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le) hL)⟩

theorem short_from_logs (r : Root t) (hθ : 0 < θ) (z : Quad) :
    ∀ᶠ T : ℕ in atTop, ∀ u : Expo, (∀ i, |logPlace t u i| ≤ θ/2 * log T) →
      ‖prod (unitVec u) z‖ ≤ (T:ℝ)^θ := by
  let C := ∑ i : Axis, ‖arch t i z‖
  have hC : 0 ≤ C := by unfold C; positivity
  have he := ((tendsto_rpow_atTop (half_pos hθ)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_ge_atTop (distortion t * C))
  filter_upwards [he,eventually_ge_atTop 2] with T hb hT u hu
  have hT' : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hp (i : Axis) : |place t u i| ≤ (T:ℝ)^(θ/2) := by
    rw [Real.rpow_def_of_pos hT',mul_comm]
    exact (Real.log_le_iff_le_exp (abs_pos.mpr (r.place_ne _ _))).mp
      (by
        rw [← r.log_div]
        exact (le_abs_self _).trans ((abs_div _ _).le.trans (by
          rw [Nat.abs_cast]
          exact (div_le_self (abs_nonneg _) (by exact_mod_cast mult_pos i)).trans (hu i))))
  have hi (i : Axis) : ‖arch t i (act u z)‖ ≤ C * (T:ℝ)^(θ/2) := by
    rw [r.act_arch, mul_comm]
    exact mul_le_mul (single_le_sum (f := fun j => ‖arch t j z‖)
      (fun _ _ => by positivity) (mem_univ i)) (hp i) (abs_nonneg _) hC
  apply (r.physical_size (R := C * (T:ℝ)^(θ/2)) (by positivity) hi).trans
  rw [←mul_assoc]
  exact (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (T:ℝ)^(θ/2))).trans_eq
    (by change (T:ℝ)^(θ/2) * (T:ℝ)^(θ/2) = _; rw [← Real.rpow_add hT', add_halves])

end
end Quartic7.Fock

end

section

/-!
Count the exponents of units in a bounded rectangle.
-/

open Finset Filter Real
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Quartic7.Blend

open Fejer

lemma log_lim : Tendsto (fun T : ℕ => log T) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma card_exponents {V : Finset Expo} {x : ℝ} (hx : 0 ≤ x)
    (hV : ∀ u ∈ V, |(u.toAdd.1:ℝ)| ≤ x ∧ |(u.toAdd.2.1:ℝ)| ≤ x) :
    (V.card:ℝ) ≤ 2*(2*x+1)^2 := by
  let J := slab x x
  have hcard : V.card ≤ (J ×ˢ (J ×ˢ (univ : Finset (ZMod 2)))).card := by
    apply card_le_card_of_injOn (fun u : Expo => u.toAdd)
    · intro u hu
      obtain ⟨ha,hb⟩ := hV u hu
      exact mem_product.mpr ⟨mem_slab.mpr (abs_le.mp ha),
        mem_product.mpr ⟨mem_slab.mpr (abs_le.mp hb), mem_univ _⟩⟩
    · intro u _ v _ h
      exact h
  have hJ : (J.card:ℝ) ≤ 2*x+1 := by
    linarith only [(abs_le.mp (slab_error hx hx)).2]
  simp only [card_product, card_univ, ZMod.card] at hcard
  have h := (pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) J.card) hJ 2)
  have hc : (V.card:ℝ) ≤ (J.card:ℝ) * ((J.card:ℝ) * 2) := by exact_mod_cast hcard
  calc
    _ ≤ 2*(J.card:ℝ)^2 := hc.trans_eq (by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_left h zero_le_two

end Quartic7.Blend

end
end

section

/-! Recentering a signed cell of the primary unit pool. -/
namespace Quartic7.Fock
open Finset Filter Fejer Rank
open Real (log)
open scoped Classical BigOperators
noncomputable section

variable {t η θ : ℝ}

def recentered (S : Finset Expo) (c : Expo) : Finset Expo :=
  S.image (fun u => c⁻¹ * u)

theorem recentered_card (S : Finset Expo) (c : Expo) :
    ((recentered S c).image unitVec).card = S.card := by
  rw [card_image_of_injective _ unitVec_inj, recentered, card_image_of_injective _
    (show Function.Injective (fun u => c⁻¹ * u) from mul_right_injective _)]

theorem recentered_neg {S : Finset Expo} (hs : ∀ u, Fejer.flip * u ∈ S ↔ u ∈ S) (c : Expo) :
    ∀ u ∈ (recentered S c).image unitVec, -u ∈ (recentered S c).image unitVec := by
  intro u hu
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
  rw [← unitVec_neg, mul_left_comm]
  exact mem_image_of_mem _ (mem_image_of_mem _ ((hs w).mpr hw))

theorem recentered_eq (S : Finset Expo) (c : Expo) :
    Piece.shift (unitVec c) ((recentered S c).image unitVec) = S.image unitVec := by
  rw [Piece.shift,recentered,image_image,image_image]
  exact image_congr fun u _ => by simp only [Function.comp_apply, ← unitVec_mul, mul_inv_cancel_left]

theorem pieces (r : Root t) (hη : regular η) (hθ : 0 < θ)
    (hsmall : θ ≤ 1/10000000) (z : Quad) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℕ in atTop,
      ∀ q : ℕ, Word.scaleGood t q → log T ≤ (q:ℝ) → (q:ℝ) ≤ 20 * log T →
      ∀ S ⊆ primary t η T, S.Nonempty → (∀ u, Fejer.flip * u ∈ S ↔ u ∈ S) →
      (∀ u ∈ S, ∀ v ∈ S, ∀ i, |logPlace t u i - logPlace t v i| ≤ (θ/8) * logSize T) →
      ∀ b : ℝ, b * (logSize T)^2 ≤ (S.card:ℝ) →
      ∃ γ U, Piece t (16*b) C η θ z T q γ U ∧ Piece.shift γ U = S.image unitVec := by
  obtain ⟨B,hB,hsource⟩ := source_size r
  let C := B + 2*(2*B+1)^2
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [Blend.log_lim.eventually (eventually_ge_atTop 1), eventually_ge_atTop 2,
    r.primary_physical hη, r.primary_short hη z, short_from_logs r hθ z]
    with T hlog hT hcent hmove hshort q hq hlo hhi S hsub hnon hsym hd b hsize
  obtain ⟨c,hc⟩ := hnon
  let V := recentered S c
  let U := V.image unitVec
  have hcard : U.card = S.card := recentered_card S c
  have hshift : Piece.shift (unitVec c) U = S.image unitVec := recentered_eq S c
  have hlog' : 0 ≤ log T := zero_le_one.trans hlog
  have hbase : 1 ≤ (T:ℝ) := by exact_mod_cast (show 1 ≤ T by omega)
  have hexp : (T:ℝ)^(1-2*η) ≤ (T:ℝ)^(1-η) :=
    Real.rpow_le_rpow_of_exponent_le hbase (by linarith only [hη.1])
  have hsour (u : Expo) (hu : u ∈ V) (i : Axis) : |logPlace t u i| ≤ θ/2 * log T := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    rw [log_recenter r]
    exact (hd _ hv _ hc i).trans_eq (by unfold logSize; ring)
  have hlogs (i : Axis) (x : Quad) (hx : x ∈ U) : |Word.logAt t i x| ≤ θ/2 * log T := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    fin_cases i
    · exact hsour u hu 0
    · exact hsour u hu 1
    · exact hsour u hu 0
  have hcoords (u : Expo) (hu : u ∈ V) :
      |(u.toAdd.1:ℝ)| ≤ B * log T ∧ |(u.toAdd.2.1:ℝ)| ≤ B * log T := by
    have hθ' : θ/2 ≤ 1 := by linarith only [hsmall]
    exact hsource _ hlog' u fun i => (hsour u hu i).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hθ' hlog')
  have hunit : ∀ x ∈ U, (normForm x).natAbs = 1 := by
    intro x hx
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    exact unitVec_norm _
  refine ⟨unitVec c,U,⟨recentered_neg hsym c,?_,?_,?_,hq,hhi,hunit,?_,?_,unitVec_norm _,
    (hcent c (hsub hc)).trans hexp,?_,V,rfl,?_⟩,hshift⟩
  · rw [hcard]
    exact (show 16*b*(log T)^2 = b*(logSize T)^2 by unfold logSize; ring).trans_le hsize
  · rw [show U.card = V.card from card_image_of_injective _ unitVec_inj]
    have h := Blend.card_exponents (mul_nonneg hB.le hlog') hcoords
    have hh : 2*(B*log T)+1 ≤ (2*B+1)*log T := by nlinarith only [hlog]
    refine h.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh 2)
      zero_le_two).trans ?_)
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB.le) (sq_nonneg _)
  · refine ⟨r.quart,Subtype.val_injective,fun u => hunit u u.property,?_⟩
    intro i u
    have ht := mul_le_mul_of_nonneg_right (show θ ≤ 1 by linarith only [hsmall]) hlog'
    linarith only [ht,hlo,hlogs i u u.property]
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    exact hshort u (hsour u hu)
  · intro i u hu
    exact (hlogs i u hu).trans (mul_le_mul_of_nonneg_right (half_le_self hθ.le) hlog')
  · rw [hshift]
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    exact (hmove u (hsub hu)).trans hexp
  · intro u hu
    have h := hcoords u hu
    have hc' : B*log T ≤ C*log T :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hlog'
    exact ⟨h.1.trans hc', h.2.trans hc'⟩

end
end Quartic7.Fock

end

section

/-!
Signed low-frequency input, in the scale of one prime.
-/

open Finset Filter Real
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Quartic7.Blend

open Supply Edge

def LowResult (t b C η θ : ℝ) (z : Quad) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℕ in atTop, ∀ {q : ℕ} {γ : Quad} {U : Finset Quad},
    Piece t b C η θ z T q γ U →
    ∀ (N : ℕ) [NeZero N], 6*T < N → T.factorial ∣ N →
    |𝔼 ξ : Freq N,
      Small.clip ((log (log T))^3) (log T * symbol z (Piece.shift γ U) ξ) *
        ‖wave (primeBox T) ξ‖^2| ≤ ε * (volume T / log T)

end Quartic7.Blend

end
end
