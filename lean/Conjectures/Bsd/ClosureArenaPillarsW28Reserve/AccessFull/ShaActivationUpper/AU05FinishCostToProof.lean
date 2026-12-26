import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaActivationUpper.AU04BeaconToSplice

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from openai/math @ 25d68c071b4859f800ddbe07a3d51f37830104d2
OAI/NumberTheory/ShaFiniteness/Activation/FinishCost, Shift, Follow, Proof.
The fixed plate and exact grid predicates use the PC2 and merged p653 definitions.
-/

noncomputable section
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1 Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.Fixed Conjectures.Bsd.ShowCurtain
open Conjectures.Bsd.ShaOpsExactSupportsFull
open Filter MeasureTheory
open scoped Topology

open Conjectures.Bsd

open Conjectures.Bsd.FsRebuildFixed
open Conjectures.Bsd.ShaActivationUpper
open Stage Stage.Obj Function

open Conjectures.Bsd.ShaActivationLower (Scene C0 r0 routeFixed gatesFixed pP_pos_V pL_pos_V pX_pos_V pP_eq_bigP bigP bigP_pos pConst_le_X_V pConst_le_L pExp_le_L actSlot_width_eq)
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvArenaV2.Jets Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaOpsExactSupportsFull.Cross
open Conjectures.Bsd.ShaOpsExactSupportsFull.Assembly
open Conjectures.Bsd.ShaAvImpossibleV1.Terminal
open Conjectures.Bsd.PriceFixed.Fsq

local instance au5NF {u : ParamV} (d : ActDataV u) : NumberField d.K := d.nf
local instance au5Gal {u : ParamV} (d : ActDataV u) : IsGalois ℚ d.K := d.gal
local instance au5Idx {u : ParamV} (d : ActDataV u) : HIdx d.S := d.idx

namespace Conjectures.Bsd.ShaActivationUpper
open Conjectures.Bsd.ShaActivationLower (pOne_lt_X)

lemma conditional {ι : Type*} [Fintype ι] {e : Finset ι} {f : ι → ℝ} {k b : ℝ}
    (he : e.Nonempty) (hf : ∀ i, 0 ≤ f i) (hb : 0 ≤ b)
    (h : (∑ i, f i) / (Fintype.card ι : ℝ) ≤ b)
    (w : (Nat.card ι : ℝ) ≤ e.card * k) :
    (∑ i ∈ e, f i) / (e.card : ℝ) ≤ k * b := by
  have : Nonempty ι := ⟨he.choose⟩
  rw [div_le_iff₀ (by positivity), ← Nat.card_eq_fintype_card] at h
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hf i)
    _ ≤ _ := h
    _ ≤ _ := mul_le_mul_of_nonneg_left w hb
    _ = _ := by ring

lemma follow_triangle {X : Type*} [PseudoMetricSpace X] {x y z t : X} {r m δ : ℝ}
    (h : dist x y ≤ 7*m) (k : dist y z ≤ δ) (l : dist z t ≤ m)
    (hδ : δ ^ 2 ≤ r) : dist x t ^ 2 ≤ 2 * (8*m) ^ 2 + 2*r := by
  have hxt : dist x t ≤ 7*m + δ + m := by
    refine (dist_triangle x z t).trans (add_le_add ?_ l)
    exact (dist_triangle x y z).trans (add_le_add h k)
  refine (pow_le_pow_left₀ dist_nonneg hxt 2).trans ?_
  linarith only [hδ, sq_nonneg (8*m-δ)]

set_option maxRecDepth 4000 in
lemma conditional_term (u : ParamV) (s : ℝ) (hs : 0 ≤ s) :
    2 * u.P / u.X ^ 60 * (s * u.X ^ 10) ≤ 2 * (s * u.P / u.L ^ (0.06 : ℝ)) := by
  have hx := pX_pos_V u
  have hp := pP_pos_V u
  have hl := pL_pos_V u
  have h1 : 1 ≤ u.L := pConst_le_L u.base (by norm_num)
  have h2 : u.L ^ (0.06 : ℝ) ≤ u.X ^ 50 :=
    (Real.rpow_le_self_of_one_le h1 (by norm_num)).trans ((L_le_X_sq u).trans
      (pow_le_pow_right₀ (pOne_lt_X u.base).le (by decide : 2 ≤ 50)))
  calc
    _ = 2 * (s * u.P / u.X ^ 50) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (mul_nonneg hs hp.le) (by positivity) h2) zero_le_two

set_option maxRecDepth 4000 in
lemma follow_budget (u : ParamV) (s : ℝ) (hs : 0 ≤ s) :
    2 * (8 * (Real.sqrt (s*u.P) / u.L ^ (0.03 : ℝ)))^2 +
      2 * (s * u.P / u.L ^ (0.1 : ℝ) + 2 * u.P / u.X ^ 60 * (s * u.X ^ 10))
        ≤ s * u.P / u.L ^ (0.01 : ℝ) := by
  have hp := pP_pos_V u
  have hl := pL_pos_V u
  have h1 : 1 ≤ u.L := pConst_le_L u.base (by norm_num)
  have h2 := mul_nonneg hs hp.le
  have hm : (Real.sqrt (s * u.P) / u.L ^ (0.03 : ℝ)) ^ 2 =
      s * u.P / u.L ^ (0.06 : ℝ) := by
    rw [div_pow, Real.sq_sqrt h2, ← Real.rpow_mul_natCast hl.le]
    norm_num
  have h3 : s * u.P / u.L ^ (0.1 : ℝ) ≤ s * u.P / u.L ^ (0.06 : ℝ) :=
    div_le_div_of_nonneg_left h2 (by positivity)
      (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num))
  rw [mul_pow, hm]
  refine le_trans ?_ (frac_shift_bound u.base (a := (0.01 : ℝ)) (b := (0.06 : ℝ))
    (k := 134) h2 (by norm_num) (by norm_num))
  linarith only [h3, conditional_term u s hs]

set_option maxRecDepth 4000 in
lemma finish_cost_budget (u : ParamV) (s : ℝ) (hs : 0 ≤ s) :
    s * u.X ^ 41 + (2*C0 - -(2*C0)) * (s / u.P) ≤ s * u.X ^ 51 := by
  have hX : 1 ≤ u.X := (pOne_lt_X u.base).le
  have ht : s / u.P ≤ s := div_le_self hs (one_le_P u)
  have h0 : 2*C0 - -(2*C0) ≤ u.X :=
    pConst_le_X_V u (by norm_num [C0])
  have hm : s * u.X ≤ s * u.X ^ 41 := by
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ hX (by decide : (41 : ℕ) ≠ 0)) hs
  have h2 : 2 ≤ u.X := pConst_le_X_V u (by norm_num)
  have h3 : 2 * (s * u.X ^ 41) ≤ s * u.X ^ 42 := by
    rw [show (42 : ℕ) = 41+1 from rfl, pow_succ u.X 41, ← mul_assoc s, mul_comm 2]
    exact mul_le_mul_of_nonneg_left h2 (mul_nonneg hs (pow_nonneg (pX_pos_V u).le _))
  calc
    _ ≤ s * u.X ^ 41 + u.X * s :=
      by exact add_le_add le_rfl (mul_le_mul h0 ht (div_nonneg hs (pP_pos_V u).le) (pX_pos_V u).le)
    _ ≤ 2 * (s * u.X ^ 41) := by linarith only [hm]
    _ ≤ _ := h3
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX (by decide : 42 ≤ 51)) hs

lemma white_cost_arithmetic {r m e cash n paid quote base price M : ℝ}
    (hr : 0 ≤ r) (he : 0 ≤ e) (h : 2 * (r*m) ≤ 1)
    (p : price = base + paid)
    (b : paid ≤ r * (cash * n + m * e))
    (q : |quote + cash * n| ≤ m * e) :
    M - base + r * quote ≤ M - price + e := by
  have qp : quote ≤ m * e - cash * n := le_sub_iff_add_le.mpr (abs_le.mp q).2
  have err : paid + r * quote ≤ e := calc
    _ ≤ _ := add_le_add b (mul_le_mul_of_nonneg_left qp hr)
    _ = (2 * (r*m)) * e := by ring
    _ ≤ e := mul_le_of_le_one_left he h
  linarith only [err,p]

end Conjectures.Bsd.ShaActivationUpper

namespace Conjectures.Bsd.ShaActivationLower.Scene

variable [TapeTheoryFull] [FlagTheory.{1}] {u : ParamV} {d : ActDataV u} (c : Scene d)

variable [BasicPriceTheoryExact]

lemma test_of_balance {J : c.Flag}
    (simple : ShaActivationUpper.Simple J) (cap : InCap (-(2*C0)) (2*C0) J)
    (mask : ∀ t, Mask c.S.toFoldedSqFull c.slot (cut J t))
    (cost : ∀ t, c.dose.cost c.slot (cut J t) ≤ c.critical.balance (cut J t) + scale c.q / u.P)
    (canonical : ShaActivationUpper.tally c.critical.balance J (-(2*C0)) (2*C0) ≤
      scale c.q * u.X ^ 41) : c.Test J := by
  refine ⟨simple, cap, mask, ?_⟩
  refine (ShaActivationUpper.tally_mono (a := -(2*C0)) (b := 2*C0) simple simple
    (f := c.dose.cost c.slot) (g := fun X => c.critical.balance X + scale c.q / u.P)
    (fun t _ => cost t)).trans ?_
  rw [ShaActivationUpper.tally_add simple c.critical.balance (fun _ => scale c.q / u.P),
    ShaActivationUpper.tally_const _ _ (by norm_num [C0])]
  exact (add_le_add canonical le_rfl).trans (finish_cost_budget u _ (scale_pos _).le)

set_option maxRecDepth 4000 in
lemma tracks_of_follow {s : SwitchV d.arena c.M} {J₀ J : c.Flag}
    {ε : FinEmb d.K d.arena.p → ℝ} (p : ∀ m, 0 ≤ ε m)
    (av : (∑ m, ε m) / (Fintype.card (FinEmb d.K d.arena.p) : ℝ) ≤ scale c.q * u.X ^ 10)
    (follow : ∀ ev sh, s.Realizes ev sh c.tag → ∀ m ∈ ev,
      dist (c.screen m J) (c.screen m (c.targetFlag (sh m) J₀)) ^ 2 ≤
        2 * (8*c.mist)^2 + 2 * (scale c.q * u.P / u.L ^ (0.1:ℝ) + ε m)) :
    c.Tracks J₀ s J := by
  intro ev sh hit
  have hp := pP_pos_V u
  have hl := pL_pos_V u
  have hx := pX_pos_V u
  have hs := scale_pos c.q
  rcases ev.eq_empty_or_nonempty with rfl | he
  · simp only [Finset.sum_empty, zero_div]
    exact div_nonneg (mul_nonneg hs.le hp.le) (Real.rpow_nonneg hl.le _)
  have h := ShaActivationUpper.conditional he p (mul_nonneg hs.le (pow_nonneg hx.le 10)) av hit.mass
  have hn : 0 < (ev.card : ℝ) := by exact_mod_cast he.card_pos
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum (follow ev sh hit)) hn.le).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  refine le_trans ?_ (follow_budget u _ hs.le)
  unfold mist
  calc
    _ = 2 * (8 * (Real.sqrt (scale c.q * u.P) / u.L ^ (0.03 : ℝ)))^2 +
        2 * (scale c.q * u.P / u.L ^ (0.1 : ℝ) + (∑ m ∈ ev, ε m) / (ev.card : ℝ)) := by
      field_simp
    _ ≤ _ := add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl h) zero_le_two)

end Conjectures.Bsd.ShaActivationLower.Scene
