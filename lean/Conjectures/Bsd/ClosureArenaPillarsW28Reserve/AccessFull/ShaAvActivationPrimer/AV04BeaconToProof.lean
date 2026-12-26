import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaAvActivationPrimer.AV03RecenterToEndgame

/-!
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2.
Copyright (c) OpenAI. SPDX-License-Identifier: Apache-2.0
ShaAV/SF/Activation on the exact-price model.
-/

noncomputable section

open Filter Set MeasureTheory
open scoped BigOperators Topology
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.Jets
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.PriceFixed
open Conjectures.Bsd.PriceFixed.Fsq
open Conjectures.Bsd.ShaOpsExactSupportsFull
open Conjectures.Bsd.ShaOpsExactSupportsFull.Cross
open Conjectures.Bsd.ShaAvActivationPrimer
open Conjectures.Bsd.ShaAccessExact

namespace Conjectures.Bsd.ShaAccessExact.SceneVExact

variable {u : ParamV} {d : ActDataV u}
local instance DNF4 (a : ActDataV u) : NumberField a.K := a.nf
local instance DGal4 (a : ActDataV u) : IsGalois ℚ a.K := a.gal
local instance DHidx4 (a : ActDataV u) : NSA.HIdx a.S := a.idx


/-! ## Beacon and Follow. All powers and losses here are the original ones. -/

lemma power_gain {L : ℝ} (hL : Real.exp 1e100 ≤ L) {a : ℝ} (ha : 0.01 ≤ a) :
    256 ≤ L ^ a := by
  have he := Real.exp_pos (1e100 : ℝ)
  refine le_trans ?_ (Real.rpow_le_rpow he.le hL (by linarith only [ha]))
  rw [← Real.exp_mul]
  linarith only [ha, Real.add_one_le_exp (1e100 * a)]

lemma close_work_bound {L s e v : ℝ} (hL : Real.exp 1e100 ≤ L) (hs : 0 < s)
    (he : e ^ 2 ≤ s / L ^ (0.1 : ℝ)) (hv : v ≤ √s / L) :
    e + v ≤ √s / L ^ (0.04 : ℝ) := by
  have hl : 1 ≤ L := le_trans (by linarith [Real.add_one_le_exp (1e100:ℝ)]) hL
  have hl0 := zero_lt_one.trans_le hl
  have h1 : e ≤ √s / L ^ (0.05 : ℝ) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [div_pow, Real.sq_sqrt hs.le, ← Real.rpow_natCast (L ^ (0.05:ℝ)) 2, ← Real.rpow_mul hl0.le]
    norm_num at he ⊢
    exact he
  have h2 : v ≤ √s / L ^ (0.05 : ℝ) := by
    refine hv.trans (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) ?_)
    simpa using Real.rpow_le_rpow_of_exponent_le hl (by norm_num : (0.05:ℝ) ≤ 1)
  refine (add_le_add h1 h2).trans ?_
  rw [← two_mul, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity),
    show (0.05:ℝ) = 0.01 + 0.04 by norm_num, Real.rpow_add hl0, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left ((by norm_num : (2:ℝ) ≤ 256).trans
      (power_gain hL le_rfl)) (Real.sqrt_nonneg _)) (by positivity)

lemma screen_small_bound {L s P d a : ℝ} (hL : 1 ≤ L) (hs : 0 < s) (hp : 0 < P)
    (hd : 0 ≤ d) (h : d ≤ √s / L ^ (0.04 : ℝ)) (he : a ^ 2 ≤ P * d ^ 2) :
    a ≤ √(s * P) / L ^ (0.03 : ℝ) := by
  have hl0 := zero_lt_one.trans_le hL
  refine le_of_sq_le_sq (he.trans ?_) (by positivity)
  have hd' : d ≤ √s / L ^ (0.03 : ℝ) := h.trans
    (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)))
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd hd' 2) hp.le).trans ?_
  rw [div_pow, div_pow, Real.sq_sqrt hs.le, Real.sq_sqrt (mul_pos hs hp).le]
  exact le_of_eq (by ring)

lemma tracks_bound {L X P s : ℝ} (hL : Real.exp 1e100 ≤ L) (hx : L ≤ X)
    (hp : 0 < P) (hs : 0 < s) :
    2 * (8 * (√(s * P) / L ^ (0.03 : ℝ))) ^ 2 +
      2 * (s * P / L ^ (0.1 : ℝ) + 2 * P / X ^ 60 * (s * X ^ 10)) ≤
    s * P / L ^ (0.01 : ℝ) := by
  have hl : 1 ≤ L := le_trans (by linarith [Real.add_one_le_exp (1e100:ℝ)]) hL
  have hl0 := zero_lt_one.trans_le hl
  have hx0 := hl0.trans_le hx
  have h1 : (√(s * P) / L ^ (0.03 : ℝ)) ^ 2 = s * P / L ^ (0.06 : ℝ) := by
    rw [div_pow, Real.sq_sqrt (mul_pos hs hp).le, ← Real.rpow_natCast,
      ← Real.rpow_mul hl0.le]
    norm_num
  have h2 : s * P / L ^ (0.1 : ℝ) ≤ s * P / L ^ (0.06 : ℝ) :=
    div_le_div_of_nonneg_left (mul_pos hs hp).le (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hl (by norm_num))
  have h3 : 2 * P / X ^ 60 * (s * X ^ 10) ≤ 2 * (s * P / L ^ (0.06:ℝ)) := by
    have hxl : L ^ (0.06 : ℝ) ≤ X ^ 50 := by
      rw [← Real.rpow_natCast]
      exact (Real.rpow_le_rpow hl0.le hx (by norm_num : (0:ℝ) ≤ 0.06)).trans
        (Real.rpow_le_rpow_of_exponent_le (hl.trans hx) (by norm_num))
    calc
      _ = 2 * (s * P / X ^ 50) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (mul_pos hs hp).le (by positivity) hxl) zero_le_two
  have h4 : 134 * (s * P / L ^ (0.06 : ℝ)) ≤ s * P / L ^ (0.01 : ℝ) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity),
      show (0.06:ℝ) = 0.05 + 0.01 by norm_num, Real.rpow_add hl0, ← mul_assoc (s * P)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left ((by norm_num : (134:ℝ) ≤ 256).trans
      (power_gain hL (by norm_num))) (by positivity)
  rw [mul_pow, h1]
  linarith only [h2,h3,h4]

lemma conditional {ι : Type*} [Fintype ι] {e : Finset ι} {f : ι → ℝ} {k b : ℝ}
    (he : e.Nonempty) (hf : ∀ i, 0 ≤ f i) (hb : 0 ≤ b)
    (h : (∑ i, f i) / (Fintype.card ι : ℝ) ≤ b)
    (w : (Nat.card ι : ℝ) ≤ e.card * k) :
    (𝔼 i ∈ e, f i) ≤ k * b := by
  haveI : Nonempty ι := ⟨he.choose⟩
  rw [div_le_iff₀ (by positivity), ← Nat.card_eq_fintype_card] at h
  rw [Finset.expect_eq_sum_div_card, div_le_iff₀ (by positivity)]
  calc
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hf i)
    _ ≤ _ := h
    _ ≤ _ := mul_le_mul_of_nonneg_left w hb
    _ = _ := by ring

variable [TapeTheoryFull] [FlagTheory.{1}] [ShaOpsExactSupportsFull.PriceTheoryExact]
variable {c : SceneVExact d} {w : WorkshopV d (scale c.q)} {N : ℕ} [NeZero N]
    {J : ArchKitV d.arena} {Y Z : c.Flag}

lemma Primer.close_work (h : c.Primer w J N Y Z) :
    dist (clip Y (-C0) C0) (c.work N Z) ≤ √(scale c.q) / u.L^(0.04:ℝ) := by
  refine (dist_triangle _ Z _).trans ?_
  rw [dist_comm _ Z]
  exact close_work_bound (pExp_le_L u.base) (scale_pos _) h.close (c.work_move N Z)

lemma iris_small {m : FinEmb d.K d.arena.p} {x y : c.Flag}
    (h : dist x y ≤ √(scale c.q) / u.L ^ (0.04:ℝ)) :
    dist (c.screen m x) (c.screen m y) ≤ c.mist := by
  have e := c.screen_dist m x y
  unfold mist
  rw [pP_eq_bigP] at e ⊢
  exact screen_small_bound (largeL u (by norm_num)) (scale_pos _) (bigP_pos u)
    dist_nonneg h e

end Conjectures.Bsd.ShaAccessExact.SceneVExact

namespace Conjectures.Bsd.ShaAccessExact.SceneVExact

variable {u : ParamV} {d : ActDataV u}
local instance NF42 (a : ActDataV u) : NumberField a.K := a.nf
local instance Gal42 (a : ActDataV u) : IsGalois ℚ a.K := a.gal
local instance Idx42 (a : ActDataV u) : NSA.HIdx a.S := a.idx

variable [TapeTheoryFull] [FlagTheory.{1}] [ShaOpsExactSupportsFull.PriceTheoryExact]
variable (c : SceneVExact d)

/-- The distance consequence of the day transport for safe gates. -/
def ScreenSafe : Prop :=
  ∀ (m : FinEmb d.K d.arena.p) (g : d.script.Br → Gate), (∀ σ, g σ ∈ c.l.safe) →
    ∀ x y : c.Flag, dist (c.screen m (routeFixed c.P.toBAction g x))
      (c.screen m (routeFixed c.P.toBAction g y)) = dist (c.screen m x) (c.screen m y)

/-- Pointwise conclusion needed from the splice and translation argument. -/
def ShiftApprox (N : ℕ) [NeZero N] (Y Z : c.Flag) (s : SwitchV d.arena c.M)
    (T : d.script.Bop) : Prop :=
  ∀ {ev sh}, s.Realizes ev sh c.tag → ∀ {m}, m ∈ ev →
    ∃ (g : d.script.Br → Gate) (a : d.script.Br → c.α → pΓ u), (∀ σ, g σ ∈ c.l.safe) ∧
      (fun _ => c.l.shift (sh m)) * permV d c.l = g * c.ripple m a ∧
      dist (c.screen m (c.printFlag N T Z))
        (c.screen m (routeFixed c.P.toBAction g (clip Y (-C0) C0))) ≤ 7 * c.mist

variable {c} {w : WorkshopV d (scale c.q)} {J : ArchKitV d.arena}
  {N : ℕ} [NeZero N] {Y Z : c.Flag} {s : SwitchV d.arena c.M}
  {T : d.script.Bop} {m : FinEmb d.K d.arena.p}

lemma Primer.follow (h : c.Primer w J N Y Z) (hs : c.ScreenSafe)
    (step : c.ShiftApprox N Y Z s T)
    {ev sh} (hit : s.Realizes ev sh c.tag) (hm : m ∈ ev) {r : ℝ}
    (quiet : ∀ a, dist (c.screen m (routeFixed c.P.toBAction (c.ripple m a) Y))
        (c.screen m Y) ^ 2 ≤ r) :
    dist (c.screen m (c.printFlag N T Z))
      (c.screen m (c.targetFlag (sh m) (c.baseFlag N Z))) ^ 2 ≤
      2 * (8 * c.mist) ^ 2 + 2 * r := by
  obtain ⟨g,a,safe,gate,bound⟩ := step hit hm
  rw [targetFlag, baseFlag, ← routeFixed_mul, gate]
  let b := c.ripple m a
  let δ := dist (c.screen m (routeFixed c.P.toBAction b Y)) (c.screen m Y)
  let Yc := clip Y (-C0) C0
  have err : dist (c.screen m (routeFixed c.P.toBAction g Yc))
      (c.screen m (routeFixed c.P.toBAction (g*b) Yc)) ≤ δ := by
    rw [routeFixed_mul, hs m g safe, dist_comm]
    unfold Yc
    rw [route_clip, screen_clip, screen_clip]
    exact dist_clip_le ..
  have back : dist (c.screen m (routeFixed c.P.toBAction (g*b) Yc))
      (c.screen m (routeFixed c.P.toBAction (g*b) (c.work N Z))) ≤ c.mist := by
    apply iris_small
    rw [dist_routeFixed]
    exact h.close_work
  calc
    _ ≤ (7 * c.mist + δ + c.mist)^2 := by
      apply pow_le_pow_left₀ dist_nonneg
      apply le_trans (dist_triangle _ (c.screen m (routeFixed c.P.toBAction (g*b) Yc)) _)
      exact add_le_add ((dist_triangle _ (c.screen m (routeFixed c.P.toBAction g Yc)) _).trans
        (add_le_add bound err)) back
    _ ≤ 2 * (8 * c.mist) ^ 2 + 2 * δ^2 := by linarith only [sq_nonneg (8*c.mist - δ)]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (quiet a) zero_le_two)

lemma Primer.tracks (h : c.Primer w J N Y Z) (hs : c.ScreenSafe)
    (step : c.ShiftApprox N Y Z s T) (quiet : c.Quiet Y) :
    c.Tracks (c.baseFlag N Z) s (c.printFlag N T Z) := by
  intro ev sh hit
  rw [← Finset.expect_eq_sum_div_card]
  have hP := bigP_pos u
  have hs₀ := scale_pos c.q
  have hL := pL_pos_V u
  rcases ev.eq_empty_or_nonempty with rfl|he
  · rw [Finset.expect_empty, pP_eq_bigP]
    exact div_nonneg (mul_pos hs₀ hP).le (Real.rpow_pos_of_pos hL _).le
  obtain ⟨ε,p,av,bd⟩ := quiet
  calc
    _ ≤ 𝔼 m ∈ ev, (2 * (8*c.mist)^2 + 2 * (scale c.q * u.P / u.L ^ (0.1:ℝ) + ε m)) :=
      Finset.expect_le_expect fun m hm => h.follow hs step hit hm (bd m)
    _ ≤ _ := by
      rw [Finset.expect_add_distrib, Finset.expect_const he, ← Finset.mul_expect,
        Finset.expect_add_distrib, Finset.expect_const he]
      have hx := pX_pos_V u
      have bd' := conditional he p (mul_pos hs₀ (pow_pos hx 10)).le av hit.mass
      unfold mist
      rw [pP_eq_bigP] at bd' ⊢
      exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl bd')
        zero_le_two)).trans (tracks_bound (pExp_le_L u.base) (L_le_X u) hP hs₀)

end Conjectures.Bsd.ShaAccessExact.SceneVExact

namespace Conjectures.Bsd.ShaAccessExact.SceneVExact

/-! ## Normalized reading. Only an upper bound on variance is needed here.
The fallback of the total reading function has zero variance. -/

lemma present_card {α : Type} [Finite α] {r : TapeBits → α} {g : Gate}
    {S : Finset ℕ} (h : Presents r g S) : 2 ^ S.card ≤ Nat.card α := by
  have inj : Function.Injective (fun x : S → Bool => r (g (truncBits x))) := by
    intro x y e
    funext i
    have hi := (h _ _).mpr e i i.property
    simpa [truncBits, i.property] using hi
  simpa [Nat.card_eq_fintype_card (α := S → Bool), Fintype.card_fun] using
    Nat.card_le_card_of_injective _ inj

lemma ones_bit (S : Finset ℕ) (i : ℕ) :
    ones S i = if i ∈ S then 1 else 0 := by
  classical
  simp [ones, Finsupp.single_apply]

lemma variance_ones (S : Finset ℕ) :
    varianceBits (ones S) = Real.log ((2:ℝ) ^ S.card) := by
  have e : (ones S).support = S := by
    ext i
    simp [Finsupp.mem_support_iff, ones_bit]
  rw [varianceBits, e, Real.log_pow, Finset.sum_congr rfl
    (g := fun _ => (1:ℝ)) (fun i hi => by rw [ones_bit, if_pos hi, one_pow])]
  simp [mul_comm]

lemma variance_read {α : Type} [Finite α] [Nonempty α] (r : TapeBits → α) :
    varianceBits (reading r).vec ≤ Real.log (Nat.card α) := by
  classical
  unfold reading
  split
  · rename_i h
    dsimp only
    rw [variance_ones]
    apply Real.log_le_log (by positivity)
    exact_mod_cast present_card h.choose_spec.choose_spec.1
  · have hp : 1 ≤ (Nat.card α : ℝ) := by exact_mod_cast Nat.card_pos (α := α)
    simpa [varianceBits] using Real.log_nonneg hp

lemma eval_size_sq [FlagTheory.{1}] {X : Type 1} [Flags X] (m : Meter X) (z : Chamber) :
    size (m.eval z) ^ 2 = rate X * varianceBits z.vec := by
  have e := embed_size_push_sq (X := X) (Y := X) (riso_embed (m.action z.gate)) (m.dial z.vec)
  rw [one_mul] at e
  refine e.trans ?_
  change dist (m.dial z.vec) 0 ^ 2 = _
  rw [← m.dial_zero, m.dial_dist_sq, sub_zero]

lemma size_read [FlagTheory.{1}] {X : Type 1} [Flags X] (m : Meter X)
    {α : Type} [Finite α] [Nonempty α] (r : TapeBits → α) :
    size (m.read r) ^ 2 ≤ rate X * Real.log (Nat.card α) := by
  rw [Meter.read, eval_size_sq]
  exact mul_le_mul_of_nonneg_left (variance_read r) rate_nonneg

lemma gamma_card (u : ParamV) : Nat.card (pΓ u) = u.D ^ (2 * u.dim) := by
  rw [Nat.card_eq_fintype_card]
  simp [pΓ, Fintype.card_fun, ZMod.card]

lemma gamma_log (u : ParamV) : pG u = (pSteps u : ℝ) * u.h := by
  have e : u.D = 2 ^ ((100 * Param.B) * (u.t * (1 + u.dim))) := rfl
  rw [pG, gamma_card, e, ParamV.h, ph_eq, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
    Real.log_pow, Real.log_pow]
  unfold pSteps
  push_cast
  ring

lemma gamma_pos (u : ParamV) : 0 < pG u := by
  rw [gamma_log]
  have h : 0 < pSteps u := by
    have hd := u.dim_pos
    unfold pSteps Param.B
    positivity
  exact mul_pos (by exact_mod_cast h) (ph_pos u.base)

lemma y_lower (u : ParamV) : 100 ≤ (u.Y : ℝ) := by
  exact le_trans (by linarith only [Real.add_one_le_exp (1e100:ℝ)]) u.y_big

lemma gamma_upper (u : ParamV) : pG u ≤ (u.Y:ℝ) * u.h := by
  rw [gamma_log]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr u.steps_bound) (ph_pos u.base).le

lemma y_upper (u : ParamV) : 100 * (u.Y:ℝ)^2 ≤ u.L ^ (0.04:ℝ) := by
  have ht : (u.t : ℝ) ≤ u.L := by
    have ht0 : 0 ≤ (u.t:ℝ) := Nat.cast_nonneg _
    have h2 : (1/2:ℝ) ≤ Real.log 2 := by
      have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
      norm_num at hh
      exact hh
    rw [ParamV.L, Param.L, ph_eq]
    nlinarith only [ht0, mul_le_mul_of_nonneg_left h2 ht0]
  have hl := pL_pos_V u
  have y : (u.Y : ℝ) ≤ u.L ^ (0.01:ℝ) := by
    refine u.y_small.trans ((Real.rpow_le_rpow (by positivity) ht (by norm_num)).trans ?_)
    exact Real.rpow_le_rpow_of_exponent_le (largeL u (by norm_num)) (by norm_num)
  calc
    _ ≤ 100 * (u.L ^ (0.01:ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) y 2) (by norm_num)
    _ = 100 * u.L ^ (0.02:ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hl.le]
      norm_num
    _ ≤ (u.L ^ (0.02:ℝ)) * u.L ^ (0.02:ℝ) :=
      mul_le_mul_of_nonneg_right ((by norm_num : (100:ℝ) ≤ 256).trans
        (power_gain (pExp_le_L u.base) (by norm_num))) (by positivity)
    _ = _ := by rw [← Real.rpow_add hl]; norm_num

end Conjectures.Bsd.ShaAccessExact.SceneVExact

namespace Conjectures.Bsd.ShaAccessExact.SceneVExact

lemma beacon_error {s L y : ℝ} (hs : 0 < s) (hl : 0 < L)
    (hy : 0 < y) (hyL : 100 * y ^ 2 ≤ L ^ (0.04:ℝ)) :
    √s / L ^ (0.04:ℝ) * (y * √s) ≤ s / y * 0.01 := by
  calc
    _ = s * y / L ^ (0.04:ℝ) := by rw [div_mul_eq_mul_div, mul_left_comm, ← sq, Real.sq_sqrt hs.le, mul_comm y]
    _ ≤ s * y / (100 * y ^ 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hyL
    _ = _ := by field_simp; ring

lemma ratio_lower {h g y : ℝ} (hh : 0 < h) (hg : 0 < g)
    (hy : 100 ≤ y) (hgy : g ≤ y * h) : 1 / y ≤ √h / √g := by
  have hy1 : 1 ≤ y := by linarith
  have hy0 := zero_lt_one.trans_le hy1
  rw [div_le_div_iff₀ hy0 (Real.sqrt_pos.mpr hg), one_mul]
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt hg.le, mul_pow, Real.sq_sqrt hh.le, mul_comm h]
  exact hgy.trans (mul_le_mul_of_nonneg_right (by nlinarith) hh.le)

lemma beacon_lower {s y : ℝ} (hs : 0 < s) (hy : 100 ≤ y) :
    s / y ^ 3 ≤ 1 / y * (s / y * 0.09) := by
  have hy0 : 0 < y := by linarith
  field_simp
  nlinarith

variable {u : ParamV} {d : ActDataV u} [TapeTheoryFull] [FlagTheory.{1}] (c : SceneVExact d)

lemma rate_state : rate c.State = 1 :=
  (rate_F' _).trans (FoldedSqFull.total_cut c.S.toFoldedSqFull)

lemma signal_eq :
    c.signal = dil (√u.h / √(pG u)) c.normalized := by
  have hh := ph_pos u.base
  have hg := gamma_pos u
  rw [signal, normalized, dil_dil (by positivity) (by positivity)]
  congr 1
  field_simp

lemma normalized_size : size c.normalized ^ 2 ≤ (u.Y:ℝ) := by
  have hh := ph_pos u.base
  have h := size_read c.S.meter c.l.y
  rw [c.rate_state, one_mul] at h
  rw [normalized, size_dil (by positivity), mul_pow, inv_pow, Real.sq_sqrt hh.le,
    ← div_eq_inv_mul, div_le_iff₀ hh]
  exact h.trans (gamma_upper u)

lemma show_normalized_size : size (c.showFlag c.normalized) ≤ (u.Y:ℝ) * √(scale c.q) := by
  have hy := y_lower u
  have hs := scale_pos c.q
  rw [size_show, actSlot_width_eq, mul_comm (u.Y:ℝ)]
  exact mul_le_mul
    (Real.sqrt_le_sqrt (mul_le_of_le_one_right hs.le (by norm_num)))
    (le_of_sq_le_sq (c.normalized_size.trans (by nlinarith)) (by positivity))
    (size_nonneg _) (Real.sqrt_nonneg _)

variable {c} [ShaOpsExactSupportsFull.PriceTheoryExact] {w : WorkshopV d (scale c.q)}
    {N : ℕ} [NeZero N] {Y Z : c.Flag}
local instance NF44 (a : ActDataV u) : NumberField a.K := a.nf
local instance Gal44 (a : ActDataV u) : IsGalois ℚ a.K := a.gal
variable {J : ArchKitV d.arena}

lemma Primer.signal_base (h : c.Primer w J N Y Z) :
    scale c.q / (u.Y : ℝ)^3 ≤ pair (c.baseFlag N Z) (c.showFlag c.signal) := by
  have hs := scale_pos c.q
  have hy := y_lower u
  have hy0 : 0 < (u.Y : ℝ) := by linarith
  have hg := gamma_pos u
  have hh := ph_pos u.base
  have hl := pL_pos_V u
  let R := routeFixed c.P.toBAction (permV d c.l) (clip Y (-C0) C0)
  let x := c.showFlag c.normalized
  have err : pair R x - pair (c.baseFlag N Z) x ≤ scale c.q / u.Y * 0.01 := by
    refine (le_abs_self _).trans ((abs_pair_sub_left ..).trans ?_)
    unfold R
    rw [baseFlag, dist_routeFixed]
    exact (mul_le_mul h.close_work c.show_normalized_size (size_nonneg _)
      (by positivity)).trans (beacon_error hs hl hy0 (y_upper u))
  have k : scale c.q / u.Y * 0.1 ≤ pair R x := by
    rw [div_mul_eq_mul_div, ← actSlot_width_eq]
    exact h.correlation
  rw [signal_eq, show_dil, pair_dil_right (by positivity)]
  refine (beacon_lower hs hy).trans ?_
  exact mul_le_mul (ratio_lower hh hg hy (gamma_upper u))
    (by linarith only [err,k] : scale c.q / u.Y * 0.09 ≤ pair (c.baseFlag N Z) x)
    (by positivity) (by positivity)

end Conjectures.Bsd.ShaAccessExact.SceneVExact

namespace Conjectures.Bsd.ShaAccessExact.SceneVExact

variable {u : ParamV} {d : ActDataV u}
local instance NF45 (a : ActDataV u) : NumberField a.K := a.nf
local instance Gal45 (a : ActDataV u) : IsGalois ℚ a.K := a.gal
local instance Idx45 (a : ActDataV u) : NSA.HIdx a.S := a.idx

variable [TapeTheoryFull] [FlagTheory.{1}] [ShaOpsExactSupportsFull.PriceTheoryExact]

variable (c : SceneVExact d)
variable {w : WorkshopV d (scale c.q)} {J : ArchKitV d.arena}
    {N : ℕ} [NeZero N] {Y Z : c.Flag} {s : SwitchV d.arena c.M} {T : d.script.Bop}

structure Masked (x : c.Flag) : Prop where
  simple : Simple x
  mem (t : ℝ) : Mask c.S.toFoldedSqFull c.slot (cut x t)

variable {c}

lemma Masked.sum {x y : c.Flag} (hx : c.Masked x) (hy : c.Masked y) : c.Masked (cadd x y) :=
  ⟨Simple.cadd hx.simple hy.simple, fun t =>
    simple_rec_cut_cadd hx.simple y t (fun X => Mask c.S.toFoldedSqFull c.slot X)
      (fun a => .inf (hx.mem _) (hy.mem _)) (fun _ _ ha hb => .sup ha hb)⟩

lemma Masked.unwarp_act {x : c.Flag} (hx : c.Masked x)
    (r : scriptBopRat d.script T) : c.Masked (unwarp (c.P.act T) x) := by
  constructor
  · refine (hx.simple.image (warpIso (c.P.act T)).symm).subset ?_
    rintro _ ⟨t,rfl⟩
    rw [cut_unwarp]
    exact Set.mem_image_of_mem _ (Set.mem_range_self t)
  · intro t
    rw [cut_unwarp, warpIso]
    split
    · exact Mask.comap (hx.mem t) r
    · exact hx.mem t

lemma Primer.masked (h : c.Primer w J N Y Z) : c.Masked Z := ⟨h.simple, h.mask⟩

lemma Primer.masked_work (h : c.Primer w J N Y Z) : c.Masked (c.work N Z) :=
  h.masked.sum ⟨c.simple_depth N, c.masked_depth N⟩

lemma Primer.masked_print (h : c.Primer w J N Y Z) (r : scriptBopRat d.script T) :
    c.Masked (c.printFlag N T Z) :=
  h.masked_work.unwarp_act r

lemma Primer.fresh_work (h : c.Primer w J N Y Z) (t : ℝ) :
    c.Fresh w (cut (c.work N Z) t) :=
  simple_rec_cut_cadd h.simple (c.depth N) t (c.Fresh w)
    (fun _ => (h.fresh _).inf (c.fresh_depth _ w _)) (fun _ _ ha hb => ha.sup hb)

lemma cap_cadd {X : Type 1} [Flags X] {x y : X} {a b r t : ℝ}
    (hx : InCap a b x) (hy : InCap r t y) : InCap (a+r) (b+t) (cadd x y) := by
  have lo := cadd_mono hx.1 hy.1
  have hi := cadd_mono hx.2 hy.2
  rw [cadd_anchor, shift_anchor] at lo hi
  exact ⟨lo,hi⟩

lemma unwarp_cap {C : Stage} [C.Full] {V : C.Obj} (f : Stage.Obj.Hom V V)
    {x : F V.Cut} {a b : ℝ} (h : InCap a b x) : InCap a b (unwarp f x) := by
  constructor
  · apply anchor_le_iff'.mpr
    rw [cut_unwarp, anchor_le_iff'.mp h.1]
    exact (warpIso f).symm.toOrderIso.map_top
  · apply le_anchor_iff'.mpr
    intro t ht
    rw [cut_unwarp, le_anchor_iff'.mp h.2 t ht]
    exact (warpIso f).symm.toOrderIso.map_bot

lemma Primer.cap_work (h : c.Primer w J N Y Z) : InCap (-(2*C0)) (2*C0) (c.work N Z) := by
  have hh := cap_cadd h.cap (c.cap_depth N)
  have hu : 1 / u.L ≤ 1 := (div_le_one (pL_pos_V u)).mpr (largeL u (by norm_num))
  exact ⟨(anchor_mono (by norm_num [C0])).trans hh.1, hh.2.trans (anchor_mono
    (by unfold C0; linarith only [hu]))⟩

lemma Primer.cap_print (h : c.Primer w J N Y Z) (T : d.script.Bop) :
    InCap (-(2*C0)) (2*C0) (c.printFlag N T Z) :=
  unwarp_cap _ h.cap_work

lemma print_integrable {x : c.Flag} (h : Simple x) (f : c.Cut → ℝ) :
    IntegrableOn (fun t => f (cut x t)) window volume :=
  (h.cutFunc.map f).integrable_of_isFiniteMeasure

lemma print_tally {x : c.Flag} (h : Simple x) {f g : c.Cut → ℝ} {e : ℝ}
    (p : ∀ t ∈ window, f (cut x t) ≤ g (cut x t) + e) :
    (∫ t in window, f (cut x t)) ≤ (∫ t in window, g (cut x t)) + volume.real window * e := by
  have hf := print_integrable (c := c) h f
  have hg := print_integrable (c := c) h g
  have he : IntegrableOn (fun _ : ℝ => e) window volume := integrable_const _
  refine (setIntegral_mono_on hf (hg.add he) measurableSet_Ioc p).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add hg he, setIntegral_const, smul_eq_mul]

lemma cost_bound {s X P : ℝ} (hs : 0 < s) (hx : 1e21 ≤ X) (hp : 1 ≤ P) :
    s * X ^ 41 + volume.real window * (s / P) ≤ s * X ^ 51 := by
  have hx2 : 2 ≤ X := by linarith
  have hx1 : 1 ≤ X := by linarith
  have hx0 := zero_lt_one.trans_le hx1
  have hp0 := zero_lt_one.trans_le hp
  have hv : volume.real window ≤ X ^ 41 :=
    window_volume_le.trans (hx.trans (le_self_pow₀ hx1 (by decide)))
  have ha : volume.real window * (s / P) ≤ s * X ^ 41 := by
    rw [mul_comm]
    exact mul_le_mul (div_le_self hs.le hp) hv measureReal_nonneg hs.le
  have hb : 2 * X ^ 41 ≤ X ^ 51 :=
    calc
      _ ≤ X ^ 10 * X ^ 41 := mul_le_mul_of_nonneg_right
        (hx2.trans (le_self_pow₀ hx1 (by decide))) (by positivity)
      _ = _ := by rw [← pow_add]
  linarith only [ha, mul_le_mul_of_nonneg_left hb hs.le]

/-- The remaining degree and white-cut estimates are kept explicit. -/
lemma Primer.test (h : c.Primer w J N Y Z)
    (spec : SpecsV w J c.l s T)
    (canonical : (∫ t in window, c.balance (cut (c.printFlag N T Z) t)) ≤ scale c.q * u.X ^ 41)
    (white : ∀ t, c.dose.cost c.slot (cut (c.printFlag N T Z) t) ≤
      c.balance (cut (c.printFlag N T Z) t) + scale c.q / u.P) :
    c.Test (c.printFlag N T Z) := by
  have m := h.masked_print (c.operator spec).rat
  refine ⟨m.simple,h.cap_print T,m.mem,?_⟩
  refine (print_tally (c := c) m.simple (f := c.dose.cost c.slot) (g := c.balance)
    (e := scale c.q / u.P) (fun t _ => white t)).trans ?_
  refine (add_le_add canonical le_rfl).trans ?_
  have hb := one_le_P u
  rw [pP_eq_bigP] at hb ⊢
  exact cost_bound (scale_pos c.q) (pConst_le_X_V u (by norm_num)) hb

end Conjectures.Bsd.ShaAccessExact.SceneVExact
