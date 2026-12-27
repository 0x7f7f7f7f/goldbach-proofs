import Conjectures.Bsd.ClosureRadcomJoinVocabW28Reserve.S3V_69Market

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
   RADCOM/C15/Propagation/{Prefix,Spread,Found}. -/

noncomputable section
namespace Conjectures.Bsd.RankLowerIndependentRational.MixStage
open Filter
open Conjectures.Bsd.SeedC03 (Coh)
open Conjectures.Bsd.SeedC03.Sheet (Cut)
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.MegaC14C15
open Conjectures.Bsd.MegaC14C15.Sheet (Back)
open Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.MegaC14C15.LitMult

namespace Market
variable {T : Tower} {W : Coh} {a : ℕ} {gs : GaugeSpec T.E} {M : Mix T W a}
private lemma descent {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] [Archimedean G] {step : G} (hs : 0 < step)
    (t : G) (P : G → Prop)
    (base : ∀ x ≤ t, P x) (next : ∀ x, t < x → P (x-step) → P x)
    (x : G) : P x := by
  obtain ⟨n,h⟩ := Archimedean.arch (x-t) hs
  induction n generalizing x with
  | zero =>
    rw [zero_smul, sub_nonpos] at h
    exact base x h
  | succ n ih =>
    rcases le_or_gt x t with h|h'
    · exact base x h
    · apply next x h'
      apply ih
      rw [sub_right_comm, sub_le_iff_le_add, ← succ_nsmul]
      exact h


namespace Prices
variable [Coh.Zonal W] {S : Market gs M} (P : S.Prices) {p : Post a} {w r : ℚ}

abbrev offer (p : Post a) (w : ℚ) := P.H p w (β*w)

private lemma avoid :
    ∃ x : Option KB,
      ¬ P.H S.r S.b S.first ≤ (M.test gs S.r (S.form S.r S.b) .X x (2*S.tick)).ker := by
  by_contra! bad
  have h := le_inf (bad none) (bad (some 0))
  rw [P.separate] at h
  exact P.launch (bot_unique h)

set_option maxRecDepth 4096 in
private lemma slow (tw : p.Twin S.r) {x}
    (guard : ¬ P.H S.r S.b S.first ≤ (M.test gs S.r (S.form S.r S.b) .X x (2*S.tick)).ker)
    (hr : 0 ≤ r) :
    ∀ w : ℚ, r < w → ∀ s,
      P.H p w s ⊓ (S.wallTest p w x r).ker ≠ ⊥ →
      speed*((w:ℝ)-r-S.b) ≤ s := by
  refine descent S.step_pos (r + S.b) _ ?_ ?_
  · intro w h lt s ne
    have small : (w:ℝ) ≤ r + (S.b:ℝ) := by exact_mod_cast h
    refine (mul_nonpos_of_nonneg_of_nonpos speed_pos.le (by linarith)).trans ?_
    by_contra! bad
    rw [P.dead p (hr.trans_lt lt) bad.le, bot_inf_eq] at ne
    exact ne rfl
  · intro w h ih lt s ne
    have hw := (le_add_of_nonneg_left hr).trans_lt h
    have less : r < w - S.step := by linarith [S.step_lt]
    have survives :
        P.H p (w-S.step) (s-speed*S.step) ⊓ (S.wallTest p (w-S.step) x r).ker ≠ ⊥ := by
      intro eq
      have al := P.pencil (S.loop tw hw) (x := x) (S.pays tw hw s) hr less eq
      exact guard (P.force hr lt al ne)
    have k := ih less _ survives
    rw [Rat.cast_sub] at k
    linear_combination k

set_option maxRecDepth 4096 in
lemma spread (tw : p.Twin S.r) (hw : 0 < w) (far : S.b ≤ δ*w)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    len (P.H p w (s*w)) ≤ (s+12*(δ:ℝ))*w := by
  by_contra! big
  obtain ⟨r,lo,hi⟩ := exists_rat_btwn (sub_lt_sub_left big (w:ℝ))
  have rank := P.capacity p hw (s*w)
  have hr : 0 ≤ r := by exact_mod_cast (sub_nonneg.mpr rank).trans lo.le
  have hδ : 0 < (δ:ℝ) := by exact_mod_cast δ_pos
  have lt : r < w := by exact_mod_cast hi.trans_le (sub_le_self _ (by positivity))
  obtain ⟨x,guard⟩ := P.avoid
  have slow := P.slow tw guard hr w lt _ (P.intersects p hw lt lo x)
  have low : (s+11*(δ:ℝ))*w < (w:ℝ)-r-S.b := by
    have far' : (S.b:ℝ) ≤ (δ:ℝ)*w := by exact_mod_cast far
    linarith
  have n : 10*(δ:ℝ) ≤ speed*11*δ := by norm_num [speed,δ]
  have ineq : s ≤ speed*(s+11*(δ:ℝ)) := by
    unfold speed at *
    linear_combination n + 10*(δ:ℝ)*hs'
  apply not_lt_of_ge slow
  have sp := speed_pos
  linear_combination speed*low + (w:ℝ)*ineq

private def budget (S : Market gs M) (w : ℚ) := S.R * (w:ℝ)^2

private def excess (P : S.Prices) (p : Post a) (w : ℚ) (x : ℝ) :=
  P.prize p w (x*w) - (x^2/2 + 13*(δ:ℝ)*x) * budget S w

variable (tw : p.Twin S.r) (hw : 0 < w) (far : S.b ≤ δ*w)
include tw hw far

set_option maxRecDepth 4096 in
private lemma hop {x y : ℝ} (xy : x ≤ y)
    (y0 : 0 ≤ y) (y1 : y ≤ 1) (close : y-x ≤ 2*(δ:ℝ)) :
    excess P p w y ≤ excess P p w x := by
  have c := P.spread tw hw far y0 y1
  have h := P.prize_diff p hw (x*w) (y*w)
  have := S.pos
  have := sub_nonneg.mpr xy
  unfold excess budget
  linear_combination h + S.R*(y-x)*(w:ℝ)*c + S.R*(w:ℝ)^2*(y-x)/2*close

set_option maxRecDepth 4096 in
private lemma drops {x : ℝ} (x0 : 0 ≤ x) :
    ∀ y, x ≤ y → y ≤ 1 → excess P p w y ≤ excess P p w x := by
  have hδ : 0 < (δ:ℝ) := by exact_mod_cast δ_pos
  refine descent hδ (x+δ) _ ?_ ?_
  · exact fun y le xy y1 => P.hop tw hw far xy (x0.trans xy) y1 (by linarith)
  · intro y lt ih xy y1
    refine le_trans ?_ (ih (by linarith) (by linarith))
    exact P.hop tw hw far (by linarith) (x0.trans xy) y1 (by linarith)

set_option maxRecDepth 4096 in
lemma offer_rank : β/2*w ≤ len (P.offer p w) := by
  by_contra! bad
  have bp := β_pos
  have b1 : β ≤ 1 := by norm_num [β]
  have l := P.drops tw hw far (x := 0) le_rfl (β/2) (by positivity) (by linarith)
  have u := P.drops tw hw far bp.le 1 b1 le_rfl
  unfold excess budget at l u
  rw [zero_mul, P.prize_zero p hw] at l
  rw [one_mul] at u
  have m := P.prize_diff p hw (β/2*w) (β*w)
  have n : 13*(δ:ℝ) ≤ β^2/8 + 13*(δ:ℝ)*(β/2) := by norm_num [β,δ]
  have := S.pos
  unfold offer at bad
  apply lt_irrefl (0:ℝ)
  linear_combination l + u + m + S.R*β/2*(w:ℝ)*bad + P.prize_end p hw + S.R*(w:ℝ)^2*n


set_option maxRecDepth 4096 in
/-- The original offer has a directed gap estimate. -/
lemma forward_offer :
    let U := P.offer p w
    let h := 1 / 10^13 * S.R * w
    let i := 1 / 10^8 * (w:ℝ)
    Coh.Regular W (S.aob p w) U ∧
    1 / 10^41 * W.r (S.aob p w) ≤ len U ∧
    Coh.cost W (S.aob p w) U ≤ 1 / 10^40 * (S.R * w) * len U ∧
    (Coh.bmass W).gap (Coh.Place.bar S.v h (S.aob p w) U)
      (Coh.Place.bar S.v h (S.aob p w) (M.origin gs S.c p w i)) ≤
      1 / 10^27 * (h * len U) := by
  dsimp only
  have hR := S.pos
  have h : 0 < (w:ℝ) := by positivity
  refine ⟨P.regular p hw _, ?_, ?_, ?_⟩
  · refine le_trans ?_ (P.offer_rank tw hw far)
    rw [P.rank p hw, β]
    exact mul_le_mul_of_nonneg_right (by norm_num) h.le
  · refine (P.cost_le p hw _).trans ?_
    rw [offer, β]
    exact le_of_eq (by ring)
  · refine (P.forward_le p hw (by positivity) ?_ ?_ _).trans ?_
    · rw [mul_assoc]
      exact mul_le_of_le_one_left (by positivity) (by norm_num)
    · have e : 1 / 10^13 + returnPrecision ≤ 1 / 10^8 := by
        unfold returnPrecision
        rw [show 300 = 100+100+100 from rfl, pow_add, pow_add]
        norm_num
      linear_combination S.R * (w:ℝ) * e
    · rw [offer, β]
      exact le_of_eq (by ring)

set_option maxRecDepth 4096 in
lemma offer_ne_bot : P.offer p w ≠ ⊥ := by
  have ht : 0 < len (P.offer p w) :=
    (show 0 < β/2*(w:ℝ) by have := β_pos; positivity).trans_le (P.offer_rank tw hw far)
  intro h
  rw [h, Cut.len_bot] at ht
  exact lt_irrefl _ ht

end Prices

end Market
end Conjectures.Bsd.RankLowerIndependentRational.MixStage
end
