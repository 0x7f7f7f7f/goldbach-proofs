import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC14C15
import Conjectures.Bsd.ClosureLowerMixFixV1
import Conjectures.Bsd.ClosureLowerHorizEndFixV1
import Conjectures.Bsd.LowerMixFixP461RestorationFixed

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
   RADCOM/C14/Returns and C15/Propagation/Mesh, Move, Prefix, Reduction. -/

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

theorem precision_pos : 0 < returnPrecision := by
  unfold returnPrecision
  positivity

variable {T : Tower} {W : Coh} {a : ℕ} {gs : GaugeSpec T.E} {M : Mix T W a}

theorem twin_symm {p q : Post a} (t : p.Twin q) : q.Twin p :=
  ⟨⟨t.apart.disj.symm⟩, t.axis.symm⟩

namespace Market
def δ : ℚ := 1 / 10^130
lemma δ_pos : 0 < δ := by unfold δ; positivity
def β : ℝ := 1 / 10^40
lemma β_pos : 0 < β := by unfold β; positivity
end Market

structure Market (gs : GaugeSpec T.E) (M : Mix T W a) where
  v : W.Place
  weight : v.weight = 1
  ext : v.Extended
  R : ℝ
  pos : 0 < R
  cost : gs.wallCost ≤ R * Market.δ
  c : ℚ
  r : Post a
  b : ℚ
  X : (Back W.G).Cut
  entry : M.Return gs v R c r b X

namespace Market
variable (S : Market gs M)

lemma b_pos : 0 < S.b := S.entry.pos

def η : ℝ := returnPrecision * min 1 (S.b:ℝ)

set_option maxRecDepth 8192 in
lemma η_pos : 0 < S.η := by
  unfold η
  have b : 0 < (S.b : ℝ) := by exact_mod_cast S.b_pos
  refine mul_pos ?_ (lt_min zero_lt_one b)
  unfold returnPrecision
  positivity

abbrev form (p : Post a) (w : ℚ) := w • p.ray S.c
abbrev aob (p : Post a) (w : ℚ) := M.host S.c p w
abbrev wallTest (p : Post a) (w : ℚ) (x : Option KB) (r : ℚ) :=
  M.test gs p (S.form p w) .X x (r/2)

structure Move (S : Market gs M) where
  p : Post a
  q : Post a
  twins : p.Twin q
  e : ℚ
  w : ℚ
  z : ℚ
  w' : ℚ
  z' : ℚ
  pos : 0 < e
  posW' : 0 < w'
  posZ' : 0 < z'
  decW : w' < w
  decZ : z' < z
  room : e / (w-w') + e / (z-z') < 1

def Move.Pays {S : Market gs M} (m : S.Move) (s t u v : ℝ) : Prop :=
  s+t - (1-(δ:ℝ))*m.e + 2*S.η ≤ u+v

def tick : ℚ := δ * S.b
def step : ℚ := (1+5*δ) * S.tick
def first : ℝ := 4*returnPrecision*S.b
def speed : ℝ := 1 - 10*δ

lemma tick_pos : 0 < S.tick := mul_pos δ_pos S.b_pos
lemma tick_lt : 10*S.tick < S.b := by
  rw [tick, ← mul_assoc]
  exact mul_lt_of_lt_one_left S.b_pos (by norm_num [δ])

lemma step_pos : 0 < S.step :=
  mul_pos (by have := δ_pos; positivity) S.tick_pos

lemma step_lt : S.step < S.b := by
  rw [step, tick, ← mul_assoc]
  exact mul_lt_of_lt_one_left S.b_pos (by norm_num [δ])

lemma speed_pos : 0 < speed := by norm_num [speed, δ]

def loop {p : Post a} {w : ℚ} (tw : p.Twin S.r) (hw : S.b < w) : S.Move where
  p := p
  q := S.r
  twins := tw
  e := S.tick
  w := w
  z := S.b
  w' := w - S.step
  z' := S.b/2
  pos := S.tick_pos
  posW' := sub_pos.mpr (S.step_lt.trans hw)
  posZ' := half_pos S.b_pos
  decW := sub_lt_self _ S.step_pos
  decZ := half_lt_self S.b_pos
  room := by
    rw [sub_sub_cancel, sub_half, div_div_eq_mul_div,
      step, mul_comm _ S.tick, div_mul_eq_div_div, div_self S.tick_pos.ne',
      tick, mul_right_comm δ, mul_div_cancel_right₀ _ S.b_pos.ne']
    norm_num [δ]

lemma pays {p : Post a} {w : ℚ} (tw : p.Twin S.r) (hw : S.b < w) (s : ℝ) :
    (S.loop tw hw).Pays s S.first (s-speed*S.step) 0 := by
  change s + S.first - _ * (S.tick:ℝ) + _ ≤ _
  have e : S.η ≤ returnPrecision*S.b :=
    mul_le_mul_of_nonneg_left (min_le_right ..) precision_pos.le
  have hb : 0 < (S.b:ℝ) := by exact_mod_cast S.b_pos
  have n : 6*returnPrecision + speed * ((1+5*(δ:ℝ))*δ) ≤ (1-(δ:ℝ))*δ := by
    rw [returnPrecision, show 300 = 100+100+100 from rfl, pow_add, pow_add]
    norm_num [speed, δ]
  unfold first step tick
  push_cast
  linear_combination 2*e + (S.b:ℝ)*n

variable [Coh.Zonal W]

/-- Data from the flag modification and the two price reduction rules.
    All cuts, wall tests, relays and costs refer to one fixed gauge. -/
structure Prices (S : Market gs M) where
  H : Post a → ℚ → ℝ → (Back W.G).Cut
  prize : Post a → ℚ → ℝ → ℝ
  rank (p) {w : ℚ} : 0 < w → W.r (S.aob p w) = (w:ℝ)
  regular (p) {w} : 0 < w → ∀ s, Coh.Regular W (S.aob p w) (H p w s)
  cost_le (p) {w} : 0 < w → ∀ s, Coh.cost W (S.aob p w) (H p w s) ≤ S.R*s*len (H p w s)
  dead (p) {w s} : 0 < w → s ≤ 0 → H p w s = ⊥
  prize_zero (p) {w} : 0 < w → prize p w 0 = 0
  prize_diff (p) {w} : 0 < w → ∀ s t,
    prize p w t - prize p w s ≤ S.R*(t-s)*len (H p w t)
  prize_end (p) {w : ℚ} : 0 < w → S.R * (w:ℝ)^2 / 2 ≤ prize p w w
  forward_le (p) {w : ℚ} {h i : ℝ} : 0 < w → 0 < h → h ≤ S.R*w →
    h + S.R * (returnPrecision*w) ≤ S.R*i → ∀ s,
    (Coh.bmass W).gap (Coh.Place.bar S.v h (S.aob p w) (H p w s))
      (Coh.Place.bar S.v h (S.aob p w) (M.origin gs S.c p w i)) ≤ S.R*s*len (H p w s)
  launch : H S.r S.b S.first ≠ ⊥
  separate : (M.test gs S.r (S.form S.r S.b) .X none (2*S.tick)).ker ⊓
    (M.test gs S.r (S.form S.r S.b) .X (some 0) (2*S.tick)).ker = ⊥
  capacity (p) {w : ℚ} : 0 < w → ∀ s, len (H p w s) ≤ (w:ℝ)
  intersects (p) {w r : ℚ} {s} : 0 < w → r < w → (w:ℝ)-len (H p w s) < r →
    ∀ x, H p w s ⊓ (S.wallTest p w x r).ker ≠ ⊥
  align (m : S.Move) {s t u v} : m.Pays s t u v →
    H m.p m.w' u = ⊥ → H m.q m.z' v = ⊥ →
    M.Stripe gs S.c m.p m.q m.w m.z (H m.p m.w s) (H m.q m.z t) m.e
  pencil (m : S.Move) {s t u} {r : ℚ} {x} : m.Pays s t u 0 →
    0 ≤ r → r < m.w' →
    H m.p m.w' u ⊓ (S.wallTest m.p m.w' x r).ker = ⊥ →
    M.Stripe gs S.c m.p m.q m.w m.z
      (H m.p m.w s ⊓ (S.wallTest m.p m.w x r).ker) (H m.q m.z t) m.e
  force {p w s r x} : 0 ≤ r → r < w →
    M.Stripe gs S.c p S.r w S.b (H p w s ⊓ (S.wallTest p w x r).ker)
      (H S.r S.b S.first) S.tick →
    H p w s ⊓ (S.wallTest p w x r).ker ≠ ⊥ →
    H S.r S.b S.first ≤ (M.test gs S.r (S.form S.r S.b) .X x (2*S.tick)).ker

end Market
end Conjectures.Bsd.RankLowerIndependentRational.MixStage
end
