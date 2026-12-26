import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaActivationLower.AL03CriterionToDepth

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) OpenAI. Adapted from openai/math at
25d68c071b4859f800ddbe07a3d51f37830104d2, ShaFiniteness/Activation.
Quiet Interface Uncolored Balance
The fixed scene and grid use the local ShaAccessExact A04 derivation.
The gauge and bucket proofs use the ShaWearFixed and ShaInitialWear ports.
-/

noncomputable section
namespace Conjectures.Bsd.ShaActivationLower
open scoped BigOperators Topology NNReal
open Filter MeasureTheory ProbabilityTheory Set
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV1.Terminal
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.PriceFixed
  (cut_ext' push_cut gateAct_cut' exists_maxFlat_pair' Simple
   grade_toPush embed_toPush riso_embed embed_dist_push_sq embed_pair_push
   antitone_cut' tail_displ')
open Conjectures.Bsd.PriceFixed.Fsq
open Conjectures.Bsd.ShaOpsExactSupportsFull
open Conjectures.Bsd.ShaOpsExactSupportsFull.Cross
open Conjectures.Bsd.ShaOpsExactSupportsFull.Assembly

local instance actDataNF4 {u : ParamV} (d : ActDataV u) : NumberField d.K := d.nf
local instance actDataGal4 {u : ParamV} (d : ActDataV u) : IsGalois ℚ d.K := d.gal

open ShaWearFixed ShaWearFixed.Buckets
open ShaAvArenaV2.NSA
/-- Verbatim `Activation.window` (`Activation/Interface.lean:22`). -/
abbrev window : Set ℝ := Set.Ioc (-(2 * C0)) (2 * C0)

lemma window_volume_le : volume.real window ≤ 1e21 := by
  norm_num [window, Real.volume_real_Ioc, C0]

namespace Scene
variable [TapeTheoryFull] [FlagTheory.{1}] {u : ParamV} {d : ActDataV u} (c : Scene d)
def Quiet (Y : c.Flag) : Prop :=
  ∃ ε : FinEmb d.K d.arena.p → ℝ,
    (∀ w, 0 ≤ ε w) ∧
    ((∑ w, ε w) / (Fintype.card (FinEmb d.K d.arena.p) : ℝ)) ≤ scale c.q * u.X ^ 10 ∧
    ∀ w a, dist (c.screen w (routeFixed c.P.toBAction (c.ripple w a) Y)) (c.screen w Y) ^ 2 ≤
      scale c.q * u.P / u.L ^ (0.1 : ℝ) + ε w

def targetFlag (sh : c.M → pΓ u) (J₀ : c.Flag) : c.Flag :=
  routeFixed c.P.toBAction (fun _ => c.l.shift sh) J₀

/-- Test flag condition (verbatim `Activation/Interface.lean:27-32`). -/
structure Test [ShaOpsExactSupportsFull.BasicPriceTheoryExact] (J : c.Flag) : Prop where
  simple : Simple J
  cap : InCap (-(2 * C0)) (2 * C0) J
  mask (t : ℝ) : Mask c.S.toFoldedSqFull c.slot (cut J t)
  cost : (∫ t in window, c.dose.cost c.slot (cut J t)) ≤ scale c.q * u.X ^ 51

def Tracks [ShaOpsExactSupportsFull.BasicPriceTheoryExact]
    (J₀ : c.Flag) (s : SwitchV d.arena c.M) (J : c.Flag) : Prop :=
  ∀ (ev : Finset (FinEmb d.K d.arena.p)) (sh : FinEmb d.K d.arena.p → c.M → pΓ u),
    s.Realizes ev sh c.tag →
      ((∑ w ∈ ev, dist (c.screen w J) (c.screen w (c.targetFlag (sh w) J₀)) ^ 2) /
        (ev.card : ℝ)) ≤ scale c.q * u.P / u.L ^ (0.01 : ℝ)

def Active [ShaOpsExactSupportsFull.BasicPriceTheoryExact] : Prop :=
  ∃ J₀ : c.Flag, c.Test J₀ ∧
    scale c.q / 1e8 ≤ pair J₀ (c.showFlag c.signal) ∧
    ∀ s : SwitchV d.arena c.M, ∃ J : c.Flag, c.Test J ∧ c.Tracks J₀ s J

end Scene
class PulseTheory [TapeTheoryFull] [FlagTheory.{1}] : Prop where
  quiet {u : ParamV} {d : ActDataV u} {c : Scene d}
    (low : (c.P.can (actSlot c.q).width).mass ≤ scale c.q * u.L ^ 4)
    {Y : c.Flag} (seed : c.Pulse Y) : c.Quiet Y

/-- Frozen target for `Activation` (verbatim `ShaFiniteness.ActivationTheoryV`). -/
class ActivationTheory [TapeTheoryFull] [FlagTheory.{1}]
    [ShaOpsExactSupportsFull.PriceTheoryExact] : Prop where
  activate {u : ParamV} (d : ActDataV u) :
    ∃ ac : Account d, ∀ c : Scene d,
      c.Tensor → ac.bill c.q c.S.fee ≤ 21 → c.Active

section
open Stage Stage.Obj
lemma warp_indic [FlagTheory.{1}] {C : Stage} [C.Full] {V : C.Obj}
    {f : Hom V V} (hf : Function.Bijective f) (X : V.Cut) :
    pushF (homRIso hf) (indic X) = indic (f.map X) :=
  PriceFixed.push_ind' (X := F V.Cut) (Y := F V.Cut)
    (embed_toPush (riso_embed (homRIso hf))) X

private lemma len_eval_zero [FlagTheory.{1}] {X : Type 1} [Flags X]
    (m : Meter X) (z : Chamber) : len (m.eval z) = 0 := by
  have hd : len (m.dial z.vec) = 0 := by
    have h := @LawTheory.displ_mean X (inferInstanceAs (WBT X)) inferInstance (0 : X) (m.dial z.vec)
    rw [m.dial_law, integral_smul_measure, integral_id_gaussianReal, smul_zero, len_zero] at h
    simpa using h.symm
  change len (push (m.action z.gate) (m.dial z.vec) : X) = 0
  rw [PriceFixed.grade_len_push (riso_embed (m.action z.gate)).toGrade, hd, mul_zero]

variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}
def Marker (s : Ops.Site w B) (A : Finset ℕ) (x : F s.L) : Prop :=
  ∃ y : V → F s.L, (∀ v, s.meter.Ch A (y v)) ∧ s.price y = x

lemma Marker.ch {s : Ops.Site w B} {A : Finset ℕ} {x : F s.L}
    (h : s.meter.Ch A x) : Marker s A x := by
  obtain ⟨z,hz,rfl⟩ := h
  exact ⟨_, fun _ => ⟨z,hz,rfl⟩, s.law.diag z⟩

lemma Marker.len_zero {s : Ops.Site w B} {A : Finset ℕ} {x : F s.L}
    (h : Marker s A x) : len x = 0 := by
  obtain ⟨y,hy,rfl⟩ := h
  rw [s.law.trace]
  refine Finset.sum_eq_zero fun v _ => ?_
  obtain ⟨z,_,hz⟩ := hy v
  rw [← hz, len_eval_zero, mul_zero]
end

namespace Scene
open Stage Stage.Obj
variable [TapeTheoryFull] [FlagTheory.{1}] {u : ParamV} {d : ActDataV u} (c : Scene d)

def Still (I : Finset ℕ) (X : c.Cut) : Prop :=
  ∀ g : Gate, GateOn g (I : Set ℕ)ᶜ → (c.P.act (gatesFixed d.script (fun _ => g))).Stable X

variable {c} {I : Finset ℕ} {X Y : c.Cut}

lemma Still.inf (h : c.Still I X) (k : c.Still I Y) : c.Still I (X ⊓ Y) :=
  fun g hg => (h g hg).inf (k g hg)

lemma Still.sup (h : c.Still I X) (k : c.Still I Y) : c.Still I (X ⊔ Y) :=
  fun g hg => (h g hg).sup (k g hg)

lemma Still.route (h : c.Still I X) {g : Gate} (hg : GateOn g (I : Set ℕ)ᶜ) :
    routeFixed c.P.toBAction (fun _ => g) (indic X) = indic X := by
  unfold routeFixed
  rw [warp_indic]
  congr 1
  have hb := act_gatesFixed_bijective c.P.toBAction (fun _ => g)
  exact eq_of_len_eq (h g hg) (Hom.len_map_of_injective hb.1 X)

variable [PriceTheoryExact] {x : FoldedSqFull.State c.S.toFoldedSqFull}

structure Uncolored (c : Scene d) (I : Finset ℕ) (X : c.Cut) : Prop where
  still : c.Still I X
  zero {x : FoldedSqFull.State c.S.toFoldedSqFull} (h : Marker c.site c.l.mark.bits x) :
    pair (c.showFlag x) (indic X) = 0

namespace Uncolored
lemma factor (h : c.Still I X) (k : ℝ)
    (e : ∀ Z, len (realize c.S.toFoldedSqFull c.slot Z ⊓ X) =
      len (realize c.S.toFoldedSqFull c.slot Z) * k) : c.Uncolored I X where
  still := h
  zero {x} hx := by
    have hx0 : len x = 0 := hx.len_zero
    have ha : pair (c.showFlag x) (anchor k) = 0 := by
      rw [pair_anchor, c.len_show, hx0, mul_zero, mul_zero]
    rw [← ha, ← PriceFixed.spread_pair', ← PriceFixed.spread_pair' (c.showFlag x)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    have et := e ⊤
    rw [c.embed.top] at et
    simp only [PriceFixed.layer, indic, CutTheory.pair_ind, pair_anchor, CutTheory.len_ind, c.cut_show,
      e, et, mul_comm k]

lemma bot : c.Uncolored I ⊥ :=
  factor (fun _ _ => Hom.Stable.bot) 0 (fun _ => by rw [inf_bot_eq, Cut.len_bot, mul_zero])

lemma top : c.Uncolored I ⊤ :=
  factor (fun _ _ => Hom.Stable.top) 1 (fun _ => by rw [inf_top_eq, mul_one])

lemma flag {z : c.Flag} (h : ∀ t, c.Uncolored I (cut z t))
    (hx : Marker c.site c.l.mark.bits x) : pair z (c.showFlag x) = 0 := by
  rw [← PriceFixed.spread_pair']
  have l (t) : PriceFixed.layer (fun X => pair (ind X) (c.showFlag x)) z t = 0 := by
    have h1 := (h t).zero hx
    have h2 := (top (c := c) (I := I)).zero hx
    unfold indic at h1 h2
    rw [PriceFixed.layer, AR.pair_comm, h1, AR.pair_comm, h2]
    simp
  unfold PriceFixed.spread
  simp_rw [l]
  exact integral_zero _ _
end Uncolored
end Scene

namespace Balance
open Stage Stage.Obj WC.Bundle
variable {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound] (A : W.Bundle)

abbrev stock : Set A.obj.Cut := {X | A.Good X}

theorem base_stock : PriceFixed.IsBasisLattice (stock A) where
  supClosed := fun _ _ h k => Good.sup' h k
  infClosed := fun _ _ h k => Good.inf' h k
  top_mem := A.good_top'
  bot_mem := A.good_bot'

def debt (X : A.obj.Cut) := -A.price X
def balance (X : A.obj.Cut) := A.mass - A.price X

omit [W.Sound] in
theorem balance_eq : balance A = deficit (debt A) :=
  funext fun X => by unfold balance deficit debt mass; ring

theorem debt_bot : debt A ⊥ = 0 := by simp [debt, price_bot']

theorem debt_submod : ∀ X ∈ stock A, ∀ Y ∈ stock A,
    debt A (X ⊓ Y) + debt A (X ⊔ Y) ≤ debt A X + debt A Y := by
  intro X hx Y hy
  have hx : A.Good X := hx
  have hy : A.Good Y := hy
  rw [debt, debt, debt, debt, ← neg_add, ← neg_add, neg_le_neg_iff,
    ← WithBot.coe_le_coe, WithBot.coe_add, WithBot.coe_add,
    ← hx.price, ← hy.price, ← (hx.sup' hy).price, ← (hx.inf' hy).price]
  exact A.supermod' X Y

def Funded : Prop := ∀ X, A.deg X ≤ ↑A.mass

variable {A}

omit [W.Sound] in
theorem Funded.balance_nonneg (h : Funded A) {X} (hx : A.Good X) : 0 ≤ balance A X := by
  rw [balance, sub_nonneg, ← WithBot.coe_le_coe, ← hx.price]
  exact h X

theorem Funded.goodCost (h : Funded A) : GoodCost (stock A) (debt A) where
  base := base_stock A
  bot := debt_bot A
  submod := debt_submod A
  nonneg _ hx := by rw [← balance_eq]; exact h.balance_nonneg hx

theorem Funded.range_degree (h : Funded A) {f} (hi : A.Integral A f)
    (hp : f*f = f) : 0 ≤ A.price f.range := by
  rw [← Hom.map_top]
  have he := hi.price_split hp A.good_top' le_top
  rw [top_inf_eq, price_top] at he
  have hk := h.balance_nonneg (Rational.ker' (Fee.rational' hi))
  rw [balance, he] at hk
  linarith

end Balance

end Conjectures.Bsd.ShaActivationLower
