import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.PackFull
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.PriceFixed.PF01PushHelpers
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
   and the local BSD closure sources. -/

noncomputable section
namespace Conjectures.Bsd.ShaOpsExactSupportsFull

open Filter Topology
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV2
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaOpsSweetspotV2

/-! ## 1. Verbatim Grid Charges & `gridPrice` (`Ops/Moves.lean`, `Ops/Price.lean`) -/

/-- Verbatim `OAI/NumberTheory/ShaFiniteness/Flags/Levels.lean:94-96` (`Supports`):
upper cuts change only at the score levels of `g`. Fixes the `p263` mistranslation
(`forall t, exists i, cut x t = cut x (g.val i)`), which admitted jumps between grid
points (e.g. `shift 0 1` on `{0, 2}`). -/
def SupportsExact [FlagTheory.{1}] {X : Type 1} [Flags X] (g : Levels) (x : X) : Prop :=
  ∀ ⦃s t : ℝ⦄, (∀ i, s ≤ g.val i ↔ t ≤ g.val i) → cut x s = cut x t

theorem supportsExact_zero [FlagTheory.{1}] {X : Type 1} [Flags X]
    {g : Levels} (h0 : (0 : ℝ) ∈ Set.range g.val) : SupportsExact g (0 : X) := by
  obtain ⟨i, hi⟩ := h0
  intro s t h
  have hst : s ≤ 0 ↔ t ≤ 0 := by simpa only [hi] using h i
  simp only [cut_zero, hst]

theorem supportsExact_anchor [FlagTheory.{1}] {X : Type 1} [Flags X]
    {g : Levels} {a : ℝ} (ha : a ∈ Set.range g.val) : SupportsExact g (anchor a : X) := by
  obtain ⟨i, hi⟩ := ha
  intro s t h
  have hst : s ≤ a ↔ t ≤ a := by simpa only [hi] using h i
  have hca : ∀ u : ℝ, cut (anchor a : X) u = if u ≤ a then ⊤ else ⊥ := fun u => by
    change cut (shift (0 : X) a) u = _
    rw [cut_shift, cut_zero]; simp only [sub_nonpos]
  rw [hca s, hca t]
  simp only [hst]

def levelsLo (g : Levels) : ℝ := g.val 0

def levelsSample [FlagTheory.{1}] {L : Type 1} [RankLat L] (g : Levels) (x : F L) :
    Fin g.n → L :=
  fun i => cut x (g.val i.succ)

/-- One vertical move per gap in increasing order of scores (`Ops/Moves.lean`). -/
def levelsStep {K : Type} [Field K] {L : Type*} {p : Nat.Primes}
    (g : Levels) (f : VPlace K p → Fin g.n → L) (v : VPlace K p) (i : Fin g.n) :
    Move K L where
  v := ⟨p, v⟩
  X := f v i
  d := g.val i.succ - g.val i.castSucc
  nonneg := sub_nonneg.mpr (g.strictMono i.castSucc_lt_succ).le

noncomputable def levelsBurst {K : Type} [Field K] [NumberField K] {L : Type*}
    {p : Nat.Primes} (g : Levels) (f : VPlace K p → Fin g.n → L) (i : Fin g.n) :
    History K L :=
  (Finset.univ : Finset (VPlace K p)).toList.map (fun v => levelsStep g f v i)

noncomputable def levelsRounds {K : Type} [Field K] [NumberField K] {L : Type*}
    {p : Nat.Primes} (g : Levels) (f : VPlace K p → Fin g.n → L) : History K L :=
  ((List.finRange g.n).reverse.map (levelsBurst g f)).flatten

/-- Grid charging history for a tuple of state flags (`Ops/Price.lean:charges`). -/
def charges [TapeTheoryFull] [FlagTheory.{1}] {D : Script} (S : FoldedSqFull D)
    {p : Nat.Primes} (g : Levels) (Q : VPlace D.K p → FoldedSqFull.State S) :
    S.tape.Hist :=
  (levelsRounds g (fun v => levelsSample g (Q v))).instCut (fun X => X.val)

/-- HN price flag on the full register (`TapeFull/Price.lean:price`). -/
def tapePrice [TapeTheoryFull] [FlagTheory.{1}] {D : Script} {S : SquareFull D}
    (t : TapeFull S) (B : t.Hist) : F t.Cut :=
  assemble (F t.Cut) fun s => t.hn B (-s)

/-- Active history on the state lattice (`Ops/Price.lean:Stored`). -/
structure Stored [TapeTheoryFull] {D : Script} (S : FoldedSqFull D) (B : S.tape.Hist) : Prop where
  active : B.Active
  on_states : B.On (· ∈ FoldedSqFull.states S)

open Classical in
def quoteFlag [TapeTheoryFull] [FlagTheory.{1}] {D : Script} (S : FoldedSqFull D)
    (B : S.tape.Hist) : FoldedSqFull.State S :=
  if h : ∃ y : FoldedSqFull.State S,
      ∀ t : ℝ, (cut y t).val = cut (tapePrice S.tape B) t
  then h.choose else 0

/-- Exact grid-based vertical price (`Ops/Price.lean:gridPrice`). -/
def gridPrice [TapeTheoryFull] [FlagTheory.{1}] {D : Script} (S : FoldedSqFull D)
    {p : Nat.Primes} (g : Levels) (Q : VPlace D.K p → FoldedSqFull.State S) :
    FoldedSqFull.State S :=
  shift (quoteFlag S (charges S g Q)) g.hi

/-! ## 2. Exact `BasicPriceTheory` & `PriceTheory` (Zero `Classical.choose` Ambiguity!) -/

/-- Verbatim `Ops/BasicTheory.lean:FoldedSq.Pricing`, pinning `f` to `gridPrice` on every
supporting grid (and hence uniquely everywhere by `1`-Lipschitz continuity and density
of simple tuples). -/
structure PricingExact [TapeTheoryFull] [FlagTheory.{1}] {D : Script}
    (S : FoldedSqFull D) (p : Nat.Primes)
    (f : (VPlace D.K p → FoldedSqFull.State S) → FoldedSqFull.State S) : Prop where
  grid {g : Levels} {Q : VPlace D.K p → FoldedSqFull.State S}
      (h : ∀ v, SupportsExact g (Q v)) : f Q = gridPrice S g Q
  gain {g : Levels} {Q : VPlace D.K p → FoldedSqFull.State S}
      (h : ∀ v, SupportsExact g (Q v)) (B : S.tape.Hist) (X : FoldedSqFull.states S) :
      S.tape.deg B X.val + ∑ v, VPlaceWeight v * pair (Q v) (ind X) ≤
        S.tape.deg (charges S g Q ++ B) X.val + g.hi * len X
  law : Ops.CashLaw VPlaceWeight Set.univ f
  act (Q : VPlace D.K p → FoldedSqFull.State S) (k : Gate) :
      f (fun v => gateAct (FoldedSqFull.motion S) k (Q v)) =
        gateAct (FoldedSqFull.motion S) k (f Q)
  zero : f 0 = 0

/-- Exact `BasicPriceTheory` (`Ops/BasicTheory.lean`) over `FoldedSqFull`. -/
class BasicPriceTheoryExact [TapeTheoryFull] [FlagTheory.{1}] : Prop where
  has {D : Script} (S : FoldedSqFull D) {p : Nat.Primes} (hp : Unram D.K p) :
    ∃ f : (VPlace D.K p → FoldedSqFull.State S) → FoldedSqFull.State S,
      PricingExact S p f

/-- Exact `PriceTheory` (`Ops/Theory.lean`) over `FoldedSqFull` & `ModelFull`.
Extends `BasicPriceTheoryExact` so `exactPrice` is uniquely pinned to `gridPrice`. -/
class PriceTheoryExact [TapeTheoryFull] [FlagTheory.{1}] : Prop
    extends BasicPriceTheoryExact where
  diag {D : Script} (S : FoldedSqFull D) {p : Nat.Primes} (hp : Unram D.K p)
      {x : FoldedSqFull.State S} (hx : ∀ t, cut x t ∈ FoldedSqFull.cheapSet S) :
    (BasicPriceTheoryExact.has S hp).choose (fun _ => x) = x
  asymptote {D : Script} (S : FoldedSqFull D) {p : Nat.Primes} (hp : Unram D.K p)
      (x : FoldedSqFull.State S) :
    Tendsto (fun t : ℝ =>
      dil t⁻¹ ((BasicPriceTheoryExact.has S hp).choose (fun _ => dil t x))) atTop (𝓝 x)
  inc {D : Script} (S : ModelFull D) {p : Nat.Primes} (hp : Unram D.K p)
      {A J : Set ℕ} (h : Disjoint A J) (c d : VPlace D.K p → Chamber)
      (hc : ∀ v, (c v).On A) (hd : ∀ v, (d v).On J) :
    let f := (BasicPriceTheoryExact.has S.toFoldedSqFull hp).choose
    size (f (S.meter.eval ∘ c)) ^ 2 ≤
      pair (f (fun v => cadd (S.meter.eval (c v)) (S.meter.eval (d v))))
        (f (S.meter.eval ∘ c))

/-! ## 3. Exact `ModelFull.exactSite` (Zero Uniqueness Gap!) -/

namespace ModelFullExact

variable {D : Script} [TapeTheoryFull] [FlagTheory.{1}] (S : ModelFull D)

theorem budget_nonneg_exact (M : Menu) (b : Fee D) : 0 ≤ S.budget M b := by
  rw [ModelFull.budget]
  split
  · exact Conjectures.Bsd.PriceFixed.square_fee_nonneg S.toSquareFull b
  · exact le_rfl

variable [PriceTheoryExact] {p : Nat.Primes}

def exactPrice (hp : Unram D.K p) :
    (VPlace D.K p → FoldedSqFull.State S.toFoldedSqFull) →
      FoldedSqFull.State S.toFoldedSqFull :=
  (BasicPriceTheoryExact.has S.toFoldedSqFull hp).choose

theorem exactPrice_spec (hp : Unram D.K p) :
    PricingExact S.toFoldedSqFull p (exactPrice S hp) :=
  (BasicPriceTheoryExact.has S.toFoldedSqFull hp).choose_spec

theorem exactPrice_grid (hp : Unram D.K p) {g : Levels}
    {Q : VPlace D.K p → FoldedSqFull.State S.toFoldedSqFull}
    (h : ∀ v, SupportsExact g (Q v)) :
    exactPrice S hp Q = gridPrice S.toFoldedSqFull g Q :=
  (exactPrice_spec S hp).grid h

theorem exactPrice_law (hp : Unram D.K p) :
    Ops.PriceLaw VPlaceWeight S.meter (exactPrice S hp) where
  zero := (exactPrice_spec S hp).zero
  lip _ _ := (exactPrice_spec S hp).law.dist_le (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _)
  mono _ _ h := (exactPrice_spec S hp).law.mono (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _) h
  cash _ r := (exactPrice_spec S hp).law.cash (fun _ => Set.mem_univ _) r
  trace _ := (exactPrice_spec S hp).law.trace (fun _ => Set.mem_univ _)
  act x g := by
    change exactPrice S hp (fun v => gateAct S.meter.action g (x v)) =
      gateAct S.meter.action g (exactPrice S hp x)
    rw [S.action]
    exact (exactPrice_spec S hp).act x g
  diag z := PriceTheoryExact.diag S.toFoldedSqFull hp (fun t => S.cheap_eval z t)

/-- Exact `Ops.Site` using the grid-pinned `exactPrice` (matching `OAI` verbatim). -/
def exactSite (hp : Unram D.K p) (M : Menu) :
    Ops.Site (V := VPlace D.K p) VPlaceWeight (Fee D) where
  w_pos := VPlaceWeight_pos
  w_sum := sum_VPlaceWeight
  budget := S.budget M
  budget_nonneg := budget_nonneg_exact S M
  L := FoldedSqFull.states S.toFoldedSqFull
  total_one := FoldedSqFull.total_cut S.toFoldedSqFull
  meter := S.meter
  price := exactPrice S hp
  aux x := exactPrice S (Script.unram_otherPrime D p) (fun _ => x)
  law := exactPrice_law S hp
  price_inc := PriceTheoryExact.inc S hp
  aux_act x g := (exactPrice_law S (Script.unram_otherPrime D p)).act (fun _ => x) g
  aux_size x := by
    have h0 : exactPrice S (Script.unram_otherPrime D p) 0 = 0 :=
      (exactPrice_law S (Script.unram_otherPrime D p)).zero
    have h := (exactPrice_law S (Script.unram_otherPrime D p)).lip (fun _ => x) 0
    simpa [h0, dist_origin, ← Finset.sum_mul, sum_VPlaceWeight] using h
  aux_asymptote := PriceTheoryExact.asymptote S.toFoldedSqFull (Script.unram_otherPrime D p)

end ModelFullExact

def BlockOpsCompactExact : Prop :=
  [TapeTheoryFull] → [FlagTheory.{1}] → [PriceTheoryExact] → [RebuildTheoryFull] →
  ∀ {D : Script} {p : Nat.Primes} (hp : Unram D.K p) {M : Menu} (_hc : Countable M),
    ∃ need : Set (Fee D), need.Countable ∧
      ∀ m : ℕ → RequestedModelFull D M,
        (∀ b ∈ need, ∃ C : ℝ, ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ),
          (ModelFullExact.exactSite (m n).val hp M).budget b ≤ C) →
        ∃ m' : RequestedModelFull D M,
          Nonempty (Ops.Transfer (Filter.hyperfilter ℕ : Filter ℕ)
            (fun n => ModelFullExact.exactSite (m n).val hp M)
            (ModelFullExact.exactSite m'.val hp M))

end Conjectures.Bsd.ShaOpsExactSupportsFull

namespace Conjectures.Bsd.ShaOpsSweetspotV2
open Filter Topology
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV2
open Conjectures.Bsd.ShaInitialV2.Fixed

def BlockOpsMainAuxV2Full : Prop :=
  [TapeTheoryFull] → [FlagTheory.{1}] → [PriceTheoryFull] → [RebuildTheoryFull] →
  ∀ {D : Script} {p : Nat.Primes} (hp : Conjectures.Bsd.ShaAvCoarseV1.Unram D.K p) {M : Menu} (_hc : Countable M),
    let s := fun w : RequestedModelFull D M => w.val.site hp M
    (∀ (m : RequestedModelFull D M) (e : ℕ ↪ ℕ) (d : VPlace D.K p → Chamber)
      (_hd : ∀ v, (d v).On (Set.range e)ᶜ) (r : ℝ),
      let l := (s m).atom d
      ∃ m' : Bool → RequestedModelFull D M,
        ∃ f : Ops.Comparison (s m) (s ∘ m') l (cut l r),
          (∀ c : VPlace D.K p → Chamber,
            -pair l ((s m).atom (Ops.readdr e c)) ≤
              (∑ i, f.wt i * pair ((s (m' i)).atom c) (f.g i ((s m).atom (Ops.readdr e c)))) -
                size ((s m).atom (Ops.readdr e c)) ^ 2) ∧
          (∀ c : VPlace D.K p → Chamber,
            size ((s m).price (fun v =>
              cadd ((s m).meter.eval (Ops.readdr e c v)) ((s m).meter.eval (d v)))) ^ 2 ≤
              (∑ i, f.wt i * size ((s (m' i)).atom c) ^ 2) + size l ^ 2)) ∧
    (∀ (m : RequestedModelFull D M) (e : ℕ ↪ ℕ) (x : (s m).X)
      (_hx : (s m).Term (Set.range e)ᶜ x) (r : ℝ),
      let l := (s m).aux x
      ∃ m' : Bool → RequestedModelFull D M,
        ∃ f : Ops.Comparison (s m) (s ∘ m') l (cut l r),
          ∀ c : VPlace D.K p → Chamber,
            pair x ((s m).atom (Ops.readdr e c)) - pair l ((s m).atom (Ops.readdr e c)) ≤
              (∑ i, f.wt i * pair ((s (m' i)).atom c) (f.g i ((s m).atom (Ops.readdr e c)))) -
                size ((s m).atom (Ops.readdr e c)) ^ 2)

end Conjectures.Bsd.ShaOpsSweetspotV2
