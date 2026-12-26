import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.OpsMainAux.OM02
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.PriceFixed.PF05PriceTheoryFixed
import Conjectures.Bsd.ShaAvImpossibleV1FlagTheory
import Conjectures.Bsd.ShaAvImpossibleV2Tensorization
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.Spectator
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.EdgeBridge
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.TapeGlueExact
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.PlateFullFixed

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

noncomputable section

namespace Conjectures.Bsd.ArenaTopClean.FromShaExactSupportsV2

open Filter Topology
open Conjectures.Bsd.ShaAvImpossibleV1 Conjectures.Bsd.ShaAvImpossibleV2
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaInitialV2.Fixed Conjectures.Bsd.ShaOpsExactSupportsFull
open Conjectures.Bsd.ShaOpsSweetspotV2
open Conjectures.Bsd.PriceFixed.Fsq

private theorem choose_eq_of_iff {X : Type*} {P R : X → Prop}
    (hP : ∃ x, P x) (hR : ∃ x, R x) (h : ∀ x, P x ↔ R x) :
    hP.choose = hR.choose := by
  have e : P = R := funext fun x => propext (h x)
  subst R
  rfl

section Price
variable [TapeTheoryFull] [FlagTheory.{1}] {D : Script} (S : FoldedSqFull D) {p : Nat.Primes}

private theorem charges_eq_fixed (g : Levels) (Q : VPlace D.K p → FoldedSqFull.State S) :
    charges S g Q = charges' S g Q := by
  unfold charges charges' levelsRounds Levels.moves
  rw [Levels.rounds_eq, List.ofFn_eq_map, List.map_reverse]
  rfl

private theorem gridPrice_eq_fixed (hp : Unram D.K p) (g : Levels)
    (Q : VPlace D.K p → FoldedSqFull.State S) :
    gridPrice S g Q = gridPrice' S g Q := by
  rw [gridPrice, gridPrice', charges_eq_fixed]
  apply congrArg (fun x : FoldedSqFull.State S => shift x g.hi)
  have hraw : rawFlag' S (quoteFlag' S (charges' S g Q)) =
      tapePrice S.tape (charges' S g Q) := (stored_charges' S g Q hp).raw_quoteFlag
  have hcut : ∀ t : ℝ, (cut (quoteFlag' S (charges' S g Q)) t).val =
      cut (tapePrice S.tape (charges' S g Q)) t := by
    intro t
    rw [← hraw, PriceFixed.push_cut (PriceFixed.embed_toPush (embed_states' S))]
  have hex : ∃ y : FoldedSqFull.State S, ∀ t : ℝ,
      (cut y t).val = cut (tapePrice S.tape (charges' S g Q)) t :=
    ⟨_, hcut⟩
  rw [quoteFlag, dif_pos hex]
  exact PriceFixed.cut_ext' fun t => Subtype.ext ((hex.choose_spec t).trans (hcut t).symm)

private theorem pricing_iff_fixed (hp : Unram D.K p)
    (f : (VPlace D.K p → FoldedSqFull.State S) → FoldedSqFull.State S) :
    PricingExact S p f ↔ PriceFixed.PricingExact S p f := by
  constructor
  · intro hf
    refine ⟨?_, ?_, hf.law, hf.act, hf.zero⟩
    · intro g Q h
      exact (hf.grid (g := g) (Q := Q) h).trans (gridPrice_eq_fixed S hp g Q)
    · intro g Q h B X
      rw [← charges_eq_fixed]
      exact hf.gain (g := g) (Q := Q) h B X
  · intro hf
    refine ⟨?_, ?_, hf.law, hf.act, hf.zero⟩
    · intro g Q h
      exact (hf.grid (g := g) (Q := Q) h).trans (gridPrice_eq_fixed S hp g Q).symm
    · intro g Q h B X
      rw [charges_eq_fixed]
      exact hf.gain (g := g) (Q := Q) h B X

private theorem choice_eq_fixed [BasicPriceTheoryExact] [PriceFixed.BasicPriceTheoryExact]
    (hp : Unram D.K p) :
    (BasicPriceTheoryExact.has S hp).choose = (PriceFixed.BasicPriceTheoryExact.has S hp).choose :=
  choose_eq_of_iff _ _ (pricing_iff_fixed S hp)

theorem priceTheoryExact_of_fixed : PriceTheoryExact := by
  letI : PriceFixed.PriceTheoryExact := PriceFixed.priceTheoryExact
  letI : BasicPriceTheoryExact := by
    constructor
    intro D S p hp
    obtain ⟨f, hf⟩ := PriceFixed.BasicPriceTheoryExact.has S hp
    exact ⟨f, (pricing_iff_fixed S hp f).mpr hf⟩
  refine
    { toBasicPriceTheoryExact := inferInstance
      diag := fun {D} S {p} hp {x} hx => ?_
      asymptote := fun {D} S {p} hp x => ?_
      inc := fun {D} S {p} hp {A J} h c d hc hd => ?_ }
  · rw [choice_eq_fixed S hp]
    exact PriceFixed.PriceTheoryExact.diag S hp hx
  · rw [choice_eq_fixed S hp]
    exact PriceFixed.PriceTheoryExact.asymptote S hp x
  · rw [choice_eq_fixed S.toFoldedSqFull hp]
    exact PriceFixed.PriceTheoryExact.inc S hp h c d hc hd

end Price

/-- Forget the repeated slot certificates for the compactness proof.
    Recover them from the output model itself. -/
theorem blockOpsCompactFullExact : Conjectures.Bsd.ArenaTopClean.BlockOpsCompactFullExact := by
  intro _ _ _ r D p hp M hc
  letI : RebuildTheoryFull := rebuildTheory_of_full r
  obtain ⟨need, count, compact⟩ := Conjectures.Bsd.ShaOpsV2MainAux.blockOpsCompactExact (D := D) hp hc
  refine ⟨need, count, ?_⟩
  intro m bound
  let f : ℕ → RequestedModelFull D M := fun n => ⟨(m n).val, (m n).property.1⟩
  obtain ⟨t, tr⟩ := compact f bound
  exact ⟨⟨t.val, t.property, allSlotsFull t.val.toFoldedSqFull⟩, tr⟩

theorem opsSpaceFullExact_of_parts [TapeTheoryFull] [FlagTheory.{1}]
    (hRebuild : Conjectures.Bsd.ArenaTopClean.RebuildTheoryFullFixed)
    (hMainAux : Conjectures.Bsd.ArenaTopClean.BlockOpsMainAuxV2FullExact)
    {D : Script} {p : Nat.Primes} (hp : Unram D.K p) {M : Menu} (hc : Countable M) :
    letI : PriceTheoryExact := priceTheoryExact_of_fixed
    Conjectures.Bsd.ShaAvImpossibleV2.Ops.SpaceV2
      (fun w : Conjectures.Bsd.ArenaTopClean.RequestedFullFixed D M =>
        ModelFullExact.exactSite w.val hp M) := by
  letI : PriceTheoryExact := priceTheoryExact_of_fixed
  letI : Conjectures.Bsd.ArenaTopClean.RebuildTheoryFullFixed := hRebuild
  obtain ⟨hMain, hAux⟩ := hMainAux (D := D) hp hc
  exact ⟨blockOpsCompactFullExact (D := D) hp hc, hMain, hAux⟩

theorem blockArenaTheory_of_fullExactSupports
    (hInit : Conjectures.Bsd.ArenaTopClean.BlockInitialTheoryFullFixed)
    (hRebuild : Conjectures.Bsd.ArenaTopClean.BlockRebuildTheoryFullFixed)
    (hMainAux : Conjectures.Bsd.ArenaTopClean.BlockOpsMainAuxV2FullExact)
    (hAcc : Conjectures.Bsd.ArenaTopClean.BlockAccessVFullExact) :
    Conjectures.Bsd.ShaAvArenaV2.BlockArenaTheory := by
  classical
  letI : TapeTheoryFull := tapeTheoryFull_uncond
  letI : FlagTheory.{1} := ShaAvImpossibleV1FlagTheory
  letI : TensorizationV2.{3} := ShaAvImpossibleV2Tensorization
  letI : PriceTheoryExact := priceTheoryExact_of_fixed
  letI : Conjectures.Bsd.ArenaTopClean.RebuildTheoryFullFixed := hRebuild
  obtain ⟨C, -, hstart⟩ := hInit.start
  refine ⟨⟨1e30 * C, ?_⟩⟩
  intro u hu K nf gal arena hasKit q hq
  letI : NumberField K := nf
  letI : IsGalois ℚ K := gal
  obtain ⟨sp, sp₁, sp₂⟩ := Conjectures.Bsd.ArenaTopClean.exists_spectator
  let a : Conjectures.Bsd.ShaAvArenaV2.ActDataV u :=
    { sp with K := K, nf := nf, gal := gal, arena := arena }
  obtain ⟨S₀, hmenu, ho, hfull₀⟩ := hstart a.script ⟨arena.imag, sp₁, sp₂⟩ sp.room
  obtain ⟨kit⟩ := hasKit sp
  obtain ⟨ac, hactive⟩ := hAcc.activate a kit
  have hi : ∃ m : Conjectures.Bsd.ArenaTopClean.RequestedFullFixed a.script targetMenu,
      ∀ r : ℚ, ac.bill r (ModelFullExact.exactSite m.val a.arena.unram targetMenu).budget ≤ 1 := by
    refine ⟨⟨S₀, by rw [hmenu]; exact le_top, hfull₀⟩, fun r => ?_⟩
    have hbill : ac.bill r (ModelFullExact.exactSite S₀ a.arena.unram targetMenu).budget = ac.bill r S₀.fee :=
      ac.congr fun b hb => by
        change S₀.budget targetMenu b = S₀.fee b
        simp [Conjectures.Bsd.ShaInitialV2.Fixed.ModelFull.budget, hb]
    rw [hbill]
    exact ac.opening hu ho r
  obtain ⟨m, T, approx⟩ := TensorizationV2.tensorize
    (opsSpaceFullExact_of_parts hRebuild hMainAux (D := a.script) a.arena.unram targetMenu_countable)
    ac.bill ac.isFee hi
  exact Conjectures.Bsd.ArenaTopClean.EdgeBridge.contradictionV_p263 approx
    (hactive m.val m.property.1 m.property.2 T q hq)

end Conjectures.Bsd.ArenaTopClean.FromShaExactSupportsV2
