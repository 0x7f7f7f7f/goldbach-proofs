import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.GaugeAccount

/-!
Copyright (c) 2026 Contributors. Apache-2.0.
Branchwise full plate integrality (`PlateFullFixed`) and `RequestedFullFixed` interfaces
threading `D.emb v br` across `Initial -> Rebuild -> OpsCompact -> OpsMainAux -> AccessV`.
Adapted from openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
-/

noncomputable section

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV2
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaOpsSweetspotV2
open Conjectures.Bsd.ShaOpsExactSupportsFull

open Conjectures.Bsd.ShowCurtain (PlateFullFixed)

namespace Conjectures.Bsd.ArenaTopClean

def AllSlotsFull [TapeTheoryFull] {D : Script} (S : FoldedSqFull D) : Prop :=
  ∀ s : S.menu, PlateFullFixed D (S.slot s)

theorem allSlotsFull [TapeTheoryFull] {D : Script} (S : FoldedSqFull D) : AllSlotsFull S :=
  fun s => S.full s

def RequestedFullFixed [TapeTheoryFull] [FlagTheory.{1}] (D : Script) (M : Menu) : Type 3 :=
  { S : ModelFull D // M ≤ S.menu ∧ AllSlotsFull S.toFoldedSqFull }

class InitialTheoryFullFixed [TapeTheoryFull] [FlagTheory.{1}] : Prop where
  start : ∃ C : ℝ, 1 ≤ C ∧ ∀ (D : Script), scriptInvites D → Room D.S D.n →
    ∃ S : ModelFull D, S.menu = ⊤ ∧ Conjectures.Bsd.ShaWearFixed.GaugeOpening C D S.fee ∧ AllSlotsFull S.toFoldedSqFull

def BlockInitialTheoryFullFixed : Prop :=
  [TapeTheoryFull] → [FlagTheory.{1}] → InitialTheoryFullFixed

class RebuildTheoryFullFixed [TapeTheoryFull] : Prop where
  rebuild {D : Script} (P : PackFull D) (hfull : ∀ n, AllSlotsFull (P.S n)) {M : Menu} (h : P.Fits M) :
    ∃ S : FoldedSqFull D, S.menu = M ∧ Nonempty (P.Transfer S) ∧ AllSlotsFull S

def BlockRebuildTheoryFullFixed : Prop :=
  [TapeTheoryFull] → RebuildTheoryFullFixed

/-- Each full square carries the required branch laws, including after transfer. -/
theorem rebuildTheory_of_full [TapeTheoryFull] (r : RebuildTheoryFullFixed) : RebuildTheoryFull where
  rebuild {D} P {M} h := by
    obtain ⟨S, e, tr, _⟩ := r.rebuild P (fun n => allSlotsFull (P.S n)) h
    exact ⟨S, e, tr⟩

theorem rebuildTheory_to_full [TapeTheoryFull] (r : RebuildTheoryFull) : RebuildTheoryFullFixed where
  rebuild {D} P _ {M} h := by
    obtain ⟨S, e, tr⟩ := r.rebuild P h
    exact ⟨S, e, tr, allSlotsFull S⟩

def BlockOpsCompactFullExact : Prop :=
  [TapeTheoryFull] → [FlagTheory.{1}] → [PriceTheoryExact] → [RebuildTheoryFullFixed] →
  ∀ {D : Script} {p : Nat.Primes} (hp : Unram D.K p) {M : Menu} (_hc : Countable M),
    ∃ need : Set (Fee D), need.Countable ∧
      ∀ m : ℕ → RequestedFullFixed D M,
        (∀ b ∈ need, ∃ C : ℝ, ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ),
          (ModelFullExact.exactSite (m n).val hp M).budget b ≤ C) →
        ∃ m' : RequestedFullFixed D M,
          Nonempty (Ops.Transfer (Filter.hyperfilter ℕ : Filter ℕ)
            (fun n => ModelFullExact.exactSite (m n).val hp M)
            (ModelFullExact.exactSite m'.val hp M))

def BlockOpsMainAuxV2FullExact : Prop :=
  [TapeTheoryFull] → [FlagTheory.{1}] → [PriceTheoryExact] → [RebuildTheoryFullFixed] →
  ∀ {D : Script} {p : Nat.Primes} (hp : Unram D.K p) {M : Menu} (_hc : Countable M),
    let s := fun w : RequestedFullFixed D M => ModelFullExact.exactSite w.val hp M
    (∀ (m : RequestedFullFixed D M) (e : ℕ ↪ ℕ) (d : VPlace D.K p → Chamber)
      (_hd : ∀ v, (d v).On (Set.range e)ᶜ) (r : ℝ),
      let l := (s m).atom d
      ∃ m' : Bool → RequestedFullFixed D M,
        ∃ f : Ops.Comparison (s m) (s ∘ m') l (cut l r),
          (∀ c : VPlace D.K p → Chamber,
            -pair l ((s m).atom (Ops.readdr e c)) ≤
              (∑ i, f.wt i * pair ((s (m' i)).atom c) (f.g i ((s m).atom (Ops.readdr e c)))) -
                size ((s m).atom (Ops.readdr e c)) ^ 2) ∧
          (∀ c : VPlace D.K p → Chamber,
            size ((s m).price (fun v =>
              cadd ((s m).meter.eval (Ops.readdr e c v)) ((s m).meter.eval (d v)))) ^ 2 ≤
              (∑ i, f.wt i * size ((s (m' i)).atom c) ^ 2) + size l ^ 2)) ∧
    (∀ (m : RequestedFullFixed D M) (e : ℕ ↪ ℕ) (x : (s m).X)
      (_hx : (s m).Term (Set.range e)ᶜ x) (r : ℝ),
      let l := (s m).aux x
      ∃ m' : Bool → RequestedFullFixed D M,
        ∃ f : Ops.Comparison (s m) (s ∘ m') l (cut l r),
          ∀ c : VPlace D.K p → Chamber,
            pair x ((s m).atom (Ops.readdr e c)) - pair l ((s m).atom (Ops.readdr e c)) ≤
              (∑ i, f.wt i * pair ((s (m' i)).atom c) (f.g i ((s m).atom (Ops.readdr e c)))) -
                size ((s m).atom (Ops.readdr e c)) ^ 2)

class AccessVFullExact [TapeTheoryFull] [FlagTheory.{1}] [PriceTheoryExact] : Prop where
  activate {u : ParamV} (a : ActDataV u) (kit : Jets.MatrixKitV a) :
    letI : NumberField a.K := a.nf
    letI : IsGalois ℚ a.K := a.gal
    ∃ ac : Conjectures.Bsd.ShaAvActivationPrimer.GaugeAccountV a, ∀ S : ModelFull a.script,
      targetMenu ≤ S.menu → AllSlotsFull S.toFoldedSqFull →
      TensorModel (ModelFullExact.exactSite S a.arena.unram targetMenu) →
      ∀ q : a.arena.Offsets, a.arena.Prepared q →
        ReadyV (ModelFullExact.exactSite S a.arena.unram targetMenu) q ac.bill

def BlockAccessVFullExact : Prop :=
  [TapeTheoryFull] → [FlagTheory.{1}] → [PriceTheoryExact] → AccessVFullExact

end Conjectures.Bsd.ArenaTopClean
