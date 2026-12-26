import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.CabinetFull
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
   and the local BSD closure sources. -/

noncomputable section
namespace Conjectures.Bsd.ShaOpsSweetspotV2

open Filter Topology
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV2
open Conjectures.Bsd.ShaInitialV2.Fixed
open Stage Stage.Obj

def guardFull {D : Script} [TapeTheoryFull] (S : FoldedSqFull D) (s : S.menu)
    (m : Move D.K S.tape.Cut) (u : FinPlace D.K) : (S.slot s).obj.Cut :=
  S.view s m.X ⊔ ((S.slot s).pr {σ | scriptHere D u σ ≠ m.v}).range

def adjustFull {D : Script} [TapeTheoryFull] (S : FoldedSqFull D)
    (B : S.tape.Hist) (s : S.menu) (u : FinPlace D.K)
    (L : ((S.slot s).loc u).Lat) : ((S.slot s).loc u).Lat :=
  List.foldr (fun m M =>
    if u.1 = m.v.1
    then subPart ((S.slot s).red u (guardFull S s m u)) M (boardShift (S.slot s).toBoard u m.d M)
    else M) L B

theorem adjustFull_cons {D : Script} [TapeTheoryFull] (S : FoldedSqFull D)
    (m : Move D.K S.tape.Cut) (B : S.tape.Hist) (s : S.menu)
    (u : FinPlace D.K) (L : ((S.slot s).loc u).Lat) :
    adjustFull S (m :: B) s u L =
      if u.1 = m.v.1
      then subPart ((S.slot s).red u (guardFull S s m u))
             (adjustFull S B s u L) (boardShift (S.slot s).toBoard u m.d (adjustFull S B s u L))
      else adjustFull S B s u L := rfl

theorem adjustFull_fin {D : Script} [TapeTheoryFull] (S : FoldedSqFull D)
    (B : S.tape.Hist) (s : S.menu) :
    ∀ᶠ u in cofinite, ∀ L, adjustFull S B s u L = L := by
  induction B with
  | nil => simp [adjustFull]
  | cons m B ih =>
    filter_upwards [scriptEventually_fst_ne D m.v.1, ih] with u hu he L
    rw [adjustFull_cons, ite_eq_right hu, he]

def basesWithFull {D : Script} [TapeTheoryFull] (S : FoldedSqFull D)
    (B : S.tape.Hist) (s : S.menu) : (S.slot s).Bases :=
  fun u => adjustFull S B s u ((S.slot s).base u)

theorem basesWithFull_fin {D : Script} [TapeTheoryFull] (S : FoldedSqFull D)
    (B : S.tape.Hist) (s : S.menu) :
    ∀ᶠ u in cofinite, basesWithFull S B s u = (S.slot s).base u :=
  (adjustFull_fin S B s).mono fun _ h => h _

def chargedWithFull {D : Script} [TapeTheoryFull] (S : FoldedSqFull D)
    (B : S.tape.Hist) (s : S.menu) (w : ℝ) : S.W.Bundle :=
  ((S.slot s).can w).modify (basesWithFull S B s) (basesWithFull_fin S B s)

open Classical in
def clipsFull {D : Script} [TapeTheoryFull] (S : FoldedSqFull D)
    (B : S.tape.Hist) (s : S.menu) (p : FeeProbe D) : (S.slot s).Bases :=
  fun u => if Conjectures.Bsd.ShaAvCoarseV1.Unram D.K u.1 then basesWithFull S B s u else S.shrink s p u

theorem clipsFull_fin {D : Script} [TapeTheoryFull] (S : FoldedSqFull D)
    (B : S.tape.Hist) (s : S.menu) (p : FeeProbe D) :
    ∀ᶠ u in cofinite, clipsFull S B s p u = (S.slot s).base u := by
  filter_upwards [basesWithFull_fin S B s, S.shrink_fin s p] with u hu hv
  simp only [clipsFull, hu, hv, ite_self]

def clippedFull {D : Script} [TapeTheoryFull] (S : FoldedSqFull D)
    (B : S.tape.Hist) (s : S.menu) (p : FeeProbe D) (w : ℝ) : S.W.Bundle :=
  ((S.slot s).can w).modify (clipsFull S B s p) (clipsFull_fin S B s p)

def prongFull {D : Script} [TapeTheoryFull] (S : FoldedSqFull D)
    (B : S.tape.Hist) (s : S.menu) (p : FeeProbe D) (X : S.tape.Cut) (w : ℝ) : ℝ :=
  (chargedWithFull S B s w).price (S.view s X) -
    (clippedFull S B s p w).price (S.probe s p ⊓ S.view s X)

def potFull {D : Script} [TapeTheoryFull] (S : FoldedSqFull D)
    (B : S.tape.Hist) (s : S.menu) (p : Option (FeeProbe D)) (X : S.tape.Cut) : ℝ :=
  match p with
  | none => (chargedWithFull S B s s.val.width).price (S.view s X) - s.val.nu * S.tape.deg B X
  | some pr =>
    prongFull S B s pr X s.val.width -
      (1 - probeKeepExact pr S.menu s.val) * s.val.nu * S.tape.deg B X

open Classical in
def phiFull {D : Script} [TapeTheoryFull] (S : FoldedSqFull D) (B : S.tape.Hist)
    (f : Fee D) (X : S.tape.Cut) : ℝ :=
  if h : f.Valid S.menu then
    potFull S B ⟨f.slot, h.mem⟩ f.probe X
  else 0

/-! ## 4. Bins, Pack, Lift, Transfer, and `RebuildTheoryFull` -/

structure FoldedValidFull {D : Script} [TapeTheoryFull] (S : FoldedSqFull D)
    (B : S.tape.Hist) : Prop where
  active : B.Active
  fine : B.On S.Fine

structure BinFull {D : Script} [TapeTheoryFull] (S : FoldedSqFull D) where
  H : S.tape.Hist
  lo : S.tape.Cut
  hi : S.tape.Cut
  a : ℝ
  δ : ℝ
  valid : FoldedValidFull S H
  fine_lo : S.Fine lo
  fine_hi : S.Fine hi
  le : lo ≤ hi
  a_nonneg : 0 ≤ a
  δ_nonneg : 0 ≤ δ
  opt_lo : S.tape.Opt H a lo
  opt_hi : S.tape.Opt H (a + δ) hi
  sp : H.On S.tape.Sp
  sp_lo : S.tape.Sp lo
  sp_hi : S.tape.Sp hi

namespace BinFull

variable {D : Script} [TapeTheoryFull] {S : FoldedSqFull D} (b : BinFull S)

structure Respects (e : Gate →* Gate) : Prop where
  inj : Function.Injective e
  stable (g : Gate) : b.H.On (S.tape.Stable (Op.gate (e g)))
  stable_lo (g : Gate) : S.tape.Stable (Op.gate (e g)) b.lo
  stable_hi (g : Gate) : S.tape.Stable (Op.gate (e g)) b.hi

def wt (X : S.tape.Cut) : ℝ := len X - len b.lo
def mass : ℝ := b.wt b.hi

def score (B : S.tape.Hist) (X : S.tape.Cut) : ℝ :=
  S.tape.deg (B ++ b.H) X - S.tape.deg (B ++ b.H) b.lo + b.a * b.wt X

def count (B : S.tape.Hist) (X : S.tape.Cut) (w : ℝ) : ℝ :=
  len (S.tape.sec (B ++ b.H) X (b.a + w)) -
    len (S.tape.sec (B ++ b.H) b.lo (b.a + w))

def value (B : S.tape.Hist) (w : ℝ) : ℝ := b.count B b.hi w

def credit (f : Fee D) : ℝ := phiFull S b.H f b.hi - phiFull S b.H f b.lo

structure Good (X : S.tape.Cut) : Prop where
  lo : b.lo ≤ X
  hi : X ≤ b.hi
  cut : S.Good X

structure Fine (X : S.tape.Cut) : Prop where
  lo : b.lo ≤ X
  hi : X ≤ b.hi
  cut : S.Fine X

structure Valid (B : S.tape.Hist) : Prop where
  active : B.Active
  fine : B.On b.Fine

end BinFull

namespace PackFull

abbrev ultra : Filter ℕ := (hyperfilter ℕ : Filter ℕ)

end PackFull

structure PackFull (D : Script) [TapeTheoryFull] where
  S : ℕ → FoldedSqFull D
  J : ℕ → Type
  finite (n : ℕ) : Fintype (J n)
  bin (n : ℕ) (j : J n) : BinFull (S n)
  e : Gate →* Gate
  respects (n : ℕ) (j : J n) : (bin n j).Respects e
  m : ℝ
  pos : 0 < m
  mass : Tendsto (fun n => ∑ j : J n, letI := finite n; (bin n j).mass) PackFull.ultra (𝓝 m)
  mesh : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in PackFull.ultra, ∀ j : J n, (bin n j).δ ≤ ε

namespace PackFull

variable {D : Script} [TapeTheoryFull] (P : PackFull D)

abbrev I := Σ n : ℕ, P.J n
abbrev b (i : P.I) : BinFull (P.S i.1) := P.bin i.1 i.2
def credits (f : Fee D) (n : ℕ) : ℝ :=
  letI := P.finite n
  ∑ j : P.J n, (P.bin n j).credit f

structure Fits (M : Menu) : Prop where
  sub (n : ℕ) : M ≤ (P.S n).menu
  bound (s : M) : ∃ C : ℝ, ∀ᶠ n in ultra, P.credits (.ordinary s.val) n ≤ C

abbrev Cuts := ∀ i : P.I, (P.S i.1).tape.Cut
def lo : P.Cuts := fun i => (P.b i).lo
def hi : P.Cuts := fun i => (P.b i).hi
abbrev Hist := History D.K P.Cuts
abbrev run (B : P.Hist) (i : P.I) := B.instCut (fun X => X i)

def wt (X : P.Cuts) (n : ℕ) : ℝ :=
  letI := P.finite n
  ∑ j : P.J n, (P.bin n j).wt (X ⟨n, j⟩)
def value (B : P.Hist) (w : ℝ) (n : ℕ) : ℝ :=
  letI := P.finite n
  ∑ j : P.J n, (P.bin n j).value (P.run B ⟨n, j⟩) w
def score (B : P.Hist) (X : P.Cuts) (n : ℕ) : ℝ :=
  letI := P.finite n
  ∑ j : P.J n, (P.bin n j).score (P.run B ⟨n, j⟩) (X ⟨n, j⟩)

def Good (X : P.Cuts) : Prop := ∀ i, (P.b i).Good (X i)

structure Bounded (X : P.Cuts) : Prop where
  fine (i : P.I) : (P.b i).Fine (X i)
  bound : ∃ C : ℝ, ∀ᶠ n in ultra, C ≤ P.score [] X n

structure Valid (B : P.Hist) : Prop where
  active : B.Active
  bounded : B.On P.Bounded

structure Lift (S : Conjectures.Bsd.ShaAvImpossibleV1.SquareFull D) where
  lift : P.Cuts → S.tape.Cut
  len_lift {X : P.Cuts} (h : P.Good X) : Tendsto (P.wt X) ultra (𝓝 (P.m * len (lift X)))
  lift_lo : lift P.lo = ⊥
  lift_hi : lift P.hi = ⊤
  lift_inf {X Y : P.Cuts} (h : P.Good X) (k : P.Good Y) : lift (X ⊓ Y) = lift X ⊓ lift Y
  lift_sup {X Y : P.Cuts} (h : P.Good X) (k : P.Good Y) : lift (X ⊔ Y) = lift X ⊔ lift Y
  lift_gate {X : P.Cuts} (h : P.Good X) (g : Gate) :
    lift (fun i => ((P.S i.1).tape.act (Op.gate (P.e g))).map (X i)) =
      (S.tape.act (Op.gate g)).map (lift X)
  sp {X : P.Cuts} (h : P.Good X) (k : ∀ i, (P.S i.1).tape.Sp (X i)) : S.tape.Sp (lift X)
  deg {X : P.Cuts} (h : P.Bounded X) {B : P.Hist} (k : P.Valid B) :
    ∃ c : ℝ, Tendsto (P.score B X) ultra (𝓝 c) ∧
      c ≤ P.m * S.tape.deg (B.instCut lift) (lift X)
  value {B : P.Hist} (k : P.Valid B) (w : ℝ) :
    Tendsto (P.value B w) ultra (𝓝 (P.m * len (S.tape.sol (B.instCut lift) w)))

structure Transfer (S : FoldedSqFull D) extends P.Lift S.toSquareFull where
  fine {X : P.Cuts} (h : P.Bounded X) : S.Fine (lift X)
  fee {f : Fee D} (h : f.Valid S.menu) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in ultra, P.m * S.fee f ≤ P.credits f n + ε

end PackFull

class RebuildTheoryFull [TapeTheoryFull] : Prop where
  rebuild {D : Script} (P : PackFull D) {M : Menu} (h : P.Fits M) :
    ∃ S : FoldedSqFull D, S.menu = M ∧ Nonempty (P.Transfer S)

/-! ## 5. The 5 Cohesive Sweet-Spot Public Targets (Stitched Directly to `BlockOpsTheoryV2Fixed`) -/

/-- Task 1/4 (`Rebuild/Theory.lean`): bin reconstruction over `FoldedSqFull`. -/
def BlockRebuildTheoryFull : Prop :=
  [TapeTheoryFull] → RebuildTheoryFull


end Conjectures.Bsd.ShaOpsSweetspotV2
