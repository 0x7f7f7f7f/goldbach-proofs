import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.CabinetFull
import Conjectures.Bsd.ClosureShaInitialV2.W6_ShowTheoryUpstream
import Conjectures.Bsd.ClosureShaInitialV2.W5WearAndPlans
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
   and the local BSD closure sources. -/

noncomputable section
namespace Conjectures.Bsd.ShaInitialV2.W5
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
def ThinBoundFull {D : Script} (S : ShaAvImpossibleV1.SquareFull D) (C : ℝ) : Prop :=
  ∀ {s : Stamp}, CoreStamp s → ∀ t : S.menu, t.val.Thin s → S.toCabinetFull.ordinary t ≤ C * s.t

end Conjectures.Bsd.ShaInitialV2.W5

namespace Conjectures.Bsd.ShaInitialV2.W6

open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1

section ShowSection
variable {D : Script} (S : SquareFull D)

/-- Verbatim upstream `SquareFull.Show` (`OAI/NumberTheory/ShaFiniteness/Initial/Show.lean`).
Restores `hl : StampTiles t a (a * u.1.val) (l.map Subtype.val)` verbatim — NEVER weakened!
Named `ShowUpstreamFull` so it never collides with refuted `ClosureShaAvImpossibleV1.SquareFull.Show`. -/
structure ShowUpstreamFull : Prop where
  all (s : Stamp) : s ∈ S.menu
  shell (T : TapeFull S) (hT : T.Valid) (u : FinPlace D.K)
      {l : List S.menu} {a t : ℝ} (ha : 0 < a)
      (hl : StampTiles t a (a * u.1.val) (l.map Subtype.val))
      {d : ℝ} (hd : 0 < d) (h : d < t * Real.log u.1.val) :
    ∃ r : ℝ, 0 < r ∧ ∀ w : ℝ, d ≤ w → ∀ x ∈ (S.V w).base u,
      (∀ s ∈ l, (S.V w).hot ((S.slot s).can w) (S.ev s w) u x ∈ ((S.slot s).base u).down r) →
      (S.V w).hot (S.V d) (T.digit u.1 d w) u x ∈ ((S.V d).base u).down r
  radial (X : S.Sections) (br : D.Br) {r : ℝ}
      (hl : ∀ s, len ((S.slot s).branch br (SquareFull.scene S X s)) = s.val.width * r)
      (hs : ∀ s, (S.slot s).Stable ((S.slot s).branch br (SquareFull.scene S X s))) :
    ∀ s, (S.slot s).Cal ((S.slot s).branch br (SquareFull.scene S X s))
  upper : ∃ C : ℝ, 0 < C ∧ ∀ (s : S.menu) (w : ℝ),
    ((S.slot s).can w).mass ≤ w * s.val.nu + C * s.val.t ^ 2 / s.val.a
  lens (u : FinPlace D.K) (s t : S.menu)
      (ha : s.val.a ≤ u.1.val * t.val.a)
      (hb : u.1.val * t.val.b ≤ s.val.b)
      (ht : t.val.t ≤ s.val.t) {w : ℝ} (hw : 0 ≤ w) :
    ∀ x ∈ (S.V w).base u, (S.V w).hot ((S.slot s).can w) (S.ev s w) u x = 0 →
      (S.V w).hot ((S.slot t).can w) (S.ev t w) u x ∈ ((S.slot t).base u).down
        ((s.val.t - t.val.t) * Real.log u.1.val / (u.1.val * t.val.b))
  joint {n : ℕ} (s : Fin n → S.menu)
      (h : Pairwise (fun i j => (s i).val.Apart (s j).val))
      {w : ℝ} (hw : w = ∑ i, (s i).val.width) :
    ∀ x, (∀ i, S.ev (s i) w x = 0) → x = 0

end ShowSection

end Conjectures.Bsd.ShaInitialV2.W6
