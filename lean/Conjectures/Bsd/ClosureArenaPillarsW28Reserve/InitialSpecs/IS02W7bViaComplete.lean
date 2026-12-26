import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.CabinetFull
import Mathlib
import Conjectures.Bsd.ClosureShaAvImpossibleV1

/-!
p619 Wave W7b (2/4): Verbatim `ViaComplete` (`OAI/NumberTheory/ShaFiniteness/Via/{Theory,Complete}.lean`),
directly anchored on merged `Conjectures.Bsd.ShaAvImpossibleV1.{ScoreScale,CabinetFull,SquareFull,StagePortal,Menu,Fee}`
(zero `p283`, zero `scriptG`/`scriptRdLog`, zero hand-summarized structs).

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaInitialV2.W7b

open Filter
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR

variable {I : Type} {D : Script}

abbrev requestAt {A : I → CabinetFull D} {M : Menu}
    (h : ∀ i, M ≤ (A i).menu) (t : M) (i : I) : (A i).menu :=
  ⟨t.val, h i t.prop⟩

/-- Score-scale fit condition for a family of cabinets (verbatim `ScoreScale.FitsCabinet`). -/
structure FitsCabinet (s : ScoreScale I) (A : I → CabinetFull D) (M : Menu) : Prop where
  sub : ∀ i, M ≤ (A i).menu
  reads_V (w : ℝ) : s.Reads (fun i => ((A i).V w).obj.vol) (max w 0)
  reads_slot (t : M) :
    s.Reads (fun i => ((A i).slot (requestAt sub t i)).obj.vol) t.val.width
  fee_bound (t : M) : s.Bound (fun i => (A i).ordinary (requestAt sub t i))
  surj (t : M) : ∃ w : ℝ, ∀ᶠ i in s.filter, Function.Surjective ((A i).ev (requestAt sub t i) w)

/-- CabinetFull portal transferring a family of cabinets into a limit `SquareFull`
(verbatim `ShaFiniteness.CabinetPortal`). -/
structure CabinetPortal (s : ScoreScale I) (A : I → CabinetFull D)
    (S : Conjectures.Bsd.ShaAvImpossibleV1.SquareFull D) where
  sub : ∀ i, S.menu ≤ (A i).menu
  cold : StagePortal s (fun i => (A i).W.C) S.W.C
  vLink (w : ℝ) : cold.Link (fun i => ((A i).V w).obj) (S.V w).obj
  sLink (t : S.menu) : cold.Link (fun i => ((A i).slot (requestAt sub t i)).obj) (S.slot t).obj
  map_ev (t : S.menu) (w : ℝ) :
    (vLink w).map (sLink t) (fun i => (A i).ev (requestAt sub t i) w) = S.ev t w
  map_send (T : D.R) (w w' : ℝ) :
    (vLink w).map (vLink w') (fun i => (A i).send T w w') = S.send T w w'
  map_act (t : S.menu) (T : D.Bop) :
    (sLink t).map (sLink t) (fun i => ((A i).slot (requestAt sub t i)).act T) =
      (S.slot t).act T
  map_res (t r : S.menu) :
    (sLink t).map (sLink r) (fun i => (A i).res (requestAt sub t i) (requestAt sub r i)) =
      S.res t r
  neutral (w : ℝ) (X : ∀ i, ((A i).V w).obj.Cut) :
    (∀ᶠ i in s.filter, ((A i).V w).Neutral (X i)) → (S.V w).Neutral ((vLink w).cut X)
  cal (t : S.menu) (X : ∀ i, ((A i).slot (requestAt sub t i)).obj.Cut) :
    (∀ᶠ i in s.filter, ((A i).slot (requestAt sub t i)).Cal (X i)) →
      (S.slot t).Cal ((sLink t).cut X)
  fee_le {f : Fee D} {b : ℝ} :
    f.Valid S.menu → s.Reads (fun i => (A i).fee f) b → S.fee f ≤ b

/-- Verbatim `ShaFiniteness.CabinetPortalTheory`. -/
class CabinetPortalTheory : Prop where
  create {I : Type} {D : Script} {s : ScoreScale I} {A : I → CabinetFull D} {M : Menu} :
    s.Free → FitsCabinet s A M →
    ∃ S : Conjectures.Bsd.ShaAvImpossibleV1.SquareFull D,
      S.menu = M ∧ Nonempty (CabinetPortal s A S)

/-- Target proposition export for `ViaComplete`. -/
def BlockViaComplete : Prop := CabinetPortalTheory

end Conjectures.Bsd.ShaInitialV2.W7b
