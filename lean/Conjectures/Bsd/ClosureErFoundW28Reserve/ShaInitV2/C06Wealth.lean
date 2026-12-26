import Conjectures.Bsd.ClosureShaInitialV2.W2cHxCore
import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.C06RichSupply

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- CUT6. Rich/Wealth.lean and HX/{Object,Sub}.lean. Full interface over the patched W2c.
   Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/
noncomputable section
namespace Conjectures.Bsd.ShaInitialV2.W2
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Filter GermKit

universe u
theorem Cut6.legal_iff {I : Obj.{0}} {α : I → Type u} {S : Space} [∀ i, Law (α i) S]
    {x : ∀ i, α i} : Legal x ↔ LegalFam x := by
  constructor
  · intro h P r
    exact h P P (iid P.obj) (ieval r) ⟨_,rfl⟩
  · intro h P Q r t ht
    obtain ⟨t,rfl⟩ := ht
    exact h Q t

namespace HX.HXSys
variable {G : W1.Scale} {κ : Sig G} {C : HXSys G κ} {I : NSA.Obj.{0}}

instance (priority := low) instCut6ObjLaw :
    Law C.Obj (κ.wireSpace.cut6Prod (C.zoneSpace.cut6Prod C.zoneSpace)) :=
  ⟨fun X => (Law.code X.wire,Law.code X.num,Law.code X.den)⟩

instance (priority := low) instCut6SubspaceLaw {X : C.Obj} : Law X.Sub C.zoneSpace :=
  ⟨fun U => Law.code U.zone⟩

theorem legal_obj_iff {X : I → C.Obj} : Legal X ↔ LegalObj X := by
  rw [Cut6.legal_iff]
  exact ⟨fun h => ⟨fun P r => (h P r).1, fun P r => (h P r).2.1, fun P r => (h P r).2.2⟩,
    fun h P r => ⟨h.wire P r,h.num P r,h.den P r⟩⟩

def rzoneSpace (C : HXSys G κ) : RSpace where
  carrier := Σ a, C.Zone a
  live x := Petit (fun i => (x i).1) ∧ (C.Wealth → C.rplot (fun i => (x i).2))
  pull f h hf := ⟨h.1.pull f hf, fun w => Wealth.pull f h.1 (h.2 w) hf⟩
  split p x A B f z hf hz hs hl hr h k :=
    have l := Petit.split (x := fun i => (x i).1) p hf hz hs hl hr h.1 k.1
    ⟨l, fun w => Wealth.split p A B f z hf hz hs hl hr l (h.2 w) (k.2 w)⟩

instance {a} : RLaw (C.Zone a) C.rzoneSpace := ⟨fun x => ⟨_,x⟩⟩

theorem rich_zone_iff [w : C.Wealth] {a : I → κ.Wire} {x : ∀ i, C.Zone (a i)} :
    Richly x ↔ Petit a ∧ C.rplot x := by
  refine ⟨fun h => ⟨h.live.1,h.live.2 w⟩, fun h => ⟨?_,h.1,fun _ => h.2⟩⟩
  intro P r
  have hr : IsInternal (ieval r) := ⟨_,rfl⟩
  have l := h.1.pull (ieval r) hr
  have e := (Wealth.probe (C := C) (P := P) (x := fun i => x (r i)) l.legal).mp
    (Wealth.pull _ h.1 h.2 hr)
  exact LegalFam.plot (P := P) e

instance {X : C.Obj} : RLaw X.Sub C.rzoneSpace := RLaw.pull Obj.Sub.zone

theorem rich_sub_iff {X : I → C.Obj} {x : ∀ i, (X i).Sub} :
    Richly x ↔ Richly (fun i => (x i).zone) :=
  ⟨fun h => ⟨h.legal,h.live⟩, fun h => ⟨h.legal,h.live⟩⟩

theorem richSub_iff [C.Wealth] {X : I → C.Obj} {x : ∀ i, (X i).Sub} :
    RichSub C x ↔ Richly x := by
  rw [rich_sub_iff, rich_zone_iff]
  exact ⟨fun h => ⟨h.petit,h.plot⟩,fun h => ⟨h.1,h.2⟩⟩

theorem subMinted_iff [C.Wealth] {X : I → C.Obj} :
    SubMinted X ↔ Minted (fun i => (X i).Sub) := by
  constructor
  · rintro ⟨m⟩
    exact ⟨{ T := m.T
             ne := m.ne
             get := m.get
             rich := fun f t hf ht => richSub_iff.mp (m.rich f t hf ht)
             surj := m.surj
             lift := fun f x hf hx => m.lift f x hf (richSub_iff.mpr hx) }⟩
  · rintro ⟨m⟩
    exact ⟨{ T := m.T
             ne := m.ne
             get := m.get
             rich := fun f t hf ht => richSub_iff.mpr (m.rich f t hf ht)
             surj := m.surj
             lift := fun f x hf hx => m.lift f x hf (richSub_iff.mp hx) }⟩

theorem minted_sub [C.FullStock] {I : NSA.Obj.{0}} [it : Testable I] (X : I → C.Obj)
    (h : Legal X) : Minted (fun i => (X i).Sub) :=
  subMinted_iff.mp (FullStock.minted (P := ⟨I,it⟩) X (legal_obj_iff.mp h))

theorem stocked_sub [C.FullStock] {I : NSA.Obj.{0}} [Testable I] (X : I → C.Obj)
    (h : Legal X) : Stocked (fun i => (X i).Sub) :=
  (minted_sub X h).stocked

end HX.HXSys

end Conjectures.Bsd.ShaInitialV2.W2
