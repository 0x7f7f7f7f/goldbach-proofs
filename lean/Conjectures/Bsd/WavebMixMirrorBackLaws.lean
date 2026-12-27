import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

open Conjectures.Bsd
open Conjectures.Bsd.MegaC14C15
open scoped Quaternion

theorem Conjectures.Bsd.WavebMixMirrorBackLaws :
    ((∀ {C : Conjectures.Bsd.SeedC03.Sheet} (m : Conjectures.Bsd.MegaC14C15.Sheet.Mirror C) (h : Conjectures.Bsd.MegaC14C15.Sheet.Mirror.Laws m) (X Y : C.Ob) (f g : C.Arr) (U : C.Cut) (V : m.cat.Cut), m.ob 0 = 0 ∧ m.ob (Conjectures.Bsd.SeedC03.Sheet.Ob.plus X Y) = Conjectures.Bsd.SeedC03.Sheet.Ob.plus (m.ob X) (m.ob Y) ∧ m.arr X.id = (m.ob X).id ∧ m.perp X U ≤ (m.ob X).full ∧ m.orth X V ≤ X.full ∧ m.perp X (m.orth X V) = V ⊓ (m.ob X).full ∧ m.orth X (m.perp X U) = U ⊓ X.full ∧ Antitone (m.perp X) ∧ Antitone (m.orth X) ∧ (f.tgt = g.src → m.arr (Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp (m.arr f) (m.arr g)) ∧ (Conjectures.Bsd.SeedC03.Sheet.Arr.Par f g → m.arr (f + g) = m.arr f + m.arr g)) ∧ (∀ [Conjectures.Bsd.MegaC14C15.Sheet.MirrorExists] (C : Conjectures.Bsd.SeedC03.Sheet), ∃ m : Conjectures.Bsd.MegaC14C15.Sheet.Mirror C, m.Laws) ∧ ∀ [Conjectures.Bsd.MegaC14C15.Sheet.BackAPI] (C : Conjectures.Bsd.SeedC03.Sheet) (X : C.Ob) (f : C.Arr), (Conjectures.Bsd.MegaC14C15.Sheet.backKit C).Laws ∧ Conjectures.Bsd.MegaC14C15.Sheet.Back C = (Conjectures.Bsd.MegaC14C15.Sheet.backKit C).cat ∧ Conjectures.Bsd.MegaC14C15.Sheet.obBack X = (Conjectures.Bsd.MegaC14C15.Sheet.backKit C).ob X ∧ Conjectures.Bsd.MegaC14C15.Sheet.obFront (Conjectures.Bsd.MegaC14C15.Sheet.obBack X) = X ∧ Conjectures.Bsd.MegaC14C15.Sheet.arrBack f = (Conjectures.Bsd.MegaC14C15.Sheet.backKit C).arr f ∧ Conjectures.Bsd.MegaC14C15.Sheet.arrFront (Conjectures.Bsd.MegaC14C15.Sheet.arrBack f) = f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro C m h X Y f g U V
    exact ⟨h.ob_zero, h.ob_plus X Y, h.arr_id X, h.perp_le X U,
      h.orth_le X V, h.perp_orth X V, h.orth_perp X U, h.perp_anti X,
      h.orth_anti X, fun he => h.arr_comp he, fun hp => h.arr_add hp⟩
  · intro _ C
    exact Sheet.MirrorExists.mirror C
  · intro _ C X f
    exact ⟨Sheet.BackAPI.laws C, rfl, rfl,
      Equiv.symm_apply_apply _ X, rfl, Equiv.symm_apply_apply _ f⟩
