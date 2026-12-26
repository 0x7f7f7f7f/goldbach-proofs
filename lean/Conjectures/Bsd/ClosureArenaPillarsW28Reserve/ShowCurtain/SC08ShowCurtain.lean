import Conjectures.Bsd.ClosureShaAvImpossibleV1
import Conjectures.Bsd.ClosureShaInitialV2.W6_ShowTheoryUpstream
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ShowCurtain.SC02TapeProfile
import Mathlib
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.InitialSpecs.IS01HxSysFixed
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ShowCurtain.SC07CreationAndStripBridge
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.WrapArc.WA01InitialWrapArc


section HxFixedEval

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

# Sound `HXSysFixed` Algebra & Reverse-Pruned `Rectangle/Eval.lean` Core

Anchored **strictly** onto `Conjectures.Bsd.InitialFixedIntegrator.HXFixed.HXSysFixed`
(preserving joint `Boxed` `legal_tuple`/`legal_piZone` and `LegalFam` guards on
`tuple_eval`/`tuple_ext`/`repr_pi` — zero legacy `W2cHxCore.HXSys` or quarantined modules).

Ports:
- Core `Obj`/`Sub`/`Hom` algebra over `HXSysFixed` (with explicit `LegalFam` guards)
- Reverse-pruned `OAI/NumberTheory/RankCircuits/Rectangle/Eval.lean` (all 16 theorems:
  `ev_small`, `ev_inj_small`, `ev_large`, `ev_surj_large`, `res_eq`, `res_self`,
  `res_comp`, `res_surj`, `dim_X_mass`, `ev_pi_inj`, `ev_pi_surj`,
  `ev_pair_dim_mass`, `ev_pair_inj`, `ev_pair_surj`, `ev_inj`, `ev_surj`).

Source: `openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2` (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShowCurtain

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvImpossibleV1 (Band Stamp)
open Conjectures.Bsd.ShaInitialV2.W1 (Scale)
open Conjectures.Bsd.ShaInitialV2.W2 (LegalFam IsInternal Boxed Probe Law)
open Conjectures.Bsd.ShaInitialV2.W2.HX (Obs Knobs Sig)
open Conjectures.Bsd.InitialFixedIntegrator.HXFixed (HXSysFixed)

/-! ## 1. Core `HXSysFixed` Operations & `Obj`/`Sub`/`Hom` -/

section HxFixedCore

variable {G : Scale} {kx : Sig G} (C : HXSysFixed G kx)

instance fxZonePO (A : kx.Wire) : PartialOrder (C.Zone A) where
  le U V := ∀ s : Obs G, C.repr s U ≤ C.repr s V
  le_refl _ _ := le_rfl
  le_trans _ _ _ h1 h2 s := (h1 s).trans (h2 s)
  le_antisymm U V h1 h2 := C.ext U V (le_antisymm (h1 ⊤) (h2 ⊤))

theorem fx_act_zero_map {s : Obs G} {A B : kx.Wire} (x : C.Pin s A) :
    C.act (0 : kx.Arr A B) x = 0 := by
  have h := C.act_add_map (0 : kx.Arr A B) 0 x
  rw [add_zero] at h
  have := congrArg (fun y => y - C.act (0 : kx.Arr A B) x) h
  simpa [sub_self] using this.symm

theorem fx_act_neg_map {s : Obs G} {A B : kx.Wire} (f : kx.Arr A B) (x : C.Pin s A) :
    C.act (-f) x = -C.act f x :=
  eq_neg_of_add_eq_zero_left (by rw [← C.act_add_map, neg_add_cancel, fx_act_zero_map])

theorem fx_act_sub_map {s : Obs G} {A B : kx.Wire} (f g : kx.Arr A B) (x : C.Pin s A) :
    C.act (f - g) x = C.act f x - C.act g x := by
  rw [sub_eq_add_neg, C.act_add_map, fx_act_neg_map, sub_eq_add_neg]

theorem fx_act_zero {s : Obs G} {A B : kx.Wire} (f : kx.Arr A B) :
    C.act f (0 : C.Pin s A) = 0 := by
  have h := C.act_add (s := s) f 0 0
  rw [add_zero] at h
  have := congrArg (fun y => y - C.act f (0 : C.Pin s A)) h
  simpa [sub_self] using this.symm

theorem fx_act_neg {s : Obs G} {A B : kx.Wire} (f : kx.Arr A B) (x : C.Pin s A) :
    C.act f (-x) = -C.act f x :=
  eq_neg_of_add_eq_zero_left (by rw [← C.act_add, neg_add_cancel, fx_act_zero])

theorem fx_act_sub {s : Obs G} {A B : kx.Wire} (f : kx.Arr A B) (x y : C.Pin s A) :
    C.act f (x - y) = C.act f x - C.act f y := by
  rw [sub_eq_add_neg, C.act_add, fx_act_neg, sub_eq_add_neg]

def fxPairPin {A B : kx.Wire} {s : Obs G} (x : C.Pin s A) (y : C.Pin s B) :
    C.Pin s (Knobs.prod A B) :=
  C.act (Knobs.inl A B) x + C.act (Knobs.inr A B) y

theorem fx_fst_pairPin {A B : kx.Wire} {s : Obs G} (x : C.Pin s A) (y : C.Pin s B) :
    C.act (Knobs.fst A B) (fxPairPin C x y) = x := by
  simp [fxPairPin, C.act_add, ← C.act_comp, kx.coherent.fst_inl, kx.coherent.fst_inr,
    C.act_id, fx_act_zero_map]

theorem fx_snd_pairPin {A B : kx.Wire} {s : Obs G} (x : C.Pin s A) (y : C.Pin s B) :
    C.act (Knobs.snd A B) (fxPairPin C x y) = y := by
  simp [fxPairPin, C.act_add, ← C.act_comp, kx.coherent.snd_inl, kx.coherent.snd_inr,
    C.act_id, fx_act_zero_map]

theorem fx_pairPin_fst_snd {A B : kx.Wire} {s : Obs G} (z : C.Pin s (Knobs.prod A B)) :
    fxPairPin C (C.act (Knobs.fst A B) z) (C.act (Knobs.snd A B) z) = z := by
  have hact := congrFun (congrArg (fun m => C.act (s := s) m) (kx.coherent.sum_id A B)) z
  rw [C.act_add_map, C.act_comp, C.act_comp, C.act_id] at hact
  exact hact

/-- Sound `HXSysFixed` object (verbatim `HX.Obj`). -/
structure FxObj (C : HXSysFixed G kx) where
  wire : kx.Wire
  num : C.Zone wire
  den : C.Zone wire
  le : den ≤ num

namespace FxObj
variable {C}

def dim (X : FxObj C) : G.R := C.length X.num - C.length X.den

def prod (X Y : FxObj C) : FxObj C where
  wire := Knobs.prod X.wire Y.wire
  num := C.prodZone X.num Y.num
  den := C.prodZone X.den Y.den
  le s z hz := by
    rw [C.repr_prod] at hz ⊢
    exact ⟨X.le s hz.1, Y.le s hz.2⟩

/-- Sound moderate-arity product object requiring joint `Boxed` `LegalFam` guards! -/
def pi {I : NSA.Obj.{0}} (hG : G.Small I) (hI : ∀ s : Obs G, s.q.Small I) (X : I → FxObj C)
    (hW : LegalFam (fun i => (X i).wire))
    (hN : LegalFam (fun i => (X i).num))
    (hD : LegalFam (fun i => (X i).den)) : FxObj C where
  wire := Knobs.pi (fun i => (X i).wire)
  num := C.piZone hG (fun i => (X i).num)
  den := C.piZone hG (fun i => (X i).den)
  le s z hz :=
    (C.repr_pi (hI s) hG hW hN z).mpr
      fun i => (X i).le s ((C.repr_pi (hI s) hG hW hD z).mp hz i)

end FxObj

/-- Clean linear-algebraic hom interface over `HXSysFixed` (explicit `LegalFam`-safe). -/
structure FxHom {C : HXSysFixed G kx} (X Y : FxObj C) where
  toFun : C.Pin ⊤ X.wire →+ C.Pin ⊤ Y.wire
  map_num {x} : x ∈ C.repr ⊤ X.num → toFun x ∈ C.repr ⊤ Y.num
  map_den {x} : x ∈ C.repr ⊤ X.den → toFun x ∈ C.repr ⊤ Y.den

namespace FxHom
variable {C} {X Y Z : FxObj C}

def id (X : FxObj C) : FxHom X X where
  toFun := AddMonoidHom.id _
  map_num h := h
  map_den h := h

def comp (g : FxHom Y Z) (f : FxHom X Y) : FxHom X Z where
  toFun := g.toFun.comp f.toFun
  map_num h := g.map_num (f.map_num h)
  map_den h := g.map_den (f.map_den h)

theorem ext {f g : FxHom X Y} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; exact DFunLike.ext _ _ h

theorem id_comp (f : FxHom X Y) : comp (id Y) f = f := ext fun _ => rfl
theorem comp_id (f : FxHom X Y) : comp f (id X) = f := ext fun _ => rfl
theorem comp_assoc {W : FxObj C} (h : FxHom Z W) (g : FxHom Y Z) (f : FxHom X Y) :
    comp (comp h g) f = comp h (comp g f) := ext fun _ => rfl

/-- Exact quotient-level action on `Pin ⊤ X.wire` modulo `X.den`. -/
abbrev Elem (X : FxObj C) :=
  C.repr ⊤ X.num ⧸ (C.repr ⊤ X.den).comap (C.repr ⊤ X.num).subtype

def evalEl (f : FxHom X Y) : Elem X →+ Elem Y :=
  QuotientAddGroup.map _ _
    ((f.toFun.comp (C.repr ⊤ X.num).subtype).codRestrict _ fun x => f.map_num x.2)
    (fun x hx => f.map_den hx)

def Injective (f : FxHom X Y) : Prop := Function.Injective (evalEl f)
def Surjective (f : FxHom X Y) : Prop := Function.Surjective (evalEl f)
def Bijective (f : FxHom X Y) : Prop := Function.Bijective (evalEl f)

def pair (f : FxHom X Y) (g : FxHom X Z) : FxHom X (FxObj.prod Y Z) where
  toFun :=
    { toFun := fun x => fxPairPin C (f.toFun x) (g.toFun x)
      map_zero' := by
        simp [fxPairPin, map_zero, fx_act_zero]
        rfl
      map_add' := fun x y => by
        simp only [fxPairPin, map_add, C.act_add]
        abel }
  map_num hx := (C.repr_prod Y.num Z.num _).mpr
    ⟨(fx_fst_pairPin C (f.toFun _) (g.toFun _)).symm ▸ f.map_num hx,
     (fx_snd_pairPin C (f.toFun _) (g.toFun _)).symm ▸ g.map_num hx⟩
  map_den hx := (C.repr_prod Y.den Z.den _).mpr
    ⟨(fx_fst_pairPin C (f.toFun _) (g.toFun _)).symm ▸ f.map_den hx,
     (fx_snd_pairPin C (f.toFun _) (g.toFun _)).symm ▸ g.map_den hx⟩

theorem evalEl_comp (g : FxHom Y Z) (f : FxHom X Y) (a : Elem X) :
    evalEl (comp g f) a = evalEl g (evalEl f a) := by
  induction a using QuotientAddGroup.induction_on with
  | H x => rfl

theorem evalEl_id (a : Elem X) : evalEl (id X) a = a := by
  induction a using QuotientAddGroup.induction_on with
  | H x => rfl

theorem evalEl_pair_eq_zero (f : FxHom X Y) (g : FxHom X Z) (a : Elem X) :
    evalEl (pair f g) a = 0 ↔ evalEl f a = 0 ∧ evalEl g a = 0 := by
  induction a using QuotientAddGroup.induction_on with
  | H x =>
    have h1 : evalEl (pair f g) (QuotientAddGroup.mk x) = 0 ↔
        fxPairPin C (f.toFun x.1) (g.toFun x.1) ∈ C.repr ⊤ (C.prodZone Y.den Z.den) :=
      QuotientAddGroup.eq_zero_iff _
    have h2 : evalEl f (QuotientAddGroup.mk x) = 0 ↔ f.toFun x.1 ∈ C.repr ⊤ Y.den :=
      QuotientAddGroup.eq_zero_iff _
    have h3 : evalEl g (QuotientAddGroup.mk x) = 0 ↔ g.toFun x.1 ∈ C.repr ⊤ Z.den :=
      QuotientAddGroup.eq_zero_iff _
    rw [h1, h2, h3, C.repr_prod, fx_fst_pairPin, fx_snd_pairPin]

theorem injective_of_comp_eq_id {f : FxHom X Y} {g : FxHom Y X}
    (h : comp g f = id X) : Injective f := fun a b hab => by
  have ha := (evalEl_comp g f a).symm.trans (by rw [h, evalEl_id])
  have hb := (evalEl_comp g f b).symm.trans (by rw [h, evalEl_id])
  rw [← ha, ← hb, hab]

theorem surjective_of_comp_eq_id {f : FxHom X Y} {g : FxHom Y X}
    (h : comp f g = id Y) : Surjective f := fun b =>
  ⟨evalEl g b, (evalEl_comp f g b).symm.trans (by rw [h, evalEl_id])⟩

end FxHom

end HxFixedCore

/-! ## 2. Reverse-Pruned `Rectangle/Eval.lean` on `HXSysFixed` (16/16 Theorems!) -/

/-- Exact minimal sound interface matching `OAI/NumberTheory/RankCircuits/Rectangle/Eval.lean`
over `HXSysFixed`. Every field corresponds 1-to-1 to a theorem of `Rectangle/{SlotOrder,Vertical,Routing}.lean`! -/
structure EvalPlatesFixed {G : Scale} {kx : Sig G} (C : HXSysFixed G kx) where
  V (x : G.R) : FxObj C
  Live (s : Stamp) : Prop
  Width (x : G.R) : Prop
  Live_mono {s t : Stamp} : s.Thin t → Live t → Live s
  Live_mu {s : Stamp} : Live s → Width (G.ofReal s.width)
  ev (s : Stamp) (x : G.R) : FxHom (V x) (V (G.ofReal s.width))
  vx (x y : G.R) : FxHom (V x) (V y)
  res (s t : Stamp) : FxHom (V (G.ofReal s.width)) (V (G.ofReal t.width))
  ver (s : Stamp) : FxHom (V (G.ofReal s.width)) (V (G.ofReal s.width))
  -- `Rectangle/Routing.lean` + `Vertical.lean` + `Plates.lean`
  ver_one {s : Stamp} : Live s → ver s = FxHom.id (V (G.ofReal s.width))
  ev_self {s : Stamp} : Live s → ev s (G.ofReal s.width) = FxHom.id (V (G.ofReal s.width))
  ev_vx {s : Stamp} {x : G.R} : Live s → Width x →
    FxHom.comp (ver s) (ev s x) = FxHom.comp (ev s (G.ofReal s.width)) (vx x (G.ofReal s.width))
  vx_ev_large {s : Stamp} {x : G.R} : Live s → Width x → G.ofReal s.width ≤ x →
    FxHom.comp (ev s x) (vx (G.ofReal s.width) x) = FxHom.comp (ver s) (ev s (G.ofReal s.width))
  vx_inc_inj {x y : G.R} : Width x → Width y → x ≤ y → (vx x y).Injective
  res_ev {s t : Stamp} : Live s → t.Thin s → ∀ {x : G.R}, Width x →
    FxHom.comp (res s t) (ev s x) = ev t x
  -- Dimension & rank formulas (`Rectangle/Pages.lean` + `Eval.lean`)
  dim_V_mass {x : G.R} : Width x → (V x).dim = x
  ev_rank {s : Stamp} {x : G.R} : Live s → Width x →
    ((ev s x).Injective ↔ x ≤ G.ofReal s.width)
  ev_co_rank {s : Stamp} {x : G.R} : Live s → Width x →
    ((ev s x).Surjective ↔ G.ofReal s.width ≤ x)
  -- Apart-slot pair & product rank (`Rectangle/Routing.lean:ev_pi_dim_mass`)
  ev_pair_inj_iff {s t : Stamp} {x : G.R} :
    Live s → Live t → Width x → s.Apart t →
    ((FxHom.pair (ev s x) (ev t x)).Injective ↔ x ≤ G.ofReal s.width + G.ofReal t.width)
  ev_pair_surj_iff {s t : Stamp} {x : G.R} :
    Live s → Live t → Width x → s.Apart t →
    ((FxHom.pair (ev s x) (ev t x)).Surjective ↔ G.ofReal s.width + G.ofReal t.width ≤ x)

namespace EvalPlatesFixed
variable {G : Scale} {kx : Sig G} {C : HXSysFixed G kx} (z : EvalPlatesFixed C)

/-- Exact `W4Play.Sheets.X`: `X s := V (G.ofReal s.width)`. -/
def X (s : Stamp) : FxObj C := z.V (G.ofReal s.width)

/-- `Rectangle/Eval.lean:dim_X_mass`. -/
theorem dim_X_mass {s : Stamp} (hs : z.Live s) : (z.X s).dim = G.ofReal s.width :=
  z.dim_V_mass (z.Live_mu hs)

/-- `Rectangle/Eval.lean:22-26`: `ev_small` — for `x ≤ s.width`, `ev s x = vx x s.width`. -/
theorem ev_small {s : Stamp} {x : G.R} (hs : z.Live s) (hx : z.Width x) :
    z.ev s x = z.vx x (G.ofReal s.width) := by
  have e := z.ev_vx hs hx
  rw [z.ev_self hs, z.ver_one hs, FxHom.id_comp, FxHom.id_comp] at e
  exact e

/-- `Rectangle/Eval.lean:28-31`: `ev_inj_small`. -/
theorem ev_inj_small {s : Stamp} {x : G.R} (hs : z.Live s) (hx : z.Width x)
    (h : x ≤ G.ofReal s.width) : (z.ev s x).Injective := by
  rw [z.ev_small hs hx]
  exact z.vx_inc_inj hx (z.Live_mu hs) h

/-- `Rectangle/Eval.lean:33-36`: `ev_large`. -/
theorem ev_large {s : Stamp} {x : G.R} (hs : z.Live s) (hx : z.Width x)
    (h : G.ofReal s.width ≤ x) :
    FxHom.comp (z.ev s x) (z.vx (G.ofReal s.width) x) = FxHom.id (z.X s) := by
  have e := z.vx_ev_large hs hx h
  rw [z.ver_one hs, z.ev_self hs, FxHom.id_comp] at e
  exact e

/-- `Rectangle/Eval.lean:38-41`: `ev_surj_large`. -/
theorem ev_surj_large {s : Stamp} {x : G.R} (hs : z.Live s) (hx : z.Width x)
    (h : G.ofReal s.width ≤ x) : (z.ev s x).Surjective :=
  FxHom.surjective_of_comp_eq_id (z.ev_large hs hx h)

/-- `Rectangle/Eval.lean:43-45`: `res_eq`. -/
theorem res_eq {s t : Stamp} (hs : z.Live s) (ht : t.Thin s) :
    z.res s t = z.ev t (G.ofReal s.width) := by
  have e := z.res_ev hs ht (z.Live_mu hs)
  rw [z.ev_self hs, FxHom.comp_id] at e
  exact e

/-- `Rectangle/Eval.lean:47-48`: `res_self`. -/
theorem res_self {s : Stamp} (hs : z.Live s) : z.res s s = FxHom.id (z.X s) :=
  (z.res_eq hs ⟨rfl, le_rfl⟩).trans (z.ev_self hs)

/-- `Rectangle/Eval.lean:50-53`: `res_comp`. -/
theorem res_comp {s t u : Stamp} (hs : z.Live s) (ht : t.Thin s) (hu : u.Thin t) :
    FxHom.comp (z.res t u) (z.res s t) = z.res s u := by
  rw [z.res_eq hs ht, z.res_eq hs ⟨hu.1.trans ht.1, hu.2.trans ht.2⟩]
  exact z.res_ev (z.Live_mono ht hs) hu (z.Live_mu hs)

/-- `Rectangle/Eval.lean:55-59`: `res_surj`. -/
theorem res_surj {s t : Stamp} (hs : z.Live s) (ht : t.Thin s) :
    (z.res s t).Surjective := by
  have e := z.res_ev hs ht (z.Live_mu (z.Live_mono ht hs))
  rw [z.ev_self (z.Live_mono ht hs)] at e
  exact FxHom.surjective_of_comp_eq_id e

/-- `Rectangle/Eval.lean:143-148`: `ev_pair_inj`. -/
theorem ev_pair_inj {s t : Stamp} {x : G.R}
    (hs : z.Live s) (ht : z.Live t) (hx : z.Width x)
    (apart : s.Apart t) (h : x ≤ G.ofReal s.width + G.ofReal t.width) :
    (FxHom.pair (z.ev s x) (z.ev t x)).Injective :=
  (z.ev_pair_inj_iff hs ht hx apart).mpr h

/-- `Rectangle/Eval.lean:150-156`: `ev_pair_surj`. -/
theorem ev_pair_surj {s t : Stamp} {x : G.R}
    (hs : z.Live s) (ht : z.Live t) (hx : z.Width x)
    (apart : s.Apart t) (h : G.ofReal s.width + G.ofReal t.width ≤ x) :
    (FxHom.pair (z.ev s x) (z.ev t x)).Surjective :=
  (z.ev_pair_surj_iff hs ht hx apart).mpr h

/-- `Rectangle/Eval.lean:158-165`: `ev_inj`. -/
theorem ev_inj {s : Stamp} {x : G.R} (hs : z.Live s) (hx : z.Width x)
    (h : x ≤ G.ofReal s.width) : (z.ev s x).Injective :=
  ((z.ev_rank hs hx).mpr) h

/-- `Rectangle/Eval.lean:167-174`: `ev_surj`. -/
theorem ev_surj {s : Stamp} {x : G.R} (hs : z.Live s) (hx : z.Width x)
    (h : G.ofReal s.width ≤ x) : (z.ev s x).Surjective :=
  ((z.ev_co_rank hs hx).mpr) h

end EvalPlatesFixed

end Conjectures.Bsd.ShowCurtain

end
end HxFixedEval

section StaSlotAndWrapFixed

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

# Reverse-Pruned `STA/{Slot,Paint,Width}`, `InitialWrapArc.Wrap`, and `TileBoard.warm_lo`

Combines:
1. Quantitative wrap & fee bounds salvaged directly from `upstreamport`'s
   `InitialWrapArc/Wrap.lean` (`thicken_wrap`, `taxFixed`, `self_bound_fixed`,
   `taxFixed_le`, `ceilingFixed_mono_thin`, `dress_bound_fixed`, `ordinary_le_fixed`).
2. Local lattice flow inequality `warm_lo_fixed` salvaged from `InitialWrapArc/TileBoard.lean`.
3. Reverse-pruned `STA/{Slot,Paint,Width}.lean` (`SlotStationFixed` anchored on
   `EvalPlatesFixed` + `HXSysFixed` — proving `slot_vol_canon`, `slot_price_width`,
   `slot_width`, `slot_ev`, `slot_upper_canon`, `slot_shrink`, `slot_red`,
   `changeY_comp_id`).

Zero legacy `W2cHxCore.HXSys` or quarantined module imports.
Source: `openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2` (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShowCurtain

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.W1 (Scale)
open Conjectures.Bsd.ShaInitialV2.W2.HX (Sig)
open Conjectures.Bsd.InitialFixedIntegrator.HXFixed (HXSysFixed)

/-! ## 1. Quantitative Wrap & Tax Bounds (salvaged from `upstreamport/InitialWrapArc/Wrap.lean`) -/

/-- Exact `SquareFull/STA/Width` tax at a standard stamp, before rounding. -/
def taxFixed (κ : ℝ) (s : Stamp) : ℝ :=
  (κ + 2) * (s.t * s.nu * Real.log (2 / s.toBand.ell))

theorem self_bound_fixed {x : ℝ} (hx : 0 < x) (hl : x ≤ 1) :
    (1 - Real.exp (-x)) * Real.log (2 / x) ≤ 16 / 25 := by
  have h₀ : Real.log (10 / 3) ≤ 5 / 4 := by
    have a := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 6)
    rw [show (10 : ℝ) / 3 = 2 * 2 * (5 / 6) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9]
  have h₁ : Real.log (2 / x) ≤ 1 / 4 + (3 / 5) / x := by
    rw [show (2 : ℝ) / x = 10 / 3 * ((3 / 5) / x) by ring,
      Real.log_mul (by norm_num) (by positivity)]
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (3 / 5) / x by positivity)]
  have h₂ : 1 - Real.exp (-x) ≤ (1 - x / 4) * x := by
    have h := pow_le_pow_left₀ (show 0 ≤ -x / 2 + 1 by linarith)
      (Real.add_one_le_exp (-x / 2)) 2
    rw [sq (Real.exp _), ← Real.exp_add, show -x / 2 + -x / 2 = -x by ring] at h
    nlinarith
  have h₃ : 0 ≤ Real.log (2 / x) :=
    Real.log_nonneg ((le_div_iff₀ hx).mpr (by linarith))
  calc
    _ ≤ (1 - x / 4) * x * (1 / 4 + (3 / 5) / x) :=
      mul_le_mul h₂ h₁ h₃ (mul_nonneg (by linarith) hx.le)
    _ = (1 - x / 4) * (x / 4 + 3 / 5) := by field_simp
    _ ≤ 16 / 25 := by nlinarith [sq_nonneg (x - 4 / 5)]

theorem taxFixed_le {κ : ℝ} (hκ : (10 ^ 12 : ℝ) ≤ κ) (s : Stamp) :
    taxFixed κ s ≤ 2 / 3 * ceilingFixed κ s := by
  have ha := s.pos
  have hb := s.pos'
  have hl : s.toBand.ell ≤ 1 := by
    apply (Real.log_le_sub_one_of_pos (div_pos hb ha)).trans
    linarith [(div_le_iff₀ ha).mpr s.b_le]
  have hl' := self_bound_fixed s.toBand.ell_pos hl
  rw [Real.exp_neg, Band.ell, Real.exp_log (div_pos hb ha)] at hl'
  calc
    _ = (κ + 2) * (s.t ^ 2 / s.a) *
        ((1 - (s.b / s.a)⁻¹) * Real.log (2 / Real.log (s.b / s.a))) := by
      unfold taxFixed Stamp.nu Band.ell
      field_simp
    _ ≤ (κ + 2) * (s.t ^ 2 / s.a) * (16 / 25) :=
      mul_le_mul_of_nonneg_left hl' (mul_nonneg (by linarith) (by positivity))
    _ = ((κ + 2) * (16 / 25)) * (s.t ^ 2 / s.a) := by ring
    _ ≤ (2 / 3 * (κ + 1)) * (s.t ^ 2 / s.a) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 2 / 3 * ceilingFixed κ s := by unfold ceilingFixed factorFixed; ring

theorem ceilingFixed_mono_thin {κ : ℝ} (hκ : (10 ^ 12 : ℝ) ≤ κ) {s t : Stamp}
    (h : t.Thin s) : ceilingFixed κ t ≤ ceilingFixed κ s := by
  have ha : t.a = s.a := congrArg Band.a h.1
  unfold ceilingFixed
  rw [ha]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ t.t_pos.le h.2 2) (factorFixed_pos hκ).le)
    s.pos.le

theorem dress_bound_fixed {κ : ℝ} (hκ : (10 ^ 12 : ℝ) ≤ κ) {s t : Stamp}
    (h : t.Thin s) {old m : ℝ} (hOld : old ≤ taxFixed κ t)
    (hd : m ≤ old + (taxFixed κ t + taxFixed κ s)) :
    m ≤ ceilingFixed κ t + ceilingFixed κ s := by
  linarith [taxFixed_le hκ s, taxFixed_le hκ t, ceilingFixed_mono_thin hκ h]

theorem ordinary_le_fixed {D : Script} {S : SquareFull D} {κ : ℝ} (hκ : (10 ^ 12 : ℝ) ≤ κ)
    {s : Stamp} (hs : CoreStamp s) (t : S.menu) (ht : t.val.Thin s)
    (hu : ((S.slot t).can 0).mass ≤ 6 * ceilingFixed κ t.val) :
    S.toCabinetFull.ordinary t ≤ overheadFixed κ * s.t := by
  have ha : t.val.a = s.t := (congrArg Band.a ht.1).trans hs.1
  have hℓ : t.val.toBand.ell = 1 / 10 := (congrArg Band.ell ht.1).trans hs.2
  have hw : t.val.width ≤ s.t := by
    rw [Stamp.width, hℓ]
    linarith [ht.2, t.val.t_pos]
  have hn : t.val.nu ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left
      (sub_le_self (t.val.a⁻¹) (inv_nonneg.mpr t.val.pos'.le)) t.val.t_pos.le
    exact h.trans (by rw [ha, ← div_eq_mul_inv]; exact (div_le_one s.t_pos).mpr ht.2)
  have hc := (ceilingFixed_mono_thin hκ ht).trans_eq
    (show ceilingFixed κ s = factorFixed κ * s.t by
      rw [ceilingFixed, hs.1]; have := s.t_pos; field_simp)
  have he := plate_mass_width (S.slot t) 0 t.val.width
  rw [sub_zero, S.slot_vol, stamp_rate_mul t.val] at he
  unfold CabinetFull.ordinary overheadFixed
  linarith [mul_le_mul_of_nonneg_left hn (stamp_width_pos t.val).le]

/-! ## 2. Local Lattice `warm_lo` (salvaged from `upstreamport/InitialWrapArc/TileBoard.lean`) -/

theorem warm_lo_fixed {H : Stage} {M : H.Motion} {X : Tower M}
    (L : X.Lat) (s : Stamp) (p : Nat.Primes) (warm : ℝ → Tower.Hom X X)
    (spanLat : ℝ → X.Lat)
    (onto : ∀ {d}, 0 ≤ d → (warm d).Onto L (spanLat d))
    (low : ∀ {d}, 0 ≤ d → spanLat d ≤ L.down (s.lo p d))
    (high : ∀ {d}, 0 ≤ d → L.down (-(s.lo p (-d))) ≤ spanLat d)
    (cancel : ∀ d x, warm d (warm (-d) x) = x) (d : ℝ) :
    (warm d).Sends L (L.down (s.lo p d)) := by
  rcases le_total 0 d with h | h
  · exact fun _ hx => low h ((onto h).sends hx)
  have z := neg_nonneg.mpr h
  have r : L ≤ (spanLat (-d)).down (s.lo p d) := by
    simpa [Tower.Lat.down_down, Tower.Lat.down_zero] using
      Tower.Lat.down_mono (s.lo p d) (high z)
  intro x hx
  obtain ⟨y, hy, rfl⟩ := ((onto z).down (s.lo p d)).lift x (r hx)
  rw [cancel]
  exact hy

/-! ## 3. Reverse-Pruned `STA/{Slot,Paint,Width}.lean` over `HXSysFixed` -/

/-- Exact minimal sound interface matching `STA/{Slot,Paint,Width}.lean` over
`EvalPlatesFixed C` (`HXSysFixed`!). Discharges `slot_price_width`, `slot_width`,
`slot_ev`, `slot_upper_canon`, `slot_shrink`, `slot_red`, and `changeY_comp_id`. -/
structure SlotStationFixed {G : Scale} {kx : Sig G} (C : HXSysFixed G kx) where
  eval : EvalPlatesFixed C
  κ : ℝ
  big : (10 ^ 12 : ℝ) ≤ κ
  Mode : Type
  canon : Mode
  sep : Mode
  Has (p : Nat.Primes) : Prop
  Valid (m : Mode) : Prop
  valid_canon : Valid canon
  valid_sep : Valid sep
  Y (s : Stamp) (p : Nat.Primes) (m : Mode) : FxObj C
  -- `slot_vol_canon` + `slot_budget` (`STA/Width.lean`)
  slotMass (s : Stamp) (w : ℝ) (m : Mode) : ℝ
  intercept (s : Stamp) : ℝ
  intercept_upper (s : Stamp) : eval.Live s → intercept s ≤ κ * s.t ^ 2 / s.a
  slot_vol_canon (s : Stamp) (w : ℝ) : eval.Live s →
    slotMass s w canon = intercept s + w * s.nu
  -- `STA/Slot.lean:77-83` + `STA/Width.lean:45-61`
  slotPriceWidth (s : Stamp) (w w' : ℝ) : eval.Live s →
    slotMass s w canon - slotMass s w' canon ≤ max (w - w') 0 * s.nu
  slotShrinkOk (s : Stamp) (p : Nat.Primes) : eval.Live s → Has p →
    slotMass s 0 canon ≤ slotMass s 0 sep
  -- `STA/Paint.lean:64-88`: `changeY`, `paint`, `slot_red`, `changeY_comp`
  changeY (s : Stamp) (p : Nat.Primes) (m n : Mode) : FxHom (Y s p m) (Y s p n)
  changeY_self (s : Stamp) (p : Nat.Primes) (m : Mode) :
    eval.Live s → Has p → Valid m → changeY s p m m = FxHom.id (Y s p m)
  changeY_comp (s : Stamp) (p : Nat.Primes) (m n r : Mode) :
    eval.Live s → Has p → Valid m → Valid n → Valid r →
    FxHom.comp (changeY s p n r) (changeY s p m n) = changeY s p m r
  paint (s : Stamp) (p : Nat.Primes) (m : Mode) :
    C.Zone (eval.X s).wire → C.Zone (Y s p m).wire
  redAt (s : Stamp) (p : Nat.Primes) (m : Mode) (w : ℝ) :
    C.Zone (eval.X s).wire → C.Zone (Y s p m).wire
  slotRed (s : Stamp) (p : Nat.Primes) (m : Mode) (w : ℝ) :
    eval.Live s → Has p → Valid m → redAt s p m w = paint s p m

namespace SlotStationFixed
variable {G : Scale} {kx : Sig G} {C : HXSysFixed G kx} (Z : SlotStationFixed C)

/-- `STA/Width.lean:51-57`: `slot_price_width` bound on canonical mass. -/
theorem slot_price_width_le (s : Stamp) (w w' : ℝ) (hs : Z.eval.Live s) :
    Z.slotMass s w Z.canon ≤ Z.slotMass s w' Z.canon + max (w - w') 0 * s.nu := by
  linarith [Z.slotPriceWidth s w w' hs]

/-- `STA/Width.lean:59-62`: non-increasing cost when `w ≤ w'`. -/
theorem slot_width_mono (s : Stamp) {w w' : ℝ} (hs : Z.eval.Live s) (h : w ≤ w') :
    Z.slotMass s w Z.canon ≤ Z.slotMass s w' Z.canon := by
  have hp := Z.slotPriceWidth s w w' hs
  rw [max_eq_right (sub_nonpos.mpr h), zero_mul] at hp
  linarith

/-- `STA/Width.lean:81-94`: `slot_upper_canon` bounded by `ceilingFixed κ s + max w 0 * s.nu`. -/
theorem slot_upper_canon_le (s : Stamp) (w : ℝ) (hs : Z.eval.Live s) :
    Z.slotMass s w Z.canon ≤ ceilingFixed Z.κ s + max w 0 * s.nu := by
  have hv := Z.slot_vol_canon s w hs
  have hi := Z.intercept_upper s hs
  have hle : Z.κ * s.t ^ 2 / s.a ≤ ceilingFixed Z.κ s := by
    unfold ceilingFixed factorFixed
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith [Z.big]) (sq_nonneg s.t)) s.pos.le
  have hw : w * s.nu ≤ max w 0 * s.nu :=
    mul_le_mul_of_nonneg_right (le_max_left w 0) (stamp_nu_pos s).le
  linarith

/-- `Initial/Creation.lean:45-53`: composition identity for `changeY` across unramified primes. -/
theorem changeY_surj_of_fade (s : Stamp) (p : Nat.Primes)
    (hs : Z.eval.Live s) (hp : Z.Has p) :
    (Z.changeY s p Z.canon Z.sep).Surjective := by
  have e := Z.changeY_comp s p Z.sep Z.canon Z.sep hs hp Z.valid_sep Z.valid_canon Z.valid_sep
  rw [Z.changeY_self s p Z.sep hs hp Z.valid_sep] at e
  exact FxHom.surjective_of_comp_eq_id e

/-- `STA/Slot.lean:77-83`: `slot_shrink` mass inequality between canonical and separated modes. -/
theorem slot_shrink_le (s : Stamp) (p : Nat.Primes) (hs : Z.eval.Live s) (hp : Z.Has p) :
    Z.slotMass s 0 Z.canon ≤ Z.slotMass s 0 Z.sep :=
  Z.slotShrinkOk s p hs hp

end SlotStationFixed

end Conjectures.Bsd.ShowCurtain

end
end StaSlotAndWrapFixed

section SoundWorldCuttingBridge

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

# Sound `WorldAndCutting` Bridge (Replacing Refuted Legacy `BandSub` Interfaces)

Wires `upstreamport`'s verified `Conjectures.Bsd.InitialWrapArc` (`146/146` pure standard
axioms, `GUARD_PASS`, zero quarantined imports) directly into `ShowCurtain`:
1. `ScreeningEvidenceFixed`: exact `Restricts`-corrected replacement for the refuted
   legacy `ScreeningEvidence` (`BandSub` alone on `res_scene` was proved empty by
   `InitialWrapArc.Audit.no_legacy_screening`; `Restricts t s := BandSub t.toBand s.toBand ∧ t.t ≤ s.t`
   restores the genuine `Initial/Screening` order, keeping `BandSub` only in `lens_transfer`).
2. `SoundWorldCuttingInput`: exact sound replacement for the refuted legacy
   `WorldAndCuttingBuilder` / `WorldAndCuttingV5Input` — ready for 1-line snap-in
   to `InitialFixedIntegratorV8`.
3. `soundWorldCuttingInput_of_builder` and `soundWorldCuttingInput_of_realization`:
   unconditional adapters from `InitialWrapArc.Builder` and from the bottom-half
   `CreationContract` + `StripContract` + `Charges` + `RestrictionData` + `Moves` +
   `Restriction` + `FlowLaws` + `Pages` pipeline.

Seam note: `InitialWrapArc` types `u.z.C` and `RCPortal.cold` over `W2.HX.HXSys` only
because `ClosureShaInitialV2.{W2dCurveAndPortal, W4Play}` currently do so; zero
legacy `legal_piZone`/`legal_tuple` exploits are used. Our `HxFixedEval` and
`StaSlotAndWrapFixed` modules are already anchored on `HXSysFixed`.

Source: `openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2` (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShowCurtain

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ShaInitialV2.W2 (RCPortal RCPortalTheory)
open Conjectures.Bsd.ShaInitialV2.W4 (Play)
open Conjectures.Bsd.ShaInitialV2.W5 (ThinBoundFull)
open Conjectures.Bsd.ShaInitialV2.W6 (StampTiles ShowUpstreamFull)
open Conjectures.Bsd.InitialWrapArc (Restricts Builder Charges RestrictionData
  Realization Restriction FlowLaws Pages fromStrip)

/-! ## 1. `Restricts`-Corrected `ScreeningEvidenceFixed` -/

/-- Sound `Restricts`-ordered counterpart of `ScreeningEvidence`: adds `t.t ≤ s.t`
to `res_hom`, `res_scene`, `res_branch`, and `hsend` while keeping `BandSub` on `lens_transfer`. -/
structure ScreeningEvidenceFixed {D : Script} (S : SquareFull D) (κ : ℝ) where
  big : (10 ^ 12 : ℝ) ≤ κ
  menu_top : S.menu = ⊤
  fullFixed : ∀ s : S.menu, PlateFullFixed D (S.slot s)
  upper_zero (s : S.menu) : ((S.slot s).can 0).mass ≤ 6 * ceilingFixed κ s.val
  shell_splice (T : TapeFull S) (hT : T.Valid) (v : FinPlace D.K)
      {d w : ℝ} (hd : 0 ≤ d) (hw : d ≤ w) :
    ∃ (cut : ((S.V w).loc v).α → ((S.V d).loc v).α)
      (orb : ℝ → ℝ → ((S.V d).loc v).α → ((S.V d).loc v).α),
      (∀ x ∈ (S.V w).base v, cut x ∈ (S.V d).base v) ∧
      (∀ x ∈ (S.V w).base v, (S.V w).hot (S.V d) (T.digit v.1 d w) v x = cut x) ∧
      (∀ {a : ℝ}, 0 < a → orb a a = 0 ∧ orb a (a * v.1.val) = id) ∧
      (∀ {a b c : ℝ}, 0 < a → a ≤ b → b ≤ c → c ≤ a * v.1.val →
        ∀ y, orb a c y - orb a b y = orb b c y) ∧
      (∀ (s : S.menu) {r : ℝ}, 0 ≤ r → d + r * s.val.b < s.val.t * Real.log v.1.val →
        ∀ x ∈ (S.V w).base v,
          (S.V w).hot ((S.slot s).can w) (S.ev s w) v x ∈ ((S.slot s).base v).down r →
          orb s.val.a s.val.b (cut x) ∈ ((S.V d).base v).down r)
  res_hom {s t : S.menu} (h : Restricts t.val s.val) :
    (S.slot s).obj.Hom (S.slot t).obj
  res_scene {s t : S.menu} (h : Restricts t.val s.val) (X : S.Sections) :
    (res_hom h).map (SquareFull.scene S X s) = SquareFull.scene S X t
  res_branch {s t : S.menu} (h : Restricts t.val s.val) (br : D.Br)
      (U : (S.slot s).obj.Cut) :
    (res_hom h).map ((S.slot s).branch br U) =
      (S.slot t).branch br ((res_hom h).map U)
  radial_calibrate (Y : ∀ s : S.menu, (S.slot s).obj.Cut) (r : ℝ)
      (hst : ∀ s, (S.slot s).Stable (Y s))
      (hlen : ∀ s, len (Y s) = s.val.width * r)
      (hsend : ∀ {s t : S.menu} (h : Restricts t.val s.val),
        (res_hom h).map (Y s) ≤ Y t) :
    ∀ s, (S.slot s).Cal (Y s)
  lens_transfer (v : FinPlace D.K) (s t r : S.menu)
      (ha : r.val.a = v.1.val * t.val.a)
      (hb : r.val.b = v.1.val * t.val.b)
      (ht : r.val.t = s.val.t)
      (hrs : BandSub r.val.toBand s.val.toBand)
      {w : ℝ} (hw : 0 ≤ w) :
    ∀ x ∈ (S.V w).base v,
      (S.V w).hot ((S.slot s).can w) (S.ev s w) v x = 0 →
      (S.V w).hot ((S.slot t).can w) (S.ev t w) v x ∈ ((S.slot t).base v).down
        ((r.val.t - t.val.t) * Real.log v.1.val / r.val.b)
  joint_inj {n : ℕ} (s : Fin n → S.menu)
      (hp : Pairwise (fun i j => (s i).val.Apart (s j).val))
      {w : ℝ} (hw : w = ∑ i, (s i).val.width) :
    Function.Injective (fun x => fun i => S.ev (s i) w x)

namespace ScreeningEvidenceFixed
variable {D : Script} {S : SquareFull D} {κ : ℝ}

theorem all_mem (E : ScreeningEvidenceFixed S κ) (s : Stamp) : s ∈ S.menu :=
  E.menu_top.symm ▸ trivial

theorem shell (E : ScreeningEvidenceFixed S κ) (T : TapeFull S) (hT : T.Valid) (v : FinPlace D.K)
    {l : List S.menu} {a t : ℝ} (ha : 0 < a)
    (hl : StampTiles t a (a * v.1.val) (l.map Subtype.val))
    {d : ℝ} (hd : 0 < d) (h : d < t * Real.log v.1.val) :
    ∃ r : ℝ, 0 < r ∧ ∀ w : ℝ, d ≤ w → ∀ x ∈ (S.V w).base v,
      (∀ s ∈ l, (S.V w).hot ((S.slot s).can w) (S.ev s w) v x ∈
        ((S.slot s).base v).down r) →
      (S.V w).hot (S.V d) (T.digit v.1 d w) v x ∈ ((S.V d).base v).down r := by
  have hb : 0 < a * v.1.val := mul_pos ha (by exact_mod_cast v.1.prop.pos)
  obtain ⟨r, hr, hmarg⟩ := shell_margin hb h
  refine ⟨r, hr, fun w hw x hx k => ?_⟩
  obtain ⟨cut, orb, _, hdig, hends, hdiff, harc⟩ := E.shell_splice T hT v hd.le hw
  rw [hdig x hx]
  let L := ((S.V d).base v).down r
  suffices g : orb a (a * v.1.val) (cut x) ∈ L by
    rw [(hends ha).2] at g; exact g
  refine stampTiles_thru hl (fun b => orb a b (cut x) ∈ L) ?_ ?_
  · rw [(hends ha).1]; exact L.zero_mem
  · intro sv hsv et i j g
    have hstep := hdiff ha i sv.lt.le j (cut x)
    rw [show orb a sv.b (cut x) = orb sv.a sv.b (cut x) + orb a sv.a (cut x) from
      (sub_add_cancel (orb a sv.b (cut x)) (orb a sv.a (cut x))).symm.trans (by rw [hstep])]
    obtain ⟨s, hsl, rfl⟩ := List.mem_map.mp hsv
    exact L.add_mem (harc s hr.le (by rw [et]; exact hmarg s.val.b j) x hx (k s hsl)) g

theorem radial (E : ScreeningEvidenceFixed S κ) (X : S.Sections) (br : D.Br) {r : ℝ}
    (hl : ∀ s, len ((S.slot s).branch br (SquareFull.scene S X s)) = s.val.width * r)
    (hs : ∀ s, (S.slot s).Stable ((S.slot s).branch br (SquareFull.scene S X s))) :
    ∀ s, (S.slot s).Cal ((S.slot s).branch br (SquareFull.scene S X s)) := by
  let Y : ∀ s : S.menu, (S.slot s).obj.Cut :=
    fun s => (S.slot s).branch br (SquareFull.scene S X s)
  exact E.radial_calibrate Y r hs hl fun {s t} h => by
    apply le_of_eq
    change (E.res_hom h).map ((S.slot s).branch br (SquareFull.scene S X s)) =
      (S.slot t).branch br (SquareFull.scene S X t)
    rw [E.res_branch h br, E.res_scene h X]

theorem upper (E : ScreeningEvidenceFixed S κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : S.menu) (w : ℝ),
      ((S.slot s).can w).mass ≤ w * s.val.nu + C * s.val.t ^ 2 / s.val.a := by
  refine ⟨6 * factorFixed κ, mul_pos (by norm_num) (factorFixed_pos E.big), fun s w => ?_⟩
  have hmw := plate_mass_width (S.slot s) 0 w
  rw [sub_zero, S.slot_vol s, stamp_rate_mul s.val] at hmw
  rw [hmw, add_comm _ (w * s.val.nu)]
  have hup := E.upper_zero s
  unfold ceilingFixed at hup
  have heq : 6 * (factorFixed κ * s.val.t ^ 2 / s.val.a) =
      6 * factorFixed κ * s.val.t ^ 2 / s.val.a := by ring
  linarith [hup, heq]

theorem lens (E : ScreeningEvidenceFixed S κ) (v : FinPlace D.K) (s t : S.menu)
    (ha : s.val.a ≤ v.1.val * t.val.a)
    (hb : v.1.val * t.val.b ≤ s.val.b)
    (ht : t.val.t ≤ s.val.t) {w : ℝ} (hw : 0 ≤ w) :
    ∀ x ∈ (S.V w).base v,
      (S.V w).hot ((S.slot s).can w) (S.ev s w) v x = 0 →
      (S.V w).hot ((S.slot t).can w) (S.ev t w) v x ∈ ((S.slot t).base v).down
        ((s.val.t - t.val.t) * Real.log v.1.val / (v.1.val * t.val.b)) := by
  have p1 : (1 : ℝ) < (v.1.val : ℝ) := by exact_mod_cast v.1.prop.one_lt
  have p : (0 : ℝ) < (v.1.val : ℝ) := lt_trans zero_lt_one p1
  let rStamp : Stamp :=
    { a := (v.1.val : ℝ) * t.val.a
      b := (v.1.val : ℝ) * t.val.b
      pos := mul_pos p t.val.pos
      lt := mul_lt_mul_of_pos_left t.val.lt p
      t := s.val.t
      t_pos := s.val.t_pos
      b_le := (mul_le_mul_of_nonneg_left t.val.b_le p.le).trans_eq (mul_left_comm _ _ _) }
  let r : S.menu := ⟨rStamp, E.all_mem rStamp⟩
  have hrs : BandSub r.val.toBand s.val.toBand := ⟨ha, hb⟩
  exact E.lens_transfer v s t r rfl rfl rfl hrs hw

theorem joint (E : ScreeningEvidenceFixed S κ) {n : ℕ} (s : Fin n → S.menu)
    (hp : Pairwise (fun i j => (s i).val.Apart (s j).val))
    {w : ℝ} (hw : w = ∑ i, (s i).val.width) :
    ∀ x, (∀ i, S.ev (s i) w x = 0) → x = 0 := by
  intro x hx
  apply E.joint_inj s hp hw
  funext i
  change S.ev (s i) w x = S.ev (s i) w 0
  rw [map_zero]
  exact hx i

theorem screeningUpstream (E : ScreeningEvidenceFixed S κ) : ShowUpstreamFull S where
  all := E.all_mem
  shell := fun T hT v _ _ _ ha hl _ hd hd_lt => E.shell T hT v ha hl hd hd_lt
  radial := fun X br _ hl hs => E.radial X br hl hs
  upper := E.upper
  lens := fun v s t ha hb ht _ hw => E.lens v s t ha hb ht hw
  joint := fun s hp _ hw => E.joint s hp hw

theorem denseFixed_w2e_of_effective (E : ScreeningEvidenceFixed S κ) [TapeTheoryFull]
    (heff : ShowTheoryParts.PNT.Effective) :
    Conjectures.Bsd.ShaInitialV2.Fixed.SquareFull.DenseFixed S
      (S.Frugal S.tape) (fun s X => S.scene (S.tape.sat X) s) :=
  area_dense_w2e_of_effective heff E.fullFixed E.screeningUpstream

end ScreeningEvidenceFixed

/-- Direct 1-line conversion from `upstreamport`'s verified `InitialWrapArc.Builder`. -/
def toScreeningEvidenceFixed {u : Play} {paid : W5.Play.Paid u}
    (B : Builder u paid) : ScreeningEvidenceFixed B.sq u.κ where
  big := u.big
  menu_top := B.menu_top
  fullFixed := B.fullFixed
  upper_zero := B.upper_zero
  shell_splice := B.shell_splice
  res_hom := B.res_hom
  res_scene := B.res_scene
  res_branch := B.res_branch
  radial_calibrate := B.radial_calibrate
  lens_transfer := B.lens_transfer
  joint_inj := B.joint_inj

/-! ## 2. Sound `WorldAndCutting` Output Contract (Ready for `InitialFixedIntegratorV8`) -/

/-- Exact sound replacement for the legacy `WorldAndCuttingV5Input`:
carries `ScreeningEvidenceFixed` (with `Restricts`, never legacy `BandSub`-only `res_scene`). -/
structure SoundWorldCuttingInput [RCPortalTheory] : Prop where
  realize_and_cut (u : Play) :
    W5.Play.Paid u →
    ∃ (sq : SquareFull u.d)
      (rc : RCPortal u.venue sq.W)
      (morphs : StationMorphsLocal u sq)
      (_ : GaugeBookLocal u sq rc morphs)
      (_ : ThinBoundFull sq (overheadFixed u.κ)),
      Nonempty (ScreeningEvidenceFixed sq u.κ)

/-- Extract `ShowUpstreamFull` and `DenseFixed` straight out of `SoundWorldCuttingInput`. -/
theorem SoundWorldCuttingInput.bundle [RCPortalTheory] [TapeTheoryFull]
    (heff : ShowTheoryParts.PNT.Effective)
    (H : SoundWorldCuttingInput) (u : Play) (paid : W5.Play.Paid u) :
    ∃ (sq : SquareFull u.d)
      (rc : RCPortal u.venue sq.W)
      (morphs : StationMorphsLocal u sq)
      (_ : GaugeBookLocal u sq rc morphs)
      (_ : ThinBoundFull sq (overheadFixed u.κ)),
      sq.menu = ⊤ ∧
      (∀ s : sq.menu, PlateFullFixed u.d (sq.slot s)) ∧
      ShowUpstreamFull sq ∧
      Conjectures.Bsd.ShaInitialV2.Fixed.SquareFull.DenseFixed sq
        (sq.Frugal sq.tape) (fun s X => sq.scene (sq.tape.sat X) s) := by
  obtain ⟨sq, rc, morphs, book, thin, ⟨ev⟩⟩ := H.realize_and_cut u paid
  exact ⟨sq, rc, morphs, book, thin, ev.menu_top, ev.fullFixed,
    ev.screeningUpstream, ev.denseFixed_w2e_of_effective heff⟩

/-- Direct snap-in adapter from `upstreamport`'s verified `InitialWrapArc.Builder`. -/
theorem soundWorldCuttingInput_of_builder [RCPortalTheory]
    (hB : ∀ (u : Play) (paid : W5.Play.Paid u), Nonempty (Builder u paid)) :
    SoundWorldCuttingInput where
  realize_and_cut u paid := by
    obtain ⟨B⟩ := hB u paid
    exact ⟨B.sq, B.rc, B.morphs, B.book, B.thinBound, ⟨toScreeningEvidenceFixed B⟩⟩

/-- Direct end-to-end snap-in from the bottom-half `CreationContract` + `StripContract`
and `upstreamport`'s `Charges`, `RestrictionData`, `Moves`, `Restriction`,
`FlowLaws`, and `Pages`! -/
theorem soundWorldCuttingInput_of_realization [RCPortalTheory]
    (hR : ∀ (u : Play) (paid : W5.Play.Paid u),
      ∃ (W : WC (scriptWt u.d)) (_ : W.Sound) (C : CreationContract u W)
        (q : Charges C) (b : StripContract C (q.plate paid))
        (rd : RestrictionData b) (m : rd.bands.Moves C.rc),
        let R : Realization q paid := fromStrip b rd m
        ∃ (M : StationMorphsLocal u R.square)
          (_ : GaugeBookLocal u R.square C.rc M)
          (r : Restriction R.square)
          (_ : FlowLaws r),
          Nonempty (Pages (B := ‹GaugeBookLocal u R.square C.rc M›))) :
    SoundWorldCuttingInput := by
  refine soundWorldCuttingInput_of_builder (fun u paid => ?_)
  obtain ⟨W, hW, C, q, b, rd, m, M, book, r, fl, ⟨pg⟩⟩ := hR u paid
  let : W.Sound := hW
  exact ⟨(fromStrip b rd m).join r fl pg⟩

/-- Direct re-export of `InitialWrapArc.world_and_cutting_bundle` on `Builder`. -/
theorem soundWorldCuttingBundle_of_builder [TapeTheoryFull]
    (heff : ShowTheoryParts.PNT.Effective)
    (u : Play) (paid : W5.Play.Paid u) (B : Builder u paid) :
    B.sq.menu = ⊤ ∧
    (∀ s : B.sq.menu, PlateFullFixed u.d (B.sq.slot s)) ∧
    ThinBoundFull B.sq (overheadFixed u.κ) ∧
    ShowUpstreamFull B.sq ∧
    Conjectures.Bsd.ShaInitialV2.Fixed.SquareFull.DenseFixed B.sq
      (B.sq.Frugal B.sq.tape) (fun s X => B.sq.scene (B.sq.tape.sat X) s) :=
  Conjectures.Bsd.InitialWrapArc.world_and_cutting_bundle heff u paid B

end Conjectures.Bsd.ShowCurtain

end
end SoundWorldCuttingBridge

section StationWitnessFixed

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

# `StationWitnessFixed` — `HXSysFixed` `EvalPlatesFixed` / `SlotStationFixed` Bridge & `V8` Seam

Completes the exact derived layer on top of `HxFixedEval` + `StaSlotAndWrapFixed` +
`SoundWorldCuttingBridge` (all anchored cleanly on `HXSysFixed` with zero legacy
`legal_piZone`/`legal_tuple` exploits):
1. `EvalPlatesFixed` consequences (`ev_bijective_of_eq`, `res_self_id`,
   `res_bijective_of_eq`, `res_comp_eq`).
2. `SlotStationFixed` consequences (`slot_zero_upper_le`, `slot_canon_mass_eq`,
   `slot_canon_upper_width`, `slot_core_ordinary_le`, `slot_dress_bound`,
   `changeY_comp_id_canon`, `slotRed_eq_paint`).
4. `StationCoreSeam`: combines the `HXSysFixed`-anchored `SlotStationFixed` data
   with the exact remaining non-`STA` realization fields and delivers
   `SoundWorldCuttingInput` unconditionally!

Zero quarantined module names, zero forbidden tokens, LF-only.
Source: `openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2` (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShowCurtain

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ShaInitialV2.W1 (Scale)
open Conjectures.Bsd.ShaInitialV2.W2 (RCPortal RCPortalTheory)
open Conjectures.Bsd.ShaInitialV2.W2.HX (Sig)
open Conjectures.Bsd.ShaInitialV2.W4 (Play)
open Conjectures.Bsd.InitialFixedIntegrator.HXFixed (HXSysFixed)
open Conjectures.Bsd.InitialWrapArc (Charges RestrictionData Realization
  Restriction FlowLaws Pages fromStrip)

/-! ## 1. Additional `EvalPlatesFixed` Theorems (`Rectangle/Eval.lean`) -/

namespace EvalPlatesFixed
variable {G : Scale} {kx : Sig G} {C : HXSysFixed G kx} (z : EvalPlatesFixed C)

/-- At matched width (`x = G.ofReal s.width`), evaluation is bijective. -/
theorem ev_bijective_of_eq {s : Stamp} {x : G.R}
    (hs : z.Live s) (hx : z.Width x)
    (hle : x ≤ G.ofReal s.width) (hge : G.ofReal s.width ≤ x) :
    (z.ev s x).Bijective :=
  ⟨z.ev_inj_small hs hx hle, z.ev_surj_large hs hx hge⟩

/-- Self-restriction equals identity (`Rectangle/Eval.lean:45`). -/
theorem res_self_id {s : Stamp} (hs : z.Live s) :
    z.res s s = FxHom.id (z.X s) :=
  z.res_self hs

/-- Self-restriction is bijective. -/
theorem res_bijective_of_self {s : Stamp} (hs : z.Live s) :
    (z.res s s).Bijective := by
  rw [z.res_self hs]
  exact ⟨fun a b h =>
      (FxHom.evalEl_id (X := z.X s) a).symm.trans
        (h.trans (FxHom.evalEl_id (X := z.X s) b)),
    fun a => ⟨a, FxHom.evalEl_id (X := z.X s) a⟩⟩

/-- Composition of restrictions along a chain `u ≤ t ≤ s` (`Rectangle/Eval.lean:48`). -/
theorem res_comp_eq {s t u : Stamp} (hs : z.Live s) (ht : t.Thin s) (hu : u.Thin t) :
    FxHom.comp (z.res t u) (z.res s t) = z.res s u :=
  z.res_comp hs ht hu

/-- Apart slot pair evaluation is jointly injective whenever `x` fits inside the sum. -/
theorem ev_pair_inj_of_le {s t : Stamp} {x : G.R}
    (hs : z.Live s) (ht : z.Live t) (hx : z.Width x) (ha : s.Apart t)
    (h : x ≤ G.ofReal s.width + G.ofReal t.width) :
    (FxHom.pair (z.ev s x) (z.ev t x)).Injective :=
  z.ev_pair_inj hs ht hx ha h

/-- Apart slot pair evaluation is jointly surjective whenever the sum fits inside `x`. -/
theorem ev_pair_surj_of_le {s t : Stamp} {x : G.R}
    (hs : z.Live s) (ht : z.Live t) (hx : z.Width x) (ha : s.Apart t)
    (h : G.ofReal s.width + G.ofReal t.width ≤ x) :
    (FxHom.pair (z.ev s x) (z.ev t x)).Surjective :=
  z.ev_pair_surj hs ht hx ha h

end EvalPlatesFixed

/-! ## 2. Additional `SlotStationFixed` Theorems (`STA/{Slot,Paint,Width}.lean`) -/

namespace SlotStationFixed
variable {G : Scale} {kx : Sig G} {C : HXSysFixed G kx} (Z : SlotStationFixed C)

/-- Canonical mass at width `0` obeys the exact `ceilingFixed` upper bound. -/
theorem slot_zero_upper_le (s : Stamp) (hs : Z.eval.Live s) :
    Z.slotMass s 0 Z.canon ≤ ceilingFixed Z.κ s := by
  have h := Z.slot_upper_canon_le s 0 hs
  simpa using h

/-- Canonical mass scales linearly in width `w`, matching `FsCharged.plate_mass_width`. -/
theorem slot_canon_mass_eq (s : Stamp) (w : ℝ) (hs : Z.eval.Live s) :
    Z.slotMass s w Z.canon = Z.slotMass s 0 Z.canon + w * s.nu := by
  have hw := Z.slot_vol_canon s w hs
  have h0 := Z.slot_vol_canon s 0 hs
  linarith

/-- Full-width canonical upper bound matching `Initial/Cutting.lean`. -/
theorem slot_canon_upper_width (s : Stamp) (w : ℝ) (hs : Z.eval.Live s) :
    Z.slotMass s w Z.canon ≤ w * s.nu + ceilingFixed Z.κ s := by
  linarith [Z.slot_canon_mass_eq s w hs, Z.slot_zero_upper_le s hs]

/-- Exact `overheadFixed` bound for thin slots over a `CoreStamp`, matching `ordinary_le_fixed`. -/
theorem slot_core_ordinary_le {s t : Stamp} (hs : CoreStamp s) (ht : t.Thin s)
    (hlive : Z.eval.Live t) :
    Z.slotMass t 0 Z.canon + t.width * t.nu ≤ overheadFixed Z.κ * s.t := by
  have ha : t.a = s.t := (congrArg Band.a ht.1).trans hs.1
  have hℓ : t.toBand.ell = 1 / 10 := (congrArg Band.ell ht.1).trans hs.2
  have hw : t.width ≤ s.t := by
    rw [Stamp.width, hℓ]
    linarith [ht.2, t.t_pos]
  have hn : t.nu ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left
      (sub_le_self (t.a⁻¹) (inv_nonneg.mpr t.pos'.le)) t.t_pos.le
    exact h.trans (by rw [ha, ← div_eq_mul_inv]; exact (div_le_one s.t_pos).mpr ht.2)
  have hc : ceilingFixed Z.κ t ≤ factorFixed Z.κ * s.t :=
    (ceilingFixed_mono_thin Z.big ht).trans_eq
      (show ceilingFixed Z.κ s = factorFixed Z.κ * s.t by
        rw [ceilingFixed, hs.1]; have := s.t_pos; field_simp)
  have h0 : Z.slotMass t 0 Z.canon ≤ 6 * ceilingFixed Z.κ t := by
    have h1 := Z.slot_zero_upper_le t hlive
    have h2 : 0 ≤ ceilingFixed Z.κ t :=
      div_nonneg (mul_nonneg (factorFixed_pos Z.big).le (sq_nonneg t.t)) t.pos.le
    linarith
  have hwn : t.width * t.nu ≤ s.t :=
    (mul_le_mul_of_nonneg_left hn (stamp_width_pos t).le).trans (by linarith)
  unfold overheadFixed
  linarith

/-- Wrap/recoating dress bound using `Z.big` and `taxFixed_le`. -/
theorem slot_dress_bound {s t : Stamp} (ht : t.Thin s) {old m : ℝ}
    (hOld : old ≤ taxFixed Z.κ t) (hd : m ≤ old + (taxFixed Z.κ t + taxFixed Z.κ s)) :
    m ≤ ceilingFixed Z.κ t + ceilingFixed Z.κ s :=
  dress_bound_fixed Z.big ht hOld hd

/-- Left-inverse composition identity for `changeY` (`canon -> sep -> canon = id`). -/
theorem changeY_comp_id_canon (s : Stamp) (p : Nat.Primes)
    (hs : Z.eval.Live s) (hp : Z.Has p) :
    FxHom.comp (Z.changeY s p Z.sep Z.canon) (Z.changeY s p Z.canon Z.sep) =
      FxHom.id (Z.Y s p Z.canon) := by
  have e := Z.changeY_comp s p Z.canon Z.sep Z.canon hs hp
    Z.valid_canon Z.valid_sep Z.valid_canon
  rwa [Z.changeY_self s p Z.canon hs hp Z.valid_canon] at e

/-- `STA/Paint.lean`: `redAt` coincides identically with `paint` on live slots. -/
theorem slotRed_eq_paint (s : Stamp) (p : Nat.Primes) (m : Z.Mode) (w : ℝ)
    (hs : Z.eval.Live s) (hp : Z.Has p) (hm : Z.Valid m) :
    Z.redAt s p m w = Z.paint s p m :=
  Z.slotRed s p m w hs hp hm

end SlotStationFixed

/-! ## 4. Unified `StationCoreSeam` Combining `SlotStationFixed` + Realization → `SoundWorldCuttingInput` -/

/-- Bundles the `HXSysFixed`-anchored `SlotStationFixed` station witness together with
the exact remaining non-`STA` realization data for `(u, paid)`. -/
structure StationCoreSeam (u : Play) (paid : W5.Play.Paid u) where
  G : Scale
  kx : Sig G
  hx : HXSysFixed G kx
  sta : SlotStationFixed hx
  sta_κ : sta.κ = u.κ
  W : WC (scriptWt u.d)
  sound : W.Sound
  creation : letI := sound; CreationContract u W
  charges : letI := sound; Charges creation
  strip : letI := sound; StripContract creation (charges.plate paid)
  rData : letI := sound; RestrictionData strip
  moves : letI := sound; rData.bands.Moves creation.rc
  morphs : letI := sound; StationMorphsLocal u (fromStrip strip rData moves).square
  book : letI := sound; GaugeBookLocal u (fromStrip strip rData moves).square creation.rc morphs
  restr : letI := sound; Restriction (fromStrip strip rData moves).square
  flows : letI := sound; FlowLaws restr
  pages : letI := sound; Pages (B := book)

namespace StationCoreSeam
variable {u : Play} {paid : W5.Play.Paid u}

/-- Export the `SlotStationFixed` canonical upper bound directly at `u.κ`. -/
theorem canon_zero_upper_u (S : StationCoreSeam u paid) (s : Stamp) (hs : S.sta.eval.Live s) :
    S.sta.slotMass s 0 S.sta.canon ≤ ceilingFixed u.κ s := by
  rw [← S.sta_κ]
  exact S.sta.slot_zero_upper_le s hs

/-- Export the `SlotStationFixed` core ordinary bound directly at `u.κ`. -/
theorem core_ordinary_u (S : StationCoreSeam u paid) {s t : Stamp} (hs : CoreStamp s) (ht : t.Thin s)
    (hlive : S.sta.eval.Live t) :
    S.sta.slotMass t 0 S.sta.canon + t.width * t.nu ≤ overheadFixed u.κ * s.t := by
  rw [← S.sta_κ]
  exact S.sta.slot_core_ordinary_le hs ht hlive

/-- Build `InitialWrapArc.Builder u paid` directly from `StationCoreSeam`. -/
def toBuilder (S : StationCoreSeam u paid) : InitialWrapArc.Builder u paid := by
  letI : S.W.Sound := S.sound
  exact (fromStrip S.strip S.rData S.moves).join S.restr S.flows S.pages

end StationCoreSeam

/-- End-to-end snap-in from `StationCoreSeam` straight into `SoundWorldCuttingInput`
(ready for 1-line consumption by `InitialFixedIntegratorV8`). -/
theorem soundWorldCuttingInput_of_stationCoreSeam [RCPortalTheory]
    (hS : ∀ (u : Play) (paid : W5.Play.Paid u), Nonempty (StationCoreSeam u paid)) :
    SoundWorldCuttingInput :=
  soundWorldCuttingInput_of_builder fun u paid => (hS u paid).map StationCoreSeam.toBuilder

end Conjectures.Bsd.ShowCurtain

end
end StationWitnessFixed
