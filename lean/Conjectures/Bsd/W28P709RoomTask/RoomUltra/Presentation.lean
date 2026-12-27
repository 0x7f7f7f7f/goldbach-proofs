import Conjectures.Bsd.W28P709RoomTask.RoomUltra.IntervalsStrict
import Conjectures.Bsd.W28P709RoomTask.RoomUltra.TensorStrict
import Conjectures.Bsd.W28P709RoomTask.RoomUltra.Charges

/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
-/

noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.RadcomC09C10
open Conjectures.Bsd.RadcomC06Faithful (Monster)

open Conjectures.Bsd.SeedC10C13b

-- C03/Strict/Transport
section
namespace Conjectures.Bsd.SeedC03.Coh.SF
open Sheet Sheet.Ob Sheet.Arr

namespace Draft
variable {W : Coh} {D : Sheet} [D.Tensor] (R : Draft W D)

open Conjectures.Bsd.SeedC03.HeckeWeil.AR

section
variable [D.Ab]

def charge : D.Charge :=
  Charge.ofSES (W.d ∘ R.J.ob) fun f g h => by
    have e := W.d_shortExact (R.J.shortExact_arrT h)
    rw [Map.tgt_arr,Map.src_arr,Map.tgt_arr,h.mid] at e
    exact e.symm

theorem charge_obj (X) : R.charge.obj X = W.d (R.J.ob X) :=
  Charge.ofSES_obj ..

omit [D.Ab] in
theorem rank (X) : (R.eta.ob X).rk = W.r (R.J.ob X) := by
  have t := R.bridge.on X
  have h := (R.bridge_iso X ((W.η.comp R.J).dom_all _)).rk_eq
  rw [t.src,t.tgt] at h
  exact h.symm

theorem vanishing {X : D.Ob} {U} (hu : U ≤ X.full) :
    R.eta.cut U = ⊥ ↔ W.η.cut (R.J.cut U) = ⊥ := by
  have i := X.mono_incl U
  rw [← im_incl hu, Map.cut_imT, Map.cut_imT, Map.cut_imT, ← Cut.len_eq_zero,
    ← Cut.len_eq_zero (U := (W.η.arr (R.J.arr (X.incl U))).im),
    len_im,len_im, (R.eta.mono_arrT i).len_eq, (W.η.mono_arrT (R.J.mono_arrT i)).len_eq,
    Map.src_arr,Map.src_arr,Map.src_arr,R.rank,rk_eta]

omit [D.Ab] in
theorem bot {X : D.Ob} {U} (hu : U ≤ X.full) :
    R.J.cut U = ⊥ ↔ U = ⊥ := by
  rw [← R.J.cut_bot,Map.cut_injT _ hu bot_le]

theorem bundle_iff (X : D.Ob) :
    R.Good X ↔ ∀ ⦃U⦄, U ≤ X.full → R.eta.cut U = ⊥ → U = ⊥ := by
  rw [Good,W.bundle_iff]
  refine ⟨fun h _ hu e => (R.bot hu).mp (h (R.J.cut_le_fullT hu) ((R.vanishing hu).mp e)), ?_⟩
  intro h V v e
  obtain ⟨U,u,rfl⟩ := R.J.cut_surjT v
  exact (R.bot u).mpr (h u ((R.vanishing u).mpr e))

theorem pos (X : D.Ob) (h : (R.eta.ob X).rk = 0)
    (ne : X.full ≠ ⊥) : 0 < R.charge.obj X := by
  rw [charge_obj]
  rw [R.rank] at h
  apply W.tor_pos h
  rw [← R.J.cut_fullT]
  exact (R.bot le_rfl).not.mpr ne

theorem torsion (X : D.Ob) :
    ∃ U, U ≤ X.full ∧ R.eta.cut U = ⊥ ∧ R.Good (X.quot U) := by
  obtain ⟨V,v,e,b⟩ := W.exists_torsion (R.J.ob X)
  obtain ⟨U,u,rfl⟩ := R.J.cut_surjT v
  refine ⟨U,u,(R.vanishing u).mpr e,?_⟩
  have h := W.bundle_iso ((R.J.link X).quot U).iso_on
    ((R.J.link X).quot U).isIso
  rw [Map.Link.src_quot,Map.Link.tgt_quot,Map.src_link _ (R.J.dom_all _),Map.tgt_link _ (R.J.dom_all _),
    Map.link_cutT _ u] at h
  exact h.mpr b
  all_goals exact R.J.dom_all _

omit [D.Ab] in
theorem cover (X : D.Ob) : ∃ p : D.Arr, p.tgt = X ∧ R.Good p.src ∧ p.Epi := by
  obtain ⟨p,t,b,e⟩ := W.exists_cover (R.J.ob X)
  obtain ⟨l,h⟩ := Map.EssSurj.ess_surj (F := R.J) p.src
  obtain ⟨q,v,k⟩ := R.J.arr_surjT (X := l.src) (Y := X)
    (g := Arr.comp p l.iso) ⟨l.iso_on.src,t⟩
  refine ⟨q,v.tgt,?_,?_⟩
  · rw [Good,v.src,W.bundle_iso l.iso_on l.isIso,h]
    exact b
  · rw [← R.J.epi_arr_iffT,k]
    exact e.comp l.isIso.epi (l.iso_on.tgt.trans h)

omit [D.Ab] in
theorem flat {X : D.Ob} (b : R.Good X) : X.Flat := by
  exact R.J.flat_of_ob (Bundle.flat b)

def overOfAb [Std W] [D.RightExact] [D.Rectangle] : Over W.G where
  C := D
  η := R.eta
  charge := R.charge
  Bundle := R.Good
  bundle_iff := R.bundle_iff
  pos := R.pos
  torsion := R.torsion
  cover := R.cover
  one := (W.bundle_iso R.J.unit_on R.J.iso_unit).mpr W.bundle_one
  mul := R.good_mul
  flat := R.flat
  d_mul {A} h B := by
    rw [charge_obj,charge_obj,charge_obj,R.rank,R.rank]
    rw [W.d_iso (R.J.split_on ..) (R.J.iso_splitT ..), W.d_mul h]

end

variable [Std W] [D.RightExact] [D.Rectangle]

def strictOver : Over W.G :=
  let := R.ab
  R.overOfAb

omit [D.RightExact] [D.Rectangle] in
theorem strict_eta :
    letI := R.ab
    let := R.tag
    R.eta.Strict := by
  let := R.ab
  let := R.tag
  exact { toStrictSub := R.strictSub, toStrictQuot := R.strictQuot,
          toStrictTag := R.strictTag }

abbrev strict : R.strictOver.coh.Strict where
  tag := R.tag
  zero := R.strictZero
  strict := R.strict_eta
  roof := R.roof
  roof_tgt := R.roof_tgt
  roof_src := R.roof_src
  roof_epi := R.roof_epi
  roof_id := R.roof_id
  rename := R.rename
  compare := R.compare
  roof_mul := R.roof_mul
  roof_plus := R.roof_plus
  roof_tag := R.roof_entry
  roof_quot := R.roof_quot
  roof_sub := R.roof_sub

end Draft
end Conjectures.Bsd.SeedC03.Coh.SF
end

-- C03/Strict/Inverse
section
namespace Conjectures.Bsd.SeedC03.Coh.SF
open Sheet Sheet.Ob Sheet.Arr

namespace Draft
variable {W : Coh} {D : Sheet} [D.Tensor] (R : Draft W D)

theorem bridge_src (X) : (R.bridge.app X).src = W.η.ob (R.J.ob X) :=
  (R.bridge.on X).src
theorem bridge_tgt (X) : (R.bridge.app X).tgt = R.eta.ob X :=
  (R.bridge.on X).tgt
theorem bridge_app_iso (X) : (R.bridge.app X).Iso := R.bridge_iso X ((W.η.comp R.J).dom_all _)

theorem natural (f) :
    Arr.comp (R.eta.arr f) (R.bridge.app f.src) =
      Arr.comp (R.bridge.app f.tgt) (W.η.arr (R.J.arr f)) :=
  R.bridge.natural' f ((W.η.comp R.J).dom_all _) ((W.η.comp R.J).dom_all _)

theorem exists_inverseLink (A) :
    ∃ l : R.J.Link, l.tgt = A ∧ W.η.arr l.iso = R.bridge.app l.src := by
  obtain ⟨l,t⟩ := Map.EssSurj.ess_surj (F := R.J) A
  obtain ⟨f,s,i,e⟩ := R.rename_iso (X := l.src)
    (i := Arr.comp (W.η.arr l.iso) ((R.bridge.app l.src).inv)) (by rw [src_comp,src_inv,bridge_tgt]) ((W.η.iso_arrT l.isIso).comp (R.bridge_app_iso _).inv (by rw [tgt_inv,bridge_src,Map.src_arr,l.iso_on.src]))
  refine ⟨⟨f.tgt,A,R.J.dom_all _,Arr.comp (l.iso) ((R.J.arr f).inv),⟨by rw [src_comp,src_inv,Map.tgt_arr],l.iso_on.tgt.trans t⟩,l.isIso.comp (R.J.iso_arrT i).inv (by rw [tgt_inv,Map.src_arr,s,l.iso_on.src])⟩,rfl,?_⟩
  change W.η.arr (Arr.comp (l.iso) (_)) = R.bridge.app f.tgt
  have h := R.natural f
  rw [s,e,comp_assoc,(R.bridge_app_iso _).inv_comp,comp_id (by rw [Map.src_arr,l.iso_on.src,bridge_src])] at h
  rw [Map.arr_compT _ (by rw [tgt_inv,Map.src_arr,s,l.iso_on.src]),Map.arr_invT _ (R.J.iso_arrT i),h,comp_assoc,(W.η.iso_arrT (R.J.iso_arrT i)).comp_inv,comp_id (by rw [bridge_src,Map.tgt_arr,Map.tgt_arr])]

variable {c : W.C.Map D} [c.Sym] [c.Total]

structure GoodCounit (ε : (R.J.comp c).Trans W.C.idMap) : Prop where
  iso : ε.IsIso
  monoidal : ε.Monoidal
  aligned (A) : W.η.arr (ε.app A) = R.bridge.app (c.ob A)

namespace GoodCounit
variable {R}
variable {ε : (R.J.comp c).Trans W.C.idMap} (h : R.GoodCounit ε)
include h

omit [c.Total] in
theorem eta_ob (A) : R.eta.ob (c.ob A) = W.η.ob A := by
  have q := congrArg Arr.tgt (h.aligned A).symm
  rwa [bridge_tgt,Map.tgt_arr,(ε.on A).tgt,Map.inclusion_ob] at q

theorem eta_arr (f) : R.eta.arr (c.arr f) = W.η.arr f := by
  have t := h.eta_ob f.src
  have x := ε.on f.src
  have y := ε.on f.tgt
  apply (R.bridge_app_iso (c.arr f).src).epi.cancel (by rw [bridge_tgt,Map.src_arr,Map.src_arr,Map.src_arr]) (by rw [bridge_tgt,Map.src_arr,Map.src_arr,t])
  rw [R.natural,Map.tgt_arr,Map.src_arr,← h.aligned,← h.aligned,
    ← Map.arr_compT _ (by rw [Map.tgt_arr,Map.tgt_arr,y.src]; rfl),← Map.arr_compT _ (by rw [x.tgt]; rfl)]
  exact congrArg W.η.arr (ε.natural' f ((R.J.comp c).dom_all _) ((R.J.comp c).dom_all _)).symm

omit [c.Total] in
theorem eta_unit (m : R.bridge.Monoidal) :
    R.eta.arr c.unit = W.η.unit := by
  have t := h.eta_ob 1
  apply (R.bridge_app_iso c.unit.src).epi.cancel (by rw [bridge_tgt,Map.src_arr]) (by rw [bridge_tgt,Map.src_unit,t,Map.src_unit])
  have x := ε.on 1
  have a := m.unit
  have b := h.monoidal.unit
  rw [Map.unit_eq_one,one_comp (by first | exact (R.bridge.on 1).tgt.trans R.eta.ob_one | exact x.tgt),Map.comp_unit] at a b
  rw [R.natural,Map.src_unit,Map.tgt_unit,a,← h.aligned,b,comp_assoc,
    ← Map.arr_compT _ (by rw [Map.tgt_arr,Map.tgt_unit,Map.src_unit])]

theorem eta_split (m : R.bridge.Monoidal) (A B) :
    R.eta.arr (c.split A B) = W.η.split A B := by
  have t := h.eta_ob (A * B)
  apply (R.bridge_app_iso (c.split A B).src).epi.cancel (by rw [bridge_tgt,Map.src_arr]) (by rw [bridge_tgt,Map.src_split,t,Map.src_split])
  have x := ε.on A
  have y := ε.on B
  have z := ε.on (A * B)
  have a := m.split (c.ob A) (c.ob B) ((W.η.comp R.J).dom_all _) ((W.η.comp R.J).dom_all _)
  have b := h.monoidal.split A B ((R.J.comp c).dom_all _) ((R.J.comp c).dom_all _)
  rw [Map.split_idT,id_comp (by first | exact (R.bridge.on (c.ob A * c.ob B)).tgt.trans (R.eta.ob_mulT ..) | exact z.tgt),Map.comp_split] at a b
  rw [R.natural,Map.src_split,Map.tgt_split,a,← h.aligned,
    ← h.aligned,← h.aligned,b]

  rw [comp_assoc,comp_assoc,← comp_assoc,W.η.split_nat_onT (show Arr.On (ε.app A) (R.J.ob (c.ob A)) A from x) (show Arr.On (ε.app B) (R.J.ob (c.ob B)) B from y),
    comp_assoc, ← Map.arr_compT _ (f := R.J.arr (c.split A B)) (by rw [Map.tgt_arr,Map.tgt_split,Map.src_split]), ← Map.arr_compT _ (by rw [tgt_comp,Map.tgt_split,src_mul,x.src,y.src]; rfl)]

variable [Std W] [D.RightExact] [D.Rectangle] [c.PP] [c.IsEquiv]

theorem replacement (m : R.bridge.Monoidal) : Nonempty (Replacement W) := by
  refine ⟨@Replacement.mk W R.strictOver R.strict c (inferInstance : c.Total) (inferInstance : c.PP)
    (inferInstance : c.Sym) (inferInstance : c.IsEquiv) h.eta_ob h.eta_arr
    (h.eta_unit m) (h.eta_split m) ?_ ?_⟩
  · exact fun A => W.bundle_iso (ε.on A) (h.iso A ((R.J.comp c).dom_all _))
  · let := R.ab
    intro A
    change R.charge.obj (c.ob A) = _
    rw [charge_obj]
    exact W.d_iso (ε.on A) (h.iso A ((R.J.comp c).dom_all _))

end GoodCounit
end Draft
end Conjectures.Bsd.SeedC03.Coh.SF
end

-- C03/Strict/Proof
section
namespace Conjectures.Bsd.SeedC03.Coh.SF
open Sheet Sheet.Ob Sheet.Arr

local instance (W : Coh) : Std W where
  sub t m b := b.of_mono t m
  faithful p b := b.ext ⟨rfl,rfl⟩ ⟨p.src.symm,p.tgt.symm⟩
  plus _ _ := W.bundle_plus
  of_zero := W.bundle_of_full
  of_mul h := h.of_mul

namespace Draft
variable {W : Coh} {D : Sheet} [D.Tensor] [D.RightExact] [D.Rectangle]

theorem present (R : Draft W D) (h : R.bridge.Monoidal) :
    Nonempty (Replacement W) := by
  choose l t g using R.exists_inverseLink
  let s : W.C.idMap.LiftData R.J := ⟨l, fun _ => t _⟩
  suffices z : R.GoodCounit s.compare from z.replacement h
  refine ⟨s.isIso_compare, s.monoidal_compare, fun A => ?_⟩
  rw [s.compare_app (W.C.idMap.dom_all _)]
  exact g A

end Draft

namespace New

variable (W : Coh)

def adjust : (W.η.comp (J W)).Section where
  l := bridge
  src _ := bridge_src _

theorem ob (X : (D W).Ob) : (adjust W).replace.ob X = (lab X).l.tgt := rfl

theorem arr (f : (D W).Arr) : (adjust W).replace.arr f = generic f := by
  rw [(adjust W).replace_arr (on_self f) ((W.η.comp (J W)).dom_all _) ((W.η.comp (J W)).dom_all _)]
  exact bridge_arr f

theorem eta_add : (adjust W).replace.StrictAdd where
  zero := (ob W _).trans generic_zero
  fst _ _ _ _ := by rw [arr, generic_fst, ob, ob]
  snd _ _ _ _ := by rw [arr, generic_snd, ob, ob]

def draft : Draft W (D W) where
  J := J W
  eta := (adjust W).replace
  eta_add := eta_add W
  eta_mul := (adjust W).strictMul bridge_one (fun _ _ _ _ => bridge_mul ..)
  bridge := (adjust W).compare
  bridge_iso := (adjust W).isIso_compare
  roof := roof
  roof_tgt := tgt_roof
  roof_src := roof_src
  roof_epi := roof_epi
  roof_id := roof_id _
  rename e b hi s := by
    rw [ob] at s
    simp only [arr]
    exact rename e b hi s
  compare i e := by
    rw [arr, ob] at e
    exact compare i e
  roof_mul := roof_mul _ _
  roof_plus := roof_add

theorem present : Nonempty (Replacement W) :=
  (draft W).present (adjust W).monoidal_compare

end New

end Conjectures.Bsd.SeedC03.Coh.SF
end

end
