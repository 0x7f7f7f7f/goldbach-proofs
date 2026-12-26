import Mathlib
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.Whisker

/- Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
HW denotes OAI/NumberTheory/HeckeWeil. The other modules are under
OAI/NumberTheory/BSD/RADCOM. Operations use the verified BSD signatures. -/

open Conjectures.Bsd.SeedC03

/- Cat.Builder.WhiskerCoherence -/
noncomputable section FromCatBuilderWhiskerCoherence

section

noncomputable section

namespace Conjectures.Bsd.SeedC03.Builder

open Sheet Ob Arr

namespace Whiskering.Lift
variable {C : Sheet} {t : Whiskering C} {w : Wires C} (l : t.Lift w)
variable {X Y Z : C.Ob} {U V W : C.Cut} {f g : C.Arr}

theorem LLcut (X Y) (hu : U ≤ Z.full) :
    (l.L (t.prod X Y)).cut U = (l.L X).cut ((l.L Y).cut U) := by
  rw [l.cutL _ hu, l.cutL _ (l.leL Y hu), l.cutL _ hu, l.cyl_prod X Y hu]

theorem LL (X Y f) :
    (l.L (t.prod X Y)).arr f = (l.L X).arr ((l.L Y).arr f) := by
  refine w.arr_eq (l.L (t.prod X Y)) ((l.L X).comp (l.L Y)) ?_ (fun _ _ => l.LLcut X Y) f
  intro a wa
  rw [Map.comp_arr, l.arrL _ wa, l.arrL _ wa, l.arrL X (l.left_wire Y wa), l.left_prod X Y wa]

theorem RLcut_slide_one (X Z) (hv : V ≤ Y.full) :
    ((l.R Y).arr (t.braid Z X)).map ((l.L (t.prod Z X)).cut V) ≤
      (l.L (t.prod X Z)).cut V := by
  have h := l.slides_wire (l.braid_wire Z X) hv
  rw [l.src_braid, l.tgt_braid] at h
  exact h

theorem RLcut_slide (X Z) (hv : V ≤ Y.full) :
    ((l.R Y).arr (t.braid Z X)).map ((l.L (t.prod Z X)).cut V) =
      (l.L (t.prod X Z)).cut V := by
  refine le_antisymm (l.RLcut_slide_one X Z hv) (le_trans ?_
    (map_mono _ (l.RLcut_slide_one Z X hv)))
  rw [← map_comp, ← Map.arr_compT, l.braid_braid, Map.arr_idT, map_id, l.obR,
    inf_eq_left.mpr (l.leL _ hv)]
  simp [l.src_braid, l.tgt_braid]

theorem RLcut (X Z) (hv : V ≤ Y.full) :
    (l.R Z).cut ((l.L X).cut V) = (l.L X).cut ((l.R Z).cut V) := by
  have le : (l.L Z).cut V ≤ (t.braid Z Y).src.full := by
    rw [l.src_braid]; exact l.leL _ hv
  rw [← l.swapL Z (l.leL X hv), l.hex', map_comp, ← l.LLcut Z X hv,
    l.RLcut_slide X Z hv, l.LLcut X Z hv,
    ← (l.L X).cut_mapT le, l.swapL Z hv]

theorem RL_square (X Z f) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (t.braid Z (t.prod X f.tgt)) ((l.L Z).arr ((l.L X).arr f))) =
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp ((l.L X).arr ((l.R Z).arr f)) (t.braid Z (t.prod X f.src))) := by
  have e := l.inter_wire (l.braid_wire Z X) f
  unfold Inter at e
  rw [l.src_braid, l.tgt_braid] at e
  rw [l.hex', l.hex', ← l.LL, comp_assoc, ← e, l.LL, ← comp_assoc,
    ← Map.arr_compT, l.braidL, Map.arr_compT, comp_assoc]
  all_goals simp [l.src_braid, l.tgt_braid]

theorem RL (X Z f) :
    (l.R Z).arr ((l.L X).arr f) = (l.L X).arr ((l.R Z).arr f) := by
  rw [l.arrR, Map.src_arr, Map.tgt_arr, l.obL, l.obL, ← comp_assoc, l.RL_square,
    comp_assoc, l.braid_braid, comp_id]
  simp [l.prod_assoc]

theorem RRcut (Y Z) (hu : U ≤ X.full) :
    (l.R Z).cut ((l.R Y).cut U) = (l.R (t.prod Y Z)).cut U := by
  have le (T) : (l.L T).cut U ≤ (t.braid T X).src.full := by
    rw [l.src_braid]; exact l.leL _ hu
  rw [← l.swapL Y hu, (l.R Z).cut_mapT (le Y), l.RLcut Y Z hu,
    ← l.swapL Z hu, (l.L Y).cut_mapT (le Z), ← l.LLcut Y Z hu, ← map_comp,
    ← l.hex, l.swapL _ hu]

theorem RR (Y Z f) :
    (l.R Z).arr ((l.R Y).arr f) = (l.R (t.prod Y Z)).arr f := by
  rw [l.arrR Y, Map.arr_compT, Map.arr_compT, l.RL,
    l.arrR Z f, Map.arr_compT, Map.arr_compT, ← l.LL, l.arrR (t.prod Y Z),
    l.hex Y Z f.tgt, l.hex' Y Z f.src]
  · simp only [comp_assoc]
  all_goals simp [l.src_braid, l.tgt_braid]

theorem unitLcut (hu : U ≤ X.full) : (l.L t.unit).cut U = U := by
  rw [l.cutL _ hu, l.cyl_unit hu]

theorem unitL (f) : (l.L t.unit).arr f = f := by
  refine w.arr_eq (l.L t.unit) C.idMap ?_ (fun _ _ => l.unitLcut) f
  intro a wa
  rw [l.arrL _ wa, l.left_unit wa]; rfl

include l in
theorem unit_braid (X : C.Ob) : t.braid X t.unit = X.id := by
  have r : (l.R t.unit).arr (t.braid X t.unit) = t.braid X t.unit := by
    rw [l.arrR, l.src_braid, l.tgt_braid, l.prod_unit, l.unit_prod, l.unitL,
      ← comp_assoc, l.braid_braid, id_comp]
    rw [l.tgt_braid, l.unit_prod, l.prod_unit]
  have s : (t.braid X t.unit).src = X := by rw [l.src_braid, l.prod_unit]
  refine l.braid_cancel (X := X) (Y := t.unit) ?_ ?_ ?_
  · rw [l.tgt_braid, l.unit_prod, l.prod_unit]
  · rw [tgt_id, l.prod_unit]
  · rw [comp_id s]
    have e := l.hex' t.unit t.unit X
    rw [l.unit_prod, l.unitL, r] at e
    exact e.symm

theorem unitRcut (hu : U ≤ X.full) : (l.R t.unit).cut U = U := by
  have e := l.swapR t.unit hu
  have le := l.leR t.unit hu
  rw [l.prod_unit] at le
  rwa [l.unit_braid, map_id, inf_eq_left.mpr le, l.unitLcut hu] at e

theorem unitR (f) : (l.R t.unit).arr f = f := by
  have e := l.braidR t.unit f
  rwa [l.unit_braid, l.unit_braid,
    id_comp (by simp [l.prod_unit]), l.unitL, comp_id rfl] at e

end Whiskering.Lift

end Conjectures.Bsd.SeedC03.Builder

end
end
end FromCatBuilderWhiskerCoherence

/- Cat.Builder.WhiskerRects -/
noncomputable section FromCatBuilderWhiskerRects

section

noncomputable section

namespace Conjectures.Bsd.SeedC03.Builder

open Sheet Ob Arr

namespace Whiskering.Lift
variable {C : Sheet} {t : Whiskering C} {w : Wires C} (l : t.Lift w)
variable {X Y Z : C.Ob} {U V W : C.Cut} {f g : C.Arr}

def box (X Y) (U V) := (l.R Y).cut U ⊓ (l.L X).cut V

theorem box_eq (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    l.box X Y U V = t.rect X Y U V := by
  rw [box, l.cutR _ hu, l.cutL _ hv]; rfl

theorem box_full_left (X) (hv : V ≤ Y.full) :
    l.box X Y X.full V = (l.L X).cut V := by
  rw [box, l.fullR, inf_eq_right.mpr (l.leL X hv)]

theorem box_full_right (hu : U ≤ X.full) (Y) :
    l.box X Y U Y.full = (l.R Y).cut U := by
  rw [box, l.fullL, inf_eq_left.mpr (l.leR Y hu)]

theorem box_le (hu : U ≤ X.full) (Y V) :
    l.box X Y U V ≤ (t.prod X Y).full :=
  inf_le_left.trans (l.leR Y hu)

theorem box_mono (X Y) (h : U ≤ V) (W) : l.box X Y U W ≤ l.box X Y V W :=
  inf_le_inf (Map.cut_mono _ h) le_rfl

theorem swap_box (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    (t.braid X Y).map (l.box X Y U V) = l.box Y X V U := by
  rw [box, box, map_inf, l.swapR Y hu, l.swapL X hv, inf_comm]
  rw [(l.iso_braid X Y).1]; exact bot_le

theorem box_inf (hu : U ≤ X.full) (hv : V ≤ X.full) (Y W) :
    l.box X Y (U ⊓ V) W = l.box X Y U W ⊓ l.box X Y V W := by
  rw [box, Map.cut_infT _ hu hv, box, box, inf_inf_inf_comm, inf_idem]

theorem box_assoc (hu : U ≤ X.full) (hv : V ≤ Y.full) (hw : W ≤ Z.full) :
    l.box (t.prod X Y) Z (l.box X Y U V) W =
      l.box X (t.prod Y Z) U (l.box Y Z V W) := by
  unfold box
  rw [Map.cut_infT _ (l.leR Y hu) (l.leL X hv), Map.cut_infT _ (l.leR Z hv) (l.leL Y hw),
    l.RRcut Y Z hu, l.RLcut X Z hv, l.LLcut X Y hw, inf_assoc]

theorem ker_box (hu : U ≤ f.src.full) (Y V) :
    l.box f.src Y U V ⊓ ((l.R Y).arr f).ker = l.box f.src Y (U ⊓ f.ker) V := by
  rw [box, box, ← Map.cut_kerT, Map.cut_infT _ hu (ker_le_full _),
    inf_right_comm]

theorem comap_box (hf : l.Slides f) (hu : U ≤ f.tgt.full) (hv : V ≤ Y.full) :
    l.box f.src Y (f.comap U) V = (l.L f.src).cut V ⊓
      ((l.R Y).arr f).comap (l.box f.tgt Y U V) := by
  have le : (l.L f.src).cut V ≤ ((l.R Y).arr f).src.full := by
    rw [Map.src_arr, l.obR]
    exact l.leL _ hv
  rw [box, box, Map.cut_comapT _ hu, comap_inf, inf_left_comm ((l.L f.src).cut V),
    inf_eq_left.mpr ((map_le_iff_le_comap le).mp (hf hv))]

open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable [C.Length] (r : t.RankTest len)
include r

theorem box_len (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    len (l.box X Y U V) = len U * len V := by rw [l.box_eq hu hv, r hu hv]

variable [C.Ranked]

omit r in
private theorem eq (h : U ≤ V) (e : len U = len V) : U = V :=
  h.eq_or_lt.resolve_right fun h => (Ranked.strict h).ne e

theorem box_sup (hu : U ≤ X.full) (hv : V ≤ X.full) (hw : W ≤ Y.full) :
    l.box X Y (U ⊔ V) W = l.box X Y U W ⊔ l.box X Y V W := by
  symm
  refine eq (sup_le (l.box_mono X Y le_sup_left W) (l.box_mono X Y le_sup_right W)) ?_
  apply add_left_cancel (a := len (l.box X Y U W ⊓ l.box X Y V W))
  rw [len_val, ← l.box_inf hu hv, l.box_len r hu hw, l.box_len r hv hw,
    l.box_len r (inf_le_left.trans hu) hw, l.box_len r (sup_le hu hv) hw,
    ← add_mul, ← add_mul, len_val]

omit [C.Ranked] r in
private theorem nullity (hu : U ≤ f.src.full) : len (f.map U) + len (U ⊓ f.ker) = len U :=
  (Length.charge C).map f hu

theorem map_box_of (hf : l.Slides f) (hu : U ≤ f.src.full) (hv : V ≤ Y.full) :
    ((l.R Y).arr f).map (l.box f.src Y U V) = l.box f.tgt Y (f.map U) V := by
  apply eq
  · apply le_inf
    · rw [Map.cut_mapT _ hu]
      exact map_mono _ inf_le_left
    · exact (map_mono _ inf_le_right).trans (hf hv)
  · have le : l.box f.src Y U V ≤ ((l.R Y).arr f).src.full := by
      rw [Map.src_arr, l.obR]; exact l.box_le hu Y V
    apply add_right_cancel (b := len (l.box f.src Y U V ⊓ ((l.R Y).arr f).ker))
    rw [nullity le, l.ker_box hu, l.box_len r hu hv, l.box_len r (map_le_full ..) hv,
      l.box_len r (inf_le_left.trans hu) hv, ← add_mul, nullity hu]

theorem slides (f) : l.Slides f := by
  intro Y V hv
  obtain ⟨U,a,b,wa,wb,h⟩ := w.exists_cover f
  have e := l.map_box_of r (l.slides_wire wa) h.full hv
  rw [h.surj, h.src, l.box_full_left _ hv] at e
  rw [← e]
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  rw [(h.pp (l.R Y)).eq x hx.1, ← h.tgt]
  have hx' : x ∈ (l.L b.src).cut V := by rw [← h.mid]; exact hx.2
  exact l.slides_wire wb hv ⟨x,hx',rfl⟩

theorem inter (f g) : l.Inter f g :=
  l.inter_of_slides (l.slides r f) g

theorem mapR_box (hu : U ≤ f.src.full) (hv : V ≤ Y.full) :
    ((l.R Y).arr f).map (l.box f.src Y U V) = l.box f.tgt Y (f.map U) V :=
  l.map_box_of r (l.slides r _) hu hv

theorem mapL_box (hu : U ≤ X.full) (hv : V ≤ g.src.full) :
    ((l.L X).arr g).map (l.box X g.src U V) = l.box X g.tgt U (g.map V) := by
  rw [← l.swap_box hv hu, ← map_comp, ← l.braidR, map_comp, l.mapR_box r hv hu,
    l.swap_box (map_le_full ..) hu]

end Whiskering.Lift

end Conjectures.Bsd.SeedC03.Builder

end
end
end FromCatBuilderWhiskerRects

/- Cat.Builder.WhiskerTensor -/
noncomputable section FromCatBuilderWhiskerTensor

section

noncomputable section

namespace Conjectures.Bsd.SeedC03.Builder

open Sheet Ob Arr

namespace Whiskering.Lift
variable {C : Sheet} {t : Whiskering C} {w : Wires C} (l : t.Lift w)
variable {X Y Z : C.Ob} {U V W : C.Cut} {f g : C.Arr}

def tensorArr (f g : C.Arr) :=
  (Conjectures.Bsd.SeedC03.Sheet.Arr.comp ((l.L f.tgt).arr g) ((l.R g.src).arr f))

@[simp] theorem src_tensorArr (f g) : (l.tensorArr f g).src = t.prod f.src g.src := by
  simp [tensorArr]

@[simp] theorem tgt_tensorArr (f g) : (l.tensorArr f g).tgt = t.prod f.tgt g.tgt := by
  simp [tensorArr]

@[simp] theorem tensorL (X : C.Ob) (g) : l.tensorArr X.id g = (l.L X).arr g := by
  simp [tensorArr, Map.arr_idT]

@[simp] theorem tensorR (f) (Y : C.Ob) : l.tensorArr f Y.id = (l.R Y).arr f := by
  simp [tensorArr, Map.arr_idT]

theorem tensorAssoc (f g h) :
    l.tensorArr (l.tensorArr f g) h = l.tensorArr f (l.tensorArr g h) := by
  rw [tensorArr, tgt_tensorArr]
  conv => rhs; rw [tensorArr, src_tensorArr]
  unfold tensorArr
  rw [l.LL, Map.arr_compT, l.RL, l.RR, Map.arr_compT, comp_assoc]
  all_goals simp

theorem tensorAdd (p : f.Par g) (h) :
    l.tensorArr (f + g) h = l.tensorArr f h + l.tensorArr g h := by
  unfold tensorArr
  rw [tgt_add, Map.arr_addT _ p, comp_add _ (Map.arr_par _ p), p.tgt]

open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable [C.Length] [C.Ranked] (r : t.RankTest len)
include r

theorem tensorBraid (f g) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (t.braid f.tgt g.tgt) (l.tensorArr f g)) =
      (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (l.tensorArr g f) (t.braid f.src g.src)) := by
  have e := l.inter r g f
  unfold Inter at e
  unfold tensorArr
  rw [← comp_assoc, l.braidL, comp_assoc, l.braidR, ← comp_assoc, e]

theorem tensorComp {h k : C.Arr} (e : g.tgt = f.src) (e' : k.tgt = h.src) :
    l.tensorArr ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp f g)) ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp h k)) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (l.tensorArr f h) (l.tensorArr g k)) := by
  have i := l.inter r f k
  unfold Inter at i
  unfold tensorArr
  rw [tgt_comp, src_comp, Map.arr_compT _ e', Map.arr_compT _ e, comp_assoc]
  rw [← comp_assoc ((l.L f.tgt).arr k), i, e', e]
  simp only [comp_assoc]

abbrev tensor : C.Tensor where
  obMonoid := {
    one := t.unit
    mul := t.prod
    one_mul := l.unit_prod
    mul_one := l.prod_unit
    mul_assoc := l.prod_assoc
  }
  arrMonoid := {
    one := t.unit.id
    mul := l.tensorArr
    one_mul f := (l.tensorL _ f).trans (l.unitL f)
    mul_one f := (l.tensorR f _).trans (l.unitR f)
    mul_assoc := l.tensorAssoc
  }
  braid := t.braid
  src_mul := l.src_tensorArr
  tgt_mul := l.tgt_tensorArr
  id_one := rfl
  id_mul X Y := by
    change (t.prod X Y).id = l.tensorArr X.id Y.id
    rw [l.tensorL, Map.arr_idT, l.obL]
  comp_mul_comp := l.tensorComp r
  addMul := l.tensorAdd
  braid_on := l.braid_on
  braid_braid X Y := l.braid_braid Y X
  braid_nat := l.tensorBraid r
  braid_mul X Y Z := by
    change t.braid (t.prod X Y) Z =
      (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (l.tensorArr (t.braid X Z) Y.id) (l.tensorArr X.id (t.braid Y Z)))
    rw [l.tensorR, l.tensorL]; exact l.hex ..

def template : @RectTemplate C (l.tensor r) :=
  let := l.tensor r
  {
    op := l.box
    unit hu := (l.box_full_right hu t.unit).trans (l.unitRcut hu)
    assoc := l.box_assoc
    full X Y := (l.box_full_left X le_rfl).trans (l.fullL X Y)
    sup := l.box_sup r
    map {f g _ _} hu hv := by
      change (l.tensorArr f g).map _ = _
      rw [tensorArr, map_comp, l.mapR_box r hu hv, l.mapL_box r (map_le_full ..) hv]
    swap := l.swap_box
  }

include l
theorem hasExtension : t.HasExtension w := by
  let := l.tensor r
  let := (l.template r).rectangle
  have mul {X Y : C.Ob} {U V} (hu : U ≤ X.full) (hv : V ≤ Y.full) :
      U * V = l.box X Y U V := (l.template r).mul_eq hu hv
  have left (X : C.Ob) {Y : C.Ob} {V} (hv : V ≤ Y.full) :
      X.full * V = (l.L X).cut V := (mul le_rfl hv).trans (l.box_full_left X hv)
  have right {X : C.Ob} {U} (Y : C.Ob) (hu : U ≤ X.full) :
      U * Y.full = (l.R Y).cut U := (mul hu le_rfl).trans (l.box_full_right hu Y)
  refine ⟨l.tensor r, (l.template r).rectangle, ?_, ?_⟩
  · exact {
      inf_mul := fun hu hv hw => by
        rw [mul (inf_le_left.trans hu) hw, mul hu hw, mul hv hw, l.box_inf hu hv]
      comap_mul := fun {f Y _ _} hu hv => by
        rw [mul (comap_le_full ..) hv, mul hu hv, left _ hv,
          show f * Y.id = _ from l.tensorR f Y, l.comap_box (l.slides r f) hu hv]
      exchange := fun hu hv => by rw [right _ hu, left _ hv, mul hu hv]; rfl
    }
  · exact {
      one := rfl
      mul _ _ := rfl
      swap _ _ := rfl
      left X _ wg := (l.tensorL X _).trans (l.arrL X wg)
      right Y wf := (l.tensorR _ Y).trans (l.right Y wf)
      cyl X _ _ hv := (left X hv).trans (l.cutL X hv)
      cylR Y hu := (right Y hu).trans (l.cutR Y hu)
      rect hu hv := (mul hu hv).trans (l.box_eq hu hv)
    }

end Whiskering.Lift

end Conjectures.Bsd.SeedC03.Builder

end
end
end FromCatBuilderWhiskerTensor

/- Cat.Builder.WhiskeringService -/
noncomputable section FromCatBuilderWhiskeringService

section

noncomputable section

namespace Conjectures.Bsd.SeedC03.Builder

theorem whiskering_available : Whiskering.Available where
  hasExtension h r := by
    obtain ⟨l⟩ := h.exists_lift
    exact l.hasExtension r

end Conjectures.Bsd.SeedC03.Builder

end
end
end FromCatBuilderWhiskeringService
