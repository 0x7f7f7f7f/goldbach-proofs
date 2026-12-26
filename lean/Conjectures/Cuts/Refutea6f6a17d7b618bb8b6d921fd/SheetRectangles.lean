import Mathlib
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.SheetTensor

/- Adapted from the verified BSD community modules ClosureC08OptimizerTheory.M12_Wave.
Original source openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Only the category sections used by the page construction are included.
The pointed ultralimit is supplied by the record model. -/

noncomputable section

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TensorComp --- -/
namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Arr Ob
variable {C D E : Sheet} [C.Tensor] [D.Tensor] [E.Tensor]

@[simp] theorem _s_mul_le_full {C : Sheet} [C.Tensor] [C.Rectangle] {X Y : C.Ob} {U V : C.Cut} (hu : U ≤ X.full) (hv : V ≤ Y.full) : U * V ≤ (X * Y).full := Cut.mul_le_full hu hv
@[simp] theorem _s_cross_le_full {C : Sheet} [C.Tensor] [C.Rectangle] {X Y : C.Ob} {U V : C.Cut} (hu : U ≤ X.full) (hv : V ≤ Y.full) : Ob.cross X Y U V ≤ (X * Y).full := sup_le (Cut.mul_le_full hu le_rfl) (Cut.mul_le_full le_rfl hv)
@[simp] theorem _s_comap_le_mul {C : Sheet} [C.Tensor] (f g : C.Arr) (U : C.Cut) : (f * g).comap U ≤ (f.src * g.src).full := by rw [← Arr.src_mul]; exact Arr.comap_le_full ..
@[simp] theorem _s_im_le_mul {C : Sheet} [C.Tensor] (f g : C.Arr) : (f * g).im ≤ (f.tgt * g.tgt).full := by rw [← Arr.tgt_mul]; exact Arr.im_le_full ..
@[simp] theorem _s_map_le_mul {C : Sheet} [C.Tensor] (f g : C.Arr) (U : C.Cut) : (f * g).map U ≤ (f.tgt * g.tgt).full := by rw [← Arr.tgt_mul]; exact Arr.map_le_full ..
@[simp] theorem _s_ker_le_mul {C : Sheet} [C.Tensor] (f g : C.Arr) : (f * g).ker ≤ (f.src * g.src).full := by rw [← Arr.src_mul]; exact Arr.ker_le_full ..
@[simp] theorem _s_im_le_of_tgt {C : Sheet} {f : C.Arr} {B : C.Ob} (h : f.tgt = B) : f.im ≤ B.full := h ▸ Arr.im_le_full f
@[simp] theorem _s_ker_le_of_src {C : Sheet} {f : C.Arr} {A : C.Ob} (h : f.src = A) : f.ker ≤ A.full := h ▸ Arr.ker_le_full f
@[simp] theorem _s_map_le_of_tgt {C : Sheet} {f : C.Arr} {B : C.Ob} (U : C.Cut) (h : f.tgt = B) : f.map U ≤ B.full := h ▸ Arr.map_le_full f U
@[simp] theorem _s_comap_le_of_src {C : Sheet} {f : C.Arr} {A : C.Ob} (U : C.Cut) (h : f.src = A) : f.comap U ≤ A.full := h ▸ Arr.comap_le_full f U
@[simp] theorem _s_dom_one {C D : Sheet} [C.Tensor] [D.Tensor] (F : C.Map D) [F.Sym] : F.Dom 1 := F.dom_one
@[simp] theorem _s_dom_mul {C D : Sheet} [C.Tensor] [D.Tensor] (F : C.Map D) [F.Sym] {X Y : C.Ob} (d : F.Dom X) (e : F.Dom Y) : F.Dom (X * Y) := F.dom_mul d e
@[simp] theorem _s_dom_sub {C D : Sheet} [C.Reg] (F : C.Map D) [F.ClosedSub] {X : C.Ob} (d : F.Dom X) (U : C.Cut) : F.Dom (X.sub U) := F.dom_sub d U
@[simp] theorem _s_dom_quot {C D : Sheet} [C.Coker] (F : C.Map D) [F.ClosedQuot] {X : C.Ob} (d : F.Dom X) (U : C.Cut) : F.Dom (X.quot U) := F.dom_quot d U
@[simp] theorem _s_cut_le_full {C D : Sheet} (F : C.Map D) [F.PP] {X : C.Ob} {U : C.Cut} (d : F.Dom X) (hu : U ≤ X.full) : F.cut U ≤ (F.ob X).full := F.cut_le_full d hu
@[simp] theorem _s_link_cut_le_full {C D : Sheet} (F : C.Map D) [F.PP] (l : F.Link) (U : C.Cut) : l.cut U ≤ l.tgt.full := l.cut_le_full U
@[simp] theorem _s_unit_epi {C D : Sheet} [C.Tensor] [D.Tensor] (F : C.Map D) [F.Sym] : F.unit.Epi := F.iso_unit.epi
@[simp] theorem _s_unit_mono {C D : Sheet} [C.Tensor] [D.Tensor] (F : C.Map D) [F.Sym] : F.unit.Mono := F.iso_unit.mono
@[simp] theorem _s_split_epi {C D : Sheet} [C.Tensor] [D.Tensor] (F : C.Map D) [F.Sym] {X Y : C.Ob} (d : F.Dom X) (e : F.Dom Y) : (F.split X Y).Epi := (F.iso_split d e).epi
@[simp] theorem _s_split_mono {C D : Sheet} [C.Tensor] [D.Tensor] (F : C.Map D) [F.Sym] {X Y : C.Ob} (d : F.Dom X) (e : F.Dom Y) : (F.split X Y).Mono := (F.iso_split d e).mono
@[simp] theorem _s_inf_le_full_l {C : Sheet} {X : C.Ob} {U V : C.Cut} (hu : U ≤ X.full) : U ⊓ V ≤ X.full := inf_le_left.trans hu
@[simp] theorem _s_inf_le_full_r {C : Sheet} {X : C.Ob} {U V : C.Cut} (hv : V ≤ X.full) : U ⊓ V ≤ X.full := inf_le_right.trans hv
@[simp] theorem _s_flat_biexact {C : Sheet} [C.Tensor] [C.Biexact] (X : C.Ob) : X.Flat := Ob.flat X
@[simp] theorem _s_comp_id_eq {C : Sheet} (f : C.Arr) (X : C.Ob) (h : f.src = X) : Arr.comp f X.id = f := Arr.comp_id h
@[simp] theorem _s_id_comp_eq {C : Sheet} (f : C.Arr) (X : C.Ob) (h : f.tgt = X) : Arr.comp X.id f = f := Arr.id_comp h

class TensorDomain (P : C.Ob → Prop) : Prop where
  one : P 1
  mul {X Y} : P X → P Y → P (X * Y)

instance : TensorDomain (C := C) (fun _ => True) := ⟨trivial, fun _ _ => trivial⟩
instance (F : C.Map D) [F.Sym] : TensorDomain F.Dom := ⟨F.dom_one, F.dom_mul⟩

namespace Map

section
variable (P : C.Ob → Prop) [AdditiveDomain P] [TensorDomain P]

instance : (inclusion P).Sym where
  dom_one := TensorDomain.one (P := P)
  dom_mul := TensorDomain.mul (P := P)
  unit := 1
  split X Y := (X * Y).id
  unit_on := by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))
  split_on _ _ := by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))
  unit_iso := by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))
  split_iso _ _ _ _ := by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))
  split_one_mul _ _ := by rw [Arr.comp_id (by simp), Monoid.one_mul]
  split_mul_one _ _ := by rw [Arr.comp_id (by simp), Monoid.mul_one]
  split_assoc _ _ _ _ _ _ := by simp [← id_mul, mul_assoc]
  natural _ _ _ _ _ _ := by simp [Arr.comp_id, Arr.id_comp]
  swap _ _ _ _ := by simp [Arr.comp_id, Arr.id_comp]

@[simp] theorem inclusion_unit : (inclusion P).unit = 1 := rfl
@[simp] theorem inclusion_split (X Y) : (inclusion P).split X Y = (X * Y).id := rfl

instance : (inclusion P).StrictMul where
  unit_one := rfl
  split_id _ _ _ _ := rfl

omit [TensorDomain P] in
instance [C.Tag] : (inclusion P).StrictTag where
  enter _ _ _ := rfl

instance [C.Tag] [C.Ab] : (inclusion P).Strict where

instance [C.Rectangle] : (inclusion P).Rect where
  split_cut _ _ _ _ _ _ _ _ := by
    simp only [inclusion_split, inclusion_cut]
    focus (rewrite [map_id, inf_eq_left.mpr]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

end

variable {X Y : C.Ob}

section
variable (G : D.Map E) (F : C.Map D) [F.Sym] [G.Sym]

private theorem dom_ob_one : G.Dom (F.ob 1) := by
  simpa [F.src_unit] using (G.dom_iso_iff F.iso_unit).mpr (by simpa [F.tgt_unit] using G.dom_one)

private theorem dom_ob_mul (d : (G.comp F).Dom X) (e : (G.comp F).Dom Y) :
    G.Dom (F.ob (X * Y)) := by
  simpa [F.src_split] using (G.dom_iso_iff (F.iso_split d.1 e.1)).mpr (by simpa [F.tgt_split] using G.dom_mul d.2 e.2)

private theorem unit_link :
    (Arr.comp (G.unit) (G.arr F.unit)) = (G.link (F.ob 1)).arr 1 F.unit := by
  symm
  apply Link.arr_eq _ _ (by rw [F.src_unit, G.src_link (dom_ob_one G F)]) (by simp [G.tgt_link (dom_ob_one G F)])
  focus (rewrite [G.iso_link (dom_ob_one G F), comp_id, Link.iso_one]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

private theorem split_link (d : (G.comp F).Dom X) (e : (G.comp F).Dom Y) :
    (Arr.comp (G.split (F.ob X) (F.ob Y)) (G.arr (F.split X Y))) =
    (G.link (F.ob (X * Y))).arr (G.link (F.ob X) * G.link (F.ob Y)) (F.split X Y) := by
  symm
  apply Link.arr_eq _ _ (by rw [F.src_split, G.src_link (dom_ob_mul G F d e)]) (by simp [G.tgt_link (dom_ob_mul G F d e)])
  focus (rewrite [G.iso_link (dom_ob_mul G F d e), comp_id, G.iso_mul_link d.2 e.2]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

omit [C.Tensor] [D.Tensor] [E.Tensor] [F.Sym] [G.Sym] in
private theorem comp_id_link_aux (d : (G.comp F).Dom X) :
    ((G.comp F).ob X).id = (G.link (F.ob X)).arr (G.link (F.ob X)) (F.ob X).id := by
  focus (rewrite [Link.arr_id_of, tgt_link, comp_ob]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

instance : (G.comp F).Sym where
  dom_one := ⟨F.dom_one, dom_ob_one G F⟩
  dom_mul d e := ⟨F.dom_mul d.1 e.1, dom_ob_mul G F d e⟩
  unit := (Arr.comp (G.unit) (G.arr F.unit))
  split X Y := (Arr.comp (G.split (F.ob X) (F.ob Y)) (G.arr (F.split X Y)))
  unit_on := by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))
  split_on _ _ := by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))
  unit_iso := Arr.Iso.comp G.iso_unit (G.iso_arr F.iso_unit (by rw [F.src_unit]; exact dom_ob_one G F)) (by simp [F.tgt_unit, G.src_unit])
  split_iso X Y d e := Arr.Iso.comp (G.iso_split d.2 e.2) (G.iso_arr (F.iso_split d.1 e.1) (by rw [F.src_split]; exact dom_ob_mul G F d e)) (by simp [F.tgt_split, G.src_split])
  split_one_mul X d := by
    have hd1 : (G.comp F).Dom 1 := ⟨F.dom_one, dom_ob_one G F⟩
    focus (rewrite [unit_link, comp_id_link_aux G F d, ← Link.arr_mul, split_link G F hd1 d, ← Link.arr_comp,
      F.split_one_mul d.1, Monoid.one_mul, Monoid.one_mul]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | exact hd1 | exact dom_ob_one G F | exact dom_ob_mul G F hd1 d | (simp [G.src_link (dom_ob_mul G F hd1 d), G.src_link (dom_ob_one G F), G.src_link d.2, F.src_split, F.tgt_split, F.src_unit, F.tgt_unit]; done) | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  split_mul_one X d := by
    have hd1 : (G.comp F).Dom 1 := ⟨F.dom_one, dom_ob_one G F⟩
    focus (rewrite [unit_link, comp_id_link_aux G F d, ← Link.arr_mul, split_link G F d hd1, ← Link.arr_comp,
      F.split_mul_one d.1, Monoid.mul_one, Monoid.mul_one]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | exact hd1 | exact dom_ob_one G F | exact dom_ob_mul G F d hd1 | (simp [G.src_link (dom_ob_mul G F d hd1), G.src_link (dom_ob_one G F), G.src_link d.2, F.src_split, F.tgt_split, F.src_unit, F.tgt_unit]; done) | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  split_assoc X Y Z d e k := by
    have hxy : (G.comp F).Dom (X * Y) := ⟨F.dom_mul d.1 e.1, dom_ob_mul G F d e⟩
    have hyz : (G.comp F).Dom (Y * Z) := ⟨F.dom_mul e.1 k.1, dom_ob_mul G F e k⟩
    focus (rewrite [split_link G F hxy k, split_link G F d hyz, split_link G F d e, split_link G F e k, comp_id_link_aux G F d, comp_id_link_aux G F k,
      ← Link.arr_mul, ← Link.arr_mul, ← Link.arr_comp, ← Link.arr_comp,
      F.split_assoc, Semigroup.mul_assoc, Semigroup.mul_assoc]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | exact hxy | exact hyz | exact dom_ob_mul G F hxy k | exact dom_ob_mul G F d hyz | exact dom_ob_mul G F d e | exact dom_ob_mul G F e k | (simp [Arr.on_iff, G.src_link (dom_ob_mul G F hxy k), G.src_link (dom_ob_mul G F d hyz), G.src_link (dom_ob_mul G F d e), G.src_link (dom_ob_mul G F e k), G.src_link d.2, G.src_link e.2, G.src_link k.2, G.src_link hxy.2, G.src_link hyz.2, F.src_split, F.tgt_split]; done) | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  natural f g d e k v := by
    have hds := dom_ob_mul G F d k
    have hdt := dom_ob_mul G F e v
    focus (rewrite [comp_arr, comp_arr, comp_arr, ← comp_assoc, G.split_nat_src, tgt_arr, tgt_arr,
      comp_assoc, comp_assoc, ← G.arr_comp, ← G.arr_comp, F.split_nat]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simpa [F.src_mul] using hds) | (simpa [F.tgt_mul] using hdt) | (simpa [F.src_split] using hds) | (simpa [F.tgt_split] using G.dom_mul d.2 k.2) | (simpa [F.tgt_split] using G.dom_mul e.2 v.2) | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  swap X Y d e := by
    have hd1 := dom_ob_mul G F d e
    have hd2 := dom_ob_mul G F e d
    focus (rewrite [comp_ob, comp_ob, comp_arr, ← comp_assoc, G.split_swap, comp_assoc, comp_assoc,
      ← G.arr_comp, ← G.arr_comp, F.split_swap]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simpa [Ob.src_swap] using hd1) | (simpa [Ob.tgt_swap] using hd2) | (simpa [F.src_split] using hd1) | (simpa [F.tgt_split] using G.dom_mul d.2 e.2) | (simpa [F.tgt_split] using G.dom_mul e.2 d.2) | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem comp_unit : (G.comp F).unit = (Arr.comp (G.unit) (G.arr F.unit)) := rfl
theorem comp_split (X Y) :
    (G.comp F).split X Y = (Arr.comp (G.split (F.ob X) (F.ob Y)) (G.arr (F.split X Y))) := rfl

instance [F.StrictMul] [G.StrictMul] : (G.comp F).StrictMul where
  unit_one := by focus (rewrite [comp_unit, unit_eq_one, unit_eq_one, arr_one, comp_one]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  split_id _ _ d e := by
    rw [comp_split, F.split_id d.1 e.1, G.split_id d.2 e.2,
      G.arr_id (G.dom_mul d.2 e.2), G.ob_mul d.2 e.2, id_comp (tgt_id _)]
    rfl

omit [F.Sym] [G.Sym] in
instance [C.Tag] [D.Tag] [E.Tag] [F.StrictTag] [G.StrictTag] :
    (G.comp F).StrictTag where
  enter _ _ _ := by focus (rewrite [comp_arr, F.arr_enter, G.arr_enter, comp_ob]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

instance [C.Tag] [D.Tag] [E.Tag] [C.Ab] [D.Ab] [E.Ab]
    [F.PP] [G.PP] [F.Strict] [G.Strict] : (G.comp F).Strict where

end

variable [C.Rectangle] [D.Rectangle] (F : C.Map D) [F.Sym] [F.PP] {U V : C.Cut}

theorem split_cut [F.Rect] (d : F.Dom X) (e : F.Dom Y)
    (u : U ≤ X.full) (v : V ≤ Y.full) :
    (F.split X Y).map (F.cut (U * V)) = F.cut U * F.cut V :=
  Rect.split_cut _ _ d e _ _ u v

theorem unit_cut : F.unit.map (F.cut 1) = 1 := by
  focus (rewrite [← full_one, cut_full, map_full, Epi.im, tgt_unit, full_one]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

namespace Link
variable {F}

theorem cut_one : (1 : F.Link).cut 1 = 1 := by
  rw [cut_eq _ (by simp [Ob.full_one]), iso_one, unit_cut]

theorem cut_mul [F.Rect] (l m : F.Link) (u : U ≤ l.src.full) (v : V ≤ m.src.full) :
    (l * m).cut (U * V) = l.cut U * m.cut V := by
  focus (rewrite [cut_eq, cut_eq, cut_eq, iso_mul, map_comp, split_cut, map_mul_cut]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

end Link

theorem cut_one [F.StrictMul] : F.cut 1 = 1 := by
  focus (rewrite [← full_one, cut_full, ob_one, full_one]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem cut_mul_of [F.StrictMul] [F.Rect] (d : F.Dom X) (e : F.Dom Y)
    (u : U ≤ X.full) (v : V ≤ Y.full) :
    F.cut (U * V) = F.cut U * F.cut V := by
  focus (rewrite [← F.split_cut d e, split_id, ← F.ob_mul, map_id, inf_eq_left.mpr]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem cut_mul [F.StrictMul] [F.Rect] [F.Total] (U V : C.Cut) :
    F.cut (U * V) = F.cut U * F.cut V := by
  induction U using Cut.induction_sup with
  | sup _ _ h k => rw [Cut.sup_mul_cut, cut_sup, h, k, cut_sup, Cut.sup_mul_cut]
  | single X U u =>
    induction V using Cut.induction_sup with
    | sup _ _ h k => rw [Cut.mul_sup_cut, cut_sup, h, k, cut_sup, Cut.mul_sup_cut]
    | single Y V v => exact F.cut_mul_of (F.dom_all X) (F.dom_all Y) u v

theorem split_cut_im {f g : C.Arr}
    (d : F.Dom f.src) (e : F.Dom f.tgt) (k : F.Dom g.src) (v : F.Dom g.tgt) :
    (F.split f.tgt g.tgt).map (F.cut (f.im * g.im)) = F.cut f.im * F.cut g.im := by
  focus (rewrite [← im_mul, cut_im, ← im_comp, ← split_nat, Epi.im_comp, im_mul, cut_im, cut_im]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

instance (priority := 100) [C.Reg] [F.ClosedSub] : F.Rect where
  split_cut X Y _ _ U V u v := by
    rw [← im_incl u, ← im_incl v]
    simpa only [tgt_incl] using F.split_cut_im (f := X.incl U) (g := Y.incl V)
      (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))

instance [E.Rectangle] (G : D.Map E) [G.Sym] [G.PP] [F.Rect] [G.Rect] :
    (G.comp F).Rect where
  split_cut X Y d e U V u v := by
    have k : G.Dom (F.ob (X * Y)) := ((G.comp F).dom_mul d e).2
    have t : F.cut (U * V) ≤ (F.split X Y).src.full := by rw [src_split]; (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))
    focus (rewrite [comp_split, map_comp, comp_cut, ← G.cut_map, F.split_cut, G.split_cut, comp_cut,
      comp_cut]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

end Map

end Conjectures.Bsd.SeedC03.Sheet

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor --- -/
namespace Conjectures.Bsd.SeedC03.Sheet.Map

variable {C D : Sheet} (F : C.Map D) [F.Total]
variable {X Y Z W : C.Ob} {U V : C.Cut} {f g : C.Arr}

theorem iso_plus_linkT (X : C.Ob) (Y : C.Ob) : ((HasPlus.plus (F.link X) (F.link Y))).iso = F.addator X Y :=
  F.iso_plus_link (F.dom_all _) (F.dom_all _)

theorem link_plusT (X : C.Ob) (Y : C.Ob) [F.StrictAdd] : F.link ((HasPlus.plus (X) (Y))) = (HasPlus.plus (F.link X) (F.link Y)) :=
  F.link_plus (F.dom_all _) (F.dom_all _)

theorem addator_pairT (h : f.src = g.src) :
    (Arr.comp (F.addator f.tgt g.tgt) (F.arr (f.pair g))) = (F.arr f).pair (F.arr g) :=
  F.addator_pair h (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem copair_addatorT (h : f.tgt = g.tgt) :
    (Arr.comp ((F.arr f).copair (F.arr g)) (F.addator f.src g.src)) = F.arr (f.copair g) :=
  F.copair_addator h (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem addator_plusT (f : C.Arr) (g : C.Arr) :
    (Arr.comp (F.addator f.tgt g.tgt) (F.arr ((HasPlus.plus (f) (g))))) = (Arr.comp (((HasPlus.plus (F.arr f) (F.arr g)))) (F.addator f.src g.src)) :=
  F.addator_plus (F.dom_all _) (F.dom_all _) (F.dom_all _) (F.dom_all _)

section
variable [F.StrictAdd]

theorem arr_pairT (h : f.src = g.src) : F.arr (f.pair g) = (F.arr f).pair (F.arr g) :=
  F.arr_pair h (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem arr_copairT (h : f.tgt = g.tgt) : F.arr (f.copair g) = (F.arr f).copair (F.arr g) :=
  F.arr_copair h (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem arr_plusT (f : C.Arr) (g : C.Arr) : F.arr ((HasPlus.plus (f) (g))) = (HasPlus.plus (F.arr f) (F.arr g)) :=
  F.arr_plus (F.dom_all _) (F.dom_all _) (F.dom_all _) (F.dom_all _)

end

variable [C.Tensor] [D.Tensor]

section
variable [F.Sym]

theorem iso_splitT (X : C.Ob) (Y : C.Ob) : (F.split X Y).Iso :=
  F.iso_split (F.dom_all _) (F.dom_all _)

theorem split_one_mulT (X : C.Ob) : (Arr.comp (F.unit * (F.ob X).id) (F.split 1 X)) = (F.ob X).id :=
  F.split_one_mul (F.dom_all _)

theorem split_mul_oneT (X : C.Ob) : (Arr.comp ((F.ob X).id * F.unit) (F.split X 1)) = (F.ob X).id :=
  F.split_mul_one (F.dom_all _)

theorem split_assocT (X : C.Ob) (Y : C.Ob) (Z : C.Ob) :
    (Arr.comp (F.split X Y * (F.ob Z).id) (F.split (X * Y) Z)) = (Arr.comp ((F.ob X).id * F.split Y Z) (F.split X (Y * Z))) :=
  F.split_assoc (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem split_natT (f : C.Arr) (g : C.Arr) :
    (Arr.comp (F.arr f * F.arr g) (F.split f.src g.src)) = (Arr.comp (F.split f.tgt g.tgt) (F.arr (f * g))) :=
  F.split_nat (F.dom_all _) (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem split_nat_onT (hf : (Arr.On (f) (X) (Y))) (hg : (Arr.On (g) (Z) (W))) :
    (Arr.comp (F.arr f * F.arr g) (F.split X Z)) = (Arr.comp (F.split Y W) (F.arr (f * g))) :=
  F.split_nat_on hf hg (F.dom_all _) (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem split_nat_srcT (hf : f.src = X) (hg : g.src = Y) :
    (Arr.comp (F.arr f * F.arr g) (F.split X Y)) = (Arr.comp (F.split f.tgt g.tgt) (F.arr (f * g))) :=
  F.split_nat_src hf hg (F.dom_all _) (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem split_nat_tgtT (hf : f.tgt = X) (hg : g.tgt = Y) :
    (Arr.comp (F.arr f * F.arr g) (F.split f.src g.src)) = (Arr.comp (F.split X Y) (F.arr (f * g))) :=
  F.split_nat_tgt hf hg (F.dom_all _) (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem split_swapT (X : C.Ob) (Y : C.Ob) :
    (Arr.comp ((F.ob X).swap (F.ob Y)) (F.split X Y)) = (Arr.comp (F.split Y X) (F.arr (X.swap Y))) :=
  F.split_swap (F.dom_all _) (F.dom_all _)

theorem iso_mul_linkT (X : C.Ob) (Y : C.Ob) : (F.link X * F.link Y).iso = F.split X Y :=
  F.iso_mul_link (F.dom_all _) (F.dom_all _)

section
variable [C.Rectangle] [D.Rectangle] [F.PP]

theorem split_cutT [F.Rect] (u : U ≤ X.full) (v : V ≤ Y.full) :
    (F.split X Y).map (F.cut (U * V)) = F.cut U * F.cut V :=
  F.split_cut (F.dom_all _) (F.dom_all _) u v

end

variable [F.StrictMul]

theorem split_idT (X : C.Ob) (Y : C.Ob) : F.split X Y = (F.ob X * F.ob Y).id :=
  F.split_id (F.dom_all _) (F.dom_all _)

theorem ob_mulT (X : C.Ob) (Y : C.Ob) : F.ob (X * Y) = F.ob X * F.ob Y :=
  F.ob_mul (F.dom_all _) (F.dom_all _)

theorem arr_mulT (f : C.Arr) (g : C.Arr) : F.arr (f * g) = F.arr f * F.arr g :=
  F.arr_mul (F.dom_all _) (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem arr_swapT (X : C.Ob) (Y : C.Ob) : F.arr (X.swap Y) = (F.ob X).swap (F.ob Y) :=
  F.arr_swap (F.dom_all _) (F.dom_all _)

theorem apart_obT (h : X.Apart Y) : (F.ob X).Apart (F.ob Y) :=
  F.apart_ob (F.dom_all _) (F.dom_all _) h

theorem link_mulT (X : C.Ob) (Y : C.Ob) : F.link (X * Y) = F.link X * F.link Y :=
  F.link_mul (F.dom_all _) (F.dom_all _)

end

variable [C.Tag] [D.Tag] [F.StrictTag]

theorem arr_enterT (X : C.Ob) (r : ℝ) : F.arr (X.enter r) = (F.ob X).enter r :=
  F.arr_enter (F.dom_all _) r

theorem ob_tagT (X : C.Ob) (r : ℝ) : F.ob (X.tag r) = (F.ob X).tag r :=
  F.ob_tag (F.dom_all _) r

theorem link_tagT (X : C.Ob) (r : ℝ) : F.link (X.tag r) = (F.link X).tag r :=
  F.link_tag (F.dom_all _) r

end Conjectures.Bsd.SeedC03.Sheet.Map

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg --- -/
namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Arr Ob Cut

variable {C : Sheet} [C.Tensor]
  {f g : C.Arr} {X Y : C.Ob} {U V W : C.Cut}

namespace Reg

variable [C.Reg]

def product (X Y : C.Ob) (U V : C.Cut) : C.Cut :=
  (X.incl U * Y.incl V).im

variable (e : ∀ f g : C.Arr, f.Epi → g.Epi → (f*g).Epi)
include e

theorem product_im (hf : f.tgt = X) (hg : g.tgt = Y) :
    product X Y f.im g.im = (f*g).im := by
  obtain ⟨u,t,a,c⟩ :=
    (mono_incl X f.im).exists_epi_over (f := f) (by rw [hf, Ob.tgt_incl]) (im_incl (by rw [← hf]; exact f.im_le_full)).symm
  obtain ⟨v,s,b,d⟩ :=
    (mono_incl Y g.im).exists_epi_over (f := g) (by rw [hg, Ob.tgt_incl]) (im_incl (by rw [← hg]; exact g.im_le_full)).symm
  conv => rhs; rw [← c, ← d]
  focus (rewrite [comp_mul_comp, (e _ _ a b).im_comp]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

omit [C.Tensor] e in
private theorem _exists_im (hu : U ≤ X.full) :
    ∃ f : C.Arr, f.tgt = X ∧ f.im = U :=
  ⟨_,tgt_incl X U,im_incl hu⟩

def template : C.RectTemplate where
  op := product
  unit {X U} hu := by
    obtain ⟨f,tf,rfl⟩ := _exists_im hu
    focus (rewrite [← im_id, product_im e, id_one, mul_one]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  assoc {X Y Z U V W} hu hv hw := by
    obtain ⟨f,tf,rfl⟩ := _exists_im hu
    obtain ⟨g,tg,rfl⟩ := _exists_im hv
    obtain ⟨h,th,rfl⟩ := _exists_im hw
    focus (rewrite [product_im e, product_im e, product_im e, product_im e, mul_assoc]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  full X Y := by
    focus (rewrite [← im_id X, ← im_id Y, product_im e, ← id_mul, im_id]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  sup {X Y U V W} hu hv hw := by
    obtain ⟨f,tf,rfl⟩ := _exists_im hu
    obtain ⟨g,tg,rfl⟩ := _exists_im hv
    obtain ⟨h,th,rfl⟩ := _exists_im hw
    focus (rewrite [← im_copair, product_im e, product_im e, product_im e, im_copair_mul]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

  map {f g U V} hu hv := by
    obtain ⟨u,tu,rfl⟩ : ∃ u : C.Arr, u.tgt = _ ∧ u.im = U := ⟨_, Ob.tgt_incl _ _, Ob.im_incl hu⟩
    obtain ⟨v,tv,rfl⟩ : ∃ v : C.Arr, v.tgt = _ ∧ v.im = V := ⟨_, Ob.tgt_incl _ _, Ob.im_incl hv⟩
    focus (rewrite [product_im e, ← im_comp, ← im_comp, ← im_comp, product_im e, comp_mul_comp]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  swap {X Y U V} hu hv := by
    obtain ⟨f,tf,rfl⟩ := _exists_im hu
    obtain ⟨g,tg,rfl⟩ := _exists_im hv
    focus (rewrite [product_im e, ← im_comp, swap_nat_of_tgt, product_im e, (epi_swap ..).im_comp]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

end Reg

def regRectangleOfEpi [C.Reg]
    (e : ∀ f g : C.Arr, f.Epi → g.Epi → (f*g).Epi) : C.Rectangle :=
  (Reg.template e).rectangle

def regRectangle (C : Sheet) [C.Tensor] [C.RightExact] [C.Reg] : C.Rectangle :=
  regRectangleOfEpi fun _ _ => Epi.mul

namespace Rectangle

def mul (r : C.Rectangle) (U V : C.Cut) : C.Cut :=
  let := r
  U * V

theorem ext (r s : C.Rectangle)
    (h : ∀ (X Y : C.Ob) (U V : C.Cut), U ≤ X.full → V ≤ Y.full →
      r.mul U V = s.mul U V) : r = s := by
  suffices hc : @Rectangle.cutMonoid _ _ r = @Rectangle.cutMonoid _ _ s by
    cases r; cases s; cases hc; rfl
  apply Monoid.ext
  funext U V
  induction U using induction_sup with
  | sup A B ih ik =>
    exact (@Rectangle.sup_mul _ _ r A B V).trans ((congrArg₂ (· ⊔ ·) ih ik).trans
      (@Rectangle.sup_mul _ _ s A B V).symm)
  | single X U hu =>
    induction V using induction_sup with
    | sup A B ih ik =>
      exact (@Rectangle.mul_sup _ _ r U A B).trans ((congrArg₂ (· ⊔ ·) ih ik).trans
        (@Rectangle.mul_sup _ _ s U A B).symm)
    | single Y V hv => exact h _ _ _ _ hu hv

instance [C.Reg] : Subsingleton C.Rectangle where
  allEq r s := by
    apply ext
    intro X Y U V hu hv
    obtain ⟨f,_,rfl⟩ : ∃ f : C.Arr, f.tgt = X ∧ f.im = U := ⟨X.incl U, Ob.tgt_incl X U, Ob.im_incl hu⟩
    obtain ⟨g,_,rfl⟩ : ∃ g : C.Arr, g.tgt = Y ∧ g.im = V := ⟨Y.incl V, Ob.tgt_incl Y V, Ob.im_incl hv⟩
    exact (@im_mul _ _ r f g).symm.trans (@im_mul _ _ s f g)

end Rectangle

omit [C.Tensor] in
theorem Arr.comap_im_via_ker (t : f.tgt = g.tgt) :
    f.comap g.im = (f.src.fst g.src).map (f.copair g).ker := by
  apply Cut.ext; intro x
  rw [mem_comap, mem_map]
  constructor
  · rintro ⟨hx,hy⟩
    obtain ⟨y,_,e⟩ := mem_im.mp hy
    refine ⟨f.src.zip g.src x (-y), mem_ker.mpr ⟨zip_mem .., ?_⟩, ?_⟩
    · rw [copair_zip rfl rfl t, map_neg, e, add_neg_cancel]
    · rw [fst_zip, id_apply hx]
  · rintro ⟨z,hz,rfl⟩
    refine ⟨fst_mem .., ?_⟩
    obtain ⟨_,e⟩ := mem_ker.mp hz
    rw [copair_apply t, add_eq_zero_iff_eq_neg] at e
    rw [e]
    exact neg_mem _ (apply_mem_im ..)

variable [C.Reg] [C.Rectangle]

theorem Ob.Flat.ker_mul_id (s : Y.Flat) (f : C.Arr) :
    (f * Y.id).ker = f.ker * Y.full := by
  have p : Exact (f.src.incl f.ker) f := ⟨tgt_incl .., im_incl (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))⟩
  rw [← (s p).eq, im_mul, p.eq, im_id]

theorem Ob.Flat.ker_id_mul (s : Y.Flat) (f : C.Arr) :
    (Y.id * f).ker = Y.full * f.ker := by
  rw [← swap_map_ker_mul, s.ker_mul_id, src_id]
  focus (rewrite [map_swap_mul]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

namespace Ob.Flat

theorem comap_mul_id (s : Y.Flat) (hu : U ≤ f.tgt.full) :
    (f * Y.id).comap (U * Y.full) = f.comap U * Y.full := by
  obtain ⟨g,t,rfl⟩ : ∃ g : C.Arr, g.tgt = f.tgt ∧ g.im = U := ⟨f.tgt.incl U, Ob.tgt_incl f.tgt U, Ob.im_incl hu⟩
  have h : g.im * Y.full = (g * Y.id).im := by rw [im_mul, im_id]
  focus (rewrite [h, comap_im_via_ker t.symm, ← map_mul_id _ le_rfl, ← s.ker_mul_id,
       copair_mul rfl rfl (src_id _) t.symm, ← fst_plusMul, map_comp,
       ker_comp, (epi_plusMul ..).map_comap, comap_im_via_ker]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff, Arr.ker_le_full]; done))))
  simpa [Ob.src_fst] using (f.copair g).ker_le_full

theorem comap_id_mul (s : X.Flat) (hu : U ≤ f.tgt.full) :
    (X.id * f).comap (X.full * U) = X.full * f.comap U := by
  have h := swap_map_comap_mul f X.id (U * X.full)
  rw [s.comap_mul_id hu, src_id, tgt_id, map_swap_mul (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) le_rfl,
      map_swap_mul hu le_rfl] at h
  exact h.symm

theorem inf_mul_full (s : Y.Flat) (hu : U ≤ X.full) (hv : V ≤ X.full) :
    (U ⊓ V) * Y.full = U * Y.full ⊓ V * Y.full := by
  obtain ⟨f,t,rfl⟩ : ∃ f : C.Arr, f.tgt = X ∧ f.im = U := ⟨X.incl U, Ob.tgt_incl X U, Ob.im_incl hu⟩
  focus (rewrite [← map_comap, ← map_mul_id _ le_rfl, ← s.comap_mul_id, map_comap, im_mul, im_id]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem full_mul_inf (s : X.Flat) (hu : U ≤ Y.full) (hv : V ≤ Y.full) :
    X.full * (U ⊓ V) = X.full * U ⊓ X.full * V := by
  rw [← map_swap_mul (inf_le_left.trans hu) le_rfl, s.inf_mul_full hu hv,
      (mono_swap ..).map_inf, map_swap_mul hu le_rfl, map_swap_mul hv le_rfl]

end Ob.Flat

omit [C.Reg] in
theorem Arr.map_id_mul_full (g : C.Arr) (hu : U ≤ X.full) :
    (X.id * g).map (U * g.src.full) = U * g.im := by
  rw [map_id_mul hu le_rfl, map_full rfl]

omit [C.Reg] in
theorem Arr.map_mul_id_full (f : C.Arr) (hv : V ≤ Y.full) :
    (f * Y.id).map (f.src.full * V) = f.im * V := by
  rw [map_mul_id le_rfl hv, map_full rfl]

theorem Arr.inf_mul_im (s : g.src.Flat) (m : (X.id * g).Mono)
    (hu : U ≤ X.full) (hv : V ≤ X.full) :
    (U ⊓ V)*g.im = U*g.im ⊓ V*g.im := by
  rw [← map_id_mul_full g (inf_le_left.trans hu),
      s.inf_mul_full hu hv, m.map_inf, map_id_mul_full g hu, map_id_mul_full g hv]

theorem Arr.comap_mul_im (s : g.src.Flat) (m : (f.tgt.id * g).Mono)
    (hu : U ≤ f.tgt.full) :
    f.comap U * g.im =
      f.src.full * g.im ⊓ (f * g.tgt.id).comap (U * g.im) := by
  have h : f.src.full * g.im = (f.src.id * g).im := by rw [im_mul, im_id]
  focus (rewrite [h, ← map_comap, ← comap_comp, cylinder_comm, comap_comp,
       ← map_id_mul_full g hu, m.comap_map, s.comap_mul_id, map_id_mul_full]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

instance [C.Biexact] : C.FlatRects where
  inf_mul {X Y U V W} hu hv hw := by
    rw [← im_incl hw]
    exact inf_mul_im (Ob.flat _) ((Ob.flat _).mono_id_mul (Ob.mono_incl ..)) hu hv
  comap_mul {f Y U V} hu hv := by
    rw [← im_incl hv, comap_mul_im (Ob.flat _) ((Ob.flat _).mono_id_mul (Ob.mono_incl ..)) hu, tgt_incl]

omit [C.Reg] in
theorem pureRects_of_coker [C.Coker] [C.FlatRects] : C.PureRects where
  exchange {X Y U V} hu hv := by
    have h := comap_mul_cut (f := X.proj U) bot_le hv
    rw [comap_bot, bot_mul_cut, comap_bot, ker_mul_id, ker_proj hu, src_proj] at h
    exact (inf_comm ..).trans h.symm

instance [C.Biexact] [C.Coker] : C.PureRects := pureRects_of_coker

omit [C.Reg] in
theorem Arr.ker_mul_le (f g : C.Arr) :
    f.ker * g.src.full ≤ (f*g).ker := by
  have h := mul_le_comap_mul f g ⊥ g.tgt.full
  rwa [comap_full rfl, bot_mul_cut, comap_bot, comap_bot] at h

omit [C.Reg] in
theorem Arr.mul_ker_le (f g : C.Arr) :
    f.src.full * g.ker ≤ (f*g).ker := by
  have h := mul_le_comap_mul f g f.tgt.full ⊥
  rwa [comap_full rfl, mul_bot_cut, comap_bot, comap_bot] at h

omit [C.Reg] in
theorem rightExact_of_ker_mul_id
    (h : ∀ g : C.Arr, g.Epi → ∀ X : C.Ob, (g * X.id).ker ≤ g.ker * X.full) :
    C.RightExact where
  epi X _ e := e.mul_of_rectangle X.epi_id
  exact X f g p e := by
    refine ⟨by simp [p.mid], ?_⟩
    rw [im_mul, p.eq, im_id]
    exact le_antisymm (ker_mul_le g X.id) (h g e X)

omit [C.Reg] in
theorem Ob.flat_of_ker_mul_id
    (h : ∀ g : C.Arr, (g * X.id).ker ≤ g.ker * X.full) :
    X.Flat := by
  intro f g p
  refine ⟨by simp [p.mid], ?_⟩
  rw [im_mul, p.eq, im_id]
  exact le_antisymm (ker_mul_le g X.id) (h g)

theorem Arr.Epi.ker_mul_id [C.RightExact] (e : f.Epi) (X : C.Ob) :
    (f * X.id).ker = f.ker * X.full := by
  have p : Exact (f.src.incl f.ker) f := ⟨tgt_incl .., im_incl (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))⟩
  rw [← (p.mul_id_of_epi e X).eq, im_mul, p.eq, im_id]

theorem Arr.Epi.ker_id_mul [C.RightExact] (e : f.Epi) (X : C.Ob) :
    (X.id * f).ker = X.full * f.ker := by
  rw [← swap_map_ker_mul, e.ker_mul_id, src_id]
  focus (rewrite [map_swap_mul]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

namespace Arr.Epi

variable [C.RightExact]

theorem comap_mul_id_mul (e : f.Epi)
    (hu : U ≤ f.tgt.full) (hv : V ≤ Y.full) :
    (f * Y.id).comap (U*V) = f.ker * Y.full ⊔ f.comap U * V := by
  have h : U*V = (f * Y.id).map (f.comap U * V) := by
    focus (rewrite [map_mul_id, e.map_comap]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  focus (rewrite [h, comap_map, e.ker_mul_id, inf_of_le_left]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem comap_id_mul_mul (e : g.Epi)
    (hu : U ≤ X.full) (hv : V ≤ g.tgt.full) :
    (X.id * g).comap (U*V) = X.full * g.ker ⊔ U * g.comap V := by
  have h : U*V = (X.id * g).map (U * g.comap V) := by
    focus (rewrite [map_id_mul, e.map_comap]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  focus (rewrite [h, comap_map, e.ker_id_mul, inf_of_le_left]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem comap_mul_id (e : f.Epi) (hu : U ≤ f.tgt.full) (Y : C.Ob) :
    (f * Y.id).comap (U * Y.full) = f.comap U * Y.full := by
  rw [e.comap_mul_id_mul hu le_rfl,
      sup_of_le_right (mul_le_mul_left (ker_le_comap ..) _)]

theorem comap_id_mul (e : g.Epi) (X : C.Ob) (hv : V ≤ g.tgt.full) :
    (X.id * g).comap (X.full * V) = X.full * g.comap V := by
  rw [e.comap_id_mul_mul le_rfl hv,
      sup_of_le_right (mul_le_mul_right (ker_le_comap ..) _)]

end Arr.Epi

end Conjectures.Bsd.SeedC03.Sheet

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Cross --- -/
namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Ob Arr Cut

variable {C : Sheet} [C.Tensor] [C.Rectangle]
  {X Y : C.Ob} {U V U' V' : C.Cut} {f g : C.Arr}

namespace Ob

theorem cross_le_full (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    X.cross Y U V ≤ (X*Y).full :=
  sup_le (mul_le_full hu le_rfl) (mul_le_full le_rfl hv)

theorem cross_mono (X Y : C.Ob) (hu : U ≤ U') (hv : V ≤ V') :
    X.cross Y U V ≤ X.cross Y U' V' :=
  sup_le_sup (mul_le_mul_left hu _) (mul_le_mul_right hv _)

@[simp] theorem cross_bot_left (X Y : C.Ob) (V : C.Cut) :
    X.cross Y ⊥ V = X.full * V := by simp [cross]

@[simp] theorem cross_bot_right (X Y : C.Ob) (U : C.Cut) :
    X.cross Y U ⊥ = U * Y.full := by simp [cross]

theorem cross_full_left (X : C.Ob) (hv : V ≤ Y.full) :
    X.cross Y X.full V = (X*Y).full := by
  rw [cross, full_mul, sup_of_le_left (mul_le_mul_right hv _)]

theorem cross_full_right (hu : U ≤ X.full) (Y : C.Ob) :
    X.cross Y U Y.full = (X*Y).full := by
  rw [cross, full_mul, sup_of_le_right (mul_le_mul_left hu _)]

theorem cross_unit_left (Y : C.Ob) (V : C.Cut) :
    (1 : C.Ob).cross Y ⊥ V = V := by rw [cross_bot_left, full_one, one_mul]

theorem cross_unit_right (X : C.Ob) (U : C.Cut) :
    X.cross 1 U ⊥ = U := by rw [cross_bot_right, full_one, mul_one]

theorem cross_assoc (X Y Z : C.Ob) (U V W : C.Cut) :
    (X*Y).cross Z (X.cross Y U V) W =
      X.cross (Y*Z) U (Y.cross Z V W) := by
  simp only [cross,full_mul,sup_mul_cut,mul_sup_cut,sup_assoc,mul_assoc]

theorem cross_sup_sup (X Y : C.Ob) (U U' V V' : C.Cut) :
    X.cross Y (U ⊔ U') (V ⊔ V') =
      X.cross Y U V ⊔ X.cross Y U' V' := by
  simp only [cross,sup_mul_cut,mul_sup_cut]
  exact sup_sup_sup_comm ..

theorem cross_sup_left (X Y : C.Ob) (U U' V : C.Cut) :
    X.cross Y (U ⊔ U') V = X.cross Y U V ⊔ X.cross Y U' V := by
  rw [← cross_sup_sup, sup_idem]

theorem cross_sup_right (X Y : C.Ob) (U V V' : C.Cut) :
    X.cross Y U (V ⊔ V') = X.cross Y U V ⊔ X.cross Y U V' := by
  rw [← cross_sup_sup, sup_idem]

theorem cross_finset_sup_sup {ι : Type*}
    (X Y : C.Ob) (s : Finset ι) (U V : ι → C.Cut) :
    X.cross Y (s.sup U) (s.sup V) =
      s.sup (fun i => X.cross Y (U i) (V i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih => simp only [Finset.sup_insert, cross_sup_sup, ih]

theorem mul_le_cross (X : C.Ob) (U : C.Cut) (hv : V ≤ Y.full) :
    U*V ≤ X.cross Y U V :=
  (mul_le_mul_right hv _).trans le_sup_left

theorem map_swap_cross (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    (X.swap Y).map (X.cross Y U V) = Y.cross X V U := by
  rw [cross, map_sup, map_swap_mul hu le_rfl, map_swap_mul le_rfl hv, sup_comm, cross]

theorem comap_swap_cross (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    (X.swap Y).comap (Y.cross X V U) = X.cross Y U V := by
  rw [comap_swap, map_swap_cross hv hu]

theorem Apart.cross_comm (p : X.Apart Y) (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    X.cross Y U V = Y.cross X V U := by
  rw [← map_swap_cross hu hv, p.swap, map_id, inf_of_le_left (cross_le_full hu hv)]

end Ob

namespace Arr

theorem map_mul_cross (hu : U ≤ f.src.full) (hv : V ≤ g.src.full) :
    (f*g).map (f.src.cross g.src U V) =
      f.map U * g.im ⊔ f.im * g.map V := by
  rw [Ob.cross, map_sup, map_mul_cut hu le_rfl, map_mul_cut le_rfl hv,
      map_full rfl, map_full rfl]

theorem map_mul_cross_le (hu : U ≤ f.src.full) (hv : V ≤ g.src.full) :
    (f*g).map (f.src.cross g.src U V) ≤
      f.tgt.cross g.tgt (f.map U) (g.map V) := by
  rw [map_mul_cross hu hv]
  exact sup_le_sup (mul_le_mul_right (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) _) (mul_le_mul_left (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) _)

theorem Epi.map_mul_cross (ef : f.Epi) (eg : g.Epi)
    (hu : U ≤ f.src.full) (hv : V ≤ g.src.full) :
    (f*g).map (f.src.cross g.src U V) =
      f.tgt.cross g.tgt (f.map U) (g.map V) := by
  rw [Arr.map_mul_cross hu hv, ef.im, eg.im]
  rfl

theorem cross_le_comap_mul (f g : C.Arr) (U V : C.Cut) :
    f.src.cross g.src (f.comap U) (g.comap V) ≤
      (f*g).comap (f.tgt.cross g.tgt U V) := by
  focus (rewrite [← map_le_iff_le_comap]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  refine (map_mul_cross_le (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))).trans ?_
  rw [map_comap,map_comap]
  exact cross_mono _ _ inf_le_right inf_le_right

theorem cross_le_ker_mul (f g : C.Arr) :
    f.src.cross g.src f.ker g.ker ≤ (f*g).ker :=
  sup_le (ker_mul_le ..) (mul_ker_le ..)

namespace Epi

variable [C.Reg] [C.RightExact]

theorem ker_mul (ef : f.Epi) (eg : g.Epi) :
    (f*g).ker = f.src.cross g.src f.ker g.ker := by
  focus (rewrite [mul_eq_comp', ker_comp, eg.ker_id_mul,
       ef.comap_mul_id_mul, comap_full rfl]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem comap_mul_cross (ef : f.Epi) (eg : g.Epi)
    (hu : U ≤ f.tgt.full) (hv : V ≤ g.tgt.full) :
    (f*g).comap (f.tgt.cross g.tgt U V) =
      f.src.cross g.src (f.comap U) (g.comap V) := by
  have h := ef.map_mul_cross eg (f.comap_le_full U) (g.comap_le_full V)
  rw [ef.map_comap hu, eg.map_comap hv] at h
  rw [← h, comap_map_of_le _ (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))]
  rw [ef.ker_mul eg]
  exact cross_mono _ _ (ker_le_comap ..) (ker_le_comap ..)

theorem comap_mul_id_cross (ef : f.Epi)
    (hu : U ≤ f.tgt.full) (hv : V ≤ Y.full) :
    (f * Y.id).comap (f.tgt.cross Y U V) =
      f.src.cross Y (f.comap U) V := by
  have h := ef.comap_mul_cross Y.epi_id hu hv
  rwa [src_id,tgt_id,comap_id,inf_of_le_left hv] at h

theorem comap_id_mul_cross (eg : g.Epi)
    (hu : U ≤ X.full) (hv : V ≤ g.tgt.full) :
    (X.id * g).comap (X.cross g.tgt U V) =
      X.cross g.src U (g.comap V) := by
  have h := X.epi_id.comap_mul_cross eg hu hv
  rwa [src_id,tgt_id,comap_id,inf_of_le_left hu] at h

end Epi

theorem Epi.comap_mul_mul (ef : f.Epi) (eg : g.Epi)
    (hu : U ≤ f.tgt.full) (hv : V ≤ g.tgt.full) :
    (f*g).comap (U*V) =
      (f*g).ker ⊔ f.comap U * g.comap V := by
  have h := map_mul_cut (f.comap_le_full U) (g.comap_le_full V)
  rw [ef.map_comap hu, eg.map_comap hv] at h
  focus (rewrite [← h, comap_map, inf_of_le_left]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem ker_mul [C.Reg] [C.Biexact] (f g : C.Arr) :
    (f*g).ker = f.src.cross g.src f.ker g.ker := by
  obtain ⟨p,i,m,e,h,rfl⟩ := f.exists_epi_mono_fact
  obtain ⟨q,j,n,d,k,rfl⟩ := g.exists_epi_mono_fact
  focus (rewrite [comp_mul_comp, (h.mul k).ker_comp, h.ker_comp, k.ker_comp,
       src_comp, src_comp, e.ker_mul d]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

section
variable [C.Reg] [C.RightExact]

theorem Epi.comap_id_mul_cyl (e : g.Epi) (hu : U ≤ X.full) :
    (X.id * g).comap (U * g.tgt.full) =
      X.cross g.src U g.ker := by
  rw [← cross_bot_right, e.comap_id_mul_cross hu bot_le, comap_bot]

theorem Epi.comap_mul_id_cyl (e : f.Epi) (hv : V ≤ Y.full) :
    (f * Y.id).comap (f.tgt.full * V) =
      f.src.cross Y f.ker V := by
  rw [← cross_bot_left, e.comap_mul_id_cross bot_le hv, comap_bot]

theorem comap_mul_id_cross_ker (eg : g.Epi) (h : g.tgt.Flat)
    (hu : U ≤ f.tgt.full) :
    (f * g.src.id).comap (f.tgt.cross g.src U g.ker) =
      f.src.cross g.src (f.comap U) g.ker := by
  focus (rewrite [← eg.comap_id_mul_cyl, ← comap_comp, ← cylinder_comm,
       comap_comp, h.comap_mul_id, eg.comap_id_mul_cyl]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem comap_id_mul_cross_ker (ef : f.Epi) (h : f.tgt.Flat)
    (hv : V ≤ g.tgt.full) :
    (f.src.id * g).comap (f.src.cross g.tgt f.ker V) =
      f.src.cross g.src f.ker (g.comap V) := by
  focus (rewrite [← ef.comap_mul_id_cyl, ← comap_comp, cylinder_comm,
       comap_comp, h.comap_id_mul, ef.comap_mul_id_cyl]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem cross_inf_ker (eg : g.Epi) (h : g.tgt.Flat)
    (hu : U ≤ X.full) (hu' : U' ≤ X.full) :
    X.cross g.src (U ⊓ U') g.ker =
      X.cross g.src U g.ker ⊓ X.cross g.src U' g.ker := by
  focus (rewrite [← eg.comap_id_mul_cyl, h.inf_mul_full hu hu', comap_inf,
       eg.comap_id_mul_cyl, eg.comap_id_mul_cyl]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem cross_ker_inf (ef : f.Epi) (h : f.tgt.Flat)
    (hv : V ≤ Y.full) (hv' : V' ≤ Y.full) :
    f.src.cross Y f.ker (V ⊓ V') =
      f.src.cross Y f.ker V ⊓ f.src.cross Y f.ker V' := by
  focus (rewrite [← ef.comap_mul_id_cyl, h.full_mul_inf hv hv', comap_inf,
       ef.comap_mul_id_cyl, ef.comap_mul_id_cyl]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

end
end Arr

section
variable [C.Ab] [C.RightExact]

theorem Ob.Flat.cross_inf_left (h : (Y.quot V).Flat)
    (hu : U ≤ X.full) (hu' : U' ≤ X.full) (hv : V ≤ Y.full) :
    X.cross Y (U ⊓ U') V = X.cross Y U V ⊓ X.cross Y U' V := by
  simpa only [src_proj, ker_proj hv] using cross_inf_ker (epi_proj Y V) h hu hu'

theorem Ob.Flat.cross_inf_right (h : (X.quot U).Flat)
    (hu : U ≤ X.full) (hv : V ≤ Y.full) (hv' : V' ≤ Y.full) :
    X.cross Y U (V ⊓ V') = X.cross Y U V ⊓ X.cross Y U V' := by
  simpa only [src_proj, ker_proj hu] using cross_ker_inf (epi_proj X U) h hv hv'

theorem Ob.Flat.comap_mul_id_cross (h : (Y.quot V).Flat)
    (hu : U ≤ f.tgt.full) (hv : V ≤ Y.full) :
    (f * Y.id).comap (f.tgt.cross Y U V) = f.src.cross Y (f.comap U) V := by
  simpa only [src_proj, ker_proj hv] using comap_mul_id_cross_ker (epi_proj Y V) h hu

theorem Ob.Flat.comap_id_mul_cross (h : (X.quot U).Flat)
    (hu : U ≤ X.full) (hv : V ≤ g.tgt.full) :
    (X.id * g).comap (X.cross g.tgt U V) = X.cross g.src U (g.comap V) := by
  simpa only [src_proj, ker_proj hu] using comap_id_mul_cross_ker (epi_proj X U) h hv

theorem Ob.Flat.cross_finset_inf'_left (h : (Y.quot V).Flat)
    {ι : Type*} {s : Finset ι} {U : ι → C.Cut} (hs : s.Nonempty)
    (hu : ∀ i ∈ s, U i ≤ X.full) (hv : V ≤ Y.full) :
    X.cross Y (s.inf' hs U) V = s.inf' hs (fun i => X.cross Y (U i) V) :=
  inf'_of_local_inf (fun P => X.cross Y P V) (fun _ _ a b => h.cross_inf_left a b hv) hs hu

theorem Ob.Flat.cross_finset_inf'_right (h : (X.quot U).Flat)
    {ι : Type*} {s : Finset ι} {V : ι → C.Cut} (hs : s.Nonempty)
    (hu : U ≤ X.full) (hv : ∀ i ∈ s, V i ≤ Y.full) :
    X.cross Y U (s.inf' hs V) = s.inf' hs (fun i => X.cross Y U (V i)) :=
  inf'_of_local_inf (X.cross Y U) (fun _ _ => h.cross_inf_right hu) hs hv

end

section

private theorem modularRect {L : Type*} [Lattice L] [IsModularLattice L]
    {a b c d e : L} (he : e ≤ a) (hd : d ≤ b)
    (h : (a ⊔ b) ⊓ c = e ⊔ d) :
    a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ e := by
  have h' : (b ⊔ c) ⊓ (a ⊔ b) = b ⊔ e := by
    rw [sup_inf_assoc_of_le _ le_sup_right, inf_comm, h,
        sup_comm e, ← sup_assoc, sup_of_le_left hd]
  rw [inf_sup_assoc_of_le _ he, ← h', inf_comm _ (a ⊔ b),
      ← inf_assoc, inf_of_le_left (show a ≤ a ⊔ b from le_sup_left)]

variable [C.PureRects]

namespace Cut
variable {P Q : C.Cut}

theorem inf_sup_rect_left
    (hu : U ≤ P) (hu' : U' ≤ P) (hv : V ≤ Q)
    (hp : P ≤ X.full) (hq : Q ≤ Y.full) :
    U*Q ⊓ (U'*Q ⊔ P*V) = (U ⊓ U') * Q ⊔ U*V := by
  rw [inf_mul_cut (hu.trans hp) (hu'.trans hp) hq]
  apply modularRect (mul_le_mul_right hv _) (mul_le_mul_right hv _)
  rw [← sup_mul_cut, mul_inf_mul_cut ((sup_le hu hu').trans hp) hp hq (hv.trans hq),
      inf_of_le_left (sup_le hu hu'), inf_of_le_right hv, sup_mul_cut]

theorem inf_sup_rect_right
    (hu : U ≤ P) (hv : V ≤ Q) (hv' : V' ≤ Q)
    (hp : P ≤ X.full) (hq : Q ≤ Y.full) :
    P*V ⊓ (P*V' ⊔ U*Q) = P * (V ⊓ V') ⊔ U*V := by
  rw [mul_inf_cut hp (hv.trans hq) (hv'.trans hq)]
  apply modularRect (mul_le_mul_left hu _) (mul_le_mul_left hu _)
  rw [← mul_sup_cut, mul_inf_mul_cut hp (hu.trans hp) ((sup_le hv hv').trans hq) hq,
      inf_of_le_right hu, inf_of_le_left (sup_le hv hv'), mul_sup_cut]

theorem inf_sup_rect
    (hu : U ≤ P) (hu' : U' ≤ P) (hv : V ≤ Q) (hv' : V' ≤ Q)
    (hp : P ≤ X.full) (hq : Q ≤ Y.full) :
    U*V ⊓ (U'*Q ⊔ P*V') = (U ⊓ U')*V ⊔ U*(V ⊓ V') := by
  conv => lhs; lhs; rw [← inf_of_le_left (mul_le_mul_right hv U)]
  rw [inf_assoc, inf_sup_rect_left hu hu' hv' hp hq,
      sup_comm _ (U*V'), inf_sup_rect_right inf_le_left hv hv' (hu.trans hp) hq, sup_comm]

theorem mul_inf_cross (hu : U ≤ X.full) (hu' : U' ≤ X.full)
    (hv : V ≤ Y.full) (hv' : V' ≤ Y.full) :
    U*V ⊓ X.cross Y U' V' = (U ⊓ U')*V ⊔ U*(V ⊓ V') :=
  inf_sup_rect hu hu' hv hv' le_rfl le_rfl

end Cut

namespace Ob

theorem cross_inf_left (hu : U ≤ X.full) (hu' : U' ≤ X.full) (hv : V ≤ Y.full) :
    X.cross Y (U ⊓ U') V = X.cross Y U V ⊓ X.cross Y U' V := by
  symm
  unfold cross
  rw [sup_comm (U * Y.full), sup_inf_assoc_of_le _ le_sup_right,
      inf_sup_rect_left hu hu' hv le_rfl le_rfl,
      sup_comm _ (U*V), ← sup_assoc,
      sup_of_le_left (mul_le_mul_left hu V), sup_comm]

theorem cross_inf_right (hu : U ≤ X.full) (hv : V ≤ Y.full) (hv' : V' ≤ Y.full) :
    X.cross Y U (V ⊓ V') = X.cross Y U V ⊓ X.cross Y U V' := by
  symm
  unfold cross
  rw [sup_inf_assoc_of_le _ le_sup_left, sup_comm _ (X.full * V'),
      inf_sup_rect_right hu hv hv' le_rfl le_rfl,
      sup_comm _ (U*V), ← sup_assoc, sup_of_le_left (mul_le_mul_right hv U)]

theorem cross_finset_inf'_left {ι : Type*} {s : Finset ι} {U : ι → C.Cut} (hs : s.Nonempty)
    (hu : ∀ i ∈ s, U i ≤ X.full) (hv : V ≤ Y.full) :
    X.cross Y (s.inf' hs U) V = s.inf' hs (fun i => X.cross Y (U i) V) :=
  inf'_of_local_inf (fun P => X.cross Y P V) (fun _ _ a b => cross_inf_left a b hv) hs hu

theorem cross_finset_inf'_right {ι : Type*} {s : Finset ι} {V : ι → C.Cut} (hs : s.Nonempty)
    (hu : U ≤ X.full) (hv : ∀ i ∈ s, V i ≤ Y.full) :
    X.cross Y U (s.inf' hs V) = s.inf' hs (fun i => X.cross Y U (V i)) :=
  inf'_of_local_inf (X.cross Y U) (fun _ _ => cross_inf_right hu) hs hv

end Ob

namespace Arr

theorem comap_mul_id_cross (hu : U ≤ f.tgt.full) (hv : V ≤ Y.full) :
    (f * Y.id).comap (f.tgt.cross Y U V) = f.src.cross Y (f.comap U) V := by
  have e : (f * Y.id).map ((f * Y.id).comap (f.tgt.cross Y U V)) =
      (f * Y.id).map (f.src.cross Y (f.comap U) V) := by
    rw [map_comap, im_mul, im_id, mul_inf_cross (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) hu le_rfl hv]
    have h := map_mul_cross (comap_le_full f U) (g := Y.id) hv
    rw [src_id, map_id, im_id, map_comap, inf_of_le_left hv] at h
    rw [h, inf_of_le_right hv]
  have e := congrArg (f * Y.id).comap e
  rw [comap_map_of_le (ker_le_comap ..) (by simpa [Arr.src_mul, Ob.src_id] using Arr.comap_le_full (f * Y.id) (f.tgt.cross Y U V)), comap_map_of_le _ (by simpa [Arr.src_mul, Ob.src_id] using _s_cross_le_full (Arr.comap_le_full f U) hv)] at e
  · exact e
  rw [ker_mul_id]
  exact (mul_le_mul_left (ker_le_comap ..) _).trans le_sup_left

theorem comap_id_mul_cross (hu : U ≤ X.full) (hv : V ≤ g.tgt.full) :
    (X.id * g).comap (X.cross g.tgt U V) = X.cross g.src U (g.comap V) := by
  have h := swap_map_comap_mul g X.id (g.tgt.cross X V U)
  rw [src_id, tgt_id, map_swap_cross hv hu, comap_mul_id_cross hv hu,
      map_swap_cross (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) hu] at h
  exact h.symm

theorem comap_mul_cross (hu : U ≤ f.tgt.full) (hv : V ≤ g.tgt.full) :
    (f*g).comap (f.tgt.cross g.tgt U V) = f.src.cross g.src (f.comap U) (g.comap V) := by
  focus (rewrite [mul_eq_comp, comap_comp, comap_mul_id_cross, comap_id_mul_cross]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem ker_mul_pure (f g : C.Arr) :
    (f*g).ker = f.src.cross g.src f.ker g.ker := by
  rw [ker, ker, ker, ← comap_mul_cross bot_le bot_le, cross_bot_left, mul_bot_cut]

theorem map_mul_cross_eq (hu : U ≤ f.src.full) (hv : V ≤ g.src.full) :
    (f*g).map (f.src.cross g.src U V) =
      (f*g).im ⊓ f.tgt.cross g.tgt (f.map U) (g.map V) := by
  focus (rewrite [map_mul_cross, im_mul, mul_inf_cross,
       inf_of_le_right (map_le_im ..), inf_of_le_right (map_le_im ..)]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

end Arr
end
end Conjectures.Bsd.SeedC03.Sheet

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.EnoughFlat --- -/
namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Ob Arr Cut

variable {C : Sheet} [C.Tensor] [C.Reg] [C.RightExact]
  {X Y Z : C.Ob} {U V : C.Cut} {f g p : C.Arr}

section
variable [C.Rectangle]

theorem Arr.Epi.mono_mul_tgt_iff (e : p.Epi)
    (m : (f * p.src.id).Mono) :
    (f * p.tgt.id).Mono ↔
      f.im * p.src.full ⊓ f.tgt.full * p.ker = f.im * p.ker := by
  focus (rewrite [Mono,
       ← (e.id_mul f.src).comap_inj,
       ← ker_comp, cylinder_comm, ker_comp, comap_bot,
       e.ker_id_mul, e.ker_id_mul,
       ← m.map_inj, Arr.map_comap, im_mul, im_id, map_mul_id_full]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | exact Arr.comap_le_full .. | (simpa [Arr.tgt_mul, Ob.tgt_id, Arr.src_mul] using Arr.ker_le_full (f * p.tgt.id)) | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem Arr.Epi.mono_tgt_mul_iff (e : p.Epi)
    (m : (p.src.id * f).Mono) :
    (p.tgt.id * f).Mono ↔
      p.ker * f.tgt.full ⊓ p.src.full * f.im = p.ker * f.im := by
  focus (rewrite [Mono,
       ← (e.mul_id f.src).comap_inj,
       ← ker_comp, ← cylinder_comm, ker_comp, comap_bot,
       e.ker_mul_id, e.ker_mul_id,
       ← m.map_inj, Arr.map_comap, im_mul, im_id, map_id_mul_full, inf_comm]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | exact Arr.comap_le_full .. | (simpa [Arr.tgt_mul, Ob.tgt_id, Arr.src_mul] using Arr.ker_le_full (p.tgt.id * f)) | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem Arr.Epi.exchange_ker (e : g.Epi) (s : g.tgt.Flat) (hv : V ≤ Y.full) :
    g.ker * Y.full ⊓ g.src.full * V = g.ker * V := by
  obtain ⟨i,m,t,rfl⟩ : ∃ i : C.Arr, i.Mono ∧ i.tgt = Y ∧ i.im = V :=
    ⟨_, mono_incl Y V, tgt_incl .., im_incl hv⟩
  have h : g.src.full * i.im = (g.src.id * i).im := by rw [im_mul, im_id]
  focus (rewrite [← t, ← e.ker_mul_id, h, inf_comm, ← Arr.map_comap, ← ker_comp,
       cylinder_comm, (s.mono_id_mul m).ker_comp, e.ker_mul_id,
       map_id_mul_full]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem ShortExact.comap_tensor_cylinder (h : ShortExact f g) (s : g.tgt.Flat)
    (hv : V ≤ Y.full) (m : (f * Y.id).Mono) :
    (f * Y.id).comap (f.tgt.full * V) = f.src.full * V := by
  apply (m.map_inj (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))).mp
  focus (rewrite [map_comap, im_mul, im_id, map_mul_id_full, h.eq, h.mid,
       h.epi.exchange_ker s hv]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

end

theorem ShortExact.mono_tensor_descend (h : ShortExact f g) (s : g.tgt.Flat)
    (e : p.Epi) (m : (f * p.src.id).Mono) :
    (f * p.tgt.id).Mono := by
  let := regRectangle C
  rw [e.mono_mul_tgt_iff m, h.eq, h.mid]
  exact h.epi.exchange_ker s (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))

theorem ShortExact.mul_id_of_cover (h : ShortExact f g) (s : g.tgt.Flat)
    (e : p.Epi) (r : p.src.Flat) :
    ShortExact (f * p.tgt.id) (g * p.tgt.id) :=
  ⟨h.toExact.mul_id_of_epi h.epi _,
   h.mono_tensor_descend s e (r.mono_mul_id h.mono), h.epi.mul_id _⟩

theorem ShortExact.mul_id_of_flat_tgt [C.EnoughFlat]
    (h : ShortExact f g) (s : g.tgt.Flat) (Y : C.Ob) :
    ShortExact (f * Y.id) (g * Y.id) := by
  obtain ⟨p,rfl,e,r⟩ := EnoughFlat.cover Y
  exact h.mul_id_of_cover s e r

theorem ShortExact.id_mul_of_flat_tgt [C.EnoughFlat]
    (h : ShortExact f g) (s : g.tgt.Flat) (Y : C.Ob) :
    ShortExact (Y.id * f) (Y.id * g) :=
  ⟨h.toExact.id_mul_of_epi h.epi Y, (h.mul_id_of_flat_tgt s Y).mono.mul_flip,
   h.epi.id_mul _⟩

theorem Ob.Flat.of_tensor_mono (r : f.tgt.Flat)
    (m : ∀ Y : C.Ob, (f * Y.id).Mono) :
    f.src.Flat := by
  rw [flat_iff_mono]
  intro i mi
  apply Mono.mul_flip
  have h := (r.mono_id_mul mi).comp (m i.src) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  rw [← cylinder_comm] at h
  exact h.of_comp

theorem ShortExact.flat_left [C.EnoughFlat]
    (h : ShortExact f g) (r : f.tgt.Flat) (s : g.tgt.Flat) :
    f.src.Flat :=
  r.of_tensor_mono fun Y => (h.mul_id_of_flat_tgt s Y).mono

omit [C.Tensor] [C.Reg] [C.RightExact] in

theorem Exact.mono_of_pair (h : Exact f g)
    {v w k : C.Arr} (t : f.tgt = v.src)
    (m : ((Arr.comp (v) (f))).Mono) (e : (Arr.comp (k) (v)) = (Arr.comp (w) (g)))
    (u : g.tgt = w.src) (n : w.Mono) :
    v.Mono := by
  have a : v.ker ≤ f.im := by
    rw [h.eq, ← n.ker_comp u, ← e]
    exact ker_le_ker_comp ..
  rw [Mono, ← inf_of_le_right a, ← map_comap, ← ker_comp t, m.ker, map_bot]

theorem ShortExact.flat_middle [C.EnoughFlat]
    (h : ShortExact f g) (r : f.src.Flat) (s : g.tgt.Flat) :
    f.tgt.Flat := by
  rw [flat_iff_mono]
  intro i mi
  apply Mono.mul_flip
  have m := (h.mul_id_of_flat_tgt s i.tgt).mono.comp (r.mono_id_mul mi) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  rw [cylinder_comm] at m
  apply (h.toExact.mul_id_of_epi h.epi i.src).mono_of_pair (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) m
    (k := g * i.tgt.id) _ (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (s.mono_id_mul mi)
  rw [h.mid, cylinder_comm]

section

variable [C.Coker]

theorem ShortExact.flat_right_of_forall_mono (h : ShortExact f g) (r : g.src.Flat)
    (m : ∀ Y : C.Ob, (f * Y.id).Mono) :
    g.tgt.Flat := by
  rw [flat_iff_mono]
  intro i mi
  apply Mono.mul_flip
  let := regRectangle C
  rw [h.epi.mono_tgt_mul_iff (r.mono_id_mul mi)]
  have a := ((epi_proj i.tgt i.im).mono_mul_tgt_iff (m _)).mp (m _)
  rwa [ker_proj (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))), src_proj, h.eq, h.mid] at a

theorem ShortExact.flat_right_iff [C.EnoughFlat] (h : ShortExact f g) (r : g.src.Flat) :
    g.tgt.Flat ↔ ∀ Y : C.Ob, (f * Y.id).Mono :=
  ⟨fun s Y => (h.mul_id_of_flat_tgt s Y).mono,
   h.flat_right_of_forall_mono r⟩

end

end Conjectures.Bsd.SeedC03.Sheet

end
