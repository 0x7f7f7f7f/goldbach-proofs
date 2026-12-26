import Mathlib
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.SheetRectangles

/- Adapted from the verified BSD community modules ClosureC08OptimizerTheory.M13_Wave.
Original source openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Only the category sections used by the page construction are included.
The pointed ultralimit is supplied by the record model. -/

noncomputable section

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Structural.Plus --- -/
namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Ob Arr

variable {C : Sheet}

section
variable {X Y Z : C.Ob} {f g : C.Arr}

theorem Arr.ext_zip (hf : (Arr.On (f) ((HasPlus.plus (X) (Y))) (Z))) (hg : (Arr.On (g) ((HasPlus.plus (X) (Y))) (Z)))
    (he : ∀ x ∈ X.full, ∀ y ∈ Y.full, f (X.zip Y x y) = g (X.zip Y x y)) : f = g := by
  refine ext (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) fun x => ?_
  rw [← apply_id hf.src x, ← apply_id hg.src x, hp_ob_eq, ← zip_fst_snd]
  exact he _ (Ob.fst_mem ..) _ (Ob.snd_mem ..)

theorem Ob.zip_eq_zero_iff {x y} (hx : x ∈ X.full) (hy : y ∈ Y.full) :
    X.zip Y x y = 0 ↔ x = 0 ∧ y = 0 := by
  simpa [zip_zero_zero] using zip_eq_iff hx hy (X.full.zero_mem) (Y.full.zero_mem)

end

namespace Ob

variable (X Y Z : C.Ob)

@[simp] theorem src_plusSwap : (X.plusSwap Y).src = (HasPlus.plus (X) (Y)) := rfl
@[simp] theorem tgt_plusSwap : (X.plusSwap Y).tgt = (HasPlus.plus (Y) (X)) := rfl

@[simp] theorem fst_plusSwap : (Arr.comp (Y.fst X) (X.plusSwap Y)) = X.snd Y := by
  rw [plusSwap]; simpa only [Ob.tgt_snd, Ob.tgt_fst] using Arr.fst_comp_pair (X.snd Y) (X.fst Y)

@[simp] theorem snd_plusSwap : (Arr.comp (Y.snd X) (X.plusSwap Y)) = X.fst Y :=
  snd_comp_pair rfl rfl rfl

@[simp] theorem plusSwap_zip (x y : C.El) :
    X.plusSwap Y (X.zip Y x y) = Y.zip X y x := by
  rw [plusSwap, Arr.On.pair_apply (X := X.plus Y) (Y := Y) (Z := X) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩]; simp

@[simp] theorem plusSwap_inl : (Arr.comp (X.plusSwap Y) (X.inl Y)) = Y.inr X := by
  refine Arr.ext rfl rfl fun x => ?_
  simpa [comp_apply] using X.plusSwap_zip Y x 0

@[simp] theorem plusSwap_inr : (Arr.comp (X.plusSwap Y) (X.inr Y)) = Y.inl X := by
  refine Arr.ext rfl rfl fun y => ?_
  simpa [comp_apply] using X.plusSwap_zip Y 0 y

@[simp] theorem plusSwap_plusSwap : (Arr.comp (Y.plusSwap X) (X.plusSwap Y)) = ((HasPlus.plus (X) (Y))).id := by
  refine Arr.ext_zip ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ?_
  intros
  rw [comp_apply, plusSwap_zip, plusSwap_zip, hp_ob_eq, id_zip]

@[simp] theorem iso_plusSwap : (X.plusSwap Y).Iso :=
  ⟨mono_of_left_inv (X.plusSwap_plusSwap Y), epi_of_right_inv (Y.plusSwap_plusSwap X)⟩

@[simp] theorem inv_plusSwap : (X.plusSwap Y).inv = Y.plusSwap X :=
  (X.iso_plusSwap Y).inv_eq_of_right rfl (Y.plusSwap_plusSwap X)

@[simp] theorem map_plusSwap_box (U V : C.Cut) :
    (X.plusSwap Y).map (X.box Y U V) = Y.box X V U := by
  simp only [box, map_sup, ← map_comp, plusSwap_inl, plusSwap_inr]
  exact sup_comm ..

@[simp] theorem comap_plusSwap_box (U V : C.Cut) :
    (X.plusSwap Y).comap (Y.box X V U) = X.box Y U V := by
  rw [← (iso_plusSwap ..).map_inv, inv_plusSwap, map_plusSwap_box]

@[simp] theorem src_plusAssoc : (X.plusAssoc Y Z).src = (HasPlus.plus (((HasPlus.plus (X) (Y)))) (Z)) := rfl
@[simp] theorem tgt_plusAssoc : (X.plusAssoc Y Z).tgt = (HasPlus.plus X (HasPlus.plus Y Z)) := rfl

@[simp] theorem plusAssoc_zip (x y z : C.El) :
    X.plusAssoc Y Z (((HasPlus.plus (X) (Y))).zip Z (X.zip Y x y) z) =
      X.zip ((HasPlus.plus (Y) (Z))) x (Y.zip Z y z) := by
  rw [plusAssoc, Arr.On.pair_apply (X := (X.plus Y).plus Z) (Y := X) (Z := Y.plus Z) ⟨by simp, by simp⟩ ⟨by simp, by simp⟩, Arr.On.pair_apply (X := (X.plus Y).plus Z) (Y := Y) (Z := Z) ⟨by simp, by simp⟩ ⟨by simp, by simp⟩]
  simp [Arr.comp_apply, Ob.fst_zip, Ob.snd_zip, Ob.id_apply]

@[simp] theorem iso_plusAssoc : (X.plusAssoc Y Z).Iso := by
  constructor
  · rw [mono_iff, src_plusAssoc]
    intro a ha e
    obtain ⟨b,hb,z,hz,rfl⟩ := exists_zip ha
    obtain ⟨x,hx,y,hy,rfl⟩ := exists_zip hb
    rw [plusAssoc_zip, hp_ob_eq, zip_eq_zero_iff hx (zip_mem ..), zip_eq_zero_iff hy hz] at e
    rw [e.1, e.2.1, e.2.2, zip_zero_zero, zip_zero_zero]
  · rw [epi_iff, src_plusAssoc, tgt_plusAssoc]
    intro a ha
    obtain ⟨x,-,b,hb,rfl⟩ := exists_zip ha
    obtain ⟨y,-,z,-,rfl⟩ := exists_zip (by simpa [hp_ob_eq] using hb)
    exact ⟨_, zip_mem .., plusAssoc_zip ..⟩

@[simp] theorem inv_plusAssoc_zip (x y z : C.El) :
    (X.plusAssoc Y Z).inv (X.zip ((HasPlus.plus (Y) (Z))) x (Y.zip Z y z)) =
      ((HasPlus.plus (X) (Y))).zip Z (X.zip Y x y) z := by
  rw [← plusAssoc_zip, (iso_plusAssoc ..).inv_apply_apply (zip_mem ..)]

@[simp] theorem map_plusAssoc_box (U V W : C.Cut) :
    (X.plusAssoc Y Z).map (((HasPlus.plus (X) (Y))).box Z (X.box Y U V) W) =
      X.box ((HasPlus.plus (Y) (Z))) U (Y.box Z V W) := by
  apply le_antisymm
  · rintro _ ⟨a,ha,rfl⟩
    obtain ⟨b,hb,z,hz,rfl⟩ := mem_box_iff_exists.mp ha
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_box_iff_exists.mp hb
    rw [plusAssoc_zip]
    exact zip_mem_box_of_mem _ _ hx (zip_mem_box_of_mem _ _ hy hz)
  · intro a ha
    obtain ⟨x,hx,b,hb,rfl⟩ := mem_box_iff_exists.mp ha
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_box_iff_exists.mp hb
    exact ⟨_, zip_mem_box_of_mem _ _ (zip_mem_box_of_mem _ _ hx hy) hz, plusAssoc_zip ..⟩

@[simp] theorem comap_plusAssoc_box (U V W : C.Cut) :
    (X.plusAssoc Y Z).comap (X.box ((HasPlus.plus (Y) (Z))) U (Y.box Z V W)) =
      ((HasPlus.plus (X) (Y))).box Z (X.box Y U V) W := by
  rw [← map_plusAssoc_box, comap_map_of_le]
  · rw [(iso_plusAssoc ..).mono.ker]; exact bot_le
  · exact box_le_full ..

end Ob

namespace Arr.On

variable {X Y Z X' Y' Z' : C.Ob} {f g h : C.Arr}

theorem plusSwap_nat (hf : (Arr.On (f) (X) (X'))) (hg : (Arr.On (g) (Y) (Y'))) :
    (Arr.comp (X'.plusSwap Y') (((HasPlus.plus (f) (g))))) = (Arr.comp (((HasPlus.plus (g) (f)))) (X.plusSwap Y)) := by
  refine Arr.ext_zip (X := X) (Y := Y) (Z := (HasPlus.plus (Y') (X'))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
    (fun x _ y _ => ?_)
  rw [comp_apply, hf.plus_zip hg, plusSwap_zip, comp_apply, plusSwap_zip, hg.plus_zip hf]

theorem plusAssoc_nat
    (hf : (Arr.On (f) (X) (X'))) (hg : (Arr.On (g) (Y) (Y'))) (hh : (Arr.On (h) (Z) (Z'))) :
    (Arr.comp (X'.plusAssoc Y' Z') (((HasPlus.plus (((HasPlus.plus (f) (g)))) (h))))) = (Arr.comp (((HasPlus.plus (f) (HasPlus.plus (g) (h))))) (X.plusAssoc Y Z)) := by
  refine Arr.ext_zip (X := (HasPlus.plus (X) (Y))) (Y := Z) (Z := (HasPlus.plus (X') (HasPlus.plus (Y') (Z'))))
    (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (fun a ha z _ => ?_)
  obtain ⟨x,-,y,-,rfl⟩ := exists_zip ha
  rw [comp_apply, (hf.plus hg).plus_zip hh, hf.plus_zip hg, plusAssoc_zip, comp_apply,
    plusAssoc_zip, hp_ob_eq, hf.plus_zip (hg.plus hh), hg.plus_zip hh]; rfl

theorem plusSwap_pair (hf : (Arr.On (f) (Z) (X))) (hg : (Arr.On (g) (Z) (Y))) :
    (Arr.comp (X.plusSwap Y) (f.pair g)) = g.pair f := by
  refine Arr.ext (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (fun z => ?_)
  rw [comp_apply, hf.pair_apply hg, plusSwap_zip, hg.pair_apply hf]

theorem plusAssoc_pair (hf : (Arr.On (f) (X') (X))) (hg : (Arr.On (g) (X') (Y))) (hh : (Arr.On (h) (X') (Z))) :
    (Arr.comp (X.plusAssoc Y Z) ((f.pair g).pair h)) = f.pair (g.pair h) := by
  refine Arr.ext (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (fun w => ?_)
  rw [comp_apply, (hf.pair hg).pair_apply hh, hf.pair_apply hg, plusAssoc_zip,
    hf.pair_apply (hg.pair hh), hg.pair_apply hh]

theorem copair_plusSwap (hf : (Arr.On (f) (X) (Z))) (hg : (Arr.On (g) (Y) (Z))) :
    (Arr.comp (f.copair g) (Y.plusSwap X)) = g.copair f := by
  refine Arr.ext_zip (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (hg.copair hf) (fun y _ x _ => ?_)
  focus (rewrite [comp_apply, plusSwap_zip, copair_zip, copair_zip, add_comm]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem copair_plusAssoc (hf : (Arr.On (f) (X) (X'))) (hg : (Arr.On (g) (Y) (X'))) (hh : (Arr.On (h) (Z) (X'))) :
    (Arr.comp (f.copair (g.copair h)) (X.plusAssoc Y Z)) = (f.copair g).copair h := by
  refine Arr.ext_zip (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) ((hf.copair hg).copair hh) (fun a ha z _ => ?_)
  obtain ⟨x,-,y,-,rfl⟩ := exists_zip ha
  focus (rewrite [comp_apply, plusAssoc_zip, copair_zip, copair_zip, copair_zip, copair_zip, add_assoc]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem map_plusSwap_graph (hf : (Arr.On (f) (X) (Y))) (hi : f.Iso) :
    (X.plusSwap Y).map f.graph = f.inv.graph := by
  obtain ⟨rfl, rfl⟩ := hf
  have e : f.pair f.src.id = (Arr.comp (f.tgt.id.pair f.inv) (f)) := by
    focus (rewrite [pair_comp, id_comp, hi.inv_comp]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  have hid : (Arr.On (f.src.id) (f.src) (f.src)) := by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))
  rw [graph, ← im_comp, plusSwap_pair hid (on_self f), e, im_comp,
    hi.epi.im, map_full (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))), graph, src_inv]

end Arr.On
end Conjectures.Bsd.SeedC03.Sheet

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Ext --- -/
namespace Conjectures.Bsd.SeedC03.Sheet.Map

variable {C D : Sheet} {F G : C.Map D}

theorem ext (dom : ∀ X, F.Dom X ↔ G.Dom X) (arr : ∀ f, F.arr f = G.arr f) : F = G := by
  have ed := funext fun X => propext (dom X)
  have eo : F.ob = G.ob := by
    funext X
    simpa only [src_arr, Ob.src_id] using congrArg Arr.src (arr X.id)
  have ea := funext arr
  cases F; cases G
  cases ed; cases eo; cases ea; rfl

theorem ext_total [F.Total] [G.Total] (arr : ∀ f, F.arr f = G.arr f) : F = G :=
  ext (fun X => iff_of_true (F.dom_all X) (G.dom_all X)) arr

theorem cut_eq_of_arr [C.Reg] [F.Total] [G.Total] [F.PP] [G.PP]
    (arr : ∀ f, F.arr f = G.arr f) (U : C.Cut) : F.cut U = G.cut U := by
  induction U using Cut.induction_sup with
  | single X U h =>
    rw [← Ob.im_incl h, F.cut_im (F.dom_all _) (F.dom_all _),
      G.cut_im (G.dom_all _) (G.dom_all _), arr]
  | sup _ _ ha hb =>
    rw [F.cut_sup, G.cut_sup, ha, hb]

theorem PP.ext {p q : F.PP} (cut : ∀ U, p.cut U = q.cut U) : p = q := by
  have e := funext cut
  cases p; cases q; cases e; rfl

theorem PP.unique [C.Reg] [F.Total] (p q : F.PP) : p = q :=
  PP.ext (@cut_eq_of_arr _ _ F F _ _ _ p q (fun _ => rfl))

variable [C.Tensor] [D.Tensor]

theorem Sym.ext {s t : F.Sym}
    (hu : s.unit = t.unit)
    (hm : ∀ X Y, s.split X Y = t.split X Y) :
    s = t := by
  have em := funext (fun X => funext (hm X))
  rcases s with ⟨⟨⟩,_⟩
  rcases t with ⟨⟨⟩,_⟩
  cases hu; cases em; rfl

theorem Sym.unique_strict [F.Total] (s t : F.Sym)
    (hs : @StrictMul _ _ _ _ F s) (ht : @StrictMul _ _ _ _ F t) : s = t :=
  Sym.ext (hs.unit_one.trans ht.unit_one.symm) fun X Y =>
    (hs.split_id X Y (F.dom_all _) (F.dom_all _)).trans
      (ht.split_id X Y (F.dom_all _) (F.dom_all _)).symm

end Conjectures.Bsd.SeedC03.Sheet.Map

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map --- -/
namespace Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {C D E : Sheet} {F : C.Map D} {G : D.Map E} [F.PP] [G.PP]
  {X : C.Ob} {U V : C.Cut} {f : C.Arr}

namespace Preserves
variable {q : C.Charge} {r : D.Charge} {s : E.Charge}
  (p : F.Preserves q r)
include p

theorem obj (d : F.Dom X) : r.obj (F.ob X) = q.obj X := by
  rw [← r.full, ← F.cut_full d]
  exact p d le_rfl

theorem arr (d : F.Dom f.src) (e : F.Dom f.tgt) :
    r.arr (F.arr f) = q.arr f := by
  rw [← r.im, ← F.cut_im d e]
  exact p e f.im_le_full

theorem gap (d : F.Dom X) (u : U ≤ X.full) (v : V ≤ X.full) :
    r.gap (F.cut U) (F.cut V) = q.gap U V := by
  rw [Charge.gap, ← F.cut_inf d u v, p d u, p d (inf_le_left.trans u), Charge.gap]

theorem link (l : F.Link) (u : U ≤ l.src.full) : r (l.cut U) = q U := by
  rw [l.cut_eq u, r.map_mono_arr l.isIso.mono, p l.dom u]
  rw [l.iso_on.src]; exact F.cut_le_full l.dom u

theorem link_obj (l : F.Link) : r.obj l.tgt = q.obj l.src := by
  rw [← r.full, ← l.cut_full]
  exact p.link l le_rfl

theorem link_arr (l m : F.Link) (h : (Arr.On (f) (l.src) (m.src))) :
    r.arr (l.arr m f) = q.arr f := by
  rw [← r.im, ← l.cut_im m h]
  exact p.link m (h.tgt ▸ f.im_le_full)

theorem link_gap (l : F.Link) (u : U ≤ l.src.full) (V : C.Cut) :
    r.gap (l.cut U) (l.cut V) = q.gap U V := by
  rw [Charge.gap, ← l.cut_inf, p.link l u, p.link l (inf_le_left.trans u), Charge.gap]

omit p

theorem of_obj [C.Reg] [F.ClosedSub]
    (h : ∀ Y, F.Dom Y → r.obj (F.ob Y) = q.obj Y) :
    F.Preserves q r := by
  intro X U d u
  have e : F.Dom (X.incl U).tgt := by simpa
  have b : F.Dom (X.incl U).src := ClosedSub.sub_closed (X.mono_incl U) e
  rw [← Ob.im_incl u, F.cut_im b e, r.im,
    r.arr_mono (F.mono_arr (X.mono_incl U) b e), src_arr, h _ b,
    q.im, q.arr_mono (X.mono_incl U)]

theorem comp (g : G.Preserves r s) (h : F.Preserves q r) :
    (G.comp F).Preserves q s := fun _ _ d u =>
  (g d.2 (F.cut_le_full d.1 u)).trans (h d.1 u)

end Preserves

variable [C.Length] [D.Length]

instance (P : C.Ob → Prop) [AdditiveDomain P] :
    (inclusion P).LengthPreserving := ⟨fun _ _ => rfl⟩

theorem lengthPreserving_iff : F.LengthPreserving ↔
    F.Preserves (Length.charge C) (Length.charge D) :=
  ⟨fun h _ _ => h.len_cut, fun h => ⟨fun d u => h d u⟩⟩

theorem LengthPreserving.of_rk [C.Reg] [F.ClosedSub]
    (h : ∀ Y, F.Dom Y → (F.ob Y).rk = Y.rk) : F.LengthPreserving :=
  lengthPreserving_iff.mpr (.of_obj h)

variable (F) [F.LengthPreserving]

theorem preserves_length : F.Preserves (Length.charge C) (Length.charge D) :=
  lengthPreserving_iff.mp inferInstance

theorem len_cut (d : F.Dom X) (u : U ≤ X.full) : len (F.cut U) = len U :=
  F.preserves_length d u

theorem rk_ob (d : F.Dom X) : (F.ob X).rk = X.rk :=
  F.preserves_length.obj d

theorem len_arr (d : F.Dom f.src) (e : F.Dom f.tgt) :
    len (F.arr f) = len f :=
  F.preserves_length.arr d e

theorem gap_cut (d : F.Dom X) (u : U ≤ X.full) (v : V ≤ X.full) :
    gap (F.cut U) (F.cut V) = gap U V :=
  F.preserves_length.gap d u v

theorem dist_cut (d : F.Dom X) (u : U ≤ X.full) (v : V ≤ X.full) :
    dist (F.cut U) (F.cut V) = dist U V := by
  rw [Cut.dist_eq, d1_eq, F.gap_cut d u v, F.gap_cut d v u, Cut.dist_eq, d1_eq]

theorem lipschitzOn_cut (d : F.Dom X) :
    LipschitzOnWith 1 F.cut (Set.Iic X.full) :=
  .of_dist_le_mul fun _ u _ v => by rw [F.dist_cut d u v]; simp

theorem reflects_of_length [C.Ranked] : F.Reflects where
  le_of d _ _ u v h := le_of_gap (by rw [← F.gap_cut d u v, gap_of_le h])

instance [E.Length] [G.LengthPreserving] : (G.comp F).LengthPreserving :=
  lengthPreserving_iff.mpr (G.preserves_length.comp F.preserves_length)

namespace Link
variable {F}

theorem len_cut (l : F.Link) (u : U ≤ l.src.full) : len (l.cut U) = len U :=
  F.preserves_length.link l u

theorem rk_tgt (l : F.Link) : l.tgt.rk = l.src.rk :=
  F.preserves_length.link_obj l

theorem len_arr (l m : F.Link) (h : (Arr.On (f) (l.src) (m.src))) :
    len (l.arr m f) = len f :=
  F.preserves_length.link_arr l m h

theorem gap_cut (l : F.Link) (u : U ≤ l.src.full) (V : C.Cut) :
    gap (l.cut U) (l.cut V) = gap U V :=
  F.preserves_length.link_gap l u V

theorem dist_cut (l : F.Link) (u : U ≤ l.src.full) (v : V ≤ l.src.full) :
    dist (l.cut U) (l.cut V) = dist U V := by
  rw [Cut.dist_eq, d1_eq, l.gap_cut u V, l.gap_cut v U, Cut.dist_eq, d1_eq]

theorem gap_cut_le (l : F.Link) (U V : C.Cut) : gap (l.cut U) (l.cut V) ≤ gap U V := by
  rw [← l.cut_inf_src U, ← l.cut_inf_src V, l.gap_cut inf_le_right]
  exact gap_inf_right_le ..

theorem lipschitz_cut (l : F.Link) : LipschitzWith 1 l.cut :=
  .of_dist_le_mul fun u v => by
    rw [NNReal.coe_one, one_mul]
    exact add_le_add (l.gap_cut_le u v) (l.gap_cut_le v u)

end Link
end Conjectures.Bsd.SeedC03.Sheet.Map

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Reflection --- -/
namespace Conjectures.Bsd.SeedC03.Sheet.Map

open Ob Arr
variable {C D E : Sheet} (F : C.Map D)
variable {X Y : C.Ob} {U V : C.Cut} {f g : C.Arr}

section
variable [F.PP] [F.Reflects]

theorem cut_le_cut (d : F.Dom X) (u : U ≤ X.full) (v : V ≤ X.full) :
    F.cut U ≤ F.cut V ↔ U ≤ V :=
  ⟨Reflects.le_of d u v, fun h => F.cut_mono h⟩

theorem cut_inj (d : F.Dom X) (u : U ≤ X.full) (v : V ≤ X.full) :
    F.cut U = F.cut V ↔ U = V :=
  ⟨fun h => le_antisymm ((F.cut_le_cut d u v).mp h.le)
    ((F.cut_le_cut d v u).mp h.ge), congrArg F.cut⟩

theorem mono_arr_iff (d : F.Dom f.src) (e : F.Dom f.tgt) :
    (F.arr f).Mono ↔ f.Mono := by
  unfold Mono
  focus (rewrite [← cut_ker, ← F.cut_inj d f.ker_le_full bot_le, cut_bot]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem epi_arr_iff (d : F.Dom f.src) (e : F.Dom f.tgt) :
    (F.arr f).Epi ↔ f.Epi := by
  unfold Epi
  focus (rewrite [← cut_im, tgt_arr, ← F.cut_inj e f.im_le_full le_rfl, cut_full]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem iso_arr_iff (d : F.Dom f.src) (e : F.Dom f.tgt) :
    (F.arr f).Iso ↔ f.Iso :=
  and_congr (F.mono_arr_iff d e) (F.epi_arr_iff d e)

theorem exact_arr_iff (m : f.tgt = g.src)
    (d : F.Dom f.src) (e : F.Dom f.tgt) (k : F.Dom g.tgt) :
    Exact (F.arr f) (F.arr g) ↔ Exact f g := by
  refine ⟨fun h => ⟨m, ?_⟩, fun h => F.exact_arr h d e k⟩
  have : F.Dom g.src := m ▸ e
  focus (rewrite [← F.cut_inj e, cut_im, cut_ker, h.eq]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem shortExact_arr_iff (m : f.tgt = g.src)
    (d : F.Dom f.src) (e : F.Dom f.tgt) (k : F.Dom g.tgt) :
    ShortExact (F.arr f) (F.arr g) ↔ ShortExact f g :=
  ⟨fun h => ⟨(F.exact_arr_iff m d e k).mp h.toExact, (F.mono_arr_iff d e).mp h.mono,
    (F.epi_arr_iff (m ▸ e) k).mp h.epi⟩,
  fun h => F.shortExact_arr h d e k⟩

namespace Link
variable {F}

theorem cut_le_cut (l : F.Link) (u : U ≤ l.src.full) :
    l.cut U ≤ l.cut V ↔ U ≤ V := by
  focus (rewrite [l.cut_eq u, cut, Mono.map_le_map_iff, F.cut_le_cut l.dom]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem cut_inj (l : F.Link) (u : U ≤ l.src.full) (v : V ≤ l.src.full) :
    l.cut U = l.cut V ↔ U = V :=
  ⟨fun h => le_antisymm ((l.cut_le_cut u).mp h.le) ((l.cut_le_cut v).mp h.ge),
    congrArg l.cut⟩

theorem mono_arr_iff (l m : F.Link) (h : (Arr.On (f) (l.src) (m.src))) :
    (l.arr m f).Mono ↔ f.Mono := by
  unfold Mono
  focus (rewrite [← cut_ker, ← l.cut_bot, cut_inj]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem epi_arr_iff (l m : F.Link) (h : (Arr.On (f) (l.src) (m.src))) :
    (l.arr m f).Epi ↔ f.Epi := by
  unfold Epi
  focus (rewrite [← cut_im, tgt_arr, ← m.cut_full_of h.tgt, cut_inj]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem iso_arr_iff (l m : F.Link) (h : (Arr.On (f) (l.src) (m.src))) :
    (l.arr m f).Iso ↔ f.Iso :=
  and_congr (mono_arr_iff l m h) (epi_arr_iff l m h)

theorem exact_arr_iff (l m n : F.Link) (hf : (Arr.On (f) (l.src) (m.src))) (hg : (Arr.On (g) (m.src) (n.src))) :
    Exact (l.arr m f) (m.arr n g) ↔ Exact f g := by
  refine ⟨fun h => ⟨by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)), ?_⟩, exact_arr l m n hf hg⟩
  focus (rewrite [← m.cut_inj, cut_im l, cut_ker _ n, h.eq]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem shortExact_arr_iff (l m n : F.Link)
    (hf : (Arr.On (f) (l.src) (m.src))) (hg : (Arr.On (g) (m.src) (n.src))) :
    ShortExact (l.arr m f) (m.arr n g) ↔ ShortExact f g :=
  ⟨fun h => ⟨(exact_arr_iff l m n hf hg).mp h.toExact, (mono_arr_iff l m hf).mp h.mono,
    (epi_arr_iff m n hg).mp h.epi⟩,
    shortExact_arr l m n hf hg⟩

theorem isGraph_cut_iff (l m : F.Link) (u : U ≤ ((HasPlus.plus (l.src) (m.src))).full) :
    l.tgt.IsGraph m.tgt (((HasPlus.plus (l) (m))).cut U) ↔ l.src.IsGraph m.src U := by
  constructor
  · intro h
    refine ⟨u, ?_, ?_⟩
    · focus (rewrite [← l.cut_inj, cut_map ((HasPlus.plus (l) (m))), arr_fst, h.total, cut_full]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (rw [← Ob.tgt_fst l.src m.src]; exact Arr.map_le_full ..) | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
    · focus (rewrite [← m.cut_inj, cut_comap _ ((HasPlus.plus (l) (m))), arr_inr, h.single, cut_bot]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (rw [← Ob.src_inr l.src m.src]; exact Arr.comap_le_full ..) | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  · intro h
    obtain ⟨f, t, rfl⟩ := h.exists_arr
    focus (rewrite [cut_graph]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
    exact (arr_on ..).isGraph

end Link

instance (priority := 100) : F.Faithful where
  inj {f g} p d e h := by
    have gs : g.src = f.src := p.src.symm
    have gt : g.tgt = f.tgt := p.tgt.symm
    clear p
    focus (rewrite [← graph_inj, ← ((HasPlus.plus (F.link f.src) (F.link f.tgt))).cut_inj, Link.cut_graph,
      Link.cut_graph, link_arr, link_arr, h]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simpa [hp_ob_eq, F.src_link d, F.src_link e, gs, gt] using g.graph_le_full) | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

end

theorem arr_inj [F.Faithful] (p : f.Par g) (d : F.Dom f.src) (e : F.Dom f.tgt) :
    F.arr f = F.arr g ↔ f = g :=
  ⟨Faithful.inj p d e, congrArg F.arr⟩

theorem Link.arr_inj {F : C.Map D} [F.Faithful] (l m : F.Link)
    (hf : (Arr.On (f) (l.src) (m.src))) (hg : (Arr.On (g) (l.src) (m.src))) :
    l.arr m f = l.arr m g ↔ f = g := by
  refine ⟨fun h => ?_, congrArg _⟩
  apply (F.arr_inj (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))).mp
  apply m.isIso.mono.cancel (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  focus (rewrite [← arr_iso l, ← arr_iso l, h]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

section
variable [F.PP] [F.CutSurj]

theorem cut_surj (d : F.Dom X) {W : D.Cut} (w : W ≤ (F.ob X).full) :
    ∃ U, U ≤ X.full ∧ F.cut U = W := CutSurj.cut_surj X d W w

namespace Link
variable {F}

theorem cut_surj (l : F.Link) {W : D.Cut} (w : W ≤ l.tgt.full) :
    ∃ U, U ≤ l.src.full ∧ l.cut U = W := by
  obtain ⟨U, u, h⟩ := F.cut_surj l.dom (W := l.iso.comap W) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  exact ⟨U, u, by focus (rewrite [cut_eq, h, Epi.map_comap]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))⟩

private theorem arr_surj_aux [F.Reflects] (l m : F.Link) {g : D.Arr}
    (t : (Arr.On (g) (l.tgt) (m.tgt))) :
    ∃ f, ((Arr.On (f) (l.src) (m.src))) ∧ l.arr m f = g := by
  obtain ⟨U, u, h⟩ := ((HasPlus.plus (l) (m))).cut_surj (W := g.graph) (by rw [Link.tgt_plus, ← t.1, ← t.2]; exact g.graph_le_full)
  have k := t.isGraph
  focus (rewrite [← h, isGraph_cut_iff] at k; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  obtain ⟨f, s, rfl⟩ := k.exists_arr
  exact ⟨f, s, by focus (rewrite [← graph_inj, ← cut_graph, h]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))⟩

end Link

instance (priority := 100) [F.Reflects] : F.Full where
  surj X Y d e g t := by
    obtain ⟨f, s, h⟩ := (F.link X).arr_surj_aux (F.link Y) (g := g) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
    focus (rewrite [src_link, src_link] at s; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
    focus (rewrite [link_arr] at h; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
    exact ⟨f, s, h⟩

end

theorem arr_surj [F.Full] (d : F.Dom X) (e : F.Dom Y)
    {g : D.Arr} (t : (Arr.On (g) (F.ob X) (F.ob Y))) :
    ∃ f, ((Arr.On (f) (X) (Y))) ∧ F.arr f = g := Full.surj X Y d e g t

namespace Link
variable {F}

theorem arr_surj [F.Full] (l m : F.Link) {g : D.Arr} (t : (Arr.On (g) (l.tgt) (m.tgt))) :
    ∃ f, ((Arr.On (f) (l.src) (m.src))) ∧ l.arr m f = g := by
  obtain ⟨f, s, h⟩ := F.arr_surj l.dom m.dom (g := (Arr.comp ((Arr.comp (m.iso.inv) (g))) (l.iso))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  refine ⟨f, s, arr_eq _ _ s.src t.src ?_⟩
  focus (rewrite [h, ← comp_assoc, ← comp_assoc m.iso, m.isIso.comp_inv, id_comp]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

end Link

section
variable (X Y : C.Ob) (a : C.Arr → D.Arr) (g : D.Arr)

open Classical in
private def pickArr : C.Arr :=
  if h : ∃ f, ((Arr.On (f) (X) (Y))) ∧ a f = g then h.choose else X.zero Y

private theorem pickArr_on : (Arr.On (pickArr X Y a g) (X) (Y)) := by
  unfold pickArr
  split
  · rename_i h; exact h.choose_spec.1
  · (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))

private theorem pickArr_spec (h : ∃ f, ((Arr.On (f) (X) (Y))) ∧ a f = g) :
    a (pickArr X Y a g) = g := by rw [pickArr, dite_eq_left h]; exact h.choose_spec.2

variable (c : C.Cut → D.Cut) (W : D.Cut)

open Classical in
private def pickCut : C.Cut :=
  if h : ∃ U, U ≤ X.full ∧ c U = W then h.choose else ⊥

private theorem pickCut_le : pickCut X c W ≤ X.full := by
  unfold pickCut
  split
  · rename_i h; exact h.choose_spec.1
  · exact bot_le

private theorem pickCut_spec (h : ∃ U, U ≤ X.full ∧ c U = W) :
    c (pickCut X c W) = W := by rw [pickCut, dite_eq_left h]; exact h.choose_spec.2
end

def liftArr (X Y : C.Ob) : D.Arr → C.Arr := pickArr X Y F.arr
@[simp] theorem src_liftArr (X Y g) : (F.liftArr X Y g).src = X := (pickArr_on ..).src
@[simp] theorem tgt_liftArr (X Y g) : (F.liftArr X Y g).tgt = Y := (pickArr_on ..).tgt

theorem arr_liftArr_of_exists {g} (h : ∃ f, ((Arr.On (f) (X) (Y))) ∧ F.arr f = g) :
    F.arr (F.liftArr X Y g) = g := pickArr_spec _ _ _ _ h

theorem arr_liftArr [F.Full] (d : F.Dom X) (e : F.Dom Y) {g}
    (t : (Arr.On (g) (F.ob X) (F.ob Y))) : F.arr (F.liftArr X Y g) = g :=
  F.arr_liftArr_of_exists (F.arr_surj d e t)

theorem liftArr_arr [F.Faithful] (d : F.Dom X) (e : F.Dom Y) (s : (Arr.On (f) (X) (Y))) :
    F.liftArr X Y (F.arr f) = f :=
  (F.arr_inj (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))).mp (F.arr_liftArr_of_exists ⟨f, s, rfl⟩)

section
variable [F.PP]

def liftCut (X : C.Ob) : D.Cut → C.Cut := pickCut X F.cut
theorem liftCut_le_full (X W) : F.liftCut X W ≤ X.full := pickCut_le ..

theorem cut_liftCut_of_exists {W} (h : ∃ U, U ≤ X.full ∧ F.cut U = W) :
    F.cut (F.liftCut X W) = W := pickCut_spec _ _ _ h

theorem cut_liftCut [F.CutSurj] (d : F.Dom X) {W} (w : W ≤ (F.ob X).full) :
    F.cut (F.liftCut X W) = W := F.cut_liftCut_of_exists (F.cut_surj d w)

theorem liftCut_cut [F.Reflects] (d : F.Dom X) (u : U ≤ X.full) :
    F.liftCut X (F.cut U) = U :=
  (F.cut_inj d (F.liftCut_le_full ..) u).mp (F.cut_liftCut_of_exists ⟨U, u, rfl⟩)
end

namespace Link
variable {F}

def liftArr (l m : F.Link) : D.Arr → C.Arr :=
  pickArr l.src m.src (l.arr m)
@[simp] theorem src_liftArr (l m : F.Link) (g) :
    (l.liftArr m g).src = l.src := (pickArr_on ..).src
@[simp] theorem tgt_liftArr (l m : F.Link) (g) :
    (l.liftArr m g).tgt = m.src := (pickArr_on ..).tgt

theorem arr_liftArr_of_exists (l m : F.Link) {g}
    (h : ∃ f, ((Arr.On (f) (l.src) (m.src))) ∧ l.arr m f = g) :
    l.arr m (l.liftArr m g) = g := pickArr_spec _ _ _ _ h

theorem arr_liftArr [F.Full] (l m : F.Link) {g} (t : (Arr.On (g) (l.tgt) (m.tgt))) :
    l.arr m (l.liftArr m g) = g := l.arr_liftArr_of_exists m (l.arr_surj m t)

theorem liftArr_arr [F.Faithful] (l m : F.Link) (s : (Arr.On (f) (l.src) (m.src))) :
    l.liftArr m (l.arr m f) = f :=
  (l.arr_inj m (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) s).mp (l.arr_liftArr_of_exists m ⟨f, s, rfl⟩)

variable [F.PP]

def liftCut (l : F.Link) : D.Cut → C.Cut := pickCut l.src l.cut
theorem liftCut_le_full (l : F.Link) (W) : l.liftCut W ≤ l.src.full := pickCut_le ..

theorem cut_liftCut_of_exists (l : F.Link) {W} (h : ∃ U, U ≤ l.src.full ∧ l.cut U = W) :
    l.cut (l.liftCut W) = W := pickCut_spec _ _ _ h

theorem cut_liftCut [F.CutSurj] (l : F.Link) {W} (w : W ≤ l.tgt.full) :
    l.cut (l.liftCut W) = W := l.cut_liftCut_of_exists (l.cut_surj w)

theorem liftCut_cut [F.Reflects] (l : F.Link) (u : U ≤ l.src.full) :
    l.liftCut (l.cut U) = U :=
  (l.cut_inj (l.liftCut_le_full ..) u).mp (l.cut_liftCut_of_exists ⟨U, u, rfl⟩)
end Link

def liftLink (Z : D.Ob) : F.Link := Classical.epsilon fun l => l.tgt = Z

theorem tgt_liftLink_of_exists {Z : D.Ob} (h : ∃ l : F.Link, l.tgt = Z) :
    (F.liftLink Z).tgt = Z := Classical.epsilon_spec h

@[simp] theorem tgt_liftLink [F.EssSurj] (Z : D.Ob) : (F.liftLink Z).tgt = Z :=
  F.tgt_liftLink_of_exists (EssSurj.ess_surj Z)

instance (P : C.Ob → Prop) [AdditiveDomain P] : (inclusion P).Embeds where
  le_of _ _ _ _ _ h := h
  cut_surj _ _ V v := ⟨V, v, rfl⟩

instance : C.idMap.IsEquiv where
  ess_surj X := ⟨C.idMap.link X, by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))⟩

variable (G : D.Map E)

instance [F.Faithful] [G.Faithful] : (G.comp F).Faithful where
  inj p d e h :=
    (F.arr_inj p d.1 e.1).mp
      ((G.arr_inj (F.arr_par p) (by rw [src_arr]; exact d.2)
        (by rw [tgt_arr]; exact e.2)).mp h)

instance [F.Full] [G.Full] : (G.comp F).Full where
  surj X Y d e g t := by
    obtain ⟨a, ta, rfl⟩ := G.arr_surj d.2 e.2 t
    obtain ⟨f, tf, rfl⟩ := F.arr_surj d.1 e.1 ta
    exact ⟨f, tf, rfl⟩

instance [F.EssSurj] [G.EssSurj] : (G.comp F).EssSurj where
  ess_surj Z := by
    obtain ⟨m, rfl⟩ := EssSurj.ess_surj (F := G) Z
    obtain ⟨l, h⟩ := EssSurj.ess_surj (F := F) m.src
    have d : G.Dom (F.ob l.src) := by
      simpa [l.src_iso] using (G.dom_iso_iff l.isIso).mpr (by simpa [l.tgt_iso, h] using m.dom)
    exact ⟨⟨l.src, m.tgt, ⟨l.dom, d⟩, (Arr.comp (m.iso) (G.arr l.iso)), ⟨by simp [G.src_arr, l.src_iso], by simp [m.tgt_iso]⟩, m.isIso.comp (G.iso_arr l.isIso (by simpa [l.src_iso] using d)) (by simp [G.tgt_arr, l.tgt_iso, h, m.src_iso])⟩, rfl⟩

variable [F.PP] [G.PP]

instance [F.Reflects] [G.Reflects] : (G.comp F).Reflects where
  le_of d _ _ _ _ h := by
    focus (rewrite [comp_cut, comp_cut, G.cut_le_cut d.2, F.cut_le_cut d.1] at h; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

instance [F.CutSurj] [G.CutSurj] : (G.comp F).CutSurj where
  cut_surj X d W w := by
    obtain ⟨V, v, rfl⟩ := G.cut_surj d.2 w
    obtain ⟨U, u, rfl⟩ := F.cut_surj d.1 v
    exact ⟨U, u, rfl⟩

instance [F.Embeds] [G.Embeds] : (G.comp F).Embeds where
instance [F.IsEquiv] [G.IsEquiv] : (G.comp F).IsEquiv where

end Conjectures.Bsd.SeedC03.Sheet.Map

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalReflection --- -/
namespace Conjectures.Bsd.SeedC03.Sheet.Map

variable {C D : Sheet} (F : C.Map D) [F.Total]
variable {X Y : C.Ob} {U V : C.Cut} {f g : C.Arr}

theorem arr_injT [F.Faithful] (p : f.Par g) : F.arr f = F.arr g ↔ f = g :=
  F.arr_inj p (F.dom_all _) (F.dom_all _)

theorem arr_surjT [F.Full] {g : D.Arr} (t : (Arr.On (g) (F.ob X) (F.ob Y))) :
    ∃ f, ((Arr.On (f) (X) (Y))) ∧ F.arr f = g :=
  F.arr_surj (F.dom_all _) (F.dom_all _) t

theorem arr_liftArrT [F.Full] {g} (t : (Arr.On (g) (F.ob X) (F.ob Y))) : F.arr (F.liftArr X Y g) = g :=
  F.arr_liftArr (F.dom_all _) (F.dom_all _) t

theorem liftArr_arrT [F.Faithful] (s : (Arr.On (f) (X) (Y))) : F.liftArr X Y (F.arr f) = f :=
  F.liftArr_arr (F.dom_all _) (F.dom_all _) s

variable [F.PP]

theorem cut_liftCutT [F.CutSurj] {W} (w : W ≤ (F.ob X).full) : F.cut (F.liftCut X W) = W :=
  F.cut_liftCut (F.dom_all _) w

theorem liftCut_cutT [F.Reflects] (u : U ≤ X.full) : F.liftCut X (F.cut U) = U :=
  F.liftCut_cut (F.dom_all _) u

section
variable [F.CutSurj]

theorem cut_surjT {W : D.Cut} (w : W ≤ (F.ob X).full) : ∃ U, U ≤ X.full ∧ F.cut U = W :=
  F.cut_surj (F.dom_all _) w

end

variable [F.Reflects]

theorem cut_le_cutT (u : U ≤ X.full) (v : V ≤ X.full) : F.cut U ≤ F.cut V ↔ U ≤ V :=
  F.cut_le_cut (F.dom_all _) u v

theorem cut_injT (u : U ≤ X.full) (v : V ≤ X.full) : F.cut U = F.cut V ↔ U = V :=
  F.cut_inj (F.dom_all _) u v

theorem mono_arr_iffT (f : C.Arr) : (F.arr f).Mono ↔ f.Mono :=
  F.mono_arr_iff (F.dom_all _) (F.dom_all _)

theorem epi_arr_iffT (f : C.Arr) : (F.arr f).Epi ↔ f.Epi :=
  F.epi_arr_iff (F.dom_all _) (F.dom_all _)

theorem iso_arr_iffT (f : C.Arr) : (F.arr f).Iso ↔ f.Iso :=
  F.iso_arr_iff (F.dom_all _) (F.dom_all _)

theorem exact_arr_iffT (m : f.tgt = g.src) : Exact (F.arr f) (F.arr g) ↔ Exact f g :=
  F.exact_arr_iff m (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem shortExact_arr_iffT (m : f.tgt = g.src) : ShortExact (F.arr f) (F.arr g) ↔ ShortExact f g :=
  F.shortExact_arr_iff m (F.dom_all _) (F.dom_all _) (F.dom_all _)

end Conjectures.Bsd.SeedC03.Sheet.Map

end
