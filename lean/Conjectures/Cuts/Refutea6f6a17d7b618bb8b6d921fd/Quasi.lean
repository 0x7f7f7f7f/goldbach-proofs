import Mathlib
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.Trans

/- Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
HW denotes OAI/NumberTheory/HeckeWeil. The other modules are under
OAI/NumberTheory/BSD/RADCOM. Operations use the verified BSD signatures. -/

open Conjectures.Bsd.SeedC03

/- Cat.Maps.Transfer -/
noncomputable section FromCatMapsTransfer
/- Adapted from the verified ClosureRadcomStrongBuildTheory.Transfer proofs. -/
open Conjectures.Bsd.SeedC03.Sheet
section
namespace Conjectures.Bsd.SeedC03.Sheet.Map

open Ob Arr
variable {C D E : Sheet} {F G : C.Map D}
variable {X Y : C.Ob} {f : C.Arr} {U : C.Cut}

section
variable [F.Full] [F.Faithful]

namespace Link

theorem iso_arr_iff_full (l m : F.Link) (t : (Arr.On (f)  (l.src)  (m.src))) :
    (l.arr m f).Iso ↔ f.Iso := by
  refine ⟨fun i => ?_, l.iso_arr m t⟩
  obtain ⟨g, s, e⟩ := m.arr_surj l (g := (l.arr m f).inv) (by exact Iff.mpr on_iff ⟨Eq.trans (src_inv (arr l m f)) (tgt_arr l m f), Eq.trans (tgt_inv (arr l m f)) (src_arr l m f)⟩)
  constructor
  · apply mono_of_left_inv (g := g)
    (focus (rewrite [← l.arr_inj l, arr_comp _ m, e, i.inv_comp, arr_id_of, src_arr]; rotate_left; exact And.left (Iff.mp on_iff t); exact Iff.mpr on_iff ⟨And.left (Iff.mp on_iff t), And.right (Iff.mp on_iff t)⟩; exact Iff.mpr on_iff ⟨And.left (Iff.mp on_iff s), And.right (Iff.mp on_iff s)⟩; exact Iff.mpr on_iff ⟨Eq.trans (src_comp g f) (And.left (Iff.mp on_iff t)), Eq.trans (tgt_comp g f) (And.right (Iff.mp on_iff s))⟩; exact Iff.mpr on_iff ⟨Eq.trans (src_id (Arr.src f)) (And.left (Iff.mp on_iff t)), Eq.trans (tgt_id (Arr.src f)) (And.left (Iff.mp on_iff t))⟩; with_reducible rfl))
  · apply epi_of_right_inv (g := g)
    (focus (rewrite [← m.arr_inj m, arr_comp _ l, e, i.comp_inv, arr_id_of, tgt_arr]; rotate_left; exact And.right (Iff.mp on_iff t); exact Iff.mpr on_iff ⟨And.left (Iff.mp on_iff s), And.right (Iff.mp on_iff s)⟩; exact Iff.mpr on_iff ⟨And.left (Iff.mp on_iff t), And.right (Iff.mp on_iff t)⟩; exact Iff.mpr on_iff ⟨Eq.trans (src_comp f g) (And.left (Iff.mp on_iff s)), Eq.trans (tgt_comp f g) (And.right (Iff.mp on_iff t))⟩; exact Iff.mpr on_iff ⟨Eq.trans (src_id (Arr.tgt f)) (And.right (Iff.mp on_iff t)), Eq.trans (tgt_id (Arr.tgt f)) (And.right (Iff.mp on_iff t))⟩; with_reducible rfl))

end Link

variable (F) in
theorem iso_arr_iff_full (d : F.Dom f.src) (e : F.Dom f.tgt) :
    (F.arr f).Iso ↔ f.Iso := by
  (focus (rewrite [← F.link_arr f.on_self, Link.iso_arr_iff_full]; rotate_left; exact Iff.mpr on_iff ⟨Eq.symm (src_link F d), Eq.symm (src_link F e)⟩; exact d; exact e; with_reducible rfl))
end

namespace Trans.IsIso

variable {η : F.Trans G} (i : η.IsIso)

def model (_i : η.IsIso) (X : C.Ob) : G.Link :=
  η.send (F.link X)

theorem rel_model (X : C.Ob) : η.Rel (F.link X) (i.model X) :=
  i.rel_send _

theorem src_model (d : F.Dom X) : (i.model X).src = X :=
  ((i.rel_model X).src.symm).trans (F.src_link d)
theorem tgt_model (d : F.Dom X) : (i.model X).tgt = F.ob X :=
  ((i.rel_model X).tgt.symm).trans (F.tgt_link d)

theorem model_arr (t : (Arr.On (f)  (X)  (Y))) (d : F.Dom X) (e : F.Dom Y) :
    (i.model X).arr (i.model Y) f = F.arr f := by
  (focus (rewrite [← (i.rel_model X).arr (i.rel_model Y), F.link_arr t]; rotate_left; exact d; exact e; exact Iff.mpr on_iff ⟨Eq.trans (And.left (Iff.mp on_iff t)) (Eq.symm (Map.src_link F d)), Eq.trans (And.right (Iff.mp on_iff t)) (Eq.symm (Map.src_link F e))⟩; with_reducible rfl))

theorem model_cut [F.PP] [G.PP] (r : η.Respects) (d : F.Dom X)
    (u : U ≤ X.full) : (i.model X).cut U = F.cut U := by
  (focus (rewrite [← (i.rel_model X).cut r, F.link_cut]; rotate_left; exact d; exact u; with_reducible rfl))

include i

theorem faithful [G.Faithful] : F.Faithful where
  inj {f g} _ _ _ _ := by
    (focus (rewrite [← (i.model f.src).arr_inj (i.model f.tgt), model_arr, model_arr]; rotate_left; (focus (rename_i auxH3 _ _ _; exact Iff.mpr on_iff ⟨Eq.symm (And.left (Iff.mp par_iff auxH3)), Eq.symm (And.right (Iff.mp par_iff auxH3))⟩)); (focus (rename_i auxH2 _ _; exact auxH2)); (focus (rename_i auxH1 _; exact auxH1)); exact Iff.mpr on_iff ⟨Eq.refl (src f), Eq.refl (tgt f)⟩; (focus (rename_i auxH2 _ _; exact auxH2)); (focus (rename_i auxH1 _; exact auxH1)); (focus (rename_i auxH3 auxH2 auxH1 _; exact Iff.mpr on_iff ⟨Eq.trans (And.left (Iff.mp par_iff auxH3)) (Eq.symm (Eq.trans (src_model i auxH2) (And.left (Iff.mp par_iff auxH3)))), Eq.trans (And.right (Iff.mp par_iff auxH3)) (Eq.symm (Eq.trans (src_model i auxH1) (And.right (Iff.mp par_iff auxH3))))⟩)); (focus (rename_i auxH3 auxH2 auxH1 _; exact Iff.mpr on_iff ⟨Eq.symm (Eq.trans (src_model i auxH2) (And.left (Iff.mp par_iff auxH3))), Eq.symm (Eq.trans (src_model i auxH1) (And.right (Iff.mp par_iff auxH3)))⟩))))
    assumption

theorem full [G.Full] : F.Full where
  surj X Y d e g t := by
    obtain ⟨f, s, h⟩ := (i.model X).arr_surj (i.model Y) (g := g) (by exact Iff.mpr on_iff ⟨Eq.trans (And.left (Iff.mp on_iff t)) (Eq.symm (tgt_model i d)), Eq.trans (And.right (Iff.mp on_iff t)) (Eq.symm (tgt_model i e))⟩)
    (focus (rewrite [model_arr] at h; rotate_left; exact Iff.mpr on_iff ⟨Eq.trans (And.left (Iff.mp on_iff s)) (src_model i d), Eq.trans (And.right (Iff.mp on_iff s)) (src_model i e)⟩; exact d; exact e))
    exact ⟨f, by exact Iff.mpr on_iff ⟨Eq.trans (And.left (Iff.mp on_iff s)) (src_model i d), Eq.trans (And.right (Iff.mp on_iff s)) (src_model i e)⟩, h⟩

theorem essSurj [G.EssSurj] (dom : ∀ X, G.Dom X → F.Dom X) : F.EssSurj where
  ess_surj Y := by
    obtain ⟨m, e⟩ := EssSurj.ess_surj (F := G) Y
    exact ⟨_, (i.rel_pull (dom _ m.dom)).tgt.trans e⟩

theorem exactOn [G.ExactOn] : F.ExactOn where
  short {f g} h d e k := by
    have := h.mid.symm
    have := (i.model f.src).shortExact_arr (i.model f.tgt) (i.model g.tgt)
      (by exact Iff.mpr on_iff ⟨Eq.symm (src_model i d), Eq.symm (src_model i e)⟩) (by exact Iff.mpr on_iff ⟨Eq.trans this (Eq.symm (src_model i e)), Eq.symm (src_model i k)⟩) h
    (focus (rewrite [model_arr, model_arr] at this; rotate_left; (focus (rename_i auxH0; exact Iff.mpr on_iff ⟨auxH0, Eq.refl (tgt g)⟩)); exact e; exact k; exact Iff.mpr on_iff ⟨Eq.refl (src f), Eq.refl (tgt f)⟩; exact d; exact e))
    exact this

theorem midExact [G.MidExact] : F.MidExact where
  mid {f g} h d e k := by
    have := h.mid.symm
    have := (i.model f.src).exact_arr (i.model f.tgt) (i.model g.tgt)
      (by exact Iff.mpr on_iff ⟨Eq.symm (src_model i d), Eq.symm (src_model i e)⟩) (by exact Iff.mpr on_iff ⟨Eq.trans this (Eq.symm (src_model i e)), Eq.symm (src_model i k)⟩) h
    (focus (rewrite [model_arr, model_arr] at this; rotate_left; (focus (rename_i auxH0; exact Iff.mpr on_iff ⟨auxH0, Eq.refl (tgt g)⟩)); exact e; exact k; exact Iff.mpr on_iff ⟨Eq.refl (src f), Eq.refl (tgt f)⟩; exact d; exact e))
    exact this

variable [F.PP] [G.PP]

theorem reflects [G.Reflects] (r : η.Respects) : F.Reflects where
  le_of {X} d {U V} u v h := by
    (focus (rewrite [← (i.model X).cut_le_cut, model_cut i r, model_cut i r]; rotate_left; exact d; exact v; exact d; exact u; exact le_trans u (Eq.mpr (congrArg (fun x => Ob.full X ≤ Ob.full x) (src_model i d)) (le_refl (Ob.full X)))))
    exact h

theorem cutSurj [G.CutSurj] (r : η.Respects) : F.CutSurj where
  cut_surj X d W w := by
    obtain ⟨U, u, h⟩ := (i.model X).cut_surj (W := W) (by exact le_trans w (Eq.mpr (congrArg (fun x => Ob.full (ob F X) ≤ Ob.full x) (tgt_model i d)) (le_refl (Ob.full (ob F X)))))
    (focus (rewrite [model_cut i r] at h; rotate_left; exact d; exact le_trans u (Eq.mpr (congrArg (fun x => Ob.full x ≤ Ob.full X) (src_model i d)) (le_refl (Ob.full X)))))
    exact ⟨U, by exact le_trans u (Eq.mpr (congrArg (fun x => Ob.full x ≤ Ob.full X) (src_model i d)) (le_refl (Ob.full X))), h⟩

theorem embeds [G.Embeds] (r : η.Respects) : F.Embeds :=
  { toReflects := i.reflects r, toCutSurj := i.cutSurj r }

theorem isEquiv [G.IsEquiv] (r : η.Respects) (dom : ∀ X, G.Dom X → F.Dom X) : F.IsEquiv :=
  { toEmbeds := i.embeds r, toEssSurj := i.essSurj dom }

theorem rect [C.Tensor] [D.Tensor] [C.Rectangle] [D.Rectangle]
    [F.Sym] [G.Sym] [G.Rect] (r : η.Respects) (m : η.Monoidal) : F.Rect where
  split_cut X Y d e U V u v := by
    have j : (η.app X * η.app Y).Iso := by
      have hx := iso_app i d
      have hy := iso_app i e
      exact ⟨Arr.mono_of_left_inv (g := (η.app X).inv * (η.app Y).inv) (by
        rw [← Arr.comp_mul_comp (by simp) (by simp), hx.inv_comp, hy.inv_comp, Arr.src_mul, Ob.id_mul]),
        Arr.epi_of_right_inv (g := (η.app X).inv * (η.app Y).inv) (by
        rw [← Arr.comp_mul_comp (by simp) (by simp), hx.comp_inv, hy.comp_inv, Arr.tgt_mul, Ob.id_mul])⟩
    (focus (rewrite [← j.mono.map_inj, ← map_comp, ← m.split, map_comp, r.map_cut,
      map_mul_cut, r.map_cut, r.map_cut, G.split_cut (η.dom d) (η.dom e)]; rotate_left; exact u; exact v; exact e; exact v; exact d; exact u; (focus (rename_i auxH8 _ _ _ _ _ _ _ _; exact Eq.mpr (congrArg (fun x => cut F U ≤ Ob.full x) (src_app η X)) (cut_le_full F d u))); (focus (rename_i auxH8 _ _ _ _ _ _ _ _; exact Eq.mpr (congrArg (fun x => cut F V ≤ Ob.full x) (src_app η Y)) (cut_le_full F e v))); (focus (rename_i auxH6 auxH5 _ _ auxH2 _ _; exact dom_mul F d e)); (focus (rename_i auxH6 _ auxH4 _ _ _ _; exact Cut.mul_le_full u v)); exact d; exact e; (focus (rename_i auxH8 _ auxH6 auxH5 auxH4 _ auxH2 _ _; exact le_trans (map_le_full (split F X Y) (cut F (U * V))) (Eq.mpr (Eq.trans (congrArg (fun x => Ob.full x ≤ Ob.full (src (app η X * app η Y))) (tgt_split F X Y)) (congrArg (fun x => Ob.full (ob F X * ob F Y) ≤ Ob.full x) (Eq.trans (src_mul (app η X) (app η Y)) (Eq.trans (congrArg (fun x => x * src (app η Y)) (src_app η X)) (congrArg (fun x => ob F X * x) (src_app η Y)))))) (le_refl (Ob.full (ob F X * ob F Y)))))); (focus (rename_i auxH8 _ _ auxH5 _ auxH3 _ _ _; exact Eq.mpr (congrArg (fun x => cut F U * cut F V ≤ Ob.full x) (Eq.trans (src_mul (app η X) (app η Y)) (Eq.trans (congrArg (fun x => x * src (app η Y)) (src_app η X)) (congrArg (fun x => ob F X * x) (src_app η Y))))) (Cut.mul_le_full (cut_le_full F d u) (cut_le_full F e v)))); with_reducible rfl))

end Trans.IsIso

section
variable (F : C.Map D) (K : D.Map E) (w : ∀ X, F.Dom X → K.Dom (F.ob X))
include w

theorem faithful_of_comp (h : (K.comp F).Faithful) : F.Faithful where
  inj p d e r :=
    h.inj p ⟨d, w _ d⟩ ⟨e, w _ e⟩ (congrArg K.arr r)

theorem full_of_comp [K.Faithful] (h : (K.comp F).Full) : F.Full where
  surj X Y d e g t := by
    have := w _ d
    have := w _ e
    obtain ⟨f, s, r⟩ := h.surj X Y (by (focus (rename_i auxH0; exact Iff.mpr (comp_dom K F X) ⟨d, auxH0⟩))) (by exact Iff.mpr (comp_dom K F Y) ⟨e, this⟩) (K.arr g) (by exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_arr K g) (congrArg (fun x => K.5 x) (And.left (Iff.mp on_iff t)))) (Eq.symm (comp_ob K F X)), Eq.trans (Eq.trans (tgt_arr K g) (congrArg (fun x => K.5 x) (And.right (Iff.mp on_iff t)))) (Eq.symm (comp_ob K F Y))⟩)
    exact ⟨f, s, (K.arr_inj (by exact Iff.mpr par_iff ⟨Eq.trans (Eq.trans (src_arr F f) (congrArg (fun x => F.5 x) (And.left (Iff.mp on_iff s)))) (Eq.symm (And.left (Iff.mp on_iff t))), Eq.trans (Eq.trans (tgt_arr F f) (congrArg (fun x => F.5 x) (And.right (Iff.mp on_iff s)))) (Eq.symm (And.right (Iff.mp on_iff t)))⟩) (by (focus (rename_i auxH0; exact Eq.mpr (congrArg (fun x => K.1 x) (Eq.trans (src_arr F f) (congrArg (fun x => F.5 x) (And.left (Iff.mp on_iff s))))) auxH0))) (by exact Eq.mpr (congrArg (fun x => K.1 x) (Eq.trans (tgt_arr F f) (congrArg (fun x => F.5 x) (And.right (Iff.mp on_iff s))))) this)).mp r⟩

omit w in
theorem essSurj_of_comp [K.Total] [K.Full] [K.Faithful]
    (h : (K.comp F).EssSurj) : F.EssSurj where
  ess_surj Y := by
    obtain ⟨l, e⟩ := h.ess_surj (K.ob Y)
    obtain ⟨f, t, r⟩ := K.arr_surj (K.dom_all (F.ob l.src)) (K.dom_all Y)
      (g := l.iso) (by exact Iff.mpr on_iff ⟨Eq.trans (Link.src_iso l) (comp_ob K F (Link.src l)), Eq.trans (Link.tgt_iso l) e⟩)
    have i : f.Iso := by (focus (rewrite [← K.iso_arr_iff_full, r]; rotate_left; (focus (rename_i auxH2 _ _; exact dom_all K (src f))); (focus (rename_i auxH2 _ _; exact dom_all K (tgt f))))); exact l.isIso
    exact ⟨⟨l.src, Y, l.dom.1, f, t, i⟩, rfl⟩

variable [K.PP]

theorem exactOn_of_comp [K.Reflects] (h : (K.comp F).ExactOn) : F.ExactOn where
  short s d e k := by
    have := s.mid.symm
    have := w _ d
    have := w _ e
    have := w _ k
    (focus (rewrite [← K.shortExact_arr_iff]; rotate_left; (focus (rename_i auxH4 auxH3 auxH2 _ _; exact Eq.trans (tgt_arr F auxH4) (Eq.symm (Eq.trans (src_arr F auxH3) (congrArg (fun x => F.5 x) auxH2))))); (focus (rename_i auxH4 _ _ auxH1 _; exact Eq.mpr (congrArg (fun x => K.1 x) (src_arr F auxH4)) auxH1)); (focus (rename_i auxH4 _ _ _ auxH0; exact Eq.mpr (congrArg (fun x => K.1 x) (tgt_arr F auxH4)) auxH0)); (focus (rename_i auxH3 _ _ _; exact Eq.mpr (congrArg (fun x => K.1 x) (tgt_arr F auxH3)) this))))
    exact h.short s (by (focus (rename_i auxH4 _ _ auxH1 _; exact Iff.mpr (comp_dom K F (src auxH4)) ⟨d, auxH1⟩))) (by (focus (rename_i auxH4 _ _ _ auxH0; exact Iff.mpr (comp_dom K F (tgt auxH4)) ⟨e, auxH0⟩))) (by (focus (rename_i auxH3 _ _ _; exact Iff.mpr (comp_dom K F (tgt auxH3)) ⟨k, this⟩)))

theorem midExact_of_comp [K.Reflects] (h : (K.comp F).MidExact) : F.MidExact where
  mid s d e k := by
    have := s.mid.symm
    have := w _ d
    have := w _ e
    have := w _ k
    (focus (rewrite [← K.exact_arr_iff]; rotate_left; (focus (rename_i auxH4 auxH3 auxH2 _ _; exact Eq.trans (tgt_arr F auxH4) (Eq.symm (Eq.trans (src_arr F auxH3) (congrArg (fun x => F.5 x) auxH2))))); (focus (rename_i auxH4 _ _ auxH1 _; exact Eq.mpr (congrArg (fun x => K.1 x) (src_arr F auxH4)) auxH1)); (focus (rename_i auxH4 _ _ _ auxH0; exact Eq.mpr (congrArg (fun x => K.1 x) (tgt_arr F auxH4)) auxH0)); (focus (rename_i auxH3 _ _ _; exact Eq.mpr (congrArg (fun x => K.1 x) (tgt_arr F auxH3)) this))))
    exact h.mid s (by (focus (rename_i auxH4 _ _ auxH1 _; exact Iff.mpr (comp_dom K F (src auxH4)) ⟨d, auxH1⟩))) (by (focus (rename_i auxH4 _ _ _ auxH0; exact Iff.mpr (comp_dom K F (tgt auxH4)) ⟨e, auxH0⟩))) (by (focus (rename_i auxH3 _ _ _; exact Iff.mpr (comp_dom K F (tgt auxH3)) ⟨k, this⟩)))

variable [F.PP]

theorem reflects_of_comp (h : (K.comp F).Reflects) : F.Reflects where
  le_of d _ _ u v e := h.le_of ⟨d, w _ d⟩ u v (K.cut_mono e)

theorem cutSurj_of_comp [K.Reflects] (h : (K.comp F).CutSurj) : F.CutSurj where
  cut_surj X d V v := by
    have := w _ d
    obtain ⟨U, u, r⟩ := h.cut_surj X (by exact Iff.mpr (comp_dom K F X) ⟨d, this⟩) (K.cut V) (by (focus (rename_i auxH2 _ _; exact Eq.mpr (congrArg (fun x => cut K V ≤ full x) (comp_ob K F X)) (cut_le_full K this v))))
    exact ⟨U, u, (K.cut_inj this (by (focus (rename_i auxH1 _; exact cut_le_full F d u))) v).mp r⟩

theorem embeds_of_comp [K.Reflects] (h : (K.comp F).Embeds) : F.Embeds where
  toReflects := F.reflects_of_comp K w h.toReflects
  toCutSurj := F.cutSurj_of_comp K w h.toCutSurj

variable [C.Tensor] [D.Tensor] [E.Tensor]
  [C.Rectangle] [D.Rectangle] [E.Rectangle] [F.Sym] [K.Sym]

theorem rect_of_comp [K.Rect] [K.Reflects] (h : (K.comp F).Rect) : F.Rect where
  split_cut X Y d e U V u v := by
    have := w _ d
    have := w _ e
    have := w _ (F.dom_mul d e)
    have i : (K.split (F.ob X) (F.ob Y)).Iso := by (focus (rename_i auxH10 auxH9 _ _ _ _ auxH4 _ _ auxH1 auxH0; exact iso_split K auxH1 auxH0))
    (focus (rewrite [← K.cut_inj (K.dom_mul (w _ d) (w _ e)), ← i.mono.map_inj, K.split_cut,
      cut_map, ← map_comp, ← K.comp_split]; rotate_left; (focus (rename_i auxH11 auxH10 _ _ _ _ auxH5 _ _ _ _ _; exact Eq.mpr (congrArg (fun x => K.1 x) (src_split F X Y)) this)); (focus (rename_i auxH11 auxH10 auxH9 _ _ _ auxH5 auxH4 _ _ auxH1 auxH0; exact Eq.mpr (congrArg (fun x => K.1 x) (tgt_split F X Y)) (dom_mul K auxH1 auxH0))); (focus (rename_i auxH12 auxH11 auxH10 _ auxH8 _ _ auxH5 _ _ _ _ _; exact Eq.mpr (congrArg (fun x => cut F (U * V) ≤ full x) (src_split F X Y)) (cut_le_full F (dom_mul F d e) (Cut.mul_le_full u v)))); (focus (rename_i auxH1 _; exact auxH1)); (focus (rename_i auxH0; exact auxH0)); (focus (rename_i auxH12 _ _ _ _ _ _ _ _ _ _ _ _; exact cut_le_full F d u)); (focus (rename_i auxH12 _ _ _ _ _ _ _ _ _ _ _ _; exact cut_le_full F e v)); (focus (rename_i auxH13 auxH12 auxH11 auxH10 auxH9 auxH8 _ _ auxH5 auxH4 _ _ auxH1 auxH0; exact Eq.mpr (congrArg (fun x => cut K (map (split F X Y) (cut F (U * V))) ≤ full x) (src_split K (ob F X) (ob F Y))) (cut_le_full K (dom_mul K auxH1 auxH0) (le_trans (map_le_full (split F X Y) (cut F (U * V))) (Eq.mpr (congrArg (fun x => full x ≤ full (ob F X * ob F Y)) (tgt_split F X Y)) (le_refl (full (ob F X * ob F Y)))))))); (focus (rename_i auxH13 auxH12 _ auxH10 auxH9 _ auxH7 _ _ auxH4 _ _ auxH1 auxH0; exact Eq.mpr (congrArg (fun x => cut K (cut F U * cut F V) ≤ full x) (src_split K (ob F X) (ob F Y))) (cut_le_full K (dom_mul K auxH1 auxH0) (Cut.mul_le_full (cut_le_full F d u) (cut_le_full F e v))))); (focus (rename_i auxH12 auxH11 auxH10 _ auxH8 _ _ auxH5 _ _ _ _ _; exact le_trans (map_le_full (split F X Y) (cut F (U * V))) (Eq.mpr (congrArg (fun x => full x ≤ full (ob F X * ob F Y)) (tgt_split F X Y)) (le_refl (full (ob F X * ob F Y)))))); (focus (rename_i auxH12 _ auxH10 _ _ auxH7 _ _ _ _ _ _ _; exact Cut.mul_le_full (cut_le_full F d u) (cut_le_full F e v)))))
    exact h.split_cut X Y (by (focus (rename_i auxH1 _; exact Iff.mpr (comp_dom K F X) ⟨d, auxH1⟩))) (by (focus (rename_i auxH0; exact Iff.mpr (comp_dom K F Y) ⟨e, auxH0⟩))) _ _ u v

end

end Conjectures.Bsd.SeedC03.Sheet.Map
end
end FromCatMapsTransfer

/- Cat.Maps.Lift -/
noncomputable section FromCatMapsLift
/- Adapted from the verified ClosureRadcomStrongBuildTheory.Step8 proofs. -/
open Conjectures.Bsd.SeedC03.Sheet
section
namespace Conjectures.Bsd.SeedC03.Sheet.Map

open Ob Arr
variable {C D E : Sheet}

structure LiftData (F : C.Map E) (J : D.Map E) where
  l : C.Ob → J.Link
  tgt {X} : F.Dom X → (l X).tgt = F.ob X

namespace LiftData

variable {F : C.Map E} {J : D.Map E} (s : F.LiftData J)
variable {X Y : C.Ob} {f : C.Arr} {U : C.Cut}

def ofExists (h : ∀ X, F.Dom X → ∃ l : J.Link, l.tgt = F.ob X) :
    F.LiftData J where
  l X := J.liftLink (F.ob X)
  tgt d := J.tgt_liftLink_of_exists (h _ d)


def arr (f : C.Arr) : D.Arr :=
  (s.l f.src).liftArr (s.l f.tgt) (F.arr f)

theorem src_arr (f : C.Arr) : (s.arr f).src = (s.l f.src).src := by unfold arr; exact Link.src_liftArr (l s (src f)) (l s (Arr.tgt f)) (Map.arr F f)
theorem tgt_arr (f : C.Arr) : (s.arr f).tgt = (s.l f.tgt).src := by unfold arr; exact Link.tgt_liftArr (l s (src f)) (l s (Arr.tgt f)) (Map.arr F f)

private theorem l_arr_aux [J.Full] (t : (Arr.On (f)  (X)  (Y))) (d : F.Dom X) (e : F.Dom Y) :
    (s.l X).arr (s.l Y) (s.arr f) = F.arr f := by
  (focus (rewrite [arr, t.src, t.tgt, Link.arr_liftArr]; rotate_left; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (Map.src_arr F f) (congrArg (fun x => F.5 x) (And.left (Iff.mp on_iff t)))) (Eq.symm (tgt s d)), Eq.trans (Eq.trans (Map.tgt_arr F f) (congrArg (fun x => F.5 x) (And.right (Iff.mp on_iff t)))) (Eq.symm (tgt s e))⟩; with_reducible rfl))

variable [J.Full] [J.Faithful]

section
omit [J.Full] [J.Faithful]

private def ob (X) := (s.l X).src

private theorem src_l_aux (X) : (s.l X).src = s.ob X := rfl

def lift : C.Map D where
  Dom := F.Dom
  dom_zero := F.dom_zero
  dom_plus := F.dom_plus
  dom_iso := F.dom_iso
  ob X := (s.l X).src
  arr := s.arr
  src_arr := s.src_arr
  tgt_arr := s.tgt_arr
  arr_id' X _ := by
    (focus (rewrite [← (s.l X).arr_inj (s.l X), l_arr_aux, Link.arr_id, F.arr_id, tgt]; rotate_left; (focus (rename_i auxH0; exact auxH0)); (focus (rename_i auxH0; exact auxH0)); exact Iff.mpr on_iff ⟨src_id X, tgt_id X⟩; (focus (rename_i auxH0; exact auxH0)); (focus (rename_i auxH0; exact auxH0)); exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_arr s (Ob.id X)) (Eq.trans (src_l_aux s (src (Ob.id X))) (congrArg (fun x => ob s x) (src_id X)))) (Eq.symm (src_l_aux s X)), Eq.trans (Eq.trans (tgt_arr s (Ob.id X)) (Eq.trans (src_l_aux s (Arr.tgt (Ob.id X))) (congrArg (fun x => ob s x) (tgt_id X)))) (Eq.symm (src_l_aux s X))⟩; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_id (Link.src (l s X))) (src_l_aux s X)) (Eq.symm (src_l_aux s X)), Eq.trans (Eq.trans (tgt_id (Link.src (l s X))) (src_l_aux s X)) (Eq.symm (src_l_aux s X))⟩; with_reducible rfl))
  arr_add' f _ _ _ _ := by
    (focus (rewrite [← (s.l f.src).arr_inj (s.l f.tgt), Link.arr_add,
      l_arr_aux, l_arr_aux, l_arr_aux, F.arr_add]; rotate_left; (focus (rename_i auxH3 auxH2 _ _; exact Iff.mpr par_iff ⟨And.left (Iff.mp par_iff auxH2), And.right (Iff.mp par_iff auxH2)⟩)); (focus (rename_i auxH1 _; exact auxH1)); (focus (rename_i auxH0; exact auxH0)); (focus (rename_i auxH3 auxH2 _ _; exact Iff.mpr on_iff ⟨Eq.symm (And.left (Iff.mp par_iff auxH2)), Eq.symm (And.right (Iff.mp par_iff auxH2))⟩)); (focus (rename_i auxH1 _; exact auxH1)); (focus (rename_i auxH0; exact auxH0)); exact Iff.mpr on_iff ⟨Eq.refl (src f), Eq.refl (Arr.tgt f)⟩; (focus (rename_i auxH1 _; exact auxH1)); (focus (rename_i auxH0; exact auxH0)); (focus (rename_i auxH3 _ _ _; exact Iff.mpr on_iff ⟨Eq.refl (src (f + auxH3)), Eq.refl (Arr.tgt (f + auxH3))⟩)); (focus (rename_i auxH1 _; exact auxH1)); (focus (rename_i auxH0; exact auxH0)); (focus (rename_i auxH3 auxH2 _ _; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_arr s f) (Eq.trans (src_l_aux s (src f)) (congrArg (fun x => ob s x) (And.left (Iff.mp par_iff auxH2))))) (Eq.symm (Eq.trans (src_l_aux s (src f)) (congrArg (fun x => ob s x) (And.left (Iff.mp par_iff auxH2))))), Eq.trans (Eq.trans (tgt_arr s f) (Eq.trans (src_l_aux s (Arr.tgt f)) (congrArg (fun x => ob s x) (And.right (Iff.mp par_iff auxH2))))) (Eq.symm (Eq.trans (src_l_aux s (Arr.tgt f)) (congrArg (fun x => ob s x) (And.right (Iff.mp par_iff auxH2)))))⟩)); (focus (rename_i auxH3 auxH2 _ _; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_arr s auxH3) (src_l_aux s (src auxH3))) (Eq.symm (Eq.trans (src_l_aux s (src f)) (congrArg (fun x => ob s x) (And.left (Iff.mp par_iff auxH2))))), Eq.trans (Eq.trans (tgt_arr s auxH3) (src_l_aux s (Arr.tgt auxH3))) (Eq.symm (Eq.trans (src_l_aux s (Arr.tgt f)) (congrArg (fun x => ob s x) (And.right (Iff.mp par_iff auxH2)))))⟩)); (focus (rename_i auxH3 auxH2 _ _; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_arr s (f + auxH3)) (Eq.trans (src_l_aux s (src (f + auxH3))) (congrArg (fun x => ob s x) (Eq.trans (src_add f auxH3) (And.left (Iff.mp par_iff auxH2)))))) (Eq.symm (Eq.trans (src_l_aux s (src f)) (congrArg (fun x => ob s x) (And.left (Iff.mp par_iff auxH2))))), Eq.trans (Eq.trans (tgt_arr s (f + auxH3)) (Eq.trans (src_l_aux s (Arr.tgt (f + auxH3))) (congrArg (fun x => ob s x) (Eq.trans (tgt_add f auxH3) (And.right (Iff.mp par_iff auxH2)))))) (Eq.symm (Eq.trans (src_l_aux s (Arr.tgt f)) (congrArg (fun x => ob s x) (And.right (Iff.mp par_iff auxH2)))))⟩)); (focus (rename_i auxH3 auxH2 _ _; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_add (arr s f) (arr s auxH3)) (Eq.trans (src_arr s f) (Eq.trans (src_l_aux s (src f)) (congrArg (fun x => ob s x) (And.left (Iff.mp par_iff auxH2)))))) (Eq.symm (Eq.trans (src_l_aux s (src f)) (congrArg (fun x => ob s x) (And.left (Iff.mp par_iff auxH2))))), Eq.trans (Eq.trans (tgt_add (arr s f) (arr s auxH3)) (Eq.trans (tgt_arr s f) (Eq.trans (src_l_aux s (Arr.tgt f)) (congrArg (fun x => ob s x) (And.right (Iff.mp par_iff auxH2)))))) (Eq.symm (Eq.trans (src_l_aux s (Arr.tgt f)) (congrArg (fun x => ob s x) (And.right (Iff.mp par_iff auxH2)))))⟩)); with_reducible rfl))
  arr_comp' g f _ _ _ _ := by
    (focus (rewrite [← (s.l f.src).arr_inj (s.l g.tgt), Link.arr_comp _ (s.l f.tgt),
      l_arr_aux, l_arr_aux, l_arr_aux, F.arr_comp]; rotate_left; (focus (rename_i auxH3 _ _ _; exact auxH3)); (focus (rename_i auxH2 _ _; exact auxH2)); (focus (rename_i auxH1 _; exact auxH1)); (focus (rename_i auxH0; exact auxH0)); exact Iff.mpr on_iff ⟨Eq.refl (src f), Eq.refl (Arr.tgt f)⟩; (focus (rename_i auxH2 _ _; exact auxH2)); (focus (rename_i auxH1 _; exact auxH1)); (focus (rename_i auxH3 _ _ _; exact Iff.mpr on_iff ⟨Eq.symm auxH3, Eq.refl (Arr.tgt g)⟩)); (focus (rename_i auxH1 _; exact auxH1)); (focus (rename_i auxH0; exact auxH0)); exact Iff.mpr on_iff ⟨src_comp g f, tgt_comp g f⟩; (focus (rename_i auxH2 _ _; exact auxH2)); (focus (rename_i auxH0; exact auxH0)); (focus (rename_i auxH3 _ _ _; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_arr s f) (src_l_aux s (src f))) (Eq.symm (src_l_aux s (src f))), Eq.trans (Eq.trans (tgt_arr s f) (Eq.trans (src_l_aux s (Arr.tgt f)) (congrArg (fun x => ob s x) auxH3))) (Eq.symm (Eq.trans (src_l_aux s (Arr.tgt f)) (congrArg (fun x => ob s x) auxH3)))⟩)); (focus (rename_i auxH3 _ _ _; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_arr s g) (src_l_aux s (src g))) (Eq.symm (Eq.trans (src_l_aux s (Arr.tgt f)) (congrArg (fun x => ob s x) auxH3))), Eq.trans (Eq.trans (tgt_arr s g) (src_l_aux s (Arr.tgt g))) (Eq.symm (src_l_aux s (Arr.tgt g)))⟩)); exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_arr s (Arr.comp g f)) (Eq.trans (src_l_aux s (src (Arr.comp g f))) (congrArg (fun x => ob s x) (src_comp g f)))) (Eq.symm (src_l_aux s (src f))), Eq.trans (Eq.trans (tgt_arr s (Arr.comp g f)) (Eq.trans (src_l_aux s (Arr.tgt (Arr.comp g f))) (congrArg (fun x => ob s x) (tgt_comp g f)))) (Eq.symm (src_l_aux s (Arr.tgt g)))⟩; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_comp (arr s g) (arr s f)) (Eq.trans (src_arr s f) (src_l_aux s (src f)))) (Eq.symm (src_l_aux s (src f))), Eq.trans (Eq.trans (tgt_comp (arr s g) (arr s f)) (Eq.trans (tgt_arr s g) (src_l_aux s (Arr.tgt g)))) (Eq.symm (src_l_aux s (Arr.tgt g)))⟩; with_reducible rfl))

end

@[simp] theorem dom_lift (X) : s.lift.Dom X ↔ F.Dom X := Iff.rfl
theorem src_l (X) : (s.l X).src = s.lift.ob X := rfl
theorem dom_lift_ob (X) : J.Dom (s.lift.ob X) := (s.l X).dom

theorem dom_comp (X) : (J.comp s.lift).Dom X ↔ F.Dom X :=
  ⟨fun d => d.1, fun d => ⟨d, by (focus (rename_i auxH1 auxH0; exact dom_lift_ob s X))⟩⟩

theorem l_arr (t : (Arr.On (f)  (X)  (Y))) (d : F.Dom X) (e : F.Dom Y) :
    (s.l X).arr (s.l Y) (s.lift.arr f) = F.arr f := s.l_arr_aux t d e

def compare : (J.comp s.lift).Trans F :=
  Trans.ofApp (fun _ d => d.1) (fun X => (s.l X).iso) (by intros; (focus (rename_i auxH3 auxH2 auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (Link.src_iso (l s auxH1)) (congrArg (fun x => J.5 x) (src_l s auxH1))) (Eq.symm (comp_ob J (lift s) auxH1)), Eq.trans (Link.tgt_iso (l s auxH1)) (tgt s (Iff.mp (dom_lift s auxH1) (And.left (Iff.mp (comp_dom J (lift s) auxH1) auxH0))))⟩)))
    (fun f d e => by (focus (rewrite [← s.l_arr f.on_self d.1 e.1, Link.arr_iso, comp_arr]; rotate_left; (focus (rename_i auxH1 auxH0; exact Eq.trans (Map.src_arr (lift s) f) (Eq.symm (src_l s (src f))))); with_reducible rfl)))

theorem compare_app (d : F.Dom X) : s.compare.app X = (s.l X).iso := by
  unfold compare; apply Trans.ofApp_app; (focus (rename_i auxH1 auxH0; exact Iff.mpr (comp_dom J (lift s) X) ⟨Iff.mpr (dom_lift s X) d, dom_lift_ob s X⟩))
theorem isIso_compare : s.compare.IsIso := by
  intro X d
  (focus (rewrite [compare_app]; rotate_left; (focus (rename_i auxH1 auxH0; exact Iff.mp (dom_lift s X) (And.left (Iff.mp (comp_dom J (lift s) X) d))))))
  exact Link.isIso (l s X)

instance [F.Total] : s.lift.Total := ⟨fun _ => by (focus (rename_i auxH3 auxH2 auxH1 auxH0; exact Iff.mpr (dom_lift s auxH0) (dom_all F auxH0)))⟩

instance [F.ClosedSub] : s.lift.ClosedSub := ⟨fun m d => F.dom_mono m d⟩
instance [F.ClosedQuot] : s.lift.ClosedQuot := ⟨fun m d => F.dom_epi m d⟩

instance [F.Faithful] : s.lift.Faithful :=
  faithful_of_comp _ J (by intros; (focus (rename_i auxH4 auxH3 _ auxH1 _; exact dom_lift_ob s auxH1))) s.isIso_compare.faithful

instance [F.Full] : s.lift.Full :=
  full_of_comp _ J (by intros; (focus (rename_i auxH4 auxH3 _ auxH1 _; exact dom_lift_ob s auxH1))) s.isIso_compare.full

instance [J.Total] [F.EssSurj] : s.lift.EssSurj :=
  essSurj_of_comp _ J (s.isIso_compare.essSurj (by intros; (focus (rename_i auxH5 auxH4 _ _ auxH1 auxH0; exact Iff.mpr (comp_dom J (lift s) auxH1) ⟨Iff.mpr (dom_lift s auxH1) auxH0, dom_lift_ob s auxH1⟩))))

section
variable [J.PP]

instance [J.Reflects] [F.ExactOn] : s.lift.ExactOn :=
  exactOn_of_comp _ J (by intros; (focus (rename_i auxH6 auxH5 _ _ _ auxH1 _; exact dom_lift_ob s auxH1))) s.isIso_compare.exactOn

instance [J.Reflects] [F.MidExact] : s.lift.MidExact :=
  midExact_of_comp _ J (by intros; (focus (rename_i auxH6 auxH5 _ _ _ auxH1 _; exact dom_lift_ob s auxH1))) s.isIso_compare.midExact

variable [J.Embeds] [F.PP]

def ppData : s.lift.PPData where
  cut X U := (s.l X).liftCut (F.cut U)
  bot {X} _ := by
    (focus (rewrite [← (s.l X).cut_inj, Link.cut_liftCut, cut_bot, Link.cut_bot]; rotate_left; (focus (rename_i auxH5 auxH4 _ _ auxH1 auxH0; exact Eq.mpr (congrArg (fun x => cut F ⊥ ≤ full x) (tgt s (Iff.mp (dom_lift s X) auxH0))) (cut_le_full F (Iff.mp (dom_lift s X) auxH0) (bot_le)))); (focus (rename_i auxH3 _ auxH1 _; exact Link.liftCut_le_full (l s X) (cut F ⊥))); exact bot_le; with_reducible rfl))
  full {X} _ := by
    (focus (rewrite [← (s.l X).cut_inj, Link.cut_liftCut, cut_full, Link.cut_full_of, tgt]; rotate_left; (focus (rename_i auxH5 auxH4 _ _ _ auxH0; exact Iff.mp (dom_lift s X) auxH0)); (focus (rename_i auxH5 auxH4 _ _ _ _; exact Eq.symm (src_l s X))); (focus (rename_i auxH5 auxH4 _ _ _ auxH0; exact Iff.mp (dom_lift s X) auxH0)); (focus (rename_i auxH5 auxH4 _ _ auxH1 auxH0; exact Eq.mpr (congrArg (fun x => cut F (full X) ≤ full x) (tgt s (Iff.mp (dom_lift s X) auxH0))) (cut_le_full F (Iff.mp (dom_lift s X) auxH0) (le_refl (full X))))); (focus (rename_i auxH3 _ auxH1 _; exact Link.liftCut_le_full (l s X) (cut F (full X)))); (focus (rename_i auxH5 auxH4 _ _ _ _; exact Eq.mpr (congrArg (fun x => full (Map.ob (lift s) X) ≤ full x) (src_l s X)) (le_refl (full (Map.ob (lift s) X))))); with_reducible rfl))
  sup {X _ _} _ _ _ := by
    (focus (rewrite [← (s.l X).cut_inj, Link.cut_liftCut, Link.cut_sup, Link.cut_liftCut,
      Link.cut_liftCut, cut_sup]; rotate_left; (focus (rename_i auxH9 auxH8 _ _ auxH5 _ auxH3 auxH2 _ auxH0; exact Eq.mpr (congrArg (fun x => cut F auxH3 ≤ full x) (tgt s (Iff.mp (dom_lift s X) auxH2))) (cut_le_full F (Iff.mp (dom_lift s X) auxH2) auxH0))); (focus (rename_i auxH9 auxH8 _ _ auxH5 auxH4 _ auxH2 auxH1 _; exact Eq.mpr (congrArg (fun x => cut F auxH4 ≤ full x) (tgt s (Iff.mp (dom_lift s X) auxH2))) (cut_le_full F (Iff.mp (dom_lift s X) auxH2) auxH1))); (focus (rename_i auxH9 auxH8 _ _ auxH5 auxH4 auxH3 auxH2 auxH1 auxH0; exact Eq.mpr (congrArg (fun x => cut F (auxH4 ⊔ auxH3) ≤ full x) (tgt s (Iff.mp (dom_lift s X) auxH2))) (cut_le_full F (Iff.mp (dom_lift s X) auxH2) (sup_le auxH1 auxH0)))); (focus (rename_i auxH7 _ auxH5 auxH4 auxH3 _ _ _; exact Link.liftCut_le_full (l s X) (cut F (auxH4 ⊔ auxH3)))); (focus (rename_i auxH7 _ auxH5 auxH4 auxH3 _ _ _; exact sup_le (Link.liftCut_le_full (l s X) (cut F auxH4)) (Link.liftCut_le_full (l s X) (cut F auxH3)))); with_reducible rfl))
  inf {X _ _} _ _ _ := by
    (focus (rewrite [← (s.l X).cut_inj, Link.cut_liftCut, Link.cut_inf, Link.cut_liftCut,
      Link.cut_liftCut, F.cut_inf (X := X)]; rotate_left; (focus (rename_i auxH9 auxH8 _ _ _ _ _ auxH2 _ _; exact Iff.mp (dom_lift s X) auxH2)); (focus (rename_i auxH1 _; exact auxH1)); (focus (rename_i auxH0; exact auxH0)); (focus (rename_i auxH9 auxH8 _ _ auxH5 _ auxH3 auxH2 _ auxH0; exact Eq.mpr (congrArg (fun x => cut F auxH3 ≤ full x) (tgt s (Iff.mp (dom_lift s X) auxH2))) (cut_le_full F (Iff.mp (dom_lift s X) auxH2) auxH0))); (focus (rename_i auxH9 auxH8 _ _ auxH5 auxH4 _ auxH2 auxH1 _; exact Eq.mpr (congrArg (fun x => cut F auxH4 ≤ full x) (tgt s (Iff.mp (dom_lift s X) auxH2))) (cut_le_full F (Iff.mp (dom_lift s X) auxH2) auxH1))); (focus (rename_i auxH9 auxH8 _ _ auxH5 auxH4 auxH3 auxH2 auxH1 _; exact Eq.mpr (congrArg (fun x => cut F (auxH4 ⊓ auxH3) ≤ full x) (tgt s (Iff.mp (dom_lift s X) auxH2))) (cut_le_full F (Iff.mp (dom_lift s X) auxH2) (le_trans inf_le_left auxH1)))); (focus (rename_i auxH7 _ auxH5 auxH4 auxH3 _ _ _; exact Link.liftCut_le_full (l s X) (cut F (auxH4 ⊓ auxH3)))); (focus (rename_i auxH7 _ auxH5 auxH4 auxH3 _ _ _; exact le_trans inf_le_left (Link.liftCut_le_full (l s X) (cut F auxH4)))); with_reducible rfl))
  map {f _} _ _ _ := by
    (focus (rewrite [← (s.l f.tgt).cut_inj, Link.cut_liftCut, Link.cut_map (s.l f.src),
      Link.cut_liftCut, l_arr, cut_map]; rotate_left; (focus (rename_i auxH8 auxH7 _ _ _ _ auxH2 _ _; exact Iff.mp (dom_lift s (src f)) auxH2)); (focus (rename_i auxH8 auxH7 _ _ _ _ _ auxH1 _; exact Iff.mp (dom_lift s (Arr.tgt f)) auxH1)); (focus (rename_i auxH0; exact auxH0)); exact Iff.mpr on_iff ⟨Eq.refl (src f), Eq.refl (Arr.tgt f)⟩; (focus (rename_i auxH8 auxH7 _ _ _ _ auxH2 _ _; exact Iff.mp (dom_lift s (src f)) auxH2)); (focus (rename_i auxH8 auxH7 _ _ _ _ _ auxH1 _; exact Iff.mp (dom_lift s (Arr.tgt f)) auxH1)); (focus (rename_i auxH8 auxH7 _ _ auxH4 auxH3 auxH2 _ auxH0; exact Eq.mpr (congrArg (fun x => cut F auxH3 ≤ full x) (tgt s (Iff.mp (dom_lift s (src f)) auxH2))) (cut_le_full F (Iff.mp (dom_lift s (src f)) auxH2) auxH0))); (focus (rename_i auxH8 auxH7 _ _ _ _ _ _ _; exact Iff.mpr on_iff ⟨Eq.trans (Map.src_arr (lift s) f) (Eq.symm (src_l s (src f))), Eq.trans (Map.tgt_arr (lift s) f) (Eq.symm (src_l s (Arr.tgt f)))⟩)); (focus (rename_i auxH8 auxH7 _ _ auxH4 auxH3 _ auxH1 _; exact Eq.mpr (congrArg (fun x => cut F (map f auxH3) ≤ full x) (tgt s (Iff.mp (dom_lift s (Arr.tgt f)) auxH1))) (cut_le_full F (Iff.mp (dom_lift s (Arr.tgt f)) auxH1) (map_le_full f auxH3)))); (focus (rename_i auxH6 _ auxH4 auxH3 _ _ _; exact Link.liftCut_le_full (l s (Arr.tgt f)) (cut F (map f auxH3)))); (focus (rename_i auxH8 auxH7 auxH6 _ auxH4 auxH3 _ _ _; exact le_trans (map_le_full (Map.arr (lift s) f) (Link.liftCut (l s (src f)) (cut F auxH3))) (Eq.mpr (Eq.trans (congrArg (fun x => full x ≤ full (Link.src (l s (Arr.tgt f)))) (Map.tgt_arr (lift s) f)) (congrArg (fun x => full (Map.ob (lift s) (Arr.tgt f)) ≤ full x) (src_l s (Arr.tgt f)))) (le_refl (full (Map.ob (lift s) (Arr.tgt f))))))); with_reducible rfl))
  comap {f _} _ _ _ := by
    (focus (rewrite [← (s.l f.src).cut_inj, Link.cut_liftCut, Link.cut_comap _ (s.l f.tgt),
      Link.cut_liftCut, l_arr, cut_comap]; rotate_left; (focus (rename_i auxH8 auxH7 _ _ _ _ auxH2 _ _; exact Iff.mp (dom_lift s (src f)) auxH2)); (focus (rename_i auxH8 auxH7 _ _ _ _ _ auxH1 _; exact Iff.mp (dom_lift s (Arr.tgt f)) auxH1)); (focus (rename_i auxH0; exact auxH0)); exact Iff.mpr on_iff ⟨Eq.refl (src f), Eq.refl (Arr.tgt f)⟩; (focus (rename_i auxH8 auxH7 _ _ _ _ auxH2 _ _; exact Iff.mp (dom_lift s (src f)) auxH2)); (focus (rename_i auxH8 auxH7 _ _ _ _ _ auxH1 _; exact Iff.mp (dom_lift s (Arr.tgt f)) auxH1)); (focus (rename_i auxH8 auxH7 _ _ auxH4 auxH3 _ auxH1 auxH0; exact Eq.mpr (congrArg (fun x => cut F auxH3 ≤ full x) (tgt s (Iff.mp (dom_lift s (Arr.tgt f)) auxH1))) (cut_le_full F (Iff.mp (dom_lift s (Arr.tgt f)) auxH1) auxH0))); (focus (rename_i auxH8 auxH7 _ _ _ _ _ _ _; exact Iff.mpr on_iff ⟨Eq.trans (Map.src_arr (lift s) f) (Eq.symm (src_l s (src f))), Eq.trans (Map.tgt_arr (lift s) f) (Eq.symm (src_l s (Arr.tgt f)))⟩)); (focus (rename_i auxH8 auxH7 _ _ auxH4 auxH3 auxH2 _ _; exact Eq.mpr (congrArg (fun x => cut F (comap f auxH3) ≤ full x) (tgt s (Iff.mp (dom_lift s (src f)) auxH2))) (cut_le_full F (Iff.mp (dom_lift s (src f)) auxH2) (comap_le_full f auxH3)))); (focus (rename_i auxH6 _ auxH4 auxH3 _ _ _; exact Link.liftCut_le_full (l s (src f)) (cut F (comap f auxH3)))); (focus (rename_i auxH8 auxH7 auxH6 _ auxH4 auxH3 _ _ _; exact le_trans (comap_le_full (Map.arr (lift s) f) (Link.liftCut (l s (Arr.tgt f)) (cut F auxH3))) (Eq.mpr (Eq.trans (congrArg (fun x => full x ≤ full (Link.src (l s (src f)))) (Map.src_arr (lift s) f)) (congrArg (fun x => full (Map.ob (lift s) (src f)) ≤ full x) (src_l s (src f)))) (le_refl (full (Map.ob (lift s) (src f))))))); with_reducible rfl))

instance : s.lift.PP := s.ppData.pp

theorem l_cut (d : F.Dom X) (u : U ≤ X.full) :
    (s.l X).cut (s.lift.cut U) = F.cut U := by
  have e : s.lift.cut U = (s.l X).liftCut (F.cut U) := s.ppData.cut_eq d u
  (focus (rewrite [e, Link.cut_liftCut]; rotate_left; (focus (rename_i auxH0; exact Eq.mpr (congrArg (fun x => cut F U ≤ full x) (tgt s d)) (cut_le_full F d u))); with_reducible rfl))

theorem respects_compare : s.compare.Respects := by
  intro X d U u
  (focus (rewrite [compare_app, comp_cut, ← Link.cut_eq, l_cut]; rotate_left; (focus (rename_i auxH4 auxH3 _ _ _; exact Iff.mp (dom_lift s X) (And.left (Iff.mp (comp_dom J (lift s) X) d)))); exact u; (focus (rename_i auxH4 auxH3 auxH2 auxH1 auxH0; exact Eq.mpr (congrArg (fun x => cut (lift s) U ≤ full x) (src_l s X)) (cut_le_full (lift s) (Iff.mpr (dom_lift s X) (Iff.mp (dom_lift s X) (And.left (Iff.mp (comp_dom J (lift s) X) d)))) u))); (focus (rename_i auxH4 auxH3 _ _ _; exact Iff.mp (dom_lift s X) (And.left (Iff.mp (comp_dom J (lift s) X) d)))); with_reducible rfl))

instance [F.Reflects] : s.lift.Reflects :=
  reflects_of_comp _ J (by intros; (focus (rename_i auxH7 auxH6 _ _ _ _ auxH1 _; exact dom_lift_ob s auxH1))) (s.isIso_compare.reflects s.respects_compare)

instance [F.CutSurj] : s.lift.CutSurj :=
  cutSurj_of_comp _ J (by intros; (focus (rename_i auxH7 auxH6 _ _ _ _ auxH1 _; exact dom_lift_ob s auxH1))) (s.isIso_compare.cutSurj s.respects_compare)

instance [F.Embeds] : s.lift.Embeds where
instance [J.Total] [F.IsEquiv] : s.lift.IsEquiv where

end

variable [C.Tensor] [D.Tensor] [E.Tensor] [J.Sym] [F.Sym]

def unit : D.Arr :=
  (s.l 1).liftArr 1 F.unit

def split (X Y : C.Ob) : D.Arr :=
  (s.l (X * Y)).liftArr (s.l X * s.l Y) (F.split X Y)

private theorem src_unit : s.unit.src = s.lift.ob 1 := by unfold unit; (focus (rename_i auxH6 auxH5 auxH4 auxH3 auxH2 auxH1 auxH0; exact Eq.trans (Link.src_liftArr (l s 1) 1 (Map.unit F)) (src_l s 1)))
omit [J.Full] [J.Faithful] in
private theorem tgt_unit : s.unit.tgt = 1 := by unfold unit; (focus (rename_i auxH4 auxH3 auxH2 auxH1 auxH0; exact Eq.trans (Link.tgt_liftArr (l s 1) 1 (Map.unit F)) (Link.src_one J)))
private theorem src_split (X Y) : (s.split X Y).src = s.lift.ob (X * Y) := by
  unfold split
  (focus (rename_i auxH6 auxH5 auxH4 auxH3 auxH2 auxH1 auxH0; exact Eq.trans (Link.src_liftArr (l s (X * Y)) (l s X * l s Y) (Map.split F X Y)) (src_l s (X * Y))))
private theorem tgt_split (X Y) :
    (s.split X Y).tgt = s.lift.ob X * s.lift.ob Y := by unfold split; (focus (rename_i auxH6 auxH5 auxH4 auxH3 auxH2 auxH1 auxH0; exact Eq.trans (Link.tgt_liftArr (l s (X * Y)) (l s X * l s Y) (Map.split F X Y)) (Eq.trans (Link.src_mul (l s X) (l s Y)) (Eq.trans (congrArg (fun x => x * Link.src (l s Y)) (src_l s X)) (congrArg (fun x => Map.ob (lift s) X * x) (src_l s Y))))))

omit [J.Faithful] in
private theorem l_unit_aux : (s.l 1).arr 1 s.unit = F.unit := by
  (focus (rewrite [unit, Link.arr_liftArr]; rotate_left; (focus (rename_i auxH4 auxH3 auxH2 auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.trans (Map.src_unit F) (Eq.symm (tgt s (dom_one F))), Eq.trans (Map.tgt_unit F) (Eq.symm (Link.tgt_one J))⟩)); with_reducible rfl))

omit [J.Faithful] in
private theorem l_split_aux (d : F.Dom X) (e : F.Dom Y) :
    (s.l (X * Y)).arr (s.l X * s.l Y) (s.split X Y) = F.split X Y := by
  (focus (rewrite [split, Link.arr_liftArr]; rotate_left; (focus (rename_i auxH4 auxH3 auxH2 auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.trans (Map.src_split F X Y) (Eq.symm (tgt s (dom_mul F d e))), Eq.trans (Map.tgt_split F X Y) (Eq.symm (Eq.trans (Link.tgt_mul (l s X) (l s Y)) (Eq.trans (congrArg (fun x => x * Link.tgt (l s Y)) (tgt s d)) (congrArg (fun x => Map.ob F X * x) (tgt s e)))))⟩)); with_reducible rfl))

omit [C.Tensor] [D.Tensor] [E.Tensor] [J.Sym] [F.Sym] in
private theorem l_id (d : F.Dom X) :
    (s.l X).arr (s.l X) (s.lift.ob X).id = (F.ob X).id := by
  (focus (rewrite [Link.arr_id_of, tgt]; rotate_left; exact d; (focus (rename_i auxH1 auxH0; exact Eq.symm (src_l s X))); with_reducible rfl))

instance : s.lift.Sym where
  dom_one := by (focus (rename_i auxH6 auxH5 auxH4 _ auxH2 _ auxH0; exact Iff.mpr (dom_lift s 1) (dom_one F)))
  dom_mul _ _ := by (focus (rename_i auxH10 auxH9 auxH8 _ auxH6 _ auxH4 auxH3 auxH2 auxH1 auxH0; exact Iff.mpr (dom_lift s (auxH3 * auxH2)) (dom_mul F (Iff.mp (dom_lift s auxH3) auxH1) (Iff.mp (dom_lift s auxH2) auxH0))))
  unit := s.unit
  split := s.split
  unit_on := by (focus (rename_i auxH6 auxH5 auxH4 auxH3 auxH2 auxH1 auxH0; exact Iff.mpr on_iff ⟨src_unit s, tgt_unit s⟩))
  split_on _ _ := by (focus (rename_i auxH8 auxH7 auxH6 auxH5 auxH4 auxH3 auxH2 auxH1 auxH0; exact Iff.mpr on_iff ⟨src_split s auxH1 auxH0, tgt_split s auxH1 auxH0⟩))
  unit_iso := by
    (focus (rewrite [← (s.l 1).iso_arr_iff_full 1, l_unit_aux]; rotate_left; (focus (rename_i auxH6 auxH5 auxH4 auxH3 auxH2 auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.trans (src_unit s) (Eq.symm (src_l s 1)), Eq.trans (tgt_unit s) (Eq.symm (Link.src_one J))⟩))))
    (focus (rename_i auxH4 _ auxH2 _ auxH0; exact iso_unit F))
  split_iso X Y _ _ := by
    (focus (rewrite [← (s.l (X * Y)).iso_arr_iff_full (s.l X * s.l Y), l_split_aux]; rotate_left; (focus (rename_i auxH8 auxH7 _ _ _ _ _ auxH1 _; exact Iff.mp (dom_lift s X) auxH1)); (focus (rename_i auxH8 auxH7 _ _ _ _ _ _ auxH0; exact Iff.mp (dom_lift s Y) auxH0)); (focus (rename_i auxH8 auxH7 auxH6 auxH5 auxH4 auxH3 auxH2 _ _; exact Iff.mpr on_iff ⟨Eq.trans (src_split s X Y) (Eq.symm (src_l s (X * Y))), Eq.trans (tgt_split s X Y) (Eq.symm (Eq.trans (Link.src_mul (l s X) (l s Y)) (Eq.trans (congrArg (fun x => x * Link.src (l s Y)) (src_l s X)) (congrArg (fun x => Map.ob (lift s) X * x) (src_l s Y)))))⟩))))
    (focus (rename_i auxH8 auxH7 auxH6 _ auxH4 _ auxH2 auxH1 auxH0; exact iso_split F (Iff.mp (dom_lift s X) auxH1) (Iff.mp (dom_lift s Y) auxH0)))
  split_one_mul X _ := by
    (focus (rewrite [← (s.l (1 * X)).arr_inj (1 * s.l X),
      Link.arr_comp _ (s.l 1 * s.l X), Link.arr_mul,
      l_split_aux, l_unit_aux, l_id, F.split_one_mul,
      one_mul, one_mul, l_id]; rotate_left; (focus (rename_i auxH7 auxH6 _ _ _ _ _ auxH0; exact Iff.mp (dom_lift s X) auxH0)); (focus (rename_i auxH7 auxH6 _ _ _ _ _ auxH0; exact Iff.mp (dom_lift s X) auxH0)); (focus (rename_i auxH7 auxH6 _ _ _ _ _ auxH0; exact Iff.mp (dom_lift s X) auxH0)); (focus (rename_i auxH5 _ auxH3 _ auxH1 _; exact dom_one F)); (focus (rename_i auxH7 auxH6 _ _ _ _ _ auxH0; exact Iff.mp (dom_lift s X) auxH0)); (focus (rename_i auxH7 auxH6 auxH5 auxH4 auxH3 auxH2 auxH1 _; exact Iff.mpr on_iff ⟨Eq.trans (src_unit s) (Eq.symm (src_l s 1)), Eq.trans (tgt_unit s) (Eq.symm (Link.src_one J))⟩)); (focus (rename_i auxH7 auxH6 _ _ _ _ _ _; exact Iff.mpr on_iff ⟨Eq.trans (src_id (Map.ob (lift s) X)) (Eq.symm (src_l s X)), Eq.trans (tgt_id (Map.ob (lift s) X)) (Eq.symm (src_l s X))⟩)); (focus (rename_i auxH7 auxH6 auxH5 auxH4 auxH3 auxH2 auxH1 _; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_split s 1 X) (congrArg (fun x => (lift s).5 x) (one_mul X))) (Eq.symm (Eq.trans (src_l s (1 * X)) (congrArg (fun x => (lift s).5 x) (one_mul X)))), Eq.trans (tgt_split s 1 X) (Eq.symm (Eq.trans (Link.src_mul (l s 1) (l s X)) (Eq.trans (congrArg (fun x => x * Link.src (l s X)) (src_l s 1)) (congrArg (fun x => Map.ob (lift s) 1 * x) (src_l s X)))))⟩)); (focus (rename_i auxH7 auxH6 auxH5 auxH4 auxH3 auxH2 auxH1 _; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_mul (unit s) (Ob.id (Map.ob (lift s) X))) (Eq.trans (congrArg (fun x => x * src (Ob.id (Map.ob (lift s) X))) (src_unit s)) (congrArg (fun x => Map.ob (lift s) 1 * x) (src_id (Map.ob (lift s) X))))) (Eq.symm (Eq.trans (Link.src_mul (l s 1) (l s X)) (Eq.trans (congrArg (fun x => x * Link.src (l s X)) (src_l s 1)) (congrArg (fun x => Map.ob (lift s) 1 * x) (src_l s X))))), Eq.trans (Eq.trans (tgt_mul (unit s) (Ob.id (Map.ob (lift s) X))) (Eq.trans (Eq.trans (congrArg (fun x => x * Arr.tgt (Ob.id (Map.ob (lift s) X))) (tgt_unit s)) (congrArg (fun x => 1 * x) (tgt_id (Map.ob (lift s) X)))) (one_mul (Map.ob (lift s) X)))) (Eq.symm (Eq.trans (Link.src_mul 1 (l s X)) (Eq.trans (Eq.trans (congrArg (fun x => x * Link.src (l s X)) (Link.src_one J)) (congrArg (fun x => 1 * x) (src_l s X))) (one_mul (Map.ob (lift s) X)))))⟩)); (focus (rename_i auxH7 auxH6 auxH5 auxH4 auxH3 auxH2 auxH1 _; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_comp (unit s * Ob.id (Map.ob (lift s) X)) (split s 1 X)) (Eq.trans (src_split s 1 X) (congrArg (fun x => (lift s).5 x) (one_mul X)))) (Eq.symm (Eq.trans (src_l s (1 * X)) (congrArg (fun x => (lift s).5 x) (one_mul X)))), Eq.trans (Eq.trans (tgt_comp (unit s * Ob.id (Map.ob (lift s) X)) (split s 1 X)) (Eq.trans (tgt_mul (unit s) (Ob.id (Map.ob (lift s) X))) (Eq.trans (Eq.trans (congrArg (fun x => x * Arr.tgt (Ob.id (Map.ob (lift s) X))) (tgt_unit s)) (congrArg (fun x => 1 * x) (tgt_id (Map.ob (lift s) X)))) (one_mul (Map.ob (lift s) X))))) (Eq.symm (Eq.trans (Link.src_mul 1 (l s X)) (Eq.trans (Eq.trans (congrArg (fun x => x * Link.src (l s X)) (Link.src_one J)) (congrArg (fun x => 1 * x) (src_l s X))) (one_mul (Map.ob (lift s) X)))))⟩)); (focus (rename_i auxH7 auxH6 auxH5 auxH4 auxH3 auxH2 _ _; exact Iff.mpr on_iff ⟨Eq.trans (src_id (Map.ob (lift s) X)) (Eq.symm (Eq.trans (src_l s (1 * X)) (congrArg (fun x => (lift s).5 x) (one_mul X)))), Eq.trans (tgt_id (Map.ob (lift s) X)) (Eq.symm (Eq.trans (Link.src_mul 1 (l s X)) (Eq.trans (Eq.trans (congrArg (fun x => x * Link.src (l s X)) (Link.src_one J)) (congrArg (fun x => 1 * x) (src_l s X))) (one_mul (Map.ob (lift s) X)))))⟩)); with_reducible rfl))
  split_mul_one X _ := by
    (focus (rewrite [← (s.l (X * 1)).arr_inj (s.l X * 1),
      Link.arr_comp _ (s.l X * s.l 1), Link.arr_mul,
      l_split_aux, l_unit_aux, l_id, F.split_mul_one,
      mul_one, mul_one, l_id]; rotate_left; (focus (rename_i auxH7 auxH6 _ _ _ _ _ auxH0; exact Iff.mp (dom_lift s X) auxH0)); (focus (rename_i auxH7 auxH6 _ _ _ _ _ auxH0; exact Iff.mp (dom_lift s X) auxH0)); (focus (rename_i auxH7 auxH6 _ _ _ _ _ auxH0; exact Iff.mp (dom_lift s X) auxH0)); (focus (rename_i auxH7 auxH6 _ _ _ _ _ auxH0; exact Iff.mp (dom_lift s X) auxH0)); (focus (rename_i auxH5 _ auxH3 _ auxH1 _; exact dom_one F)); (focus (rename_i auxH7 auxH6 _ _ _ _ _ _; exact Iff.mpr on_iff ⟨Eq.trans (src_id (Map.ob (lift s) X)) (Eq.symm (src_l s X)), Eq.trans (tgt_id (Map.ob (lift s) X)) (Eq.symm (src_l s X))⟩)); (focus (rename_i auxH7 auxH6 auxH5 auxH4 auxH3 auxH2 auxH1 _; exact Iff.mpr on_iff ⟨Eq.trans (src_unit s) (Eq.symm (src_l s 1)), Eq.trans (tgt_unit s) (Eq.symm (Link.src_one J))⟩)); (focus (rename_i auxH7 auxH6 auxH5 auxH4 auxH3 auxH2 auxH1 _; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_split s X 1) (congrArg (fun x => (lift s).5 x) (mul_one X))) (Eq.symm (Eq.trans (src_l s (X * 1)) (congrArg (fun x => (lift s).5 x) (mul_one X)))), Eq.trans (tgt_split s X 1) (Eq.symm (Eq.trans (Link.src_mul (l s X) (l s 1)) (Eq.trans (congrArg (fun x => x * Link.src (l s 1)) (src_l s X)) (congrArg (fun x => Map.ob (lift s) X * x) (src_l s 1)))))⟩)); (focus (rename_i auxH7 auxH6 auxH5 auxH4 auxH3 auxH2 auxH1 _; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_mul (Ob.id (Map.ob (lift s) X)) (unit s)) (Eq.trans (congrArg (fun x => x * src (unit s)) (src_id (Map.ob (lift s) X))) (congrArg (fun x => Map.ob (lift s) X * x) (src_unit s)))) (Eq.symm (Eq.trans (Link.src_mul (l s X) (l s 1)) (Eq.trans (congrArg (fun x => x * Link.src (l s 1)) (src_l s X)) (congrArg (fun x => Map.ob (lift s) X * x) (src_l s 1))))), Eq.trans (Eq.trans (tgt_mul (Ob.id (Map.ob (lift s) X)) (unit s)) (Eq.trans (Eq.trans (congrArg (fun x => x * Arr.tgt (unit s)) (tgt_id (Map.ob (lift s) X))) (congrArg (fun x => Map.ob (lift s) X * x) (tgt_unit s))) (mul_one (Map.ob (lift s) X)))) (Eq.symm (Eq.trans (Link.src_mul (l s X) 1) (Eq.trans (Eq.trans (congrArg (fun x => x * Link.src 1) (src_l s X)) (congrArg (fun x => Map.ob (lift s) X * x) (Link.src_one J))) (mul_one (Map.ob (lift s) X)))))⟩)); (focus (rename_i auxH7 auxH6 auxH5 auxH4 auxH3 auxH2 auxH1 _; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_comp (Ob.id (Map.ob (lift s) X) * unit s) (split s X 1)) (Eq.trans (src_split s X 1) (congrArg (fun x => (lift s).5 x) (mul_one X)))) (Eq.symm (Eq.trans (src_l s (X * 1)) (congrArg (fun x => (lift s).5 x) (mul_one X)))), Eq.trans (Eq.trans (tgt_comp (Ob.id (Map.ob (lift s) X) * unit s) (split s X 1)) (Eq.trans (tgt_mul (Ob.id (Map.ob (lift s) X)) (unit s)) (Eq.trans (Eq.trans (congrArg (fun x => x * Arr.tgt (unit s)) (tgt_id (Map.ob (lift s) X))) (congrArg (fun x => Map.ob (lift s) X * x) (tgt_unit s))) (mul_one (Map.ob (lift s) X))))) (Eq.symm (Eq.trans (Link.src_mul (l s X) 1) (Eq.trans (Eq.trans (congrArg (fun x => x * Link.src 1) (src_l s X)) (congrArg (fun x => Map.ob (lift s) X * x) (Link.src_one J))) (mul_one (Map.ob (lift s) X)))))⟩)); (focus (rename_i auxH7 auxH6 auxH5 auxH4 auxH3 auxH2 _ _; exact Iff.mpr on_iff ⟨Eq.trans (src_id (Map.ob (lift s) X)) (Eq.symm (Eq.trans (src_l s (X * 1)) (congrArg (fun x => (lift s).5 x) (mul_one X)))), Eq.trans (tgt_id (Map.ob (lift s) X)) (Eq.symm (Eq.trans (Link.src_mul (l s X) 1) (Eq.trans (Eq.trans (congrArg (fun x => x * Link.src 1) (src_l s X)) (congrArg (fun x => Map.ob (lift s) X * x) (Link.src_one J))) (mul_one (Map.ob (lift s) X)))))⟩)); with_reducible rfl))
  split_assoc X Y Z _ _ _ := by
    (focus (rewrite [← (s.l (X * Y * Z)).arr_inj (s.l X * s.l Y * s.l Z),
      Link.arr_comp _ (s.l (X * Y) * s.l Z), Link.arr_mul,
      l_split_aux, l_split_aux, l_id,
      mul_assoc, mul_assoc,
      Link.arr_comp _ (s.l X * s.l (Y * Z)), Link.arr_mul,
      l_split_aux, l_split_aux, l_id,
      F.split_assoc]; rotate_left; (focus (rename_i auxH9 auxH8 _ _ _ _ _ auxH2 _ _; exact Iff.mp (dom_lift s X) auxH2)); (focus (rename_i auxH9 auxH8 _ _ _ _ _ _ auxH1 _; exact Iff.mp (dom_lift s Y) auxH1)); (focus (rename_i auxH9 auxH8 _ _ _ _ _ _ _ auxH0; exact Iff.mp (dom_lift s Z) auxH0)); (focus (rename_i auxH9 auxH8 _ _ _ _ _ auxH2 _ _; exact Iff.mp (dom_lift s X) auxH2)); (focus (rename_i auxH9 auxH8 _ _ _ _ _ auxH2 _ _; exact Iff.mp (dom_lift s X) auxH2)); (focus (rename_i auxH9 auxH8 auxH7 _ auxH5 _ auxH3 _ auxH1 auxH0; exact dom_mul F (Iff.mp (dom_lift s Y) auxH1) (Iff.mp (dom_lift s Z) auxH0))); (focus (rename_i auxH9 auxH8 _ _ _ _ _ _ auxH1 _; exact Iff.mp (dom_lift s Y) auxH1)); (focus (rename_i auxH9 auxH8 _ _ _ _ _ _ _ auxH0; exact Iff.mp (dom_lift s Z) auxH0)); (focus (rename_i auxH9 auxH8 _ _ _ _ _ _ _ _; exact Iff.mpr on_iff ⟨Eq.trans (src_id (Map.ob (lift s) X)) (Eq.symm (src_l s X)), Eq.trans (tgt_id (Map.ob (lift s) X)) (Eq.symm (src_l s X))⟩)); (focus (rename_i auxH9 auxH8 auxH7 auxH6 auxH5 auxH4 auxH3 _ _ _; exact Iff.mpr on_iff ⟨Eq.trans (src_split s Y Z) (Eq.symm (src_l s (Y * Z))), Eq.trans (tgt_split s Y Z) (Eq.symm (Eq.trans (Link.src_mul (l s Y) (l s Z)) (Eq.trans (congrArg (fun x => x * Link.src (l s Z)) (src_l s Y)) (congrArg (fun x => Map.ob (lift s) Y * x) (src_l s Z)))))⟩)); (focus (rename_i auxH9 auxH8 auxH7 auxH6 auxH5 auxH4 auxH3 _ _ _; exact Iff.mpr on_iff ⟨Eq.trans (src_split s X (Y * Z)) (Eq.symm (src_l s (X * (Y * Z)))), Eq.trans (tgt_split s X (Y * Z)) (Eq.symm (Eq.trans (Link.src_mul (l s X) (l s (Y * Z))) (Eq.trans (congrArg (fun x => x * Link.src (l s (Y * Z))) (src_l s X)) (congrArg (fun x => Map.ob (lift s) X * x) (src_l s (Y * Z))))))⟩)); (focus (rename_i auxH9 auxH8 auxH7 auxH6 auxH5 auxH4 auxH3 _ _ _; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_mul (Ob.id (Map.ob (lift s) X)) (split s Y Z)) (Eq.trans (congrArg (fun x => x * src (split s Y Z)) (src_id (Map.ob (lift s) X))) (congrArg (fun x => Map.ob (lift s) X * x) (src_split s Y Z)))) (Eq.symm (Eq.trans (Link.src_mul (l s X) (l s (Y * Z))) (Eq.trans (congrArg (fun x => x * Link.src (l s (Y * Z))) (src_l s X)) (congrArg (fun x => Map.ob (lift s) X * x) (src_l s (Y * Z)))))), Eq.trans (Eq.trans (tgt_mul (Ob.id (Map.ob (lift s) X)) (split s Y Z)) (Eq.trans (congrArg (fun x => x * Arr.tgt (split s Y Z)) (tgt_id (Map.ob (lift s) X))) (congrArg (fun x => Map.ob (lift s) X * x) (tgt_split s Y Z)))) (Eq.symm (Eq.trans (Link.src_mul (l s X) (l s Y * l s Z)) (Eq.trans (congrArg (fun x => x * Link.src (l s Y * l s Z)) (src_l s X)) (congrArg (fun x => Map.ob (lift s) X * x) (Eq.trans (Link.src_mul (l s Y) (l s Z)) (Eq.trans (congrArg (fun x => x * Link.src (l s Z)) (src_l s Y)) (congrArg (fun x => Map.ob (lift s) Y * x) (src_l s Z))))))))⟩)); (focus (rename_i auxH9 auxH8 _ _ _ _ _ _ _ auxH0; exact Iff.mp (dom_lift s Z) auxH0)); (focus (rename_i auxH9 auxH8 auxH7 _ auxH5 _ auxH3 auxH2 auxH1 _; exact dom_mul F (Iff.mp (dom_lift s X) auxH2) (Iff.mp (dom_lift s Y) auxH1))); (focus (rename_i auxH9 auxH8 _ _ _ _ _ _ _ auxH0; exact Iff.mp (dom_lift s Z) auxH0)); (focus (rename_i auxH9 auxH8 _ _ _ _ _ auxH2 _ _; exact Iff.mp (dom_lift s X) auxH2)); (focus (rename_i auxH9 auxH8 _ _ _ _ _ _ auxH1 _; exact Iff.mp (dom_lift s Y) auxH1)); (focus (rename_i auxH9 auxH8 auxH7 auxH6 auxH5 auxH4 auxH3 _ _ _; exact Iff.mpr on_iff ⟨Eq.trans (src_split s X Y) (Eq.symm (src_l s (X * Y))), Eq.trans (tgt_split s X Y) (Eq.symm (Eq.trans (Link.src_mul (l s X) (l s Y)) (Eq.trans (congrArg (fun x => x * Link.src (l s Y)) (src_l s X)) (congrArg (fun x => Map.ob (lift s) X * x) (src_l s Y)))))⟩)); (focus (rename_i auxH9 auxH8 _ _ _ _ _ _ _ _; exact Iff.mpr on_iff ⟨Eq.trans (src_id (Map.ob (lift s) Z)) (Eq.symm (src_l s Z)), Eq.trans (tgt_id (Map.ob (lift s) Z)) (Eq.symm (src_l s Z))⟩)); (focus (rename_i auxH9 auxH8 auxH7 auxH6 auxH5 auxH4 auxH3 _ _ _; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_split s (X * Y) Z) (congrArg (fun x => (lift s).5 x) (mul_assoc X Y Z))) (Eq.symm (Eq.trans (src_l s (X * Y * Z)) (congrArg (fun x => (lift s).5 x) (mul_assoc X Y Z)))), Eq.trans (tgt_split s (X * Y) Z) (Eq.symm (Eq.trans (Link.src_mul (l s (X * Y)) (l s Z)) (Eq.trans (congrArg (fun x => x * Link.src (l s Z)) (src_l s (X * Y))) (congrArg (fun x => Map.ob (lift s) (X * Y) * x) (src_l s Z)))))⟩)); (focus (rename_i auxH9 auxH8 auxH7 auxH6 auxH5 auxH4 auxH3 _ _ _; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_mul (split s X Y) (Ob.id (Map.ob (lift s) Z))) (Eq.trans (congrArg (fun x => x * src (Ob.id (Map.ob (lift s) Z))) (src_split s X Y)) (congrArg (fun x => Map.ob (lift s) (X * Y) * x) (src_id (Map.ob (lift s) Z))))) (Eq.symm (Eq.trans (Link.src_mul (l s (X * Y)) (l s Z)) (Eq.trans (congrArg (fun x => x * Link.src (l s Z)) (src_l s (X * Y))) (congrArg (fun x => Map.ob (lift s) (X * Y) * x) (src_l s Z))))), Eq.trans (Eq.trans (tgt_mul (split s X Y) (Ob.id (Map.ob (lift s) Z))) (Eq.trans (Eq.trans (congrArg (fun x => x * Arr.tgt (Ob.id (Map.ob (lift s) Z))) (tgt_split s X Y)) (congrArg (fun x => Map.ob (lift s) X * Map.ob (lift s) Y * x) (tgt_id (Map.ob (lift s) Z)))) (mul_assoc (Map.ob (lift s) X) (Map.ob (lift s) Y) (Map.ob (lift s) Z)))) (Eq.symm (Eq.trans (Link.src_mul (l s X * l s Y) (l s Z)) (Eq.trans (Eq.trans (congrArg (fun x => x * Link.src (l s Z)) (Eq.trans (Link.src_mul (l s X) (l s Y)) (Eq.trans (congrArg (fun x => x * Link.src (l s Y)) (src_l s X)) (congrArg (fun x => Map.ob (lift s) X * x) (src_l s Y))))) (congrArg (fun x => Map.ob (lift s) X * Map.ob (lift s) Y * x) (src_l s Z))) (mul_assoc (Map.ob (lift s) X) (Map.ob (lift s) Y) (Map.ob (lift s) Z)))))⟩)); (focus (rename_i auxH9 auxH8 auxH7 auxH6 auxH5 auxH4 auxH3 _ _ _; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_comp (split s X Y * Ob.id (Map.ob (lift s) Z)) (split s (X * Y) Z)) (Eq.trans (src_split s (X * Y) Z) (congrArg (fun x => (lift s).5 x) (mul_assoc X Y Z)))) (Eq.symm (Eq.trans (src_l s (X * Y * Z)) (congrArg (fun x => (lift s).5 x) (mul_assoc X Y Z)))), Eq.trans (Eq.trans (tgt_comp (split s X Y * Ob.id (Map.ob (lift s) Z)) (split s (X * Y) Z)) (Eq.trans (tgt_mul (split s X Y) (Ob.id (Map.ob (lift s) Z))) (Eq.trans (Eq.trans (congrArg (fun x => x * Arr.tgt (Ob.id (Map.ob (lift s) Z))) (tgt_split s X Y)) (congrArg (fun x => Map.ob (lift s) X * Map.ob (lift s) Y * x) (tgt_id (Map.ob (lift s) Z)))) (mul_assoc (Map.ob (lift s) X) (Map.ob (lift s) Y) (Map.ob (lift s) Z))))) (Eq.symm (Eq.trans (Link.src_mul (l s X * l s Y) (l s Z)) (Eq.trans (Eq.trans (congrArg (fun x => x * Link.src (l s Z)) (Eq.trans (Link.src_mul (l s X) (l s Y)) (Eq.trans (congrArg (fun x => x * Link.src (l s Y)) (src_l s X)) (congrArg (fun x => Map.ob (lift s) X * x) (src_l s Y))))) (congrArg (fun x => Map.ob (lift s) X * Map.ob (lift s) Y * x) (src_l s Z))) (mul_assoc (Map.ob (lift s) X) (Map.ob (lift s) Y) (Map.ob (lift s) Z)))))⟩)); (focus (rename_i auxH9 auxH8 auxH7 auxH6 auxH5 auxH4 auxH3 _ _ _; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_comp (Ob.id (Map.ob (lift s) X) * split s Y Z) (split s X (Y * Z))) (src_split s X (Y * Z))) (Eq.symm (Eq.trans (src_l s (X * Y * Z)) (congrArg (fun x => (lift s).5 x) (mul_assoc X Y Z)))), Eq.trans (Eq.trans (tgt_comp (Ob.id (Map.ob (lift s) X) * split s Y Z) (split s X (Y * Z))) (Eq.trans (tgt_mul (Ob.id (Map.ob (lift s) X)) (split s Y Z)) (Eq.trans (congrArg (fun x => x * Arr.tgt (split s Y Z)) (tgt_id (Map.ob (lift s) X))) (congrArg (fun x => Map.ob (lift s) X * x) (tgt_split s Y Z))))) (Eq.symm (Eq.trans (Link.src_mul (l s X * l s Y) (l s Z)) (Eq.trans (Eq.trans (congrArg (fun x => x * Link.src (l s Z)) (Eq.trans (Link.src_mul (l s X) (l s Y)) (Eq.trans (congrArg (fun x => x * Link.src (l s Y)) (src_l s X)) (congrArg (fun x => Map.ob (lift s) X * x) (src_l s Y))))) (congrArg (fun x => Map.ob (lift s) X * Map.ob (lift s) Y * x) (src_l s Z))) (mul_assoc (Map.ob (lift s) X) (Map.ob (lift s) Y) (Map.ob (lift s) Z)))))⟩)); with_reducible rfl))
  natural f g _ _ _ _ := by
    (focus (rewrite [← (s.l (f.src * g.src)).arr_inj (s.l f.tgt * s.l g.tgt),
      Link.arr_comp _ (s.l f.src * s.l g.src), Link.arr_mul,
      l_arr, l_arr, l_split_aux,
      Link.arr_comp _ (s.l (f.tgt * g.tgt)), l_split_aux, l_arr, F.split_nat]; rotate_left; (focus (rename_i auxH10 auxH9 _ _ _ _ _ auxH3 _ _ _; exact Iff.mp (dom_lift s (src f)) auxH3)); (focus (rename_i auxH10 auxH9 _ _ _ _ _ _ auxH2 _ _; exact Iff.mp (dom_lift s (Arr.tgt f)) auxH2)); (focus (rename_i auxH10 auxH9 _ _ _ _ _ _ _ auxH1 _; exact Iff.mp (dom_lift s (src g)) auxH1)); (focus (rename_i auxH10 auxH9 _ _ _ _ _ _ _ _ auxH0; exact Iff.mp (dom_lift s (Arr.tgt g)) auxH0)); (focus (rename_i auxH8 _ _ _ _ _ _ _ _; exact Iff.mpr on_iff ⟨src_mul f g, tgt_mul f g⟩)); (focus (rename_i auxH10 auxH9 auxH8 _ auxH6 _ auxH4 auxH3 _ auxH1 _; exact dom_mul F (Iff.mp (dom_lift s (src f)) auxH3) (Iff.mp (dom_lift s (src g)) auxH1))); (focus (rename_i auxH10 auxH9 auxH8 _ auxH6 _ auxH4 _ auxH2 _ auxH0; exact dom_mul F (Iff.mp (dom_lift s (Arr.tgt f)) auxH2) (Iff.mp (dom_lift s (Arr.tgt g)) auxH0))); (focus (rename_i auxH10 auxH9 _ _ _ _ _ _ auxH2 _ _; exact Iff.mp (dom_lift s (Arr.tgt f)) auxH2)); (focus (rename_i auxH10 auxH9 _ _ _ _ _ _ _ _ auxH0; exact Iff.mp (dom_lift s (Arr.tgt g)) auxH0)); (focus (rename_i auxH10 auxH9 auxH8 _ _ _ _ _ _ _ _; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (Map.src_arr (lift s) (f * g)) (congrArg (fun x => (lift s).5 x) (src_mul f g))) (Eq.symm (src_l s (src f * src g))), Eq.trans (Eq.trans (Map.tgt_arr (lift s) (f * g)) (congrArg (fun x => (lift s).5 x) (tgt_mul f g))) (Eq.symm (src_l s (Arr.tgt f * Arr.tgt g)))⟩)); (focus (rename_i auxH10 auxH9 auxH8 auxH7 auxH6 auxH5 auxH4 _ _ _ _; exact Iff.mpr on_iff ⟨Eq.trans (src_split s (Arr.tgt f) (Arr.tgt g)) (Eq.symm (src_l s (Arr.tgt f * Arr.tgt g))), Eq.trans (tgt_split s (Arr.tgt f) (Arr.tgt g)) (Eq.symm (Eq.trans (Link.src_mul (l s (Arr.tgt f)) (l s (Arr.tgt g))) (Eq.trans (congrArg (fun x => x * Link.src (l s (Arr.tgt g))) (src_l s (Arr.tgt f))) (congrArg (fun x => Map.ob (lift s) (Arr.tgt f) * x) (src_l s (Arr.tgt g))))))⟩)); (focus (rename_i auxH10 auxH9 _ _ _ _ _ auxH3 _ _ _; exact Iff.mp (dom_lift s (src f)) auxH3)); (focus (rename_i auxH10 auxH9 _ _ _ _ _ _ _ auxH1 _; exact Iff.mp (dom_lift s (src g)) auxH1)); exact Iff.mpr on_iff ⟨Eq.refl (src g), Eq.refl (Arr.tgt g)⟩; (focus (rename_i auxH10 auxH9 _ _ _ _ _ _ _ auxH1 _; exact Iff.mp (dom_lift s (src g)) auxH1)); (focus (rename_i auxH10 auxH9 _ _ _ _ _ _ _ _ auxH0; exact Iff.mp (dom_lift s (Arr.tgt g)) auxH0)); exact Iff.mpr on_iff ⟨Eq.refl (src f), Eq.refl (Arr.tgt f)⟩; (focus (rename_i auxH10 auxH9 _ _ _ _ _ auxH3 _ _ _; exact Iff.mp (dom_lift s (src f)) auxH3)); (focus (rename_i auxH10 auxH9 _ _ _ _ _ _ auxH2 _ _; exact Iff.mp (dom_lift s (Arr.tgt f)) auxH2)); (focus (rename_i auxH10 auxH9 _ _ _ _ _ _ _ _ _; exact Iff.mpr on_iff ⟨Eq.trans (Map.src_arr (lift s) f) (Eq.symm (src_l s (src f))), Eq.trans (Map.tgt_arr (lift s) f) (Eq.symm (src_l s (Arr.tgt f)))⟩)); (focus (rename_i auxH10 auxH9 _ _ _ _ _ _ _ _ _; exact Iff.mpr on_iff ⟨Eq.trans (Map.src_arr (lift s) g) (Eq.symm (src_l s (src g))), Eq.trans (Map.tgt_arr (lift s) g) (Eq.symm (src_l s (Arr.tgt g)))⟩)); (focus (rename_i auxH10 auxH9 auxH8 auxH7 auxH6 auxH5 auxH4 _ _ _ _; exact Iff.mpr on_iff ⟨Eq.trans (src_split s (src f) (src g)) (Eq.symm (src_l s (src f * src g))), Eq.trans (tgt_split s (src f) (src g)) (Eq.symm (Eq.trans (Link.src_mul (l s (src f)) (l s (src g))) (Eq.trans (congrArg (fun x => x * Link.src (l s (src g))) (src_l s (src f))) (congrArg (fun x => Map.ob (lift s) (src f) * x) (src_l s (src g))))))⟩)); (focus (rename_i auxH10 auxH9 _ auxH7 auxH6 auxH5 _ _ _ _ _; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_mul (Map.arr (lift s) f) (Map.arr (lift s) g)) (Eq.trans (congrArg (fun x => x * src (Map.arr (lift s) g)) (Map.src_arr (lift s) f)) (congrArg (fun x => Map.ob (lift s) (src f) * x) (Map.src_arr (lift s) g)))) (Eq.symm (Eq.trans (Link.src_mul (l s (src f)) (l s (src g))) (Eq.trans (congrArg (fun x => x * Link.src (l s (src g))) (src_l s (src f))) (congrArg (fun x => Map.ob (lift s) (src f) * x) (src_l s (src g)))))), Eq.trans (Eq.trans (tgt_mul (Map.arr (lift s) f) (Map.arr (lift s) g)) (Eq.trans (congrArg (fun x => x * Arr.tgt (Map.arr (lift s) g)) (Map.tgt_arr (lift s) f)) (congrArg (fun x => Map.ob (lift s) (Arr.tgt f) * x) (Map.tgt_arr (lift s) g)))) (Eq.symm (Eq.trans (Link.src_mul (l s (Arr.tgt f)) (l s (Arr.tgt g))) (Eq.trans (congrArg (fun x => x * Link.src (l s (Arr.tgt g))) (src_l s (Arr.tgt f))) (congrArg (fun x => Map.ob (lift s) (Arr.tgt f) * x) (src_l s (Arr.tgt g))))))⟩)); (focus (rename_i auxH10 auxH9 auxH8 auxH7 auxH6 auxH5 auxH4 _ _ _ _; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_comp (Map.arr (lift s) f * Map.arr (lift s) g) (split s (src f) (src g))) (src_split s (src f) (src g))) (Eq.symm (src_l s (src f * src g))), Eq.trans (Eq.trans (tgt_comp (Map.arr (lift s) f * Map.arr (lift s) g) (split s (src f) (src g))) (Eq.trans (tgt_mul (Map.arr (lift s) f) (Map.arr (lift s) g)) (Eq.trans (congrArg (fun x => x * Arr.tgt (Map.arr (lift s) g)) (Map.tgt_arr (lift s) f)) (congrArg (fun x => Map.ob (lift s) (Arr.tgt f) * x) (Map.tgt_arr (lift s) g))))) (Eq.symm (Eq.trans (Link.src_mul (l s (Arr.tgt f)) (l s (Arr.tgt g))) (Eq.trans (congrArg (fun x => x * Link.src (l s (Arr.tgt g))) (src_l s (Arr.tgt f))) (congrArg (fun x => Map.ob (lift s) (Arr.tgt f) * x) (src_l s (Arr.tgt g))))))⟩)); (focus (rename_i auxH10 auxH9 auxH8 auxH7 auxH6 auxH5 auxH4 _ _ _ _; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_comp (split s (Arr.tgt f) (Arr.tgt g)) (Map.arr (lift s) (f * g))) (Eq.trans (Map.src_arr (lift s) (f * g)) (congrArg (fun x => (lift s).5 x) (src_mul f g)))) (Eq.symm (src_l s (src f * src g))), Eq.trans (Eq.trans (tgt_comp (split s (Arr.tgt f) (Arr.tgt g)) (Map.arr (lift s) (f * g))) (tgt_split s (Arr.tgt f) (Arr.tgt g))) (Eq.symm (Eq.trans (Link.src_mul (l s (Arr.tgt f)) (l s (Arr.tgt g))) (Eq.trans (congrArg (fun x => x * Link.src (l s (Arr.tgt g))) (src_l s (Arr.tgt f))) (congrArg (fun x => Map.ob (lift s) (Arr.tgt f) * x) (src_l s (Arr.tgt g))))))⟩)); with_reducible rfl))
  swap X Y _ _ := by
    (focus (rewrite [← (s.l (X * Y)).arr_inj (s.l Y * s.l X),
      Link.arr_comp _ (s.l X * s.l Y), Link.arr_swap_of, tgt, tgt, l_split_aux,
      Link.arr_comp _ (s.l (Y * X)), l_split_aux, l_arr, F.split_swap]; rotate_left; (focus (rename_i auxH8 auxH7 _ _ _ _ _ auxH1 _; exact Iff.mp (dom_lift s X) auxH1)); (focus (rename_i auxH8 auxH7 _ _ _ _ _ _ auxH0; exact Iff.mp (dom_lift s Y) auxH0)); (focus (rename_i auxH6 _ _ _ _ _ _; exact Iff.mpr on_iff ⟨src_swap X Y, tgt_swap X Y⟩)); (focus (rename_i auxH8 auxH7 auxH6 _ auxH4 _ auxH2 auxH1 auxH0; exact dom_mul F (Iff.mp (dom_lift s X) auxH1) (Iff.mp (dom_lift s Y) auxH0))); (focus (rename_i auxH8 auxH7 auxH6 _ auxH4 _ auxH2 auxH1 auxH0; exact dom_mul F (Iff.mp (dom_lift s Y) auxH0) (Iff.mp (dom_lift s X) auxH1))); (focus (rename_i auxH8 auxH7 _ _ _ _ _ _ auxH0; exact Iff.mp (dom_lift s Y) auxH0)); (focus (rename_i auxH8 auxH7 _ _ _ _ _ auxH1 _; exact Iff.mp (dom_lift s X) auxH1)); (focus (rename_i auxH8 auxH7 auxH6 _ _ _ _ _ _; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (Map.src_arr (lift s) (swap X Y)) (congrArg (fun x => (lift s).5 x) (src_swap X Y))) (Eq.symm (src_l s (X * Y))), Eq.trans (Eq.trans (Map.tgt_arr (lift s) (swap X Y)) (congrArg (fun x => (lift s).5 x) (tgt_swap X Y))) (Eq.symm (src_l s (Y * X)))⟩)); (focus (rename_i auxH8 auxH7 auxH6 auxH5 auxH4 auxH3 auxH2 _ _; exact Iff.mpr on_iff ⟨Eq.trans (src_split s Y X) (Eq.symm (src_l s (Y * X))), Eq.trans (tgt_split s Y X) (Eq.symm (Eq.trans (Link.src_mul (l s Y) (l s X)) (Eq.trans (congrArg (fun x => x * Link.src (l s X)) (src_l s Y)) (congrArg (fun x => Map.ob (lift s) Y * x) (src_l s X)))))⟩)); (focus (rename_i auxH8 auxH7 _ _ _ _ _ auxH1 _; exact Iff.mp (dom_lift s X) auxH1)); (focus (rename_i auxH8 auxH7 _ _ _ _ _ _ auxH0; exact Iff.mp (dom_lift s Y) auxH0)); (focus (rename_i auxH8 auxH7 _ _ _ _ _ _ auxH0; exact Iff.mp (dom_lift s Y) auxH0)); (focus (rename_i auxH8 auxH7 _ _ _ _ _ auxH1 _; exact Iff.mp (dom_lift s X) auxH1)); (focus (rename_i auxH8 auxH7 _ _ _ _ _ _ _; exact Eq.symm (src_l s X))); (focus (rename_i auxH8 auxH7 _ _ _ _ _ _ _; exact Eq.symm (src_l s Y))); (focus (rename_i auxH8 auxH7 auxH6 auxH5 auxH4 auxH3 auxH2 _ _; exact Iff.mpr on_iff ⟨Eq.trans (src_split s X Y) (Eq.symm (src_l s (X * Y))), Eq.trans (tgt_split s X Y) (Eq.symm (Eq.trans (Link.src_mul (l s X) (l s Y)) (Eq.trans (congrArg (fun x => x * Link.src (l s Y)) (src_l s X)) (congrArg (fun x => Map.ob (lift s) X * x) (src_l s Y)))))⟩)); (focus (rename_i auxH8 auxH7 _ auxH5 auxH4 auxH3 _ _ _; exact Iff.mpr on_iff ⟨Eq.trans (src_swap (Map.ob (lift s) X) (Map.ob (lift s) Y)) (Eq.symm (Eq.trans (Link.src_mul (l s X) (l s Y)) (Eq.trans (congrArg (fun x => x * Link.src (l s Y)) (src_l s X)) (congrArg (fun x => Map.ob (lift s) X * x) (src_l s Y))))), Eq.trans (tgt_swap (Map.ob (lift s) X) (Map.ob (lift s) Y)) (Eq.symm (Eq.trans (Link.src_mul (l s Y) (l s X)) (Eq.trans (congrArg (fun x => x * Link.src (l s X)) (src_l s Y)) (congrArg (fun x => Map.ob (lift s) Y * x) (src_l s X)))))⟩)); (focus (rename_i auxH8 auxH7 auxH6 auxH5 auxH4 auxH3 auxH2 _ _; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_comp (swap (Map.ob (lift s) X) (Map.ob (lift s) Y)) (split s X Y)) (src_split s X Y)) (Eq.symm (src_l s (X * Y))), Eq.trans (Eq.trans (tgt_comp (swap (Map.ob (lift s) X) (Map.ob (lift s) Y)) (split s X Y)) (tgt_swap (Map.ob (lift s) X) (Map.ob (lift s) Y))) (Eq.symm (Eq.trans (Link.src_mul (l s Y) (l s X)) (Eq.trans (congrArg (fun x => x * Link.src (l s X)) (src_l s Y)) (congrArg (fun x => Map.ob (lift s) Y * x) (src_l s X)))))⟩)); (focus (rename_i auxH8 auxH7 auxH6 auxH5 auxH4 auxH3 auxH2 _ _; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_comp (split s Y X) (Map.arr (lift s) (swap X Y))) (Eq.trans (Map.src_arr (lift s) (swap X Y)) (congrArg (fun x => (lift s).5 x) (src_swap X Y)))) (Eq.symm (src_l s (X * Y))), Eq.trans (Eq.trans (tgt_comp (split s Y X) (Map.arr (lift s) (swap X Y))) (tgt_split s Y X)) (Eq.symm (Eq.trans (Link.src_mul (l s Y) (l s X)) (Eq.trans (congrArg (fun x => x * Link.src (l s X)) (src_l s Y)) (congrArg (fun x => Map.ob (lift s) Y * x) (src_l s X)))))⟩)); with_reducible rfl))

theorem l_unit : (s.l 1).arr 1 s.lift.unit = F.unit := s.l_unit_aux
theorem l_split (d : F.Dom X) (e : F.Dom Y) :
    (s.l (X * Y)).arr (s.l X * s.l Y) (s.lift.split X Y) = F.split X Y :=
  s.l_split_aux d e

theorem monoidal_compare : s.compare.Monoidal where
  unit := by (focus (rewrite [compare_app, comp_unit, ← s.l_unit, Link.arr_iso, Link.iso_one]; rotate_left; (focus (rename_i auxH6 auxH5 auxH4 auxH3 auxH2 auxH1 auxH0; exact Eq.trans (Map.src_unit (lift s)) (Eq.symm (src_l s 1)))); (focus (rename_i auxH4 _ auxH2 _ auxH0; exact dom_one F)); with_reducible rfl))
  split _ _ d e := by
    (focus (rewrite [compare_app, compare_app, compare_app, comp_split,
      ← s.l_split d.1 e.1, Link.arr_iso, Link.iso_mul, comp_assoc,
      src_l, src_l]; rotate_left; (focus (rename_i auxH8 auxH7 auxH6 auxH5 auxH4 auxH3 auxH2 auxH1 auxH0; exact Eq.trans (Map.src_split (lift s) auxH1 auxH0) (Eq.symm (src_l s (auxH1 * auxH0))))); (focus (rename_i auxH8 auxH7 _ _ _ _ _ _ auxH0; exact Iff.mp (dom_lift s auxH0) (And.left (Iff.mp (comp_dom J (lift s) auxH0) e)))); (focus (rename_i auxH8 auxH7 _ _ _ _ _ auxH1 _; exact Iff.mp (dom_lift s auxH1) (And.left (Iff.mp (comp_dom J (lift s) auxH1) d)))); (focus (rename_i auxH8 auxH7 auxH6 _ auxH4 _ auxH2 auxH1 auxH0; exact dom_mul F (Iff.mp (dom_lift s auxH1) (And.left (Iff.mp (comp_dom J (lift s) auxH1) d))) (Iff.mp (dom_lift s auxH0) (And.left (Iff.mp (comp_dom J (lift s) auxH0) e))))); with_reducible rfl))

instance [C.Rectangle] [D.Rectangle] [E.Rectangle] [J.PP] [J.Embeds] [J.Rect]
    [F.PP] [F.Rect] : s.lift.Rect :=
  rect_of_comp _ J (by intros; (focus (rename_i auxH16 auxH15 _ _ _ _ _ _ _ _ _ _ _ _ _ auxH1 _; exact dom_lift_ob s auxH1))) (s.isIso_compare.rect s.respects_compare s.monoidal_compare)

end LiftData

end Conjectures.Bsd.SeedC03.Sheet.Map
end
end FromCatMapsLift

/- Cat.Maps.Quasi -/
noncomputable section FromCatMapsQuasi

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.Sheet.Map

open Arr Ob

variable {C D : Sheet} (F : C.Map D) [F.EssSurj]

def quasiData : D.idMap.LiftData F :=
  LiftData.ofExists fun X _ => EssSurj.ess_surj X

variable [F.Full] [F.Faithful]

abbrev quasi : D.Map C := F.quasiData.lift

end Conjectures.Bsd.SeedC03.Sheet.Map

end
end
end FromCatMapsQuasi
