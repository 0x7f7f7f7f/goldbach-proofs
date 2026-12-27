import Conjectures.Bsd.W28P709RoomTask.RoomUltra.Replacement

/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
-/

noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.RadcomC09C10
open Conjectures.Bsd.RadcomC06Faithful (Monster)

open Conjectures.Bsd.SeedC10C13b

-- C09/Chart/Basic
section
namespace Conjectures.Bsd.SeedC10C13b

open Sheet Sheet.Ob Sheet.Arr

variable {G : Sheet}

namespace Chart

variable {S : Shell G} {c : Chart S ℝ} {A B : S.F} {X Y : G.Cut} {f : G.Arr}

namespace Law
variable (hc : c.Law)
include hc

theorem bot (a : S.Ok A) : c.Reg A ⊥ := (hc.law a).bot

theorem deg_bot (a : S.Ok A) : c.deg A ⊥ = 0 := (hc.law a).deg_bot

theorem inf (hx : c.Reg A X) (hy : c.Reg A Y) : c.Reg A (X ⊓ Y) :=
  (hc.law (hc.ok hx)).inf hx hy

theorem sup (hx : c.Reg A X) (hy : c.Reg A Y) : c.Reg A (X ⊔ Y) :=
  (hc.law (hc.ok hx)).sup hx hy

theorem supermod (hx : c.Reg A X) (hy : c.Reg A Y) :
    c.deg A X + c.deg A Y ≤ c.deg A (X ⊓ Y) + c.deg A (X ⊔ Y) :=
  (hc.law (hc.ok hx)).supermod hx hy

theorem box (hx : c.Reg A X) (hy : c.Reg B Y) :
    c.Reg (S.plus A B) ((S.η A).box (S.η B) X Y) :=
  (hc.reg_box_iff (hc.ok hx) (hc.ok hy) (hc.le hx) (hc.le hy)).mpr ⟨hx,hy⟩

theorem d_plus (a : S.Ok A) (b : S.Ok B) : c.d (S.plus A B) = c.d A + c.d B := by
  rw [d, S.eta_plus, ← box_full_full, hc.deg_box (hc.full a) (hc.full b)]
  rfl

theorem separate_left (a : S.Ok A) (b : S.Ok B) (hx : c.Reg (S.plus A B) X) :
    c.Reg A (((S.η A).inl (S.η B)).comap X) ∧
    c.Reg B (((S.η A).snd (S.η B)).map X) ∧
    c.deg (S.plus A B) X ≤ c.deg A (((S.η A).inl (S.η B)).comap X) +
      c.deg B (((S.η A).snd (S.η B)).map X) := by
  let U := ((S.η A).inl (S.η B)).comap X
  let V := ((S.η A).snd (S.η B)).map X
  let I := (S.η A).box (S.η B) (S.η A).full ⊥
  have le : X ≤ (Ob.plus (S.η A) (S.η B)).full := S.eta_plus A B ▸ hc.le hx
  have e : I ⊓ X = (S.η A).box (S.η B) U ⊥ := by
    rw [box_bot_right, map_comap, im_inl]
  have e' : I ⊔ X = (S.η A).box (S.η B) (S.η A).full V := by
    rw [box_full_left, comap_map, src_snd, inf_eq_left.mpr le, ker_snd]
  have h : c.Reg (S.plus A B) I := hc.box (hc.full a) (hc.bot b)
  have hu : c.Reg A U :=
    ((hc.reg_box_iff a b (comap_le_full ..) bot_le).mp (e ▸ hc.inf h hx)).1
  have hv : c.Reg B V :=
    ((hc.reg_box_iff a b le_rfl (map_le_full ..)).mp (e' ▸ hc.sup h hx)).2
  refine ⟨hu, hv, ?_⟩
  have d := hc.supermod h hx
  rw [e, e', hc.deg_box hu (hc.bot b), hc.deg_box (hc.full a) hv,
    hc.deg_box (hc.full a) (hc.bot b)] at d
  change c.deg _ _ ≤ c.deg A U + c.deg B V
  linear_combination d

theorem separate_right (a : S.Ok A) (b : S.Ok B) (hx : c.Reg (S.plus A B) X) :
    c.Reg A (((S.η A).fst (S.η B)).map X) ∧
    c.Reg B (((S.η A).inr (S.η B)).comap X) ∧
    c.deg (S.plus A B) X ≤ c.deg A (((S.η A).fst (S.η B)).map X) +
      c.deg B (((S.η A).inr (S.η B)).comap X) := by
  let U := ((S.η A).fst (S.η B)).map X
  let V := ((S.η A).inr (S.η B)).comap X
  let I := (S.η A).box (S.η B) ⊥ (S.η B).full
  have le : X ≤ (Ob.plus (S.η A) (S.η B)).full := S.eta_plus A B ▸ hc.le hx
  have e : I ⊓ X = (S.η A).box (S.η B) ⊥ V := by
    rw [box_bot_left, map_comap, im_inr]
  have e' : I ⊔ X = (S.η A).box (S.η B) U (S.η B).full := by
    rw [box_full_right, comap_map, src_fst, inf_eq_left.mpr le, ker_fst]
  have h : c.Reg (S.plus A B) I := hc.box (hc.bot a) (hc.full b)
  have hv : c.Reg B V :=
    ((hc.reg_box_iff a b bot_le (comap_le_full ..)).mp (e ▸ hc.inf h hx)).2
  have hu : c.Reg A U :=
    ((hc.reg_box_iff a b (map_le_full ..) le_rfl).mp (e' ▸ hc.sup h hx)).1
  refine ⟨hu, hv, ?_⟩
  have d := hc.supermod h hx
  rw [e, e', hc.deg_box (hc.bot a) hv, hc.deg_box hu (hc.full b),
    hc.deg_box (hc.bot a) (hc.full b)] at d
  change c.deg _ _ ≤ c.deg A U + c.deg B V
  linear_combination d

end Law

theorem deg_graph (c : Chart S ℝ) (A B) (f : G.Arr) :
    c.deg (S.plus A B) f.graph = c.d A - c.pole A B f :=
  (sub_sub_cancel _ _).symm

theorem Integral.deg_graph (hf : c.Integral A B f) :
    c.deg (S.plus A B) f.graph = c.d A := by
  rw [c.deg_graph, hf.pole_eq, sub_zero]

theorem Rational.integral_iff (hf : c.Rational A B f) :
    c.Integral A B f ↔ c.pole A B f = 0 :=
  ⟨Integral.pole_eq, (⟨hf, ·⟩)⟩

namespace Rational

variable (hf : c.Rational A B f) (hc : c.Law)
include hf hc

theorem deg_graph_le : c.deg (S.plus A B) f.graph ≤ c.d A := by
  have h := (hc.separate_right hf.ok_src hf.ok_tgt hf.reg).2.2
  rw [hf.on.isGraph.total, hf.on.isGraph.single, hc.deg_bot hf.ok_tgt, add_zero] at h
  exact h

theorem pole_nonneg : 0 ≤ c.pole A B f := sub_nonneg.mpr (hf.deg_graph_le hc)

theorem integral_of_nonpos (h : c.pole A B f ≤ 0) : c.Integral A B f :=
  ⟨hf, h.antisymm (hf.pole_nonneg hc)⟩

theorem integral_of_le (h : c.d A ≤ c.deg (S.plus A B) f.graph) :
    c.Integral A B f :=
  hf.integral_of_nonpos hc (sub_nonpos.mpr h)

theorem map (hx : c.Reg A X) : c.Reg B (f.map X) := by
  have h := hc.inf hf.reg (hc.box hx (hc.full hf.ok_tgt))
  rw [box_full_right] at h
  rw [f.map_via_graph, hf.on.src, hf.on.tgt]
  exact (hc.separate_left hf.ok_src hf.ok_tgt h).2.1

theorem comap (hy : c.Reg B Y) : c.Reg A (f.comap Y) := by
  have h := hc.inf hf.reg (hc.box (hc.full hf.ok_src) hy)
  rw [box_full_left] at h
  rw [f.comap_via_graph, hf.on.src, hf.on.tgt]
  exact (hc.separate_right hf.ok_src hf.ok_tgt h).1

theorem im : c.Reg B f.im :=
  (map_full hf.on.src) ▸ hf.map hc (hc.full hf.ok_src)

theorem ker : c.Reg A f.ker :=
  hf.comap hc (hc.bot hf.ok_tgt)

theorem deg_part (hx : c.Reg A X) :
    c.deg A X - c.pole A B f ≤ c.deg (S.plus A B)
      (f.graph ⊓ ((S.η A).fst (S.η B)).comap X) := by
  have h := hc.supermod hf.reg (hc.box hx (hc.full hf.ok_tgt))
  have e := comap_sup_map ((S.η A).fst (S.η B)) X f.graph
  rw [hf.on.isGraph.total, sup_eq_right.mpr (hc.le hx), comap_full (tgt_fst ..), src_fst,
    inf_eq_left.mpr hf.on.graph_le_full, sup_comm] at e
  rw [hc.deg_box hx (hc.full hf.ok_tgt), box_full_right, ← e,
    ← box_full_full, hc.deg_box (hc.full hf.ok_src) (hc.full hf.ok_tgt)] at h
  unfold pole d
  linear_combination h

theorem deg_le (hx : c.Reg A X) (hy : c.Reg B Y) :
    c.deg A X + c.deg B Y - c.pole A B f ≤
      c.deg A (X ⊓ f.comap Y) + c.deg B (f.map X ⊔ Y) := by
  let s := (S.η A).snd (S.η B)
  let p := (S.η A).fst (S.η B)
  let Gx := f.graph ⊓ p.comap X
  have hg : c.Reg (S.plus A B) Gx := by
    unfold Gx p
    rw [← box_full_right]
    exact hc.inf hf.reg (hc.box hx (hc.full hf.ok_tgt))
  have hy' : c.Reg (S.plus A B) (s.comap Y) := by
    unfold s
    rw [← box_full_left]
    exact hc.box (hc.full hf.ok_src) hy
  have proj : p.map (Gx ⊓ s.comap Y) = X ⊓ f.comap Y := by
    rw [inf_right_comm, map_inf_comap, f.comap_via_graph, hf.on.src, hf.on.tgt, inf_comm]
  have join : Gx ⊔ s.comap Y = s.comap (f.map X ⊔ Y) := by
    have le : Gx ≤ s.src.full := inf_le_left.trans hf.on.graph_le_full
    have e : f.map X = s.map Gx := by rw [f.map_via_graph, hf.on.src, hf.on.tgt]
    rw [sup_comm (f.map X), e, comap_sup_map, inf_eq_left.mpr le, sup_comm]
  have sec : ((S.η A).inr (S.η B)).comap (Gx ⊓ s.comap Y) = ⊥ := by
    rw [comap_inf, comap_inf, hf.on.isGraph.single, bot_inf_eq, bot_inf_eq]
  have H := hc.supermod hg hy'
  have e {Z} (hz : c.Reg B Z) :
      c.deg (S.plus A B) (s.comap Z) = c.d A + c.deg B Z := by
    unfold s
    rw [← box_full_left, hc.deg_box (hc.full hf.ok_src) hz]
    rfl
  rw [join, e hy, e (hc.sup (hf.map hc hx) hy)] at H
  have H' := (hc.separate_right hf.ok_src hf.ok_tgt (hc.inf hg hy')).2.2
  rw [sec, hc.deg_bot hf.ok_tgt, proj] at H'
  linear_combination H + H' + hf.deg_part hc hx

theorem deg_map (hx : c.Reg A X) :
    c.deg A X - c.pole A B f ≤ c.deg A (X ⊓ f.ker) + c.deg B (f.map X) := by
  have h := hf.deg_le hc hx (hc.bot hf.ok_tgt)
  rwa [hc.deg_bot hf.ok_tgt, add_zero, sup_bot_eq] at h

theorem deg_map_mono (hm : f.Mono) (hx : c.Reg A X) :
    c.deg A X - c.pole A B f ≤ c.deg B (f.map X) := by
  have h := hf.deg_map hc hx
  rwa [hm.ker, inf_bot_eq, hc.deg_bot hf.ok_src, zero_add] at h

theorem deg_comap (hy : c.Reg B Y) :
    c.d A + c.deg B Y - c.pole A B f ≤ c.deg A (f.comap Y) + c.deg B (f.im ⊔ Y) := by
  have h := hf.deg_le hc (hc.full hf.ok_src) hy
  rwa [map_full hf.on.src, inf_eq_right.mpr (hc.le (hf.comap hc hy))] at h

theorem deg_ker_im_ge :
    c.d A - c.pole A B f ≤ c.deg A f.ker + c.deg B f.im := by
  have h := hf.deg_map hc (hc.full hf.ok_src)
  rwa [map_full hf.on.src, inf_eq_right.mpr (hc.le (hf.ker hc))] at h

end Rational

namespace Integral

variable (hf : c.Integral A B f) (hc : c.Law)
include hf hc

theorem deg_le (hx : c.Reg A X) (hy : c.Reg B Y) :
    c.deg A X + c.deg B Y ≤
      c.deg A (X ⊓ f.comap Y) + c.deg B (f.map X ⊔ Y) := by
  simpa only [hf.pole_eq, sub_zero] using hf.toRational.deg_le hc hx hy

theorem deg_map (hx : c.Reg A X) :
    c.deg A X ≤ c.deg A (X ⊓ f.ker) + c.deg B (f.map X) := by
  simpa only [hf.pole_eq, sub_zero] using hf.toRational.deg_map hc hx

theorem deg_map_mono (hm : f.Mono) (hx : c.Reg A X) :
    c.deg A X ≤ c.deg B (f.map X) := by
  simpa only [hf.pole_eq, sub_zero] using hf.toRational.deg_map_mono hc hm hx

theorem deg_comap (hy : c.Reg B Y) :
    c.d A + c.deg B Y ≤ c.deg A (f.comap Y) + c.deg B (f.im ⊔ Y) := by
  simpa only [hf.pole_eq, sub_zero] using hf.toRational.deg_comap hc hy

theorem deg_ker_im_ge :
    c.d A ≤ c.deg A f.ker + c.deg B f.im := by
  simpa only [hf.pole_eq, sub_zero] using hf.toRational.deg_ker_im_ge hc

theorem deg_im_mono (hm : f.Mono) : c.d A ≤ c.deg B f.im :=
  map_full hf.on.src ▸ hf.deg_map_mono hc hm (hc.full hf.ok_src)

theorem d_le (hi : f.Iso) : c.d A ≤ c.d B := by
  have h := hf.deg_im_mono hc hi.mono
  rwa [hi.epi.im, hf.on.tgt] at h

theorem tight_of_le (h : c.deg A f.ker + c.deg B f.im ≤ c.d A) :
    c.Tight A B f :=
  ⟨hf, h.antisymm (hf.deg_ker_im_ge hc)⟩

theorem tight_mono (hm : f.Mono) (h : c.deg B f.im ≤ c.d A) :
    c.Tight A B f := by
  apply hf.tight_of_le hc
  rwa [hm.ker, hc.deg_bot hf.ok_src, zero_add]

theorem tight_epi (he : f.Epi) (h : c.deg A f.ker + c.d B ≤ c.d A) :
    c.Tight A B f := by
  apply hf.tight_of_le hc
  rwa [he.im, hf.on.tgt]

theorem isom (hi : f.Iso) (h : c.d B ≤ c.d A) :
    c.Isom A B f := by
  refine ⟨hf.tight_mono hc hi.mono ?_, hi⟩
  rwa [hi.epi.im, hf.on.tgt]

end Integral

namespace Tight

variable (hf : c.Tight A B f) (hc : c.Law)
include hf hc

theorem deg_comap (hy : c.Reg B Y) (le : Y ≤ f.im) :
    c.deg A (f.comap Y) = c.deg A f.ker + c.deg B Y := by
  refine le_antisymm ?_ ?_
  · have h := hf.toIntegral.deg_map hc (hf.comap hc hy)
    rwa [map_comap_of_le le, inf_eq_right.mpr (ker_le_comap ..)] at h
  · have h := hf.toIntegral.deg_comap hc hy
    rw [sup_eq_left.mpr le, ← hf.deg_ker_im] at h
    linear_combination h

theorem deg_comap_epi (he : f.Epi) (hy : c.Reg B Y) :
    c.deg A (f.comap Y) = c.deg A f.ker + c.deg B Y :=
  hf.deg_comap hc hy (by rw [he.im, hf.on.tgt]; exact hc.le hy)

theorem deg_map (hx : c.Reg A X) (le : f.ker ≤ X) :
    c.deg B (f.map X) = c.deg A X - c.deg A f.ker := by
  have h := hf.deg_comap hc (hf.map hc hx) (map_le_im ..)
  rw [comap_map_of_le le (hf.on.src.symm ▸ hc.le hx)] at h
  exact (sub_eq_of_eq_add' h).symm

theorem deg_map_mono (hm : f.Mono) (hx : c.Reg A X) :
    c.deg B (f.map X) = c.deg A X := by
  rw [hf.deg_map hc hx (hm.ker.symm ▸ bot_le), hm.ker, hc.deg_bot hf.ok_src, sub_zero]

theorem deg_im_mono (hm : f.Mono) : c.deg B f.im = c.d A := by
  have h := hf.deg_ker_im
  rwa [hm.ker, hc.deg_bot hf.ok_src, zero_add] at h

omit hc in
theorem deg_ker_epi (he : f.Epi) : c.deg A f.ker = c.d A - c.d B := by
  have h := hf.deg_ker_im
  rw [he.im, hf.on.tgt] at h
  exact eq_sub_of_add_eq h

end Tight

namespace Rational

variable (hf : c.Rational A B f) (hc : c.Law)
include hf hc

theorem reg_map_iff (lo : f.ker ≤ X) (hi : X ≤ (S.η A).full) :
    c.Reg B (f.map X) ↔ c.Reg A X :=
  ⟨fun h => comap_map_of_le lo (hf.on.src.symm ▸ hi) ▸ hf.comap hc h, hf.map hc⟩

theorem reg_map_mono (hm : f.Mono) (hi : X ≤ (S.η A).full) :
    c.Reg B (f.map X) ↔ c.Reg A X :=
  hf.reg_map_iff hc (hm.ker.symm ▸ bot_le) hi

theorem reg_comap_iff (hi : Y ≤ f.im) :
    c.Reg A (f.comap Y) ↔ c.Reg B Y :=
  ⟨fun h => map_comap_of_le hi ▸ hf.map hc h, hf.comap hc⟩

theorem reg_comap_epi (he : f.Epi) (hi : Y ≤ (S.η B).full) :
    c.Reg A (f.comap Y) ↔ c.Reg B Y :=
  hf.reg_comap_iff hc (by rw [he.im, hf.on.tgt]; exact hi)

end Rational

namespace Isom

variable (hf : c.Isom A B f) (hc : c.Law)
include hf hc

theorem deg_map (hx : c.Reg A X) :
    c.deg B (f.map X) = c.deg A X :=
  hf.deg_map_mono hc hf.iso.mono hx

theorem deg_comap (hy : c.Reg B Y) :
    c.deg A (f.comap Y) = c.deg B Y := by
  rw [hf.deg_comap_epi hc hf.iso.epi hy, hf.iso.mono.ker,
    hc.deg_bot hf.ok_src, zero_add]

theorem d_eq : c.d B = c.d A := by
  have h := hf.deg_im_mono hc hf.iso.mono
  rwa [hf.iso.epi.im, hf.on.tgt] at h

theorem toMatch : c.Match A B f :=
  ⟨hf.ok_src, hf.ok_tgt, hf.on, hf.iso,
    fun h => (hf.reg_map_mono hc hf.iso.mono h).symm, hf.deg_map hc⟩

end Isom

namespace Corr

variable {T R : Shell G} {e : Chart T ℝ} {e' : Chart R ℝ} {D : T.F} {E : R.F}
  (hf : c.Corr e A D f)
include hf

theorem map (hc : c.Law) (hx : c.Reg A X) :
    e.Reg D (f.map X) :=
  (hf.iff (hc.le hx)).mp hx

theorem reg_comap_iff (hy : Y ≤ (T.η D).full) :
    c.Reg A (f.comap Y) ↔ e.Reg D Y := by
  rw [hf.iff (hf.on.src ▸ comap_le_full ..),
    map_comap_of_le (by rw [hf.iso.epi.im, hf.on.tgt]; exact hy)]

theorem comap (he : e.Law) (hy : e.Reg D Y) :
    c.Reg A (f.comap Y) :=
  (hf.reg_comap_iff (he.le hy)).mpr hy

theorem deg_comap (he : e.Law) (hy : e.Reg D Y) :
    c.deg A (f.comap Y) = e.deg D Y := by
  rw [← hf.eq (hf.comap he hy),
    map_comap_of_le (by rw [hf.iso.epi.im, hf.on.tgt]; exact he.le hy)]

theorem d_eq (hc : c.Law) : e.d D = c.d A := by
  have h := hf.eq (hc.full hf.ok_src)
  rwa [map_full hf.on.src, hf.iso.epi.im, hf.on.tgt] at h

theorem inv (he : e.Law) : e.Corr c D A f.inv := by
  have := hf.on
  refine ⟨hf.ok_tgt, hf.ok_src, ⟨(src_inv _).trans hf.on.tgt,(tgt_inv _).trans hf.on.src⟩, hf.iso.inv, ?_, ?_⟩
  · intro Y hy
    rw [hf.iso.map_inv, hf.reg_comap_iff hy]
  · intro Y hy
    rw [hf.iso.map_inv, hf.deg_comap he hy]

theorem trans (hc : c.Law) {g} (hg : e.Corr e' D E g) :
    c.Corr e' A E (Arr.comp g f) := by
  have := hf.on
  have := hg.on
  refine ⟨hf.ok_src, hg.ok_tgt, hg.on.comp hf.on, hg.iso.comp hf.iso (hf.on.tgt.trans hg.on.src.symm), ?_, ?_⟩
  · intro X hx
    rw [map_comp, ← hg.iff (by rw [← hf.on.tgt]; exact map_le_full ..), hf.iff hx]
  · intro X hx
    rw [map_comp, hg.eq (hf.map hc hx), hf.eq hx]

end Corr

theorem Law.isom_id (hc : c.Law) (a : S.Ok A) : c.Isom A A (S.η A).id :=
  (hc.integral_id a).isom hc (iso_id _) le_rfl

theorem Law.match_id (hc : c.Law) (a : S.Ok A) : c.Match A A (S.η A).id :=
  (hc.isom_id a).toMatch hc

section Id

variable {T : Shell G} {e : Chart T ℝ} {D : T.F} {Z : G.Ob}

theorem Law.corr_id (hc : c.Law) (a : S.Ok A) (d : T.Ok D)
    (hz : S.η A = Z) (hz' : T.η D = Z)
    (hs : (c.D A).Same (e.D D)) :
    c.Corr e A D Z.id := by
  subst Z
  refine ⟨a, d, ⟨rfl,hz'.symm⟩, iso_id _, ?_, ?_⟩
  · intro X hx
    rw [map_id, inf_eq_left.mpr hx]
    exact hs.iff _
  · intro X hx
    rw [map_id, inf_eq_left.mpr (hc.le hx)]
    exact (hs.eq hx).symm

theorem Corr.same (h : c.Corr e A D Z.id) (hc : c.Law) (he : e.Law) :
    (c.D A).Same (e.D D) := by
  have sz : Z = S.η A := h.on.src
  have tz : Z = T.η D := h.on.tgt
  refine ⟨fun X => ⟨fun hx => ?_, fun hx => ?_⟩, fun {X} hx => ?_⟩
  · have m := h.map hc hx
    rwa [map_id, sz, inf_eq_left.mpr (hc.le hx)] at m
  · have m := h.comap he hx
    rwa [comap_id, tz, inf_eq_left.mpr (he.le hx)] at m
  · have m := (h.eq hx).symm
    rwa [map_id, sz, inf_eq_left.mpr (hc.le hx)] at m

theorem Isom.same (h : c.Isom A B Z.id) (hc : c.Law) :
    (c.D A).Same (c.D B) :=
  (h.toMatch hc).same hc hc

end Id

end Chart
end Conjectures.Bsd.SeedC10C13b
end

-- C09/Chart/Graph
section
namespace Conjectures.Bsd.SeedC10C13b.Chart
open Sheet Sheet.Ob Sheet.Arr

variable {G : Sheet}

namespace Triple

variable (A B C : G.Ob) {f g : G.Arr} {x y z : G.El}

def zip (x y z : G.El) : G.El := (Ob.plus A B).zip C (A.zip B x y) z

lemma zip_mem (x y z) : zip A B C x y z ∈ (Ob.plus (Ob.plus A B) C).full :=
  Ob.zip_mem ..

lemma zip_zero : zip A B C 0 0 0 = 0 := by
  rw [zip, zip_zero_zero, zip_zero_zero]

lemma zip_add (x y z x' y' z') :
    zip A B C (x+x') (y+y') (z+z') = zip A B C x y z + zip A B C x' y' z' := by
  rw [zip, Ob.zip_add, Ob.zip_add]; rfl

lemma exists_zip {a} (ha : a ∈ (Ob.plus (Ob.plus A B) C).full) :
    ∃ x ∈ A.full, ∃ y ∈ B.full, ∃ z ∈ C.full, zip A B C x y z = a := by
  obtain ⟨b,hb,z,hz,rfl⟩ := Ob.exists_zip ha
  obtain ⟨x,hx,y,hy,rfl⟩ := Ob.exists_zip hb
  exact ⟨x,hx,y,hy,z,hz,rfl⟩

private lemma assocZip (x y z : G.El) :
    A.plusAssoc B C ((A.plus B).zip C (A.zip B x y) z) =
      A.zip (B.plus C) x (B.zip C y z) := plusAssoc_zip ..

def ac : G.Arr :=
  Arr.comp (A.plusAssoc C B).inv (Arr.comp (HasPlus.plus A.id (B.plusSwap C)) (A.plusAssoc B C))

lemma src_ac : (ac A B C).src = Ob.plus (Ob.plus A B) C := by unfold ac; rfl
lemma tgt_ac : (ac A B C).tgt = Ob.plus (Ob.plus A C) B := by rw [ac,tgt_comp,tgt_inv]; rfl

lemma ac_zip (x y z) : ac A B C (zip A B C x y z) = zip A C B x z y := by
  rw [ac, comp_apply, comp_apply, zip, ← hp_ob_eq A B, plusAssoc_zip,
    plus_zip, tgt_id, tgt_plusSwap, plusSwap_zip, zip_id_left,
    inv_plusAssoc_zip]
  all_goals rfl

def abG (f : G.Arr) : G.Cut :=
  (Ob.plus A B).box C f.graph C.full

def acG (f : G.Arr) (U : G.Cut) : G.Cut :=
  (ac A B C).comap ((Ob.plus A C).box B f.graph U)

def bcG (f : G.Arr) (U : G.Cut) : G.Cut :=
  (A.plusAssoc B C).comap (A.box (Ob.plus B C) U f.graph)

lemma ab_le (f) : abG A B C f ≤ (Ob.plus (Ob.plus A B) C).full := box_le_full ..

lemma ac_le (f U) : acG A B C f U ≤ (Ob.plus (Ob.plus A B) C).full := by
  unfold acG; exact (src_ac A B C) ▸ comap_le_full ..

lemma bc_le (f U) : bcG A B C f U ≤ (Ob.plus (Ob.plus A B) C).full :=
  comap_le_full (A.plusAssoc B C) _

lemma mem_ab (hf : Arr.On f A B) (hy : y ∈ B.full) (hz : z ∈ C.full) :
    zip A B C x y z ∈ abG A B C f ↔ f x = y := by
  rw [zip, abG, zip_mem_box (Ob.zip_mem ..) hz, and_iff_left hz,
    hf.zip_mem_graph hy]

lemma mem_ac (hf : Arr.On f A C) {U} (hy : y ∈ B.full) (hz : z ∈ C.full) :
    zip A B C x y z ∈ acG A B C f U ↔ f x = z ∧ y ∈ U := by
  rw [acG, mem_comap, src_ac, and_iff_right (zip_mem ..), ac_zip, zip,
    zip_mem_box (Ob.zip_mem ..) hy, hf.zip_mem_graph hz]

lemma mem_bc (hf : Arr.On f B C) {U} (hx : x ∈ A.full) (hz : z ∈ C.full) :
    zip A B C x y z ∈ bcG A B C f U ↔ x ∈ U ∧ f y = z := by
  rw [bcG, mem_comap, show (A.plusAssoc B C).src = Ob.plus (Ob.plus A B) C from rfl, and_iff_right (zip_mem ..), zip,
    assocZip, zip_mem_box hx (Ob.zip_mem ..), hf.zip_mem_graph hz]

lemma sup_ab (hf : Arr.On f A B) {U : G.Cut} (hu : U ≤ (Ob.plus (Ob.plus A B) C).full)
    (h : ∀ x ∈ A.full, ∀ y ∈ B.full, ∃ z ∈ C.full, zip A B C x y z ∈ U) :
    abG A B C f ⊔ U = (Ob.plus (Ob.plus A B) C).full := by
  refine le_antisymm (sup_le (ab_le ..) hu) (fun a ha => ?_)
  obtain ⟨x,hx,y,hy,z,hz,rfl⟩ := exists_zip A B C ha
  obtain ⟨t,ht,hw⟩ := h x hx y hy
  refine Cut.mem_sup.mpr ⟨zip A B C 0 0 (z-t), ?_, _, hw, ?_⟩
  · exact (mem_ab A B C hf B.full.zero_mem (C.full.sub_mem hz ht)).mpr (map_zero _)
  · rw [← zip_add, zero_add, zero_add, sub_add_cancel]

lemma sup_pair (hf : Arr.On f A B) (hg : Arr.On g A C) :
    abG A B C f ⊔ acG A B C g B.full = (Ob.plus (Ob.plus A B) C).full :=
  sup_ab A B C hf (ac_le ..) fun x _ _ hy =>
    ⟨_, hg.apply_mem x, (mem_ac A B C hg hy (hg.apply_mem x)).mpr ⟨rfl, hy⟩⟩

lemma inf_pair (hf : Arr.On f A B) (hg : Arr.On g A C) :
    abG A B C f ⊓ acG A B C g B.full =
      (A.plusAssoc B C).comap (f.pair g).graph := by
  apply Cut.ext_zip (inf_le_left.trans (ab_le ..)) (comap_le_full (A.plusAssoc B C) _)
  intro a ha z hz
  obtain ⟨x,-,y,hy,rfl⟩ := Ob.exists_zip ha
  rw [Cut.mem_inf, mem_comap, show (A.plusAssoc B C).src = Ob.plus (Ob.plus A B) C from rfl, and_iff_right (Ob.zip_mem ..),
    assocZip, ← hp_ob_eq B C, (hf.pair hg).zip_mem_graph (Ob.zip_mem ..), hf.pair_apply hg,
    zip_eq_iff (hf.apply_mem x) (hg.apply_mem x) hy hz, ← zip,
    mem_ab _ _ _ hf hy hz, mem_ac _ _ _ hg hy hz, and_iff_left hy]

lemma sup_comp (hf : Arr.On f A B) (hg : Arr.On g B C) :
    abG A B C f ⊔ bcG A B C g A.full = (Ob.plus (Ob.plus A B) C).full :=
  sup_ab A B C hf (bc_le ..) fun _ hx y _ =>
    ⟨_, hg.apply_mem y, (mem_bc A B C hg hx (hg.apply_mem y)).mpr ⟨hx, rfl⟩⟩

lemma proj_comp (hf : Arr.On f A B) (hg : Arr.On g B C) :
    ((Ob.plus A C).fst B).map ((ac A B C).map (abG A B C f ⊓ bcG A B C g A.full)) =
      (Arr.comp g f).graph := by
  apply le_antisymm
  · rintro _ ⟨_, ⟨a, h, rfl⟩, rfl⟩
    obtain ⟨h₁,h₂⟩ := Cut.mem_inf.mp h
    obtain ⟨x,hx,y,hy,z,hz,rfl⟩ := exists_zip A B C (ab_le A B C f h₁)
    rw [ac_zip, zip, fst_zip, id_zip, (hg.comp hf).zip_mem_graph hz, comp_apply]
    rw [mem_ab _ _ _ hf hy hz] at h₁
    rw [mem_bc _ _ _ hg hx hz] at h₂
    exact h₁.symm ▸ h₂.2
  · intro a ha
    obtain ⟨x,hx,z,hz,rfl⟩ := Ob.exists_zip ((hg.comp hf).graph_le_full ha)
    rw [(hg.comp hf).zip_mem_graph hz, comp_apply] at ha
    refine ⟨_, ⟨zip A B C x (f x) z, ⟨?_, ?_⟩, rfl⟩, ?_⟩
    · exact (mem_ab A B C hf (hf.apply_mem _) hz).mpr rfl
    · exact (mem_bc A B C hg hx hz).mpr ⟨hx, ha⟩
    · rw [ac_zip, zip, fst_zip, id_zip]

lemma sec_comp (hf : Arr.On f A B) (g) :
    ((Ob.plus A C).inr B).comap ((ac A B C).map (abG A B C f ⊓ bcG A B C g A.full)) = ⊥ := by
  apply bot_unique
  rintro y ⟨hy, a, h, e⟩
  obtain ⟨h₁,-⟩ := Cut.mem_inf.mp h
  obtain ⟨x,hx,b,hb,z,hz,rfl⟩ := exists_zip A B C (ab_le A B C f h₁)
  rw [ac_zip, zip, ← zip_zero_left,
    zip_eq_iff (Ob.zip_mem ..) hb (Cut.zero_mem _) hy, zip_eq_zero_iff hx hz] at e
  rw [mem_ab _ _ _ hf hb hz, e.1.1, map_zero, e.2] at h₁
  exact h₁.symm

lemma inf_copair (hf : Arr.On f A C) (hg : Arr.On g B C) :
    acG A B C f ⊥ ⊓ bcG A B C g ⊥ = ⊥ := by
  apply bot_unique
  intro a h
  obtain ⟨h₁,h₂⟩ := Cut.mem_inf.mp h
  obtain ⟨x,hx,y,hy,z,hz,rfl⟩ := exists_zip A B C (ac_le _ _ _ _ _ h₁)
  rw [mem_ac _ _ _ hf hy hz, Cut.mem_bot] at h₁
  rw [mem_bc _ _ _ hg hx hz, Cut.mem_bot] at h₂
  rw [← h₁.1, h₂.1, h₁.2, map_zero, zip_zero]
  exact Cut.zero_mem _

lemma sup_copair (hf : Arr.On f A C) (hg : Arr.On g B C) :
    acG A B C f ⊥ ⊔ bcG A B C g ⊥ = (f.copair g).graph := by
  have e {x y z} (hz : z ∈ C.full) :
      zip A B C x y z ∈ (f.copair g).graph ↔ f x + g y = z := by
    rw [zip, ← hp_ob_eq A B, (hf.copair hg).zip_mem_graph hz, copair_zip hf.src hg.src (hf.tgt.trans hg.tgt.symm)]
  refine le_antisymm (sup_le ?_ ?_) ?_
  · intro a ha
    obtain ⟨x,-,y,hy,z,hz,rfl⟩ := exists_zip A B C (ac_le _ _ _ _ _ ha)
    rw [mem_ac _ _ _ hf hy hz, Cut.mem_bot] at ha
    rw [e hz, ha.1, ha.2, map_zero, add_zero]
  · intro a ha
    obtain ⟨x,hx,y,-,z,hz,rfl⟩ := exists_zip A B C (bc_le _ _ _ _ _ ha)
    rw [mem_bc _ _ _ hg hx hz, Cut.mem_bot] at ha
    rw [e hz, ha.2, ha.1, map_zero, zero_add]
  · intro a ha
    obtain ⟨x,-,y,-,z,hz,rfl⟩ := exists_zip A B C ((hf.copair hg).graph_le_full ha)
    rw [e hz] at ha
    refine Cut.mem_sup.mpr ⟨zip A B C x 0 (f x), ?_, zip A B C 0 y (g y), ?_, ?_⟩
    · rw [mem_ac _ _ _ hf B.full.zero_mem (hf.apply_mem _)]
      exact ⟨rfl, Cut.zero_mem _⟩
    · rw [mem_bc _ _ _ hg A.full.zero_mem (hg.apply_mem _)]
      exact ⟨Cut.zero_mem _, rfl⟩
    · rw [← zip_add, add_zero, zero_add, ha]

end Triple

variable {S : Shell G} {c : Chart S ℝ} {A B C : S.F} {f g : G.Arr}

open Triple (ac abG acG bcG)

namespace Law
variable (hc : c.Law)

def triple (S : Shell G) (A B C : S.F) : S.F := S.plus (S.plus A B) C

include hc

lemma match_ac (a : S.Ok A) (b : S.Ok B) (z : S.Ok C) :
    c.Match (triple S A B C) (triple S A C B) (ac (S.η A) (S.η B) (S.η C)) :=
  ((hc.match_assoc a b z).trans hc (hc.match_swap23 a b z)).trans hc
    ((hc.match_assoc a z b).inv hc)

lemma box_reads {L R : G.Ob} {X Y : G.Cut} (hL : S.η A = L) (hR : S.η B = R)
    (hx : c.Reg A X) (hy : c.Reg B Y) :
    c.Reg (S.plus A B) (L.box R X Y) ∧
    c.deg (S.plus A B) (L.box R X Y) = c.deg A X + c.deg B Y := by
  subst L R
  exact ⟨hc.box hx hy, hc.deg_box hx hy⟩

lemma ab_reads (hf : c.Rational A B f) (z : S.Ok C) :
    c.Reg (triple S A B C) (abG (S.η A) (S.η B) (S.η C) f) ∧
    c.deg (triple S A B C) (abG (S.η A) (S.η B) (S.η C) f) =
      c.d A - c.pole A B f + c.d C := by
  obtain ⟨h,e⟩ := hc.box_reads (S.eta_plus ..) rfl hf.reg (hc.full z)
  rw [c.deg_graph] at e
  exact ⟨h,e⟩

lemma ac_reads {U} (hf : c.Rational A C f) (hu : c.Reg B U) :
    c.Reg (triple S A B C) (acG (S.η A) (S.η B) (S.η C) f U) ∧
    c.deg (triple S A B C) (acG (S.η A) (S.η B) (S.η C) f U) =
      c.d A - c.pole A C f + c.deg B U := by
  obtain ⟨h,e⟩ := hc.box_reads (S.eta_plus ..) rfl hf.reg hu
  rw [c.deg_graph] at e
  have m := hc.match_ac hf.ok_src (hc.ok hu) hf.ok_tgt
  exact ⟨m.comap hc h, (m.deg_comap hc h).trans e⟩

lemma bc_reads {U} (hf : c.Rational B C f) (hu : c.Reg A U) :
    c.Reg (triple S A B C) (bcG (S.η A) (S.η B) (S.η C) f U) ∧
    c.deg (triple S A B C) (bcG (S.η A) (S.η B) (S.η C) f U) =
      c.deg A U + (c.d B - c.pole B C f) := by
  obtain ⟨h,e⟩ := hc.box_reads rfl (S.eta_plus ..) hu hf.reg
  rw [c.deg_graph] at e
  have m := hc.match_assoc (hc.ok hu) hf.ok_src hf.ok_tgt
  exact ⟨m.comap hc h, (m.deg_comap hc h).trans e⟩

lemma deg_triple (a : S.Ok A) (b : S.Ok B) (z : S.Ok C) :
    c.deg (triple S A B C) (Ob.plus (Ob.plus (S.η A) (S.η B)) (S.η C)).full =
      c.d A + c.d B + c.d C := by
  rw [triple, ← S.eta_plus A B, ← S.eta_plus, ← d,
    hc.d_plus (S.ok_plus a b) z, hc.d_plus a b]

end Law

namespace Rational

lemma copair_aux (hc : c.Law) (hf : c.Rational A C f) (hg : c.Rational B C g) :
    c.Rational (S.plus A B) C (f.copair g) ∧
    c.pole (S.plus A B) C (f.copair g) ≤ c.pole A C f + c.pole B C g := by
  obtain ⟨hx,ex⟩ := hc.ac_reads hf (hc.bot hg.ok_src)
  obtain ⟨hy,ey⟩ := hc.bc_reads hg (hc.bot hf.ok_src)
  have ab := S.ok_plus hf.ok_src hg.ok_src
  constructor
  · refine ⟨ab, hf.ok_tgt, ?_, ?_⟩
    · rw [S.eta_plus]
      exact hf.on.copair hg.on
    · rw [← Triple.sup_copair _ _ _ hf.on hg.on]
      exact hc.sup hx hy
  · have h := hc.supermod hx hy
    rw [ex, ey, hc.deg_bot hf.ok_src, hc.deg_bot hg.ok_src,
      Triple.inf_copair _ _ _ hf.on hg.on, hc.deg_bot (hc.ok hx),
      Triple.sup_copair _ _ _ hf.on hg.on, Law.triple, c.deg_graph,
      hc.d_plus hf.ok_src hg.ok_src] at h
    linear_combination h

lemma pair_aux (hc : c.Law) (hf : c.Rational A B f) (hg : c.Rational A C g) :
    c.Rational A (S.plus B C) (f.pair g) ∧
    c.pole A (S.plus B C) (f.pair g) ≤ c.pole A B f + c.pole A C g := by
  obtain ⟨hx,ex⟩ := hc.ab_reads hf hg.ok_tgt
  obtain ⟨hy,ey⟩ := hc.ac_reads hg (hc.full hf.ok_tgt)
  have on : Arr.On (f.pair g) (S.η A) (S.η (S.plus B C)) := by
    rw [S.eta_plus]
    exact hf.on.pair hg.on
  have m := hc.match_assoc hf.ok_src hf.ok_tgt hg.ok_tgt
  have reg : c.Reg (S.plus A (S.plus B C)) (f.pair g).graph := by
    apply (m.reg_comap_iff (by rw [S.eta_plus]; exact on.graph_le_full)).mp
    rw [← Triple.inf_pair _ _ _ hf.on hg.on]
    exact hc.inf hx hy
  refine ⟨⟨hf.ok_src, S.ok_plus hf.ok_tgt hg.ok_tgt, on, reg⟩, ?_⟩
  have h := hc.supermod hx hy
  rw [ex, ey, ← d, Triple.sup_pair _ _ _ hf.on hg.on,
    hc.deg_triple hf.ok_src hf.ok_tgt hg.ok_tgt,
    Triple.inf_pair _ _ _ hf.on hg.on, Law.triple, m.deg_comap hc reg, c.deg_graph] at h
  linear_combination h

lemma comp_aux (hc : c.Law) (hf : c.Rational A B f) (hg : c.Rational B C g) :
    c.Rational A C (Arr.comp g f) ∧ c.pole A C (Arr.comp g f) ≤ c.pole A B f + c.pole B C g := by
  obtain ⟨hx,ex⟩ := hc.ab_reads hf hg.ok_tgt
  obtain ⟨hy,ey⟩ := hc.bc_reads hg (hc.full hf.ok_src)
  have hi := hc.inf hx hy
  have h := hc.supermod hx hy
  rw [ex, ey, ← d, Triple.sup_comp _ _ _ hf.on hg.on,
    hc.deg_triple hf.ok_src hf.ok_tgt hg.ok_tgt] at h
  have m := hc.match_ac hf.ok_src hf.ok_tgt hg.ok_tgt
  have j := hc.separate_right (S.ok_plus hf.ok_src hg.ok_tgt) hf.ok_tgt (m.map hc hi)
  rw [S.eta_plus, Triple.proj_comp _ _ _ hf.on hg.on,
    Triple.sec_comp _ _ _ hf.on,
    c.deg_graph, hc.deg_bot hf.ok_tgt] at j
  refine ⟨⟨hf.ok_src, hg.ok_tgt, hg.on.comp hf.on, j.1⟩, ?_⟩
  rw [← m.eq hi, Law.triple] at h
  linear_combination h + j.2.2

theorem pair (hf : c.Rational A B f) (hc : c.Law) (hg : c.Rational A C g) :
    c.Rational A (S.plus B C) (f.pair g) :=
  (pair_aux hc hf hg).1

theorem pole_pair (hf : c.Rational A B f) (hc : c.Law) (hg : c.Rational A C g) :
    c.pole A (S.plus B C) (f.pair g) ≤ c.pole A B f + c.pole A C g :=
  (pair_aux hc hf hg).2

theorem copair (hf : c.Rational A C f) (hc : c.Law) (hg : c.Rational B C g) :
    c.Rational (S.plus A B) C (f.copair g) :=
  (copair_aux hc hf hg).1

theorem pole_copair (hf : c.Rational A C f) (hc : c.Law) (hg : c.Rational B C g) :
    c.pole (S.plus A B) C (f.copair g) ≤ c.pole A C f + c.pole B C g :=
  (copair_aux hc hf hg).2

theorem comp (hg : c.Rational B C g) (hc : c.Law) (hf : c.Rational A B f) :
    c.Rational A C (Arr.comp g f) :=
  (comp_aux hc hf hg).1

theorem pole_comp (hg : c.Rational B C g) (hc : c.Law) (hf : c.Rational A B f) :
    c.pole A C (Arr.comp g f) ≤ c.pole A B f + c.pole B C g :=
  (comp_aux hc hf hg).2

end Rational

namespace Integral

theorem pair (hf : c.Integral A B f) (hc : c.Law) (hg : c.Integral A C g) :
    c.Integral A (S.plus B C) (f.pair g) := by
  obtain ⟨h, le⟩ := Rational.pair_aux hc hf.toRational hg.toRational
  apply h.integral_of_nonpos hc
  rwa [hf.pole_eq, hg.pole_eq, zero_add] at le

theorem copair (hf : c.Integral A C f) (hc : c.Law) (hg : c.Integral B C g) :
    c.Integral (S.plus A B) C (f.copair g) := by
  obtain ⟨h, le⟩ := Rational.copair_aux hc hf.toRational hg.toRational
  apply h.integral_of_nonpos hc
  rwa [hf.pole_eq, hg.pole_eq, zero_add] at le

theorem comp (hg : c.Integral B C g) (hc : c.Law) (hf : c.Integral A B f) :
    c.Integral A C (Arr.comp g f) := by
  obtain ⟨h, le⟩ := Rational.comp_aux hc hf.toRational hg.toRational
  apply h.integral_of_nonpos hc
  rwa [hf.pole_eq, hg.pole_eq, zero_add] at le

end Integral
end Conjectures.Bsd.SeedC10C13b.Chart
end

end
