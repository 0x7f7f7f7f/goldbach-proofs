import Conjectures.Bsd.W28P709RoomTask.RoomUltra.Calculus

/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
-/

noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.RadcomC09C10
open Conjectures.Bsd.RadcomC06Faithful (Monster)

open Conjectures.Bsd.SeedC10C13b

-- Cat/Structural/Shear
section
namespace Conjectures.Bsd.SeedC03.Sheet.Arr
open Ob

variable {C : Sheet} {X Y : C.Ob} {f : C.Arr}

def shear (f : C.Arr) : C.Arr :=
  (f.src.fst f.tgt).pair (f.copair f.tgt.id)

@[simp] theorem src_shear (f : C.Arr) : f.shear.src = Ob.plus f.src f.tgt := rfl
@[simp] theorem tgt_shear (f : C.Arr) : f.shear.tgt = Ob.plus f.src f.tgt := rfl

theorem On.shear (hf : Arr.On f X Y) :
    Arr.On f.shear (Ob.plus X Y) (Ob.plus X Y) := by simp [on_iff,hf.src,hf.tgt]

theorem shear_zip (f : C.Arr) (x y : C.El) :
    f.shear (f.src.zip f.tgt x y) = f.src.zip f.tgt x (f x + y) := by
  rw [shear, pair_apply (f := f.src.fst f.tgt) (g := f.copair f.tgt.id) rfl, fst_zip,
    copair_zip (f := f) (g := f.tgt.id) (X := f.src) (Y := f.tgt) rfl rfl rfl,
    tgt_fst,tgt_copair, zip_id_left]
  conv_rhs => rw [← zip_id_right, map_add, id_apply_self]

theorem On.shear_zip (hf : Arr.On f X Y) (x y : C.El) :
    f.shear (X.zip Y x y) = X.zip Y x (f x + y) := by
  rw [← hf.src, ← hf.tgt, Arr.shear_zip]

theorem shear_neg (f : C.Arr) :
    Arr.comp f.shear (-f).shear = (Ob.plus f.src f.tgt).id := by
  have h : Arr.On (-f) f.src f.tgt := ⟨rfl,rfl⟩
  refine Arr.ext_zip (X := f.src) (Y := f.tgt) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ fun x _ y _ => ?_
  rw [comp_apply, h.shear_zip, shear_zip, neg_apply, add_neg_cancel_left, id_zip]

theorem neg_shear (f : C.Arr) :
    Arr.comp (-f).shear f.shear = (Ob.plus f.src f.tgt).id := by
  have h : Arr.On (-f) f.src f.tgt := ⟨rfl,rfl⟩
  refine Arr.ext_zip (X := f.src) (Y := f.tgt) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ fun x _ y _ => ?_
  rw [comp_apply, shear_zip, h.shear_zip, neg_apply, neg_add_cancel_left, id_zip]

@[simp] theorem iso_shear (f : C.Arr) : f.shear.Iso :=
  ⟨mono_of_left_inv f.neg_shear, epi_of_right_inv f.shear_neg⟩

@[simp] theorem inv_shear (f : C.Arr) : f.shear.inv = (-f).shear :=
  f.iso_shear.inv_eq_of_right rfl f.shear_neg

theorem On.shear_inl (hf : Arr.On f X Y) :
    Arr.comp f.shear (X.inl Y) = X.id.pair f := by
  obtain ⟨rfl,rfl⟩ := hf
  rw [Arr.shear, pair_comp (by rfl), fst_inl, copair_inl (f := f) (g := f.tgt.id) (Y := f.tgt) rfl rfl]

theorem On.map_shear (hf : Arr.On f X Y) :
    f.shear.map (X.box Y X.full ⊥) = f.graph := by
  rw [← im_inl, ← im_comp, hf.shear_inl, graph, hf.src]

end Conjectures.Bsd.SeedC03.Sheet.Arr
end

-- C09/Chart/Additive
section
namespace Conjectures.Bsd.SeedC10C13b.Chart
open Sheet Sheet.Ob Sheet.Arr

variable {G : Sheet} {S : Shell G} {c : Chart S ℝ} {A B C D : S.F}
    {f g : G.Arr}

theorem Rational.inv (hf : c.Rational A B f) (hc : c.Law) (hi : f.Iso) :
    c.Rational B A f.inv := by
  have := hf.on
  refine ⟨hf.ok_tgt, hf.ok_src, ⟨(src_inv _).trans hf.on.tgt,(tgt_inv _).trans hf.on.src⟩, ?_⟩
  rw [← hf.on.map_plusSwap_graph hi]
  exact (hc.match_swap hf.ok_src hf.ok_tgt).map hc hf.reg

theorem Rational.pole_inv (hf : c.Rational A B f) (hc : c.Law) (hi : f.Iso) :
    c.pole B A f.inv = c.pole A B f + c.d B - c.d A := by
  rw [pole, ← hf.on.map_plusSwap_graph hi,
    (hc.match_swap hf.ok_src hf.ok_tgt).eq hf.reg, c.deg_graph]
  abel

namespace Isom
variable (hf : c.Isom A B f) (hc : c.Law)
include hf hc

theorem inv : c.Isom B A f.inv := by
  have rat := hf.toRational
  have hi : c.Integral B A f.inv :=
    ⟨rat.inv hc hf.iso, by rw [rat.pole_inv hc hf.iso,
      hf.pole_eq, zero_add, hf.d_eq hc, sub_self]⟩
  exact hi.isom hc hf.iso.inv (hf.d_eq hc).ge

theorem comp (hg : c.Isom C A g) : c.Isom C B (Arr.comp f g) :=
  (hf.toIntegral.comp hc hg.toIntegral).isom hc
    (hf.iso.comp hg.iso (hg.on.tgt.trans hf.on.src.symm))
    ((hf.d_eq hc).trans (hg.d_eq hc)).le

end Isom

theorem Integral.isom_of_inv (hf : c.Integral A B f) (hc : c.Law)
    (hi : f.Iso) (hi' : c.Integral B A f.inv) :
    c.Isom A B f :=
  hf.isom hc hi (hi'.d_le hc hi.inv)

namespace Law
variable (hc : c.Law)
include hc

theorem integral_zero (a : S.Ok A) (b : S.Ok B) :
    c.Integral A B ((S.η A).zero (S.η B)) := by
  have e : ((S.η A).zero (S.η B)).graph =
      (S.η A).box (S.η B) (S.η A).full ⊥ := by
    rw [graph, src_zero, pair_zero_right, tgt_id, comp_id (src_inl ..), im_inl]
  refine ⟨⟨a, b, ⟨rfl,rfl⟩, e.symm ▸ hc.box (hc.full a) (hc.bot b)⟩, ?_⟩
  rw [pole, e, hc.deg_box (hc.full a) (hc.bot b), hc.deg_bot b, add_zero, d, sub_self]

theorem tight_zero (a : S.Ok A) (b : S.Ok B) :
    c.Tight A B ((S.η A).zero (S.η B)) :=
  ⟨hc.integral_zero a b, by rw [ker_zero, im_zero, hc.deg_bot b, add_zero]; rfl⟩

theorem integral_inl (a : S.Ok A) (b : S.Ok B) :
    c.Integral A (S.plus A B) ((S.η A).inl (S.η B)) := by
  simpa [pair_zero_right,comp_id (src_inl ..)] using (hc.integral_id a).pair hc (hc.integral_zero a b)

theorem integral_inr (a : S.Ok A) (b : S.Ok B) :
    c.Integral B (S.plus A B) ((S.η A).inr (S.η B)) := by
  simpa [pair_zero_left (S.η A) (src_id (S.η B)),comp_id (src_inr ..)] using (hc.integral_zero b a).pair hc (hc.integral_id b)

theorem integral_fst (a : S.Ok A) (b : S.Ok B) :
    c.Integral (S.plus A B) A ((S.η A).fst (S.η B)) := by
  simpa [copair_zero_right,id_comp (tgt_fst ..)] using (hc.integral_id a).copair hc (hc.integral_zero b a)

theorem integral_snd (a : S.Ok A) (b : S.Ok B) :
    c.Integral (S.plus A B) B ((S.η A).snd (S.η B)) := by
  simpa [copair_zero_left (S.η A) (tgt_id (S.η B)),id_comp (tgt_snd ..)] using (hc.integral_zero a b).copair hc (hc.integral_id b)

end Law

namespace Integral

end Integral

namespace Law
variable (hc : c.Law)
include hc

end Law

namespace Rational

theorem pole_post (hf : c.Rational A B f) (hc : c.Law)
    (hg : c.Integral B C g) :
    c.pole A C (Arr.comp g f) ≤ c.pole A B f := by
  simpa only [hg.pole_eq, add_zero] using hg.pole_comp hc hf

theorem pole_pre (hf : c.Rational A B f) (hc : c.Law)
    (hg : c.Integral C A g) :
    c.pole C B (Arr.comp f g) ≤ c.pole A B f := by
  simpa only [hg.pole_eq, zero_add] using hf.pole_comp hc hg.toRational

private theorem plus_aux (hf : c.Rational A B f) (hc : c.Law) (hg : c.Rational C D g) :
    c.Rational (S.plus A C) (S.plus B D) (HasPlus.plus f g) ∧
    c.pole (S.plus A C) (S.plus B D) (HasPlus.plus f g) ≤ c.pole A B f + c.pole C D g := by
  rw [plus_eq_pair, hf.on.src, hg.on.src]
  have i := hc.integral_fst hf.ok_src hg.ok_src
  have j := hc.integral_snd hf.ok_src hg.ok_src
  obtain ⟨h, le⟩ := pair_aux hc (hf.comp hc i.toRational) (hg.comp hc j.toRational)
  exact ⟨h, le.trans (add_le_add (hf.pole_pre hc i) (hg.pole_pre hc j))⟩

theorem plus (hf : c.Rational A B f) (hc : c.Law) (hg : c.Rational C D g) :
    c.Rational (S.plus A C) (S.plus B D) (HasPlus.plus f g) :=
  (hf.plus_aux hc hg).1

theorem pole_plus_le (hf : c.Rational A B f) (hc : c.Law) (hg : c.Rational C D g) :
    c.pole (S.plus A C) (S.plus B D) (HasPlus.plus f g) ≤ c.pole A B f + c.pole C D g :=
  (hf.plus_aux hc hg).2

private theorem add_aux (hf : c.Rational A B f) (hc : c.Law) (hg : c.Rational A B g) :
    c.Rational A B (f + g) ∧ c.pole A B (f + g) ≤ c.pole A B f + c.pole A B g := by
  have i := hc.integral_id hf.ok_tgt
  have j := i.copair hc i
  have e : Arr.comp ((S.η B).id.copair (S.η B).id) (f.pair g) = f + g := by
    have := hf.on
    have := hg.on
    rw [copair_pair hf.on.tgt hg.on.tgt, id_comp hf.on.tgt, id_comp hg.on.tgt]
  rw [← e]
  obtain ⟨h, le⟩ := pair_aux hc hf hg
  exact ⟨j.toRational.comp hc h, (h.pole_post hc j).trans le⟩

theorem add (hf : c.Rational A B f) (hc : c.Law) (hg : c.Rational A B g) :
    c.Rational A B (f + g) :=
  (hf.add_aux hc hg).1

theorem pole_add (hf : c.Rational A B f) (hc : c.Law) (hg : c.Rational A B g) :
    c.pole A B (f + g) ≤ c.pole A B f + c.pole A B g :=
  (hf.add_aux hc hg).2

end Rational

namespace Integral

theorem plus (hf : c.Integral A B f) (hc : c.Law) (hg : c.Integral C D g) :
    c.Integral (S.plus A C) (S.plus B D) (HasPlus.plus f g) := by
  obtain ⟨h, le⟩ := hf.toRational.plus_aux hc hg.toRational
  rw [hf.pole_eq, hg.pole_eq, zero_add] at le
  exact h.integral_of_nonpos hc le

theorem add (hf : c.Integral A B f) (hc : c.Law) (hg : c.Integral A B g) :
    c.Integral A B (f + g) := by
  obtain ⟨h, le⟩ := hf.toRational.add_aux hc hg.toRational
  rw [hf.pole_eq, hg.pole_eq, zero_add] at le
  exact h.integral_of_nonpos hc le

theorem shear (hf : c.Integral A B f) (hc : c.Law) :
    c.Isom (S.plus A B) (S.plus A B) f.shear := by
  suffices h : c.Integral (S.plus A B) (S.plus A B) f.shear from
    h.isom hc f.iso_shear le_rfl
  rw [Arr.shear, hf.on.src, hf.on.tgt]
  exact (hc.integral_fst hf.ok_src hf.ok_tgt).pair hc (hf.copair hc (hc.integral_id hf.ok_tgt))

end Integral

theorem Law.integral_of_shear (hc : c.Law) (a : S.Ok A) (b : S.Ok B)
    (on : Arr.On f (S.η A) (S.η B))
    (h : c.Match (S.plus A B) (S.plus A B) f.shear) :
    c.Integral A B f := by
  have src := hc.box (hc.full a) (hc.bot b)
  have δ := h.eq src
  have tgt := h.map hc src
  rw [on.map_shear] at δ tgt
  exact ⟨⟨a,b,on,tgt⟩, by
    rw [pole, δ, hc.deg_box (hc.full a) (hc.bot b),
      hc.deg_bot b, add_zero, d, sub_self]⟩

theorem Integral.neg (hf : c.Integral A B f) (hc : c.Law) : c.Integral A B (-f) := by
  apply hc.integral_of_shear hf.ok_src hf.ok_tgt
  · have := hf.on
    exact ⟨hf.on.src,hf.on.tgt⟩
  · rw [← inv_shear]
    exact ((hf.shear hc).inv hc).toMatch hc

theorem Tight.plus (hf : c.Tight A B f) (hc : c.Law) (hg : c.Tight C D g) :
    c.Tight (S.plus A C) (S.plus B D) (HasPlus.plus f g) := by
  refine ⟨hf.toIntegral.plus hc hg.toIntegral, ?_⟩
  rw [hp_arr_eq, ker_plus, im_plus, hf.on.src, hf.on.tgt, hg.on.src, hg.on.tgt,
    hc.deg_box (hf.ker hc) (hg.ker hc), hc.deg_box (hf.im hc) (hg.im hc),
    hc.d_plus hf.ok_src hg.ok_src, add_add_add_comm, hf.deg_ker_im, hg.deg_ker_im]

theorem Isom.plus (hf : c.Isom A B f) (hc : c.Law) (hg : c.Isom C D g) :
    c.Isom (S.plus A C) (S.plus B D) (HasPlus.plus f g) :=
  ⟨hf.toTight.plus hc hg.toTight, hf.iso.plus hg.iso⟩

end Conjectures.Bsd.SeedC10C13b.Chart
end

-- C09/Chart/Tight
section
namespace Conjectures.Bsd.SeedC03

open Sheet Sheet.Ob Sheet.Arr

variable {G : Sheet} {f g : G.Arr}

namespace Sheet.Arr.On
variable {X Y Z : G.Ob}

theorem graph_comp_map (hg : Arr.On g Y Z) (hf : Arr.On f X Y) :
    (Arr.comp g f).graph = (HasPlus.plus X.id g).map f.graph := by
  rw [graph, graph, ← im_comp, plus_pair, id_comp, src_comp]
  all_goals first | exact hf.src | exact hf.tgt.trans hg.src.symm

theorem graph_comp_comap (hg : Arr.On g Y Z) (hf : Arr.On f X Y) :
    (Arr.comp g f).graph = (HasPlus.plus f Z.id).comap g.graph := by
  have on : Arr.On (Arr.comp g f) X Z := hg.comp hf
  refine Cut.ext_zip on.graph_le_full (by rw [← (hf.plus (show Arr.On Z.id Z Z from ⟨rfl,rfl⟩)).src]; exact comap_le_full ..) ?_
  intro x hx y hy
  have hi : Arr.On Z.id Z Z := ⟨rfl,rfl⟩
  rw [on.zip_mem_graph hy, comp_apply, mem_comap, and_iff_right (by rw [(hf.plus hi).src]; exact Ob.zip_mem ..), hf.plus_zip hi,
    id_apply hy, hg.zip_mem_graph hy]

end Sheet.Arr.On
end Conjectures.Bsd.SeedC03
namespace Conjectures.Bsd.SeedC10C13b
open Sheet Sheet.Ob Sheet.Arr
variable {G : Sheet} {f g : G.Arr}

namespace Chart
variable {S : Shell G} {c : Chart S ℝ} {A B C : S.F}

section Post

theorem Rational.rational_post (hg : c.Rational B C g) (hc : c.Law)
    (m : g.Mono) (tgt : f.tgt = S.η B) :
    c.Rational A C (Arr.comp g f) ↔ c.Rational A B f := by
  refine ⟨fun h => ?_, hg.comp hc⟩
  have on : Arr.On f (S.η A) (S.η B) := ⟨h.on.src, tgt⟩
  refine ⟨h.ok_src, hg.ok_src, on, ?_⟩
  have hr := (hc.integral_id h.ok_src).toRational.plus hc hg
  rw [← hr.reg_map_mono hc ((iso_id _).mono.plus m)
    (by rw [S.eta_plus]; exact on.graph_le_full), ← hg.on.graph_comp_map on]
  exact h.reg

namespace Tight
variable (hg : c.Tight B C g) (hc : c.Law) (m : g.Mono)
include hg hc m

theorem pole_post_eq (hf : c.Rational A B f) :
    c.pole A C (Arr.comp g f) = c.pole A B f := by
  have hr := (hc.isom_id hf.ok_src).toTight.plus hc hg
  rw [pole, hg.on.graph_comp_map hf.on, hr.deg_map_mono hc ((iso_id _).mono.plus m) hf.reg]
  rfl

theorem integral_post (tgt : f.tgt = S.η B) :
    c.Integral A C (Arr.comp g f) ↔ c.Integral A B f := by
  refine ⟨fun h => ?_, hg.toIntegral.comp hc⟩
  have hf := (hg.rational_post hc m tgt).mp h.toRational
  exact ⟨hf, (hg.pole_post_eq hc m hf).symm.trans h.pole_eq⟩

private theorem ker_im_post (hf : c.Rational A B f) :
    c.deg A (Arr.comp g f).ker + c.deg C (Arr.comp g f).im = c.deg A f.ker + c.deg B f.im := by
  have := hg.on
  have := hf.on
  rw [ker_comp (hf.on.tgt.trans hg.on.src.symm), m.ker, im_comp, hg.deg_map_mono hc m (hf.im hc)]
  rfl

theorem comp_mono (hf : c.Tight A B f) :
    c.Tight A C (Arr.comp g f) :=
  ⟨hg.toIntegral.comp hc hf.toIntegral, (hg.ker_im_post hc m hf.toRational).trans hf.deg_ker_im⟩

theorem tight_post (tgt : f.tgt = S.η B) :
    c.Tight A C (Arr.comp g f) ↔ c.Tight A B f := by
  refine ⟨fun h => ?_, hg.comp_mono hc m⟩
  have hf := (hg.integral_post hc m tgt).mp h.toIntegral
  exact ⟨hf, (hg.ker_im_post hc m hf.toRational).symm.trans h.deg_ker_im⟩

end Tight

end Post

section Pre

theorem Rational.rational_pre (hf : c.Rational A B f) (hc : c.Law)
    (e : f.Epi) (src : g.src = S.η B) :
    c.Rational A C (Arr.comp g f) ↔ c.Rational B C g := by
  refine ⟨fun h => ?_, fun hg => hg.comp hc hf⟩
  have on : Arr.On g (S.η B) (S.η C) := ⟨src, h.on.tgt⟩
  refine ⟨hf.ok_tgt, h.ok_tgt, on, ?_⟩
  have hr := hf.plus hc (hc.integral_id h.ok_tgt).toRational
  rw [← hr.reg_comap_epi hc (e.plus (iso_id _).epi)
    (by rw [S.eta_plus]; exact on.graph_le_full), ← on.graph_comp_comap hf.on]
  exact h.reg

namespace Tight
variable (hf : c.Tight A B f) (hc : c.Law) (e : f.Epi)
include hf hc e

theorem pole_pre_eq (hg : c.Rational B C g) :
    c.pole A C (Arr.comp g f) = c.pole B C g := by
  have hr := hf.plus hc (hc.isom_id hg.ok_tgt).toTight
  have ep := e.plus (iso_id (S.η C)).epi
  rw [pole, pole, hg.on.graph_comp_comap hf.on, hr.deg_comap_epi hc ep hg.reg,
    hr.deg_ker_epi ep, hc.d_plus hf.ok_src hg.ok_tgt, hc.d_plus hf.ok_tgt hg.ok_tgt]
  abel

theorem integral_pre (src : g.src = S.η B) :
    c.Integral A C (Arr.comp g f) ↔ c.Integral B C g := by
  refine ⟨fun h => ?_, fun hg => hg.comp hc hf.toIntegral⟩
  have hg := (hf.rational_pre hc e src).mp h.toRational
  exact ⟨hg, (hf.pole_pre_eq hc e hg).symm.trans h.pole_eq⟩

private theorem ker_im_pre (hg : c.Rational B C g) :
    c.deg A (Arr.comp g f).ker + c.deg C (Arr.comp g f).im = c.d A ↔
      c.deg B g.ker + c.deg C g.im = c.d B := by
  have := hg.on
  have := hf.on
  rw [ker_comp (hf.on.tgt.trans hg.on.src.symm), hf.deg_comap_epi hc e (hg.ker hc), hf.deg_ker_epi e, im_comp,
    e.im, map_full (hg.on.src.trans hf.on.tgt.symm)]
  constructor <;> intro h <;> linear_combination h

theorem tight_pre (src : g.src = S.η B) :
    c.Tight A C (Arr.comp g f) ↔ c.Tight B C g := by
  constructor
  · intro h
    have hg := (hf.integral_pre hc e src).mp h.toIntegral
    exact ⟨hg, (hf.ker_im_pre hc e hg.toRational).mp h.deg_ker_im⟩
  · intro hg
    exact ⟨hg.toIntegral.comp hc hf.toIntegral,
      (hf.ker_im_pre hc e hg.toRational).mpr hg.deg_ker_im⟩

end Tight

theorem Tight.comp_epi (hg : c.Tight B C g) (hc : c.Law) (hf : c.Tight A B f)
    (e : f.Epi) :
    c.Tight A C (Arr.comp g f) :=
  (hf.tight_pre hc e hg.on.src).mpr hg

end Pre

section Equivalence

variable {X Y : G.Ob}

theorem Isom.symm (e : c.Isom A B X.id) (hc : c.Law) :
    c.Isom B A X.id := by
  have h : X.id.inv = X.id := X.iso_id.inv_eq_of_left rfl (comp_id rfl)
  exact h ▸ e.inv hc

theorem Rational.change_tgt (hf : c.Rational A B f) (hc : c.Law)
    (e : c.Isom B C X.id) :
    c.Rational A C f := by
  have eq : X = S.η B := e.on.src
  exact id_comp (hf.on.tgt.trans eq.symm) ▸ e.toRational.comp hc hf

theorem Rational.change_src (hf : c.Rational A B f) (hc : c.Law)
    (e : c.Isom A C X.id) :
    c.Rational C B f := by
  have eq : X = S.η A := e.on.src
  refine comp_id (hf.on.src.trans eq.symm) ▸ ?_
  exact hf.comp hc (e.symm hc).toRational

theorem Integral.change_tgt (hf : c.Integral A B f) (hc : c.Law)
    (e : c.Isom B C X.id) :
    c.Integral A C f := by
  have eq : X = S.η B := e.on.src
  exact id_comp (hf.on.tgt.trans eq.symm) ▸ e.toIntegral.comp hc hf

theorem Integral.change_src (hf : c.Integral A B f) (hc : c.Law)
    (e : c.Isom A C X.id) :
    c.Integral C B f := by
  have eq : X = S.η A := e.on.src
  refine comp_id (hf.on.src.trans eq.symm) ▸ ?_
  exact hf.comp hc (e.symm hc).toIntegral

theorem Tight.change_tgt (hf : c.Tight A B f) (hc : c.Law)
    (e : c.Isom B C X.id) :
    c.Tight A C f := by
  have eq : X = S.η B := e.on.src
  exact id_comp (hf.on.tgt.trans eq.symm) ▸ e.comp_mono hc e.iso.mono hf

theorem Tight.change_src (hf : c.Tight A B f) (hc : c.Law)
    (e : c.Isom A C X.id) :
    c.Tight C B f := by
  have eq : X = S.η A := e.on.src
  refine comp_id (hf.on.src.trans eq.symm) ▸ ?_
  exact hf.comp_epi hc (e.symm hc).toTight (iso_id _).epi

theorem Isom.change_tgt (hf : c.Isom A B f) (hc : c.Law)
    (e : c.Isom B C X.id) :
    c.Isom A C f := by
  have eq : X = S.η B := e.on.src
  exact id_comp (hf.on.tgt.trans eq.symm) ▸ e.comp hc hf

theorem Isom.change_src (hf : c.Isom A B f) (hc : c.Law)
    (e : c.Isom A C X.id) :
    c.Isom C B f := by
  have eq : X = S.η A := e.on.src
  refine comp_id (hf.on.src.trans eq.symm) ▸ ?_
  exact hf.comp hc (e.symm hc)

theorem Tight.isom_src (hf : c.Tight A B f) (hc : c.Law) (hf' : c.Tight C B f)
    (m : f.Mono) (x : f.src = X) :
    c.Isom A C X.id := by
  refine ⟨(hf'.tight_post hc m (show X = _ from x.symm.trans hf'.on.src)).mp ?_, iso_id X⟩
  rw [comp_id x]
  exact hf

theorem Tight.isom_tgt (hf : c.Tight A B f) (hc : c.Law) (hf' : c.Tight A C f)
    (e : f.Epi) (x : f.tgt = X) :
    c.Isom B C X.id := by
  refine ⟨(hf.tight_pre hc e (show X = _ from x.symm.trans hf.on.tgt)).mp ?_, iso_id X⟩
  rw [id_comp x]
  exact hf'

end Equivalence
end Chart
end Conjectures.Bsd.SeedC10C13b
end

end
