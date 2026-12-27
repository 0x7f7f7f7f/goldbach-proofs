import Conjectures.Bsd.W28P709RoomTask.RoomUltra.AbelTensor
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

-- C03/Envelope/Port
section
namespace Conjectures.Bsd.SeedC03.Envelope
open Sheet Sheet.Ob Sheet.Arr

variable {B G : Sheet}

section

def SesLaw (d : B.Ob → ℝ) : Prop :=
  ∀ ⦃i p⦄, ShortExact i p → d i.tgt = d i.src + d p.tgt

structure Seaworthy [B.Tensor] [G.Length] (Q : B.Map G) (d : B.Ob → ℝ) : Prop where
  add : SesLaw d
  mul (X Y) : d (X * Y) = (Q.ob X).rk * d Y + d X * (Q.ob Y).rk
  gap {f : B.Arr} : (Q.arr f).Iso → d f.tgt ≤ d f.src → f.Epi
  quot (f : B.Arr) : ∃ p : B.Arr, f.tgt = p.src ∧ p.Epi ∧ Exact (Q.arr f) (Q.arr p)

structure Port (W : Coh) [B.Tensor] (Q : B.Map W.G) [Q.Sym] (d : B.Ob → ℝ) where
  j : B.Map W.C
  [total : j.Total]
  [pp : j.PP]
  [sym : j.Sym]
  [emb : j.Embeds]
  eta (X) : W.η.ob (j.ob X) = Q.ob X
  shadow (f) : W.η.arr (j.arr f) = Q.arr f
  unit : Arr.comp (W.η.unit) (W.η.arr j.unit) = Q.unit
  split (X Y) : Arr.comp (W.η.split (j.ob X) (j.ob Y)) (W.η.arr (j.split X Y)) = Q.split X Y
  degree (X) : W.d (j.ob X) = d X
  bundle (X) : W.Bundle (j.ob X)
  spans {A} : W.Bundle A → ∃ X f, (Arr.On f (j.ob X) (A)) ∧ f.Iso

namespace Port
variable {W : Coh} [B.Tensor] {Q : B.Map W.G} [Q.Sym] {d : B.Ob → ℝ}
  (p : Port W Q d)
instance : p.j.Total := p.total
instance : p.j.PP := p.pp
instance : p.j.Sym := p.sym
instance : p.j.Embeds := p.emb
end Port

end

namespace SesLaw

variable [B.Reg] {d : B.Ob → ℝ} (h : SesLaw d)
include h

theorem d_zero : d 0 = 0 := by
  have s : ShortExact (0 : B.Ob).id (0 : B.Ob).id :=
    ⟨⟨rfl, by rw [im_id,ker_id,full_zero]⟩, mono_id _, epi_id _⟩
  simpa using (h s).symm

theorem iso (f : B.Arr) (i : f.Iso) :
    d f.src = d f.tgt := by
  have s : ShortExact f (f.tgt.zero 0) :=
    ⟨⟨rfl, by rw [ker_zero]; exact i.epi.im⟩, i.mono, by rw [Epi,im_zero,tgt_zero,full_zero]⟩
  simpa [h.d_zero] using (h s).symm

theorem map (f : B.Arr) (U : B.Cut) :
    d (f.tgt.sub (f.map U)) + d (f.src.sub (U ⊓ f.ker)) = d (f.src.sub U) := by
  have le : f.src.id.map (U ⊓ f.ker) ≤ U := by
    rw [map_id]
    exact inf_le_left.trans inf_le_left
  have ses : ShortExact (f.src.id.subMap (U ⊓ f.ker) U) (f.subMap U (f.map U)) := by
    refine ⟨⟨by simp, ?_⟩, f.src.mono_id.subMap le, epi_subMap rfl⟩
    rw [im_subMap le, ker_subMap le_rfl, map_id]
    rw [inf_right_comm, ← im_incl_inf, comap_inf, tgt_id, comap_im]
    exact inf_of_le_right (comap_le_full ..)
  rw [add_comm]; simpa using (h ses).symm

theorem bot (X : B.Ob) : d (X.sub ⊥) = 0 := by
  simpa using h.map X.id ⊥

theorem exact {i p : B.Arr} (s : Exact i p) (m : i.Mono) (W : B.Cut) :
    d (p.tgt.sub (p.map W)) + d (i.src.sub (i.comap W)) =
      d (p.src.sub W) := by
  rw [← h.map i (i.comap W), map_comap, m.ker, inf_bot_eq, h.bot, add_zero,
    s.eq, inf_comm _ W, s.mid, h.map]

theorem valuation (X : B.Ob) (U V : B.Cut) (u : U ≤ X.full) (v : V ≤ X.full) :
    d (X.sub (U ⊓ V)) + d (X.sub (U ⊔ V)) = d (X.sub U) + d (X.sub V) := by
  have s : Exact (X.id.pair X.id) (X.id.copair (-X.id)) := ⟨rfl, X.id.graph_eq_ker⟩
  have m : (X.id.pair X.id).Mono := by rw [Mono, ker_pair (f := X.id) (g := X.id) rfl, ker_id, inf_idem]
  have e := h.exact s m (X.box X U V)
  have x := Ob.shortExact_inr_fst (X := X) (Y := X)
  have f := h.exact x.toExact x.mono (X.box X U V)
  rw [map_copair_box (src_id _) (src_neg _ |>.trans (src_id _)) (by rw [tgt_neg]), comap_pair_box (tgt_id _) (tgt_id _) rfl, map_neg_arr,
    map_id, map_id, comap_id, comap_id, inf_eq_left.mpr u, inf_eq_left.mpr v] at e
  rw [map_fst_box, comap_inr_box, inf_eq_left.mpr u, inf_eq_left.mpr v] at f
  rw [add_comm]
  exact e.trans f.symm

theorem charge : ∃ q : B.Charge, ∀ X, q.obj X = d X := by
  refine ⟨Charge.ofFiber (fun X U => d (X.sub U)) h.valuation (fun f U _ => h.map f U),
    fun X => ?_⟩
  rw [Charge.ofFiber_obj]
  simpa only [src_incl, tgt_incl] using h.iso _ X.iso_incl_full

end SesLaw

variable {D : Sheet}

section Generators

variable [B.Reg] (j : B.Map D) [j.Total] [j.PP]

theorem lift_cut [j.CutSurj] {X U} (u : U ≤ (j.ob X).full) :
    ∃ f : B.Arr, f.tgt = X ∧ f.Mono ∧ (j.arr f).im = U := by
  obtain ⟨V,v,rfl⟩ := j.cut_surjT u
  exact ⟨X.incl V, tgt_incl .., mono_incl .., by rw [← j.cut_imT, im_incl v]⟩

theorem cover [j.CutSurj] [j.Spans] (A) :
    ∃ X p, (Arr.On p (j.ob X) (A)) ∧ p.Epi := by
  obtain ⟨Y,_,P,i,p,hi,m,hp,e⟩ := j.presents A
  obtain ⟨f,t,n,x⟩ := lift_cut j (show i.im ≤ (j.ob Y).full by rw [← hi.tgt]; exact im_le_full _)
  exact ⟨f.src, Arr.comp (p) ((j.arr f).into i), ⟨by rw [src_comp,src_into,j.src_arr],hp.tgt⟩, e.comp (epi_into m (by rw [j.tgt_arr,t,hi.tgt]) x) (by rw [tgt_into,hi.src,hp.src])⟩

theorem present [j.CutSurj] [j.Spans] (A) :
    ∃ (f : B.Arr) (p : D.Arr), (Arr.On p (j.ob f.tgt) (A)) ∧ ShortExact (j.arr f) p := by
  obtain ⟨X,p,hp,e⟩ := cover j A
  obtain ⟨f,rfl,m,k⟩ := lift_cut j (show p.ker ≤ (j.ob X).full by rw [← hp.src]; exact ker_le_full _)
  exact ⟨_, _, hp, ⟨by rw [j.tgt_arr,hp.src], k⟩, j.mono_arrT m, e⟩

end Generators

variable [B.Tensor]
  [G.Ab] [G.Tensor] [G.Biexact] [G.Rectangle] [G.StrictZero] [G.Tag]
  [G.Length] [G.Ranked] [G.ProductLength]

structure Launch (Q : B.Map G) [Q.Sym] (d : B.Ob → ℝ)
    (D : Sheet) [D.Tensor] where
  ready : Seaworthy Q d
  j : B.Map D
  [jt : j.Total]
  [jp : j.PP]
  [js : j.Sym]
  [je : j.Embeds]
  [jc : j.Spans]
  [jf : j.FlatImage]
  η : D.Map G
  [et : η.Total]
  [ep : η.PP]
  [es : η.Sym]
  ob (X) : η.ob (j.ob X) = Q.ob X
  arr (f) : η.arr (j.arr f) = Q.arr f
  sym : η.ExtendsSymAlong j Q
  q : D.Charge
  charge (X) : q.obj (j.ob X) = d X

namespace Launch

variable [B.Reg] {Q : B.Map G} [Q.Total] [Q.PP] [Q.Faithful] [Q.Sym]
  {d : B.Ob → ℝ} [D.Ab] [D.Tensor] [D.RightExact] [D.Rectangle]
  (l : Launch Q d D)

local instance : l.j.Total := l.jt
local instance : l.j.PP := l.jp
local instance : l.j.Sym := l.js
local instance : l.j.Embeds := l.je
local instance : l.j.Spans := l.jc
local instance : l.j.FlatImage := l.jf
local instance : l.η.Total := l.et
local instance : l.η.PP := l.ep
local instance : l.η.Sym := l.es

def Bundle (A : D.Ob) : Prop := ∃ X i, (Arr.On i (l.j.ob X) (A)) ∧ i.Iso

theorem generated (X) : l.Bundle (l.j.ob X) :=
  ⟨X, (l.j.ob X).id, ⟨rfl,rfl⟩, iso_id _⟩

theorem detects {X U} (u : U ≤ (l.j.ob X).full) (e : l.η.cut U = ⊥) : U = ⊥ := by
  obtain ⟨f,_,_,rfl⟩ := lift_cut l.j u
  have z : f = f.src.zero f.tgt := by
    rw [← Q.arr_injT (f := f) (g := f.src.zero f.tgt) ⟨rfl,rfl⟩, Q.arr_zeroT, eq_zero_iff_im (Q.arr_on (on_self _))]
    rwa [← l.arr, ← l.η.cut_imT]
  rw [z, l.j.arr_zeroT, im_zero]

theorem no_torsion {A U} (a : l.Bundle A) (u : U ≤ A.full) (e : l.η.cut U = ⊥) :
    U = ⊥ := by
  obtain ⟨X,i,hi,s⟩ := a
  have z : i.inv.map U = ⊥ := by
    apply l.detects (X := X) (by rw [← hi.src, ← tgt_inv i]; exact map_le_full ..)
    rw [l.η.cut_mapT (by rw [src_inv,hi.tgt]; exact u), e, map_bot]
  rw [← s.inv.mono.comap_map (show U ≤ i.inv.src.full by rw [src_inv,hi.tgt]; exact u), z, comap_bot, s.inv.mono.ker]

theorem positive (A) (r : (l.η.ob A).rk = 0) (n : A.full ≠ ⊥) :
    0 < l.q.obj A := by
  obtain ⟨f,p,h,s⟩ := present l.j A
  have add := l.q.shortExact s
  rw [l.j.src_arr, l.j.tgt_arr, h.tgt, l.charge, l.charge] at add
  have g := l.η.shortExact_arrT s
  rw [l.arr] at g
  have e := g.rk_eq
  rw [l.η.tgt_arr, h.tgt, r, add_zero] at e
  by_contra! z
  have v := l.j.epi_arrT (l.ready.gap (g.mono.iso_of_le e.le)
    (by rw [add]; exact add_le_of_nonpos_right z))
  apply n
  rw [← h.tgt, ← s.epi.im, im, ← s.mid, ← v.im, s.eq, map_ker]

theorem torsion_free_quotient (A : D.Ob) :
    ∃ X i, (Arr.On i (A) (l.j.ob X)) ∧ i.Epi ∧ l.η.cut i.ker = ⊥ := by
  obtain ⟨f,p,h,s⟩ := present l.j A
  obtain ⟨g,t,v,e⟩ := l.ready.quot f
  have z : Arr.comp (g) (f) = f.src.zero g.tgt := by
    rw [← Q.arr_injT (f := Arr.comp g f) (g := f.src.zero g.tgt) ⟨rfl,rfl⟩, Q.arr_compT t, Q.arr_zeroT, (comp_eq_zero_iff e.mid).mpr e.eq.le, Q.src_arr, Q.tgt_arr]
  have k : p.ker ≤ (l.j.arr g).ker := by
    rw [← s.eq, ← comp_eq_zero_iff (by rw [l.j.tgt_arr,l.j.src_arr,t]), ← l.j.arr_compT t, z, l.j.arr_zeroT,
      l.j.src_arr, l.j.tgt_arr]
  obtain ⟨i, hi, c⟩ := (exists_eq_comp_iff s.epi (by rw [l.j.src_arr, h.src,t])).mpr k
  refine ⟨g.tgt, i, ⟨hi.src.trans h.tgt, hi.tgt.trans (l.j.tgt_arr _)⟩, Epi.of_comp (c.symm ▸ l.j.epi_arrT v), ?_⟩
  have x : (l.η.arr p).comap (l.η.arr i).ker = (l.η.arr p).ker := by
    rw [← ker_comp (by rw [l.η.tgt_arr,l.η.src_arr,hi.src]), ← l.η.arr_compT hi.src.symm, c, l.arr, ← e.eq, ← l.arr f]
    exact (l.η.shortExact_arrT s).eq
  rw [l.η.cut_kerT, ← (l.η.epi_arrT s.epi).map_comap (show (l.η.arr i).ker ≤ (l.η.arr p).tgt.full by rw [l.η.tgt_arr,← hi.src,← l.η.src_arr]; exact ker_le_full _), x, map_ker]

theorem bundle_iff (A) : l.Bundle A ↔ ∀ ⦃U⦄, U ≤ A.full → l.η.cut U = ⊥ → U = ⊥ := by
  refine ⟨fun a _ => l.no_torsion a, fun h => ?_⟩
  obtain ⟨X, i, hi, e, z⟩ := l.torsion_free_quotient A
  have s : i.Iso := ⟨h (by rw [← hi.src]; exact ker_le_full _) z, e⟩
  exact ⟨X, i.inv, ⟨(src_inv _).trans hi.tgt,(tgt_inv _).trans hi.src⟩, s.inv⟩

theorem torsion (A : D.Ob) :
    ∃ U, U ≤ A.full ∧ l.η.cut U = ⊥ ∧ l.Bundle (A.quot U) := by
  obtain ⟨X, i, hi, e, z⟩ := l.torsion_free_quotient A
  exact ⟨i.ker, by rw [← hi.src]; exact ker_le_full _, z, X, (A.proj i.ker).outOf i, ⟨(src_outOf ..).trans hi.tgt,tgt_outOf ..⟩,
    iso_outOf (Ob.epi_proj ..) e ((Ob.src_proj ..).trans hi.src.symm) (ker_proj (by rw [← hi.src]; exact ker_le_full _))⟩

theorem bundle_mul {A A'} (a : l.Bundle A) (b : l.Bundle A') :
    l.Bundle (A * A') := by
  obtain ⟨X,i,hi,s⟩ := a
  obtain ⟨Y,k,hk,t⟩ := b
  exact ⟨X * Y, Arr.comp (i * k) (l.j.split X Y), (hi.mul hk).comp (l.j.split_on X Y), (s.mul t).comp (l.j.iso_splitT X Y) ((l.j.split_on X Y).tgt.trans (hi.mul hk).src.symm)⟩

theorem flat {A} (a : l.Bundle A) : A.Flat := by
  obtain ⟨X,i,hi,s⟩ := a
  exact Map.FlatImage.flat_sub (j := l.j) (l.j.dom_all X) ⟨(src_inv _).trans hi.tgt,(tgt_inv _).trans hi.src⟩ s.inv.mono

theorem mul_gen {A} (a : l.Bundle A) (Y) :
    l.q.obj (A * l.j.ob Y) =
      (l.η.ob A).rk * l.q.obj (l.j.ob Y) + l.q.obj A * (l.η.ob (l.j.ob Y)).rk := by
  obtain ⟨X,i,h,s⟩ := a
  let m := Arr.comp (i * (l.j.ob Y).id) (l.j.split X Y)
  have k : Arr.On m (l.j.ob (X * Y)) (A * l.j.ob Y) := (h.mul (on_self (l.j.ob Y).id)).comp (l.j.split_on X Y)
  have t : m.Iso := (s.mul (iso_id _)).comp (l.j.iso_splitT X Y) (by rw [(l.j.split_on ..).tgt,src_mul,h.src,src_id])
  have d1 := l.q.obj_iso s
  have d2 := l.q.obj_iso t
  have r := (l.η.iso_arrT s).rk_eq
  rw [h.src, h.tgt] at d1
  rw [k.src, k.tgt] at d2
  rw [l.η.src_arr, l.η.tgt_arr, h.src, h.tgt] at r
  rw [← d1, ← d2, ← r, l.ob, l.ob, l.charge, l.charge, l.charge]
  exact l.ready.mul X Y

theorem mul {A} (a : l.Bundle A) (Z) :
    l.q.obj (A * Z) = (l.η.ob A).rk * l.q.obj Z + l.q.obj A * (l.η.ob Z).rk := by
  obtain ⟨f,p,h,s⟩ := present l.j Z
  have e := l.q.shortExact s
  have r := (l.η.shortExact_arrT s).rk_eq
  have q := l.q.shortExact ((l.flat a).shortExact_id_mul s)
  rw [l.j.tgt_arr, l.j.src_arr, h.tgt] at e
  rw [l.η.tgt_arr, l.η.src_arr, l.η.tgt_arr, l.j.tgt_arr, l.j.src_arr, h.tgt] at r
  rw [tgt_mul, src_mul, tgt_mul, src_id, tgt_id, l.j.tgt_arr, l.j.src_arr, h.tgt,
    l.mul_gen a, l.mul_gen a, e, r, mul_add, mul_add, add_add_add_comm] at q
  exact add_left_cancel q.symm

def makeOver : Coh.Over G where
  C := D
  η := l.η
  charge := l.q
  Bundle := l.Bundle
  bundle_iff := l.bundle_iff
  pos := l.positive
  torsion := l.torsion
  cover A := by
    obtain ⟨X,p,h,e⟩ := cover l.j A
    exact ⟨p, h.tgt, h.src.symm ▸ l.generated X, e⟩
  one := ⟨1, l.j.unit, l.j.unit_on, l.j.iso_unit⟩
  mul := l.bundle_mul
  flat := l.flat
  d_mul := l.mul

def port : Port l.makeOver.coh Q d where
  j := l.j
  total := l.jt
  pp := l.jp
  sym := l.js
  emb := l.je
  eta := l.ob
  shadow := l.arr
  unit := l.sym.unit
  split X Y := l.sym.split X Y (l.j.dom_all _) (l.j.dom_all _)
  degree := l.charge
  bundle := l.generated
  spans b := b

end Launch

end Conjectures.Bsd.SeedC03.Envelope
end

end
