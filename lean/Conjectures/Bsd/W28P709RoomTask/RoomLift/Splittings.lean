import Conjectures.Bsd.W28P709RoomTask.RoomLift.Comparison

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
   RADCOM, adjustment and abelian splittings. -/

noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.RadcomC09C10
open Conjectures.Bsd.RadcomMegaC11C13 (UPBundleExists)
open Conjectures.Bsd.RadcomMegaC09C10.Coh.Ultra (Const idCohStrong)
open Conjectures.Bsd.RadcomMegaC09C10.Coh.Limit (DiagTheory)
open Conjectures.Bsd.RadcomC06Faithful
open Filter Topology
open scoped Classical

open Conjectures.Bsd.RadcomMegaC07C08 (cohN cohNuEta pullCharge_apply pp_cut_full pp_cut_im)
open Conjectures.Bsd.RadcomMegaC07C08.Narrow (widenArr)
open Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SeedC08
open Conjectures.Bsd.SeedC07
/- Adapted from Conjectures.Bsd.ClosureRadcomStrongBuildTheory.Step7. -/
namespace Conjectures.Bsd.SeedC03.Sheet.Cut
variable {C : Sheet}
theorem wt_bot_le (U : C.Cut) : (⊥ : C.Cut) ≤ U := bot_le

theorem wt_mem {U V : C.Cut} {x : C.El} (hx : x ∈ U) (h : U ≤ V) :
    x ∈ V := h hx

end Conjectures.Bsd.SeedC03.Sheet.Cut
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
-- C03.Strict.Signature
section
namespace Conjectures.Bsd.SeedC03.Coh
open Sheet

structure CanAdjust
    {W V : Coh} [W.Strict] [V.Strict]
    (c : W.C.Map V.C) [c.Sym]
    (g : W.G.Map V.G)
    (i : W.C.Ob → V.G.Arr) : Prop where
  rk (X) : (g.ob X).rk = X.rk
  bundle {A} : W.Bundle A → V.Bundle (c.ob A)
  d (A) : V.d (c.ob A) = W.d A
  on (A) : (Arr.On (i A)  (V.η.ob (c.ob A))  (g.ob (W.η.ob A)))
  iso (A) : (i A).Iso
  natural (f : W.C.Arr) :
    (Arr.comp (i f.tgt)  (V.η.arr (c.arr f))) = (Arr.comp (g.arr (W.η.arr f))  (i f.src))
  unit : i 1 = V.η.arr c.unit
  split (A B) : i (A * B) = (Arr.comp (i A * i B)  (V.η.arr (c.split A B)))

class Strictifier : Prop where

  adjust
      {W V : Coh} [W.Strict] [V.Strict]
      {c : W.C.Map V.C} [c.Total] [c.PP] [c.Sym]
      {g : W.G.Map V.G} [g.Total] [g.PP] [g.Sym] [g.Strict]
      {i : W.C.Ob → V.G.Arr} :
      CanAdjust c g i →
      ∃ (F : W.Map V) (τ : c.Trans F.c), F.Over g ∧ τ.IsIso ∧ τ.Monoidal ∧
        ∀ A, V.η.arr (τ.app A) = i A

end Conjectures.Bsd.SeedC03.Coh
end
-- C03.Strict.Adjust
section
namespace Conjectures.Bsd.SeedC03.Coh.SF
open Sheet Sheet.Ob Sheet.Arr

structure Adjustment (W V : Coh) [W.Strict] [V.Strict] where
  c : W.C.Map V.C
  [ct : c.Total]
  [cp : c.PP]
  [cs : c.Sym]
  g : W.G.Map V.G
  [gt : g.Total]
  [gp : g.PP]
  [gs : g.Sym]
  [gs' : g.Strict]
  i : W.C.Ob → V.G.Arr
  can : CanAdjust c g i

namespace Adjustment

instance {W V : Coh} [W.Strict] [V.Strict] (P : Adjustment W V) : P.c.Total := P.ct
instance {W V : Coh} [W.Strict] [V.Strict] (P : Adjustment W V) : P.c.PP := P.cp
instance {W V : Coh} [W.Strict] [V.Strict] (P : Adjustment W V) : P.c.Sym := P.cs
instance {W V : Coh} [W.Strict] [V.Strict] (P : Adjustment W V) : P.g.Total := P.gt
instance {W V : Coh} [W.Strict] [V.Strict] (P : Adjustment W V) : P.g.PP := P.gp
instance {W V : Coh} [W.Strict] [V.Strict] (P : Adjustment W V) : P.g.Sym := P.gs
instance {W V : Coh} [W.Strict] [V.Strict] (P : Adjustment W V) : P.g.Strict := P.gs'

variable {W V : Coh} [W.Strict] [V.Strict]
variable (P : Adjustment W V)

theorem src_i (A) : (P.i A).src = V.η.ob (P.c.ob A) := (P.can.on A).src
theorem tgt_i (A) : (P.i A).tgt = P.g.ob (W.η.ob A) := (P.can.on A).tgt

theorem rank (A) : V.r (P.c.ob A) = W.r A := by
  have h := (P.can.iso A).rk_eq
  rwa [src_i,tgt_i,P.can.rk] at h

theorem bundle (A) : W.Bundle A ↔ V.Bundle (P.c.ob A) := by
  refine ⟨P.can.bundle,fun b => (W.bundle_iff A).mpr ?_⟩
  intro U u e
  have m := P.c.mono_arrT (A.mono_incl U)
  have t := (W.tor_sub u).mpr e
  have tv : V.Tor (P.c.ob (A.sub U)) := by rw [Tor,rank]; exact t
  have bv : V.Bundle (P.c.ob (A.sub U)) := b.of_mono (by (focus (rename_i auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.trans (Map.src_arr (c P) (Ob.incl A U)) (congrArg (fun x => (c P).5 x) (src_incl A U)), Eq.trans (Map.tgt_arr (c P) (Ob.incl A U)) (congrArg (fun x => (c P).5 x) (tgt_incl A U))⟩))) m
  have h : W.d (A.sub U) ≤ 0 := by rw [← P.can.d,bv.eq_zero tv,d_zero]
  by_contra ne
  exact (W.charge_pos u e ne).not_ge ((W.d_sub u).symm.trans_le h)

theorem link_bundle (l : P.c.Link) : W.Bundle l.src ↔ V.Bundle l.tgt :=
  (P.bundle _).trans (V.bundle_iso l.iso_on l.isIso)

def Aligned (l : P.c.Link) : Prop := V.η.arr l.iso = P.i l.src

theorem exists_aligned (A) : ∃ l, P.Aligned l ∧ l.src = A := by
  obtain ⟨f,s,j,e,_⟩ := Strict.rename
    (Strict.roof_epi (P.c.ob A)) (Strict.roof_src _) (P.can.iso A)
    (by rw [Strict.roof_tgt,src_i])
  rw [Strict.roof_tgt] at s
  exact ⟨⟨A,f.tgt,by (focus (rename_i auxH2 auxH1 _; exact Map.dom_all (c P) A)),f,⟨s,rfl⟩,j⟩,e,rfl⟩

variable {P} {l m : P.c.Link}

theorem Aligned.eqn (h : P.Aligned l) : V.η.arr l.iso = P.i l.src := h

theorem Aligned.tgt (h : P.Aligned l) :
    V.η.ob l.tgt = P.g.ob (W.η.ob l.src) := by
  simpa only [Map.tgt_arr,Map.Link.tgt_iso,tgt_i] using congrArg Arr.tgt h.eqn

theorem Aligned.arr (h : P.Aligned l) (k : P.Aligned m)
    {f : W.C.Arr} (t : (Arr.On (f)  (l.src)  (m.src))) :
    V.η.arr (l.arr m f) = P.g.arr (W.η.arr f) := by
  have v := h.tgt
  apply (P.can.iso l.src).epi.cancel (by (focus (rename_i auxH1 auxH0; exact Eq.trans (tgt_i P (Map.Link.src l)) (Eq.symm (Eq.trans (Map.src_arr (η V) (Map.Link.arr l m f)) (Eq.trans (congrArg (fun x => (η V).5 x) (Map.Link.src_arr l m f)) v)))))) (by (focus (rename_i auxH1 auxH0; exact Eq.trans (tgt_i P (Map.Link.src l)) (Eq.symm (Eq.trans (Map.src_arr (g P) (Map.arr (η W) f)) (congrArg (fun x => (g P).5 x) (Eq.trans (Map.src_arr (η W) f) (congrArg (fun x => (η W).5 x) (And.left (Iff.mp on_iff t))))))))))
  (focus (rewrite [← h.eqn,← Map.arr_comp,Map.Link.arr_iso,Map.arr_comp,k.eqn,
    h.eqn,← t.src,← t.tgt,P.can.natural]; rotate_left; (focus (rename_i auxH1 auxH0; exact Eq.trans (Eq.trans (Map.tgt_arr (c P) f) (congrArg (fun x => (c P).5 x) (And.right (Iff.mp on_iff t)))) (Eq.symm (Map.Link.src_iso m)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (src (Map.arr (c P) f)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (Arr.tgt (Map.arr (c P) f)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (Arr.tgt (Map.Link.iso m)))); (focus (rename_i auxH1 auxH0; exact And.left (Iff.mp on_iff t))); (focus (rename_i auxH1 auxH0; exact Eq.trans (Map.Link.tgt_iso l) (Eq.symm (Map.Link.src_arr l m f)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (src (Map.Link.iso l)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (Arr.tgt (Map.Link.iso l)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (Arr.tgt (Map.Link.arr l m f)))); with_reducible rfl))

theorem Aligned.cut (h : P.Aligned l) {U} (hu : U ≤ l.src.full) :
    V.η.cut (l.cut U) = P.g.cut (W.η.cut U) := by
  obtain ⟨k,e,t⟩ := P.exists_aligned (l.src.sub U)
  (focus (rewrite [← im_incl hu,Map.Link.cut_im k,Map.cut_imT,e.arr h,Map.cut_imT,Map.cut_imT]; rotate_left; (focus (rename_i auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.trans (src_incl (Map.Link.src l) U) (Eq.symm t), tgt_incl (Map.Link.src l) U⟩)); (focus (rename_i auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.trans (src_incl (Map.Link.src l) U) (Eq.symm t), tgt_incl (Map.Link.src l) U⟩)); with_reducible rfl))

theorem Aligned.cmp (h : P.Aligned l) (k : P.Aligned m) (s : l.src = m.src) :
    V.η.arr (l.cmp m) = (V.η.ob l.tgt).id := by
  (focus (rewrite [← Map.Link.arr_id_cmp l m rfl, h.arr k,Map.arr_id,Map.arr_id,h.tgt]; rotate_left; (focus (rename_i auxH1 auxH0; exact Map.dom_all (g P) (Map.ob (η W) (Map.Link.src l)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η W) (Map.Link.src l))); (focus (rename_i auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_id (Map.Link.src l)) s) (Eq.symm s), Eq.trans (tgt_id (Map.Link.src l)) s⟩)); with_reducible rfl))


theorem Aligned.unique_aux (h : P.Aligned l) (k : P.Aligned m)
    (s : l.src = m.src)
    (q : ¬W.Bundle l.src → (Arr.comp (l.cmp m)  (Strict.roof l.tgt)) = Strict.roof m.tgt) :
    l = m := by
  apply Map.Link.eq_of_cmp s
  rw [← Map.Link.src_cmp l m]
  apply Strict.compare (by (focus (rename_i auxH1 auxH0; exact Map.Link.iso_cmp l m s)))
  · rw [h.cmp k s,Map.Link.src_cmp]
  · rw [Map.Link.src_cmp,Map.Link.tgt_cmp,← P.link_bundle]
    exact q

theorem Aligned.unique (h : P.Aligned l) (k : P.Aligned m)
    (s : l.src = m.src) (b : W.Bundle l.src) : l = m :=
  h.unique_aux k s (fun nb => (nb b).elim)

variable (P)

structure Normal (A : W.C.Ob) (l : P.c.Link) : Prop where
  src : l.src = A
  aligned : P.Aligned l
  matches_roof : ∃ m : P.c.Link,
    m.src = (Strict.roof A).src ∧ P.Aligned m ∧
    m.arr l (Strict.roof A) = Strict.roof l.tgt

variable {P} {A : W.C.Ob}

theorem Normal.roof (h : P.Normal A l)
    (s : m.src = (Strict.roof A).src) (k : P.Aligned m) :
    m.arr l (Strict.roof A) = Strict.roof l.tgt := by
  obtain ⟨n,t,u,v⟩ := h.matches_roof
  have := k.unique u (by (focus (rename_i auxH1 auxH0; exact Eq.trans s (Eq.symm t)))) (by rw [s]; exact Strict.roof_src A)
  rwa [this]

theorem Normal.unique (h : P.Normal A l) (k : P.Normal A m) : l = m := by
  have s := h.src
  apply h.aligned.unique_aux k.aligned (s.trans k.src.symm)
  obtain ⟨n,t,u,v⟩ := h.matches_roof
  intros
  (focus (rewrite [← v,Map.Link.cmp_arr, k.roof t u]; rotate_left; (focus (rename_i auxH2 auxH1 _; exact Eq.trans (Strict.roof_tgt A) (Eq.symm s))); with_reducible rfl))

theorem normal (s : l.src = A) (h : P.Aligned l)
    (k : ¬W.Bundle A → ∃ m : P.c.Link,
      m.src = (Strict.roof A).src ∧ P.Aligned m ∧
      m.arr l (Strict.roof A) = Strict.roof l.tgt) :
    P.Normal A l := by
  refine ⟨s,h,?_⟩
  subst A
  by_cases b : W.Bundle l.src
  · rw [Strict.roof_id b]
    exact ⟨l,by (focus (rename_i auxH1 auxH0; exact Eq.symm (src_id (Map.Link.src l)))),h,by rw [Map.Link.arr_id,Strict.roof_id ((P.link_bundle l).mp b)]⟩
  exact k b

variable (P)

theorem exists_normal (A) : ∃ l, P.Normal A l := by
  obtain ⟨m,h,s⟩ := P.exists_aligned (Strict.roof A).src
  have b : V.Bundle m.tgt := by
    rw [← P.link_bundle,s]
    exact Strict.roof_src A
  obtain ⟨f,t,j,e,r⟩ := Strict.rename
    (p := (Arr.comp (P.c.arr (Strict.roof A))  (m.iso.inv))) (by (focus (rename_i auxH1 auxH0; exact Epi.comp (Map.epi_arr (c P) (Strict.roof_epi A) (Map.dom_all (c P) (src (Strict.roof A))) (Map.dom_all (c P) (tgt (Strict.roof A)))) (Iso.epi (Iso.inv (Map.Link.isIso m))) (Eq.trans (Eq.trans (tgt_inv (Map.Link.iso m)) (Eq.trans (Map.Link.src_iso m) (congrArg (fun x => (c P).5 x) s))) (Eq.symm (Map.src_arr (c P) (Strict.roof A)))))))
    (by rw [src_comp,src_inv,Map.Link.tgt_iso]; exact b)
    (P.can.iso A) (by (focus (rename_i auxH1 auxH0; exact Eq.trans (src_i P A) (Eq.symm (congrArg (fun x => (η V).5 x) (Eq.trans (tgt_comp (Map.arr (c P) (Strict.roof A)) (inv (Map.Link.iso m))) (Eq.trans (Map.tgt_arr (c P) (Strict.roof A)) (congrArg (fun x => (c P).5 x) (Strict.roof_tgt A)))))))))
  rw [tgt_comp,Map.tgt_arr,Strict.roof_tgt] at t r
  let l : P.c.Link := ⟨A,f.tgt,by (focus (rename_i auxH1 auxH0; exact Map.dom_all (c P) A)),f,by (focus (rename_i auxH1 auxH0; exact Iff.mpr on_iff ⟨t, Eq.refl (tgt f)⟩)),j⟩
  refine ⟨l, normal rfl e (fun nb => ⟨m,s,h,?_⟩)⟩
  exact r ((P.bundle _).not.mp nb)

def link (A) := (P.exists_normal A).choose

theorem normal_link (A) : P.Normal A (P.link A) := (P.exists_normal A).choose_spec

theorem src_link (A) : (P.link A).src = A := (P.normal_link A).src

theorem aligned_link (A) : P.Aligned (P.link A) := (P.normal_link A).aligned

theorem roof_link (A) :
    (P.link (Strict.roof A).src).arr (P.link A) (Strict.roof A) =
      Strict.roof (P.link A).tgt :=
  (P.normal_link A).roof (P.src_link _) (P.aligned_link _)

theorem eq_link (s : l.src = A) (h : P.Aligned l)
    (k : ¬W.Bundle A → ¬V.Bundle l.tgt → ∃ m : P.c.Link,
      m.src = (Strict.roof A).src ∧ P.Aligned m ∧
      m.arr l (Strict.roof A) = Strict.roof l.tgt) :
    P.link A = l :=
  (P.normal_link A).unique <| normal s h (fun nb =>
    k nb ((P.link_bundle l).not.mp (by rwa [s])))

theorem eq_link_bundle (s : l.src = A) (h : P.Aligned l) (b : W.Bundle A) :
    P.link A = l := P.eq_link s h (fun nb => (nb b).elim)

end Adjustment
end Conjectures.Bsd.SeedC03.Coh.SF
end
-- C03.Strict.Aligned
section
namespace Conjectures.Bsd.SeedC03.Coh.SF
open Sheet Sheet.Ob Sheet.Arr

namespace Adjustment
variable {W V : Coh} [W.Strict] [V.Strict]
variable {P : Adjustment W V}
variable {l m : P.c.Link}

variable {f : W.C.Arr}

theorem align_post (h : P.Aligned m) (hf : (Arr.On (f)  (l.src)  (m.src)))
    (e : V.η.arr (l.arr m f) = P.g.arr (W.η.arr f)) :
    (Arr.comp (P.g.arr (W.η.arr f))  (V.η.arr l.iso)) =
      (Arr.comp (P.g.arr (W.η.arr f))  (P.i l.src)) := by
  calc
    _ = (Arr.comp (V.η.arr m.iso)  (V.η.arr (P.c.arr f))) := by
      (focus (rewrite [← e, ← Map.arr_comp, Map.Link.arr_iso, Map.arr_comp]; rotate_left; (focus (rename_i auxH1 auxH0; exact Eq.trans (Eq.trans (Map.tgt_arr (c P) f) (congrArg (fun x => (c P).5 x) (And.right (Iff.mp on_iff hf)))) (Eq.symm (Map.Link.src_iso m)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (src (Map.arr (c P) f)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (tgt (Map.arr (c P) f)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (tgt (Map.Link.iso m)))); (focus (rename_i auxH1 auxH0; exact And.left (Iff.mp on_iff hf))); (focus (rename_i auxH1 auxH0; exact Eq.trans (Map.Link.tgt_iso l) (Eq.symm (Map.Link.src_arr l m f)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (src (Map.Link.iso l)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (tgt (Map.Link.iso l)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (tgt (Map.Link.arr l m f)))); with_reducible rfl))
    _ = _ := by rw [h.eqn, ← hf.tgt, ← hf.src, P.can.natural]

theorem aligned_of_mono (h : P.Aligned m) (hf : (Arr.On (f)  (l.src)  (m.src)))
    (mono : f.Mono)
    (e : V.η.arr (l.arr m f) = P.g.arr (W.η.arr f)) :
    P.Aligned l := by
  have k := congrArg Arr.src e
  rw [Map.src_arr,Map.Link.src_arr] at k
  exact Mono.cancel (by (focus (rename_i auxH1 auxH0; exact Map.mono_arr (g P) (Map.mono_arr (η W) mono (Map.dom_all (η W) (src f)) (Map.dom_all (η W) (tgt f))) (Map.dom_all (g P) (src (Map.arr (η W) f))) (Map.dom_all (g P) (tgt (Map.arr (η W) f)))))) (by (focus (rename_i auxH1 auxH0; exact Eq.trans (Eq.trans (Map.tgt_arr (η V) (Map.Link.iso l)) (Eq.trans (congrArg (fun x => (η V).5 x) (Map.Link.tgt_iso l)) (Eq.trans k (Eq.trans (Map.src_arr (g P) (Map.arr (η W) f)) (congrArg (fun x => (g P).5 x) (Eq.trans (Map.src_arr (η W) f) (congrArg (fun x => (η W).5 x) (And.left (Iff.mp on_iff hf))))))))) (Eq.symm (Eq.trans (Map.src_arr (g P) (Map.arr (η W) f)) (congrArg (fun x => (g P).5 x) (Eq.trans (Map.src_arr (η W) f) (congrArg (fun x => (η W).5 x) (And.left (Iff.mp on_iff hf)))))))))) (by (focus (rename_i auxH1 auxH0; exact Eq.trans (tgt_i P (Map.Link.src l)) (Eq.symm (Eq.trans (Map.src_arr (g P) (Map.arr (η W) f)) (congrArg (fun x => (g P).5 x) (Eq.trans (Map.src_arr (η W) f) (congrArg (fun x => (η W).5 x) (And.left (Iff.mp on_iff hf)))))))))) (align_post h hf e)

theorem aligned_of_epi (h : P.Aligned l) (hf : (Arr.On (f)  (l.src)  (m.src)))
    (epi : f.Epi)
    (e : V.η.arr (l.arr m f) = P.g.arr (W.η.arr f)) :
    P.Aligned m := by
  have u : (V.η.arr (P.c.arr f)).Epi := by (focus (rename_i auxH1 auxH0; exact Map.epi_arr (η V) (Map.epi_arr (c P) epi (Map.dom_all (c P) (src f)) (Map.dom_all (c P) (tgt f))) (Map.dom_all (η V) (src (Map.arr (c P) f))) (Map.dom_all (η V) (tgt (Map.arr (c P) f)))))
  apply u.cancel (by (focus (rename_i auxH1 auxH0; exact Eq.trans (Eq.trans (Map.tgt_arr (η V) (Map.arr (c P) f)) (congrArg (fun x => (η V).5 x) (Eq.trans (Map.tgt_arr (c P) f) (congrArg (fun x => (c P).5 x) (And.right (Iff.mp on_iff hf)))))) (Eq.symm (Eq.trans (Map.src_arr (η V) (Map.Link.iso m)) (congrArg (fun x => (η V).5 x) (Map.Link.src_iso m))))))) (by (focus (rename_i auxH1 auxH0; exact Eq.trans (Eq.trans (Map.tgt_arr (η V) (Map.arr (c P) f)) (congrArg (fun x => (η V).5 x) (Eq.trans (Map.tgt_arr (c P) f) (congrArg (fun x => (c P).5 x) (And.right (Iff.mp on_iff hf)))))) (Eq.symm (src_i P (Map.Link.src m))))))
  (focus (rewrite [← Map.arr_comp, ← Map.Link.arr_iso, Map.arr_comp, e, h.eqn,
    ← hf.src, ← hf.tgt, P.can.natural]; rotate_left; (focus (rename_i auxH1 auxH0; exact Eq.trans (Map.Link.tgt_iso l) (Eq.symm (Map.Link.src_arr l m f)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (src (Map.Link.iso l)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (tgt (Map.Link.iso l)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (tgt (Map.Link.arr l m f)))); (focus (rename_i auxH1 auxH0; exact And.left (Iff.mp on_iff hf))); (focus (rename_i auxH1 auxH0; exact Eq.trans (Eq.trans (Map.tgt_arr (c P) f) (congrArg (fun x => (c P).5 x) (And.right (Iff.mp on_iff hf)))) (Eq.symm (Map.Link.src_iso m)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (src (Map.arr (c P) f)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (tgt (Map.arr (c P) f)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (tgt (Map.Link.iso m)))); with_reducible rfl))

theorem Aligned.tag (h : P.Aligned l) (r : ℝ) : P.Aligned (l.tag r) := by
  apply aligned_of_epi h (by (focus (rename_i auxH1 auxH0; exact Iff.mpr on_iff ⟨src_enter (Map.Link.src l) r, Eq.trans (tgt_enter (Map.Link.src l) r) (Eq.symm (Map.Link.src_tag l r))⟩))) (epi_enter l.src r)
  (focus (rewrite [Map.Link.arr_enter,Map.arr_enter,h.tgt,Map.arr_enter,Map.arr_enter]; rotate_left; (focus (rename_i auxH1 auxH0; exact Map.dom_all (g P) (Map.ob (η W) (Map.Link.src l)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η W) (Map.Link.src l))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (Map.Link.tgt l))); with_reducible rfl))

theorem Aligned.sub (h : P.Aligned l) {U} (u : U ≤ l.src.full) :
    P.Aligned (l.sub U) := by
  apply aligned_of_mono h (by (focus (rename_i auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.trans (src_incl (Map.Link.src l) U) (Eq.symm (Map.Link.src_sub l (Map.dom_sub (c P) (Map.Link.dom l) U))), tgt_incl (Map.Link.src l) U⟩))) (mono_incl l.src U)
  (focus (rewrite [Map.Link.arr_incl,Sheet.Map.arr_incl,h.tgt,h.cut u,Sheet.Map.arr_incl,Sheet.Map.arr_incl]; rotate_left; (focus (rename_i auxH1 auxH0; exact Map.dom_all (g P) (Map.ob (η W) (Map.Link.src l)))); (focus (rename_i auxH1 auxH0; exact Map.dom_sub (g P) (Map.dom_all (g P) (Map.ob (η W) (Map.Link.src l))) (Map.cut (η W) U))); (focus (rename_i auxH1 auxH0; exact Map.cut_le_full (η W) (Map.dom_all (η W) (Map.Link.src l)) u)); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η W) (Map.Link.src l))); (focus (rename_i auxH1 auxH0; exact Map.dom_sub (η W) (Map.dom_all (η W) (Map.Link.src l)) U)); exact u; (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (Map.Link.tgt l))); (focus (rename_i auxH1 auxH0; exact Map.dom_sub (η V) (Map.dom_all (η V) (Map.Link.tgt l)) (Map.Link.cut l U))); (focus (rename_i auxH1 auxH0; exact Map.Link.cut_le_full l U)); (focus (rename_i auxH1 auxH0; exact Map.dom_sub (c P) (Map.Link.dom l) U)); with_reducible rfl))

theorem Aligned.quot (h : P.Aligned l) {U} (u : U ≤ l.src.full) :
    P.Aligned (l.quot U) := by
  apply aligned_of_epi h (by (focus (rename_i auxH1 auxH0; exact Iff.mpr on_iff ⟨Ob.src_proj (Map.Link.src l) U, Eq.trans (Ob.tgt_proj (Map.Link.src l) U) (Eq.symm (Map.Link.src_quot l (Map.dom_quot (c P) (Map.Link.dom l) U)))⟩))) (Ob.epi_proj l.src U)
  (focus (rewrite [Map.Link.arr_proj,Sheet.Map.arr_proj,h.tgt,h.cut u,Sheet.Map.arr_proj,Sheet.Map.arr_proj]; rotate_left; (focus (rename_i auxH1 auxH0; exact Map.dom_all (g P) (Map.ob (η W) (Map.Link.src l)))); (focus (rename_i auxH1 auxH0; exact Map.dom_quot (g P) (Map.dom_all (g P) (Map.ob (η W) (Map.Link.src l))) (Map.cut (η W) U))); (focus (rename_i auxH1 auxH0; exact Map.cut_le_full (η W) (Map.dom_all (η W) (Map.Link.src l)) u)); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η W) (Map.Link.src l))); (focus (rename_i auxH1 auxH0; exact Map.dom_quot (η W) (Map.dom_all (η W) (Map.Link.src l)) U)); exact u; (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (Map.Link.tgt l))); (focus (rename_i auxH1 auxH0; exact Map.dom_quot (η V) (Map.dom_all (η V) (Map.Link.tgt l)) (Map.Link.cut l U))); (focus (rename_i auxH1 auxH0; exact Map.Link.cut_le_full l U)); (focus (rename_i auxH1 auxH0; exact Map.dom_quot (c P) (Map.Link.dom l) U)); with_reducible rfl))

theorem Aligned.plus (h : P.Aligned l) (k : P.Aligned m) : P.Aligned ((HasPlus.plus (l)  (m))) := by
  have u := h.tgt
  have v := k.tgt
  have a := align_post h (l := (HasPlus.plus (l)  (m))) (f := l.src.fst m.src) (by (focus (rename_i auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.trans (src_fst (Map.Link.src l) (Map.Link.src m)) (Eq.symm (Map.Link.src_plus l m)), tgt_fst (Map.Link.src l) (Map.Link.src m)⟩))) (by
    (focus (rewrite [Map.Link.arr_fst, Map.arr_fst,u,v,Map.arr_fst,Map.arr_fst]; rotate_left; (focus (rename_i auxH1 auxH0; exact Map.dom_all (g P) (Map.ob (η W) (Map.Link.src l)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (g P) (Map.ob (η W) (Map.Link.src m)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η W) (Map.Link.src l))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η W) (Map.Link.src m))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (Map.Link.tgt l))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (Map.Link.tgt m))); with_reducible rfl)))
  have b := align_post k (l := (HasPlus.plus (l)  (m))) (f := l.src.snd m.src) (by (focus (rename_i auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.trans (src_snd (Map.Link.src l) (Map.Link.src m)) (Eq.symm (Map.Link.src_plus l m)), tgt_snd (Map.Link.src l) (Map.Link.src m)⟩))) (by
    (focus (rewrite [Map.Link.arr_snd, Map.arr_snd,u,v,Map.arr_snd,Map.arr_snd]; rotate_left; (focus (rename_i auxH1 auxH0; exact Map.dom_all (g P) (Map.ob (η W) (Map.Link.src l)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (g P) (Map.ob (η W) (Map.Link.src m)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η W) (Map.Link.src l))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η W) (Map.Link.src m))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (Map.Link.tgt l))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (Map.Link.tgt m))); with_reducible rfl)))
  (focus (rewrite [Map.arr_fst,Map.arr_fst] at a; rotate_left; (focus (rename_i auxH1 auxH0; exact Map.dom_all (g P) (Map.ob (η W) (Map.Link.src l)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (g P) (Map.ob (η W) (Map.Link.src m)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η W) (Map.Link.src l))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η W) (Map.Link.src m)))))
  (focus (rewrite [Map.arr_snd,Map.arr_snd] at b; rotate_left; (focus (rename_i auxH1 auxH0; exact Map.dom_all (g P) (Map.ob (η W) (Map.Link.src l)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (g P) (Map.ob (η W) (Map.Link.src m)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η W) (Map.Link.src l))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η W) (Map.Link.src m)))))
  exact tgt_plus_ext (by (focus (rename_i auxH1 auxH0; exact Eq.trans (Map.tgt_arr (η V) (Map.Link.iso (HasPlus.plus l m))) (Eq.trans (congrArg (fun x => (η V).5 x) (Eq.trans (Map.Link.tgt_iso (HasPlus.plus l m)) (Map.Link.tgt_plus l m))) (Eq.trans (Map.ob_plus (η V) (Map.dom_all (η V) (Map.Link.tgt l)) (Map.dom_all (η V) (Map.Link.tgt m))) (Eq.trans (congrArg (fun x => HasPlus.plus x (Map.ob (η V) (Map.Link.tgt m))) u) (congrArg (fun x => HasPlus.plus (Map.ob (g P) (Map.ob (η W) (Map.Link.src l))) x) v))))))) (by (focus (rename_i auxH1 auxH0; exact Eq.trans (tgt_i P (Map.Link.src (HasPlus.plus l m))) (Eq.trans (congrArg (fun x => (g P).5 x) (Eq.trans (congrArg (fun x => (η W).5 x) (Map.Link.src_plus l m)) (Map.ob_plus (η W) (Map.dom_all (η W) (Map.Link.src l)) (Map.dom_all (η W) (Map.Link.src m))))) (Map.ob_plus (g P) (Map.dom_all (g P) (Map.ob (η W) (Map.Link.src l))) (Map.dom_all (g P) (Map.ob (η W) (Map.Link.src m)))))))) a b

theorem Aligned.mul (h : P.Aligned l) (k : P.Aligned m) : P.Aligned (l * m) := by
  (focus (rewrite [Aligned,Map.Link.iso_mul,Map.arr_comp,Map.arr_mul,h.eqn,k.eqn,
    Map.Link.src_mul,P.can.split]; rotate_left; (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (src (Map.Link.iso l)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (Arr.tgt (Map.Link.iso l)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (src (Map.Link.iso m)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (Arr.tgt (Map.Link.iso m)))); (focus (rename_i auxH1 auxH0; exact Eq.trans (Map.tgt_split (c P) (Map.Link.src l) (Map.Link.src m)) (Eq.symm (Eq.trans (src_mul (Map.Link.iso l) (Map.Link.iso m)) (Eq.trans (congrArg (fun x => x * src (Map.Link.iso m)) (Map.Link.src_iso l)) (congrArg (fun x => Map.ob (c P) (Map.Link.src l) * x) (Map.Link.src_iso m))))))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (src (Map.split (c P) (Map.Link.src l) (Map.Link.src m))))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (Arr.tgt (Map.split (c P) (Map.Link.src l) (Map.Link.src m))))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (Arr.tgt (Map.Link.iso l * Map.Link.iso m)))); with_reducible rfl))

theorem aligned_one (P : Adjustment W V) : P.Aligned 1 := by
  rw [Aligned,Map.Link.iso_one,Map.Link.src_one,P.can.unit]

theorem aligned_zero (P : Adjustment W V) : P.Aligned 0 := by
  have z {a : V.G.Arr} (t : a.tgt = 0) (x : V.G.El) : a x = 0 := by
    have h : a x ∈ (0 : V.G.Ob).full := by exact Cut.wt_mem (apply_mem a x) (Eq.mpr (congrArg (fun x => full x ≤ full 0) t) (le_refl (full 0)))
    simpa using h
  refine Arr.ext (by (focus (rename_i auxH1 auxH0; exact Eq.trans (Eq.trans (Map.src_arr (η V) (Map.Link.iso 0)) (congrArg (fun x => (η V).5 x) (Eq.trans (Map.Link.src_iso 0) (congrArg (fun x => (c P).5 x) (Map.Link.src_zero (c P)))))) (Eq.symm (Eq.trans (src_i P (Map.Link.src 0)) (congrArg (fun x => (η V).5 ((c P).5 x)) (Map.Link.src_zero (c P)))))))) (by (focus (rename_i auxH1 auxH0; exact Eq.trans (Eq.trans (Map.tgt_arr (η V) (Map.Link.iso 0)) (Eq.trans (congrArg (fun x => (η V).5 x) (Eq.trans (Map.Link.tgt_iso 0) (Map.Link.tgt_zero (c P)))) (Map.ob_zero (η V)))) (Eq.symm (Eq.trans (tgt_i P (Map.Link.src 0)) (Eq.trans (congrArg (fun x => (g P).5 x) (Eq.trans (congrArg (fun x => (η W).5 x) (Map.Link.src_zero (c P))) (Map.ob_zero (η W)))) (Map.ob_zero (g P)))))))) (fun x => ?_)
  exact (z (by (focus (rename_i auxH1 auxH0; exact Eq.trans (Map.tgt_arr (η V) (Map.Link.iso 0)) (Eq.trans (congrArg (fun x => (η V).5 x) (Eq.trans (Map.Link.tgt_iso 0) (Map.Link.tgt_zero (c P)))) (Map.ob_zero (η V)))))) x).trans (z (by (focus (rename_i auxH1 auxH0; exact Eq.trans (tgt_i P (Map.Link.src 0)) (Eq.trans (congrArg (fun x => (g P).5 x) (Eq.trans (congrArg (fun x => (η W).5 x) (Map.Link.src_zero (c P))) (Map.ob_zero (η W)))) (Map.ob_zero (g P)))))) x).symm

end Adjustment
end Conjectures.Bsd.SeedC03.Coh.SF
end
-- C03.Strict.Normal
section
namespace Conjectures.Bsd.SeedC03.Coh.SF
open Sheet Sheet.Ob Sheet.Arr

namespace Adjustment
variable {W V : Coh} [W.Strict] [V.Strict]
variable {P : Adjustment W V}
variable {l m : P.c.Link}

open Strict

theorem Normal.mul_src (h : P.Normal l.src l) (k : P.Normal m.src m) :
    P.Normal (l.src * m.src) (l * m) := by
  apply normal (by (focus (rename_i auxH1 auxH0; exact Map.Link.src_mul l m))) (h.aligned.mul k.aligned)
  intro nb
  have nb' : ¬ V.Bundle (l.tgt * m.tgt) := by
    rw [← Map.Link.tgt_mul,← P.link_bundle,Map.Link.src_mul]
    exact nb
  obtain ⟨n,s,a,e⟩ := h.matches_roof
  obtain ⟨n',s',a',e'⟩ := k.matches_roof
  rw [Strict.roof_mul nb]
  refine ⟨n * n',by (focus (rename_i auxH1 auxH0; exact Eq.trans (Eq.trans (Map.Link.src_mul n n') (Eq.trans (congrArg (fun x => x * Map.Link.src n') s) (congrArg (fun x => Arr.src (Strict.roof (Map.Link.src l)) * x) s'))) (Eq.symm (src_mul (Strict.roof (Map.Link.src l)) (Strict.roof (Map.Link.src m)))))),a.mul a',?_⟩
  (focus (rewrite [Map.Link.arr_mul,e,e', Map.Link.tgt_mul,Strict.roof_mul nb']; rotate_left; (focus (rename_i auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.symm s, Strict.roof_tgt (Map.Link.src l)⟩)); (focus (rename_i auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.symm s', Strict.roof_tgt (Map.Link.src m)⟩)); with_reducible rfl))

theorem Normal.plus_src (h : P.Normal l.src l) (k : P.Normal m.src m) :
    P.Normal ((HasPlus.plus (l.src)  (m.src))) ((HasPlus.plus (l)  (m))) := by
  apply normal (by (focus (rename_i auxH1 auxH0; exact Eq.refl (Map.Link.src (HasPlus.plus l m))))) (h.aligned.plus k.aligned)
  intro _
  obtain ⟨n,s,a,e⟩ := h.matches_roof
  obtain ⟨n',s',a',e'⟩ := k.matches_roof
  rw [Strict.roof_plus]
  refine ⟨(HasPlus.plus (n)  (n')),by (focus (rename_i auxH2 auxH1 _; exact Eq.trans (Eq.trans (Map.Link.src_plus n n') (Eq.trans (congrArg (fun x => HasPlus.plus x (Map.Link.src n')) s) (congrArg (fun x => HasPlus.plus (Arr.src (Strict.roof (Map.Link.src l))) x) s'))) (Eq.symm (src_plus (Strict.roof (Map.Link.src l)) (Strict.roof (Map.Link.src m)))))),a.plus a',?_⟩
  (focus (rewrite (transparency := .default) [Map.Link.arr_plus,e,e', Map.Link.tgt_plus,Strict.roof_plus]; rotate_left; (focus (rename_i auxH2 auxH1 _; exact Iff.mpr on_iff ⟨Eq.symm s, Strict.roof_tgt (Map.Link.src l)⟩)); (focus (rename_i auxH2 auxH1 _; exact Iff.mpr on_iff ⟨Eq.symm s', Strict.roof_tgt (Map.Link.src m)⟩)); rfl))

theorem Normal.tag_src (h : P.Normal l.src l) (r : ℝ) :
    P.Normal (l.src.tag r) (l.tag r) := by
  apply normal (by (focus (rename_i auxH1 auxH0; exact Map.Link.src_tag l r))) (h.aligned.tag r)
  intro _
  obtain ⟨n,s,a,e⟩ := h.matches_roof
  have t : n.tgt = (Strict.roof l.tgt).src := by simpa using congrArg Arr.src e
  have u := (Strict.roof_tag l.src r).1
  have v := (Strict.roof_tag l.tgt r).1
  refine ⟨n.tag r,by (focus (rename_i auxH2 auxH1 _; exact Eq.trans (Eq.trans (Map.Link.src_tag n r) (congrArg (fun x => Ob.tag x r) s)) (Eq.symm u))),a.tag r,?_⟩
  rw [Map.Link.tgt_tag]
  have g := congrArg (n.arr (l.tag r)) (Strict.roof_tag l.src r).2
  (focus (rewrite [Map.Link.arr_comp _ (n.tag r),Map.Link.arr_enter_of,
    Map.Link.arr_comp _ l,e,Map.Link.arr_enter,
    ← (Strict.roof_tag l.tgt r).2,t] at g; rotate_left; (focus (rename_i auxH2 auxH1 _; exact Iff.mpr on_iff ⟨Eq.symm s, Strict.roof_tgt (Map.Link.src l)⟩)); (focus (rename_i auxH2 auxH1 _; exact Iff.mpr on_iff ⟨src_enter (Map.Link.src l) r, Eq.trans (tgt_enter (Map.Link.src l) r) (Eq.symm (Map.Link.src_tag l r))⟩)); (focus (rename_i auxH2 auxH1 _; exact Eq.symm s)); (focus (rename_i auxH2 auxH1 _; exact Iff.mpr on_iff ⟨Eq.trans (src_enter (Arr.src (Strict.roof (Map.Link.src l))) r) (Eq.symm s), Eq.trans (tgt_enter (Arr.src (Strict.roof (Map.Link.src l))) r) (Eq.symm (Eq.trans (Map.Link.src_tag n r) (congrArg (fun x => Ob.tag x r) s)))⟩)); (focus (rename_i auxH2 auxH1 _; exact Iff.mpr on_iff ⟨Eq.trans u (Eq.symm (Eq.trans (Map.Link.src_tag n r) (congrArg (fun x => Ob.tag x r) s))), Eq.trans (Strict.roof_tgt (Ob.tag (Map.Link.src l) r)) (Eq.symm (Map.Link.src_tag l r))⟩))))
  exact (epi_enter ..).cancel (by (focus (rename_i auxH2 auxH1 _; exact Eq.trans (tgt_enter (Arr.src (Strict.roof (Map.Link.tgt l))) r) (Eq.symm (Eq.trans (Map.Link.src_arr (Map.Link.tag n r) (Map.Link.tag l r) (Strict.roof (Ob.tag (Map.Link.src l) r))) (Eq.trans (Map.Link.tgt_tag n r) (congrArg (fun x => Ob.tag x r) t))))))) (by (focus (rename_i auxH2 auxH1 _; exact Eq.trans (tgt_enter (Arr.src (Strict.roof (Map.Link.tgt l))) r) (Eq.symm v)))) g

theorem Normal.quot_src (h : P.Normal l.src l) {U} (u : U ≤ l.src.full) :
    P.Normal (l.src.quot U) (l.quot U) := by
  apply normal (by (focus (rename_i auxH1 auxH0; exact Map.Link.src_quot l (Map.dom_quot (c P) (Map.Link.dom l) U)))) (h.aligned.quot u)
  intro nb
  have nb' : ¬ V.Bundle (l.tgt.quot (l.cut U)) := by
    (focus (rewrite [← Map.Link.tgt_quot,← P.link_bundle,Map.Link.src_quot]; rotate_left; (focus (rename_i auxH1 auxH0; exact Map.dom_quot (c P) (Map.Link.dom l) U)); (focus (rename_i auxH1 auxH0; exact Map.dom_quot (c P) (Map.Link.dom l) U))))
    exact nb
  obtain ⟨n,s,a,e⟩ := h.matches_roof
  rw [Strict.roof_quot u nb]
  refine ⟨n,by (focus (rename_i auxH1 auxH0; exact Eq.trans s (Eq.symm (src_comp (Ob.proj (Map.Link.src l) U) (Strict.roof (Map.Link.src l)))))),a,?_⟩
  (focus (rewrite [Map.Link.arr_comp _ l,e,Map.Link.arr_proj,Map.Link.tgt_quot,Strict.roof_quot _ nb']; rotate_left; (focus (rename_i auxH1 auxH0; exact Map.Link.cut_le_full l U)); (focus (rename_i auxH1 auxH0; exact Map.dom_quot (c P) (Map.Link.dom l) U)); (focus (rename_i auxH1 auxH0; exact Map.dom_quot (c P) (Map.Link.dom l) U)); (focus (rename_i auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.symm s, Strict.roof_tgt (Map.Link.src l)⟩)); (focus (rename_i auxH1 auxH0; exact Iff.mpr on_iff ⟨Ob.src_proj (Map.Link.src l) U, Eq.trans (Ob.tgt_proj (Map.Link.src l) U) (Eq.symm (Map.Link.src_quot l (Map.dom_quot (c P) (Map.Link.dom l) U)))⟩)); with_reducible rfl))

theorem Normal.sub_src (h : P.Normal l.src l) {U} (u : U ≤ l.src.full) :
    P.Normal (l.src.sub U) (l.sub U) := by
  apply normal (by (focus (rename_i auxH1 auxH0; exact Map.Link.src_sub l (Map.dom_sub (c P) (Map.Link.dom l) U)))) (h.aligned.sub u)
  intro nb
  have nb' : ¬ V.Bundle (l.tgt.sub (l.cut U)) := by
    (focus (rewrite [← Map.Link.tgt_sub,← P.link_bundle,Map.Link.src_sub]; rotate_left; (focus (rename_i auxH1 auxH0; exact Map.dom_sub (c P) (Map.Link.dom l) U)); (focus (rename_i auxH1 auxH0; exact Map.dom_sub (c P) (Map.Link.dom l) U))))
    exact nb
  obtain ⟨n,s,a,e⟩ := h.matches_roof
  have t : n.tgt = (Strict.roof l.tgt).src := by simpa using congrArg Arr.src e
  have z := congrArg Arr.src (Strict.roof_sub u nb)
  rw [src_comp,src_comp,Ob.src_incl] at z
  refine ⟨n.sub ((Strict.roof l.src).comap U),by (focus (rename_i auxH1 auxH0; exact Eq.trans (Eq.trans (Map.Link.src_sub n (Map.dom_sub (c P) (Map.Link.dom n) (comap (Strict.roof (Map.Link.src l)) U))) (congrArg (fun x => sub x (comap (Strict.roof (Map.Link.src l)) U)) s)) (Eq.symm z))),a.sub (by (focus (rename_i auxH1 auxH0; exact le_trans (comap_le_full (Strict.roof (Map.Link.src l)) U) (Eq.mpr (congrArg (fun x => full (Arr.src (Strict.roof (Map.Link.src l))) ≤ full x) s) (le_refl (full (Arr.src (Strict.roof (Map.Link.src l))))))))),?_⟩
  (focus (rewrite [Map.Link.tgt_sub]; rotate_left; (focus (rename_i auxH1 auxH0; exact Map.dom_sub (c P) (Map.Link.dom l) U))))
  have g := congrArg ((n.sub ((Strict.roof l.src).comap U)).arr l) (Strict.roof_sub u nb)
  (focus (rewrite [Map.Link.arr_comp _ (l.sub U),Map.Link.arr_incl,
    Map.Link.arr_comp _ n,Map.Link.arr_incl_of,Map.Link.cut_comap _ l,e,t,
    ← Strict.roof_sub _ nb'] at g; rotate_left; (focus (rename_i auxH1 auxH0; exact Map.Link.cut_le_full l U)); (focus (rename_i auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.symm s, Strict.roof_tgt (Map.Link.src l)⟩)); (focus (rename_i auxH1 auxH0; exact Eq.symm s)); (focus (rename_i auxH1 auxH0; exact Map.dom_sub (c P) (Map.dom_all (c P) (Arr.src (Strict.roof (Map.Link.src l)))) (comap (Strict.roof (Map.Link.src l)) U))); (focus (rename_i auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.trans (src_incl (Arr.src (Strict.roof (Map.Link.src l))) (comap (Strict.roof (Map.Link.src l)) U)) (Eq.symm (Eq.trans (Map.Link.src_sub n (Map.dom_sub (c P) (Map.Link.dom n) (comap (Strict.roof (Map.Link.src l)) U))) (congrArg (fun x => sub x (comap (Strict.roof (Map.Link.src l)) U)) s))), Eq.trans (tgt_incl (Arr.src (Strict.roof (Map.Link.src l))) (comap (Strict.roof (Map.Link.src l)) U)) (Eq.symm s)⟩)); (focus (rename_i auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.symm s, Strict.roof_tgt (Map.Link.src l)⟩)); (focus (rename_i auxH1 auxH0; exact Map.dom_sub (c P) (Map.Link.dom l) U)); (focus (rename_i auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.trans z (Eq.symm (Eq.trans (Map.Link.src_sub n (Map.dom_sub (c P) (Map.Link.dom n) (comap (Strict.roof (Map.Link.src l)) U))) (congrArg (fun x => sub x (comap (Strict.roof (Map.Link.src l)) U)) s))), Eq.trans (Strict.roof_tgt (sub (Map.Link.src l) U)) (Eq.symm (Map.Link.src_sub l (Map.dom_sub (c P) (Map.Link.dom l) U)))⟩)); (focus (rename_i auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.trans (src_incl (Map.Link.src l) U) (Eq.symm (Map.Link.src_sub l (Map.dom_sub (c P) (Map.Link.dom l) U))), tgt_incl (Map.Link.src l) U⟩))))
  exact (mono_incl ..).cancel (by (focus (rename_i auxH1 auxH0; exact Eq.trans (Eq.trans (Map.Link.tgt_arr (Map.Link.sub n (comap (Strict.roof (Map.Link.src l)) U)) (Map.Link.sub l U) (Strict.roof (sub (Map.Link.src l) U))) (Map.Link.tgt_sub l (Map.dom_sub (c P) (Map.Link.dom l) U))) (Eq.symm (src_incl (Map.Link.tgt l) (Map.Link.cut l U)))))) (by (focus (rename_i auxH1 auxH0; exact Eq.trans (Strict.roof_tgt (sub (Map.Link.tgt l) (Map.Link.cut l U))) (Eq.symm (src_incl (Map.Link.tgt l) (Map.Link.cut l U)))))) g

variable (P) (A B : W.C.Ob)

theorem normal_src : P.Normal (P.link A).src (P.link A) := by
  rw [src_link]
  exact P.normal_link A

theorem link_zero : P.link 0 = 0 :=
  P.eq_link_bundle (by (focus (rename_i auxH1 auxH0; exact Eq.refl (Map.Link.src 0)))) P.aligned_zero W.bundle_zero

theorem link_one : P.link 1 = 1 :=
  P.eq_link_bundle (by (focus (rename_i auxH1 auxH0; exact Map.Link.src_one (c P)))) P.aligned_one W.bundle_one

theorem link_mul : P.link (A * B) = P.link A * P.link B := by
  apply (P.normal_link _).unique
  simpa only [src_link] using (P.normal_src A).mul_src (P.normal_src B)

theorem link_plus : P.link ((HasPlus.plus (A)  (B))) = (HasPlus.plus (P.link A)  (P.link B)) := by
  apply (P.normal_link _).unique
  simpa only [src_link] using (P.normal_src A).plus_src (P.normal_src B)

theorem link_tag (r) : P.link (A.tag r) = (P.link A).tag r := by
  apply (P.normal_link _).unique
  simpa only [src_link] using (P.normal_src A).tag_src r

theorem link_sub {U} (u : U ≤ A.full) : P.link (A.sub U) = (P.link A).sub U := by
  apply (P.normal_link _).unique
  simpa only [src_link] using (P.normal_src A).sub_src (U := U) (by (focus (rename_i auxH1 auxH0; exact le_trans u (Eq.mpr (congrArg (fun x => full A ≤ full x) (src_link P A)) (le_refl (full A))))))

theorem link_quot {U} (u : U ≤ A.full) : P.link (A.quot U) = (P.link A).quot U := by
  apply (P.normal_link _).unique
  simpa only [src_link] using (P.normal_src A).quot_src (U := U) (by (focus (rename_i auxH1 auxH0; exact le_trans u (Eq.mpr (congrArg (fun x => full A ≤ full x) (src_link P A)) (le_refl (full A))))))

end Adjustment
end Conjectures.Bsd.SeedC03.Coh.SF
end

end

noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.RadcomC09C10
open Conjectures.Bsd.RadcomMegaC11C13 (UPBundleExists)
open Conjectures.Bsd.RadcomMegaC09C10.Coh.Ultra (Const idCohStrong)
open Conjectures.Bsd.RadcomMegaC09C10.Coh.Limit (DiagTheory)
open Conjectures.Bsd.RadcomC06Faithful
open Filter Topology
open scoped Classical

open Conjectures.Bsd.RadcomMegaC07C08 (cohN cohNuEta pullCharge_apply pp_cut_full pp_cut_im)
open Conjectures.Bsd.RadcomMegaC07C08.Narrow (widenArr)
open Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SeedC08
open Conjectures.Bsd.SeedC07
/- Adapted from Conjectures.Bsd.ClosureRadcomStrongBuildTheory.Step9. -/
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
private theorem zeroDiff {T : Type*} [AddGroup T] {x y : T} : x-y = 0 ↔ x=y := sub_eq_zero
section
namespace Conjectures.Bsd.SeedC03.Envelope

open Sheet

structure Logbook (W V : Coh) (g : W.G.Map V.G)
    (R : W.C.Ob → V.C.Ob → Prop) : Prop where
  left {A B} : R A B → W.Bundle A
  right {A B} : R A B → V.Bundle B
  eta {A B} : R A B → V.η.ob B = g.ob (W.η.ob A)
  one : R 1 1
  mul {A B A' B'} : R A B → R A' B' → R (A * A') (B * B')
  plus {A B A' B'} : R A B → R A' B' → R ((HasPlus.plus (A)  (A'))) ((HasPlus.plus (B)  (B')))
  covers {A} : W.Bundle A → ∃ A' B, R A' B ∧ ∃ f, ((Arr.On (f)  (A)  (A'))) ∧ f.Iso

class Transports : Prop where
  extend {W V : Coh} [W.Strict] [V.Strict]
      {g : W.G.Map V.G} [g.Total] [g.PP] [g.Sym] [g.Strict]
      {R : W.C.Ob → V.C.Ob → Prop}
      (h : Logbook W V g R)
      (rk : ∀ X, (g.ob X).rk = X.rk)
      (pres : ∀ ⦃A B X⦄, R A B → W.Reg A X →
        V.Reg B (g.cut X) ∧ V.deg B (g.cut X) = W.deg A X) :
    ∃ F : W.Map V, F.Over g ∧ ∀ ⦃A B⦄, R A B → F.c.ob A = B

end Conjectures.Bsd.SeedC03.Envelope
end
-- Cat.Abel.Tile
section
namespace Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr

structure Tile (C : Sheet) where
  X : C.Ob
  hi : C.Cut
  lo : C.Cut
  led : lo ≤ hi
  bound : hi ≤ X.full

namespace Tile

variable {C : Sheet} (I J : Tile C)

lemma low : I.lo ≤ I.X.full := I.led.trans I.bound
lemma ext {P Q : Tile C} (a : P.X = Q.X) (b : P.hi = Q.hi) (c : P.lo = Q.lo) : P = Q := by
  cases P
  cases Q
  simp_all


def sub (X : C.Ob) (U : C.Cut) (h : U ≤ X.full) : Tile C :=
  ⟨X, U, ⊥, bot_le, h⟩

def all (X : C.Ob) : Tile C := sub X X.full le_rfl

@[simp] lemma all_X (X : C.Ob) : (all X).X = X := rfl
@[simp] lemma all_hi (X : C.Ob) : (all X).hi = X.full := rfl
@[simp] lemma all_lo (X : C.Ob) : (all X).lo = ⊥ := rfl

instance : HasPlus (Tile C) := ⟨fun i j =>
  ⟨_, i.X.box j.X i.hi j.hi, i.X.box j.X i.lo j.lo,
    Ob.box_mono i.led j.led, box_le_full ..⟩⟩

@[simp] lemma plus_X : ((HasPlus.plus (I)  (J))).X = (HasPlus.plus (I.X)  (J.X)) := rfl
lemma plus_hi : ((HasPlus.plus (I)  (J))).hi = I.X.box J.X I.hi J.hi := rfl
lemma plus_lo : ((HasPlus.plus (I)  (J))).lo = I.X.box J.X I.lo J.lo := rfl

lemma all_plus (X Y : C.Ob) : all ((HasPlus.plus (X)  (Y))) = (HasPlus.plus (all X)  (all Y)) := by
  apply Tile.ext <;> simp [plus_hi, plus_lo]

lemma all_injective : Function.Injective (all (C := C)) :=
  fun _ _ h => congrArg Tile.X h

end Tile

variable {C : Sheet}

structure Leg (I J : Tile C) (a : C.Arr) : Prop where
  on : (Arr.On (a)  (I.X)  (J.X))
  hi : a.map I.hi ≤ J.hi

structure Carries (I J : Tile C) (a : C.Arr) : Prop extends Leg I J a where
  lo : a.map I.lo ≤ J.lo

variable {I J K : Tile C} {a b : C.Arr} {x : C.El}

lemma Leg.num (h : Leg I J a) (hx : x ∈ I.hi) : a x ∈ J.hi :=
  map_le_iff.mp h.hi _ hx

lemma Carries.den (h : Carries I J a) (hx : x ∈ I.lo) : a x ∈ J.lo :=
  map_le_iff.mp h.lo _ hx

lemma Leg.comp (k : Leg J K b) (h : Leg I J a) : Leg I K ((Arr.comp (b)  (a))) :=
  ⟨k.on.comp h.on, map_le_iff.mpr fun _ hx => k.num (h.num hx)⟩

lemma Carries.comp (k : Carries J K b) (h : Carries I J a) :
    Carries I K ((Arr.comp (b)  (a))) :=
  ⟨k.toLeg.comp h.toLeg, map_le_iff.mpr fun _ hx => k.den (h.den hx)⟩

lemma Leg.add (h : Leg I J a) (k : Leg I J b) : Leg I J (a + b) :=
  ⟨⟨h.on.src, h.on.tgt⟩, map_le_iff.mpr fun _ hx => by
    rw [add_apply (h.on.par k.on)]
    exact J.hi.add_mem (h.num hx) (k.num hx)⟩

lemma Carries.add (h : Carries I J a) (k : Carries I J b) :
    Carries I J (a + b) :=
  ⟨h.toLeg.add k.toLeg, map_le_iff.mpr fun _ hx => by
    rw [add_apply (h.on.par k.on)]
    exact J.lo.add_mem (h.den hx) (k.den hx)⟩

lemma Carries.neg (h : Carries I J a) : Carries I J (-a) :=
  ⟨⟨h.on.neg, map_le_iff.mpr fun _ hx => J.hi.neg_mem (h.num hx)⟩,
    map_le_iff.mpr fun _ hx => J.lo.neg_mem (h.den hx)⟩

lemma Carries.zero (I J : Tile C) : Carries I J (I.X.zero J.X) :=
  ⟨⟨on_self _, map_le_iff.mpr fun _ _ => J.hi.zero_mem⟩,
    map_le_iff.mpr fun _ _ => J.lo.zero_mem⟩

lemma Carries.byId (e : I.X = J.X) (hn : I.hi ≤ J.hi) (hd : I.lo ≤ J.lo) :
    Carries I J I.X.id :=
  ⟨⟨⟨rfl, e⟩, map_le_iff.mpr fun _ hx => hn (id_mem_of_mem _ hx)⟩,
    map_le_iff.mpr fun _ hx => hd (id_mem_of_mem _ hx)⟩

lemma Carries.id (I : Tile C) : Carries I I I.X.id :=
  .byId rfl le_rfl le_rfl

lemma Leg.id (I : Tile C) : Leg I I I.X.id := (Carries.id I).toLeg

lemma Carries.all {X Y : C.Ob} (h : (Arr.On (a)  (X)  (Y))) :
    Carries (.all X) (.all Y) a :=
  ⟨⟨h, map_le_iff.mpr fun x _ => h.apply_mem x⟩,
    by simp⟩

lemma Carries.fst (I J : Tile C) : Carries ((HasPlus.plus (I)  (J))) I (I.X.fst J.X) :=
  ⟨⟨on_self _, map_le_iff.mpr fun _ hx => (mem_box.mp hx).2.1⟩,
   map_le_iff.mpr fun _ hx => (mem_box.mp hx).2.1⟩

lemma Carries.snd (I J : Tile C) : Carries ((HasPlus.plus (I)  (J))) J (I.X.snd J.X) :=
  ⟨⟨on_self _, map_le_iff.mpr fun _ hx => (mem_box.mp hx).2.2⟩,
   map_le_iff.mpr fun _ hx => (mem_box.mp hx).2.2⟩

lemma Carries.inl (I J : Tile C) : Carries I ((HasPlus.plus (I)  (J))) (I.X.inl J.X) :=
  ⟨⟨on_self _, le_sup_left⟩, le_sup_left⟩

lemma Carries.inr (I J : Tile C) : Carries J ((HasPlus.plus (I)  (J))) (I.X.inr J.X) :=
  ⟨⟨on_self _, le_sup_right⟩, le_sup_right⟩

end Conjectures.Bsd.SeedC03.Sheet.Abel

namespace Conjectures.Bsd.SeedC03.Sheet.Abel

structure Realization (C D : Sheet) where
  obj : Tile C → D.Ob
  bij : Function.Bijective obj
  zero : obj (.all 0) = 0
  plus (I J) : obj ((HasPlus.plus (I)  (J))) = (HasPlus.plus (obj I)  (obj J))
  cls : Tile C → C.El → D.El
  mem {I : Tile C} {x} : x ∈ I.hi → cls I x ∈ (obj I).full
  surj (I : Tile C) {y} : y ∈ (obj I).full → ∃ x ∈ I.hi, cls I x = y
  add {I : Tile C} {x y} : x ∈ I.hi → y ∈ I.hi → cls I (x + y) = cls I x + cls I y
  ker {I : Tile C} {x} : x ∈ I.hi → (cls I x = 0 ↔ x ∈ I.lo)
  zip {I J : Tile C} {x y} : x ∈ I.hi → y ∈ J.hi →
    cls ((HasPlus.plus (I)  (J))) (I.X.zip J.X x y) = (obj I).zip (obj J) (cls I x) (cls J y)
  pull (I : Tile C) (V : D.Cut) :
    ∃ U : C.Cut, ∀ x, x ∈ U ↔ x ∈ I.hi ∧ cls I x ∈ V
  induces {I J a} (h : Carries I J a) :
    ∃ f, ((Arr.On (f)  (obj I)  (obj J))) ∧ ∀ x ∈ I.hi, f (cls I x) = cls J (a x)

end Conjectures.Bsd.SeedC03.Sheet.Abel
end
-- Cat.Abel.Defs
section
namespace Conjectures.Bsd.SeedC03.Sheet.Map

variable {C D E : Sheet}

class Spans (j : C.Map D) : Prop where
  presents (A : D.Ob) : ∃ X, j.Dom X ∧ ∃ P i p,
    ((Arr.On (i)  (P)  (j.ob X))) ∧ i.Mono ∧ ((Arr.On (p)  (P)  (A))) ∧ p.Epi

theorem presents (j : C.Map D) [j.Spans] (A : D.Ob) : ∃ X, j.Dom X ∧ ∃ P i p,
    ((Arr.On (i)  (P)  (j.ob X))) ∧ i.Mono ∧ ((Arr.On (p)  (P)  (A))) ∧ p.Epi :=
  Spans.presents A

class FlatImage [D.Tensor] (j : C.Map D) : Prop where
  flat_sub {X : C.Ob} {P : D.Ob} {i : D.Arr} :
    j.Dom X → ((Arr.On (i)  (P)  (j.ob X))) → i.Mono → P.Flat

instance [D.Tensor] [D.Biexact] (j : C.Map D) : j.FlatImage where
  flat_sub _ _ _ := Biexact.flat _

structure ExtendsAlong (H : D.Map E) (j : C.Map D) (F : C.Map E)
    [H.PP] [j.PP] [F.PP] : Prop where
  dom {X} : j.Dom X → F.Dom X
  ob (X) : j.Dom X → H.ob (j.ob X) = F.ob X
  arr (f : C.Arr) : j.Dom f.src → j.Dom f.tgt → H.arr (j.arr f) = F.arr f
  cut (X) : j.Dom X → ∀ U, U ≤ X.full → H.cut (j.cut U) = F.cut U

structure ExtendsSymAlong [C.Tensor] [D.Tensor] [E.Tensor]
    (H : D.Map E) (j : C.Map D) (F : C.Map E) [H.Sym] [j.Sym] [F.Sym] : Prop where
  unit : (Arr.comp (H.unit)  (H.arr j.unit)) = F.unit
  split (X Y) : j.Dom X → j.Dom Y →
    (Arr.comp (H.split (j.ob X) (j.ob Y))  (H.arr (j.split X Y))) = F.split X Y

structure GeneratorIso (j : C.Map D) (H K : D.Map E) [H.PP] [K.PP]
    (a : C.Ob → E.Arr) : Prop where
  on (X) : j.Dom X → ((Arr.On (a X)  (H.ob (j.ob X))  (K.ob (j.ob X))))
  iso (X) : j.Dom X → (a X).Iso
  natural (f : C.Arr) : j.Dom f.src → j.Dom f.tgt →
    (Arr.comp (K.arr (j.arr f))  (a f.src)) = (Arr.comp (a f.tgt)  (H.arr (j.arr f)))
  cuts (X) : j.Dom X → ∀ U, U ≤ (j.ob X).full →
    (a X).map (H.cut U) = K.cut U

end Conjectures.Bsd.SeedC03.Sheet.Map
end
-- Cat.Abel.Window
section
namespace Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr

variable {C D : Sheet}

structure Window (j : C.Map D) [j.PP] (I : Tile C) extends Slice D where
  dom : j.Dom I.X
  valid : toSlice.Valid
  eq_host : host = j.ob I.X
  eq_hi : toSlice.hi = j.cut I.hi
  eq_lo : toSlice.lo = j.cut I.lo

namespace Window

variable {j : C.Map D} [j.PP] {I : Tile C} (A : Window j I)

lemma i_on : (Arr.On (A.i)  (A.mid)  (j.ob I.X)) :=
  A.eq_host ▸ A.valid.i

lemma i_im : A.i.im = j.cut I.hi := A.eq_hi

def full (j : C.Map D) [j.PP] (X : C.Ob) (h : j.Dom X) : Window j (.all X) where
  toSlice := (j.ob X).whole
  dom := h
  valid := ⟨on_self _, on_self _, mono_id _, epi_id _⟩
  eq_host := rfl
  eq_hi := (im_id (j.ob X)).trans (Map.PP.full X h).symm
  eq_lo := by
    change (j.ob X).id.map ((j.ob X).id.ker) = j.cut ⊥
    rw [ker_id, Arr.map_bot]
    exact (Map.PP.bot (F := j)).symm

end Window

structure Book (j : C.Map D) [j.PP] [j.Total] where
  page (I : Tile C) : Window j I
  bij : Function.Bijective (fun I => (page I).obj)
  page_all (X : C.Ob) : page (.all X) = Window.full j X (Map.Total.all _)

variable {j : C.Map D} [j.PP] [j.Total]

def Book.idx (b : Book j) : Tile C ≃ D.Ob :=
  Equiv.ofBijective _ b.bij

lemma Book.idx_apply (b : Book j) (I) : b.idx I = (b.page I).obj := rfl

lemma Book.idx_all (b : Book j) (X : C.Ob) : b.idx (.all X) = j.ob X := by
  rw [idx_apply, b.page_all]
  rfl

lemma Book.injective (b : Book j) : Function.Injective j.ob := by
  intro X Y h
  rw [← b.idx_all, ← b.idx_all] at h
  exact Tile.all_injective (b.idx.injective h)

lemma Book.spans (b : Book j) : j.Spans where
  presents X := by
    obtain ⟨I, rfl⟩ := b.bij.2 X
    let A := b.page I
    exact ⟨I.X, A.dom, A.mid, A.i, A.p, A.i_on, A.valid.mono, A.valid.p, A.valid.epi⟩

end Conjectures.Bsd.SeedC03.Sheet.Abel

namespace Conjectures.Bsd.SeedC03.Sheet.Abel

lemma choose_fixed {α β : Type*} {Data : β → Type*} (P : ∀ b, Data b → Prop)
    {i : α → β} (hinj : Function.Injective i)
    (d : ∀ a, Data (i a)) (hd : ∀ a, P _ (d a)) (hex : ∀ b, ∃ v, P b v) :
    ∃ f : ∀ b, Data b, (∀ b, P b (f b)) ∧ ∀ a, f (i a) = d a := by
  have h (b) : ∃ v : Data b, P b v ∧ ∀ a, i a = b → HEq v (d a) := by
    by_cases e : ∃ a, i a = b
    · obtain ⟨a, rfl⟩ := e
      exact ⟨d a, hd a, fun _ e => by cases hinj e; rfl⟩
    · obtain ⟨v, hv⟩ := hex b
      exact ⟨v, hv, fun a h => (e ⟨a,h⟩).elim⟩
  choose f hf e using h
  exact ⟨f, hf, fun a => eq_of_heq (e _ a rfl)⟩

end Conjectures.Bsd.SeedC03.Sheet.Abel
end
-- Cat.Abel.Class
section
namespace Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr

variable {C D : Sheet} {I : Tile C}
variable {j : C.Map D} [j.PP] {x y : D.El}

namespace Window

open Classical in

def cls (A : Window j I) (x : D.El) : D.El :=
  if h : x ∈ A.hi then (A.valid.mem_hi.mp h).choose else 0

variable (A : Window j I)

lemma rel_cls (hx : x ∈ j.cut I.hi) : A.Rel x (A.cls x) := by
  rw [← A.eq_hi] at hx
  unfold cls
  rw [dite_eq_left hx]
  exact Exists.choose_spec _

lemma of_rel (r : A.Rel x y) : x ∈ j.cut I.hi ∧ A.cls x = y := by
  have h := A.eq_hi ▸ r.hi
  exact ⟨h, A.valid.unique (A.rel_cls h) r⟩

lemma cls_i (x) : A.cls (A.i x) = A.p x :=
  (A.of_rel (A.valid.rel x)).2

lemma surj (hx : x ∈ A.obj.full) : ∃ y ∈ j.cut I.hi, A.cls y = x := by
  obtain ⟨y, r⟩ := A.valid.exists_rel hx
  exact ⟨y, A.of_rel r⟩

lemma mem (hx : x ∈ j.cut I.hi) : A.cls x ∈ A.obj.full :=
  A.valid.obj_mem (A.rel_cls hx)

lemma add (hx : x ∈ j.cut I.hi) (hy : y ∈ j.cut I.hi) :
    A.cls (x + y) = A.cls x + A.cls y :=
  (A.of_rel ((A.rel_cls hx).add (A.rel_cls hy))).2

lemma ker (hx : x ∈ j.cut I.hi) : A.cls x = 0 ↔ x ∈ j.cut I.lo := by
  rw [← A.eq_lo]
  exact (A.valid.mem_lo_iff (A.rel_cls hx)).symm

lemma sub_lo (hx : x ∈ j.cut I.hi) (hy : y ∈ j.cut I.hi) :
    x - y ∈ j.cut I.lo ↔ A.cls x = A.cls y := by
  rw [← A.eq_lo]
  exact A.valid.sub_mem_lo_iff (A.rel_cls hx) (A.rel_cls hy)

lemma mem_pull {U : D.Cut} (hx : x ∈ j.cut I.hi) :
    x ∈ A.pull U ↔ A.cls x ∈ U :=
  A.valid.mem_pull_iff (A.rel_cls hx)

lemma pull_hi (U : D.Cut) : A.pull U ≤ j.cut I.hi :=
  A.eq_hi ▸ A.pull_le_hi U

lemma pull_lo (U : D.Cut) : j.cut I.lo ≤ A.pull U :=
  A.eq_lo ▸ A.lo_le_pull U

lemma full_cls {X : C.Ob} (d : j.Dom X) (hx : x ∈ (j.ob X).full) :
    (full j X d).cls x = x :=
  ((full j X d).of_rel (rel_whole_iff.mpr ⟨rfl, hx⟩)).2

lemma full_pull {X : C.Ob} (d : j.Dom X) {U : D.Cut} (hu : U ≤ (j.ob X).full) :
    (full j X d).pull U = U :=
  (pull_whole (j.ob X) U).trans (inf_eq_left.mpr hu)

def canon [D.Ab] (d : j.Dom I.X) : Window j I where
  toSlice := (j.ob I.X).slice (j.cut I.lo) (j.cut I.hi)
  dom := d
  valid := valid_slice ..
  eq_host := rfl
  eq_hi := hi_slice (j.cut_le_full d I.bound)
  eq_lo := lo_slice (j.cut_mono I.led) (j.cut_le_full d I.bound)

end Window

lemma reflect_eq [j.Reflects] {X : C.Ob} (d : j.Dom X)
    {U V} (hu : U ≤ X.full) (hv : V ≤ X.full) (e : j.cut U = j.cut V) : U = V :=
  le_antisymm (Map.Reflects.le_of d hu hv (le_of_eq e))
    (Map.Reflects.le_of d hv hu (le_of_eq e.symm))

lemma has_window (j : C.Map D) [j.PP] [j.Embeds] [j.Spans] (X : D.Ob) :
    ∃ I, ∃ A : Window j I, A.obj = X := by
  obtain ⟨Y, d, P, i, p, hi, mi, hp, ep⟩ := j.presents X
  let s : Slice D := {host := j.ob Y, obj := X, mid := P, i := i, p := p}
  have h : s.Valid := ⟨hi, hp, mi, ep⟩
  obtain ⟨U, hu, eu⟩ := Map.CutSurj.cut_surj Y d _ h.hi_le
  obtain ⟨L, hl, el⟩ := Map.CutSurj.cut_surj Y d _ h.lo_le
  have le : L ≤ U :=
    Map.Reflects.le_of d hl hu (by rw [el,eu]; exact s.lo_le_hi)
  exact ⟨⟨Y, U, L, le, hu⟩, ⟨s, d, h, rfl, eu.symm, el.symm⟩, rfl⟩

end Conjectures.Bsd.SeedC03.Sheet.Abel
end
-- Cat.Abel.Test
section
namespace Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr

variable {C D : Sheet} {I J K T S : Tile C} {a b c s : C.Arr}
variable {j : C.Map D} [j.PP]
variable {A : Window j I} {B : Window j J} {L : Window j K}
variable {f g : D.Arr} {x y z : D.El}

structure Test (A : Window j I) (B : Window j J) (f : D.Arr)
    (T : Tile C) (a b : C.Arr) : Prop where
  on : (Arr.On (f)  (A.obj)  (B.obj))
  dom : j.Dom T.X
  left : Leg T I a
  right : Leg T J b
  eval {x : D.El} : x ∈ j.cut T.hi →
    f (A.cls (j.arr a x)) = B.cls (j.arr b x)

omit [j.PP] in
lemma arr_comp_on {X Y Z} (ha : (Arr.On (a)  (X)  (Y))) (hb : (Arr.On (b)  (Y)  (Z)))
    (dx : j.Dom X) (dy : j.Dom Y) (dz : j.Dom Z) :
    j.arr ((Arr.comp (b)  (a))) = (Arr.comp (j.arr b)  (j.arr a)) :=
  j.arr_comp (ha.tgt.trans hb.src.symm) (ha.src ▸ dx) (ha.tgt ▸ dy) (hb.tgt ▸ dz)

lemma cut_map_on {X Y} {U : C.Cut} (ha : (Arr.On (a)  (X)  (Y)))
    (dx : j.Dom X) (dy : j.Dom Y) (hu : U ≤ X.full) :
    j.cut (a.map U) = (j.arr a).map (j.cut U) :=
  j.cut_map (ha.src ▸ dx) (ha.tgt ▸ dy) (ha.src ▸ hu)

lemma Leg.mem (ha : Leg T I a) (dt : j.Dom T.X) (di : j.Dom I.X)
    (hx : x ∈ j.cut T.hi) : j.arr a x ∈ j.cut I.hi :=
  j.cut_mono ha.hi (by
    rw [cut_map_on ha.on dt di T.bound]
    exact mem_map_of_mem _ hx)

lemma Leg.cover (ha : Leg T I a) (dt : j.Dom T.X) (di : j.Dom I.X)
    (cov : a.map T.hi = I.hi) (hx : x ∈ j.cut I.hi) :
    ∃ z ∈ j.cut T.hi, j.arr a z = x := by
  rw [← cov, cut_map_on ha.on dt di T.bound] at hx
  exact Arr.mem_map.mp hx

lemma Window.cover (A : Window j I) (ha : Leg T I a) (dt : j.Dom T.X)
    (cov : a.map T.hi = I.hi) (hx : x ∈ A.obj.full) :
    ∃ z ∈ j.cut T.hi, A.cls (j.arr a z) = x := by
  obtain ⟨y, hy, rfl⟩ := A.surj hx
  obtain ⟨z, hz, rfl⟩ := ha.cover dt A.dom cov hy
  exact ⟨z, hz, rfl⟩

lemma Tile.cover_id (I : Tile C) : I.X.id.map I.hi = I.hi :=
  (map_id _ _).trans (inf_eq_left.mpr I.bound)

namespace Test

lemma in_mem (h : Test A B f T a b) (hz : z ∈ j.cut T.hi) :
    j.arr a z ∈ j.cut I.hi :=
  h.left.mem h.dom A.dom hz

lemma out_mem (h : Test A B f T a b) (hz : z ∈ j.cut T.hi) :
    j.arr b z ∈ j.cut J.hi :=
  h.right.mem h.dom B.dom hz

lemma unique (h : Test A B f T a b) (k : Test A B g T a b)
    (cov : a.map T.hi = I.hi) : f = g := by
  apply h.on.ext k.on
  intro x hx
  obtain ⟨z, hz, rfl⟩ := A.cover h.left h.dom cov hx
  rw [h.eval hz, k.eval hz]

lemma pre (h : Test A B f T a b) (ds : j.Dom S.X) (hs : Leg S T s) :
    Test A B f S ((Arr.comp (a)  (s))) ((Arr.comp (b)  (s))) where
  on := h.on
  dom := ds
  left := h.left.comp hs
  right := h.right.comp hs
  eval hz := by
    rw [arr_comp_on hs.on h.left.on ds h.dom A.dom,
        arr_comp_on hs.on h.right.on ds h.dom B.dom]
    exact h.eval (hs.mem ds h.dom hz)

lemma identity (A : Window j I) (dt : j.Dom T.X) (ha : Leg T I a) :
    Test A A A.obj.id T a a :=
  ⟨on_self _, dt, ha, ha, fun hz => id_apply (A.mem (ha.mem dt A.dom hz))⟩

lemma id (A : Window j I) : Test A A A.obj.id I I.X.id I.X.id :=
  identity A A.dom (.id _)

lemma comp (k : Test B L g T b c) (h : Test A B f T a b) :
    Test A L ((Arr.comp (g)  (f))) T a c :=
  ⟨k.on.comp h.on, h.dom, h.left, k.right, fun hz => by
    rw [comp_apply, h.eval hz, k.eval hz]⟩

lemma add (h : Test A B f T a b) (k : Test A B g T a c) :
    Test A B (f + g) T a (b + c) :=
  ⟨⟨h.on.src, h.on.tgt⟩, h.dom, h.left, h.right.add k.right, fun hz => by
    have hb := h.right.on
    have par := hb.par k.right.on
    rw [add_apply (h.on.par k.on), h.eval hz, k.eval hz,
      j.arr_add par (hb.src ▸ h.dom) (hb.tgt ▸ B.dom),
      (add_apply) (j.arr_par par), B.add (h.out_mem hz) (k.out_mem hz)]⟩

lemma full {X Y} (dx : j.Dom X) (dy : j.Dom Y) (ha : (Arr.On (a)  (X)  (Y))) :
    Test (.full j X dx) (.full j Y dy) (j.arr a) (.all X) X.id a :=
  ⟨j.arr_on ha, dx, Leg.id _, (Carries.all ha).toLeg, fun {z} hz => by
    rw [Tile.all_hi, j.cut_full dx] at hz
    rw [j.arr_id dx, id_apply hz, Window.full_cls dx hz,
      Window.full_cls dy ((j.arr_on ha).apply_mem z)]⟩

end Test

end Conjectures.Bsd.SeedC03.Sheet.Abel
end
-- Cat.Abel.Core
section
namespace Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr

variable {C D : Sheet} {I J K T S : Tile C} {a b c s : C.Arr}
variable {j : C.Map D} [j.PP]
variable {A : Window j I} {B : Window j J} {L : Window j K}
variable {f g : D.Arr} {x y z : D.El}

def nullCut (T I : Tile C) (a : C.Arr) : C.Cut :=
  T.hi ⊓ a.comap I.lo

lemma null_hi (T I : Tile C) (a : C.Arr) : nullCut T I a ≤ T.hi :=
  inf_le_left

lemma mem_null (ha : (Arr.On (a)  (T.X)  (I.X))) {u : C.El} :
    u ∈ nullCut T I a ↔ u ∈ T.hi ∧ a u ∈ I.lo := by
  unfold nullCut
  rw [Cut.mem_inf, Arr.mem_comap, ha.src]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, T.bound h.1, h.2⟩⟩

lemma Window.mem_null (A : Window j I) (dt : j.Dom T.X) (ha : Leg T I a) :
    z ∈ j.cut (nullCut T I a) ↔ z ∈ j.cut T.hi ∧ A.cls (j.arr a z) = 0 := by
  have le : a.comap I.lo ≤ T.X.full := ha.on.src ▸ comap_le_full ..
  rw [nullCut, j.cut_inf dt T.bound le,
    j.cut_comap (ha.on.src ▸ dt) (ha.on.tgt ▸ A.dom) (ha.on.tgt ▸ I.low),
    Cut.mem_inf, Arr.mem_comap, (j.arr_on ha.on).src]
  apply and_congr_right
  intro hz
  rw [A.ker (ha.mem dt A.dom hz), and_iff_right (j.cut_le_full dt T.bound hz)]

lemma Test.compat [j.Reflects] (h : Test A B f T a b) :
    nullCut T I a ≤ nullCut T J b := by
  apply Map.Reflects.le_of h.dom ((null_hi ..).trans T.bound) ((null_hi ..).trans T.bound)
  intro z hz
  obtain ⟨hz, zero⟩ := (A.mem_null h.dom h.left).mp hz
  exact (B.mem_null h.dom h.right).mpr ⟨hz, by rw [← h.eval hz, zero, map_zero]⟩

def kerCore (T J : Tile C) (a b : C.Arr) : C.Cut :=
  a.map (nullCut T J b)

def imCore (T J : Tile C) (b : C.Arr) : C.Cut :=
  b.map T.hi ⊔ J.lo

lemma Leg.ker_hi (ha : Leg T I a) (J : Tile C) (b : C.Arr) :
    kerCore T J a b ≤ I.hi :=
  (a.map_mono (null_hi ..)).trans ha.hi

lemma Leg.im_hi (hb : Leg T J b) :
    imCore T J b ≤ J.hi :=
  sup_le hb.hi J.led

namespace Test

lemma ker_bound (h : Test A B f T a b) :
    kerCore T J a b ≤ I.X.full :=
  (h.left.ker_hi J b).trans I.bound

lemma im_bound (h : Test A B f T a b) :
    imCore T J b ≤ J.X.full :=
  h.right.im_hi.trans J.bound

lemma pull_ker (h : Test A B f T a b) (cov : a.map T.hi = I.hi) :
    A.pull f.ker = j.cut (kerCore T J a b) := by
  rw [kerCore, cut_map_on h.left.on h.dom A.dom ((null_hi ..).trans T.bound)]
  have iff (z) (hz : z ∈ j.cut T.hi) :
      j.arr a z ∈ A.pull f.ker ↔ z ∈ j.cut (nullCut T J b) := by
    have ha := h.in_mem hz
    rw [A.mem_pull ha, Arr.mem_ker, h.on.src, and_iff_right (A.mem ha),
      h.eval hz, B.mem_null h.dom h.right, and_iff_right hz]
  apply le_antisymm
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := h.left.cover h.dom A.dom cov (A.pull_hi _ hx)
    exact mem_map_of_mem _ ((iff z hz).mp hx)
  · apply map_le_iff.mpr
    intro z hz
    exact (iff z (j.cut_mono (null_hi ..) hz)).mpr hz

lemma pull_im (h : Test A B f T a b) (cov : a.map T.hi = I.hi) :
    B.pull f.im = j.cut (imCore T J b) := by
  rw [imCore, j.cut_sup, cut_map_on h.right.on h.dom B.dom T.bound]
  apply le_antisymm
  · intro y hy
    have hy' := B.pull_hi _ hy
    rw [B.mem_pull hy', mem_im, h.on.src] at hy
    obtain ⟨x, hx, e⟩ := hy
    obtain ⟨z, hz, rfl⟩ := A.cover h.left h.dom cov hx
    rw [h.eval hz] at e
    have hsub := (B.sub_lo hy' (h.out_mem hz)).mpr e.symm
    exact Cut.mem_sup.mpr ⟨_, mem_map_of_mem _ hz, _, hsub, add_sub_cancel _ _⟩
  · refine sup_le (map_le_iff.mpr ?_) (B.pull_lo _)
    intro z hz
    rw [B.mem_pull (h.out_mem hz), ← h.eval hz]
    exact apply_mem_im ..

lemma exact_core [j.Reflects] (h : Test A B f T a b) (cov : a.map T.hi = I.hi)
    {d} (k : Test B L g S c d) (cov' : c.map S.hi = J.hi) (ex : Exact f g) :
    imCore T J b = kerCore S K c d := by
  apply reflect_eq B.dom h.im_bound k.ker_bound
  rw [← h.pull_im cov, ← k.pull_ker cov', ex.eq]

lemma of_exact_core (h : Test A B f T a b) (cov : a.map T.hi = I.hi)
    {d} (k : Test B L g S c d) (cov' : c.map S.hi = J.hi)
    (e : imCore T J b = kerCore S K c d) : Exact f g := by
  refine ⟨h.on.tgt.trans k.on.src.symm, ?_⟩
  apply (B.valid.pull_inj (h.on.tgt ▸ f.im_le_full) (k.on.src ▸ g.ker_le_full)).mp
  rw [h.pull_im cov, k.pull_ker cov', e]

lemma mono_iff [j.Reflects] (h : Test A B f T a b) (cov : a.map T.hi = I.hi) :
    f.Mono ↔ kerCore T J a b = I.lo := by
  rw [Mono, ← A.valid.pull_inj (h.on.src ▸ f.ker_le_full) bot_le,
      h.pull_ker cov, Slice.pull_bot, A.eq_lo]
  exact ⟨reflect_eq A.dom h.ker_bound I.low, congrArg _⟩

lemma epi_iff [j.Reflects] (h : Test A B f T a b) (cov : a.map T.hi = I.hi) :
    f.Epi ↔ imCore T J b = J.hi := by
  rw [Epi, h.on.tgt, ← B.valid.pull_inj (h.on.tgt ▸ f.im_le_full) le_rfl,
      h.pull_im cov, B.valid.pull_full, B.eq_hi]
  exact ⟨reflect_eq B.dom h.im_bound J.bound, congrArg _⟩

end Test

end Conjectures.Bsd.SeedC03.Sheet.Abel
end
-- Cat.Abel.Descend
section
namespace Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr

variable {C D : Sheet} {I J K T S : Tile C} {a b c s : C.Arr}
variable {j : C.Map D} [j.PP]
variable {A : Window j I} {B : Window j J} {L : Window j K}
variable {f g : D.Arr} {x y z : D.El}

private lemma realize_leg (A : Window j I) (dt : j.Dom T.X)
    (ha : Leg T I a) (i : D.Arr) (hi : i.im = j.cut T.hi) :
    ∃ r, ((Arr.On (r)  (i.src)  (A.obj))) ∧ ∀ x, r x = A.cls (j.arr a (i x)) := by
  have tgt : ((Arr.comp (j.arr a)  (i))).tgt = A.i.tgt :=
    (j.arr_on ha.on).tgt.trans A.i_on.tgt.symm
  have le : ((Arr.comp (j.arr a)  (i))).im ≤ A.i.im := by
    rw [A.i_im]
    exact map_le_iff.mpr (fun x _ => ha.mem dt A.dom (hi ▸ i.apply_mem_im x))
  obtain ⟨g, hg, e⟩ := (exists_comp_eq_iff A.valid.mono tgt).mpr le
  exact ⟨(Arr.comp (A.p)  (g)), ⟨hg.src, A.valid.p.tgt⟩, fun x => by
    rw [← comp_apply (j.arr a), ← e, comp_apply, comp_apply, A.cls_i]⟩

variable [D.Reg]

lemma descend (A : Window j I) (B : Window j J) (dt : j.Dom T.X)
    (ha : Leg T I a) (hb : Leg T J b) (cov : a.map T.hi = I.hi)
    (compat : nullCut T I a ≤ nullCut T J b) :
    ∃ f, Test A B f T a b := by
  have hi := im_incl (j.cut_le_full dt T.bound)
  generalize (j.ob T.X).incl (j.cut T.hi) = i at hi
  obtain ⟨r, hr, er⟩ := realize_leg A dt ha i hi
  obtain ⟨s, hs, es⟩ := realize_leg B dt hb i hi
  have epi : r.Epi := by
    apply epi_iff.mpr
    intro x hx
    obtain ⟨z, hz, rfl⟩ := A.cover ha dt cov (hr.tgt ▸ hx)
    obtain ⟨y, hy, rfl⟩ := mem_im.mp (hi.symm ▸ hz)
    exact ⟨y, hr.src ▸ hy, er y⟩
  have src := hs.src.trans hr.src.symm
  have le : r.ker ≤ s.ker := by
    intro x hx
    rw [Arr.mem_ker, er] at hx
    have hh := (A.mem_null dt ha).mpr ⟨hi ▸ i.apply_mem_im x, hx.2⟩
    rw [Arr.mem_ker, src, es]
    exact ⟨hx.1, ((B.mem_null dt hb).mp (j.cut_mono compat hh)).2⟩
  obtain ⟨f, on, e⟩ := (exists_eq_comp_iff epi src).mpr le
  rw [hr.tgt, hs.tgt] at on
  refine ⟨f, on, dt, ha, hb, ?_⟩
  intro z hz
  rw [← hi] at hz
  obtain ⟨y, _, rfl⟩ := mem_im.mp hz
  rw [← er, ← comp_apply, e, es]

lemma solution (hf : (Arr.On (f)  (A.obj)  (B.obj))) (dt : j.Dom T.X)
    (ha : Leg T I a) (hb : Leg T J b) :
    ∃ V : D.Cut, ∀ z, z ∈ V ↔ z ∈ j.cut T.hi ∧
      f (A.cls (j.arr a z)) = B.cls (j.arr b z) := by
  have hi := im_incl (j.cut_le_full dt T.bound)
  generalize (j.ob T.X).incl (j.cut T.hi) = i at hi
  obtain ⟨r, hr, er⟩ := realize_leg A dt ha i hi
  obtain ⟨s, hs, es⟩ := realize_leg B dt hb i hi
  have e (x) : x ∈ ((Arr.comp (f)  (r)) - s).ker ↔ x ∈ i.src.full ∧
      f (A.cls (j.arr a (i x))) = B.cls (j.arr b (i x)) := by
    rw [Arr.mem_ker, src_sub, src_comp, hr.src, sub_apply ((hf.comp hr).par hs),
      comp_apply, er, es, zeroDiff]
  refine ⟨i.map ((Arr.comp (f)  (r)) - s).ker, fun z => ?_⟩
  rw [← hi, mem_im, Arr.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [e] at hx
    exact ⟨⟨x, hx.1, rfl⟩, hx.2⟩
  · rintro ⟨⟨x, hx, rfl⟩, eq⟩
    exact ⟨x, (e x).mpr ⟨hx, eq⟩, rfl⟩

end Conjectures.Bsd.SeedC03.Sheet.Abel
end
-- Cat.Abel.Universal
section
namespace Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr

variable {C D : Sheet} {I J K T S : Tile C} {a b c s : C.Arr}
variable {j : C.Map D} [j.PP]
variable {A : Window j I} {B : Window j J} {L : Window j K}
variable {f g : D.Arr} {x y z : D.El}

private lemma cut_pair (di : j.Dom I.X) (dj : j.Dom J.X)
    (hx : x ∈ j.cut I.hi) (hy : y ∈ j.cut J.hi) :
    ∃ z ∈ j.cut ((HasPlus.plus (I)  (J))).hi,
      j.arr (I.X.fst J.X) z = x ∧ j.arr (I.X.snd J.X) z = y := by
  have h := zip_mem_box_of_mem (j.ob I.X) (j.ob J.X) hx hy
  rw [← j.addator_box di dj I.bound J.bound] at h
  obtain ⟨z, hz, e⟩ := Arr.mem_map.mp h
  refine ⟨z, hz, ?_, ?_⟩
  · rw [← j.fst_addator, comp_apply, e, fst_zip]
    exact id_apply (j.cut_le_full di I.bound hx)
  · rw [← j.snd_addator, comp_apply, e, snd_zip]
    exact id_apply (j.cut_le_full dj J.bound hy)

lemma Leg.pair (ha : Leg S I a) (hb : Leg S J b) :
    Leg S ((HasPlus.plus (I)  (J))) (a.pair b) :=
  ⟨ha.on.pair hb.on, map_le_iff.mpr fun _ hx => by
    rw [ha.on.pair_apply hb.on]
    exact zip_mem_box_of_mem _ _ (ha.num hx) (hb.num hx)⟩

variable [j.Embeds] [D.Reg]

private lemma restrict_solution (hf : (Arr.On (f)  (A.obj)  (B.obj))) (dt : j.Dom T.X)
    (ha : Leg T I a) (hb : Leg T J b) :
    ∃ U, U ≤ T.hi ∧
      (∀ z, z ∈ j.cut U ↔ z ∈ j.cut T.hi ∧
        f (A.cls (j.arr a z)) = B.cls (j.arr b z)) ∧
      ∀ S s, Leg S T s → Test A B f S ((Arr.comp (a)  (s))) ((Arr.comp (b)  (s))) → s.map S.hi ≤ U := by
  obtain ⟨V, h⟩ := solution (A := A) (B := B) hf dt ha hb
  have le : V ≤ j.cut T.hi := fun z hz => ((h z).mp hz).1
  obtain ⟨U, hu, rfl⟩ := Map.CutSurj.cut_surj _ dt V (le.trans (j.cut_le_full dt T.bound))
  refine ⟨U, Map.Reflects.le_of dt hu T.bound le, h, ?_⟩
  intro S s hs t
  apply Map.Reflects.le_of dt (hs.hi.trans T.bound) hu
  rw [cut_map_on hs.on t.dom dt S.bound]
  apply map_le_iff.mpr
  intro z hz
  have e := t.eval hz
  rw [arr_comp_on hs.on ha.on t.dom dt A.dom, arr_comp_on hs.on hb.on t.dom dt B.dom] at e
  exact (h _).mpr ⟨hs.mem t.dom dt hz, e⟩

private lemma lift_test (A : Window j I) (B : Window j J)
    (hf : (Arr.On (f)  (A.obj)  (B.obj))) (ds : j.Dom S.X) (hc : Leg S I c) :
    ∃ T a b, Test A B f T ((Arr.comp (c)  (a))) b ∧ Leg T S a ∧ a.map T.hi = S.hi ∧
    ∀ R u v, Leg R S u → Test A B f R ((Arr.comp (c)  (u))) v →
        ∃ s, Leg R T s ∧ (Arr.comp (a)  (s)) = u ∧ (Arr.comp (b)  (s)) = v := by
  let a := S.X.fst J.X
  let b := S.X.snd J.X
  have ha : Leg ((HasPlus.plus (S)  (J))) S a := (Carries.fst S J).toLeg
  have hb : Leg ((HasPlus.plus (S)  (J))) J b := (Carries.snd S J).toLeg
  have d : j.Dom ((HasPlus.plus (S)  (J))).X := j.dom_plus ds B.dom
  obtain ⟨U, hu, sol, factor⟩ :=
    restrict_solution (A := A) (B := B) hf d (hc.comp ha) hb
  let T := Tile.sub _ _ (hu.trans ((HasPlus.plus (S)  (J))).bound)
  have ha' : Leg T S a := ⟨ha.on, (a.map_mono hu).trans ha.hi⟩
  have hb' : Leg T J b := ⟨hb.on, (b.map_mono hu).trans hb.hi⟩
  refine ⟨T, a, b, ⟨hf, d, hc.comp ha', hb', fun hz => ((sol _).mp hz).2⟩,
    ha', le_antisymm ha'.hi ?_, ?_⟩
  · apply Map.Reflects.le_of ds S.bound (ha'.hi.trans S.bound)
    rw [cut_map_on ha'.on d ds T.bound]
    intro x hx
    obtain ⟨y, hy, e⟩ := B.surj (hf.apply_mem (A.cls (j.arr c x)))
    obtain ⟨z, hz, e1, e2⟩ := cut_pair ds B.dom hx hy
    refine Arr.mem_map.mpr ⟨z, (sol z).mpr ⟨hz, ?_⟩, e1⟩
    change j.arr a z = x at e1
    change j.arr b z = y at e2
    rw [arr_comp_on ha.on hc.on d ds A.dom, comp_apply, e1, e2, e]
  · intro R u v hul t
    have hs := hul.pair t.right
    have hv := t.right.on
    have eu : (Arr.comp (a)  (u.pair v)) = u := by
      simpa only [hul.on.tgt,hv.tgt,a] using (Arr.fst_comp_pair u v)
    have ev : (Arr.comp (b)  (u.pair v)) = v :=
      snd_comp_pair hul.on.tgt hv.tgt (hul.on.src.trans hv.src.symm)
    exact ⟨_, ⟨hs.on, factor _ _ hs (by rw [comp_assoc, eu, ev]; exact t)⟩, eu, ev⟩

lemma universal_test (A : Window j I) (B : Window j J) (hf : (Arr.On (f)  (A.obj)  (B.obj))) :
    ∃ T a b, Test A B f T a b ∧ a.map T.hi = I.hi ∧
    ∀ S u v, Test A B f S u v → ∃ s, Leg S T s ∧ (Arr.comp (a)  (s)) = u ∧ (Arr.comp (b)  (s)) = v := by
  obtain ⟨T, a, b, h, ha, cov, factor⟩ := lift_test A B hf A.dom (.id I)
  rw [id_comp ha.on.tgt] at h
  exact ⟨T, a, b, h, cov, fun _ _ _ t =>
    factor _ _ _ t.left (by rw [id_comp t.left.on.tgt]; exact t)⟩

lemma has_test (A : Window j I) (B : Window j J) (hf : (Arr.On (f)  (A.obj)  (B.obj))) :
    ∃ T a b, Test A B f T a b ∧ a.map T.hi = I.hi := by
  obtain ⟨T,a,b,h,cov,_⟩ := universal_test A B hf
  exact ⟨T,a,b,h,cov⟩

lemma joint_comp (A : Window j I) (B : Window j J) (L : Window j K)
    (hf : (Arr.On (f)  (A.obj)  (B.obj))) (hg : (Arr.On (g)  (B.obj)  (L.obj))) :
    ∃ T a b c, Test A B f T a b ∧ Test B L g T b c ∧ a.map T.hi = I.hi := by
  obtain ⟨S, u, v, h, cov⟩ := has_test A B hf
  obtain ⟨T, s, c, k, hs, cov', _⟩ := lift_test B L hg h.dom h.right
  exact ⟨T, (Arr.comp (u)  (s)), (Arr.comp (v)  (s)), c, h.pre k.dom hs, k, by rw [map_comp, cov', cov]⟩

lemma joint_add (A : Window j I) (B : Window j J)
    (hf : (Arr.On (f)  (A.obj)  (B.obj))) (hg : (Arr.On (g)  (A.obj)  (B.obj))) :
    ∃ T a b c, Test A B f T a b ∧ Test A B g T a c ∧ a.map T.hi = I.hi := by
  obtain ⟨S, u, v, h, cov⟩ := has_test A B hf
  obtain ⟨T, s, c, k, hs, cov', _⟩ := lift_test A B hg h.dom h.left
  exact ⟨T, (Arr.comp (u)  (s)), (Arr.comp (v)  (s)), c, h.pre k.dom hs, k, by rw [map_comp, cov', cov]⟩

end Conjectures.Bsd.SeedC03.Sheet.Abel
end
-- Cat.Abel.Follow
section
namespace Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr

variable {C D E : Sheet} {j : C.Map D} [j.PP] {F : C.Map E} [F.PP]

structure PairWin (j : C.Map D) [j.PP] (F : C.Map E) [F.PP] where
  tile : Tile C
  src : Window j tile
  tgt : Window F tile

structure Follows (P Q : PairWin j F) (f : D.Arr) (g : E.Arr) : Prop where
  src : (Arr.On (f)  (P.src.obj)  (Q.src.obj))
  tgt : (Arr.On (g)  (P.tgt.obj)  (Q.tgt.obj))
  tests {T a b} : Test P.src Q.src f T a b → Test P.tgt Q.tgt g T a b

variable [D.Reg] [j.Embeds] {P Q R : PairWin j F} {f f' : D.Arr} {g g' : E.Arr}

lemma has_follower [E.Reg] (dom : ∀ ⦃X⦄, j.Dom X → F.Dom X) (P Q : PairWin j F)
    (hf : (Arr.On (f)  (P.src.obj)  (Q.src.obj))) : ∃ g, Follows P Q f g := by
  obtain ⟨T, a, b, h, cov, factor⟩ := universal_test P.src Q.src hf
  obtain ⟨g, hg⟩ :=
    descend P.tgt Q.tgt (dom h.dom) h.left h.right cov h.compat
  refine ⟨g, hf, hg.on, ?_⟩
  intro S u v t
  obtain ⟨s, hs, rfl, rfl⟩ := factor S u v t
  exact hg.pre (dom t.dom) hs

namespace Follows

omit [D.Reg] [j.Embeds] in
lemma id (h : Follows P P P.src.obj.id g) : g = P.tgt.obj.id :=
  (h.tests (.id P.src)).unique (.id P.tgt) P.tile.cover_id

lemma add (h : Follows P Q f g) (k : Follows P Q f' g')
    {r} (l : Follows P Q (f + f') r) : r = g + g' := by
  obtain ⟨_,_,_,_,u,v,cov⟩ := joint_add P.src Q.src h.src k.src
  exact (l.tests (u.add v)).unique ((h.tests u).add (k.tests v)) cov

lemma comp (h : Follows P Q f g) (k : Follows Q R f' g')
    {r} (l : Follows P R ((Arr.comp (f')  (f))) r) : r = (Arr.comp (g')  (g)) := by
  obtain ⟨_,_,_,_,u,v,cov⟩ := joint_comp P.src Q.src R.src h.src k.src
  exact (l.tests (v.comp u)).unique ((k.tests v).comp (h.tests u)) cov

lemma exactPair (h : Follows P Q f g) (k : Follows Q R f' g')
    (ex : Exact f f') : Exact g g' := by
  obtain ⟨_,_,_,u,cov⟩ := has_test P.src Q.src h.src
  obtain ⟨_,_,_,v,cov'⟩ := has_test Q.src R.src k.src
  exact (h.tests u).of_exact_core cov (k.tests v) cov' (u.exact_core cov v cov' ex)

end Follows

def PairWin.full {X} (d : j.Dom X) (d' : F.Dom X) : PairWin j F :=
  ⟨.all X, .full j X d, .full F X d'⟩

omit [D.Reg] [j.Embeds] in
lemma Follows.full {a : C.Arr} {dx dy dx' dy'}
    (h : Follows (j := j) (F := F)
      (.full (X := a.src) dx dx') (.full (X := a.tgt) dy dy') (j.arr a) g) :
    g = F.arr a :=
  (h.tests (.full dx dy a.on_self)).unique (.full dx' dy' a.on_self)
    (Tile.all a.src).cover_id

lemma Follows.full_im {X} {d : j.Dom X} {d' : F.Dom X}
    (h : Follows P (.full d d') f g) {U} (hu : U ≤ X.full) (im : f.im = j.cut U) :
    g.im = F.cut U := by
  have hf : (Arr.On (f)  (P.src.obj)  (j.ob X)) := h.src
  obtain ⟨T,a,b,t,cov⟩ := has_test P.src (.full j X d) hf
  have t' : Test P.tgt (.full F X d') g T a b := h.tests t
  have e : U = imCore T (.all X) b := by
    apply reflect_eq d hu t.im_bound
    rw [← im, ← t.pull_im cov, Window.full_pull d (hf.tgt ▸ f.im_le_full)]
  have hg : (Arr.On (g)  (P.tgt.obj)  (F.ob X)) := h.tgt
  rw [e, ← t'.pull_im cov, Window.full_pull d' (hg.tgt ▸ g.im_le_full)]

end Conjectures.Bsd.SeedC03.Sheet.Abel
end
-- Cat.Abel.Extend
section
namespace Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr

variable {C D E : Sheet} [D.Ab] [E.Ab]
variable (j : C.Map D) [j.PP] [j.Embeds] [j.Spans]
variable (F : C.Map E) [F.PP]

omit [D.Ab] in
lemma choose_pair (inj : Set.InjOn j.ob {X | j.Dom X})
    (dom : ∀ ⦃X⦄, j.Dom X → F.Dom X) :
    ∃ P : D.Ob → PairWin j F, (∀ Z, (P Z).src.obj = Z) ∧
      ∀ X (d : j.Dom X), P (j.ob X) = .full d (dom d) := by
  have ij : Function.Injective (fun x : {X // j.Dom X} => j.ob x.val) :=
    fun x y h => Subtype.ext (inj x.property y.property h)
  have exists_pair (Z) : ∃ w : PairWin j F, w.src.obj = Z := by
    obtain ⟨I,A,h⟩ := has_window j Z
    exact ⟨⟨I,A,.canon (dom A.dom)⟩, h⟩
  obtain ⟨P, hP, h⟩ := choose_fixed (Data := fun _ => PairWin j F)
    (fun Z w => w.src.obj = Z) ij (fun x => .full x.property (dom x.property))
    (fun _ => rfl) exists_pair
  exact ⟨P, hP, fun X d => h ⟨X,d⟩⟩

omit [j.Spans] in
lemma make_map (dom : ∀ ⦃X⦄, j.Dom X → F.Dom X)
    (P : D.Ob → PairWin j F) (hP : ∀ Z, (P Z).src.obj = Z) :
    ∃ (H : D.Map E) (_ : H.Total) (_ : H.MidExact), (∀ Z, H.ob Z = (P Z).tgt.obj) ∧
      ∀ f, Follows (P f.src) (P f.tgt) f (H.arr f) := by
  choose r hr using fun f : D.Arr =>
    has_follower dom (P f.src) (P f.tgt) (f := f) ⟨(hP _).symm, (hP _).symm⟩
  let H : D.Map E := {
    Dom := fun _ => True
    dom_zero := trivial
    dom_plus := fun _ _ => trivial
    dom_iso := fun _ _ => trivial
    ob := fun Z => (P Z).tgt.obj
    arr := r
    src_arr := fun f => (hr f).tgt.src
    tgt_arr := fun f => (hr f).tgt.tgt
    arr_id' := fun Z _ => Follows.id (by rw [hP]; exact hr Z.id)
    arr_add' := fun f g par _ _ =>
      (hr f).add (by rw [par.src,par.tgt]; exact hr g) (hr (f + g))
    arr_comp' := fun g f mid _ _ _ =>
      (hr f).comp (R := P g.tgt) (by rw [mid]; exact hr g) (hr ((Arr.comp (g)  (f)))) }
  refine ⟨H, ⟨fun _ => trivial⟩, ⟨?_⟩, fun _ => rfl, hr⟩
  intro f g h _ _ _
  exact (hr f).exactPair (R := P g.tgt) (by rw [h.mid]; exact hr g) h

lemma extend_aux (inj : Set.InjOn j.ob {X | j.Dom X})
    (dom : ∀ ⦃X⦄, j.Dom X → F.Dom X)
    (pp : ∀ H : D.Map E, H.Total → H.MidExact → Nonempty H.PP) :
    ∃ (H : D.Map E) (_ : H.Total) (_ : H.PP), H.ExtendsAlong j F := by
  obtain ⟨P, hP, full⟩ := choose_pair j F inj dom
  obtain ⟨H, t, m, ob, follows⟩ := make_map j F dom P hP
  obtain ⟨inst⟩ := pp H t m
  refine ⟨H, t, inst, (fun d => dom d), ?_, ?_, ?_⟩
  · intro X d
    rw [ob, full X d]
    rfl
  · intro f d e
    have h := follows (j.arr f)
    rw [j.src_arr, j.tgt_arr, full _ d, full _ e] at h
    exact h.full
  · intro X d U hu
    let i := (j.ob X).incl (j.cut U)
    have im : i.im = j.cut U := im_incl (j.cut_le_full d hu)
    have eq : i.tgt = j.ob X := by unfold i; simp
    have h := follows i
    rw [eq, full _ d] at h
    rw [← im, H.cut_im (H.dom_all _) (H.dom_all _)]
    exact h.full_im hu im

end Conjectures.Bsd.SeedC03.Sheet.Abel
end

end
