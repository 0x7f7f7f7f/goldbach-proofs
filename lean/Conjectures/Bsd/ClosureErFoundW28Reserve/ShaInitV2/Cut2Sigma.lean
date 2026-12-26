import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut2Testable
import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut2Universe

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Internal dependent sums for testable families in openai/math, NSA.Legal,
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
   Both projections are represented at the same stage as the family. -/
noncomputable section
namespace Conjectures.Bsd.ShaAvArenaV2.NSA
open Filter ShelfModel GermKit

variable {I : Obj.{0}} {A : ArrU I (fixed (Type 0))}

structure SumChart (A : ArrU I (fixed (Type 0))) where
  j : Stage
  a : Sample → Type
  b : ∀ k, a k → Type
  hi : Rep j I a
  ha : Rep j A b
  Z : Obj.{0}
  hz : Rep j Z (fun k => Sigma (b k))
  proj : Arr Z I
  hp : Rep j proj (fun k (x : Sigma (b k)) => x.1)
  box : ArrU Z Dyn.{0}
  hb : Rep j box (fun k (x : Sigma (b k)) => D.mk _ x.2)

theorem sumChart_exists (A : ArrU I (fixed (Type 0))) : Nonempty (SumChart A) := by
  obtain ⟨s,a,hi⟩ := exists_rep_hy I
  obtain ⟨r,b,ha⟩ := (hi.arrU (rep_std s (Type 0))).exists_rep A
  have hj := hi.reidx r
  let Z := Obj.ofToken (g r.stage (fun k => Sigma (b k)))
  have hz : Rep r.stage Z (fun k => Sigma (b k)) := rep_obj.mpr (Obj.token_ofToken _)
  obtain ⟨p,hp⟩ := (hz.arr hj).exists_represented (fun _ x => x.1)
  obtain ⟨d,hd⟩ := (hz.arrU (rep_std r.stage D.{0})).exists_represented (fun _ x => D.mk _ x.2)
  exact ⟨⟨r.stage,_,b,hj,ha,Z,hz,p,hp,d,hd⟩⟩

def sumChart (A : ArrU I (fixed (Type 0))) := Classical.choice (sumChart_exists A)
def ISigma (A : ArrU I (fixed (Type 0))) : Obj.{0} := (sumChart A).Z

namespace SumChart
variable (c : SumChart A)

theorem fibre {t : Reidx c.j} {i : I} {v : ∀ k, c.a (t k)} (hi : Rep t.stage i v) :
    Rep t.stage (evalU A i) (fun k => c.b (t k) (v k)) :=
  Rep.evalU (c.hi.reidx t) (rep_std t.stage (Type 0)) (c.ha.reidx t) hi

theorem fst_rep {t : Reidx c.j} {z : c.Z} {v : ∀ k, Sigma (c.b (t k))}
    (h : Rep t.stage z v) :
    Rep t.stage (ieval c.proj z) (fun k => (v k).1) :=
  Rep.eval (c.hz.reidx t) (c.hi.reidx t) (c.hp.reidx t) h

theorem box_rep {t : Reidx c.j} {z : c.Z} {v : ∀ k, Sigma (c.b (t k))}
    (h : Rep t.stage z v) :
    Rep t.stage (evalU c.box z) (fun k => D.mk _ (v k).2) :=
  by
    have he := Rep.evalU (c.hz.reidx t) (rep_std t.stage D.{0}) (c.hb.reidx t) h
    exact he

theorem project (z : c.Z) :
    ∃ y : evalU A (ieval c.proj z), ibox y = evalU c.box z := by
  obtain ⟨t,v,h⟩ := c.hz.exists_rep z
  obtain ⟨y,hy⟩ := (c.fibre (t:=t) (c.fst_rep (t:=t) h)).exists_represented (fun k => (v k).2)
  exact ⟨y, Rep.unique (rep_ibox.mpr hy) (c.box_rep (t:=t) h)⟩

def unpair (z : c.Z) : Σ i : I, Obj.El (evalU A i) :=
  ⟨ieval c.proj z,(c.project z).choose⟩

theorem box_unpair (z : c.Z) : ibox (c.unpair z).2 = evalU c.box z := (c.project z).choose_spec

theorem unpair_eq {z : c.Z} {i : I} {y : evalU A i}
    (e : ieval c.proj z = i) (h : evalU c.box z = ibox y) :
    c.unpair z = ⟨i,y⟩ := by
  subst i
  exact congrArg (Sigma.mk (ieval c.proj z)) (ibox_inj ((c.box_unpair z).trans h))

theorem bijective : Function.Bijective c.unpair := by
  constructor
  · intro x y e
    have e₁ : ieval c.proj x = ieval c.proj y := congrArg Sigma.fst e
    have e₂ : evalU c.box x = evalU c.box y := by
      rw [← c.box_unpair, ← c.box_unpair, e]
    obtain ⟨r,a,ha⟩ := c.hz.exists_rep x
    obtain ⟨s,b,hb⟩ := (c.hz.reidx r).exists_rep y
    have u := c.fst_rep (t:=r.comp s) (ha.reidx s)
    have v := c.fst_rep (t:=r.comp s) hb
    have w := c.box_rep (t:=r.comp s) (ha.reidx s)
    have z := c.box_rep (t:=r.comp s) hb
    apply ((ha.reidx s).eq_iff hb).mpr
    refine (((u.eq_iff v).mp e₁).and ((w.eq_iff z).mp e₂)).mono ?_
    intro k hk
    exact Sigma.ext hk.1 ((D.mk.inj hk.2).2)
  · rintro ⟨i,y⟩
    obtain ⟨r,v,hv⟩ := c.hi.exists_rep i
    obtain ⟨t,w,hw⟩ := (c.fibre (t:=r) hv).exists_rep y
    obtain ⟨z,hz⟩ := (c.hz.reidx (r.comp t)).exists_represented
      (fun k => ⟨v (t k),w k⟩)
    exact ⟨z,c.unpair_eq ((c.fst_rep (t:=r.comp t) hz).unique (hv.reidx t))
      ((c.box_rep (t:=r.comp t) hz).unique (rep_ibox.mpr hw))⟩

def equiv : c.Z ≃ (Σ i : I, Obj.El (evalU A i)) := Equiv.ofBijective c.unpair c.bijective

theorem pack_rep {t : Reidx c.j} {i : I} {v : ∀ k, c.a (t k)}
    {x : evalU A i} {w : ∀ k, c.b (t k) (v k)}
    (hi : Rep t.stage i v) (hx : Rep t.stage x w) :
    Rep t.stage (c.equiv.symm ⟨i,x⟩) (fun k => (⟨v k,w k⟩ : Sigma (c.b (t k)))) := by
  obtain ⟨z,hz⟩ := (c.hz.reidx t).exists_represented (fun k => ⟨v k,w k⟩)
  have e : c.equiv z = ⟨i,x⟩ :=
    c.unpair_eq ((c.fst_rep (t:=t) hz).unique hi)
      ((c.box_rep (t:=t) hz).unique (rep_ibox.mpr hx))
  rwa [← e, Equiv.symm_apply_apply]

end SumChart

namespace ISigma

def mk (i : I) (x : evalU A i) : ISigma A := (sumChart A).equiv.symm ⟨i,x⟩
def fst (z : ISigma A) : I := ((sumChart A).equiv z).1
def snd (z : ISigma A) : evalU A (fst z) := ((sumChart A).equiv z).2

@[simp] theorem fst_mk (i : I) (x : evalU A i) : fst (mk i x) = i := by
  rw [fst,mk,Equiv.apply_symm_apply]

@[simp] theorem eta (z : ISigma A) : mk (fst z) (snd z) = z :=
  (sumChart A).equiv.symm_apply_apply z

theorem mk_inj {i j : I} {x : evalU A i} {y : evalU A j} (h : mk i x = mk j y) :
    (⟨i,x⟩ : Σ k : I, Obj.El (evalU A k)) = ⟨j,y⟩ := (sumChart A).equiv.symm.injective h

theorem apply_mk {β : Sort*} (f : (i : I) → evalU A i → β) (i : I) (x : evalU A i) :
    f (fst (mk i x)) (snd (mk i x)) = f i x :=
  congrArg (fun p : Σ k : I, Obj.El (evalU A k) => f p.1 p.2) (mk_inj (eta _))

theorem fst_internal : InternalMap (fst (A:=A)) :=
  internalMap_iff.mpr ⟨(sumChart A).proj,rfl⟩

theorem snd_internal : InternalMap (fun z : ISigma A => ibox (snd z)) :=
  ⟨(sumChart A).box, funext (sumChart A).box_unpair⟩

end ISigma
end Conjectures.Bsd.ShaAvArenaV2.NSA
