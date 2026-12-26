import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut2Universe

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Evaluation and quantification rules for openai/math, NSA.{LegalRules,Legal},
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/
noncomputable section
namespace Conjectures.Bsd.ShaInitialV2.W2
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Filter ShelfModel GermKit
universe u v

theorem plot_evalU {I : Probe} {A : I → Obj.{u}} {B : I → Obj.{v}}
    {f : ∀ i, Obj.El (ArrU (A i) (B i))} {x : ∀ i, Obj.El (A i)}
    (hA : Plot A) (hB : Plot B) (hf : Plot f) (hx : Plot x) :
    Plot (fun i => evalU (f i) (x i)) := by
  obtain ⟨a,rfl⟩ := (plot_internalU (I:=I) (A:=fixed (Type u)) A).mp hA
  obtain ⟨b,rfl⟩ := (plot_internalU (I:=I) (A:=fixed (Type v)) B).mp hB
  obtain ⟨j,ι,hi⟩ := exists_rep_hy I.obj
  obtain ⟨r,α,ha⟩ := (hi.arrU (rep_std j (Type u))).exists_rep a
  obtain ⟨s,β,hb⟩ := ((hi.reidx r).arrU (rep_std r.stage (Type v))).exists_rep b
  have hi' := (hi.reidx r).reidx s
  obtain ⟨t,g,hg⟩ := unbox_family (B:=fun i => ArrU (evalU a i) (evalU b i))
    (x:=f) hi' (fun k i => α (s k) i → β k i) (fun i q iv h =>
      (Rep.evalU (hi'.reidx q) (rep_std q.stage (Type u)) ((ha.reidx s).reidx q) h).arrU
        (Rep.evalU (hi'.reidx q) (rep_std q.stage (Type v)) (hb.reidx q) h)) hf
  obtain ⟨p,y,hy⟩ := unbox_family (B:=evalU a) (x:=x) (hi'.reidx t)
    (fun k i => α (s (t k)) i) (fun i q iv h =>
      Rep.evalU ((hi'.reidx t).reidx q) (rep_std q.stage (Type u))
        (((ha.reidx s).reidx t).reidx q) h) hx
  change InternalMap (fun i => ibox (evalU (f i) (x i)))
  have hi'' := (hi'.reidx t).reidx p
  refine InternalMap.of_rep hi'' (rep_std p.stage D.{v})
    (fun k i => D.mk _ (g (p k) i (y k i))) ?_
  intro i q iv h
  have ha' := Rep.evalU (hi''.reidx q) (rep_std q.stage (Type u))
    ((((ha.reidx s).reidx t).reidx p).reidx q) h
  have hb' := Rep.evalU (hi''.reidx q) (rep_std q.stage (Type v))
    (((hb.reidx t).reidx p).reidx q) h
  exact rep_ibox.mpr (Rep.evalU ha' hb' (hg i (p.comp q) iv h) (hy i q iv h))

theorem legal_evalU :
    Legal (fun (A : Obj.{u}) (B : Obj.{v}) => @evalU A B) :=
  legal_fun fun _ _ ha => plot_fun fun _ r _ hb =>
    plot_fun fun _ s _ hf => plot_fun fun _ t _ hx =>
      plot_evalU (((ha.reindex r).reindex s).reindex t) ((hb.reindex s).reindex t)
        (hf.reindex t) hx

theorem legal_ieval : Legal (fun (A B : Obj.{0}) => @ieval A B) := by
  have e : (fun (A B : Obj.{0}) => @ieval A B) = fun (A B : Obj.{0}) => @evalU A B := by
    funext A B f x
    exact (evalU_eq f x).symm
  rw [e]
  exact legal_evalU

theorem plot_iAll {I : Probe} {A : I → Obj.{0}} {p : ∀ i, Obj.El (IPred (A i))}
    (hA : Plot A) (hp : Plot p) : Plot (fun i => iAll (p i)) := by
  obtain ⟨a,rfl⟩ := (plot_internalU (I:=I) (A:=fixed (Type 0)) A).mp hA
  obtain ⟨j,ι,hi⟩ := exists_rep_hy I.obj
  obtain ⟨r,α,ha⟩ := (hi.arrU (rep_std j (Type 0))).exists_rep a
  have h := hi.reidx r
  obtain ⟨s,g,hg⟩ := unbox_family (B:=fun i => IPred (evalU a i)) (x:=p) h
    (fun k i => α k i → Prop)
    (fun _ q _ hv => (Rep.evalU (h.reidx q) (rep_std q.stage (Type 0))
      (ha.reidx q) hv).arr (rep_std q.stage Prop)) hp
  change InternalMap (fun i => std (iAll (p i)))
  refine InternalMap.of_rep (h.reidx s) (rep_std s.stage Prop)
    (fun k i => ∀ x, g k i x) ?_
  intro i q iv hv
  have ht := Rep.evalU ((h.reidx s).reidx q) (rep_std q.stage (Type 0)) ((ha.reidx s).reidx q) hv
  apply Transfer.rep_truthData
  exact Transfer.tr_all _ _ (fun x => x ∈ p i) _ ht (fun x t xv hx =>
    rep_truth (Rep.eval (ht.reidx t) (rep_std t.stage Prop) ((hg i q iv hv).reidx t) hx))

end Conjectures.Bsd.ShaInitialV2.W2
