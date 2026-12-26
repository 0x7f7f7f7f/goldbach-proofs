import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut2Legal

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Adapted from openai/math, RankCircuits.NSA.{Algebra,LegalRules,Legal},
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/
noncomputable section
namespace Conjectures.Bsd.ShaAvArenaV2.NSA
open Filter ShelfModel GermKit
universe u v

theorem ISigma.mk_internal {I : Obj.{0}} {A : ArrU I (fixed (Type 0))} (i : I) :
    InternalMap (mk (A:=A) i) := by
  let c := sumChart A
  obtain ⟨r,iv,hi⟩ := c.hi.exists_rep i
  exact InternalMap.of_rep (c.fibre (t:=r) hi) (c.hz.reidx r)
    (fun k x => ⟨iv k,x⟩) (fun _ t _ hx => c.pack_rep (t:=r.comp t) (hi.reidx t) hx)

section
variable {I : Obj.{0}} {A : ArrU I (fixed (Type 0))}

theorem unboxMap_exists (g : ArrU (ISigma A) Dyn.{v}) (i : I) (B : Obj.{v})
    (h : ∀ x : evalU A i, ∃ y : B, evalU g (ISigma.mk i x) = ibox y) :
    ∃ f : ArrU (evalU A i) B, ∀ x, evalU g (ISigma.mk i x) = ibox (evalU f x) := by
  let t := fun x => (h x).choose
  have he : (fun x => ibox (t x)) = fun x => evalU g (ISigma.mk i x) :=
    funext fun x => (h x).choose_spec.symm
  have ht := (internalMap_ibox t).mp (by
    rw [he]
    exact InternalMap.comp (f:=evalU g) ⟨g,rfl⟩ (ISigma.mk_internal i))
  obtain ⟨f,hf⟩ := ht
  exact ⟨f,fun x => (h x).choose_spec.trans (congrArg ibox (congrFun hf x))⟩

def unboxMap (g : ArrU (ISigma A) Dyn.{v}) (i : I) (B : Obj.{v})
    (h : ∀ x : evalU A i, ∃ y : B, evalU g (ISigma.mk i x) = ibox y) :
    ArrU (evalU A i) B := (unboxMap_exists g i B h).choose

theorem unboxMap_spec (g : ArrU (ISigma A) Dyn.{v}) (i : I) (B : Obj.{v})
    (h : ∀ x : evalU A i, ∃ y : B, evalU g (ISigma.mk i x) = ibox y) (x : evalU A i) :
    evalU g (ISigma.mk i x) = ibox (evalU (unboxMap g i B h) x) :=
  (unboxMap_exists g i B h).choose_spec x

end

variable {α : Type}

theorem internal_abs [LinearOrder α] [AddCommGroup α] (x : Hy α) :
    |x| = hyMap abs x := by
  obtain ⟨j,a,rfl⟩ := hy_single_germ x
  rw [abs_eq_max_neg]
  change hyMap₂ max (germ j a) (hyMap Neg.neg (germ j a)) = _
  rw [hyMap_germ,hyMap₂_germ,hyMap_germ]
  rfl

theorem internal_dvd [CommSemiring α] (x y : Hy α) :
    (x ∣ y) = hyPred₂ (· ∣ ·) x y := by
  obtain ⟨j,a,b,hx,hy⟩ := pair_rep_hy x y
  rw [hx.unique (rep_germ _ _),hy.unique (rep_germ _ _),hyPred₂_iff]
  apply propext
  change (∃ z : Hy α, germ j b = germ j a * z) ↔ _
  refine Transfer.tr_ex (fixed α) (fun _ => α) (fun z => germ j b = germ j a * z)
    (fun k z => b k = a k * z) (rep_std j α) ?_
  intro z r v hz
  have hm : Rep r.stage (germ j a * z) (fun k => a (r k) * v k) := by
    exact Conjectures.Bsd.ShaInitialV2.W2.Lift.rep_map₂ (fun a b : α => a*b)
      ((rep_germ j a).reidx r) hz
  exact ((rep_germ j b).reidx r).eq_iff hm

end Conjectures.Bsd.ShaAvArenaV2.NSA

namespace Conjectures.Bsd.ShaInitialV2.W2
open Conjectures.Bsd.ShaAvArenaV2.NSA
universe u

theorem Lift.map_eq {α β : Type u} (f : α → β) (x : Hy α) :
    Lift.map f x = hyMap f x := rfl

theorem Lift.map₂_eq {α β γ : Type u} (f : α → β → γ) (x : Hy α) (y : Hy β) :
    Lift.map₂ f x y = hyMap₂ f x y := rfl

theorem legal_abs {α : Type} [LinearOrder α] [AddCommGroup α] :
    Legal (abs : Hy α → _) := by
  have h : (abs : Hy α → _) = Lift.map (abs : α → _) := funext internal_abs
  rw [h]
  exact Lift.legal_map _

end Conjectures.Bsd.ShaInitialV2.W2
