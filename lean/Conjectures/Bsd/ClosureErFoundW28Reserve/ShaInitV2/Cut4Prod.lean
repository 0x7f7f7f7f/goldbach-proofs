import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut4Descends

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Port of openai/math RankCircuits/HX/Prod.lean,
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
   All constructions use the subquotients and graphs of W2cHxCore. -/

noncomputable section

namespace Conjectures.Bsd.ShaInitialV2.W2.HX

variable {G : W1.Scale} {kx : Sig G} {C : HXSys G kx} {s : Obs G}

namespace HXSys

variable {X Y Z : C.Obj}

namespace Obj
namespace El

abbrev fst (z : (X.prod Y).El s) := pairFst z
abbrev snd (z : (X.prod Y).El s) := pairSnd z
abbrev pair (x : X.El s) (y : Y.El s) := pairEl x y

theorem view_fst (p : C.Pin s (X.prod Y).wire) (h : (X.prod Y).num.contains p) :
    pairFst ((X.prod Y).view p h) =
      X.view (C.act (Knobs.fst X.wire Y.wire) p) ((C.repr_prod X.num Y.num p).mp h).1 := rfl

theorem view_snd (p : C.Pin s (X.prod Y).wire) (h : (X.prod Y).num.contains p) :
    pairSnd ((X.prod Y).view p h) =
      Y.view (C.act (Knobs.snd X.wire Y.wire) p) ((C.repr_prod X.num Y.num p).mp h).2 := rfl

theorem pair_view (p : C.Pin s X.wire) (q : C.Pin s Y.wire)
    (h : X.num.contains p) (k : Y.num.contains q) :
    pairEl (X.view p h) (Y.view q k) =
      (X.prod Y).view (C.pairPin p q) ((C.repr_prod X.num Y.num _).mpr (by
        rw [C.fst_pairPin,C.snd_pairPin]; exact ⟨h,k⟩)) := rfl

variable (x : X.El s) (y : Y.El s) (z z' : (X.prod Y).El s)

theorem fst_pair : pairFst (pairEl x y) = x := by
  induction x using El.ind
  induction y using El.ind
  rw [pair_view, view_fst, view_eq, C.fst_pairPin, sub_self]
  exact X.den.zero_mem

theorem snd_pair : pairSnd (pairEl x y) = y := by
  induction x using El.ind
  induction y using El.ind
  rw [pair_view, view_snd, view_eq, C.snd_pairPin, sub_self]
  exact Y.den.zero_mem

theorem eta : pairEl (pairFst z) (pairSnd z) = z := by
  induction z using El.ind
  rw [view_fst, view_snd, pair_view, view_eq, C.pairPin_fst_snd, sub_self]
  exact Zone.zero_mem _

theorem ext {z z' : (X.prod Y).El s} (h : pairFst z = pairFst z')
    (g : pairSnd z = pairSnd z') : z = z' := by rw [← eta z,h,g,eta]

theorem ext_iff {z z' : (X.prod Y).El s} :
    z = z' ↔ pairFst z = pairFst z' ∧ pairSnd z = pairSnd z' :=
  ⟨by rintro rfl; exact ⟨rfl,rfl⟩, fun h => ext h.1 h.2⟩

theorem pair_inj {x x' : X.El s} {y y' : Y.El s} :
    pairEl x y = pairEl x' y' ↔ x = x' ∧ y = y' := by
  rw [ext_iff,fst_pair,fst_pair,snd_pair,snd_pair]

theorem fst_zero : pairFst (0 : (X.prod Y).El s) = 0 := by
  unfold pairFst
  exact map_zero _
theorem snd_zero : pairSnd (0 : (X.prod Y).El s) = 0 := by
  unfold pairSnd
  exact map_zero _
theorem fst_add : pairFst (z+z') = pairFst z + pairFst z' := by
  unfold pairFst
  exact map_add _ _ _
theorem snd_add : pairSnd (z+z') = pairSnd z + pairSnd z' := by
  unfold pairSnd
  exact map_add _ _ _
theorem fst_neg : pairFst (-z) = -pairFst z := by unfold pairFst; exact map_neg _ _
theorem snd_neg : pairSnd (-z) = -pairSnd z := by unfold pairSnd; exact map_neg _ _
theorem fst_sub : pairFst (z-z') = pairFst z - pairFst z' := by
  unfold pairFst
  exact map_sub _ _ _
theorem snd_sub : pairSnd (z-z') = pairSnd z - pairSnd z' := by
  unfold pairSnd
  exact map_sub _ _ _

theorem pair_zero : pairEl (0 : X.El s) (0 : Y.El s) = 0 :=
  ext (by rw [fst_pair,fst_zero]) (by rw [snd_pair,snd_zero])

theorem pair_eq_zero : pairEl x y = 0 ↔ x = 0 ∧ y = 0 := by
  rw [← pair_zero,pair_inj]

theorem pair_add (x' : X.El s) (y' : Y.El s) :
    pairEl (x+x') (y+y') = pairEl x y + pairEl x' y' := by
  apply ext <;> simp only [fst_pair,snd_pair,fst_add,snd_add]

theorem pair_sub (x' : X.El s) (y' : Y.El s) :
    pairEl (x-x') (y-y') = pairEl x y - pairEl x' y' := by
  apply ext <;> simp only [fst_pair,snd_pair,fst_sub,snd_sub]

theorem exists_pair {p : (X.prod Y).El s → Prop} :
    (∃ z, p z) ↔ ∃ a b, p (pairEl a b) :=
  ⟨fun ⟨w,h⟩ => ⟨pairFst w,pairSnd w,by rwa [eta]⟩, fun ⟨_,_,h⟩ => ⟨_,h⟩⟩

theorem forall_pair {p : (X.prod Y).El s → Prop} :
    (∀ z, p z) ↔ ∀ a b, p (pairEl a b) :=
  ⟨fun h _ _ => h _, fun h w => by simpa only [eta] using h (pairFst w) (pairSnd w)⟩

end El

theorem Sub.mem_prod {z : (X.prod Y).El s} {U : X.Sub} {V : Y.Sub} :
    (U.prod V).contains z ↔ U.contains (pairFst z) ∧ V.contains (pairSnd z) := by
  induction z using El.ind
  rw [El.view_fst, El.view_snd, Sub.view_mem, Sub.view_mem, Sub.view_mem]
  exact C.repr_prod U.zone V.zone _

theorem Sub.dim_prod (U : X.Sub) (V : Y.Sub) :
    (U.prod V).dim = U.dim + V.dim := by
  change (U.zone.prod V.zone).dim - (X.den.prod Y.den).dim =
    (U.zone.dim - X.den.dim) + (V.zone.dim - Y.den.dim)
  rw [Zone.dim_prod, Zone.dim_prod]
  abel

theorem dim_prod : (X.prod Y).dim = X.dim + Y.dim :=
  Sub.dim_prod (⊤ : X.Sub) (⊤ : Y.Sub)

end Obj

namespace Descends
open Obj

theorem fst_act (z : (X.prod Y).El s) : (fst X Y).act z = pairFst z := by
  induction z using El.ind; rfl
theorem snd_act (z : (X.prod Y).El s) : (snd X Y).act z = pairSnd z := by
  induction z using El.ind; rfl

theorem comp_act {f : kx.Arr X.wire Y.wire} {g : kx.Arr Y.wire Z.wire}
    (hg : Descends Y Z g) (hf : Descends X Y f) (x : X.El s) :
    (hg.comp hf).act x = hg.act (hf.act x) := by
  induction x using El.ind
  rw [act_view,act_view,act_view,view_eq,C.act_comp,sub_self]
  exact Z.den.zero_mem

theorem pair_act {f : kx.Arr X.wire Y.wire} {g : kx.Arr X.wire Z.wire}
    (hf : Descends X Y f) (hg : Descends X Z g) (x : X.El s) :
    (hf.pair hg).act x = pairEl (hf.act x) (hg.act x) := by
  induction x using El.ind
  rw [act_view,act_view,act_view,El.pair_view,view_eq,act_pair,sub_self]
  exact Zone.zero_mem _

theorem id_act (x : X.El s) : (id X).act x = x := by
  induction x using El.ind
  rw [act_view,view_eq,C.act_id,sub_self]
  exact X.den.zero_mem

theorem inl_act (x : X.El s) : (inl X Y).act x = pairEl x 0 := by
  induction x using El.ind
  rw [← Y.view_zero,El.pair_view,act_view,view_eq,act_inl,sub_self]
  exact Zone.zero_mem _

theorem inr_act (y : Y.El s) : (inr X Y).act y = pairEl 0 y := by
  induction y using El.ind
  rw [← X.view_zero,El.pair_view,act_view,view_eq,act_inr,sub_self]
  exact Zone.zero_mem _

end Descends

end HXSys

end Conjectures.Bsd.ShaInitialV2.W2.HX
