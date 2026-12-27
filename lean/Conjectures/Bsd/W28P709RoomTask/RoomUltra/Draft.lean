import Conjectures.Bsd.W28P709RoomTask.RoomUltra.Labels

/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
-/

noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.RadcomC09C10
open Conjectures.Bsd.RadcomC06Faithful (Monster)

open Conjectures.Bsd.SeedC10C13b

-- C03/Strict/Draft
section
namespace Conjectures.Bsd.SeedC03.Coh.SF
open Sheet Sheet.Ob Sheet.Arr

structure Draft (W : Coh) (D : Sheet) [D.Tensor] where
  J : D.Map W.C
  [J_total : J.Total]
  [J_pp : J.PP]
  [J_sym : J.Sym]
  [J_equiv : J.IsEquiv]
  eta : D.Map W.G
  [eta_total : eta.Total]
  [eta_pp : eta.PP]
  [eta_sym : eta.Sym]
  [eta_add : eta.StrictAdd]
  [eta_mul : eta.StrictMul]
  bridge : (W.η.comp J).Trans eta
  bridge_iso : bridge.IsIso
  

  roof : D.Ob → D.Arr
  roof_tgt (A) : (roof A).tgt = A
  roof_src (A) : W.Bundle (J.ob (roof A).src)
  roof_epi (A) : (roof A).Epi
  roof_id {A} : W.Bundle (J.ob A) → roof A = A.id
  rename {p : D.Arr} {i : W.G.Arr} :
    p.Epi → W.Bundle (J.ob p.src) → i.Iso → i.src = eta.ob p.tgt →
    ∃ f : D.Arr, f.src = p.tgt ∧ f.Iso ∧ eta.arr f = i ∧
      (¬ W.Bundle (J.ob p.tgt) → Arr.comp f p = roof f.tgt)
  compare {f : D.Arr} :
    f.Iso → eta.arr f = (eta.ob f.src).id →
    (¬ W.Bundle (J.ob f.src) → Arr.comp f (roof f.src) = roof f.tgt) →
    f = f.src.id
  roof_mul {A B} :
    ¬ W.Bundle (J.ob (A * B)) → roof (A * B) = roof A * roof B
  roof_plus (A B) : roof (HasPlus.plus A B) = HasPlus.plus (roof A) (roof B)

namespace Draft

variable {W : Coh} {D : Sheet} [D.Tensor] (R : Draft W D)

instance : R.J.Total := R.J_total
instance : R.J.PP := R.J_pp
instance : R.J.Sym := R.J_sym
instance : R.J.IsEquiv := R.J_equiv
instance : R.eta.Total := R.eta_total
instance : R.eta.PP := R.eta_pp
instance : R.eta.Sym := R.eta_sym
instance : R.eta.StrictAdd := R.eta_add
instance : R.eta.StrictMul := R.eta_mul

def Good (X : D.Ob) : Prop := W.Bundle (R.J.ob X)

theorem roof_good (X : D.Ob) : R.Good (R.roof X).src := R.roof_src X

variable {X Y : D.Ob} [Std W]

theorem sub_good {f : D.Arr} (t : Arr.On f X Y) (m : f.Mono) :
    R.Good Y → R.Good X :=
  Std.sub (f := R.J.arr f) ⟨(R.J.src_arr _).trans (congrArg R.J.ob t.src),(R.J.tgt_arr _).trans (congrArg R.J.ob t.tgt)⟩ (R.J.mono_arrT m)

theorem good_iso {f : D.Arr} (t : Arr.On f X Y) (i : f.Iso) :
    R.Good X ↔ R.Good Y :=
  bundle_iso (f := R.J.arr f) ⟨(R.J.src_arr _).trans (congrArg R.J.ob t.src),(R.J.tgt_arr _).trans (congrArg R.J.ob t.tgt)⟩ (R.J.iso_arrT i)

theorem good_mul (x : R.Good X) (y : R.Good Y) : R.Good (X * Y) :=
  (bundle_iso (R.J.splits.split_on X Y) (R.J.splits.split_iso X Y (R.J.dom_all _) (R.J.dom_all _))).mpr
    (Bundle.mul x y)

include R in
theorem eq_zero (h : X.full = ⊥) : X = 0 := by
  have i : (X.zero 0).Iso := ⟨by rw [Mono,ker_zero,h], by rw [Epi,im_zero,tgt_zero,full_zero]⟩
  have b : R.Good X := Std.of_zero (by rw [← Map.cut_fullT, h, Map.cut_bot])
  have z : R.eta.ob X = 0 := StrictZero.eq_zero _ (by rw [← Map.cut_fullT, h, Map.cut_bot])
  have j : R.eta.arr (X.zero 0) = (R.eta.ob (X.zero 0).src).id := by
    rw [Map.arr_zeroT,Map.ob_zero,src_zero,z]
    refine Arr.ext rfl rfl (fun x => ?_)
    symm
    simpa using (0 : W.G.Ob).id_mem x
  simpa using congrArg Arr.tgt (R.compare i j (fun nb => (nb b).elim)).symm

omit [Std W] in
theorem rename_iso {X : D.Ob} {i : W.G.Arr}
    (s : i.src = R.eta.ob X) (hi : i.Iso) :
    ∃ f : D.Arr, f.src = X ∧ f.Iso ∧ R.eta.arr f = i := by
  obtain ⟨f,t,g,h,_⟩ := R.rename (R.roof_epi X) (R.roof_src X) hi (by rw [R.roof_tgt,s])
  exact ⟨f,t.trans (R.roof_tgt _),g,h⟩

theorem good_unique {f g : D.Arr}
    (s : f.src = g.src) (i : f.Iso) (j : g.Iso)
    (h : R.eta.arr f = R.eta.arr g) (b : R.Good f.src) :
    f = g := by
  have k : R.eta.arr (Arr.comp g f.inv) = (R.eta.ob (Arr.comp g f.inv).src).id := by
    rw [Map.arr_compT _ ((tgt_inv _).trans s), Map.arr_invT _ i, ← h, (R.eta.iso_arrT i).comp_inv, src_comp, src_inv, Map.tgt_arr]
  have b' : R.Good (Arr.comp g f.inv).src := by
    rw [src_comp, src_inv]
    exact (R.good_iso (on_self _) i).mp b
  have e := R.compare (j.comp i.inv ((tgt_inv _).trans s)) k (fun nb => (nb b').elim)
  calc
    f = Arr.comp (Arr.comp g f.inv) f := by rw [e, src_comp,src_inv,id_comp rfl]
    _ = g := by rw [comp_assoc, i.inv_comp, comp_id s.symm]

end Draft
end Conjectures.Bsd.SeedC03.Coh.SF
end

end
