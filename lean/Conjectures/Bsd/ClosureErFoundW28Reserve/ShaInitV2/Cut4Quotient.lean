import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut4Factor

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Port of openai/math RankCircuits/HX/Quotient.lean,
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
   All constructions use the subquotients and graphs of W2cHxCore. -/

noncomputable section

namespace Conjectures.Bsd.ShaInitialV2.W2.HX

variable {G : W1.Scale} {kx : Sig G} {C : HXSys G kx} {s : Obs G}

namespace HXSys

variable {X Y Z : C.Obj}
open Obj

namespace Obj.Sub

abbrev obj (U : X.Sub) : C.Obj where
  wire := X.wire
  num := U.zone
  den := X.den
  le := U.lo

abbrev quo (U : X.Sub) : C.Obj where
  wire := X.wire
  num := X.num
  den := U.zone
  le := U.hi

@[simp] theorem dim_obj (U : X.Sub) : U.obj.dim = U.dim := rfl

@[simp] theorem dim_quo (U : X.Sub) : U.quo.dim = X.dim - U.dim := by
  change X.num.dim - U.zone.dim =
    (X.num.dim - X.den.dim) - (U.zone.dim - X.den.dim)
  abel

theorem desc_inc (U : X.Sub) : Descends U.obj X (Knobs.id _) := by
  apply Descends.mk'
  · intro p hp
    rw [C.act_id]
    exact U.hi ⊤ hp
  · intro p hp; rwa [C.act_id]

theorem desc_proj (U : X.Sub) : Descends X U.quo (Knobs.id _) := by
  apply Descends.mk'
  · intro p hp; rwa [C.act_id]
  · intro p hp
    rw [C.act_id]
    exact U.lo ⊤ hp

def inc (U : X.Sub) : Hom U.obj X := U.desc_inc.hom
def proj (U : X.Sub) : Hom X U.quo := U.desc_proj.hom

variable (U : X.Sub)

@[simp] theorem inc_view (p : C.Pin s U.obj.wire) (h : U.obj.num.contains p) :
    U.inc (U.obj.view p h) = X.view p (U.hi s h) := by
  rw [inc, Descends.hom_view, view_eq, C.act_id, sub_self]
  exact Zone.zero_mem _

@[simp] theorem proj_view (p : C.Pin s X.wire) (h : X.num.contains p) :
    U.proj (X.view p h) = U.quo.view p h := by
  rw [proj, Descends.hom_view, view_eq, C.act_id, sub_self]
  exact Zone.zero_mem _

@[simp] theorem inc_injective : U.inc.Injective := by
  intro t x y
  induction x using El.ind
  induction y using El.ind
  rw [inc_view, inc_view, view_eq, view_eq]
  exact id

@[simp] theorem inc_mem (x : U.obj.El s) : U.contains (U.inc x) := by
  induction x using El.ind with
  | view p hp =>
    rw [inc_view,view_mem]
    exact hp

theorem exists_inc {U : X.Sub} {x : X.El s} (h : U.contains x) :
    ∃ p, U.inc p = x := by
  obtain ⟨p,hp,rfl⟩ := h
  exact ⟨_, inc_view U p hp⟩

@[simp] theorem inc_range : U.inc.range = U := by
  apply Sub.ext
  intro x
  rw [Hom.mem_range]
  exact ⟨by rintro ⟨p,rfl⟩; exact U.inc_mem p, fun h => exists_inc h⟩

@[simp] theorem inc_eq {x y : U.obj.El s} : U.inc x = U.inc y ↔ x = y :=
  U.inc_injective.eq_iff

@[simp] theorem inc_eq_zero {x : U.obj.El s} : U.inc x = 0 ↔ x = 0 := by
  rw [← U.inc.apply_zero, inc_eq]

@[simp] theorem proj_surjective : U.proj.Surjective := by
  intro t y
  induction y using El.ind with
  | view p hp => exact ⟨_, proj_view U p hp⟩

@[simp] theorem proj_ker : U.proj.ker = U := by
  apply Sub.ext
  intro x
  induction x using El.ind
  rw [Hom.mem_ker,proj_view,view_eq_zero,view_mem]

@[simp] theorem proj_eq_zero {x : X.El s} : U.proj x = 0 ↔ U.contains x := by
  rw [← Hom.mem_ker,U.proj_ker]

theorem proj_eq {x y : X.El s} : U.proj x = U.proj y ↔ U.contains (x-y) := by
  rw [← sub_eq_zero, ← Hom.apply_sub, proj_eq_zero]

@[simp] theorem proj_inc (x : U.obj.El s) : U.proj (U.inc x) = 0 :=
  U.proj_eq_zero.mpr (U.inc_mem x)

def inObj {U : X.Sub} (x : X.El s) (h : U.contains x) : U.obj.El s :=
  (exists_inc h).choose

@[simp] theorem inc_inObj (x : X.El s) (h : U.contains x) : U.inc (inObj x h) = x :=
  (exists_inc h).choose_spec

end Obj.Sub

namespace Obj.Hom

def restrict (f : Hom X Y) (U : X.Sub) : Hom U.obj Y := f.comp U.inc

def corestrict (f : Hom X Y) (V : Y.Sub) (h : f.range ≤ V) : Hom X V.obj :=
  V.inc.monoLift f V.inc_injective (by rwa [V.inc_range])

def subMap (f : Hom X Y) (U : X.Sub) (V : Y.Sub) (h : f.image U ≤ V) :
    Hom U.obj V.obj :=
  (f.restrict U).corestrict V (by rwa [restrict, range,image_comp,image_top,Sub.inc_range])

def desc (f : Hom X Y) (U : X.Sub) (h : U ≤ f.ker) : Hom U.quo Y :=
  U.proj.epiDesc f U.proj_surjective (by rwa [U.proj_ker])

def quoMap (f : Hom X Y) (U : X.Sub) (V : Y.Sub) (h : f.image U ≤ V) :
    Hom U.quo V.quo :=
  (V.proj.comp f).desc U (by
    rw [ker, preimage_comp, preimage_bot,Sub.proj_ker]
    exact image_le.mp h)

variable (f : Hom X Y) (U : X.Sub) (V : Y.Sub)

@[simp] theorem restrict_apply (x : U.obj.El s) : f.restrict U x = f (U.inc x) := by
  rw [restrict,comp_apply]

@[simp] theorem inc_corestrict (h) (x : X.El s) : V.inc (f.corestrict V h x) = f x := by
  rw [corestrict,monoLift_spec]

@[simp] theorem inc_subMap (h) (x : U.obj.El s) :
    V.inc (f.subMap U V h x) = f (U.inc x) := by rw [subMap,inc_corestrict,restrict_apply]

@[simp] theorem desc_proj (h) (x : X.El s) : f.desc U h (U.proj x) = f x := by
  rw [desc,epiDesc_spec]

@[simp] theorem quoMap_proj (h) (x : X.El s) :
    f.quoMap U V h (U.proj x) = V.proj (f x) := by rw [quoMap,desc_proj,comp_apply]

theorem desc_unique {g : Hom U.quo Y} (h : U ≤ f.ker)
    (e : ∀ x : X.El ⊤, g (U.proj x) = f x) : g = f.desc U h := by
  apply ext
  intro y
  obtain ⟨x,rfl⟩ := U.proj_surjective y
  exact (e x).trans (f.desc_proj U h x).symm

theorem quoMap_unique {g : Hom U.quo V.quo} (h : f.image U ≤ V)
    (e : ∀ x : X.El ⊤, g (U.proj x) = V.proj (f x)) : g = f.quoMap U V h := by
  apply ext
  intro y
  obtain ⟨x,rfl⟩ := U.proj_surjective y
  exact (e x).trans (f.quoMap_proj U V h x).symm

end Obj.Hom

namespace Zone

variable {A B : kx.Wire}

abbrev obj (U : C.Zone A) : C.Obj where
  wire := A
  num := U
  den := ⊥
  le := bot_le

@[simp] theorem dim_obj (U : C.Zone A) : U.obj.dim = U.dim := by
  change U.dim - (⊥ : C.Zone A).dim = _
  rw [dim_bot,sub_zero]

def val (U : C.Zone A) : U.obj.El s → C.Pin s A :=
  Obj.lift (fun p _ => p) fun _ _ _ _ h => sub_eq_zero.mp (mem_bot.mp h)

@[simp] theorem val_view (U : C.Zone A) (p : C.Pin s A) (h : U.obj.num.contains p) :
    U.val (U.obj.view p h) = p := rfl

variable (U : C.Zone A)

@[simp] theorem val_mem (x : U.obj.El s) : U.contains (U.val x) := by
  induction x using El.ind with
  | view p hp => exact hp

@[simp] theorem view_val (x : U.obj.El s) :
    U.obj.view (U.val x) (U.val_mem x) = x := by induction x using El.ind; rfl

@[simp] theorem val_zero : U.val (0 : U.obj.El s) = 0 := rfl
@[simp] theorem val_add (x y : U.obj.El s) :
    U.val (x+y) = U.val x + U.val y := by
  induction x using El.ind; induction y using El.ind; rfl

@[simp] theorem val_neg (x : U.obj.El s) : U.val (-x) = -U.val x := by
  induction x using El.ind; rfl

@[simp] theorem val_sub (x y : U.obj.El s) :
    U.val (x-y) = U.val x - U.val y := by simp [sub_eq_add_neg]

@[simp] theorem val_inj {x y : U.obj.El s} : U.val x = U.val y ↔ x = y := by
  induction x using El.ind
  induction y using El.ind
  rw [val_view,val_view,view_eq]
  exact (sub_eq_zero.symm.trans mem_bot.symm)

theorem desc_map (V : C.Zone B) (f : kx.Arr A B) (h : U.image f ≤ V) :
    Descends U.obj V.obj f :=
  ⟨h, (image_bot f).le⟩

def map (V : C.Zone B) (f : kx.Arr A B) (h : U.image f ≤ V) : Hom U.obj V.obj :=
  (desc_map U V f h).hom

@[simp] theorem val_map (V : C.Zone B) (f : kx.Arr A B) (h) (x : U.obj.El s) :
    V.val (U.map V f h x) = C.act f (U.val x) := by
  induction x using El.ind
  rw [map,Descends.hom_view,val_view,val_view]

end Zone

end HXSys

end Conjectures.Bsd.ShaInitialV2.W2.HX
