import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut4Hom

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Port of openai/math RankCircuits/HX/Image.lean,
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
   All constructions use the subquotients and graphs of W2cHxCore. -/

noncomputable section

namespace Conjectures.Bsd.ShaInitialV2.W2.HX

variable {G : W1.Scale} {kx : Sig G} {C : HXSys G kx} {s : Obs G}

namespace HXSys

variable {X Y Z : C.Obj}

open Obj

namespace Obj.Hom

def rank (f : Hom X Y) : G.R := f.range.dim

variable {f : Hom X Y} {U U' : X.Sub} {V V' : Y.Sub} {x : X.El s} {y : Y.El s}

theorem image_eq_relImage (f : Hom X Y) (U : X.Sub) : f.image U = f.graph.relImage U := rfl

theorem preimage_eq_relPreimage (f : Hom X Y) (V : Y.Sub) :
    f.preimage V = f.graph.relPreimage V := rfl

theorem mem_image : (f.image U).contains y ↔ ∃ x, U.contains x ∧ f x = y := by
  rw [image_eq_relImage,Sub.mem_relImage]
  simp only [pair_mem_graph]

@[simp] theorem mem_preimage : (f.preimage V).contains x ↔ V.contains (f x) := by
  rw [preimage_eq_relPreimage,Sub.mem_relPreimage]
  simp only [pair_mem_graph]
  exact ⟨by rintro ⟨_,h,rfl⟩; exact h,fun h => ⟨_,h,rfl⟩⟩

@[simp] theorem mem_ker : f.ker.contains x ↔ f x = 0 := by
  rw [ker,mem_preimage,Sub.mem_bot]

theorem mem_range : f.range.contains y ↔ ∃ x, f x = y := by
  rw [range,mem_image]
  simp only [Sub.mem_top,true_and]

theorem mem_image_of_mem (f : Hom X Y) (hx : U.contains x) : (f.image U).contains (f x) :=
  mem_image.mpr ⟨x,hx,rfl⟩

@[simp] theorem apply_mem_range (f : Hom X Y) (x : X.El s) : f.range.contains (f x) :=
  mem_range.mpr ⟨x,rfl⟩

theorem image_leAt : LeAt s (f.image U) V ↔ LeAt s U (f.preimage V) := by
  constructor
  · exact fun h x hx => mem_preimage.mpr (h (f.mem_image_of_mem hx))
  · intro h y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_preimage.mp (h hx)

theorem image_le : f.image U ≤ V ↔ U ≤ f.preimage V := by
  rw [← leAt_top, image_leAt,leAt_top]

theorem image_le_iff :
    f.image U ≤ V ↔ ∀ ⦃x : X.El ⊤⦄, U.contains x → V.contains (f x) := by
  rw [image_le,Sub.le_iff]
  simp only [mem_preimage]

theorem map_mem (h : f.image U ≤ V) (hx : U.contains x) : V.contains (f x) :=
  h (f.mem_image_of_mem hx)

variable (f)

theorem gc : GaloisConnection f.image f.preimage := fun _ _ => image_le
theorem image_mono (h : U ≤ U') : f.image U ≤ f.image U' := f.gc.monotone_l h
theorem preimage_mono (h : V ≤ V') : f.preimage V ≤ f.preimage V' := f.gc.monotone_u h

@[simp] theorem image_bot : f.image ⊥ = ⊥ := f.gc.l_bot
@[simp] theorem preimage_top : f.preimage ⊤ = ⊤ := f.gc.u_top
@[simp] theorem image_top : f.image ⊤ = f.range := rfl
@[simp] theorem preimage_bot : f.preimage ⊥ = f.ker := rfl

theorem image_sup (U U' : X.Sub) :
    f.image (U ⊔ U') = f.image U ⊔ f.image U' := f.gc.l_sup

theorem preimage_inf (V V' : Y.Sub) :
    f.preimage (V ⊓ V') = f.preimage V ⊓ f.preimage V' := f.gc.u_inf

theorem image_inf_preimage (U : X.Sub) (V : Y.Sub) :
    f.image (U ⊓ f.preimage V) = f.image U ⊓ V := by
  apply Sub.ext
  intro y
  simp only [mem_image,Sub.mem_inf,mem_preimage]
  constructor
  · rintro ⟨x,⟨h,k⟩,rfl⟩
    exact ⟨⟨x,h,rfl⟩,k⟩
  · rintro ⟨⟨x,h,rfl⟩,k⟩
    exact ⟨x,⟨h,k⟩,rfl⟩

theorem preimage_sup_image (V : Y.Sub) (U : X.Sub) :
    f.preimage (V ⊔ f.image U) = f.preimage V ⊔ U := by
  apply Sub.ext
  intro x
  rw [mem_preimage,Sub.mem_sup,Sub.mem_sup]
  constructor
  · rintro ⟨y,h,z,k,e⟩
    obtain ⟨w,hw,rfl⟩ := mem_image.mp k
    refine ⟨x-w,mem_preimage.mpr ?_,w,hw,sub_add_cancel ..⟩
    rwa [apply_sub, ← e, add_sub_cancel_right]
  · rintro ⟨x₁,h,x₂,k,rfl⟩
    exact ⟨_,mem_preimage.mp h,_,f.mem_image_of_mem k,(f.apply_add ..).symm⟩

theorem image_preimage (V : Y.Sub) : f.image (f.preimage V) = f.range ⊓ V := by
  simpa using f.image_inf_preimage ⊤ V

theorem preimage_image (U : X.Sub) : f.preimage (f.image U) = f.ker ⊔ U := by
  simpa using f.preimage_sup_image ⊥ U

theorem ker_le_preimage (V : Y.Sub) : f.ker ≤ f.preimage V :=
  f.preimage_mono bot_le

theorem image_le_range (U : X.Sub) : f.image U ≤ f.range := f.image_mono le_top

theorem image_comp (g : Hom Y Z) (f : Hom X Y) (U : X.Sub) :
    (g.comp f).image U = g.image (f.image U) := by
  apply Sub.ext
  intro z
  simp only [mem_image,comp_apply]
  constructor
  · rintro ⟨a,h,rfl⟩; exact ⟨_,⟨a,h,rfl⟩,rfl⟩
  · rintro ⟨_,⟨a,h,rfl⟩,rfl⟩; exact ⟨a,h,rfl⟩

theorem preimage_comp (g : Hom Y Z) (f : Hom X Y) (W : Z.Sub) :
    (g.comp f).preimage W = f.preimage (g.preimage W) := by
  apply Sub.ext
  intro x
  simp

theorem dim_inf_ker_add_image (U : X.Sub) :
    (U ⊓ f.ker).dim + (f.image U).dim = U.dim := by
  let R := f.graph ⊓ U.prod ⊤
  have d : R.dom = U := by
    apply Sub.ext
    intro x
    simp only [R,Sub.mem_dom,Sub.mem_inf,pair_mem_graph,Sub.mem_prod,El.fst_pair,
      Sub.mem_top,and_true,exists_eq_left']
  have v : R.vert = ⊥ := by
    apply Sub.ext
    intro y
    simp only [R,Sub.mem_vert,Sub.mem_inf,pair_mem_graph,apply_zero,Sub.mem_prod,
      El.fst_pair,Sub.zero_mem,Sub.mem_top,and_self,and_true,Sub.mem_bot,eq_comm]
  have k : R.ker = U ⊓ f.ker := by
    apply Sub.ext
    intro x
    simp only [R,Sub.mem_ker,Sub.mem_inf,pair_mem_graph,Sub.mem_prod,El.fst_pair,
      Sub.mem_top,true_and,mem_ker,and_comm]
  change _ + R.range.dim = _
  rw [← k,R.dim_ker_add_range,← R.dim_vert_add_dom,d,v,Sub.dim_bot,zero_add]

theorem dim_ker_add_range : f.ker.dim + f.range.dim = X.dim := by
  simpa only [top_inf_eq,image_top,Sub.dim_top] using f.dim_inf_ker_add_image ⊤

theorem dim_image_le (U : X.Sub) : (f.image U).dim ≤ U.dim :=
  (le_add_of_nonneg_left (Sub.dim_nonneg _)).trans_eq (f.dim_inf_ker_add_image U)

theorem leak_image (U : X.Sub) (V : Y.Sub) :
    (f.image U).leak V = U.leak (f.preimage V) := by
  have h := f.dim_inf_ker_add_image (U ⊓ f.preimage V)
  rw [inf_assoc,inf_eq_right.mpr (f.ker_le_preimage V),image_inf_preimage] at h
  change (f.image U).dim - (f.image U ⊓ V).dim = U.dim - (U ⊓ f.preimage V).dim
  linarith only [h,f.dim_inf_ker_add_image U]

theorem dim_graph : f.graph.dim = X.dim := by
  have d : f.graph.dom = ⊤ := by
    apply Sub.ext
    intro x
    rw [Sub.mem_dom]
    exact ⟨fun _ => Sub.mem_top,fun _ => ⟨_,pair_mem_graph.mpr rfl⟩⟩
  have v : f.graph.vert = ⊥ := by
    apply Sub.ext
    intro y
    rw [Sub.mem_vert,pair_mem_graph,apply_zero,Sub.mem_bot,eq_comm]
  rw [← Sub.dim_vert_add_dom,d,v,Sub.dim_bot,zero_add,Sub.dim_top]

theorem rank_le_left : f.rank ≤ X.dim := f.dim_image_le _
theorem rank_le_right : f.rank ≤ Y.dim := Sub.dim_le _
theorem rank_nonneg : 0 ≤ f.rank := Sub.dim_nonneg _

end Obj.Hom

namespace Descends
variable {f : kx.Arr X.wire Y.wire} (h : Descends X Y f)

theorem push_eq_image (U : X.Sub) : h.push U = h.hom.image U := by
  apply Sub.ext
  intro y
  simp only [mem_push,Hom.mem_image,hom_apply]

theorem pull_eq_preimage (V : Y.Sub) : h.pull V = h.hom.preimage V := by
  apply Sub.ext
  intro x
  rw [mem_pull,Hom.mem_preimage,hom_apply]

theorem zone_image (U : X.Sub) :
    (h.hom.image U).zone = U.zone.image f ⊔ Y.den := by rw [← push_eq_image]; rfl

theorem zone_preimage (V : Y.Sub) :
    (h.hom.preimage V).zone = X.num.whereIn f V.zone := by rw [← pull_eq_preimage]; rfl

end Descends

end HXSys

end Conjectures.Bsd.ShaInitialV2.W2.HX
