import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut4Quotient

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Port of openai/math RankCircuits/HX/{Image,Quotient}.lean, with the induced first isomorphism,
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
   All constructions use the subquotients and graphs of W2cHxCore. -/

noncomputable section

namespace Conjectures.Bsd.ShaInitialV2.W2.HX

variable {G : W1.Scale} {kx : Sig G} {C : HXSys G kx} {s : Obs G}

namespace HXSys

open Obj
namespace Obj.Hom
variable {X Y Z : C.Obj} (f : Hom X Y)

/-- The map from the quotient by the kernel onto the image. -/
def coimageToRange : Hom f.ker.quo f.range.obj :=
  (f.corestrict f.range le_rfl).desc f.ker (by
    intro t x hx
    rw [mem_ker, ← f.range.inc_eq_zero, inc_corestrict]
    exact mem_ker.mp hx)

@[simp] theorem coimageToRange_proj (x : X.El s) :
    f.range.inc (f.coimageToRange (f.ker.proj x)) = f x := by
  rw [coimageToRange, desc_proj, inc_corestrict]

theorem coimageToRange_bijective : f.coimageToRange.Bijective := by
  constructor
  · intro t x y e
    obtain ⟨a,rfl⟩ := f.ker.proj_surjective x
    obtain ⟨b,rfl⟩ := f.ker.proj_surjective y
    rw [Sub.proj_eq, mem_ker, apply_sub, sub_eq_zero]
    exact (f.coimageToRange_proj a).symm.trans
      ((congrArg (fun v => f.range.inc v) e).trans (f.coimageToRange_proj b))
  · intro t y
    obtain ⟨x,hx⟩ := mem_range.mp (f.range.inc_mem y)
    exact ⟨f.ker.proj x, f.range.inc_injective ((f.coimageToRange_proj x).trans hx)⟩

theorem coimageToRange_unique {g : Hom f.ker.quo f.range.obj}
    (e : ∀ x : X.El ⊤, f.range.inc (g (f.ker.proj x)) = f x) : g = f.coimageToRange := by
  apply ext
  intro u
  obtain ⟨x,rfl⟩ := f.ker.proj_surjective u
  exact f.range.inc_injective ((e x).trans (f.coimageToRange_proj x).symm)

theorem quoMap_comp (g : Hom Y Z) (U : X.Sub) (V : Y.Sub) (W : Z.Sub)
    (hf : f.image U ≤ V) (hg : g.image V ≤ W) :
    (g.quoMap V W hg).comp (f.quoMap U V hf) =
      (g.comp f).quoMap U W (by rw [image_comp]; exact (g.image_mono hf).trans hg) := by
  apply quoMap_unique
  intro x
  rw [comp_apply,quoMap_proj,quoMap_proj,comp_apply]

end Obj.Hom

end HXSys

end Conjectures.Bsd.ShaInitialV2.W2.HX
