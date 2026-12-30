import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Prod
/- Danus Langlands_function_fields_fact_graph, facts/0037b38e5895a0ce.md L117. Related manuscript by Jihao Liu, https://jihaoliu.org/abs/2612.0205v1/ . Original proof. -/

theorem Conjectures.LanglandsBridges.DanusOppositeChartNormalization : (by
  classical
  exact
    ∀ (R W V : Type) [CommRing R] [AddCommGroup W] [Module R W]
      [AddCommGroup V] [Module R V] (B : W →ₗ[R] V →ₗ[R] R) (C : W → R)
      (τ ρ : R), C 0 = 0 →
      let D := W × V × R × R × R × R
      ∃ e : D ≃ D, e 0 = 0 ∧
        ∀ w x d y l z, e (w,x,d,y,l,z) =
          (-w,x,d+B w x,y+τ^2*C w-τ*ρ*d,l-τ*z,z)) := by
  intro R W V _ _ _ _ _ B C τ ρ hC D
  let f : D → D := fun ⟨w,x,d,y,l,z⟩ =>
    (-w,x,d+B w x,y+τ^2*C w-τ*ρ*d,l-τ*z,z)
  let g : D → D := fun ⟨w,x,d,y,l,z⟩ =>
    (-w,x,d-B (-w) x,y+τ*ρ*(d-B (-w) x)-τ^2*C (-w),l+τ*z,z)
  have left : Function.LeftInverse g f := by
    rintro ⟨w,x,d,y,l,z⟩
    simp only [f,g,neg_neg,add_sub_cancel_right,sub_add_cancel]
  have right : Function.RightInverse g f := by
    rintro ⟨w,x,d,y,l,z⟩
    simp only [f,g,neg_neg,add_sub_cancel_right,sub_add_cancel]
  refine ⟨⟨f,g,left,right⟩, ?_, fun _ _ _ _ _ _ => rfl⟩
  change f (0,0,0,0,0,0) = (0,0,0,0,0,0)
  simp [f,hC]
