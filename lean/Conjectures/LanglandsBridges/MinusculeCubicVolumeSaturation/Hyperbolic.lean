import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Form
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.GeoCert

noncomputable section
open scoped Classical
namespace MCV

variable {K : Type} [Field K] {c : Cub K}

theorem Cubic.y_ne (hc : Cubic c) (j : Y) :
    c ![0,y j,y (bar j)] ≠ 0 :=
  (hc.1 _ _ _).mpr ((Geo.tri_zero _ _).mpr ⟨j, rfl, rfl⟩)

theorem Cubic.y_bar (hc : Cubic c) (j : Y) :
    c ![0,y (bar j),y (bar (bar j))] = c ![0,y j,y (bar j)] := by
  rw [Geo.bar_bar, ← form_basis c, ← form_basis c, hc.2.2]

/-- The weights paired with zero give the five hyperbolic planes. -/
theorem form_hyperbolic (hc : Cubic c) (u v : V K) :
    form c (e K 0) u v = ∑ j : Y, c ![0,y j,y (bar j)] * u (y j) * v (y (bar j)) := by
  let p : Y → I × I := fun j => (y j, y (bar j))
  have hp : Function.Injective p := fun _ _ he =>
    Geo.y_injective (congrArg Prod.fst he)
  let g : I × I → K := fun q => c ![0,q.1,q.2] * u q.1 * v q.2
  have hg (q : I × I) (hq : q ∉ Set.range p) : g q = 0 := by
    have hz : c ![0,q.1,q.2] = 0 := by
      by_contra he
      obtain ⟨j, h₁, h₂⟩ := (Geo.tri_zero _ _).mp ((hc.1 _ _ _).mp he)
      exact hq ⟨j, Prod.ext h₁.symm h₂.symm⟩
    simp only [g, hz, zero_mul]
  have he := Fintype.sum_of_injective p hp (g ∘ p) g hg (fun _ => rfl)
  rw [Fintype.sum_prod_type g] at he
  rw [form_first]
  exact he.symm

end MCV
