import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Common

noncomputable section
open scoped Classical
namespace MCV

theorem inv_swap {a b : ℕ} {K : Type} [Field K] {F : Ten K a b} (h : Inv wt F) :
    Inv wt (fun y x => F x y) := by
  intro i s hs y x
  have ht (u v : I) : op K wt i (-s) u v = op K wt i s v u := by
    have hp : (∀ j, wt u j = wt v j + -s * Ctn i j) ↔
        (∀ j, wt v j = wt u j + s * Ctn i j) := by
      constructor <;> intro hp j <;> specialize hp j <;> simp only [neg_mul] at * <;> omega
    simp only [op, Matrix.of_apply, hp]
  simpa only [ht] using (h i (-s) (by omega) x y).symm

end MCV
