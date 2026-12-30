import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.LinearMap.End

section

end

section
namespace Serre80

theorem power {k C D : Type} [Field k] [AddCommGroup C] [Module k C]
    [AddCommGroup D] [Module k D] {g : C →ₗ[k] D} {T : Module.End k C} {S : Module.End k D}
    (h : g.comp T = S.comp g) (m : ℕ) (x : C) : g ((T^m) x) = (S^m) (g x) := by
  have step (y : C) : g (T y) = S (g y) := LinearMap.congr_fun h y
  induction m with
  | zero => simp only [pow_zero, Module.End.one_apply]
  | succ m ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, step, ih]

end Serre80
end

theorem Conjectures.LanglandsBridges.DanusMovingCutSerreImageComparison : (by
  classical
  exact
    ∀ (k A B C D : Type) [Field k] [AddCommGroup A] [Module k A]
      [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]
      [AddCommGroup D] [Module k D] (f : A →ₗ[k] B) (g : C →ₗ[k] D)
      (a : A →ₗ[k] C) (b : B →ₗ[k] D) (T : Module.End k C) (S : Module.End k D)
      (R : Module.End k B) (m n : ℕ),
      b.comp f = g.comp a → b.comp R = S.comp b → g.comp T = S.comp g →
      LinearMap.range (T^m) ≤ LinearMap.range a → LinearMap.ker b ≤ LinearMap.ker (R^n) →
      (f.range).map b ≤ g.range ∧
      (g.range).map (S^m) ≤ (f.range).map b ∧ (f.range ⊓ b.ker) ≤ (R^n).ker) := by
  intro k A B C D _ _ _ _ _ _ _ _ _ f g a b T S R m n square _ inter lift nil
  refine ⟨?_, ?_, le_trans inf_le_right nil⟩
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨a x, (LinearMap.congr_fun square x).symm⟩
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    obtain ⟨y, hy⟩ := lift (LinearMap.mem_range_self (T^m) x)
    refine ⟨f y, LinearMap.mem_range_self f y, ?_⟩
    exact (LinearMap.congr_fun square y).trans
      ((congrArg g hy).trans (Serre80.power inter m x))
