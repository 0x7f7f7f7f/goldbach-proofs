import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Coordinate

noncomputable section
open scoped Classical
namespace MCV
namespace Place

def monomial (c d : Cub ℚ) {r s t : ℕ} (p : Fin r → Word 3) (q : Fin s → Word 3)
    (x y : Word t) : Bi :=
  fun A B => (∏ i, push A c (p i)) * (∏ j, push B d (q j)) * ∏ k, pair A B (x k) (y k)

private theorem append_eq (c d : Cub ℚ) {r s t r' s' t' : ℕ}
    (p : Fin r → Word 3) (q : Fin s → Word 3) (x y : Word t)
    (p' : Fin r' → Word 3) (q' : Fin s' → Word 3) (x' y' : Word t') :
    monomial c d p q x y * monomial c d p' q' x' y' =
      monomial c d (Fin.append p p') (Fin.append q q') (Fin.append x x') (Fin.append y y') := by
  funext A B
  simp only [monomial, Pi.mul_apply, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  ring

def products (c d : Cub ℚ) (l r : Prop) : Submonoid Bi where
  carrier := {f | ∃ i j t : ℕ, (l ∨ i = 0) ∧ (r ∨ j = 0) ∧
    ∃ (p : Fin i → Word 3) (q : Fin j → Word 3) (x y : Word t), f = monomial c d p q x y}
  one_mem' := by
    refine ⟨0, 0, 0, Or.inr rfl, Or.inr rfl, 0, 0, 0, 0, ?_⟩
    funext A B
    simp [monomial]
  mul_mem' := by
    rintro _ _ ⟨i, j, t, hi, hj, p, q, x, y, rfl⟩ ⟨i', j', t', hi', hj', p', q', x', y', rfl⟩
    refine ⟨i + i', j + j', t + t', ?_, ?_, _, _, _, _, append_eq c d p q x y p' q' x' y'⟩
    · exact or_iff_not_imp_left.mpr fun h => by rw [hi.resolve_left h, hi'.resolve_left h]
    · exact or_iff_not_imp_left.mpr fun h => by rw [hj.resolve_left h, hj'.resolve_left h]

theorem placeAlg_le (c d : Cub ℚ) (l r : Prop) :
    (placeAlg c d l r).toSubmodule ≤ Submodule.span ℚ (products c d l r : Set Bi) := by
  rw [placeAlg, Algebra.adjoin_eq_span]
  refine Submodule.span_mono (Submonoid.closure_le.mpr ?_)
  rintro f (⟨hl, z, rfl⟩ | ⟨hr, z, rfl⟩ | ⟨i, j, rfl⟩)
  · refine ⟨1, 0, 0, Or.inl hl, Or.inr rfl, fun _ => z, 0, 0, 0, ?_⟩
    funext A B
    simp [monomial]
  · refine ⟨0, 1, 0, Or.inr rfl, Or.inl hr, 0, fun _ => z, 0, 0, ?_⟩
    funext A B
    simp [monomial]
  · refine ⟨0, 0, 1, Or.inr rfl, Or.inr rfl, 0, 0, fun _ => i, fun _ => j, ?_⟩
    funext A B
    simp [monomial]

end Place
end MCV
