import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace Jump

private theorem tower {R E : Type} [Ring R] [AddCommGroup E] [Module R E]
    (X Y Z : Submodule R E) (h : Z ≤ Y) (k : Y ≤ X) :
    Nat.card (↥X ⧸ Z.comap X.subtype) =
      Nat.card (↥X ⧸ Y.comap X.subtype) * Nat.card (↥Y ⧸ Z.comap Y.subtype) := by
  rw [Nat.mul_comm]
  exact (AddSubgroup.relIndex_mul_relIndex Z.toAddSubgroup Y.toAddSubgroup X.toAddSubgroup
    (Submodule.toAddSubgroup_mono h) (Submodule.toAddSubgroup_mono k)).symm

theorem index : ∀ (p : ℕ) [Fact p.Prime] (r : ℕ),
    let E := Fin r → ℚ_[p]
    ∀ (L Z : Submodule ℤ_[p] E), Z ≤ L →
    let mul := fun (u : ℕ) (S : Submodule ℤ_[p] E) =>
      S.map ((u : ℤ_[p]) • (LinearMap.id : E →ₗ[ℤ_[p]] E))
    let Q := fun (S T : Submodule ℤ_[p] E) => ↥S ⧸ (T.comap S.subtype)
    let P := mul p L
    Finite (Q L Z) →
    Nat.card (Q L Z) = Nat.card (Q L (P ⊔ Z)) * Nat.card (Q (P ⊔ Z) Z) ∧
    Nat.card (Q L (P ⊔ Z)) = Nat.card (Q (Z ⊓ P) (mul p Z)) := by
  intro p hp r E L Z hZ mul Q P hfin
  let f : E →ₗ[ℤ_[p]] E := (p : ℤ_[p]) • LinearMap.id
  have hinj : Function.Injective f := by
    exact smul_right_injective E (show (p : ℤ_[p]) ≠ 0 from Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hs (S : Submodule ℤ_[p] E) : mul p S ≤ S := by
    rintro _ ⟨x, hx, rfl⟩
    exact S.smul_mem (p : ℤ_[p]) hx
  have h₁ : Nat.card (Q L Z) = Nat.card (Q L (P ⊔ Z)) * Nat.card (Q (P ⊔ Z) Z) :=
    tower L (P ⊔ Z) Z le_sup_right (sup_le (hs L) hZ)
  refine ⟨h₁, ?_⟩
  have hpos : 0 < Nat.card (Q L Z) := Nat.card_pos
  rw [h₁] at hpos
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_mul_pos_left hpos)
  have he : Nat.card (Q (P ⊔ Z) Z) = Nat.card (Q P (Z ⊓ P)) := by
    change Z.toAddSubgroup.relIndex (P ⊔ Z).toAddSubgroup =
      (Z ⊓ P).toAddSubgroup.relIndex P.toAddSubgroup
    rw [Submodule.sup_toAddSubgroup, AddSubgroup.relIndex_sup_right]
    exact (AddSubgroup.inf_relIndex_right Z.toAddSubgroup P.toAddSubgroup).symm
  have h₂ : Nat.card (Q P (mul p Z)) =
      Nat.card (Q P (Z ⊓ P)) * Nat.card (Q (Z ⊓ P) (mul p Z)) :=
    tower P (Z ⊓ P) (mul p Z) (le_inf (hs Z) (Submodule.map_mono (f := f) hZ)) inf_le_right
  rw [← h₁, he, Nat.mul_comm, ← h₂]
  exact (AddSubgroup.relIndex_map_map_of_injective (f := f.toAddMonoidHom)
    Z.toAddSubgroup L.toAddSubgroup hinj).symm

end Jump
