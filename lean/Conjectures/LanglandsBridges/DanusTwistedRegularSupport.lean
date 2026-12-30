import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.End
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Group

set_option maxHeartbeats 1400000 in

theorem Conjectures.LanglandsBridges.DanusTwistedRegularSupport : (by
  classical
  exact
    ∀ (Z Q G : Type) [Group Z] [Group Q] [Fintype Q] [Group G]
      (π : Z →* Q) (α : MulAut Z) (β : MulAut Q)
      (ι : Z →* G) (F : G),
      Function.Surjective π →
      (∀ h, π (α h) = β (π h)) →
      (∀ z, π z = 1 → ∃ h, π h = 1 ∧ α h * h⁻¹ = z) →
      (∀ h, ι (α h) = F⁻¹ * ι h * F) →
      ∀ z, let S := Finset.univ.filter (fun γ => γ = π z * β.symm γ)
           let T := Finset.univ.filter (fun γ => β γ = γ)
           (S.Nonempty ↔ ∃ h, α h * h⁻¹ = z) ∧
           (S.Nonempty → S.card = T.card ∧ IsConj (ι z * F) F)) := by
  classical
  intro Z Q G _ _ _ _ π α β ι F hπ hα hk hι z S T
  have iffS : S.Nonempty ↔ ∃ h, α h * h⁻¹ = z := by
    constructor
    · rintro ⟨a, ha⟩
      have ea : a = π z * β.symm a := (Finset.mem_filter.mp ha).2
      obtain ⟨g, hg⟩ := hπ (β.symm a)
      have he : π ((α g)⁻¹ * z * g) = 1 := by
        rw [map_mul, map_mul, map_inv, hα, hg, β.apply_symm_apply, mul_assoc, ← ea,
          inv_mul_cancel]
      obtain ⟨t, _, ht⟩ := hk _ he
      refine ⟨g * t, ?_⟩
      calc
        α (g * t) * (g * t)⁻¹ = α g * (α t * t⁻¹) * g⁻¹ := by rw [map_mul]; group
        _ = z := by rw [ht]; group
    · rintro ⟨h, hh⟩
      refine ⟨β (π h), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rw [← hh, map_mul, hα, map_inv, β.symm_apply_apply, inv_mul_cancel_right]
  refine ⟨iffS, ?_⟩
  intro hS
  obtain ⟨h, hh⟩ := iffS.mp hS
  obtain ⟨a, ha⟩ := hS
  have ea : a = π z * β.symm a := (Finset.mem_filter.mp ha).2
  constructor
  · symm
    refine Finset.card_bijective (fun x => a * x)
      ⟨fun _ _ he => mul_left_cancel he, fun x => ⟨a⁻¹ * x, mul_inv_cancel_left a x⟩⟩ ?_
    intro x
    simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [map_mul, ← mul_assoc, ← ea, mul_right_inj]
    constructor
    · intro he
      exact β.injective (by rw [β.apply_symm_apply, he])
    · intro he
      exact (congrArg β he).trans (β.apply_symm_apply x)
  · apply IsConj.symm
    refine isConj_iff.mpr ⟨F⁻¹ * ι h, ?_⟩
    rw [← hh, map_mul, hι, map_inv]
    group
