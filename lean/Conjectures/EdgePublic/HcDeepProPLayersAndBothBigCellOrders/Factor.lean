import Mathlib

noncomputable section
open Finset MeasureTheory Set Filter Topology
open scoped Classical
namespace Deep

theorem factor {F G : Type} [Field F] [Group G] {n : ℕ}
    (ρ : G →* (Matrix (Fin n) (Fin n) F)ˣ)
    (J : Subgroup G) (U L Z : Subgroup G) {D : Type} [LinearOrder D]
    (o : Fin n → D) :
    let M := Matrix (Fin n) (Fin n) F
    let r := fun g => (ρ g : M)
    (∀ g ∈ U, ∀ i j, o i ≤ o j → r g i j = if i=j then 1 else 0) →
    (∀ g ∈ L, ∀ i j, o i ≠ o j → r g i j = 0) →
    (∀ g ∈ Z, ∀ i j, o j ≤ o i → r g i j = if i=j then 1 else 0) →
    (∀ a ∈ J, ∀ b : G,
      ((∀ i j, (r b-1) i j = 0 ∨ (r (b*a)-1) i j = 0) ∨
        (∀ i j, (r b-1) i j = 0 ∨ (r (a*b)-1) i j = 0)) → b ∈ J) →
    ∀ u ∈ U, ∀ l ∈ L, ∀ z ∈ Z, u*l*z ∈ J ↔ u ∈ J ∧ l ∈ J ∧ z ∈ J := by
  intro M r up lev dn hab u hu l hl z hz
  have rm (a b : G) : r (a*b) = r a * r b := by simp [r]
  refine ⟨fun h => ?_, fun h => J.mul_mem (J.mul_mem h.1 h.2.1) h.2.2⟩
  have iu : u⁻¹ ∈ J := by
    refine hab _ h _ (.inl ?_)
    intro i j
    rcases le_or_gt (o i) (o j) with hle|hgt
    · left
      rw [Matrix.sub_apply, up _ (U.inv_mem hu) i j hle, Matrix.one_apply,sub_self]
    · right
      have ne : i ≠ j := fun e => hgt.ne (congrArg o e.symm)
      rw [← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul, rm, Matrix.sub_apply,
        Matrix.one_apply, ite_eq_right ne, sub_zero, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : o i = o k
      · have hkj : o j < o k := hk ▸ hgt
        rw [dn _ hz k j hkj.le, ite_eq_right (fun e => hkj.ne (congrArg o e.symm)), mul_zero]
      · rw [lev _ hl i k hk, zero_mul]
  have iz : z⁻¹ ∈ J := by
    refine hab _ h _ (.inr ?_)
    intro i j
    rcases le_or_gt (o j) (o i) with hle|hgt
    · left
      rw [Matrix.sub_apply, dn _ (Z.inv_mem hz) i j hle, Matrix.one_apply,sub_self]
    · right
      have ne : i ≠ j := fun e => hgt.ne (congrArg o e)
      rw [mul_inv_cancel_right, rm, Matrix.sub_apply, Matrix.one_apply, ite_eq_right ne,
        sub_zero, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : o k = o j
      · have hik : o i < o k := hk.symm ▸ hgt
        rw [up _ hu i k hik.le, ite_eq_right (fun e => hik.ne (congrArg o e)), zero_mul]
      · rw [lev _ hl k j hk, mul_zero]
  have mid := J.mul_mem iu (J.mul_mem h iz)
  rw [mul_inv_cancel_right, inv_mul_cancel_left] at mid
  exact ⟨J.inv_mem_iff.mp iu,mid,J.inv_mem_iff.mp iz⟩

end Deep
