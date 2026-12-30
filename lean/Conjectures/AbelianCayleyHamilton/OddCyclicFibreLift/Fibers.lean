import Mathlib

namespace Fibre
theorem fibers {A : Type} [AddCommGroup A] [Fintype A] (a : A)
    [Fintype (A ⧸ AddSubgroup.zmultiples a)] [DecidableEq (A ⧸ AddSubgroup.zmultiples a)] :
    let π := QuotientAddGroup.mk' (AddSubgroup.zmultiples a)
    Function.Surjective π ∧ π a = 0 ∧
    (∀ q, (Finset.univ.filter (fun x => π x = q)).card = addOrderOf a) ∧
    (∀ x y, π x = π y ↔ ∃ n : ℕ, x + n • a = y) := by
  intro π
  have sur : Function.Surjective π := QuotientAddGroup.mk'_surjective _
  have ker (x : A) : π x = 0 ↔ x ∈ AddSubgroup.zmultiples a :=
    QuotientAddGroup.eq_zero_iff x
  refine ⟨sur, (ker a).mpr (AddSubgroup.mem_zmultiples a), ?_, ?_⟩
  · intro q
    rw [AddMonoidHom.card_fiber_eq_of_mem_range π (sur q) (sur 0),
      ← Fintype.card_subtype]
    exact (Fintype.card_congr (Equiv.subtypeEquivRight ker)).trans Fintype.card_zmultiples
  · intro x y
    constructor
    · intro e
      have mem : y-x ∈ AddSubgroup.zmultiples a := (ker _).mp (by rw [map_sub,e,sub_self])
      obtain ⟨n,hn⟩ := mem_multiples_iff_mem_zmultiples.mpr mem
      change n • a = y-x at hn
      exact ⟨n,by rw [hn]; abel⟩
    · rintro ⟨n,rfl⟩
      rw [map_add,map_nsmul,(ker a).mpr (AddSubgroup.mem_zmultiples a),smul_zero,add_zero]

end Fibre
