import Mathlib

namespace CoSplit

theorem torsion (b : ℕ) (d : Fin b → ℕ) (hd : ∀ i, 0 < d i)
    (H : Type) [Group H] (k : Type) [Field k] (f : H →* (Fin b → kˣ))
    (hi : Function.Injective f) (ht : ∀ g i, (f g i)^d i = 1) :
    Finite H ∧ Nat.card H ∣ ∏ i, d i
    := by
  let : ∀ i, NeZero (d i) := fun i => ⟨(hd i).ne'⟩
  let F : H →* (∀ i, rootsOfUnity (d i) k) :=
    { toFun := fun g i => ⟨f g i, (mem_rootsOfUnity ..).mpr (ht g i)⟩
      map_one' := by
        funext i
        exact Subtype.ext (congrFun (map_one f) i)
      map_mul' := fun x y => by
        funext i
        exact Subtype.ext (congrFun (map_mul f x y) i) }
  have hF : Function.Injective F := by
    intro x y h
    exact hi (funext fun i => congrArg Subtype.val (congrFun h i))
  refine ⟨Finite.of_injective F hF, (Subgroup.card_dvd_of_injective F hF).trans ?_⟩
  rw [Nat.card_pi]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ => ?_
  rw [← IsCyclic.exponent_eq_card, Monoid.exponent_dvd_iff_forall_pow_eq_one]
  intro z
  exact Subtype.ext ((mem_rootsOfUnity ..).mp z.property)

end CoSplit
