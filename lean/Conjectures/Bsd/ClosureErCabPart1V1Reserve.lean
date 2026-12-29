import Conjectures.Bsd.ClosureErCabPart1V1Reserve.D019
import Conjectures.Bsd.ClosureP03TowerExistence.Cohomology

set_option maxRecDepth 4096 in
theorem Conjectures.Bsd.ClosureErCabPart1V1Reserve :
    ∀ (n : ℕ), 769 ∣ n ^ 769 - n :=
  fun n =>
    have small : ∀ k : Fin 28, 2 ≤ k.val → ¬ k.val ∣ 769 := of_decide_eq_true rfl
    have bound : Nat.sqrt 769 < 28 := Nat.sqrt_lt.mpr (of_decide_eq_true rfl)
    letI : Fact (Nat.Prime 769) :=
      ⟨Nat.prime_def_le_sqrt.mpr ⟨of_decide_eq_true rfl, fun m hm h =>
        small ⟨m, lt_of_le_of_lt h bound⟩ hm⟩⟩
    Nat.ModEq.dvd' ((ZMod.natCast_eq_natCast_iff n (n ^ 769) 769).mp
      ((ZMod.pow_card (n : ZMod 769)).symm.trans (Nat.cast_pow n 769).symm))
