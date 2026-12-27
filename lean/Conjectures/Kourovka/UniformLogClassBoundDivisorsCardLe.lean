import Mathlib

theorem Conjectures.Kourovka.UniformLogClassBoundDivisorsCardLe : (∀ (G : Type) [Group G] [Fintype G] (g : G), (orderOf g).divisors.card ≤ Nat.card (ConjClasses G)) := by
  classical
  intro G _ _ g
  let f := fun d : ℕ => ConjClasses.mk (g ^ (orderOf g / d))
  have z (d : ℕ) (hd : d ∈ (orderOf g).divisors) : orderOf (g ^ (orderOf g / d)) = d := by
    rw [orderOf_pow, Nat.gcd_eq_right (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd)), Nat.div_div_self (Nat.dvd_of_mem_divisors hd) (orderOf_pos g).ne']
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  apply Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _)
  intro a ha b hb e
  obtain ⟨c,hc⟩ := ConjClasses.mk_eq_mk_iff_isConj.mp e
  exact (z a ha).symm.trans ((SemiconjBy.orderOf_eq _ hc).trans (z b hb))
