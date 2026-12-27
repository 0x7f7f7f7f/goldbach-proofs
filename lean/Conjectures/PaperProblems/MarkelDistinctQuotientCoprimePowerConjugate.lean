import Mathlib

theorem Conjectures.PaperProblems.MarkelDistinctQuotientCoprimePowerConjugate : (∀ (G : Type) [Group G] [Fintype G] [Nontrivial G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → ∀ (N : Subgroup G) [N.Normal] (x : G ⧸ N) (u : ℕ), Nat.Coprime u (orderOf x) → IsConj x (x ^ u)) := by
  classical
  intro G _ _ _ h N _ x u hu
  obtain ⟨p, hp, hprime, heq⟩ := Nat.forall_exists_prime_gt_and_modEq (Nat.card G) (orderOf_pos x).ne' hu
  have hc : (Nat.card G).Coprime p := (Nat.coprime_of_lt_prime Nat.card_pos.ne' hp hprime).symm
  have hi : Function.Injective (fun z : G => z ^ p) := hc.pow_left_bijective.1
  rw [← (pow_eq_pow_iff_modEq.mpr heq : x ^ p = x ^ u)]
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N x
  rw [← map_pow]
  apply MonoidHom.map_isConj
  apply ConjClasses.mk_eq_mk_iff_isConj.mp
  apply h
  let f : (ConjClasses.mk g).carrier → (ConjClasses.mk (g^p)).carrier :=
    fun z => ⟨z.val^p, IsConj.pow p (show IsConj g z.val from z.property)⟩
  apply Nat.card_congr (Equiv.ofBijective f ?_)
  constructor
  · intro a b hab
    exact Subtype.ext (hi (congrArg Subtype.val hab))
  · intro y
    obtain ⟨z, hz⟩ := isConj_iff.mp (show IsConj (g^p) y.val from y.property)
    refine ⟨⟨z*g*z⁻¹, isConj_iff.mpr ⟨z, rfl⟩⟩, Subtype.ext ?_⟩
    change (z*g*z⁻¹)^p = y.val
    rwa [conj_pow]
