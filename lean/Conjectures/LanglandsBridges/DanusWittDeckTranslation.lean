import Mathlib

theorem Conjectures.LanglandsBridges.DanusWittDeckTranslation : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharP k 2] [IsAlgClosed k],
      let m := fun x y : k × k => (x.1+y.1,x.2+y.2+x.1*y.1)
      let q := fun x : k × k => x.1^2+x.1
      Function.Surjective q ∧
      (∀ x y, q (m x y) = q x + q y) ∧
      (∀ x y, (q x = q y ↔ ∃! z : k × k, (z.1 = 0 ∨ z.1 = 1) ∧ m x z = y)) ∧
      (∀ x, m x x = (0,x.1^2))) := by
  classical
  intro k _ _ _
  dsimp only
  have h2 : (2 : k) = 0 := by
    have h := CharP.cast_eq_zero k 2
    simpa using h
  have hadd_self : ∀ a : k, a + a = 0 := fun a => by
    have : a + a = 2 * a := by ring
    rw [this, h2, zero_mul]
  have hneg : ∀ a : k, -a = a := fun a =>
    neg_eq_iff_add_eq_zero.mpr (hadd_self a)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c
    let p : Polynomial k := Polynomial.X ^ 2 + Polynomial.X - Polynomial.C c
    have hdeg : p.degree ≠ 0 := by
      have hp : p.natDegree = 2 := by
        have h1 : (Polynomial.X ^ 2 + Polynomial.X : Polynomial k).natDegree = 2 := by
          compute_degree!
        have h2' : (Polynomial.C c : Polynomial k).natDegree < (Polynomial.X ^ 2 + Polynomial.X : Polynomial k).natDegree := by
          rw [h1, Polynomial.natDegree_C]; omega
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt h2', h1]
      intro h0
      have : p.natDegree = 0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
      omega
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root p hdeg
    refine ⟨(a, 0), ?_⟩
    simp only [Polynomial.IsRoot.def, p, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at ha
    exact sub_eq_zero.mp ha
  · intro x y
    change (x.1 + y.1) ^ 2 + (x.1 + y.1) = (x.1 ^ 2 + x.1) + (y.1 ^ 2 + y.1)
    linear_combination x.1 * y.1 * h2
  · intro x y
    constructor
    · intro hq
      have hdiff : (y.1 - x.1) * (y.1 - x.1 - 1) = 0 := by
        have : (y.1 - x.1) * (y.1 - x.1 - 1) =
            (y.1 ^ 2 + y.1) - (x.1 ^ 2 + x.1) - 2 * x.1 * y.1 + 2 * x.1 ^ 2 - 2 * y.1 + 2 * x.1 := by ring
        rw [this, hq, sub_self, h2]
        ring
      have h01 : y.1 - x.1 = 0 ∨ y.1 - x.1 = 1 := by
        rcases mul_eq_zero.mp hdiff with h0 | h1
        · left; exact h0
        · right; exact sub_eq_zero.mp h1
      let z0 : k × k := (y.1 - x.1, y.2 - x.2 - x.1 * (y.1 - x.1))
      refine ⟨z0, ⟨h01, ?_⟩, ?_⟩
      · apply Prod.ext <;> dsimp only [z0] <;> ring
      · rintro ⟨z1, z2⟩ ⟨_, hz⟩
        have hz1 : x.1 + z1 = y.1 := congrArg Prod.fst hz
        have hz2 : x.2 + z2 + x.1 * z1 = y.2 := congrArg Prod.snd hz
        apply Prod.ext <;> dsimp only [z0]
        · linear_combination hz1
        · linear_combination hz2 - x.1 * hz1
    · rintro ⟨z, ⟨hz1, hxz⟩, _⟩
      have h1 : x.1 + z.1 = y.1 := congrArg Prod.fst hxz
      rw [← h1]
      change x.1 ^ 2 + x.1 = (x.1 + z.1) ^ 2 + (x.1 + z.1)
      rcases hz1 with hz0 | hz1'
      · rw [hz0]; ring
      · rw [hz1']
        linear_combination -(x.1 + 1) * h2
  · intro x
    apply Prod.ext
    · exact hadd_self x.1
    · change x.2 + x.2 + x.1 * x.1 = x.1 ^ 2
      rw [hadd_self x.2, zero_add, sq]
