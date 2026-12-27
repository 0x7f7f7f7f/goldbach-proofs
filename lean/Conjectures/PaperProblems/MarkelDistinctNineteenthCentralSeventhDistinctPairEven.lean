import Mathlib

theorem Conjectures.PaperProblems.MarkelDistinctNineteenthCentralSeventhDistinctPairEven : (∀ (G : Type) [Group G] [Fintype G] [Nontrivial G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → Even (Nat.card {p : G × G // (∀ y : G, p.1 ^ 19 * y = y * p.1 ^ 19) ∧ p.2 ^ 7 = 1 ∧ p.1 * p.2 = p.2 * p.1 ∧ p.1 ≠ p.2})) := by
  classical
  intro G _ _ _ hd
  have z (x : G) : (∀ y : G, x * y = y * x) ↔ x = 1 := by
    constructor
    · intro h
      have single (w : G) (hw : ∀ y, w*y=y*w) :
          (ConjClasses.mk w).carrier = {w} := by
        ext y
        rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj,
          Set.mem_singleton_iff]
        constructor
        · intro hy
          obtain ⟨g,he⟩ := isConj_iff.mp hy.symm
          rw [← he, ← hw g, mul_inv_cancel_right]
        · rintro rfl
          exact IsConj.refl _
      have hz := hd (ConjClasses.mk x) (ConjClasses.mk (1:G)) (by
        rw [single x h, single 1 (by simp)]
        simp)
      simpa [ConjClasses.mk_eq_mk_iff_isConj] using hz
    · rintro rfl
      simp
  simp_rw [z]
  let R := {p : G × G // p.1 ^ 19 = 1 ∧ p.2 ^ 7 = 1 ∧ p.1 * p.2 = p.2 * p.1 ∧ p.1 ≠ p.2}
  let f : R → R := fun p => ⟨(p.val.1⁻¹,p.val.2⁻¹), by simp [inv_pow,p.property.1],
    by simp [inv_pow,p.property.2.1],
    (show Commute p.val.1 p.val.2 from p.property.2.2.1).inv_left.inv_right.eq,
    fun h => p.property.2.2.2 (inv_injective h)⟩
  have ff : Function.Involutive f := fun p => Subtype.ext (Prod.ext (inv_inv _) (inv_inv _))
  have fix (p : R) (h : f p = p) : False := by
    have aux (x : G) (n : ℕ) (hi : x⁻¹ = x) (hn : x ^ (2*n+1) = 1) : x = 1 := by
      have h2 : x^2 = 1 := by rw [sq, ← inv_eq_iff_mul_eq_one]; exact hi
      rw [pow_succ,pow_mul,h2,one_pow,one_mul] at hn
      exact hn
    exact p.property.2.2.2 ((aux _ 9 (congrArg (fun q : R => q.val.1) h) p.property.1).trans
      (aux _ 3 (congrArg (fun q : R => q.val.2) h) p.property.2.1).symm)
  have z : ∑ _ : R, (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun p _ => f p) ?_ ?_ ?_ ?_
    · intros; decide
    · exact fun p _ _ => fix p
    · exact fun _ _ => Finset.mem_univ _
    · exact fun p _ => ff p
  change Even (Nat.card R)
  rw [Nat.card_eq_fintype_card, even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff]
  simpa using z
