import Mathlib

open ConjClasses Finset

private lemma existsMoving : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → (∃ z : G, z ≠ 1) → ∃ x : G, x⁻¹ ≠ x) := by
  classical
  rintro G _ _ hd ⟨z,hz⟩
  by_contra! inv
  have comm (x y : G) : x*y = y*x := by
    calc
      _ = (x*y)⁻¹ := (inv _).symm
      _ = _ := by rw [mul_inv_rev,inv y,inv x]
  have hs (x : G) : (ConjClasses.mk x).carrier = {x} := by
    ext y
    rw [mem_carrier_iff_mk_eq, mk_eq_mk_iff_isConj, Set.mem_singleton_iff]
    constructor
    · intro hy
      obtain ⟨g,he⟩ := isConj_iff.mp hy.symm
      rw [← he, comm g x, mul_inv_cancel_right]
    · rintro rfl
      exact IsConj.refl _
  have h := hd (ConjClasses.mk z) (ConjClasses.mk (1:G)) (by
    simp only [Nat.card_coe_set_eq,hs,Set.ncard_singleton])
  exact hz (by simpa [mk_eq_mk_iff_isConj] using h)

private theorem even_moving_commutants (n : ℕ) : (∀ (G : Type) [Group G] [Fintype G] [Nontrivial G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → Even (Nat.card {p : G × G // p.1 ^ n = 1 ∧ p.2⁻¹ ≠ p.2 ∧ p.1 * p.2 = p.2 * p.1}) ∧ 2 ≤ Nat.card {p : G × G // p.1 ^ n = 1 ∧ p.2⁻¹ ≠ p.2 ∧ p.1 * p.2 = p.2 * p.1}) := by
  classical
  intro G _ _ _ hd
  let R := {p : G × G // p.1 ^ n = 1 ∧ p.2⁻¹ ≠ p.2 ∧ p.1 * p.2 = p.2 * p.1}
  obtain ⟨x,hx⟩ := existsMoving G hd (exists_ne (1:G))
  let v : R := ⟨(1,x),by simp [hx]⟩
  let _ : Nonempty R := ⟨v⟩
  let f : R → R := fun p => ⟨(p.val.1,p.val.2⁻¹),p.property.1,
    by simpa only [inv_inv] using Ne.symm p.property.2.1,
    (show Commute p.val.1 p.val.2 from p.property.2.2).inv_right.eq⟩
  have h : ∑ _i : R, (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun p _ => f p) ?_ ?_ ?_ ?_
    · intros; decide
    · intro p _ _ e
      exact p.property.2.1 (congrArg (fun q : R => q.val.2) e)
    · intro p _
      exact Finset.mem_univ _
    · intro p _
      exact Subtype.ext (Prod.ext rfl (inv_inv _))
  have ev : Even (Nat.card R) := by
    rw [even_iff_two_dvd, Nat.card_eq_fintype_card, ← ZMod.natCast_eq_zero_iff]
    simpa using h
  have pos : 0 < Nat.card R := Nat.card_pos
  refine ⟨ev, ?_⟩
  change 2 ≤ Nat.card R
  obtain ⟨j,hj⟩ := ev
  omega

theorem Conjectures.PaperProblems.MarkelDistinctCommutingFifteenthNonSelfInvPairEven2 : (∀ (G : Type) [Group G] [Fintype G] [Nontrivial G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → Even (Nat.card {p : G × G // p.1 ^ 15 = 1 ∧ p.2⁻¹ ≠ p.2 ∧ p.1 * p.2 = p.2 * p.1}) ∧ 2 ≤ Nat.card {p : G × G // p.1 ^ 15 = 1 ∧ p.2⁻¹ ≠ p.2 ∧ p.1 * p.2 = p.2 * p.1}) := by
  exact even_moving_commutants 15
