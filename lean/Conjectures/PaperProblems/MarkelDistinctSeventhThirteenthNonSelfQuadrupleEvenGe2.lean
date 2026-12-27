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

theorem Conjectures.PaperProblems.MarkelDistinctSeventhThirteenthNonSelfQuadrupleEvenGe2 : (∀ (G : Type) [Group G] [Fintype G] [Nontrivial G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → Even (Nat.card {p : G × G × G × G // p.1 ^ 7 = 1 ∧ p.2.1 ^ 13 = 1 ∧ p.2.2.1⁻¹ ≠ p.2.2.1 ∧ p.2.2.2 = p.1 * p.2.1 * p.2.2.1}) ∧ 2 ≤ Nat.card {p : G × G × G × G // p.1 ^ 7 = 1 ∧ p.2.1 ^ 13 = 1 ∧ p.2.2.1⁻¹ ≠ p.2.2.1 ∧ p.2.2.2 = p.1 * p.2.1 * p.2.2.1}) := by
  classical
  intro G _ _ _ h
  obtain ⟨z,hz⟩ := existsMoving G h (exists_ne (1 : G))
  let A := {p : G × G × G × G // p.1 ^ 7 = 1 ∧ p.2.1 ^ 13 = 1 ∧
      p.2.2.1⁻¹ ≠ p.2.2.1 ∧ p.2.2.2 = p.1 * p.2.1 * p.2.2.1}
  let _ : Nonempty A := ⟨⟨(1,1,z,1*1*z),one_pow _,one_pow _,hz,rfl⟩⟩
  let f : A → A := fun p =>
    ⟨(p.val.1,p.val.2.1,p.val.2.2.1⁻¹,p.val.1*p.val.2.1*p.val.2.2.1⁻¹),
      p.2.1,p.2.2.1,by rw [inv_inv]; exact Ne.symm p.2.2.2.1,rfl⟩
  have ii : Function.Involutive f := by
    intro p
    apply Subtype.ext
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext (inv_inv _) (by
      change _ * (p.val.2.2.1⁻¹)⁻¹ = p.val.2.2.2
      rw [inv_inv, p.property.2.2.2])))
  have ev : Even (Nat.card A) := by
    have h0 : ∑ _ : A, (1 : ZMod 2) = 0 := by
      refine Finset.sum_involution (fun p _ => f p) ?_ ?_ ?_ ?_
      · intros; decide
      · exact fun p _ _ he => p.2.2.2.1 (congrArg (fun q : A => q.val.2.2.1) he)
      · exact fun _ _ => Finset.mem_univ _
      · exact fun p _ => ii p
    rw [Nat.card_eq_fintype_card, even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff]
    simpa using h0
  refine ⟨ev, ?_⟩
  change 2 ≤ Nat.card A
  have hpos : 0 < Nat.card A := Nat.card_pos
  obtain ⟨m,hm⟩ := ev
  omega
