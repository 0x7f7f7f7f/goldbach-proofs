import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Algebra.Group.ConjFinite
import Mathlib.Algebra.Ring.Parity
import Mathlib.SetTheory.Cardinal.Finite

/- Pair each non-fixed point with its mate. For odd exponents the only
self-inverse root of unity is the identity, by writing the power as 2k+1. -/
namespace MarkParity
private theorem odd_finite {X : Type} [Finite X] (f : X → X) (hf : ∀ x, f (f x) = x)
    (a : X) (ha : f a = a) (hu : ∀ x, f x = x → x = a) :
    Odd (Nat.card X) ∧ 1 ≤ Nat.card X := by
  classical
  let := Fintype.ofFinite X
  have t : f^[2^1] = id := by funext x; exact hf x
  have m := Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) t
  have : Nonempty (Function.fixedPoints f) := ⟨⟨a,ha⟩⟩
  have : Subsingleton (Function.fixedPoints f) :=
    ⟨fun x y => Subtype.ext ((hu _ x.property).trans (hu _ y.property).symm)⟩
  rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,Nat.card_unique (α := Function.fixedPoints f)] at m
  have eq : Nat.card X % 2 = 1 := m
  exact ⟨Nat.odd_iff.mpr eq, by omega⟩

private theorem even_finite {X : Type} [Finite X] (f : X → X) (hf : ∀ x, f (f x) = x)
    (a : X) (hu : ∀ x, f x ≠ x) :
    Even (Nat.card X) ∧ 2 ≤ Nat.card X := by
  classical
  let := Fintype.ofFinite X
  have t : f^[2^1] = id := by funext x; exact hf x
  have m := Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) t
  have : IsEmpty (Function.fixedPoints f) := ⟨fun x => hu _ x.property⟩
  rw [← Nat.card_eq_fintype_card,Fintype.card_eq_zero] at m
  have eq : Nat.card X % 2 = 0 := m
  have : Nonempty X := ⟨a⟩
  have h : 0 < Nat.card X := Nat.card_pos
  exact ⟨Nat.even_iff.mpr eq, by omega⟩

private theorem unit_odd {G : Type} [Group G] {n : ℕ} (hn : Odd n)
    {x : G} (hp : x^n = 1) (hi : x⁻¹ = x) : x = 1 := by
  obtain ⟨k,rfl⟩ := hn
  have h : x^2 = 1 := by rw [sq]; simpa only [hi] using inv_mul_cancel x
  simpa only [pow_succ,pow_mul,h,one_pow,one_mul] using hp

private theorem some_moved {G : Type} [Group G] [Fintype G] [Nontrivial G]
    (h : ∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) :
    ∃ g : G, g⁻¹ ≠ g := by
  by_contra! hi
  have comm (x y : G) : x*y=y*x := by
    calc x*y = (x*y)⁻¹ := (hi _).symm
         _ = y*x := by rw [mul_inv_rev,hi,hi]
  have sing (x : G) : Nat.card (ConjClasses.mk x).carrier = 1 := by
    have e : (ConjClasses.mk x).carrier = {x} := by
      ext y
      rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj]
      constructor
      · rintro ⟨u,hu⟩
        exact mul_right_cancel ((comm y (u:G)).trans hu.eq)
      · rintro (rfl : y=x); exact IsConj.refl _
    rw [e];simp
  obtain ⟨x,hx⟩ := exists_ne (1:G)
  exact hx (isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp
    (h _ _ ((sing x).trans (sing 1).symm))))
end MarkParity

theorem Conjectures.PaperProblems.MarkelDistinctNinthThirteenthReverseProductTripleOdd1 : (∀ (G : Type) [Group G] [Fintype G] [Nontrivial G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → Odd (Nat.card {p : G × G × G // p.1 ^ 9 = 1 ∧ p.2.1 ^ 13 = 1 ∧ p.2.2 = p.2.1 * p.1}) ∧ 1 ≤ Nat.card {p : G × G × G // p.1 ^ 9 = 1 ∧ p.2.1 ^ 13 = 1 ∧ p.2.2 = p.2.1 * p.1}) := by
  classical
  intro G _ _ _ _
  let X := {p : G × G × G // p.1 ^ 9 = 1 ∧ p.2.1 ^ 13 = 1 ∧ p.2.2 = p.2.1*p.1}
  let f : X → X := fun p => ⟨(p.val.1⁻¹,p.val.2.1⁻¹,p.val.2.1⁻¹*p.val.1⁻¹),by rw [inv_pow,p.property.1,inv_one],
    by rw [inv_pow,p.property.2.1,inv_one],rfl⟩
  refine MarkParity.odd_finite f ?_ ⟨(1,1,1),by simp⟩ ?_ ?_
  · intro p
    apply Subtype.ext
    exact Prod.ext (inv_inv _) (Prod.ext (inv_inv _) (by dsimp [f]; rw [inv_inv,inv_inv]; exact p.property.2.2.symm))
  · apply Subtype.ext; simp [f]
  · intro p e
    have ha := MarkParity.unit_odd (by decide) p.property.1 (congrArg (fun x : X => x.val.1) e)
    have hb := MarkParity.unit_odd (by decide) p.property.2.1 (congrArg (fun x : X => x.val.2.1) e)
    exact Subtype.ext (Prod.ext ha (Prod.ext hb (p.property.2.2.trans (by change p.val.2.1*p.val.1=(1:G); rw [ha,hb,one_mul]))))
