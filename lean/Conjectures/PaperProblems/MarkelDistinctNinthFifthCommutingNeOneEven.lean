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
    (hu : ∀ x, f x ≠ x) :
    Even (Nat.card X) := by
  classical
  let := Fintype.ofFinite X
  have t : f^[2^1] = id := by funext x; exact hf x
  have m := Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) t
  have : IsEmpty (Function.fixedPoints f) := ⟨fun x => hu _ x.property⟩
  rw [← Nat.card_eq_fintype_card,Fintype.card_eq_zero] at m
  have eq : Nat.card X % 2 = 0 := m
  exact Nat.even_iff.mpr eq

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

theorem Conjectures.PaperProblems.MarkelDistinctNinthFifthCommutingNeOneEven : (∀ (G : Type) [Group G] [Fintype G] [Nontrivial G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → Even (Nat.card {p : G × G // p.1 ^ 9 = 1 ∧ p.2 ^ 5 = 1 ∧ p.1 * p.2 = p.2 * p.1 ∧ p.1 * p.2 ≠ 1})) := by
  classical
  intro G _ _ _ _
  let X := {p : G × G // p.1 ^ 9 = 1 ∧ p.2 ^ 5 = 1 ∧ p.1 * p.2 = p.2 * p.1 ∧ p.1*p.2≠1}
  have H (p : X) : p.val.1⁻¹ * p.val.2⁻¹ = p.val.2⁻¹ * p.val.1⁻¹ := by
    simpa only [mul_inv_rev] using congrArg Inv.inv p.property.2.2.1.symm
  let f : X → X := fun p => ⟨(p.val.1⁻¹,p.val.2⁻¹),by rw [inv_pow,p.property.1,inv_one],
    by rw [inv_pow,p.property.2.1,inv_one],H p,
    fun e => p.property.2.2.2 (by simpa only [mul_inv_rev,inv_inv,inv_one] using congrArg Inv.inv ((H p).symm.trans e))⟩
  refine MarkParity.even_finite f (fun p => Subtype.ext (Prod.ext (inv_inv _) (inv_inv _))) ?_
  intro p e
  have ha := MarkParity.unit_odd (by decide) p.property.1 (congrArg (fun x : X => x.val.1) e)
  have hb := MarkParity.unit_odd (by decide) p.property.2.1 (congrArg (fun x : X => x.val.2) e)
  apply p.property.2.2.2
  simp [ha,hb]
