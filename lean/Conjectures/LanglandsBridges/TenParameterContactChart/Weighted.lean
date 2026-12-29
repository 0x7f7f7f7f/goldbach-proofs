import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Supported

noncomputable section
open scoped Classical Pointwise
open MvPolynomial
namespace TC

variable {I A : Type*} [Fintype I] [CommRing A]

-- Shifted degrees allow a zero entry even when its output weight is smaller.
def Hom (wt : I → ℕ) (p : MvPolynomial I A) (a b : ℕ) : Prop :=
  ∀ m ∈ p.support, (∑ j : I, m j * wt j) + a = b

variable {wt : I → ℕ} {p q : MvPolynomial I A} {a b c d : ℕ}

theorem Hom.zero (wt : I → ℕ) (a b : ℕ) : Hom wt (0 : MvPolynomial I A) a b := by
  simp [Hom]

theorem Hom.C (wt : I → ℕ) (r : A) (a : ℕ) : Hom wt (MvPolynomial.C r) a a := by
  intro m hm
  change m ∈ (monomial 0 r : MvPolynomial I A).support at hm
  obtain rfl := Finset.mem_singleton.mp (support_monomial_subset hm)
  simp

theorem Hom.one (wt : I → ℕ) (a : ℕ) : Hom wt (1 : MvPolynomial I A) a a := by
  simpa only [map_one] using Hom.C wt (1 : A) a

theorem Hom.intCast (wt : I → ℕ) (r : ℤ) (a : ℕ) : Hom wt (r : MvPolynomial I A) a a := by
  simpa only [map_intCast] using Hom.C wt (r : A) a

theorem Hom.natCast (wt : I → ℕ) (r : ℕ) (a : ℕ) : Hom wt (r : MvPolynomial I A) a a := by
  simpa only [map_natCast] using Hom.C wt (r : A) a

theorem Hom.X (wt : I → ℕ) (j : I) : Hom wt (MvPolynomial.X j : MvPolynomial I A) 0 (wt j) := by
  intro m hm
  rw [MvPolynomial.X] at hm
  obtain rfl := Finset.mem_singleton.mp (support_monomial_subset hm)
  simp [Finsupp.single_apply,ite_mul]

theorem Hom.neg (hp : Hom wt p a b) : Hom wt (-p) a b := by
  simpa only [Hom,support_neg] using hp

theorem Hom.add (hp : Hom wt p a b) (hq : Hom wt q a b) : Hom wt (p + q) a b := by
  intro m hm
  rcases Finset.mem_union.mp (support_add hm) with h|h
  · exact hp m h
  · exact hq m h

theorem Hom.sub (hp : Hom wt p a b) (hq : Hom wt q a b) : Hom wt (p - q) a b := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg

theorem Hom.sum {J : Type*} (s : Finset J) {f : J → MvPolynomial I A}
    (h : ∀ j ∈ s, Hom wt (f j) a b) : Hom wt (∑ j ∈ s, f j) a b := by
  intro m hm
  obtain ⟨j,hj,hm⟩ := Finset.mem_biUnion.mp (support_sum hm)
  exact h j hj m hm

theorem Hom.mul (hp : Hom wt p a b) (hq : Hom wt q c d) :
    Hom wt (p * q) (a+c) (b+d) := by
  intro m hm
  obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp (support_mul p q hm)
  simp only [Finsupp.add_apply, Nat.add_mul, Finset.sum_add_distrib]
  rw [add_add_add_comm, hp _ hx, hq _ hy]

theorem Hom.trans (hp : Hom wt p a b) (hq : Hom wt q b c) : Hom wt (p * q) a c := by
  intro m hm
  have := hp.mul hq m hm
  omega

theorem Hom.trans' (hp : Hom wt p b c) (hq : Hom wt q a b) : Hom wt (p * q) a c := by
  rw [mul_comm]
  exact hq.trans hp

theorem Hom.shift (hp : Hom wt p a b) (c : ℕ) : Hom wt p (a+c) (b+c) := by
  intro m hm
  rw [← add_assoc,hp _ hm]

theorem Hom.adjust (hp : Hom wt p a b) (he : b + c = d + a) : Hom wt p c d := by
  intro m hm
  have := hp m hm
  omega

theorem Hom.pow (hp : Hom wt p a b) (n : ℕ) : Hom wt (p^n) (n*a) (n*b) := by
  induction n with
  | zero =>
    rw [pow_zero,zero_mul,zero_mul]
    exact Hom.one _ _
  | succ n ih =>
    rw [pow_succ,Nat.succ_mul,Nat.succ_mul]
    exact ih.mul hp

end TC
