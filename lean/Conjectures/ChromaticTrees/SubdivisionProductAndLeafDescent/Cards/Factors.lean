import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Cuts.RootIso
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.Data.Nat.Prime.Int

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

noncomputable section
namespace StanleyRed.Cards
open RTree Polynomial
open scoped Classical

/-- The two applications use (a,b)=(2,3) and (3,1).
The boundary weight is a/b. We keep coefficients integral throughout factorization. -/
structure Params where
  a : ℤ
  b : ℤ
  prime : Prime a
  coprime : ¬ a ∣ b

def cards : Params := ⟨2, 3, Int.prime_two, by decide⟩
def hosts : Params := ⟨3, 1, Int.prime_three, by decide⟩

namespace Params
variable (t : Params)

def step (s : Multiset (ℕ × ℤ[X])) : ℕ × ℤ[X] :=
  let m := (s.map Prod.fst).sum
  (m + 1, X * (s.map Prod.snd).prod + C (t.a * t.b ^ m))

def branch (x : RTree) : ℤ[X] := (fold t.step x).2

def bag (s : Multiset RTree) : ℤ[X] := (s.map t.branch).prod

theorem step_order (x : RTree) : (fold t.step x).1 = x.order := by
  induction x using RTree.induction with
  | h s ih =>
    rw [fold_node, order_node]
    simp only [step, total, Multiset.map_map]
    congr 2
    exact Multiset.map_congr rfl ih

theorem branch_node (s : Multiset RTree) :
    t.branch (node s) = X * t.bag s + C (t.a * t.b ^ total s) := by
  rw [branch, fold_node]
  simp only [step, Multiset.map_map, Function.comp_def, step_order, total, bag, branch]
  rfl

theorem branch_decomp (x : RTree) :
    t.branch x = X * t.bag x.children + C (t.a * t.b ^ (x.order - 1)) := by
  rw [← node_children x, branch_node, children_node, order_node, Nat.add_sub_cancel]

@[simp] theorem bag_zero : t.bag 0 = 1 := by simp [bag]

@[simp] theorem bag_cons (x : RTree) (s : Multiset RTree) :
    t.bag (x ::ₘ s) = t.branch x * t.bag s := by simp [bag]

@[simp] theorem bag_add (s u : Multiset RTree) :
    t.bag (s + u) = t.bag s * t.bag u := by simp [bag, Multiset.prod_add]

def reduce := Ideal.Quotient.mk (Ideal.span {t.a})

@[simp] theorem reduce_a : t.reduce t.a = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_refl _))

def Shape (f : ℤ[X]) (n : ℕ) : Prop :=
  f.Monic ∧ f.natDegree = n ∧ f.map t.reduce = X ^ n

theorem bag_shape_aux (s : Multiset RTree) (h : ∀ x ∈ s, t.Shape (t.branch x) x.order) :
    t.Shape (t.bag s) (total s) := by
  induction s using Multiset.induction_on with
  | empty => simp [Shape]
  | @cons x s ih =>
    obtain ⟨m₁, d₁, r₁⟩ := h x (by simp)
    obtain ⟨m₂, d₂, r₂⟩ := ih (fun y hy => h y (by simp [hy]))
    rw [bag_cons, total_cons]
    exact ⟨m₁.mul m₂, by rw [natDegree_mul m₁.ne_zero m₂.ne_zero, d₁, d₂],
      by rw [Polynomial.map_mul, r₁, r₂, pow_add]⟩

theorem branch_shape (x : RTree) : t.Shape (t.branch x) x.order := by
  induction x using RTree.induction with
  | h s ih =>
    obtain ⟨m,d,r⟩ := t.bag_shape_aux s ih
    rw [branch_node,order_node]
    have deg : (X * t.bag s).natDegree = total s + 1 := by
      rw [natDegree_X_mul m.ne_zero, d]
    refine ⟨(monic_X.mul m).add_of_left ?_, by rw [natDegree_add_C, deg], ?_⟩
    · exact degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp (by rw [deg]; omega))
    rw [Polynomial.map_add, Polynomial.map_mul, map_X, r, map_C, map_mul, reduce_a,
      zero_mul, C_0, add_zero, pow_succ']

theorem bag_shape (s : Multiset RTree) : t.Shape (t.bag s) (total s) :=
  t.bag_shape_aux s (fun x _ => t.branch_shape x)

theorem bag_monic (s : Multiset RTree) : (t.bag s).Monic := (t.bag_shape s).1
theorem bag_degree (s : Multiset RTree) : (t.bag s).natDegree = total s := (t.bag_shape s).2.1
theorem bag_ne_zero (s : Multiset RTree) : t.bag s ≠ 0 := (t.bag_monic s).ne_zero

theorem eisenstein {f : ℤ[X]} (hu : f.IsPrimitive) (hn : 0 < f.natDegree)
    (hl : ¬ t.a ∣ f.leadingCoeff)
    (hr : f.map t.reduce = C (t.reduce f.leadingCoeff) * X ^ f.natDegree)
    (hc : ¬ t.a ^ 2 ∣ f.coeff 0) : Prime f := by
  apply Irreducible.prime
  refine irreducible_of_eisenstein_criterion
    ((Ideal.span_singleton_prime t.prime.ne_zero).mpr t.prime)
    (fun h => hl (Ideal.mem_span_singleton.mp h)) ?_
    (natDegree_pos_iff_degree_pos.mp hn) ?_ hu
  · intro i hi
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change t.reduce (f.coeff i) = 0
    rw [← coeff_map, hr, coeff_C_mul_X_pow, ite_eq_right (coe_lt_degree.mp hi).ne]
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact hc

theorem branch_prime (x : RTree) : Prime (t.branch x) := by
  obtain ⟨m,d,r⟩ := t.branch_shape x
  refine t.eisenstein m.isPrimitive (by rw [d]; exact x.order_pos)
    (by rw [m.leadingCoeff]; exact t.prime.not_dvd_one) ?_ ?_
  · rw [m.leadingCoeff, map_one, C_1, one_mul, d, r]
  rw [branch_decomp, coeff_add, coeff_X_mul_zero, zero_add, coeff_C_zero, sq]
  intro h
  exact t.coprime (t.prime.dvd_of_dvd_pow ((mul_dvd_mul_iff_left t.prime.ne_zero).mp h))

theorem partner {x : RTree} {s : Multiset RTree} (h : t.branch x ∣ t.bag s) :
    ∃ y ∈ s, t.branch x = t.branch y := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [bag_zero] at h
    exact ((t.branch_prime x).not_dvd_one h).elim
  | @cons y s ih =>
    rw [bag_cons] at h
    rcases (t.branch_prime x).dvd_or_dvd h with h | h
    · exact ⟨y, by simp, eq_of_monic_of_associated (t.branch_shape x).1
        (t.branch_shape y).1 ((t.branch_prime x).associated_of_dvd (t.branch_prime y) h)⟩
    obtain ⟨z,hz,e⟩ := ih h
    exact ⟨z,by simp [hz],e⟩

theorem bag_injective : Function.Injective t.bag := by
  suffices ∀ n : ℕ, ∀ s u : Multiset RTree, total s < n → t.bag s = t.bag u → s = u by
    exact fun s u h => this _ s u (Nat.lt_succ_self _) h
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro s u h e
    cases s using Multiset.induction_on with
    | empty =>
      cases u using Multiset.induction_on with
      | empty => rfl
      | @cons x s =>
        have hh := congrArg natDegree e
        rw [bag_degree,bag_degree,total_zero,total_cons] at hh
        have := x.order_pos
        omega
    | @cons x s =>
      rw [bag_cons] at e
      obtain ⟨y,hy,eq⟩ := t.partner (dvd_of_mul_right_eq _ e)
      have he : x.order = y.order := by
        rw [← (t.branch_shape x).2.1, ← (t.branch_shape y).2.1, eq]
      have hp : t.bag x.children = t.bag y.children := by
        rw [branch_decomp, branch_decomp, he] at eq
        exact mul_left_cancel₀ X_ne_zero (add_right_cancel eq)
      rw [total_cons] at h
      have hd := order_node x.children
      rw [node_children] at hd
      have hxy : x = y := by simpa using congrArg node (ih _ _ (by omega) hp)
      subst y
      obtain ⟨w,rfl⟩ := Multiset.exists_cons_of_mem hy
      rw [bag_cons] at e
      rw [ih s w (by omega) (mul_left_cancel₀ (t.branch_prime x).ne_zero e)]

end Params
end StanleyRed.Cards
