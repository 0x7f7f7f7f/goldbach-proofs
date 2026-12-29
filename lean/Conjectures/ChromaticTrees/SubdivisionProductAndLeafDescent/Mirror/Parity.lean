import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Cuts.RootIso
import Mathlib.Algebra.Field.ZMod

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

noncomputable section
namespace StanleyRed.Mirror
open Polynomial RTree

namespace Parity
abbrev F := MvPolynomial ℕ (ZMod 2)
abbrev I := MvPolynomial ℕ ℤ
abbrev rat : I →+* R := MvPolynomial.map (Int.castRingHom ℚ)
abbrev bit : I →+* F := MvPolynomial.map (Int.castRingHom (ZMod 2))

/-- Both expressions come from the same integral polynomial. -/
def Pair (a : R) (b : F) : Prop := ∃ z : I, rat z = a ∧ bit z = b

variable {a a' : R} {b b' : F}

theorem Pair.unique (h : Pair a b) (k : Pair a b') : b = b' := by
  obtain ⟨z,hz,rfl⟩ := h
  obtain ⟨w,hw,rfl⟩ := k
  have hi : Function.Injective rat :=
    MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  exact congrArg bit (hi (hz.trans hw.symm))

theorem Pair.zero : Pair 0 0 := ⟨0,map_zero _,map_zero _⟩
theorem Pair.one : Pair 1 1 := ⟨1,map_one _,map_one _⟩
theorem Pair.var (i : ℕ) : Pair (p i) (MvPolynomial.X i) :=
  ⟨MvPolynomial.X i,MvPolynomial.map_X _ _,MvPolynomial.map_X _ _⟩

theorem Pair.add (h : Pair a b) (k : Pair a' b') : Pair (a+a') (b+b') := by
  obtain ⟨z,rfl,rfl⟩ := h
  obtain ⟨w,rfl,rfl⟩ := k
  exact ⟨z+w,map_add _ _ _,map_add _ _ _⟩

theorem Pair.sub (h : Pair a b) (k : Pair a' b') : Pair (a-a') (b-b') := by
  obtain ⟨z,rfl,rfl⟩ := h
  obtain ⟨w,rfl,rfl⟩ := k
  exact ⟨z-w,map_sub _ _ _,map_sub _ _ _⟩

theorem Pair.mul (h : Pair a b) (k : Pair a' b') : Pair (a*a') (b*b') := by
  obtain ⟨z,rfl,rfl⟩ := h
  obtain ⟨w,rfl,rfl⟩ := k
  exact ⟨z*w,map_mul _ _ _,map_mul _ _ _⟩

theorem Pair.sum {s : Finset ℕ} {f : ℕ → R} {g : ℕ → F}
    (h : ∀ i ∈ s, Pair (f i) (g i)) : Pair (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Pair.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

section
variable {S : Type} [CommRing S]
def grade : MvPolynomial ℕ S →ₐ[S] (MvPolynomial ℕ S)[X] :=
  MvPolynomial.aeval fun i => C (MvPolynomial.X i) * X^i

def atVar (n : ℕ) (z : MvPolynomial ℕ S) : MvPolynomial ℕ S →ₐ[S] MvPolynomial ℕ S :=
  MvPolynomial.aeval fun i => if i=n then z else MvPolynomial.X i

theorem grade_map (φ : ℤ →+* S) (z : I) :
    grade (MvPolynomial.map φ z) = (grade z).map (MvPolynomial.map φ) := by
  induction z using MvPolynomial.induction_on with
  | C x => simp [grade]
  | add _ _ h k => rw [map_add,map_add,h,k,map_add,Polynomial.map_add]
  | mul_X _ i h =>
    rw [map_mul,map_mul,h,map_mul,Polynomial.map_mul,MvPolynomial.map_X]
    simp [grade]

theorem atVar_map (φ : ℤ →+* S) (n : ℕ) (z w : I) :
    atVar n (MvPolynomial.map φ w) (MvPolynomial.map φ z) =
      MvPolynomial.map φ (atVar n w z) := by
  induction z using MvPolynomial.induction_on with
  | C x => simp [atVar]
  | add _ _ h k => rw [map_add,map_add,h,k,map_add,map_add]
  | mul_X _ i h =>
    rw [map_mul,map_mul,h,map_mul,map_mul,MvPolynomial.map_X]
    by_cases hi : i=n <;> simp [atVar,hi]

end

theorem Pair.slice (h : Pair a b) (i : ℕ) : Pair (layer a i) ((grade b).coeff i) := by
  obtain ⟨z,rfl,rfl⟩ := h
  change Pair ((grade (rat z)).coeff i) _
  refine ⟨(grade z).coeff i,?_,?_⟩ <;> rw [grade_map,coeff_map]

theorem Pair.replace (h : Pair a b) (k : Pair a' b') (n : ℕ) :
    Pair (StanleyRed.subst n a' a) (atVar n b' b) := by
  obtain ⟨z,rfl,rfl⟩ := h
  obtain ⟨w,rfl,rfl⟩ := k
  exact ⟨atVar n w z,(atVar_map _ n z w).symm,(atVar_map _ n z w).symm⟩

theorem Pair.finish (h : Pair a b) (n : ℕ) :
    Pair (complete n a) (∑ i ∈ Finset.range n, MvPolynomial.X (n-i) * (grade b).coeff i) :=
  Pair.sum fun i _ => (Pair.var _).mul (h.slice i)

theorem forest_pair_aux (s : Multiset RTree) (h : ∀ x ∈ s, ∃ f, Pair x.Q f) :
    ∃ f, Pair (forest s) f := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1,by rw [forest_zero]; exact Pair.one⟩
  | @cons x s ih =>
    obtain ⟨a,ha⟩ := h x (by simp)
    obtain ⟨b,hb⟩ := ih fun y hy => h y (by simp [hy])
    exact ⟨a*b,by rw [forest_cons]; exact ha.mul hb⟩

theorem q_exists (x : RTree) : ∃ f, Pair x.Q f := by
  induction x using RTree.induction with
  | h s ih =>
    obtain ⟨a,ha⟩ := forest_pair_aux s ih
    rw [Q_eq, U, P_node]
    exact ⟨_, ha.add (ha.finish _)⟩

def q (x : RTree) : F := (q_exists x).choose
def forest₂ (s : Multiset RTree) : F := (s.map q).prod

theorem q_pair (x : RTree) : Pair x.Q (q x) := (q_exists x).choose_spec

@[simp] theorem forest₂_cons (x : RTree) (s : Multiset RTree) :
    forest₂ (x ::ₘ s) = q x * forest₂ s := by simp [forest₂]

theorem forest_pair (s : Multiset RTree) : Pair (forest s) (forest₂ s) := by
  induction s using Multiset.induction_on with
  | empty => simpa [forest₂] using Pair.one
  | @cons x s ih => rw [forest_cons,forest₂_cons]; exact (q_pair x).mul ih

theorem q_ne (x : RTree) : q x ≠ 0 := by
  intro he
  have h := (q_pair x).slice 0
  simp only [(bounds x).2,he,map_zero,Polynomial.coeff_zero] at h
  exact zero_ne_one (h.unique Pair.one)

theorem q_lower {x y : RTree} (he : x.order = y.order) (h : q x = q y) :
    forest₂ x.children = forest₂ y.children := by
  let f := fun i => (grade (q y)).coeff i
  have step (z : RTree) (hz : z.order = y.order) (hq : q z = q y) :
      forest₂ z.children = ∑ i ∈ Finset.range y.order, f i := by
    apply (forest_pair z.children).unique
    change Pair z.P _
    rw [expand z.P_degree,hz]
    apply Pair.sum
    intro i hi
    have hlt := Finset.mem_range.mp hi
    have hs := (q_pair z).slice i
    simp only [layer, wt_Q, coeff_add, coeff_C_mul_X_pow, hz,
      ite_eq_right hlt.ne, add_zero, hq] at hs
    exact hs
  exact (step x he h).trans (step y rfl rfl).symm

theorem q_kill {x y : RTree} (hy : y.order ≤ x.order) :
    atVar x.order (MvPolynomial.X x.order - q x) (q y) =
      if y.order = x.order then q y - q x else q y := by
  have h := (q_pair y).replace ((Pair.var x.order).sub (q_pair x)) x.order
  split
  · rename_i hxy
    obtain ⟨a,ha,hx⟩ := Q_monic_linear x
    obtain ⟨b,hb,hy'⟩ := Q_monic_linear y
    rw [hxy] at hb hy'
    have ht : StanleyRed.subst x.order (p x.order - x.Q) y.Q = y.Q - x.Q := by
      rw [hx,hy',map_add,hb.subst_eq,subst_at]
      ring
    rw [ht] at h
    exact h.unique ((q_pair y).sub (q_pair x))
  · rename_i hne
    have hb := below_of_degree ((bounds y).1.trans_lt (lt_of_le_of_ne hy hne))
    rw [hb.subst_eq] at h
    exact h.unique (q_pair y)

theorem q_partner {x : RTree} {s t : Multiset RTree} (hx : x ∈ s)
    (hm : ∀ y ∈ t, y.order ≤ x.order) (he : forest₂ s = forest₂ t) :
    ∃ y ∈ t, x.order = y.order ∧ q x = q y := by
  let ev := atVar x.order (MvPolynomial.X x.order - q x)
  have hx' : ev (q x) = 0 := by simpa [ev] using q_kill (x:=x) (y:=x) le_rfl
  have zero : ev (forest₂ t) = 0 := by
    obtain ⟨s',rfl⟩ := Multiset.exists_cons_of_mem hx
    rw [← he,forest₂_cons,map_mul,hx',zero_mul]
  unfold forest₂ at zero
  rw [map_multiset_prod,Multiset.map_map,Multiset.prod_eq_zero_iff,Multiset.mem_map] at zero
  obtain ⟨y,hy,ey⟩ := zero
  change ev (q y) = 0 at ey
  rw [show ev (q y) = _ from q_kill (hm y hy)] at ey
  split at ey
  · exact ⟨y,hy,(by assumption : y.order = x.order).symm,(sub_eq_zero.mp ey).symm⟩
  exact False.elim (q_ne y ey)

theorem forest₂_injective : Function.Injective forest₂ := by
  suffices ∀ n : ℕ, ∀ s t : Multiset RTree, total s + total t < n →
      forest₂ s = forest₂ t → s = t by
    exact fun s t h => this _ s t (Nat.lt_succ_self _) h
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    have aux : ∀ s t : Multiset RTree, total s + total t < n+1 → forest₂ s = forest₂ t →
        ∀ x ∈ s, (∀ y ∈ t, y.order ≤ x.order) → s = t := by
      intro s t hn he x hx hmax
      obtain ⟨y,hy,ho,hq⟩ := q_partner hx hmax he
      have hs := order_le_total hx
      have ht := order_le_total hy
      have a := order_node x.children
      have b := order_node y.children
      rw [node_children] at a b
      have hc := ih x.children y.children (by omega) (q_lower ho hq)
      have hxy : x = y := by simpa using congrArg node hc
      subst y
      obtain ⟨s',rfl⟩ := Multiset.exists_cons_of_mem hx
      obtain ⟨t',rfl⟩ := Multiset.exists_cons_of_mem hy
      rw [forest₂_cons, forest₂_cons] at he
      rw [total_cons, total_cons] at hn
      have hxpos := order_pos x
      rw [ih s' t' (by omega) (mul_left_cancel₀ (q_ne x) he)]
    intro s t hn he
    by_cases hz : s + t = 0
    · simp at hz
      exact hz.1.trans hz.2.symm
    obtain ⟨x,hx,hmax⟩ := Multiset.exists_max_image order hz
    rcases Multiset.mem_add.mp hx with hs|ht
    · exact aux s t hn he x hs (fun y h => hmax y (Multiset.mem_add.mpr (.inr h)))
    · exact (aux t s (by omega) he.symm x ht
        (fun y h => hmax y (Multiset.mem_add.mpr (.inl h)))).symm

theorem p_midpoint {A D B : RTree} (h : A.P + D.P = B.P + B.P) : A = B ∧ D = B := by
  have h₁ := (forest_pair A.children).add (forest_pair D.children)
  have h₂ := (forest_pair B.children).add (forest_pair B.children)
  change Pair (A.P + D.P) _ at h₁
  rw [h] at h₁
  have e := h₁.unique h₂
  have twice (a : F) : a+a = 0 := by
    rw [← two_mul,show (2 : F) = 0 by simpa using CharP.cast_eq_zero F 2,zero_mul]
  rw [twice, ← twice (forest₂ A.children)] at e
  have hd := forest₂_injective (add_left_cancel e)
  have hd' : D = A := by simpa using congrArg node hd
  subst D
  rw [← two_mul, ← two_mul] at h
  exact ⟨P_injective (mul_left_cancel₀ (by exact two_ne_zero) h),
    P_injective (mul_left_cancel₀ (by exact two_ne_zero) h)⟩

end Parity

/-- A same-order arithmetic midpoint of two rooted polynomials is rigid. -/
theorem midpoint {A D B : RTree} (ha : A.order = B.order) (hd : D.order = B.order)
    (h : A.L + D.L = B.L + B.L) : A = B ∧ D = B := by
  apply Parity.p_midpoint
  unfold L at h
  rw [ha,hd,← reflect_add,← reflect_add] at h
  have h' := congrArg (reflect B.order) h
  rw [reflect_reflect,reflect_reflect] at h'
  have h'' := congrArg (eval (1 : R)) h'
  simpa only [eval_add,wt_one] using h''

end StanleyRed.Mirror
