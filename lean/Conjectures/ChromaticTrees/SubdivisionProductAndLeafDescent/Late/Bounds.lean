import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Decoration.Rows

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

noncomputable section
namespace StanleyRed.Decoration.Pack.Late
open RTree Polynomial
open scoped Classical

variable {A B : RTree} {s : Bag} {b n d : ℕ} {p q : R[X]} {ι : Type}

theorem bound_add (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) :
    (p + q).natDegree ≤ n := (natDegree_add_le p q).trans (max_le hp hq)

theorem bound_mul (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ d) :
    (p * q).natDegree ≤ n + d := natDegree_mul_le.trans (Nat.add_le_add hp hq)

theorem strip_pow (B : RTree) (n : ℕ) {d : ℕ} {p : R[X]}
    (h : (B.L ^ n * p).natDegree ≤ B.order * n + d) : p.natDegree ≤ d := by
  by_cases h0 : p = 0
  · simp [h0]
  rw [natDegree_mul (pow_ne_zero n B.L_monic.ne_zero) h0,natDegree_pow,L_degree,
    Nat.mul_comm n B.order] at h
  omega

theorem strip (B : RTree) {d : ℕ} {p : R[X]}
    (h : (B.L * p).natDegree ≤ B.order + d) : p.natDegree ≤ d := by
  apply strip_pow B 1
  simpa using h

theorem bound_over {u : Multiset ι} {f : ι → R[X]} (h : ∀ x ∈ u, (f x).natDegree ≤ n) :
    (over u f).natDegree ≤ n := by
  induction u using Multiset.induction_on with
  | empty => simp [over]
  | @cons i u ih =>
    rw [over,Multiset.map_cons,Multiset.sum_cons]
    exact bound_add (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))

theorem over_mul (u : Multiset ι) (f : ι → R[X]) (p : R[X]) :
    over u (fun i => p * f i) = p * over u f := by
  induction u using Multiset.induction_on with
  | empty => simp [over]
  | @cons i u ih =>
    unfold over at *
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.map_cons,Multiset.sum_cons,ih,mul_add]

theorem over_mul' (u : Multiset ι) (f : ι → R[X]) (p : R[X]) :
    over u (fun i => f i * p) = over u f * p := by
  rw [mul_comm _ p,← over_mul]
  exact over_congr (fun i _ => mul_comm _ _)

theorem over_sub (u : Multiset ι) (f g : ι → R[X]) :
    over u (fun i => f i - g i) = over u f - over u g := Multiset.sum_map_sub

theorem over_add (u : Multiset ι) (f g : ι → R[X]) :
    over u (fun i => f i + g i) = over u f + over u g := Multiset.sum_map_add

def delta (B A : RTree) := A.L - B.L

def totalDelta (B : RTree) (s : Bag) := over s (delta B)

def squares (B : RTree) (s : Bag) := over s (fun A => delta B A ^ 2)

@[simp] theorem totalDelta_zero (B : RTree) : totalDelta B 0 = 0 := by simp [totalDelta,over]

@[simp] theorem squares_zero (B : RTree) : squares B 0 = 0 := by simp [squares,over]

theorem totalDelta_cons (B A : RTree) (s : Bag) :
    totalDelta B (A ::ₘ s) = delta B A + totalDelta B s := by simp [totalDelta,over]

theorem totalDelta_add (B : RTree) (s t : Bag) :
    totalDelta B (s+t) = totalDelta B s + totalDelta B t := by simp [totalDelta,over]

theorem squares_cons (B A : RTree) (s : Bag) :
    squares B (A ::ₘ s) = delta B A ^ 2 + squares B s := by simp [squares,over]

@[simp] theorem delta_constant (B A : RTree) : (delta B A).coeff 0 = 0 := by simp [delta]

@[simp] theorem totalDelta_constant (B : RTree) (s : Bag) : (totalDelta B s).coeff 0 = 0 := by
  rw [totalDelta, over_coeff]
  exact over_zero (fun x _ => delta_constant _ _)

def diff (B : RTree) (s : Bag) := body id s - B.L ^ s.card

/-- Scaled remainders avoid negative exponents for bags of size below three. -/
def one (B : RTree) (s : Bag) := B.L * diff B s

def two (B : RTree) (s : Bag) := B.L * (one B s - B.L ^ s.card * totalDelta B s)

def three (B : RTree) (s : Bag) :=
  B.L * (two B s + two B s - B.L ^ s.card * ((totalDelta B s)^2 - squares B s))

theorem one_cons (B A : RTree) (s : Bag) :
    one B (A ::ₘ s) = B.L * (one B s + delta B A * body id s) := by
  simp only [one,diff,body_cons,Multiset.card_cons,pow_succ,delta,id_eq]
  ring

theorem two_cons (B A : RTree) (s : Bag) :
    two B (A ::ₘ s) = B.L * (two B s + delta B A * one B s) := by
  rw [two,one_cons,Multiset.card_cons,totalDelta_cons,pow_succ,two,one,diff]
  ring

theorem three_cons (B A : RTree) (s : Bag) :
    three B (A ::ₘ s) = B.L * (three B s +
      (delta B A * two B s + delta B A * two B s)) := by
  rw [three,two_cons,Multiset.card_cons,totalDelta_cons,squares_cons,pow_succ,
    three,two]
  ring

structure Bounds (B : RTree) (d : ℕ) (s : Bag) : Prop where
  fit : Fit id B.order s
  small : ∀ A ∈ s, (delta B A).natDegree ≤ d

theorem Bounds.mono {t : Bag} (h : Bounds B d s) (ht : t ≤ s) :
    Bounds B d t := ⟨h.fit.mono ht,fun _ ha => h.small _ (Multiset.mem_of_le ht ha)⟩

theorem Bounds.degree (h : Bounds B d s) :
    (one B s).natDegree ≤ B.order * s.card + d ∧
    (two B s).natDegree ≤ B.order * s.card + (d+d) ∧
    (three B s).natDegree ≤ B.order * s.card + (d+d+d) := by
  induction s using Multiset.induction_on with
  | empty => simp [one,two,three,diff]
  | @cons A s ih =>
    have hA := h.small A (by simp)
    have hs : Bounds B d s := h.mono (Multiset.le_cons_self _ _)
    obtain ⟨h₁,h₂,h₃⟩ := ih hs
    have hb := B.L_degree.le
    rw [one_cons,two_cons,three_cons,Multiset.card_cons,Nat.mul_succ]
    refine ⟨?_,?_,?_⟩
    · have hm := bound_mul hA hs.fit.degree.le
      have hx := bound_mul hb (bound_add h₁ (hm.trans (by omega)))
      exact hx.trans (by omega)
    · have hm := bound_mul hA h₁
      have hx := bound_mul hb (bound_add h₂ (hm.trans (by omega)))
      exact hx.trans (by omega)
    have hm := bound_mul hA h₂
    have hx := bound_mul hb (bound_add h₃ ((bound_add hm hm).trans (by omega)))
    exact hx.trans (by omega)

theorem Bounds.first_bound (h : Bounds B d s) :
    (B.L * diff B s).natDegree ≤ B.order * s.card + d := h.degree.1

theorem Bounds.second_bound (h : Bounds B d s) (hd : d+d ≤ B.order) :
    (B.L * diff B s - B.L ^ s.card * totalDelta B s).natDegree ≤ B.order * s.card :=
  strip B (h.degree.2.1.trans (by omega))

theorem Bounds.third_bound (h : Bounds B d s) (hd : d+d ≤ B.order) :
    (two B s + two B s - B.L ^ s.card * ((totalDelta B s)^2 - squares B s)).natDegree ≤
      B.order * s.card + d := strip B (h.degree.2.2.trans (by omega))

end StanleyRed.Decoration.Pack.Late
