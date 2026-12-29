import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Late.Rows
import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.RootTest.Valid
import Mathlib.Algebra.MvPolynomial.Funext

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

noncomputable section
namespace StanleyRed.Decoration.Pack.Late
open RTree Polynomial
open scoped Classical

variable {P : Pack} {B A : RTree} {s : Bag} {d : ℕ}

theorem Bounds.variance (h : Bounds B d P.labels) (hd : d+d ≤ B.order) (hN : 3 ≤ P.size)
    (ha : totalDelta B P.labels = 0)
    (ho : (diff B P.labels).natDegree ≤ B.order * (P.size-2) + d) :
    (squares B P.labels).natDegree ≤ d := by
  have h₂ : (two B P.labels).natDegree ≤ B.order * P.size + d := by
    rw [two,ha,mul_zero,sub_zero,one]
    have hd₁ := bound_mul B.L_degree.le (bound_mul B.L_degree.le ho)
    have hr := rise B.order P.size (by omega)
    have hr' := rise B.order (P.size-1) (by omega)
    rw [show P.size - 1 - 1 = P.size - 2 by omega] at hr'
    exact hd₁.trans (by omega)
  have h₃ := h.third_bound hd
  rw [ha,show two B P.labels + two B P.labels -
      B.L ^ P.labels.card * ((0 : R[X]) ^ 2 - squares B P.labels) =
      two B P.labels + two B P.labels + B.L ^ P.labels.card * squares B P.labels by ring] at h₃
  have hs := (natDegree_add_le_iff_right _ _ (bound_add h₂ h₂)).mp h₃
  exact strip_pow B P.size hs

/-- A sum of polynomial squares over the rationals can only vanish termwise.
Evaluate at every rational point, then use multivariate polynomial extensionality. -/
theorem vanishing_squares {f : RTree → R} (h : over s (fun x => f x ^ 2) = 0)
    (hx : A ∈ s) : f A = 0 := by
  apply MvPolynomial.funext
  intro v
  have e := congrArg (MvPolynomial.eval v) h
  rw [over_hom, map_zero] at e
  simp only [map_pow] at e
  let g (x : RTree) := (MvPolynomial.eval v (f x)) ^ 2
  have hn : ∀ u ∈ s.map g, 0 ≤ u := by
    intro u hu
    obtain ⟨x,_,rfl⟩ := Multiset.mem_map.mp hu
    exact sq_nonneg _
  have hl := Multiset.single_le_sum hn (g A) (Multiset.mem_map.mpr ⟨A,hx,rfl⟩)
  have he : (s.map g).sum = 0 := e
  rw [he] at hl
  rw [map_zero]
  exact sq_eq_zero_iff.mp (le_antisymm hl (sq_nonneg _))

theorem Bounds.peak_zero (h : Bounds B d s) (hq : (squares B s).natDegree ≤ d)
    (ha : A ∈ s) (hd : d = (delta B A).natDegree) : d = 0 := by
  by_contra hz
  have eq : over s (fun x => ((delta B x).coeff d)^2) = 0 := by
    have e := coeff_eq_zero_of_natDegree_lt (show (squares B s).natDegree < d+d by omega)
    rw [squares,over_coeff] at e
    refine Eq.trans (over_congr ?_) e
    intro x hx
    rw [sq,sq,coeff_mul_add_eq_of_natDegree_le (h.small x hx) (h.small x hx)]
  have ha' : delta B A ≠ 0 := by
    intro e
    exact hz (by rw [hd,e,natDegree_zero])
  have hc := vanishing_squares (f:= fun x => (delta B x).coeff d) eq ha
  rw [hd] at hc
  exact (leadingCoeff_ne_zero.mpr ha') hc

theorem Bounds.rigid (h : Bounds B 0 s) : ∀ A ∈ s, A = B := by
  intro A hA
  have hd := Nat.eq_zero_of_le_zero (h.small A hA)
  have e : delta B A = 0 := by rw [eq_C_of_natDegree_eq_zero hd,delta_constant,C_0]
  exact RootTest.L_injective (sub_eq_zero.mp e)

end StanleyRed.Decoration.Pack.Late
