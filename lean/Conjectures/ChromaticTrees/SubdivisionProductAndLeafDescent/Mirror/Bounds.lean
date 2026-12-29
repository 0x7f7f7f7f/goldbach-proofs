import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Mirror.Caps

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

noncomputable section
namespace StanleyRed.Mirror
open Polynomial RTree

open MvPolynomial (pderiv)
variable {i j n m k : ℕ} {f g : R[X]}

/-- Either the derivative vanishes, or the recorded marker and the open
root component fit in the available number of vertices. -/
def Fits (n i : ℕ) (f : R[X]) : Prop := f = 0 ∨ f.natDegree + i ≤ n

theorem Fits.vanish (h : Fits n i f) (hn : n < i) : f = 0 := h.resolve_right (by omega)

theorem Fits.coeff (h : Fits n i f) (hn : n < i+k) : f.coeff k = 0 := by
  rcases h with rfl|h
  · simp
  exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem Fits.add (h : Fits n i f) (h' : Fits n i g) : Fits n i (f+g) := by
  rcases h with rfl|h
  · simpa using h'
  rcases h' with rfl|h'
  · simp [Fits,h]
  exact Or.inr (by have := natDegree_add_le f g; omega)

theorem Fits.mul (h : Fits n i f) (h' : Fits m j g) : Fits (n+m) (i+j) (f*g) := by
  rcases h with rfl|h
  · exact Or.inl (zero_mul _)
  rcases h' with rfl|h'
  · exact Or.inl (mul_zero _)
  exact Or.inr (by have := natDegree_mul_le (p:=f) (q:=g); omega)

theorem Fits.prod (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ m)
    (h : Fits n i (dcoeff i f)) (h' : Fits m i (dcoeff i g)) :
    Fits (n+m) i (dcoeff i (f*g)) := by
  rw [dcoeff_mul]
  exact Fits.add (by simpa using h.mul (show Fits m 0 g from .inr hg))
    (by simpa using (show Fits n 0 f from .inr hf).mul h')

/-- The size tests needed for one fixed ordered pair of markers. This
definition also applies to signed differences with reduced degree. -/
structure Good (i j n : ℕ) (f : R[X]) : Prop where
  deg : f.natDegree ≤ n
  fst : Fits n i (dcoeff i f)
  snd : Fits n j (dcoeff j f)
  both : n < i+j → dcoeff j (dcoeff i f) = 0

theorem Good.nolabel (hf : f.natDegree ≤ n) (hi : dcoeff i f = 0) (hj : dcoeff j f = 0) :
    Good i j n f := ⟨hf,Or.inl hi,Or.inl hj,by intro; rw [hi,map_zero]⟩

theorem Good.one : Good i j 0 1 := Good.nolabel (by simp) (dcoeff_one _) (dcoeff_one _)

theorem Good.var : Good i j 1 X := Good.nolabel (by simp) (dcoeff_X _) (dcoeff_X _)

theorem Good.mul (h : Good i j n f) (h' : Good i j m g) : Good i j (n+m) (f*g) := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add h.deg h'.deg),
    Fits.prod h.deg h'.deg h.fst h'.fst, Fits.prod h.deg h'.deg h.snd h'.snd, ?_⟩
  intro hn
  have e := (h.fst.mul h'.snd).vanish hn
  have e' := (h.snd.mul h'.fst).vanish (by omega)
  rw [dcoeff_mul,map_add,dcoeff_mul,dcoeff_mul,h.both (by omega),h'.both (by omega),e,e']
  simp

theorem Fits.mark (h : Fits n i (dcoeff i f)) (hd : f.natDegree ≤ n) (hn : n < i) :
    pderiv i (closeP f) = 0 := by
  rw [pderiv_closeP,h.vanish hn,map_zero,coeff_eq_zero_of_natDegree_lt (hd.trans_lt hn),zero_add]

theorem Good.no_pair (h : Good i j n f) (hn : n < i+j) :
    pderiv j (pderiv i (closeP f)) = 0 := by
  rw [pderiv_closeP,map_add,← coeff_dcoeff,pderiv_closeP,h.both hn,map_zero,
    h.snd.coeff (by omega),h.fst.coeff hn,zero_add,zero_add]

theorem Fits.seal (h : Fits n i (dcoeff i f)) (hd : f.natDegree ≤ n) :
    Fits n i (dcoeff i (C (closeP f))) := by
  rw [dcoeff_C]
  by_cases hi : n < i
  · exact Or.inl (by rw [h.mark hd hi,map_zero])
  exact Or.inr (by rw [natDegree_C]; omega)

theorem Good.seal (h : Good i j n f) : Good i j n (f+C (closeP f)) := by
  refine ⟨natDegree_add_le_of_degree_le h.deg (by simp),?_,?_,?_⟩
  · rw [map_add]
    exact h.fst.add (h.fst.seal h.deg)
  · rw [map_add]
    exact h.snd.add (h.snd.seal h.deg)
  intro hn
  rw [map_add,map_add,h.both hn,dcoeff_C,dcoeff_C,h.no_pair hn,map_zero,zero_add]

theorem Good.nodeAux (s : Multiset RTree) (h : ∀ x ∈ s, Good i j x.order x.D) :
    Good i j (total s) (s.map RTree.D).prod := by
  induction s using Multiset.induction_on with
  | empty => simpa using (Good.one (i:=i) (j:=j))
  | @cons x s ih =>
    rw [total_cons,Multiset.map_cons,Multiset.prod_cons]
    exact (h x (by simp)).mul (ih (fun y hy => h y (by simp [hy])))

theorem Good.L (x : RTree) : Good i j x.order x.L := by
  induction x using RTree.induction with
  | h s ih =>
    rw [L_eq,children_node,order_node,Nat.add_comm]
    exact Good.var.mul (Good.nodeAux s (fun y hy => by
      rw [D_eq,← closeP_L]; exact (ih y hy).seal))

theorem Good.D (x : RTree) : Good i j x.order x.D := by
  rw [D_eq,← closeP_L]
  exact (Good.L x).seal

theorem Good.left_zero (h : Good i j n f) (hn : n < i) :
    pderiv i (closeP f) = 0 := h.fst.mark h.deg hn

theorem Good.right_zero (h : Good i j n f) (hn : n < j) :
    pderiv j (closeP f) = 0 := h.snd.mark h.deg hn

end StanleyRed.Mirror
