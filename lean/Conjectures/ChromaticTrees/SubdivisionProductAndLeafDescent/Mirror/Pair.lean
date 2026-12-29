import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Mirror.High

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

noncomputable section
namespace StanleyRed.Mirror
open Polynomial RTree

open MvPolynomial (pderiv)
variable {i j n m u v : ℕ} {P Q : R[X]} {A D B : RTree} {a : R} {K : List RTree}

def block (P Q : R[X]) (A D : RTree) : R :=
  closeP (A.L * P) * closeP (D.L * Q)

def blockDiff (P Q : R[X]) (A D B : RTree) : R :=
  block P Q A D + block P Q D A - (block P Q B B + block P Q B B)

def sample (i j : ℕ) (P Q : R[X]) (A D : RTree) : R :=
  (A.L * P).coeff i * (D.L * Q).coeff j

def sampleDiff (i j : ℕ) (P Q : R[X]) (A D B : RTree) : R :=
  sample i j P Q A D + sample i j P Q D A -
    (sample i j P Q B B + sample i j P Q B B)

theorem splitDiff_nil (P : R[X]) (A D B : RTree) :
    splitDiff [] P A D B = blockDiff P 1 A D B := by
  simp only [splitDiff,blockDiff,block,separate,mul_one]

theorem splitDiff_cons (V : RTree) (K : List RTree) (P : R[X]) (A D B : RTree) :
    splitDiff (V::K) P A D B =
      blockDiff P (fromRight (V::K)) A D B + splitDiff K (P * V.L) A D B := by
  simp only [splitDiff,separate,blockDiff,block,mul_assoc]
  abel

theorem mark_at (hf : Fits n i (dcoeff i P)) (ha : Short A i) (hn : n < i) :
    pderiv i (closeP (A.L * P)) = (A.L * P).coeff i := by
  rw [pderiv_closeP,dcoeff_mul,ha.deriv,hf.vanish hn,zero_mul,mul_zero,zero_add,map_zero,add_zero]

/-- If one mark can come from a pure kernel block, the other mark is
too large even for the entire opposite side. -/
theorem cross_mark (ha : Short A i) (hd : Short D j)
    (hp : P.natDegree ≤ n) (hq : Q.natDegree ≤ m)
    (fp : Fits n i (dcoeff i P)) (fq : Fits m j (dcoeff j Q))
    (hs : A.order+n+m < i+j) (ht : D.order+n+m < i+j) :
    pderiv i (closeP (A.L * P)) * pderiv j (closeP (D.L * Q)) =
      sample i j P Q A D := by
  have e (X : RTree) {s k : ℕ} {F : R[X]} (hF : F.natDegree ≤ s)
      (h' : Fits s k (dcoeff k F)) (he : X.order + s < k) :
      pderiv k (closeP (X.L * F)) = 0 ∧ (X.L * F).coeff k = 0 := by
    have h := (Good.L X (i:=k) (j:=k))
    have hh : (X.L * F).natDegree ≤ X.order + s := natDegree_mul_le.trans
      (Nat.add_le_add h.deg hF)
    exact ⟨(Fits.prod h.deg hF h.fst h').mark hh he,
      coeff_eq_zero_of_natDegree_lt (hh.trans_lt he)⟩
  unfold sample
  by_cases hi : n < i
  · by_cases hj : m < j
    · rw [mark_at fp ha hi,mark_at fq hd hj]
    obtain ⟨h1,h2⟩ := e A hp fp (by omega)
    rw [h1,h2,zero_mul,zero_mul]
  obtain ⟨h1,h2⟩ := e D hq fq (by omega)
  rw [h1,h2,mul_zero,mul_zero]

theorem block_pair (ha : Short A u) (hd : Short D u) (hi : u ≤ i) (hj : u ≤ j)
    (hp : Good i j n P) (hq : Good i j m Q)
    (hs : A.order+n+m < i+j) (ht : D.order+n+m < i+j) :
    pderiv j (pderiv i (block P Q A D)) = sample i j P Q A D + sample j i P Q A D := by
  have ha' := ((Good.L A).mul hp).no_pair (by omega)
  have hd' := ((Good.L D).mul hq).no_pair (by omega)
  have e := cross_mark (ha.mono hi) (hd.mono hj) hp.deg hq.deg hp.fst hq.snd hs ht
  have e' := cross_mark (ha.mono hj) (hd.mono hi) hp.deg hq.deg hp.snd hq.fst
    (by omega) (by omega)
  unfold block
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,Derivation.leibniz,
    Derivation.leibniz,ha',hd']
  simp only [smul_eq_mul,mul_zero,zero_add]
  rw [mul_comm (pderiv i (closeP (D.L * Q))),e,e',add_comm]

theorem blockDiff_pair (h : Peak A D B u v a) (hs : Small A D B u) (hi : u ≤ i) (hj : u ≤ j)
    (hp : Good i j n P) (hq : Good i j m Q) (hm : B.order+n+m < i+j) :
    pderiv j (pderiv i (blockDiff P Q A D B)) =
      sampleDiff i j P Q A D B + sampleDiff j i P Q A D B := by
  have ha := h.ha
  have hd := h.hd
  have ea := block_pair hs.1 hs.2.1 hi hj hp hq (by omega) (by omega)
  have ed := block_pair hs.2.1 hs.1 hi hj hp hq (by omega) (by omega)
  have eb := block_pair hs.2.2 hs.2.2 hi hj hp hq hm hm
  simp only [blockDiff,sampleDiff,map_add,map_sub,ea,ed,eb]
  abel

end StanleyRed.Mirror
