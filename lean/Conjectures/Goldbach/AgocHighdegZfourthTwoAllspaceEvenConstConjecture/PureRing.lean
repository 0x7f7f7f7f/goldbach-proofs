import Mathlib

-- SPDX-License-Identifier: Apache-2.0
/- Adapted for a quartic field of signature (2,1) from FieldSupply in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

/-!
## The power coordinates

The norm is computed by first eliminating the sign of the chosen fourth
root, then the sign of its square. In particular a sign change costs
nothing at either the determinant or the prime level.
-/

namespace Qrt2

abbrev Triple := ℤ × ℤ × ℤ × ℤ

def normForm (x : Triple) : ℤ :=
  let (a,b,c,d) := x
  (a^2 + 2*c^2 - 2*2*b*d)^2 - 2*(2*a*c - b^2 - 2*d^2)^2

def good (v : Triple) := (normForm v).natAbs.Prime

def one : Triple := (1,0,0,0)

def prod (x y : Triple) : Triple :=
  let (a,b,c,d) := x
  let (e,f,g,h) := y
  (a*e + 2*(b*h+c*g+d*f),
   a*f+b*e+2*(c*h+d*g),
   a*g+b*f+c*e+2*d*h,
   a*h+b*g+c*f+d*e)

def inverseNumerator (x : Triple) : Triple :=
  let (a,b,c,d) := x
  prod (a,-b,c,-d) (a^2+2*c^2-2*2*b*d,0,b^2+2*d^2-2*a*c,0)

@[simp] lemma norm_one : normForm one = 1 := by decide
@[simp] lemma norm_neg (x : Triple) : normForm (-x) = normForm x := by
  rcases x with ⟨a,b,c,d⟩
  simp only [normForm]
  ring

theorem good_neg (x : Triple) : good (-x) ↔ good x := by simp [good]

@[simp] lemma one_prod (x : Triple) : prod one x = x := by
  rcases x with ⟨a,b,c,d⟩
  simp [prod,one]

lemma prod_comm (x y : Triple) : prod x y = prod y x := by
  rcases x with ⟨a,b,c,d⟩
  rcases y with ⟨e,f,g,h⟩
  ext <;> simp only [prod] <;> ring

lemma prod_assoc (x y z : Triple) : prod (prod x y) z = prod x (prod y z) := by
  rcases x with ⟨a,b,c,d⟩
  rcases y with ⟨e,f,g,h⟩
  rcases z with ⟨k,l,m,n⟩
  ext <;> simp only [prod] <;> ring

lemma prod_sub (u x y : Triple) : prod u (x-y) = prod u x - prod u y := by
  rcases x with ⟨a,b,c,d⟩
  rcases y with ⟨e,f,g,h⟩
  rcases u with ⟨k,l,m,n⟩
  ext <;> simp only [prod, Prod.mk_sub_mk] <;> ring

theorem inv_num (x : Triple) :
    prod (inverseNumerator x) x = (normForm x,0,0,0) := by
  rcases x with ⟨a,b,c,d⟩
  ext <;> simp only [prod,normForm,inverseNumerator] <;> ring

noncomputable section
open Polynomial NumberField Module
open scoped Classical

namespace Field

def f : ℤ[X] := X^4 - C 2
def fq : ℚ[X] := f.map (algebraMap ℤ ℚ)

lemma f_monic : f.Monic := by
  apply (monic_X_pow 4).sub_of_left
  compute_degree!

lemma degree_f : f.natDegree = 4 := natDegree_X_pow_sub_C _
lemma fq_monic : fq.Monic := f_monic.map _
lemma degree_fq : fq.natDegree = 4 := by rw [fq,f_monic.natDegree_map,degree_f]

lemma f_eisen : f.IsEisensteinAt (Ideal.span {(2 : ℤ)}) := by
  constructor
  · rw [f_monic.leadingCoeff,Ideal.mem_span_singleton]
    norm_num
  · intro k hk
    rw [degree_f] at hk
    rw [Ideal.mem_span_singleton]
    interval_cases k <;> norm_num [f,coeff_X_pow,coeff_C]
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    norm_num [f,coeff_X_pow,coeff_C]

lemma d_prime : Prime (2 : ℤ) := by norm_num

lemma irreducible_f : Irreducible f := by
  exact f_eisen.irreducible ((Ideal.span_singleton_prime d_prime.ne_zero).mpr d_prime)
    f_monic.isPrimitive (by rw [degree_f];decide)

instance : Fact (Irreducible fq) :=
  ⟨(f_monic.irreducible_iff_irreducible_map_fraction_map).mp irreducible_f⟩

abbrev K := AdjoinRoot fq
abbrev O := 𝓞 K
def t : K := AdjoinRoot.root fq

theorem rank : finrank ℚ K = 4 := by
  rw [(AdjoinRoot.powerBasis fq_monic.ne_zero).finrank,AdjoinRoot.powerBasis_dim,degree_fq]

lemma fq_eq : fq = X^4 - C (2 : ℚ) := by
  rw [fq,f,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,map_ofNat]

theorem fourth : t^4 = 2 := by
  have h : aeval t fq = 0 := by rw [aeval_def]; exact AdjoinRoot.eval₂_root _
  simp only [fq_eq,map_sub,map_pow,aeval_X,aeval_C] at h
  simpa only [map_ofNat,sub_eq_zero] using h

def root : O := ⟨t, f, f_monic, by simp [f, fourth]⟩

theorem root_fourth : root^4 = 2 := by
  apply FaithfulSMul.algebraMap_injective O K
  simp only [map_pow,map_ofNat]
  exact fourth

abbrev pb := AdjoinRoot.powerBasis fq_monic.ne_zero

def basisQ : Basis (Fin 4) ℚ K :=
  pb.basis.reindex (finCongr (by rw [AdjoinRoot.powerBasis_dim,degree_fq]))

lemma basisQ_apply (i : Fin 4) : basisQ i = t^(i:ℕ) := by
  rw [basisQ, Basis.reindex_apply, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis_gen]
  rfl

def compMatrix : Matrix (Fin 4) (Fin 4) ℚ := !![0,0,0,2; 1,0,0,0; 0,1,0,0; 0,0,1,0]

lemma mul_matrix : Algebra.leftMulMatrix basisQ t = compMatrix := by
  have h0 : t * basisQ 0 = basisQ 1 := by simp [basisQ_apply]
  have h1 : t * basisQ 1 = basisQ 2 := by simp [basisQ_apply,pow_two]
  have h2 : t * basisQ 2 = basisQ 3 := by simp [basisQ_apply]; ring
  have h3 : t * basisQ 3 = (2:ℚ) • basisQ 0 := by
    simp [basisQ_apply,Algebra.smul_def]
    linear_combination fourth
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  fin_cases i <;> fin_cases j <;>
    simp [h0,h1,h2,h3,compMatrix,Basis.repr_self]

def ofTriple : Triple →+ O where
  toFun v := v.1 + v.2.1 * root + v.2.2.1 * root^2 + v.2.2.2 * root^3
  map_zero' := by simp
  map_add' := by
    intro x y
    simp only [Prod.fst_add,Prod.snd_add,Int.cast_add]
    ring

lemma ofTriple_def (a b c d : ℤ) :
    ofTriple (a,b,c,d) = (a:O) + b * root + c * root^2 + d * root^3 := rfl

lemma ofTriple_mul (x y : Triple) : ofTriple (prod x y) = ofTriple x * ofTriple y := by
  rcases x with ⟨a,b,c,d⟩
  rcases y with ⟨e,f,g,h⟩
  simp only [prod,ofTriple_def]
  push_cast
  linear_combination -((b:O)*h+c*g+d*f+(c*h+d*g)*root+d*h*root^2)*root_fourth

lemma ofTriple_one : ofTriple one = 1 := by simp [one,ofTriple_def]

lemma coord_image (a b c d : ℤ) :
    algebraMap O K (ofTriple (a,b,c,d)) =
      (a:ℚ) • basisQ 0 + (b:ℚ) • basisQ 1 + (c:ℚ) • basisQ 2 + (d:ℚ) • basisQ 3 := by
  simp [ofTriple_def, basisQ_apply, Algebra.smul_def, show algebraMap O K root = t from rfl]

lemma ofTriple_inj : Function.Injective ofTriple := by
  rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ he
  have hm := congrArg (algebraMap O K) he
  rw [coord_image,coord_image] at hm
  have hl := (basisQ.ext_elem_iff).mp hm
  have h0 := hl 0
  have h1 := hl 1
  have h2 := hl 2
  have h3 := hl 3
  simp [Basis.repr_self] at h0 h1 h2 h3
  exact Prod.ext h0 (Prod.ext h1 (Prod.ext h2 h3))

end Field
end
end Qrt2
