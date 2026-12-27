import Conjectures.TwinPrimes.OddtwinCuspInfinityShell.Normalize

-- SPDX-License-Identifier: Apache-2.0

open Polynomial Finset CuspWindow DSWBlock DSWBlock.Plane
open scoped Classical InnerProductSpace
noncomputable section

namespace Shell

variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
variable (π : K[X] →+* R)

variable {I : Type} [Fintype I]

def flipMat (c : K) : Mat K := !![0,-c;1,0]

lemma flip_det (c : K) : (flipMat c).det = c := by
  simp [flipMat, Matrix.det_fin_two]

lemma word_rational (k : ℕ) (v : Fin k → K) :
    rational (word k v) = !![1,rat (CGU.PP k 1 v);0,rat X ^ k] := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact map_one rat
  · rfl
  · exact map_zero rat
  · exact map_pow rat X k

lemma flip_const (c : K) :
    constantMat (flipMat c) = !![0,-rat (C c);1,0] := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact map_zero RatFunc.C
  · exact (map_neg RatFunc.C c).trans (congrArg Neg.neg (RatFunc.algebraMap_C c).symm)
  · exact map_one RatFunc.C
  · exact map_zero RatFunc.C

lemma WW_eq (k : ℕ) (v : Fin k → K) (c : K) :
    CGU.WW k c v = ((CGU.tt (F:=K)) ^ k) • (rational (word k v) * constantMat (flipMat c)) := by
  have he : CGU.xx k v = rat (CGU.PP k 1 v) * CGU.tt^k := by
    simpa only [map_one,one_mul] using CGU.ed_y_eq k 1 v
  have ht : rat (X:K[X]) ^ k * CGU.tt ^ k = 1 := CGU.ed_ut k
  rw [CGU.WW,he,word_rational,flip_const]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two]
  · exact (Algebra.smul_def _ _).symm
  · rw [mul_comm]
  · rw [mul_comm]
    simpa [rat] using ht.symm

def digitEquiv (k : ℕ) (a : K) (ha : a ≠ 0) : (Fin k → K) ≃ (Fin k → K) :=
  Equiv.piCongrRight fun _ => Equiv.mulLeft₀ a ha

lemma stretch_word (k : ℕ) (v : Fin k → K) (a : K) (ha : a ≠ 0) :
    constantMat (stretch a) * rational (word k v) =
      rational (word k (digitEquiv k a ha v)) * constantMat (stretch a) := by
  have hp : CGU.PP k 1 (digitEquiv k a ha v) = C a * CGU.PP k 1 v := by
    rw [CGU.PP,CGU.PP,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [one_mul,one_mul,← mul_assoc,← map_mul]
    rfl
  rw [stretch,← rational_constant,← rational_mul,← rational_mul]
  apply congrArg rational
  apply Arr.ext <;> simp [word,Arr.dil,Arr.map,hp]

lemma gram_WW (Q : K[X]) (A : I → Mat (RatFunc K)) (z : I → ℂ) (k : ℕ) (c : K) (hc : c ≠ 0) :
    gram Q (fun p : I × (Fin k → K) => A p.1 * CGU.WW k c p.2) (fun p => z p.1) =
    gram Q (fun p : I × (Fin k → K) => A p.1 * rational (word k p.2)) (fun p => z p.1) := by
  have ht : (CGU.tt (F:=K))^k ≠ 0 := pow_ne_zero _ CGU.ef_tt_ne
  have h := gram_smul Q (fun p : I × (Fin k → K) =>
    A p.1 * rational (word k p.2) * constantMat (flipMat c)) (fun p => z p.1) _ ht
  rw [gram_const Q (fun p : I × (Fin k → K) => A p.1 * rational (word k p.2))
    _ (flipMat c) (by rwa [flip_det])] at h
  simp only [WW_eq,Matrix.mul_smul,← mul_assoc]
  exact h

lemma gram_words (Q : K[X]) (A : I → Mat (RatFunc K)) (z : I → ℂ) (k : ℕ)
    {μ : RatFunc K} {a : K} {B : I → Arr K[X]} (hμ : μ ≠ 0) (ha : a ≠ 0)
    (hB : ∀ i, rational (B i) = (μ • A i) * constantMat (stretch a)) :
    gram Q (fun p : I × (Fin k → K) => rational (B p.1 * word k p.2)) (fun p => z p.1) =
    gram Q (fun p : I × (Fin k → K) => A p.1 * rational (word k p.2)) (fun p => z p.1) := by
  let e := Equiv.prodCongr (Equiv.refl I) (digitEquiv k a ha)
  let T := fun p : I × (Fin k → K) => A p.1 * rational (word k p.2)
  have he (p : I × (Fin k → K)) :
      rational (B p.1 * word k p.2) = (μ • T (e p)) * constantMat (stretch a) := by
    rw [rational_mul,hB,mul_assoc,stretch_word k _ a ha,← mul_assoc,Matrix.smul_mul]
    rfl
  simp only [he]
  rw [gram_const Q (fun p => μ • T (e p)) _ (stretch a) (by rwa [stretch_det]),
    gram_smul _ _ _ _ hμ]
  exact gram_equiv Q T (fun p => z p.1) e

end Shell
