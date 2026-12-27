import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.ClassOne
import Conjectures.Goldbach.AntoCubicCosTwoPiNineAllspaceUniversalConjecture.FieldSupply

-- SPDX-License-Identifier: Apache-2.0
/- Adapted for a quartic field of signature (2,1) from FieldSupply in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

open NumberField Finset CMGold Filter
open scoped Classical nonZeroDivisors
noncomputable section

namespace Qrt2.Supply
open Qrt2.Field

abbrev nval (v : Triple) := (normForm v).natAbs
def mass (v : Triple) : ℝ := nval v

lemma nrm_eq (v : Triple) : nrm (ofTriple v) = nval v := by rw [nrm,norm_eq]

lemma height_iff {v : Triple} {R : ℝ} :
    ‖v‖ ≤ R ↔ |(v.1:ℝ)| ≤ R ∧ |(v.2.1:ℝ)| ≤ R ∧ |(v.2.2.1:ℝ)| ≤ R ∧ |(v.2.2.2:ℝ)| ≤ R := by
  simp [Prod.norm_def,Int.norm_eq_abs]

def side (R : ℝ) : Finset ℤ := Icc (-⌊R⌋) ⌊R⌋
def box3 (R : ℝ) : Finset Triple := side R ×ˢ side R ×ˢ side R ×ˢ side R

lemma side_mem {z : ℤ} {R : ℝ} : z ∈ side R ↔ |(z:ℝ)| ≤ R := by
  rw [side,mem_Icc,abs_le,neg_le,neg_le (a:=R),← Int.cast_neg,Int.le_floor,Int.le_floor]

lemma box_mem {v : Triple} {R : ℝ} : v ∈ box3 R ↔ ‖v‖ ≤ R := by
  simp only [box3, mem_product, side_mem, height_iff]

lemma side_card {R : ℝ} (hR : 0 ≤ R) : ((side R).card:ℝ) = 2*⌊R⌋+1 := by
  have h := Int.floor_nonneg.mpr hR
  rw [side, ← Int.cast_natCast, Int.card_Icc_of_le _ _ (by omega)]
  push_cast
  ring

lemma box_card {R : ℝ} (hR : 0 ≤ R) : ((box3 R).card:ℝ) = (2*⌊R⌋+1)^4 := by
  simp only [box3,card_product,Nat.cast_mul,side_card hR]
  ring

def scalar (m : ℕ) := Ideal.span {(m:O)}
def phiScalar (m : ℕ) := Nat.card (O ⧸ scalar m)ˣ

def scalarCongruent (m : ℕ) (x a : Triple) :=
  (m:ℤ) ∣ x.1-a.1 ∧ (m:ℤ) ∣ x.2.1-a.2.1 ∧ (m:ℤ) ∣ x.2.2.1-a.2.2.1 ∧ (m:ℤ) ∣ x.2.2.2-a.2.2.2

theorem scalar_ne {m : ℕ} (hm : 0 < m) : scalar m ≠ 0 :=
  spanI_eq_zero.not.mpr (Nat.cast_ne_zero.mpr hm.ne')

lemma scalar_eq (m : ℕ) (x a : Triple) :
    Ideal.Quotient.mk (scalar m) (ofTriple x) =
      Ideal.Quotient.mk (scalar m) (ofTriple a) ↔ scalarCongruent m x a := by
  rw [Ideal.Quotient.eq,scalar,Ideal.mem_span_singleton,← map_sub]
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨⟨b,c,d,e⟩,rfl⟩ := ofTriple_onto y
    rw [← nsmul_eq_mul,← map_nsmul] at hy
    have h := ofTriple_inj hy
    refine ⟨⟨b,?_⟩,⟨c,?_⟩,⟨d,?_⟩,⟨e,?_⟩⟩
    · simpa [nsmul_eq_mul] using congrArg Prod.fst h
    · simpa [nsmul_eq_mul] using congrArg (fun z => z.2.1) h
    · simpa [nsmul_eq_mul] using congrArg (fun z => z.2.2.1) h
    · simpa [nsmul_eq_mul] using congrArg (fun z => z.2.2.2) h
  · rintro ⟨⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩,⟨e,he⟩⟩
    refine ⟨ofTriple (b,c,d,e),?_⟩
    rw [← nsmul_eq_mul,← map_nsmul]
    apply congrArg ofTriple
    ext <;> simp [hb,hc,hd,he]

lemma isUnit_scalar {m : ℕ} {a : Triple} (hc : Nat.Coprime (nval a) m) :
    IsUnit (Ideal.Quotient.mk (scalar m) (ofTriple a)) := by
  have hd : ofTriple a ∣ ((normForm a:ℤ):O) := by
    refine ⟨ofTriple (inverseNumerator a),?_⟩
    rw [mul_comm,← ofTriple_mul,inv_num]
    simp [ofTriple_def]
  have h : IsCoprime (normForm a) (m:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime]
    simpa [nval] using hc
  have h' : IsCoprime (ofTriple a) (m:O) :=
    IsCoprime.of_isCoprime_of_dvd_left (by simpa using h.intCast (R:=O)) hd
  have h'' := h'.map (Ideal.Quotient.mk (scalar m))
  rw [show Ideal.Quotient.mk (scalar m) (m:O) = 0 from
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))] at h''
  exact isCoprime_zero_right.mp h''

end Qrt2.Supply

end
end
section

/-!
Uniform boundary estimates for the coefficient box.
-/

open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Qrt2.Supply

theorem cube_card (T : ℕ) : ((box3 T).card:ℝ) = (2*(T:ℝ)+1)^4 := by
  rw [box_card (Nat.cast_nonneg T)]
  simp

theorem cube_subset {U T : ℕ} (h : U ≤ T) : box3 U ⊆ box3 T := by
  intro x hx
  exact box_mem.mpr ((box_mem.mp hx).trans (Nat.cast_le.mpr h))

end Qrt2.Supply

end
end
