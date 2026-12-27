import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.AlgebraCM

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from FieldSupply in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

open NumberField Finset CMGold Filter
open scoped Classical nonZeroDivisors
noncomputable section

namespace NineCM.Supply
open NineCM.Field

abbrev nval (v : Triple) := (normForm v).natAbs
def mass (v : Triple) : ℝ := nval v

lemma nrm_eq (v : Triple) : nrm (ofTriple v) = nval v := by rw [nrm,norm_eq]


def side := Cubic81.Supply.side
def box3 (R : ℝ) : Finset Triple :=
  Cubic81.Supply.box3 R ×ˢ Cubic81.Supply.box3 R

lemma box_mem {v : Triple} {R : ℝ} : v ∈ box3 R ↔ ‖v‖ ≤ R := by
  simp only [box3,mem_product,Cubic81.Supply.box_mem,Prod.norm_def,max_le_iff]

lemma box_card {R : ℝ} (hR : 0 ≤ R) : ((box3 R).card:ℝ) = (2*⌊R⌋+1)^6 := by
  rw [box3,card_product,Nat.cast_mul,Cubic81.Supply.box_card hR]
  ring

def modulus (m : ℕ) := Ideal.span {(m:O)}
def phiK (m : ℕ) := Nat.card (O ⧸ modulus m)ˣ


def congruent (m : ℕ) (x a : Triple) :=
  Cubic81.Supply.congruent m x.1 a.1 ∧ Cubic81.Supply.congruent m x.2 a.2

theorem modulus_ne {m : ℕ} (hm : 0 < m) : modulus m ≠ 0 :=
  spanI_eq_zero.not.mpr (Nat.cast_ne_zero.mpr hm.ne')

lemma mod_eq (m : ℕ) (x a : Triple) :
    Ideal.Quotient.mk (modulus m) (ofTriple x) =
      Ideal.Quotient.mk (modulus m) (ofTriple a) ↔ congruent m x a := by
  rw [Ideal.Quotient.eq,modulus,Ideal.mem_span_singleton,← map_sub]

  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨⟨⟨b,c,d⟩,e,f,g⟩,rfl⟩ := ofTriple_onto y
    rw [← nsmul_eq_mul,← map_nsmul] at hy
    have h := ofTriple_inj hy
    refine ⟨⟨⟨b,?_⟩,⟨c,?_⟩,⟨d,?_⟩⟩,⟨⟨e,?_⟩,⟨f,?_⟩,⟨g,?_⟩⟩⟩
    · simpa [nsmul_eq_mul] using congrArg (fun z => z.1.1) h
    · simpa [nsmul_eq_mul] using congrArg (fun z => z.1.2.1) h
    · simpa [nsmul_eq_mul] using congrArg (fun z => z.1.2.2) h
    · simpa [nsmul_eq_mul] using congrArg (fun z => z.2.1) h
    · simpa [nsmul_eq_mul] using congrArg (fun z => z.2.2.1) h
    · simpa [nsmul_eq_mul] using congrArg (fun z => z.2.2.2) h

  · rintro ⟨⟨⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩⟩,⟨⟨e,he⟩,⟨f,hf⟩,⟨g,hg⟩⟩⟩
    refine ⟨ofTriple ((b,c,d),e,f,g),?_⟩
    rw [← nsmul_eq_mul,← map_nsmul]
    apply congrArg ofTriple
    ext <;> simp [hb,hc,hd,he,hf,hg]

lemma isUnit_residue {m : ℕ} {a : Triple} (hc : Nat.Coprime (nval a) m) :
    IsUnit (Ideal.Quotient.mk (modulus m) (ofTriple a)) := by
  have hd : ofTriple a ∣ (nval a : O) := by
    apply Ideal.mem_span_singleton.mp
    simpa only [nval,normForm,Ideal.absNorm_span_singleton] using
      Ideal.absNorm_mem (Ideal.span ({ofTriple a} : Set O))
  have h : IsCoprime (nval a : ℤ) (m:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime]
    simpa only [Int.natAbs_natCast] using hc
  have h' : IsCoprime (ofTriple a) (m:O) :=
    IsCoprime.of_isCoprime_of_dvd_left (by simpa using h.intCast (R:=O)) hd
  have h'' := h'.map (Ideal.Quotient.mk (modulus m))
  rw [show Ideal.Quotient.mk (modulus m) (m:O) = 0 from
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))] at h''
  exact isCoprime_zero_right.mp h''

def countSet (m : ℕ) (a : Triple) (R : ℝ) :=
  (box3 R).filter (fun v => good v ∧ congruent m v a)

end NineCM.Supply

end
end
section

/-!
Uniform boundary estimates for the coefficient box.
-/

open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace NineCM.Supply

theorem cube_card (T : ℕ) : ((box3 T).card:ℝ) = (2*(T:ℝ)+1)^6 := by
  rw [box_card (Nat.cast_nonneg T)]
  simp

theorem cube_subset {U T : ℕ} (h : U ≤ T) : box3 U ⊆ box3 T := by
  intro x hx
  exact box_mem.mpr ((box_mem.mp hx).trans (Nat.cast_le.mpr h))

end NineCM.Supply

end
end
