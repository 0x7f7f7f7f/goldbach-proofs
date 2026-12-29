import Conjectures.Goldbach.MomoseSplitCartanIntegrality.HeckeOrders
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.CuspGenerators
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.HeckeCorrespondence
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.CuspAtLevel
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.HeckeOperators

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.HeckeNorms in the Goldbach archive (Apache-2.0).

section HeckeNormBasic

/-! The two Laurent expansions over the completed algebraic closure of ℚ_ℓ. -/

noncomputable section

open LaurentSeries CuspField.ClassicalJ

namespace HeckeNorm

variable (ℓ : ℕ) [Fact ℓ.Prime] {p : ℕ} [Fact p.Prime]

def first : K p →+* ℂ_[ℓ]⸨X⸩ :=
  (LaurentSeries.mapRingHom (algebraMap ℚ ℂ_[ℓ])).comp (model p).e.toRingHom

def second : K p →+* ℂ_[ℓ]⸨X⸩ :=
  (LaurentSeries.mapRingHom (algebraMap ℚ ℂ_[ℓ])).comp (model p).other.toRingHom

theorem first_apply (f : K p) : first ℓ f =
    LaurentSeries.mapRingHom (algebraMap ℚ ℂ_[ℓ]) ((model p).e f) := rfl

theorem second_apply (f : K p) : second ℓ f =
    LaurentSeries.mapRingHom (algebraMap ℚ ℂ_[ℓ]) ((model p).other f) := rfl

theorem first_order (f : K p) : (first ℓ f).order = (model p).o.ord f := by
  rw [first_apply, order_mapRingHom (algebraMap ℚ ℂ_[ℓ]).injective, (model p).at_o.order_map]

theorem second_order (f : K p) : (second ℓ f).order = (model p).o'.ord f := by
  rw [second_apply, order_mapRingHom (algebraMap ℚ ℂ_[ℓ]).injective, (model p).at_other.order_map]

theorem second_eq_first_swap (f : K p) : second ℓ f = first ℓ ((model p).w f) := rfl

end HeckeNorm

end
end HeckeNormBasic

section HeckeNormGood

/-! Transport the q+1 good branches with the common Laurent parameter X. -/

noncomputable section

open LaurentSeries CuspField.ClassicalJ

namespace HeckeNorm

variable (ℓ : ℕ) [Fact ℓ.Prime] {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

theorem ordinary_expansion (hne : p ≠ q) (f : K p) :
    substXPow q (first ℓ (PhiHecke.ClassicalJ.norm hne f)) =
      substXPow q (substXPow q (first ℓ f)) *
        ∏ b : ZMod q, rescale (ζ ℓ q b) (first ℓ f) := by
  have h := transfer ℓ q Finset.univ (substXPow q (substXPow q ((model p).e f)))
    ((model p).e f) (substXPow q ((model p).e (PhiHecke.ClassicalJ.norm hne f))) (by
      simp only [mapRingHom_substXPow]
      exact PhiHecke.norm_expansion (PhiHecke.ClassicalJ.good hne) f)
  simp only [mapRingHom_substXPow] at h
  exact h

end HeckeNorm

end
end HeckeNormGood

section HeckeNormBad

/-! Delete precisely the branch of label zero at the first cusp. -/

noncomputable section

open LaurentSeries CuspField.ClassicalJ

namespace HeckeNorm

private theorem rotation_zero (n : ℕ) [NeZero n] (F : ℂ⸨X⸩) :
    rescale (PhiPrime.ζ n 0) F = F := by
  have h : PhiPrime.ζ n 0 = 1 := by
    apply Units.ext
    simp only [PhiPrime.coe_ζ, AddChar.map_zero_eq_one, Units.val_one]
  ext i
  change ↑(PhiPrime.ζ n 0 ^ i) * F.coeff i = F.coeff i
  rw [h, one_zpow, Units.val_one, one_mul]

variable {p : ℕ} [Fact p.Prime]

private theorem bad_complex (f : K p) :
    CuspBad.complexify ((model p).e (CuspBad.norm (model p) f)) =
      substXPow p (CuspBad.complexify ((model p).e f)) *
        ∏ b ∈ Finset.univ.erase (0 : ZMod p),
          rescale (PhiPrime.ζ p b) (CuspBad.complexify ((model p).other f)) := by
  by_cases hf : f = 0
  · simp only [hf, map_zero, zero_mul]
  let g := CuspBad.complexify ((model p).other f)
  have hg : g ≠ 0 := (map_ne_zero CuspBad.complexify).mpr
    ((map_ne_zero (model p).other).mpr hf)
  have hs (z : K p) :
      CuspBad.complexify (PrincipalPart.dilate p ((model p).e z)) = CuspBad.source (model p) z :=
    mapRingHom_substXPow p (algebraMap ℚ ℂ) ((model p).e z)
  rw [CuspBad.norm_eq, map_div₀, hs, (CuspBad.base_expansions (model p) (relation p) f).2]
  change CuspBad.source (model p) f * (∏ b : ZMod p, rescale (PhiPrime.ζ p b) g) / g =
    CuspBad.source (model p) f * ∏ b ∈ Finset.univ.erase (0 : ZMod p),
      rescale (PhiPrime.ζ p b) g
  rw [← Finset.prod_erase_mul _ (fun b : ZMod p => rescale (PhiPrime.ζ p b) g)
    (Finset.mem_univ 0), rotation_zero, ← mul_assoc, mul_div_cancel_right₀ _ hg]

theorem deleted_expansion (ℓ : ℕ) [Fact ℓ.Prime] (f : K p) :
    first ℓ (CuspBad.norm (model p) f) =
      substXPow p (first ℓ f) *
        ∏ b ∈ Finset.univ.erase (0 : ZMod p), rescale (ζ ℓ p b) (second ℓ f) := by
  have h := transfer ℓ p (Finset.univ.erase (0 : ZMod p))
    (substXPow p ((model p).e f)) ((model p).other f) ((model p).e (CuspBad.norm (model p) f))
    (by rw [mapRingHom_substXPow]; exact bad_complex f)
  rw [mapRingHom_substXPow] at h
  exact h

end HeckeNorm

end
end HeckeNormBad

section HeckeNorm

/-!
Prime norms on ℚ(J,J'). At the level use the reverse deleted norm. A
function of order zero at the other cusp keeps this property under all
prime norms. No condition on the residue characteristic is imposed.
-/

noncomputable section

open LaurentSeries CuspField.ClassicalJ

namespace HeckeNorm

local instance (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩

variable {p : ℕ} [Fact p.Prime]

def norm (q : Nat.Primes) : K p →*₀ K p :=
  if he : p = q.val then CuspBad.norm (model p) else PhiHecke.ClassicalJ.norm he

theorem norm_bad (q : Nat.Primes) (he : q.val = p) :
    norm (p := p) q = CuspBad.norm (model p) := by
  rw [norm, dite_eq_left he.symm]

theorem norm_good (q : Nat.Primes) (hne : q.val ≠ p) :
    norm (p := p) q = PhiHecke.ClassicalJ.norm (Ne.symm hne) := by
  rw [norm, dite_eq_right (Ne.symm hne)]

theorem norm_ne_zero (q : Nat.Primes) {f : K p} (hf : f ≠ 0) : norm q f ≠ 0 :=
  (map_ne_zero (norm (p := p) q)).mpr hf

theorem preserve_affine (q : Nat.Primes) {f : K p} (hf : f ∈ (model p).o.affineRing) :
    norm q f ∈ (model p).o.affineRing := by
  by_cases he : q.val = p
  · rw [norm_bad q he]
    exact (CuspBad.affine (model p) (relation p) hf).2
  · rw [norm_good q he]
    exact (PhiHecke.ClassicalJ.preserve_affine (Ne.symm he) hf).2

/-- The factor at the distinguished cusp includes the large branch. -/
def degree (p : ℕ) (q : Nat.Primes) : ℕ := if q.val = p then p else q.val + 1

theorem norm_ord_of_unit (q : Nat.Primes) {f : K p} (hu : (model p).o'.ord f = 0) :
    (model p).o.ord (norm q f) = (degree p q : ℤ) * (model p).o.ord f := by
  by_cases he : q.val = p
  · rw [norm_bad q he, degree, ite_eq_left he]
    exact CuspBad.norm_ord_of_unit (model p) (relation p) hu
  · rw [norm_good q he, degree, ite_eq_right he, Nat.cast_add, Nat.cast_one]
    exact (PhiHecke.ClassicalJ.order (Ne.symm he) f).1

theorem other_norm_ord_of_unit (q : Nat.Primes) {f : K p} (hu : (model p).o'.ord f = 0) :
    (model p).o'.ord (norm q f) = 0 := by
  by_cases he : q.val = p
  · rw [norm_bad q he, CuspBad.other_norm_ord (model p) (relation p), hu]
  · rw [norm_good q he, (PhiHecke.ClassicalJ.order (Ne.symm he) f).2, hu, mul_zero]

variable (ℓ : ℕ) [Fact ℓ.Prime]

theorem good_expansion (q : Nat.Primes) (hne : q.val ≠ p) (f : K p) :
    substXPow q.val (first ℓ (norm q f)) =
      substXPow q.val (substXPow q.val (first ℓ f)) *
        ∏ b : ZMod q.val, rescale (ζ ℓ q.val b) (first ℓ f) := by
  rw [norm_good q hne]
  exact ordinary_expansion ℓ (Ne.symm hne) f

theorem bad_expansion (q : Nat.Primes) (he : q.val = p) (f : K p) :
    first ℓ (norm q f) =
      substXPow p (first ℓ f) *
        ∏ b ∈ Finset.univ.erase (0 : ZMod p), rescale (ζ ℓ p b) (second ℓ f) := by
  rw [norm_bad q he]
  exact deleted_expansion ℓ f

end HeckeNorm

end
end HeckeNorm

section CuspOperatorsClassical

/-! The two trace constructions give all prime operators on ℚ(J,J'). -/

noncomputable section

open CuspField.ClassicalJ

namespace CuspOperators.ClassicalJ

variable (p : ℕ) [Fact p.Prime]

/-- Use the reverse deleted trace exactly at the level prime. -/
def S (q : Nat.Primes) : K p →ₗ[ℚ] K p :=
  letI : Fact q.val.Prime := ⟨q.property⟩
  if he : p = q.val then CuspBad.trace (model p) else PhiHecke.ClassicalJ.trace he

theorem affine_formula (q : Nat.Primes) (z : K p) (hz : z ∈ (model p).o.affineRing) :
    S p q z ∈ (model p).o.affineRing ∧
      Formula p q.val ((model p).e z) ((model p).e (S p q z)) := by
  letI : Fact q.val.Prime := ⟨q.property⟩
  by_cases he : p = q.val
  · simp only [S, dif_pos he]
    refine ⟨(CuspBad.affine (model p) (relation p) hz).1, ?_⟩
    rw [← he, formula_level]
    exact CuspBad.trace_principal_part (model p) (relation p) hz
  · simp only [S, dif_neg he]
    refine ⟨(PhiHecke.ClassicalJ.preserve_affine he hz).1, (formula_good (Ne.symm he)).mpr ?_⟩
    exact PhiHecke.trace_pp (PhiHecke.ClassicalJ.good he) z

theorem stable : Stable p (model p).tests :=
  stable_of_affine (model p) (S p) (affine_formula p)

end CuspOperators.ClassicalJ

end
end CuspOperatorsClassical
