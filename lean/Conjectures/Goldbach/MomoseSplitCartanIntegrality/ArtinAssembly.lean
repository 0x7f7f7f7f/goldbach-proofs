import Conjectures.Goldbach.MomoseSplitCartanIntegrality.TestProducts
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.VerticalIsogenies
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.DiskLocations
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.LocalCounts

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.ArtinAssembly in the Goldbach archive (Apache-2.0).

section ArtinAssembly

/-!
Assembly of the product over all embeddings of a closed point.
The only input separated here is the purely number-theoretic Artin law.
-/

open MazurLine MazurTate ArtinProduct IntermediateField
open IsDedekindDomain
open scoped Classical NumberField
noncomputable section
namespace MazurQuotient

def AbsoluteLaw (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ {B : Type} [Field B] [NumberField B] [Algebra B L] (r : ℕ),
    2 < p → ∀ θ : (L ≃ₐ[B] L) →* (ZMod (p^(r+1)))ˣ,
    IsOpen (θ.ker : Set (L ≃ₐ[B] L)) → θ ^ (p^r) = 1 →
    ∀ a : Bˣ,
      (∀ i : L →ₐ[ℚ] ℂ_[p], ‖i (algebraMap B L (a : B)) - 1‖ < 1) →
      (∀ v : HeightOneSpectrum (𝓞 B), (residuePrime v).1 ≠ p → AbsoluteAwayAt θ a v) →
      (∀ i : L →ₐ[ℚ] ℂ_[p], ∀ σ : L ≃ₐ[B] L, (∀ x, ‖i (σ x)‖ = ‖i x‖) →
        ∀ ζ : L, IsPrimitiveRoot ζ (p^(r+1)) →
        (σ^(p-1)) ζ = ζ ^ (θ σ).val.val) →
      ‖algebraMap ℚ ℂ_[p] (Algebra.norm ℚ (a : B)) - 1‖ ≤ ‖(p : ℂ_[p])‖^(r+1)

variable {p : ℕ} [hp : Fact p.Prime] {H : Test p} {k r n : ℕ}
    {F : Type} [Field F] [NumberField F] [Algebra F L]

theorem PowerDisk.at_test (d : PowerDisk F p n) (hc : PowerSeries.constantCoeff H.series = 1)
    (ι : L →ₐ[ℚ] ℂ_[p]) : ‖ι (algebraMap F L (H.fn d.left)) - 1‖ < 1 := by
  obtain ⟨s,_,hs,_,_⟩ := d.params ι
  rw [H.map]
  change ‖ι.toRingHom (H.fn (algebraMap F L d.left)) - 1‖ < 1
  rw [H.map]
  rw [show ι.toRingHom (algebraMap F L d.left) = s.tateJ from hs.symm]
  exact Test.eval_principal hc s

theorem PowerDisk.test_unit (d : PowerDisk F p n) (hc : PowerSeries.constantCoeff H.series = 1) :
    ∃ a : Fˣ, (a : F) = H.fn d.left := by
  let i : L →ₐ[ℚ] ℂ_[p] := IsAlgClosed.lift
  have hz : H.fn d.left ≠ 0 := by
    intro h
    have he := d.at_test hc i
    rw [h,map_zero,map_zero,zero_sub,norm_neg,norm_one] at he
    exact lt_irrefl _ he
  exact ⟨Units.mk0 _ hz,rfl⟩

theorem PowerDisk.bound (d : PowerDisk F p (r+k+1)) (hl : 11 ≤ p)
    (law : AbsoluteLaw p) (h : CMTestLevel H k) :
    ‖algebraMap ℚ ℂ_[p] (Algebra.norm ℚ (H.fn d.left)) - 1‖ ≤ ‖(p : ℂ_[p])‖^r := by
  obtain ⟨a,ha⟩ := d.test_unit h.constant
  obtain ⟨R,hR⟩ := d.dual_exists
  obtain ⟨T,ht⟩ := hR.basis
  obtain ⟨χ⟩ := characters_exist (pow_pos hp.out.pos _) ht hR.stable
  have ho := precisionChar_open p r k χ.ratio (χ.open_kernel ht)
  rw [←ha]
  refine (law r d.large (precisionChar p r k χ.ratio) ho
    (precisionChar_pow p r k χ.ratio) a ?_ ?_ ?_).trans ?_
  · intro i
    rw [ha]
    exact d.at_test h.constant i
  · exact away_of_support ht χ hl h a ha
  · intro i σ hn
    exact precisionChar_root p r k χ.ratio σ (fun ξ hξ => hR.on_disk χ i σ hn ξ hξ (p-1))
  · exact pow_le_pow_of_le_one (norm_nonneg _) (YapNorm.norm_prime_lt_one p).le (Nat.le_succ r)

theorem DiskFamily.cm_prod_one (d : DiskFamily F p) (hl : 11 ≤ p)
    (law : AbsoluteLaw p) (h : CMTest H) :
    (∏ σ : F →ₐ[ℚ] ℂ_[p], YapNorm.value (YapNorm.coleman H.series) ((d.s σ).q : ℂ_[p])) = 1 := by
  obtain ⟨k,hk⟩ := h.level hl
  apply d.prod_one H
  intro P hP
  refine ⟨k,fun r D b hD => ?_⟩
  have hInt : IsIntegral F b := (Algebra.IsIntegral.isIntegral (R := ℚ) b).tower_top
  have : FiniteDimensional F F⟮b⟯ := adjoin.finiteDimensional hInt
  have : NumberField F⟮b⟯ := NumberField.of_module_finite F F⟮b⟯
  exact (hP.powerDisk hD).bound (r := r) hl law hk

end MazurQuotient

end
end ArtinAssembly

section DiskArtin

/-!
Reciprocity applies to each complete fibre in the disk, with integer
multiplicity. An embedding into the fixed algebraic closure is chosen
separately for each closed point.
-/

open Curve ColemanLog CuspField DiskPoint MazurQuotient MazurLine
open scoped Classical
noncomputable section
namespace CuspZeros

variable {K : Type} [Field K] [Algebra ℚ K] {p : ℕ} [Fact p.Prime]
    (D : Model p K) (r : Relation p D.x D.y)
    (hJ : D.e D.x = PhiPrime.JOver ℚ) (hl : 11 ≤ p)
    (law : AbsoluteLaw p) {H : Test p} (ht : CMTest H)

def primitiveOf (H : Test p) : ℂ_[p] → ℂ_[p] :=
  logPrimitive (YapNorm.coleman H.series)

def sitesEquiv (P : Closed D) (h : ((fibres D r p).atPoint P.pt).card = P.pt.deg) :
    (P.F →ₐ[ℚ] ℂ_[p]) ≃ ((fibres D r p).atPoint P.pt) :=
  (indexEquiv D r P h).trans (Equiv.subtypeEquivRight fun z => (mem_fibres D r).symm)

include hJ hl law ht

theorem trace_zero (P : Closed D) (h : ((fibres D r p).atPoint P.pt).card = P.pt.deg) :
    moment (primitiveOf H) (∑ z ∈ (fibres D r p).atPoint P.pt, Finsupp.single z 1) = 0 := by
  letI : NumberField P.F := P.numberField r
  let i : P.F →ₐ[ℚ] L := IsAlgClosed.lift
  letI : Algebra P.F L := i.toRingHom.toAlgebra
  let hp : 2 < p := by omega
  let d := P.family r hp (all_on_disk D r P hJ h)
  let e := (P.embeddingsEquiv p).trans (sitesEquiv D r P h)
  rw [sum_over_fibre e]
  have hz := d.sum_zero_of_prod_one _ (YapNorm.constant_coleman ht.constant)
    (d.cm_prod_one hl law ht)
  refine Eq.trans (Finset.sum_congr rfl fun σ _ => ?_) hz
  exact congrArg (primitiveOf H) (index_coe D r P hJ h (P.embeddingsEquiv p σ))

theorem fibre_zero {Q : Place ℚ K} {ρ : ℝ}
    (h : ((fibres D r p).atPoint Q).card = Q.deg)
    (he : (fibres D r p).restrict ρ Q = (fibres D r p).atPoint Q) :
    moment (primitiveOf H) ((fibres D r p).fibreCycle ρ Q) = 0 := by
  rw [Fibres.fibreCycle,he]
  by_cases hQ : Q = D.o
  · rw [hQ,Fibres.atOrigin,Finset.sum_singleton,moment_single,one_smul]
    exact logPrimitive_zero _
  haveI := D.functionField r
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < ((fibres D r p).atPoint Q).card by rw [h]; exact Q.deg_pos)
  have hx := ((mem_fibres D r).mp hz).resolve_left (fun e => hQ e.1)
  exact trace_zero D r hJ hl law ht ⟨Q,hx.2.1⟩ h

theorem complete_zero {E : Curve.Divisor ℚ K} {ρ : ℝ} (hE : 0 ≤ E)
    (h : (fibres D r p).count ρ E = E.deg) :
    moment (primitiveOf H) ((fibres D r p).localize ρ E) = 0 := by
  refine moment_localize _ fun Q hQ => ?_
  obtain ⟨hc,he⟩ := full_of_nonzero hE h hQ
  exact fibre_zero D r hJ hl law ht hc he

end CuspZeros

end
end DiskArtin
