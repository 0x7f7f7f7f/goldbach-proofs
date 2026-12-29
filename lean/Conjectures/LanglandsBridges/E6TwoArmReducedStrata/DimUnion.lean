import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Common

noncomputable section
open scoped Classical
namespace ETS

theorem dim_mono {k I : Type} [Field k] {S T : Set (I → k)} (h : S ⊆ T) :
    dim S ≤ dim T :=
  ringKrullDim_le_of_surjective _
    (Ideal.Quotient.factor_surjective (MvPolynomial.vanishingIdeal_anti_mono h))

theorem dim_cover {k I H : Type} [Field k] {S : Set (I → k)}
    (u : Finset H) (T : H → Set (I → k)) (cov : ∀ x ∈ S, ∃ i ∈ u, x ∈ T i)
    (n : ℕ) (h : ∀ i ∈ u, dim (T i) ≤ ↑n) : dim S ≤ ↑n := by
  let J := fun i => MvPolynomial.vanishingIdeal k (T i)
  have hJ : u.inf J ≤ MvPolynomial.vanishingIdeal k S := by
    intro p hp
    refine MvPolynomial.mem_vanishingIdeal_iff.mpr fun x hx => ?_
    obtain ⟨i, hi, hxi⟩ := cov x hx
    have hpi : p ∈ J i := Finset.inf_le (f := J) hi hp
    exact MvPolynomial.mem_vanishingIdeal_iff.mp hpi x hxi
  rw [dim, ringKrullDim_quotient, Order.krullDim]
  apply iSup_le
  intro p
  -- The smallest prime contains the vanishing ideal of a member of the cover.
  have hp : u.inf J ≤ p.head.1.asIdeal := hJ.trans p.head.2
  obtain ⟨i, hi, hpi⟩ := p.head.1.isPrime.inf_le'.mp hp
  -- The same member contains the entire chain in its prime spectrum.
  let q : LTSeries (PrimeSpectrum.zeroLocus (R := MvPolynomial I k) (J i)) :=
    ⟨p.length, fun j => ⟨(p j).1, hpi.trans (p.head_le j)⟩, fun j => p.step j⟩
  refine le_trans ?_ (h i hi)
  rw [dim, ringKrullDim_quotient]
  exact Order.le_krullDim_iff.mpr ⟨q, rfl⟩

end ETS
