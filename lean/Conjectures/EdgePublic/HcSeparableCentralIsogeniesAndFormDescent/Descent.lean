import Conjectures.EdgePublic.HcSeparableCentralIsogeniesAndFormDescent.Chart
import Conjectures.EdgePublic.HcSeparableCentralIsogeniesAndFormDescent.Spread
import Conjectures.EdgePublic.HcSeparableCentralIsogeniesAndFormDescent.FiniteChart
import Conjectures.EdgePublic.HcSeparableCentralIsogeniesAndFormDescent.HOne

open scoped TensorProduct
namespace IsoDesc

theorem descent : ∀ (F R S : Type) [Field F] [CommRing R] [CommRing S] [Algebra F R] [Algebra F S] [Algebra R S] [IsScalarTower F R S] [Algebra.Etale R S] [Module.FaithfullyFlat R S], Algebra.Smooth F S → Algebra.Smooth F R := by
  intro F R S _ _ _ _ _ _ _ _ _ hs
  have hft : Algebra.FiniteType F R := by
    let U := {s : R | Algebra.FiniteType F (Localization.Away s)}
    refine Algebra.FiniteType.of_span_eq_top_target U ?_ (fun _ h => h)
    by_contra hn
    obtain ⟨p,hp,hsub⟩ := Ideal.exists_le_maximal _ hn
    have : p.IsPrime := hp.isPrime
    obtain ⟨T,_,_,_,_, ht, hsm,q,hq,hq'⟩ := chart F R S p
    obtain ⟨C,hC,E,⟨e⟩⟩ := (spread F R T).1
    have hT : Algebra.FiniteType F (TensorProduct C R E.Ring) :=
      (inferInstance : Algebra.FiniteType F T).equiv (e.symm.restrictScalars F)
    let q' := Ideal.comap e.toRingHom q
    have : q'.IsPrime := Ideal.comap_isPrime _ _
    obtain ⟨s,hs0,hs1⟩ := finitechart F C R E.Ring q'
    apply hs0
    change e (algebraMap R _ s) ∈ q
    rw [e.commutes]
    change s ∈ q.under R
    rw [hq']
    exact hsub (Ideal.subset_span (show s ∈ U from hs1))
  have fp : Algebra.FinitePresentation F R := Algebra.FinitePresentation.of_finiteType.mp hft
  refine ⟨?_,fp⟩
  rw [Algebra.formallySmooth_iff]
  constructor
  · let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale F R S
    have : Module.Projective S (KaehlerDifferential F S) :=
      ((Algebra.formallySmooth_iff F S).mp inferInstance).1
    have : Module.Flat S (TensorProduct R S (KaehlerDifferential F R)) :=
      Module.Flat.of_linearEquiv e
    have : Module.Flat R (KaehlerDifferential F R) := Module.Flat.of_flat_tensorProduct _ _ S
    exact Module.Flat.projective_of_finitePresentation
  · apply vanish R
    intro p hp
    obtain ⟨T,_,_,_,_,ht,hsm,q,hq,hq'⟩ := chart F R S p
    let P := MvPolynomial R F
    let f : P →ₐ[F] R := MvPolynomial.aeval id
    let : Algebra P R := f.toAlgebra
    have : IsScalarTower F P R := IsScalarTower.of_algHom f
    have surj : Function.Surjective (algebraMap P R) := by
      intro r
      refine ⟨MvPolynomial.X r, ?_⟩
      change f (MvPolynomial.X r) = r
      exact MvPolynomial.aeval_X (R := F) id r
    obtain ⟨E,⟨e⟩⟩ := (spread F R T).2 P surj
    let q' := Ideal.comap e.toRingHom q
    have : Module.Flat R (TensorProduct P R E.Ring) := Algebra.Smooth.flat _ _
    refine ⟨TensorProduct P R E.Ring, inferInstance, inferInstance, this, q',
      Ideal.comap_isPrime _ _, ?_, hone F P R E.Ring surj
      (Algebra.Smooth.of_equiv (e.symm.restrictScalars F))⟩
    rw [← hq']
    ext r
    change e (algebraMap R _ r) ∈ q ↔ _
    rw [e.commutes]
    rfl

end IsoDesc
