import Mathlib

noncomputable section
namespace OptDesc

private theorem rational_fiber (L B T : Type) [Field L] [IsSepClosed L]
    [CommRing B] [Algebra L B] [CommRing T] [Algebra L T] [Algebra B T]
    [IsScalarTower L B T] [Algebra.Etale B T] (x : B →ₐ[L] L)
    (q : Ideal T) [q.IsPrime] (hq : q.under B = RingHom.ker x) :
    Nonempty (T →ₐ[L] L) := by
  let : Algebra B L := x.toAlgebra
  have : IsScalarTower L B L := IsScalarTower.of_algHom x
  have : IsScalarTower B L (T ⧸ q) := by
    apply IsScalarTower.of_algebraMap_eq
    intro b
    change algebraMap B (T ⧸ q) b = algebraMap L (T ⧸ q) (x b)
    rw [IsScalarTower.algebraMap_apply B T (T ⧸ q),
      IsScalarTower.algebraMap_apply L T (T ⧸ q),
      Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq]
    rw [IsScalarTower.algebraMap_apply L B T, ← map_sub]
    change b - algebraMap L B (x b) ∈ q.under B
    rw [hq,RingHom.mem_ker]
    simp
  let U := TensorProduct B L T
  let φ : U →ₐ[L] T ⧸ q := Algebra.TensorProduct.lift
    (Algebra.ofId L _) (IsScalarTower.toAlgHom B T _) (fun _ _ => Commute.all _ _)
  have : Nontrivial U := φ.domain_nontrivial
  obtain ⟨p⟩ := (PrimeSpectrum.nonempty_iff_nontrivial.mpr (inferInstance : Nontrivial U))
  let e := Algebra.FormallyEtale.equivPiOfIsSepClosed L U
  let η : T →ₐ[B] U := Algebra.TensorProduct.includeRight
  exact ⟨((Pi.evalAlgHom L (fun _ : PrimeSpectrum U => L) p).comp e.toAlgHom).comp
    (η.restrictScalars L)⟩

private theorem poly_point (L T : Type) [Field L] [IsSepClosed L] (n : ℕ)
    [CommRing T] [Algebra L T] [Nontrivial T] [Algebra (MvPolynomial (Fin n) L) T]
    [IsScalarTower L (MvPolynomial (Fin n) L) T] [Algebra.IsStandardEtale (MvPolynomial (Fin n) L) T] :
    Nonempty (T →ₐ[L] L) := by
  let B := MvPolynomial (Fin n) L
  have : Infinite L := by
    by_contra! H
    let := Fintype.ofFinite L
    have : IsAlgClosed L := inferInstance
    exact not_finite L
  have : Module.Flat B T := Algebra.Smooth.flat _ _
  let g := PrimeSpectrum.comap (algebraMap B T)
  have ho : IsOpenMap g := PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation
  obtain ⟨y⟩ := PrimeSpectrum.nonempty_iff_nontrivial.mpr (inferInstance : Nontrivial T)
  obtain ⟨_,⟨_,⟨f,rfl⟩,rfl⟩,hm,hsub⟩ := PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open
    (show g y ∈ g '' Set.univ from ⟨y, Set.mem_univ _, rfl⟩) (ho _ isOpen_univ)
  have hf : f ≠ 0 := fun h => (PrimeSpectrum.mem_basicOpen f (g y)).mp hm (h ▸ (g y).asIdeal.zero_mem)
  obtain ⟨v,hv⟩ : ∃ v : Fin n → L, MvPolynomial.eval v f ≠ 0 := by
    by_contra! H
    exact hf (MvPolynomial.funext fun v => by rw [H,map_zero])
  let x : B →ₐ[L] L := MvPolynomial.aeval v
  let z : PrimeSpectrum B := ⟨RingHom.ker x,RingHom.ker_isPrime x⟩
  have hz : z ∈ PrimeSpectrum.basicOpen f := by
    rw [PrimeSpectrum.mem_basicOpen]
    change f ∉ RingHom.ker x
    rw [RingHom.mem_ker]
    exact hv
  obtain ⟨q,_,hq⟩ := hsub hz
  exact rational_fiber L B T x q.asIdeal (congrArg PrimeSpectrum.asIdeal hq)

theorem seppoint : ∀ (L A : Type) [Field L] [IsSepClosed L] [CommRing A] [Algebra L A]
 [Algebra.Smooth L A] [Nontrivial A], Nonempty (A →ₐ[L] L) := by
  intro L A _ _ _ _ _ _
  obtain ⟨m⟩ := PrimeSpectrum.nonempty_iff_nontrivial.mpr (inferInstance : Nontrivial A)
  obtain ⟨s,hs,n,_,_,_⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R:=L) (p:=m.asIdeal)
  let T := Localization.Away s
  have hpr : (m.asIdeal.map (algebraMap A T)).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint _ _ _ m.isPrime
      ((Ideal.disjoint_powers_iff_notMem s m.isPrime.isRadical).mpr hs)
  have : Nontrivial T := (PrimeSpectrum.nonempty_iff_nontrivial).mp ⟨⟨_,hpr⟩⟩
  obtain ⟨x⟩ := poly_point L T n
  exact ⟨x.comp (IsScalarTower.toAlgHom L A T)⟩

theorem points {L A K : Type} [Field L] [IsSepClosed L] [CommRing A] [Algebra L A] [Field K] [Algebra L K] [Algebra.Smooth L A] (u:A) (hx:∃ ξ:A →ₐ[L] K,ξ u≠0) : ∃ x:A →ₐ[L] L, x u ≠ 0 := by
  obtain ⟨x,hx⟩:=hx
  let T:=Localization.Away u
  let y : T →ₐ[L] K := IsLocalization.Away.liftAlgHom u (f:=x) (isUnit_iff_ne_zero.mpr hx)
  have : Nontrivial T := y.domain_nontrivial
  have : Algebra.Smooth L T := Algebra.Smooth.comp L A T
  obtain ⟨z⟩ := seppoint L T
  exact ⟨z.comp (IsScalarTower.toAlgHom L A T), ((IsLocalization.Away.algebraMap_isUnit (S:=T) u).map z).ne_zero⟩

end OptDesc
