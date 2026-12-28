import Conjectures.EdgePublic.HcSeparableOptimalFiltrationDescent.Orbit
import Conjectures.EdgePublic.HcSeparableOptimalFiltrationDescent.Local
import Conjectures.EdgePublic.HcSeparableOptimalFiltrationDescent.Conj
import Conjectures.EdgePublic.HcSeparableOptimalFiltrationDescent.Den
import Conjectures.EdgePublic.HcSeparableOptimalFiltrationDescent.DescCoeffs
import Conjectures.EdgePublic.HcSeparableOptimalFiltrationDescent.Contract

theorem Conjectures.EdgePublic.HcSeparableOptimalFiltrationDescent : (by
  classical
  exact (let Mat:=fun (n:ℕ) (R:Type) => Matrix (Fin n) (Fin n) R
(∀ (L K A P:Type) [Field L] [IsSepClosed L] [Field K] [Algebra L K]
 [IsAlgClosed K] [CommRing A] [Algebra L A] [CommRing P] [Algebra K P]
 [Algebra L P] [IsScalarTower L K P]
 [Algebra.Smooth K P] [Algebra.FiniteType K P]
 (n r:ℕ) (ad:(Mat n A)ˣ) (E:Fin n → L)
 (v:Matrix (Fin n) (Fin r) L) (τ:A →ₐ[L] P)
 (f:Fin r → P) (p₀:P →ₐ[K] K),
 let orb:=fun i => ∑ j,(↑ad⁻¹:Mat n A) i j*algebraMap L A (E j)
 let α:MvPolynomial (Fin n) L →ₐ[L] A:=MvPolynomial.aeval orb
 let lin:MvPolynomial (Fin n) L →ₐ[L] MvPolynomial (Fin r) L:=
   MvPolynomial.aeval (fun i:Fin n => ∑ j:Fin r,(MvPolynomial.C (v i j):MvPolynomial (Fin r) L)*MvPolynomial.X j)
 let I:=RingHom.ker α.toRingHom
 let B:=(MvPolynomial (Fin n) L) ⧸ I
 ∀ [Algebra B A] [IsScalarTower L B A],
 (∀ p:MvPolynomial (Fin n) L,algebraMap B A (Ideal.Quotient.mk I p)=α p) →
 Algebra.Smooth B A →
 (∀ i,τ (orb i)=∑ j,algebraMap L P (v i j)*f j) →
 (letI : Algebra P K:=p₀.toAlgebra
  letI : IsScalarTower K P K:=IsScalarTower.of_algebraMap_eq (fun x => (p₀.commutes x).symm)
  ∀ y:Fin r → K,∃ D:Derivation K P K,∀ j,D (f j)=y j) →
 ∀ h:MvPolynomial (Fin n) L,p₀ (τ (α h))≠0 →
 (∀ p∈I,lin p=0) ∧
 ∀ (C:Type) [CommRing C] [Algebra (MvPolynomial (Fin r) L) C]
 [IsLocalization.Away (lin h) C] [Algebra L C]
 [IsScalarTower L (MvPolynomial (Fin r) L) C],
 ∃ φ:B →ₐ[L] C,
 (∀ p:MvPolynomial (Fin n) L,φ (Ideal.Quotient.mk I p)=algebraMap _ C (lin p)) ∧
 (letI : Algebra B C:=φ.toAlgebra
  letI : IsScalarTower L B C:=IsScalarTower.of_algHom φ
  let R:=TensorProduct B A C
  Algebra.Smooth L R ∧
  (∀ u:R,(∃ ξ:R →ₐ[L] K,ξ u≠0) → ∃ x:R →ₐ[L] L,x u≠0)) ∧
 ∃ (g:A →ₐ[L] L) (x:Fin r → L),
   (∀ i,g (orb i)=∑ j,v i j*x j) ∧ MvPolynomial.eval x (lin h)≠0) ∧
(∀ (F K A P:Type) [NontriviallyNormedField F] [CompleteSpace F]
 [Field K] [Algebra F K] [IsAlgClosure F K]
 [CommRing P] [IsDomain P] [HopfAlgebra F P] [Algebra.Smooth F P]
 [CommRing A] [Algebra F A] [Algebra.FiniteType F A]
 (n:ℕ) (a:Mat n A) (res:A →ₐ[F] P) (h:P),
 h≠0 → ∃ x:P →ₐ[F] F,x h≠0 ∧
 let s:=a.map (x.comp res)
 let J:=Ideal.span (Set.range (fun ij:Fin n×Fin n =>
   ∑ k,(a ij.1 k*algebraMap F A (s k ij.2)-algebraMap F A (s ij.1 k)*a k ij.2)))
 let C:=A ⧸ J
 ∀ ε:C →ₐ[F] F,
 let R:=TensorProduct F K C
 let ev:R →ₐ[F] K:=Algebra.TensorProduct.lift (AlgHom.id F K)
   ((IsScalarTower.toAlgHom F F K).comp ε) (fun _ _ => Commute.all _ _)
 let base:C →ₐ[F] R:=Algebra.TensorProduct.includeRight
 ∀ rank:ℕ,
 (∀ e:R,e*e=e → ev e=1 →
   (∀ f:R,f*f=f → ev f=1 → e*f=e) →
   Nonempty ((R ⧸ Ideal.span {1-e}) ≃ₐ[K] AddMonoidAlgebra K (Fin rank → ℤ))) →
 ∃ d:C,d*d=d ∧ ε d=1 ∧
 (∀ f:R,f*f=f → ev f=1 → base d*f=base d) ∧
 Nonempty ((R ⧸ Ideal.span {1-base d}) ≃ₐ[K] AddMonoidAlgebra K (Fin rank → ℤ))) ∧
(∀ (L K A R N:Type) [Field L] [IsSepClosed L] [Field K] [Algebra L K]
 [IsAlgClosed K] [CommRing A] [Algebra L A] [CommRing R] [Algebra L R]
 [Algebra.FiniteType L R] [CommRing N] [Algebra L N] [Algebra.Smooth L N]
 (n t:ℕ) (a:Mat n A)
 (u w:Fin t → Mat n L),
 let J:=Ideal.span (Set.range (fun ij:Fin t×Fin n×Fin n =>
   ∑ k,(a ij.2.1 k*algebraMap L A (u ij.1 k ij.2.2)-
     algebraMap L A (w ij.1 ij.2.1 k)*a k ij.2.2)))
 ∀ (e:(A ⧸ J) ≃ₐ[L] R),
 (TensorProduct L K R ≃ₐ[K] TensorProduct L K N) →
 (∃ ξ:R →ₐ[L] K,True) →
 Algebra.Smooth L R ∧ ∃ g:A →ₐ[L] L,
   ∀ j:Fin t,(a.map g)*u j=w j*(a.map g)) ∧
(∀ (r:ℕ) (η:Fin r → ℚ),∃ (d:ℕ) (z:Fin r → ℤ),0<d ∧
 (∀ i,(d:ℚ)*η i=(z i:ℚ)) ∧
 ∀ a:Fin r → ℤ,(0<∑ i,(a i:ℚ)*η i ↔ 0<∑ i,a i*z i)) ∧
(∀ (F L:Type) [Field F] [Infinite F] [Field L] [Algebra F L]
 [FiniteDimensional F L] [IsGalois F L] (n r:ℕ)
 (G:Subgroup (Mat n F)ˣ)
 (U:Subgroup (Mat n L)ˣ)
 (b:Module.Basis (Fin n) L (Fin n → L))
 (χ:Fin n → (Fin r → ℤ) →ₗ[ℤ] ℤ)
 (σ:(L ≃ₐ[F] L) →* (Module.End ℤ (Fin r → ℤ))ˣ)
 (η:Fin r → ℤ)
 (co:(Fin r → ℤ) → Lˣ →* (Mat n L)ˣ)
 (X:Mat n F)
 (P:Mat n (Polynomial L))
 (S:Finset ℤ) (a:ℤ → Mat n L),
 let incl:=Matrix.GeneralLinearGroup.map (algebraMap F L)
 let unit:Fˣ →* Lˣ:=Units.map (algebraMap F L).toMonoidHom
 let fil:=fun (d:Fin r → ℤ) (t:ℤ) =>
   Submodule.span L {x | ∃ i,t≤χ i d ∧ x=b i}
 Function.Injective (fun d:Fin r → ℤ => fun i => χ i d) →
 (∀ d t i,(co d t:Mat n L).mulVec (b i)=
   (t:L)^(χ i d) • b i) →
 (∀ τ t,fil ((σ τ:Module.End ℤ (Fin r → ℤ)) η) t=fil η t) →
 (∀ (τ:L ≃ₐ[F] L) d t,((co d (unit t):Mat n L).map τ)=
   (co ((σ τ:Module.End ℤ (Fin r → ℤ)) d) (unit t):Mat n L)) →
 (∀ g,(incl g∈U ↔ g∈G)) → (∀ t,co η t∈U) →
 (∀ t:Lˣ,(co η t:Mat n L)=∑ j∈S,(t:L)^j • a j) →
 P.map (Polynomial.eval 0)=0 →
 (∀ t:Lˣ,(co η t:Mat n L)*X.map (algebraMap F L)*
   (↑(co η t)⁻¹:Mat n L)=P.map (Polynomial.eval (t:L))) →
 (∀ τ,(σ τ:Module.End ℤ (Fin r → ℤ)) η=η) ∧
 ∃ (μ:Fˣ →* G)
 (Q:Mat n (Polynomial F))
 (c:ℤ → Mat n F),
 (∀ j∈S,(c j).map (algebraMap F L)=a j) ∧
 (∀ t:Fˣ,incl (μ t).val=co η (unit t)) ∧
 (∀ t:Fˣ,((μ t).val:Mat n F)=∑ j∈S,(t:F)^j • c j) ∧
 Q.map (fun p => p.map (algebraMap F L))=P ∧ Q.map (Polynomial.eval 0)=0 ∧
 ∀ t:Fˣ,((μ t).val:Mat n F)*X*
   (↑((μ t).val)⁻¹:Mat n F)=Q.map (Polynomial.eval (t:F))) ∧
∀ (F L:Type) [Field F] [Infinite F] [Field L] [Algebra F L]
 [FiniteDimensional F L] [IsGalois F L] (n:ℕ)
 (G M:Subgroup (Mat n F)ˣ)
 (U V:Subgroup (Mat n L)ˣ)
 (g m:Submodule F (Mat n F)),
 let incl:=Matrix.GeneralLinearGroup.map (algebraMap F L)
 let unit:Fˣ →* Lˣ:=Units.map (algebraMap F L).toMonoidHom
 let geo:=fun (H:Subgroup (Mat n L)ˣ) (X:Mat n F) =>
   ∃ co:Lˣ →* (Mat n L)ˣ,
    (∀ t,co t∈H) ∧
    (∀ (τ:L ≃ₐ[F] L) (t:Fˣ),((co (unit t):Mat n L).map τ)=
      (co (unit t):Mat n L)) ∧
    ∃ (S:Finset ℤ) (a:ℤ → Mat n L),
    (∀ t:Lˣ,(co t:Mat n L)=∑ j∈S,(t:L)^j • a j) ∧
    ∃ P:Mat n (Polynomial L),P.map (Polynomial.eval 0)=0 ∧
    ∀ t:Lˣ,(co t:Mat n L)*X.map (algebraMap F L)*
      (↑(co t)⁻¹:Mat n L)=P.map (Polynomial.eval (t:L))
 let contract:=fun H:Subgroup (Mat n F)ˣ =>
   {X:Mat n F | ∃ co:Fˣ →* H,
    ∃ (S:Finset ℤ) (a:ℤ → Mat n F),
    (∀ t:Fˣ,((co t).val:Mat n F)=∑ j∈S,(t:F)^j • a j) ∧
    ∃ P:Mat n (Polynomial F),P.map (Polynomial.eval 0)=0 ∧
    ∀ t:Fˣ,((co t).val:Mat n F)*X*
      (↑((co t).val)⁻¹:Mat n F)=P.map (Polynomial.eval (t:F))}
 (∀ x,incl x∈U ↔ x∈G) → (∀ x,incl x∈V ↔ x∈M) → m≤g →
 (∀ X∈g,IsNilpotent X → geo U X) →
 (∀ X∈m,IsNilpotent X → geo V X) →
 (∀ X,geo U X → X∈contract G) ∧ (∀ X,geo V X → X∈contract M) ∧
 (∀ X∈g,(IsNilpotent X ↔ X∈contract G)) ∧
 (∀ X∈m,(IsNilpotent X ↔ X∈contract M)) ∧
 (m:Set (Mat n F))∩contract G=
   (m:Set (Mat n F))∩contract M)) := by
  classical
  intro Mat
  exact ⟨OptDesc.orbit, OptDesc.local_all, OptDesc.conj, OptDesc.den,
    OptDesc.desccoeffs, OptDesc.contract⟩
