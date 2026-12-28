import Conjectures.EdgePublic.HcPrimaryCharactersModPIndependence.Free
import Conjectures.EdgePublic.HcPrimaryCharactersModPIndependence.Hopf
import Conjectures.EdgePublic.HcPrimaryCharactersModPIndependence.Factor
import Conjectures.EdgePublic.HcPrimaryCharactersModPIndependence.Flat
import Conjectures.EdgePublic.HcPrimaryCharactersModPIndependence.Indep

theorem Conjectures.EdgePublic.HcPrimaryCharactersModPIndependence : (by
  classical
  exact ((∀ (l n r:ℕ) (s:(Fin l → ℤ) →ₗ[ℤ] (Fin n → ℤ))
 (t:(Fin l → ℤ) →ₗ[ℤ] (Fin r → ℤ)) (α:Fin n → Fin l → ℤ),
 let A:=Submodule.span ℤ (Set.range α)
 let u:=s.prod t
 let H:=LinearMap.range u
 let res:=-(H.mkQ.comp (LinearMap.inr ℤ (Fin n → ℤ) (Fin r → ℤ)))
 Function.Surjective s → Function.Surjective t →
 (∀ x,t x=0 ↔ ∃ N:ℕ,0<N ∧ (N:ℤ) • x∈A) →
 Matrix.det (fun i j:Fin n => s (α j) i)≠0 →
 Function.Injective u ∧ Finite (((Fin n → ℤ)×(Fin r → ℤ))⧸H) ∧
 Function.Surjective res ∧ ∀ (k:ℕ)
 (σ:Fin k → ((Fin n → ℤ)×(Fin r → ℤ))⧸H),
 ∃ χ:Fin k → Fin r → ℤ,∀ i,res (χ i)=σ i) ∧
(∀ (F:Type) [Field F] (p v:ℕ) [Fact p.Prime] [CharP F p], 0<v →
 let n:=p^v
 let I:=Ideal.span ({Polynomial.X^n-1}:Set (Polynomial F))
 let R:=(Polynomial F)⧸I
 let z:R:=Ideal.Quotient.mk I Polynomial.X
 Module.Finite F R ∧ z^n=1 ∧ z≠1 ∧ (z-1)^n=0 ∧
 IsPreconnected (Set.univ:Set (PrimeSpectrum R)) ∧
 (∀ (K:Type) [Field K] [Algebra F K] (x:R →ₐ[F] K),x z=1) ∧
 ∃ ε:R →ₐ[F] F, ε z=1 ∧
 ∀ (B:Type) [CommRing B] [HopfAlgebra F B] [Algebra.FiniteType F B]
 [Algebra.Smooth F B] (φ:B →ₐ[F] R),
 (∀ b,ε (φ b)=Bialgebra.counitAlgHom F B b) →
 ∀ e:B,e*e=e → Bialgebra.counitAlgHom F B e=1 →
 φ e=1 ∧ ∃ h:(B⧸Ideal.span ({1-e}:Set B)) →ₐ[F] R,
 ∀ b,h (Ideal.Quotient.mk _ b)=φ b) ∧
(∀ (F:Type) [Field F] (R:Type) [CommRing R] [Algebra F R]
 (S T D G:Type) [Group S] [CommGroup T] [CommGroup D] [Group G]
 (i:D →* S) (j:D →* T) (q:S×T →* G) (a:ℕ)
 (ρ:S →* (Matrix (Fin a) (Fin a) R)ˣ) (χ:T →* Rˣ),
 Function.Injective i → Function.Injective j →
 (∀ d, i d∈Subgroup.center S) → Function.Surjective q →
 (∀ x:S×T,q x=1 ↔ ∃ d:D,x=(i d,(j d)⁻¹)) →
 (∀ d,(ρ (i d):Matrix (Fin a) (Fin a) R)=(χ (j d):R) • 1) →
 ∃! f:G →* (Matrix (Fin a) (Fin a) R)ˣ,
 ∀ s t,(f (q (s,t)):Matrix (Fin a) (Fin a) R)=(χ t:R) • (ρ s:Matrix (Fin a) (Fin a) R)) ∧
(∀ (A B:Type) [CommRing A] [CommRing B] [Algebra A B]
 [Module.FaithfullyFlat A B] (a:ℕ)
 (S T D:Type) [Group S] [CommGroup T] [CommGroup D]
 (i:D →* S) (j:D →* T)
 (ρ:S →* (Matrix (Fin a) (Fin a) (TensorProduct A B B))ˣ)
 (χ:T →* (TensorProduct A B B)ˣ)
 (Y:(Matrix (Fin a) (Fin a) B)ˣ) (s₀ s₁:S) (t₀ t₁:T) (d:D),
 (∀ d,(ρ (i d):Matrix (Fin a) (Fin a) (TensorProduct A B B))=(χ (j d):TensorProduct A B B) • 1) →
 s₁=s₀*i d → t₁=t₀*(j d)⁻¹ →
 (Y:Matrix (Fin a) (Fin a) B).map (algebraMap B (TensorProduct A B B))=
   (χ t₀:TensorProduct A B B) • (ρ s₀:Matrix (Fin a) (Fin a) (TensorProduct A B B)) →
 (Y:Matrix (Fin a) (Fin a) B).map
   (Algebra.TensorProduct.includeRight : B →ₐ[A] TensorProduct A B B).toRingHom=
   (χ t₁:TensorProduct A B B) • (ρ s₁:Matrix (Fin a) (Fin a) (TensorProduct A B B)) →
 ∃! Z:(Matrix (Fin a) (Fin a) A)ˣ,
 (Z:Matrix (Fin a) (Fin a) A).map (algebraMap A B)=(Y:Matrix (Fin a) (Fin a) B)) ∧
(∀ (r s p:ℕ) [Fact p.Prime]
 (Λ:Submodule ℤ (Fin r → ℤ)) (χ:Fin s → Fin r → ℤ)
 (a v m:Fin s → ℕ) (res:(i:Fin s) → (Fin r → ℤ) →+ ZMod (p^(v i))),
 (∀ i,0<v i ∧ a i=p^(v i)*m i ∧ ¬p∣m i) →
 (∀ i,a i • χ i∈Λ) →
 (∀ i j,res i (χ j)=if i=j then 1 else 0) →
 (∀ i x,x∈Λ → res i x=0) →
 (∀ (b:Fin s → ℤ),
   (∃ x∈Λ,∑ i,b i • (a i • χ i)=(p:ℤ) • x) →
   (∑ i,b i • ((a i/p) • χ i)∈Λ) ∧ ∀ i,(p:ℤ)∣b i) ∧
 ∀ (c:Fin s → ZMod p) (b:Fin s → ℤ),
 (∀ i,(b i:ZMod p)=c i) →
 (∃ x∈Λ,∑ i,b i • (a i • χ i)=(p:ℤ) • x) → c=0))) := by
  classical
  exact ⟨Pim.lattice, Pim.localPoly, Pim.factor, Pim.descent, Pim.indep⟩
