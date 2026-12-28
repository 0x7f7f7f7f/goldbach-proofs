import Mathlib
import Conjectures.EdgePublic.HcHeisenbergDualityIntegralCoefficients.Part1
import Conjectures.EdgePublic.HcHeisenbergDualityIntegralCoefficients.Part2
import Conjectures.EdgePublic.HcHeisenbergDualityIntegralCoefficients.Part3

theorem Conjectures.EdgePublic.HcHeisenbergDualityIntegralCoefficients : (by
  classical
  exact ((∀ (F G:Type) [NontriviallyNormedField F] [IsUltrametricDist F] [Group G]
 (n C s c:ℕ) (q:ℝ) (π:F)
 (γ:(Fin n → F) → G)
 (mul com:(Fin n → F) → (Fin n → F) → (Fin n → F))
 (inv:(Fin n → F) → (Fin n → F))
 (br:(Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] (Fin n → F))
 (ell:(Fin n → F) →L[F] F) (ψ:F →+ Additive ℂˣ)
 (K V:Subgroup G) (χ:V →* ℂˣ),
 let ball:=fun j:ℕ => {x:Fin n → F | ‖x‖≤q^(-(j:ℝ))}
 let sc:=π^(s-c)
 1<q → π≠0 → ‖π‖=q⁻¹ → 3*c+3*C≤ s → γ 0=1 →
 Set.InjOn γ {x | ‖x‖≤1} →
 (K:Set G)=γ '' ball (s-c) → (V:Set G)=γ '' ball (s+c) →
 (∀ x y,‖x‖≤1 → ‖y‖≤1 → γ (mul x y)=γ x*γ y) →
 (∀ x,‖x‖≤1 → γ (inv x)=(γ x)⁻¹) →
 (∀ x y,‖x‖≤1 → ‖y‖≤1 →
   γ (com x y)=γ x*γ y*(γ x)⁻¹*(γ y)⁻¹) →
 (∀ x y,‖x‖≤1 → ‖y‖≤1 → ‖mul x y-x-y‖≤q^C*‖x‖*‖y‖) →
 (∀ x,‖x‖≤1 → ‖inv x+x‖≤q^C*‖x‖^2) →
 (∀ x y,‖x‖≤1 → ‖y‖≤1 →
   ‖com x y-br x y‖≤q^C*(max ‖x‖ ‖y‖)^3) →
 (∀ x,‖ell x‖≤q^C*‖x‖) →
 (∀ x y,‖ell (br x y)‖≤‖x‖*‖y‖) →
 (∀ t:F,‖t‖≤1 → ψ t=0) →
 (∀ x∈ball (s+c),∀ v:V,v.val=γ x →
   χ v=Additive.toMul (ψ (π^(-((2*s:ℕ):ℤ))*ell x))) →
 (∀ k:K,∀ v:V,k.val*v.val*k.val⁻¹∈V) ∧
 (∀ k:K,∀ v w:V,w.val=k.val*v.val*k.val⁻¹ → χ w=χ v) ∧
 (∀ a b:Fin n → F,‖a‖≤1 → ‖b‖≤1 →
   (γ (sc • (a+b)))⁻¹*γ (sc • a)*γ (sc • b)∈V) ∧
 (∀ a:Fin n → F,‖a‖≤1 → (γ (sc • a)∈V ↔ ‖a‖≤q^(-((2*c:ℕ):ℝ)))) ∧
 (∀ a b:Fin n → F,‖a‖≤1 → ‖b‖≤1 →
   γ (sc • a)*γ (sc • b)*(γ (sc • a))⁻¹*(γ (sc • b))⁻¹∈V ∧
   ∀ v:V,v.val=γ (sc • a)*γ (sc • b)*(γ (sc • a))⁻¹*(γ (sc • b))⁻¹ →
     χ v=Additive.toMul (ψ (π^(-((2*c:ℕ):ℤ))*ell (br a b)))) ∧
 ∀ (R:Type) [AddCommGroup R] [Module ℂ R] (ρ:G →* (R ≃ₗ[ℂ] R)),
 ∀ k:K,∀ u:R,(∀ v:V,ρ v.val u=(χ v:ℂ) • u) →
   ∀ v:V,ρ v.val (ρ k.val u)=(χ v:ℂ) • (ρ k.val u)) ∧
(∀ (G R:Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
 [AddCommGroup R] [Module ℂ R] [FiniteDimensional ℂ R]
 (ρ:G →* (R ≃ₗ[ℂ] R)),
 IsCompact (Set.univ:Set G) → (∀ v:R,IsOpen {g:G | ρ g v=v}) →
 (Set.range ρ).Finite ∧ ∀ g:G,∃ k:ℕ,0<k ∧ (ρ g)^k=1) ∧
(∀ (R W:Type) [CommRing R] [Fintype R] [AddCommGroup W]
 [Module ℂ W] [FiniteDimensional ℂ W] (h:ℕ)
 (ψ:R →+ Additive ℂˣ),
 let A:=Fin h → R
 let dot:=fun a b:A => ∑ i,a i*b i
 let val:=fun t:R => ((Additive.toMul (ψ t):ℂˣ):ℂ)
 ∀ (U T:A → W ≃ₗ[ℂ] W),
 let eig:=fun wgt:A → ℂ => ⨅ a:A,
   LinearMap.ker ((U a).toLinearMap-wgt a • (LinearMap.id:Module.End ℂ W))
 (∀ a:R,a≠0 → ∃ b:R,ψ (a*b)≠0) →
 (∀ a b:A,(U a)*(U b)=(U b)*(U a)) →
 (∀ a:A,∃ k:ℕ,0<k ∧ (U a)^k=1) →
 (∀ a b:A,∀ v:W,U a (T b v)=val (dot a b) • T b (U a v)) →
 (∀ χ:A →+ Additive ℂˣ,∃! b:A,∀ a:A,χ a=ψ (dot a b)) ∧
 (∃ Λ:Finset (A → ℂ),
   (∀ wgt∈Λ,eig wgt≠⊥) ∧
   ∀ v:W,∃! f:(A → ℂ) →₀ W,f.support⊆Λ ∧
     (∀ wgt∈Λ,f wgt∈eig wgt) ∧ ∑ wgt∈Λ,f wgt=v) ∧
 (∀ wgt:A → ℂ,eig wgt≠⊥ →
   Function.Injective (fun b:A => fun a:A => val (dot a b)*wgt a) ∧
   ∀ b:A,Submodule.map (T b).toLinearMap (eig wgt)=
     eig (fun a:A => val (dot a b)*wgt a)) ∧
 Fintype.card A ∣ Module.finrank ℂ W ∧
 ∀ (q c d:ℕ) (coeff:ℂ),1<q → Fintype.card R=q^(2*c) → d=2*h →
 (Module.finrank ℂ W:ℂ)=coeff*(q^(c*d):ℕ) → coeff≠0 →
 q^(c*d)∣Module.finrank ℂ W ∧
 ∃ z:ℕ,0<z ∧ coeff=(z:ℂ)))) := by
  exact ⟨Conjectures.EdgePublic.HcHeisenbergDualityIntegralCoefficients.part1,
    Conjectures.EdgePublic.HcHeisenbergDualityIntegralCoefficients.part2,
    Conjectures.EdgePublic.HcHeisenbergDualityIntegralCoefficients.part3⟩
