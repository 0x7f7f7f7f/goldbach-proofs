import Conjectures.EdgePublic.HcWeylProjectionSmoothCentre.Projection
import Conjectures.EdgePublic.HcWeylProjectionSmoothCentre.Cartan
import Conjectures.EdgePublic.HcWeylProjectionSmoothCentre.Geometry
import Conjectures.EdgePublic.HcWeylProjectionSmoothCentre.Smooth
import Conjectures.EdgePublic.HcWeylProjectionSmoothCentre.Etale
import Conjectures.EdgePublic.HcWeylProjectionSmoothCentre.Lie

theorem Conjectures.EdgePublic.HcWeylProjectionSmoothCentre : (by
  classical
  exact ((∀ (R E W:Type) [CommRing R] [IsDomain R] [AddCommGroup E] [Module R E]
  [Module.IsTorsionFree R E] [Group W] [Fintype W]
  (r:ℕ) (a:Fin r → E →ₗ[R] R) (v:Fin r → E)
  (ρ:W →* (E ≃ₗ[R] E)) (s:Fin r → W) (u:R),
  u*(Fintype.card W:R)=1 → (r≠0 → IsUnit (2:R)) →
  Subgroup.closure (Set.range s)=⊤ →
  (∀ i,a i (v i)=2) → (∀ i x,ρ (s i) x=x-a i x • v i) →
  let P:E →ₗ[R] E:=u • ∑ w:W,(ρ w).toLinearMap
  let L:=Submodule.span R (Set.range v)
  P.comp P=P ∧
  (∀ x,x∈LinearMap.range P ↔ ∀ w,ρ w x=x) ∧
  (∀ x,x∈LinearMap.range P ↔ ∀ i,a i x=0) ∧
  LinearMap.ker P=Submodule.span R {z | ∃ i x,z=x-ρ (s i) x} ∧
  LinearMap.ker P=L ∧ IsCompl (LinearMap.range P) L ∧
  ∀ (b:R) (x:E),b≠0 → b • x∈L → x∈L) ∧
 (∀ (F W:Type) [Field F] [Group W] [Fintype W]
  (t r:ℕ) (a v:Fin r → Fin t → ℤ)
  (ρ:W →* ((Fin t → ℤ) ≃ₗ[ℤ] (Fin t → ℤ))) (s:Fin r → W),
  (Fintype.card W:F)≠0 → (r≠0 → (2:F)≠0) →
  Subgroup.closure (Set.range s)=⊤ →
  let C:Matrix (Fin r) (Fin r) ℤ:=fun i j => ∑ k,a i k*v j k
  (∀ i,C i i=2) → C.det≠0 →
  (∀ i x,ρ (s i) x=x-(∑ k,a i k*x k) • v i) →
  let V:=Submodule.span F (Set.range (fun i k => (v i k:F)))
  let A:=fun (x:Fin t → F) i => ∑ k,(a i k:F)*x k
  let Z:Submodule F (Fin t → F):=⨅ i,LinearMap.ker
    (∑ k:Fin t,(a i k:F) • (LinearMap.proj k : (Fin t → F) →ₗ[F] F))
  (C.det:F)≠0 ∧ LinearIndependent F (fun i k => (v i k:F)) ∧
  (∀ x,x∈Z ↔ ∀ i,A x i=0) ∧ IsCompl Z V ∧
  Module.finrank F Z+r=t ∧
  Algebra.Smooth F (AddMonoidAlgebra F ((Fin t → ℤ) ⧸ Submodule.span ℤ (Set.range a))) ∧
  ∀ (D:Type) [AddCommGroup D] (f:(Fin r → ℤ) →+ D),
  Function.Surjective f → (∀ i,f (C i)=0) →
  Module.Finite F (AddMonoidAlgebra F D) ∧ Algebra.Etale F (AddMonoidAlgebra F D) ∧
  ∀ h:D →+ F,h=0) ∧
 (∀ (F E:Type) [Field F] [AddCommGroup E] [Module F E]
  (T V Z U:Submodule F E) (B:E →ₗ[F] E →ₗ[F] F)
  (br:E →ₗ[F] E →ₗ[F] E) (I:Type) (e:I → E) (a:I → E →ₗ[F] F),
  IsCompl T U → U=Submodule.span F (Set.range e) →
  V⊔Z=T → Disjoint V Z →
  (∀ i,∃ t∈T,a i t≠0) →
  (∀ z,z∈Z ↔ z∈T ∧ ∀ i,a i z=0) →
  (∀ x y,br x y= -br y x) → (∀ t∈T,∀ s∈T,br t s=0) →
  (∀ t∈T,∀ i,br t (e i)=a i t • e i) →
  LinearIndependent F e →
  (∀ v∈V, v∈Submodule.span F {z | ∃ x y,br x y=z}) →
  (∀ x y z,B (br x y) z=B x (br y z)) →
  (∀ x y,B x y=B y x) → (∀ x,(∀ y,B x y=0) → x=0) →
  let D:=V⊔U
  IsCompl Z D ∧ Z⊓D=⊥ ∧ (∀ z,(∀ x,br z x=0) ↔ z∈Z) ∧
  (∀ z∈Z,∀ x∈D,B z x=0) ∧ (∀ x∈D,(∀ y∈D,B x y=0) → x=0)))) := by
  classical
  refine ⟨Weyl.projection,?_,Weyl.lie⟩
  intro F W _ _ _ t r a v ρ s hw ht hgen C hc hd hρ V A Z
  have hh := Weyl.cartan F W t r a v ρ s hw ht hgen hc hd hρ
  obtain ⟨li,hz,hcomp,hfin⟩ := Weyl.geometry F t r a v hh
  exact ⟨hh,li,hz,hcomp,hfin,Weyl.smooth F t r a v hh,Weyl.finiteEtale F r C hh⟩
