import Conjectures.EdgePublic.HcSeparableOptimalFiltrationDescent.Multiple
import Conjectures.EdgePublic.HcSeparableOptimalFiltrationDescent.Nearby
import Conjectures.EdgePublic.HcSeparableOptimalFiltrationDescent.Component

namespace OptDesc

private theorem hit (F P : Type) [NontriviallyNormedField F] [CompleteSpace F]
    [CommRing P] [IsDomain P] [HopfAlgebra F P] [Algebra.Smooth F P]
    (h : P) (hh : h ≠ 0) : ∃ x : P →ₐ[F] F, x h ≠ 0 := by
  let p := Bialgebra.counitAlgHom F P
  have : (RingHom.ker p).IsPrime := RingHom.ker_isPrime p
  obtain ⟨s,hs,n,_,_,_⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R:=F) (p:=RingHom.ker p)
  let T := Localization.Away s
  have hs' : s ≠ 0 := fun e => hs (e ▸ (RingHom.ker p).zero_mem)
  have hpow := powers_le_nonZeroDivisors_of_noZeroDivisors hs'
  have : IsDomain T := IsLocalization.isDomain_of_le_nonZeroDivisors T hpow
  have hv := (map_ne_zero_iff _ (IsLocalization.injective T hpow)).mpr hh
  let v : T →ₐ[F] F := IsLocalization.Away.liftAlgHom s (f:=p)
    (isUnit_iff_ne_zero.mpr (show p s ≠ 0 from hs))
  obtain ⟨g,hg,d,hd⟩ := multiple (MvPolynomial (Fin n) F) T _ hv
  obtain ⟨x,hx⟩ := nearby F T n v g hg
  refine ⟨x.comp (IsScalarTower.toAlgHom F P T), ?_⟩
  change x (algebraMap P T h) ≠ 0
  rw [hd, map_mul] at hx
  exact left_ne_zero_of_mul hx

theorem local_all : let Mat:=fun (n:ℕ) (R:Type) => Matrix (Fin n) (Fin n) R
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
 Nonempty ((R ⧸ Ideal.span {1-base d}) ≃ₐ[K] AddMonoidAlgebra K (Fin rank → ℤ))) := by
  intro Mat F K A P _ _ _ _ _ _ _ _ _ _ _ _ n a res h hh
  obtain ⟨x,hx⟩ := hit F P h hh
  refine ⟨x,hx,?_⟩
  intro s J C ε R ev base rank hiso
  obtain ⟨d,hd,he,hm⟩ := component F K C ε
  refine ⟨d,hd,he,hm,hiso (base d) ?_ ?_ hm⟩
  · rw [← map_mul, hd]
  · change ev (TensorProduct.tmul F (1 : K) d) = 1
    unfold ev
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul, AlgHom.comp_apply, he, map_one]

end OptDesc
