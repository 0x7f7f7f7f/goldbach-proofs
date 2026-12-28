import Conjectures.EdgePublic.HcExceptionalComponentAndOrthogonalFactors.Cartan
import Conjectures.EdgePublic.HcExceptionalComponentAndOrthogonalFactors.Bad
import Conjectures.EdgePublic.HcExceptionalComponentAndOrthogonalFactors.Lin
import Conjectures.EdgePublic.HcExceptionalComponentAndOrthogonalFactors.Split
import Conjectures.EdgePublic.HcExceptionalComponentAndOrthogonalFactors.Desc
import Conjectures.EdgePublic.HcExceptionalComponentAndOrthogonalFactors.Etale
import Conjectures.EdgePublic.HcExceptionalComponentAndOrthogonalFactors.Quot
import Conjectures.EdgePublic.HcExceptionalComponentAndOrthogonalFactors.Orth

theorem Conjectures.EdgePublic.HcExceptionalComponentAndOrthogonalFactors : (by
  classical
  exact (let valid := fun (k:Fin 9) (n:ℕ) =>
 if k=0 then 1≤n else if k=1 then 2≤n else if k=2 then 3≤n
 else if k=3 then 4≤n else n=(if k=4 then 6 else if k=5 then 7
 else if k=6 then 8 else if k=7 then 4 else 2)
 let edge := fun (k:Fin 9) (i j:ℕ) =>
 if k=3 then (i=0 ∧ (j=1 ∨ j=2 ∨ j=3)) ∨ ((3 ≤ i) ∧ j=i+1)
 else if k=4 ∨ k=5 ∨ k=6 then
 (i=0 ∧ (j=1 ∨ j=2 ∨ j=4)) ∨ (i=2 ∧ j=3) ∨ ((4 ≤ i) ∧ j=i+1)
 else j=i+1
 let C := fun (k:Fin 9) (n:ℕ) => fun i j:Fin n =>
 if i=j then (2:ℤ) else if edge k i j ∨ edge k j i then
 if (k=1 ∧ i.val+1=j.val ∧ j.val=n-1) ∨
 (k=2 ∧ j.val+1=i.val ∧ i.val=n-1) ∨ (k=7 ∧ i.val=1 ∧ j.val=2)
 then -2 else if k=8 ∧ i.val=0 ∧ j.val=1 then -3 else -1 else 0
 let det := fun (k:Fin 9) (n:ℕ) =>
 if k=0 then n+1 else if k=1 ∨ k=2 ∨ k=5 then 2
 else if k=3 then 4 else if k=4 then 3 else 1
 let ord := fun (k:Fin 9) (n:ℕ) => if k=0 then (n+1).factorial
 else if k=1 ∨ k=2 then 2^n*n.factorial else if k=3 then 2^(n-1)*n.factorial
 else if k=4 then 51840 else if k=5 then 2903040 else if k=6 then 696729600
 else if k=7 then 1152 else 12
 (∀ k n,valid k n → Matrix.det (C k n)=(det k n:ℤ)) ∧
 (∀ (p m:ℕ) [Fact p.Prime] (k:Fin m → Fin 9) (n:Fin m → ℕ),
 5≤p → (∀ i,valid (k i) (n i)) → (∑ i,n i)≤2*p-3 →
 let bad := Finset.univ.filter fun i => p ∣ det (k i) (n i)
 bad.card≤1 ∧ (∀ i∈bad,k i=0 ∧ n i=p-1) ∧
 (∀ b∈bad,(∑ i∈Finset.univ.erase b,n i)≤p-2 ∧
 Nat.Coprime p (∏ i∈Finset.univ.erase b,ord (k i) (n i)) ∧
 Nat.Coprime p (∏ i∈Finset.univ.erase b,det (k i) (n i))) ∧
 ∀ (Γ:Type) (move:Γ → Equiv.Perm (Fin m)),
 (∀ g i,k (move g i)=k i ∧ n (move g i)=n i) →
 ∀ g b,b∈bad → move g b=b) ∧
 (∀ (F:Type) [Field F] (a b:ℕ)
 (A:Matrix (Fin a) (Fin b) F) (G:Matrix (Fin b) (Fin a) F),
 Matrix.det (A*G)≠0 →
 let P := G*(A*G)⁻¹*A
 P*P=P ∧ A*P=A ∧ P*G=G ∧
 LinearMap.range (Matrix.toLin' P)=LinearMap.range (Matrix.toLin' G) ∧
 LinearMap.ker (Matrix.toLin' P)=LinearMap.ker (Matrix.toLin' A) ∧
 IsCompl (LinearMap.ker (Matrix.toLin' A)) (LinearMap.range (Matrix.toLin' G))) ∧
 (∀ (Γ G I:Type) [Group Γ] [Group G] [Fintype I]
 (σ:Γ →* MulAut G) (perm:Γ →* Equiv.Perm I)
 (U:I → Subgroup G) (Z:Subgroup G) (b:I),
 (∀ i,(U i).Normal) → Z≤Subgroup.center G →
 (∀ i j,i≠j → ∀ x∈U i,∀ y∈U j,x*y=y*x) →
 Z⊔Subgroup.closure {x | ∃ i,x∈U i}=⊤ →
 (∀ g,perm g b=b) →
 (∀ g x,x∈Z ↔ σ g x∈Z) →
 (∀ g i x,x∈U i ↔ σ g x∈U (perm g i)) →
 let H := Subgroup.closure {x | ∃ i,i≠b ∧ x∈U i}
 let J := Z⊔U b
 H.Normal ∧ J.Normal ∧ H⊔J=⊤ ∧
 (∀ h∈H,∀ j∈J,h*j=j*h) ∧
 (∀ g x,(x∈H ↔ σ g x∈H) ∧ (x∈J ↔ σ g x∈J)) ∧
 ∃ f:H×J →* G,(∀ x,f x=x.1.val*x.2.val) ∧ Function.Surjective f ∧
 (∀ x∈f.ker,x.1.val=x.2.val⁻¹ ∧ x.1.val∈H⊓J ∧
 ∀ h:H,x.1*h=h*x.1) ∧
 ∀ (F L K A:Type) [Field F] [Field L] [Algebra F L]
 [FiniteDimensional F L] [IsGalois F L] [CommRing A] [Algebra F A]
 [Field K] [Algebra L K] [IsAlgClosed K],
 let B := TensorProduct F L A
 ∀ (pt:G → B →ₐ[L] K) (lift:(L ≃ₐ[F] L) → Γ)
 (τ:(L ≃ₐ[F] L) → K ≃+* K) (IH IJ:Ideal B),
 let twist := fun s:L ≃ₐ[F] L =>
   TensorProduct.map s.toLinearMap (LinearMap.id:A →ₗ[F] A)
 (∀ s g x, pt (σ (lift s) g) (twist s x)=τ s (pt g x)) →
 (∀ x, x∈IH ↔ ∀ g∈H, pt g x=0) →
 (∀ x, x∈IJ ↔ ∀ g∈J, pt g x=0) →
 (∀ g, (∀ x∈IJ, pt g x=0) → g∈J) →
 let incl := (Algebra.TensorProduct.includeRight:A →ₐ[F] B).toRingHom
 (∃ U V:Ideal A,IH=Ideal.map incl U ∧ IJ=Ideal.map incl V) ∧
 ∀ (D:Type) [AddCommGroup D] [Fintype D] (p:ℕ) [Fact p.Prime] [CharP K p],
 let ZH := AddMonoidAlgebra K D
 ∀ (res:B →ₐ[L] ZH) (ev:Subgroup.center H ≃ (ZH →ₐ[K] K)),
 ¬ p ∣ Fintype.card D →
 (∀ z x, ev z (res x)=pt z.val.val x) →
 let kerI := Ideal.map res.toRingHom IJ
 let R := ZH ⧸ kerI
 Algebra.Smooth K R ∧ Module.Finite K R ∧
 (∀ (T:Type) [CommRing T] [Algebra K T],
  ∃ e:(R →ₐ[K] T) ≃ {u:ZH →ₐ[K] T // ∀ x∈IJ,u (res x)=0},
  ∀ a t,(e a).val t=a (Ideal.Quotient.mk kerI t)) ∧
 (∃ e:f.ker ≃ (R →ₐ[K] K),
   ∀ x t,e x (Ideal.Quotient.mk kerI (res t))=pt x.val.1.val t) ∧
 Finite f.ker) ∧
 (∀ (F:Type) [Field F] (n r:ℕ)
 (E:Submodule F (Matrix (Fin n) (Fin n) F))
 (a:E →ₗ[F] (Fin r → F)) (g:(Fin r → F) →ₗ[F] E),
 Function.Bijective (a.comp g) →
 (∀ x:E,(∀ y:E,Matrix.trace (x.val*y.val)=0) → x=0) →
 let H := LinearMap.range g
 let J := LinearMap.ker a
 (∀ x∈H,∃ k:ℕ,∃ u v:Fin k → H,
 x.val=∑ i,((u i).val.val*(v i).val.val-(v i).val.val*(u i).val.val)) →
 (∀ x∈H,∀ y∈J,x.val*y.val=y.val*x.val) →
 IsCompl H J ∧ (∀ x∈H,∀ y∈J,Matrix.trace (x.val*y.val)=0) ∧
 (∀ x:H,(∀ y:H,Matrix.trace (x.val.val*y.val.val)=0) → x=0) ∧
 (∀ x:J,(∀ y:J,Matrix.trace (x.val.val*y.val.val)=0) → x=0)))) := by
  classical
  refine ⟨ExFactor.cartan, ExFactor.bad, ExFactor.lin, ?_, ExFactor.orth⟩
  intro Γ G I _ _ _ σ perm U Z b hn hz hc ht hb hZ hU H J
  obtain ⟨h1, h2, hj, hcomm, hv, f, hf, hsur, hk⟩ :=
    ExFactor.split Γ G I σ perm U Z b hn hz hc ht hb hZ hU
  refine ⟨h1, h2, hj, hcomm, hv, f, hf, hsur, hk, ?_⟩
  intro F L K A _ _ _ _ _ _ _ _ _ _ B pt lift τ IH IJ twist hp hIH hIJ hJ incl
  have hstable (M : Subgroup G) (Q : Ideal B)
      (hM : ∀ g x, x ∈ M ↔ σ g x ∈ M)
      (hQ : ∀ x, x ∈ Q ↔ ∀ g ∈ M, pt g x = 0) :
      ∃ V : Ideal A, Q = Ideal.map incl V := by
    apply ExFactor.desc F L A Q
    intro s x hx
    apply (hQ _).mpr
    intro g hg
    obtain ⟨y, hy⟩ := (σ (lift s)).surjective g
    subst g
    change pt (σ (lift s) y) (twist s x) = 0
    rw [hp, (hQ _).mp hx y ((hM _ _).mpr hg), map_zero]
  obtain ⟨V, hV⟩ := hstable H IH (fun g x => (hv g x).1) hIH
  obtain ⟨W, hW⟩ := hstable J IJ (fun g x => (hv g x).2) hIJ
  refine ⟨⟨V, W, hV, hW⟩, ?_⟩
  intro D _ _ p _ _ ZH res ev hcard he kerI R
  obtain ⟨hs, hm, hfin⟩ := ExFactor.etale K D p hcard kerI
  refine ⟨hs, hm, ExFactor.points res.toRingHom IJ, ?_⟩
  obtain ⟨φ, hφ⟩ := ExFactor.kernelCenter H J f hf hk
  obtain ⟨ψ, hψ⟩ := ExFactor.points (K := K) res.toRingHom IJ K
  let γ : {z : Subgroup.center H // z.val.val ∈ J} ≃
      {u : ZH →ₐ[K] K // ∀ x ∈ IJ, u (res x) = 0} :=
    ev.subtypeEquiv (by
      intro z
      constructor
      · intro hz' x hx
        rw [he]
        exact (hIJ x).mp hx _ hz'
      · intro hz'
        apply hJ
        intro x hx
        rw [← he]
        exact hz' x hx)
  let e : f.ker ≃ (R →ₐ[K] K) := (φ.trans γ).trans ψ.symm
  let _ : Finite (R →ₐ[K] K) := hfin
  refine ⟨⟨e, ?_⟩, Finite.of_injective e e.injective⟩
  intro x t
  have hval : ψ (e x) = γ (φ x) := ψ.apply_symm_apply _
  rw [← hψ, hval]
  change ev (φ x).val (res t) = _
  rw [he, hφ]
