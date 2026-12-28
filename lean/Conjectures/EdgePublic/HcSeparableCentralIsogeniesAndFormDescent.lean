import Conjectures.EdgePublic.HcSeparableCentralIsogeniesAndFormDescent.BasisExt
import Conjectures.EdgePublic.HcSeparableCentralIsogeniesAndFormDescent.Cast
import Conjectures.EdgePublic.HcSeparableCentralIsogeniesAndFormDescent.Five
import Conjectures.EdgePublic.HcSeparableCentralIsogeniesAndFormDescent.Descent
import Conjectures.EdgePublic.HcSeparableCentralIsogeniesAndFormDescent.BaseQ
import Conjectures.EdgePublic.HcSeparableCentralIsogeniesAndFormDescent.EtaleFin
import Conjectures.EdgePublic.HcSeparableCentralIsogeniesAndFormDescent.Conn
import Conjectures.EdgePublic.HcSeparableCentralIsogeniesAndFormDescent.Form
import Conjectures.EdgePublic.HcSeparableCentralIsogeniesAndFormDescent.Transfer

theorem Conjectures.EdgePublic.HcSeparableCentralIsogeniesAndFormDescent : (by
  classical
  exact ((∀ (p r s:ℕ) [Fact p.Prime] (χ:Fin s → Fin r → ℤ),
 LinearIndependent (ZMod p) (fun i j => (χ i j:ZMod p)) →
 ∃ hs:s≤r,∃ v:Fin r → Fin r → ℤ,
 (∀ i:Fin s,v (Fin.castLE hs i)=χ i) ∧
 Matrix.det (fun i j:Fin r => (v j i:ZMod p))≠0) ∧
(∀ (F:Type) [Field F] (p r:ℕ) [Fact p.Prime] [CharP F p]
 (A:Matrix (Fin r) (Fin r) ℤ),
 Matrix.det (A.map (Int.castRingHom (ZMod p)))≠0 →
 Matrix.det (A.map (Int.castRingHom F))≠0) ∧
(∀ (F U V D D':Type) [Field F]
 [AddCommGroup U] [Module F U] [FiniteDimensional F U]
 [AddCommGroup V] [Module F V] [FiniteDimensional F V]
 [AddCommGroup D] [Module F D] [AddCommGroup D'] [Module F D'] (r:ℕ)
 (i:D →ₗ[F] U) (j:D' →ₗ[F] V) (a:D ≃ₗ[F] D') (d:U →ₗ[F] V)
 (u:U →ₗ[F] (Fin r → F)) (v:V →ₗ[F] (Fin r → F))
 (A:Matrix (Fin r) (Fin r) F),
 Function.Injective i → Function.Injective j →
 Function.Surjective u → Function.Surjective v →
 i.range=u.ker → j.range=v.ker →
 (∀ x,d (i x)=j (a x)) → (∀ x,v (d x)=A.mulVec (u x)) →
 Matrix.det A≠0 → Function.Bijective d ∧ Module.finrank F U=Module.finrank F V) ∧
(∀ (F A At:Type) [Field F] [CommRing A] [CommRing At]
 [Algebra F A] [Algebra F At] [Algebra At A] [IsScalarTower F At A]
 [Algebra.Etale At A] [Module.FaithfullyFlat At A] (n:ℕ)
 (ad:Matrix (Fin n) (Fin n) A) (adt:Matrix (Fin n) (Fin n) At),
 ad=adt.map (algebraMap At A) →
 (∀ (B:Matrix (Fin n) (Fin n) F),
 adt.transpose*(B.map (algebraMap F At))*adt=B.map (algebraMap F At) →
 ad.transpose*(B.map (algebraMap F A))*ad=B.map (algebraMap F A)) ∧
 ∀ X:Fin n → F,
 let It:=Ideal.span (Set.range (fun i:Fin n =>
   (∑ j,adt i j*algebraMap F At (X j))-algebraMap F At (X i)))
 let I:=Ideal.span (Set.range (fun i:Fin n =>
   (∑ j,ad i j*algebraMap F A (X j))-algebraMap F A (X i)))
 Nonempty ((TensorProduct At A (At⧸It)) ≃ₐ[F] (A⧸I)) ∧
 (Algebra.Smooth F (A⧸I) ↔ Algebra.Smooth F (At⧸It))) ∧
(∀ (F B:Type) [Field F] [CommRing B] [Algebra F B] [Algebra.Etale F B],
 Module.Finite F B ∧ Algebra.Smooth F B ∧
 ∀ (K:Type) [Field K] [Algebra F K],Finite (B →ₐ[F] K)) ∧
(∀ (G H:Type) [Group G] [TopologicalSpace G] [ConnectedSpace G]
 [Group H] [TopologicalSpace H] [ConnectedSpace H] (q:G →* H)
 (ρ:G →* Equiv.Perm q.ker),
 (∀ h:H,Continuous (fun x => h*x)) → IsOpen (q.range:Set H) →
 (∀ g k,((ρ g k):G)=g*k.val*g⁻¹) →
 (∀ k:q.ker,Continuous (fun g => ρ g k)) →
 DiscreteTopology q.ker → Function.Surjective q ∧ q.ker≤Subgroup.center G) ∧
(∀ (F K A:Type) [NontriviallyNormedField F] [ProperSpace F] [Infinite F] [Field K] [Algebra F K]
 [CommRing A] [Algebra F A] (n r:ℕ)
 (ad:Matrix (Fin n) (Fin n) A) (B:Fin r → Matrix (Fin n) (Fin n) F),
 (∀ i,(B i).transpose=B i ∧
   ad.transpose*((B i).map (algebraMap F A))*ad=(B i).map (algebraMap F A)) →
 (∃ c:Fin r → K,Matrix.det (∑ i,c i • (B i).map (algebraMap F K))≠0) →
 ∃ c:Fin r → F,
 let Q:=∑ i,c i • B i
 Matrix.det Q≠0 ∧ Q.transpose=Q ∧
 ad.transpose*(Q.map (algebraMap F A))*ad=Q.map (algebraMap F A) ∧
 (∀ (H W:Submodule F (Fin n → F))
 (br:(Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] (Fin n → F))
 (e f:Fin n → F) (h:H) (α:H →ₗ[F] F),
 let pair:=fun x y:Fin n → F => ∑ i,∑ j,Q i j*x i*y j
 IsCompl H W → (∀ x∈H,∀ y∈W,pair x y=0) →
 (∀ x y z,pair (br x y) z=pair x (br y z)) →
 br e f=h.val → h≠0 → (∀ x:H,br f x.val=-(α x) • f) → α≠0) ∧
 ∀ (E:Type) [NormedAddCommGroup E] [NormedSpace F E]
 [FiniteDimensional F E] [MeasurableSpace E] [BorelSpace E]
 [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]
 (u:(Fin n → F) ≃L[F] E) (J:Type)
 (TV:Submodule ℂ (LocallyConstant (Fin n → F) ℂ))
 (TE:Submodule ℂ (LocallyConstant E ℂ))
 (DV:Submodule ℂ (LocallyConstant ((Fin n → F) →L[F] F) ℂ))
 (DE:Submodule ℂ (LocallyConstant (E →L[F] F) ℂ))
 (pull:TE →ₗ[ℂ] TV) (dual:DV →ₗ[ℂ] DE)
 (fv:TV →ₗ[ℂ] DV) (fe:TE →ₗ[ℂ] DE)
 (WV:J → DV →ₗ[ℂ] ℂ) (WE:J → DE →ₗ[ℂ] ℂ)
 (ν:MeasureTheory.Measure (Fin n → F)) [ν.IsAddHaarMeasure]
 (μ:MeasureTheory.Measure E) [μ.IsAddHaarMeasure] (ψ:F → ℂ)
 (D:E → F) (v:E → ℕ) (q ε δ b:ℝ) (m:ℕ),
 1<q → 0<ε → 0≤δ → 0<b → Continuous ψ → (∀ a,‖ψ a‖=1) →
 μ=MeasureTheory.Measure.map u ν →
 (∀ t x,(pull t).val x=t.val (u x)) →
 (∀ t ξ,(dual t).val ξ=t.val (ξ.comp u.toContinuousLinearMap)) →
 (∀ i t,WV i t=WE i (dual t)) →
 (∀ t ξ,(fv t).val ξ=∫ x,t.val x*ψ (ξ x) ∂ν) →
 (∀ t ξ,(fe t).val ξ=∫ x,t.val x*ψ (ξ x) ∂μ) →
 (∀ T:Matrix (Fin n) (Fin n) F,Matrix.det T≠0 → T.transpose=T →
   ad.transpose*(T.map (algebraMap F A))*ad=T.map (algebraMap F A) →
   ∀ K:Set (Fin n → F),IsCompact K →
   ∃ R:Submodule ℂ ((Fin n → F) → ℂ),FiniteDimensional ℂ R ∧
   ∀ i:J,∃ h:R,
   MeasureTheory.IntegrableOn (fun x => ‖h.val x‖^(1+ε)) K ν ∧
   (∀ t:TV,tsupport t.val⊆K → WV i (fv t)=∫ x in K,t.val x*h.val x ∂ν) ∧
   (∃ a:ℝ,∀ x∈K,D (u x)≠0 → ‖D (u x)‖^δ*‖h.val x‖≤a) ∧
   ∀ x∈K,∀ y∈K,D (u x)≠0 → D (u y)≠0 →
     dist y x≤q^(-b*(1+(m:ℝ)+(v (u x):ℝ))) → h.val y=h.val x) →
 (∀ t:TE,dual (fv (pull t))=fe t) ∧
 ∃ b':ℝ,0<b' ∧ ∀ C:Set E,IsCompact C →
 ∃ R:Submodule ℂ (E → ℂ),FiniteDimensional ℂ R ∧
 ∀ i:J,∃ f:R,
 MeasureTheory.IntegrableOn (fun x => ‖f.val x‖^(1+ε)) C μ ∧
 (∀ t:TE,tsupport t.val⊆C → WE i (fe t)=∫ x in C,t.val x*f.val x ∂μ) ∧
 (∃ a:ℝ,∀ x∈C,D x≠0 → ‖D x‖^δ*‖f.val x‖≤a) ∧
 ∀ x∈C,∀ y∈C,D x≠0 → D y≠0 →
   dist y x≤q^(-b'*(1+(m:ℝ)+(v x:ℝ))) → f.val y=f.val x))) := by
  classical
  refine ⟨IsoDesc.basisext, IsoDesc.cast, IsoDesc.five, ?_, IsoDesc.etalefin, IsoDesc.conn, ?_⟩
  · intro F A At _ _ _ _ _ _ _ _ _ n ad adt
    exact IsoDesc.baseq F A At n ad adt IsoDesc.descent
  · intro F K A _ _ _ _ _ _ _ n r ad B hin hv
    obtain ⟨c,h1,h2,h3,h4⟩ := IsoDesc.form F K A n r ad B hin hv
    exact ⟨c,h1,h2,h3,h4,IsoDesc.transfer F A n ad _ h1 h2 h3⟩
