import Mathlib
import Conjectures.EdgePublic.HcMatrixFourierIntegrabilityAndFiniteRank.P6Assembly

theorem Conjectures.EdgePublic.HcMatrixFourierIntegrabilityAndFiniteRank : (by
  classical
  exact (∀ (F:Type*) [NontriviallyNormedField F] [DecidableEq F] [IsUltrametricDist F]
 [ProperSpace F] [CompleteSpace F] [SecondCountableTopology F]
 [MeasurableSpace F] [BorelSpace F] (a:ℕ) (π:F) (q:ℝ)
 (ν₀:MeasureTheory.Measure F) [ν₀.IsAddHaarMeasure],
 1<a → 1<q → ‖π‖=q⁻¹ → (∀ x:F,x≠0 → ∃ k:ℤ,‖x‖=‖π‖^k) →
 (∀ b:F,b≠0 → ∀ S:Set F,MeasurableSet S →
   ν₀ ((fun x => b*x) '' S)=ENNReal.ofReal ‖b‖*ν₀ S) →
 ν₀ {x:F | ‖x‖≤1}=1 →
 let M := Matrix (Fin a) (Fin a) F
 let LC := LocallyConstant M ℂ
 letI : MeasurableSpace M := borel M
 letI : MeasurableSpace Mˣ := borel Mˣ
 let ad := fun (X:M) => (fun i j:Fin a × Fin a =>
   X i.1 j.1*(if j.2=i.2 then 1 else 0)-(if i.1=j.1 then 1 else 0)*X j.2 i.2 :
   Matrix (Fin a × Fin a) (Fin a × Fin a) F)
 let D := fun X:M => (Matrix.charpoly (ad X)).coeff a
 let d := a*(a-1)
 let O := fun g:Mˣ => (∀ i j,‖(g:M) i j‖≤1 ∧ ‖(↑g⁻¹:M) i j‖≤1)
 let ball := fun (g:Mˣ) (m:ℕ) => {Z:M | ∀ i j,‖((↑g⁻¹:M)*Z*(g:M)) i j‖≤q^(m:ℝ)}
 (∃ D₀:M,(∀ i j,i≠j → D₀ i j=0) ∧ (∀ i,‖D₀ i i‖≤1) ∧
   (∀ i j,i≠j → D₀ i i≠D₀ j j) ∧ D D₀≠0 ∧
   ∀ Z:M,∃ P:Polynomial F,P.natDegree=d ∧ P.leadingCoeff=D D₀ ∧
     ∀ u:F,Polynomial.eval u P=D (Z+u • D₀)) ∧
 (∀ (μ:MeasureTheory.Measure M) [μ.IsAddHaarMeasure]
   (ξ:MeasureTheory.Measure Mˣ) [ξ.IsHaarMeasure],
   μ {Z:M | ∀ i j,‖Z i j‖≤1}=1 →
   ∀ (m s:ℕ) (I:Subgroup Mˣ), 0<s →
   (∀ g:Mˣ,g∈I ↔ ∀ i j,‖((g:M)-1) i j‖≤q^(-(s:ℝ))) →
   ∃ C:ℝ,0<C ∧ ∀ (lam:Fin a → ℤ),
   let t:M := Matrix.diagonal (fun i => π^(lam i))
   let box := {Z:M | ∀ i j,‖Z i j‖≤q^(m:ℝ) ∧ ‖(t⁻¹*Z*t) i j‖≤q^(m:ℝ)}
   let J := {g:Mˣ | g∈I ∧ ∀ i j,‖(t⁻¹*((g:M)-1)*t) i j‖≤q^(-(s:ℝ))}
   μ box=ENNReal.ofReal (q^((m*a*a:ℕ)-
     (∑ i,∑ j∈Finset.univ.filter (fun j => i<j),((|lam i-lam j|:ℤ):ℝ)))) ∧
   μ box≤ENNReal.ofReal C*ξ J ∧
   ∀ n:ℕ,μ (box ∩ {Z:M | ‖D Z‖≤q^(-(n:ℝ))})≤
     ENNReal.ofReal (C*q^(-(n:ℝ)/d))*ξ J) ∧
 ∀ (μ:MeasureTheory.Measure M) [μ.IsAddHaarMeasure]
   (ψ:F → ℂ) (χ:M → LC),
 IsLocallyConstant ψ → ψ 0=1 → (∀ x y,ψ (x+y)=ψ x*ψ y) →
 (∀ x,‖ψ x‖=1) → (∀ x,‖x‖≤1 → ψ x=1) → (∃ x,‖x‖≤q ∧ ψ x≠1) →
 (∀ X Z,χ X Z=ψ (Matrix.trace (Z*X))) →
 μ {Z:M | ∀ i j,‖Z i j‖≤1}=1 →
 ∃ (ε σ:ℝ) (FT:LC →ₗ[ℂ] LC),0<ε ∧ 0≤σ ∧ (1+σ)*ε<1/(d:ℝ) ∧
 (∀ f:LC,HasCompactSupport (f:M → ℂ) →
   HasCompactSupport (FT f:M → ℂ) ∧
   (∀ X:M,FT f X=∫ Z:M,f Z*ψ (Matrix.trace (Z*X)) ∂μ) ∧
   ∀ X:M,FT (FT f) X=f (-X)) ∧
 ∀ (g:ℕ → Mˣ) (y:ℕ → Fin a → ℤ) (u v:ℕ → Mˣ),
 let ht := fun n => Real.sqrt (∑ i,∑ j,((y n i-y n j:ℤ):ℝ)^2)
 (∀ n,O (u n) ∧ O (v n) ∧
   (g n:M)=(u n:M)*Matrix.diagonal (fun i => π^(y n i))*(v n:M)) →
 Monotone ht → (∀ H:NNReal,{n | ht n≤(H:ℝ)}.Finite) →
 (∀ A:Mˣ,∃ n:ℕ,∃ k:Mˣ,∃ c:Fˣ,O k ∧
   (A:M)=(g n:M)*(k:M)*Matrix.diagonal (fun _ => (c:F))) →
 (∀ i j:ℕ,(∃ k:Mˣ,∃ c:Fˣ,O k ∧
   (g i:M)=(g j:M)*(k:M)*Matrix.diagonal (fun _ => (c:F))) → i=j) →
 ∀ (m:ℕ) (K C:Set M),IsCompact K → IsCompact C →
 (∀ Z∈K,∃ n,Z∈ball (g n) m) →
 ∃ (cut:NNReal → LC) (c N:ℕ) (ρ:ℝ)
   (test:Fin N → LC) (coef:Fin N → LC →ₗ[ℂ] ℂ),
 0<c ∧ 0<ρ ∧
 (∀ H,HasCompactSupport (cut H:M → ℂ) ∧ ∀ Z:M,
   (cut H Z=1 ↔ ∃ n,ht n≤(H:ℝ) ∧ Z∈ball (g n) m) ∧
   (cut H Z=0 ↔ ¬∃ n,ht n≤(H:ℝ) ∧ Z∈ball (g n) m)) ∧
 (∀ i,HasCompactSupport (test i:M → ℂ)) ∧
 ∀ W:LC →ₗ[ℂ] ℂ,
 (∀ A:Mˣ,∀ f:LC,HasCompactSupport (f:M → ℂ) →
   ∀ f':LC,(∀ Z,f' Z=f ((A:M)*Z*(↑A⁻¹:M))) → W f'=W f) →
 (∀ f:LC,HasCompactSupport (f:M → ℂ) →
   (∀ Z∈tsupport (f:M → ℂ),¬∃ A:Mˣ,∃ Y∈K,Z=(A:M)*Y*(↑A⁻¹:M)) → W f=0) →
 ∃ T:M → ℂ,Measurable T ∧ IsLocallyConstant (fun X:{X:M // D X≠0} => T X.val) ∧
 let family : Option NNReal → M → ℂ := fun τ => match τ with
   | none => T
   | some H => fun X => W (cut H*χ X)
 let weight := fun X:M => if D X=0 then (0:ENNReal) else ENNReal.ofReal (‖D X‖^(-ε))
 μ {X:M | D X=0}=0 ∧
 (∀ (n:ℕ) (H:NNReal) X,X∈C → q^(-(n:ℝ))≤‖D X‖ →
   ((c*(n+1):ℕ):ℝ)≤(H:ℝ) → family (some H) X=T X) ∧
 (∀ f:LC,HasCompactSupport (f:M → ℂ) →
   MeasureTheory.Integrable (fun X:M => T X*f X) μ ∧
   W (FT f)=∫ X:M,T X*f X ∂μ) ∧
 (∀ f:LC,HasCompactSupport (f:M → ℂ) → tsupport (f:M → ℂ)⊆C →
   W (FT f)=∑ i,coef i f*W (test i)) ∧
 (∀ τ,∀ n:ℕ,∀ X∈C,q^(-(n:ℝ))≤‖D X‖ →
   ∀ Y:M,(∀ i j,‖Y i j-X i j‖≤q^(-((c*(n+1):ℕ):ℝ))) → family τ Y=family τ X) ∧
 ∃ B:ℝ,0<B ∧
 (∀ τ,∀ n:ℕ,∀ X∈C,q^(-(n:ℝ))≤‖D X‖ →
   ‖family τ X‖≤B*(1+(n:ℝ))^(a-1)*q^(σ*(n:ℝ))) ∧
 (∀ τ,∀ n:ℕ,MeasureTheory.lintegral
   (μ.restrict (C ∩ {X:M | ‖D X‖=q^(-(n:ℝ))}))
   (fun X => ENNReal.ofReal ‖family τ X‖)≤
     ENNReal.ofReal (B*(1+(n:ℝ))^(a-1)*q^(-(n:ℝ)/d))) ∧
 (∀ τ,MeasureTheory.lintegral (μ.restrict C)
   (fun X => (ENNReal.ofReal ‖family τ X‖)^(1+ε)*(1+weight X))≤ENNReal.ofReal B) ∧
 (∀ H:NNReal,MeasureTheory.lintegral (μ.restrict C)
   (fun X => (ENNReal.ofReal ‖family (some H) X-T X‖)^(1+ε)*(1+weight X))≤
     ENNReal.ofReal (B*q^(-ρ*(H:ℝ)))) ∧
 (∀ f:LC,HasCompactSupport (f:M → ℂ) →
   ∃ H:NNReal,∀ H'≥H,W (cut H'*FT f)=W (FT f)))) := by
  classical
  intro F _ _ _ _ _ _ _ _ a π q ν₀ _ ha hq hπq hval hscale hunit
  refine ⟨HcMatFourier.clause1_diag_D0 ha hq hπq,
    HcMatFourier.clause2_box_volume_and_sublevel ν₀ ha hq hπq hscale hunit, ?_⟩
  intro μ _ ψ χ hψ_lc hψ0 hψ_add hψ_norm hψ_one hψ_nontriv hχ hμ1
  obtain ⟨FT, hFT⟩ := HcMatFourier.exists_fourier_transform ν₀ hq hπq hval hscale hunit
    μ ψ hψ_lc hψ0 hψ_add hψ_norm hψ_one hψ_nontriv hμ1
  have hspec := HcMatFourier.universal_eps_sigma_spec ha
  refine ⟨HcMatFourier.universalEps a, HcMatFourier.universalSigma a, FT,
    hspec.1, hspec.2.1, hspec.2.2, hFT, ?_⟩
  intro g y u v _ht hdecomp hmono hfin hrep huniq m K C _hK_comp hC_comp hK_cov
  exact HcMatFourier.assemble_main_part ν₀ ha hq hπq hval hscale hunit μ hμ1 ψ χ
    hψ_lc hψ0 hψ_add hψ_norm hψ_one hψ_nontriv hχ FT
    (fun f hf => ⟨(hFT f hf).1, (hFT f hf).2.1⟩)
    g y u v hdecomp hmono hfin hrep huniq m K C hC_comp hK_cov
