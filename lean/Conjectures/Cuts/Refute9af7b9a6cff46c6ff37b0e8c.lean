import Mathlib

namespace H43
open MeasureTheory
open scoped Classical in
theorem counter : ¬ ((∀ (X:Type) [TopologicalSpace X] [MeasurableSpace X]
 (r:ℕ) (Ω D:Set X) (ν:MeasureTheory.Measure X)
 (T:Submodule ℂ (LocallyConstant X ℂ)) (f:Fin r → X → ℂ)
 (θ:Fin r → T →ₗ[ℂ] ℂ),
 (∀ φ,φ∈T ↔ HasCompactSupport (φ:X → ℂ) ∧ tsupport (φ:X → ℂ)⊆Ω) →
 ν D=0 → (∀ i,ContinuousOn (f i) (Ω\D)) →
 (∀ i (φ:T),MeasureTheory.Integrable (fun x => f i x*φ.val x) ν) →
 (∀ i φ,θ i φ=∫ x,f i x*φ.val x ∂ν) → LinearIndependent ℂ θ →
 ∃ x:Fin r → X,(∀ a,x a∈Ω\D) ∧
   Matrix.det (fun a i => f i (x a))≠0 ∧
   ∀ c:Fin r → ℂ,∀ i,
     c i=∑ a,((fun a i => f i (x a)):Matrix (Fin r) (Fin r) ℂ)⁻¹ i a*(∑ j,c j*f j (x a)))) := by
  classical
  intro h
  let T : Submodule ℂ (LocallyConstant (Fin 2) ℂ) := ⊤
  let f := fun i x : Fin 2 => if i = 0 ∨ x = 0 then (1:ℂ) else 2
  let ev (x : Fin 2) : T →ₗ[ℂ] ℂ := (LocallyConstant.evalₗ ℂ x).comp T.subtype
  let θ (i : Fin 2) : T →ₗ[ℂ] ℂ := f i 0 • ev 0 + f i 1 • ev 1
  have ht (i : Fin 2) (φ : T) : θ i φ = f i 0 * φ.val 0 + f i 1 * φ.val 1 := rfl
  have hl : LinearIndependent ℂ θ := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    let δ (i : Fin 2) : T :=
      ⟨⟨fun j => if j=i then 1 else 0,IsLocallyConstant.of_discrete _⟩,Submodule.mem_top⟩
    have h0 := DFunLike.congr_fun hc (δ 0)
    have h1 := DFunLike.congr_fun hc (δ 1)
    simp [Fin.sum_univ_two,ht,f,δ] at h0 h1
    intro i
    fin_cases i
    · change c 0 = 0
      linear_combination 2*h0 - h1
    · change c 1 = 0
      linear_combination h1 - h0
  obtain ⟨x,_,_,hx⟩ := h (Fin 2) 2 Set.univ ∅ Measure.count T f θ
    (fun φ => ⟨fun _ => ⟨HasCompactSupport.of_compactSpace _,Set.subset_univ _⟩,
      fun _ => Submodule.mem_top⟩)
    (measure_empty) (fun _ => (continuous_of_discreteTopology).continuousOn)
    (fun i φ => integrable_count_iff.mpr (hasSum_fintype _).summable)
    (fun i φ => by rw [integral_count,Fin.sum_univ_two,ht]) hl
  specialize hx (fun i => if i=0 then 1 else 0) 0
  simp [Fin.sum_univ_two,f] at hx
  split at hx <;> norm_num at hx
end H43

theorem Conjectures.Cuts.Refute9af7b9a6cff46c6ff37b0e8c : ¬ (by
  classical
  exact ((∀ (V:Type) [AddCommGroup V] [Module ℂ V]
 (R:Submodule ℂ V) [FiniteDimensional ℂ R] (S:V →ₗ[ℂ] V),
 R.map S≤R →
 (∀ j:ℕ,(R.map (S^(j+1)))≤R.map (S^j)) ∧
 (∀ j:ℕ,R.map (S^(j+1))=R.map (S^j) →
   ∀ k:ℕ,R.map (S^(j+k))=R.map (S^j)) ∧
 ∀ j:ℕ,Module.finrank ℂ R≤j →
   R.map (S^j)=R.map (S^Module.finrank ℂ R)) ∧
(∀ (A B V:Type) [AddCommGroup A] [Module ℂ A]
 [AddCommGroup B] [Module ℂ B] [AddCommGroup V] [Module ℂ V]
 (P:Submodule ℂ A) (ft:A →ₗ[ℂ] B) (res:B →ₗ[ℂ] V)
 (δ:A →ₗ[ℂ] A) (S:V →ₗ[ℂ] V),
 let R:Submodule ℂ V:=(P.map ft).map res
 ∀ [FiniteDimensional ℂ R],R.map S≤R →
 (∀ a,res (ft (δ a))=S (res (ft a))) →
 (∀ j:ℕ,((P.map (δ^j)).map ft).map res=R.map (S^j)) ∧
 ∀ j:ℕ,Module.finrank ℂ R≤j →
   ((P.map (δ^j)).map ft).map res=R.map (S^Module.finrank ℂ R)) ∧
(∀ (F E:Type) [Field F] [AddCommGroup E] [Module F E]
 (π:F) (C U:Set E) (k d:ℕ),
 (fun X:E => π • X) '' C⊆C →
 (fun X:E => π^k • X) '' C⊆U →
 (fun X:E => π^(k+d) • X) '' C⊆U) ∧
(∀ (F E:Type) [Field F] [AddCommGroup E] [Module F E]
 (br:E →ₗ[F] E →ₗ[F] E) (B:E →ₗ[F] E →ₗ[F] F)
 (ω:E → E →ₗ[F] E →ₗ[F] F),
 (∀ Z A C,ω Z (br A Z) (br C Z)=B Z (br A C)) →
 ∀ (u:F) (Z A C:E),
 ω (u • Z) (u • br A Z) (u • br C Z)=u*ω Z (br A Z) (br C Z)) ∧
(∀ (F O P I K:Type) [NontriviallyNormedField F] [CompleteSpace F]
 [ProperSpace F] [SecondCountableTopology F]
 [TopologicalSpace O] [T2Space O] [SecondCountableTopology O]
 [MeasurableSpace O] [BorelSpace O]
 [TopologicalSpace P] [T2Space P] [SecondCountableTopology P]
 [MeasurableSpace P] [BorelSpace P] (m:ℕ),
 let V:=Fin (m+m) → F
 letI : MeasurableSpace V:=borel V
 letI : BorelSpace V:=⟨rfl⟩
 let pair:=fun (σ:Equiv.Perm (Fin (m+m))) (i:Fin m) =>
   (σ (Fin.castAdd m i),σ (Fin.natAdd m i))
 let mm:=Finset.univ.filter (fun σ:Equiv.Perm (Fin (m+m)) =>
   (∀ i,(pair σ i).1<(pair σ i).2) ∧ StrictMono (fun i => (pair σ i).1))
 let pf:=fun A:Matrix (Fin (m+m)) (Fin (m+m)) F =>
   (-1:F)^(m*(m-1)/2)*∑ σ∈mm,(((Equiv.Perm.sign σ:ℤˣ):ℤ):F)*
     ∏ i,A (pair σ i).1 (pair σ i).2
 ∀ (u:F) (c:I → OpenPartialHomeomorph V O)
 (d:K → OpenPartialHomeomorph V P) (s:O ≃ₜ P)
 (J:I → V → Matrix (Fin (m+m)) (Fin (m+m)) F)
 (H:K → V → Matrix (Fin (m+m)) (Fin (m+m)) F)
 (ν:MeasureTheory.Measure V) [ν.IsAddHaarMeasure]
 (μO:MeasureTheory.Measure O) (μP:MeasureTheory.Measure P),
 u≠0 → (∀ z:O,∃ i,z∈(c i).target) → (∀ z:P,∃ j,z∈(d j).target) →
 (∀ i a b,ContinuousOn (fun x => J i x a b) (c i).source) →
 (∀ j a b,ContinuousOn (fun x => H j x a b) (d j).source) →
 (∀ i x,x∈(c i).source → (∀ a,J i x a a=0) ∧
   (∀ a b,J i x a b= -J i x b a) ∧ Matrix.det (J i x)≠0) →
 (∀ j x,x∈(d j).source → (∀ a,H j x a a=0) ∧
   (∀ a b,H j x a b= -H j x b a) ∧ Matrix.det (H j x)≠0) →
 (∀ (A:V ≃L[F] V) (B:Set V),MeasurableSet B →
   ν (A '' B)=ENNReal.ofReal ‖LinearMap.det A.toLinearMap‖*ν B) →
 (∀ i B,MeasurableSet B → B⊆(c i).source →
   μO (c i '' B)=∫⁻ x in B,ENNReal.ofReal ‖pf (J i x)‖ ∂ν) →
 (∀ j B,MeasurableSet B → B⊆(d j).source →
   μP (d j '' B)=∫⁻ x in B,ENNReal.ofReal ‖pf (H j x)‖ ∂ν) →
 (∀ i j x,x∈(c i).source → s (c i x)∈(d j).target →
   ∃ A:V ≃L[F] V,
     HasStrictFDerivAt ((d j).symm ∘ s ∘ c i) A.toContinuousLinearMap x ∧
     (LinearMap.toMatrix' A.toLinearMap).transpose*
       H j ((d j).symm (s (c i x)))*(LinearMap.toMatrix' A.toLinearMap)=u • J i x) →
 MeasureTheory.Measure.map s μO=ENNReal.ofReal (‖u‖^(-(m:ℤ))) • μP) ∧
(∀ (I:Type) [Fintype I] (σ:Equiv.Perm I),
 ∃ b:ℕ,0<b ∧ ∀ i,(σ^b) i=i) ∧
(∀ (F:Type) [NontriviallyNormedField F] (n:ℕ),
 let E:=Fin n → F
 letI : MeasurableSpace E:=borel E
 letI : BorelSpace E:=⟨rfl⟩
 ∀ (a:F) (j:ℕ) (ν μ:MeasureTheory.Measure E) [ν.IsAddHaarMeasure]
 (B:E →ₗ[F] E →ₗ[F] F) (ψ:F → ℂ)
 (T:Submodule ℂ (LocallyConstant E ℂ)) (ft δ:T ≃ₗ[ℂ] T),
 a≠0 →
 (∀ f,f∈T ↔ HasCompactSupport (f:E → ℂ)) →
 (∀ f x,(δ f).val x=f.val (a • x)) →
 (∀ f x,(ft f).val x=∫ y,f.val y*ψ (B x y) ∂ν) →
 (∀ h:E → ℂ,MeasureTheory.Integrable h ν →
   (∫ x,h (a • x) ∂ν)=(‖a‖^(-(n:ℤ)):ℂ)*(∫ x,h x ∂ν)) →
 (∀ f,MeasureTheory.Integrable (fun x => (ft f).val x) μ) →
 (∀ (f:T) (x:E),MeasureTheory.Integrable (fun y => f.val y*ψ (B x y)) ν) →
 MeasureTheory.Measure.map (fun x:E => a • x) μ=
   ENNReal.ofReal (‖a‖^(-(j:ℤ))) • μ →
 ∀ f,(‖a‖^(-(n:ℤ)):ℂ)*(∫ x,(ft (δ.symm f)).val x ∂μ)=
   (‖a‖^(-(j:ℤ)):ℂ)*(∫ x,(ft f).val x ∂μ)) ∧
(∀ (I V:Type) [Fintype I] [AddCommGroup V] [Module ℂ V]
 (S:V →ₗ[ℂ] V) (v:I → V) (d:I → ℕ) (q:ℝ) (b:ℕ),
 let ev:=fun j:ℕ => (q:ℂ)^(b*j)
 1<q → 0<b → (∀ i,S (v i)=ev (d i) • v i) →
 ∀ (c:I → ℂ) (j:ℕ),j∈Finset.univ.image d →
 let p:Polynomial ℂ:=∏ k∈(Finset.univ.image d).erase j,
   Polynomial.C ((ev j-ev k)⁻¹)*(Polynomial.X-Polynomial.C (ev k))
 (Polynomial.eval₂ (algebraMap ℂ (Module.End ℂ V)) S p) (∑ i,c i • v i)=
   ∑ i,if d i=j then c i • v i else 0) ∧
(∀ (X:Type) [TopologicalSpace X] [MeasurableSpace X]
 (r:ℕ) (Ω D:Set X) (ν:MeasureTheory.Measure X)
 (T:Submodule ℂ (LocallyConstant X ℂ)) (f:Fin r → X → ℂ)
 (θ:Fin r → T →ₗ[ℂ] ℂ),
 (∀ φ,φ∈T ↔ HasCompactSupport (φ:X → ℂ) ∧ tsupport (φ:X → ℂ)⊆Ω) →
 ν D=0 → (∀ i,ContinuousOn (f i) (Ω\D)) →
 (∀ i (φ:T),MeasureTheory.Integrable (fun x => f i x*φ.val x) ν) →
 (∀ i φ,θ i φ=∫ x,f i x*φ.val x ∂ν) → LinearIndependent ℂ θ →
 ∃ x:Fin r → X,(∀ a,x a∈Ω\D) ∧
   Matrix.det (fun a i => f i (x a))≠0 ∧
   ∀ c:Fin r → ℂ,∀ i,
     c i=∑ a,((fun a i => f i (x a)):Matrix (Fin r) (Fin r) ℂ)⁻¹ i a*(∑ j,c j*f j (x a))) ∧
(∀ (R:Type) [AddCommGroup R] [Module ℂ R] [FiniteDimensional ℂ R]
 (n:ℕ) (ev:R →ₗ[ℂ] (Fin n → ℂ)),
 Function.Injective ev → Module.finrank ℂ R≤n))) := by
  intro h
  exact H43.counter h.2.2.2.2.2.2.2.2.1
