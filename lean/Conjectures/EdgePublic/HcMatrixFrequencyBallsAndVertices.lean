import Conjectures.EdgePublic.HcMatrixFrequencyBallsAndVertices.Bound
import Conjectures.EdgePublic.HcMatrixFrequencyBallsAndVertices.Char
import Conjectures.EdgePublic.HcMatrixFrequencyBallsAndVertices.Down
import Conjectures.EdgePublic.HcMatrixFrequencyBallsAndVertices.Endo
import Conjectures.EdgePublic.HcMatrixFrequencyBallsAndVertices.Height
import Conjectures.EdgePublic.HcMatrixFrequencyBallsAndVertices.Kernel
import Conjectures.EdgePublic.HcMatrixFrequencyBallsAndVertices.One
import Conjectures.EdgePublic.HcMatrixFrequencyBallsAndVertices.Stable

theorem Conjectures.EdgePublic.HcMatrixFrequencyBallsAndVertices : (by
  classical
  exact ((∀ (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [ProperSpace F]
 [MeasurableSpace F] [BorelSpace F] (a : ℕ) (π : F) (ψ : F → ℂ),
 0<a → 0<‖π‖ → ‖π‖<1 → (∀ x : F, x ≠ 0 → ∃ k : ℤ, ‖x‖=‖π‖^k) →
 IsLocallyConstant ψ → ψ 0=1 → (∀ x y, ψ (x+y)=ψ x*ψ y) →
 (∀ x, ‖x‖≤1 → ψ x=1) → (∃ x, ‖x‖≤‖π‖⁻¹ ∧ ψ x≠1) →
 let M := Matrix (Fin a) (Fin a) F
 letI : MeasurableSpace M := borel M
 letI : BorelSpace M := ⟨rfl⟩
 let D := fun X : M => (Matrix.charpoly (fun ij kl : Fin a × Fin a =>
    X ij.1 kl.1*(if kl.2=ij.2 then 1 else 0)-
    (if ij.1=kl.1 then 1 else 0)*X kl.2 ij.2)).coeff a
 let LC := LocallyConstant M ℂ
 let test := fun f : LC => HasCompactSupport (f : M → ℂ)
 ∀ (μ : MeasureTheory.Measure M) [μ.IsAddHaarMeasure] (ft : LC → LC),
 (∀ f, test f → test (ft f) ∧ ∀ Z, ft f Z=∫ X, f X*ψ (Matrix.trace (Z*X)) ∂μ) →
 (∀ f, test f → ∀ X, ft (ft f) X=f (-X)) →
 let allowed := fun (B:ℝ) (W:LC →ₗ[ℂ] ℂ) =>
   (∀ f, test f → (∀ Z:M, (∀ i≤a, ‖Z.charpoly.coeff i‖≤B) → f Z=0) → W f=0) ∧
   ∀ f g : LC, test f → test g → ∀ h : Mˣ,
     (∀ Z, g Z=f ((h:M)*Z*(↑h⁻¹:M))) → W g=W f
 let admissible := {ε:ℝ | 0<ε ∧ ∀ B:ℝ, 0≤B → ∀ K:Set M, IsCompact K →
   ∃ (c:ℕ) (V:Submodule ℂ (K → ℂ)), 0<c ∧ Module.Finite ℂ V ∧
   ∀ W : LC →ₗ[ℂ] ℂ, allowed B W → ∃ θ:M → ℂ,
     (fun x:K => θ x.val)∈V ∧ (∀ x, D x=0 → θ x=0) ∧
     (∀ S:Set M, IsCompact S → MeasureTheory.IntegrableOn θ S μ ∧
       MeasureTheory.IntegrableOn (fun x => ‖θ x‖^(1+ε)) S μ) ∧
     (∀ f, test f → W (ft f)=∫ x, f x*θ x ∂μ) ∧
     (∀ x, D x≠0 → ∃ U:Set M, IsOpen U ∧ x∈U ∧ ∀ y∈U, θ y=θ x) ∧
     ∀ n:ℕ, ∀ x∈K, ‖π‖^n≤‖D x‖ → ∀ y:M,
       (∀ i j, ‖y i j-x i j‖≤‖π‖^(c*(n+1))) → θ y=θ x}
 (a=1 → admissible={ε : ℝ | 0<ε}) ∧
 (∀ ε∈admissible, ∀ δ:ℝ, 0<δ → δ≤ε → δ∈admissible) ∧
 (admissible.Nonempty → ∃ n:ℕ, 0<n ∧ (1/(n:ℝ))∈admissible)) ∧
(∀ (F : Type*) [Field F] (a : ℕ),
 let M := Matrix (Fin a) (Fin a) F
 let ad := fun X : M => fun ij kl : Fin a × Fin a =>
   X ij.1 kl.1*(if kl.2=ij.2 then 1 else 0)-
   (if ij.1=kl.1 then 1 else 0)*X kl.2 ij.2
 let D := fun X : M => (Matrix.charpoly (ad X)).coeff a
 (∀ X : M, X≠0 → ∃ Y : M, Matrix.trace (X*Y)≠0) ∧
 (a=1 → ∀ X, D X=1)) ∧
(∀ (F : Type*) [NontriviallyNormedField F]
 (ψ : F → ℂ) (χ : F → LocallyConstant F ℂ),
 ψ 0=1 → (∀ x y, ψ (x+y)=ψ x*ψ y) →
 (∀ x z, χ x z=ψ (z*x)) →
 ∀ (K C : Set F), IsCompact K → IsCompact C →
 ∃ (L : AddSubgroup F) (V : Submodule ℂ (C → ℂ)),
 IsOpen (L : Set F) ∧ Module.Finite ℂ V ∧
 ∀ W : LocallyConstant F ℂ →ₗ[ℂ] ℂ,
 (∀ f, (∀ z∈K, f z=0) → W f=0) →
 IsLocallyConstant (fun x => W (χ x)) ∧
 (∀ x l, l∈L → W (χ (x+l))=W (χ x)) ∧
 (fun x : C => W (χ x.val))∈V ∧
 ∃ B : ℝ, ∀ x∈C, ‖W (χ x)‖≤B) ∧
(∀ (F : Type*) [NontriviallyNormedField F] [IsUltrametricDist F]
 [ProperSpace F] (O : Subring F) (π : F),
 (∀ x, x∈O ↔ ‖x‖≤1) → 0<‖π‖ → ‖π‖<1 →
 (∀ x:F, x≠0 → ∃ k:ℤ, ‖x‖=‖π‖^k) →
 ∀ a : ℕ, 0<a →
 let M := Matrix (Fin a) (Fin a) F
 let lat := fun B:Mˣ => Submodule.span O
   {v : Fin a → F | ∃ i, v=fun j => (B:M) j i}
 let endo := fun B:Mˣ => {Z:M | ∀ v∈lat B, Z.mulVec v∈lat B}
 (∀ (Z : M) (m : ℕ) (B : Mˣ),
   (∀ k<a, ((π^m • Z).charpoly.coeff k)∈O) →
   let T := π^m • Z
   let L := ⨆ i : Fin a,
     Submodule.map ((Matrix.mulVecLin (T^i.val)).restrictScalars O) (lat B)
   (∀ v∈L, T.mulVec v∈L) ∧ ∃ A:Mˣ, L=lat A) ∧
 (∀ S : Set M,
   (∃ C:ℝ, ∀ Z∈S, ∀ k≤a, ‖Z.charpoly.coeff k‖≤C) ↔
   ∃ K:Set M, IsCompact K ∧ ∀ Z∈S, ∃ A:Mˣ, (↑A⁻¹:M)*Z*(A:M)∈K) ∧
 (∀ (C : ℝ), ∃ m:ℕ, ∀ Z:M,
   (∀ k≤a, ‖Z.charpoly.coeff k‖≤C) →
   ∃ A:Mˣ, ∀ i j, ‖((↑A⁻¹:M)*Z*(A:M)) i j‖≤‖π‖^(-(m:ℤ))) ∧
 (∀ A B:Mˣ, endo A=endo B ↔ ∃ c:F, c≠0 ∧
   lat B=Submodule.map ((c • (LinearMap.id : (Fin a → F) →ₗ[F] (Fin a → F))).restrictScalars O) (lat A)) ∧
 ∀ (B:Mˣ) (y:Fin a → ℤ) (m:ℕ),
 let L := Submodule.span O {v : Fin a → F | ∃ i,
   v=fun j => π^(-y i)*(B:M) j i}
 ∀ Z:M,
 ((∀ v∈L, (π^m • Z).mulVec v∈L) ↔
 ∀ i j, ‖((↑B⁻¹:M)*Z*(B:M)) i j‖*‖π‖^(y i-y j)≤‖π‖^(-(m:ℤ)))) ∧
(∀ (a : ℕ) (o : Fin a),
 let h := fun y : Fin a → ℤ => ∑ i, ∑ j, ((y i-y j : ℤ):ℝ)^2
 let φ := fun x : ℝ =>
   (1-(x-(⌊x⌋:ℝ)))*(⌊x⌋:ℝ)^2+(x-(⌊x⌋:ℝ))*((⌊x⌋:ℝ)+1)^2
 (∀ y, (∑ i, ∑ j, φ ((y i-y j:ℤ):ℝ))=h y) ∧
 (∀ y c, h (fun i => y i+c)=h y) ∧
 (∀ y, h y=0 ↔ ∀ i j, y i=y j) ∧
 ∀ H:ℝ, {y : Fin a → ℤ | y o=0 ∧ h y≤H}.Finite))) := by
  classical
  refine ⟨?_, MFreq.trace, MFreq.char, ?_, MFreq.height⟩
  · intro F _ _ _ _ _ a π ψ ha hp hp' hd hψ hz hadd ht hn M D LC test μ _ ft hft hinv allowed admissible
    exact ⟨MFreq.one_adm (@MFreq.kernel) F a π ψ ha hp hp' hd hψ hz hadd ht hn μ ft hft hinv,
      MFreq.down F a π ψ ha hp hp' hd hψ hz hadd ht hn μ ft hft hinv⟩
  · intro F _ _ _ O π hO hp hp' hd a ha M lat endo
    have hs := MFreq.stable F O π hO hp hp' hd a ha
    have he := MFreq.endo F O π hO hp hp' hd a ha
    have hb := MFreq.bound F O π hO hp hp' hd a ha hs he.2
    exact ⟨hs, hb.1, hb.2, he⟩
