import Conjectures.EdgePublic.HcUnipotentNilpotentTraceChart.Weights
import Conjectures.EdgePublic.HcUnipotentNilpotentTraceChart.Tri
import Conjectures.EdgePublic.HcUnipotentNilpotentTraceChart.Inv
import Conjectures.EdgePublic.HcUnipotentNilpotentTraceChart.Glue
import Conjectures.EdgePublic.HcUnipotentNilpotentTraceChart.Contract

theorem Conjectures.EdgePublic.HcUnipotentNilpotentTraceChart : (by
  classical
  exact ((∀ (K E G I:Type) [Field K] [Infinite K] [AddCommGroup E] [Module K E] [Group G]
 (n m d a:ℕ) (s:Fin n ↪ Fin m)
 (ρ:G →* (Matrix (Fin a) (Fin a) K)ˣ) (p:Matrix (Fin a) (Fin a) K →ₗ[K] E)
 (U:I → Subgroup G) (L:I → Submodule K E)
 (u:I → I → (Fin n → K) → G) (e:I → I → (Fin m → K) ≃ₗ[K] E)
 (P:I → I → Fin m → MvPolynomial (Fin n) K)
 (β:I → I → Fin n → Fin d → ℤ) (α:I → I → Fin m → Fin d → ℤ)
 (η:I → I → Fin d → ℤ) (S:I → I → Finset (Fin n)),
 let θ:=fun g:G => p ((ρ g:Matrix (Fin a) (Fin a) K)-1)
 let χ:=fun (w:Fin d → ℤ) (t:Fin d → Kˣ) => ∏ z,(t z:K)^(w z)
 let face:=fun A:Finset (Fin n) => {x:Fin n → K | ∀ i,i∉A → x i=0}
 let emb:=fun x:Fin n → K => fun j:Fin m => ∑ i,if s i=j then x i else 0
 let pos:=fun b c x => e b c (emb x)
 let f:=fun b c x => fun i:Fin n => MvPolynomial.eval x (P b c (s i))
 let closed:=fun b c A => ∀ (q:Fin n →₀ ℕ) (i:Fin n),
   (∀ j,q j≠0 → j∈A) → (∀ z,∑ j,(q j:ℤ)*β b c j z=β b c i z) → i∈A
 (∀ b c,Function.Injective (u b c) ∧ Set.range (u b c)=(U b:Set G)) →
 (∀ b c,Set.range (pos b c)=(L b:Set E)) →
 (∀ b c i,α b c (s i)=β b c i ∧ 0<∑ z,β b c i z*η b c z) →
 (∀ b c i j,i<j → (∑ z,β b c i z*η b c z)≤∑ z,β b c j z*η b c z) →
 (∀ b c j,j∉Set.range s → (∑ z,α b c j z*η b c z)≤0) →
 (∀ b c j,(P b c j).coeff 0=0) →
 (∀ b c j i,(P b c j).coeff (Finsupp.single i 1)=if s i=j then 1 else 0) →
 (∀ b c (t:Fin d → Kˣ) (x:Fin n → K) j,
   MvPolynomial.eval (fun i => χ (β b c i) t*x i) (P b c j)=
     χ (α b c j) t*MvPolynomial.eval x (P b c j)) →
 (∀ b c x,θ (u b c x)=e b c (fun j => MvPolynomial.eval x (P b c j))) →
 (∀ b c,closed b c (S b c)) →
 (∀ b c,u b c '' face (S b c)=(U b:Set G)∩U c ∧
   pos b c '' face (S b c)=(L b:Set E)∩L c) →
 (∀ b c j,j∉Set.range s → P b c j=0) ∧
 (∀ b c j (q:Fin n →₀ ℕ),(P b c j).coeff q≠0 →
   ∀ z,∑ i,(q i:ℤ)*β b c i z=α b c j z) ∧
 (∀ b c,∃ Q:∀ i:Fin n,MvPolynomial (Fin i.val) K,∀ i,
   P b c (s i)=MvPolynomial.X i+MvPolynomial.rename
     (fun j:Fin i.val => (⟨j.val,lt_trans j.isLt i.isLt⟩:Fin n)) (Q i)) ∧
 (∀ b c,∃ Q:Fin n → MvPolynomial (Fin n) K,∀ x:Fin n → K,
   (∀ i,MvPolynomial.eval (f b c x) (Q i)=x i) ∧
   f b c (fun i => MvPolynomial.eval x (Q i))=x) ∧
 (∀ b X,X∈L b → ∃! g:U b,θ g.val=X) ∧
 (∀ b c A,closed b c A → Set.BijOn (f b c) (face A) (face A)) ∧
 (∀ b c X,X∈(L b:Set E)∩L c →
   ∃! g:{g:G // g∈(U b:Set G)∩U c},θ g.val=X) ∧
 ∃ γ:(⋃ b,(L b:Set E)) → G,
 (∀ X,γ X∈⋃ b,(U b:Set G)) ∧ (∀ X,θ (γ X)=X.val) ∧
 (∀ X g,g∈⋃ b,(U b:Set G) → θ g=X.val → g=γ X) ∧
 ∀ b c A,closed b c A → ∀ x∈face A,
   ∃! g:{g:G // g∈u b c '' face A},θ g.val=pos b c x) ∧
∀ (F E G A:Type) [NontriviallyNormedField F] [NormedAddCommGroup E]
 [NormedSpace F E] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
 (a b:ℕ) (σ:G →* (Matrix (Fin b) (Fin b) F)ˣ)
 (ρ:G →* (Matrix (Fin a) (Fin a) F)ˣ)
 (D:E →ₗ[F] Matrix (Fin b) (Fin b) F) (p:Matrix (Fin a) (Fin a) F →ₗ[F] E)
 (ad:G →* (E ≃L[F] E)) (co:A → Fˣ →* G)
 (pos:A → Submodule F E) (Un:A → Subgroup G)
 (h:∀ l,pos l → G) (γ Γ:OpenPartialHomeomorph E G),
 let θ:=fun g:G => p ((ρ g:Matrix (Fin a) (Fin a) F)-1)
 let U:={g:G | IsNilpotent ((σ g:Matrix (Fin b) (Fin b) F)-1)}
 let N:={X:E | IsNilpotent (D X)}
 let z:=Filter.comap (fun t:Fˣ => (t:F)) (nhds (0:F))
 Function.Injective σ → Function.Injective D →
 (∀ g∈U,θ g∈N) → Set.InjOn θ U →
 (∀ l,Continuous (h l) ∧ h l 0=1) →
 (∀ l (X:pos l),h l X∈Un l ∧ θ (h l X)=X.val) →
 (∀ l,(Un l:Set G)⊆U) →
 (∀ l g,g∈Un l ↔ Filter.Tendsto (fun t:Fˣ => co l t*g*(co l t)⁻¹)
   z (nhds 1)) →
 (∀ l t X,X∈pos l → ad (co l t) X∈pos l) →
 (∀ X∈N,∃ l,X∈pos l ∧ Filter.Tendsto (fun t:Fˣ => ad (co l t) X)
   z (nhds 0)) →
 (∀ l t g,θ (co l t*g*(co l t)⁻¹)=ad (co l t) (θ g)) →
 0∈γ.source → γ 0=1 → γ.source⊆Γ.source →
 (∀ X∈γ.source,θ (γ X)=X ∧ Γ X=γ X) →
 (∀ g∈γ.target,γ (θ g)=g) →
 (∀ l t X,ad (co l t) X∈Γ.source ↔ X∈Γ.source) →
 (∀ l t X,X∈Γ.source → Γ (ad (co l t) X)=co l t*Γ X*(co l t)⁻¹) →
 (∀ g∈U,∃ l,Filter.Tendsto (fun t:Fˣ => co l t*g*(co l t)⁻¹)
   z (nhds 1)) ∧
 (∀ X∈N,X∈Γ.source ∧ Γ X∈U ∧ θ (Γ X)=X ∧
   ∀ g∈U,θ g=X → g=Γ X) ∧
 ∀ l (X:pos l),Γ X.val=h l X)) := by
  classical
  refine ⟨?_,NilChart.contract⟩
  intro K E G I _ _ _ _ _ n m d a s ρ p U L u e P β α η S θ χ face emb pos f closed
    hu hl hp hsort hn h0 h1 he hθ hS hface
  have hw (b c:I) (j:Fin m) := NilChart.weights (P b c j) (β b c) (α b c j)
    (fun t x => he b c t x j)
  have tri (b c:I) := NilChart.triangular s (P b c) (β b c) (α b c) (η b c)
    (hp b c) (hsort b c) (hn b c) (h0 b c) (h1 b c) (hw b c)
  have hinv (b c:I) := NilChart.inverse (fun i => P b c (s i)) (tri b c).2
  have bij (b c:I) (A:Finset (Fin n)) (hA:closed b c A) :
      Set.BijOn (f b c) (face A) (face A) := by
    apply (hinv b c).2 A
    intro x hx i hi
    change MvPolynomial.eval x (P b c (s i)) = 0
    rw [MvPolynomial.eval_eq']
    apply Finset.sum_eq_zero
    intro q hq
    have hex : ∃ j, q j ≠ 0 ∧ j ∉ A := by
      by_contra! hh
      apply hi
      refine hA q i hh (fun z => ?_)
      rw [hw b c (s i) q (MvPolynomial.mem_support_iff.mp hq) z, (hp b c i).1]
    obtain ⟨j,hj,hjA⟩ := hex
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) ?_)
    rw [hx j hjA,zero_pow hj]
  have hf (b c:I) (x:Fin n → K) : θ (u b c x) = pos b c (f b c x) := by
    rw [hθ]
    apply congrArg (e b c)
    funext j
    by_cases hj : j ∈ Set.range s
    · obtain ⟨i,rfl⟩ := hj
      simp [emb,s.injective.eq_iff,f]
    · have hne : ∀ i, s i ≠ j := fun i h => hj ⟨i,h⟩
      simp [emb, hne, (tri b c).1 j hj]
  obtain ⟨one,two,glue⟩ := NilChart.core s θ U L u e S f closed hu hl hf
    (fun _ _ _ i _ _ => Finset.mem_univ i) hS hface bij
  exact ⟨fun b c => (tri b c).1,hw,fun b c => (tri b c).2,fun b c => (hinv b c).1,one,bij,two,glue⟩
