import Conjectures.EdgePublic.HcRegularPairGradedLattices.Core
import Conjectures.EdgePublic.HcRegularPairGradedLattices.Bruhat
import Conjectures.EdgePublic.HcRegularPairGradedLattices.Grade
import Conjectures.EdgePublic.HcRegularPairGradedLattices.Pair
import Conjectures.EdgePublic.HcRegularPairGradedLattices.Limit

theorem Conjectures.EdgePublic.HcRegularPairGradedLattices : (by
  classical
  exact ((∀ (W:Type) [Group W] (r:ℕ) (a:Finset (Fin r → ℤ))
  (w:W →* ((Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ))) (l:W → ℕ),
  (∀ x∈a,∀ i,0≤x i) →
  (∀ g,l g=(a.filter (fun x => ∃ i,w g x i<0)).card) →
  (∀ g,l g=0 → g=1) →
  ∀ g,(∀ i j,0≤w g (Pi.single i 1) j) → g=1) ∧
 (∀ (F G W E R:Type) [Field F] [IsAlgClosed F] [Group G] [Group W]
  [AddCommGroup E] [Module F E] [CommRing R] [Algebra F R] [Algebra.FiniteType F R]
  (A:G →* (E ≃ₗ[F] E)) (br:E →ₗ[F] E →ₗ[F] E) (e:E)
  (B:Subgroup G) (q b:Submodule F E) (dot:W → G)
  (r:ℕ) (w:W →* ((Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)))
  (pos:Fin r → E →ₗ[F] F) (pt:G → R →ₐ[F] F) (J:Ideal R)
  (f:(E →ₗ[F] F) → R) (D:E → R →ₗ[F] F),
  let L:=Ideal.span (Set.range f)
  (∀ g,∃ h∈B,∃ k∈B,∃ t,g=h*dot t*k) → dot 1=1 → e∈q →
  (∀ h∈B,∀ y∈q,A h y∈q) → (∀ h∈B,∀ i,pos i (A h e)≠0) →
  (∀ t,(∀ i j,0≤w t (Pi.single i 1) j) → t=1) →
  (∀ t i j,w t (Pi.single i 1) j<0 →
    ∃ m:E →ₗ[F] F,(∀ y∈q,m y=0) ∧
    ∃ c:F,c≠0 ∧ ∀ y,m (A (dot t) y)=c*pos i y) →
  Function.Surjective pt → Algebra.Smooth F (R ⧸ L) →
  (∀ h∈B,∀ x∈J,pt h x=0) →
  (∀ g v,pt g (f v)=v (A g e-e)) →
  (∀ z x y,D z (x*y)=pt 1 x*D z y+pt 1 y*D z x) →
  (∀ z v,D z (f v)=v (br z e)) →
  (∀ z,(∀ x∈J,D z x=0) → z∈b) →
  (∀ g,A g e∈q → g∈B) ∧ (∀ g,A g e=e → g∈B) ∧
  J≤L ∧ LinearMap.ker (br.flip e)≤b) ∧
 (∀ (F E:Type) [NontriviallyNormedField F] [IsUltrametricDist F]
  [AddCommGroup E] [Module F E] [FiniteDimensional F E]
  (br:E →ₗ[F] E →ₗ[F] E) (B:E →ₗ[F] E →ₗ[F] F)
  (e:E) (N b:Submodule F E) (L:ℤ → Submodule F E)
  (r:ℕ) (v:Module.Basis (Fin r) F N) (h:Fin r → ℤ),
  let z:=LinearMap.ker (br.flip e)
  let ω:=fun x y => B e (br x y)
  IsCompl N b → z≤b → (∀ x,br x x=0) →
  e∈L (-1) → iSupIndep L →
  (∀ x y z,B (br x y) z=B x (br y z)) →
  (∀ x,(∀ y,B x y=0) → x=0) →
  (∀ i,0<h i ∧ (v i).val∈L (h i)) →
  (∀ i j,∀ x∈L i,∀ y∈L j,br x y∈L (i+j)) →
  (∀ j:ℤ,j≠1 → ∀ x∈L j,B e x=0) →
  b=⨆ j:{j:ℤ // j≤0},L j.val →
  (∀ x∈N,∀ y∈N,ω x y=0) ∧ (∀ x∈b,∀ y∈b,ω x y=0) ∧
  (∀ x,(∀ y,ω x y=0) ↔ x∈z) ∧ Module.finrank F (LinearMap.range (br.flip e))=2*r ∧
  z=(⨆ i:ℤ,z⊓L i) ∧ (∃ n:ℕ,∃ d:Module.Basis (Fin n) F z,∀ i,∃ j,(d i).val∈L j) ∧
  ∃ (u:Fin r → E) (H:Submodule F E),
   (∀ i,u i∈L (1-h i)) ∧ (∀ i j,ω (v i) (u j)=if i=j then 1 else 0) ∧
   H=Submodule.span F (Set.range u) ∧ H⊔z=b ∧ Disjoint H z ∧
   (∀ x∈H,(∀ y∈N,ω y x=0) → x=0) ∧
   ∀ a:Fin r → F,((∀ d:Fin r → F,(∀ i,‖d i‖≤1) →
     ‖ω (∑ i,d i • (v i).val) (∑ i,a i • u i)‖≤1) ↔ ∀ i,‖a i‖≤1)) ∧
 ∀ (F E G I:Type) [NontriviallyNormedField F] [NormedAddCommGroup E] [NormedSpace F E]
 [Group G] [Fintype I] [DecidableEq I] (O:I → Set E) (i:I) (e:E)
 (ad:G →* (E ≃ₗ[F] E)) (d:Fˣ →* G) (π:Fˣ)
 (dim:I → ℕ) (r c:ℕ) (q:ℝ) (a:I → ℂ) (rank:ℕ → ℕ)
 (σ:ℕ → Equiv.Perm I) (mass:ℕ → I → ℝ) (L:Set E),
 (∀ j k,j≠k → Disjoint (O j) (O k)) →
 (∀ j k,j≠k → (O j∩closure (O k)).Nonempty → dim j<dim k) →
 e∈O i → dim i=2*r → (∀ j,dim j≤2*r) →
 (∀ g,ad g e∈O i) → (∀ t:Fˣ,ad (d t) e=(t:F)^(-2:ℤ) • e) →
 ‖(π:F)‖<1 → 1<q → IsCompact L →
 (∀ s:ℕ,∀ j,O (σ s j)=(fun x:E => (π:F)^(2*s) • x) '' O j) →
 (∀ s:ℕ,∀ j,mass s j≠0 → ∃ x∈L,e+(π:F)^(s-c) • x∈O j) →
 (∃ k,∀ s≥k,mass s i=q^(-(((s-c)*dim i:ℕ):ℝ)) ∧
  (rank s:ℂ)=∑ j,a j*(q^(s*dim j):ℝ)*mass s (σ s j)) →
 (∀ j,j≠i → e∉closure (O j)) ∧
 (∀ s:ℕ,σ s i=i ∧ (π:F)^(2*s) • e∈O i) ∧
 ∃ k,∀ s≥k,(rank s:ℂ)=a i*(q^(c*dim i):ℝ) ∧ (a i=0 → rank s=0))) := by
  classical
  refine ⟨?_,RegPair.bruhat,?_,RegPair.limit⟩
  · intro W _ r a w l ha hl hz g hg
    apply hz
    rw [hl,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
    intro x hx
    rintro ⟨j,hj⟩
    have hsum : x = ∑ i : Fin r, x i • (Pi.single i 1 : Fin r → ℤ) := by
      ext k
      simp [Finset.sum_apply,Pi.single_apply]
    apply hj.not_ge
    rw [hsum,map_sum,Finset.sum_apply]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (ha _ hx i) (hg i j)
  · intro F E _ _ _ _ _ br B e N b L r v h z ω hc hz hal he hind hi hnd hv hg hb hh
    obtain ⟨hn,hiB,crit,hd,dual⟩ :=
      RegPair.core F E br B e N b L r v h hc hz hal he hind hi hnd hv hg hb hh
    obtain ⟨hs,hbasis⟩ := RegPair.grade F E br B e N b L r v h hc hz hal he hind hi hnd hv hg hb hh
    exact ⟨hn,hiB,crit,hd,hs,hbasis,
      RegPair.pair F E br B e N b L r v h hc hz hal he hind hi hnd hv hg hb hh hn hiB crit dual⟩
