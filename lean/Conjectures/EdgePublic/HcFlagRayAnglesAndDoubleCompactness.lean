import Conjectures.EdgePublic.HcFlagRayAnglesAndDoubleCompactness.Compare
import Conjectures.EdgePublic.HcFlagRayAnglesAndDoubleCompactness.Limit
import Conjectures.EdgePublic.HcFlagRayAnglesAndDoubleCompactness.Rays
import Conjectures.EdgePublic.HcFlagRayAnglesAndDoubleCompactness.Escape
import Conjectures.EdgePublic.HcFlagRayAnglesAndDoubleCompactness.Geo
import Conjectures.EdgePublic.HcFlagRayAnglesAndDoubleCompactness.Avoid
import Conjectures.EdgePublic.HcFlagRayAnglesAndDoubleCompactness.Cancel

theorem Conjectures.EdgePublic.HcFlagRayAnglesAndDoubleCompactness : (by
  classical
  exact ((∀ (X:Type*) [MetricSpace X] (O:X) (A B:ℝ → X),
 A 0=O → B 0=O →
 (∀ s:ℝ, 0≤ s → dist O (A s)=s*dist O (A 1) ∧ dist O (B s)=s*dist O (B 1)) →
 (∀ s t:ℝ, 0≤ s → 0≤t → t≤1 → ∀ z:X,
   dist (A (t*s)) z^2≤(1-t)*dist O z^2+t*dist (A s) z^2-t*(1-t)*dist O (A s)^2) →
 (∀ s t:ℝ, 0≤ s → 0≤t → t≤1 → ∀ z:X,
   dist (B (t*s)) z^2≤(1-t)*dist O z^2+t*dist (B s) z^2-t*(1-t)*dist O (B s)^2) →
 ∀ s:ℝ, 1≤ s → dist (A 1) (B 1)≤dist (A s) (B s)/s) ∧
(∀ (F:Type*) [NontriviallyNormedField F] [IsUltrametricDist F] (a:ℕ) (π:F),
 0<‖π‖ → ‖π‖<1 →
 let M := Matrix (Fin a) (Fin a) F
 let normAt := fun (A:Mˣ) (y:Fin a → ℝ) (v:Fin a → F) =>
   ‖fun i => ‖((↑A⁻¹:M).mulVec v) i‖*‖π‖^(y i)‖
 ∀ (A B:Mˣ) (w z:Fin a → ℤ),
 (∀ k:ℤ, Submodule.span F {v | ∃ i,k≤w i ∧ v=fun l => (A:M) l i}=
   Submodule.span F {v | ∃ i,k≤z i ∧ v=fun l => (B:M) l i}) →
 ∃ C:ℝ, 1≤C ∧
 (∀ s:ℝ, 0≤ s →
   (∀ i l, ‖((↑A⁻¹:M)*(B:M)) i l‖*‖π‖^(s*((w i:ℝ)-z l))≤C ∧
     ‖((↑B⁻¹:M)*(A:M)) i l‖*‖π‖^(s*((z i:ℝ)-w l))≤C) ∧
   (∀ k:ℕ, k≤a → ∀ u v:Fin k → Fin a, Function.Injective u → Function.Injective v →
     ‖Matrix.det (fun i j:Fin k => ((↑A⁻¹:M)*(B:M)) (u i) (v j))‖*
       ‖π‖^(s*((∑ i,(w (u i):ℝ))-(∑ j,(z (v j):ℝ))))≤C ∧
     ‖Matrix.det (fun i j:Fin k => ((↑B⁻¹:M)*(A:M)) (u i) (v j))‖*
       ‖π‖^(s*((∑ i,(z (u i):ℝ))-(∑ j,(w (v j):ℝ))))≤C) ∧
   ∀ v:Fin a → F,
     normAt A (fun i => s*(w i:ℝ)) v≤C*normAt B (fun i => s*(z i:ℝ)) v ∧
     normAt B (fun i => s*(z i:ℝ)) v≤C*normAt A (fun i => s*(w i:ℝ)) v) ∧
 ∀ (X:Type*) [MetricSpace X] (P:Mˣ → (Fin a → ℝ) → X) (κ:ℝ), 0<κ →
 (∀ (D E:Mˣ) (x y:Fin a → ℝ) (c:ℝ), 1≤c →
   (∀ v, normAt D x v≤c*normAt E y v ∧ normAt E y v≤c*normAt D x v) →
   dist (P D x) (P E y)≤κ*Real.log c) →
 ∃ D:ℝ, ∀ s:ℝ, 0≤ s →
   dist (P A (fun i => s*(w i:ℝ))) (P B (fun i => s*(z i:ℝ)))≤D) ∧
(∀ (X:Type*) [MetricSpace X] (a:ℕ) (O:X) (A B:ℕ → ℝ → X)
 (d e:ℕ → Fin a → ℝ),
 let sq := fun v:Fin a → ℝ => ∑ i,∑ l,(v i-v l)^2
 (∀ j, dist O (A j 1)^2=sq (d j)) →
 (∀ j, ∀ s:ℝ, 1≤ s → dist (A j 1) (B j 1)≤dist (A j s) (B j s)/s) →
 (∀ j, ∃ C:ℝ, ∀ s:ℝ, 1≤ s →
   dist (A j s) (B j s)≤ s*Real.sqrt (sq (fun i => d j i-e j i))+C) →
 (∃ C:ℝ, ∀ j, sq (e j)≤C) →
 Filter.Tendsto (fun j => ∑ i,∑ l,(d j i-d j l)*(e j i-e j l)) Filter.atTop Filter.atTop →
 (∀ j, dist (A j 1) (B j 1)^2≤ sq (fun i => d j i-e j i)) ∧
 ∃ J:ℕ, ∀ j≥J, dist (A j 1) (B j 1)^2<dist (A j 1) O^2) ∧
(∀ (F X T:Type*) [NontriviallyNormedField F] [IsUltrametricDist F]
 [ProperSpace F] [CompleteSpace F] [SecondCountableTopology F] [MetricSpace X]
 (a r m:ℕ) (O:Subring F) (π:F), 1<a →
 (∀ x:F, x∈O ↔ ‖x‖≤1) → 0<‖π‖ → ‖π‖<1 →
 (∀ x:F, x≠0 → ∃ k:ℤ, ‖x‖=‖π‖^k) →
 let M := Matrix (Fin a) (Fin a) F
 let LC := LocallyConstant M ℂ
 let normAt := fun (A:Mˣ) (y:Fin a → ℝ) (v:Fin a → F) =>
   ‖fun i => ‖((↑A⁻¹:M).mulVec v) i‖*‖π‖^(y i)‖
 ∀ (P:Mˣ → (Fin a → ℝ) → X) (ball:X → Set M) (κ:ℝ), 0<κ →
 (∀ (A:Mˣ) (y z:Fin a → ℝ),
   dist (P A y) (P A z)^2=∑ i,∑ l, ((y i-y l)-(z i-z l))^2) →
 (∀ (A:Mˣ) (y z:Fin a → ℝ) (t:ℝ), 0≤t → t≤1 → ∀ q:X,
   dist (P A (fun i => (1-t)*y i+t*z i)) q^2≤
     (1-t)*dist (P A y) q^2+t*dist (P A z) q^2-t*(1-t)*dist (P A y) (P A z)^2) →
 (∀ (A B:Mˣ) (y z:Fin a → ℝ) (c:ℝ), 1≤c →
   (∀ v, normAt A y v≤c*normAt B z v ∧ normAt B z v≤c*normAt A y v) →
   dist (P A y) (P B z)≤κ*Real.log c) →
 (∀ (A:Mˣ) (y:Fin a → ℝ) (Z:M), Z∈ball (P A y) ↔
   ∀ i l, ‖((↑A⁻¹:M)*Z*(A:M)) i l‖*‖π‖^(y i-y l)≤‖π‖^(-(m:ℤ))) →
 ∀ (b:Fin r → LC) (sel:T → (Fin a → ℤ) → Fin r)
   (ψ:F → ℂ) (χ:M → LC) (pull:Mˣ → LC →ₗ[ℂ] LC),
 (∀ i, HasCompactSupport (b i:M → ℂ)) →
 IsLocallyConstant ψ → ψ 0=1 → (∀ x y, ψ (x+y)=ψ x*ψ y) →
 (∀ x, ‖ψ x‖=1) → (∃ x,ψ x≠1) →
 (∀ Z Y, χ Y Z=ψ (Matrix.trace (Z*Y))) →
 (∀ g f Z, pull g f Z=f ((g:M)*Z*(↑g⁻¹:M))) →
 (∀ (t:T) (lam:Fin a → ℤ) (Z:M), b (sel t lam) Z≠0 →
   Z∈ball (P 1 (fun _ => 0)) ∧ ∀ (A:Mˣ) (w:Fin a → ℤ),
     let Y := P A (fun i => (w i:ℝ))
     dist (P 1 (fun i => (lam i:ℝ))) Y^2<dist (P 1 (fun i => (lam i:ℝ))) (P 1 (fun _ => 0))^2 →
     Z∉ball Y) →
 ∀ K:Set M, IsCompact K → ∃ K':Set M, IsCompact K' ∧
 ∀ (W:LC →ₗ[ℂ] ℂ) (t:T) (lam:Fin a → ℤ) (Z:M),
 (∀ g (f:LC), HasCompactSupport (f:M → ℂ) → W (pull g f)=W f) → Z∈K →
 let D := Matrix.diagonal (fun i => π^(lam i))
 W (b (sel t lam)*χ (D⁻¹*Z*D))≠0 → D⁻¹*Z*D∈K'))) := by
  classical
  refine ⟨RayComp.rays, RayComp.compare, RayComp.limit, ?_⟩
  intro F X T _ _ _ _ _ _ a r m O π ha ho hp h1 hd M LC normAt P ball κ hκ hdist hcat hnorm hball
    b sel ψ χ pull hb hψ h0 hadd hab hne hχ hpull hsel K hK
  by_contra hbad
  obtain ⟨i,lam,E,c,Y,W,he,hn,hor,hdiv,hc,hy,hw,hv,hs⟩ :=
    RayComp.escape F T a r π hp h1 b sel χ pull K hK hbad
  have hgeom := RayComp.geo F X a π hp h1 P ball κ hκ hdist hcat hnorm
    (RayComp.rays X) (RayComp.limit X a)
    (fun A B w z h => (RayComp.compare F a π hp h1 A B w z h).choose_spec.2.2
      X P κ hκ hnorm)
  have havoid (Z : M) (hz : b i Z ≠ 0) : Z*E ≠ E*Z := by
    apply RayComp.avoid F X a m O π ha ho hp h1 hd P ball hball hgeom E Z lam he hn hor hdiv
    intro j
    obtain ⟨t,ht⟩ := hs j
    exact hsel t (lam j) Z (by rw [ht]; exact hz)
  obtain ⟨J,hJ⟩ := RayComp.cancel F a π hp h1 hd ψ χ pull hψ h0 hadd hab hne hχ hpull
    (b i) E (hb i) he hn havoid Y c hc hy
  exact hv J (hJ J le_rfl (W J) (hw J))
