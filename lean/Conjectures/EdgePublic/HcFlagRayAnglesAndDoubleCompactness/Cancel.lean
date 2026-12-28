import Conjectures.EdgePublic.HcNonstationaryConjugationAverages

namespace RayComp

-- The last implication uses zhengzangw's nonstationary conjugation averages.
theorem cancel (F:Type*) [NontriviallyNormedField F] [IsUltrametricDist F]
 [ProperSpace F] [CompleteSpace F] [SecondCountableTopology F]
 (a:ℕ) (π:F) (hp:0<‖π‖) (h1:‖π‖<1)
 (hd:∀ x:F, x≠0 → ∃ k:ℤ, ‖x‖=‖π‖^k) :
 let M := Matrix (Fin a) (Fin a) F
 let LC := LocallyConstant M ℂ
 ∀ (ψ:F → ℂ) (χ:M → LC) (pull:Mˣ → LC →ₗ[ℂ] LC),
 IsLocallyConstant ψ → ψ 0=1 → (∀ x y, ψ (x+y)=ψ x*ψ y) →
 (∀ x, ‖ψ x‖=1) → (∃ x,ψ x≠1) →
 (∀ Z Y, χ Y Z=ψ (Matrix.trace (Z*Y))) →
 (∀ g f Z, pull g f Z=f ((g:M)*Z*(↑g⁻¹:M))) →
 ∀ (b:LC) (E:M), HasCompactSupport (b:M → ℂ) → E≠0 → E^a=0 →
 (∀ Z:M, b Z≠0 → Z*E≠E*Z) →
 ∀ (X:ℕ → M) (c:ℕ → Fˣ),
 Filter.Tendsto (fun j => ‖(c j:F)‖) Filter.atTop (nhds 0) →
 Filter.Tendsto (fun j => (c j:F) • X j) Filter.atTop (nhds E) →
 ∃ J:ℕ, ∀ j≥J, ∀ W:LC →ₗ[ℂ] ℂ,
 (∀ g (f:LC), HasCompactSupport (f:M → ℂ) → W (pull g f)=W f) →
 W (b*χ (X j))=0 := by
  classical
  intro M LC ψ χ pull hψ h0 hadd hnorm hne hχ hpull b E hb he hn h
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  let : MeasurableSpace Mˣ := borel Mˣ
  let : BorelSpace Mˣ := ⟨rfl⟩
  have hcl : IsClosed (Function.support (b : M → ℂ)) :=
    (b.isLocallyConstant.isOpen_fiber 0).isClosed_compl
  have havoid : ∀ Z∈tsupport (b:M → ℂ), Z*E≠E*Z := by
    rw [tsupport, hcl.closure_eq]
    exact h
  obtain ⟨s,H,U,u,v,K,Q,cen,rad,axis,R,_,ho,hc,_,_,_,_,_,_,_,_,_,_,_,_,_,hμ⟩ :=
    (Conjectures.EdgePublic.HcNonstationaryConjugationAverages.{0,_}).2 F a π hp h1 hd
      ψ χ pull hψ h0 hadd hnorm hne (fun X Z => hχ Z X) hpull b E hb he hn havoid
  let : LocallyCompactSpace Mˣ :=
    hc.locallyCompactSpace_of_mem_nhds_of_group (ho.mem_nhds H.one_mem)
  exact (hμ MeasureTheory.Measure.haar).2

end RayComp
