import Conjectures.EdgePublic.HcMatrixFrequencyBallsAndVertices.Expand
import Conjectures.EdgePublic.HcMatrixFrequencyBallsAndVertices.Trace

noncomputable section
open Finset MeasureTheory Set Filter Topology
open scoped Classical
namespace MFreq

private theorem single_le {F : Type} [NontriviallyNormedField F]
    (Z : Matrix (Fin 1) (Fin 1) F) {B : ℝ} (h : ∀ i ≤ 1, ‖Z.charpoly.coeff i‖ ≤ B) :
    ‖Z 0 0‖ ≤ B := by
  have hd : Z = Matrix.diagonal (fun i => Z i i) := by
    ext i j
    rw [Subsingleton.elim j i, Matrix.diagonal_apply_eq]
  specialize h 0 (Nat.zero_le _)
  conv at h => lhs; arg 1; arg 1; rw [hd,Matrix.charpoly_diagonal]
  simpa using h

theorem one_adm (hkern : ∀ {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [ProperSpace F]
    (π : F) (hp : 0<‖π‖) (hp' : ‖π‖<1) (ψ : F → ℂ) (hψ : IsLocallyConstant ψ)
    (hadd : ∀ x y, ψ (x+y)=ψ x*ψ y) (ht : ∀ x, ‖x‖≤1 → ψ x=1) (B : ℝ) (hb : 0≤B),
    let M := Matrix (Fin 1) (Fin 1) F
    ∃ (c : ℕ) (R : M → LocallyConstant M ℂ), 0 < c ∧ IsLocallyConstant R ∧
      (∀ x, HasCompactSupport (R x : M → ℂ)) ∧
      (∀ x Z, ‖Z 0 0‖ ≤ B → R x Z = ψ (Matrix.trace (Z*x))) ∧
      (∀ n : ℕ, ∀ x y : M, (∀ i j, ‖y i j-x i j‖≤‖π‖^(c*(n+1))) → R y = R x)) :
    ∀ (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [ProperSpace F]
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
 (a=1 → admissible={ε : ℝ | 0<ε}) := by
  intro F _ _ _ _ _ a π ψ _ hp hp' _ hψ _ hadd ht _ M D LC test μ _ ft hft _ allowed admissible ha
  subst a
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  have hd : ∀ X : M, D X = 1 := (MFreq.trace F 1).2 rfl
  apply Set.Subset.antisymm
  · exact fun _ h => h.1
  intro ε hε
  change 0 < ε at hε
  refine ⟨hε, ?_⟩
  intro B hb K hK
  obtain ⟨c,R,hc,hR,hcomp,he,hstable⟩ := hkern π hp hp' ψ hψ hadd ht B hb
  obtain ⟨V,hv,hmem⟩ := finite_eval hR hK
  refine ⟨c,V,hc,hv,?_⟩
  intro W hw
  let θ := fun x => W (R x)
  have hθ : IsLocallyConstant θ := hR.comp W
  refine ⟨θ,hmem W, fun x h => False.elim (one_ne_zero ((hd x).symm.trans h)), ?_, ?_, ?_, ?_⟩
  · intro S hS
    exact ⟨hθ.continuous.continuousOn.integrableOn_compact hS,
      ((hθ.comp fun z => ‖z‖^(1+ε)).continuous.continuousOn).integrableOn_compact hS⟩
  · intro f hf
    obtain ⟨g,hg,hId⟩ := expand (M := M) μ R hR hcomp f hf
    rw [show (∫ x, f x*θ x ∂μ) = W g from (hId W).symm]
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply hw.1 _ ((hft f hf).1.sub hg)
    intro Z hz
    rw [LocallyConstant.sub_apply, (hft f hf).2]
    have hval : g Z = ∫ x, f x * R x Z ∂μ := hId (LocallyConstant.evalₗ ℂ Z)
    rw [hval]
    simp_rw [he _ Z (single_le Z hz)]
    exact sub_self _
  · intro x _
    exact ⟨{y | θ y = θ x}, (hθ.isClopen_fiber _).isOpen, rfl, fun _ h => h⟩
  · intro n x _ _ y hy
    exact congrArg W (hstable n x y hy)

end MFreq
