import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace MFreq

open MeasureTheory in
private theorem lower_integral {X : Type} [MeasurableSpace X] {μ : Measure X}
    {S : Set X} (hS : μ S ≠ ⊤) {θ : X → ℂ} {δ ε : ℝ}
    (hd : 0 < δ) (hle : δ ≤ ε) (ht : IntegrableOn θ S μ)
    (he : IntegrableOn (fun x => ‖θ x‖ ^ (1 + ε)) S μ) :
    IntegrableOn (fun x => ‖θ x‖ ^ (1 + δ)) S μ := by
  have hc : IntegrableOn (fun _ => (1 : ℝ)) S μ := integrableOn_const hS
  unfold IntegrableOn at *
  apply (hc.add he).mono'
  · exact (ht.aemeasurable.norm.pow_const (1 + δ)).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  change ‖‖θ x‖ ^ (1 + δ)‖ ≤ 1 + ‖θ x‖ ^ (1 + ε)
  rw [Real.norm_of_nonneg (by positivity)]
  rcases le_total ‖θ x‖ 1 with h | h
  · exact (Real.rpow_le_one (norm_nonneg _) h (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))
  · exact (Real.rpow_le_rpow_of_exponent_le h (by linarith : 1 + δ ≤ 1 + ε)).trans
      (le_add_of_nonneg_left zero_le_one)

theorem down : ∀ (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [ProperSpace F]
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
 (∀ ε∈admissible, ∀ δ:ℝ, 0<δ → δ≤ε → δ∈admissible) ∧
 (admissible.Nonempty → ∃ n:ℕ, 0<n ∧ (1/(n:ℝ))∈admissible) := by
  intro F _ _ _ _ _ a π ψ _ _ _ _ _ _ _ _ _ M D LC test μ _ ft _ _ allowed admissible
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  have hdown : ∀ ε ∈ admissible, ∀ δ : ℝ, 0 < δ → δ ≤ ε → δ ∈ admissible := by
    intro ε hε δ hd hle
    refine ⟨hd, ?_⟩
    intro B hB K hK
    obtain ⟨c, V, hc, hV, hW⟩ := hε.2 B hB K hK
    refine ⟨c, V, hc, hV, ?_⟩
    intro W h
    obtain ⟨θ, hv, hz, hi, hr⟩ := hW W h
    refine ⟨θ, hv, hz, ?_, hr⟩
    intro S hS
    obtain ⟨ht, he⟩ := hi S hS
    exact ⟨ht, lower_integral (μ := μ) (θ := θ) (hS.measure_lt_top (μ := μ)).ne hd hle ht he⟩
  refine ⟨hdown, ?_⟩
  rintro ⟨ε, hε⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε.1
  refine ⟨n + 1, Nat.succ_pos _, hdown ε hε _ (by positivity) ?_⟩
  simpa only [Nat.cast_add, Nat.cast_one] using hn.le

end MFreq
