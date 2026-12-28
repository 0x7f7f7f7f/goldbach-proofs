import Mathlib
import Conjectures.EdgePublic.HcFiniteTestAveragesAndEscapingFrequency

namespace RayComp

open Filter

private theorem stableOrder {a : ℕ} (l : ℕ → Fin a → ℤ) :
    ∃ τ : ℕ → ℕ, Tendsto τ atTop atTop ∧
      ∀ j i k, l (τ j) i ≤ l (τ j) k ↔ l (τ 0) i ≤ l (τ 0) k := by
  classical
  let color (j : ℕ) (u v : Fin a) : Bool := decide (l j u ≤ l j v)
  obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber color
  let e := (Set.infinite_coe_iff.mp hy).natEmbedding _
  let τ : ℕ → ℕ := fun j => (e j).val
  have ht : Function.Injective τ := fun _ _ h => e.injective (Subtype.ext h)
  have hcol (j : ℕ) : color (τ j) = y := (e j).property
  refine ⟨τ, ?_, ?_⟩
  · simpa only [Nat.cofinite_eq_atTop] using ht.tendsto_cofinite
  · intro j i k
    have h := congrFun (congrFun ((hcol j).trans (hcol 0).symm) i) k
    simpa [color] using h

private theorem undoRay {a : ℕ} {F : Type*} [Field F] (π : F) (hp : π ≠ 0)
    (l : Fin a → ℤ) (Z : Matrix (Fin a) (Fin a) F) (i k : Fin a) :
    let D := Matrix.diagonal (fun u => π ^ l u)
    π ^ (l i - l k) * (D⁻¹ * Z * D) i k = Z i k := by
  have hi : (Matrix.diagonal (fun u => π ^ l u))⁻¹ =
      Matrix.diagonal (fun u => (π ^ l u)⁻¹) := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.diagonal_mul_diagonal]
    simp only [inv_mul_cancel₀ (zpow_ne_zero _ hp), Matrix.diagonal_one]
  dsimp only
  rw [hi, Matrix.mul_diagonal, Matrix.diagonal_mul, zpow_sub₀ hp]
  field_simp

theorem escape : ∀ (F T:Type*) [NontriviallyNormedField F] [IsUltrametricDist F] [ProperSpace F]
 (a r:ℕ) (π:F), 0<‖π‖ → ‖π‖<1 →
 let M := Matrix (Fin a) (Fin a) F
 let LC := LocallyConstant M ℂ
 ∀ (b:Fin r → LC) (sel:T → (Fin a → ℤ) → Fin r)
   (χ:M → LC) (pull:Mˣ → LC →ₗ[ℂ] LC),
 ∀ K:Set M, IsCompact K → ¬ (∃ K':Set M, IsCompact K' ∧
 ∀ (W:LC →ₗ[ℂ] ℂ) (t:T) (lam:Fin a → ℤ) (Z:M),
 (∀ g (f:LC), HasCompactSupport (f:M → ℂ) → W (pull g f)=W f) → Z∈K →
 let D := Matrix.diagonal (fun i => π^(lam i))
 W (b (sel t lam)*χ (D⁻¹*Z*D))≠0 → D⁻¹*Z*D∈K') →
 ∃ (i:Fin r) (lam:ℕ → Fin a → ℤ) (E:M) (c:ℕ → Fˣ) (Y:ℕ → M) (W:ℕ → LC →ₗ[ℂ] ℂ),
 E≠0 ∧ E^a=0 ∧
 (∀ j i l, lam j i≤lam j l ↔ lam 0 i≤lam 0 l) ∧
 (∀ i l, E i l≠0 → Filter.Tendsto (fun j => lam j i-lam j l) Filter.atTop Filter.atTop) ∧
 Filter.Tendsto (fun j => ‖(c j:F)‖) Filter.atTop (nhds 0) ∧
 Filter.Tendsto (fun j => (c j:F) • Y j) Filter.atTop (nhds E) ∧
 (∀ j, ∀ g (f:LC), HasCompactSupport (f:M → ℂ) → W j (pull g f)=W j f) ∧
 (∀ j, W j (b i*χ (Y j))≠0) ∧ ∀ j, ∃ t, sel t (lam j) = i := by
  classical
  intro F T _ _ _ a r π hπ hπ' M LC b sel χ pull K hK hn
  let entries (Z : M) : Fin a → Fin a → F := fun i k => Z i k
  let ray (l : Fin a → ℤ) (Z : M) : M :=
    let D := Matrix.diagonal (fun i => π ^ l i)
    D⁻¹ * Z * D
  have hc : Continuous entries := continuous_id
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  have hseq (n : ℕ) : ∃ (W : LC →ₗ[ℂ] ℂ) (t : T) (l : Fin a → ℤ) (Z : M),
      (∀ g (f : LC), HasCompactSupport (f : M → ℂ) → W (pull g f) = W f) ∧ Z ∈ K ∧
      W (b (sel t l) * χ (ray l Z)) ≠ 0 ∧ (n : ℝ) < ‖entries (ray l Z)‖ := by
    by_contra h
    have ho : Continuous (Matrix.of : (Fin a → Fin a → F) → M) := continuous_id
    apply hn
    refine ⟨_, (isCompact_closedBall (0 : Fin a → Fin a → F) (n : ℝ)).image ho, ?_⟩
    intro W t l Z hw hz D hv
    refine ⟨entries (ray l Z), ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_not_gt fun hgt => h ⟨W,t,l,Z,hw,hz,hv,hgt⟩
  choose W t l Z hw hz hv hlarge using hseq
  let Y (n : ℕ) := ray (l n) (Z n)
  let s (n : ℕ) := sel (t n) (l n)
  have hY : Tendsto (fun j => ‖entries (Y j)‖) atTop atTop :=
    tendsto_atTop_mono (fun j => (hlarge j).le) tendsto_natCast_atTop_atTop
  have hbound (j : ℕ) (i k : Fin a) : ‖π ^ (l j i - l j k) * Y j i k‖ ≤ B := by
    rw [show π ^ (l j i - l j k) * Y j i k = Z j i k from
      undoRay π (norm_pos_iff.mp hπ) (l j) (Z j) i k]
    exact (norm_le_pi_norm (entries (Z j) i) k).trans
      ((norm_le_pi_norm (entries (Z j)) i).trans (hB _ (hz j)))
  -- Apply the escaping-frequency result of jinyouzhi with the constant test.
  obtain ⟨i, σ, c, E, _, _, hi, hc0, hE, hne, hdiff, _, hnil, _, _⟩ :=
    Conjectures.EdgePublic.HcFiniteTestAveragesAndEscapingFrequency.{0,0,0,0,0,0,0,_}.2.2.2.2
      F a r π hπ hπ' Y l s (fun _ _ => 1) B hY (fun _ => one_ne_zero) hbound
  obtain ⟨τ, ht, ho⟩ := stableOrder (l ∘ σ)
  refine ⟨i, (l ∘ σ) ∘ τ, E, c ∘ τ, (Y ∘ σ) ∘ τ, (W ∘ σ) ∘ τ, hne, hnil,
    ho, fun u v hu => (hdiff u v hu).comp ht, hc0.comp ht, hE.comp ht,
    fun j => hw (σ (τ j)), ?_, fun j => ⟨t (σ (τ j)), (hi (τ j)).1⟩⟩
  intro j
  rw [← (hi (τ j)).1]
  exact hv (σ (τ j))

end RayComp
