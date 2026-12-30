import Mathlib

theorem Conjectures.EdgePublic.HcCompactBoundedSubsequenceDirection :
(∀ (F : Type*) [NontriviallyNormedField F] (r n : ℕ)
    (K : Set (Matrix (Fin n) (Fin n) F)ˣ), IsCompact K →
    ∀ (left : ℕ → (Matrix (Fin n) (Fin n) F)ˣ)
      (lam : ℕ → Fin r → ℤ) (C : ℝ),
    (∀ k, 0 < k → left k ∈ K) →
    (∀ k, 0 < k → ∀ j, |(lam k j : ℝ) / (k : ℝ)| ≤ C) →
    ∃ (σ : ℕ → ℕ) (i : (Matrix (Fin n) (Fin n) F)ˣ)
      (ν : Fin r → ℝ),
      StrictMono σ ∧ (∀ k, 0 < σ k) ∧ i ∈ K ∧
      Filter.Tendsto (fun k => left (σ k)) Filter.atTop
        (nhds i) ∧
      Filter.Tendsto
        (fun k => fun j => (lam (σ k) j : ℝ) / ((σ k : ℕ) : ℝ))
        Filter.atTop (nhds ν) ∧
      ∀ j, |ν j| ≤ C) := by
  intro F _ r n K hK left lam C hleft hbound
  letI : TopologicalSpace (Fin n → Fin n → F) :=
    Pi.topologicalSpace
  haveI : FirstCountableTopology (Fin n → Fin n → F) :=
    inferInstance
  haveI : FirstCountableTopology (Matrix (Fin n) (Fin n) F) :=
    Topology.IsInducing.firstCountableTopology
      (β := Fin n → Fin n → F)
      (f := (fun X : Matrix (Fin n) (Fin n) F =>
        (X : Fin n → Fin n → F) :
        Matrix (Fin n) (Fin n) F → (Fin n → Fin n → F)))
      ⟨by
        ext s
        show IsOpen s ↔ ∃ t, IsOpen t ∧
          (fun X : Matrix (Fin n) (Fin n) F => X) ⁻¹' t = s
        constructor
        · intro hs
          exact ⟨s, hs, by simp⟩
        · rintro ⟨t, ht, rfl⟩
          simpa using ht⟩
  haveI : FirstCountableTopology (Matrix (Fin n) (Fin n) F)ᵐᵒᵖ :=
    Topology.IsInducing.firstCountableTopology
      (β := Fin n → Fin n → F)
      (f := (fun X : (Matrix (Fin n) (Fin n) F)ᵐᵒᵖ =>
        (MulOpposite.unop X : Fin n → Fin n → F) :
        (Matrix (Fin n) (Fin n) F)ᵐᵒᵖ →
          (Fin n → Fin n → F))) ⟨by
        ext s
        simp only [isOpen_induced_iff]
        constructor <;> rintro ⟨t, ht, rfl⟩ <;> exact ⟨t, ht, rfl⟩⟩
  haveI : FirstCountableTopology (Matrix (Fin n) (Fin n) F)ˣ :=
    Units.isInducing_embedProduct.firstCountableTopology
  obtain ⟨i, hiK, φ, hφmono, hφlim⟩ :=
    hK.tendsto_subseq (fun k => hleft (k + 1) (Nat.succ_pos k))
  set y : ℕ → Fin r → ℝ :=
    fun k j => (lam (k + 1) j : ℝ) / (((k + 1 : ℕ)) : ℝ) with hydef
  have hybound : ∀ k, ‖y (φ k)‖ ≤ max C 0 := by
    intro k
    rw [pi_norm_le_iff_of_nonneg (le_max_right C 0)]
    intro j
    rw [Real.norm_eq_abs]
    exact le_trans (hbound (φ k + 1) (Nat.succ_pos _) j)
      (le_max_left C 0)
  obtain ⟨ν, hνball, ψ, hψmono, hψlim⟩ :=
    (isCompact_closedBall (0 : Fin r → ℝ) (max C 0)).tendsto_subseq
      (fun k => by
        simpa [Metric.mem_closedBall, dist_zero_right] using
          hybound k)
  have hψlim' : Filter.Tendsto (fun k => y (φ (ψ k)))
      Filter.atTop (nhds ν) := by
    simpa [Function.comp_def] using hψlim
  refine ⟨fun k => φ (ψ k) + 1, i, ν, ?_,
    fun k => Nat.succ_pos _, hiK, ?_, ?_, ?_⟩
  · intro a b hab
    have hlt := (hφmono.comp hψmono) hab
    simp only [Function.comp_apply] at hlt
    show φ (ψ a) + 1 < φ (ψ b) + 1
    omega
  · have hcomp := hφlim.comp hψmono.tendsto_atTop
    simpa [Function.comp_def] using hcomp
  · simpa [hydef] using hψlim'
  · intro j
    have hlimj : Filter.Tendsto (fun k => y (φ (ψ k)) j)
        Filter.atTop (nhds (ν j)) :=
      ((continuous_apply j).tendsto ν).comp hψlim'
    exact le_of_tendsto hlimj.abs
      (Filter.Eventually.of_forall fun k =>
        hbound (φ (ψ k) + 1) (Nat.succ_pos _) j)
