import Mathlib
import Conjectures.EdgePublic.HcBreakpointRanksAndVariationOfH.Variation

theorem Conjectures.EdgePublic.HcBreakpointRanksAndVariationOfH : (by
  classical
  exact (∀ (p : ℕ) [Fact p.Prime] (h r : ℕ) (a : Fin h → Fin r → ℤ),
    let E := Fin r → ℚ_[p]
    let v := fun i j => (a i j : ℚ_[p])
    let Z : Submodule ℤ_[p] E := Submodule.span ℤ_[p]
      (Set.range fun i : Fin r => (Pi.single i (1 : ℚ_[p]) : E))
    let Q := fun (B D : Submodule ℤ_[p] E) => ↥B ⧸ (D.comap B.subtype)
    let k := fun (x : Fin h → ℝ) (t : ℝ) i =>
      Nat.card {b : ℕ // (p : ℝ)^b * t < x i}
    let row := fun (b : Fin h → ℕ) i => ((p : ℚ_[p]) ^ b i)⁻¹ • v i
    let L := fun b => Z ⊔ Submodule.span ℤ_[p] (Set.range (row b))
    let M := fun b => Nat.log p (Nat.card (Q (L b) Z))
    let m := fun b => (M b : ℝ) - M (fun i => b i - 1)
    let μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Ioi 0)
    let H := fun x => MeasureTheory.integral μ (fun t => m (k x t))
    let g : ℝ := 1 - 1 / (p : ℝ)
    (∀ i, a i ≠ 0) →
    ∀ x : Fin h → ℝ, (∀ i, 0 ≤ x i) →
    let T := {t : ℝ // 0 < t ∧ ∃ i : Fin h, ∃ b : ℕ, x i = (p : ℝ)^b * t}
    let Y := fun (A : Finset (Fin h)) (ε : ℝ) i =>
      if i ∈ A then (1+ε)*x i else x i
    let active := fun (t : T) i => x i = (p : ℝ)^(k x t.val i) * t.val
    let P := fun (t : T) => (L (k x t.val)).map
      ((p : ℤ_[p]) • (LinearMap.id : E →ₗ[ℤ_[p]] E))
    let U := fun (A : Finset (Fin h)) (t : T) =>
      (P t) ⊔ Submodule.span ℤ_[p]
        ((row (k x t.val)) '' {i | i ∈ A ∧ active t i})
    let rank := fun A t => Nat.log p (Nat.card (Q (U A t) (P t)))
    let weight := fun A (t : T) => g * t.val * (rank A t : ℝ)
    (∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      (M (k x t) : ℝ) ≤ B * (1 + |Real.log t|)) ∧
    MeasureTheory.Integrable (fun t => (M (k x t) : ℝ)) μ ∧
    MeasureTheory.Integrable (fun t => m (k x t)) μ ∧
    H x = g * MeasureTheory.integral μ (fun t => (M (k x t) : ℝ)) ∧
    (∀ (σ : Equiv.Perm (Fin h)) (u : E ≃ₗ[ℚ_[p]] E),
      (∀ z, u z ∈ Z ↔ z ∈ Z) →
      (∀ i, x (σ i) = x i ∧ (u (v i) = v (σ i) ∨ u (v i) = -v (σ i))) →
      ∀ (A : Finset (Fin h)) t, rank (Finset.image σ A) t = rank A t) ∧
    ∃ δ : ℝ, 0 < δ ∧
      (∀ t u : T, t.val < u.val → (1+δ)*t.val ≤ u.val) ∧
      ∀ A : Finset (Fin h), (∀ i ∈ A, 0 < x i) →
      Summable (fun t : T => |weight A t|) ∧
      (∀ t, Nonempty (Q (U A t) (P t) ≃+ (Fin (rank A t) → ZMod p))) ∧
      ∀ ε : ℝ, 0 < ε → ε < δ →
        (∀ t : T, ∀ w : ℝ, t.val < w → w < (1+ε)*t.val →
          k x w = k x t.val ∧
          M (k (Y A ε) w) = M (k x t.val) + rank A t) ∧
        H (Y A ε) - H x = ε * ∑' t : T, weight A t)) := by
  classical
  intro p hp h r a E v Z Q k row L M m μ H g _ha x _hx T Y active P U rank weight
  obtain ⟨B, hB, hbound⟩ := HcRanks.growth p a x
  obtain ⟨δ, hδ, hpδ, hs⟩ := HcRanks.gap p x
  refine ⟨⟨B, hB, fun t ht _ => hbound t ht⟩, HcRanks.F_int p a x,
    HcRanks.m_int p a x, HcRanks.H_eq p a x, ?_, δ, hδ, hs, ?_⟩
  · intro σ u hz hv A t
    exact HcRanks.rank_symmetry p a x A t σ u hz hv
  · intro A hA
    refine ⟨HcRanks.abs_weight p a x A hA hδ hpδ hs,
      HcRanks.rank_equiv p a x A, ?_⟩
    intro ε hε he
    refine ⟨?_, HcRanks.variation p a x A hA hpδ hs hε he⟩
    intro t w htw hw
    exact ⟨HcRanks.stationary p x hs he t ⟨htw.le, hw⟩,
      HcRanks.in_band p a x A hA hpδ hs hε he t ⟨htw.le, hw⟩⟩
