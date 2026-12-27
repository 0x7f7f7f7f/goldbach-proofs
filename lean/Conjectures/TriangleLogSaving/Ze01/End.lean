import Conjectures.TriangleLogSaving.Ze01.Defs

noncomputable section
open MeasureTheory
namespace ZE

private lemma costsNonneg (I : Set ℝ) : 0 ∈ lowerBounds (costs I) := by
  rintro _ ⟨f, _, hf, _, _, rfl⟩
  exact integral_nonneg fun x => mul_nonneg (Real.cosh_pos _).le (hf.1 x)

private lemma costsSubset (I : Set ℝ) : costs Set.univ ⊆ costs I := by
  rintro c ⟨f, hf, hp, hs, hz, hc⟩
  exact ⟨f, hf, hp, hs, fun s h _ => hz s h (Set.mem_univ _), hc⟩

theorem endpoint (hl : ∃ f : ℝ → ℝ, reg f ∧ fast 2 f ∧ sym f ∧ prob f ∧ (∀ s : ℂ, zero s → kills f s) ∧ ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, c * Real.exp (-(2*|x|)) ≤ f x)
    (hk : ∃ D : ℝ, 0 < D ∧ ∀ T : ℝ, 2 ≤ T → ∃ k : ℝ → ℝ, fast 2 k ∧ sym k ∧ prob k ∧ cost k ≤ 1+D/T^2 ∧ ∀ s : ℂ, zero s → T < |s.im| → kills k s)
    (hc : ∀ {T : ℝ} {c : ℝ}, c ∈ costs (Set.Iic T) → ∀ {k : ℝ → ℝ}, fast 2 k → sym k → prob k → (∀ s : ℂ, zero s → T < |s.im| → kills k s) → c * cost k ∈ costs Set.univ) :
    ∃ A C : ℝ, 0 < C ∧ (costs Set.univ).Nonempty ∧ IsGLB (costs Set.univ) A ∧
     ∀ T : ℝ, 2 ≤ T → ∃ b : ℝ, (costs (Set.Iic T)).Nonempty ∧
       IsGLB (costs (Set.Iic T)) b ∧ 0 ≤ A-b ∧ A-b ≤ C/T^2 := by
  obtain ⟨f,hf,_,hs,hp,hz,_⟩ := hl
  obtain ⟨D,hD,hk⟩ := hk
  have hmem : cost f ∈ costs Set.univ := ⟨f,hf,hp,hs,fun s h _ => hz s h,rfl⟩
  have hpos : 0 ≤ cost f := costsNonneg _ hmem
  let A := sInf (costs Set.univ)
  have hA : IsGLB (costs Set.univ) A := isGLB_csInf ⟨_,hmem⟩ ⟨0,costsNonneg _⟩
  refine ⟨A, (cost f + 1)*D, by positivity, ⟨_,hmem⟩, hA, ?_⟩
  intro T hT
  obtain ⟨k,hk,hsym,hprob,hcost,hkills⟩ := hk T hT
  let b := sInf (costs (Set.Iic T))
  have hm := costsSubset (Set.Iic T) hmem
  have hb : IsGLB (costs (Set.Iic T)) b := isGLB_csInf ⟨_,hm⟩ ⟨0,costsNonneg _⟩
  have hba : b ≤ A := hA.2 fun _ h => hb.1 (costsSubset _ h)
  refine ⟨b, ⟨_,hm⟩, hb, sub_nonneg.mpr hba, ?_⟩
  have hab : A ≤ b * (1+D/T^2) := by
    apply (hb.mul_right (by positivity : 0 ≤ 1+D/T^2)).2
    rintro _ ⟨c,hm',rfl⟩
    exact (hA.1 (hc hm' hk hsym hprob hkills)).trans
      (mul_le_mul_of_nonneg_left hcost (costsNonneg _ hm'))
  calc
    A-b ≤ b * (D/T^2) := by linarith
    _ ≤ (cost f + 1) * (D/T^2) := mul_le_mul_of_nonneg_right
      (by linarith [hb.1 hm]) (by positivity)
    _ = _ := by ring

end ZE
