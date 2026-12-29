import Conjectures.PaperProblems.CycleEdgeBudget.EGScale.Layer

namespace CyclePartitionProof

/-! The low average cutoff for the seven-transition rational profile. -/

namespace EGThirtySeven
open SimpleGraph Finset EGReview

/-- The last scale has average degree at most 2^74. -/
theorem budget_low_average {s m : ℝ} (hs : 0 ≤ s)
    (h : 2 * m ≤ 2 ^ 74 * s) : budget s m ≤ 26.3 * s := by
  rw [budget]
  split
  · linarith
  · rename_i hm
    have hs' : 0 < s := by
      by_contra! he
      rw [le_antisymm he hs, mul_zero] at h
      linarith
    have hq : m / s ≤ 2 ^ 73 := (div_le_iff₀ hs').mpr (by linarith)
    have hl := Real.log_le_log (div_pos (hs'.trans (lt_of_not_ge hm)) hs') hq
    rw [Real.log_pow] at hl
    norm_num at hl
    have hb : 1 + Real.log (m / s) / 2 ≤ 26.3 := by
      linarith only [hl, Real.log_two_lt_d9]
    linarith only [mul_le_mul_of_nonneg_right hb hs]


variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A terminal graph of low average degree costs at most 26.3 parts per vertex. -/
theorem parts_low_average (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : 2 * (G.edgeFinset.card : ℝ) ≤ 2 ^ 74 * (Fintype.card V : ℝ)) :
    ∃ k : ℕ, Parts G k ∧ (k : ℝ) ≤ 26.3 * Fintype.card V := by
  obtain ⟨k, hk, hc⟩ := greedy_bound G
  exact ⟨k, hk, hc.trans (budget_low_average (by positivity) h)⟩


/-- Apply the low-average theorem separately to all terminal boxes. -/
theorem terminal {G : SimpleGraph V} {S : Finset V}
    {Y : ℕ} {B : List (Box V)} (hb : Boxes G S Y B)
    (havg : ∀ b ∈ B, 2 * (b.2.edgeSet.ncard : ℝ) ≤ 2 ^ 74 * (b.1.card : ℝ)) :
    ∃ n : ℕ, Parts G n ∧ (n : ℝ) ≤ 26.3 * boxOrder B := by
  classical
  apply hb.aggregate (by norm_num)
  intro b h
  let K := b.2.induce (b.1 : Set V)
  have hc : Fintype.card (b.1 : Set V) = b.1.card := Fintype.card_coe _
  have he := card_edgeFinset_induce_of_support_subset (hb.supported b h)
  simp only [edgeFinset_card, Set.fintypeCard_eq_ncard] at he
  have hk : 2 * (K.edgeFinset.card : ℝ) ≤ 2 ^ 74 * (Fintype.card (b.1 : Set V) : ℝ) := by
    rw [hc, edgeFinset_card, Set.fintypeCard_eq_ncard, he]
    exact havg b h
  simpa only [hc] using parts_low_average K hk



theorem family_terminal {d : ℝ} (B : List (Box V)) (hd : d ≤ 2 ^ 74)
    (h : ∀ b ∈ B, EGScale.Admitted d b) : (familyCost B : ℝ) ≤ 26.3 * boxOrder B := by
  apply sum_rate B (fun b => partCost b.2) (fun b => b.1.card)
  intro b hb
  have he : Boxes b.2 b.1 b.1.card [b] := by
    constructor
    · intro v hv
      exact ⟨b, by simp, hv⟩
    · simp
    · simp
    · simpa only [List.forall_mem_singleton] using (h b hb).1
    · simp
    · simp [boxUnion]
  have hs : 2 * (b.2.edgeSet.ncard : ℝ) ≤ 2 ^ 74 * b.1.card :=
    (h b hb).2.trans (mul_le_mul_of_nonneg_right hd (by positivity))
  obtain ⟨n, hn, hn'⟩ := terminal he (by simpa only [List.forall_mem_singleton] using hs)
  simp only [boxOrder, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hn'
  exact (Nat.cast_le.mpr hn.cost_le).trans hn'


end EGThirtySeven

end CyclePartitionProof
