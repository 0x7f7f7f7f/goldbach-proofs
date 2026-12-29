import Conjectures.TriangleLogSaving.Ux01.Part6

namespace UzTestEnd
open Filter Finset HalfLog Uz03Proof Real

theorem recover (r : ℕ) (M : Finset ℕ) (hM : ∀ n ∈ M, 1 ≤ n) (K : ℝ)
    (h : ∀ y : ℕ → ℝ, Real.sqrt (∑ n ∈ M, (y n)^2) ≤
      K * Real.sqrt (∑ i : Fin (r+1), (∑ n ∈ M, mom i.val (cardFun n) * y n)^2)) :
    (∀ a : ℕ → ℝ, ∃ f, HalfLog.ker f ∧ away M f ∧ ∀ n ∈ M, f (node n) = a n) ∧
    (∀ f, HalfLog.ker f → away M f →
      Real.sqrt (∑ n ∈ M, (f (node n))^2) ≤
        K * Real.sqrt (∑ i ∈ Finset.range (r+1), (mom i f)^2)) := by
  have hk (a : ℕ → ℝ) (n : ℕ) (hn : n ∈ M) : HalfLog.ker (a n • cardFun n) :=
    ker_smul _ (cardFun_rapidKer (hM n hn)).1
  constructor
  · intro a
    refine ⟨∑ k ∈ M, a k • cardFun k, Ux01Proof.ker_finset_sum _ _ (hk a), ?_, ?_⟩
    · intro n hn hnM
      simp only [Finset.sum_apply]
      refine sum_eq_zero fun k hk' => ?_
      have hne : n ≠ k := fun e => hnM (e.symm ▸ hk')
      simp [cardFun_off (hM k hk') hn hne]
    · intro n hn
      simp only [Finset.sum_apply]
      rw [sum_eq_single_of_mem n hn]
      · simp [cardFun_diag (hM n hn)]
      · intro k hk' hne
        simp [cardFun_off (hM k hk') (hM n hn) hne.symm]
  · intro f hf ha
    let y (n : ℕ) := f (node n)
    have hm (i : ℕ) : mom i f = ∑ n ∈ M, mom i (cardFun n) * y n := by
      calc
        _ = mom i (∑ n ∈ M, y n • cardFun n) := congrArg (mom i) (expand_in_cardFun hM hf ha)
        _ = _ := by
          rw [Ux01Proof.mom_finset_sum _ _ _ (hk y)]
          exact sum_congr rfl fun n _ => (mom_smul _ _ _).trans (mul_comm _ _)
    rw [← Fin.sum_univ_eq_sum_range (fun i => (mom i f)^2) (r+1)]
    simp_rw [hm]
    exact h y

end UzTestEnd
