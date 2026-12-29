import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.NormalizeSwap

/-! Permute the coordinate pairs to sort their absolute weights. To
respect the special orthogonal condition, signs are changed in pairs,
leaving the sign of the last coordinate unrestricted. -/

namespace LiuSplit.Normalize
noncomputable section
open LiuInert.Inert (Scale)

variable {n q : ℕ} {k H : Type} [NontriviallyNormedField k] [Group H]
  {ord : k → ℤ} {π : k} {g : H →* Mat k n}
  {i j : Fin n}

lemma swap_move (s : Scale k q ord π) (hg : model g) (x : Fin n → ℝ) (hij : i ≠ j) :
    Move g ord x (x ∘ Equiv.swap i j) := by
  apply exchange_move s hg (i := e i) (j := e j) (by simp [e, hij]) (by simp [e, f, opp])
  · simp
  · simp
  · rintro (l | l) h₁ h₂ h₃ h₄
    · have hli : l ≠ i := fun he => h₁ (congrArg e he)
      have hlj : l ≠ j := fun he => h₂ (congrArg e he)
      change x l = x (Equiv.swap i j l)
      rw [Equiv.swap_apply_of_ne_of_ne hli hlj]
    · have hli : l ≠ i := fun he => h₃ (congrArg f he)
      have hlj : l ≠ j := fun he => h₄ (congrArg f he)
      change -x l = -x (Equiv.swap i j l)
      rw [Equiv.swap_apply_of_ne_of_ne hli hlj]

lemma perm_move (s : Scale k q ord π) (hg : model g) (x : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) : Move g ord x (x ∘ σ) := by
  induction σ using Equiv.Perm.swap_induction_on' with
  | one => exact Move.refl s g x
  | mul_swap σ i j hij ih => exact ih.trans s (swap_move s hg _ hij)

lemma negate_pair (s : Scale k q ord π) (hg : model g) (x : Fin n → ℝ) (hij : i ≠ j) :
    Move g ord x (fun l => if l = i ∨ l = j then -x l else x l) := by
  apply (swap_move s hg x hij).trans s
  apply exchange_move s hg (i := e i) (j := f j) (by simp [e, f]) (by simp [e, f, opp, hij])
  · simp
  · simp
  · rintro (l | l) h₁ h₂ h₃ h₄
    · have hli : l ≠ i := fun he => h₁ (congrArg e he)
      have hlj : l ≠ j := fun he => h₄ (congrArg e he)
      change x (Equiv.swap i j l) = if l = i ∨ l = j then -x l else x l
      simp [Equiv.swap_apply_of_ne_of_ne hli hlj, hli, hlj]
    · have hli : l ≠ i := fun he => h₃ (congrArg f he)
      have hlj : l ≠ j := fun he => h₂ (congrArg f he)
      change -x (Equiv.swap i j l) = -(if l = i ∨ l = j then -x l else x l)
      simp [Equiv.swap_apply_of_ne_of_ne hli hlj, hli, hlj]

lemma adjust_signs (s : Scale k q ord π) (hg : model g) (x : Fin n → ℝ)
    (T : Finset (Fin n)) (ht : ∀ i ∈ T, i.val + 1 < n) :
    ∃ y : Fin n → ℝ, Move g ord x y ∧ (∀ l, |y l| = |x l|) ∧ ∀ l ∈ T, 0 ≤ y l := by
  induction T using Finset.induction_on with
  | empty => exact ⟨x, Move.refl s g x, by simp, by simp⟩
  | @insert i T hi ih =>
    have ht' : ∀ l ∈ T, l.val + 1 < n := fun l hl => ht l (Finset.mem_insert_of_mem hl)
    obtain ⟨y, hmove, habs, hpos⟩ := ih ht'
    by_cases h : 0 ≤ y i
    · refine ⟨y, hmove, habs, ?_⟩
      intro l hl
      rcases Finset.mem_insert.mp hl with rfl | hl
      · exact h
      · exact hpos l hl
    have hi' := ht i (Finset.mem_insert_self _ _)
    let j : Fin n := ⟨n - 1, by omega⟩
    have hij : i ≠ j := by simp only [j, ne_eq, Fin.ext_iff]; omega
    refine ⟨_, hmove.trans s (negate_pair s hg y hij), ?_, ?_⟩
    · intro l
      split <;> simp [habs]
    · intro l hl
      rcases Finset.mem_insert.mp hl with rfl | hl
      · simpa using (neg_nonneg.mpr (lt_of_not_ge h).le)
      · have hli : l ≠ i := fun he => hi (he ▸ hl)
        have hlj : l ≠ j := by
          have := ht' l hl
          simp only [j, ne_eq, Fin.ext_iff]
          omega
        rw [ite_eq_right (not_or.mpr ⟨hli, hlj⟩)]
        exact hpos l hl

structure Chamber (x : Fin n → ℝ) : Prop where
  bound : ∀ i, |x i| ≤ 1/2
  ordered : Antitone (fun i => |x i|)
  positive : ∀ i : Fin n, i.val+1 < n → 0 ≤ x i

theorem to_chamber (s : Scale k q ord π) (hg : model g) (y : Fin n → ℝ) :
    ∃ x : Fin n → ℝ, Chamber x ∧ Move g ord x y := by
  obtain ⟨z, hz, hzy⟩ := center s hg y
  let σ := Tuple.sort (fun i => -|z i|)
  let T := Finset.univ.filter fun i : Fin n => i.val+1 < n
  obtain ⟨x, hx, habs, hpos⟩ := adjust_signs s hg (z ∘ σ) T (by simp [T])
  refine ⟨x, ⟨?_, ?_, ?_⟩, (hx.symm hg).trans s (((perm_move s hg z σ).symm hg).trans s hzy)⟩
  · intro i
    rw [habs]
    exact hz (σ i)
  · intro i j hij
    change |x j| ≤ |x i|
    rw [habs, habs]
    exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -|z i|) hij)
  · intro i hi
    exact hpos i (by simp [T, hi])

end
end LiuSplit.Normalize
