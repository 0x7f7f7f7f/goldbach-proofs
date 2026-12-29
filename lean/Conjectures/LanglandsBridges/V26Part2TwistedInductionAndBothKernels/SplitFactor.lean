import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.SplitClear

/-! Factoring out the leading upper triangular matrix by finite elimination. -/

namespace LiuSplit

open LiuInert.Inert (Scale)

variable {k H : Type} [NontriviallyNormedField k] [Group H] {q n : ℕ}
  {ord : k → ℤ} {π : k} {g : H →* Mat k n} {a : H}
  {x : Fin n → ℝ} {r : ℝ} {w : Equiv.Perm (Idx n)} {d : ℤ}

lemma Band.advance (ha : Band ord x r w d (g a - 1)) (s : Scale k q ord π)
    (hg : model g) (hw : Signed w) (hr : 0 ≤ r) (hd : 0 < d) (hs : HasShear g) :
    ∃ b : H, UnitUpper g w b ∧ Band ord x r w (d+1) (g (b⁻¹*a) - 1) := by
  classical
  let T := fun a : H => Finset.univ.filter fun p : Idx n × Idx n =>
    gap w p.1 p.2 = d ∧ Tight ord x r (g a - 1) p.1 p.2
  generalize hm : (T a).card = m
  induction m using Nat.strong_induction_on generalizing a with
  | ind m ih =>
    by_cases h : ∃ i j, gap w i j = d ∧ Tight ord x r (g a - 1) i j
    · obtain ⟨i, j, he, ht⟩ := h
      obtain ⟨b, hu, hb, hlt⟩ := ha.clear s hg hw hr hd hs he ht
      have hsub : T (b⁻¹*a) ⊂ T a := by
        constructor
        · intro p hp
          obtain ⟨h₁, h₂⟩ := (Finset.mem_filter.mp hp).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁, (hlt _ _ h₁ h₂).1⟩
        · intro h
          have hh : (i, j) ∈ T (b⁻¹*a) :=
            h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, ht⟩)
          exact (hlt _ _ he (Finset.mem_filter.mp hh).2.2).2 ⟨rfl, rfl⟩
      have hlt' : (T (b⁻¹*a)).card < m := hm ▸ Finset.card_lt_card hsub
      obtain ⟨c, hc, hb'⟩ := ih _ hlt' hb rfl
      refine ⟨b*c, hu.mul hc, ?_⟩
      rwa [mul_inv_rev, mul_assoc]
    · refine ⟨1, UnitUpper.one g w, ?_⟩
      rw [inv_one, one_mul]
      refine ⟨ha.within, fun i j ht => ?_⟩
      have hle := ha.bound i j ht
      have hne : gap w i j ≠ d := fun he => h ⟨i, j, he, ht⟩
      omega

lemma Band.level (ha : Band ord x r w d (g a - 1)) (s : Scale k q ord π)
    (hg : model g) (hr : 0 ≤ r) : a ∈ LiuSplit.level s g x := by
  have h : Within ord x 0 (g a) := by
    simpa only [sub_add_cancel] using (ha.within.mono hr).add s (within_one s x)
  exact ⟨h, hg.within_inv h⟩

theorem Band.factor (ha : Band ord x r w 0 (g a - 1)) (s : Scale k q ord π)
    (hg : model g) (hw : Signed w) (hr : 0 ≤ r) (hs : HasShear g) (hd : HasDiag g) :
    ∃ b c : H, UnitUpper g w b ∧ c ∈ plus s g x r hr ∧ a = b*c := by
  have hi (m : ℕ) : ∃ b : H, UnitUpper g w b ∧
      Band ord x r w (1+(m : ℤ)) (g (b⁻¹*a) - 1) := by
    induction m with
    | zero => simpa only [Nat.cast_zero, add_zero] using ha.extract_diagonal s hg hw hr hd
    | succ m ih =>
      obtain ⟨b, hu, hb⟩ := ih
      obtain ⟨c, hv, hc⟩ := hb.advance s hg hw hr (by omega) hs
      refine ⟨b*c, hu.mul hv, ?_⟩
      rwa [mul_inv_rev, mul_assoc, Nat.cast_succ, ← add_assoc]
  obtain ⟨b, hu, hb⟩ := hi (2*n)
  have he : Deep ord x r (g (b⁻¹*a) - 1) := by
    apply hb.within.deep_of_no_tight
    intro i j h
    have h₁ := hb.bound i j h
    have h₂ := pos_lt (w j)
    unfold gap at h₁
    omega
  exact ⟨b, b⁻¹*a, hu, ⟨he, hg.deep_inv he⟩, (mul_inv_cancel_left b a).symm⟩

end LiuSplit
