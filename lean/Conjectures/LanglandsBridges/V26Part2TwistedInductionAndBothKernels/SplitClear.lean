import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.SplitDiagonal

/-! Elimination of a pair of entries on the first remaining superdiagonal. -/

namespace LiuSplit

open LiuInert.Inert (Scale)

variable {k H : Type} [NontriviallyNormedField k] [Group H] {q n : ℕ}
  {ord : k → ℤ} {π : k} {g : H →* Mat k n} {a b : H}
  {x : Fin n → ℝ} {r : ℝ} {w : Equiv.Perm (Idx n)} {d : ℤ} {i j : Idx n}

lemma Band.upper_of_pos (ha : Band ord x r w d (g a - 1)) (hd : 0 < d)
    (h : ∀ i j, (g a - 1) i j ≠ 0 → Tight ord x r (g a - 1) i j) :
    UnitUpper g w a := by
  have hz (i j : Idx n) (hij : pos (w j) ≤ pos (w i)) : (g a - 1) i j = 0 := by
    by_contra hn
    have hh := ha.bound i j (h _ _ hn)
    unfold gap at hh
    omega
  constructor
  · intro i j hij
    have he := hz i j hij.le
    have hn : i ≠ j := fun h => lt_irrefl _ (h ▸ hij)
    rwa [Matrix.sub_apply, Matrix.one_apply_ne hn, sub_zero] at he
  · intro i
    have he := hz i i le_rfl
    rw [Matrix.sub_apply, Matrix.one_apply_eq, sub_eq_zero] at he
    rw [he, norm_one]

lemma shear_term (s : Scale k q ord π)
    (hw : Signed w) (hd : 0 < d) (he : gap w i j = d)
    (ht : Tight ord x r (g a - 1) i j) (hi : i ≠ opp j)
    (hb : g b = shear i j ((g a - 1) i j)) :
    UnitUpper g w b ∧ Band ord x r w d (g b - 1) := by
  have heq : g b - 1 =
      Matrix.single i j ((g a - 1) i j) - Matrix.single (opp j) (opp i) ((g a - 1) i j) := by
    rw [hb, shear]
    abel
  have hx (l m : Idx n) (hn : (g b - 1) l m ≠ 0) :
      gap w l m = d ∧ Tight ord x r (g b - 1) l m := by
    refine ⟨?_, hn, ?_⟩
    · rw [heq, Matrix.sub_apply, Matrix.single_apply, Matrix.single_apply] at hn
      split_ifs at hn with h₁ h₂ h₃
      · obtain ⟨rfl, rfl⟩ := h₁
        exact he
      · obtain ⟨rfl, rfl⟩ := h₁
        exact he
      · obtain ⟨rfl, rfl⟩ := h₃
        exact (gap_opp hw _ _).trans he
      · simp at hn
    · rw [heq, Matrix.sub_apply, Matrix.single_apply, Matrix.single_apply] at hn ⊢
      by_cases h₁ : i = l ∧ j = m
      · obtain ⟨rfl, rfl⟩ := h₁
        simp only [and_self, ite_true, Ne.symm hi, false_and, ite_false, sub_zero]
        exact ht.2
      · rw [ite_eq_right h₁] at hn ⊢
        split
        · next h₂ =>
          obtain ⟨rfl, rfl⟩ := h₂
          rw [zero_sub, ord_neg_eq s ht.1, wt_opp, wt_opp]
          linarith [ht.2]
        · next h₂ => simp [h₂] at hn
  have hc : Band ord x r w d (g b - 1) :=
    ⟨fun l m h => (hx l m h).2.2.ge, fun l m h => (hx l m h.1).1.ge⟩
  exact ⟨hc.upper_of_pos hd (fun l m h => (hx l m h).2), hc⟩

lemma Band.clear (ha : Band ord x r w d (g a - 1)) (s : Scale k q ord π)
    (hg : model g) (hw : Signed w) (hr : 0 ≤ r) (hd : 0 < d)
    (hs : HasShear g) (he : gap w i j = d) (ht : Tight ord x r (g a - 1) i j) :
    ∃ b : H, UnitUpper g w b ∧ Band ord x r w d (g (b⁻¹*a)-1) ∧
      ∀ l m, gap w l m = d → Tight ord x r (g (b⁻¹*a)-1) l m →
        Tight ord x r (g a - 1) l m ∧ ¬ (l = i ∧ m = j) := by
  have hi := ha.not_opposite s hg hw hr hd he ht
  have hij : i ≠ j := fun h => by have := (gap_zero (w := w)).mpr h; omega
  obtain ⟨b, hb⟩ := hs i j hij hi ((g a - 1) i j)
  obtain ⟨hu, hband⟩ := shear_term s hw hd he ht hi hb
  have hc := hband.inv hg hw
  have hsum := ha.add s hc
  have hprod := hc.mul s hr ha
  have hfac : g (b⁻¹*a)-1 =
      (g a-1) + (g b⁻¹-1) + (g b⁻¹-1)*(g a-1) := by
    rw [map_mul, sub_mul, mul_sub, one_mul, mul_one]
    abel
  refine ⟨b, hu, ?_, ?_⟩
  · rw [hfac]
    exact hsum.add s (hprod.mono (by omega))
  intro l m hl h
  rw [hfac] at h
  have h' := (h.of_add s hsum.within hprod.within).resolve_right
    (fun h => by have := hprod.bound _ _ h; omega)
  have hentry (l m : Idx n) : (g b⁻¹ - 1) l m =
      (if i = opp m ∧ j = opp l then (g a - 1) i j else 0) -
      (if opp j = opp m ∧ opp i = opp l then (g a - 1) i j else 0) := by
    rw [inv_diff hg, hb, shear, show ∀ L R : Mat k n, 1 + L - R - 1 = L - R from
      fun _ _ => by abel, Matrix.sub_apply, Matrix.single_apply, Matrix.single_apply]
  have hne : ¬(l = i ∧ m = j) := by
    rintro ⟨rfl, rfl⟩
    apply h'.1
    rw [Matrix.add_apply, hentry]
    simp [hi]
  refine ⟨?_, hne⟩
  have hne' : ¬(opp j = opp m ∧ opp i = opp l) := by
    intro hh
    exact hne ⟨by simpa using congrArg opp hh.2.symm, by simpa using congrArg opp hh.1.symm⟩
  by_cases hp : i = opp m ∧ j = opp l
  · have heq : ((g a - 1) + (g b⁻¹ - 1)) l m = ((g a - 1) + (g a⁻¹ - 1)) l m := by
      rw [Matrix.add_apply, Matrix.add_apply, hentry, ite_eq_right hne', ite_eq_left hp, sub_zero,
        inv_diff hg, hp.1, hp.2]
    exact (ha.paired s hg hw hr hd hl (by rw [Tight, ← heq]; exact h')).elim
  · rw [Tight, Matrix.add_apply, hentry, ite_eq_right hp, ite_eq_right hne',
      sub_zero, add_zero] at h'
    exact h'

end LiuSplit
