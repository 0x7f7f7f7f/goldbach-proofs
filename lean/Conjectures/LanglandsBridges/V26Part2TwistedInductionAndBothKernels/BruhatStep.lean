import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.BruhatStage

/-!
The quadratic equation clears the entry opposite the pivot, including
in characteristic two. Pairing the new row against later rows then gives
the support of the dual column.
-/

namespace LiuSplit.Elim
noncomputable section
open LiuInert.Inert (Scale)

variable {k H : Type} [NontriviallyNormedField k] [Group H] {n q : ℕ}
  {ord : k → ℤ} {π : k} {g : H →* Mat k n} {h : H}
  {p : Fin n → Idx n} {i : Fin n} {j : Idx n}

lemma partner_zero (v : Idx n → k) (hq : Q v = 0) (hj : v j ≠ 0)
    (h : ∀ l, l ≠ j → l ≠ opp j → v l ≠ 0 → v (opp l) = 0) :
    v (opp j) = 0 := by
  cases j with
  | inl t =>
    rw [Q, Finset.sum_eq_single t] at hq
    · exact (mul_eq_zero.mp hq).resolve_left hj
    · intro l _ hl
      by_cases hz : v (e l) = 0
      · exact mul_eq_zero_of_left hz _
      · exact mul_eq_zero_of_right _ (h (e l) (by simp [e, hl]) (by simp [opp, e, f]) hz)
    · simp
  | inr t =>
    rw [Q, Finset.sum_eq_single t] at hq
    · exact (mul_eq_zero.mp hq).resolve_right hj
    · intro l _ hl
      by_cases hz : v (e l) = 0
      · exact mul_eq_zero_of_left hz _
      · exact mul_eq_zero_of_right _ (h (e l) (by simp [e]) (by simp [opp, e, hl]) hz)
    · simp

lemma Cleared.finish (hg : model g) (hh : Stage i.val p (g h)) (hn : g h (f i) j ≠ 0)
    (hc : Cleared i p j (g h)) :
    (∀ c, g h (f i) c ≠ 0 → c = j ∨ ∃ t : Fin n, t.val < i.val ∧ c = p t) ∧
    ∀ r, i.val < pos r → g h r (opp j) = 0 := by
  have hz : g h (f i) (opp j) = 0 := by
    apply partner_zero (fun l => g h (f i) l) (hg.row_Q h (f i)) hn
    intro l h₁ h₂ hl
    obtain ⟨t, ht, rfl⟩ := hc l h₁ h₂ hl
    exact hh.dual t ht _ (f_last t i)
  have hs (c : Idx n) (hne : g h (f i) c ≠ 0) :
      c = j ∨ ∃ t : Fin n, t.val < i.val ∧ c = p t := by
    by_cases he : c = j
    · exact .inl he
    · exact .inr (hc c he (fun he' => hne (he'.symm ▸ hz)) hne)
  refine ⟨hs, ?_⟩
  intro r hr
  have hne : f i ≠ opp r := by
    intro he
    have he' : e i = r := by simpa using congrArg opp he
    rw [← he', pos_e] at hr
    exact lt_irrefl _ hr
  have hp := hg.row_pol h (f i) r
  rw [ite_eq_right hne, Finset.sum_eq_single j] at hp
  · exact (mul_eq_zero.mp hp).resolve_left hn
  · intro l _ hl
    by_cases he : g h (f i) l = 0
    · exact mul_eq_zero_of_left he _
    obtain ⟨t, ht, rfl⟩ := (hs l he).resolve_left hl
    exact mul_eq_zero_of_right _ (hh.dual t ht r (ht.trans hr))
  · simp

lemma Stage.step (hg : model g) (hh : Stage i.val p (g h)) (hf : Free p i.val j)
    (hn : g h (f i) j ≠ 0) (hc : Cleared i p j (g h)) :
    Stage (i.val+1) (Function.update p i j) (g h) := by
  obtain ⟨hrow, hdual⟩ := hc.finish hg hh hn
  constructor
  · intro t ht l hl
    rw [Function.update_of_ne (show l ≠ i by omega)]
    by_cases he : t = i
    · subst t
      rw [Function.update_self]
      exact hf l hl
    · rw [Function.update_of_ne he]
      exact hh.fresh t (by omega) l hl
  · intro t ht c hne
    by_cases he : t = i
    · subst t
      rcases hrow c hne with rfl | ⟨l, hl, rfl⟩
      · exact ⟨i, le_rfl, (Function.update_self i _ p).symm⟩
      · exact ⟨l, by omega, (Function.update_of_ne (show l ≠ i by omega) j p).symm⟩
    · obtain ⟨l, hl, heq⟩ := hh.rows t (by omega) c hne
      exact ⟨l, hl, by rw [Function.update_of_ne (show l ≠ i by omega), heq]⟩
  · intro t ht r hr
    by_cases he : t = i
    · subst t
      rw [Function.update_self]
      exact hdual r hr
    · rw [Function.update_of_ne he]
      exact hh.dual t (by omega) r hr

theorem stages (s : Scale k q ord π) (hg : model g) (x : Fin n → ℝ) (h : H)
    (m : ℕ) (hm : m ≤ n) :
    ∃ a ∈ level s g x, ∃ p, Stage m p (g (h*a)) := by
  induction m with
  | zero =>
    exact ⟨1, (level s g x).one_mem, e, ⟨by simp, by simp, by simp⟩⟩
  | succ m ih =>
    obtain ⟨a, ha, p, hp⟩ := ih (by omega)
    let i : Fin n := ⟨m, hm⟩
    change Stage i.val p (g (h*a)) at hp
    obtain ⟨b, hb, j, hf, hn, hs, hc⟩ := hp.reduce s hg x
    refine ⟨a*b, (level s g x).mul_mem ha hb, Function.update p i j, ?_⟩
    rw [← mul_assoc]
    exact hs.step hg hf hn hc

end
end LiuSplit.Elim
