import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.BruhatClear

/-!
Eliminate the rows indexed by f from the bottom upwards. A previous pivot p t
can occur in later rows, while its opposite column is supported only up to
row e t. This condition leaves a nonzero pivot in an unused pair at each step.
-/

namespace LiuSplit.Elim
noncomputable section
open LiuInert.Inert (Scale)

variable {k H : Type} [NontriviallyNormedField k] [Group H] {n q : ℕ}
  {ord : k → ℤ} {π : k} {g : H →* Mat k n} {h : H}
  {p : Fin n → Idx n} {m : ℕ} {A : Mat k n} {i : Fin n} {j : Idx n}

def Free (p : Fin n → Idx n) (m : ℕ) (j : Idx n) : Prop :=
  ∀ t : Fin n, t.val < m → j ≠ p t ∧ j ≠ opp (p t)

lemma Free.opp_free (hf : Free p m j) : Free p m (opp j) := by
  intro t ht
  obtain ⟨h₁, h₂⟩ := hf t ht
  exact ⟨(opp_swap h₂).symm, opp_inj.ne h₁⟩

structure Stage (m : ℕ) (p : Fin n → Idx n) (A : Mat k n) : Prop where
  fresh : ∀ t, t.val < m → Free p t.val (p t)
  rows : ∀ t, t.val < m → ∀ c, A (f t) c ≠ 0 → ∃ l, l ≤ t ∧ c = p l
  dual : ∀ t, t.val < m → ∀ r, t.val < pos r → A r (opp (p t)) = 0

lemma Stage.zero (hh : Stage m p A) (hi : i.val < m) (hf : Free p m j) :
    A (f i) j = 0 := by
  by_contra hn
  obtain ⟨l, hl, he⟩ := hh.rows i hi j hn
  exact (hf l (lt_of_le_of_lt hl hi)).1 he

lemma f_last (i j : Fin n) : i.val < pos (f j) := by rw [pos_f]; omega

lemma Stage.unused (hg : model g) (hh : Stage i.val p (g h)) :
    ∃ j, Free p i.val j ∧ g h (f i) j ≠ 0 := by
  have hp := hg.row_pol h (f i) (e i)
  rw [opp_e, ite_eq_left rfl] at hp
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hp.trans_ne one_ne_zero)
  refine ⟨j, fun t ht => ⟨?_, ?_⟩, left_ne_zero_of_mul hj⟩
  · intro he
    apply right_ne_zero_of_mul hj
    rw [he]
    exact hh.dual t ht (e i) ht
  · intro he
    apply left_ne_zero_of_mul hj
    rw [he]
    exact hh.dual t ht (f i) (f_last t i)

lemma Stage.pivot (hg : model g) (hh : Stage i.val p (g h))
    (ord : k → ℤ) (x : Fin n → ℝ) :
    ∃ j, Free p i.val j ∧ g h (f i) j ≠ 0 ∧
      ∀ l, Free p i.val l → g h (f i) l ≠ 0 →
        cost ord x (g h) (f i) j ≤ cost ord x (g h) (f i) l := by
  classical
  let S := Finset.univ.filter fun j => Free p i.val j ∧ g h (f i) j ≠ 0
  have hS (j) : j ∈ S ↔ Free p i.val j ∧ g h (f i) j ≠ 0 := by simp [S]
  obtain ⟨u, hu⟩ := hh.unused hg
  obtain ⟨j, hj, hm⟩ := Finset.exists_min_image S (cost ord x (g h) (f i)) ⟨u, (hS u).2 hu⟩
  exact ⟨j, ((hS j).1 hj).1, ((hS j).1 hj).2, fun l hf hl => hm l ((hS l).2 ⟨hf, hl⟩)⟩

/-- After clearing, any entry of the new row away from the active pivot pair
must be supported on an earlier pivot. -/
def Cleared (i : Fin n) (p : Fin n → Idx n) (j : Idx n) (A : Mat k n) : Prop :=
  ∀ l, l ≠ j → l ≠ opp j → A (f i) l ≠ 0 → ∃ t : Fin n, t.val < i.val ∧ l = p t

lemma Stage.reduce (s : Scale k q ord π) (hg : model g) (hh : Stage i.val p (g h))
    (x : Fin n → ℝ) :
    ∃ a ∈ level s g x, ∃ j, Free p i.val j ∧ g (h*a) (f i) j ≠ 0 ∧
      Stage i.val p (g (h*a)) ∧ Cleared i p j (g (h*a)) := by
  classical
  obtain ⟨j, hj, hn, hm⟩ := hh.pivot hg ord x
  let T := Finset.univ.filter fun l => Free p i.val l ∧ l ≠ j ∧ l ≠ opp j
  have hT (l) : l ∈ T ↔ Free p i.val l ∧ l ≠ j ∧ l ≠ opp j := by simp [T]
  obtain ⟨a, ha, hz, hc, hr⟩ := clear_many s hg x h (f i) j hn T (by
    intro l hl
    obtain ⟨hf, h₁, h₂⟩ := (hT l).1 hl
    exact ⟨h₁, h₂, hm l hf⟩)
  have hd (t : Fin n) (ht : t.val < i.val) (r : Idx n) (hlt : t.val < pos r) :
      g (h*a) r (opp (p t)) = 0 := by
    have hnt : opp (p t) ∉ T := fun he => (((hT _).1 he).1 t ht).2 rfl
    rw [hc r _ hnt (opp_inj.ne (hj t ht).1.symm)]
    exact hh.dual t ht r hlt
  refine ⟨a, ha, j, hj, ?_, ⟨hh.fresh, ?_, hd⟩, ?_⟩
  · rw [hc _ _ (fun he => ((hT j).1 he).2.1 rfl) (opp_ne j).symm]
    exact hn
  · intro t ht c hne
    apply hh.rows t ht c
    rwa [hr (f t) (hh.zero ht hj)
      (fun l hl => hh.zero ht (((hT l).1 hl).1.opp_free)) c] at hne
  · intro l h₁ h₂ hne
    by_contra hold
    apply hne
    apply hz l
    refine (hT l).2 ⟨fun t ht => ⟨fun he => hold ⟨t, ht, he⟩, ?_⟩, h₁, h₂⟩
    intro he
    exact hne (he.symm ▸ hd t ht (f i) (f_last t i))

end
end LiuSplit.Elim
