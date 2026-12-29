import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.BruhatStep

/-! A signed ordering of the completed pivot pairs gives a triangular
frame after right multiplication by an element of the weighted level.
The permutation labels the frame and need not be realized in the group. -/

namespace LiuSplit
noncomputable section
open LiuInert.Inert (Scale)

variable {k H : Type} [NontriviallyNormedField k] [Group H] {n q : ℕ}
  {ord : k → ℤ} {π : k} {g : H →* Mat k n}

namespace Elim
variable {p : Fin n → Idx n} {A : Mat k n}

lemma Stage.pivot_inj (h : Stage n p A) : Function.Injective p := by
  intro i j he
  rcases lt_trichotomy i.val j.val with hlt | heq | hgt
  · exact ((h.fresh j j.isLt i hlt).1 he.symm).elim
  · exact Fin.ext heq
  · exact ((h.fresh i i.isLt j hgt).1 he).elim

lemma Stage.distinct (h : Stage n p A) (i j : Fin n) : p i ≠ opp (p j) := by
  rcases lt_trichotomy i.val j.val with hlt | heq | hgt
  · exact opp_swap (h.fresh j j.isLt i hlt).2
  · rw [Fin.ext heq]
    exact (opp_ne _).symm
  · exact (h.fresh i i.isLt j hgt).2

def columns (p : Fin n → Idx n) : Idx n → Idx n := Sum.elim (fun i => opp (p i)) p

lemma Stage.columns_inj (h : Stage n p A) : Function.Injective (columns p) := by
  rintro (i | i) (j | j) he
  · exact congrArg e (h.pivot_inj (opp_inj he))
  · exact (h.distinct j i he.symm).elim
  · exact (h.distinct i j he).elim
  · exact congrArg f (h.pivot_inj he)

lemma columns_opp (p : Fin n → Idx n) (i : Idx n) :
    columns p (opp i) = opp (columns p i) := by
  cases i
  · exact (opp_opp _).symm
  · rfl

lemma Stage.shape (h : Stage n p A) (r i : Idx n) (hr : pos i < pos r) :
    A r (columns p i) = 0 := by
  cases i with
  | inl j => exact h.dual j j.isLt r hr
  | inr j =>
    cases r with
    | inl l => exact ((f_last l j).not_gt hr).elim
    | inr l =>
      by_contra hne
      obtain ⟨t, ht, he⟩ := h.rows l l.isLt (p j) hne
      have := h.pivot_inj he
      change pos (f j) < pos (f l) at hr
      rw [pos_f, pos_f] at hr
      omega

lemma Stage.signed_frame (h : Stage n p A) :
    ∃ w : Equiv.Perm (Idx n), Signed w ∧ TriFrame A w := by
  let σ : Equiv.Perm (Idx n) :=
    Equiv.ofBijective (columns p) (Finite.injective_iff_bijective.mp h.columns_inj)
  have hs : Signed σ := columns_opp p
  refine ⟨σ.symm, ?_, ?_⟩
  · intro i
    apply σ.injective
    rw [σ.apply_symm_apply, hs, σ.apply_symm_apply]
  · intro r j hr
    obtain ⟨i, rfl⟩ := σ.surjective j
    rw [σ.symm_apply_apply] at hr
    exact h.shape r i hr

end Elim

theorem eliminate (s : Scale k q ord π) (hg : model g) (x : Fin n → ℝ) (h : H) :
    ∃ (a : H) (w : Equiv.Perm (Idx n)),
      a ∈ level s g x ∧ Signed w ∧ TriFrame (g (h*a)) w := by
  obtain ⟨a, ha, _, hp⟩ := Elim.stages s hg x h n le_rfl
  obtain ⟨w, hw, ht⟩ := hp.signed_frame
  exact ⟨a, w, ha, hw, ht⟩

end
end LiuSplit
