import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.Translation

noncomputable section
open scoped Classical
namespace ERL.Saturation

abbrev J := Fin 27
def key : J → L :=
  ![![0,0,0,0,0,0,1],
    ![0,0,0,0,0,1,1],
    ![0,0,0,0,1,1,1],
    ![1,0,0,0,1,1,1],
    ![1,0,1,0,1,1,1],
    ![1,1,0,0,1,1,1],
    ![1,0,1,1,1,1,1],
    ![1,1,1,0,1,1,1],
    ![1,1,1,1,1,1,1],
    ![2,1,1,0,1,1,1],
    ![2,1,1,0,2,1,1],
    ![2,1,1,1,1,1,1],
    ![2,1,1,0,2,2,1],
    ![2,1,1,1,2,1,1],
    ![2,1,2,1,1,1,1],
    ![2,1,1,1,2,2,1],
    ![2,1,2,1,2,1,1],
    ![2,1,2,1,2,2,1],
    ![3,1,2,1,2,1,1],
    ![3,1,2,1,2,2,1],
    ![3,2,2,1,2,1,1],
    ![3,1,2,1,3,2,1],
    ![3,2,2,1,2,2,1],
    ![3,2,2,1,3,2,1],
    ![4,2,2,1,3,2,1],
    ![4,2,3,1,3,2,1],
    ![4,2,3,2,3,2,1]]

theorem inject : Function.Injective key := by
  unfold Function.Injective
  decide +kernel

theorem outside (i : J) : out (key i) := by
  revert i
  unfold out Rt
  decide +kernel

private def rows := List.ofFn key

set_option maxHeartbeats 10000000 in
theorem closed : ∀ a ∈ rows, ∀ i : I, (out (a + e i) → a + e i ∈ rows) ∧
    (out (a - e i) → a - e i ∈ rows) := by
  unfold out Rt
  decide +kernel

private theorem norm_sub (a b : L) :
    D (a - b) (a - b) = D a a + D b b - ip b a := by
  simp only [ip, D, Pi.sub_apply, Fin.sum_univ_succ]
  ring

private theorem spread (a : L) :
    ∑ i, (a - e 6) i * ip (e i) a = D (a - e 6) (a - e 6) + D a a - 1 := by
  simp [ip, D, e, Fin.sum_univ_succ]
  ring

private def size (a : L) := ∑ i, (a i).natAbs

/-- Away from e 6 a simple-root step can reduce the sum of absolute coordinates.
Its sign is determined by the coordinate, without a separate positivity test. -/
private theorem descend (a : L) (ha : out a) (hne : a ≠ e 6) :
    ∃ b : L, out b ∧ size b < size a ∧ ∃ i, a = b + e i ∨ a = b - e i := by
  have hs : 0 < ∑ i, (a - e 6) i * ip (e i) a := by
    rw [spread, ha.1, add_sub_cancel_right]
    exact norm_pos _ (sub_ne_zero.mpr hne)
  obtain ⟨i, hi⟩ : ∃ i, 0 < (a - e 6) i * ip (e i) a := by
    by_contra! h
    exact hs.not_ge (Finset.sum_nonpos fun i _ => h i)
  have hi6 : i ≠ 6 := by
    rintro rfl
    simp [e, ha.2] at hi
  rw [Pi.sub_apply, e, ite_eq_right hi6.symm, sub_zero] at hi
  obtain ⟨b, hb, hi', hip⟩ :
      ∃ b : L, (b = e i ∨ b = -e i) ∧ (a i - b i).natAbs < (a i).natAbs ∧
        0 < ip b a := by
    rcases mul_pos_iff.mp hi with ⟨hp,hq⟩ | ⟨hp,hq⟩
    · exact ⟨e i, Or.inl rfl, by simp only [e, ite_true]; omega, hq⟩
    · have he : ip (-e i) a = -ip (e i) a := by
        simp only [ip, D, Pi.neg_apply, neg_mul, mul_neg, Finset.sum_neg_distrib]
        ring
      exact ⟨-e i, Or.inr rfl, by simp only [Pi.neg_apply, e, ite_true]; omega,
        by rw [he]; exact neg_pos.mpr hq⟩
  have hzero (j : I) (hj : i ≠ j) : b j = 0 := by
    rcases hb with rfl|rfl <;> simp [e, hj]
  have he6 : (a - b) 6 = 1 := by rw [Pi.sub_apply, hzero 6 hi6, sub_zero, ha.2]
  have hnorm : D b b = 1 := by
    have hh : ∀ j : I, D (e j) (e j) = 1 ∧ D (-e j) (-e j) = 1 := by decide +kernel
    rcases hb with rfl|rfl
    · exact (hh i).1
    · exact (hh i).2
  have hpos := norm_pos (a - b) (by
    intro h
    rw [h, Pi.zero_apply] at he6
    contradiction)
  refine ⟨a - b, ⟨?_, he6⟩, ?_, i, ?_⟩
  · unfold Rt
    rw [norm_sub, ha.1, hnorm] at hpos ⊢
    omega
  · apply Finset.sum_lt_sum
    · intro j _
      by_cases hij : i = j
      · subst j
        exact hi'.le
      · rw [Pi.sub_apply, hzero j hij, sub_zero]
    · exact ⟨i, Finset.mem_univ _, hi'⟩
  · rcases hb with rfl|rfl
    · exact Or.inl (sub_add_cancel _ _).symm
    · exact Or.inr (by simp)

private theorem complete {a : L} (ha : out a) : a ∈ rows := by
  generalize hn : size a = n
  induction n using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    by_cases h : a = e 6
    · exact h.symm ▸ (show e 6 ∈ rows by decide +kernel)
    obtain ⟨b, hb, hs, i, hi⟩ := descend a ha h
    have hm := ih (size b) (hs.trans_eq hn) hb rfl
    rcases hi with rfl|rfl
    · exact (closed b hm i).1 ha
    · exact (closed b hm i).2 ha


theorem cover {a : L} (ha : out a) : ∃ i, key i = a := by
  simpa only [rows, List.mem_ofFn, Set.mem_range] using complete ha

end ERL.Saturation
