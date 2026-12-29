import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.Chart

noncomputable section
open scoped Classical
namespace EMF

theorem tangent_lin (i : J) : lin (tangent i) := by
  revert i
  unfold lin out
  decide +kernel

theorem tangent_injective : Function.Injective tangent := by
  unfold Function.Injective
  decide +kernel

namespace OutTable

def rows : List L := e 6 :: (List.ofFn tangent ++ List.ofFn deep)

theorem distinct : rows.Nodup := by decide +kernel

theorem valid : ∀ a ∈ rows, out a := by
  unfold out
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem closed : ∀ a ∈ rows, ∀ i : I, (out (a + e i) → a + e i ∈ rows) ∧
    (out (a - e i) → a - e i ∈ rows) := by
  unfold out
  decide +kernel

private theorem norm_squares (a : L) : 24 * D a a =
    (a 0) ^ 2 + 6 * (2 * a 1 - a 0) ^ 2 +
    2 * (3 * a 2 - 2 * a 0) ^ 2 + 6 * (2 * a 3 - a 2) ^ 2 +
    (4 * a 4 - 3 * a 0) ^ 2 +
    2 * (3 * a 5 - 2 * a 4) ^ 2 + 6 * (2 * a 6 - a 5) ^ 2 := by
  simp [D, Fin.sum_univ_succ]
  ring

private theorem norm_pos (a : L) (ha : a ≠ 0) : 0 < D a a := by
  by_contra hn
  have hz :
      (a 0) ^ 2 = 0 ∧ (2 * a 1 - a 0) ^ 2 = 0 ∧
      (3 * a 2 - 2 * a 0) ^ 2 = 0 ∧ (2 * a 3 - a 2) ^ 2 = 0 ∧
      (4 * a 4 - 3 * a 0) ^ 2 = 0 ∧ (3 * a 5 - 2 * a 4) ^ 2 = 0 ∧
      (2 * a 6 - a 5) ^ 2 = 0 := by
    have h := norm_squares a
    have h₀ := sq_nonneg (a 0)
    have h₁ := sq_nonneg (2 * a 1 - a 0)
    have h₂ := sq_nonneg (3 * a 2 - 2 * a 0)
    have h₃ := sq_nonneg (2 * a 3 - a 2)
    have h₄ := sq_nonneg (4 * a 4 - 3 * a 0)
    have h₅ := sq_nonneg (3 * a 5 - 2 * a 4)
    have h₆ := sq_nonneg (2 * a 6 - a 5)
    omega
  simp only [sq_eq_zero_iff] at hz
  have hall : a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 0 ∧
      a 4 = 0 ∧ a 5 = 0 ∧ a 6 = 0 := by omega
  apply ha
  rcases hall with ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆⟩
  funext i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · exact h₅
  · exact h₆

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
  · rw [norm_sub, ha.1, hnorm] at hpos ⊢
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

theorem complete {a : L} (ha : out a) : a ∈ rows := by
  generalize hn : size a = n
  induction n using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    by_cases h : a = e 6
    · exact h.symm ▸ (show e 6 ∈ rows from List.mem_cons_self)
    obtain ⟨b, hb, hs, i, hi⟩ := descend a ha h
    have hm := ih (size b) (hs.trans_eq hn) hb rfl
    rcases hi with rfl|rfl
    · exact (closed b hm i).1 ha
    · exact (closed b hm i).2 ha

end OutTable

open OutTable in
theorem sum_out {A : Type} [AddCommMonoid A] {S : Finset L}
    (hS : ∀ a, a ∈ S ↔ out a) (f : L → A) :
    ∑ b ∈ S, f b = f (e 6) + (∑ i : J, f (tangent i)) + ∑ i : H, f (deep i) := by
  have he : S = rows.toFinset := by
    ext a
    rw [hS, List.mem_toFinset]
    exact ⟨complete, valid a⟩
  rw [he]
  calc
    _ = (rows.map f).sum := by
      rw [Finset.sum_list_map_count]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [List.count_eq_one_of_mem distinct (List.mem_toFinset.mp ha), one_smul]
    _ = _ := by
      simp only [rows, List.map_cons, List.map_append, List.map_ofFn, List.sum_cons,
        List.sum_append, List.sum_ofFn, Function.comp_apply, add_assoc]

end EMF
