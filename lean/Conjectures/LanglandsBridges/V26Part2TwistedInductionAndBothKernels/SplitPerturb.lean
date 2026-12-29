import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.SplitMinimum
import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.SplitIw

/-! Perturbing the weights towards a chosen flag. -/

namespace LiuSplit

noncomputable section

open Filter

variable {n : ℕ}

def gap (w : Equiv.Perm (Idx n)) (i j : Idx n) : ℤ :=
  (pos (w j) : ℤ) - pos (w i)

lemma gap_opp {w : Equiv.Perm (Idx n)} (hw : Signed w) (i j : Idx n) :
    gap w (opp j) (opp i) = gap w i j := by
  rw [gap, gap, hw, hw]
  have h₁ := pos_opp (w i)
  have h₂ := pos_opp (w j)
  omega

lemma gap_add (w : Equiv.Perm (Idx n)) (i j l : Idx n) :
    gap w i j + gap w j l = gap w i l := by unfold gap; omega

lemma gap_zero {w : Equiv.Perm (Idx n)} {i j : Idx n} : gap w i j = 0 ↔ i = j := by
  constructor
  · intro h
    apply w.injective
    apply pos_inj
    unfold gap at h
    omega
  · rintro rfl
    simp [gap]

def Regular (x : Fin n → ℝ) : Prop :=
  ∀ i j : Idx n, i ≠ j → ∀ m : ℤ, (m : ℝ) + wt x i - wt x j ≠ 0

private def dir (w : Equiv.Perm (Idx n)) (i : Fin n) : ℝ :=
  ((2*n - 1 : ℕ) : ℝ) - 2 * pos (w (e i))

private lemma dir_wt {w : Equiv.Perm (Idx n)} (hw : Signed w) (i : Idx n) :
    wt (dir w) i = ((2*n - 1 : ℕ) : ℝ) - 2 * pos (w i) := by
  rcases i with i | i
  · rfl
  · change -dir w i = ((2*n - 1 : ℕ) : ℝ) - 2 * pos (w (opp (e i)))
    rw [hw, dir]
    have h : (pos (opp (w (e i))) : ℝ) + pos (w (e i)) = ((2*n - 1 : ℕ) : ℝ) := by
      exact_mod_cast pos_opp (w (e i))
    linarith

private lemma perturb_wt {w : Equiv.Perm (Idx n)} (hw : Signed w)
    (x : Fin n → ℝ) (u : ℝ) (i j : Idx n) :
    wt (x + u • dir w) i - wt (x + u • dir w) j =
      wt x i - wt x j + 2 * u * gap w i j := by
  have he (l : Idx n) : wt (x + u • dir w) l = wt x l + u * wt (dir w) l := by
    cases l <;> simp [wt, mul_neg, neg_add_rev]
    ring
  rw [he, he, dir_wt hw, dir_wt hw, gap]
  push_cast
  ring

private lemma limit_int (d : ℝ → ℝ) (hd : Continuous d) :
    ∀ᶠ u in nhds 0, ∀ m : ℤ, (m : ℝ) ≤ d u → (m : ℝ) ≤ d 0 := by
  have h : ∀ᶠ u in nhds 0, d u < (⌊d 0⌋ : ℝ) + 1 :=
    hd.continuousAt.eventually (gt_mem_nhds (Int.lt_floor_add_one _))
  filter_upwards [h] with u hu m hm
  have h' : m < ⌊d 0⌋ + 1 := by exact_mod_cast (hm.trans_lt hu)
  exact (show (m : ℝ) ≤ ⌊d 0⌋ by exact_mod_cast (show m ≤ ⌊d 0⌋ by omega)).trans
    (Int.floor_le _)

/-- Decrease positive depth while moving into the flag chamber. At zero
depth the new weights are regular. In either case the newly allowed
entries at exactly the old depth are upper triangular in the flag order. -/
theorem perturb (x : Fin n → ℝ) (r : ℝ) (hr : 0 ≤ r)
    {w : Equiv.Perm (Idx n)} (hw : Signed w) :
    ∃ (y : Fin n → ℝ) (t : ℝ), 0 ≤ t ∧ (0 < r → t < r) ∧
      (r = 0 → t = 0 ∧ Regular y) ∧
      ∀ i j (m : ℤ), t ≤ (m : ℝ) + wt y i - wt y j →
        r ≤ (m : ℝ) + wt x i - wt x j ∧
          ((m : ℝ) + wt x i - wt x j = r → 0 ≤ gap w i j) := by
  let d := fun (i j : Idx n) (u : ℝ) =>
    wt x i - wt x j + 2 * u * gap w i j - max 0 (r-u)
  have hd (i j : Idx n) : Continuous (d i j) := by unfold d; fun_prop
  have he : ∀ᶠ u in nhds 0, ∀ i j (m : ℤ), (m : ℝ) ≤ d i j u → (m : ℝ) ≤ d i j 0 := by
    rw [Filter.eventually_all]
    exact fun i => Filter.eventually_all.mpr fun j => limit_int _ (hd i j)
  obtain ⟨u, hu, he⟩ := ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)) (a := 0)).and
    (he.filter_mono nhdsWithin_le_nhds)).exists
  change 0 < u at hu
  have hineq (i j : Idx n) (m : ℤ)
      (h : max 0 (r-u) ≤ (m : ℝ) + wt (x + u • dir w) i - wt (x + u • dir w) j) :
      r ≤ (m : ℝ) + wt x i - wt x j := by
    rw [add_sub_assoc, perturb_wt hw] at h
    have hh := he i j (-m) (by unfold d; push_cast; linarith)
    simp only [d, Int.cast_neg, mul_zero, zero_mul, add_zero, sub_zero, max_eq_right hr] at hh
    linarith
  refine ⟨x + u • dir w, max 0 (r-u), le_max_left _ _, fun hp => max_lt hp (by linarith), ?_, ?_⟩
  · intro h
    have hz : max 0 (r-u) = 0 := max_eq_left (by linarith)
    refine ⟨hz, ?_⟩
    intro i j hij m hm
    have hi := hineq i j m (hm.symm ▸ hz.le)
    have hj := hineq j i (-m) (by push_cast; linarith)
    push_cast at hj
    rw [add_sub_assoc, perturb_wt hw] at hm
    have heq : u * (gap w i j : ℝ) = 0 := by linarith
    apply hij
    apply (gap_zero (w := w)).mp
    exact_mod_cast (mul_eq_zero.mp heq).resolve_left hu.ne'
  · intro i j m h
    refine ⟨hineq i j m h, ?_⟩
    intro heq
    by_contra! hneg
    have hh : (gap w i j : ℝ) ≤ -1 := by exact_mod_cast (show gap w i j ≤ -1 by omega)
    rw [add_sub_assoc, perturb_wt hw] at h
    linarith [mul_le_mul_of_nonneg_left hh hu.le, le_max_right (0 : ℝ) (r-u)]

end

end LiuSplit
