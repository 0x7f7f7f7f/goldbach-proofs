import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.SplitBand

/-! Pairing of the first unremoved entries. The absence of a long root is
proved from the quadratic form itself, so the argument works in characteristic two. -/

namespace LiuSplit

open LiuInert.Inert (Scale)

variable {k H : Type} [NontriviallyNormedField k] [Group H] {q n : ℕ}
  {ord : k → ℤ} {π : k} {g : H →* Mat k n} {a : H}
  {x : Fin n → ℝ} {r : ℝ} {w : Equiv.Perm (Idx n)} {d : ℤ} {i j : Idx n}

/-- A nonzero sum detects a summand of at most its valuation. -/
lemma ord_sum_witness (s : Scale k q ord π) {ι : Type} {F : Finset ι}
    {u v : ι → k} (h : ∑ l ∈ F, u l * v l ≠ 0) :
    ∃ l ∈ F, u l ≠ 0 ∧ v l ≠ 0 ∧
      (ord (u l) : ℝ) + ord (v l) ≤ ord (∑ j ∈ F, u j * v j) := by
  have hn : F.Nonempty := Finset.nonempty_of_ne_empty (by rintro rfl; simp at h)
  obtain ⟨l, hl, hh⟩ := Finset.exists_max_image F (fun l => ‖u l * v l‖) hn
  obtain ⟨hp, ho⟩ := ord_of_norm_le s h (LiuInert.Inert.nsum s.ds.na F _ (norm_nonneg _) hh)
  have hu := left_ne_zero_of_mul hp
  have hv := right_ne_zero_of_mul hp
  rw [s.ord_mul hu hv, Int.cast_add] at ho
  exact ⟨l, hl, hu, hv, ho⟩

lemma Band.paired (ha : Band ord x r w d (g a - 1)) (s : Scale k q ord π)
    (hg : model g) (hw : Signed w) (hr : 0 ≤ r) (hd : 0 < d) (he : gap w i j = d) :
    ¬ Tight ord x r ((g a - 1) + (g a⁻¹ - 1)) i j := by
  intro h
  have ht := h.neg s
  have hm : -((g a - 1) + (g a⁻¹ - 1)) = (g a - 1) * (g a⁻¹ - 1) := by
    rw [sub_mul, mul_sub, ← map_mul, mul_inv_cancel, map_one, mul_one, one_mul]
    abel
  rw [hm] at ht
  have := (ha.mul s hr (ha.inv hg hw)).bound _ _ ht
  omega

lemma model.q_column_diff (hg : model g) (a : H) (j : Idx n) :
    Q (fun l => (g a - 1) l j) = -(g a - 1) (opp j) j := by
  have he : (Pi.single j 1 : Idx n → k) + (fun l => (g a - 1) l j) = fun l => g a l j := by
    funext l
    rw [Pi.add_apply, Matrix.sub_apply, Matrix.one_apply, Pi.single_apply]
    abel
  have h := pol_eq (Pi.single j 1) (fun l => (g a - 1) l j)
  rw [pol_single, he, hg.column_Q, Q_single, sub_zero, zero_sub] at h
  rw [h, neg_neg]

lemma Band.not_opposite (ha : Band ord x r w d (g a - 1)) (s : Scale k q ord π)
    (hg : model g) (hw : Signed w) (hr : 0 ≤ r) (hd : 0 < d) (he : gap w i j = d)
    (ht : Tight ord x r (g a - 1) i j) : i ≠ opp j := by
  intro h
  subst i
  have hn : Q (fun l => (g a - 1) l j) ≠ 0 := by
    rw [hg.q_column_diff]
    exact neg_ne_zero.mpr ht.1
  unfold Q at hn
  obtain ⟨l, _, h₁, h₂, hh⟩ := ord_sum_witness s
    (u := fun l => (g a - 1) (e l) j) (v := fun l => (g a - 1) (f l) j) hn
  change _ ≤ (ord (Q (fun l => (g a - 1) l j)) : ℝ) at hh
  rw [hg.q_column_diff, ord_neg_eq s ht.1] at hh
  have h₃ := ha.within _ _ h₁
  have h₄ := ha.within _ _ h₂
  have h₅ := ht.2
  rw [wt_opp] at h₅
  rw [wt_e] at h₃
  rw [wt_f] at h₄
  have h₆ := ha.bound (e l) j ⟨h₁, by rw [wt_e]; linarith⟩
  have h₇ := ha.bound (f l) j ⟨h₂, by rw [wt_f]; linarith⟩
  have h₈ : gap w (opp j) (e l) = gap w (f l) j := by
    simpa only [opp_f] using gap_opp hw (f l) j
  have h₉ := gap_add w (opp j) (e l) j
  omega

lemma Band.diagonal (ha : Band ord x r w 0 (g a - 1)) (s : Scale k q ord π)
    (hg : model g) (hw : Signed w) (hr : 0 ≤ r) (i : Idx n)
    (hn : g a i i * g a⁻¹ i i - 1 ≠ 0) :
    r < (ord (g a i i * g a⁻¹ i i - 1) : ℝ) := by
  let F := Finset.univ.erase i
  let u := fun l => (g a - 1) i l
  let v := fun l => (g a⁻¹ - 1) l i
  have he : ∑ l ∈ F, u l * v l = -(g a i i * g a⁻¹ i i - 1) := by
    have h : (g a * g a⁻¹) i i = 1 := by rw [← map_mul, mul_inv_cancel, map_one, Matrix.one_apply_eq]
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h
    have hsum : ∑ l ∈ F, u l * v l = ∑ l ∈ F, g a i l * g a⁻¹ l i := by
      refine Finset.sum_congr rfl fun l hl => ?_
      have hn := Finset.ne_of_mem_erase hl
      simp [u, v, Matrix.one_apply_ne hn, Matrix.one_apply_ne hn.symm]
    rw [hsum, neg_sub]
    exact eq_sub_of_add_eq' h
  by_contra! h
  obtain ⟨l, hl, h₁, h₂, h₃⟩ := ord_sum_witness s (F := F) (u := u) (v := v)
    (by rw [he]; exact neg_ne_zero.mpr hn)
  rw [he, ord_neg_eq s hn] at h₃
  have hb := ha.inv hg hw
  have h₄ := ha.within i l h₁
  have h₅ := hb.within l i h₂
  dsimp only [u, v] at h₃
  have h₆ := ha.bound i l ⟨h₁, by linarith⟩
  have h₇ := hb.bound l i ⟨h₂, by linarith⟩
  have h₈ := gap_add w i l i
  have h₉ := (gap_zero (w := w) (i := i) (j := i)).mpr rfl
  exact Finset.ne_of_mem_erase hl ((gap_zero (w := w)).mp (by omega))

end LiuSplit
