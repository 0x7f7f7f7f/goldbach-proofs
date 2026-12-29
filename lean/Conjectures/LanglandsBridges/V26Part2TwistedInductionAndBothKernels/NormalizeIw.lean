import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.NormalizeOrder

/-!
For the Iwahori subgroup, the upper entry between the last coordinate
and its opposite is strictly small. This fills the one possible gap in
the weight ordering when the final coordinate is negative.
-/

namespace LiuSplit.Normalize
noncomputable section
open LiuInert.Inert (Scale)

variable {n q : ℕ} {k H : Type} [NontriviallyNormedField k] [Group H]
  {ord : k → ℤ} {π : k} {g : H →* Mat k n} {b : H}
  {x : Fin n → ℝ} {i j : Fin n}

theorem iw_diag (s : Scale k q ord π) (hg : model g) (hb : Iw g b) (i : Idx n) :
    ‖g b i i‖ = 1 := by
  have hi : Iw g b⁻¹ := (iw_eq_level s hg _).mpr
    ((level s g _).inv_mem ((iw_eq_level s hg b).mp hb))
  have hprod : (g b * g b⁻¹) i i = 1 := by rw [← map_mul, mul_inv_cancel, map_one,
    Matrix.one_apply_eq]
  obtain ⟨l, h₁, h₂, h⟩ := ord_mul_entry s (hprod.trans_ne one_ne_zero)
  rw [hprod, s.ord_one, Int.cast_zero] at h
  have h₁' := (norm_le_one_iff s h₁).mp (hb.1 i l)
  have h₂' := (norm_le_one_iff s h₂).mp (hi.1 l i)
  have hle : ord (g b i l) + ord (g b⁻¹ l i) ≤ 0 := by exact_mod_cast h
  have he : l = i := by
    apply pos_inj
    rcases lt_trichotomy (pos l) (pos i) with hlt | he | hgt
    · have := (norm_lt_one_iff s h₁).mp (hb.2 i l hlt)
      omega
    · exact he
    · have := (norm_lt_one_iff s h₂).mp (hi.2 l i hgt)
      omega
  subst l
  rw [s.hn _ h₁, show ord (g b i i) = 0 by omega, neg_zero, zpow_zero]

private lemma sum_small (s : Scale k q ord π) {ι : Type} (T : Finset ι) (v : ι → k)
    (hv : ∀ l ∈ T, ‖v l‖ < 1) : ‖∑ l ∈ T, v l‖ < 1 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert l T hl ih =>
    rw [Finset.sum_insert hl]
    exact (s.ds.na _ _).trans_lt (max_lt (hv l (Finset.mem_insert_self _ _))
      (ih fun i hi => hv i (Finset.mem_insert_of_mem hi)))

theorem iw_last (s : Scale k q ord π) (hg : model g) (hb : Iw g b)
    (l : Fin n) (hl : l.val+1 = n) : ‖g b (e l) (f l)‖ < 1 := by
  let v := fun i => g b (e i) (f l) * g b (f i) (f l)
  have hq : ∑ i, v i = 0 := hg.column_Q b (f l)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)] at hq
  have hs : ‖∑ i ∈ Finset.univ.erase l, v i‖ < 1 := by
    apply sum_small s
    intro i hi
    have hne := Finset.ne_of_mem_erase hi
    have hlt : pos (f l) < pos (f i) := by rw [pos_f, pos_f]; omega
    unfold v
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hb.1 (e i) (f l))).trans_lt
      (hb.2 _ _ hlt)
  rw [eq_neg_of_add_eq_zero_right hq, norm_neg] at hs
  unfold v at hs
  rwa [norm_mul, iw_diag s hg hb, mul_one] at hs

lemma Chamber.weight_bound (h : Chamber x) (i : Idx n) :
    -(1/2) ≤ wt x i ∧ wt x i ≤ 1/2 := by
  apply abs_le.mp
  rcases i with i | i <;> simpa [wt] using h.bound i

lemma Chamber.dominates (h : Chamber x) (hij : i < j) : |x j| ≤ x i := by
  have hi : 0 ≤ x i := h.positive i (by omega)
  exact (h.ordered hij.le).trans (abs_of_nonneg hi).le

lemma Chamber.anti (h : Chamber x) : Antitone x := by
  intro l m hlm
  rcases hlm.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (le_abs_self _).trans (h.dominates hlt)

lemma Chamber.small (h : Chamber x) (s : Scale k q ord π) (hg : model g) (hb : Iw g b)
    (r c : Idx n) (hc : wt x r < wt x c) : ‖g b r c‖ < 1 := by
  by_cases hlt : pos c < pos r
  · exact hb.2 r c hlt
  rcases r with r | r <;> rcases c with c | c
  · exact ((h.anti (show r ≤ c from le_of_not_gt hlt)).not_gt hc).elim
  · change x r < -x c at hc
    rcases lt_trichotomy r c with hrc | rfl | hcr
    · exact ((neg_le_abs _).trans (h.dominates hrc)).not_gt hc |>.elim
    · by_cases hr : r.val+1 = n
      · exact iw_last s hg hb r hr
      · have := h.positive r (by omega)
        linarith
    · have := (neg_le_abs _).trans (h.dominates hcr)
      linarith
  · change ¬c.val < 2*n - 1 - r.val at hlt
    omega
  · change ¬2*n - 1 - c.val < 2*n - 1 - r.val at hlt
    change -x r < -x c at hc
    exact (neg_le_neg (h.anti (show c ≤ r by omega))).not_gt hc |>.elim

theorem Chamber.level_mem (h : Chamber x) (s : Scale k q ord π) (hg : model g) (hb : Iw g b) :
    b ∈ level s g x := by
  have hw : Within ord x 0 (g b) := by
    intro i j hn
    rcases lt_or_ge (wt x i) (wt x j) with hlt | hge
    · have hp := (norm_lt_one_iff s hn).mp (h.small s hg hb i j hlt)
      have hp' : (1 : ℝ) ≤ ord (g b i j) := by
        exact_mod_cast (show 1 ≤ ord (g b i j) from hp)
      linarith only [hp', (h.weight_bound i).1, (h.weight_bound j).2]
    · have hp := (norm_le_one_iff s hn).mp (hb.1 i j)
      have hp' : (0 : ℝ) ≤ ord (g b i j) := by exact_mod_cast hp
      linarith
  exact ⟨hw, hg.within_inv hw⟩

end
end LiuSplit.Normalize
