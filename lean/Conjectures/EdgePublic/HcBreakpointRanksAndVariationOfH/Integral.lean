import Conjectures.EdgePublic.HcBreakpointRanksAndVariationOfH.Lattice

noncomputable section
namespace HcRanks

open MeasureTheory Set

variable (p : ℕ) [Fact p.Prime] {h r : ℕ}
  (a : Fin h → Fin r → ℤ) (x : Fin h → ℝ)

def μ := (volume : Measure ℝ).restrict (Ioi 0)

def F (t : ℝ) : ℝ := M p a (k p x t)

def H := ∫ t, m p a (k p x t) ∂μ

def g : ℝ := 1 - 1 / (p : ℝ)

theorem F_nonneg (t : ℝ) : 0 ≤ F p a x t := Nat.cast_nonneg _

theorem F_anti : AntitoneOn (F p a x) (Ioi 0) := by
  intro t ht u hu htu
  exact Nat.cast_le.mpr (M_mono p a (k_anti p x ht hu htu))

theorem growth_k : ∃ C : ℝ, 0 < C ∧
    ∀ t : ℝ, 0 < t → ∀ i, (k p x t i : ℝ) ≤ C * (1 + |Real.log t|) := by
  let S := ∑ i, |Real.log (x i)|
  have hs : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hp := Real.log_pos (base_gt p)
  refine ⟨(1 + S + Real.log p) / Real.log p, by positivity, ?_⟩
  intro t ht i
  rw [div_mul_eq_mul_div, le_div_iff₀ hp]
  have hh := abs_nonneg (Real.log t)
  cases hk : k p x t i with
  | zero => simp only [Nat.cast_zero, zero_mul]; positivity
  | succ n =>
    have hlt := (lt_k p x ht i n).mp (hk ▸ Nat.lt_succ_self n)
    have hn := pow_pos (base_pos p) n
    have hl := Real.log_le_log (mul_pos hn ht) hlt.le
    rw [Real.log_mul hn.ne' ht.ne', Real.log_pow] at hl
    have hx : Real.log (x i) ≤ S := (le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |Real.log (x j)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    rw [Nat.cast_succ]
    nlinarith [neg_le_abs (Real.log t), mul_nonneg hs hh, mul_nonneg hp.le hh]

theorem growth : ∃ B : ℝ, 0 < B ∧
    ∀ t : ℝ, 0 < t → F p a x t ≤ B * (1 + |Real.log t|) := by
  obtain ⟨C, hC, hc⟩ := growth_k p x
  refine ⟨1 + (h : ℝ) * C * h, by positivity, ?_⟩
  intro t ht
  let b := k p x t
  have hb : ∀ i, b i ≤ ∑ j, b j := fun i =>
    Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hM : F p a x t ≤ (((∑ j, b j) * h : ℕ) : ℝ) := Nat.cast_le.mpr (M_le p a b _ hb)
  rw [Nat.cast_mul, Nat.cast_sum] at hM
  have hsum : ∑ j, (b j : ℝ) ≤ (h : ℝ) * (C * (1 + |Real.log t|)) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hc t ht j)
  refine hM.trans ((mul_le_mul_of_nonneg_right hsum (Nat.cast_nonneg h)).trans ?_)
  nlinarith [abs_nonneg (Real.log t)]

theorem F_zero {t : ℝ} (ht : 0 < t) (ht' : (∑ i, |x i|) ≤ t) :
    F p a x t = 0 := by
  have hle : ∀ i, x i ≤ t := fun i => (le_abs_self _).trans
    ((Finset.single_le_sum (f := fun j => |x j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)).trans ht')
  have hh := M_le p a (0 : Fin h → ℕ) 0 (fun _ => le_rfl)
  rw [zero_mul] at hh
  rw [F, k_zero p x ht hle, Nat.eq_zero_of_le_zero hh, Nat.cast_zero]

theorem integrable_dominated (f : ℝ → ℝ) (hf : AntitoneOn f (Ioi 0))
    (hn : ∀ t, 0 ≤ f t) (hd : ∀ t, 0 < t → f t ≤ F p a x t) :
    Integrable f μ := by
  let R := ∑ i, |x i|
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨B, _, hB⟩ := growth p a x
  have hlog : IntegrableOn Real.log (Ioc 0 R) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mp intervalIntegral.intervalIntegrable_log'
  have hc : IntegrableOn (fun _ => (1 : ℝ)) (Ioc 0 R) :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hg : IntegrableOn (fun t => B * (1 + |Real.log t|)) (Ioc 0 R) :=
    (Integrable.add hc (Integrable.abs hlog)).const_mul B
  change IntegrableOn f (Ioi 0)
  apply IntegrableOn.of_inter_support measurableSet_Ioi
  have hsub : Ioi (0 : ℝ) ∩ Function.support f ⊆ Ioc 0 R := by
    rintro t ⟨ht, hne⟩
    refine ⟨ht, le_of_not_gt fun h => hne ?_⟩
    exact le_antisymm ((hd t ht).trans_eq (F_zero p a x ht h.le)) (hn t)
  refine IntegrableOn.mono_set ?_ hsub
  rw [integrableOn_iff_comap_subtypeVal measurableSet_Ioc] at hg ⊢
  have ha : Antitone (f ∘ (↑) : Ioc 0 R → ℝ) :=
    fun t u htu => hf t.property.1 u.property.1 htu
  refine hg.mono' ha.measurable.aestronglyMeasurable (Filter.Eventually.of_forall ?_)
  intro t
  simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (hn _)]
  exact (hd _ t.property.1).trans (hB _ t.property.1)

theorem F_int : Integrable (F p a x) μ :=
  integrable_dominated p a x _ (F_anti p a x) (F_nonneg p a x) (fun _ _ => le_rfl)

theorem scale_int : Integrable (fun t => F p a x (p * t)) μ := by
  have hp := base_pos p
  refine integrable_dominated p a x _ ?_ (fun _ => F_nonneg p a x _) ?_
  · intro t ht u hu htu
    exact F_anti p a x (mul_pos hp ht) (mul_pos hp hu) (mul_le_mul_of_nonneg_left htu hp.le)
  · intro t ht
    exact F_anti p a x ht (mul_pos hp ht) (le_mul_of_one_le_left ht.le (base_gt p).le)

theorem m_ae :
    (fun t => m p a (k p x t)) =ᵐ[μ] fun t => F p a x t - F p a x (p * t) := by
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
  simp only [F, m, k_shift p x ht]

theorem m_int : Integrable (fun t => m p a (k p x t)) μ :=
  ((F_int p a x).sub (scale_int p a x)).congr (m_ae p a x).symm

theorem H_eq : H p a x = g p * ∫ t, F p a x t ∂μ := by
  rw [H, integral_congr_ae (m_ae p a x), integral_sub (F_int p a x) (scale_int p a x)]
  unfold μ g
  rw [integral_comp_mul_left_Ioi _ _ (base_pos p), mul_zero, smul_eq_mul, one_div,
    sub_mul, one_mul]

end HcRanks
