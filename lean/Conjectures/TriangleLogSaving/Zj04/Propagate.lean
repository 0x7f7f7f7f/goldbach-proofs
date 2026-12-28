import Conjectures.TriangleLogSaving.Zj04.Base

noncomputable section
open Finset
namespace ZReg

/-- Eliminating one exponential applies a first-order factor of the annihilator. -/
private theorem jet_step (s : Finset (Fin 4)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a b : Fin 4 → ℂ, (∀ i, ‖b i‖ ≤ 16) →
      (∀ i ∉ s, a i = 0) → ∀ u B : ℝ, 0 ≤ B →
      (∀ k : ℕ, k < s.card → ‖J a b k u‖ ≤ B) → ‖J a b s.card u‖ ≤ C * B := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, le_rfl, ?_⟩
    intro a b _ ha u B hB _
    have hz : ∀ i, a i = 0 := fun i => ha i (by simp)
    simpa [J, hz] using hB
  | @insert i s hi ih =>
    obtain ⟨C, hC, step⟩ := ih
    refine ⟨17*C + 16, by linarith, ?_⟩
    intro a b hb ha u B hB h
    rw [card_insert_of_notMem hi] at h ⊢
    let c := fun j => a j * (b j - b i)
    have hc : ∀ j ∉ s, c j = 0 := by
      intro j hj
      by_cases he : j = i
      · simp [c, he]
      · simp [c, ha j (by simp [he, hj])]
    have diff (k : ℕ) : J c b k u = J a b (k+1) u - b i * J a b k u := by
      unfold J
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      dsimp [c]
      ring
    have hb' (k : ℕ) (hk : k ≤ s.card) : ‖b i * J a b k u‖ ≤ 16 * B := by
      rw [norm_mul]
      exact mul_le_mul (hb i) (h k (by omega)) (norm_nonneg _) (by norm_num)
    have hlow (k : ℕ) (hk : k < s.card) : ‖J c b k u‖ ≤ 17 * B := by
      rw [diff]
      exact (norm_sub_le _ _).trans ((add_le_add (h (k+1) (by omega))
        (hb' k hk.le)).trans (by linarith))
    have hlast := step c b hb hc u (17 * B) (by positivity) hlow
    rw [diff] at hlast
    exact (norm_le_norm_sub_add (J a b (s.card+1) u) (b i * J a b s.card u)).trans
      ((add_le_add hlast (hb' _ le_rfl)).trans (by linarith))

private theorem transport (f g : ℝ → Fin 4 → ℂ) (C : ℝ)
    (hd : ∀ t, HasDerivAt f (g t) t) (hg : ∀ t, ‖g t‖ ≤ C * ‖f t‖)
    (u v : ℝ) (hu : u ∈ box) (hv : v ∈ box) :
    ‖f v‖ ≤ ‖f u‖ * Real.exp C := by
  let r : ℝ → ℝ := fun t => u + (v-u)*t
  have hr (t : ℝ) : HasDerivAt r (v-u) t := by
    simpa [r] using (((hasDerivAt_id' t).const_mul (v-u)).const_add u)
  have hfg (t : ℝ) : HasDerivAt (f ∘ r) ((v-u) • g (r t)) t :=
    (hd (r t)).scomp t (hr t)
  have hlen : ‖v-u‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]
    change -1 ≤ u ∧ u ≤ 0 at hu
    change -1 ≤ v ∧ v ≤ 0 at hv
    constructor <;> linarith
  have h := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := f ∘ r) (f' := fun t => (v-u) • g (r t))
    (a := 0) (b := 1) (K := C) (δ := ‖f u‖) (ε := 0)
    (fun t _ => (hfg t).continuousAt.continuousWithinAt)
    (fun t _ => (hfg t).hasDerivWithinAt)
    (by simp [r])
    (by
      intro t _
      rw [norm_smul, add_zero]
      exact (mul_le_of_le_one_left (norm_nonneg _) hlen).trans (hg (r t)))
    1 ⟨zero_le_one, le_rfl⟩
  simpa [r, gronwallBound_ε0] using h

theorem propagate : ∃ A : ℝ, 1 ≤ A ∧ ∀ a b : Fin 4 → ℂ, (∀ i, ‖b i‖ ≤ 16) →
    ∃ M : ℝ, 0 ≤ M ∧ (∀ u ∈ box, ∀ k : ℕ, k ≤ 4 → ‖J a b k u‖ ≤ M) ∧
    ∀ u ∈ box, ∀ B : ℝ, 0 ≤ B → (∀ k : ℕ, k ≤ 3 → ‖J a b k u‖ ≤ B) → M ≤ A * B := by
  obtain ⟨C, hC, step⟩ := jet_step univ
  have hC0 : 0 ≤ C := by linarith
  refine ⟨C * Real.exp C, one_le_mul_of_one_le_of_one_le hC (Real.one_le_exp hC0), ?_⟩
  intro a b hb
  let f := fun (t : ℝ) (i : Fin 4) => J a b i.val t
  let g := fun (t : ℝ) (i : Fin 4) => J a b (i.val + 1) t
  have hd (t : ℝ) : HasDerivAt f (g t) t :=
    hasDerivAt_pi.mpr fun i => derivJ a b i.val t
  have hlow (t : ℝ) (k : ℕ) (hk : k < 4) : ‖J a b k t‖ ≤ ‖f t‖ :=
    norm_le_pi_norm (f t) ⟨k, hk⟩
  have hall (t : ℝ) (k : ℕ) (hk : k ≤ 4) : ‖J a b k t‖ ≤ C * ‖f t‖ := by
    rcases hk.eq_or_lt with rfl | hlt
    · have H := step a b hb (by simp) t ‖f t‖ (norm_nonneg _)
      simp only [card_univ, Fintype.card_fin] at H
      exact H (hlow t)
    · exact (hlow t k hlt).trans (le_mul_of_one_le_left (norm_nonneg _) hC)
  have hg (t : ℝ) : ‖g t‖ ≤ C * ‖f t‖ :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
      hall t (i.val + 1) i.isLt
  obtain ⟨v, hv, hmax⟩ := (show IsCompact box from isCompact_Icc).exists_isMaxOn
    (show box.Nonempty from ⟨0, by simp [box]⟩) (f := fun t => ‖f t‖)
    (fun t _ => (hd t).continuousAt.norm.continuousWithinAt)
  refine ⟨C * ‖f v‖, by positivity, ?_, ?_⟩
  · intro u hu k hk
    exact (hall u k hk).trans (mul_le_mul_of_nonneg_left (hmax hu) hC0)
  · intro u hu B hB h
    have huB : ‖f u‖ ≤ B := (pi_norm_le_iff_of_nonneg hB).mpr fun i =>
      h i.val (by omega)
    calc
      C * ‖f v‖ ≤ C * (‖f u‖ * Real.exp C) :=
        mul_le_mul_of_nonneg_left (transport f g C hd hg u v hu hv) hC0
      _ ≤ C * (B * Real.exp C) := by gcongr
      _ = C * Real.exp C * B := by ring
end ZReg
