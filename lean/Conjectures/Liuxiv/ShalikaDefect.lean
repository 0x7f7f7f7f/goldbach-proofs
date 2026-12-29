import Mathlib

theorem Conjectures.Liuxiv.ShalikaDefect : (∀ (I : Type) [Fintype I] [DecidableEq I] (q : ℝ), 2 ≤ q →
  let P := fun α : I → ℂ => ∏ i, (1 - α i / (q : ℂ))
  let b := 1 - q⁻¹
  (∀ α, P α = 0 ↔ ∃ i, α i = (q : ℂ)) ∧
  ∀ α, (∀ i, ‖α i‖ = 1) →
    let d := fun i => ‖1 - α i‖ ^ 2 / (q * b ^ 2)
    let L := 1 + ∑ i, d i
    0 < b ^ Fintype.card I ∧ b ^ Fintype.card I ≤ ‖P α‖ ∧
    L ≤ (‖P α‖ / b ^ Fintype.card I) ^ 2 ∧
    (L = (‖P α‖ / b ^ Fintype.card I) ^ 2 ↔
      ∀ i j, α i ≠ 1 → α j ≠ 1 → i = j)) := by
  intro I _ _ q hq P b
  have hq_pos : 0 < q := by linarith
  have hq_ne : (q : ℂ) ≠ 0 := by exact_mod_cast hq_pos.ne'
  have hb_pos : 0 < b := by
    change 0 < 1 - q⁻¹
    have : q⁻¹ < 1 := (inv_lt_one_iff₀).mpr (Or.inr (by linarith))
    linarith
  constructor
  · intro α
    simp only [P, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero]
    refine exists_congr fun i => ?_
    rw [eq_comm, div_eq_iff hq_ne, one_mul]
  · intro α hα d L
    have hd_nonneg : ∀ i, 0 ≤ d i := fun i => by
      change 0 ≤ ‖1 - α i‖ ^ 2 / (q * b ^ 2)
      positivity
    have hd_zero : ∀ i, d i = 0 ↔ α i = 1 := fun i => by
      change ‖1 - α i‖ ^ 2 / (q * b ^ 2) = 0 ↔ α i = 1
      have hden : q * b ^ 2 ≠ 0 := mul_ne_zero hq_pos.ne' (pow_ne_zero 2 hb_pos.ne')
      rw [div_eq_zero_iff, or_iff_left hden, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, eq_comm]
    have hfac : ∀ i, ‖1 - α i / (q : ℂ)‖ ^ 2 = b ^ 2 * (1 + d i) := fun i => by
      have hz : (α i).re ^ 2 + (α i).im ^ 2 = 1 := by
        have h := congrArg (fun x : ℝ => x ^ 2) (hα i)
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
        linarith
      have h1 : ‖1 - α i / (q : ℂ)‖ ^ 2 = (1 - (α i).re / q) ^ 2 + ((α i).im / q) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp [Complex.div_ofReal_re, Complex.div_ofReal_im]
        ring
      have h2 : ‖1 - α i‖ ^ 2 = (1 - (α i).re) ^ 2 + (α i).im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp
        ring
      rw [h1, show d i = ‖1 - α i‖ ^ 2 / (q * b ^ 2) from rfl, h2]
      change (1 - (α i).re / q) ^ 2 + ((α i).im / q) ^ 2 =
        (1 - q⁻¹) ^ 2 * (1 + ((1 - (α i).re) ^ 2 + (α i).im ^ 2) / (q * (1 - q⁻¹) ^ 2))
      have hb_ne : 1 - q⁻¹ ≠ 0 := hb_pos.ne'
      have hq1_ne : q - 1 ≠ 0 := by linarith
      field_simp [hq_pos.ne', hb_ne, hq1_ne]
      linear_combination (1 - q) * hz
    have hnormP : ‖P α‖ ^ 2 = (b ^ Fintype.card I) ^ 2 * ∏ i, (1 + d i) := by
      calc ‖P α‖ ^ 2
          = (∏ i, ‖1 - α i / (q : ℂ)‖) ^ 2 := by simp [P, norm_prod]
        _ = ∏ i, ‖1 - α i / (q : ℂ)‖ ^ 2 := by rw [← Finset.prod_pow]
        _ = ∏ i, (b ^ 2 * (1 + d i)) := Finset.prod_congr rfl fun i _ => hfac i
        _ = (∏ _i : I, b ^ 2) * ∏ i, (1 + d i) := Finset.prod_mul_distrib
        _ = (b ^ Fintype.card I) ^ 2 * ∏ i, (1 + d i) := by
              simp [Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm]
    have hbp : 0 < b ^ Fintype.card I := pow_pos hb_pos _
    have hprod : (‖P α‖ / b ^ Fintype.card I) ^ 2 = ∏ i, (1 + d i) := by
      rw [div_pow, hnormP, mul_div_cancel_left₀ _ (pow_pos hbp 2).ne']
    have hind : ∀ s : Finset I,
        1 + ∑ i ∈ s, d i ≤ ∏ i ∈ s, (1 + d i) ∧
        (1 + ∑ i ∈ s, d i = ∏ i ∈ s, (1 + d i) ↔
          ∀ i ∈ s, ∀ j ∈ s, d i ≠ 0 → d j ≠ 0 → i = j) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha]
        have hda : 0 ≤ d a := hd_nonneg a
        have hS : 0 ≤ ∑ i ∈ s, d i := Finset.sum_nonneg fun i _ => hd_nonneg i
        have h1da : 0 < 1 + d a := by linarith
        have hle : 1 + (d a + ∑ i ∈ s, d i) ≤ (1 + d a) * ∏ i ∈ s, (1 + d i) := by
          nlinarith [ih.1]
        refine ⟨hle, ?_⟩
        constructor
        · intro heq
          have hS0 : d a * ∑ i ∈ s, d i = 0 := by nlinarith [ih.1]
          have hQ : 1 + ∑ i ∈ s, d i = ∏ i ∈ s, (1 + d i) := by nlinarith [ih.1]
          have hdisj := mul_eq_zero.mp hS0
          have hs_eq := ih.2.mp hQ
          intro i hi j hj hdi hdj
          rcases Finset.mem_insert.mp hi with rfl | his <;>
          rcases Finset.mem_insert.mp hj with rfl | hjs
          · rfl
          · rcases hdisj with h0 | hsum0
            · exact (hdi h0).elim
            · exact (hdj ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => hd_nonneg k).mp hsum0 j hjs)).elim
          · rcases hdisj with h0 | hsum0
            · exact (hdj h0).elim
            · exact (hdi ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => hd_nonneg k).mp hsum0 i his)).elim
          · exact hs_eq i his j hjs hdi hdj
        · intro huniq
          have hQ : 1 + ∑ i ∈ s, d i = ∏ i ∈ s, (1 + d i) :=
            ih.2.mpr fun i hi j hj => huniq i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
          have hS0 : d a * ∑ i ∈ s, d i = 0 := by
            by_cases hda0 : d a = 0
            · simp [hda0]
            · have hall : ∀ j ∈ s, d j = 0 := fun j hj => by
                by_contra hdj0
                exact ha (huniq a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj) hda0 hdj0 ▸ hj)
              simp [Finset.sum_eq_zero hall]
          nlinarith [hQ, hS0]
    have hL := hind Finset.univ
    have hL_le : L ≤ (‖P α‖ / b ^ Fintype.card I) ^ 2 := by
      rw [hprod]
      exact hL.1
    have hb_le : b ^ Fintype.card I ≤ ‖P α‖ := by
      have h1_le_L : 1 ≤ L := by
        change 1 ≤ 1 + ∑ i, d i
        have : 0 ≤ ∑ i, d i := Finset.sum_nonneg fun i _ => hd_nonneg i
        linarith
      have h1_le_sq : 1 ≤ (‖P α‖ / b ^ Fintype.card I) ^ 2 := le_trans h1_le_L hL_le
      have h1_le_div : 1 ≤ ‖P α‖ / b ^ Fintype.card I := by
        nlinarith [div_nonneg (norm_nonneg (P α)) hbp.le]
      exact (one_le_div hbp).mp h1_le_div
    refine ⟨hbp, hb_le, hL_le, ?_⟩
    rw [hprod]
    change 1 + ∑ i ∈ Finset.univ, d i = ∏ i ∈ Finset.univ, (1 + d i) ↔ _
    rw [hL.2]
    simp only [Finset.mem_univ, true_imp_iff, ne_eq, hd_zero]
