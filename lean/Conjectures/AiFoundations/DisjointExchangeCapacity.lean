import Mathlib

theorem Conjectures.AiFoundations.DisjointExchangeCapacity : (by
  classical
  exact ∀ (I J : Type) [Fintype I] [Fintype J] (u : I → ℝ) (l : ℝ),
    0 ≤ l → (∀ i, 0 ≤ u i) →
    let alloc := fun (x b : I → ℝ) (c : J → ℝ) =>
      ∃ (a : I → ℝ) (P : I → J → ℝ),
        (∀ i, 0 ≤ a i ∧ a i ≤ b i ∧ a i + ∑ j, P i j = x i) ∧
        (∀ i j, 0 ≤ P i j) ∧ (∀ j, (∑ i, P i j) ≤ c j)
    let need := fun (x b : I → ℝ) => ∑ i, max (x i - b i) 0
    (∀ (x b : I → ℝ) (c : J → ℝ), (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ b i) →
      (∀ j, 0 ≤ c j) → (alloc x b c ↔ need x b ≤ ∑ j, c j)) ∧
    ((∀ (x b : I → ℝ) (c : J → ℝ), (∀ i, 0 ≤ x i ∧ x i ≤ u i) →
       (∀ i, l ≤ b i) → (∀ j, l ≤ c j) → alloc x b c) ↔
        (∑ i, max (u i - l) 0) ≤ (Fintype.card J : ℝ) * l)) := by
  intro I J _ _ u l hl hu alloc need
  have crit (x b : I → ℝ) (c : J → ℝ) (hx : ∀ i, 0 ≤ x i) (hb : ∀ i, 0 ≤ b i)
      (hc : ∀ j, 0 ≤ c j) : alloc x b c ↔ need x b ≤ ∑ j, c j := by
    constructor
    · rintro ⟨a,P,ha,hp,hpc⟩
      have le (i) : max (x i - b i) 0 ≤ ∑ j, P i j :=
        max_le (by linarith [(ha i).2.1,(ha i).2.2]) (Finset.sum_nonneg (fun j _ => hp i j))
      apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => le i)).trans
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun j _ => hpc j
    · intro h
      let C := ∑ j, c j
      let d := fun i => max (x i - b i) 0
      have hd (i) : 0 ≤ d i := le_max_right _ _
      have hdn (i) : d i ≤ C :=
        (Finset.single_le_sum (f := d) (fun j _ => hd j) (Finset.mem_univ i)).trans h
      have h0 : 0 ≤ C := Finset.sum_nonneg fun j _ => hc j
      refine ⟨fun i => min (x i) (b i), fun i j => d i * c j / C,?_,?_,?_⟩
      · intro i
        refine ⟨le_min (hx i) (hb i),min_le_right _ _,?_⟩
        have eq : (∑ j, d i * c j / C) = d i := by
          rw [← Finset.sum_div,← Finset.mul_sum]
          change d i * C / C = d i
          rcases h0.eq_or_lt with e|e
          · rw [show d i = 0 by linarith [hd i,hdn i]]; simp
          · exact mul_div_cancel_right₀ _ e.ne'
        rw [eq]
        change min (x i) (b i) + max (x i - b i) 0 = x i
        rcases le_total (x i) (b i) with hi|hi
        · rw [min_eq_left hi,max_eq_right (sub_nonpos.mpr hi),add_zero]
        · rw [min_eq_right hi,max_eq_left (sub_nonneg.mpr hi)]; ring
      · exact fun i j => div_nonneg (mul_nonneg (hd i) (hc j)) h0
      · intro j
        rw [← Finset.sum_div,← Finset.sum_mul]
        rcases h0.eq_or_lt with e|e
        · rw [← e,div_zero]; exact hc _
        · apply (div_le_iff₀ e).mpr
          rw [mul_comm (c j)]
          exact mul_le_mul_of_nonneg_right h (hc j)
  refine ⟨crit,?_⟩
  constructor
  · intro all
    have h := all u (fun _ => l) (fun _ => l) (fun i => ⟨hu i,le_rfl⟩) (fun _ => le_rfl) (fun _ => le_rfl)
    simpa [need] using (crit _ _ _ hu (fun _ => hl) (fun _ => hl)).mp h
  · intro h x b c hx hb hc
    apply (crit x b c (fun i => (hx i).1) (fun i => hl.trans (hb i)) (fun j => hl.trans (hc j))).mpr
    apply le_trans _ (h.trans (show (Fintype.card J : ℝ)*l ≤ ∑ j, c j by
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hc j)))
    exact Finset.sum_le_sum (fun i _ => max_le_max (sub_le_sub (hx i).2 (hb i)) le_rfl)
