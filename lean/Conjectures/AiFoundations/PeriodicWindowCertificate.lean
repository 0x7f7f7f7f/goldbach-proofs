import Mathlib

theorem Conjectures.AiFoundations.PeriodicWindowCertificate : (by
  classical
  exact ∀ (V : Type) [Fintype V] (prev : V ≃ V) (w : V → ℝ) (a : ℝ)
    (H : ℕ → V → ℝ), 0 < a → a < 1 →
    (∀ v, a * w v ≤ w (prev v)) →
    (∀ v u, w u < w v → w u ≤ a * w v) →
    (∀ v, H 0 v = w v) →
    (∀ q v, H (q+1) v = max (w v) (H q (prev v))) →
    ∀ r : ℕ,
    let C := fun v => w v + ∑ q ∈ Finset.range r,
      if H q (prev v) < w v then (1-a)*w v else 0
    (∑ v, H r v) = (∑ v, C v) ∧
      (∀ (next : V ≃ V) (p : V → ℝ) (b : ℝ),
        (∀ v, p v + b ≤ C v + p (next v)) →
        (Fintype.card V : ℝ) * b ≤ ∑ v, H r v)) := by
  classical
  intro V _ prev w a H _ _ h step init recu r C
  have cover (q : ℕ) (v : V) : w v ≤ H q v ∧ ∃ u, H q v = w u := by
    induction q generalizing v with
    | zero => exact ⟨(init v).ge, v, init v⟩
    | succ q ih =>
      rw [recu]
      refine ⟨le_max_left _ _, ?_⟩
      rcases max_choice (w v) (H q (prev v)) with e | e
      · exact ⟨v,e⟩
      · obtain ⟨u,t⟩ := (ih (prev v)).2
        exact ⟨u,e.trans t⟩
  let add := fun (q : ℕ) v => if H q (prev v) < w v then (1-a)*w v else 0
  have update (q : ℕ) (v : V) : H (q+1) v = H q (prev v) + add q v := by
    rw [recu]
    dsimp [add]
    split
    · rename_i lt
      obtain ⟨lo,u,eq⟩ := cover q (prev v)
      have m := step v u (eq ▸ lt)
      rw [max_eq_left lt.le]
      linarith [h v]
    · rename_i ge
      rw [max_eq_right (le_of_not_gt ge),add_zero]
  have total (n : ℕ) : (∑ v, H n v) = (∑ v, w v) + ∑ q ∈ Finset.range n, ∑ v, add q v := by
    induction n with
    | zero => simp [init]
    | succ n ih =>
      simp only [update, Finset.sum_add_distrib, Finset.sum_range_succ]
      rw [Equiv.sum_comp prev (H n), ih, add_assoc]
  have e : (∑ v, H r v) = ∑ v, C v := by
    rw [total, Finset.sum_comm (s := Finset.range r)]
    simp only [C,add,Finset.sum_add_distrib]
  refine ⟨e, ?_⟩
  intro nxt p b hb
  have t := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hb v)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Equiv.sum_comp nxt p,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at t
  rw [e]
  linarith
