import Mathlib

theorem Conjectures.LanglandsBridges.DanusWildSmallNorm : (by
  classical
  exact
    ∀ (k A : Type) [NormedField k] [NormedRing A] [NormedAlgebra k A]
      (p : ℕ) (x : A),
      (∀ u v : A, ‖u+v‖ ≤ max ‖u‖ ‖v‖) →
      ‖(p : k)‖ = 1 → ‖x‖ < 1 →
      (∀ n : ℕ, ‖(1+x) ^ (p^n) - 1‖ = ‖x‖) ∧
      (Filter.Tendsto (fun n : ℕ => (1+x) ^ (p^n)) Filter.atTop (nhds 1) → x = 0)) := by
  intro k A _ _ _ p x h hp hx
  have step (y : A) (hy : ‖y‖ < 1) : ‖(1+y)^p - 1‖ = ‖y‖ := by
    by_cases he : y = 0
    · simp [he]
    have hpos := norm_pos_iff.mpr he
    have aux (i : ℕ) : ‖((1+y)^i - 1) - (i:k) • y‖ < ‖y‖ ∧ ‖(1+y)^i - 1‖ ≤ ‖y‖ := by
      induction i with
      | zero => simp [hpos]
      | succ i ih =>
        have H : ‖((1+y)^i - 1)*y‖ < ‖y‖ :=
          lt_of_le_of_lt (norm_mul_le _ _) (by nlinarith [ih.2])
        have e : (1+y)^(i+1) - 1 = ((1+y)^i-1)*y + (((1+y)^i-1)+y) := by
          rw [pow_succ]; noncomm_ring
        rw [e,Nat.cast_succ,add_smul,one_smul,add_sub_assoc,add_sub_add_right_eq_sub]
        exact ⟨lt_of_le_of_lt (h _ _) (max_lt H ih.1),
          (h _ _).trans (max_le H.le ((h _ _).trans (max_le ih.2 le_rfl)))⟩
    apply le_antisymm (aux p).2
    by_contra! hn
    have hh := lt_of_le_of_lt (h (-(((1+y)^p-1)-(p:k) • y)) ((1+y)^p-1)) (max_lt (by rw [norm_neg]; exact (aux p).1) hn)
    rw [neg_sub,sub_add_cancel,norm_smul,hp,one_mul] at hh
    exact lt_irrefl _ hh
  have h1 (n : ℕ) : ‖(1+x)^(p^n)-1‖ = ‖x‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      have e := step ((1+x)^(p^n)-1) (ih.trans_lt hx)
      rw [add_sub_cancel,ih] at e
      rw [pow_succ,pow_mul]
      exact e
  refine ⟨h1,fun ht => norm_eq_zero.mp ?_⟩
  have e := (ht.sub (tendsto_const_nhds (x := (1:A)))).norm
  simp only [sub_self,norm_zero,h1] at e
  exact tendsto_nhds_unique tendsto_const_nhds e
