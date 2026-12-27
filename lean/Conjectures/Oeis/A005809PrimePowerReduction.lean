import Mathlib


theorem pc_cut (p n : ℕ) (hp : p.Prime) :
    Nat.choose (3 * (p * n)) (p * n) * (∏ i ∈ (Finset.Icc 1 (p*n)).filter (fun i => ¬ p ∣ i), i) =
    Nat.choose (3 * n) n * (∏ i ∈ (Finset.Icc 1 (p*n)).filter (fun i => ¬ p ∣ i), (2*(p*n)+i)) := by
  have prod (a m : ℕ) : (∏ i ∈ Finset.Icc 1 m, (a+i)) =
      m.factorial * (a+m).choose m := by
    rw [← Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_prod_range]
    symm
    refine Finset.prod_bij (fun i _ => i+1) ?_ ?_ ?_ ?_
    · simp
    · intros; omega
    · intro b hb
      simp only [Finset.mem_Icc] at hb
      exact ⟨b-1, Finset.mem_range.mpr (by omega), by omega⟩
    · intros; omega
  have cut (a : ℕ) :
      p^n * (n.factorial * (a+n).choose n) *
        (∏ i ∈ (Finset.Icc 1 (p*n)).filter (fun i => ¬ p ∣ i), (p*a+i)) =
      (p*n).factorial * (p*a+p*n).choose (p*n) := by
    rw [← prod, ← prod, ← Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 (p*n)) (fun i => p ∣ i)]
    congr 1
    have he : (∏ i ∈ Finset.Icc 1 n, p) = p^n := by simp
    rw [← he, ← Finset.prod_mul_distrib]
    refine Finset.prod_bij (fun i _ => p*i) ?_ ?_ ?_ ?_
    · intro i hi
      obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.mul_pos hp.pos h1, Nat.mul_le_mul_left p h2⟩, dvd_mul_right _ _⟩
    · exact fun _ _ _ _ h => Nat.mul_left_cancel hp.pos h
    · intro b hb
      obtain ⟨hb, i, rfl⟩ := Finset.mem_filter.mp hb
      obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hb
      exact ⟨i, Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero (right_ne_zero_of_mul (Nat.ne_of_gt h1)),
        Nat.le_of_mul_le_mul_left h2 hp.pos⟩, rfl⟩
    · intro i hi; exact Nat.mul_add _ _ _
  have h0 := cut 0
  simp only [Nat.mul_zero,Nat.zero_add,Nat.choose_self,mul_one] at h0
  have h2 := cut (2*n)
  rw [show 2*n+n = 3*n by ring, show p*(2*n) = 2*(p*n) by ring,
    show 2*(p*n)+p*n = 3*(p*n) by ring, ← h0] at h2
  apply Nat.mul_left_cancel (Nat.mul_pos (pow_pos hp.pos n) (Nat.factorial_pos n))
  exact (show _ by convert h2.symm using 1 <;> ring)


theorem pc_mir (p N : ℕ) (h : p ∣ N) (f : ℕ → ℕ) :
    (∏ i ∈ (Finset.Icc 1 N).filter (fun i => ¬ p ∣ i), f i) =
    ∏ i ∈ (Finset.Icc 1 N).filter (fun i => ¬ p ∣ i), f (N-i) := by
  let S := (Finset.Icc 1 N).filter (fun i => ¬ p ∣ i)
  have inv (i : ℕ) (hi : i ∈ S) : N - (N - i) = i :=
    Nat.sub_sub_self (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2
  have into (i : ℕ) (hi : i ∈ S) : N-i ∈ S := by
    obtain ⟨hi', hn⟩ := Finset.mem_filter.mp hi
    have hle := (Finset.mem_Icc.mp hi').2
    have hne : i ≠ N := fun e => hn (e.symm ▸ h)
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    intro hd
    apply hn
    rw [← inv i hi]
    exact Nat.dvd_sub h hd
  exact Finset.prod_bij' (fun i _ => N-i) (fun i _ => N-i) into into inv inv
    (fun i hi => congrArg f (inv i hi).symm)


theorem pc_prod (p N : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hn : p^2 ∣ N) :
    (∏ i ∈ (Finset.Icc 1 N).filter (fun i => ¬ p ∣ i), (2*N+i)) ≡
      (∏ i ∈ (Finset.Icc 1 N).filter (fun i => ¬ p ∣ i), i) [MOD p^4] := by
  let S := (Finset.Icc 1 N).filter (fun i => ¬ p ∣ i)
  let X := ∏ i ∈ S, (2*N+i)
  let Y := ∏ i ∈ S, i
  have hd : p ∣ N := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hn
  have hc : Nat.Coprime p Y := Nat.Coprime.prod_right fun i hi =>
    hp.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hi).2
  have hm : X ≡ Y [MOD p] := by
    apply Nat.ModEq.prod
    intro i hi
    simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd 2)).add (Nat.ModEq.refl i)
  have hs : Nat.Coprime p (X+Y) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    have hh := ((hm.add (Nat.ModEq.refl Y)).dvd_iff dvd_rfl).mp h
    rw [← two_mul] at hh
    exact hp.coprime_iff_not_dvd.mp hc ((hp.dvd_mul.mp hh).resolve_left
      (fun e => by have := Nat.le_of_dvd (by decide : 0 < 2) e; omega))
  have sq : X * X ≡ Y * Y [MOD p^4] := by
    calc
      X * X = X * ∏ i ∈ S, (2*N+(N-i)) := congrArg (X * ·) (pc_mir p N hd (fun i => 2*N+i))
      _ ≡ Y * ∏ i ∈ S, (N-i) [MOD p^4] := by
        unfold X Y
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        apply Nat.ModEq.prod
        intro i hi
        have hi' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2
        have he : (2*N+i) * (2*N+(N-i)) = 6*N^2+i*(N-i) := by
          have ht := Nat.add_sub_of_le hi'
          generalize N-i = z at *
          rw [← ht]
          ring
        rw [he]
        have h4 : p^4 ∣ 6*N^2 := by
          rw [show 4 = 2*2 by decide, pow_mul]
          exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hn _) _
        simpa using (Nat.modEq_zero_iff_dvd.mpr h4).add (Nat.ModEq.refl (i*(N-i)))
      _ = Y * Y := congrArg (Y * ·) (pc_mir p N hd (fun i => i)).symm
  apply Nat.ModEq.cancel_left_of_coprime (hs.pow_left 4)
  change (X+Y)*X ≡ (X+Y)*Y [MOD p^4]
  rw [add_mul, add_mul, mul_comm Y X, add_comm (X*Y) (Y*Y)]
  exact sq.add (Nat.ModEq.refl (X*Y))


theorem Conjectures.Oeis.A005809PrimePowerReduction : (∀ p a : ℕ, Nat.Prime p → 5 ≤ p → 2 ≤ a → Nat.ModEq (p ^ 4) (Nat.choose (3 * p ^ a) (p ^ a)) (Nat.choose (3 * p) p)) := by
  intro p a hp hp5 ha
  have step (k : ℕ) (hk : 1 ≤ k) :
      Nat.choose (3*p^(k+1)) (p^(k+1)) ≡ Nat.choose (3*p^k) (p^k) [MOD p^4] := by
    have hd := pow_dvd_pow p (show 2 ≤ k+1 by omega)
    rw [pow_succ' p k] at hd ⊢
    have hc : Nat.Coprime p (∏ i ∈ (Finset.Icc 1 (p*p^k)).filter (fun i => ¬ p ∣ i), i) :=
      Nat.Coprime.prod_right fun i hi => hp.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hi).2
    apply Nat.ModEq.cancel_right_of_coprime (hc.pow_left 4)
    rw [pc_cut p (p^k) hp]
    exact (Nat.ModEq.refl _).mul (pc_prod p _ hp hp5 hd)
  have ha' : 1 ≤ a := by omega
  clear ha
  induction a, ha' using Nat.le_induction with
  | base => simp only [pow_one]; exact Nat.ModEq.refl _
  | succ k hk ih => exact (step k hk).trans ih
