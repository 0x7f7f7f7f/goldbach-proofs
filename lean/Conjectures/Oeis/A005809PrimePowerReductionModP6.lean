import Mathlib

-- Factorial and reflection steps adapted from Conjectures.Oeis.A005809PrimePowerReduction.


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


private theorem emptyCross {R : Type} [CommRing R] (a : R) (ha : a^2 = 0)
    (f : ℕ → R) (s : Finset ℕ) :
    (∏ i ∈ s, (1 + a * f i)) = 1 + a * ∑ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih]
    linear_combination (f i * ∑ j ∈ s, f j) * ha

private theorem p6square (p N : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hn : p^2 ∣ N)
    (h2 : Nat.Coprime N 2) (hN : 0 < N) :
    let S := (Finset.Icc 1 N).filter (fun i => ¬ p ∣ i)
    (∏ i ∈ S, (2*N+i) * (2*N+(N-i))) ≡ (∏ i ∈ S, i * (N-i)) [MOD p^6] := by
  intro S
  let z := (N : ZMod (p^6))
  let u := fun i : ℕ => (i : ZMod (p^6))⁻¹
  have hz : z^3 = 0 := by
    unfold z
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    simpa only [← pow_mul] using pow_dvd_pow_of_dvd hn 3
  have hd : p ∣ N := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hn
  have hu (i : ℕ) (hi : i ∈ S) : (i : ZMod (p^6)) * u i = 1 :=
    ZMod.coe_mul_inv_eq_one i ((hp.coprime_iff_not_dvd.mpr
      (Finset.mem_filter.mp hi).2).symm.pow_right 6)
  have hlt (i : ℕ) (hi : i ∈ S) : i < N := by
    obtain ⟨hi',hn'⟩ := Finset.mem_filter.mp hi
    exact lt_of_le_of_ne (Finset.mem_Icc.mp hi').2 (fun e => hn' (e.symm ▸ hd))
  let d := fun i : ℕ => 2*i % N
  have hdS (i : ℕ) (hi : i ∈ S) : d i ∈ S := by
    have hn' : ¬ p ∣ d i := by
      intro hh
      have he : d i ≡ 2*i [MOD p] := (Nat.mod_modEq (2*i) N).of_dvd hd
      have hh' := (he.dvd_iff dvd_rfl).mp hh
      exact (Finset.mem_filter.mp hi).2 ((hp.dvd_mul.mp hh').resolve_left
        (fun e => by have := Nat.le_of_dvd (by decide : 0 < 2) e; omega))
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.pos_of_ne_zero (fun e => hn' (e.symm ▸ dvd_zero p)), (Nat.mod_lt _ hN).le⟩, hn'⟩
  have hdI : Set.InjOn d (↑S) := by
    intro i hi j hj e
    have he : 2*i ≡ 2*j [MOD N] := e
    exact (Nat.ModEq.cancel_left_of_coprime h2 he).eq_of_lt_of_lt (hlt i hi) (hlt j hj)
  have hdEq : S.image d = S :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hdS)
      (Finset.card_image_of_injOn hdI).ge
  have hsum : z^2 * (∑ i ∈ S, (u i)^2) = 0 := by
    have he : z^2 * (∑ i ∈ S, (u i)^2) = 4*z^2 * (∑ i ∈ S, (u i)^2) := by
      have hs : (∑ i ∈ S, (u i)^2) = ∑ i ∈ S, (u (d i))^2 := by
        calc
          _ = ∑ i ∈ S.image d, (u i)^2 := by rw [hdEq]
          _ = _ := Finset.sum_image hdI
      conv_rhs => rw [hs]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have ex : (d i : ZMod (p^6)) + z * (↑(2*i/N) : ZMod (p^6)) = 2 * (i : ZMod (p^6)) := by
        simpa only [d, z, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
          congrArg (fun n : ℕ => (n : ZMod (p^6))) (Nat.mod_add_div (2*i) N)
      have e : z^2 * (u i - 2*u (d i)) = 0 := by
        linear_combination -z^2 * u i * (hu (d i) (hdS i hi)) +
          2*z^2 * u (d i) * (hu i hi) + z^2 * u i * u (d i) * ex -
          (↑(2*i/N) : ZMod (p^6)) * u i * u (d i) * hz
      linear_combination (u i + 2 * u (d i)) * e
    have hc : Nat.Coprime 3 p :=
      (Nat.coprime_of_lt_prime (show 3 ≠ 0 by decide) (by omega) hp).symm
    have h3 : IsUnit (3 : ZMod (p^6)) := by
      simpa using (ZMod.isUnit_iff_coprime _ _).mpr (hc.pow_right 6)
    apply h3.mul_right_eq_zero.mp
    linear_combination -he
  have hprod : (∏ i ∈ S, (1 + (-6*z^2) * (u i)^2)) = 1 := by
    rw [emptyCross (-6*z^2) (by linear_combination 36*z*hz) (fun i => (u i)^2) S]
    linear_combination -6*hsum
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_prod, Nat.cast_prod]
  calc
    _ = ∏ i ∈ S, (↑(i * (N-i)) : ZMod (p^6)) * (1 + (-6*z^2) * (u i)^2) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_sub (hlt i hi).le, Nat.cast_ofNat]
      change (2*z+i)*(2*z+(z-i)) = (i : ZMod (p^6))*(z-i)*(1 + (-6*z^2)*(u i)^2)
      linear_combination -6*z^2*((i : ZMod (p^6))*u i+1)*(hu i hi) + 6*(i : ZMod (p^6))*(u i)^2*hz
    _ = _ := by rw [Finset.prod_mul_distrib, hprod, mul_one]

theorem pc_prod (p N : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hn : p^2 ∣ N) (h2 : Nat.Coprime N 2) (hN : 0 < N) :
    (∏ i ∈ (Finset.Icc 1 N).filter (fun i => ¬ p ∣ i), (2*N+i)) ≡
      (∏ i ∈ (Finset.Icc 1 N).filter (fun i => ¬ p ∣ i), i) [MOD p^6] := by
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
  have sq : X * X ≡ Y * Y [MOD p^6] := by
    calc
      X * X = X * ∏ i ∈ S, (2*N+(N-i)) := congrArg (X * ·) (pc_mir p N hd (fun i => 2*N+i))
      _ ≡ Y * ∏ i ∈ S, (N-i) [MOD p^6] := by
        unfold X Y
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        exact p6square p N hp hp5 hn h2 hN
      _ = Y * Y := congrArg (Y * ·) (pc_mir p N hd (fun i => i)).symm
  apply Nat.ModEq.cancel_left_of_coprime (hs.pow_left 6)
  change (X+Y)*X ≡ (X+Y)*Y [MOD p^6]
  rw [add_mul, add_mul, mul_comm Y X, add_comm (X*Y) (Y*Y)]
  exact sq.add (Nat.ModEq.refl (X*Y))


theorem Conjectures.Oeis.A005809PrimePowerReductionModP6 : (∀ p a : ℕ, Nat.Prime p → 5 ≤ p → 2 ≤ a → Nat.ModEq (p ^ 6) (Nat.choose (3 * p ^ a) (p ^ a)) (Nat.choose (3 * p) p)) := by
  intro p a hp hp5 ha
  have step (k : ℕ) (hk : 1 ≤ k) :
      Nat.choose (3*p^(k+1)) (p^(k+1)) ≡ Nat.choose (3*p^k) (p^k) [MOD p^6] := by
    have hd := pow_dvd_pow p (show 2 ≤ k+1 by omega)
    rw [pow_succ' p k] at hd ⊢
    have hc : Nat.Coprime p (∏ i ∈ (Finset.Icc 1 (p*p^k)).filter (fun i => ¬ p ∣ i), i) :=
      Nat.Coprime.prod_right fun i hi => hp.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hi).2
    apply Nat.ModEq.cancel_right_of_coprime (hc.pow_left 6)
    rw [pc_cut p (p^k) hp]
    have cp : p.Coprime 2 := Nat.coprime_of_lt_prime (by decide) (by omega) hp
    exact (Nat.ModEq.refl _).mul (pc_prod p _ hp hp5 hd
      (cp.mul_left (cp.pow_left k)) (Nat.mul_pos hp.pos (pow_pos hp.pos k)))
  have ha' : 1 ≤ a := by omega
  clear ha
  induction a, ha' using Nat.le_induction with
  | base => simp only [pow_one]; exact Nat.ModEq.refl _
  | succ k hk ih => exact (step k hk).trans ih