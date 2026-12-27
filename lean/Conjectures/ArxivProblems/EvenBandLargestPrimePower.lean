import Mathlib

theorem Conjectures.ArxivProblems.EvenBandLargestPrimePower : (∀ r : ℕ, 0 < r → r % 6 = 0 → sSup {m : ℕ | m ≤ 2 ^ r + 2 ∧ IsPrimePow m} = 2 ^ r) := by
  intro r hr h
  apply IsGreatest.csSup_eq
  refine ⟨⟨by omega, Nat.prime_two.isPrimePow.pow hr.ne'⟩,?_⟩
  rintro m ⟨hm,mp⟩
  by_contra! lt
  obtain ⟨k,rfl⟩ := Nat.dvd_of_mod_eq_zero h
  have hk : 1 ≤ k := by omega
  have l : 4 ≤ 4^k := by simpa using Nat.pow_le_pow_right (by decide : 0 < 4) hk
  have e : (4:ℕ)^k % 3 = 1 := by
    simpa [Nat.ModEq] using (show Nat.ModEq 3 4 1 by decide).pow k
  have main (a b : ℕ) (u : 1 < a) (v : 1 < b) (z : m = a*b) : ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ p ∣ b := by
    obtain ⟨p,i,q,_,w⟩ := (isPrimePow_nat_iff m).mp mp
    have d (x : ℕ) (hx : 1 < x) (hx' : x ∣ m) : p ∣ x := by
      obtain ⟨s,t,f⟩ := Nat.exists_prime_and_dvd hx.ne'
      have g := t.dvd_of_dvd_pow (show s ∣ p^i by rw [w]; exact f.trans hx')
      rwa [← (Nat.prime_dvd_prime_iff_eq t q).mp g]
    exact ⟨p,q,d a u (z ▸ dvd_mul_right _ _),d b v (z ▸ dvd_mul_left _ _)⟩
  have a : 2^(6*k) = (4^k)^3 := by rw [← pow_mul,show 6*k = 2*(k*3) by ring,pow_mul]; rfl
  rcases (show m = 2^(6*k)+1 ∨ m = 2^(6*k)+2 by omega) with m1|m2
  · let t := 4^k / 3
    have eq : 4^k = 3*t+1 := by unfold t; omega
    obtain ⟨p,q,u,v⟩ := main (3*t+2) (9*t^2+3*t+1) (by omega) (by omega) (by rw [m1,a,eq];ring)
    have w : p ∣ 3 := by
      have f := dvd_mul_of_dvd_right u (3*t)
      have g : p ∣ 3*t*(3*t+2)+3 := by convert dvd_add v u using 1 <;> ring
      exact (Nat.dvd_add_right f).mp g
    have y := (Nat.prime_dvd_prime_iff_eq q Nat.prime_three).mp w
    subst p
    omega
  · have f : 4 ∣ 2^(6*k) := pow_dvd_pow 2 (show 2 ≤ 6*k by omega)
    obtain ⟨j,x⟩ := f
    have y : 0 < 2^(6*k) := by positivity
    obtain ⟨p,q,u,v⟩ := main 2 (2*j+1) (by decide) (by omega) (by omega)
    have z := (Nat.prime_dvd_prime_iff_eq q Nat.prime_two).mp u
    subst p
    omega
