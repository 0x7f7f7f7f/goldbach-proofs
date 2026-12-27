import Mathlib


set_option maxHeartbeats 400000 in

theorem Conjectures.Goldbach.BlueHeckeFiberShortCertificate : (∀ (C : ℝ) (N0 n q h k : ℕ), 0 < C → 4 ≤ N0 → N0 ≤ n → Even n → q ∈ Finset.Ioc (n / (Nat.log 2 n) ^ 8) (2 * (n / (Nat.log 2 n) ^ 8)) → h ∈ Finset.Icc 1 ((Nat.log 2 n) ^ 5) → k ∈ ((Finset.range (n + 1)).filter (fun k => k + h * q ≤ n)) → |(∑ q1 ∈ Finset.Ioc (n / (Nat.log 2 n) ^ 8) (2 * (n / (Nat.log 2 n) ^ 8)), ∑ h1 ∈ Finset.Icc 1 ((Nat.log 2 n) ^ 5), ∑ k1 ∈ (Finset.range (n + 1)).filter (fun k => k + h1 * q1 ≤ n), (if Nat.Prime k1 then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ j ∈ Finset.Icc 1 k1, (1 - (Polynomial.X : Polynomial ℤ) ^ j) ^ 24)).coeff k1 then Real.log ((k1 : ℕ) : ℝ) else -Real.log ((k1 : ℕ) : ℝ)) else 0) * (if Nat.Prime (k1 + h1 * q1) then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ j ∈ Finset.Icc 1 (k1 + h1 * q1), (1 - (Polynomial.X : Polynomial ℤ) ^ j) ^ 24)).coeff (k1 + h1 * q1) then Real.log (((k1 + h1 * q1) : ℕ) : ℝ) else -Real.log (((k1 + h1 * q1) : ℕ) : ℝ)) else 0) / (((Finset.range (n + 1)).filter (fun j => j % q1 = k1 % q1)).card : ℝ))| ≤ C * (n : ℝ) * (((n / (Nat.log 2 n) ^ 8) : ℕ) : ℝ) / (Real.log (n : ℝ)) ^ 5 → 0 < C ∧ 4 ≤ N0 ∧ N0 ≤ n ∧ 4 ≤ n ∧ Even n ∧ n % 2 = 0 ∧ 2 ≤ Nat.log 2 n ∧ 2 ^ (Nat.log 2 n) ≤ n ∧ n < 2 ^ ((Nat.log 2 n) + 1) ∧ 32 ≤ (Nat.log 2 n) ^ 5 ∧ 256 ≤ (Nat.log 2 n) ^ 8 ∧ (Nat.log 2 n) ^ 8 ≤ n ∧ 256 ≤ n ∧ 1 ≤ (n / (Nat.log 2 n) ^ 8) ∧ (n / (Nat.log 2 n) ^ 8) ≤ n ∧ (n / (Nat.log 2 n) ^ 8) < q ∧ q ≤ 2 * (n / (Nat.log 2 n) ^ 8) ∧ 0 < q ∧ h ≤ (Nat.log 2 n) ^ 5 ∧ 1 ≤ h ∧ 0 < h ∧ h ≤ n ∧ 0 < h * q ∧ k + h * q ≤ n ∧ k ≤ n ∧ k < n ∧ k < k + h * q ∧ (k + h * q) % q = k % q ∧ k ∈ ((Finset.range (n + 1)).filter (fun j => j % q = k % q)) ∧ ((Finset.range (n + 1)).filter (fun j => j % q = k % q)).Nonempty ∧ 1 ≤ ((Finset.range (n + 1)).filter (fun j => j % q = k % q)).card ∧ ((Finset.range (n + 1)).filter (fun j => j % q = k % q)).card ≤ n + 1 ∧ (1 : ℝ) ≤ (((Finset.range (n + 1)).filter (fun j => j % q = k % q)).card : ℝ) ∧ (((Finset.range (n + 1)).filter (fun j => j % q = k % q)).card : ℝ) ≤ (n : ℝ) + 1 ∧ (∀ j ∈ ((Finset.range (n + 1)).filter (fun j => j % q = k % q)), j ≤ n ∧ j % q = k % q) ∧ (∀ p : ℕ, Nat.Prime p → |(if Nat.Prime p then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ j ∈ Finset.Icc 1 p, (1 - (Polynomial.X : Polynomial ℤ) ^ j) ^ 24)).coeff p then Real.log ((p : ℕ) : ℝ) else -Real.log ((p : ℕ) : ℝ)) else 0)| = Real.log (p : ℝ)) ∧ (∀ p : ℕ, ¬ Nat.Prime p → (if Nat.Prime p then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ j ∈ Finset.Icc 1 p, (1 - (Polynomial.X : Polynomial ℤ) ^ j) ^ 24)).coeff p then Real.log ((p : ℕ) : ℝ) else -Real.log ((p : ℕ) : ℝ)) else 0) = 0) ∧ |(if Nat.Prime k then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ j ∈ Finset.Icc 1 k, (1 - (Polynomial.X : Polynomial ℤ) ^ j) ^ 24)).coeff k then Real.log ((k : ℕ) : ℝ) else -Real.log ((k : ℕ) : ℝ)) else 0)| ≤ Real.log (n : ℝ) ∧ |(if Nat.Prime (k + h * q) then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ j ∈ Finset.Icc 1 (k + h * q), (1 - (Polynomial.X : Polynomial ℤ) ^ j) ^ 24)).coeff (k + h * q) then Real.log (((k + h * q) : ℕ) : ℝ) else -Real.log (((k + h * q) : ℕ) : ℝ)) else 0)| ≤ Real.log (n : ℝ) ∧ |(if Nat.Prime k then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ j ∈ Finset.Icc 1 k, (1 - (Polynomial.X : Polynomial ℤ) ^ j) ^ 24)).coeff k then Real.log ((k : ℕ) : ℝ) else -Real.log ((k : ℕ) : ℝ)) else 0) * (if Nat.Prime (k + h * q) then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ j ∈ Finset.Icc 1 (k + h * q), (1 - (Polynomial.X : Polynomial ℤ) ^ j) ^ 24)).coeff (k + h * q) then Real.log (((k + h * q) : ℕ) : ℝ) else -Real.log (((k + h * q) : ℕ) : ℝ)) else 0) / (((Finset.range (n + 1)).filter (fun j => j % q = k % q)).card : ℝ)| ≤ (Real.log (n : ℝ)) ^ 2 ∧ 5 < Real.log (n : ℝ) ∧ 1 < Real.log (n : ℝ) ∧ 1 < (Real.log (n : ℝ)) ^ 5 ∧ 0 < (Real.log (n : ℝ)) ^ 5 ∧ |(∑ q1 ∈ Finset.Ioc (n / (Nat.log 2 n) ^ 8) (2 * (n / (Nat.log 2 n) ^ 8)), ∑ h1 ∈ Finset.Icc 1 ((Nat.log 2 n) ^ 5), ∑ k1 ∈ (Finset.range (n + 1)).filter (fun k => k + h1 * q1 ≤ n), (if Nat.Prime k1 then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ j ∈ Finset.Icc 1 k1, (1 - (Polynomial.X : Polynomial ℤ) ^ j) ^ 24)).coeff k1 then Real.log ((k1 : ℕ) : ℝ) else -Real.log ((k1 : ℕ) : ℝ)) else 0) * (if Nat.Prime (k1 + h1 * q1) then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ j ∈ Finset.Icc 1 (k1 + h1 * q1), (1 - (Polynomial.X : Polynomial ℤ) ^ j) ^ 24)).coeff (k1 + h1 * q1) then Real.log (((k1 + h1 * q1) : ℕ) : ℝ) else -Real.log (((k1 + h1 * q1) : ℕ) : ℝ)) else 0) / (((Finset.range (n + 1)).filter (fun j => j % q1 = k1 % q1)).card : ℝ))| ≤ C * (n : ℝ) * (((n / (Nat.log 2 n) ^ 8) : ℕ) : ℝ) / (Real.log (n : ℝ)) ^ 5 ∧ 0 < C * (n : ℝ) * (((n / (Nat.log 2 n) ^ 8) : ℕ) : ℝ) / (Real.log (n : ℝ)) ^ 5 ∧ |(∑ q1 ∈ Finset.Ioc (n / (Nat.log 2 n) ^ 8) (2 * (n / (Nat.log 2 n) ^ 8)), ∑ h1 ∈ Finset.Icc 1 ((Nat.log 2 n) ^ 5), ∑ k1 ∈ (Finset.range (n + 1)).filter (fun k => k + h1 * q1 ≤ n), (if Nat.Prime k1 then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ j ∈ Finset.Icc 1 k1, (1 - (Polynomial.X : Polynomial ℤ) ^ j) ^ 24)).coeff k1 then Real.log ((k1 : ℕ) : ℝ) else -Real.log ((k1 : ℕ) : ℝ)) else 0) * (if Nat.Prime (k1 + h1 * q1) then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ j ∈ Finset.Icc 1 (k1 + h1 * q1), (1 - (Polynomial.X : Polynomial ℤ) ^ j) ^ 24)).coeff (k1 + h1 * q1) then Real.log (((k1 + h1 * q1) : ℕ) : ℝ) else -Real.log (((k1 + h1 * q1) : ℕ) : ℝ)) else 0) / (((Finset.range (n + 1)).filter (fun j => j % q1 = k1 % q1)).card : ℝ))| * (Real.log (n : ℝ)) ^ 5 ≤ C * (n : ℝ) * (((n / (Nat.log 2 n) ^ 8) : ℕ) : ℝ) ∧ |(∑ q1 ∈ Finset.Ioc (n / (Nat.log 2 n) ^ 8) (2 * (n / (Nat.log 2 n) ^ 8)), ∑ h1 ∈ Finset.Icc 1 ((Nat.log 2 n) ^ 5), ∑ k1 ∈ (Finset.range (n + 1)).filter (fun k => k + h1 * q1 ≤ n), (if Nat.Prime k1 then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ j ∈ Finset.Icc 1 k1, (1 - (Polynomial.X : Polynomial ℤ) ^ j) ^ 24)).coeff k1 then Real.log ((k1 : ℕ) : ℝ) else -Real.log ((k1 : ℕ) : ℝ)) else 0) * (if Nat.Prime (k1 + h1 * q1) then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ j ∈ Finset.Icc 1 (k1 + h1 * q1), (1 - (Polynomial.X : Polynomial ℤ) ^ j) ^ 24)).coeff (k1 + h1 * q1) then Real.log (((k1 + h1 * q1) : ℕ) : ℝ) else -Real.log (((k1 + h1 * q1) : ℕ) : ℝ)) else 0) / (((Finset.range (n + 1)).filter (fun j => j % q1 = k1 % q1)).card : ℝ))| ≤ C * (n : ℝ) * (((n / (Nat.log 2 n) ^ 8) : ℕ) : ℝ) ∧ -(C * (n : ℝ) * (((n / (Nat.log 2 n) ^ 8) : ℕ) : ℝ) / (Real.log (n : ℝ)) ^ 5) ≤ (∑ q1 ∈ Finset.Ioc (n / (Nat.log 2 n) ^ 8) (2 * (n / (Nat.log 2 n) ^ 8)), ∑ h1 ∈ Finset.Icc 1 ((Nat.log 2 n) ^ 5), ∑ k1 ∈ (Finset.range (n + 1)).filter (fun k => k + h1 * q1 ≤ n), (if Nat.Prime k1 then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ j ∈ Finset.Icc 1 k1, (1 - (Polynomial.X : Polynomial ℤ) ^ j) ^ 24)).coeff k1 then Real.log ((k1 : ℕ) : ℝ) else -Real.log ((k1 : ℕ) : ℝ)) else 0) * (if Nat.Prime (k1 + h1 * q1) then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ j ∈ Finset.Icc 1 (k1 + h1 * q1), (1 - (Polynomial.X : Polynomial ℤ) ^ j) ^ 24)).coeff (k1 + h1 * q1) then Real.log (((k1 + h1 * q1) : ℕ) : ℝ) else -Real.log (((k1 + h1 * q1) : ℕ) : ℝ)) else 0) / (((Finset.range (n + 1)).filter (fun j => j % q1 = k1 % q1)).card : ℝ)) ∧ (∃ d : ℕ, k + h * q + d = n ∧ k + d ≤ n)) := by
  intro C N n q h k hC hN hn he hq hh hk H
  obtain ⟨qa,qb⟩ := Finset.mem_Ioc.mp hq
  obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp hh
  have ka := (Finset.mem_filter.mp hk).2
  have hn4 := hN.trans hn
  have ll : 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn4
  have l5 : 32 ≤ (Nat.log 2 n)^5 := Nat.pow_le_pow_left ll 5
  have l8 : 256 ≤ (Nat.log 2 n)^8 := Nat.pow_le_pow_left ll 8
  have a : 1 ≤ n / (Nat.log 2 n)^8 := by omega
  have u := (Nat.le_div_iff_mul_le (show 0 < (Nat.log 2 n)^8 by omega)).mp a
  rw [one_mul] at u
  have v := l8.trans u
  have qp : 0 < q := by omega
  have hp : 0 < h := by omega
  have hq0 := Nat.mul_pos hp qp
  have hle : h ≤ n := (Nat.le_mul_of_pos_right h qp).trans (by omega)
  have kn : k ≤ n := by omega
  let F := (Finset.range (n+1)).filter (fun j => j % q = k % q)
  have kf : k ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),rfl⟩
  have fc : 1 ≤ F.card := Finset.card_pos.mpr ⟨k,kf⟩
  have fu : F.card ≤ n+1 := (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range _)
  have fr : (1:ℝ) ≤ F.card := by exact_mod_cast fc
  have ln : 5 < Real.log (n:ℝ) := by
    have nr : (256:ℝ) ≤ n := by exact_mod_cast v
    have t := Real.log_le_log (by norm_num) (show (2:ℝ)^8 ≤ n by norm_num <;> assumption)
    rw [Real.log_pow] at t
    norm_num at t
    linarith [Real.log_two_gt_d9]
  have l : 1 < Real.log (n:ℝ) := by linarith
  have l4 : 1 < (Real.log (n:ℝ))^5 := one_lt_pow₀ l (by decide)
  have lp := zero_lt_one.trans l4
  let w := fun p : ℕ => if Nat.Prime p then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ j ∈ Finset.Icc 1 p, (1 - (Polynomial.X : Polynomial ℤ) ^ j) ^ 24)).coeff p then Real.log (p : ℝ) else -Real.log (p : ℝ)) else 0
  have wp (p : ℕ) (hv : Nat.Prime p) : |w p| = Real.log (p:ℝ) := by
    have z := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hv.one_lt.le)
    unfold w
    rw [if_pos hv]
    split <;> simp [abs_of_nonneg z]
  have wn (p : ℕ) (hv : ¬ Nat.Prime p) : w p = 0 := if_neg hv
  have wb (p : ℕ) (pn : p ≤ n) : |w p| ≤ Real.log (n:ℝ) := by
    by_cases hv : Nat.Prime p
    · rw [wp p hv]
      exact Real.log_le_log (by exact_mod_cast hv.pos) (by exact_mod_cast pn)
    · rw [wn p hv,abs_zero]; linarith
  have hmul : |w k * w (k+h*q) / (F.card:ℝ)| ≤ Real.log (n:ℝ)^2 := by
    rw [abs_div, abs_mul, abs_of_pos (zero_lt_one.trans_le fr), sq]
    exact (div_le_self (by positivity) fr).trans (mul_le_mul (wb k kn) (wb _ ka) (abs_nonneg _) (by linarith))
  have np : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ap : 0 < ((n / (Nat.log 2 n)^8 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n / (Nat.log 2 n)^8 from a)
  refine ⟨hC,hN,hn,hn4,he,Nat.even_iff.mp he,ll,Nat.pow_log_le_self 2 (by omega),Nat.lt_pow_succ_log_self (by decide) n,l5,l8,u,v,a,Nat.div_le_self _ _,qa,qb,qp,hb,ha,hp,hle,hq0,ka,kn,by omega,by omega,by simp [Nat.add_mul_mod_self_right],kf,⟨k,kf⟩,fc,fu,fr,by exact_mod_cast fu,?_,wp,wn,wb k kn,wb _ ka,hmul,ln,l,l4,lp,H,div_pos (mul_pos (mul_pos hC np) ap) lp,(le_div_iff₀ lp).mp H,H.trans (div_le_self (by positivity) l4.le),(abs_le.mp H).1,⟨n-(k+h*q),by omega,by omega⟩⟩
  intro j hj
  obtain ⟨hj,eq⟩ := Finset.mem_filter.mp hj
  exact ⟨Nat.le_of_lt_succ (Finset.mem_range.mp hj),eq⟩
