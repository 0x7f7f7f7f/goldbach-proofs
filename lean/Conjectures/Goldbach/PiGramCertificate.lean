import Mathlib
open Finset
set_option maxHeartbeats 3000000 in

theorem Conjectures.Goldbach.PiGramCertificate : (by
  classical
  exact
    ∀ (N : ℕ) (X : Finset ℕ), (∀ x ∈ X, x ≤ N) →
    ∀ (w C : ℕ → ℝ),
    let μ := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ)
    let S := (Finset.Icc 1 N).filter Squarefree
    let F := fun x d : ℕ => if d ∈ x.divisors then w d else 0
    let A := fun d e : ℕ => ∑ x ∈ X, F x d * F (N-x) e * C e
    let H := fun (f : ℕ → ℝ) (n : ℕ) => ∑ d ∈ n.divisors, μ d * f d * w d
    let B := ∑ x ∈ X, H (fun _ => 1) x * H C (N-x)
    ∀ (J K : Finset ℕ) (G : ℕ → ℕ → ℝ) (z c : ℕ → ℝ) (u v a b : ℕ → ℕ),
    (∀ j ∈ J, u j*a j ∈ S ∧ u j*b j ∈ S ∧ v j*a j ∈ S ∧ v j*b j ∈ S) →
    let atom := fun i j d e : ℕ => if i = d ∧ j = e then (1:ℝ) else 0
    let P := fun d e => ∑ j ∈ J, c j *
      (atom (u j*a j) (u j*b j) d e - atom (v j*a j) (v j*b j) d e)
    let R := fun d e => A d e - P d e - (if d = e then z d else 0) - ∑ k ∈ K, G k d * G k e
    (∑ d ∈ S, z d) - (∑ d ∈ S, ∑ e ∈ S, |R d e|) ≤ B) := by
  classical
  intro N X hx w C μ S F A H B
  have conv (f : ℕ → ℝ) (n : ℕ) (hn : n ≤ N) :
      H f n = ∑ d ∈ S, μ d * f d * F n d := by
    let T := n.divisors ∪ S
    have e : H f n = ∑ d ∈ T, μ d * f d * F n d := by
      have h := sum_subset (show n.divisors ⊆ T from subset_union_left)
        (f := fun d => μ d * f d * F n d) (by intro d _ hd; simp only [F,if_neg hd,mul_zero])
      rw [← h]
      apply sum_congr rfl
      intro d hd
      simp only [F,if_pos hd]
    rw [e]
    symm
    apply sum_subset subset_union_right
    intro d _ hd
    by_cases h : d ∈ n.divisors
    · obtain ⟨h1,h2⟩ := Nat.mem_divisors.mp h
      have ns : ¬ Squarefree d := fun he => hd (mem_filter.mpr ⟨mem_Icc.mpr
        ⟨Nat.pos_of_dvd_of_pos h1 (Nat.pos_of_ne_zero h2),
          (Nat.le_of_dvd (Nat.pos_of_ne_zero h2) h1).trans hn⟩,he⟩)
      simp [μ, ArithmeticFunction.moebius_eq_zero_of_not_squarefree ns]
    · simp only [F,if_neg h,mul_zero]
  have main : B = ∑ d ∈ S, ∑ e ∈ S, A d e * μ d * μ e := by
    unfold B A
    simp only [sum_mul]
    conv_rhs =>
      enter [2,d]
      rw [sum_comm]
    rw [sum_comm (s := S) (t := X)]
    apply sum_congr rfl
    intro x h
    rw [conv _ _ (hx x h),conv _ _ (Nat.sub_le _ _),sum_mul]
    apply sum_congr rfl
    intro d _
    rw [mul_sum]
    apply sum_congr rfl
    intro e _
    ring
  intro J K G z c u v a b ht atom P R
  have sq (d : ℕ) (hs : Squarefree d) : μ d ^ 2 = 1 := by
    unfold μ
    exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hs
  have mul (i j : ℕ) (h : i*j ∈ S) : μ (i*j) = μ i * μ j := by
    unfold μ
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
       (Nat.coprime_of_squarefree_mul (mem_filter.mp h).2),Int.cast_mul]
  have ex (i j : ℕ) (hi : i ∈ S) (hj : j ∈ S) (r : ℝ) :
      (∑ d ∈ S, ∑ e ∈ S, r * atom i j d e * μ d * μ e) = r * μ i * μ j := by
    simp [atom,ite_and,mul_ite,ite_mul,hi,hj]
  have swap (I : Finset ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
      (∑ d ∈ S, ∑ e ∈ S, ∑ k ∈ I, f k d e) = ∑ k ∈ I, ∑ d ∈ S, ∑ e ∈ S, f k d e := by
    rw [sum_comm (s := I)]
    apply sum_congr rfl
    intro d _
    rw [sum_comm]
  have hp : (∑ d ∈ S, ∑ e ∈ S, P d e * μ d * μ e) = 0 := by
    unfold P
    simp only [sum_mul]
    rw [swap]
    apply sum_eq_zero
    intro j hj
    obtain ⟨ha,hb,ha',hb'⟩ := ht j hj
    simp only [mul_sub,sub_mul,sum_sub_distrib]
    rw [ex _ _ ha hb, ex _ _ ha' hb',mul _ _ ha,mul _ _ hb,mul _ _ ha',mul _ _ hb']
    have h1 := sq _ (mem_filter.mp ha).2.of_mul_left
    have h2 := sq _ (mem_filter.mp ha').2.of_mul_left
    linear_combination c j * μ (a j) * μ (b j) * h1 - c j * μ (a j) * μ (b j) * h2
  have hg : 0 ≤ ∑ d ∈ S, ∑ e ∈ S, (∑ k ∈ K, G k d * G k e) * μ d * μ e := by
    simp only [sum_mul]
    rw [swap]
    apply sum_nonneg
    intro k _
    convert sq_nonneg (∑ d ∈ S, G k d * μ d) using 1
    rw [pow_two,sum_mul]
    apply sum_congr rfl
    intro d _
    rw [mul_sum]
    apply sum_congr rfl
    intros;ring
  have hz : (∑ d ∈ S, ∑ e ∈ S, (if d = e then z d else 0) * μ d * μ e) = ∑ d ∈ S,z d := by
    apply sum_congr rfl
    intro d hd
    simp only [ite_mul,zero_mul,sum_ite_eq,if_pos hd]
    rw [mul_assoc,← pow_two, sq d (mem_filter.mp hd).2,mul_one]
  have hr : -(∑ d ∈ S, ∑ e ∈ S, |R d e|) ≤ ∑ d ∈ S, ∑ e ∈ S, R d e * μ d * μ e := by
    simp only [← sum_neg_distrib]
    refine sum_le_sum fun d hd => sum_le_sum fun e he => ?_
    have ab (i : ℕ) (hi : i ∈ S) : |μ i| = 1 := by
      unfold μ
      exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree (mem_filter.mp hi).2
    simpa only [abs_mul,ab d hd,ab e he,mul_one] using neg_abs_le (R d e * μ d * μ e)
  unfold R at hr
  simp only [sub_mul,sum_sub_distrib, hp,hz,← main] at hr
  linarith
