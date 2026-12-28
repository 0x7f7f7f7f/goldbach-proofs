import Mathlib


namespace ZZFive

lemma chord (u v : ℝ) (h : |u-v| ≤ 42/10) :
    |u-v| ≤ 4 * ‖Complex.exp (Complex.I * (u:ℂ)) - Complex.exp (Complex.I * (v:ℂ))‖ := by
  have eq : Complex.exp (Complex.I * (u:ℂ)) - Complex.exp (Complex.I * (v:ℂ)) =
      (Complex.exp (Complex.I * ((u-v:ℝ):ℂ)) - 1) * Complex.exp (Complex.I * (v:ℂ)) := by
    rw [sub_mul, one_mul, ← Complex.exp_add, Complex.ofReal_sub, mul_sub, sub_add_cancel]
  rw [eq, Complex.norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  let x := (u-v)/2
  have hx : |x| = |u-v| / 2 := by
    unfold x
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hb : |x| ≤ 21 / 10 := by linarith
  have hc := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) hb 2) (abs_nonneg x)
  have ha := abs_add_le (x - Real.sin x) (Real.sin x)
  rw [sub_add_cancel] at ha
  change |u-v| ≤ 4 * (2 * |Real.sin x|)
  linarith only [hx, hc, ha, Real.abs_sub_sin_le x, abs_nonneg x]

end ZZFive


namespace ZZFive
open Finset

lemma drift_bound (n : ℕ) (hn : 1 ≤ n) (z : ℂ) (hz : ‖z‖ = 1) (v : ℕ → ℂ) :
    ‖1-z‖ * ‖∑ j ∈ Finset.Icc 1 n, v j‖ ≤
      ‖v 1‖ + ‖v n‖ + ∑ j ∈ Finset.Ico 1 n, ‖v (j+1) - z*v j‖ := by
  have ht := Finset.sum_Ico_sub v hn
  rw [Finset.sum_sub_distrib] at ht
  have he : (1-z) * (∑ j ∈ Icc 1 n, v j) =
      (v 1 - z * v n) + ∑ j ∈ Ico 1 n, (v (j+1) - z * v j) := by
    rw [← Finset.sum_Ico_add_eq_sum_Icc (f := v) hn, Finset.sum_sub_distrib,
      ← Finset.mul_sum, sub_eq_iff_eq_add.mp ht]
    ring
  rw [← norm_mul, he]
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_sum_le _ _))
  simpa only [norm_mul, hz, one_mul] using norm_sub_le (v 1) (z * v n)

end ZZFive


namespace ZZFive
open Finset

lemma inv_sum (W : Finset ℕ) (q : ℕ) :
    (∑ p ∈ W, 1 / ((Nat.dist p q : ℝ) + 1)^2) ≤ 4 := by
  have telesc (n : ℕ) :
      (∑ k ∈ range n, 1 / ((k : ℝ) + 1)^2) + 2 / ((n : ℝ) + 1) ≤ 2 := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      have hn : 1 / ((n : ℝ) + 1)^2 + 2 / ((n : ℝ) + 1 + 1) ≤ 2 / ((n : ℝ) + 1) := by
        field_simp
        nlinarith [show 0 ≤ (n : ℝ) by positivity]
      rw [sum_range_succ, Nat.cast_succ]
      linarith only [ih, hn]
  have side (s : Finset ℕ) (he : Set.InjOn (fun p => Nat.dist p q) s) :
      (∑ p ∈ s, 1 / ((Nat.dist p q : ℝ) + 1)^2) ≤ 2 := by
    let n := s.sup (fun p => Nat.dist p q) + 1
    have ht : (∑ k ∈ range n, 1 / ((k : ℝ) + 1)^2) ≤ 2 :=
      (le_add_of_nonneg_right (by positivity : 0 ≤ 2 / ((n : ℝ) + 1))).trans (telesc n)
    refine le_trans ?_ ht
    apply Finset.sum_le_sum_of_injOn (fun p => Nat.dist p q) he
    · intro k hk
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hk
      exact mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := fun p => Nat.dist p q) hp))
    · exact fun _ _ => le_rfl
    · intro k _ _
      positivity
  rw [← Finset.sum_filter_add_sum_filter_not W (fun p => p ≤ q)
    (fun p => 1 / ((Nat.dist p q : ℝ) + 1)^2)]
  refine le_trans (add_le_add (side _ ?_) (side _ ?_)) (by norm_num)
  all_goals
    intro a ha b hb hab
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    change Nat.dist a q = Nat.dist b q at hab
    unfold Nat.dist at hab
    omega

end ZZFive


namespace ZZFive
open Finset

lemma gap (P : ℕ) (hP : 1 ≤ P) (a b : ℝ) (ha : 4 ≤ |a|) (ha' : |a| ≤ 6)
    (p q : ℕ) (hp : p ∈ Ico P (2*P)) (hq : q ∈ Ico P (2*P)) (hpq : p ≤ q) :
    (Nat.dist p q : ℝ) ≤ 2 * P *
      ‖Complex.exp (Complex.I * ((b + a * Real.log p : ℝ):ℂ)) -
        Complex.exp (Complex.I * ((b + a * Real.log q : ℝ):ℂ))‖ := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by have := (mem_Ico.mp hp).1; omega)
  have hpqr : (p:ℝ) ≤ q := by exact_mod_cast hpq
  have hq0 := hp0.trans_le hpqr
  have hqP : (q : ℝ) ≤ 2 * P := by exact_mod_cast (mem_Ico.mp hq).2.le
  have hqp : (q : ℝ) ≤ 2 * p := by
    have hpP : (P : ℝ) ≤ p := by exact_mod_cast (mem_Ico.mp hp).1
    linarith
  have hlog := Real.log_le_log hp0 hpqr
  have hlog' : Real.log q - Real.log p ≤ 7 / 10 := by
    have h := Real.log_le_log hq0 hqp
    rw [Real.log_mul (by norm_num) hp0.ne'] at h
    linarith [Real.log_two_lt_d9]
  have he : |(b + a * Real.log p) - (b + a * Real.log q)| =
      |a| * (Real.log q - Real.log p) := by
    rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlog)]
  have hsmall : |(b + a * Real.log p) - (b + a * Real.log q)| ≤ 42 / 10 := by
    rw [he]
    exact (mul_le_mul ha' hlog' (sub_nonneg.mpr hlog) (by norm_num)).trans (by norm_num)
  have hc := chord _ _ hsmall
  rw [he] at hc
  have hh := (mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hlog)).trans hc
  have hl : (q:ℝ) - p ≤ (Real.log q - Real.log p) * q := by
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hq0 hp0)
    rw [Real.log_div hq0.ne' hp0.ne', inv_div] at h
    rw [← div_le_iff₀ hq0, sub_div, div_self hq0.ne']
    exact h
  rw [Nat.dist_eq_sub_of_le hpq, Nat.cast_sub hpq]
  refine hl.trans ((mul_le_mul_of_nonneg_left hqP (sub_nonneg.mpr hlog)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ P by positivity)]

end ZZFive

open ZZFive


theorem Conjectures.TriangleLogSaving.Zz05 : (∃ C : ℝ, 0 < C ∧
∀ (P n : ℕ), 1 ≤ P → 1 ≤ n →
∀ (a b : ℝ), 4 ≤ |a| → |a| ≤ 6 →
let z := fun p : ℕ => Complex.exp (Complex.I * ((b + a*Real.log p:ℝ):ℂ))
let I := Finset.Ico P (2*P)
let near := fun p => (4:ℝ)*P*‖1-z p‖ < 1
let drift := fun (n : ℕ) (z : ℂ) (v : ℕ → ℂ) =>
  ‖v 1‖ + ‖v n‖ + ∑ j ∈ Finset.Ico 1 n, ‖v (j+1) - z*v j‖
(I.filter (fun p => (4:ℝ)*P*‖1-z p‖ < 1)).card ≤ 1 ∧
∀ (L : ℝ) (W : Finset ℕ) (v : ℕ → ℕ → ℂ), 0 ≤ L → W ⊆ I →
  (∀ p ∈ W, ¬ near p ∧ (drift n (z p) (v p))^2 ≤ L) →
  (∑ p ∈ W, ‖∑ j ∈ Finset.Icc 1 n, v p j‖^2) ≤ C*(P:ℝ)^2*L) := by
  refine ⟨256, by norm_num, ?_⟩
  intro P n hP hn a b ha ha' z I near drift
  have sep (p q : ℕ) (hp : p ∈ I) (hq : q ∈ I) :
      (Nat.dist p q : ℝ) ≤ 2 * P * ‖z p - z q‖ := by
    rcases le_total p q with h|h
    · exact gap P hP a b ha ha' p q hp hq h
    · rw [Nat.dist_comm, norm_sub_rev]
      exact gap P hP a b ha ha' q p hq hp h
  have htriangle (p q : ℕ) (hp : p ∈ I) (hq : q ∈ I) :
      (Nat.dist p q : ℝ) ≤ 2 * P * (‖1 - z p‖ + ‖1 - z q‖) := by
    refine (sep p q hp hq).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [norm_sub_rev (z p) (z q), show z q - z p = (1 - z p) - (1 - z q) by ring]
    exact norm_sub_le _ _
  constructor
  · refine Finset.card_le_one.mpr ?_
    intro p hp q hq
    obtain ⟨hpI,hp1⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqI,hq1⟩ := Finset.mem_filter.mp hq
    have hd : (Nat.dist p q : ℝ) < 1 := by
      linarith only [hp1,hq1,htriangle p q hpI hqI]
    have hd' : Nat.dist p q < 1 := by exact_mod_cast hd
    unfold Nat.dist at hd'
    omega
  intro L W v hL hW hv
  by_cases he : W.Nonempty
  · obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image W (fun r => ‖1 - z r‖) he
    have hpoint (p : ℕ) (hp : p ∈ W) :
        ‖∑ j ∈ Finset.Icc 1 n, v p j‖^2 ≤
          (64 * (P:ℝ)^2 * L) * (1 / ((Nat.dist p q : ℝ) + 1)^2) := by
      have hp1 : 1 ≤ 4 * (P:ℝ) * ‖1-z p‖ := le_of_not_gt (hv p hp).1
      have hd : (Nat.dist p q : ℝ) + 1 ≤ 8 * P * ‖1-z p‖ := by
        have hmin' : ‖1-z q‖ ≤ ‖1-z p‖ := hmin p hp
        linarith only [hp1, htriangle p q (hW hp) (hW hq),
          mul_le_mul_of_nonneg_left hmin' (show (0:ℝ) ≤ P by positivity)]
      have hz : ‖z p‖ = 1 := Complex.norm_exp_I_mul_ofReal _
      have hD : ‖1-z p‖ * ‖∑ j ∈ Finset.Icc 1 n, v p j‖ ≤ drift n (z p) (v p) :=
        drift_bound n hn _ hz _
      have hprod : ((Nat.dist p q : ℝ) + 1) * ‖∑ j ∈ Finset.Icc 1 n, v p j‖ ≤
          8 * P * drift n (z p) (v p) := by
        refine (mul_le_mul_of_nonneg_right hd (norm_nonneg _)).trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hD (by positivity)
      rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
      have hs := pow_le_pow_left₀ (by positivity) hprod 2
      linarith only [hs, mul_le_mul_of_nonneg_left (hv p hp).2
        (show (0:ℝ) ≤ (P:ℝ)^2 by positivity)]
    refine (Finset.sum_le_sum hpoint).trans ?_
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (inv_sum W q) (by positivity)).trans_eq (by ring)
  · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty]
    positivity
