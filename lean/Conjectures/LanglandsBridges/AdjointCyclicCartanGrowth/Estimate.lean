import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Common
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Counts

noncomputable section
open scoped Classical
open Filter
namespace ACG

private def score (R : ℝ) (n x : ℕ) : ℝ := (n : ℝ) * (x : ℝ) / R^n

variable {R : ℝ}

private theorem score_le (hR : 0 < R) (n : ℕ) {x y : ℕ} (h : x ≤ y) :
    score R n x ≤ score R n y :=
  div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (Nat.cast_nonneg n))
    (pow_nonneg hR.le n)

private theorem score_add (R : ℝ) (n x y : ℕ) :
    score R n (x+y) = score R n x + score R n y := by
  simp only [score, Nat.cast_add, mul_add, add_div]

private theorem score_mul (R : ℝ) (n c x : ℕ) :
    score R n (c*x) = c * score R n x := by
  rw [score, score, Nat.cast_mul]
  ring

private theorem score_step (hR : 40 ≤ R) {n : ℕ} (hn : 9 ≤ n) (x : ℕ) :
    score R (n+1) x ≤ score R n x / 36 := by
  have hp : 0 < R := by linarith
  have hn' : (9 : ℝ) ≤ n := by exact_mod_cast hn
  have he : 36 * ((n : ℝ) + 1) ≤ (n : ℝ) * R := by nlinarith
  rw [score, score, Nat.cast_succ, pow_succ, div_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_right he (show (0 : ℝ) ≤ x * R^n by positivity)]

private theorem score_tiny {m : ℕ → ℕ} (hm : Tiny R m) :
    Tendsto (fun n => score R n (m n)) atTop (nhds 0) := by
  obtain ⟨t, ht, htR, C, _, hC⟩ := hm
  have hp : 0 < R := ht.trans htR
  have hlim := (tendsto_self_mul_const_pow_of_lt_one (div_nonneg ht.le hp.le)
    ((div_lt_one hp).mpr htR)).const_mul C
  rw [mul_zero] at hlim
  refine squeeze_zero (fun n => by unfold score; positivity) (fun n => ?_) hlim
  calc
    score R n (m n) ≤ (n : ℝ) * (C * t^n) / R^n :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hC n) (Nat.cast_nonneg n)) (pow_nonneg hp.le n)
    _ = C * ((n : ℝ) * (t/R)^n) := by rw [div_pow]; ring

-- Until the sequence reaches two, each step subtracts at least one quarter.
private theorem eventually_two (x : ℕ → ℝ) (N : ℕ)
    (hs : ∀ n, N ≤ n → x (n+1) ≤ 13/12 + x n / 3) :
    ∃ M, ∀ n, M ≤ n → x n ≤ 2 := by
  have hdec (k : ℕ) : x (N+k) ≤ 2 ∨ x (N+k) + k / 4 ≤ x N := by
    induction k with
    | zero => right; simp
    | succ k ih =>
      have hn := hs (N+k) (by omega)
      rw [← Nat.add_assoc, Nat.cast_succ]
      by_cases h : x (N+k) ≤ 2
      · left; linarith
      · right; linarith only [ih.resolve_left h, hn, h]
  obtain ⟨M, hM⟩ := exists_nat_gt (4 * x N)
  refine ⟨N + M, ?_⟩
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ n by omega)
  have hk : (M : ℝ) ≤ k := by exact_mod_cast (show M ≤ k by omega)
  rcases hdec k with h | h
  · exact h
  · linarith

theorem estimate {R : ℝ} (hR : 40 ≤ R) {f b d m : ℕ → ℕ}
    (hd : Tendsto (fun n : ℕ => (n : ℝ) * (d n : ℝ) / R^n) atTop (nhds 1))
    (hm : Tiny R m) (hub : ∀ n, f n ≤ b n) (hdb : ∀ n, d n ≤ b n)
    (hrec : ∀ n, 2 ≤ n → b (n+1) ≤ d (n+1) + 12 * b n + m (n+1))
    (hl : ∀ n, 2 ≤ n → b (n+1) ≤ f (n+1) + 12 * b n + 248 * m n) : Est R f := by
  have hp : 0 < R := by linarith
  change Tendsto (fun n => score R n (d n)) atTop (nhds 1) at hd
  have hout : ∀ᶠ n in atTop, 9 ≤ n ∧ 19/20 ≤ score R n (d n) ∧
      score R n (d n) ≤ 21/20 ∧ score R n (m n) ≤ 1/200 :=
    (eventually_ge_atTop 9).and
      ((hd.eventually_const_le (by norm_num)).and
        ((hd.eventually_le_const (by norm_num)).and
          ((score_tiny hm).eventually_le_const (by norm_num))))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hout
  have hstep (n : ℕ) (hn : N ≤ n) :
      score R (n+1) (b (n+1)) ≤ 13/12 + score R n (b n) / 3 := by
    have hn' := (hN n hn).1
    obtain ⟨_, _, hd', hm'⟩ := hN (n+1) (by omega)
    have hs := score_le hp (n+1) (hrec n (by omega))
    simp only [score_add, score_mul, Nat.cast_ofNat] at hs
    linarith only [hs, hd', hm', score_step hR hn' (b n)]
  obtain ⟨M, hM⟩ := eventually_two (fun n => score R n (b n)) N hstep
  refine ⟨max N M + 1, ?_⟩
  rintro (_ | n) hn
  · omega
  obtain ⟨hn', _, _, hm'⟩ := hN n (by omega)
  have hd' := (hN (n+1) (by omega)).2.1
  have hu := (score_le hp (n+1) (hub (n+1))).trans (hM (n+1) (by omega))
  have hs := (score_le hp (n+1) (hdb (n+1))).trans
    (score_le hp (n+1) (hl n (by omega)))
  simp only [score_add, score_mul, Nat.cast_ofNat] at hs
  have hlow : 1/5 ≤ score R (n+1) (f (n+1)) := by
    linarith only [hd', hs, hM n (by omega), hm', score_step hR hn' (b n),
      score_step hR hn' (m n)]
  rw [score, le_div_iff₀ (by positivity)] at hlow
  rw [score, div_le_iff₀ (by positivity)] at hu
  constructor <;> linarith only [hlow, hu]

end ACG
