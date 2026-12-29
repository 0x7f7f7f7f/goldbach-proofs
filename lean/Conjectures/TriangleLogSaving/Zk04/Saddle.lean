import Conjectures.TriangleLogSaving.Zk04.Gamma

noncomputable section
open MeasureTheory ZE Filter
open scoped Real Topology
namespace Causal

private theorem env_three {T : ℝ} (hT : 10000 ≤ T) {n : ℕ} (hn : (n:ℝ) ≤ T) :
    env T n 3 ≤ 1/T^4 := by
  have hpos : 0 < T := by linarith
  have ht : 0 < T-3 := by linarith
  have hbase : T/(T-3) ≤ Real.exp (3/(T-3)) := by
    rw [show T/(T-3) = 3/(T-3) + 1 by field_simp; ring]
    exact Real.add_one_le_exp _
  have hpow : (T/(T-3))^n ≤ T := by
    calc
      _ ≤ Real.exp (3/(T-3)) ^ n := pow_le_pow_left₀ (by positivity) hbase _
      _ = Real.exp ((n:ℝ) * (3/(T-3))) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp 6 := by
        rw [Real.exp_le_exp, ← mul_div_assoc, div_le_iff₀ ht]
        linarith
      _ = Real.exp 1 ^ 6 := by simp
      _ ≤ (3:ℝ)^6 := pow_le_pow_left₀ (Real.exp_pos _).le
        (by linarith [Real.exp_one_lt_d9]) _
      _ ≤ T := by linarith
  unfold env
  calc
    _ ≤ T / T^6 * T := by gcongr; linarith
    _ = _ := by field_simp

private theorem env_saddle {T : ℝ} (hT : 10000 ≤ T) {n : ℕ} (hn : 2 ≤ n)
    (hnT : (n:ℝ) ≤ T) {σ : ℝ} (hσ : σ ≤ 0) (x : ℝ) :
    2 * (env T n σ * Real.exp (-(σ*x))) ≤
      (T-σ)/(10*n) * (T/(T-σ))^n * Real.exp (-(σ*x)) := by
  have hpos : 0 < T := by linarith
  have ht : 0 < T-σ := by linarith
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hd : 2 * (10 * (n:ℝ)) ≤ T^6 := by
    have h2 : 2 * (10 * (n:ℝ)) ≤ T^2 := by nlinarith
    exact h2.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  unfold env
  rw [← mul_assoc, ← mul_assoc, ← mul_div_assoc]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left hd ht.le]

theorem saddle : ∀ T : ℝ, 10000 ≤ T → ∀ n : ℕ, 2 ≤ n → (n:ℝ) ≤ T →
    ∀ g : ℝ → ℝ, fast 3 g → posSupp g →
    (∀ σ : ℝ, σ ≤ 3 → ∀ x : ℝ, |g x| ≤ env T n σ * Real.exp (-(σ*x))) →
    let h := fun x => pulse T n x + g x
    fast 3 h ∧ posSupp h ∧ (∀ x : ℝ, x ≤ (n:ℝ)/T → 0 ≤ h x) ∧
    (∀ x : ℝ, ((n:ℝ)-1)/T ≤ x → x ≤ (n:ℝ)/T → T/(200*n) ≤ h x) ∧
    (∀ x : ℝ, -(1/T^4) * Real.exp (-(3*x)) ≤ h x) ∧
    ∀ z : ℂ, |z.re| < 1 → lap h z = gen T n z + lap g z := by
  intro T hT n hn hnT g hg hs he h
  have hpos : 0 < T := by linarith
  obtain ⟨hf, hsupp, hp, hlap, hlo, hend⟩ := gamma T (by linarith) n hn
  have hhalf (x : ℝ) (hx : x ≤ (n:ℝ)/T) : pulse T n x ≤ 2 * h x := by
    change pulse T n x ≤ 2 * (pulse T n x + g x)
    rcases lt_trichotomy x 0 with hx' | rfl | hx'
    · rw [hs x hx']
      linarith [hp x]
    · have hg0 : g 0 = 0 := by
        refine tendsto_nhds_unique_of_eventuallyEq
          (hg.1.continuousWithinAt.tendsto (s := Set.Iio (0:ℝ))) tendsto_const_nhds ?_
        exact (eventually_mem_nhdsWithin).mono hs
      rw [hg0]
      linarith [hp 0]
    · let σ := T - (n:ℝ)/x
      have hσ : σ ≤ 0 := by
        exact sub_nonpos.mpr ((le_div_iff₀ hx').mpr
          (by rw [mul_comm]; exact (le_div_iff₀ hpos).mp hx))
      have hb : 2 * |g x| ≤ pulse T n x :=
        (mul_le_mul_of_nonneg_left (he σ (by linarith) x) (by norm_num : (0:ℝ) ≤ 2)).trans
          ((env_saddle hT hn hnT hσ x).trans (hlo x hx' hx))
      linarith [neg_le_abs (g x)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨cf, A, hA, ha⟩ := hf
    obtain ⟨cg, B, hB, hb⟩ := hg
    refine ⟨cf.add cg, A+B, by positivity, fun x => ?_⟩
    rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add (ha x) (hb x))
  · intro x hx
    simp [h, hsupp x hx, hs x hx]
  · intro x hx
    linarith [hhalf x hx, hp x]
  · intro x hx hy
    have hh : T / (100 * (n:ℝ)) = 2 * (T / (200 * (n:ℝ))) := by ring
    linarith [hhalf x hy, hend x hx hy]
  · intro x
    have hb := (he 3 le_rfl x).trans
      (mul_le_mul_of_nonneg_right (env_three hT hnT) (Real.exp_pos _).le)
    unfold h
    linarith [neg_le_abs (g x), hp x]
  · intro z hz
    rw [← hlap z hz]
    simp only [lap, h, Complex.ofReal_add, mul_add]
    exact integral_add (lap_int hf (by linarith : |z.re| < 3 - 1))
      (lap_int hg (by linarith : |z.re| < 3 - 1))

end Causal
