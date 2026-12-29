import Conjectures.TriangleLogSaving.Zl04.Uniform

noncomputable section
open MeasureTheory Filter ZetaWindow
open scoped Real Topology
namespace PhiCone

open Set

theorem increase (s n : ℕ) :
    ((n+s).factorial:ℝ) ≤ 2^(n+s) * n.factorial * s.factorial := by
  exact_mod_cast (show (n+s).factorial ≤ 2^(n+s)*n.factorial*s.factorial by
    calc
      _ = (n+s).choose s * n.factorial * s.factorial :=
        (Nat.add_choose_mul_factorial_mul_factorial n s).symm
      _ ≤ _ := by gcongr; exact Nat.choose_le_two_pow _ _)

theorem iters (n s : ℕ) :
    iteratedDeriv n (iteratedDeriv s phi) = iteratedDeriv (n+s) phi := by
  simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]

theorem shiftsBound (s : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (x : ℝ),
      |iteratedDeriv n (iteratedDeriv s phi) x| ≤ C * 48^n * n.factorial := by
  obtain ⟨D,hD,h⟩ := uniform
  refine ⟨D * 48^s * s.factorial, by positivity, fun n x => ?_⟩
  rw [iters]
  exact (h _ x).trans (calc
    _ ≤ D * 24^(n+s) * (2^(n+s)*n.factorial*s.factorial) * 1 := by
      gcongr
      · exact increase s n
      · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg x))
    _ = _ := by rw [show (48:ℝ) = 24 * 2 by norm_num, mul_pow, mul_pow, pow_add, pow_add]; ring)

private lemma taylorterm (C : ℝ) (n : ℕ) {d z : ℝ}
    (hz : |z| ≤ C * 48^n * n.factorial) :
    |((n.factorial:ℝ)⁻¹ * d^n) * z| ≤ C * (48 * |d|)^n := by
  rw [abs_mul,abs_mul,abs_inv,abs_pow,abs_of_nonneg (Nat.cast_nonneg _)]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hz (by positivity)
    _ = _ := by rw [mul_pow]; field_simp

private theorem expand_real (f : ℝ → ℝ) (hf : ∀ n : ℕ, ContDiff ℝ n f)
    (C : ℝ) (_hC : 0 < C) (hb : ∀ (n : ℕ) (x : ℝ), |iteratedDeriv n f x| ≤ C * 48^n * n.factorial)
    (x d : ℝ) (hd : 48 * |d| < 1) :
    HasSum (fun n : ℕ => ((n.factorial:ℝ)⁻¹ * d^n) * iteratedDeriv n f x) (f (x+d)) := by
  have hr := mul_nonneg (show (0:ℝ) ≤ 48 by norm_num) (abs_nonneg d)
  have hs : Summable (fun n : ℕ => ((n.factorial:ℝ)⁻¹ * d^n) * iteratedDeriv n f x) :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hr hd).mul_left C) (fun n => by
      rw [Real.norm_eq_abs]; exact taylorterm C n (hb n x))
  apply (hs.hasSum_iff_tendsto_nat).mpr
  rw [← tendsto_add_atTop_iff_nat 1,Metric.tendsto_nhds]
  intro ε hε
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hd).comp (tendsto_add_atTop_nat 1)
  have hu : Tendsto (fun n : ℕ => C * (48*|d|)^(n+1)) atTop (𝓝 0) := by
    simpa using ht.const_mul C
  filter_upwards [hu.eventually (gt_mem_nhds hε)] with n hn
  rw [dist_comm, Real.dist_eq]
  by_cases hx : x = x+d
  · have : d = 0 := by linarith
    simp [this, Finset.sum_range_succ', zero_pow, hε]
  obtain ⟨y,_,hy⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=n) hx
    (by simpa using (hf (n+1)).contDiffOn (s:=uIcc x (x+d)))
  rw [taylor_within_apply, add_sub_cancel_left] at hy
  simp only [smul_eq_mul, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx)
    (hf _).contDiffAt (left_mem_uIcc (a:=x) (b:=x+d))] at hy
  rw [hy, show iteratedDeriv (n+1) f y * d ^ (n+1) / (↑(n+1).factorial:ℝ) =
    (↑(n+1).factorial:ℝ)⁻¹ * d ^ (n+1) * iteratedDeriv (n+1) f y by ring]
  exact lt_of_le_of_lt (taylorterm C _ (hb _ y)) hn

theorem twice (j : ℕ) (x h : ℝ) (hh : 48 * |h| < 1) :
    HasSum (fun k : ℕ => (2 * (((2*k).factorial:ℝ)⁻¹ * h^(2*k))) *
      iteratedDeriv (2*(k+j)) phi x)
      (iteratedDeriv (2*j) phi (x+h) + iteratedDeriv (2*j) phi (x-h)) := by
  have hreg : ∀ n : ℕ, ContDiff ℝ n (iteratedDeriv (2*j) phi) := by
    intro n
    rw [iteratedDeriv_eq_iterate]
    exact ContDiff.iterate_deriv' n (2*j) (phi_smooth _)
  obtain ⟨C,hC,hb⟩ := shiftsBound (2*j)
  have hs := (expand_real _ hreg C hC hb x h hh).add
    (expand_real _ hreg C hC hb x (-h) (by simpa using hh))
  simp only [iters, ← sub_eq_add_neg] at hs
  have hi : Function.Injective (fun n : ℕ => 2*n) := fun a b h => by dsimp only at h; omega
  have h' := (hi.hasSum_iff (f:=fun n : ℕ =>
    ((n.factorial:ℝ)⁻¹ * h^n) * iteratedDeriv (n + 2*j) phi x +
    ((n.factorial:ℝ)⁻¹ * (-h)^n) * iteratedDeriv (n + 2*j) phi x) (by
      intro n hn
      obtain ⟨i, hi | hi⟩ := Nat.even_or_odd' n
      · exact False.elim (hn ⟨i,hi.symm⟩)
      rw [hi, Odd.neg_pow (show Odd (2*i+1) from ⟨i,rfl⟩)]
      ring)).mpr hs
  refine h'.congr_fun fun n => ?_
  simp only [Function.comp_apply, mul_add, Even.neg_pow (show Even (2*n) from even_two_mul n)]
  ring

end PhiCone
