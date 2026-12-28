import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace UnitDisc
open Filter Topology

theorem roots {K Y:Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    [TopologicalSpace Y] [Zero Y] (p : ℕ) [Fact p.Prime] [CharP K p] (hp:5≤p)
    (a:K) (b:Y → Fin (p-1) → K) (d:Y → K)
    (hb:ContinuousAt b 0) (h0:b 0=0) (hd:ContinuousAt d 0) (hd0:d 0= -(a^p))
    (ε:ℝ) (he:0<ε) :
    ∀ᶠ y in 𝓝 (0:Y), ∀ r:K, Polynomial.eval r ((Polynomial.X : Polynomial K)^p +
      (∑ i : Fin (p-1), Polynomial.C (b y i) * Polynomial.X^(p-1-i.val)) +
      Polynomial.C (d y))=0 → ‖r-a‖ < ε := by
  let C := 1 + (1 + ‖a‖) / ε
  let S := fun y => (∑ i : Fin (p-1), ‖b y i‖) + ‖d y + a^p‖
  have cb : Continuous (fun v : Fin (p-1) → K => ∑ i, ‖v i‖) := by
    fun_prop
  have cs : ContinuousAt S 0 :=
    (cb.continuousAt.comp hb).add (hd.add continuousAt_const).norm
  have small : ∀ᶠ y in 𝓝 (0:Y), S y * C^p < 1 :=
    (cs.mul continuousAt_const).tendsto.eventually (gt_mem_nhds (by simp [S, h0, hd0]))
  filter_upwards [small] with y hy
  intro r hr
  by_contra! h
  have pos : 0 < ‖r-a‖ := he.trans_le h
  have base : 1 + ‖a‖ ≤ (1 + ‖a‖) / ε * ‖r-a‖ := by
    exact (div_mul_cancel₀ (1 + ‖a‖) he.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left h (by positivity))
  have one : 1 ≤ C * ‖r-a‖ := by
    unfold C
    rw [add_mul, one_mul]
    linarith [norm_nonneg a]
  have top : ‖r‖ ≤ C * ‖r-a‖ := by
    unfold C
    rw [add_mul, one_mul]
    linarith [norm_le_norm_sub_add r a]
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C] at hr
  let f := fun i : Fin (p-1) => b y i * r^(p-1-i.val)
  have eq : (r-a)^p = -((∑ i, f i) + (d y + a^p)) := by
    rw [sub_pow_char (p := p)]
    change r^p + (∑ i, f i) + d y = 0 at hr
    linear_combination hr
  have sum : ‖∑ i, f i‖ ≤ (∑ i, ‖b y i‖) * (C * ‖r-a‖)^p := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    dsimp [f]
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) top _).trans
      (pow_le_pow_right₀ one (by omega))) (norm_nonneg _)
  have bound : ‖r-a‖^p ≤ S y * (C * ‖r-a‖)^p := by
    rw [← norm_pow, eq, norm_neg]
    unfold S
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add sum
      (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ one)))
  rw [mul_pow, ← mul_assoc] at bound
  exact (not_lt_of_ge bound) (mul_lt_of_lt_one_left (pow_pos pos p) hy)

end UnitDisc
