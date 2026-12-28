import Conjectures.TriangleLogSaving.Bv03.Corr

open Finset Filter Topology
noncomputable section
namespace BG3

theorem synthesis {d M r : ℕ} (π : Fin r) (v : ℝ) (z : ℂ)
    (F : Fin r → ℝ → ℕ → ℂ) (g : ℕ → ℂ)
    (b : Fin r → ℝ → ℝ) (hb : ∀ i u, 0 ≤ b i u)
    (D J : ℝ) (hJ : 0 ≤ J)
    (hs : ∀ U : Finset ℝ, (∑ i, ∑ u ∈ U, b i u) ≤ D)
    (hn : ∀ i u n, ‖F i u n‖ ≤ d * b i u)
    (he : ∀ i u, ‖corr d M (F i u) g -
       (if i = π then if u = v then z else 0 else 0)‖ ≤ J * b i u) :
    (∀ i n, Summable (fun u => F i u n)) ∧
    ‖corr d M (fun n => ∑ i, ∑' u, F i u n) g - z‖ ≤ J * D := by
  have habs (i : Fin r) (n : ℕ) : Summable (fun u => F i u n) := by
    apply summable_norm_iff.mp
    refine summable_of_sum_le (c := (d:ℝ)*D) (fun _ => norm_nonneg _) ?_
    intro U
    refine (sum_le_sum (fun u _ => hn i u n)).trans ?_
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (single_le_sum (f := fun j => ∑ u ∈ U, b j u)
      (fun j _ => sum_nonneg (fun u _ => hb j u)) (mem_univ i)).trans (hs U)
  refine ⟨habs, ?_⟩
  let S := fun (U : Finset ℝ) (n : ℕ) => ∑ i, ∑ u ∈ U, F i u n
  have ht (n : ℕ) : Tendsto (fun U => S U n) atTop (𝓝 (∑ i, ∑' u, F i u n)) :=
    tendsto_finsetSum univ (fun i _ => (habs i n).hasSum)
  apply le_of_tendsto ((corr_limit (d := d) (M := M) ht g).sub_const z).norm
  filter_upwards [eventually_ge_atTop ({v} : Finset ℝ)] with U hU
  have hv : v ∈ U := hU (mem_singleton_self _)
  have hsum : corr d M (S U) g - z = ∑ i, ∑ u ∈ U,
      (corr d M (F i u) g - (if i = π then if u = v then z else 0 else 0)) := by
    unfold S
    simp only [corr_sum, sum_sub_distrib, sum_ite_irrel, sum_const_zero, sum_ite_eq', hv,
      ite_true, mem_univ]
  rw [hsum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hs U) hJ)
  simp only [mul_sum]
  exact norm_sum_le_of_le _ (fun i _ => norm_sum_le_of_le _ (fun u _ => he i u))

def coeff {r : ℕ} (m : Fin r → ℝ → ℕ) (k : ℝ → ℝ) (v : ℝ) (i : Fin r) (u : ℝ) :=
  (m i u : ℝ) * (win k v u)^2

def weight {r : ℕ} (m : Fin r → ℝ → ℕ) (k : ℝ → ℝ) (v : ℝ) (i : Fin r) (u : ℝ) :=
  coeff m k v i u * loss v u

theorem coeff_nonneg {r : ℕ} (m : Fin r → ℝ → ℕ) (k : ℝ → ℝ) (v : ℝ) (i : Fin r) (u : ℝ) :
    0 ≤ coeff m k v i u := by unfold coeff; positivity

theorem weight_nn {r : ℕ} (m : Fin r → ℝ → ℕ) (k : ℝ → ℝ) (v : ℝ) (i : Fin r) (u : ℝ) :
    0 ≤ weight m k v i u :=
  mul_nonneg (coeff_nonneg ..) (le_trans zero_le_one (one_loss v u))

theorem atom_weight {d r : ℕ} (hd : 0 < d) [Group (Fin d)] (l : Fin r → ℕ)
    (χ : Fin r → Fin d → ℂ) (hc : chars l χ)
    (m : Fin r → ℝ → ℕ) (k : ℝ → ℝ) (v : ℝ) (i : Fin r) (u : ℝ) (n : ℕ) :
    ‖(coeff m k v i u : ℂ) * atom hd χ i u n‖ ≤ d * weight m k v i u := by
  rw [norm_mul, Complex.norm_real,Real.norm_of_nonneg (coeff_nonneg ..),mul_comm]
  exact mul_le_mul (atom_le hd hc i u n) (le_mul_of_one_le_right
    (coeff_nonneg ..) (one_loss v u)) (coeff_nonneg ..) (by positivity)

end BG3
