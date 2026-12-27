import Conjectures.TriangleLogSaving.Ze02.Vertical.Result
import Conjectures.TriangleLogSaving.Ze02.Variation.Recovery
import Conjectures.TriangleLogSaving.Ze02.Mobius.Result

/- Quantitative uniqueness. The positive exponent comes from four
   steps: inversion over squares, localization on one period, the
   variation estimate and summation back over dilates. -/
noncomputable section
open MeasureTheory Set Filter HalfLog Real
open scoped Topology
namespace GridStability

theorem quantitative :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ f : ℝ → ℝ, ker f → bounded f → samples f δ →
        (∫ x : ℝ, |f x|) ≤ C * δ^((1:ℝ)/304) := by
  obtain ⟨A, hA, ha⟩ := arithmetic_reduction
  obtain ⟨M, hM, hm⟩ := profile_estimate hA
  refine ⟨A * √M, by positivity, ?_⟩
  intro δ hd hu f hf hbound hs
  obtain ⟨W, hw, hl, hg, hr⟩ := ha f hf hbound
  have hdual := zeta_duality hf hA hw hl
  have hpow : δ^((1:ℝ)/4) ≤ 1 := rpow_le_one hd.le hu (by norm_num)
  have estimate := hm W hw hdual _ (by positivity) hpow (hg δ hd hs)
  refine (hr _ (by positivity) (fun r _ => estimate r)).trans_eq ?_
  rw [sqrt_mul hM.le, ← rpow_mul hd.le, sqrt_eq_rpow (δ ^ (_:ℝ)), ← rpow_mul hd.le,
    show (1:ℝ)/4 * (1/38) * (1/2) = 1/304 by norm_num, mul_assoc]

private lemma scaled {f : ℝ → ℝ} (hf : ker f) :
    ∃ a : ℝ, 0 < a ∧ bounded (fun x => a * f x) := by
  choose B hB hb using hf.2.1.2
  let M := ∑ j ∈ Finset.range 3, B j
  have hk (j : ℕ) (hj : j ≤ 2) : B j ≤ M :=
    Finset.single_le_sum (fun i _ => (hB i).le) (Finset.mem_range.mpr (by omega : j < 3))
  have hp := (hB 0).trans_le (hk 0 (by decide))
  refine ⟨M⁻¹, by positivity, ?_⟩
  intro j hj x
  rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_pos (inv_pos.mpr hp)]
  exact (mul_le_mul_of_nonneg_left ((hb j x).trans (mul_le_mul_of_nonneg_right (hk j hj)
    (exp_pos _).le)) (inv_pos.mpr hp).le).trans_eq (inv_mul_cancel_left₀ hp.ne' _)

/-- Unnormalized full-grid uniqueness, with no bounds on the derivative
   constants except those in the kernel definition. -/
theorem full_grid {f : ℝ → ℝ} (hf : ker f) (hs : ∀ n : ℕ, 1 ≤ n → f (node n) = 0) :
    f = 0 := by
  obtain ⟨a, ha, h⟩ := scaled hf
  let g := fun x => a * f x
  have hg : ker g := Collision.scale hf a
  obtain ⟨C, hC, hq⟩ := quantitative
  have hm : (∫ x : ℝ, |g x|) ≤ 0 := by
    have ht : Tendsto (fun δ : ℝ => C * δ^((1:ℝ)/304)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun δ : ℝ => C * δ^((1:ℝ)/304)) :=
        continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr (by norm_num)))
      simpa [zero_rpow (by norm_num : (1:ℝ)/304 ≠ 0)] using
        (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds zero_lt_one)] with δ hδ hu
    refine hq _ hδ (le_of_lt hu) g hg h (fun n hn => ?_)
    simpa [g, hs n hn] using (le_of_lt hδ)
  have hn : 0 ≤ (fun x => |g x|) := fun x => abs_nonneg _
  have he := (integral_eq_zero_iff_of_nonneg hn (Collision.integrable hg).abs).mp
    (le_antisymm hm (integral_nonneg hn))
  have hz := (Continuous.ae_eq_iff_eq volume (hg.2.1.1 0).continuous.abs continuous_const).mp he
  funext x
  exact (mul_eq_zero.mp (abs_eq_zero.mp (congrFun hz x))).resolve_left ha.ne'

theorem eq_of_samples {f g : ℝ → ℝ} (hf : ker f) (hg : ker g)
    (hs : ∀ n : ℕ, 1 ≤ n → f (node n) = g (node n)) : f = g := by
  have h := full_grid (Collision.add hf (Collision.scale hg (-1)))
    (fun n hn => by simp [hs n hn])
  funext x
  simpa [sub_eq_add_neg, ← sub_eq_zero] using congrFun h x

end GridStability
