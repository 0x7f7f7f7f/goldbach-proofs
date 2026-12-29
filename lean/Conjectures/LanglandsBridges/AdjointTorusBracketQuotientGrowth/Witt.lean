import Conjectures.LanglandsBridges.AdjointTorusBracketQuotientGrowth.Trace
import Conjectures.LanglandsBridges.AdjointTorusBracketQuotientGrowth.Convolution

/- Adapted from the parallel private proof of AdjointQuadraticInvariantAsymptotics,
   by the sibling agent for Theorem 37.4. Rechecked independently for Theorem 36.14. -/

noncomputable section
open scoped Classical
open EIC ACG
namespace ATQ

variable {K : Type} [Field K] [CharZero K] {f : V8 K →ₗ[K] Space K}
  (hf : Model K f)

/-- The degree k+1 logarithmic coefficient including the proper powers. -/
def witt (t : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k+1), ∑ a : Idx K j, gamma j (tilt t (μ hf j a)) k

theorem witt_conv (t : ℝ) (n : ℕ) :
    conv1 (witt hf t) (mass t) n = (n:ℝ) * mass t n := by
  have he (k : ℕ) (hk : k ∈ Finset.range n) :
      witt hf t k = ∑ j ∈ Finset.range n, ∑ a : Idx K j, gamma j (tilt t (μ hf j a)) k := by
    apply Finset.sum_subset (Finset.range_mono (Finset.mem_range.mp hk))
    intro j _ hj
    exact Finset.sum_eq_zero fun a _ =>
      gamma_low (Nat.lt_of_succ_le (Nat.le_of_not_gt (mt Finset.mem_range.mpr hj))) _
  rw [← Dynkin.sum_tracePart hf]
  unfold conv1
  rw [Finset.sum_congr rfl (fun k hk => congrArg (fun z => z * mass t (n-1-k)) (he k hk))]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact conv_gamma (mass t) (Dynkin.tracePart hf t j a) j (tilt t (μ hf j a))
    (fun _ hn => Dynkin.tracePart_zero hf t j a hn) (Dynkin.tracePart_next hf t j a) n


end ATQ
