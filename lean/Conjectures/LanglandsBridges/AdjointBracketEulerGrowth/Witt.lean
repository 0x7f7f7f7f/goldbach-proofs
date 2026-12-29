import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.Trace
import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.Convolution

/- Adapted from the parallel private proof of AdjointQuadraticInvariantAsymptotics,
   by the sibling agent for Theorem 37.4. Rechecked independently for Theorem 36.14. -/

noncomputable section
open scoped Classical
open EIC ACG
namespace ABEG

variable (δ : Direction)

variable {K : Type} [Field K] [CharZero K] {f : V8 K →ₗ[K] Space K}
  (hf : Model K f)

/-- The degree k+1 logarithmic coefficient including the proper powers. -/
def witt (t : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k+1), ∑ a : Idx K j, gamma j (tilt δ t (μ hf j a)) k

theorem witt_conv (t : ℝ) (n : ℕ) :
    conv1 (witt δ hf t) (mass δ t) n = (n:ℝ) * mass δ t n := by
  have he (k : ℕ) (hk : k ∈ Finset.range n) :
      witt δ hf t k = ∑ j ∈ Finset.range n, ∑ a : Idx K j, gamma j (tilt δ t (μ hf j a)) k := by
    apply Finset.sum_subset (Finset.range_mono (Finset.mem_range.mp hk))
    intro j _ hj
    exact Finset.sum_eq_zero fun a _ =>
      gamma_low (Nat.lt_of_succ_le (Nat.le_of_not_gt (mt Finset.mem_range.mpr hj))) _
  rw [← Dynkin.sum_tracePart δ hf]
  unfold conv1
  rw [Finset.sum_congr rfl (fun k hk => congrArg (fun z => z * mass δ t (n-1-k)) (he k hk))]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact conv_gamma (mass δ t) (Dynkin.tracePart δ hf t j a) j (tilt δ t (μ hf j a))
    (fun _ hn => Dynkin.tracePart_zero δ hf t j a hn) (Dynkin.tracePart_next δ hf t j a) n


end ABEG
