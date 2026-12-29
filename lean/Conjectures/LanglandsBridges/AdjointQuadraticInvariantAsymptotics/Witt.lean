import Conjectures.LanglandsBridges.AdjointQuadraticInvariantAsymptotics.Trace
import Conjectures.LanglandsBridges.AdjointQuadraticInvariantAsymptotics.Convolution

noncomputable section
open scoped Classical
open EIC ACG
namespace AQ

variable {K : Type} [Field K] [CharZero K] {f : V8 K →ₗ[K] Space K}
  (hf : Model K f)

/-- The degree k+1 logarithmic coefficient including the proper powers. -/
def witt (t : Ang) (k : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (k+1), ∑ a : Idx K j, gamma j (psi t (μ hf j a)) k

theorem witt_conv (t : Ang) (n : ℕ) :
    conv1 (witt hf t) (H t) n = (n:ℂ) * H t n := by
  have he (k : ℕ) (hk : k ∈ Finset.range n) :
      witt hf t k = ∑ j ∈ Finset.range n, ∑ a : Idx K j, gamma j (psi t (μ hf j a)) k := by
    apply Finset.sum_subset (Finset.range_mono (Finset.mem_range.mp hk))
    intro j _ hj
    exact Finset.sum_eq_zero fun a _ =>
      gamma_low (Nat.lt_of_succ_le (Nat.le_of_not_gt (mt Finset.mem_range.mpr hj))) _
  rw [← Dynkin.sum_tracePart hf]
  unfold conv1
  rw [Finset.sum_congr rfl (fun k hk => congrArg (fun z => z * H t (n-1-k)) (he k hk))]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact conv_gamma (H t) (Dynkin.tracePart hf t j a) j (psi t (μ hf j a))
    (fun _ hn => Dynkin.tracePart_zero hf t j a hn) (Dynkin.tracePart_next hf t j a) n

private theorem witt_block (t : Ang) (j k : ℕ) (h : j < k) :
    ‖∑ a : Idx K j, gamma j (psi t (μ hf j a)) k‖ ≤ ((k+1:ℕ):ℝ) * 16^(k+1) := by
  by_cases hc : k < j+j+1
  · simp only [gamma_short h hc, Finset.sum_const_zero, norm_zero]
    positivity
  have he : (Fintype.card (Idx K j) : ℝ) ≤ (16 : ℝ)^(k+1) := by
    have hh : Fintype.card (Idx K j) ≤ 16^(k+1) := by
      change Fintype.card (Fin (Module.finrank K (layers K j))) ≤ _
      rw [Fintype.card_fin]
      calc
        _ ≤ 248^(j+1) := layer_bound hf j
        _ ≤ (16^2)^(j+1) := Nat.pow_le_pow_left (by norm_num) _
        _ = 16^(2*(j+1)) := (pow_mul _ _ _).symm
        _ ≤ 16^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast hh
  calc
    _ ≤ ∑ a : Idx K j, ‖gamma j (psi t (μ hf j a)) k‖ := norm_sum_le _ _
    _ ≤ ∑ _a : Idx K j, ((j+1:ℕ):ℝ) :=
      Finset.sum_le_sum fun _ _ => norm_gamma j k (norm_psi _ _)
    _ = ((j+1:ℕ):ℝ) * Fintype.card (Idx K j) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    _ ≤ _ := mul_le_mul (Nat.cast_le.mpr (by omega)) he (by positivity) (by positivity)

theorem witt_error (t : Ang) (k : ℕ) :
    ‖witt hf t k - ((k+1:ℕ):ℂ) * character hf (k+1) t‖ ≤ ((k+1:ℕ):ℝ)^2 * 16^(k+1) := by
  have hl : (∑ a : Idx K k, gamma k (psi t (μ hf k a)) k) =
      ((k+1:ℕ):ℂ) * character hf (k+1) t := by
    change _ = ((k+1:ℕ):ℂ) * ∑ a : Idx K k, psi t (μ hf k a)
    rw [mul_comm, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => gamma_same k _
  rw [witt,Finset.sum_range_succ,hl,add_sub_cancel_right]
  calc
    _ ≤ ∑ j ∈ Finset.range k, ‖∑ a : Idx K j, gamma j (psi t (μ hf j a)) k‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range k, ((k+1:ℕ):ℝ) * 16^(k+1) :=
      Finset.sum_le_sum fun j hj => witt_block hf t j k (Finset.mem_range.mp hj)
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_assoc,sq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.le_succ k)) (by positivity)) (by positivity)

end AQ
