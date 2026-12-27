import Conjectures.Cuts.Refute9d23e16de781e80561548adf.OrbitLaws
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.JoinMix
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Exp

open MeasureTheory Finset

namespace P61.Base

variable {B : Base} {I : Type} [Fintype I] {u : I → ℕ → Bool} {ρ : I → ℝ → ℝ}
  {N Q : ℕ} {L : ℤ → ℕ} {η : ℝ}

theorem continuous_window (B : Base) (u : ℕ → Bool) (k : ℤ) (t l : ℕ) :
    Continuous (fun x => B.window u x k t l) := by
  have hs : Continuous (fun x => state B.q u x t) := by
    induction t with
    | zero => exact continuous_id
    | succ t ih =>
      simp only [state]
      fun_prop
  unfold window e
  fun_prop

theorem integrable_window (B : Base) (u : ℕ → Bool) (k : ℤ) (t l : ℕ)
    {f : ℝ → ℝ} (hf : Integrable f) :
    Integrable (fun x => f x • B.window u x k t l) :=
  hf.smul_bdd 1 (B.continuous_window u k t l).aestronglyMeasurable
    (ae_of_all _ fun _ => (norm_e _).le)

private theorem WindowLaw.integral_error (h : B.WindowLaw N η L Q u ρ)
    (i : I) (k : ℤ) (t : ℕ) :
    ‖(∫ x, ρ i x) • B.window (u i) 0 k t (L k) -
        ∫ x, ρ i x • B.window (u i) x k t (L k)‖ ≤
      (∫ x, ρ i x) * (2 * Real.pi * |(k : ℝ)| * (7 * B.q ^ t)) := by
  rw [← integral_smul_const, ← integral_sub ((h.integrable i).smul_const _)
    (B.integrable_window _ _ _ _ (h.integrable i)), ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((h.integrable i).mul_const _) (ae_of_all _ fun x => ?_)
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (h.nonneg i x)]
  by_cases hx : ρ i x = 0
  · simp [hx]
  exact mul_le_mul_of_nonneg_left
    (B.window_error (u i) x k t (L k) (h.bounded i x hx)) (h.nonneg i x)

private theorem WindowLaw.window_mean (h : B.WindowLaw N η L Q u ρ)
    (k : ℤ) (hk : k ≠ 0) (hkn : k.natAbs ≤ N)
    (t : ℕ) (ht : 0 < t) (ht' : t + L k ≤ Q) :
    ‖∑ i, (∫ x, ρ i x) • B.window (u i) 0 k t (L k)‖ ≤
      2 * Real.pi * |(k : ℝ)| * (7 * B.q ^ t) + η := by
  let Y := ∑ i, ∫ x, ρ i x • B.window (u i) x k t (L k)
  refine (norm_le_norm_sub_add _ Y).trans (add_le_add ?_ (h.small k hk hkn t ht ht'))
  unfold Y
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => h.integral_error i k t).trans ?_)
  rw [← sum_mul, h.mass, one_mul]

theorem WindowLaw.prediction_mean (h : B.WindowLaw N η L Q u ρ)
    (k : ℤ) (hk : k ≠ 0) (hkn : k.natAbs ≤ N)
    (K : ℝ) (hK : 1 ≤ K) (hK' : 2 * Real.pi * |(k : ℝ)| ≤ K) (hη : 0 ≤ η) :
    ‖∑ i, (∫ x, ρ i x) • B.prediction (u i) k Q (L k)‖ ≤ K * (25 + Q * η) := by
  simp only [prediction, ← mul_smul_comm, Finset.smul_sum, ← Finset.mul_sum,
    norm_mul, norm_e, one_mul]
  rw [sum_comm]
  refine B.sum_window_bound _ _ _ _ _ (by linarith) hη ?_
  intro j hj
  have hq := B.q_pos
  refine (h.window_mean k hk hkn (j + 1) (by omega) (by omega)).trans ?_
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right hK' (by positivity))
    (le_mul_of_one_le_left hη hK)

theorem FiniteLaws.goodMixtures (h : B.FiniteLaws) :
    GoodMixtures (fun ε i => point B.α ε * B.α ^ (i + 1)) := by
  intro N hN δ hδ
  let K := 1 + 2 * Real.pi * N
  have hK : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  have hKp : 0 < K := by linarith
  have hbound (k : ℤ) (hk : k.natAbs ≤ N) : 2 * Real.pi * |(k : ℝ)| ≤ K := by
    have hk' : |(k : ℝ)| ≤ N := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      exact_mod_cast hk
    exact (mul_le_mul_of_nonneg_left hk' (by positivity : 0 ≤ 2 * Real.pi)).trans
      (le_add_of_nonneg_left (by norm_num))
  let d := δ / (2 * K)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨L, M, hL, laws⟩ := h N hN d hd
  obtain ⟨m, hm⟩ := exists_nat_gt (((M : ℝ) + 25 * K) / (δ / 2))
  let Q := M + m + 1
  have hMQ : M ≤ Q := by unfold Q; omega
  have hsize : (M : ℝ) + 25 * K ≤ Q * (δ / 2) :=
    (div_le_iff₀ (by positivity : 0 < δ / 2)).mp
      (hm.le.trans (by exact_mod_cast (by unfold Q; omega : m ≤ Q)))
  have hbudget : (M : ℝ) + K * (25 + Q * d) ≤ δ * Q := by
    have hd' : K * (Q * d) = Q * (δ / 2) := by unfold d; field_simp
    linarith
  obtain ⟨I, inst, u, ρ, hw⟩ := laws Q hMQ
  refine ⟨Q, I, inst, u, (fun i => ∫ x, ρ i x),
    (fun i k => B.prediction (u i) k Q (L k)), by unfold Q; omega,
    fun i => integral_nonneg (hw.nonneg i), hw.mass, ?_, ?_⟩
  · intro k hk hkn
    exact (hw.prediction_mean k hk hkn K hK (hbound k hkn) hd.le).trans
      ((le_add_of_nonneg_left (Nat.cast_nonneg M)).trans hbudget)
  · intro i _ w a he k hk hkn
    obtain ⟨hl, hr⟩ := hL k hk hkn
    exact (B.block_error w (u i) a Q (L k) k K d he (hl.trans hMQ) (hbound k hkn) hr).trans
      ((add_le_add (by exact_mod_cast hl : (L k : ℝ) ≤ M) le_rfl).trans hbudget)

end P61.Base
