import Conjectures.Goldbach.RoughShiftExceptionalSet.Part008

/-! 由中心区间的对数权上界推出单个固定 N 的全部区间计数上界。 -/

namespace ExceptionalSetResearch.RoughShift
open Filter Real Finset
noncomputable section

def localRate : ℝ := 369249/100000
def pinch : ℝ := 1/10000000000000

def UpperOn (N : ℕ) (B : Finset ℕ) (r e : ℝ) : Prop :=
  ∀ a b : ℕ, (N:ℝ) * (slice B a b).card ≤ (r * ((b-a:ℕ):ℝ) + e * N) * scale N

theorem pinch_pos : 0 < pinch := by norm_num [pinch]

theorem budget_small {c : ℝ} (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, 2*budget c N ≤ pinch*N := by
  have h := eventually_pow_log (a := 1/2) (by norm_num) (show 0 < 2+18*c by positivity)
    pinch_pos 2
  filter_upwards [h,large_log,eventually_ge_atTop 1] with N h₁ hl hn
  rw [show (1:ℝ)-1/2=1/2 by ring,← sqrt_eq_rpow] at h₁
  have h₂ := one_le_mul_of_one_le_of_one_le
    (one_le_sqrt.mpr (by exact_mod_cast hn : 1 ≤ (N:ℝ))) (one_le_pow₀ hl (n := 2))
  unfold budget
  linarith only [h₁,h₂]

theorem central_ratio {N : ℕ} (ht : 0 < twins) (hn : 2 ≤ N) :
    0 ≤ deepRate*singular N/log N := by
  have hp := singular_pos ht N
  have hl : 0 < log N := log_pos (by exact_mod_cast hn)
  unfold deepRate
  positivity

theorem central_arith {N : ℕ} {L T : ℝ} (ht : 0 < twins) (hn : 2 ≤ N) (hL : 0 ≤ L)
    (h : T * ((1-slack)*log N) ≤ (L + pinch*N) * (deepRate*singular N/log N) +
      pinch * (scale N * log N)) :
    (N:ℝ) * T ≤ (localRate * L + allowance * N) * scale N := by
  have hp := singular_pos ht N
  have hl := log_pos (by exact_mod_cast hn : 1 < (N:ℝ))
  have h₁ : T * (1-slack) * (log N)^2 ≤
      (deepRate*L+(deepRate+1)*pinch*N) * singular N := by
    rw [scale_eq] at h
    field_simp at h
    linarith only [h]
  have h₂ : deepRate*L+(deepRate+1)*pinch*N ≤ (1-slack)*(localRate*L+allowance*N) := by
    norm_num [pinch,localRate,deepRate,slack,allowance]
    linarith only [hL,Nat.cast_nonneg (α := ℝ) N]
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_right h₂ hp.le)
  rw [scale_eq,← mul_div_assoc,le_div_iff₀ (by positivity : 0 < (log N)^2)]
  apply le_of_mul_le_mul_right _ (by norm_num [slack] : 0 < 1-slack)
  linarith only [mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg N)]

theorem central_bound (ht : 0 < twins) (hi : CenterInput) {c : ℝ} (hc : 0 < c)
    (hap : ProgressionInput c) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ B ⊆ center N, UpperOn N B localRate allowance := by
  have hl := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_ge_atTop (log 100000 / slack))
  filter_upwards [hi pinch pinch_pos,budget_small hc,hl,eventually_ge_atTop 2]
    with N hi' hb hlog hn
  have hl' : log 100000 ≤ log N * slack := (div_le_iff₀ slack_pos).mp hlog
  intro he B hB a b
  by_cases h : a ≤ b
  · have h₁ := pvolume_upper (U := N-b) (V := N-a) (by omega : 1 ≤ N)
      (apControl_of_estimate hc hap hn) (by omega) (by omega)
    have h₂ : ((N-a-(N-b):ℕ):ℝ) ≤ ((b-a:ℕ):ℝ) := Nat.cast_le.mpr (by omega)
    have h₃ := h₁.trans (add_le_add h₂ hb)
    apply central_arith ht hn (Nat.cast_nonneg _)
    apply le_trans _ ((hi' he (N-b) (N-a)).trans (add_le_add_left
      (mul_le_mul_of_nonneg_right h₃ (central_ratio ht hn)) _))
    apply le_trans _ (psift_lower (a := a) (b := b) hB (by omega))
    exact mul_le_mul_of_nonneg_left (by linarith only [hl']) (Nat.cast_nonneg _)
  · have hz : slice B a b = ∅ := eq_empty_iff_forall_notMem.mpr (by
      intro m hm
      have := (mem_filter.mp hm).2
      omega)
    rw [hz,card_empty,Nat.cast_zero,mul_zero]
    have hy : 0 ≤ scale N := by
      rw [scale_eq]
      exact div_nonneg (mul_nonneg (singular_pos ht _).le (Nat.cast_nonneg _)) (sq_nonneg _)
    unfold localRate allowance
    positivity

end
end ExceptionalSetResearch.RoughShift
