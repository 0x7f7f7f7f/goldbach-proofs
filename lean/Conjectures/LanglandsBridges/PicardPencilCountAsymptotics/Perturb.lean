import Conjectures.LanglandsBridges.PicardPencilCountAsymptotics.Defs

namespace Pic
open Filter Topology

private theorem errBound {p : ℕ} {f a : ℕ → ℝ} (hf : tends f a p) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ m : ℕ, 1 ≤ m → ∀ n ≤ m, |f n - main a p n| ≤ e n * (m : ℝ)^p := by
  let e := fun n : ℕ => |f n - main a p n| / (max 1 (n : ℝ))^p
  refine ⟨e, ?_, ?_⟩
  · unfold tends at hf
    have h := hf.abs
    rw [abs_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hp : 0 < (n : ℝ)^p := pow_pos (by linarith) _
    dsimp [e, main]
    rw [max_eq_right hn', ← abs_of_pos hp, ← abs_div, sub_div,
      abs_of_pos hp, mul_div_cancel_right₀ _ hp.ne']
  · intro m hm n hn
    have h : max 1 (n : ℝ) ≤ m := max_le (by exact_mod_cast hm) (by exact_mod_cast hn)
    calc
      _ = e n * (max 1 (n : ℝ))^p := (div_mul_cancel₀ _ (by positivity)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h _)
        (by unfold e; positivity)

private theorem avgBound {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) (C : ℝ) :
    Tendsto (fun m : ℕ => (∑ i ∈ Finset.range (m+1), e i) * C / (m : ℝ)) atTop (𝓝 0) := by
  have h := (he.cesaro.add (he.div_atTop tendsto_natCast_atTop_atTop)).mul_const C
  rw [zero_add, zero_mul] at h
  apply h.congr
  intro m
  rw [Finset.sum_range_succ]
  ring

private theorem multComm (f h : ℕ → ℝ) (m : ℕ) : multW f h m = multW h f m := by
  unfold multW
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hi' := Finset.mem_range.mp hi
  simp only [Nat.add_sub_cancel, Nat.sub_sub_self (show i ≤ m by omega), mul_comm]

private theorem mainBound {a : ℕ → ℝ} {C : ℝ} (ha : ∀ n, |a n| ≤ C)
    (p : ℕ) (m : ℕ) (n : ℕ) (hn : n ≤ m) : |main a p n| ≤ C * (m : ℝ)^p := by
  rw [main, abs_mul, abs_of_nonneg (show 0 ≤ (n : ℝ)^p by positivity)]
  exact mul_le_mul (ha n) (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hn) _)
    (by positivity) ((abs_nonneg _).trans (ha n))

private theorem changeLeft {p q : ℕ} {f a h : ℕ → ℝ} (hf : tends f a p)
    (C : ℝ) (hh : ∀ m : ℕ, 1 ≤ m → ∀ n ≤ m, |h n| ≤ C * (m : ℝ)^q) :
    Tendsto (fun m : ℕ => (multW f h m - multW (main a p) h m) /
        (m : ℝ)^(p+q+1)) atTop (𝓝 0) := by
  obtain ⟨e, he, hB⟩ := errBound hf
  refine squeeze_zero_norm' ?_ (avgBound he C)
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m from hm)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hm' _), div_le_iff₀ (by positivity)]
  unfold multW
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (m+1), e i * (C * (m : ℝ)^(p+q)) := by
      refine Finset.sum_le_sum ?_
      intro i hi
      have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [← sub_mul, abs_mul]
      have hb := hB m hm i hi'
      refine (mul_le_mul hb (hh m hm _ (Nat.sub_le m i)) (abs_nonneg _)
        ((abs_nonneg _).trans hb)).trans_eq ?_
      rw [pow_add]
      ring
    _ = _ := by
      rw [← Finset.sum_mul, pow_succ]
      field_simp
theorem perturb {p q : ℕ} {f a h b : ℕ → ℝ} (hf : tends f a p) (hh : tends h b q)
    (ha : ∃ C : ℝ, ∀ n, |a n| ≤ C) (hb : ∃ C : ℝ, ∀ n, |b n| ≤ C) :
    Tendsto (fun m : ℕ => (multW f h m - multW (main a p) (main b q) m) /
        (m:ℝ)^(p+q+1)) atTop (𝓝 0) := by
  obtain ⟨A,hA⟩ := ha
  obtain ⟨B,hB⟩ := hb
  obtain ⟨e,he,hE⟩ := errBound hh
  obtain ⟨D,hD⟩ := he.bddAbove_range
  have left := changeLeft (q := q) (h := h) hf (D+B) (by
    intro m hm n hn
    have hd : e n ≤ D := hD (Set.mem_range_self n)
    rw [add_mul]
    have ht : |h n| ≤ |h n - main b q n| + |main b q n| := by
      simpa using abs_add_le (h n - main b q n) (main b q n)
    refine ht.trans ?_
    exact add_le_add ((hE m hm n hn).trans (mul_le_mul_of_nonneg_right hd (by positivity)))
      (mainBound hB q m n hn))
  have right := changeLeft (q := p) (h := main a p) hh A
    (fun m _ n hn => mainBound hA p m n hn)
  have both := left.add right
  rw [zero_add] at both
  apply both.congr
  intro m
  rw [multComm h (main a p), multComm (main b q) (main a p), Nat.add_comm q p]
  ring

end Pic
