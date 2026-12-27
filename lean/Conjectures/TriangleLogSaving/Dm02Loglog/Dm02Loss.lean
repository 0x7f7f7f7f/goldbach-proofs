import Conjectures.TriangleLogSaving.Dm02Loglog.Dm02Composite

/-! 阶乘抵消逐素因子细分的损失。对立方跨度，任意略超过一次幂数量的矩即可。 -/

open Finset Filter Real
namespace DM02

theorem size_bound {D : ℕ} (hd : 2 ≤ D) :
    (D.size : ℝ) ≤ 4*log D := by
  have h1 : 0 < D.size := Nat.size_pos.mpr (by omega)
  have ht : 2^(D.size-1) ≤ D := Nat.lt_size.mp (by omega)
  have h2 : (2:ℝ)^(D.size-1) ≤ D := by exact_mod_cast ht
  have h3 := Real.log_le_log (by positivity) h2
  rw [log_pow,Nat.cast_sub h1,Nat.cast_one] at h3
  have h4 := log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ D by exact_mod_cast hd)
  have h5 : (1:ℝ) ≤ D.size := by exact_mod_cast h1
  nlinarith [Real.log_two_gt_d9, mul_nonneg (sub_nonneg.mpr h5)
    (show (0:ℝ) ≤ log 2 - 1/2 by linarith [Real.log_two_gt_d9])]

/-- 只扣掉小于 B 的素因子，剩余部分的乘积给出不同素因子数的限制。 -/
theorem omega_large_bound (B : ℕ) {d : ℕ} (hd : 0 < d) :
    B ^ (omegaCount d - B) ≤ d := by
  by_cases hB : B = 0
  · subst B
    exact (Nat.pow_le_pow_left (by decide : 0 ≤ 2) _).trans (omega_le hd)
  let T := d.primeFactors.filter (fun p => ¬p < B)
  have hsmall : (d.primeFactors.filter (fun p => p < B)).card ≤ B := by
    have hs : d.primeFactors.filter (fun p => p < B) ⊆ range B :=
      fun _ hp => mem_range.mpr (mem_filter.mp hp).2
    simpa using card_le_card hs
  have hcount : omegaCount d - B ≤ T.card := by
    have h := card_filter_add_card_filter_not (s := d.primeFactors) (fun p => p < B)
    unfold omegaCount T
    omega
  calc
    _ ≤ B^T.card := Nat.pow_le_pow_right (Nat.pos_of_ne_zero hB) hcount
    _ ≤ ∏ p ∈ T, p := pow_card_le_prod _ _ _ (fun p hp => le_of_not_gt (mem_filter.mp hp).2)
    _ ≤ ∏ p ∈ d.primeFactors, p := prod_le_prod_of_subset_of_one_le (filter_subset _ _)
        (fun p hp _ => Nat.pos_of_mem_primeFactors hp)
    _ ≤ d := Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d)

theorem constant_omega {C η : ℝ} (hc : 1 ≤ C) (he : 0 < η) :
    ∀ᶠ D : ℕ in atTop, ∀ d ∈ Icc 1 D, C^(omegaCount d) ≤ (D:ℝ)^η := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(η/2)) atTop atTop :=
    (tendsto_rpow_atTop (show 0 < η/2 by linarith)).comp tendsto_natCast_atTop_atTop
  obtain ⟨B,hB⟩ := (ht.eventually_ge_atTop C).exists
  filter_upwards [ht.eventually_ge_atTop (C^B)] with D hD
  intro d hd
  obtain ⟨hd1,hdD⟩ := mem_Icc.mp hd
  have hd0 : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hb0 : 0 ≤ C := by linarith
  have hlarge : (B:ℝ)^(omegaCount d-B) ≤ D :=
    by exact_mod_cast (omega_large_bound B hd1).trans hdD
  calc
    _ ≤ C^(B+(omegaCount d-B)) := pow_le_pow_right₀ hc (by omega)
    _ = C^B * C^(omegaCount d-B) := pow_add _ _ _
    _ ≤ (D:ℝ)^(η/2) * ((B:ℝ)^(η/2))^(omegaCount d-B) :=
      mul_le_mul hD (pow_le_pow_left₀ hb0 hB _) (by positivity) (by positivity)
    _ = (D:ℝ)^(η/2) * ((B:ℝ)^(omegaCount d-B))^(η/2) := by
      rw [← Real.rpow_mul_natCast (by positivity), mul_comm (η/2),
        Real.rpow_natCast_mul (by positivity)]
    _ ≤ (D:ℝ)^(η/2) * (D:ℝ)^(η/2) := by
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) hlarge (by linarith))
        (by positivity)
    _ = _ := by rw [← Real.rpow_add hd0]; ring_nf

/-- 所有 d 同时有效。即使 d 的不同素因子数接近极值，也不必另留例外。 -/
theorem loss_bound {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ D : ℕ in atTop, ∀ d ∈ Icc 1 D,
      (↑(3*(3*D.size)) : ℝ)^(omegaCount d) ≤
        (D:ℝ)^δ * (omegaCount d).factorial := by
  let C := 1+72/δ
  have hc : 1 ≤ C := by unfold C; simp only [le_add_iff_nonneg_right]; positivity
  filter_upwards [eventually_ge_atTop 2,constant_omega hc (show 0 < δ/2 by linarith)]
    with D hd hw
  intro d hmem
  let w := omegaCount d
  let x := log D * (δ/2)
  have hd0 : 0 < (D:ℝ) := by positivity
  have hlog : 0 ≤ log D := log_nonneg (by exact_mod_cast (show 1 ≤ D by omega))
  have hx : 0 ≤ x := mul_nonneg hlog (by positivity)
  have hc0 : 0 ≤ C := by linarith
  have hn : (↑(3*(3*D.size)) : ℝ) ≤ C*x := by
    push_cast
    have h : C*x = x+36*log D := by unfold C x; field_simp; ring
    rw [h]
    linarith [size_bound hd]
  have hf : 0 < (w.factorial:ℝ) := by positivity
  have hh : x^w ≤ (D:ℝ)^(δ/2) * w.factorial := by
    apply (div_le_iff₀ hf).mp
    rw [Real.rpow_def_of_pos hd0]
    exact Real.pow_div_factorial_le_exp x hx w
  calc
    _ ≤ (C*x)^w := pow_le_pow_left₀ (by positivity) hn w
    _ = C^w * x^w := mul_pow C x w
    _ ≤ (D:ℝ)^(δ/2) * ((D:ℝ)^(δ/2) * w.factorial) :=
      mul_le_mul (hw d hmem) hh (by positivity) (by positivity)
    _ = _ := by rw [← mul_assoc, ← Real.rpow_add hd0, add_halves]

theorem recover_all {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ D : ℕ in atTop, ∀ K : ℕ, (D:ℝ)^(1+δ) ≤ K →
      ∀ A B : Finset ℕ, A ⊆ Icc 0 (D^3) → B ⊆ Icc 0 (D^3) →
      (∀ i < K, mass A i = mass B i) → Same D A B := by
  filter_upwards [eventually_ge_atTop 2, loss_bound hδ] with D hd hb
  intro K hk A B ha hb' hm
  have ht : D^3+1 ≤ 2^(3*D.size) := by
    rw [mul_comm 3, pow_mul]
    exact Nat.pow_lt_pow_left (Nat.lt_size_self D) (by decide)
  have hu : D ≤ 2^(3*D.size) := le_trans (Nat.lt_size_self D).le
    (Nat.pow_le_pow_right (by decide) (by omega))
  apply recover_same ha hb' ht hm hu
  intro d hd'
  have hd0 : 0 < (D:ℝ) := by positivity
  have hd1 : (d:ℝ) ≤ D := by exact_mod_cast (mem_Icc.mp hd').2
  have he : (d:ℝ) * (↑(3*(3*D.size)) : ℝ)^(omegaCount d) ≤
      (K:ℝ) * (omegaCount d).factorial := by
    calc
      _ ≤ D * ((D:ℝ)^δ * (omegaCount d).factorial) :=
        mul_le_mul hd1 (hb d hd') (by positivity) (by positivity)
      _ = (D:ℝ)^(1+δ) * (omegaCount d).factorial := by
        rw [Real.rpow_add hd0,Real.rpow_one,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right hk (by positivity)
  exact_mod_cast he

end DM02
