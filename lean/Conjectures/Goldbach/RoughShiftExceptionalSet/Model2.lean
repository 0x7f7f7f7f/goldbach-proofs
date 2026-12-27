import Mathlib
import Conjectures.Goldbach.RoughShiftExceptionalSet.Model1

/-
以下辅助引理节选并改编自研究台官方证明仓库。
来源 https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/f2c997a61645ec38b09bbebaa1357c0f20103dbd/lean
原模块 Conjectures.Cuts.Taskd7633dd858178f9bdbc49612。许可证 Apache-2.0，见仓库根目录 LICENSE。
仅保留例外集证明所需声明。复用已验证的等差数列误差，分离命名空间，调整辅助引理的可见性和名称。
-/

namespace RoughShiftExceptionalLibrary

/-
Five-power theorem and proof due to Andrew D. Droll and contributors. Copyright 2026 the authors of goldbach-frontier.
Source https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/tree/c4d6a49c122f7540282d9234887f505c7c3e7476
Apache License, Version 2.0. See https://www.apache.org/licenses/LICENSE-2.0
Upstream notices https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/c4d6a49c122f7540282d9234887f505c7c3e7476/NOTICE
Adaptations here cover version 4.36.0, real progression endpoints, the character estimate from short intervals, and the six-to-five implication.
The short-interval result is due to the FrontierSqrtModulusArcBand contributors in CGandGameEngineLearner/goldbach-proofs.
Dirichlet GRH is provided by Levent Alpöge and Claude, with the formalization from grh-lean.
-/

section

namespace Goldbach.ModelCount

open Finset

set_option maxHeartbeats 4000000 in
lemma card_modEq_Ioc_sub_abs_le (A B L v : ℕ) (hL : 0 < L) (hAB : A ≤ B) :
    |((#{x ∈ Ioc A B | x ≡ v [MOD L]} : ℕ) : ℝ) - ((B : ℝ) - A) / L| ≤ 1 := by
  have h := Nat.Ioc_filter_modEq_card A B hL v
  have hLq : (0 : ℚ) < L := by exact_mod_cast hL
  have hABq : (A : ℚ) ≤ B := by exact_mod_cast hAB
  have h1 := Int.floor_le (((B : ℚ) - v) / L)
  have h2 := Int.lt_floor_add_one (((B : ℚ) - v) / L)
  have h3 := Int.floor_le (((A : ℚ) - v) / L)
  have h4 := Int.lt_floor_add_one (((A : ℚ) - v) / L)
  obtain ⟨fx, hfx⟩ : ∃ fx : ℤ, fx = ⌊((B : ℚ) - v) / L⌋ := ⟨_, rfl⟩
  obtain ⟨fy, hfy⟩ : ∃ fy : ℤ, fy = ⌊((A : ℚ) - v) / L⌋ := ⟨_, rfl⟩
  rw [← hfx, ← hfy] at h
  rw [← hfx] at h1 h2
  rw [← hfy] at h3 h4
  have hxy : ((B : ℚ) - v) / L - ((A : ℚ) - v) / L = ((B : ℚ) - A) / L := by ring
  have hnn : (0 : ℚ) ≤ ((B : ℚ) - A) / L := div_nonneg (sub_nonneg.mpr hABq) hLq.le
  have hcq : ((#{x ∈ Ioc A B | x ≡ v [MOD L]} : ℕ) : ℚ) = max ((fx : ℚ) - (fy : ℚ)) 0 := by
    exact_mod_cast h
  have hub : ((#{x ∈ Ioc A B | x ≡ v [MOD L]} : ℕ) : ℚ) ≤ ((B : ℚ) - A) / L + 1 := by
    rw [hcq]; exact max_le (by linarith) (by linarith)
  have hlb : ((B : ℚ) - A) / L - 1 ≤ ((#{x ∈ Ioc A B | x ≡ v [MOD L]} : ℕ) : ℚ) := by
    rw [hcq]; exact le_trans (by linarith) (le_max_left _ _)
  have hub' : (((#{x ∈ Ioc A B | x ≡ v [MOD L]} : ℕ) : ℚ) : ℝ) ≤
      ((((B : ℚ) - A) / L + 1 : ℚ) : ℝ) := by exact_mod_cast hub
  have hlb' : ((((B : ℚ) - A) / L - 1 : ℚ) : ℝ) ≤
      (((#{x ∈ Ioc A B | x ≡ v [MOD L]} : ℕ) : ℚ) : ℝ) := by exact_mod_cast hlb
  push_cast at hub' hlb'
  rw [abs_le]
  constructor <;> linarith

set_option maxHeartbeats 4000000 in
noncomputable def gterm (d1 d2 a : ℕ) : ℝ :=
  (if Nat.gcd d1 d2 ∣ a then (Nat.gcd d1 d2 : ℝ) else 0) / ((d1 : ℝ) * d2)

set_option maxHeartbeats 4000000 in
lemma card_pair_bound (A B d1 d2 a : ℕ) (h1 : 0 < d1) (h2 : 0 < d2) (hAB : A ≤ B) :
    |((#{x ∈ Ioc A B | x ≡ 0 [MOD d1] ∧ x ≡ a [MOD d2]} : ℕ) : ℝ)
      - ((B : ℝ) - A) * gterm d1 d2 a| ≤ 1 := by
  unfold gterm
  by_cases hg : Nat.gcd d1 d2 ∣ a
  · have h0a : 0 ≡ a [MOD Nat.gcd d1 d2] := (Nat.modEq_zero_iff_dvd.mpr hg).symm
    obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder' h0a
    have hset : {x ∈ Ioc A B | x ≡ 0 [MOD d1] ∧ x ≡ a [MOD d2]}
        = {x ∈ Ioc A B | x ≡ k [MOD Nat.lcm d1 d2]} := by
      refine Finset.filter_congr fun x _ => ?_
      constructor
      · rintro ⟨hx1, hx2⟩
        exact Nat.mod_lcm (hx1.trans hk1.symm) (hx2.trans hk2.symm)
      · intro hx
        exact ⟨(hx.of_dvd (Nat.dvd_lcm_left d1 d2)).trans hk1,
          (hx.of_dvd (Nat.dvd_lcm_right d1 d2)).trans hk2⟩
    rw [hset, if_pos hg]
    have hL : 0 < Nat.lcm d1 d2 := Nat.lcm_pos h1 h2
    have hmain := card_modEq_Ioc_sub_abs_le A B (Nat.lcm d1 d2) k hL hAB
    have hgl : ((Nat.gcd d1 d2 : ℕ) : ℝ) * ((Nat.lcm d1 d2 : ℕ) : ℝ) = (d1 : ℝ) * d2 := by
      exact_mod_cast Nat.gcd_mul_lcm d1 d2
    have hLne : ((Nat.lcm d1 d2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
    have hgne : ((Nat.gcd d1 d2 : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.gcd_pos_of_pos_left d2 h1).ne'
    have heq : ((B : ℝ) - A) * (((Nat.gcd d1 d2 : ℕ) : ℝ) / ((d1 : ℝ) * d2))
        = ((B : ℝ) - A) / ((Nat.lcm d1 d2 : ℕ) : ℝ) := by
      rw [← hgl, div_mul_eq_div_div, div_self hgne, mul_one_div]
    rw [heq]
    exact hmain
  · have hset : {x ∈ Ioc A B | x ≡ 0 [MOD d1] ∧ x ≡ a [MOD d2]} = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun x _ hx => hg ?_
      have e1 : x ≡ 0 [MOD Nat.gcd d1 d2] := hx.1.of_dvd (Nat.gcd_dvd_left d1 d2)
      have e2 : x ≡ a [MOD Nat.gcd d1 d2] := hx.2.of_dvd (Nat.gcd_dvd_right d1 d2)
      exact Nat.modEq_zero_iff_dvd.mp (e2.symm.trans e1)
    rw [hset, if_neg hg]
    simp

set_option maxHeartbeats 4000000 in
lemma pair_expand (F D : Finset ℕ) (u v : ℕ → ℕ) (w : ℕ → ℝ) :
    ∑ m ∈ F, (∑ d ∈ D.filter (fun d => d ∣ u m), w d) * (∑ d ∈ D.filter (fun d => d ∣ v m), w d)
      = ∑ d1 ∈ D, ∑ d2 ∈ D,
          w d1 * w d2 * ((#(F.filter (fun m => d1 ∣ u m ∧ d2 ∣ v m)) : ℕ) : ℝ) := by
  have h1 : ∀ m ∈ F,
      (∑ d ∈ D.filter (fun d => d ∣ u m), w d) * (∑ d ∈ D.filter (fun d => d ∣ v m), w d)
        = ∑ d1 ∈ D, ∑ d2 ∈ D, (if d1 ∣ u m ∧ d2 ∣ v m then w d1 * w d2 else 0) := by
    intro m _
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun d1 _ => Finset.sum_congr rfl fun d2 _ => ?_
    by_cases hd1 : d1 ∣ u m
    · by_cases hd2 : d2 ∣ v m
      · rw [if_pos hd1, if_pos hd2, if_pos ⟨hd1, hd2⟩]
      · rw [if_neg hd2, if_neg (fun hc : d1 ∣ u m ∧ d2 ∣ v m => hd2 hc.2), mul_zero]
    · rw [if_neg hd1, if_neg (fun hc : d1 ∣ u m ∧ d2 ∣ v m => hd1 hc.1), zero_mul]
  calc ∑ m ∈ F, (∑ d ∈ D.filter (fun d => d ∣ u m), w d) *
          (∑ d ∈ D.filter (fun d => d ∣ v m), w d)
      = ∑ m ∈ F, ∑ d1 ∈ D, ∑ d2 ∈ D, (if d1 ∣ u m ∧ d2 ∣ v m then w d1 * w d2 else 0) :=
        Finset.sum_congr rfl h1
    _ = ∑ d1 ∈ D, ∑ m ∈ F, ∑ d2 ∈ D, (if d1 ∣ u m ∧ d2 ∣ v m then w d1 * w d2 else 0) :=
        Finset.sum_comm
    _ = ∑ d1 ∈ D, ∑ d2 ∈ D, ∑ m ∈ F, (if d1 ∣ u m ∧ d2 ∣ v m then w d1 * w d2 else 0) :=
        Finset.sum_congr rfl fun d1 _ => Finset.sum_comm
    _ = ∑ d1 ∈ D, ∑ d2 ∈ D,
          w d1 * w d2 * ((#(F.filter (fun m => d1 ∣ u m ∧ d2 ∣ v m)) : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl fun d1 _ => Finset.sum_congr rfl fun d2 _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

set_option maxHeartbeats 4000000 in
lemma quad_error (D : Finset ℕ) (w : ℕ → ℝ) (c M : ℕ → ℕ → ℝ) (T K : ℝ)
    (hK : ∀ d1 ∈ D, ∀ d2 ∈ D, |c d1 d2 - T * M d1 d2| ≤ K) :
    |∑ d1 ∈ D, ∑ d2 ∈ D, w d1 * w d2 * c d1 d2
        - T * ∑ d1 ∈ D, ∑ d2 ∈ D, w d1 * w d2 * M d1 d2|
      ≤ K * (∑ d ∈ D, |w d|) ^ 2 := by
  have h1 : ∑ d1 ∈ D, ∑ d2 ∈ D, w d1 * w d2 * c d1 d2
        - T * ∑ d1 ∈ D, ∑ d2 ∈ D, w d1 * w d2 * M d1 d2
      = ∑ d1 ∈ D, ∑ d2 ∈ D, w d1 * w d2 * (c d1 d2 - T * M d1 d2) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d1 _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d2 _ => ?_
    ring
  rw [h1]
  calc |∑ d1 ∈ D, ∑ d2 ∈ D, w d1 * w d2 * (c d1 d2 - T * M d1 d2)|
      ≤ ∑ d1 ∈ D, |∑ d2 ∈ D, w d1 * w d2 * (c d1 d2 - T * M d1 d2)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d1 ∈ D, ∑ d2 ∈ D, |w d1 * w d2 * (c d1 d2 - T * M d1 d2)| :=
        Finset.sum_le_sum fun d1 _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d1 ∈ D, ∑ d2 ∈ D, K * (|w d1| * |w d2|) := by
        refine Finset.sum_le_sum fun d1 hd1 => Finset.sum_le_sum fun d2 hd2 => ?_
        rw [abs_mul, abs_mul, mul_comm K]
        exact mul_le_mul_of_nonneg_left (hK d1 hd1 d2 hd2)
          (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = K * (∑ d ∈ D, |w d|) ^ 2 := by
        rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d1 _ => ?_
        rw [Finset.mul_sum]

set_option maxHeartbeats 4000000 in
lemma sum_abs_weight_le (Q0 : ℕ) (Wm : ℝ) (hW : ∀ d, |modelWeight Q0 d| ≤ Wm) :
    ∑ d ∈ Icc 1 Q0, |modelWeight Q0 d| ≤ (Q0 : ℝ) * Wm := by
  calc ∑ d ∈ Icc 1 Q0, |modelWeight Q0 d| ≤ ∑ _d ∈ Icc 1 Q0, Wm :=
        Finset.sum_le_sum fun d _ => hW d
    _ = (Q0 : ℝ) * Wm := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]

set_option maxHeartbeats 4000000 in
lemma sq_sum_abs_weight_le (Q0 : ℕ) (Wm : ℝ) (hW : ∀ d, |modelWeight Q0 d| ≤ Wm) :
    (∑ d ∈ Icc 1 Q0, |modelWeight Q0 d|) ^ 2 ≤ ((Q0 : ℝ) * Wm) ^ 2 :=
  pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (sum_abs_weight_le Q0 Wm hW) 2

set_option maxHeartbeats 4000000 in
noncomputable def sing (Q0 a : ℕ) : ℝ :=
  ∑ d1 ∈ Icc 1 Q0, ∑ d2 ∈ Icc 1 Q0, modelWeight Q0 d1 * modelWeight Q0 d2 * gterm d1 d2 a

set_option maxHeartbeats 4000000 in
lemma addCount_model_re (Q0 N n : ℕ) :
    (addCount (model Q0) (model Q0) N n).re =
      ∑ m ∈ (Icc 1 N).filter (fun m => m < n ∧ n - m ≤ N), modelR Q0 m * modelR Q0 (n - m) := by
  unfold addCount model
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Complex.ofReal_mul, Complex.ofReal_re]

end Goldbach.ModelCount

end

section

namespace Goldbach.ModelCount

open Finset

set_option maxHeartbeats 4000000 in
lemma sum_moebius_divisors (t : ℕ) :
    ∑ e ∈ t.divisors, ArithmeticFunction.moebius e = if t = 1 then 1 else 0 := by
  rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
    ArithmeticFunction.one_apply]

set_option maxHeartbeats 4000000 in
lemma sum_moebius_divisors_real (t : ℕ) :
    ∑ e ∈ t.divisors, ((ArithmeticFunction.moebius e : ℤ) : ℝ) = if t = 1 then 1 else 0 := by
  have h := congrArg (Int.cast : ℤ → ℝ) (sum_moebius_divisors t)
  rw [Int.cast_sum] at h
  rw [h]
  split_ifs <;> simp

set_option maxHeartbeats 4000000 in
lemma inner_moebius_sum (Q0 q q' : ℕ) (hq : 0 < q) (hq' : q' ∈ Icc 1 Q0) :
    ∑ d ∈ (Icc 1 Q0).filter (fun d => q ∣ d ∧ d ∣ q'),
        ((ArithmeticFunction.moebius (q' / d) : ℤ) : ℝ)
      = if q' = q then 1 else 0 := by
  rw [Finset.mem_Icc] at hq'
  by_cases hqq : q ∣ q'
  · obtain ⟨t, rfl⟩ := hqq
    have ht : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simp at hq')
    have hset : (Icc 1 Q0).filter (fun d => q ∣ d ∧ d ∣ q * t)
        = t.divisors.image (fun e => q * e) := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Nat.mem_divisors]
      constructor
      · rintro ⟨_, ⟨e, rfl⟩, hd⟩
        exact ⟨e, ⟨(Nat.mul_dvd_mul_iff_left hq).mp hd, ht.ne'⟩, rfl⟩
      · rintro ⟨e, ⟨he, _⟩, rfl⟩
        have he0 : 0 < e := Nat.pos_of_dvd_of_pos he ht
        have hle : q * e ≤ q * t := Nat.mul_le_mul_left q (Nat.le_of_dvd ht he)
        exact ⟨⟨Nat.mul_pos hq he0, hle.trans hq'.2⟩, dvd_mul_right q e,
          Nat.mul_dvd_mul_left q he⟩
    rw [hset, Finset.sum_image (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_left hq hxy)]
    have h3 : ∀ e ∈ t.divisors, ((ArithmeticFunction.moebius (q * t / (q * e)) : ℤ) : ℝ)
        = ((ArithmeticFunction.moebius (t / e) : ℤ) : ℝ) := by
      intro e _
      rw [Nat.mul_div_mul_left _ _ hq]
    rw [Finset.sum_congr rfl h3,
      Nat.sum_div_divisors t (fun e => ((ArithmeticFunction.moebius e : ℤ) : ℝ)),
      sum_moebius_divisors_real t]
    by_cases ht1 : t = 1
    · rw [if_pos ht1, if_pos (by rw [ht1, Nat.mul_one])]
    · have hne : q * t ≠ q := fun h =>
        ht1 (Nat.eq_of_mul_eq_mul_left hq (h.trans (Nat.mul_one q).symm))
      rw [if_neg ht1, if_neg hne]
  · have hset : (Icc 1 Q0).filter (fun d => q ∣ d ∧ d ∣ q') = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun d _ hd => hqq (hd.1.trans hd.2)
    have hne : q' ≠ q := fun h => hqq (h ▸ dvd_refl q)
    rw [hset, Finset.sum_empty, if_neg hne]

set_option maxHeartbeats 4000000 in
lemma weight_div (Q0 d : ℕ) (hd : 0 < d) :
    modelWeight Q0 d / (d : ℝ) = ∑ q' ∈ (Icc 1 Q0).filter (fun q' => d ∣ q'),
      ((ArithmeticFunction.moebius q' : ℤ) : ℝ) *
        ((ArithmeticFunction.moebius (q' / d) : ℤ) : ℝ) / (Nat.totient q' : ℝ) := by
  unfold modelWeight
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hd.ne')

set_option maxHeartbeats 4000000 in
theorem weight_key (Q0 q : ℕ) (hq : q ∈ Icc 1 Q0) :
    ∑ d ∈ (Icc 1 Q0).filter (fun d => q ∣ d), modelWeight Q0 d / (d : ℝ)
      = ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) := by
  have hq0 : 0 < q := (Finset.mem_Icc.mp hq).1
  have h1 : ∀ d ∈ Icc 1 Q0, (if q ∣ d then modelWeight Q0 d / (d : ℝ) else 0)
      = ∑ q' ∈ Icc 1 Q0, if q ∣ d ∧ d ∣ q' then
          ((ArithmeticFunction.moebius q' : ℤ) : ℝ) / (Nat.totient q' : ℝ) *
            ((ArithmeticFunction.moebius (q' / d) : ℤ) : ℝ) else 0 := by
    intro d hd
    by_cases hqd : q ∣ d
    · rw [if_pos hqd, weight_div Q0 d (Finset.mem_Icc.mp hd).1, Finset.sum_filter]
      refine Finset.sum_congr rfl fun q' _ => ?_
      by_cases hdq : d ∣ q'
      · rw [if_pos hdq, if_pos ⟨hqd, hdq⟩]
        ring
      · rw [if_neg hdq, if_neg (fun h : q ∣ d ∧ d ∣ q' => hdq h.2)]
    · rw [if_neg hqd]
      exact (Finset.sum_eq_zero fun q' _ => if_neg (fun h : q ∣ d ∧ d ∣ q' => hqd h.1)).symm
  have h2 : ∀ q' ∈ Icc 1 Q0, (∑ d ∈ Icc 1 Q0, if q ∣ d ∧ d ∣ q' then
          ((ArithmeticFunction.moebius q' : ℤ) : ℝ) / (Nat.totient q' : ℝ) *
            ((ArithmeticFunction.moebius (q' / d) : ℤ) : ℝ) else 0)
      = if q' = q then ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ)
          else 0 := by
    intro q' hq'
    rw [← Finset.sum_filter, ← Finset.mul_sum, inner_moebius_sum Q0 q q' hq0 hq']
    by_cases h : q' = q
    · rw [if_pos h, if_pos h, mul_one, h]
    · rw [if_neg h, if_neg h, mul_zero]
  rw [Finset.sum_filter, Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_congr rfl h2,
    Finset.sum_ite_eq', if_pos hq]

set_option maxHeartbeats 4000000 in
noncomputable def ram (q a : ℕ) : ℝ :=
  ∑ x ∈ q.divisorsAntidiagonal,
    ((ArithmeticFunction.moebius x.1 : ℤ) : ℝ) * (if x.2 ∣ a then (x.2 : ℝ) else 0)

set_option maxHeartbeats 4000000 in
lemma sum_ram_divisors (a g : ℕ) (hg : 0 < g) :
    ∑ q ∈ g.divisors, ram q a = if g ∣ a then (g : ℝ) else 0 := by
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℝ)
    (f := fun q => ram q a) (g := fun g => if g ∣ a then (g : ℝ) else 0)).mpr
    (fun n _ => rfl)
  exact h g hg

set_option maxHeartbeats 4000000 in
lemma totient_moebius (n : ℕ) (hn : 0 < n) :
    ∑ x ∈ n.divisorsAntidiagonal, ((ArithmeticFunction.moebius x.1 : ℤ) : ℝ) * (x.2 : ℝ)
      = (Nat.totient n : ℝ) := by
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℝ)
    (f := fun q => (Nat.totient q : ℝ)) (g := fun n => (n : ℝ))).mp
    (fun n _ => by exact_mod_cast Nat.sum_totient n)
  exact h n hn

set_option maxHeartbeats 4000000 in
lemma ram_zero (q : ℕ) (hq : 0 < q) : ram q 0 = (Nat.totient q : ℝ) := by
  unfold ram
  rw [← totient_moebius q hq]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [if_pos (dvd_zero _)]

set_option maxHeartbeats 4000000 in
theorem sing_eq (Q0 a : ℕ) :
    sing Q0 a = ∑ q ∈ Icc 1 Q0,
      (((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ)) ^ 2 * ram q a := by
  unfold sing
  have h1 : ∀ d1 ∈ Icc 1 Q0, ∀ d2 ∈ Icc 1 Q0,
      modelWeight Q0 d1 * modelWeight Q0 d2 * gterm d1 d2 a
        = ∑ q ∈ Icc 1 Q0, (if q ∣ d1 then modelWeight Q0 d1 / (d1 : ℝ) else 0) *
            (if q ∣ d2 then modelWeight Q0 d2 / (d2 : ℝ) else 0) * ram q a := by
    intro d1 hd1 d2 hd2
    have hd1' := Finset.mem_Icc.mp hd1
    have hd2' := Finset.mem_Icc.mp hd2
    have hg : 0 < Nat.gcd d1 d2 := Nat.gcd_pos_of_pos_left d2 hd1'.1
    have hdiv : (Nat.gcd d1 d2).divisors = (Icc 1 Q0).filter (fun q => q ∣ d1 ∧ q ∣ d2) := by
      ext q
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨hq1, hq2⟩, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hq1 hd1'.1, (Nat.le_of_dvd hd1'.1 hq1).trans hd1'.2⟩,
          hq1, hq2⟩
      · rintro ⟨_, hq1, hq2⟩
        exact ⟨⟨hq1, hq2⟩, hg.ne'⟩
    unfold gterm
    rw [← sum_ram_divisors a _ hg, hdiv, Finset.sum_filter, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq1 : q ∣ d1
    · by_cases hq2 : q ∣ d2
      · rw [if_pos ⟨hq1, hq2⟩, if_pos hq1, if_pos hq2]
        ring
      · rw [if_neg (fun h : q ∣ d1 ∧ q ∣ d2 => hq2 h.2), if_neg hq2]
        ring
    · rw [if_neg (fun h : q ∣ d1 ∧ q ∣ d2 => hq1 h.1), if_neg hq1]
      ring
  calc ∑ d1 ∈ Icc 1 Q0, ∑ d2 ∈ Icc 1 Q0, modelWeight Q0 d1 * modelWeight Q0 d2 * gterm d1 d2 a
      = ∑ d1 ∈ Icc 1 Q0, ∑ d2 ∈ Icc 1 Q0, ∑ q ∈ Icc 1 Q0,
          (if q ∣ d1 then modelWeight Q0 d1 / (d1 : ℝ) else 0) *
            (if q ∣ d2 then modelWeight Q0 d2 / (d2 : ℝ) else 0) * ram q a :=
        Finset.sum_congr rfl fun d1 hd1 => Finset.sum_congr rfl fun d2 hd2 => h1 d1 hd1 d2 hd2
    _ = ∑ d1 ∈ Icc 1 Q0, ∑ q ∈ Icc 1 Q0, ∑ d2 ∈ Icc 1 Q0,
          (if q ∣ d1 then modelWeight Q0 d1 / (d1 : ℝ) else 0) *
            (if q ∣ d2 then modelWeight Q0 d2 / (d2 : ℝ) else 0) * ram q a :=
        Finset.sum_congr rfl fun d1 _ => Finset.sum_comm
    _ = ∑ q ∈ Icc 1 Q0, ∑ d1 ∈ Icc 1 Q0, ∑ d2 ∈ Icc 1 Q0,
          (if q ∣ d1 then modelWeight Q0 d1 / (d1 : ℝ) else 0) *
            (if q ∣ d2 then modelWeight Q0 d2 / (d2 : ℝ) else 0) * ram q a :=
        Finset.sum_comm
    _ = ∑ q ∈ Icc 1 Q0,
          (((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ)) ^ 2 * ram q a := by
        refine Finset.sum_congr rfl fun q hq => ?_
        rw [← weight_key Q0 q hq, Finset.sum_filter, pow_two, Finset.sum_mul_sum,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun d1 _ => ?_
        rw [Finset.sum_mul]

set_option maxHeartbeats 4000000 in
theorem sing_zero (Q0 : ℕ) : sing Q0 0 = selbergG Q0 := by
  rw [sing_eq]
  unfold selbergG
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq0 : 0 < q := (Finset.mem_Icc.mp hq).1
  have hφ : (Nat.totient q : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr hq0).ne'
  rw [ram_zero q hq0, div_pow, pow_two (Nat.totient q : ℝ), div_mul_eq_mul_div,
    mul_div_mul_right _ _ hφ]

end Goldbach.ModelCount

end

section

namespace Goldbach.ModelCount

open Finset

set_option maxHeartbeats 4000000 in
lemma sum_prod_primeFactors_le (S P : Finset ℕ) (f : ℕ → ℝ)
    (hS : ∀ r ∈ S, Squarefree r) (hSP : ∀ r ∈ S, r.primeFactors ⊆ P) (hf : ∀ p ∈ P, 0 ≤ f p) :
    ∑ r ∈ S, ∏ p ∈ r.primeFactors, f p ≤ ∏ p ∈ P, (1 + f p) := by
  have hinj : Set.InjOn (fun r : ℕ => r.primeFactors) (S : Set ℕ) := by
    intro r hr r' hr' h
    have h' : r.primeFactors = r'.primeFactors := h
    calc r = ∏ p ∈ r.primeFactors, p :=
          (Nat.prod_primeFactors_of_squarefree (hS r (Finset.mem_coe.mp hr))).symm
      _ = ∏ p ∈ r'.primeFactors, p := by rw [h']
      _ = r' := Nat.prod_primeFactors_of_squarefree (hS r' (Finset.mem_coe.mp hr'))
  calc ∑ r ∈ S, ∏ p ∈ r.primeFactors, f p
      = ∑ A ∈ S.image (fun r : ℕ => r.primeFactors), ∏ p ∈ A, f p :=
        (Finset.sum_image (f := fun A : Finset ℕ => ∏ p ∈ A, f p) hinj).symm
    _ ≤ ∑ A ∈ P.powerset, ∏ p ∈ A, f p := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro A hA
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hA
          exact Finset.mem_powerset.mpr (hSP r hr)
        · intro A hA _
          exact Finset.prod_nonneg fun p hp => hf p (Finset.mem_powerset.mp hA hp)
    _ = ∏ p ∈ P, (1 + f p) := (Finset.prod_one_add P).symm

set_option maxHeartbeats 4000000 in
lemma totient_eq_prod_of_squarefree (r : ℕ) (hr : Squarefree r) :
    Nat.totient r = ∏ p ∈ r.primeFactors, (p - 1) := by
  have h := Nat.totient_eq_div_primeFactors_mul r
  rw [Nat.prod_primeFactors_of_squarefree hr, Nat.div_self (Nat.pos_of_ne_zero hr.ne_zero),
    one_mul] at h
  exact h

set_option maxHeartbeats 4000000 in
lemma step_ineq_all (x : ℝ) (hx : 0 ≤ x) :
    3 * ((x + 1) / (x + 2)) * (1 + ((x + 3) * (x + 2))⁻¹)
      ≤ 3 * ((x + 1 + 1) / (x + 1 + 2)) := by
  have h1 : (x + 2) ≠ 0 := by positivity
  have h2 : (x + 3) ≠ 0 := by positivity
  have h3 : (x + 1 + 2) ≠ 0 := by positivity
  have e : 3 * ((x + 1 + 1) / (x + 1 + 2))
      - 3 * ((x + 1) / (x + 2)) * (1 + ((x + 3) * (x + 2))⁻¹)
      = 3 / ((x + 2) ^ 2 * (x + 3)) := by
    field_simp
    ring
  have hnn : 0 ≤ 3 / ((x + 2) ^ 2 * (x + 3)) := by positivity
  linarith

set_option maxHeartbeats 4000000 in
lemma prod_one_add_inv_mul_pred_le (M : ℕ) :
    ∏ m ∈ Icc 2 M, (1 + ((m : ℝ) * ((m - 1 : ℕ) : ℝ))⁻¹) ≤ 3 := by
  have key : ∀ n : ℕ, ∏ m ∈ Icc 2 (n + 1 + 1), (1 + ((m : ℝ) * ((m - 1 : ℕ) : ℝ))⁻¹)
      ≤ 3 * (((n : ℝ) + 1) / ((n : ℝ) + 2)) := by
    intro n
    induction n with
    | zero => norm_num [Finset.Icc_self]
    | succ n ih =>
      rw [Finset.prod_Icc_succ_top (by omega : 2 ≤ n + 1 + 1 + 1)]
      have hc : ((n + 1 + 1 + 1 : ℕ) : ℝ) = (n : ℝ) + 3 := by push_cast; ring
      have hc1 : ((n + 1 + 1 + 1 - 1 : ℕ) : ℝ) = (n : ℝ) + 2 := by
        rw [Nat.add_sub_cancel]; push_cast; ring
      have hc2 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [hc, hc1, hc2]
      have hpos : (0 : ℝ) ≤ 1 + (((n : ℝ) + 3) * ((n : ℝ) + 2))⁻¹ := by positivity
      exact (mul_le_mul_of_nonneg_right ih hpos).trans (step_ineq_all n (Nat.cast_nonneg n))
  rcases Nat.lt_or_ge M 2 with hM | hM
  · rw [Finset.Icc_eq_empty (by omega : ¬ 2 ≤ M), Finset.prod_empty]
    norm_num
  · obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 + 1 := ⟨M - 2, by omega⟩
    refine (key n).trans ?_
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : ((n : ℝ) + 1) / ((n : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith

set_option maxHeartbeats 4000000 in
theorem sum_inv_mul_totient_sqfree_le (Q : ℕ) :
    ∑ d ∈ (Icc 1 Q).filter (fun d => Squarefree d),
      ((d : ℝ) * (Nat.totient d : ℝ))⁻¹ ≤ 3 := by
  have hterm : ∀ d ∈ (Icc 1 Q).filter (fun d => Squarefree d),
      ((d : ℝ) * (Nat.totient d : ℝ))⁻¹
        = ∏ p ∈ d.primeFactors, ((p : ℝ) * ((p - 1 : ℕ) : ℝ))⁻¹ := by
    intro d hd
    have hsq : Squarefree d := (Finset.mem_filter.mp hd).2
    have h1 : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
    have h2 : (Nat.totient d : ℝ) = ∏ p ∈ d.primeFactors, ((p - 1 : ℕ) : ℝ) := by
      rw [totient_eq_prod_of_squarefree d hsq, Nat.cast_prod]
    rw [h2, h1, ← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib]
  have hsub : ∀ d ∈ (Icc 1 Q).filter (fun d => Squarefree d), d.primeFactors ⊆ Icc 2 Q := by
    intro d hd p hp
    have hd1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
    exact Finset.mem_Icc.mpr ⟨hpp.two_le, (Nat.le_of_dvd (by omega) hpd).trans hd1.2⟩
  have h1 : ∑ d ∈ (Icc 1 Q).filter (fun d => Squarefree d), ((d : ℝ) * (Nat.totient d : ℝ))⁻¹
      ≤ ∏ p ∈ Icc 2 Q, (1 + ((p : ℝ) * ((p - 1 : ℕ) : ℝ))⁻¹) := by
    rw [Finset.sum_congr rfl hterm]
    exact sum_prod_primeFactors_le _ _ (fun p => ((p : ℝ) * ((p - 1 : ℕ) : ℝ))⁻¹)
      (fun d hd => (Finset.mem_filter.mp hd).2) hsub (fun p _ => by positivity)
  exact h1.trans (prod_one_add_inv_mul_pred_le Q)

end Goldbach.ModelCount

end

section

namespace Goldbach.ModelCount

open Finset

set_option maxHeartbeats 4000000 in
lemma ram_mul (d r n : ℕ) (hsq : Squarefree (d * r)) (hgcd : Nat.gcd (d * r) n = d) :
    ram (d * r) n = (Nat.totient d : ℝ) * ((ArithmeticFunction.moebius r : ℤ) : ℝ) := by
  have hcop : Nat.Coprime d r := Nat.coprime_of_squarefree_mul hsq
  have hq0 : d * r ≠ 0 := hsq.ne_zero
  have hd0 : 0 < d := Nat.pos_of_ne_zero (fun h => hq0 (by rw [h, zero_mul]))
  unfold ram
  rw [Nat.sum_divisorsAntidiagonal'
    (fun a b => ((ArithmeticFunction.moebius a : ℤ) : ℝ) * (if b ∣ n then (b : ℝ) else 0))]
  have hfilter : (d * r).divisors.filter (fun e => e ∣ n) = d.divisors := by
    ext e
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩
      have h3 := Nat.dvd_gcd h1 h2
      rw [hgcd] at h3
      exact ⟨h3, hd0.ne'⟩
    · rintro ⟨h1, _⟩
      have h2 : e ∣ Nat.gcd (d * r) n := by rw [hgcd]; exact h1
      exact ⟨⟨h1.trans (dvd_mul_right d r), hq0⟩, h2.trans (Nat.gcd_dvd_right _ _)⟩
  have hterm : ∀ e ∈ (d * r).divisors,
      ((ArithmeticFunction.moebius (d * r / e) : ℤ) : ℝ) * (if e ∣ n then (e : ℝ) else 0)
        = if e ∣ n then ((ArithmeticFunction.moebius (d * r / e) : ℤ) : ℝ) * (e : ℝ)
            else 0 := by
    intro e _
    by_cases h : e ∣ n
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, mul_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, hfilter]
  have hterm2 : ∀ e ∈ d.divisors,
      ((ArithmeticFunction.moebius (d * r / e) : ℤ) : ℝ) * (e : ℝ)
        = ((ArithmeticFunction.moebius r : ℤ) : ℝ) *
            (((ArithmeticFunction.moebius (d / e) : ℤ) : ℝ) * (e : ℝ)) := by
    intro e he
    have hed : e ∣ d := (Nat.mem_divisors.mp he).1
    have h1 : d * r / e = r * (d / e) := by
      rw [mul_comm d r]
      exact Nat.mul_div_assoc r hed
    have h2 : Nat.Coprime r (d / e) :=
      (Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd hed) hcop).symm
    rw [h1, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h2]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm2, ← Finset.mul_sum]
  have h3 : ∑ e ∈ d.divisors, ((ArithmeticFunction.moebius (d / e) : ℤ) : ℝ) * (e : ℝ)
      = (Nat.totient d : ℝ) := by
    rw [← totient_moebius d hd0, Nat.sum_divisorsAntidiagonal'
      (fun a b => ((ArithmeticFunction.moebius a : ℤ) : ℝ) * (b : ℝ))]
  rw [h3, mul_comm]

set_option maxHeartbeats 4000000 in
lemma term_mul (d r n : ℕ) (hsq : Squarefree (d * r)) (hgcd : Nat.gcd (d * r) n = d) :
    (((ArithmeticFunction.moebius (d * r) : ℤ) : ℝ) / (Nat.totient (d * r) : ℝ)) ^ 2
        * ram (d * r) n
      = ((Nat.totient d : ℝ))⁻¹ *
          (((ArithmeticFunction.moebius r : ℤ) : ℝ) * (((Nat.totient r : ℝ)) ^ 2)⁻¹) := by
  have hcop : Nat.Coprime d r := Nat.coprime_of_squarefree_mul hsq
  have hq0 : d * r ≠ 0 := hsq.ne_zero
  have hd0 : 0 < d := Nat.pos_of_ne_zero (fun h => hq0 (by rw [h, zero_mul]))
  have hr0 : 0 < r := Nat.pos_of_ne_zero (fun h => hq0 (by rw [h, mul_zero]))
  have hφd : (Nat.totient d : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hd0).ne'
  have hφr : (Nat.totient r : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hr0).ne'
  have hμ : (((ArithmeticFunction.moebius (d * r) : ℤ) : ℝ)) ^ 2 = 1 := by
    exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq
  rw [ram_mul d r n hsq hgcd, Nat.totient_mul hcop, div_pow, hμ, Nat.cast_mul]
  field_simp

end Goldbach.ModelCount

end

section

namespace Goldbach.ModelCount

open Finset

set_option maxHeartbeats 4000000 in
lemma harm_le (m : ℕ) : ∑ j ∈ Icc 1 m, ((j : ℝ))⁻¹ ≤ 1 + Real.log m := by
  have h := harmonic_le_one_add_log m
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  exact h

set_option maxHeartbeats 4000000 in
lemma sum_inv_multiples_le (Q d : ℕ) (hd : 0 < d) (hdQ : d ≤ Q) :
    ∑ q ∈ (Icc 1 Q).filter (fun q => d ∣ q), ((q : ℝ))⁻¹
      ≤ ((d : ℝ))⁻¹ * (1 + Real.log Q) := by
  have hset : (Icc 1 Q).filter (fun q => d ∣ q) = (Icc 1 (Q / d)).image (fun j => d * j) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨j, rfl⟩⟩
      refine ⟨j, ⟨?_, ?_⟩, rfl⟩
      · exact Nat.pos_of_ne_zero (by rintro rfl; simp at h1)
      · exact (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; exact h2)
    · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨Nat.mul_pos hd h1, (Nat.mul_le_mul_left d h2).trans (Nat.mul_div_le Q d)⟩,
        dvd_mul_right d j⟩
  rw [hset, Finset.sum_image (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_left hd hxy)]
  have h1 : ∀ j ∈ Icc 1 (Q / d), (((d * j : ℕ) : ℝ))⁻¹ = ((d : ℝ))⁻¹ * ((j : ℝ))⁻¹ := by
    intro j _
    rw [Nat.cast_mul, mul_inv]
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  have hdpos : (0 : ℝ) ≤ ((d : ℝ))⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg d)
  refine mul_le_mul_of_nonneg_left ?_ hdpos
  have h2 := harm_le (Q / d)
  have h3 : Real.log ((Q / d : ℕ) : ℝ) ≤ Real.log (Q : ℝ) := by
    apply Real.log_le_log
    · exact_mod_cast Nat.div_pos hdQ hd
    · exact_mod_cast Nat.div_le_self Q d
  linarith

set_option maxHeartbeats 4000000 in
lemma sum_inv_totient_divisors (q : ℕ) (hq : Squarefree q) :
    ∑ d ∈ q.divisors, ((Nat.totient d : ℝ))⁻¹ = (q : ℝ) / (Nat.totient q : ℝ) := by
  have hq0 : 0 < q := Nat.pos_of_ne_zero hq.ne_zero
  have h1 : ∀ d ∈ q.divisors,
      ((Nat.totient d : ℝ))⁻¹ = (Nat.totient (q / d) : ℝ) / (Nat.totient q : ℝ) := by
    intro d hd
    have hdq : d ∣ q := (Nat.mem_divisors.mp hd).1
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdq hq0
    have hqd0 : 0 < q / d := Nat.div_pos (Nat.le_of_dvd hq0 hdq) hd0
    have hmul : d * (q / d) = q := Nat.mul_div_cancel' hdq
    have hcop : Nat.Coprime d (q / d) :=
      Nat.coprime_of_squarefree_mul (by rw [hmul]; exact hq)
    have hφ : Nat.totient q = Nat.totient d * Nat.totient (q / d) := by
      rw [← Nat.totient_mul hcop, hmul]
    have hφd : (Nat.totient d : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hd0).ne'
    have hφqd : (Nat.totient (q / d) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr hqd0).ne'
    rw [hφ, Nat.cast_mul, mul_comm, div_mul_eq_div_div, div_self hφqd, one_div]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_div]
  congr 1
  rw [Nat.sum_div_divisors q (fun d => (Nat.totient d : ℝ))]
  exact_mod_cast Nat.sum_totient q

set_option maxHeartbeats 4000000 in
theorem selbergG_le (Q : ℕ) (hQ : 1 ≤ Q) : selbergG Q ≤ 3 * (1 + Real.log Q) := by
  unfold selbergG
  have hlog : 0 ≤ 1 + Real.log (Q : ℝ) := by
    have : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQ)
    linarith
  have hterm : ∀ q ∈ Icc 1 Q,
      ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (Nat.totient q : ℝ)
        ≤ ∑ d ∈ Icc 1 Q, if Squarefree d ∧ d ∣ q then
            ((q : ℝ))⁻¹ * ((Nat.totient d : ℝ))⁻¹ else 0 := by
    intro q hq
    have hq' := Finset.mem_Icc.mp hq
    by_cases hsq : Squarefree q
    · have hμ : (((ArithmeticFunction.moebius q : ℤ) : ℝ)) ^ 2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq
      have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
      have hdiv : q.divisors = (Icc 1 Q).filter (fun d => Squarefree d ∧ d ∣ q) := by
        ext d
        simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨hdq, _⟩
          exact ⟨⟨Nat.pos_of_dvd_of_pos hdq hq'.1, (Nat.le_of_dvd hq'.1 hdq).trans hq'.2⟩,
            Squarefree.squarefree_of_dvd hdq hsq, hdq⟩
        · rintro ⟨_, _, hdq⟩
          exact ⟨hdq, by omega⟩
      rw [← Finset.sum_filter, ← hdiv, ← Finset.mul_sum, sum_inv_totient_divisors q hsq, hμ]
      apply le_of_eq
      rw [← mul_div_assoc, inv_mul_cancel₀ hq0]
    · have h0 : ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (Nat.totient q : ℝ) = 0 := by
        rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
        simp
      rw [h0]
      refine Finset.sum_nonneg fun d _ => ?_
      split_ifs
      · positivity
      · exact le_refl 0
  calc ∑ q ∈ Icc 1 Q, ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (Nat.totient q : ℝ)
      ≤ ∑ q ∈ Icc 1 Q, ∑ d ∈ Icc 1 Q, (if Squarefree d ∧ d ∣ q then
            ((q : ℝ))⁻¹ * ((Nat.totient d : ℝ))⁻¹ else 0) :=
        Finset.sum_le_sum hterm
    _ = ∑ d ∈ Icc 1 Q, ∑ q ∈ Icc 1 Q, (if Squarefree d ∧ d ∣ q then
            ((q : ℝ))⁻¹ * ((Nat.totient d : ℝ))⁻¹ else 0) :=
        Finset.sum_comm
    _ ≤ ∑ d ∈ Icc 1 Q, (if Squarefree d then ((d : ℝ) * (Nat.totient d : ℝ))⁻¹ else 0)
          * (1 + Real.log Q) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd' := Finset.mem_Icc.mp hd
        by_cases hsq : Squarefree d
        · rw [if_pos hsq]
          have h1 : ∀ q ∈ Icc 1 Q, (if Squarefree d ∧ d ∣ q then
                ((q : ℝ))⁻¹ * ((Nat.totient d : ℝ))⁻¹ else 0)
              = if d ∣ q then ((q : ℝ))⁻¹ * ((Nat.totient d : ℝ))⁻¹ else 0 := by
            intro q _
            by_cases hdq : d ∣ q
            · rw [if_pos (⟨hsq, hdq⟩ : Squarefree d ∧ d ∣ q), if_pos hdq]
            · rw [if_neg (fun h : Squarefree d ∧ d ∣ q => hdq h.2), if_neg hdq]
          rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, ← Finset.sum_mul]
          have h2 := sum_inv_multiples_le Q d hd'.1 hd'.2
          have hφ : (0 : ℝ) ≤ ((Nat.totient d : ℝ))⁻¹ := by positivity
          calc (∑ q ∈ (Icc 1 Q).filter (fun q => d ∣ q), ((q : ℝ))⁻¹)
                * ((Nat.totient d : ℝ))⁻¹
              ≤ (((d : ℝ))⁻¹ * (1 + Real.log Q)) * ((Nat.totient d : ℝ))⁻¹ :=
                mul_le_mul_of_nonneg_right h2 hφ
            _ = ((d : ℝ) * (Nat.totient d : ℝ))⁻¹ * (1 + Real.log Q) := by
                rw [mul_inv]; ring
        · rw [if_neg hsq, zero_mul]
          exact le_of_eq (Finset.sum_eq_zero fun q _ =>
            if_neg (fun h : Squarefree d ∧ d ∣ q => hsq h.1))
    _ = (∑ d ∈ (Icc 1 Q).filter (fun d => Squarefree d),
          ((d : ℝ) * (Nat.totient d : ℝ))⁻¹) * (1 + Real.log Q) := by
        rw [← Finset.sum_mul, Finset.sum_filter]
    _ ≤ 3 * (1 + Real.log Q) :=
        mul_le_mul_of_nonneg_right (sum_inv_mul_totient_sqfree_le Q) hlog

end Goldbach.ModelCount

end

section

namespace Goldbach

open Finset
open scoped Classical

namespace GeneralTargets

set_option maxHeartbeats 4000000 in
lemma ramanujanInt_cast_eq {q n : ℕ} (hq : q ≠ 0) :
    (ramanujanInt q n : ℝ) = ModelCount.ram q n := by
  unfold ramanujanInt ModelCount.ram
  rw [Nat.sum_divisorsAntidiagonal' (fun j d =>
    ((ArithmeticFunction.moebius j : ℤ) : ℝ) * (if d ∣ n then (d : ℝ) else 0))]
  rw [← Nat.divisors_filter_dvd_of_dvd hq (Nat.gcd_dvd_left q n)]
  simp only [Int.cast_sum, sum_filter]
  refine sum_congr rfl fun d hd => ?_
  by_cases hdn : d ∣ n
  · have hdg : d ∣ Nat.gcd q n := Nat.dvd_gcd (Nat.mem_divisors.mp hd).1 hdn
    simp [hdg, hdn, mul_comm]
  · have hdg : ¬ d ∣ Nat.gcd q n := fun h => hdn (h.trans (Nat.gcd_dvd_right _ _))
    simp [hdg, hdn]

set_option maxHeartbeats 4000000 in
lemma sing_eq_singularTrunc (R n : ℕ) : ModelCount.sing R n = singularTrunc R n := by
  rw [ModelCount.sing_eq, singularTrunc]
  refine sum_congr rfl fun q hq => ?_
  rw [ramanujanInt_cast_eq (Nat.ne_of_gt (mem_Icc.mp hq).1), div_pow]
  ring

set_option maxHeartbeats 4000000 in
lemma addCount_filter_eq_Icc {N n : ℕ} (hn : n ≤ N) :
    (Icc 1 N).filter (fun j => j < n ∧ n - j ≤ N) = Icc 1 (n - 1) := by
  ext j
  simp only [mem_filter, mem_Icc]
  omega

set_option maxHeartbeats 4000000 in
theorem model_count_approx_sub_one {R N n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    |(addCount (model R) (model R) N n).re - ((n : ℝ) - 1) * singularTrunc R n| ≤
      weightTotal R ^ 2 := by
  rw [ModelCount.addCount_model_re, addCount_filter_eq_Icc hnN, ← sing_eq_singularTrunc]
  simp only [modelR]
  rw [ModelCount.pair_expand (Icc 1 (n - 1)) (Icc 1 R) (fun j => j) (fun j => n - j)
    (modelWeight R)]
  unfold ModelCount.sing
  have h := ModelCount.quad_error (Icc 1 R) (modelWeight R)
    (fun d₁ d₂ => (((Icc 1 (n - 1)).filter (fun j => d₁ ∣ j ∧ d₂ ∣ n - j)).card : ℝ))
    (fun d₁ d₂ => ModelCount.gterm d₁ d₂ n) ((n : ℝ) - 1) 1 (by
      intro d₁ hd₁ d₂ hd₂
      have hset : (Icc 1 (n - 1)).filter (fun j => d₁ ∣ j ∧ d₂ ∣ n - j) =
          (Ioc 0 (n - 1)).filter (fun j => j ≡ 0 [MOD d₁] ∧ j ≡ n [MOD d₂]) := by
        ext j
        simp only [mem_filter, mem_Icc, mem_Ioc, Nat.modEq_zero_iff_dvd]
        by_cases hj : j ≤ n
        · rw [Nat.modEq_iff_dvd' hj]
          omega
        · omega
      rw [hset]
      simpa only [Nat.cast_sub hn1, Nat.cast_zero, Nat.cast_one, sub_zero] using
        ModelCount.card_pair_bound 0 (n - 1) d₁ d₂ n (mem_Icc.mp hd₁).1 (mem_Icc.mp hd₂).1
          (Nat.zero_le _))
  simpa only [weightTotal, one_mul] using h

end GeneralTargets

end Goldbach

end

section

namespace Goldbach

open Finset
open scoped Classical

namespace ModelMajor

set_option maxHeartbeats 4000000 in
theorem filter_dvd_Icc_eq_image (d N : ℕ) (hd : 0 < d) :
    (Icc 1 N).filter (fun m => d ∣ m) = (Icc 1 (N / d)).image (fun k => d * k) := by
  ext m
  simp only [mem_filter, mem_Icc, mem_image]
  constructor
  · rintro ⟨⟨h1, h2⟩, k, rfl⟩
    refine ⟨k, ⟨?_, ?_⟩, rfl⟩
    · rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk
        simp at h1
      · exact hk
    · exact (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.mul_comm]; exact h2)
  · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
    exact ⟨⟨Nat.mul_pos hd hk1, le_trans (Nat.mul_le_mul_left d hk2) (Nat.mul_div_le N d)⟩,
      dvd_mul_right d k⟩

set_option maxHeartbeats 4000000 in
theorem injOn_mul_left (d : ℕ) (hd : 0 < d) (s : Set ℕ) : Set.InjOn (fun k => d * k) s :=
  fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hd h

set_option maxHeartbeats 4000000 in
theorem sum_filter_dvd_Icc {M : Type*} [AddCommMonoid M] (d N : ℕ) (hd : 0 < d) (f : ℕ → M) :
    ∑ m ∈ (Icc 1 N).filter (fun m => d ∣ m), f m = ∑ k ∈ Icc 1 (N / d), f (d * k) := by
  rw [filter_dvd_Icc_eq_image d N hd]
  exact sum_image (injOn_mul_left d hd _)

set_option maxHeartbeats 4000000 in
theorem card_filter_dvd_Icc (d N : ℕ) (hd : 0 < d) :
    ((Icc 1 N).filter (fun m => d ∣ m)).card = N / d := by
  rw [filter_dvd_Icc_eq_image d N hd, card_image_of_injOn (injOn_mul_left d hd _)]
  simp

end ModelMajor

open ModelMajor

set_option maxHeartbeats 4000000 in
lemma cube_le_pred_pow_four {p : ℕ} (hp : 5 ≤ p) : p ^ 3 ≤ (p - 1) ^ 4 := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 5 := ⟨p - 5, by omega⟩
  have h : m + 5 - 1 = m + 4 := by omega
  rw [h]
  calc (m + 5) ^ 3 ≤ (m + 5) ^ 3 + (m ^ 4 + 15 * m ^ 3 + 81 * m ^ 2 + 181 * m + 131) :=
        Nat.le_add_right _ _
    _ = (m + 4) ^ 4 := by ring

set_option maxHeartbeats 4000000 in
lemma cube_le_totient_pow_four_of_coprime_six :
    ∀ m : ℕ, ¬ 2 ∣ m → ¬ 3 ∣ m → m ^ 3 ≤ Nat.totient m ^ 4 := by
  intro m
  induction m using Nat.recOnPrimePow with
  | zero => intro h2 _; exact absurd (dvd_zero 2) h2
  | one => intro _ _; simp
  | prime_pow_mul a p n hp hpa hn ih =>
    intro h2 h3
    have ha2 : ¬ 2 ∣ a := fun h => h2 (dvd_mul_of_dvd_right h _)
    have ha3 : ¬ 3 ∣ a := fun h => h3 (dvd_mul_of_dvd_right h _)
    have hppn : p ∣ p ^ n * a := dvd_mul_of_dvd_left (dvd_pow_self p hn.ne') a
    have hp2 : p ≠ 2 := by rintro rfl; exact h2 hppn
    have hp3 : p ≠ 3 := by rintro rfl; exact h3 hppn
    have hp4 : p ≠ 4 := by rintro rfl; exact absurd hp (by norm_num)
    have hp5 : 5 ≤ p := by
      have h2' := hp.two_le
      omega
    have hcop : Nat.Coprime (p ^ n) a :=
      Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpa)
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Nat.totient_mul hcop, Nat.totient_prime_pow_succ hp]
    have h1 := ih ha2 ha3
    have h5 := cube_le_pred_pow_four hp5
    have hpk : (p ^ (k + 1)) ^ 3 ≤ (p ^ k) ^ 4 * p ^ 3 := by
      have e : (p ^ (k + 1)) ^ 3 = (p ^ k) ^ 3 * p ^ 3 := by ring
      rw [e]
      exact Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (pow_pos hp.pos k) (by norm_num))
    calc (p ^ (k + 1) * a) ^ 3 = (p ^ (k + 1)) ^ 3 * a ^ 3 := by ring
      _ ≤ ((p ^ k) ^ 4 * p ^ 3) * a ^ 3 := Nat.mul_le_mul_right _ hpk
      _ ≤ ((p ^ k) ^ 4 * (p - 1) ^ 4) * Nat.totient a ^ 4 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h5) h1
      _ = (p ^ k * (p - 1) * Nat.totient a) ^ 4 := by ring

set_option maxHeartbeats 4000000 in
lemma totient_two_pow (a : ℕ) : (2 ^ a) ^ 3 ≤ 8 * Nat.totient (2 ^ a) ^ 4 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
    rw [Nat.totient_prime_pow_succ Nat.prime_two]
    have h : (2 ^ k) ^ 3 ≤ (2 ^ k) ^ 4 :=
      Nat.pow_le_pow_right (pow_pos (by norm_num) k) (by norm_num)
    have e : (2 : ℕ) - 1 = 1 := rfl
    rw [e]
    calc (2 ^ (k + 1)) ^ 3 = 8 * (2 ^ k) ^ 3 := by ring
      _ ≤ 8 * (2 ^ k) ^ 4 := Nat.mul_le_mul_left 8 h
      _ = 8 * (2 ^ k * 1) ^ 4 := by ring

set_option maxHeartbeats 4000000 in
lemma totient_three_pow (b : ℕ) :
    16 * (3 ^ b) ^ 3 ≤ 27 * Nat.totient (3 ^ b) ^ 4 := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
    rw [Nat.totient_prime_pow_succ Nat.prime_three]
    have h : (3 ^ k) ^ 3 ≤ (3 ^ k) ^ 4 :=
      Nat.pow_le_pow_right (pow_pos (by norm_num) k) (by norm_num)
    have e : (3 : ℕ) - 1 = 2 := rfl
    rw [e]
    calc 16 * (3 ^ (k + 1)) ^ 3 = 432 * (3 ^ k) ^ 3 := by ring
      _ ≤ 432 * (3 ^ k) ^ 4 := Nat.mul_le_mul_left 432 h
      _ = 27 * (3 ^ k * 2) ^ 4 := by ring

set_option maxHeartbeats 4000000 in
lemma cube_le_totient_pow_four (q : ℕ) (hq : 1 ≤ q) :
    q ^ 3 ≤ 16 * Nat.totient q ^ 4 := by
  obtain ⟨a, q1, hq1, rfl⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (by omega : q ≠ 0) 2 (by norm_num)
  have hq1' : q1 ≠ 0 := by
    rintro rfl
    simp at hq
  obtain ⟨b, m, hm3, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hq1' 3 (by norm_num)
  have hm2 : ¬ 2 ∣ m := fun h => hq1 (dvd_mul_of_dvd_right h _)
  have hc2m : Nat.Coprime 2 m := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hm2
  have hc3m : Nat.Coprime 3 m := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hm3
  have hc23 : Nat.Coprime 2 3 := by norm_num
  have hc1 : Nat.Coprime (2 ^ a) (3 ^ b * m) :=
    Nat.Coprime.pow_left a (Nat.Coprime.mul_right (Nat.Coprime.pow_right b hc23) hc2m)
  have hc2 : Nat.Coprime (3 ^ b) m := Nat.Coprime.pow_left b hc3m
  rw [Nat.totient_mul hc1, Nat.totient_mul hc2]
  have h2 := totient_two_pow a
  have h3 := totient_three_pow b
  have hm := cube_le_totient_pow_four_of_coprime_six m hm2 hm3
  have key : 16 * (2 ^ a * (3 ^ b * m)) ^ 3 ≤
      216 * (Nat.totient (2 ^ a) * (Nat.totient (3 ^ b) * Nat.totient m)) ^ 4 := by
    calc 16 * (2 ^ a * (3 ^ b * m)) ^ 3
        = (2 ^ a) ^ 3 * (16 * (3 ^ b) ^ 3) * m ^ 3 := by ring
      _ ≤ (8 * Nat.totient (2 ^ a) ^ 4) * (27 * Nat.totient (3 ^ b) ^ 4) *
            Nat.totient m ^ 4 := Nat.mul_le_mul (Nat.mul_le_mul h2 h3) hm
      _ = 216 * (Nat.totient (2 ^ a) * (Nat.totient (3 ^ b) * Nat.totient m)) ^ 4 := by ring
  generalize (2 ^ a * (3 ^ b * m)) ^ 3 = X at key ⊢
  generalize (Nat.totient (2 ^ a) * (Nat.totient (3 ^ b) * Nat.totient m)) ^ 4 = Y at key ⊢
  omega

set_option maxHeartbeats 4000000 in
theorem totientLowerBound : TotientLowerBound := by
  intro q hq
  have hnat := cube_le_totient_pow_four q hq
  have hreal : (q : ℝ) ^ 3 ≤ (2 * (Nat.totient q : ℝ)) ^ 4 := by
    have h : ((q ^ 3 : ℕ) : ℝ) ≤ ((16 * Nat.totient q ^ 4 : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    push_cast at h
    calc (q : ℝ) ^ 3 ≤ 16 * (Nat.totient q : ℝ) ^ 4 := h
      _ = (2 * (Nat.totient q : ℝ)) ^ 4 := by ring
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have h34 : ((q : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = (q : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0, ← Real.rpow_natCast]
    congr 1
    norm_num
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
  rw [h34]
  exact hreal

set_option maxHeartbeats 4000000 in
lemma sum_moebius_div (s : ℕ) :
    ∑ t ∈ s.divisors, ArithmeticFunction.moebius (s / t) = if s = 1 then 1 else 0 := by
  rw [Nat.sum_div_divisors s (fun t => ArithmeticFunction.moebius t)]
  have h := congrArg (fun f : ArithmeticFunction ℤ => f s)
    ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  exact h

set_option maxHeartbeats 4000000 in
lemma inner_moebius_sum (Q0 q r : ℕ) (hq : 0 < q) (hr1 : 1 ≤ r) (hrQ : r ≤ Q0) :
    ∑ d ∈ (Icc 1 Q0).filter (fun d => q ∣ d ∧ d ∣ r), ArithmeticFunction.moebius (r / d) =
      if r = q then 1 else 0 := by
  by_cases hqr : q ∣ r
  · obtain ⟨s, rfl⟩ := hqr
    have hs : 0 < s := by
      rcases Nat.eq_zero_or_pos s with h | h
      · subst h
        simp at hr1
      · exact h
    have himg : (Icc 1 Q0).filter (fun d => q ∣ d ∧ d ∣ q * s) =
        s.divisors.image (fun t => q * t) := by
      ext d
      simp only [mem_filter, mem_Icc, mem_image, Nat.mem_divisors]
      constructor
      · rintro ⟨-, ⟨t, rfl⟩, hd⟩
        exact ⟨t, ⟨(Nat.mul_dvd_mul_iff_left hq).mp hd, hs.ne'⟩, rfl⟩
      · rintro ⟨t, ⟨hts, -⟩, rfl⟩
        have ht : 0 < t := Nat.pos_of_dvd_of_pos hts hs
        exact ⟨⟨Nat.mul_pos hq ht,
          le_trans (Nat.mul_le_mul_left q (Nat.le_of_dvd hs hts)) hrQ⟩,
          dvd_mul_right q t, mul_dvd_mul_left q hts⟩
    rw [himg, sum_image (injOn_mul_left q hq _)]
    simp only [Nat.mul_div_mul_left _ _ hq]
    rw [sum_moebius_div]
    by_cases hs1 : s = 1
    · subst hs1
      simp
    · have hne : q * s ≠ q := by
        intro h
        apply hs1
        have h' : q * s = q * 1 := by rw [h, Nat.mul_one]
        exact Nat.eq_of_mul_eq_mul_left hq h'
      rw [if_neg hs1, if_neg hne]
  · have hne : r ≠ q := by
      rintro rfl
      exact hqr dvd_rfl
    rw [if_neg hne]
    apply sum_eq_zero
    intro d hd
    exact absurd (dvd_trans (mem_filter.mp hd).2.1 (mem_filter.mp hd).2.2) hqr

set_option maxHeartbeats 4000000 in
theorem modelWeight_key (Q0 q : ℕ) (hq : 0 < q) :
    ∑ d ∈ (Icc 1 Q0).filter (fun d => q ∣ d), modelWeight Q0 d / (d : ℝ) =
      if q ≤ Q0 then ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ)
      else 0 := by
  have h1 : ∀ d ∈ (Icc 1 Q0).filter (fun d => q ∣ d), modelWeight Q0 d / (d : ℝ) =
      ∑ r ∈ (Icc 1 Q0).filter (fun r => d ∣ r),
        ((ArithmeticFunction.moebius r : ℤ) : ℝ) *
          ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) / (Nat.totient r : ℝ) := by
    intro d hd
    have hd1 : 1 ≤ d := (mem_Icc.mp (mem_filter.mp hd).1).1
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    unfold modelWeight
    rw [mul_div_cancel_left₀ _ hd0]
  have h2 : ∀ r ∈ Icc 1 Q0, ∑ d ∈ (Icc 1 Q0).filter (fun d => q ∣ d ∧ d ∣ r),
      ((ArithmeticFunction.moebius r : ℤ) : ℝ) *
          ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) / (Nat.totient r : ℝ) =
      if r = q then ((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ)
      else 0 := by
    intro r hr
    obtain ⟨hr1, hrQ⟩ := mem_Icc.mp hr
    have hint := inner_moebius_sum Q0 q r hq hr1 hrQ
    have hcast : ∑ d ∈ (Icc 1 Q0).filter (fun d => q ∣ d ∧ d ∣ r),
        ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) = if r = q then 1 else 0 := by
      rw [← Int.cast_sum, hint]
      split_ifs <;> simp
    calc ∑ d ∈ (Icc 1 Q0).filter (fun d => q ∣ d ∧ d ∣ r),
          ((ArithmeticFunction.moebius r : ℤ) : ℝ) *
            ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) / (Nat.totient r : ℝ)
        = ((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ) *
            ∑ d ∈ (Icc 1 Q0).filter (fun d => q ∣ d ∧ d ∣ r),
              ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) := by
          rw [mul_sum]
          apply sum_congr rfl
          intro d _
          ring
      _ = _ := by
          rw [hcast]
          split_ifs <;> simp
  refine (sum_congr rfl h1).trans ?_
  rw [sum_comm' (t' := Icc 1 Q0)
    (s' := fun r => (Icc 1 Q0).filter (fun d => q ∣ d ∧ d ∣ r))
    (h := by
      intro d r
      simp only [mem_filter]
      tauto)]
  refine (sum_congr rfl h2).trans ?_
  rw [sum_ite_eq' (Icc 1 Q0) q
    (fun r => ((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ))]
  by_cases h : q ≤ Q0
  · have hmem : q ∈ Icc 1 Q0 := mem_Icc.mpr ⟨hq, h⟩
    rw [if_pos hmem, if_pos h]
  · have hmem : q ∉ Icc 1 Q0 := fun hmem => h (mem_Icc.mp hmem).2
    rw [if_neg hmem, if_neg h]

end Goldbach

end

section

namespace Goldbach.Linnik

open Finset
open scoped Classical ArithmeticFunction.Moebius
noncomputable section

set_option maxHeartbeats 4000000 in
def singularCoeff (n q : ℕ) : ℝ :=
  ((μ q : ℤ) : ℝ)^2 * (ramanujanInt q n : ℝ) / (q.totient : ℝ)^2

set_option maxHeartbeats 4000000 in
@[simp] lemma singularCoeff_zero (n : ℕ) : singularCoeff n 0 = 0 := by
  simp [singularCoeff]

set_option maxHeartbeats 4000000 in
@[simp] lemma singularCoeff_one (n : ℕ) : singularCoeff n 1 = 1 := by
  simp [singularCoeff, ramanujanInt]

set_option maxHeartbeats 4000000 in
lemma singularCoeff_of_not_squarefree {n q : ℕ} (hq : ¬Squarefree q) :
    singularCoeff n q = 0 := by
  simp [singularCoeff, hq]

set_option maxHeartbeats 4000000 in
lemma singularCoeff_gcd {n q : ℕ} (hq : Squarefree q) :
    let d := q.gcd n
    let r := q / d
    singularCoeff n q =
      (d.totient : ℝ)⁻¹ * (((μ r : ℤ) : ℝ) * ((r.totient : ℝ)^2)⁻¹) := by
  dsimp only
  have hq' : q.gcd n * (q / q.gcd n) = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left q n)
  have hg := ModelCount.term_mul (q.gcd n) (q / q.gcd n) n
    (by rwa [hq']) (by rw [hq'])
  rw [hq'] at hg
  unfold singularCoeff
  rw [GeneralTargets.ramanujanInt_cast_eq hq.ne_zero, ← hg, div_pow]
  ring

set_option maxHeartbeats 4000000 in
def primeCoeff (n p : ℕ) : ℝ :=
  if p ∣ n then (p.totient : ℝ)⁻¹ else -((p.totient : ℝ)^2)⁻¹

set_option maxHeartbeats 4000000 in
lemma totient_eq_prime_prod {q : ℕ} (hq : Squarefree q) :
    (q.totient : ℝ) = ∏ p ∈ q.primeFactors, (p.totient : ℝ) := by
  rw [← Nat.cast_prod]
  congr 1
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hq,
    Nat.div_self (Nat.pos_of_ne_zero hq.ne_zero), one_mul]
  exact prod_congr rfl fun p hp => (Nat.totient_prime (Nat.prime_of_mem_primeFactors hp)).symm

set_option maxHeartbeats 4000000 in
lemma singularCoeff_prime_prod {n q : ℕ} (hn : n ≠ 0) (hq : Squarefree q) :
    singularCoeff n q = ∏ p ∈ q.primeFactors, primeCoeff n p := by
  let d := q.gcd n
  let r := q / d
  have hq' : d * r = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left q n)
  have hsq : Squarefree (d * r) := hq' ▸ hq
  obtain ⟨hcop, hdsq, hrsq⟩ := Nat.squarefree_mul_iff.mp hsq
  have hrd : Nat.Coprime r n := Nat.coprime_div_gcd_of_squarefree hq
  have hd (p : ℕ) (hp : p ∈ d.primeFactors) : p ∣ n :=
    (Nat.dvd_of_mem_primeFactors hp).trans (Nat.gcd_dvd_right q n)
  have hr (p : ℕ) (hp : p ∈ r.primeFactors) : ¬p ∣ n := by
    have hcop' := hrd.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)
    exact (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp hcop'
  rw [singularCoeff_gcd hq]
  change (d.totient : ℝ)⁻¹ * (((μ r : ℤ) : ℝ) * ((r.totient : ℝ)^2)⁻¹) = _
  have hpf := hcop.primeFactors_mul
  rw [hq'] at hpf
  rw [hpf, prod_union hcop.disjoint_primeFactors]
  have hdprod : (∏ p ∈ d.primeFactors, primeCoeff n p) = (d.totient : ℝ)⁻¹ := by
    rw [totient_eq_prime_prod hdsq, ← prod_inv_distrib]
    exact prod_congr rfl fun p hp => if_pos (hd p hp)
  have hrprod : (∏ p ∈ r.primeFactors, primeCoeff n p) =
      ((μ r : ℤ) : ℝ) * ((r.totient : ℝ)^2)⁻¹ := by
    rw [← ArithmeticFunction.isMultiplicative_moebius.prod_primeFactors hrsq, Int.cast_prod,
      totient_eq_prime_prod hrsq, ← prod_pow, ← prod_inv_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun p hp => ?_
    rw [primeCoeff, if_neg (hr p hp),
      ArithmeticFunction.moebius_apply_prime (Nat.prime_of_mem_primeFactors hp)]
    simp
  rw [hdprod, hrprod]

set_option maxHeartbeats 4000000 in
lemma singularCoeff_mul {n a b : ℕ} (hn : n ≠ 0) (h : a.Coprime b) :
    singularCoeff n (a * b) = singularCoeff n a * singularCoeff n b := by
  by_cases ha : Squarefree a
  · by_cases hb : Squarefree b
    · have hab := Nat.squarefree_mul_iff.mpr ⟨h, ha, hb⟩
      rw [singularCoeff_prime_prod hn hab, singularCoeff_prime_prod hn ha,
        singularCoeff_prime_prod hn hb, h.primeFactors_mul, prod_union h.disjoint_primeFactors]
    · have hab : ¬Squarefree (a * b) := fun hh => hb (Nat.squarefree_mul_iff.mp hh).2.2
      simp [singularCoeff_of_not_squarefree hab, singularCoeff_of_not_squarefree hb]
  · have hab : ¬Squarefree (a * b) := fun hh => ha (Nat.squarefree_mul_iff.mp hh).2.1
    simp [singularCoeff_of_not_squarefree hab, singularCoeff_of_not_squarefree ha]

set_option maxHeartbeats 4000000 in
lemma singularCoeff_prime {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    singularCoeff n p = primeCoeff n p := by
  rw [singularCoeff_prime_prod hn hp.squarefree, hp.primeFactors, prod_singleton]

set_option maxHeartbeats 4000000 in
lemma primePower_sum {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    (∑' j : ℕ, singularCoeff n (p ^ j)) = 1 + primeCoeff n p := by
  calc
    _ = ∑ j ∈ ({0, 1} : Finset ℕ), singularCoeff n (p ^ j) := by
      apply tsum_eq_sum
      intro j hj
      have hj' : 1 < j := by simp at hj; omega
      apply singularCoeff_of_not_squarefree
      rw [Nat.squarefree_pow_iff hp.ne_one (by omega : j ≠ 0)]
      omega
    _ = _ := by simp [singularCoeff_prime hn hp]

set_option maxHeartbeats 4000000 in
def finiteCorrection (n p : ℕ) : ℝ :=
  if p ∈ n.primeFactors then
    if p = 2 then 2 else ((p : ℝ) - 1) / ((p : ℝ) - 2)
  else 1

set_option maxHeartbeats 4000000 in
lemma prod_finiteCorrection {n : ℕ} (hn : n ≠ 0) (he : Even n) :
    (∏ p ∈ n.primeFactors, finiteCorrection n p) = 2 * shiftFactor n := by
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, he.two_dvd, hn⟩
  rw [← prod_erase_mul _ _ h2, mul_comm]
  have h2prod : finiteCorrection n 2 = 2 := by simp [finiteCorrection, h2]
  rw [h2prod, shiftFactor]
  congr 1
  have heq : n.primeFactors.erase 2 = n.primeFactors.filter (2 < ·) := by
    ext p
    simp only [mem_erase, mem_filter]
    constructor
    · rintro ⟨hp', hp⟩
      exact ⟨hp, lt_of_le_of_ne (Nat.prime_of_mem_primeFactors hp).two_le hp'.symm⟩
    · rintro ⟨hp, hp'⟩
      exact ⟨hp'.ne', hp⟩
  rw [heq]
  exact prod_congr rfl fun p hp => by
    obtain ⟨hmem, hp'⟩ := mem_filter.mp hp
    simp [finiteCorrection, hmem, hp'.ne']

set_option maxHeartbeats 4000000 in
lemma local_euler_factor {n : ℕ} (hn : n ≠ 0) (he : Even n) (p : ℕ) :
    Set.mulIndicator {p | p.Prime} (fun p => ∑' j : ℕ, singularCoeff n (p ^ j)) p =
      twinFactor p * finiteCorrection n p := by
  by_cases hp : p.Prime
  · rw [Set.mulIndicator_of_mem (show p ∈ {p : ℕ | p.Prime} from hp), primePower_sum hn hp]
    by_cases h2 : p = 2
    · subst p
      have hmem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, he.two_dvd, hn⟩
      norm_num [primeCoeff, twinFactor, finiteCorrection, he.two_dvd, hmem]
    · have hp2 : 2 < p := lt_of_le_of_ne hp.two_le (fun h => h2 h.symm)
      have hpR : (2 : ℝ) < p := by exact_mod_cast hp2
      have hc : (p.totient : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
      rw [twinFactor, if_pos ⟨hp, hp2⟩, primeCoeff, hc]
      by_cases hd : p ∣ n
      · have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩
        simp only [hd, if_true, finiteCorrection, hmem, if_false, h2]
        field_simp [show (p : ℝ) - 1 ≠ 0 by linarith, show (p : ℝ) - 2 ≠ 0 by linarith]
        ring
      · have hmem : p ∉ n.primeFactors := fun h => hd (Nat.dvd_of_mem_primeFactors h)
        simp [finiteCorrection, hd, hmem, one_div, sub_eq_add_neg]
  · have hmem : p ∉ n.primeFactors := fun h => hp (Nat.prime_of_mem_primeFactors h)
    rw [Set.mulIndicator_of_notMem (s := {p : ℕ | p.Prime}) hp]
    simp [twinFactor, finiteCorrection, hp, hmem]

set_option maxHeartbeats 4000000 in
theorem singularCoeff_tsum_eq_series (twin : lk_twin) {n : ℕ} (hn : 0 < n) (he : Even n)
    (hs : Summable (fun q => ‖singularCoeff n q‖)) :
    (∑' q : ℕ, singularCoeff n q) = series n := by
  have hEuler := EulerProduct.eulerProduct_hasProd_mulIndicator (singularCoeff_one n)
    (fun {_ _} h => singularCoeff_mul hn.ne' h) hs (singularCoeff_zero n)
  have hF : HasProd (finiteCorrection n) (∏ p ∈ n.primeFactors, finiteCorrection n p) :=
    hasProd_prod_of_ne_finset_one (s := n.primeFactors)
    (f := finiteCorrection n) (fun p hp => if_neg hp)
  have hprod : HasProd (fun p => twinFactor p * finiteCorrection n p)
      (C₂ * ∏ p ∈ n.primeFactors, finiteCorrection n p) := twin.1.hasProd.mul hF
  have htarget : C₂ * (∏ p ∈ n.primeFactors, finiteCorrection n p) = series n := by
    rw [prod_finiteCorrection hn.ne' he, series, if_pos ⟨hn, he⟩, localMass_eq_shiftFactor hn.ne']
    ring
  rw [htarget] at hprod
  exact HasProd.unique hEuler (hprod.congr_fun (local_euler_factor hn.ne' he))

set_option maxHeartbeats 4000000 in
lemma totient_inv_le {q : ℕ} (hq : 0 < q) :
    (q.totient : ℝ)⁻¹ ≤ 2 * (q : ℝ) ^ (-(3 / 4 : ℝ)) := by
  have h := totientLowerBound q hq
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hr : 0 < (q : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hq) _
  rw [Real.rpow_neg (Nat.cast_nonneg q), ← div_eq_mul_inv, inv_eq_one_div]
  apply (div_le_div_iff₀ hφ hr).mpr
  linarith

set_option maxHeartbeats 4000000 in
lemma weighted_norm_bound {n q : ℕ} (hq : Squarefree q) :
    ‖singularCoeff n q‖ * (q : ℝ) ^ (1 / 4 : ℝ) ≤
      8 * ((q / q.gcd n : ℕ) : ℝ) ^ (-(5 / 4 : ℝ)) := by
  let d := q.gcd n
  let r := q / d
  have hq' : d * r = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left q n)
  have hd : 0 < d := Nat.pos_of_ne_zero (left_ne_zero_of_mul (hq' ▸ hq.ne_zero))
  have hr : 0 < r := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hq' ▸ hq.ne_zero))
  have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hrR : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hμ : |((μ r : ℤ) : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := r)
  have hrsq : |((μ r : ℤ) : ℝ)| * ((r.totient : ℝ)⁻¹)^2 ≤
      (2 * (r : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2 := by
    refine (mul_le_mul_of_nonneg_right hμ (sq_nonneg _)).trans ?_
    rw [one_mul]
    exact pow_le_pow_left₀ (by positivity) (totient_inv_le hr) 2
  rw [singularCoeff_gcd hq, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (d.totient : ℝ)⁻¹),
    abs_of_nonneg (by positivity : 0 ≤ ((r.totient : ℝ)^2)⁻¹), ← inv_pow]
  change (d.totient : ℝ)⁻¹ * (|((μ r : ℤ) : ℝ)| * ((r.totient : ℝ)⁻¹)^2) *
      (q : ℝ) ^ (1 / 4 : ℝ) ≤ _
  calc
    _ ≤ (2 * (d : ℝ) ^ (-(3 / 4 : ℝ))) * (2 * (r : ℝ) ^ (-(3 / 4 : ℝ)))^2 *
        (q : ℝ) ^ (1 / 4 : ℝ) := by
      gcongr
      · exact totient_inv_le hd
    _ = 8 * (d : ℝ) ^ (-(1 / 2 : ℝ)) * (r : ℝ) ^ (-(5 / 4 : ℝ)) := by
      nth_rw 1 [← hq']
      have hrpow : ((r : ℝ) ^ (-(3 / 4 : ℝ))) ^ (2 : ℕ) = (r : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hrR.le]
        norm_num
      rw [Nat.cast_mul, Real.mul_rpow hdR.le hrR.le, mul_pow, hrpow]
      calc
        _ = 8 * ((d : ℝ) ^ (-(3 / 4 : ℝ)) * (d : ℝ) ^ (1 / 4 : ℝ)) *
            ((r : ℝ) ^ (-(3 / 2 : ℝ)) * (r : ℝ) ^ (1 / 4 : ℝ)) := by ring
        _ = _ := by
          rw [← Real.rpow_add hdR, ← Real.rpow_add hrR]
          norm_num
    _ ≤ _ := by
      have hle : (d : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (1 : ℝ) :=
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hd) (by norm_num)
      calc
        _ ≤ 8 * 1 * (r : ℝ) ^ (-(5 / 4 : ℝ)) := by gcongr
        _ = _ := by simp [r, d]

set_option maxHeartbeats 4000000 in
def seriesTailConstant : ℝ := 8 * ∑' j : ℕ, (j : ℝ) ^ (-(5 / 4 : ℝ))

set_option maxHeartbeats 4000000 in
lemma tailConstant_nonneg : 0 ≤ seriesTailConstant :=
  mul_nonneg (by norm_num) (tsum_nonneg fun j => Real.rpow_nonneg (Nat.cast_nonneg j) _)

set_option maxHeartbeats 4000000 in
lemma weighted_sums_le {n : ℕ} (hn : 0 < n) (s : Finset ℕ) :
    (∑ q ∈ s, ‖singularCoeff n q‖ * (q : ℝ) ^ (1 / 4 : ℝ)) ≤
      seriesTailConstant * (n.divisors.card : ℝ) := by
  let D := s.filter Squarefree
  let R := D.sup id + 1
  let g : ℕ → ℕ × ℕ := fun q => (q.gcd n, q / q.gcd n)
  let f : ℕ → ℝ := fun r => 8 * (r : ℝ) ^ (-(5 / 4 : ℝ))
  have hg (q : ℕ) : (g q).1 * (g q).2 = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left q n)
  have hsub : D.image g ⊆ n.divisors ×ˢ range R := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hx
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right q n, hn.ne'⟩,
      mem_range.mpr ((Nat.div_le_self _ _).trans_lt (Nat.lt_succ_of_le (le_sup (f := id) hq)))⟩
  have hf (r : ℕ) : 0 ≤ f r := mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hs : Summable f := (Real.summable_nat_rpow.mpr (by norm_num : -(5 / 4 : ℝ) < -1)).mul_left 8
  calc
    _ = ∑ q ∈ D, ‖singularCoeff n q‖ * (q : ℝ) ^ (1 / 4 : ℝ) := by
      symm
      apply sum_subset (filter_subset _ _)
      intro q hq hq'
      have hnq : ¬Squarefree q := fun h => hq' (mem_filter.mpr ⟨hq, h⟩)
      simp [singularCoeff_of_not_squarefree hnq]
    _ ≤ ∑ q ∈ D, f (g q).2 := sum_le_sum fun q hq => weighted_norm_bound (mem_filter.mp hq).2
    _ = ∑ x ∈ D.image g, f x.2 := by
      rw [sum_image]
      intro q _ q' _ h
      rw [← hg q, ← hg q', h]
    _ ≤ ∑ x ∈ n.divisors ×ˢ range R, f x.2 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hf p.2)
    _ = (n.divisors.card : ℝ) * (∑ r ∈ range R, f r) := by
      rw [sum_product]
      simp only [sum_const, nsmul_eq_mul]
    _ ≤ (n.divisors.card : ℝ) * ∑' r, f r :=
      mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun j _ => hf j)) (Nat.cast_nonneg _)
    _ = _ := by
      rw [seriesTailConstant, show (∑' r, f r) = 8 * ∑' j : ℕ, (j : ℝ) ^ (-(5 / 4 : ℝ)) from
        tsum_mul_left]
      ring

set_option maxHeartbeats 4000000 in
lemma singular_uniform_bound (twin : lk_twin) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n R : ℕ, 0 < n → Even n → 0 < R →
      |singularTrunc R n - series n| ≤ K * (n.divisors.card : ℝ) / (R : ℝ) ^ (1 / 4 : ℝ) := by
  refine ⟨seriesTailConstant, tailConstant_nonneg, fun n R hn he hR => ?_⟩
  let f : ℕ → ℝ := singularCoeff n
  let g : ℕ → ℝ := fun q => ‖f q‖ * (q : ℝ) ^ (1 / 4 : ℝ)
  have hg (q : ℕ) : 0 ≤ g q := mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hgs : Summable g := summable_of_sum_le hg (weighted_sums_le hn)
  have hgB : (∑' q, g q) ≤ seriesTailConstant * (n.divisors.card : ℝ) :=
    hgs.tsum_le_of_sum_le (weighted_sums_le hn)
  have hs : Summable (fun q => ‖f q‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hgs
    intro q
    rcases q.eq_zero_or_pos with rfl | hq
    · simp [f, g]
    · exact le_mul_of_one_le_right (norm_nonneg _)
        (Real.one_le_rpow (by exact_mod_cast hq) (by norm_num))
  have hsum := singularCoeff_tsum_eq_series twin hn he hs
  have htrunc : (∑ q ∈ range (R + 1), f q) = singularTrunc R n := by
    have h := sum_range_add_sum_Ico f (show 1 ≤ R + 1 by omega)
    rw [sum_range_one, show f 0 = 0 from singularCoeff_zero _, zero_add,
      Ico_add_one_right_eq_Icc] at h
    exact h.symm
  have hInject : Function.Injective (fun j : ℕ => j + (R + 1)) :=
    fun _ _ h => Nat.add_right_cancel h
  have htail : Summable (fun j => ‖f (j + (R + 1))‖) :=
    hs.comp_injective hInject
  have hsplit := hs.of_norm.sum_add_tsum_nat_add (R + 1)
  rw [htrunc, hsum] at hsplit
  have hRpow : 0 < (R : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hR) _
  calc
    _ = ‖∑' j : ℕ, f (j + (R + 1))‖ := by
      rw [← hsplit, sub_add_cancel_left, abs_neg, Real.norm_eq_abs]
    _ ≤ ∑' j : ℕ, ‖f (j + (R + 1))‖ := norm_tsum_le_tsum_norm htail
    _ ≤ _ := by
      apply (le_div_iff₀ hRpow).mpr
      rw [← tsum_mul_right]
      have hshift : Summable (fun j : ℕ => g (j + (R + 1))) :=
        hgs.comp_injective hInject
      calc
        _ ≤ ∑' j : ℕ, g (j + (R + 1)) := by
          apply (htail.mul_right _).tsum_le_tsum _ hshift
          intro j
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (show R ≤ j + (R + 1) by omega))
            (by norm_num)
        _ ≤ ∑' j : ℕ, g j := tsum_comp_le_tsum_of_inj hgs hg hInject
        _ ≤ _ := hgB

end
end Goldbach.Linnik

end

section

namespace Goldbach

open Filter Finset Linnik
open scoped Topology
noncomputable section

set_option maxHeartbeats 4000000 in
theorem lk_twin_of : lk_twin := twin_bounds

set_option maxHeartbeats 4000000 in
lemma cutoff_power_lower {X : ℕ} (hX : 8 ≤ X) :
    0 < Q₀ X ∧ (X : ℝ) ^ (1 / 12 : ℝ) / 2 ≤ (Q₀ X : ℝ) ^ (1 / 4 : ℝ) := by
  have hX0 : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX3 : (2 : ℝ) ≤ (X : ℝ) ^ (1 / 3 : ℝ) := by
    calc
      _ = (8 : ℝ) ^ (1 / 3 : ℝ) := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hX) (by norm_num)
  have hf : (X : ℝ) ^ (1 / 3 : ℝ) < (Q₀ X : ℝ) + 1 := Nat.lt_floor_add_one _
  have hQ : (X : ℝ) ^ (1 / 3 : ℝ) / 2 ≤ (Q₀ X : ℝ) := by linarith
  have hQ0 : (0 : ℝ) < (Q₀ X : ℝ) := by linarith
  refine ⟨Nat.cast_pos.mp hQ0, ?_⟩
  have h2pow : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 4 : ℝ) ≤ 1)
  calc
    _ ≤ (X : ℝ) ^ (1 / 12 : ℝ) / (2 : ℝ) ^ (1 / 4 : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) h2pow
    _ = ((X : ℝ) ^ (1 / 3 : ℝ) / 2) ^ (1 / 4 : ℝ) := by
      rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hX0.le]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hQ (by norm_num)

set_option maxHeartbeats 4000000 in
lemma divisors_uniform_power :
    ∃ B : ℝ, 0 < B ∧ ∀ X n : ℕ, 0 < n → n ≤ Y X →
      (n.divisors.card : ℝ) ≤ B * (X : ℝ) ^ (1 / 24 : ℝ) := by
  obtain ⟨A, hA, hdiv⟩ := card_divisors_pow_le 24
  refine ⟨(2 * A) ^ (1 / 24 : ℝ), by positivity, fun X n hn hXY => ?_⟩
  have hX : (n : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hXY
  calc
    (n.divisors.card : ℝ) =
        ((n.divisors.card : ℝ) ^ (24 : ℕ)) ^ (1 / 24 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
    _ ≤ ((2 * A) * (X : ℝ)) ^ (1 / 24 : ℝ) := by
      apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
      calc
        _ ≤ A * (n : ℝ) := hdiv n hn.ne'
        _ ≤ A * (2 * (X : ℝ)) := mul_le_mul_of_nonneg_left hX hA.le
        _ = _ := by ring
    _ = _ := Real.mul_rpow (by positivity) (Nat.cast_nonneg _)

set_option maxHeartbeats 4000000 in
lemma singularTrunc_eventually :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, 0 < n → n ≤ Y X → Even n →
      |singularTrunc (Q₀ X) n - series n| ≤ ε := by
  obtain ⟨K, hK, htail⟩ := singular_uniform_bound lk_twin_of
  obtain ⟨B, hB, hdiv⟩ := divisors_uniform_power
  intro ε hε
  have hlim : Tendsto (fun X : ℕ => (2 * K * B) * (X : ℝ) ^ (-(1 / 24 : ℝ))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 24)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def, mul_zero] using h.const_mul (2 * K * B)
  filter_upwards [eventually_ge_atTop 8, hlim.eventually_le_const hε] with X hX hlim'
  intro n hn hnX he
  have hX0 : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ := cutoff_power_lower hX
  have hRpow : 0 < (Q₀ X : ℝ) ^ (1 / 4 : ℝ) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr hQ.1) _
  calc
    _ ≤ K * (n.divisors.card : ℝ) / (Q₀ X : ℝ) ^ (1 / 4 : ℝ) := htail n (Q₀ X) hn he hQ.1
    _ ≤ K * (B * (X : ℝ) ^ (1 / 24 : ℝ)) / (Q₀ X : ℝ) ^ (1 / 4 : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hdiv X n hn hnX) hK) hRpow.le
    _ ≤ K * (B * (X : ℝ) ^ (1 / 24 : ℝ)) / ((X : ℝ) ^ (1 / 12 : ℝ) / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hQ.2
    _ = (2 * K * B) * (X : ℝ) ^ (-(1 / 24 : ℝ)) := by
      have hratio : (X : ℝ) ^ (1 / 24 : ℝ) / (X : ℝ) ^ (1 / 12 : ℝ) =
          (X : ℝ) ^ (-(1 / 24 : ℝ)) := by
        rw [← Real.rpow_sub hX0]
        norm_num
      rw [← hratio]
      ring
    _ ≤ ε := hlim'

set_option maxHeartbeats 4000000 in
theorem lk_arithmetic_of : lk_arithmetic :=
  ⟨fun _ hn _ => localMass_eq_shiftFactor hn.ne',
    ⟨Real.exp 1, Real.exp_pos _, fun t _ => hWeight_prefix_le t⟩,
    singularTrunc_eventually⟩

end
end Goldbach

end

section

namespace GoldbachFivePower.Progression
open Finset

set_option maxHeartbeats 4000000 in
theorem positive_terms (q a n : ℕ) :
    (∑ k ∈ (Icc 1 n).filter (fun k => k ≡ a [MOD q]), ArithmeticFunction.vonMangoldt k) =
      ∑ k ∈ (range (n + 1)).filter (fun k => k % q = a % q), ArithmeticFunction.vonMangoldt k := by
  apply sum_subset
  · intro k hk
    obtain ⟨hi, ha⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨mem_range.mpr (by have := (mem_Icc.mp hi).2; omega), ha⟩
  · intro k hk hnot
    obtain ⟨hr, ha⟩ := mem_filter.mp hk
    have hr' := mem_range.mp hr
    have hk0 : k = 0 := by
      by_contra h
      apply hnot
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ha⟩
    simp [hk0]

set_option maxHeartbeats 4000000 in
noncomputable def errorScale (q : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt x * Real.log (2 * (q : ℝ) * x) ^ 2

set_option maxHeartbeats 4000000 in
theorem log_lower {q : ℕ} (hq : (1 : ℝ) ≤ q) {x : ℝ} (hx : 2 ≤ x) :
    1 ≤ Real.log (2 * (q : ℝ) * x) := by
  have h4 : 1 ≤ Real.log 4 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_gt_d9]
  apply h4.trans (Real.log_le_log (by norm_num) ?_)
  have h := mul_le_mul_of_nonneg_right hq (show 0 ≤ x by linarith)
  nlinarith only [hx, h]

set_option maxHeartbeats 4000000 in
theorem scale_mono {q : ℕ} (hq : (1 : ℝ) ≤ q) {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    errorScale q x ≤ errorScale q y := by
  have hlogX := log_lower hq hx
  have hlogY := log_lower hq (hx.trans hxy)
  have hpos : 0 < 2 * (q : ℝ) * x :=
    mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  have hlog := Real.log_le_log hpos (mul_le_mul_of_nonneg_left hxy (by positivity))
  exact mul_le_mul (Real.sqrt_le_sqrt hxy) ((sq_le_sq₀ (by linarith) (by linarith)).2 hlog)
    (sq_nonneg _) (Real.sqrt_nonneg _)

set_option maxHeartbeats 4000000 in
theorem scale_one {q : ℕ} (hq : (1 : ℝ) ≤ q) {u : ℝ} (hu : 2 ≤ u) : 1 ≤ errorScale q u := by
  have hs : 1 ≤ Real.sqrt u := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ u by linarith)
  have hl := log_lower hq hu
  change 1 ≤ Real.sqrt u * Real.log (2 * (q : ℝ) * u) ^ 2
  calc 1 = 1 * (1 : ℝ) ^ 2 := by norm_num
       _ ≤ _ := mul_le_mul hs ((sq_le_sq₀ zero_le_one (by linarith)).2 hl) (by norm_num) (by positivity)

set_option maxHeartbeats 4000000 in
theorem real_endpoint_of_grh
    (grh : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q] (a : ℕ), a.Coprime q → ∀ u : ℝ, 2 ≤ u →
      |(∑ k ∈ (Icc 1 ⌊u⌋₊).filter (fun k => k ≡ a [MOD q]), ArithmeticFunction.vonMangoldt k) -
        u / q.totient| ≤ K * Real.sqrt u * Real.log (2 * q * u) ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := Conjectures.Goldbach.GrhProgressionError grh
  refine ⟨C + 1, by positivity, ?_⟩
  intro q _ a ha u hu
  let n := ⌊u⌋₊
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hn : 2 ≤ n := (Nat.le_floor_iff (by linarith : 0 ≤ u)).2 (by simpa using hu)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hfloor : (n : ℝ) ≤ u := Nat.floor_le (by linarith)
  have hun : u < (n : ℝ) + 1 := Nat.lt_floor_add_one u
  have hphi : 1 ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have herr : |(n : ℝ) / q.totient - u / q.totient| ≤ 1 := by
    rw [← sub_div, abs_div, abs_of_nonpos (sub_nonpos.mpr hfloor), abs_of_pos (by linarith : 0 < (q.totient : ℝ))]
    apply (div_le_iff₀ (by linarith)).2
    linarith
  rw [positive_terms]
  let S := ∑ k ∈ (range (n + 1)).filter (fun k => k % q = a % q), ArithmeticFunction.vonMangoldt k
  have hnat : |S - (n : ℝ) / q.totient| ≤ C * errorScale q n := by
    simpa only [errorScale, ← mul_assoc] using hbound q a n hq ha hn
  have hinc := mul_le_mul_of_nonneg_left (scale_mono hq' hn' hfloor) hC.le
  have hone := scale_one hq' hu
  calc |S - u / q.totient| ≤ |S - (n : ℝ) / q.totient| + |(n : ℝ) / q.totient - u / q.totient| :=
         abs_sub_le _ _ _
       _ ≤ C * errorScale q n + 1 := add_le_add hnat herr
       _ ≤ (C + 1) * errorScale q u := by linarith only [hinc, hone]
       _ = _ := by unfold errorScale; ring

end GoldbachFivePower.Progression

end

section

namespace GoldbachBridge.GRHTransfer
open Finset

set_option maxHeartbeats 4000000 in
theorem vonMangoldt_progression_bound (hGRH : DirichletLZerosOnLine) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q] (a : ℕ), a.Coprime q → ∀ u : ℝ, 2 ≤ u →
      |(∑ n ∈ (Icc 1 ⌊u⌋₊).filter (fun n => n ≡ a [MOD q]), ArithmeticFunction.vonMangoldt n)
        - u / q.totient| ≤ K * Real.sqrt u * Real.log (2 * q * u) ^ 2 :=
  GoldbachFivePower.Progression.real_endpoint_of_grh hGRH

end GoldbachBridge.GRHTransfer

end

end RoughShiftExceptionalLibrary
