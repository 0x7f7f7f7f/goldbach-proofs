import Mathlib
import Conjectures.TriangleLogSaving.Dg03
import Conjectures.TriangleLogSaving.Pf09.SieveCore
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradov.AnalyticNumberTheory.PrimeDistribution.Chebyshev

open Finset Filter MeasureTheory
open scoped Classical Topology

namespace Ed03

noncomputable section

lemma choose_trunc_one (K : ℕ) (hK : 1 ≤ K) :
    (∑ j ∈ Finset.range K, (-1 : ℝ)^j * (Nat.choose 0 j : ℝ)) = 1 := by
  have h1 : (∑ j ∈ Finset.range K, (-1 : ℝ)^j * (Nat.choose 0 j : ℝ))
      = ∑ j ∈ ({0} : Finset ℕ), (-1 : ℝ)^j * (Nat.choose 0 j : ℝ) := by
    symm
    apply Finset.sum_subset (by
      intro x hx
      rw [Finset.mem_singleton] at hx
      subst hx
      exact Finset.mem_range.mpr hK)
    intro j hj hne
    have hj0 : j ≠ 0 := by simpa using hne
    have hz : Nat.choose 0 j = 0 := Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj0)
    simp [hz]
  rw [h1]; simp

lemma choose_trunc (m K : ℕ) (hK : 1 ≤ K) (hm : 1 ≤ m) :
    (∑ j ∈ Finset.range K, (-1 : ℝ)^j * (Nat.choose (m-1) j : ℝ))
      + (-1 : ℝ)^K * (if 2 ≤ m then (Nat.choose (m-2) (K-1) : ℝ) else 0)
      = if m = 1 then 1 else 0 := by
  rcases eq_or_lt_of_le hm with h1 | hm2
  · subst h1
    have hsum := choose_trunc_one K hK
    have h2 : ¬ (2 ≤ 1) := by omega
    rw [hsum, if_neg h2]
    simp
  · have h2 : 2 ≤ m := hm2
    have hm1 : ¬ (m = 1) := by omega
    rw [if_pos h2, if_neg hm1]
    obtain ⟨r, rfl⟩ : ∃ r, K = r + 1 := ⟨K-1, by omega⟩
    have hsum := Int.alternating_sum_range_choose_eq_choose (n := m-2) (m := r)
    have hZ := congrArg (fun t : ℤ => (t : ℝ)) hsum
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast] at hZ
    have hm' : m - 2 + 1 = m - 1 := by omega
    rw [hm'] at hZ
    rw [show r + 1 - 1 = r from by omega, hZ]
    have hsign : (-1 : ℝ)^r * (Nat.choose (m - 2) r : ℝ)
        + (-1 : ℝ)^(r+1) * (Nat.choose (m - 2) r : ℝ) = 0 := by
      rw [pow_succ]; ring
    rw [hsign]

lemma D_eq_choose (j n : ℕ) : Dg03.D j n = (j.factorial : ℝ) * (Nat.choose n j : ℝ) := by
  induction j with
  | zero => simp [Dg03.D_zero]
  | succ j ih =>
      have hsucc : Dg03.D (j+1) n = ((n : ℝ) - j) * Dg03.D j n := by
        unfold Dg03.D
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.val_last, Fin.val_castSucc]
        ring
      rw [hsucc, ih]
      rcases le_or_gt j n with h | h
      · have hcast : (n : ℝ) - j = ((n - j : ℕ) : ℝ) := by rw [Nat.cast_sub h]
        rw [hcast]
        have hc := Nat.choose_succ_right_eq n j
        have hc' : (Nat.choose n (j+1) : ℝ) * ((j : ℝ) + 1) = (Nat.choose n j : ℝ) * ((n - j : ℕ) : ℝ) := by
          have h2 := congrArg (fun t : ℕ => (t : ℝ)) hc
          simpa using h2
        have hfac : ((j + 1).factorial : ℝ) = ((j : ℝ) + 1) * (j.factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        rw [hfac]
        calc ((n - j : ℕ) : ℝ) * ((j.factorial : ℝ) * (Nat.choose n j : ℝ))
            = (j.factorial : ℝ) * ((Nat.choose n j : ℝ) * ((n - j : ℕ) : ℝ)) := by ring
          _ = (j.factorial : ℝ) * (((j : ℝ) + 1) * (Nat.choose n (j+1) : ℝ)) := by rw [← hc']; ring
          _ = ((j : ℝ) + 1) * (j.factorial : ℝ) * (Nat.choose n (j+1) : ℝ) := by ring
      · have h0 : Nat.choose n j = 0 := Nat.choose_eq_zero_of_lt h
        have h1 : Nat.choose n (j+1) = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt h)
        rw [h0, h1]; simp

open LixiangAnalyticNumberTheory.PrimeDistribution in
lemma integral_mertens_rem_le (x : ℝ) (hx : 2 ≤ x) :
    |∫ t in Set.Ioi x, mertensOneRem t / (t * Real.log t ^ 2)|
      ≤ mertensOneBound / Real.log x := by
  have hB : 0 < mertensOneBound := mertensOneBound_pos
  have hx1 : 1 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hderiv : ∀ t ∈ Set.Ici x,
      HasDerivAt (fun u : ℝ => -(Real.log u)⁻¹) ((t * Real.log t ^ 2)⁻¹) t := by
    intro t ht
    have ht1 : 1 < t := lt_of_lt_of_le one_lt_two (hx.trans ht)
    have ht0 : t ≠ 0 := (zero_lt_one.trans ht1).ne'
    have hlog : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    convert ((Real.hasDerivAt_log ht0).inv hlog).neg using 1
    field_simp [ht0, hlog]
  have hpos : ∀ t ∈ Set.Ioi x, 0 ≤ (t * Real.log t ^ 2)⁻¹ := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_two (hx.trans ht.le)
    positivity
  have hlim : Tendsto (fun t : ℝ => -(Real.log t)⁻¹) atTop (𝓝 0) := by
    have hinv : Tendsto (fun t : ℝ => (Real.log t)⁻¹) atTop (𝓝 0) :=
      Real.tendsto_log_atTop.inv_tendsto_atTop
    simpa only [neg_zero] using hinv.neg
  have hg_int : IntegrableOn (fun t : ℝ => ((t * Real.log t ^ 2)⁻¹)) (Set.Ioi x) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hpos hlim
  have hg_val : ∫ t in Set.Ioi x, (t * Real.log t ^ 2)⁻¹ = (Real.log x)⁻¹ := by
    simpa using integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos hlim
  have hf_int : IntegrableOn (fun t : ℝ => mertensOneRem t / (t * Real.log t ^ 2)) (Set.Ioi x) :=
    (integrableOn_mertensOneRem_div).mono_set (Set.Ioi_subset_Ioi hx)
  have hle : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioi x)),
      ‖mertensOneRem t / (t * Real.log t ^ 2)‖ ≤ mertensOneBound * (t * Real.log t ^ 2)⁻¹ := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : x < t := ht
    have ht1 : 1 ≤ t := le_of_lt (lt_trans hx1 ht0)
    have hlogpos : 0 < Real.log t := Real.log_pos (lt_trans hx1 ht0)
    have hden : 0 < t * Real.log t ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (abs_mertensOneRem_le ht1) (inv_nonneg.mpr hden.le)
  calc |∫ t in Set.Ioi x, mertensOneRem t / (t * Real.log t ^ 2)|
      ≤ ∫ t in Set.Ioi x, ‖mertensOneRem t / (t * Real.log t ^ 2)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t in Set.Ioi x, mertensOneBound * (t * Real.log t ^ 2)⁻¹ :=
        integral_mono_ae hf_int.norm (hg_int.const_mul mertensOneBound) hle
    _ = mertensOneBound * ∫ t in Set.Ioi x, (t * Real.log t ^ 2)⁻¹ := integral_const_mul _ _
    _ = mertensOneBound / Real.log x := by rw [hg_val, div_eq_mul_inv]

open LixiangAnalyticNumberTheory.PrimeDistribution in
lemma mertens_sum_abs_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℕ, 3 ≤ y →
      |(∑ p ∈ y.primesLE, (1 : ℝ)/(p : ℝ)) - Real.log (Real.log y)| ≤ C := by
  refine ⟨|meisselMertensConstant| + 2 * mertensOneBound + 1, ?_, fun y hy => ?_⟩
  have hpos : (0:ℝ) < |meisselMertensConstant| + 2 * mertensOneBound + 1 := by
    have := abs_nonneg meisselMertensConstant
    linarith [mertensOneBound_pos]
  exact hpos
  have hyR : (2:ℝ) ≤ (y:ℝ) := by exact_mod_cast (show 2 ≤ y by omega)
  have hy3 : (3:ℝ) ≤ (y:ℝ) := by exact_mod_cast hy
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  have hlog1 : (1:ℝ) ≤ Real.log y := by
    have h3 : (1:ℝ) ≤ Real.log 3 := by
      rw [← Real.log_exp 1]
      apply Real.log_le_log (Real.exp_pos 1)
      have := Real.exp_one_lt_d9
      linarith
    exact h3.trans (Real.log_le_log (by norm_num) hy3)
  have h := sum_inv_primes_eq_abel (x := (y:ℝ)) hyR
  rw [Nat.floor_natCast] at h
  have hrem : |mertensOneRem (y:ℝ) / Real.log y| ≤ mertensOneBound := by
    rw [abs_div, abs_of_pos hlogy]
    calc |mertensOneRem (y:ℝ)| / Real.log y
        ≤ mertensOneBound / Real.log y := div_le_div_of_nonneg_right (abs_mertensOneRem_le (by linarith)) hlogy.le
      _ ≤ mertensOneBound := div_le_self (le_of_lt mertensOneBound_pos) hlog1
  have hint := integral_mertens_rem_le (y:ℝ) hyR
  have htri : |meisselMertensConstant + mertensOneRem (y:ℝ) / Real.log y
        - ∫ t in Set.Ioi (y:ℝ), mertensOneRem t / (t * Real.log t ^ 2)|
      ≤ |meisselMertensConstant| + 2 * mertensOneBound := by
    have h1 : |meisselMertensConstant + mertensOneRem (y:ℝ) / Real.log y|
        ≤ |meisselMertensConstant| + |mertensOneRem (y:ℝ) / Real.log y| := abs_add_le _ _
    have h2 : |meisselMertensConstant + mertensOneRem (y:ℝ) / Real.log y
          - ∫ t in Set.Ioi (y:ℝ), mertensOneRem t / (t * Real.log t ^ 2)|
        ≤ |meisselMertensConstant + mertensOneRem (y:ℝ) / Real.log y|
          + |∫ t in Set.Ioi (y:ℝ), mertensOneRem t / (t * Real.log t ^ 2)| := by
      simpa [sub_eq_add_neg] using
        abs_add_le (meisselMertensConstant + mertensOneRem (y:ℝ) / Real.log y)
          (-(∫ t in Set.Ioi (y:ℝ), mertensOneRem t / (t * Real.log t ^ 2)))
    have hint' : |∫ t in Set.Ioi (y:ℝ), mertensOneRem t / (t * Real.log t ^ 2)|
        ≤ mertensOneBound := hint.trans (div_le_self (le_of_lt mertensOneBound_pos) hlog1)
    linarith [h1, h2, hrem, hint']
  have h' : (∑ p ∈ y.primesLE, (1:ℝ)/(p:ℝ)) = ∑ p ∈ y.primesLE, ((p:ℝ))⁻¹ :=
    Finset.sum_congr rfl (fun p _ => one_div _)
  rw [h', h]
  have hrearr : Real.log (Real.log y) + meisselMertensConstant
        + mertensOneRem (y:ℝ) / Real.log y
        - (∫ t in Set.Ioi (y:ℝ), mertensOneRem t / (t * Real.log t ^ 2))
      - Real.log (Real.log y)
      = meisselMertensConstant + mertensOneRem (y:ℝ) / Real.log y
        - (∫ t in Set.Ioi (y:ℝ), mertensOneRem t / (t * Real.log t ^ 2)) := by
    rw [show Real.log (Real.log y) + meisselMertensConstant
        + mertensOneRem (y:ℝ) / Real.log y
        - (∫ t in Set.Ioi (y:ℝ), mertensOneRem t / (t * Real.log t ^ 2))
        = Real.log (Real.log y) + (meisselMertensConstant + mertensOneRem (y:ℝ) / Real.log y
        - (∫ t in Set.Ioi (y:ℝ), mertensOneRem t / (t * Real.log t ^ 2))) from by
      rw [add_sub_assoc, add_assoc, add_sub_assoc]]
    exact add_sub_cancel_left _ _
  rw [hrearr]
  linarith [htri]

lemma mertens_prod_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℕ, 3 ≤ y →
      (∏ p ∈ y.primesLE, (1 - (1:ℝ)/(p:ℝ))) ≤ C / Real.log y := by
  obtain ⟨C, hC, hsum⟩ := mertens_sum_abs_bound
  refine ⟨Real.exp C, Real.exp_pos C, fun y hy => ?_⟩
  have hy3 : (3:ℝ) ≤ (y:ℝ) := by exact_mod_cast hy
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  have hlog1 : (1:ℝ) ≤ Real.log y := by
    have h3 : (1:ℝ) ≤ Real.log 3 := by
      rw [← Real.log_exp 1]
      apply Real.log_le_log (Real.exp_pos 1)
      have := Real.exp_one_lt_d9
      linarith
    exact h3.trans (Real.log_le_log (by norm_num) hy3)
  have hpos : ∀ p ∈ y.primesLE, 0 < 1 - (1:ℝ)/(p:ℝ) := by
    intro p hp
    obtain ⟨hpy, hpp⟩ := Nat.mem_primesLE.mp hp
    have hp2 : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast hpp.two_le
    have hle : (1:ℝ)/(p:ℝ) ≤ 1/2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hprodpos : 0 < ∏ p ∈ y.primesLE, (1 - (1:ℝ)/(p:ℝ)) := Finset.prod_pos hpos
  have hlog_eq : Real.log (∏ p ∈ y.primesLE, (1 - (1:ℝ)/(p:ℝ)))
      = ∑ p ∈ y.primesLE, Real.log (1 - (1:ℝ)/(p:ℝ)) :=
    Real.log_prod (fun p hp => ne_of_gt (hpos p hp))
  have hle : ∑ p ∈ y.primesLE, Real.log (1 - (1:ℝ)/(p:ℝ))
      ≤ - ∑ p ∈ y.primesLE, (1:ℝ)/(p:ℝ) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro p hp
    have h1 := Real.log_le_sub_one_of_pos (hpos p hp)
    linarith
  have hlow := (abs_le.mp (hsum y hy)).1
  have hfinal : Real.log (∏ p ∈ y.primesLE, (1 - (1:ℝ)/(p:ℝ)))
      ≤ - Real.log (Real.log y) + C := by
    rw [hlog_eq]; linarith [hle, hlow]
  have hexp := Real.exp_le_exp.mpr hfinal
  rw [Real.exp_log hprodpos, Real.exp_add, Real.exp_neg, Real.exp_log hlogy] at hexp
  calc ∏ p ∈ y.primesLE, (1 - (1:ℝ)/(p:ℝ))
      ≤ (Real.log y)⁻¹ * Real.exp C := hexp
    _ = Real.exp C / Real.log y := by ring

end

lemma prod_le_one_of_nonneg_le_one {s : Finset ℕ} {f : ℕ → ℝ}
    (h : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have h1 := h a (Finset.mem_insert_self a s)
      have h2 : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1 := fun i hi => h i (Finset.mem_insert_of_mem hi)
      have h3 := ih h2
      have h4 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg (fun i hi => (h2 i hi).1)
      nlinarith [h1.1, h1.2, h3, h4]

lemma dens_formula {N p : ℕ} (hp : p.Prime) (hN : 0 < N) :
    Pf09.dens {0, N} p = (if p ∣ N then (1:ℝ) else 2) / (p:ℝ) := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : Fact p.Prime := ⟨hp⟩
  have h0N : (0:ℕ) ≠ N := by omega
  have hpoly : ∀ x : ZMod p, (∏ a ∈ ({0, N} : Finset ℕ), (x - (a : ZMod p)))
      = x * (x - (N : ZMod p)) := by
    intro x
    rw [Finset.prod_pair h0N]
    simp
  have hfilt : (Finset.univ.filter (fun x : ZMod p =>
        (∏ a ∈ ({0, N} : Finset ℕ), (x - (a : ZMod p))) = 0))
      = {0, (N : ZMod p)} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpoly,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      rcases mul_eq_zero.mp hx with h | h
      · left; simpa using h
      · right; exact sub_eq_zero.mp h
    · rintro (rfl | rfl)
      · simp
      · simp
  rw [Pf09.dens_val, Pf09.roots_card, hfilt]
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  by_cases hdvd : p ∣ N
  · have hNz : (N : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff N p).mpr hdvd
    rw [if_pos hdvd, hNz]
    simp
  · rw [if_neg hdvd]
    have hNz : (N : ZMod p) ≠ 0 := fun h => hdvd ((ZMod.natCast_eq_zero_iff N p).mp h)
    have hcard : ({0, (N : ZMod p)} : Finset (ZMod p)).card = 2 := by
      rw [Finset.card_pair_eq_two_iff]
      exact Ne.symm hNz
    rw [hcard]
    norm_num

lemma dens_pos {N p : ℕ} (hp : p.Prime) (hN : 0 < N) :
    0 < Pf09.dens {0, N} p := by
  rw [dens_formula hp hN]
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hpos : (0:ℝ) < (if p ∣ N then (1:ℝ) else 2) := by split_ifs <;> norm_num
  exact div_pos hpos hp0

lemma dens_le_two_div {N p : ℕ} (hp : p.Prime) (hN : 0 < N) :
    Pf09.dens {0, N} p ≤ 2 / (p:ℝ) := by
  rw [dens_formula hp hN]
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hle : (if p ∣ N then (1:ℝ) else 2) ≤ 2 := by split_ifs <;> norm_num
  exact div_le_div_of_nonneg_right hle hp0.le

lemma dens_lt_one {N p : ℕ} (hp : p.Prime) (hN : 0 < N) (h3 : 3 ≤ p) :
    Pf09.dens {0, N} p < 1 := by
  have h := dens_le_two_div hp hN
  have hp3 : (3:ℝ) ≤ p := by exact_mod_cast h3
  have hlt : 2 / (p:ℝ) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  linarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma card_J_eventually :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
      (((Finset.Icc 1 (N-1)).filter fun x =>
         N ≤ 3*x ∧ 3*x ≤ 2*N ∧ Dg03.rough N x ∧ Dg03.rough N (N-x)).card : ℝ)
        ≤ C * ((N:ℝ)/Nat.totient N) * ((N:ℝ)/(Real.log N)^2) := by
  obtain ⟨Cpr, hCprpos, hPr⟩ := mertens_prod_upper
  refine ⟨32 * Cpr^2 * 1600^2 + 1, by positivity, ?_⟩
  have hev : ∀ᶠ N : ℕ in Filter.atTop, 2^2000 ≤ N := eventually_ge_atTop _
  filter_upwards [hev] with N hNbig
  have hNpos : 0 < N := by
    have h1 : (0:ℕ) < 2^2000 := by positivity
    omega
  have hlogN : 2000 ≤ Nat.log 2 N :=
    (Nat.le_log_iff_pow_le Nat.one_lt_two (by omega : N ≠ 0)).mpr hNbig
  set k := Nat.log 2 N / 400 with hk
  set y := 2 ^ k with hy
  have hk5 : 5 ≤ k := by omega
  have hy3 : 3 ≤ y := by
    calc (3:ℕ) ≤ 2^2 := by norm_num
      _ ≤ 2^k := Nat.pow_le_pow_right (by norm_num) (by omega : 2 ≤ k)
      _ = y := rfl
  have hypos : 0 < y := by positivity
  have hy400 : y ^ 400 ≤ N := by
    rw [hy, ← pow_mul]
    refine le_trans (Nat.pow_le_pow_right (by norm_num) ?_) (Nat.pow_log_le_self 2 (by omega : N ≠ 0))
    calc k * 400 = (Nat.log 2 N / 400) * 400 := by rw [hk]
      _ ≤ Nat.log 2 N := Nat.div_mul_le_self _ _
  have hy3N : y ^ 3 ≤ N := by
    calc y^3 ≤ y^400 := Nat.pow_le_pow_right hypos (by norm_num)
      _ ≤ N := hy400
  have hy240 : y ^ 240 ≤ N := by
    rw [hy, ← pow_mul]
    refine le_trans (Nat.pow_le_pow_right (by norm_num) ?_) (Nat.pow_log_le_self 2 (by omega : N ≠ 0))
    calc k * 240 ≤ k * 400 := Nat.mul_le_mul_left k (by norm_num)
      _ = (Nat.log 2 N / 400) * 400 := by rw [hk]
      _ ≤ Nat.log 2 N := Nat.div_mul_le_self _ _
  -- log estimates
  have hlog2pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega : N ≠ 0)
  have hLt : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self one_lt_two N
  have hL' : ((2:ℝ) ^ (Nat.log 2 N)) ≤ (N:ℝ) := by exact_mod_cast hL
  have hLt' : (N:ℝ) < (2:ℝ) ^ (Nat.log 2 N + 1) := by exact_mod_cast hLt
  have hlog_le : Real.log N ≤ ((Nat.log 2 N : ℝ) + 1) * Real.log 2 := by
    calc Real.log N ≤ Real.log ((2:ℝ) ^ (Nat.log 2 N + 1)) :=
          Real.log_le_log (by positivity) hLt'.le
      _ = ((Nat.log 2 N + 1 : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
      _ = ((Nat.log 2 N : ℝ) + 1) * Real.log 2 := by push_cast; ring
  have hlog_ge : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log N := by
    calc (Nat.log 2 N : ℝ) * Real.log 2 = Real.log ((2:ℝ) ^ (Nat.log 2 N)) := by
          rw [Real.log_pow]
      _ ≤ Real.log N := Real.log_le_log (by positivity) hL'
  have hlogy_ge : Real.log N / 1600 ≤ Real.log y := by
    have hk_ge : (Nat.log 2 N : ℝ) / 800 ≤ (k : ℝ) := by
      have h1 : (Nat.log 2 N : ℝ) ≤ 400 * ((k:ℝ) + 1) := by
        have hdm := Nat.div_add_mod (Nat.log 2 N) 400
        have hmod := Nat.mod_lt (Nat.log 2 N) (by norm_num : 0 < 400)
        have hle : Nat.log 2 N ≤ (Nat.log 2 N / 400) * 400 + 399 := by omega
        have hcast : (Nat.log 2 N : ℝ) ≤ (((Nat.log 2 N / 400) * 400 + 399 : ℕ) : ℝ) := by
          exact_mod_cast hle
        rw [← hk] at hcast
        push_cast at hcast
        linarith
      have hk1 : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      linarith
    have hge1 : (1:ℝ) ≤ (Nat.log 2 N : ℝ) := by exact_mod_cast (by omega : 1 ≤ Nat.log 2 N)
    have hLe : Real.log N ≤ 2 * (Nat.log 2 N : ℝ) * Real.log 2 := by nlinarith [hlog_le, hge1, hlog2pos]
    have hprod : (Nat.log 2 N : ℝ) * Real.log 2 / 800 ≤ (k : ℝ) * Real.log 2 := by
      have := mul_le_mul_of_nonneg_right hk_ge (le_of_lt hlog2pos)
      linarith
    have hyR : (y:ℝ) = (2:ℝ)^k := by rw [hy]; push_cast; ring
    rw [hyR, Real.log_pow]
    linarith
  have hlog_sq_le_sqrt : (Real.log N)^2 ≤ Real.sqrt N := by
    have hN0 : (0:ℝ) ≤ (N:ℝ) := by positivity
    have hlogN_nn : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    have h1 : Real.log N ≤ 8 * (N:ℝ)^((1:ℝ)/8) := by
      have h := Real.log_le_rpow_div (x := (N:ℝ)) hN0 (by norm_num : (0:ℝ) < (1:ℝ)/8)
      have hdiv : (N:ℝ)^((1:ℝ)/8) / ((1:ℝ)/8) = 8 * (N:ℝ)^((1:ℝ)/8) := by ring
      linarith
    have hr8 : ((N:ℝ)^((1:ℝ)/8))^2 = (N:ℝ)^((1:ℝ)/4) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0]
      norm_num
    have h2 : (Real.log N)^2 ≤ 64 * (N:ℝ)^((1:ℝ)/4) := by
      have hsq : (Real.log N)^2 ≤ (8 * (N:ℝ)^((1:ℝ)/8))^2 := by
        have h8nn : (0:ℝ) ≤ 8 * (N:ℝ)^((1:ℝ)/8) := by positivity
        nlinarith [h1, hlogN_nn]
      calc (Real.log N)^2 ≤ (8 * (N:ℝ)^((1:ℝ)/8))^2 := hsq
        _ = 64 * (N:ℝ)^((1:ℝ)/4) := by rw [mul_pow, hr8]; norm_num
    have h64 : (64:ℝ) ≤ (N:ℝ)^((1:ℝ)/4) := by
      have hN64 : (64:ℝ)^4 ≤ (N:ℝ) := by
        have h1 : (2:ℕ)^24 ≤ N :=
          le_trans (Nat.pow_le_pow_right (by norm_num) (by norm_num : 24 ≤ 2000)) hNbig
        have h2 : ((2:ℝ)^24) ≤ (N:ℝ) := by exact_mod_cast h1
        have h3 : (64:ℝ)^4 = (2:ℝ)^24 := by norm_num
        rw [h3]; exact h2
      calc (64:ℝ) = ((64:ℝ)^4)^((1:ℝ)/4) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
        _ ≤ (N:ℝ)^((1:ℝ)/4) := Real.rpow_le_rpow (by positivity) hN64 (by norm_num)
    have h3 : 64 * (N:ℝ)^((1:ℝ)/4) ≤ (N:ℝ)^((1:ℝ)/4) * (N:ℝ)^((1:ℝ)/4) := by
      have := mul_le_mul_of_nonneg_right h64 (by positivity : (0:ℝ) ≤ (N:ℝ)^((1:ℝ)/4))
      linarith
    have h4 : (N:ℝ)^((1:ℝ)/4) * (N:ℝ)^((1:ℝ)/4) = Real.sqrt N := by
      rw [← Real.rpow_add (by positivity : (0:ℝ) < (N:ℝ))]
      have : ((1:ℝ)/4 + 1/4) = 1/2 := by norm_num
      rw [this, Real.sqrt_eq_rpow]
    linarith
  have hy120 : (y:ℝ)^120 ≤ (N:ℝ)/(Real.log N)^2 := by
    have h240' : ((y:ℝ)^240) ≤ (N:ℝ) := by exact_mod_cast hy240
    have hsq : ((y:ℝ)^120)^2 ≤ (N:ℝ) := by
      calc ((y:ℝ)^120)^2 = (y:ℝ)^(120*2) := by rw [pow_mul]
        _ = (y:ℝ)^240 := by norm_num
        _ ≤ (N:ℝ) := h240'
    have hsqrt : (y:ℝ)^120 ≤ Real.sqrt N := by
      have h0 : (0:ℝ) ≤ (y:ℝ)^120 := by positivity
      have := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq h0] at this
    have hlogpos : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    have hdiv : Real.sqrt N ≤ (N:ℝ)/(Real.log N)^2 := by
      rw [le_div_iff₀ (by positivity)]
      calc Real.sqrt N * (Real.log N)^2 ≤ Real.sqrt N * Real.sqrt N := by
            exact mul_le_mul_of_nonneg_left hlog_sq_le_sqrt (Real.sqrt_nonneg _)
        _ = N := Real.mul_self_sqrt (by positivity)
    linarith
  -- the sieve
  set P := ∏ p ∈ (y.primesLE.erase 2), p with hPdef
  have hPpos : 0 < P := Finset.prod_pos (fun p hp =>
    (Nat.mem_primesLE.mp (Finset.mem_of_mem_erase hp)).2.pos)
  have hPne : P ≠ 0 := hPpos.ne'
  have hpfP : P.primeFactors = y.primesLE.erase 2 :=
    Nat.primeFactors_prod (fun p hp => (Nat.mem_primesLE.mp (Finset.mem_of_mem_erase hp)).2)
  have hsqP : Squarefree P := by
    have h := Nat.squarefree_prod_primeFactors P
    rw [hpfP, ← hPdef] at h
    exact h
  have hnu_pos : ∀ p : ℕ, p.Prime → p ∣ P → 0 < Pf09.dens {0, N} p :=
    fun p hp _ => dens_pos hp hNpos
  have hnu_lt : ∀ p : ℕ, p.Prime → p ∣ P → Pf09.dens {0, N} p < 1 := by
    intro p hp hd
    have hmem : p ∈ y.primesLE.erase 2 := hpfP ▸ Nat.mem_primeFactors.mpr ⟨hp, hd, hPne⟩
    have hpne2 : p ≠ 2 := (Finset.mem_erase.mp hmem).1
    have h3 : 3 ≤ p := by have := hp.two_le; omega
    exact dens_lt_one hp hNpos h3
  let s : BoundingSieve := Pf09.imageSieve (Finset.range (N+1)) (Pf09.poly {0, N}) P hsqP
    (Pf09.dens {0, N}) (Pf09.dens_mul {0, N}) hnu_pos hnu_lt
  have hJsub : (Finset.Icc 1 (N-1)).filter (fun x =>
        N ≤ 3*x ∧ 3*x ≤ 2*N ∧ Dg03.rough N x ∧ Dg03.rough N (N-x))
      ⊆ (Finset.range (N+1)).filter (fun x => P.Coprime (Pf09.poly {0, N} x)) := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    obtain ⟨hxI, h1, h2, h3, h4⟩ := hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.mp hxI
    constructor
    · rw [Finset.mem_range]; omega
    · rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      have hpP : p ∣ P := hpd.trans (Nat.gcd_dvd_left _ _)
      have hppoly : p ∣ Pf09.poly {0, N} x := hpd.trans (Nat.gcd_dvd_right _ _)
      have hmem : p ∈ y.primesLE.erase 2 := hpfP ▸ Nat.mem_primeFactors.mpr ⟨hp, hpP, hPne⟩
      have hpy : p ≤ y := (Nat.mem_primesLE.mp (Finset.mem_of_mem_erase hmem)).1
      have hp3 : p ^ 3 ≤ N := le_trans (Nat.pow_le_pow_left hpy 3) hy3N
      have hpN : p ≤ N := by
        calc p ≤ y := hpy
          _ ≤ y^3 := Nat.le_self_pow (by norm_num) y
          _ ≤ N := hy3N
      have hpI : p ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨hp.two_le, hpN⟩
      have hnx1 : ¬ p ∣ x := h3 p hpI hp hp3
      have hnx2 : ¬ p ∣ N - x := h4 p hpI hp hp3
      have hpoly : Pf09.poly {0, N} x = x * (N - x) := by
        unfold Pf09.poly
        rw [Finset.prod_pair (by omega : (0:ℕ) ≠ N)]
        simp only [Nat.cast_zero, sub_zero]
        have h2' : ((x : ℤ) - (N : ℤ)) = -(((N - x : ℕ) : ℤ)) := by
          omega
        rw [h2', Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_neg, Int.natAbs_natCast]
      rw [hpoly] at hppoly
      rcases hp.dvd_mul.mp hppoly with h' | h'
      · exact hnx1 h'
      · exact hnx2 h'
  have htot : s.totalMass = ((N:ℝ) + 1) := by
    change (((Finset.range (N+1)).card : ℕ) : ℝ) = _
    rw [Finset.card_range]; push_cast; ring
  have hrem : ∀ d ∈ P.divisors, |s.rem d| ≤ (d:ℝ) := by
    intro d hd
    have hdvd : d ∣ P := Nat.dvd_of_mem_divisors hd
    have hdne : d ≠ 0 := fun h => hPne (by rw [h] at hdvd; exact zero_dvd_iff.mp hdvd)
    have hms : s.multSum d =
        ((((Finset.range (N+1)).filter (fun x => d ∣ Pf09.poly {0, N} x)).card : ℕ) : ℝ) := by
      have h := Pf09.imageSieve_multSum (A := Finset.range (N+1)) (f := Pf09.poly {0, N})
        (P := P) hsqP (Pf09.dens {0, N}) (Pf09.dens_mul {0, N}) hnu_pos hnu_lt d
      simpa [s] using h
    have hremdef : s.rem d = s.multSum d - s.nu d * s.totalMass := rfl
    have hnu : s.nu d = Pf09.dens {0, N} d := rfl
    rw [hremdef, hms, htot, hnu]
    have h := Pf09.poly_rem {0, N} hdne (N+1)
    simpa [Nat.cast_add, Nat.cast_one] using h
  have hinv : ∀ d ∈ P.divisors, (s.nu d)⁻¹ ≤ (d:ℝ) := by
    intro d hd
    have hdvd : d ∣ P := Nat.dvd_of_mem_divisors hd
    have hdne : d ≠ 0 := fun h => hPne (by rw [h] at hdvd; exact zero_dvd_iff.mp hdvd)
    have hsqd : Squarefree d := Squarefree.squarefree_of_dvd hdvd hsqP
    have hnu_eq : s.nu d = ∏ p ∈ d.primeFactors, s.nu p := by
      exact (ArithmeticFunction.IsMultiplicative.prod_primeFactors s.nu_mult hsqd).symm
    rw [hnu_eq]
    have h1 : ∀ p ∈ d.primeFactors, (1:ℝ)/(p:ℝ) ≤ s.nu p := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpP : p ∣ P := (Nat.dvd_of_mem_primeFactors hp).trans hdvd
      have hmem : p ∈ y.primesLE.erase 2 := hpfP ▸ Nat.mem_primeFactors.mpr ⟨hpp, hpP, hPne⟩
      have h3 : 3 ≤ p := by
        have hne2 : p ≠ 2 := (Finset.mem_erase.mp hmem).1
        have := hpp.two_le; omega
      have hval : s.nu p = Pf09.dens {0, N} p := rfl
      rw [hval, dens_formula hpp hNpos]
      have hppos : (0:ℝ) < p := by exact_mod_cast hpp.pos
      have hle : (1:ℝ) ≤ (if p ∣ N then (1:ℝ) else 2) := by split_ifs <;> norm_num
      exact div_le_div_of_nonneg_right hle hppos.le
    have h0 : ∀ p ∈ d.primeFactors, (0:ℝ) ≤ (1:ℝ)/(p:ℝ) := by
      intro p hp; positivity
    have hprod := Finset.prod_le_prod₀ h0 h1
    have hprodinv : ∏ p ∈ d.primeFactors, (1:ℝ)/(p:ℝ) = (1:ℝ)/(d:ℝ) := by
      rw [Finset.prod_div_distrib, Finset.prod_const_one]
      have hpq : (∏ p ∈ d.primeFactors, (p:ℝ)) = (d:ℝ) := by
        rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsqd]
      rw [hpq]
    rw [hprodinv] at hprod
    have hdpos : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hdne
    have hnu_pos' : 0 < ∏ p ∈ d.primeFactors, s.nu p := by
      apply Finset.prod_pos
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpP : p ∣ P := (Nat.dvd_of_mem_primeFactors hp).trans hdvd
      have hval : s.nu p = Pf09.dens {0, N} p := rfl
      rw [hval]
      exact dens_pos hpp hNpos
    have hmul : (1:ℝ) ≤ (∏ p ∈ d.primeFactors, s.nu p) * (d:ℝ) := by
      have h := mul_le_mul_of_nonneg_right hprod hdpos.le
      rwa [one_div, inv_mul_cancel₀ hdpos.ne'] at h
    rw [inv_le_iff_one_le_mul₀' hnu_pos']
    exact hmul
  -- normalizer lower bound
  have hlogy_pos : 0 < Real.log y := by
    have h1 : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    linarith [hlogy_ge]
  have hprod_one_bound : (Real.log y)^2 / (4 * Cpr^2) ≤
      ∏ p ∈ y.primesLE.erase 2, (1 - (2:ℝ)/(p:ℝ))⁻¹ := by
    have hB0 : ∀ p ∈ y.primesLE.erase 2, (0:ℝ) ≤ ((1 - (1:ℝ)/(p:ℝ))⁻¹)^2 := by
      intro p hp
      have hpp := (Nat.mem_primesLE.mp (Finset.mem_of_mem_erase hp)).2
      have hp3n : 3 ≤ p := by have := hpp.two_le; have := (Finset.mem_erase.mp hp).1; omega
      have hp3 : (3:ℝ) ≤ p := by exact_mod_cast hp3n
      have hp0 : (0:ℝ) < p := by linarith
      have hle : (1:ℝ)/p ≤ 1/3 := by rw [div_le_div_iff₀ hp0 (by norm_num)]; linarith
      have hpos : 0 < 1 - (1:ℝ)/p := by linarith
      positivity
    have hB : ∀ p ∈ y.primesLE.erase 2,
        ((1 - (1:ℝ)/(p:ℝ))⁻¹)^2 ≤ (1 - (2:ℝ)/(p:ℝ))⁻¹ := by
      intro p hp
      have hpp := (Nat.mem_primesLE.mp (Finset.mem_of_mem_erase hp)).2
      have hp3n : 3 ≤ p := by have := hpp.two_le; have := (Finset.mem_erase.mp hp).1; omega
      have hp3 : (3:ℝ) ≤ p := by exact_mod_cast hp3n
      have hp0 : (0:ℝ) < p := by linarith
      have hpos1 : 0 < 1 - (1:ℝ)/p := by
        have : (1:ℝ)/p ≤ 1/3 := by rw [div_le_div_iff₀ hp0 (by norm_num)]; linarith
        linarith
      have hpos2 : 0 < 1 - (2:ℝ)/p := by
        have : (2:ℝ)/p ≤ 2/3 := by rw [div_le_div_iff₀ hp0 (by norm_num)]; linarith
        linarith
      rw [inv_pow]
      apply inv_anti₀ (by positivity)
      have hsq : (1 - (1:ℝ)/p)^2 = 1 - 2/p + (1/p)^2 := by ring
      have h2 : (0:ℝ) ≤ (1/p)^2 := by positivity
      linarith
    have hprodB := Finset.prod_le_prod₀ hB0 hB
    have hsq_lower : (Real.log y)^2 / (4 * Cpr^2) ≤
        ∏ p ∈ y.primesLE.erase 2, ((1 - (1:ℝ)/(p:ℝ))⁻¹)^2 := by
      rw [Finset.prod_pow]
      have hinv_eq : ∏ p ∈ y.primesLE.erase 2, (1 - (1:ℝ)/(p:ℝ))⁻¹
          = (∏ p ∈ y.primesLE.erase 2, (1 - (1:ℝ)/(p:ℝ)))⁻¹ :=
        Finset.prod_inv_distrib (s := y.primesLE.erase 2) (f := fun p => (1 - (1:ℝ)/(p:ℝ)))
      rw [hinv_eq]
      have h2mem : (2:ℕ) ∈ y.primesLE := Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_two⟩
      have hsplit : ∏ p ∈ y.primesLE.erase 2, (1 - (1:ℝ)/(p:ℝ))
          = 2 * ∏ p ∈ y.primesLE, (1 - (1:ℝ)/(p:ℝ)) := by
        have h := Finset.mul_prod_erase y.primesLE (fun p => (1 - (1:ℝ)/(p:ℝ))) h2mem
        have h2v : (1:ℝ) - (1:ℝ)/((2:ℕ):ℝ) = 1/2 := by norm_num
        rw [h2v] at h
        linarith
      have hpr := hPr y (by omega : 3 ≤ y)
      have hprod_upper : ∏ p ∈ y.primesLE.erase 2, (1 - (1:ℝ)/(p:ℝ)) ≤ 2 * Cpr / Real.log y := by
        rw [hsplit]
        have := mul_le_mul_of_nonneg_left hpr (by norm_num : (0:ℝ) ≤ 2)
        calc 2 * ∏ p ∈ y.primesLE, (1 - (1:ℝ)/(p:ℝ)) ≤ 2 * (Cpr / Real.log y) := this
          _ = 2 * Cpr / Real.log y := by ring
      have hprodpos : 0 < ∏ p ∈ y.primesLE.erase 2, (1 - (1:ℝ)/(p:ℝ)) := by
        apply Finset.prod_pos
        intro p hp
        have hpp := (Nat.mem_primesLE.mp (Finset.mem_of_mem_erase hp)).2
        have h3 : 3 ≤ p := by have := hpp.two_le; have := (Finset.mem_erase.mp hp).1; omega
        have hp3 : (3:ℝ) ≤ p := by exact_mod_cast h3
        have hp0 : (0:ℝ) < p := by linarith
        have : (1:ℝ)/p ≤ 1/3 := by rw [div_le_div_iff₀ hp0 (by norm_num)]; linarith
        linarith
      have hbound : (Real.log y) / (2 * Cpr) ≤
          (∏ p ∈ y.primesLE.erase 2, (1 - (1:ℝ)/(p:ℝ)))⁻¹ := by
        have hx : (Real.log y) / (2 * Cpr) * (∏ p ∈ y.primesLE.erase 2, (1 - (1:ℝ)/(p:ℝ))) ≤ 1 := by
          have h := mul_le_mul_of_nonneg_left hprod_upper (by positivity : (0:ℝ) ≤ (Real.log y) / (2 * Cpr))
          have h2 : (Real.log y) / (2 * Cpr) * (2 * Cpr / Real.log y) = 1 := by
            field_simp
          linarith [h, h2]
        rw [show (∏ p ∈ y.primesLE.erase 2, (1 - (1:ℝ)/(p:ℝ)))⁻¹
            = 1 / (∏ p ∈ y.primesLE.erase 2, (1 - (1:ℝ)/(p:ℝ))) from (one_div _).symm]
        exact (le_div_iff₀ hprodpos).mpr hx
      calc (Real.log y)^2 / (4 * Cpr^2)
          = ((Real.log y) / (2 * Cpr))^2 := by field_simp; ring
        _ ≤ ((∏ p ∈ y.primesLE.erase 2, (1 - (1:ℝ)/(p:ℝ)))⁻¹)^2 :=
            pow_le_pow_left₀ (by positivity) hbound 2
    exact hsq_lower.trans hprodB
  have htele : ∀ n : ℕ, 1 ≤ n →
      (1:ℝ)/2 ≤ ∏ k ∈ Finset.Icc 2 n, (1 - 1/((k:ℝ))^2) := by
    have hform : ∀ n : ℕ, 1 ≤ n →
        ∏ k ∈ Finset.Icc 2 n, (1 - 1/((k:ℝ))^2) = ((n:ℝ)+1)/(2*(n:ℝ)) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ n hn ih =>
          have hins : Finset.Icc 2 (n+1) = insert (n+1) (Finset.Icc 2 n) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hins, Finset.prod_insert (by simp), ih]
          have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
          have hn1 : (n:ℝ) + 1 ≠ 0 := by positivity
          field_simp
          push_cast
          ring
    intro n hn
    rw [hform n hn]
    have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hprod_R : (1:ℝ)/(2 * ((N:ℝ)/Nat.totient N)) ≤
      ∏ p ∈ y.primesLE.erase 2, (if p ∣ N then ((p:ℝ)-2)/((p:ℝ)-1) else 1) := by
    have hfilt : ∏ p ∈ y.primesLE.erase 2, (if p ∣ N then ((p:ℝ)-2)/((p:ℝ)-1) else 1)
        = ∏ p ∈ (y.primesLE.erase 2).filter (fun p => p ∣ N), ((p:ℝ)-2)/((p:ℝ)-1) := by
      rw [Finset.prod_ite]
      simp
    rw [hfilt]
    set T := (y.primesLE.erase 2).filter (fun p => p ∣ N) with hT
    have hTsub : T ⊆ N.primeFactors := by
      intro p hp
      rw [hT, Finset.mem_filter] at hp
      have hpp := (Nat.mem_primesLE.mp (Finset.mem_of_mem_erase hp.1)).2
      exact Nat.mem_primeFactors.mpr ⟨hpp, hp.2, hNpos.ne'⟩
    have hT3 : ∀ p ∈ T, 3 ≤ p := by
      intro p hp
      rw [hT, Finset.mem_filter] at hp
      have hpp := (Nat.mem_primesLE.mp (Finset.mem_of_mem_erase hp.1)).2
      have hne2 := (Finset.mem_erase.mp hp.1).1
      have := hpp.two_le; omega
    have hfac : ∀ p ∈ T, ((p:ℝ)-2)/((p:ℝ)-1)
        = (1 - (1:ℝ)/p) * (1 - 1/((p:ℝ)-1)^2) := by
      intro p hp
      have hp3 : (3:ℝ) ≤ p := by exact_mod_cast hT3 p hp
      have h1 : (p:ℝ) - 1 ≠ 0 := by linarith
      have h2 : (p:ℝ) ≠ 0 := by linarith
      field_simp
      ring
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib]
    have hsec : (1:ℝ)/2 ≤ ∏ p ∈ T, (1 - 1/((p:ℝ)-1)^2) := by
      have hmap : ∏ p ∈ T, (1 - (1:ℝ)/((p:ℝ)-1)^2)
          = ∏ m ∈ (T.image (fun p : ℕ => p - 1) : Finset ℕ), (1 - (1:ℝ)/((m:ℝ))^2) := by
        have hinj : Set.InjOn (fun p : ℕ => p - 1) T := by
          intro a ha b hb hab
          have hab' : a - 1 = b - 1 := hab
          have ha1 : 1 ≤ a := by have := hT3 a ha; omega
          have hb1 : 1 ≤ b := by have := hT3 b hb; omega
          have h1 : a - 1 + 1 = b - 1 + 1 := by rw [hab']
          rwa [Nat.sub_add_cancel ha1, Nat.sub_add_cancel hb1] at h1
        rw [Finset.prod_image hinj]
        apply Finset.prod_congr rfl
        intro p hp
        have hp1 : 1 ≤ p := by have := hT3 p hp; omega
        have hcast : ((p - 1 : ℕ) : ℝ) = (p:ℝ) - 1 := by
          rw [Nat.cast_sub hp1]; norm_num
        rw [hcast]
      rw [hmap]
      have hsub : (T.image (fun p : ℕ => p - 1) : Finset ℕ) ⊆ Finset.Icc 2 (y-1) := by
        intro m hm
        rw [Finset.mem_image] at hm
        obtain ⟨p, hp, rfl⟩ := hm
        have hpt := hp
        rw [hT, Finset.mem_filter] at hp
        have hpy : p ≤ y := (Nat.mem_primesLE.mp (Finset.mem_of_mem_erase hp.1)).1
        have hp3 := hT3 p hpt
        rw [Finset.mem_Icc]; omega
      have hcompl : ∏ m ∈ Finset.Icc 2 (y-1), (1 - (1:ℝ)/((m:ℝ))^2)
          = (∏ m ∈ Finset.Icc 2 (y-1) \ (T.image (fun p : ℕ => p - 1) : Finset ℕ), (1 - (1:ℝ)/((m:ℝ))^2))
            * ∏ m ∈ (T.image (fun p : ℕ => p - 1) : Finset ℕ), (1 - (1:ℝ)/((m:ℝ))^2) := by
        rw [Finset.prod_sdiff hsub]
      have hone : ∏ m ∈ Finset.Icc 2 (y-1) \ (T.image (fun p : ℕ => p - 1) : Finset ℕ), (1 - (1:ℝ)/((m:ℝ))^2) ≤ 1 := by
        apply prod_le_one_of_nonneg_le_one
        intro m hm
        have hm2 : 2 ≤ m := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hm).1).1
        have hm0 : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
        have h1 : (1:ℝ) ≤ (m:ℝ)^2 := by
          have h2 : (2:ℝ) ≤ m := by exact_mod_cast hm2
          nlinarith
        constructor
        · have : (1:ℝ)/((m:ℝ))^2 ≤ 1 := by rw [div_le_one (by positivity)]; exact h1
          linarith
        · have : (0:ℝ) < 1/((m:ℝ))^2 := by positivity
          linarith
      have hnn2 : (0:ℝ) ≤ ∏ m ∈ (T.image (fun p : ℕ => p - 1) : Finset ℕ), (1 - (1:ℝ)/((m:ℝ))^2) := by
        apply Finset.prod_nonneg
        intro m hm
        rw [Finset.mem_image] at hm
        obtain ⟨q, hq, rfl⟩ := hm
        have hq3n := hT3 q hq
        have hqcast : ((q - 1 : ℕ) : ℝ) = (q:ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ q)]; norm_num
        rw [hqcast]
        have hq3 : (3:ℝ) ≤ q := by exact_mod_cast hq3n
        have hq0 : (0:ℝ) < (q:ℝ) - 1 := by linarith
        have h1 : (1:ℝ) ≤ ((q:ℝ)-1)^2 := by nlinarith
        have h2 : (1:ℝ)/(((q:ℝ)-1)^2) ≤ 1 := by rw [div_le_one (by positivity)]; exact h1
        linarith
      have htele' := htele (y-1) (by omega)
      have hmul := mul_le_mul_of_nonneg_right hone hnn2
      rw [one_mul] at hmul
      calc (1:ℝ)/2 ≤ ∏ m ∈ Finset.Icc 2 (y-1), (1 - (1:ℝ)/((m:ℝ))^2) := htele'
        _ = (∏ m ∈ Finset.Icc 2 (y-1) \ (T.image (fun p : ℕ => p - 1) : Finset ℕ), (1 - (1:ℝ)/((m:ℝ))^2))
              * ∏ m ∈ (T.image (fun p : ℕ => p - 1) : Finset ℕ), (1 - (1:ℝ)/((m:ℝ))^2) := hcompl
        _ ≤ ∏ m ∈ (T.image (fun p : ℕ => p - 1) : Finset ℕ), (1 - (1:ℝ)/((m:ℝ))^2) := hmul
    have hfirst : ∏ p ∈ N.primeFactors, (1 - (1:ℝ)/p) ≤ ∏ p ∈ T, (1 - (1:ℝ)/p) := by
      rw [← Finset.prod_sdiff hTsub]
      have hone : ∏ p ∈ N.primeFactors \ T, (1 - (1:ℝ)/p) ≤ 1 := by
        apply prod_le_one_of_nonneg_le_one
        intro p hp
        have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
        have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hpp.two_le
        have hpos : (0:ℝ) < 1/p := by positivity
        have hle' : (1:ℝ)/p ≤ 1/2 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        constructor <;> linarith
      have hnn : (0:ℝ) ≤ ∏ p ∈ T, (1 - (1:ℝ)/p) := by
        apply Finset.prod_nonneg
        intro p hp
        have hp3 : (3:ℝ) ≤ p := by exact_mod_cast hT3 p hp
        have hp0 : (0:ℝ) < p := by linarith
        have : (1:ℝ)/p ≤ 1/3 := by rw [div_le_div_iff₀ hp0 (by norm_num)]; linarith
        linarith
      have hm := mul_le_mul_of_nonneg_right hone hnn
      rw [one_mul] at hm
      linarith [hm]
    have hRphi : ∏ p ∈ N.primeFactors, (1 - (1:ℝ)/p) = (Nat.totient N : ℝ)/(N:ℝ) := by
      have hQ := Nat.totient_eq_mul_prod_factors N
      have hcast := congrArg (fun q : ℚ => (q:ℝ)) hQ
      push_cast at hcast
      have hprod_eq : (∏ p ∈ N.primeFactors, (1 - ((p:ℝ))⁻¹))
          = ∏ p ∈ N.primeFactors, (1 - (1:ℝ)/p) := by
        apply Finset.prod_congr rfl
        intro p hp
        rw [one_div]
      have hN' : (0:ℝ) < N := by positivity
      rw [eq_div_iff hN'.ne', ← hprod_eq]
      rw [hcast]
      ring
    have hN' : (0:ℝ) < N := by positivity
    have hphi_pos : (0:ℝ) < (Nat.totient N : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr hNpos
    have h1R : (Nat.totient N : ℝ)/(N:ℝ) = 1/((N:ℝ)/Nat.totient N) := by
      rw [one_div, inv_div]
    have hφ : (1:ℝ)/(2 * ((N:ℝ)/Nat.totient N)) ≤ ∏ p ∈ T, (1 - (1:ℝ)/p) := by
      have h1 := hRphi ▸ hfirst
      rw [h1R] at h1
      calc (1:ℝ)/(2 * ((N:ℝ)/Nat.totient N))
          = (1/2) * (1/((N:ℝ)/Nat.totient N)) := by ring
        _ ≤ (1/2) * ∏ p ∈ T, (1 - (1:ℝ)/p) := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ ≤ ∏ p ∈ T, (1 - (1:ℝ)/p) := by
            have hnn : (0:ℝ) ≤ ∏ p ∈ T, (1 - (1:ℝ)/p) := by
              apply Finset.prod_nonneg
              intro p hp
              have hp3 : (3:ℝ) ≤ p := by exact_mod_cast hT3 p hp
              have hp0 : (0:ℝ) < p := by linarith
              have : (1:ℝ)/p ≤ 1/3 := by rw [div_le_div_iff₀ hp0 (by norm_num)]; linarith
              linarith
            linarith
    have hnn : (0:ℝ) ≤ ∏ p ∈ T, (1 - (1:ℝ)/p) := by
      apply Finset.prod_nonneg
      intro p hp
      have hp3 : (3:ℝ) ≤ p := by exact_mod_cast hT3 p hp
      have hp0 : (0:ℝ) < p := by linarith
      have : (1:ℝ)/p ≤ 1/3 := by rw [div_le_div_iff₀ hp0 (by norm_num)]; linarith
      linarith
    calc (1:ℝ)/(2 * ((N:ℝ)/Nat.totient N))
        = (1/2) * (1/((N:ℝ)/Nat.totient N)) := by ring
      _ ≤ (1/2) * ∏ p ∈ T, (1 - (1:ℝ)/p) := by
          have h1 := hRphi ▸ hfirst
          rw [h1R] at h1
          exact mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ ≤ (∏ p ∈ T, (1 - (1:ℝ)/p)) * ∏ p ∈ T, (1 - 1/((p:ℝ)-1)^2) := by
          rw [mul_comm (1/2)]
          exact mul_le_mul_of_nonneg_left hsec hnn
  -- combine product bound
  have hprod_lb : (Real.log y)^2 / (8 * Cpr^2 * ((N:ℝ)/Nat.totient N)) ≤
      ∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)⁻¹ := by
    have hset : s.prodPrimes.primeFactors = y.primesLE.erase 2 := by
      rw [show s.prodPrimes = P from rfl, hpfP]
    rw [hset]
    have hpoint : ∀ p ∈ y.primesLE.erase 2,
        (1 - s.nu p)⁻¹
          = (1 - (2:ℝ)/(p:ℝ))⁻¹ * (if p ∣ N then ((p:ℝ)-2)/((p:ℝ)-1) else 1) := by
      intro p hp
      have hpp := (Nat.mem_primesLE.mp (Finset.mem_of_mem_erase hp)).2
      have hp3n : 3 ≤ p := by have := hpp.two_le; have := (Finset.mem_erase.mp hp).1; omega
      have hp3 : (3:ℝ) ≤ p := by exact_mod_cast hp3n
      have hp0 : (0:ℝ) < p := by linarith
      have hval : s.nu p = Pf09.dens {0, N} p := rfl
      rw [hval, dens_formula hpp hNpos]
      by_cases h : p ∣ N
      · rw [if_pos h, if_pos h]
        have hp1 : (p:ℝ) - 1 ≠ 0 := by linarith
        have hp2 : (p:ℝ) - 2 ≠ 0 := by linarith
        have hp0ne : (p:ℝ) ≠ 0 := ne_of_gt hp0
        field_simp
      · rw [if_neg h, if_neg h]
        ring
    rw [Finset.prod_congr rfl hpoint, Finset.prod_mul_distrib]
    have h1 := hprod_one_bound
    have h2 := hprod_R
    have h3 : ((Real.log y)^2 / (4 * Cpr^2)) * (1/(2 * ((N:ℝ)/Nat.totient N)))
        = (Real.log y)^2 / (8 * Cpr^2 * ((N:ℝ)/Nat.totient N)) := by
      field_simp
      ring
    rw [← h3]
    have hb : (0:ℝ) ≤ ∏ p ∈ y.primesLE.erase 2, (1 - (2:ℝ)/(p:ℝ))⁻¹ := by
      apply Finset.prod_nonneg
      intro p hp
      have hpp := (Nat.mem_primesLE.mp (Finset.mem_of_mem_erase hp)).2
      have h3n : 3 ≤ p := by have := hpp.two_le; have := (Finset.mem_erase.mp hp).1; omega
      have hp3 : (3:ℝ) ≤ p := by exact_mod_cast h3n
      have hp0 : (0:ℝ) < p := by linarith
      have : (2:ℝ)/p ≤ 2/3 := by rw [div_le_div_iff₀ hp0 (by norm_num)]; linarith
      have : (0:ℝ) < 1 - 2/p := by linarith
      positivity
    exact mul_le_mul h1 h2 (by positivity) hb
  have hnorm_lb : (Real.log y)^2 / (16 * Cpr^2 * ((N:ℝ)/Nat.totient N)) ≤
      Pf09.normalizer s (y^20) := by
    have hnorm := Pf09.sieve_norm5 s (y := y) (by omega : 2 ≤ y)
      (by rw [show s.prodPrimes = P from rfl, hpfP]; exact Finset.erase_subset _ _)
      (by
        intro p hp
        have hmem : p ∈ y.primesLE.erase 2 := hpfP ▸ hp
        have hpp := (Nat.mem_primesLE.mp (Finset.mem_of_mem_erase hmem)).2
        have hle := dens_le_two_div hpp hNpos
        have hval : s.nu p = Pf09.dens {0, N} p := rfl
        rw [hval]
        have h5 : (2:ℝ)/(p:ℝ) ≤ 5/(p:ℝ) := by
          apply div_le_div_of_nonneg_right (by norm_num) (by positivity)
        linarith)
    have h2 : (Real.log y)^2 / (8 * Cpr^2 * ((N:ℝ)/Nat.totient N))
        ≤ 2 * Pf09.normalizer s (y^20) := le_trans hprod_lb hnorm
    have h2' : ((Real.log y)^2 / (8 * Cpr^2 * ((N:ℝ)/Nat.totient N))) / 2
        ≤ Pf09.normalizer s (y^20) := by linarith [h2]
    have heq : ((Real.log y)^2 / (8 * Cpr^2 * ((N:ℝ)/Nat.totient N))) / 2
        = (Real.log y)^2 / (16 * Cpr^2 * ((N:ℝ)/Nat.totient N)) := by
      field_simp
      ring
    rw [heq] at h2'
    exact h2'
  -- assemble
  have hJle : (((Finset.Icc 1 (N-1)).filter fun x =>
        N ≤ 3*x ∧ 3*x ≤ 2*N ∧ Dg03.rough N x ∧ Dg03.rough N (N-x)).card : ℝ) ≤ s.siftedSum := by
    have h1 : (((Finset.Icc 1 (N-1)).filter fun x =>
        N ≤ 3*x ∧ 3*x ≤ 2*N ∧ Dg03.rough N x ∧ Dg03.rough N (N-x)).card : ℝ)
        ≤ (((Finset.range (N+1)).filter (fun x => P.Coprime (Pf09.poly {0, N} x))).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hJsub
    have h2 : s.siftedSum =
        (((Finset.range (N+1)).filter (fun x => P.Coprime (Pf09.poly {0, N} x))).card : ℝ) := by
      simpa [s] using Pf09.imageSieve_siftedSum (A := Finset.range (N+1)) (f := Pf09.poly {0, N})
        (P := P) hsqP (Pf09.dens {0, N}) (Pf09.dens_mul {0, N}) hnu_pos hnu_lt
    rw [h2]; exact h1
  have hz1 : 1 ≤ y ^ 20 := Nat.one_le_pow _ _ (by omega)
  have herr := Pf09.sieve_error s hz1 hrem hinv
  have hlogy_pos : 0 < Real.log y := by
    have h1 : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    linarith [hlogy_ge]
  have hfinal : s.siftedSum ≤ (32 * Cpr^2 * 1600^2 + 1) * ((N:ℝ)/Nat.totient N) * ((N:ℝ)/(Real.log N)^2) := by
    have hRpos : 0 < (N:ℝ)/Nat.totient N := by
      have := Nat.totient_pos.mpr hNpos
      positivity
    have hR1 : (1:ℝ) ≤ (N:ℝ)/Nat.totient N := by
      rw [le_div_iff₀ (by exact_mod_cast Nat.totient_pos.mpr hNpos)]
      have hcast : ((Nat.totient N : ℕ) : ℝ) ≤ (N:ℝ) := by exact_mod_cast Nat.totient_le N
      linarith
    have hnorm_pos : 0 < Pf09.normalizer s (y^20) := by
      have h1 : 0 < (Real.log y)^2 / (16 * Cpr^2 * ((N:ℝ)/Nat.totient N)) := by
        have : 0 < (Real.log y)^2 := by positivity
        positivity
      linarith [hnorm_lb]
    have hpow : (((y^20 : ℕ) : ℝ))^6 = (y:ℝ)^120 := by
      push_cast
      rw [← pow_mul]
    have hlogy_pos : 0 < Real.log y := by
      have h1 : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
      linarith [hlogy_ge]
    have hlogsq : (Real.log N)^2 ≤ 1600^2 * (Real.log y)^2 := by
      have h1 : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
      have h2 : Real.log N ≤ 1600 * Real.log y := by linarith [hlogy_ge]
      calc (Real.log N)^2 ≤ (1600 * Real.log y)^2 := pow_le_pow_left₀ h1.le h2 2
        _ = 1600^2 * (Real.log y)^2 := by ring
    have hlogsq_pos : 0 < (Real.log N)^2 := by
      have h1 : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
      positivity
    have hstep1 : ((N:ℝ)+1) / ((Real.log y)^2 / (16 * Cpr^2 * ((N:ℝ)/Nat.totient N)))
        ≤ 16 * Cpr^2 * ((N:ℝ)/Nat.totient N) * ((N:ℝ)+1) * 1600^2 / (Real.log N)^2 := by
      have hly : 0 < (Real.log y)^2 := by positivity
      have heq : ((N:ℝ)+1) / ((Real.log y)^2 / (16 * Cpr^2 * ((N:ℝ)/Nat.totient N)))
          = 16 * Cpr^2 * ((N:ℝ)/Nat.totient N) * ((N:ℝ)+1) / (Real.log y)^2 := by
        field_simp
      rw [heq, div_le_div_iff₀ hly hlogsq_pos]
      have h := mul_le_mul_of_nonneg_left hlogsq
        (by positivity : (0:ℝ) ≤ 16 * Cpr^2 * ((N:ℝ)/Nat.totient N) * ((N:ℝ)+1))
      linarith [h]
    have hstep2 : 16 * Cpr^2 * ((N:ℝ)/Nat.totient N) * ((N:ℝ)+1) * 1600^2 / (Real.log N)^2
        ≤ 32 * Cpr^2 * ((N:ℝ)/Nat.totient N) * (N:ℝ) * 1600^2 / (Real.log N)^2 := by
      apply div_le_div_of_nonneg_right _ hlogsq_pos.le
      have hle : (N:ℝ) + 1 ≤ 2 * (N:ℝ) := by
        have hN1 : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
        linarith
      have hc : (0:ℝ) ≤ 16 * Cpr^2 * ((N:ℝ)/Nat.totient N) * 1600^2 := by positivity
      have := mul_le_mul_of_nonneg_left hle hc
      linarith [this]
    have hstep3 : 32 * Cpr^2 * ((N:ℝ)/Nat.totient N) * (N:ℝ) * 1600^2 / (Real.log N)^2
        = (32 * Cpr^2 * 1600^2) * ((N:ℝ)/Nat.totient N) * ((N:ℝ)/(Real.log N)^2) := by
      ring
    have hstep4 : (N:ℝ)/(Real.log N)^2
        ≤ (32 * Cpr^2 * 1600^2 + 1) * ((N:ℝ)/Nat.totient N) * ((N:ℝ)/(Real.log N)^2) := by
      have hnn : 0 ≤ (N:ℝ)/(Real.log N)^2 := by positivity
      have hone : (1:ℝ) ≤ (32 * Cpr^2 * 1600^2 + 1) * ((N:ℝ)/Nat.totient N) := by
        have hc : (0:ℝ) ≤ 32 * Cpr^2 * 1600^2 := by positivity
        have h1 : (1:ℝ) ≤ 32 * Cpr^2 * 1600^2 + 1 := by linarith
        calc (1:ℝ) = 1 * 1 := by ring
          _ ≤ (32 * Cpr^2 * 1600^2 + 1) * ((N:ℝ)/Nat.totient N) :=
              mul_le_mul h1 hR1 (by norm_num) (by positivity)
      have := mul_le_mul_of_nonneg_right hone hnn
      linarith [this]
    calc s.siftedSum
        ≤ s.totalMass / Pf09.normalizer s (y^20) + (((y^20 : ℕ) : ℝ))^6 := herr
      _ = ((N:ℝ) + 1) / Pf09.normalizer s (y^20) + (y:ℝ)^120 := by
            rw [hpow, htot]
      _ ≤ ((N:ℝ) + 1) / ((Real.log y)^2 / (16 * Cpr^2 * ((N:ℝ)/Nat.totient N))) + (N:ℝ)/(Real.log N)^2 := by
            have h1 : ((N:ℝ) + 1) / Pf09.normalizer s (y^20) ≤
                ((N:ℝ) + 1) / ((Real.log y)^2 / (16 * Cpr^2 * ((N:ℝ)/Nat.totient N))) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hnorm_lb
            linarith [hy120]
      _ ≤ (32 * Cpr^2 * 1600^2 + 1) * ((N:ℝ)/Nat.totient N) * ((N:ℝ)/(Real.log N)^2) := by
            have hE : (N:ℝ)/(Real.log N)^2
                ≤ ((N:ℝ)/Nat.totient N) * ((N:ℝ)/(Real.log N)^2) := by
              have hnn : 0 ≤ (N:ℝ)/(Real.log N)^2 := by positivity
              exact le_mul_of_one_le_left hnn hR1
            have hF : (32 * Cpr^2 * 1600^2 + 1) * ((N:ℝ)/Nat.totient N) * ((N:ℝ)/(Real.log N)^2)
                = (32 * Cpr^2 * 1600^2) * ((N:ℝ)/Nat.totient N) * ((N:ℝ)/(Real.log N)^2)
                  + ((N:ℝ)/Nat.totient N) * ((N:ℝ)/(Real.log N)^2) := by ring
            linarith [hstep1, hstep2, hstep3, hE, hF]
  linarith [hJle, hfinal]


lemma total_half_le (N : ℕ) (hE : Even N) (hN : 0 < N) : 2 * N.totient ≤ N := by
  have hN0 : N ≠ 0 := hN.ne'
  have hQ := Nat.totient_eq_mul_prod_factors N
  have hcast := congrArg (fun q : ℚ => (q:ℝ)) hQ
  push_cast at hcast
  have hprod_eq : (∏ p ∈ N.primeFactors, (1 - ((p:ℝ))⁻¹))
      = ∏ p ∈ N.primeFactors, (1 - (1:ℝ)/p) := by
    apply Finset.prod_congr rfl
    intro p hp
    rw [one_div]
  rw [hprod_eq] at hcast
  have h2mem : (2:ℕ) ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hE.two_dvd, hN0⟩
  have hsplit : ∏ p ∈ N.primeFactors, (1 - (1:ℝ)/p)
      = (1 - (1:ℝ)/2) * ∏ p ∈ N.primeFactors.erase 2, (1 - (1:ℝ)/p) := by
    have h := Finset.mul_prod_erase N.primeFactors (fun p => (1 - (1:ℝ)/p)) h2mem
    have h2v : (1:ℝ) - (1:ℝ)/((2:ℕ):ℝ) = 1 - (1:ℝ)/2 := by norm_num
    rw [h2v] at h
    exact h.symm
  have hrest : ∏ p ∈ N.primeFactors.erase 2, (1 - (1:ℝ)/p) ≤ 1 := by
    apply prod_le_one_of_nonneg_le_one
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
    have hne : p ≠ 2 := (Finset.mem_erase.mp hp).1
    have h3 : 3 ≤ p := by
      have h2 := hpp.two_le
      omega
    have hp3 : (3:ℝ) ≤ p := by exact_mod_cast h3
    have hp0 : (0:ℝ) < p := by linarith
    have hle : (1:ℝ)/p ≤ 1/3 := by rw [div_le_div_iff₀ hp0 (by norm_num)]; linarith
    constructor
    · have : (0:ℝ) < 1/p := by positivity
      linarith
    · have hpos : (0:ℝ) ≤ 1/p := by positivity
      linarith
  have hprod : ∏ p ∈ N.primeFactors, (1 - (1:ℝ)/p) ≤ 1/2 := by
    rw [hsplit]
    have h2v : (1:ℝ) - (1:ℝ)/2 = 1/2 := by norm_num
    rw [h2v]
    have := mul_le_mul_of_nonneg_left hrest (by norm_num : (0:ℝ) ≤ 1/2)
    linarith
  have hle : (N.totient : ℝ) ≤ (N:ℝ)/2 := by
    rw [hcast]
    calc (N:ℝ) * ∏ p ∈ N.primeFactors, (1 - (1:ℝ)/p)
        ≤ (N:ℝ) * (1/2) := mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = (N:ℝ)/2 := by ring
  have : (2 * N.totient : ℝ) ≤ (N:ℝ) := by push_cast; linarith
  exact_mod_cast this

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma core_bound {N : ℕ} {J : Finset ℕ} {ν : ℤ → ℝ}
    (u : Dg03.Setup N J ν) (hmix : Dg03.Mixing N ν) (hK : 2 ≤ Dg03.K N) :
    (∑ p ∈ Dg03.primes J.card,
        |(((J.filter (fun x => Dg03.m J p x = 1)).filter Nat.Prime).card : ℝ)
          - ((J.filter (fun x => Dg03.m J p x = 1)).card : ℝ)
            * ((J.filter Nat.Prime).card : ℝ) / (J.card : ℝ)|)
      ≤ Dg03.scale J * (2 / Dg03.C N
          + (3:ℝ)^(Dg03.K N - 1) / ((Dg03.K N - 1).factorial : ℝ)) := by
  classical
  set K := Dg03.K N with hKdef
  have hK1 : 1 ≤ K := by omega
  have hMpos : 0 < J.card := by have := u.M2; omega
  have hMposR : (0:ℝ) < (J.card:ℝ) := by exact_mod_cast hMpos
  -- define the centered prime indicator
  set g : ℕ → ℝ := fun x => (if Nat.Prime x then (1:ℝ) else 0)
      - (((J.filter Nat.Prime).card : ℝ) / (J.card:ℝ)) with hg
  have hb : Dg03.bounded J g := by
    intro x hx
    have h1 : (0:ℝ) ≤ ((J.filter Nat.Prime).card : ℝ) := by positivity
    have h2 : ((J.filter Nat.Prime).card : ℝ) ≤ (J.card:ℝ) := by
      have := Finset.card_le_card (Finset.filter_subset Nat.Prime J)
      exact_mod_cast this
    have h3 : ((J.filter Nat.Prime).card : ℝ) / (J.card:ℝ) ≤ 1 := by
      rw [div_le_one hMposR]; exact h2
    have h4 : (0:ℝ) ≤ ((J.filter Nat.Prime).card : ℝ) / (J.card:ℝ) := by positivity
    show |(if Nat.Prime x then (1:ℝ) else 0) - ((J.filter Nat.Prime).card : ℝ) / (J.card:ℝ)| ≤ 1
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hz : ∑ x ∈ J, g x = 0 := by
    show ∑ x ∈ J, ((if Nat.Prime x then (1:ℝ) else 0)
      - ((J.filter Nat.Prime).card : ℝ) / (J.card:ℝ)) = 0
    rw [Finset.sum_sub_distrib]
    have h1 : (∑ x ∈ J, (if Nat.Prime x then (1:ℝ) else 0))
        = ((J.filter Nat.Prime).card : ℝ) := by
      rw [← Finset.sum_filter]; simp
    have h2 : (∑ x ∈ J, ((J.filter Nat.Prime).card : ℝ) / (J.card:ℝ))
        = (J.card:ℝ) * (((J.filter Nat.Prime).card : ℝ) / (J.card:ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [h1, h2]
    field_simp
    ring
  have ha : Dg03.bounded J (fun _ => (1:ℝ)) := by
    intro x hx; simp
  -- pointwise identity for the error
  have herr_eq : ∀ p : ℕ,
      |(((J.filter (fun x => Dg03.m J p x = 1)).filter Nat.Prime).card : ℝ)
          - ((J.filter (fun x => Dg03.m J p x = 1)).card : ℝ)
            * ((J.filter Nat.Prime).card : ℝ) / (J.card : ℝ)|
        = |∑ x ∈ J, g x * (if Dg03.m J p x = 1 then (1:ℝ) else 0)| := by
    intro p
    congr 1
    have hstep : ∀ x, g x * (if Dg03.m J p x = 1 then (1:ℝ) else 0)
        = if Dg03.m J p x = 1 then g x else 0 := by
      intro x; split_ifs <;> simp
    simp only [hstep, ← Finset.sum_filter]
    set A := J.filter (fun x => Dg03.m J p x = 1) with hA
    show ((A.filter Nat.Prime).card : ℝ) - (A.card : ℝ) * ((J.filter Nat.Prime).card : ℝ) / (J.card : ℝ) = ∑ x ∈ A, g x
    have hA1 : ∑ x ∈ A, g x = (∑ x ∈ A, (if Nat.Prime x then (1:ℝ) else 0))
        - (A.card : ℝ) * (((J.filter Nat.Prime).card : ℝ) / (J.card : ℝ)) := by
      show ∑ x ∈ A, ((if Nat.Prime x then (1:ℝ) else 0) - ((J.filter Nat.Prime).card : ℝ) / (J.card : ℝ)) = _
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hA2 : (∑ x ∈ A, (if Nat.Prime x then (1:ℝ) else 0))
        = ((A.filter Nat.Prime).card : ℝ) := by
      rw [← Finset.sum_filter]; simp
    rw [hA1, hA2]
    ring
  -- the truncation
  let T : ℕ → ℕ → ℝ := fun j p => ∑ x ∈ J, g x * (Nat.choose (Dg03.m J p x - 1) j : ℝ)
  let E : ℕ → ℝ := fun p => ∑ x ∈ J, g x *
    (if 2 ≤ Dg03.m J p x then (Nat.choose (Dg03.m J p x - 2) (K - 1) : ℝ) else 0)
  have hmge : ∀ p ∈ Dg03.primes J.card, ∀ x ∈ J, 1 ≤ Dg03.m J p x := by
    intro p hp x hx
    have hmem : x ∈ Dg03.H J p x := Finset.mem_filter.mpr ⟨hx, rfl⟩
    have := Finset.card_pos.mpr ⟨x, hmem⟩
    simpa [Dg03.m] using this
  have hchoose : ∀ p ∈ Dg03.primes J.card, ∀ x ∈ J,
      (if Dg03.m J p x = 1 then (1:ℝ) else 0)
        = (∑ j ∈ Finset.range K, (-1:ℝ)^j * (Nat.choose (Dg03.m J p x - 1) j : ℝ))
          + (-1:ℝ)^K * (if 2 ≤ Dg03.m J p x then (Nat.choose (Dg03.m J p x - 2) (K - 1) : ℝ) else 0) := by
    intro p hp x hx
    exact (choose_trunc (Dg03.m J p x) K hK1 (hmge p hp x hx)).symm
  have hexp : ∀ p ∈ Dg03.primes J.card,
      (∑ x ∈ J, g x * (if Dg03.m J p x = 1 then (1:ℝ) else 0))
        = (∑ j ∈ Finset.range K, (-1:ℝ)^j * T j p) + (-1:ℝ)^K * E p := by
    intro p hp
    have hL : ∑ x ∈ J, g x * (∑ j ∈ Finset.range K, (-1:ℝ)^j * (Nat.choose (Dg03.m J p x - 1) j : ℝ))
        = ∑ j ∈ Finset.range K, (-1:ℝ)^j * T j p := by
      have hL1 : ∑ x ∈ J, g x * (∑ j ∈ Finset.range K, (-1:ℝ)^j * (Nat.choose (Dg03.m J p x - 1) j : ℝ))
          = ∑ x ∈ J, ∑ j ∈ Finset.range K, g x * ((-1:ℝ)^j * (Nat.choose (Dg03.m J p x - 1) j : ℝ)) := by
        apply Finset.sum_congr rfl; intro x hx; rw [Finset.mul_sum]
      rw [hL1, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j hj
      dsimp only [T]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro x hx
      ring
    have hR : ∑ x ∈ J, g x * ((-1:ℝ)^K * (if 2 ≤ Dg03.m J p x then (Nat.choose (Dg03.m J p x - 2) (K - 1) : ℝ) else 0))
        = (-1:ℝ)^K * E p := by
      dsimp only [E]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro x hx
      ring
    have h1 : ∑ x ∈ J, g x * (if Dg03.m J p x = 1 then (1:ℝ) else 0)
        = (∑ x ∈ J, g x * (∑ j ∈ Finset.range K, (-1:ℝ)^j * (Nat.choose (Dg03.m J p x - 1) j : ℝ)))
          + ∑ x ∈ J, g x * ((-1:ℝ)^K * (if 2 ≤ Dg03.m J p x then (Nat.choose (Dg03.m J p x - 2) (K - 1) : ℝ) else 0)) := by
      calc ∑ x ∈ J, g x * (if Dg03.m J p x = 1 then (1:ℝ) else 0)
          = ∑ x ∈ J, g x * ((∑ j ∈ Finset.range K, (-1:ℝ)^j * (Nat.choose (Dg03.m J p x - 1) j : ℝ))
              + (-1:ℝ)^K * (if 2 ≤ Dg03.m J p x then (Nat.choose (Dg03.m J p x - 2) (K - 1) : ℝ) else 0)) := by
              apply Finset.sum_congr rfl; intro x hx; rw [hchoose p hp x hx]
        _ = ∑ x ∈ J, (g x * (∑ j ∈ Finset.range K, (-1:ℝ)^j * (Nat.choose (Dg03.m J p x - 1) j : ℝ))
              + g x * ((-1:ℝ)^K * (if 2 ≤ Dg03.m J p x then (Nat.choose (Dg03.m J p x - 2) (K - 1) : ℝ) else 0))) := by
              apply Finset.sum_congr rfl; intro x hx; ring
        _ = _ := Finset.sum_add_distrib
    rw [h1, hL, hR]
  have hT0 : ∀ p, T 0 p = 0 := by
    intro p
    show ∑ x ∈ J, g x * (Nat.choose (Dg03.m J p x - 1) 0 : ℝ) = 0
    have h1 : ∀ x ∈ J, g x * (Nat.choose (Dg03.m J p x - 1) 0 : ℝ) = g x := by
      intro x hx; simp
    rw [Finset.sum_congr rfl h1, hz]
  have hdrop : ∀ p, (∑ j ∈ Finset.range K, (-1:ℝ)^j * T j p)
      = ∑ j ∈ Finset.Ico 1 K, (-1:ℝ)^j * T j p := by
    intro p
    have hrange : Finset.range K = insert 0 (Finset.Ico 1 K) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hrange, Finset.sum_insert (by simp), hT0]
    simp
  -- the main terms
  have hterm : ∀ j ∈ Finset.Ico 1 K,
      ∑ p ∈ Dg03.primes J.card, |T j p|
        ≤ (Dg03.scale J / Dg03.C N) / (j.factorial : ℝ) := by
    intro j hj
    obtain ⟨hj1, hjK⟩ := Finset.mem_Ico.mp hj
    have hcb := Dg03.corr_bound u hmix (j := j - 1) (by omega : (j - 1) + 1 ≤ Dg03.K N) hb hz ha
    have hcorr : ∀ p, Dg03.corr J g (fun _ => (1:ℝ)) (j - 1) p = (j.factorial : ℝ) * T j p := by
      intro p
      unfold Dg03.corr
      show ∑ x ∈ J, g x * Dg03.row J (j - 1) (fun _ => (1:ℝ)) p x
          = (j.factorial : ℝ) * ∑ x ∈ J, g x * (Nat.choose (Dg03.m J p x - 1) j : ℝ)
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      have hcard : (Dg03.U J p x).card = Dg03.m J p x - 1 := by
        have := Dg03.U_card hx p; omega
      rw [Dg03.row_one, hcard]
      rw [show (j - 1) + 1 = j from Nat.sub_add_cancel hj1]
      rw [D_eq_choose j (Dg03.m J p x - 1)]
      ring
    calc ∑ p ∈ Dg03.primes J.card, |T j p|
        = ∑ p ∈ Dg03.primes J.card,
            (j.factorial : ℝ)⁻¹ * |Dg03.corr J g (fun _ => (1:ℝ)) (j - 1) p| := by
          apply Finset.sum_congr rfl
          intro p hp
          rw [hcorr p, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (j.factorial:ℝ))]
          have hfac : (j.factorial : ℝ) ≠ 0 := by positivity
          field_simp
      _ = (j.factorial : ℝ)⁻¹ * ∑ p ∈ Dg03.primes J.card,
            |Dg03.corr J g (fun _ => (1:ℝ)) (j - 1) p| := by
          rw [Finset.mul_sum]
      _ ≤ (j.factorial : ℝ)⁻¹ * (Dg03.scale J / Dg03.C N) := by
          apply mul_le_mul_of_nonneg_left hcb (by positivity)
      _ = (Dg03.scale J / Dg03.C N) / (j.factorial : ℝ) := by ring
  have hfact_ge : ∀ j : ℕ, 1 ≤ j → (2:ℝ)^(j-1) ≤ (j.factorial : ℝ) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
        have h1 : ((n+1).factorial : ℝ) = ((n:ℝ)+1) * (n.factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        rw [h1]
        have h2 : (2:ℝ)^n = 2 * (2:ℝ)^(n-1) := by
          rw [← pow_succ', Nat.sub_add_cancel hn]
        rw [show n + 1 - 1 = n by omega, h2]
        have hn1 : (2:ℝ) ≤ (n:ℝ) + 1 := by
          have hnn : (1:ℕ) ≤ n := hn
          have hnn' : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hnn
          linarith
        have hnn : (0:ℝ) ≤ (2:ℝ)^(n-1) := by positivity
        nlinarith [ih, hn1, hnn]
  have hgeo : ∑ j ∈ Finset.Ico 1 K, (j.factorial : ℝ)⁻¹ ≤ 2 := by
    have h1 : ∀ j ∈ Finset.Ico 1 K, (j.factorial : ℝ)⁻¹ ≤ ((1/2:ℝ))^(j-1) := by
      intro j hj
      have hj1 := (Finset.mem_Ico.mp hj).1
      have hge := hfact_ge j hj1
      have hpos : (0:ℝ) < (j.factorial : ℝ) := by positivity
      have h1 : (1:ℝ) ≤ ((1/2:ℝ))^(j-1) * (j.factorial : ℝ) := by
        have h2 : ((1/2:ℝ))^(j-1) * (2:ℝ)^(j-1) = 1 := by
          rw [← mul_pow]; norm_num
        calc (1:ℝ) = ((1/2:ℝ))^(j-1) * (2:ℝ)^(j-1) := h2.symm
          _ ≤ ((1/2:ℝ))^(j-1) * (j.factorial : ℝ) :=
              mul_le_mul_of_nonneg_left hge (by positivity)
      rw [← one_div, div_le_iff₀ hpos]
      exact h1
    calc ∑ j ∈ Finset.Ico 1 K, (j.factorial : ℝ)⁻¹
        ≤ ∑ j ∈ Finset.Ico 1 K, ((1/2:ℝ))^(j-1) := Finset.sum_le_sum h1
      _ ≤ 2 := by
          have hsub : Finset.Ico 1 K = (Finset.range (K-1)).image (fun i => i+1) := by
            ext j
            simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
            constructor
            · rintro ⟨h1, h2⟩
              exact ⟨j-1, by omega, by omega⟩
            · rintro ⟨i, hi, rfl⟩
              omega
          rw [hsub, Finset.sum_image (by
            intro a ha b hb hab
            have hab' : a + 1 = b + 1 := hab
            omega)]
          simp only [Nat.add_sub_cancel]
          rw [geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1)]
          have h2v : ((1/2:ℝ) - 1) = -(1/2) := by norm_num
          rw [h2v]
          have hpow : (0:ℝ) ≤ ((1/2:ℝ))^(K-1) := by positivity
          have : (((1/2:ℝ))^(K-1) - 1) / (-(1/2)) = 2 * (1 - ((1/2:ℝ))^(K-1)) := by ring
          rw [this]; linarith
  have hsum1 : ∑ p ∈ Dg03.primes J.card,
        ∑ j ∈ Finset.Ico 1 K, |(-1:ℝ)^j * T j p|
      ≤ 2 * (Dg03.scale J / Dg03.C N) := by
    have hswap : ∑ p ∈ Dg03.primes J.card, ∑ j ∈ Finset.Ico 1 K, |(-1:ℝ)^j * T j p|
        = ∑ j ∈ Finset.Ico 1 K, ∑ p ∈ Dg03.primes J.card, |T j p| := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j hj
      apply Finset.sum_congr rfl; intro p hp
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [hswap]
    have h2 : ∑ j ∈ Finset.Ico 1 K, ∑ p ∈ Dg03.primes J.card, |T j p|
        ≤ ∑ j ∈ Finset.Ico 1 K, (Dg03.scale J / Dg03.C N) / (j.factorial : ℝ) :=
      Finset.sum_le_sum hterm
    have h3 : ∑ j ∈ Finset.Ico 1 K, (Dg03.scale J / Dg03.C N) / (j.factorial : ℝ)
        = (Dg03.scale J / Dg03.C N) * ∑ j ∈ Finset.Ico 1 K, (j.factorial : ℝ)⁻¹ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j hj; ring
    calc ∑ j ∈ Finset.Ico 1 K, ∑ p ∈ Dg03.primes J.card, |T j p|
        ≤ (Dg03.scale J / Dg03.C N) * ∑ j ∈ Finset.Ico 1 K, (j.factorial : ℝ)⁻¹ := by
          rw [← h3]; exact h2
      _ ≤ (Dg03.scale J / Dg03.C N) * 2 :=
          mul_le_mul_of_nonneg_left hgeo (div_nonneg u.scale_pos.le u.cp.le)
      _ = 2 * (Dg03.scale J / Dg03.C N) := by ring
  -- the tail
  have htail : ∑ p ∈ Dg03.primes J.card, |E p|
      ≤ (3:ℝ)^(K - 1) * Dg03.scale J / ((K - 1).factorial : ℝ) := by
    have hEp : ∀ p, |E p| ≤ ∑ x ∈ J, (Nat.choose (Dg03.m J p x - 1) (K - 1) : ℝ) := by
      intro p
      show |∑ x ∈ J, g x * (if 2 ≤ Dg03.m J p x then (Nat.choose (Dg03.m J p x - 2) (K - 1) : ℝ) else 0)|
          ≤ ∑ x ∈ J, (Nat.choose (Dg03.m J p x - 1) (K - 1) : ℝ)
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro x hx
      have hgx : |g x| ≤ 1 := hb x hx
      have hm1 : 1 ≤ Dg03.m J p x := by
        have hmem : x ∈ Dg03.H J p x := Finset.mem_filter.mpr ⟨hx, rfl⟩
        have := Finset.card_pos.mpr ⟨x, hmem⟩
        simpa [Dg03.m] using this
      have habs : |(if 2 ≤ Dg03.m J p x then (Nat.choose (Dg03.m J p x - 2) (K - 1) : ℝ) else 0)|
          ≤ (Nat.choose (Dg03.m J p x - 1) (K - 1) : ℝ) := by
        by_cases h2 : 2 ≤ Dg03.m J p x
        · rw [if_pos h2, abs_of_nonneg (by positivity)]
          have hle : Dg03.m J p x - 2 ≤ Dg03.m J p x - 1 := by omega
          exact_mod_cast Nat.choose_le_choose (K - 1) hle
        · rw [if_neg h2, abs_zero]
          exact Nat.cast_nonneg _
      calc |g x * (if 2 ≤ Dg03.m J p x then (Nat.choose (Dg03.m J p x - 2) (K - 1) : ℝ) else 0)|
          = |g x| * |(if 2 ≤ Dg03.m J p x then (Nat.choose (Dg03.m J p x - 2) (K - 1) : ℝ) else 0)| :=
            abs_mul _ _
        _ ≤ 1 * (Nat.choose (Dg03.m J p x - 1) (K - 1) : ℝ) :=
            mul_le_mul hgx habs (abs_nonneg _) (by norm_num)
        _ = (Nat.choose (Dg03.m J p x - 1) (K - 1) : ℝ) := one_mul _
    have hmass_eq : ∀ p,
        ∑ x ∈ J, (Nat.choose (Dg03.m J p x - 1) (K - 1) : ℝ)
          = (∑ x ∈ J, Dg03.D (K - 1) ((Dg03.U J p x).card)) / ((K - 1).factorial : ℝ) := by
      intro p
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro x hx
      have h1 : Dg03.D (K - 1) ((Dg03.U J p x).card)
          = ((K - 1).factorial : ℝ) * (Nat.choose (Dg03.m J p x - 1) (K - 1) : ℝ) := by
        have hcard : (Dg03.U J p x).card = Dg03.m J p x - 1 := by
          have := Dg03.U_card hx p; omega
        rw [hcard]
        exact D_eq_choose (K - 1) (Dg03.m J p x - 1)
      rw [h1]
      have hfac : ((K - 1).factorial : ℝ) ≠ 0 := by positivity
      field_simp
    calc ∑ p ∈ Dg03.primes J.card, |E p|
        ≤ ∑ p ∈ Dg03.primes J.card, ∑ x ∈ J, (Nat.choose (Dg03.m J p x - 1) (K - 1) : ℝ) :=
          Finset.sum_le_sum (fun p hp => hEp p)
      _ = (∑ p ∈ Dg03.primes J.card, ∑ x ∈ J, Dg03.D (K - 1) ((Dg03.U J p x).card))
            / ((K - 1).factorial : ℝ) := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl (fun p hp => hmass_eq p)
      _ = Dg03.mass J (K - 1) / ((K - 1).factorial : ℝ) := rfl
      _ ≤ ((3:ℝ)^(K - 1) * Dg03.scale J) / ((K - 1).factorial : ℝ) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact Dg03.mass_bound u hmix (by omega : K - 1 ≤ Dg03.K N)
      _ = (3:ℝ)^(K - 1) * Dg03.scale J / ((K - 1).factorial : ℝ) := rfl
  -- combine
  calc (∑ p ∈ Dg03.primes J.card,
        |(((J.filter (fun x => Dg03.m J p x = 1)).filter Nat.Prime).card : ℝ)
          - ((J.filter (fun x => Dg03.m J p x = 1)).card : ℝ)
            * ((J.filter Nat.Prime).card : ℝ) / (J.card : ℝ)|)
      = ∑ p ∈ Dg03.primes J.card,
          |∑ x ∈ J, g x * (if Dg03.m J p x = 1 then (1:ℝ) else 0)| := by
        apply Finset.sum_congr rfl; intro p hp; rw [herr_eq p]
    _ = ∑ p ∈ Dg03.primes J.card,
          |(∑ j ∈ Finset.range K, (-1:ℝ)^j * T j p) + (-1:ℝ)^K * E p| := by
        apply Finset.sum_congr rfl; intro p hp; rw [hexp p hp]
    _ ≤ ∑ p ∈ Dg03.primes J.card,
          ((∑ j ∈ Finset.Ico 1 K, |(-1:ℝ)^j * T j p|) + |E p|) := by
        apply Finset.sum_le_sum
        intro p hp
        rw [hdrop p]
        have h1 : |(∑ j ∈ Finset.Ico 1 K, (-1:ℝ)^j * T j p) + (-1:ℝ)^K * E p|
            ≤ |∑ j ∈ Finset.Ico 1 K, (-1:ℝ)^j * T j p| + |(-1:ℝ)^K * E p| := abs_add_le _ _
        have h2 : |(-1:ℝ)^K * E p| = |E p| := by
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        have h3 : |∑ j ∈ Finset.Ico 1 K, (-1:ℝ)^j * T j p|
            ≤ ∑ j ∈ Finset.Ico 1 K, |(-1:ℝ)^j * T j p| := Finset.abs_sum_le_sum_abs _ _
        rw [h2] at h1
        linarith
    _ = (∑ p ∈ Dg03.primes J.card, ∑ j ∈ Finset.Ico 1 K, |(-1:ℝ)^j * T j p|)
          + ∑ p ∈ Dg03.primes J.card, |E p| := Finset.sum_add_distrib
    _ ≤ 2 * (Dg03.scale J / Dg03.C N)
          + (3:ℝ)^(K - 1) * Dg03.scale J / ((K - 1).factorial : ℝ) := by
        exact add_le_add hsum1 htail
    _ = Dg03.scale J * (2 / Dg03.C N
          + (3:ℝ)^(K - 1) / ((K - 1).factorial : ℝ)) := by ring


end Ed03

set_option maxHeartbeats 8000000 in
theorem Conjectures.TriangleLogSaving.Ed03 : (open scoped Classical in
let rough := fun n x : ℕ => ∀ p ∈ Finset.Icc 2 n, Nat.Prime p → p^3 ≤ n → ¬ p ∣ x
∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 8 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
 let T := (N:ℝ)/(Real.log N)^2
 let R := (N:ℝ)/Nat.totient N
 let J := (Finset.Icc 1 (N-1)).filter fun x =>
   N ≤ 3*x ∧ 3*x ≤ 2*N ∧ rough N x ∧ rough N (N-x)
 let S := (Finset.Ico J.card (2*J.card)).filter Nat.Prime
 let M := J.card
 let m := fun p a : ℕ => (J.filter fun y => y % p = a % p).card
 let count := fun B : Finset ℕ => (B.filter Nat.Prime).card
 let err := fun p : ℕ =>
  let A := J.filter fun x => m p x = 1
  if M = 0 then (0:ℝ) else |(count A:ℝ) - (A.card:ℝ)*count J/M|
 (∑ p ∈ S, err p) ≤ ε*S.card*T*R) := by
  classical
  intro rough ε hε
  obtain ⟨CJ, hCJpos, hCJ⟩ := Ed03.card_J_eventually
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp Dg03.large_eventually
  obtain ⟨N2, hN2⟩ := Dg03.brun
  obtain ⟨N3, hN3⟩ := Dg03.mix
  obtain ⟨m0, hm0⟩ := Dg03.prime_mass
  obtain ⟨NcJ, hNcJ⟩ := Filter.eventually_atTop.mp hCJ
  have hRtop : Tendsto (fun N : ℕ => (Dg03.R N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp Dg03.R_top
  have hLtop : Tendsto (fun N : ℕ => (Dg03.L N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp Dg03.L_top
  have evBase : ∀ᶠ N : ℕ in atTop,
      N1 ≤ N ∧ N2 ≤ N ∧ N3 ≤ N ∧ m0^2 ≤ N ∧ 8 ≤ N ∧ NcJ ≤ N := by
    filter_upwards [eventually_ge_atTop N1, eventually_ge_atTop N2,
      eventually_ge_atTop N3, eventually_ge_atTop (m0^2),
      eventually_ge_atTop 8, eventually_ge_atTop NcJ] with N a1 a2 a3 a4 a5 a6
    exact ⟨a1, a2, a3, a4, a5, a6⟩
  have evR1 : ∀ᶠ N : ℕ in atTop, (1:ℝ) ≤ (Dg03.R N : ℝ) :=
    hRtop.eventually (eventually_ge_atTop 1)
  have evR2 : ∀ᶠ N : ℕ in atTop, 4 * (Real.log 2)^2 / ε ≤ (Dg03.R N : ℝ) :=
    hRtop.eventually (eventually_ge_atTop (4 * (Real.log 2)^2 / ε))
  have evR3 : ∀ᶠ N : ℕ in atTop, 4 * CJ / ε ≤ (Dg03.R N : ℝ) :=
    hRtop.eventually (eventually_ge_atTop (4 * CJ / ε))
  have evR4 : ∀ᶠ N : ℕ in atTop, 2 * CJ / (3 * ε) ≤ (Dg03.R N : ℝ) :=
    hRtop.eventually (eventually_ge_atTop (2 * CJ / (3 * ε)))
  have evL : ∀ᶠ N : ℕ in atTop, (1:ℝ) ≤ (Dg03.L N : ℝ) :=
    hLtop.eventually (eventually_ge_atTop 1)
  have evK : ∀ᶠ N : ℕ in atTop, 2 ≤ Dg03.K N ∧ 2 * 2^444 ≤ Dg03.K N := by
    have h := Dg03.K_top.eventually (eventually_ge_atTop (max 2 (2 * 2^444)))
    filter_upwards [h] with N hN
    omega
  have evAll : ∀ᶠ N : ℕ in atTop,
      (N1 ≤ N ∧ N2 ≤ N ∧ N3 ≤ N ∧ m0^2 ≤ N ∧ 8 ≤ N ∧ NcJ ≤ N)
      ∧ (1:ℝ) ≤ (Dg03.R N : ℝ)
      ∧ 4 * (Real.log 2)^2 / ε ≤ (Dg03.R N : ℝ)
      ∧ 4 * CJ / ε ≤ (Dg03.R N : ℝ)
      ∧ 2 * CJ / (3 * ε) ≤ (Dg03.R N : ℝ)
      ∧ (1:ℝ) ≤ (Dg03.L N : ℝ)
      ∧ (2 ≤ Dg03.K N ∧ 2 * 2^444 ≤ Dg03.K N) := by
    filter_upwards [evBase, evR1, evR2, evR3, evR4, evL, evK] with N h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp evAll
  refine ⟨max N₀ 8, by omega, ?_⟩
  intro N hNbig hEven
  have hN₀le : N₀ ≤ N := le_trans (le_max_left N₀ 8) hNbig
  have h8 : 8 ≤ N := le_trans (le_max_right N₀ 8) hNbig
  obtain ⟨⟨hN1le, hN2le, hN3le, hm0le, _, hNcJle⟩, hR1, hR2, hR3, hR4, hL1, hK2, hK444⟩ :=
    hN₀ N hN₀le
  have hNpos : 0 < N := by omega
  have htot_pos : 0 < Nat.totient N := Nat.totient_pos.mpr hNpos
  intro T R J S M m count err
  -- basic facts about T, R
  have hR2' : (2:ℝ) ≤ R := by
    change (2:ℝ) ≤ (N:ℝ)/Nat.totient N
    rw [le_div_iff₀ (by exact_mod_cast htot_pos)]
    have hle := Ed03.total_half_le N hEven hNpos
    have hcast : ((2 * Nat.totient N : ℕ) : ℝ) ≤ (N:ℝ) := by exact_mod_cast hle
    push_cast at hcast
    linarith
  have hTpos : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hTnn : (0:ℝ) ≤ T := by
    change (0:ℝ) ≤ (N:ℝ)/(Real.log N)^2
    positivity
  have hRnn : (0:ℝ) ≤ R := by
    change (0:ℝ) ≤ (N:ℝ)/Nat.totient N
    have : (0:ℝ) < (Nat.totient N : ℝ) := by exact_mod_cast htot_pos
    positivity
  by_cases hM0 : M = 0
  · have herrzero : ∀ p ∈ S, err p = 0 := by
      intro p hp
      have hM' : M = J.card := rfl
      change (let A := J.filter fun x => m p x = 1; if M = 0 then (0:ℝ) else _) = 0
      rw [if_pos hM0]
    rw [Finset.sum_eq_zero herrzero]
    have hnn : (0:ℝ) ≤ ε * (S.card:ℝ) * T * R := by positivity
    linarith
  · have hMpos : 0 < J.card := by
      have hM' : M = J.card := rfl
      omega
    by_cases hWcase : N ≤ J.card * Dg03.W N
    · -- Case B
      have hLarge : Dg03.Large N := hN1 N hN1le
      obtain ⟨ν, hflat, hlow⟩ := hN2 N hN2le
      have hmix : Dg03.Mixing N ν := hN3 N hN3le ν hflat
      have hJsub : J ⊆ Dg03.X N := by
        intro x hx
        have hx' := hx
        change x ∈ (Finset.Icc 1 (N-1)).filter (fun x =>
          N ≤ 3*x ∧ 3*x ≤ 2*N ∧ rough N x ∧ rough N (N-x)) at hx'
        rw [Finset.mem_filter] at hx'
        obtain ⟨hxI, _⟩ := hx'
        obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.mp hxI
        exact Finset.mem_Icc.mpr ⟨hx1, by omega⟩
      have hlower : ∀ x ∈ J, 1 ≤ Dg03.dens N * ν (x:ℤ) := by
        intro x hx
        have hx' := hx
        change x ∈ (Finset.Icc 1 (N-1)).filter (fun x =>
          N ≤ 3*x ∧ 3*x ≤ 2*N ∧ rough N x ∧ rough N (N-x)) at hx'
        rw [Finset.mem_filter] at hx'
        obtain ⟨hxI, h1, h2, h3, h4⟩ := hx'
        have hlow' := hlow x hxI h3 h4
        have hRpos : (0:ℝ) < (Dg03.R N : ℝ) := by linarith
        have hLpos : (0:ℝ) < (Dg03.L N : ℝ) := by linarith
        have hdens : Dg03.dens N = (Dg03.R N : ℝ)^100 / (Dg03.L N : ℝ)^2 := rfl
        have h1' : (1:ℝ) ≤ Dg03.dens N * ((Dg03.L N : ℝ)^2 / (Dg03.R N : ℝ)^100) := by
          rw [hdens]
          field_simp
          norm_num
        have h2' : (0:ℝ) ≤ Dg03.dens N := by
          rw [hdens]; positivity
        calc (1:ℝ) ≤ Dg03.dens N * ((Dg03.L N : ℝ)^2 / (Dg03.R N : ℝ)^100) := h1'
          _ ≤ Dg03.dens N * ν (x:ℤ) := mul_le_mul_of_nonneg_left hlow' h2'
      have hp : (J.card:ℝ) ≤ 4 * ∑ p ∈ Dg03.primes J.card, Real.log p := by
        apply hm0
        exact hLarge.sqrt_le hWcase hm0le
      have u : Dg03.Setup N J ν := Dg03.Setup_of_pool hLarge hflat hJsub hlower hWcase hp
      have hcb := Ed03.core_bound u hmix hK2
      -- bracket bounds
      have hbr1 : 2 / Dg03.C N ≤ ε / (2 * CJ) := by
        have hCeq : Dg03.C N = (Dg03.R N : ℝ)^(1000 * Dg03.K N) := rfl
        have hCN : 4 * CJ / ε ≤ Dg03.C N := by
          rw [hCeq]
          calc 4 * CJ / ε ≤ (Dg03.R N : ℝ) := hR3
            _ = (Dg03.R N : ℝ)^1 := (pow_one _).symm
            _ ≤ (Dg03.R N : ℝ)^(1000 * Dg03.K N) := by
                apply pow_le_pow_right₀ hR1
                have hk1 : 1 ≤ Dg03.K N := by omega
                omega
        have h1 : (2:ℝ) / Dg03.C N ≤ 2 / (4 * CJ / ε) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hCN
        have h2 : (2:ℝ) / (4 * CJ / ε) = ε / (2 * CJ) := by
          field_simp
          ring
        linarith
      have hbr2 : (3:ℝ)^(Dg03.K N - 1) / ((Dg03.K N - 1).factorial : ℝ) ≤ ε / (2 * CJ) := by
        set K := Dg03.K N with hKdef
        have hfac := Dg03.factorial_bound N hK444
        have hKleR : K ≤ Dg03.R N := Dg03.kR N
        have hRpos : (0:ℝ) < (Dg03.R N : ℝ) := by linarith
        have hKcast : (K:ℝ) ≤ (Dg03.R N : ℝ) := by exact_mod_cast hKleR
        have hstep1 : (3:ℝ)^K / (K.factorial : ℝ) ≤ 1 / (Dg03.R N : ℝ)^110 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h1 : (3:ℝ)^K * (Dg03.R N : ℝ)^110 ≤ (K.factorial : ℝ) := by
            rw [mul_comm]; exact hfac
          linarith [h1]
        have hstep2 : (3:ℝ)^(K - 1) / ((K - 1).factorial : ℝ)
            = ((K:ℝ)/3) * ((3:ℝ)^K / (K.factorial : ℝ)) := by
          have hK1 : 1 ≤ K := by omega
          have hK' : K = (K-1)+1 := by omega
          have hfac2 : (K.factorial : ℝ) = (K:ℝ) * ((K-1).factorial : ℝ) := by
            rw [hK', Nat.factorial_succ]; push_cast; ring
          rw [hfac2, hK', pow_succ]
          push_cast
          have hfac3 : ((K-1).factorial : ℝ) ≠ 0 := by positivity
          field_simp
        rw [hstep2]
        have hstep3 : ((K:ℝ)/3) * ((3:ℝ)^K / (K.factorial : ℝ))
            ≤ ((Dg03.R N : ℝ)/3) * (1 / (Dg03.R N : ℝ)^110) := by
          apply mul_le_mul
          · linarith [hKcast]
          · exact hstep1
          · positivity
          · positivity
        have hstep4 : ((Dg03.R N : ℝ)/3) * (1 / (Dg03.R N : ℝ)^110) ≤ ε / (2 * CJ) := by
          have hR110 : (Dg03.R N : ℝ)^110 = (Dg03.R N : ℝ) * (Dg03.R N : ℝ)^109 := by
            rw [show (110:ℕ) = 109 + 1 by norm_num, pow_succ']
          have hR109 : (Dg03.R N : ℝ) ≤ (Dg03.R N : ℝ)^109 := by
            calc (Dg03.R N : ℝ) = (Dg03.R N : ℝ)^1 := (pow_one _).symm
              _ ≤ (Dg03.R N : ℝ)^109 := pow_le_pow_right₀ hR1 (by norm_num)
          have heq : ((Dg03.R N : ℝ)/3) * (1 / (Dg03.R N : ℝ)^110)
              = 1/(3 * (Dg03.R N : ℝ)^109) := by
            rw [hR110]
            field_simp
          rw [heq]
          have h1 : (1:ℝ)/(3 * (Dg03.R N : ℝ)^109) ≤ 1/(3 * (Dg03.R N : ℝ)) := by
            apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
            exact mul_le_mul_of_nonneg_left hR109 (by norm_num)
          have h2 : (1:ℝ)/(3 * (Dg03.R N : ℝ)) ≤ ε/(2*CJ) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have h := mul_le_mul_of_nonneg_left hR4 (by positivity : (0:ℝ) ≤ 3 * ε)
            have heq : 3 * ε * (2 * CJ / (3 * ε)) = 2 * CJ := by field_simp
            rw [heq] at h
            linarith [h]
          linarith
        linarith
      have hbr : 2 / Dg03.C N
          + (3:ℝ)^(Dg03.K N - 1) / ((Dg03.K N - 1).factorial : ℝ) ≤ ε / CJ := by
        have h := add_le_add hbr1 hbr2
        have heq : ε / (2 * CJ) + ε / (2 * CJ) = ε / CJ := by
          field_simp
          ring
        linarith [h, heq]
      have hbrace : (2 / Dg03.C N
          + (3:ℝ)^(Dg03.K N - 1) / ((Dg03.K N - 1).factorial : ℝ)) ≤ ε / CJ := hbr
      have hJcard := hNcJ N hNcJle
      have hJcard' : (J.card:ℝ) ≤ CJ * R * T := by
        have hJeq : J = (Finset.Icc 1 (N-1)).filter (fun x =>
            N ≤ 3*x ∧ 3*x ≤ 2*N ∧ Dg03.rough N x ∧ Dg03.rough N (N-x)) := by
          apply Finset.filter_congr
          intro x hx
          simp only [rough, Dg03.rough]
        rw [hJeq]
        exact hJcard
      have hSC : (S.card:ℝ) = ((Dg03.primes J.card).card : ℝ) := rfl
      have herr_eq : ∀ p, err p
          = |(((J.filter (fun x => Dg03.m J p x = 1)).filter Nat.Prime).card : ℝ)
              - ((J.filter (fun x => Dg03.m J p x = 1)).card : ℝ)
                * ((J.filter Nat.Prime).card : ℝ) / (J.card : ℝ)| := by
        intro p
        have hM' : M = J.card := rfl
        have hm' : ∀ a, m p a = Dg03.m J p a := fun a => rfl
        change (let A := J.filter fun x => m p x = 1;
          if M = 0 then (0:ℝ) else |(count A:ℝ) - (A.card:ℝ)*count J/M|) = _
        rw [if_neg hM0]
        simp only [count, hm']
        rfl
      calc ∑ p ∈ S, err p
          = ∑ p ∈ Dg03.primes J.card,
              |(((J.filter (fun x => Dg03.m J p x = 1)).filter Nat.Prime).card : ℝ)
                - ((J.filter (fun x => Dg03.m J p x = 1)).card : ℝ)
                  * ((J.filter Nat.Prime).card : ℝ) / (J.card : ℝ)| := by
              apply Finset.sum_congr rfl
              intro p hp
              exact herr_eq p
        _ ≤ Dg03.scale J * (2 / Dg03.C N
              + (3:ℝ)^(Dg03.K N - 1) / ((Dg03.K N - 1).factorial : ℝ)) := hcb
        _ ≤ (CJ * R * T) * (S.card:ℝ) * (ε / CJ) := by
              have hscale : Dg03.scale J = (J.card:ℝ) * (S.card:ℝ) := by
                simp only [Dg03.scale, hSC]
              rw [hscale]
              have hScard_nn : (0:ℝ) ≤ (S.card:ℝ) := by positivity
              have hbr_nn : (0:ℝ) ≤ 2 / Dg03.C N
                  + (3:ℝ)^(Dg03.K N - 1) / ((Dg03.K N - 1).factorial : ℝ) := by
                have h1 : (0:ℝ) ≤ 2 / Dg03.C N := by
                  have : (0:ℝ) < Dg03.C N := by
                    have := Dg03.Setup.scale_pos u
                    have := Dg03.Setup.M2 u
                    have := u.cp
                    positivity
                  positivity
                have h2 : (0:ℝ) ≤ (3:ℝ)^(Dg03.K N - 1) / ((Dg03.K N - 1).factorial : ℝ) := by positivity
                linarith
              have h1 : (J.card:ℝ) * (S.card:ℝ) * (2 / Dg03.C N
                    + (3:ℝ)^(Dg03.K N - 1) / ((Dg03.K N - 1).factorial : ℝ))
                  ≤ (CJ * R * T) * (S.card:ℝ) * (ε / CJ) := by
                have hA : (J.card:ℝ) * (S.card:ℝ) ≤ (CJ * R * T) * (S.card:ℝ) :=
                  mul_le_mul_of_nonneg_right hJcard' hScard_nn
                have hB : (J.card:ℝ) * (S.card:ℝ) * (2 / Dg03.C N
                      + (3:ℝ)^(Dg03.K N - 1) / ((Dg03.K N - 1).factorial : ℝ))
                    ≤ ((CJ * R * T) * (S.card:ℝ)) * (ε / CJ) := by
                  apply mul_le_mul hA hbr hbr_nn (by positivity)
                calc (J.card:ℝ) * (S.card:ℝ) * (2 / Dg03.C N
                      + (3:ℝ)^(Dg03.K N - 1) / ((Dg03.K N - 1).factorial : ℝ))
                    ≤ ((CJ * R * T) * (S.card:ℝ)) * (ε / CJ) := hB
                  _ = (CJ * R * T) * (S.card:ℝ) * (ε / CJ) := by ring
              linarith [h1]
        _ = ε * (S.card:ℝ) * T * R := by
              have hCJne : CJ ≠ 0 := ne_of_gt hCJpos
              field_simp
    · -- Case A: J.card * W N < N
      push_neg at hWcase
      have hWdef : (Dg03.W N : ℝ) = (Dg03.R N : ℝ) * (Dg03.L N : ℝ)^2 := by
        simp only [Dg03.W]; push_cast; ring
      have hWpos : (0:ℝ) < (Dg03.W N : ℝ) := by
        rw [hWdef]
        have hRpos : (0:ℝ) < (Dg03.R N : ℝ) := by linarith
        have hLpos : (0:ℝ) < (Dg03.L N : ℝ) := by linarith
        positivity
      have herr_le : ∀ p ∈ S, err p ≤ (J.card:ℝ) := by
        intro p hp
        have hM' : M = J.card := rfl
        have he : err p = |(count (J.filter fun x => m p x = 1) : ℝ)
            - ((J.filter fun x => m p x = 1).card : ℝ) * (count J : ℝ) / (M:ℝ)| := by
          change (let A := J.filter fun x => m p x = 1;
            if M = 0 then (0:ℝ) else |(count A:ℝ) - (A.card:ℝ)*count J/M|) = _
          rw [if_neg hM0]
        rw [he]
        set A := J.filter (fun x => m p x = 1) with hA
        have hAcard : A.card ≤ J.card := Finset.card_le_card (Finset.filter_subset _ _)
        have hcntA : count A ≤ A.card := Finset.card_le_card (Finset.filter_subset _ _)
        have hcntJ : count J ≤ J.card := Finset.card_le_card (Finset.filter_subset _ _)
        have hMR : (0:ℝ) < (M:ℝ) := by
          rw [hM']; exact_mod_cast hMpos
        have ha : (count A : ℝ) ≤ (M:ℝ) := by
          have h1 : count A ≤ J.card := le_trans hcntA hAcard
          have h2 : (count A : ℝ) ≤ (J.card:ℝ) := by exact_mod_cast h1
          simpa [hM'] using h2
        have ha0 : (0:ℝ) ≤ (count A : ℝ) := by positivity
        have hb1 : (A.card : ℝ) ≤ (M:ℝ) := by
          have h2 : (A.card : ℝ) ≤ (J.card:ℝ) := by exact_mod_cast hAcard
          simpa [hM'] using h2
        have hb2 : (count J : ℝ) ≤ (M:ℝ) := by
          have h2 : (count J : ℝ) ≤ (J.card:ℝ) := by exact_mod_cast hcntJ
          simpa [hM'] using h2
        have hb0 : (0:ℝ) ≤ (A.card:ℝ) * (count J:ℝ) / (M:ℝ) :=
          div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (le_of_lt hMR)
        have hb : (A.card:ℝ) * (count J:ℝ) / (M:ℝ) ≤ (M:ℝ) := by
          rw [div_le_iff₀ hMR]
          nlinarith [hb1, hb2]
        rw [abs_le]
        constructor <;> linarith [ha, hb, ha0, hb0]
      have hWbound : (N:ℝ) / (Dg03.W N : ℝ) ≤ ε * T * R := by
        have hlogN_le : Real.log N ≤ 2 * Real.log 2 * (Dg03.L N : ℝ) := by
          have hLt' : (N:ℝ) < (2:ℝ)^(Dg03.L N + 1) := by
            have h := Nat.lt_pow_succ_log_self one_lt_two N
            exact_mod_cast h
          have h1 : Real.log N ≤ ((Dg03.L N : ℝ) + 1) * Real.log 2 := by
            calc Real.log N ≤ Real.log ((2:ℝ)^(Dg03.L N + 1)) := Real.log_le_log (by positivity) hLt'.le
              _ = ((Dg03.L N + 1 : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
              _ = ((Dg03.L N : ℝ) + 1) * Real.log 2 := by push_cast; ring
          nlinarith [h1, hL1, Real.log_pos one_lt_two]
        have hLsq : (Real.log N)^2 ≤ 4 * (Real.log 2)^2 * (Dg03.L N : ℝ)^2 := by
          have h0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
          calc (Real.log N)^2 ≤ (2 * Real.log 2 * (Dg03.L N : ℝ))^2 :=
                pow_le_pow_left₀ h0 hlogN_le 2
            _ = 4 * (Real.log 2)^2 * (Dg03.L N : ℝ)^2 := by ring
        have h4 : 4 * (Real.log 2)^2 ≤ ε * (Dg03.R N : ℝ) := by
          have hRge : (4:ℝ) * (Real.log 2)^2 / ε ≤ (Dg03.R N : ℝ) := hR2
          have hmul := mul_le_mul_of_nonneg_left hRge hε.le
          have heq : ε * (4 * (Real.log 2)^2 / ε) = 4 * (Real.log 2)^2 := by
            field_simp
          rwa [heq] at hmul
        have h5 : 4 * (Real.log 2)^2 ≤ ε * R * (Dg03.R N : ℝ) := by
          have hnn : (0:ℝ) ≤ 4 * (Real.log 2)^2 := by positivity
          have := mul_le_mul_of_nonneg_right h4 (show (0:ℝ) ≤ R by linarith)
          nlinarith [h4, hR2', hnn]
        have hW : (Real.log N)^2 ≤ ε * R * (Dg03.W N : ℝ) := by
          calc (Real.log N)^2 ≤ 4 * (Real.log 2)^2 * (Dg03.L N : ℝ)^2 := hLsq
            _ ≤ (ε * R * (Dg03.R N : ℝ)) * (Dg03.L N : ℝ)^2 :=
                mul_le_mul_of_nonneg_right h5 (by positivity)
            _ = ε * R * (Dg03.W N : ℝ) := by rw [hWdef]; ring
        rw [div_le_iff₀ hWpos]
        have hlogpos : 0 < (Real.log N)^2 := by positivity
        have hmul := mul_le_mul_of_nonneg_left hW (by positivity : (0:ℝ) ≤ (N:ℝ)/(Real.log N)^2)
        rw [div_mul_cancel₀ _ hlogpos.ne'] at hmul
        calc (N:ℝ) ≤ (N:ℝ)/(Real.log N)^2 * (ε * R * (Dg03.W N : ℝ)) := hmul
          _ = ε * ((N:ℝ)/(Real.log N)^2) * R * (Dg03.W N : ℝ) := by ring
          _ = ε * T * R * (Dg03.W N : ℝ) := rfl
      calc ∑ p ∈ S, err p
          ≤ ∑ p ∈ S, (J.card:ℝ) := Finset.sum_le_sum herr_le
        _ = (S.card:ℝ) * (J.card:ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (S.card:ℝ) * ((N:ℝ)/(Dg03.W N : ℝ)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              rw [le_div_iff₀ hWpos]
              exact_mod_cast (le_of_lt hWcase)
        _ ≤ (S.card:ℝ) * (ε * T * R) :=
              mul_le_mul_of_nonneg_left hWbound (by positivity)
        _ = ε * (S.card:ℝ) * T * R := by ring

