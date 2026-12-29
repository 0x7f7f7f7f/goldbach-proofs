import Conjectures.TriangleLogSaving.Dg03.Growth
import Mathlib.NumberTheory.LSeries.WeakPNT

namespace Dg03

open Filter Finset
noncomputable section
variable {N : ℕ} {J : Finset ℕ} {ν : ℤ → ℝ}

lemma prime_mass : ∃ m₀ : ℕ, ∀ M : ℕ, m₀ ≤ M →
    (M:ℝ) ≤ 4 * (∑ p ∈ primes M, Real.log p) := by
  have ht := Chebyshev.tendsto_theta_div_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨m₀,h⟩ := eventually_atTop.mp
    ((ht.eventually (lt_mem_nhds (by norm_num : (7:ℝ)/8 < 1))).and
    (ht.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 9/8))))
  refine ⟨max m₀ 10, fun M hM => ?_⟩
  have hm : 10 ≤ M := by omega
  let T := 2*M-1
  have htm : M ≤ T := by unfold T; omega
  have h₁ : (7:ℝ)/8 < Chebyshev.theta T / T := (h T (by omega)).1
  have h₂ : Chebyshev.theta M / M < (9:ℝ)/8 := (h M (by omega)).2
  rw [lt_div_iff₀ (by exact_mod_cast (by omega : 0 < T))] at h₁
  rw [div_lt_iff₀ (by exact_mod_cast (by omega : 0 < M))] at h₂
  have hd : (M:ℝ) ≤ 4 * (Chebyshev.theta T - Chebyshev.theta M) := by
    have he : (T:ℝ) = 2*M-1 := by
      unfold T
      rw [Nat.cast_sub (by omega)]
      push_cast
      rfl
    linarith [show (10:ℝ) ≤ M by exact_mod_cast hm]
  apply hd.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 4)
  simp only [Chebyshev.theta, Nat.floor_natCast]
  have inc : (Ioc 0 M).filter Nat.Prime ⊆ (Ioc 0 T).filter Nat.Prime := by
    intro p hp
    simp only [mem_filter,mem_Ioc] at *
    exact ⟨⟨hp.1.1,hp.1.2.trans htm⟩,hp.2⟩
  rw [← sum_sdiff_eq_sub inc]
  refine sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro p hp
    obtain ⟨a,b⟩ := mem_sdiff.mp hp
    obtain ⟨a,hprime⟩ := mem_filter.mp a
    obtain ⟨hpos,hle⟩ := mem_Ioc.mp a
    have hnc : ¬ p ≤ M := fun h => b (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpos,h⟩,hprime⟩)
    exact mem_filter.mpr ⟨mem_Ico.mpr (by unfold T at hle; omega),hprime⟩
  · intro p hp _
    exact Real.log_nonneg (Nat.one_le_cast.mpr (mem_filter.mp hp).2.pos)

set_option maxRecDepth 4096 in
lemma from_rough (u : Large N) (hn : Flat N ν)
    (hJ : J ⊆ X N) (hν : ∀ x ∈ J, 1 ≤ dens N * ν x) :
    (J.card:ℝ) ≤ 2 * N * dens N := by
  have h := hn.2 {0} (by
      rw [card_singleton]
      exact one_le_pow₀ (by have := u.r10; omega))
    (by simp) (by
      have h := u.np
      have he : N ≠ 0 := by exact_mod_cast h.ne'
      simp; omega) 1 N le_rfl
  rw [sum_int'] at h
  simp only [prod_singleton,add_zero] at h
  have hs : (∑ x ∈ X N, ν x) ≤ 2*N := by
    have ht : (1:ℝ) ≤ (L N:ℝ)^(R N^5) := one_le_pow₀ (by linarith [u.l])
    linarith [le_abs_self ((∑ x ∈ X N, ν x) - (N:ℝ)),
      div_le_self (Nat.cast_nonneg (α:=ℝ) N) ht]
  calc
    _ = ∑ _x ∈ J, (1:ℝ) := by simp
    _ ≤ ∑ x ∈ J, dens N * ν x := sum_le_sum hν
    _ ≤ ∑ x ∈ X N, dens N * ν x := sum_le_sum_of_subset_of_nonneg hJ
      (fun x _ _ => mul_nonneg u.dp.le (hn.1 _).1)
    _ ≤ _ := by
      rw [← mul_sum, mul_comm (2*(N:ℝ))]
      exact mul_le_mul_of_nonneg_left hs u.dp.le

lemma Large.Wsq (u : Large N) : W N ^ 2 ≤ N := by
  have hl : 1 ≤ L N := by have := u.r10; have := rL N; omega
  calc
    _ ≤ (L N ^ 3)^2 := Nat.pow_le_pow_left (Wle _) _
    _ = L N ^ 6 := by rw [← pow_mul]
    _ ≤ L N ^ 10 := Nat.pow_le_pow_right hl (by decide)
    _ ≤ _ := u.ln

lemma Large.sqrt_le (u : Large N) {m : ℕ} (h : N ≤ m * W N) {t : ℕ} (ht : t^2 ≤ N) :
    t ≤ m := by
  have hN : 0 < N := by exact_mod_cast u.np
  have hw : 0 < W N := Nat.pos_of_mul_pos_left (hN.trans_le h)
  have hw' : W N ≤ m := by
    apply le_of_mul_le_mul_right _ hw
    rw [← sq]
    exact u.Wsq.trans h
  have htm : t^2 ≤ m^2 := ht.trans (h.trans (by rw [sq]; gcongr))
  nlinarith

set_option maxRecDepth 4096 in
lemma Large.small (u : Large N) : 4 * dens N ≤ 1 := by
  have hc := u.c
  have h := u.l
  have ht : (R N:ℝ)^100 ≤ (L N:ℝ) :=
    (pow_le_pow_right₀ (by linarith [u.r]) (by decide : (100:ℕ) ≤ 1000)).trans
      (u.cbig.trans u.cl)
  rw [dens, ← mul_div_assoc, div_le_iff₀ (pow_pos u.lp _)]
  nlinarith

set_option maxRecDepth 4096 in
lemma Setup_of_pool (u : Large N) (hn : Flat N ν) (hJ : J ⊆ X N)
    (hν : ∀ x ∈ J, 1 ≤ dens N * ν x) (hm : N ≤ J.card * W N)
    (hp : (J.card:ℝ) ≤ 4 * ∑ p ∈ primes J.card, Real.log p) :
    Setup N J ν := by
  have h₁ := from_rough u hn hJ hν
  have h₂ : 2 * J.card ≤ N := by
    have hd : 2 * (J.card:ℝ) ≤ N := by
      linarith [mul_le_mul_of_nonneg_left u.small (Nat.cast_nonneg (α:=ℝ) N)]
    exact_mod_cast hd
  have hsub : primes J.card ⊆ X N := by
    intro p hp
    obtain ⟨hi, hp⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨hp.pos,(mem_Ico.mp hi).2.le.trans h₂⟩
  have hr := u.r10
  have hl := rL N
  have hl' := lN N
  refine ⟨u,hn,hJ,hν,u.sqrt_le hm (by norm_num; omega),h₁,hm,hsub,?_⟩
  apply hp.trans
  have ht : (∑ p ∈ primes J.card, Real.log p) ≤ (primes J.card).card * (2 * (L N:ℝ)) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun p h => ?_
    have h' := mem_Icc.mp (hsub h)
    exact (Real.log_le_log (by exact_mod_cast (show 0 < p from h'.1)) (Nat.cast_le.mpr h'.2)).trans
      (log_le _ (by omega))
  apply (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 4)).trans
  linarith [mul_le_mul_of_nonneg_left (show (8:ℝ) ≤ C N by linarith [u.c])
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) (primes J.card).card) u.lp.le)]

end
end Dg03
