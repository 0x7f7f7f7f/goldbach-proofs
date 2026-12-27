import Conjectures.Goldbach.JointshiftUniformThirteen.Band

/-!
SPDX-License-Identifier: Apache-2.0
Prime volume at both real endpoints of a fixed interval. The estimate
for the prime factors of the target is adapted from Goldbach-Proofs,
SynthTwf5over8CompressedWindowParityReduction/Pool.lean at ca30c38203.
-/

noncomputable section
open Finset Filter Real Chebyshev
open scoped Topology
namespace J13.WinCount

private lemma theta_ratio {a : ℝ} (ha : 0 < a) :
    Tendsto (fun N : ℕ => theta (a*(N:ℝ)) / (N:ℝ)) atTop (𝓝 a) := by
  have h := (tendsto_theta_div_atTop.comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop ha)).mul_const a
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  change theta (a*(N:ℝ)) / (a*N) * a = theta (a*(N:ℝ)) / N
  field_simp

private lemma union_log (A B : Finset ℕ) :
    ∑ p ∈ A ∪ B, log p ≤ (∑ p ∈ A, log p) + ∑ p ∈ B, log p := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun p _ => Real.log_natCast_nonneg p)

private lemma pool_cover (u : Band) {N : ℕ} (hN : 0 < N) :
    Nat.primesLE ⌊(1-u.A)*(N:ℝ)⌋₊ ⊆
      pool u N ∪ Nat.primesLE ⌊(1-u.B)*(N:ℝ)⌋₊ ∪ N.primeFactors := by
  intro p hp
  obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp hp
  by_cases hd : p ∣ N
  · exact mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hpr,hd,hN.ne'⟩)
  refine mem_union_left _ ?_
  by_cases hv : p ≤ ⌊(1-u.B)*(N:ℝ)⌋₊
  · exact mem_union_right _ (Nat.mem_primesLE.mpr ⟨hv,hpr⟩)
  have hx := mul_nonneg (sub_nonneg.mpr u.lt_one.le) (Nat.cast_nonneg (α:=ℝ) N)
  have hl := Nat.ceil_le.mpr ((Nat.floor_lt hx).mp (lt_of_not_ge hv)).le
  have hlo : u.lo N < p := by
    unfold Band.lo
    have := hpr.pos
    omega
  exact mem_union_left _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo,hle⟩,
    hpr,(hpr.coprime_iff_not_dvd.mpr hd).symm⟩)

private lemma volume_floor (u : Band) {N : ℕ} (hN : 0 < N) :
    theta ((1-u.A)*(N:ℝ)) ≤ volume u N + theta ((1-u.B)*(N:ℝ)) + log N := by
  have hp (p : ℕ) (h : p ∈ N.primeFactors) : 0 < (p : ℝ) := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors h).pos
  have hdiv : ∑ p ∈ N.primeFactors, log p ≤ log N := by
    rw [← log_prod (fun p h => (hp p h).ne')]
    exact log_le_log (prod_pos hp)
      (by rw [← Nat.cast_prod]; exact_mod_cast Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N))
  rw [theta_eq_sum_primesLE, theta_eq_sum_primesLE]
  refine (sum_le_sum_of_subset_of_nonneg (pool_cover u hN)
    (fun p _ _ => Real.log_natCast_nonneg p)).trans ?_
  exact (union_log _ _).trans (add_le_add (union_log _ _) hdiv)

private lemma volume_ceil (u : Band) {N : ℕ} (hN : 0 < N)
    {a : ℝ} (ha : 0 < a) (hb : a < 1-u.B) :
    volume u N + theta (a*(N:ℝ)) ≤ theta ((1-u.A)*(N:ℝ)) := by
  let T := Nat.primesLE ⌊a*(N:ℝ)⌋₊
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have he (p : ℕ) (hp : p ∈ T) : (p:ℝ) < (1-u.B)*(N:ℝ) := by
    have hl := (Nat.le_floor_iff (mul_nonneg ha.le hn.le)).mp (Nat.mem_primesLE.mp hp).1
    exact hl.trans_lt (mul_lt_mul_of_pos_right hb hn)
  have hd : Disjoint (pool u N) T := by
    refine disjoint_left.mpr ?_
    intro p hp ht
    obtain ⟨⟨_,hpn,_,hl⟩,_⟩ := mem_pool.mp hp
    rw [Nat.cast_sub hpn.le] at hl
    linarith only [hl,he p ht]
  have hs : pool u N ∪ T ⊆ Nat.primesLE ⌊(1-u.A)*(N:ℝ)⌋₊ := by
    intro p hp
    rcases mem_union.mp hp with hp|hp
    · obtain ⟨hm,hpr,_⟩ := mem_filter.mp hp
      exact Nat.mem_primesLE.mpr ⟨(mem_Ioc.mp hm).2,hpr⟩
    · have hh := mul_lt_mul_of_pos_right (sub_lt_sub_left u.lt (1:ℝ)) hn
      exact Nat.mem_primesLE.mpr
        ⟨Nat.le_floor ((he p hp).trans hh).le,(Nat.mem_primesLE.mp hp).2⟩
  rw [theta_eq_sum_primesLE,theta_eq_sum_primesLE,volume,← sum_union hd]
  exact sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => Real.log_natCast_nonneg p)

theorem volume_lower (u : Band) {c : ℝ} (hc : c < u.B-u.A) :
    ∀ᶠ N : ℕ in atTop, c * (N:ℝ) ≤ volume u N := by
  have h₁ := theta_ratio (sub_pos.mpr (u.lt.trans u.lt_one))
  have h₂ := theta_ratio (sub_pos.mpr u.lt_one)
  have h₃ := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h := (h₁.sub h₂).sub h₃
  have ht : c < (1-u.A) - (1-u.B) - 0 := by linarith
  filter_upwards [h.eventually (eventually_gt_nhds ht),eventually_gt_atTop 0] with N he hn
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  change c < theta ((1-u.A)*(N:ℝ))/N - theta ((1-u.B)*(N:ℝ))/N - log N/N at he
  rw [← sub_div,← sub_div,lt_div_iff₀ hp] at he
  linarith only [he,volume_floor u hn]

theorem volume_upper (u : Band) {c : ℝ} (hc : u.B-u.A < c) :
    ∀ᶠ N : ℕ in atTop, volume u N ≤ c * (N:ℝ) := by
  obtain ⟨a,ha,hb⟩ := exists_between (max_lt (sub_pos.mpr u.lt_one)
    (show 1-u.A-c < 1-u.B by linarith))
  obtain ⟨ha₀,ha'⟩ := max_lt_iff.mp ha
  have h := (theta_ratio (sub_pos.mpr (u.lt.trans u.lt_one))).sub (theta_ratio ha₀)
  have ht : (1-u.A) - a < c := by linarith
  filter_upwards [h.eventually (eventually_lt_nhds ht),eventually_gt_atTop 0] with N he hn
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  change theta ((1-u.A)*(N:ℝ))/N - theta (a*(N:ℝ))/N < c at he
  rw [← sub_div,div_lt_iff₀ hp] at he
  linarith only [he,volume_ceil u hn ha₀ hb]

end J13.WinCount
end
