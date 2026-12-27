import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.SupplyLaw

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the pure quartic seven development of the Goldbach mini-fleet
-- in gb_agoc_cayley_eis_twin_acct1.
-- Adapted from @dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture
-- (2e79e8c715). Source notices for Seven and Twenty are retained.

section

/-! Geometry and cardinal lower bounds for one pair of semiprime windows. -/

noncomputable section
namespace Quartic7.Sparse

def Pair (t C : ℝ) (T : ℕ) (A B : Finset Quad) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a * b = T ∧
    (T:ℝ) ^ (0.405:ℝ) ≤ a ∧ a ≤ (T:ℝ) ^ (0.435:ℝ) ∧
    (∀ x ∈ A, ‖x‖ ≤ C*a ∧ good x ∧ (T:ℝ) ^ (0.1:ℝ) < (normForm x).natAbs ∧
      ∀ i, a ≤ ‖arch t i x‖) ∧
    (∀ y ∈ B, ‖y‖ ≤ C*b ∧ good y ∧ (T:ℝ) ^ (0.1:ℝ) < (normForm y).natAbs) ∧
    a^4 ≤ C * Real.log T * A.card ∧ b^4 ≤ C * Real.log T * B.card

end Quartic7.Sparse

end
end

section

/-! Uniformity in the residue and in the logarithmic scale for each fixed modulus. -/

open Filter Real NumberField Finset
open scoped Classical Topology
noncomputable section

namespace Quartic7.Semi
open Supply

variable {t d A B K : ℝ} {Ω : Set Space} {M : Level} {T : ℕ} {r s : Residue.Ring M}

def quota (Ω : Set Space) := (dedekindZeta_residue Field.K)⁻¹ * vol Ω / 8

def common (d : ℝ) (Ω : Set Space) := min (quota (cube d)) (quota Ω)

lemma quota_pos (hv : 0 < vol Ω) : 0 < quota Ω :=
  div_pos (mul_pos (inv_pos.mpr (dedekindZeta_residue_pos Field.K)) hv) (by norm_num)

theorem common_pos (h : GoodWindow t d Ω) : 0 < common d Ω :=
  lt_min (quota_pos (cube_pos h.hd)) (quota_pos h.volume_pos)

theorem quota_late (ht : t^4 = 7) (hb : Bornology.IsBounded Ω)
    (hf : MeasureTheory.volume (frontier Ω) = 0) (hv : 0 < vol Ω) (hm : 0 < M) :
    ∀ᶠ A : ℝ in atTop, ∀ r : Residue.Ring M, IsUnit r →
      quota Ω*A^4 ≤ phiK M * log A * ((primes t Ω A M r).card:ℝ) := by
  let _ : Finite (Residue.Ring M) := quot_finite hm
  apply eventually_all.mpr
  intro x
  apply eventually_all.mpr
  intro hx
  have hφ := phi_pos hm
  have hp := mul_pos (weightConstant_pos hm) hv
  have hh := (tendsto_order.mp (prime_jordan ht hb hf hm hx)).1 _
    (half_lt_self hp)
  filter_upwards [hh,eventually_gt_atTop (0:ℝ)] with A h hA
  have h₁ := (lt_div_iff₀ (pow_pos hA 4)).mp h
  rw [Real.log_pow] at h₁
  push_cast at h₁
  have hq : quota Ω = (weightConstant M * vol Ω / 2) * phiK M / 4 := by
    unfold quota weightConstant
    field_simp
    ring
  rw [hq]
  linarith only [mul_le_mul_of_nonneg_right h₁.le (Nat.cast_nonneg (α:=ℝ) (phiK M))]

theorem quota_uniform (ht : t^4 = 7) (hb : Bornology.IsBounded Ω)
    (hf : MeasureTheory.volume (frontier Ω) = 0) (hv : 0 < vol Ω) (hm : 0 < M) :
    ∀ᶠ T : ℕ in atTop, ∀ A : ℝ, (T:ℝ)^(0.4:ℝ) ≤ A → A ≤ T →
      ∀ r : Residue.Ring M, IsUnit r →
      quota Ω*A^4 ≤ phiK M * log T * ((primes t Ω A M r).card:ℝ) := by
  have hp : Tendsto (fun T : ℕ => (T:ℝ)^(0.4:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.4)).comp tendsto_natCast_atTop_atTop
  obtain ⟨A₀,h₀⟩ := eventually_atTop.mp (quota_late ht hb hf hv hm)
  filter_upwards [hp.eventually_ge_atTop A₀,eventually_gt_atTop 0] with T hT hT' A ha hb r hr
  exact (h₀ A (hT.trans ha) r hr).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (log_le_log (lt_of_lt_of_le (by positivity) ha) hb) (by positivity)) (by positivity))

structure Sizes (t d : ℝ) (Ω : Set Space) (M : Level) (T : ℕ) (K : ℝ) : Prop where
  pos : 1 < T
  large : 100 ≤ log T
  main : Supply.rate M T * share M T * log T / (T:ℝ)^4 ≤ 2*density / phiK M
  enough : (phiK M:ℝ) ≤ common d Ω * K
  smallBound : ∀ A : ℝ, 0 < A → ∀ v ∈ lattice t (cube d) A, ‖v‖ ≤ K*A
  largeBound : ∀ B : ℝ, 0 < B → ∀ v ∈ lattice t Ω B, ‖v‖ ≤ K*B
  smallCount : ∀ A : ℝ, (T:ℝ)^(0.4:ℝ) ≤ A → A ≤ T → ∀ r : Residue.Ring M, IsUnit r →
    quota (cube d)*A^4 ≤ phiK M * log T * ((primes t (cube d) A M r).card:ℝ)
  largeCount : ∀ B : ℝ, (T:ℝ)^(0.4:ℝ) ≤ B → B ≤ T → ∀ s : Residue.Ring M, IsUnit s →
    quota Ω*B^4 ≤ phiK M * log T * ((primes t Ω B M s).card:ℝ)
  masses : ∀ {A B : ℝ}, Scales T A B → ∀ {r s : Residue.Ring M} {a b : Quad},
    a ∈ primes t (cube d) A M r → b ∈ primes t Ω B M s →
    (T:ℝ)^(1.60:ℝ) ≤ mass a ∧ mass a ≤ (T:ℝ)^(1.76:ℝ) ∧
      (T:ℝ)^(2.24:ℝ) ≤ mass b

theorem sizes_late (ht : t^4 = 7) (h : GoodWindow t d Ω) (hm : 0 < M) :
    ∃ K > 0, ∀ᶠ T : ℕ in atTop, Sizes t d Ω M T K := by
  obtain ⟨c,hc,h₁⟩ := lattice_bound ht (cube_bounded d)
  obtain ⟨e,he,h₂⟩ := lattice_bound ht h.bounded
  let K := max (max c e) (phiK M / common d Ω)
  have hc' : c ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have he' : e ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hp : density / phiK M < 2*density / phiK M :=
    div_lt_div_of_pos_right (by linarith [density_pos]) (by exact_mod_cast phi_pos hm)
  refine ⟨K,hc.trans_le hc',?_⟩
  filter_upwards [eventually_gt_atTop 1,hl.eventually_ge_atTop 100,
    (tendsto_order.mp (scale_rate hm)).2 _ hp,
    quota_uniform ht (cube_bounded d) (cube_frontier d) (cube_pos h.hd) hm,
    quota_uniform ht h.bounded h.frontier_null h.volume_pos hm,mass_late ht h]
    with T hT hl' hmain ha hb hs
  exact ⟨hT,hl',hmain.le,(div_le_iff₀' (common_pos h)).mp (le_max_right _ _),
    fun A hA v hv => (h₁ A hA v hv).trans (mul_le_mul_of_nonneg_right hc' hA.le),
    fun B hB v hv => (h₂ B hB v hv).trans (mul_le_mul_of_nonneg_right he' hB.le),
    ha,hb,fun hu => hs hu⟩

theorem Sizes.counts (g : Sizes t d Ω M T K) (hs : Scales T A B)
    (hr : IsUnit r) (hu : IsUnit s) :
    common d Ω * A^4 ≤ phiK M * log T * ((primes t (cube d) A M r).card:ℝ) ∧
    common d Ω * B^4 ≤ phiK M * log T * ((primes t Ω B M s).card:ℝ) := by
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := hs.sizes
  exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg hs.first.le 4)).trans
    (g.smallCount A h₁ h₂ r hr),
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg hs.second.le 4)).trans
    (g.largeCount B h₃ h₄ s hu)⟩

private theorem size_nonempty {P : Finset Quad} {u : ℝ} (h : GoodWindow t d Ω) (hu : 0 < u)
    (hc : common d Ω * u^4 ≤ phiK M * log T * (P.card:ℝ)) : P.Nonempty := by
  by_contra! he
  rw [he,card_empty,Nat.cast_zero,mul_zero] at hc
  exact (mul_pos (common_pos h) (pow_pos hu 4)).not_ge hc

theorem Sizes.nonempty (g : Sizes t d Ω M T K) (h : GoodWindow t d Ω)
    (hs : Scales T A B) (hr : IsUnit r) (hu : IsUnit s) :
    (primes t (cube d) A M r).Nonempty ∧ (primes t Ω B M s).Nonempty :=
  ⟨size_nonempty h hs.first (g.counts hs hr hu).1,
   size_nonempty h hs.second (g.counts hs hr hu).2⟩

theorem Sizes.pair (g : Sizes t d Ω M T K) (ht : t^4 = 7) (h : GoodWindow t d Ω)
    (hs : Scales T A B) (hr : IsUnit r) (hu : IsUnit s) :
    Sparse.Pair t K T (primes t (cube d) A M r) (primes t Ω B M s) := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := g.nonempty h hs hr hu
  obtain ⟨h₁,h₂⟩ := g.counts hs hr hu
  have hT : 1 < (T:ℝ) := by exact_mod_cast g.pos
  have hL := (log_pos hT).le
  have hc := common_pos h
  refine ⟨A,B,hs.first,hs.second,hs.mul,hs.small_lo,hs.small_hi,?_,?_,?_,?_⟩
  · intro x hx
    have hl := (g.masses hs hx hb).1
    exact ⟨g.smallBound A hs.first _ (mem_filter.mp hx).1,(mem_filter.mp hx).2.1,
      lt_of_lt_of_le (rpow_lt_rpow_of_exponent_lt hT (by norm_num : (0.1:ℝ) < 1.60)) hl,
      fun i => by rw [← slot_emb]; exact (small_shape ht h.hd hs.first hx i).1.trans (le_abs_self _)⟩
  · intro y hy
    have hl := (g.masses hs ha hy).2.2
    exact ⟨g.largeBound B hs.second _ (mem_filter.mp hy).1,(mem_filter.mp hy).2.1,
      lt_of_lt_of_le (rpow_lt_rpow_of_exponent_lt hT (by norm_num : (0.1:ℝ) < 2.24)) hl⟩
  · apply le_of_mul_le_mul_left _ hc
    rw [← mul_assoc,← mul_assoc]
    exact h₁.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right g.enough hL)
      (Nat.cast_nonneg _))
  apply le_of_mul_le_mul_left _ hc
  rw [← mul_assoc,← mul_assoc]
  exact h₂.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right g.enough hL)
    (Nat.cast_nonneg _))

end Quartic7.Semi

end
end
