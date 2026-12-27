import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.IdealPrimeTheorem
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.SamplingCM
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.EndpointLoss
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.PrimeReplacement
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.ActualPairs
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture (2e79e8c715).
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from lllpoiuy, AgfHighdegZzetaNineAllspaceBinaryConjecture (daf065f678).

/- Adapted to the pure quartic ring from TestProbability in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

/-! Geometry and cardinal lower bounds for one pair of semiprime windows. -/

noncomputable section
namespace Quartic5.Sparse

def Pair (_t C : ℝ) (T : ℕ) (A B : Finset Quad) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a * b = T ∧
    (T:ℝ) ^ (0.405:ℝ) ≤ a ∧ a ≤ (T:ℝ) ^ (0.435:ℝ) ∧
    (∀ x ∈ A, ‖x‖ ≤ C*a ∧ good x ∧ (T:ℝ) ^ (0.1:ℝ) < (normForm x).natAbs ∧
      ∀ i : Semi.Places, 0.9*a ≤ ‖Semi.pointsAt (Semi.coeff x) i‖) ∧
    (∀ y ∈ B, ‖y‖ ≤ C*b ∧ good y ∧ (T:ℝ) ^ (0.1:ℝ) < (normForm y).natAbs) ∧
    a^4 ≤ C * Real.log T * A.card ∧ b^4 ≤ C * Real.log T * B.card

end Quartic5.Sparse

end
end

section

/-! Uniformity in the residue and in the logarithmic scale for each fixed modulus. -/

open Filter Real NumberField Finset
open scoped Classical Topology
noncomputable section

namespace Quartic5.Semi
open Supply

variable {t d A B K : ℝ} {Ω : Set Space} {M : Level} {T : ℕ} {r s : Residue.Ring M}

def quota (Ω : Set Space) := (dedekindZeta_residue Field.K)⁻¹ * vol Ω / 8

def common (d : ℝ) (Ω : Set Space) := min (quota (cube d)) (quota Ω)

lemma quota_pos (hv : 0 < vol Ω) : 0 < quota Ω :=
  div_pos (mul_pos (inv_pos.mpr (dedekindZeta_residue_pos Field.K)) hv) (by norm_num)

theorem common_pos (h : GoodWindow t d Ω) : 0 < common d Ω :=
  lt_min (quota_pos (cube_pos h.hd)) (quota_pos h.volume_pos)

theorem quota_late (ht : t^4 = 5) (hb : Bornology.IsBounded Ω)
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

theorem quota_uniform (ht : t^4 = 5) (hb : Bornology.IsBounded Ω)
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
  main : rate M T * share M T * log T / (T:ℝ)^4 ≤ 2*density / phiK M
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

theorem sizes_late (ht : t^4 = 5) (h : GoodWindow t d Ω) (hm : 0 < M) :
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

theorem Sizes.pair (g : Sizes t d Ω M T K) (ht : t^4 = 5) (h : GoodWindow t d Ω)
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
      fun i => (small_low ht h.hd1 hs.first hx i).1⟩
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

end Quartic5.Semi

end
end

section

/-! Uniqueness of the sampled factorization by divisibility of integer norms. -/

open Filter Real Finset
open scoped Classical
noncomputable section

namespace Quartic5.Semi
open Supply

variable {t d A : ℝ} {Ω : Set Space} {M : Level} {T N : ℕ} {r s : Residue.Ring M}
    {a b c e : Quad}

theorem mass_gap {a b : Quad} (ht : 1 < T)
    (ha : mass a ≤ (T:ℝ)^(1.76:ℝ)) (hb : (T:ℝ)^(2.24:ℝ) ≤ mass b) :
    nval a < nval b := by
  apply Nat.cast_lt (α:=ℝ) |>.mp
  exact (ha.trans_lt (rpow_lt_rpow_of_exponent_lt (by exact_mod_cast ht)
    (by norm_num : (1.76:ℝ) < 2.24))).trans_le hb

private lemma norm_divides (ha : good a) (he : good e)
    (hlt : nval a < nval e) (h : prod a b = prod c e) : nval a ∣ nval c := by
  have hd : nval a ∣ nval c * nval e := by
    change nval a ∣ (normForm c).natAbs * (normForm e).natAbs
    rw [← Int.natAbs_mul,← Quartic5.norm_prod,← h,Quartic5.norm_prod,Int.natAbs_mul]
    exact dvd_mul_right _ _
  exact ((show Nat.Prime (nval a) from ha).dvd_mul.mp hd).resolve_right
    (fun hp => hlt.ne ((Nat.prime_dvd_prime_iff_eq ha he).mp hp))

private lemma diff_divides (ha : good a) (he : good e)
    (hlt : nval a < nval e) (h : prod a b = prod c e) : nval a ∣ nval (a-c) := by
  have hh : prod a (e-b) = prod (a-c) e := by
    rw [prod_sub, h, Quartic5.prod_comm (a-c), prod_sub, Quartic5.prod_comm e a,
      Quartic5.prod_comm e c]
  exact norm_divides ha he hlt hh

theorem small_unique (ht : t^4 = 5) (_hd : 0 < d) (hd' : LogGrid.tiny d) (hA : 0 < A)
    (ha : a ∈ primes t (cube d) A M r) (hc : c ∈ primes t (cube d) A M s)
    (h : nval a ∣ nval (a-c)) : a = c := by
  have hm : mass (a-c) ≤ (0.2*A)^4 := by
    apply (size_bounds (a:=a-c) (L:=0) (U:=0.2*A) le_rfl _).2
    intro i
    refine ⟨norm_nonneg _,?_⟩
    rw [coeff_sub,map_sub,Pi.sub_apply,← sub_sub_sub_cancel_right _ _ (A:ℂ)]
    apply (norm_sub_le _ _).trans
    linarith only [small_shape ht hd' hA ha i,small_shape ht hd' hA hc i]
  have h₀ : mass (a-c) < mass a :=
    (hm.trans_lt (pow_lt_pow_left₀ (by linarith : 0.2*A < 0.9*A) (by positivity)
      (by decide : (4:ℕ) ≠ 0))).trans_le (small_mass ht hd' hA ha).1
  have h₀' : nval (a-c) < nval a := Nat.cast_lt (α:=ℝ) |>.mp h₀
  by_contra hne
  exact h₀'.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (norm_ne (sub_ne_zero.mpr hne))) h)

theorem product_not_good (ha : good a) (hb : good b) : ¬good (prod a b) := by
  intro h
  change (nval a).Prime at ha
  change (nval b).Prime at hb
  rw [good,Quartic5.norm_prod,Int.natAbs_mul] at h
  have he := (Nat.prime_dvd_prime_iff_eq ha h).mp (dvd_mul_right _ _)
  exact (lt_mul_of_one_lt_right ha.pos hb.one_lt).ne he

variable {x : Residue.Ring M} {i j : Index M}

theorem left_unique (ht : t^4 = 5) (hd : 0 < d) (hd' : LogGrid.tiny d)
    (ha : a ∈ left t d i) (hc : c ∈ left t d j)
    (hb : good e) (hgap : nval a < nval e) (he : prod a b = prod c e) :
    i = j ∧ a = c ∧ b = e := by
  obtain ⟨_,ha',hra⟩ := (mem_primes ht (cube_bounded _) (exp_pos _)).mp ha
  obtain ⟨_,hc',hrc⟩ := (mem_primes ht (cube_bounded _) (exp_pos _)).mp hc
  have h₁ : nval a = nval c := (Nat.prime_dvd_prime_iff_eq ha' hc').mp
    (norm_divides ha' hb hgap he)
  have h₂ : mass a = mass c := congrArg (fun n : ℕ => (n:ℝ)) h₁
  obtain ⟨hla,hua⟩ := small_mass ht hd' (exp_pos _) ha
  obtain ⟨hlc,huc⟩ := small_mass ht hd' (exp_pos _) hc
  have gap {p q : ℕ} (h : p < q) : (1.1*exp p)^4 < (0.9*exp q)^4 := by
    apply pow_lt_pow_left₀ _ (by positivity) (by decide)
    linarith only [scales_gap h,exp_pos p]
  have hij : i.1 = j.1 := by
    rcases lt_trichotomy i.1 j.1 with h|h|h
    · exact False.elim (lt_irrefl _ (hua.trans_lt ((gap h).trans_le (hlc.trans_eq h₂.symm))))
    · exact h
    exact False.elim (lt_irrefl _ (huc.trans_lt ((gap h).trans_le (hla.trans_eq h₂))))
  unfold left at hc
  rw [← hij] at hc
  have hac := small_unique ht hd hd' (exp_pos _) ha hc (diff_divides ha' hb hgap he)
  subst c
  have hn : Field.ofQuad a ≠ 0 := by
    intro h
    have h₀ : a = 0 := Field.ofQuad_inj (h.trans (map_zero _).symm)
    subst a
    exact (show (nval 0).Prime from ha').ne_zero (by simp [nval,normForm])
  have hh := congrArg Field.ofQuad he
  rw [Field.ofQuad_mul,Field.ofQuad_mul] at hh
  exact ⟨Prod.ext hij (Units.ext (hra.symm.trans hrc)), rfl,
    Field.ofQuad_inj (mul_left_cancel₀ hn hh)⟩

theorem inside_index (ht : t^4 = 5) (h : GoodWindow t d Ω) [Fintype (Residue.Ring M)]
    (hT : 1 < T) (hi : i ∈ indices M T)
    (ha : a ∈ left t d i) (hb : b ∈ right t Ω T x i) :
    prod a b ∈ box4 T ∧ Residue.res M (prod a b) = x ∧ ¬good (prod a b) := by
  obtain ⟨h₁,h₂⟩ := product_inside ht h (indices_spec hT hi) ha hb
  rw [mul_left_comm,Units.mul_inv, mul_one] at h₂
  exact ⟨h₁,h₂,product_not_good (mem_filter.mp ha).2.1 (mem_filter.mp hb).2.1⟩

theorem unique_index (ht : t^4 = 5) (h : GoodWindow t d Ω) [Fintype (Residue.Ring M)]
    (hT : 1 < T) (hN : 32*T < N) (hi : i ∈ indices M T) (hj : j ∈ indices M T)
    (ha : a ∈ left t d i) (hb : b ∈ right t Ω T x i)
    (hc : c ∈ left t d j) (he : e ∈ right t Ω T x j)
    (hgap : nval a < nval e)
    (hy : Edge.reduce N (prod a b) = Edge.reduce N (prod c e)) :
    i = j ∧ a = c ∧ b = e := by
  have hh : box4 T ⊆ box4 (5*T:ℝ) := fun y hy =>
    box_mem.mpr (by linarith [box_mem.mp hy,Nat.cast_nonneg (α:=ℝ) T])
  exact left_unique ht h.hd h.hd1 ha hc (mem_filter.mp he).2.1 hgap
    (Desieve.small_injective hN (hh (inside_index ht h hT hi ha hb).1)
      (hh (inside_index ht h hT hj hc he).1) hy)

end Quartic5.Semi

end
end

section

/-! Interface between the product sampling law and the spectral argument. -/

open Filter Finset
open scoped Classical
noncomputable section

namespace Quartic5.Semi
open Orders

structure Output (t d : ℝ) (Ω : Set Space) (R T : ℕ) (ζ τ C K : ℝ)
    {M : Level} [Fintype (Residue.Ring M)] (x : Residue.Ring M)
    (N : ℕ) [NeZero N] : Prop where
  nonempty : (indices M T).Nonempty
  test : Extreme.Test R M T ζ τ C x (law N t d Ω T x)
  norm : (∑ y, ‖law N t d Ω T x y‖) = 1
  re : (∑ y, (law N t d Ω T x y).re) = 1
  pair : ∀ i ∈ indices M T, Sparse.Pair t K T (left t d i) (right t Ω T x i)
  rep : ∀ i ∈ indices M T, ∃ A B : ℝ,
    (T:ℝ)^(0.4:ℝ) ≤ A ∧ (T:ℝ)^(0.4:ℝ) ≤ B ∧ A*B = T ∧
    ∃ r s : Residue.Ring M, IsUnit r ∧ IsUnit s ∧ r*s = x ∧
      left t d i = primes t (cube d) A M r ∧ right t Ω T x i = primes t Ω B M s

def SupplyResult (t d : ℝ) (Ω : Set Space) (C : ℝ) : Prop :=
  ∀ τ ∈ Set.Ioc (0:ℝ) (1/10000), ∀ ζ ∈ Set.Ioo (0:ℝ) 4,
    ∀ᶠ R : ℕ in atTop, Sieve.orderLoss R ζ 0.0001 →
    ∃ K : ℝ, 0 < K ∧ ∀ [NeZero (mainModulus R)]
      [Fintype (Residue.Ring (mainModulus R))] [DecidableEq (Residue.Ring (mainModulus R))],
      ∀ᶠ T : ℕ in atTop, ∀ N : ℕ, ∀ [NeZero N], 32*T < N → T.factorial ∣ N →
      ∀ x : Residue.Ring (mainModulus R), IsUnit x → Output t d Ω R T ζ τ C K x N

end Quartic5.Semi

end
end

section

/-! The modulus-independent upper bound for each atom in the product distribution. -/

open Real Finset
open scoped Classical
noncomputable section

namespace Quartic5.Semi
open Supply

def price (d : ℝ) (Ω : Set Space) := 100*density / common d Ω ^ 2

variable {t d K : ℝ} {Ω : Set Space} {M : Level} {T N : ℕ}

theorem price_pos (h : GoodWindow t d Ω) : 0 < price d Ω :=
  div_pos (mul_pos (by norm_num) density_pos) (sq_pos_of_pos (common_pos h))

private theorem atom_algebra {R X A B L φ D c a b j : ℝ}
    (hR : 0 < R) (hφ : 0 < φ) (hL : 0 < L) (hD : 0 < D) (hc : 0 < c)
    (hX : 0 < X) (hA : 0 < A) (ha : 0 < a) (hb : 0 < b) (hj : 0 < j)
    (he : A*B = X) (hm : R*L/X^4 ≤ 2*D/φ)
    (h₁ : c*A^4 ≤ φ*L*a) (h₂ : c*B^4 ≤ φ*L*b)
    (h₃ : L/50*φ ≤ j) :
    (j*a*b)⁻¹ ≤ 100*D/c^2 / R := by
  have h₄ : c^2*X^4 ≤ φ*L*a*(φ*L*b) := by
    rw [← he,mul_pow,sq, mul_mul_mul_comm]
    exact mul_le_mul h₁ h₂ (by
      have hB : 0 < B := pos_of_mul_pos_right (he.symm ▸ hX) hA.le
      positivity) (by positivity)
  have hm' := (div_le_div_iff₀ (pow_pos hX 4) hφ).mp hm
  rw [inv_eq_one_div,div_le_div_iff₀ (by positivity) hR,one_mul,
    div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (mul_pos hφ hL)
  have hn := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 100*D*a*b*φ*L by positivity)
  linarith only [mul_le_mul_of_nonneg_right hm' (sq_nonneg c),
    mul_le_mul_of_nonneg_left h₄ (show 0 ≤ 2*D by positivity),hn]

variable [Fintype (Residue.Ring M)] {x : Residue.Ring M} {i : Index M}

omit [Fintype (Residue.Ring M)] in
theorem companion_unit (hx : IsUnit x) (i : Index M) :
    IsUnit (x * (i.2⁻¹).val) := hx.mul (i.2⁻¹).isUnit

theorem Sizes.fibers (g : Sizes t d Ω M T K) (h : GoodWindow t d Ω)
    (hx : IsUnit x) (hi : i ∈ indices M T) :
    (left t d i).Nonempty ∧ (right t Ω T x i).Nonempty :=
  g.nonempty h (indices_spec g.pos hi) i.2.isUnit (companion_unit hx i)

theorem Sizes.atom_bound (g : Sizes t d Ω M T K) (h : GoodWindow t d Ω) (hm : 0 < M)
    (hx : IsUnit x) (hi : i ∈ indices M T) :
    (((indices M T).card:ℝ) * (left t d i).card * (right t Ω T x i).card)⁻¹ ≤
      price d Ω / (rate M T * share M T) := by
  have hs := indices_spec g.pos hi
  obtain ⟨ha,hb⟩ := g.fibers h hx hi
  obtain ⟨h₁,h₂⟩ := g.counts hs i.2.isUnit (companion_unit hx i)
  have ht : 1 < (T:ℝ) := by exact_mod_cast g.pos
  refine atom_algebra (mul_pos (rate_pos hm g.pos) (share_pos hm T))
    (by exact_mod_cast phi_pos hm) (log_pos ht) density_pos (common_pos h)
    (zero_lt_one.trans ht) hs.first (by exact_mod_cast card_pos.mpr ha)
    (by exact_mod_cast card_pos.mpr hb) (by exact_mod_cast card_pos.mpr ⟨_,hi⟩)
    hs.mul g.main h₁ h₂ ?_
  rw [indices_card,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (scales_card g.large) (Nat.cast_nonneg _)

theorem Sizes.law_bound (g : Sizes t d Ω M T K) (ht : t^4 = 5)
    (h : GoodWindow t d Ω) (hm : 0 < M) (hx : IsUnit x)
    (hN : 32*T < N) (y : Edge.Grid N) :
    ‖law N t d Ω T x y‖ ≤ price d Ω / (rate M T * share M T) := by
  by_cases hy : law N t d Ω T x y = 0
  · rw [hy, norm_zero]
    exact (div_pos (price_pos h) (mul_pos (rate_pos hm g.pos) (share_pos hm T))).le
  unfold law at hy ⊢
  obtain ⟨i,hi,a,ha,b,hb,he⟩ := sample_hit hy
  have h₁ := (g.masses (indices_spec g.pos hi) ha hb).2.1
  rw [sample_atom hi ha hb he, Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  · exact g.atom_bound h hm hx hi
  intro j hj c hc e he' hh
  have h₂ := (g.masses (indices_spec g.pos hj) hc he').2.2
  exact unique_index ht h g.pos hN hi hj ha hb hc he' (mass_gap g.pos h₁ h₂) (he.trans hh.symm)

theorem Sizes.total (g : Sizes t d Ω M T K) (h : GoodWindow t d Ω) (hx : IsUnit x)
    (N : ℕ) [NeZero N] :
    (∑ y, ‖law N t d Ω T x y‖) = 1 ∧ (∑ y, (law N t d Ω T x y).re) = 1 :=
  sample_total (indices_nonempty M g.large) (fun _ hi => g.fibers h hx hi)

end Quartic5.Semi

end
end

section

/-! From a lower bound for the weights on semiprimes to the complete test law. -/

open Filter Finset
open scoped Classical
noncomputable section

namespace Quartic5.Semi
open Supply Orders

def WeightBound (R T : ℕ) (ζ τ : ℝ) : Prop :=
  ∀ {N : ℕ} [NeZero N], 32*T < N → ∀ a b : Quad, good a → good b →
    (T:ℝ)^(1.60:ℝ) ≤ mass a → mass a ≤ (T:ℝ)^(1.76:ℝ) →
    (T:ℝ)^(2.24:ℝ) ≤ mass b → prod a b ∈ box4 T →
    SievePair.sigma N R T ζ (Edge.reduce N (prod a b)) = (SievePair.density R T ζ)⁻¹ ∧
    1/2 ≤ SievePair.weight N R T ζ (1-τ) (Edge.reduce N (prod a b))

variable {t d K ζ τ : ℝ} {Ω : Set Space} {M : Level} {T R N : ℕ}

theorem Sizes.output (g : Sizes t d Ω M T K) (ht : t^4 = 5)
    (h : GoodWindow t d Ω) (hm : 0 < M) (hw : WeightBound R T ζ τ)
    [Fintype (Residue.Ring M)] {x : Residue.Ring M} (hx : IsUnit x)
    [NeZero N] (hN : 32*T < N) :
    Output t d Ω R T ζ τ (price d Ω) K x N := by
  obtain ⟨hnorm,hre⟩ := g.total h hx N
  refine ⟨indices_nonempty M g.large,⟨g.law_bound ht h hm hx hN,?_⟩,hnorm,hre,?_,?_⟩
  · intro y hy
    unfold law at hy
    obtain ⟨i,hi,a,ha,b,hb,rfl⟩ := sample_hit hy
    obtain ⟨hbox,hx',hn⟩ := inside_index ht h g.pos hi ha hb
    obtain ⟨h₁,h₂,h₃⟩ := g.masses (indices_spec g.pos hi) ha hb
    exact ⟨⟨_,hbox,hx',rfl,hn⟩,hw hN a b (mem_filter.mp ha).2.1
      (mem_filter.mp hb).2.1 h₁ h₂ h₃ hbox⟩
  · intro i hi
    exact g.pair ht h (indices_spec g.pos hi) i.2.isUnit (companion_unit hx i)
  intro i hi
  have hs := indices_spec g.pos hi
  refine ⟨_,_,hs.sizes.1.1,hs.sizes.2.1,hs.mul,_,_,i.2.isUnit,
    companion_unit hx i,?_,rfl,rfl⟩
  rw [mul_left_comm,Units.mul_inv,mul_one]

theorem supply_of_weight (ht : t^4 = 5) (h : GoodWindow t d Ω)
    (hw : ∀ τ ∈ Set.Ioc (0:ℝ) (1/10000), ∀ ζ ∈ Set.Ioo (0:ℝ) 4,
      ∀ᶠ R : ℕ in atTop, Sieve.orderLoss R ζ 0.0001 →
      ∀ᶠ T : ℕ in atTop, WeightBound R T ζ τ) :
    ∃ C : ℝ, 0 < C ∧ SupplyResult t d Ω C := by
  refine ⟨price d Ω,price_pos h,?_⟩
  intro τ hτ ζ hζ
  filter_upwards [hw τ hτ ζ hζ] with R hR
  intro hl
  have hm := mainModulus_pos R
  obtain ⟨K,hK,hg⟩ := sizes_late ht h hm
  refine ⟨K,hK,?_⟩
  intro _ _ _
  filter_upwards [hg,hR hl] with T g hb N _ hN _ x hx
  exact g.output ht h hm hb hx hN

end Quartic5.Semi

end
end

section

open NumberField CMGold Finset
open scoped Classical BigOperators
noncomputable section
namespace Quartic5.Semi
open Quartic5.Field Quartic5.Sieve

private def cost (d : Finset (Ideal O)) : ℝ := ∏ P ∈ d, selCost P

lemma selWeight_no_hit {A B : Finset (Ideal O)} {D : ℕ}
    (hp : ∀ P ∈ A, Prime P) (hD : 1 ≤ D)
    (hn : ∀ d ∈ selPack A D, ∀ P ∈ d, P ∉ B) :
    selWeight A D B = 1 := by
  unfold selWeight
  rw [div_eq_iff (zero_lt_one.trans_le (selG_ge_one hp hD)).ne', one_mul]
  exact sum_congr rfl fun d hd => prod_congr rfl fun P hP => by
    simp [selAtom, hn d hd P hP]

lemma selWeight_one_hit {A B : Finset (Ideal O)} {D : ℕ} {P : Ideal O}
    (hp : ∀ Q ∈ A, Prime Q) (hD : 1 ≤ D) (hP : P ∈ A)
    (hD' : D < P.absNorm * P.absNorm)
    (hn : ∀ d ∈ selPack A D, ∀ Q ∈ d, Q ∈ B ↔ Q = P) :
    selWeight A D B = 1 - (1 + selCost P) * selG A (D/P.absNorm) / selG A D := by
  have hpos : 0 < P.absNorm := absNorm_pos (hp P hP).ne_zero
  have hsmall : D/P.absNorm < P.absNorm := (Nat.div_lt_iff_lt_mul hpos).mpr hD'
  have hnone {d} (hd : d ∈ selPack A (D/P.absNorm)) : P ∉ d :=
    fun h => hsmall.not_ge (period_mem_le hp hd h)
  have herase {d} (hd : d ∈ selPack A D) (hm : P ∈ d) :
      d.erase P ∈ selPack A (D/P.absNorm) := by
    refine pack_mem.mpr ⟨(erase_subset _ _).trans (pack_mem.mp hd).1, ?_⟩
    rw [Nat.le_div_iff_mul_le hpos, period, prod_erase_mul _ _ hm]
    exact (pack_mem.mp hd).2
  have hinsert {d} (hd : d ∈ selPack A (D/P.absNorm)) :
      insert P d ∈ selPack A D := by
    refine pack_mem.mpr ⟨insert_subset_iff.mpr ⟨hP, (pack_mem.mp hd).1⟩, ?_⟩
    rw [period, prod_insert (hnone hd), mul_comm]
    exact (Nat.le_div_iff_mul_le hpos).mp (pack_mem.mp hd).2
  have hsum : (∑ d ∈ (selPack A D).filter (fun d => P ∈ d), cost (d.erase P)) =
      selG A (D/P.absNorm) := by
    unfold selG
    refine sum_bij (fun d _ => d.erase P) (fun d hd => herase (mem_filter.mp hd).1
      (mem_filter.mp hd).2) ?_ ?_ (fun _ _ => rfl)
    · intro d hd e he h
      rw [← insert_erase (mem_filter.mp hd).2, h, insert_erase (mem_filter.mp he).2]
    · intro d hd
      exact ⟨insert P d, mem_filter.mpr ⟨hinsert hd, mem_insert_self _ _⟩,
        by simp [hnone hd]⟩
  have hbasis (d) (hd : d ∈ selPack A D) :
      selBasis d B = cost d - if P ∈ d then (1 + selCost P) * cost (d.erase P) else 0 := by
    by_cases hm : P ∈ d
    · rw [ite_eq_left hm]
      have hPB : P ∈ B := (hn d hd P hm).mpr rfl
      have hx : selBasis d B = -cost (d.erase P) := by
        rw [selBasis, ← prod_erase_mul _ _ hm, selAtom, ite_eq_left hPB, mul_neg_one]
        congr 1
        exact prod_congr rfl fun Q hQ => by
          have hne := (mem_erase.mp hQ).1
          simp [selAtom, (hn d hd Q (mem_of_mem_erase hQ)).not.mpr hne]
      rw [hx]
      have hc : cost d = cost (d.erase P) * selCost P := (prod_erase_mul _ _ hm).symm
      rw [hc]
      ring
    · rw [ite_eq_right hm, sub_zero]
      exact prod_congr rfl fun Q hQ => by
        have hne : Q ≠ P := fun h => hm (h ▸ hQ)
        simp [selAtom, (hn d hd Q hQ).not.mpr hne]
  have hG := zero_lt_one.trans_le (selG_ge_one hp hD)
  rw [selWeight, sum_congr rfl hbasis, sum_sub_distrib, ← sum_filter, ← mul_sum, hsum, sub_div,
    show (∑ d ∈ selPack A D, cost d) = selG A D from rfl, div_self hG.ne']

lemma selG_enlarge {A J : Finset (Ideal O)} {D W P : ℕ} (hp : ∀ Q ∈ A, Prime Q)
    (hJ : J ⊆ A) (hW : ∀ Q ∈ J, W < Q.absNorm)
    (hP : ∀ Q ∈ J, Q.absNorm ≤ P) (hWP : W * P ≤ D) (hWD : W ≤ D) :
    (1 + ∑ Q ∈ J, selCost Q) * selG A W ≤ selG A D := by
  let S := selPack A W
  let f (x : Finset (Ideal O) × Ideal O) := insert x.2 x.1
  let U := (S ×ˢ J).image f
  have hne {s} (hs : s ∈ S) {Q} (hQ : Q ∈ J) : Q ∉ s :=
    fun h => (hW Q hQ).not_ge (period_mem_le hp hs h)
  have hUS : Disjoint S U := by
    rw [Finset.disjoint_left]
    intro s hs hu
    obtain ⟨⟨d,Q⟩,hd,rfl⟩ := mem_image.mp hu
    exact hne hs (mem_product.mp hd).2 (mem_insert_self _ _)
  have hinj : Set.InjOn f (↑(S ×ˢ J)) := by
    rintro ⟨s,Q⟩ hs ⟨d,R⟩ hd he
    have hs' := mem_product.mp hs
    have hd' := mem_product.mp hd
    change insert Q s = insert R d at he
    have he' : Q = R := by
      apply (mem_insert.mp (he ▸ mem_insert_self Q s)).resolve_right (hne hd'.1 hs'.2)
    subst R
    have hh := congrArg (fun e : Finset (Ideal O) => e.erase Q) he
    simp [hne hs'.1 hs'.2, hne hd'.1 hd'.2] at hh
    subst d
    rfl
  have hsub : S ∪ U ⊆ selPack A D := by
    intro s hs
    rcases mem_union.mp hs with hd | hu
    · exact pack_mem.mpr ⟨(pack_mem.mp hd).1, (pack_mem.mp hd).2.trans hWD⟩
    obtain ⟨⟨d,Q⟩,hd,rfl⟩ := mem_image.mp hu
    obtain ⟨hd,hQ⟩ := mem_product.mp hd
    refine pack_mem.mpr ⟨insert_subset_iff.mpr ⟨hJ hQ, (pack_mem.mp hd).1⟩, ?_⟩
    change (∏ Q ∈ insert Q d, Q.absNorm) ≤ D
    rw [prod_insert (hne hd hQ), mul_comm]
    exact (Nat.mul_le_mul (pack_mem.mp hd).2 (hP Q hQ)).trans hWP
  have hsum : ∑ s ∈ U, cost s = (∑ Q ∈ J, selCost Q) * selG A W := by
    change (∑ s ∈ (S ×ˢ J).image f, cost s) = _
    rw [sum_image hinj, sum_product]
    calc
      _ = ∑ s ∈ S, (∑ Q ∈ J, selCost Q) * cost s := by
        refine sum_congr rfl fun s hs => ?_
        rw [sum_mul]
        exact sum_congr rfl fun Q hQ => prod_insert (hne hs hQ)
      _ = _ := by rw [← mul_sum]; rfl
  calc
    _ = ∑ s ∈ S ∪ U, cost s := by
      rw [sum_union hUS, hsum, add_mul, one_mul]
      rfl
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun s hs _ =>
      prod_nonneg fun Q hQ => (selCost_pos (hp Q ((pack_mem.mp hs).1 hQ))).le

lemma selWeight_half {A B J : Finset (Ideal O)} {D : ℕ} {P : Ideal O}
    (hp : ∀ Q ∈ A, Prime Q) (hD : 1 ≤ D) (hP : P ∈ A)
    (hlarge : 21 ≤ P.absNorm) (hD' : D < P.absNorm * P.absNorm)
    (hn : ∀ d ∈ selPack A D, ∀ Q ∈ d, Q ∈ B ↔ Q = P) (hJ : J ⊆ A)
    (hW : ∀ Q ∈ J, D/P.absNorm < Q.absNorm)
    (hJP : ∀ Q ∈ J, Q.absNorm ≤ P.absNorm)
    (hcost : (1.14:ℝ) ≤ ∑ Q ∈ J, selCost Q) :
    (1/2:ℝ) ≤ selWeight A D B := by
  rw [selWeight_one_hit hp hD hP hD' hn, le_sub_comm, div_le_iff₀
    (zero_lt_one.trans_le (selG_ge_one hp hD))]
  have hg := selG_enlarge hp hJ hW hJP (Nat.div_mul_le_self _ _) (Nat.div_le_self _ _)
  have hw : 0 ≤ selG A (D/P.absNorm) := sum_nonneg fun d hd =>
    prod_nonneg fun Q hQ => (selCost_pos (hp Q ((pack_mem.mp hd).1 hQ))).le
  have hl : (21:ℝ) ≤ P.absNorm := by exact_mod_cast hlarge
  have hc : selCost P ≤ 1 / 20 := by
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [hl])
  have hj : 1 + selCost P ≤ (1 - (1/2:ℝ)) * (1 + ∑ Q ∈ J, selCost Q) := by linarith
  exact (mul_le_mul_of_nonneg_right hj hw).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hg (by norm_num))

end Quartic5.Semi

end
end

section

/-!
Summation by parts for the one-degree prime ideals. The fixed
band used for the lower bound on the cutoff weight has ratio 39/11.
-/
open Finset Filter NumberField CMGold Real
open scoped Classical BigOperators Topology
noncomputable section
namespace Quartic5.Semi
open Quartic5.Field Fejer

private def degreeSet (n : ℕ) :=
  (idealBall K n).filter fun I => I.absNorm.Prime

private def primeMass (n : ℕ) := ∑ I ∈ degreeSet n, 1 / (I.absNorm:ℝ)
private def boundaryMass (n : ℕ) := ((degreeSet n).card:ℝ) / n
private def innerMass (n : ℕ) := primeMass n - boundaryMass n

private lemma degreeSet_sub {m n : ℕ} (h : m ≤ n) : degreeSet m ⊆ degreeSet n := by
  intro p hp
  obtain ⟨hp,hprime⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_idealBall.mpr ⟨(mem_idealBall.mp hp).1,
    (mem_idealBall.mp hp).2.trans h⟩,hprime⟩

private lemma mass_step (n : ℕ) (hn : 0 < n) :
    innerMass (n+1) - innerMass n = ((degreeSet n).card:ℝ) / n / (n+1) := by
  have hs := degreeSet_sub (Nat.le_succ n)
  have he (p) (hp : p ∈ degreeSet (n+1) \ degreeSet n) :
      1 / (p.absNorm:ℝ) = 1 / ((n:ℝ)+1) := by
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
    obtain ⟨ha,hp⟩ := mem_filter.mp ha
    obtain ⟨hu,hv⟩ := mem_idealBall.mp ha
    have hne : n < p.absNorm := lt_of_not_ge fun hh =>
      hb (mem_filter.mpr ⟨mem_idealBall.mpr ⟨hu,hh⟩,hp⟩)
    rw [show p.absNorm = n+1 by omega,Nat.cast_add,Nat.cast_one]
  have hc : ((degreeSet (n+1) \ degreeSet n).card:ℝ) + (degreeSet n).card =
      (degreeSet (n+1)).card := by exact_mod_cast card_sdiff_add_card_eq_card hs
  unfold innerMass primeMass boundaryMass
  rw [← sum_sdiff hs,sum_congr rfl he,sum_const,nsmul_eq_mul,← hc,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

private lemma loglog_step {u : ℝ} (hu : 1 < u) :
    log (log (u+1)) - log (log u) ≤ 1/u/log u := by
  have h₀ : 0 < u := zero_lt_one.trans hu
  have h₁ := log_pos hu
  have h₂ := log_pos (show 1 < u+1 by linarith)
  rw [← log_div h₂.ne' h₁.ne']
  refine (log_le_sub_one_of_pos (by positivity)).trans ?_
  have hh := log_le_sub_one_of_pos (div_pos (show 0 < u+1 by positivity) h₀)
  rw [log_div (by positivity) h₀.ne'] at hh
  rw [div_sub_one h₁.ne']
  exact div_le_div_of_nonneg_right (hh.trans_eq (by field_simp; ring)) h₁.le

private lemma mass_estimates :
    ∀ᶠ n : ℕ in atTop,
      0.98 * (log (log ((n:ℝ)+1)) - log (log n)) ≤ innerMass (n+1) - innerMass n ∧
      boundaryMass n ≤ 0.01 := by
  have hp := (MaynardIdealAnalytic.degree_one_prime_ideal_theorem K).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hp.eventually (lt_mem_nhds (by norm_num : (0.99:ℝ)<1)),
    hp.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2)),eventually_ge_atTop 100,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop 200)] with n hl hu hn hlog
  simp only [Function.comp_apply,Nat.floor_natCast] at hl hu hlog
  change 0.99 < ((degreeSet n).card:ℝ) * log n / n at hl
  change ((degreeSet n).card:ℝ) * log n / n < 2 at hu
  have hn' : 100 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n:ℝ) := by linarith
  have h₁ : 0 < log n := by linarith
  rw [lt_div_iff₀ hn₀] at hl
  constructor
  · rw [mass_step n (by omega)]
    refine (mul_le_mul_of_nonneg_left (loglog_step (by linarith : 1 < (n:ℝ)))
      (by norm_num : (0:ℝ) ≤ 0.98)).trans ?_
    field_simp
    linarith only [hl,hn']
  unfold boundaryMass
  rw [mul_div_right_comm] at hu
  exact le_of_mul_le_mul_right (by linarith only [hu,hlog]) h₁

private lemma partial_sum {m n : ℕ} (hmn : m ≤ n)
    (hh : ∀ k : ℕ, m ≤ k →
      0.98 * (log (log ((k:ℝ)+1)) - log (log k)) ≤ innerMass (k+1) - innerMass k ∧
      boundaryMass k ≤ 0.01) :
    0.98 * (log (log n) - log (log m)) - 0.01 ≤ primeMass n - primeMass m := by
  have hb : 0.98 * (log (log n) - log (log m)) ≤ innerMass n - innerMass m := by
    induction n,hmn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [Nat.cast_add,Nat.cast_one]
      linarith only [ih,(hh n hn).1]
  have hnn : 0 ≤ boundaryMass n := by unfold boundaryMass; positivity
  unfold innerMass at hb
  linarith only [hb,hnn,(hh m le_rfl).2]


private lemma log_ratio : (1.2:ℝ) ≤ log 3.5 := by
  have h := log_le_sub_one_of_pos (by norm_num : 0 < (4:ℝ)/3.5)
  rw [log_div (by norm_num) (by norm_num),
    show (4:ℝ) = 2*2 by norm_num,log_mul (by norm_num) (by norm_num)] at h
  linarith only [h,Real.log_two_gt_d9]

theorem lower_band_real :
    ∀ᶠ L : ℝ in atTop, (1.15:ℝ) ≤
      ∑ p ∈ Seven.oneDegreeBand K (0.11*L) (0.39*L), 1/(p.absNorm:ℝ) := by
  obtain ⟨m₀,h₀⟩ := eventually_atTop.mp mass_estimates
  have ht : Tendsto (fun L : ℝ => ⌊exp (0.11*L)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_exp_atTop.comp
      (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<0.11)))
  have hu : Tendsto (fun L : ℝ => 0.39*L) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [ht.eventually (eventually_ge_atTop m₀), ht.eventually (eventually_gt_atTop 1),
    hu.eventually (Sieve.floor_exp_log_lower (by norm_num : (0.99:ℝ)<1)),
    eventually_gt_atTop (0:ℝ)] with L hm₀ hm hn hl
  let m := ⌊exp (0.11*L)⌋₊
  let n := ⌊exp (0.39*L)⌋₊
  change 1 < m at hm
  change 0.99 * (0.39*L) ≤ log n at hn
  have hmn : m ≤ n := Nat.floor_mono (exp_le_exp.mpr (by linarith))
  have hm' : 1 < (m:ℝ) := by exact_mod_cast hm
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hm.trans_le hmn
  have hmax : log m ≤ 0.11*L := (log_le_iff_le_exp (by linarith)).mpr
    (Nat.floor_le (exp_pos _).le)
  have hgap : 1.2 ≤ log (log n) - log (log m) := by
    rw [← log_div (log_pos hn').ne' (log_pos hm').ne']
    exact log_ratio.trans (log_le_log (by norm_num) ((le_div_iff₀ (log_pos hm')).mpr
      (by linarith only [hl,hmax,hn])))
  have h := partial_sum hmn (fun k hk => h₀ k (le_trans hm₀ hk))
  change 1.15 ≤ ∑ p ∈ degreeSet n \ degreeSet m, 1 / (p.absNorm:ℝ)
  rw [sum_sdiff_eq_sub (degreeSet_sub hmn)]
  unfold primeMass at h
  linarith only [h,hgap]

theorem lower_band :
    ∀ᶠ T : ℕ in atTop, (1.15:ℝ) ≤
      ∑ p ∈ Seven.oneDegreeBand K (0.11*logSize T) (0.39*logSize T), 1/(p.absNorm:ℝ) :=
  logSize_lim.eventually lower_band_real

end Quartic5.Semi

end
end

section

open NumberField CMGold Finset Filter Real
open scoped Classical BigOperators
noncomputable section
namespace Quartic5.Semi
open Quartic5.Field Quartic5.Supply Quartic5.Orders Quartic5.Fejer Quartic5.Sieve

private def band (T : ℕ) := Seven.oneDegreeBand K (0.11*logSize T) (0.39*logSize T)

private lemma exp_scaled {T : ℕ} (ht : 0 < T) (a : ℝ) :
    exp (a * logSize T) = (T:ℝ) ^ (4*a) := by
  rw [logSize, rpow_def_of_pos (Nat.cast_pos.mpr ht)]
  congr 1
  ring

private lemma small_power : ∀ᶠ T : ℕ in atTop,
    exp ((logSize T)^(0.65:ℝ)) ≤ (T:ℝ)^(0.40:ℝ) := by
  filter_upwards [eventually_gt_atTop (0:ℕ), logSize_lim.eventually
    (cost_power (show (0.65:ℝ) < 1 by norm_num) 10)] with T hT h
  have heq : (4:ℝ)*0.1 = 0.40 := by norm_num
  rw [rpow_one] at h
  rw [← heq, ← exp_scaled hT]
  exact exp_le_exp.mpr (by linarith)

private lemma level_power {T : ℕ} (ht : 2 ≤ T) {a : ℝ} (ha : a ≤ 1) :
    (selLevel a T : ℝ) ≤ (T:ℝ)^(2.0:ℝ) := by
  refine (Nat.floor_le (exp_pos _).le).trans ?_
  rw [show (2.0:ℝ) = 4*0.5 by norm_num, ← exp_scaled (by omega)]
  apply exp_le_exp.mpr
  change a * logSize T / 2 ≤ 0.5 * logSize T
  have h := mul_le_mul_of_nonneg_right ha (logSize_pos ht).le
  linarith

private lemma band_bounds {T : ℕ} (ht : 2 ≤ T) {Q : Ideal O} (hQ : Q ∈ band T) :
    Q.absNorm.Prime ∧ (T:ℝ)^(0.44:ℝ) < Q.absNorm ∧ (Q.absNorm:ℝ) ≤ (T:ℝ)^(1.56:ℝ) := by
  have h := (Seven.mem_oneDegreeBand K).mp hQ
  rw [exp_scaled (by omega), exp_scaled (by omega),
    show (4:ℝ)*0.11 = 0.44 by norm_num, show (4:ℝ)*0.39 = 1.56 by norm_num] at h
  exact h

private lemma band_away (R : ℕ) : ∀ᶠ T : ℕ in atTop,
    ∀ Q ∈ band T, Q ∉ primesAbove (mainModulus R) := by
  filter_upwards [(tendsto_exp_atTop.comp (logSize_lim.const_mul_atTop
    (show (0:ℝ) < 0.11 by norm_num))).eventually
      (eventually_ge_atTop ((idx (mainModulus R):ℝ)))] with T h
  intro Q hQ hM
  have hd := Ideal.absNorm_dvd_absNorm_of_le (Covers.above_le (mainModulus_pos R) hM)
  rw [modulus_absNorm] at hd
  have hn : (Q.absNorm:ℝ) ≤ (idx (mainModulus R):ℝ) := by
    exact_mod_cast Nat.le_of_dvd (idx_pos (mainModulus_pos R)) hd
  exact ((Seven.mem_oneDegreeBand K).mp hQ).2.1.not_ge (hn.trans h)

private lemma good_band_cost {R T : ℕ} {ζ : ℝ}
    (hloss : orderLoss R ζ 0.0001) (hb : ∀ Q ∈ band T, Q ∉ primesAbove (mainModulus R))
    (hband : (1.15:ℝ) ≤ ∑ Q ∈ band T, 1 / (Q.absNorm:ℝ)) :
    (1.14:ℝ) ≤ ∑ Q ∈ (band T).filter (goodAt R ζ), selCost Q := by
  have hbad : (∑ Q ∈ (band T).filter (fun Q => ¬goodAt R ζ Q), 1 / (Q.absNorm:ℝ)) ≤ 0.0001 := by
    apply hloss
    intro Q hQ
    obtain ⟨hQ, hnot⟩ := mem_filter.mp hQ
    have hprime := ((Seven.mem_oneDegreeBand K).mp hQ).1
    exact ⟨hprime, hb Q hQ, lt_of_not_ge (fun h => hnot ⟨hprime, hb Q hQ,h⟩)⟩
  have hsum := sum_filter_add_sum_filter_not (s := band T) (p := goodAt R ζ)
    (f := fun Q => 1 / (Q.absNorm:ℝ))
  have hle : (∑ Q ∈ (band T).filter (goodAt R ζ), 1 / (Q.absNorm:ℝ)) ≤
      ∑ Q ∈ (band T).filter (goodAt R ζ), selCost Q :=
    sum_le_sum fun Q hQ => inv_le_cost (mem_filter.mp hQ).2.prime
  linarith only [hbad, hsum, hband, hle]

private lemma generator_prime {a : Quad} (ha : good a) :
    Prime (Ideal.span {ofQuad a}) := by
  apply Seven.prime_of_prime_norm K
  rw [Ideal.absNorm_span_singleton, norm_eq]
  exact ha

private lemma generator_eq {a : Quad} (ha : good a) {Q : Ideal O} (hQ : Prime Q)
    (h : ofQuad a ∈ Q) : Q = Ideal.span {ofQuad a} := by
  have ha' := generator_prime ha
  exact ((Ideal.isPrime_of_prime ha').isMaximal ha'.ne_zero).eq_of_le
    (Ideal.isPrime_of_prime hQ).ne_top (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h)) |>.symm

private lemma product_avoids {a b : Quad} (ha : good a) (hb : good b) {Q : Ideal O}
    (hQ : Prime Q) (hQa : Q.absNorm < nval a) (hQb : Q.absNorm < nval b) :
    ofQuad (prod a b) ∉ Q := by
  rw [ofQuad_mul, (Ideal.isPrime_of_prime hQ).mul_mem_iff_mem_or_mem]
  exact not_or.mpr ⟨avoids_small_prime hQ ha hQa, avoids_small_prime hQ hb hQb⟩

private lemma product_hit {A B : Finset (Ideal O)} {D : ℕ} {a b : Quad}
    (hp : ∀ Q ∈ A, Prime Q) (ha : good a) (hb : good b) (hD : D < nval b)
    (hB : B = hitPrimes A (ofQuad (prod a b))) {d : Finset (Ideal O)} (hd : d ∈ selPack A D)
    {Q : Ideal O} (hQ : Q ∈ d) :
    Q ∈ B ↔ Q = Ideal.span {ofQuad a} := by
  subst B
  have hQA := (pack_mem.mp hd).1 hQ
  have hqp := hp Q hQA
  have hno := avoids_small_prime hqp hb ((period_mem_le hp hd hQ).trans_lt hD)
  rw [hitPrimes, mem_filter, ofQuad_mul, (Ideal.isPrime_of_prime hqp).mul_mem_iff_mem_or_mem,
    and_iff_right hQA, or_iff_left hno]
  exact ⟨generator_eq ha hqp, fun h => h ▸ Ideal.subset_span (Set.mem_singleton _)⟩

theorem weight_late {ζ τ : ℝ} (hτ : 0 < τ) (hτ' : τ < 0.01) :
    ∀ᶠ R : ℕ in atTop, orderLoss R ζ 0.0001 →
      ∀ᶠ T : ℕ in atTop, ∀ {N : ℕ} [NeZero N], 32*T < N →
      ∀ a b : Quad, good a → good b →
      (T:ℝ)^(1.60:ℝ) ≤ mass a → mass a ≤ (T:ℝ)^(1.76:ℝ) →
      (T:ℝ)^(2.24:ℝ) ≤ mass b → prod a b ∈ box4 T →
      SievePair.sigma N R T ζ (Edge.reduce N (prod a b)) = (SievePair.density R T ζ)⁻¹ ∧
      1/2 ≤ SievePair.weight N R T ζ (1-τ) (Edge.reduce N (prod a b)) := by
  apply Eventually.of_forall
  intro R hloss
  filter_upwards [eventually_ge_atTop (21:ℕ), lower_band, band_away R, small_power,
    logSize_lim.eventually smoothed_small] with T ht hband haway hsmall hsmooth
  intro N hn hN a b ha hb ha₁ _ hb₁ hprod
  let A := SievePair.rough R T ζ
  let B := hitPrimes A (ofQuad (prod a b))
  let J := (band T).filter (goodAt R ζ)
  let D := selLevel (1-τ) T
  let P := Ideal.span {ofQuad a}
  have ht₂ : 2 ≤ T := by omega
  have ht' : 1 < (T:ℝ) := by exact_mod_cast (show 1 < T by omega)
  have hlower : (P.absNorm:ℝ) = mass a := by
    change ((Ideal.span {ofQuad a}).absNorm:ℝ) = mass a
    rw [Ideal.absNorm_span_singleton, norm_eq, mass, nval]
  have hhp (Q) (hQ : Q ∈ A) := SievePair.rough_prime Q hQ
  have hd : 1 ≤ D := SievePair.level_pos ht₂ (by linarith)
  have hd' : (D:ℝ) ≤ (T:ℝ)^(2.0:ℝ) := level_power ht₂ (by linarith)
  have hdb : D < nval b := by
    have h : (D:ℝ) < ((nval b:ℕ):ℝ) := hd'.trans_lt
      ((rpow_lt_rpow_of_exponent_lt ht' (by norm_num : (2.0:ℝ) < 2.24)).trans_le hb₁)
    exact_mod_cast h
  have hbox : prod a b ∈ box4 (5*T:ℝ) :=
    box_mem.mpr ((box_mem.mp hprod).trans (by linarith [Nat.cast_nonneg (α:=ℝ) T]))
  constructor
  · rw [SievePair.sigma, SievePair.pull_val hN _ hbox]
    have hsm := hsmooth (SievePair.small R T ζ)
      (fun Q hQ => (SievePair.small_good Q hQ).prime) SievePair.small_upper
    refine hsm.exact_on _ (fun Q hQ => product_avoids ha hb (SievePair.small_good Q hQ).prime ?_ ?_)
    · have ha' : (Q.absNorm:ℝ) < (nval a:ℝ) :=
        ((SievePair.small_upper Q hQ).trans hsmall).trans_lt
          ((rpow_lt_rpow_of_exponent_lt ht' (by norm_num : (0.40:ℝ) < 1.60)).trans_le ha₁)
      exact_mod_cast ha'
    · have hb' : (Q.absNorm:ℝ) < (nval b:ℝ) :=
        ((SievePair.small_upper Q hQ).trans hsmall).trans_lt
          ((rpow_lt_rpow_of_exponent_lt ht' (by norm_num : (0.40:ℝ) < 2.24)).trans_le hb₁)
      exact_mod_cast hb'
  rw [SievePair.weight, SievePair.pull_val hN _ hbox]
  change (1/2:ℝ) ≤ selWeight A D B
  have hit (d) (hd : d ∈ selPack A D) (Q) (hQ : Q ∈ d) : Q ∈ B ↔ Q = P :=
    product_hit hhp ha hb hdb rfl hd hQ
  by_cases hP : P ∈ A
  · have h21 : 21 ≤ P.absNorm := by
      have hbase : (21:ℝ) ≤ T := by exact_mod_cast ht
      have hpw : (T:ℝ) ≤ (T:ℝ)^(1.60:ℝ) := by
        calc
          (T:ℝ) = (T:ℝ)^(1:ℝ) := (rpow_one _).symm
          _ ≤ _ := rpow_le_rpow_of_exponent_le ht'.le (by norm_num)
      exact_mod_cast hbase.trans (hpw.trans (ha₁.trans_eq hlower.symm))
    have hdl : D < P.absNorm * P.absNorm := by
      have hmul := mul_le_mul (ha₁.trans_eq hlower.symm) (ha₁.trans_eq hlower.symm)
        (rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)
      rw [← rpow_add (zero_lt_one.trans ht'), show (1.60:ℝ) + 1.60 = 3.20 by norm_num] at hmul
      exact_mod_cast hd'.trans_lt ((rpow_lt_rpow_of_exponent_lt ht'
        (by norm_num : (2.0:ℝ) < 3.20)).trans_le hmul)
    have hgap : ((D/P.absNorm:ℕ):ℝ) ≤ (T:ℝ)^(0.40:ℝ) := by
      have hP' : (0:ℝ) < P.absNorm := by exact_mod_cast (show 0 < P.absNorm by omega)
      apply le_of_mul_le_mul_right _ hP'
      calc
        _ ≤ (D:ℝ) := by exact_mod_cast Nat.div_mul_le_self D P.absNorm
        _ ≤ (T:ℝ) ^ (2.0:ℝ) := hd'
        _ = (T:ℝ)^(0.40:ℝ) * (T:ℝ)^(1.60:ℝ) := by
          rw [← rpow_add (zero_lt_one.trans ht')]; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left (ha₁.trans_eq hlower.symm) (by positivity)
    apply selWeight_half hhp hd hP h21 hdl hit (J := J)
    · intro Q hQ
      obtain ⟨hQ, hgood⟩ := mem_filter.mp hQ
      have h := band_bounds ht₂ hQ
      apply mem_roughPrimes.mpr
      refine ⟨hgood, ?_, ?_⟩
      · exact_mod_cast ((Nat.floor_le (exp_pos _).le).trans hsmall).trans_lt
          ((rpow_lt_rpow_of_exponent_lt ht' (by norm_num : (0.40:ℝ) < 0.44)).trans_le h.2.1.le)
      · exact_mod_cast h.2.2.trans ((rpow_le_rpow_of_exponent_le ht'.le
          (by norm_num : (1.56:ℝ) ≤ 2)).trans_eq (rpow_natCast (T:ℝ) 2))
    · intro Q hQ
      have h := band_bounds ht₂ (mem_filter.mp hQ).1
      exact_mod_cast hgap.trans_lt ((rpow_lt_rpow_of_exponent_lt ht'
        (by norm_num : (0.40:ℝ) < 0.44)).trans_le h.2.1.le)
    · intro Q hQ
      have h := band_bounds ht₂ (mem_filter.mp hQ).1
      exact_mod_cast h.2.2.trans ((rpow_le_rpow_of_exponent_le ht'.le
        (by norm_num : (1.56:ℝ) ≤ 1.60)).trans (ha₁.trans_eq hlower.symm))
    · exact good_band_cost hloss haway hband
  · rw [selWeight_no_hit hhp hd]
    · norm_num
    · intro d hd Q hQ hh
      exact hP ((hit d hd Q hQ).mp hh ▸ (pack_mem.mp hd).1 hQ)

end Quartic5.Semi

end
end

section

/-! A semiprime witness with a single density constant for every sufficiently large modulus. -/

noncomputable section
namespace Quartic5.Semi

theorem supply {t d : ℝ} {Ω : Set Space} (ht : t^4 = 5) (h : GoodWindow t d Ω) :
    ∃ C : ℝ, 0 < C ∧ SupplyResult t d Ω C := by
  apply supply_of_weight ht h
  intro τ hτ ζ _
  exact weight_late hτ.1 (by linarith only [hτ.2])

end Quartic5.Semi

end
end
