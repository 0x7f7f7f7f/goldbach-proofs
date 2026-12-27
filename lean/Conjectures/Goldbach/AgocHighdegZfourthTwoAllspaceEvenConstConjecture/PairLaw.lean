import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.Layout
import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.MainEstimate
import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.SparseOuter

-- SPDX-License-Identifier: Apache-2.0
/- Adapted for a quartic field of signature (2,1) from TestProbability in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/


-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the pure quartic ring from TestProbability in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

/-! Uniformity in the residue and in the logarithmic scale for each fixed modulus. -/

open Filter Real NumberField Finset
open scoped Classical Topology
noncomputable section

namespace Qrt2.Semi
open Supply

variable {t d A B K : ℝ} {Ω : Set Space} {M T : ℕ} {r s : Residue.Ring M}

def quota (Ω : Set Space) := (dedekindZeta_residue Field.K)⁻¹ * vol Ω / 8

def common (d : ℝ) (Ω : Set Space) := min (quota (cube d)) (quota Ω)

lemma quota_pos (hv : 0 < vol Ω) : 0 < quota Ω :=
  div_pos (mul_pos (inv_pos.mpr (dedekindZeta_residue_pos Field.K)) hv) (by norm_num)

theorem common_pos (h : GoodWindow t d Ω) : 0 < common d Ω :=
  lt_min (quota_pos (cube_pos h.hd)) (quota_pos h.volume_pos)

theorem quota_late (ht : Fejer.Root t) (hb : Bornology.IsBounded Ω)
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

theorem quota_uniform (ht : Fejer.Root t) (hb : Bornology.IsBounded Ω)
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

structure Sizes (t d : ℝ) (Ω : Set Space) (M T : ℕ) (K : ℝ) : Prop where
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
  masses : ∀ {A B : ℝ}, Scales T A B → ∀ {r s : Residue.Ring M} {a b : Triple},
    a ∈ primes t (cube d) A M r → b ∈ primes t Ω B M s →
    (T:ℝ)^(1.60:ℝ) ≤ mass a ∧ mass a ≤ (T:ℝ)^(1.76:ℝ) ∧
      (T:ℝ)^(2.24:ℝ) ≤ mass b

theorem sizes_late (ht : Fejer.Root t) (h : GoodWindow t d Ω) (hm : 0 < M) :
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

private theorem size_nonempty {P : Finset Triple} {u : ℝ} (h : GoodWindow t d Ω) (hu : 0 < u)
    (hc : common d Ω * u^4 ≤ phiK M * log T * (P.card:ℝ)) : P.Nonempty := by
  by_contra! he
  rw [he,card_empty,Nat.cast_zero,mul_zero] at hc
  exact (mul_pos (common_pos h) (pow_pos hu 4)).not_ge hc

theorem Sizes.nonempty (g : Sizes t d Ω M T K) (h : GoodWindow t d Ω)
    (hs : Scales T A B) (hr : IsUnit r) (hu : IsUnit s) :
    (primes t (cube d) A M r).Nonempty ∧ (primes t Ω B M s).Nonempty :=
  ⟨size_nonempty h hs.first (g.counts hs hr hu).1,
   size_nonempty h hs.second (g.counts hs hr hu).2⟩

theorem Sizes.pair (g : Sizes t d Ω M T K) (ht : Fejer.Root t) (h : GoodWindow t d Ω)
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
    refine ⟨g.smallBound A hs.first _ (mem_filter.mp hx).1,(mem_filter.mp hx).2.1,
      lt_of_lt_of_le (rpow_lt_rpow_of_exponent_lt hT (by norm_num : (0.1:ℝ) < 1.60)) hl,
      ?_⟩
    intro i
    have hu (j : Places) : A/2 ≤ ‖place (ev (coeff x)) j‖ :=
      le_trans (by linarith only [hs.first] : A/2 ≤ 0.9*A) (small_low ht h.hd1 hs.first hx j).1
    have he : t = α₀ := by
      apply (pow_left_inj₀ (by linarith [ht.lo] : 0 ≤ t) αpos.le (by decide : (4:ℕ) ≠ 0)).mp
      exact ht.cubic.trans αroot.cubic.symm
    rw [ev_coeff] at hu
    rw [he]
    fin_cases i
    · exact hu 0
    · exact hu 1
    · exact hu 2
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

end Qrt2.Semi

end
end

section

/-! Uniqueness of the sampled factorization by divisibility of integer norms. -/

open Filter Real Finset
open scoped Classical
noncomputable section

namespace Qrt2.Semi
open Supply

variable {t d A : ℝ} {Ω : Set Space} {M T N : ℕ} {r s : Residue.Ring M}
    {a b c e : Triple}

theorem mass_gap {a b : Triple} (ht : 1 < T)
    (ha : mass a ≤ (T:ℝ)^(1.76:ℝ)) (hb : (T:ℝ)^(2.24:ℝ) ≤ mass b) :
    nval a < nval b := by
  apply Nat.cast_lt (α:=ℝ) |>.mp
  exact (ha.trans_lt (rpow_lt_rpow_of_exponent_lt (by exact_mod_cast ht)
    (by norm_num : (1.76:ℝ) < 2.24))).trans_le hb

private lemma norm_divides (ha : good a) (he : good e)
    (hlt : nval a < nval e) (h : prod a b = prod c e) : nval a ∣ nval c := by
  have hd : nval a ∣ nval c * nval e := by
    change nval a ∣ (normForm c).natAbs * (normForm e).natAbs
    rw [← Int.natAbs_mul,← Qrt2.norm_prod,← h,Qrt2.norm_prod,Int.natAbs_mul]
    exact dvd_mul_right _ _
  exact ((show Nat.Prime (nval a) from ha).dvd_mul.mp hd).resolve_right
    (fun hp => hlt.ne ((Nat.prime_dvd_prime_iff_eq ha he).mp hp))

private lemma diff_divides (ha : good a) (he : good e)
    (hlt : nval a < nval e) (h : prod a b = prod c e) : nval a ∣ nval (a-c) := by
  have hh : prod a (e-b) = prod (a-c) e := by
    rw [prod_sub, h, Qrt2.prod_comm (a-c), prod_sub, Qrt2.prod_comm e a,
      Qrt2.prod_comm e c]
  exact norm_divides ha he hlt hh

theorem small_unique (ht : Fejer.Root t) (_hd : 0 < d) (hd' : LogGrid.tiny d) (hA : 0 < A)
    (ha : a ∈ primes t (cube d) A M r) (hc : c ∈ primes t (cube d) A M s)
    (h : nval a ∣ nval (a-c)) : a = c := by
  have hm : mass (a-c) ≤ (0.2*A)^4 := by
    apply (size_bounds (a:=a-c) (L:=0) (U:=0.2*A) le_rfl _).2
    intro i
    refine ⟨norm_nonneg _,?_⟩
    rw [coeff_sub,map_sub,place_sub,← sub_sub_sub_cancel_right _ _ (A:ℂ)]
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
  rw [good,Qrt2.norm_prod,Int.natAbs_mul] at h
  have he := (Nat.prime_dvd_prime_iff_eq ha h).mp (dvd_mul_right _ _)
  exact (lt_mul_of_one_lt_right ha.pos hb.one_lt).ne he

variable {x : Residue.Ring M} {i j : Index M}

theorem left_unique (ht : Fejer.Root t) (hd : 0 < d) (hd' : LogGrid.tiny d)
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
  have hn : Field.ofTriple a ≠ 0 := by
    intro h
    have h₀ : a = 0 := Field.ofTriple_inj (h.trans (map_zero _).symm)
    subst a
    exact (show (nval 0).Prime from ha').ne_zero (by simp [nval,normForm])
  have hh := congrArg Field.ofTriple he
  rw [Field.ofTriple_mul,Field.ofTriple_mul] at hh
  exact ⟨Prod.ext hij (Units.ext (hra.symm.trans hrc)), rfl,
    Field.ofTriple_inj (mul_left_cancel₀ hn hh)⟩

theorem inside_index (ht : Fejer.Root t) (h : GoodWindow t d Ω) [Fintype (Residue.Ring M)]
    (hT : 1 < T) (hi : i ∈ indices M T)
    (ha : a ∈ left t d i) (hb : b ∈ right t Ω T x i) :
    prod a b ∈ box3 T ∧ Residue.res M (prod a b) = x ∧ ¬good (prod a b) := by
  obtain ⟨h₁,h₂⟩ := product_inside ht h (indices_spec hT hi) ha hb
  rw [mul_left_comm,Units.mul_inv, mul_one] at h₂
  exact ⟨h₁,h₂,product_not_good (mem_filter.mp ha).2.1 (mem_filter.mp hb).2.1⟩

theorem unique_index (ht : Fejer.Root t) (h : GoodWindow t d Ω) [Fintype (Residue.Ring M)]
    (hT : 1 < T) (hN : 32*T < N) (hi : i ∈ indices M T) (hj : j ∈ indices M T)
    (ha : a ∈ left t d i) (hb : b ∈ right t Ω T x i)
    (hc : c ∈ left t d j) (he : e ∈ right t Ω T x j)
    (hgap : nval a < nval e)
    (hy : Edge.reduce N (prod a b) = Edge.reduce N (prod c e)) :
    i = j ∧ a = c ∧ b = e := by
  have hh : box3 T ⊆ box3 (5*T:ℝ) := fun y hy =>
    box_mem.mpr (by linarith [box_mem.mp hy,Nat.cast_nonneg (α:=ℝ) T])
  exact left_unique ht h.hd h.hd1 ha hc (mem_filter.mp he).2.1 hgap
    (Desieve.small_injective hN (hh (inside_index ht h hT hi ha hb).1)
      (hh (inside_index ht h hT hj hc he).1) hy)

end Qrt2.Semi

end
end

section

/-! Interface between the product sampling law and the spectral argument. -/

open Filter Finset
open scoped Classical
noncomputable section

namespace Qrt2.Semi
open Orders

structure Output (t d : ℝ) (Ω : Set Space) (R T : ℕ) (ζ τ C K : ℝ)
    {M : ℕ} [Fintype (Residue.Ring M)] (x : Residue.Ring M)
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

end Qrt2.Semi

end
end

section

/-! The modulus-independent upper bound for each atom in the product distribution. -/

open Real Finset
open scoped Classical
noncomputable section

namespace Qrt2.Semi
open Supply

def price (d : ℝ) (Ω : Set Space) := 100*density / common d Ω ^ 2

variable {t d K : ℝ} {Ω : Set Space} {M T N : ℕ}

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

theorem Sizes.law_bound (g : Sizes t d Ω M T K) (ht : Fejer.Root t)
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

end Qrt2.Semi

end
end

section

/-! From a lower bound for the weights on semiprimes to the complete test law. -/

open Filter Finset
open scoped Classical
noncomputable section

namespace Qrt2.Semi
open Supply Orders

def WeightBound (R T : ℕ) (ζ τ : ℝ) : Prop :=
  ∀ {N : ℕ} [NeZero N], 32*T < N → ∀ a b : Triple, good a → good b →
    (T:ℝ)^(1.60:ℝ) ≤ mass a → mass a ≤ (T:ℝ)^(1.76:ℝ) →
    (T:ℝ)^(2.24:ℝ) ≤ mass b → prod a b ∈ box3 T →
    SievePair.sigma N R T ζ (Edge.reduce N (prod a b)) = (SievePair.density R T ζ)⁻¹ ∧
    1/2 ≤ SievePair.weight N R T ζ (1-τ) (Edge.reduce N (prod a b))

variable {t d K ζ τ : ℝ} {Ω : Set Space} {M T R N : ℕ}

theorem Sizes.output (g : Sizes t d Ω M T K) (ht : Fejer.Root t)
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

theorem supply_of_weight (ht : Fejer.Root t) (h : GoodWindow t d Ω)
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

end Qrt2.Semi

end
end
