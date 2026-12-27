import Mathlib
import Conjectures.TriangleLogSaving.Pf09.SieveCore

/-!
Two and four forbidden residues with the same reflection modulus.
The finite sieve and the scale reduction adapt the proofs of Pf09.dens_prime,
Pf09.active5_mass, Pf09.sift5 and Pf09.sieve_scale5 in the imported file.
Here the number of distinct roots can drop from 2r to r at primes dividing N.
-/

namespace TsSieve

noncomputable section
open Finset Filter Pf09
open scoped Classical

def rough (N x : ℕ) := ∀ p ∈ Finset.Icc 2 N, Nat.Prime p → p^3 ≤ N → ¬ p ∣ x

def J (N : ℕ) := (Finset.Icc 1 (N-1)).filter fun x =>
  N ≤ 3*x ∧ 3*x ≤ 2*N ∧ rough N x ∧ rough N (N-x)

private def cnt (A : Finset ℕ) (p : ℕ) := (A.image fun a : ℕ => (a : ZMod p)).card

private lemma dens_cnt {p : ℕ} (hp : p.Prime) (A : Finset ℕ) :
    dens A p = (cnt A p : ℝ) / p := by
  let _ : Fact p.Prime := ⟨hp⟩
  have he : univ.filter (fun x : ZMod p => (∏ a ∈ A, (x - a)) = 0) =
      A.image (fun a : ℕ => (a : ZMod p)) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, prod_eq_zero_iff, sub_eq_zero, mem_image]
    simp [eq_comm]
  rw [dens_val, roots_card, he]
  rfl

-- The local loss for a prime dividing N occurs once for each opposing pair.
private def need (N r p : ℕ) := if p ∣ N then r else 2*r

private lemma local_fac {N r p : ℕ} {A : Finset ℕ} (hp : p.Prime)
    (hl : need N r p ≤ cnt A p) (hh : cnt A p < p) :
    (fac p * (if ¬ p ∣ N then fac p else 1)) ^ r ≤ (1 - dens A p)⁻¹ := by
  have ha : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  rw [dens_cnt hp, show (fac p * (if ¬ p ∣ N then fac p else 1)) ^ r = fac p ^ need N r p by
    by_cases h : p ∣ N
    · simp [need, h]
    · simp [need, h, pow_mul, sq]]
  refine (pow_le_pow_right₀ (fac_bd hp).1 hl).trans ?_
  rw [fac, inv_pow]
  have hh' : (cnt A p : ℝ) < p := by exact_mod_cast hh
  apply inv_anti₀ (sub_pos.mpr ((div_lt_one (by exact_mod_cast hp.pos : (0:ℝ) < p)).mpr hh'))
  simpa only [mul_neg, ← sub_eq_add_neg, ← div_eq_mul_inv] using
    one_add_mul_le_pow (by linarith : -2 ≤ -(p : ℝ)⁻¹) (cnt A p)

private lemma harmonic_active {y D : ℕ} (hD : 0 < D) :
    Real.log ((y : ℝ) + 1) ≤ (∏ p ∈ active5 y D, fac p) * (V 30 * V D) := by
  have hsp : y.primesLE ⊆ active5 y D ∪ (30 * D).primeFactors := by
    intro p h
    by_cases hm : p ∈ (30 * D).primeFactors
    · exact mem_union_right _ hm
    · exact mem_union_left _ (mem_sdiff.mpr ⟨h, hm⟩)
  have hdis : Disjoint (active5 y D) (30 * D).primeFactors := sdiff_disjoint
  have hpr : ∀ p ∈ active5 y D ∪ (30 * D).primeFactors, Nat.Prime p := by
    intro p h
    rcases mem_union.mp h with h | h
    · exact (active5_sub hD h).1
    · exact Nat.prime_of_mem_primeFactors h
  refine (harmonic_product y).trans ?_
  change (∏ p ∈ y.primesLE, fac p) ≤ _
  refine (le_mul_of_one_le_right (zero_le_one.trans (prod_large
    (fun p h => Nat.prime_of_mem_primesLE h))) (prod_large (S :=
    (active5 y D ∪ (30 * D).primeFactors) \ y.primesLE)
    (fun p h => hpr p (mem_sdiff.mp h).1))).trans ?_
  rw [mul_comm, prod_sdiff hsp, prod_union hdis]
  exact mul_le_mul_of_nonneg_left (V_mul (by norm_num) hD)
    (zero_le_one.trans (prod_large (fun p h => (active5_sub hD h).1)))

private lemma active_mass {y D N r : ℕ} {A : Finset ℕ} (hD : 0 < D) (hN : 0 < N)
    (h : ∀ p ∈ active5 y D, need N r p ≤ cnt A p ∧ cnt A p < p) :
    Real.log ((y : ℝ) + 1) ^ (2*r) ≤
    (∏ p ∈ active5 y D, (1 - dens A p)⁻¹) * ((V 30 * V D) ^ (2*r) * V N ^ r) := by
  let S := active5 y D
  have hp (p : ℕ) (h : p ∈ S) := (active5_sub hD h).1
  have hall := harmonic_active (y := y) hD
  have hsub : (S.filter fun p => p ∣ N) ⊆ N.primeFactors := by
    intro p h
    have ht := mem_filter.mp h
    exact Nat.mem_primeFactors.mpr ⟨hp p ht.1, ht.2, hN.ne'⟩
  have hsmall : (∏ p ∈ S.filter (fun p => p ∣ N), fac p) ≤ V N := by
    refine (le_mul_of_one_le_right (zero_le_one.trans
      (prod_large (fun p h => hp p (mem_filter.mp h).1))) (prod_large
        (S := N.primeFactors \ (S.filter fun p => p ∣ N))
        (fun p h => Nat.prime_of_mem_primeFactors (mem_sdiff.mp h).1))).trans_eq ?_
    rw [mul_comm, prod_sdiff hsub]
    rfl
  have hsep : (∏ p ∈ S, fac p) ≤ (∏ p ∈ S, if ¬ p ∣ N then fac p else 1) * V N := by
    rw [← prod_filter, mul_comm]
    have hs := prod_filter_mul_prod_filter_not (s := S) (fun p => p ∣ N) fac
    rw [← hs]
    exact mul_le_mul_of_nonneg_right hsmall (zero_le_one.trans
      (prod_large (fun p h => hp p (mem_filter.mp h).1)))
  have hpos := mul_nonneg (Vpos 30).le (Vpos D).le
  have hlog : 0 ≤ Real.log ((y : ℝ) + 1) := Real.log_nonneg (by simp)
  have hsq := mul_le_mul hall (hall.trans (mul_le_mul_of_nonneg_right hsep hpos))
    hlog (hlog.trans hall)
  rw [pow_mul, sq]
  refine (pow_le_pow_left₀ (mul_nonneg hlog hlog) hsq r).trans ?_
  rw [show (∏ p ∈ active5 y D, fac p) * (V 30 * V D) *
      ((∏ p ∈ S, if ¬ p ∣ N then fac p else 1) * V N * (V 30 * V D)) =
      ((∏ p ∈ S, fac p) * (∏ p ∈ S, if ¬ p ∣ N then fac p else 1)) *
      ((V 30 * V D)^2 * V N) by unfold S; ring,
    mul_pow, mul_pow _ (V N), ← pow_mul, ← prod_mul_distrib, ← prod_pow]
  have hVN := Vpos N
  refine mul_le_mul_of_nonneg_right (prod_le_prod₀ ?_ ?_) (by positivity)
  · intro p h
    have hfp := (fac_bd (hp p h)).1
    exact pow_nonneg (mul_nonneg (zero_le_one.trans hfp)
      (by split <;> linarith)) _
  · exact fun p h' => local_fac (hp p h') (h p h').1 (h p h').2

private def Admits (N : ℕ) (A B : Finset ℕ) :=
    ∀ x ∈ B, x < N ∧ ∀ a ∈ A, rough N ((x : ℤ) - a).natAbs

private def Roots (D N r : ℕ) (A : Finset ℕ) :=
    ∀ p : ℕ, p.Prime → ¬ p ∣ D → need N r p ≤ cnt A p ∧ cnt A p ≤ 5

-- Use Pf09's polynomial Selberg sieve, keeping the primes dividing N active.
set_option maxHeartbeats 1000000 in
private lemma sift {N D y r : ℕ} {A B : Finset ℕ}
    (hD : 0 < D) (hN : 0 < N) (hr : 0 < r) (hy : 2 ≤ y) (hyN : y^3 ≤ N)
    (hroots : Roots D N r A) (hadm : Admits N A B) :
    (B.card : ℝ) * Real.log ((y : ℝ) + 1) ^ (2*r) ≤
      2 * N * ((V 30 * V D)^(2*r) * V N^r) +
        (y : ℝ)^120 * Real.log ((y : ℝ) + 1)^(2*r) := by
  let S := active5 y D
  let P := ∏ p ∈ S, p
  have hpf : P.primeFactors = S := Nat.primeFactors_prod (fun p h => (active5_sub hD h).1)
  have hsq : Squarefree P := by
    have h := Nat.squarefree_prod_primeFactors P
    rw [hpf] at h
    exact h
  have hmem (p) (hp : Nat.Prime p) (hd : p ∣ P) : p ∈ S :=
    hpf ▸ Nat.mem_primeFactors.mpr ⟨hp, hd, hsq.ne_zero⟩
  have hcnt (p) (h : p ∈ S) : need N r p ≤ cnt A p ∧ cnt A p < p := by
    obtain ⟨hp, _, hp5, hpd⟩ := active5_sub hD h
    obtain ⟨hl, hu⟩ := hroots p hp hpd
    exact ⟨hl, hu.trans_lt hp5⟩
  have hpos (p : ℕ) (hp : p.Prime) (hd : p ∣ P) : 0 < dens A p := by
    have hl : 0 < need N r p := by unfold need; split <;> omega
    rw [dens_cnt hp]
    exact div_pos (by exact_mod_cast hl.trans_le (hcnt p (hmem p hp hd)).1)
      (by exact_mod_cast hp.pos)
  have hlt (p : ℕ) (hp : p.Prime) (hd : p ∣ P) : dens A p < 1 := by
    rw [dens_cnt hp]
    exact (div_lt_one (by exact_mod_cast hp.pos : (0:ℝ) < p)).mpr
      (by exact_mod_cast (hcnt p (hmem p hp hd)).2)
  let s := imageSieve (range N) (poly A) P hsq (dens A) (dens_mul A) hpos hlt
  have hS : s.prodPrimes.primeFactors = S := hpf
  have hh : (B.card : ℝ) ≤ s.siftedSum := by
    unfold s
    rw [imageSieve_siftedSum]
    apply Nat.cast_le.mpr
    apply card_le_card
    intro x h
    obtain ⟨hx, hx'⟩ := hadm x h
    refine mem_filter.mpr ⟨mem_range.mpr hx, ?_⟩
    by_contra hm
    obtain ⟨p, hp, hpd, hm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hm
    have hpy := (active5_sub hD (hmem p hp hpd)).2.1
    have hpN : p^3 ≤ N := (Nat.pow_le_pow_left hpy 3).trans hyN
    have hpN' : p ≤ N := (Nat.le_self_pow (by decide : 3 ≠ 0) p).trans hpN
    rw [poly, Int.natAbs_prod] at hm
    obtain ⟨a, ha, hd⟩ := (hp.prime.dvd_finsetProd_iff _).mp hm
    exact hx' a ha p (mem_Icc.mpr ⟨hp.two_le, hpN'⟩) hp hpN hd
  have hz : 1 ≤ y ^ 20 := Nat.one_le_pow _ y (by omega)
  have herr : s.siftedSum ≤ (N : ℝ) / normalizer s (y ^ 20) + (y : ℝ) ^ 120 := by
    have hb : s.totalMass = (N : ℝ) := by
      change ((range N).card : ℝ) = _
      rw [card_range]
    rw [← hb, show (y : ℝ) ^ 120 = ((y ^ 20 : ℕ) : ℝ) ^ 6 by rw [Nat.cast_pow, ← pow_mul]]
    apply sieve_error s hz
    · intro d hd
      rw [BoundingSieve.rem, hb]
      unfold s
      rw [imageSieve_multSum]
      exact poly_rem A (Nat.pos_of_mem_divisors hd).ne' N
    · intro d hd
      have hn := s.nu_pos_of_dvd_prodPrimes (Nat.dvd_of_mem_divisors hd)
      change 0 < dens A d at hn
      change (dens A d)⁻¹ ≤ _
      rw [dens_val] at hn ⊢
      have hc : 1 ≤ Nat.card (roots A d) := by
        by_contra! h
        simp [show Nat.card (roots A d) = 0 by omega] at hn
      rw [inv_div]
      exact div_le_self (by positivity) (by exact_mod_cast hc)
  have hret : Real.log ((y : ℝ) + 1) ^ (2*r) ≤
      2 * normalizer s (y ^ 20) * ((V 30 * V D)^(2*r) * V N^r) := by
    refine (active_mass hD hN hcnt).trans (mul_le_mul_of_nonneg_right ?_
      (mul_nonneg (pow_nonneg (mul_nonneg (Vpos _).le (Vpos _).le) _)
        (pow_nonneg (Vpos _).le _)))
    have hm : ∀ p ∈ s.prodPrimes.primeFactors, s.nu p ≤ 5 / (p : ℝ) := by
      intro p hp
      obtain ⟨hpp, _, _, hnD⟩ := active5_sub hD (show p ∈ S by rwa [← hS])
      change dens A p ≤ _
      rw [dens_cnt hpp]
      exact div_le_div_of_nonneg_right (by exact_mod_cast (hroots p hpp hnD).2)
        (by positivity)
    refine le_trans ?_ (sieve_norm5 s hy (by rw [hS]; exact sdiff_subset) hm)
    rw [hS]
    exact le_rfl
  have hn := normalizer_pos s hz
  refine (mul_le_mul_of_nonneg_right (hh.trans herr)
    (pow_nonneg (Real.log_nonneg (by simp)) _)).trans ?_
  rw [add_mul]
  apply add_le_add_left
  refine (mul_le_mul_of_nonneg_left hret (by positivity : 0 ≤ (N : ℝ) / normalizer s (y ^ 20))).trans_eq ?_
  field_simp

private def Good (N : ℕ) := ∀ (D r : ℕ) (A B : Finset ℕ),
    0 < D → 0 < r → 2*r ≤ 5 → Roots D N r A → Admits N A B →
      (B.card : ℝ) * Real.log N ^ (2*r) ≤ K5 * N * V N^r * V D^(2*r)

-- Follow Pf09.sieve_scale5, with the two different singular factors separated.
set_option maxHeartbeats 1000000 in
private lemma eventually_good : ∀ᶠ N in atTop, Good N := by
  have ha := ((Real.tendsto_exp_div_pow_atTop 10).comp log_grows).eventually_ge_atTop 1
  filter_upwards [ha, log_grows.eventually_ge_atTop 1,
    log_grows.eventually_ge_atTop (240 * Real.log 2), eventually_gt_atTop 1] with X h10 hL hc hX
  let L := Real.log X
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hXr : (1 : ℝ) < X := by exact_mod_cast hX
  change 1 ≤ Real.exp (Real.log X) / L ^ 10 at h10
  rw [Real.exp_log (by positivity), le_div_iff₀ (by positivity), one_mul] at h10
  let y := ⌊Real.exp (L / 240)⌋₊
  have hy : 2 ≤ y := by
    apply Nat.le_floor
    push_cast
    exact (Real.log_le_iff_le_exp (by norm_num)).mp (by unfold L; linarith only [hc])
  have hy' : (y : ℝ) ^ 240 ≤ X := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg y) (Nat.floor_le (Real.exp_pos _).le) _).trans ?_
    rw [← Real.exp_nat_mul, show (240 : ℕ) * (L / 240) = L by norm_num; ring]
    exact (Real.exp_log (by positivity : 0 < (X : ℝ))).le
  let u := Real.log ((y : ℝ) + 1)
  have ht : L / 240 ≤ u := by
    rw [← Real.exp_le_exp]
    unfold u
    rw [Real.exp_log (by positivity)]
    exact (Nat.lt_floor_add_one _).le
  have hu : 0 < u := (by positivity : 0 < L / 240).trans_le ht
  have hr : L / u ≤ 240 := (div_le_iff₀ hu).mpr (by linarith)
  have hyX : y^3 ≤ X := by
    exact (Nat.pow_le_pow_right (by omega : 0 < y) (by decide : 3 ≤ 240)).trans
      (by exact_mod_cast hy')
  intro D r A B hD hr0 hk hroots hadm
  have hrk := (pow_le_pow_left₀ (by positivity) hr (2*r)).trans
    (pow_le_pow_right₀ (by norm_num) hk)
  have he : (y : ℝ) ^ 120 * L ^ (2*r) ≤ X := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hk)
      (by positivity : 0 ≤ (y : ℝ) ^ 120)).trans ?_
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, ← pow_mul, ← pow_mul, sq (X : ℝ)]
    exact mul_le_mul hy' h10 (by positivity) (by positivity)
  have hm := mul_le_mul_of_nonneg_right (sift hD (by omega : 0 < X) hr0 hy hyX hroots hadm)
    (pow_nonneg (div_nonneg hL0.le hu.le) (2*r))
  change (B.card : ℝ) * u ^ (2*r) * (L / u) ^ (2*r) ≤
    (2 * X * ((V 30 * V D)^(2*r) * V X^r) + (y : ℝ)^120 * u^(2*r)) *
      (L / u)^(2*r) at hm
  rw [add_mul, mul_assoc _ (u ^ _), mul_assoc _ (u ^ _), ← mul_pow, mul_div_cancel₀ _ hu.ne'] at hm
  refine hm.trans ?_
  have h1 : 1 ≤ V X^r := one_le_pow₀ (Vge X)
  have h2 : 1 ≤ V D^(2*r) := one_le_pow₀ (Vge D)
  have h3 : 1 ≤ V 30 := Vge _
  rw [mul_pow]
  calc
    _ ≤ 6 * (X:ℝ) * ((V 30^5 * V D^(2*r)) * V X^r) * 240^5 +
        (X:ℝ) * V X^r * V D^(2*r) := by
      apply add_le_add
      · have hD' := Vpos D
        have hX' := Vpos X
        gcongr; norm_num
      · exact (he.trans (le_mul_of_one_le_right (by positivity) h1)).trans
          (le_mul_of_one_le_right (mul_nonneg (by positivity) (zero_le_one.trans h1)) h2)
    _ = _ := by unfold K5; ring

private lemma roots_two (N : ℕ) : Roots 1 N 1 {0,N} := by
  intro p hp _
  unfold cnt need
  rw [image_insert, image_singleton, Nat.cast_zero]
  by_cases h : p ∣ N
  · rw [ite_eq_left h, (ZMod.natCast_eq_zero_iff _ _).mpr h]
    simp
  · have nz : (N : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp h
    rw [ite_eq_right h, card_insert_of_notMem (by simpa only [mem_singleton] using nz.symm),
      card_singleton]
    decide

private lemma roots_four {N b : ℕ} (hb : b < N) :
    Roots (b * (N-b) * (N+b)) N 2 {0,b,N,N+b} := by
  intro p hp hd
  let _ : Fact p.Prime := ⟨hp⟩
  have nz : ((b * (N-b) * (N+b) : ℕ) : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff _ _).mp hd
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hb.le, mul_ne_zero_iff] at nz
  obtain ⟨⟨hb0, hNb⟩, hsum⟩ := nz
  have hne : (N : ZMod p) ≠ b := sub_ne_zero.mp hNb
  unfold cnt need
  rw [image_insert, image_insert, image_insert, image_singleton, Nat.cast_zero, Nat.cast_add]
  by_cases h : p ∣ N
  · rw [ite_eq_left h, (ZMod.natCast_eq_zero_iff _ _).mpr h, zero_add]
    simp [hb0.symm]
  · have hN : (N : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp h
    have hbN : (b : ZMod p) ≠ N + (b : ZMod p) := fun he => hN (add_eq_right.mp he.symm)
    have hNb' : (N : ZMod p) ≠ N + (b : ZMod p) := fun he => hb0 (add_eq_left.mp he.symm)
    rw [ite_eq_right h]
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · decide
    all_goals simp only [mem_insert, mem_singleton, not_or, hN.symm, hb0.symm, hsum.symm,
      hne.symm, hbN, hNb']; tauto

private lemma admitted_two (N : ℕ) : Admits N {0,N} (J N) := by
  intro x hx
  obtain ⟨hm, _, hx', h1, h2⟩ := mem_filter.mp hx
  have hx0 := (mem_Icc.mp hm).1
  refine ⟨by omega, ?_⟩
  intro a ha
  simp only [mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl
  · simpa using h1
  · rwa [← Int.natAbs_neg, neg_sub, ← Int.natCast_sub (show x ≤ a by omega), Int.natAbs_natCast]

private def shifted (N b : ℕ) := ((J N).filter fun x => x + b ∈ J N).image (fun x => x + b)

private lemma shifted_card (N b : ℕ) :
    (shifted N b).card = ((J N).filter fun x => x + b ∈ J N).card :=
  card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)

private lemma admitted_four (N b : ℕ) : Admits N {0,b,N,N+b} (shifted N b) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  obtain ⟨h, h'⟩ := mem_filter.mp hx
  obtain ⟨_, _, hx, h1, h2⟩ := mem_filter.mp h
  obtain ⟨hm, _, hy, h3, h4⟩ := mem_filter.mp h'
  have hy0 := (mem_Icc.mp hm).1
  refine ⟨by omega, ?_⟩
  intro a ha
  simp only [mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | h
  · simpa only [Nat.cast_zero, sub_zero, Int.natAbs_natCast] using h3
  · simpa using h1
  · rwa [← Int.natAbs_neg, neg_sub, ← Int.natCast_sub (show x+b ≤ a by omega), Int.natAbs_natCast]
  · subst a
    rw [← Int.natAbs_neg, neg_sub, ← Int.natCast_sub (show x+b ≤ N+b by omega),
      Int.natAbs_natCast, Nat.add_sub_add_right]
    exact h2

theorem bound : ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
    ((J N).card : ℝ) * Real.log N ^ 2 ≤ C * N * Pf09.V N ∧
    (∀ b : ℕ, 0 < b → b < N →
      (((J N).filter fun x => x + b ∈ J N).card : ℝ) * Real.log N ^ 4 ≤
        C * N * Pf09.V N ^ 2 * Pf09.V (b * (N-b) * (N+b)) ^ 4) := by
  refine ⟨K5, K5pos, ?_⟩
  filter_upwards [eventually_good] with N hN
  constructor
  · have h := hN 1 1 _ _ (by decide) (by decide) (by decide) (roots_two N) (admitted_two N)
    simpa only [show V 1 = 1 by simp [V], one_pow, mul_one, pow_one] using h
  · intro b hb hlt
    have hD : 0 < b * (N-b) * (N+b) :=
      Nat.mul_pos (Nat.mul_pos hb (Nat.sub_pos_of_lt hlt)) (by omega)
    have h := hN _ 2 _ _ hD (by decide) (by decide) (roots_four hlt) (admitted_four N b)
    rw [shifted_card] at h
    exact h

end
end TsSieve


/-!
# A translated divisor average

We use the Euler factors and the two harmonic estimates of Pf09.SieveCore.
The small-prime factors are expanded by subsets. Each divisor costs one
additional point when the common residue class is not zero.
-/

namespace TsMean
open Finset Pf09

private theorem log50 {q : ℕ} (hq : q.Prime) :
    50 * Real.log (fac q) ≤
      (1/2) * (Real.log (q:ℝ) / q) + Real.exp 200 * (1 / (q:ℝ)^2) := by
  have h₂ : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
  have h₀ : (0:ℝ) < q := by linarith
  have hp : 0 < fac q := zero_lt_one.trans_le (fac_bd hq).1
  have hfac : fac q - 1 ≤ 2 / (q:ℝ) := by
    have h₁ : 0 < (q:ℝ) - 1 := by linarith
    rw [fac, show 1 - (q:ℝ)⁻¹ = ((q:ℝ) - 1) / q by field_simp]
    field_simp
    linarith
  have he := Real.log_le_sub_one_of_pos (by positivity : 0 < Real.exp 200 / (q:ℝ))
  rw [Real.log_div (Real.exp_pos _).ne' h₀.ne', Real.log_exp] at he
  have ht : 100 ≤ 1/2 * Real.log (q:ℝ) + Real.exp 200 / q := by
    linarith only [he,show (0:ℝ) < Real.exp 200 / q by positivity]
  calc
    _ ≤ 100 / (q:ℝ) := by
      linarith only [hfac,Real.log_le_sub_one_of_pos hp,
        show 100 / (q:ℝ) = 50 * (2/q) by ring]
    _ ≤ _ := (div_le_div_of_nonneg_right ht h₀.le).trans_eq (by ring)

theorem prodBound : ∃ C : ℝ, 0 < C ∧ ∀ H : ℕ, 0 < H →
    (∏ q ∈ H.primesLE, Pf09.fac q)^50 ≤ C * H := by
  refine ⟨Real.exp (Real.exp 200 * Z2), Real.exp_pos _, ?_⟩
  intro H hH
  have hh : (0:ℝ) < H := by exact_mod_cast hH
  have hp (q) (hq : q ∈ H.primesLE) : 0 < fac q :=
    zero_lt_one.trans_le (fac_bd (Nat.prime_of_mem_primesLE hq)).1
  apply (Real.log_le_log_iff (pow_pos (prod_pos hp) _) (by positivity)).mp
  rw [Real.log_pow, Real.log_prod (fun q hq => (hp q hq).ne'),
    Real.log_mul (Real.exp_pos _).ne' hh.ne',Real.log_exp,
    show ((50:ℕ):ℝ) = 50 by norm_num, mul_sum]
  refine (sum_le_sum (fun q hq => log50 (Nat.prime_of_mem_primesLE hq))).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,add_comm]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) ?_
  · exact (Real.summable_one_div_nat_pow.mpr Nat.one_lt_two).sum_le_tsum _
      (fun _ _ => by positivity)
  · linarith only [weighted_harmonic H hH]

private theorem count {H d : ℕ} {s : Finset ℕ} (hs : s ⊆ Ioc 0 H)
    (h : ∀ a ∈ s, ∀ b ∈ s, a ≤ b → d ∣ b-a) :
    (s.card:ℝ) ≤ (H:ℝ)/d + 1 := by
  rcases s.eq_empty_or_nonempty with he|hne
  · rw [he,card_empty,Nat.cast_zero]; positivity
  let a := s.min' hne
  have ha : a ∈ s := s.min'_mem hne
  have hl (b) (hb : b ∈ s) : a ≤ b := s.min'_le b hb
  let T := (Ioc 0 H).filter (fun i => d ∣ i)
  have hcard : s.card ≤ (insert 0 T).card := by
    apply card_le_card_of_injOn (fun b => b-a)
    · intro b hb
      change b-a ∈ insert 0 T
      by_cases hba : b-a = 0
      · exact mem_insert.mpr (Or.inl hba)
      · exact mem_insert.mpr (Or.inr (mem_filter.mpr
          ⟨mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hba,
            (Nat.sub_le b a).trans (mem_Ioc.mp (hs hb)).2⟩, h a ha b hb (hl b hb)⟩))
    · intro b hb c hc hbc
      change b-a = c-a at hbc
      have hb' := hl b hb
      have hc' := hl c hc
      omega
  have ht : T.card = H/d := Nat.Ioc_filter_dvd_card_eq_div _ _
  have hn : s.card ≤ H/d+1 := hcard.trans ((card_insert_le 0 T).trans_eq (by rw [ht]))
  calc
    _ ≤ ((H/d:ℕ):ℝ) + 1 := by exact_mod_cast hn
    _ ≤ _ := add_le_add_left Nat.cast_div_le _

theorem avg : ∃ C : ℝ, 0 < C ∧ ∀ (H p : ℕ) (f : ℕ → ℕ), 0 < H → Nat.Prime p →
    (∀ a ∈ Ioc 0 H, ∀ b ∈ Ioc 0 H, ∀ d : ℕ, d ∣ f a → d ∣ f b →
      d.Coprime p → a ≤ b → d ∣ b-a) →
    ∑ h ∈ Ioc 0 H, (∏ q ∈ (f h).primeFactors.filter (fun q => q ≤ H ∧ q ≠ p),
      Pf09.fac q)^50 ≤ C * H := by
  classical
  obtain ⟨C,hC,hprod⟩ := prodBound
  refine ⟨M50+C,add_pos M50_pos hC,?_⟩
  intro H p f hH hp hf
  let S := H.primesLE.powerset
  let D (t : Finset ℕ) := ∏ q ∈ t, q
  let F (t : Finset ℕ) := ∏ q ∈ t, extra50 q
  let good (t : Finset ℕ) (h : ℕ) := (D t).Coprime p ∧ D t ∣ f h
  have hn (t) (ht : t ∈ S) : 0 ≤ F t := prod_nonneg fun q hq =>
    extra50_ge (Nat.prime_of_mem_primesLE (mem_powerset.mp ht hq))
  have hexpand (s : Finset ℕ) : (∏ q ∈ s, fac q)^50 = ∑ t ∈ s.powerset, F t := by
    unfold F
    rw [← prod_one_add]
    simp [extra50, prod_pow]
  have hrow (h : ℕ) :
      (∏ q ∈ (f h).primeFactors.filter (fun q => q ≤ H ∧ q ≠ p), fac q)^50 ≤
        ∑ t ∈ S, if good t h then F t else 0 := by
    let s := (f h).primeFactors.filter (fun q => q ≤ H ∧ q ≠ p)
    have hs : s ⊆ H.primesLE := by
      intro q hq
      obtain ⟨hq₁,hq₂,_⟩ := mem_filter.mp hq
      exact Nat.mem_primesLE.mpr ⟨hq₂,Nat.prime_of_mem_primeFactors hq₁⟩
    have hg (t) (ht : t ∈ s.powerset) : good t h := by
      have hsub : t ⊆ s := mem_powerset.mp ht
      constructor
      · apply Nat.coprime_prod_left_iff.mpr
        intro q hq
        obtain ⟨hq₁,_,hne⟩ := mem_filter.mp (hsub hq)
        exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hq₁) hp).mpr hne
      · have hd : t ⊆ (f h).primeFactors := hsub.trans (filter_subset _ _)
        exact (prod_dvd_prod_of_subset _ _ _ hd).trans (Nat.prod_primeFactors_dvd _)
    rw [hexpand]
    have hsub : s.powerset ⊆ S := powerset_mono.mpr hs
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
      (fun t ht _ => ite_nonneg (hn t ht) le_rfl))
    exact le_of_eq (sum_congr rfl (fun t ht => (ite_eq_left (hg t ht)).symm))
  refine (sum_le_sum (fun h _ => hrow h)).trans ?_
  rw [sum_comm, add_mul, mul_comm M50]
  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left (prime_M50 H) (Nat.cast_nonneg H)) (hprod H hH))
  rw [prod_one_add, mul_sum, hexpand, ← sum_add_distrib]
  apply sum_le_sum
  intro t ht
  let s := (Ioc 0 H).filter (good t)
  have hcnt : (s.card:ℝ) ≤ (H:ℝ) / D t + 1 := by
    refine count (filter_subset _ _) ?_
    intro a ha b hb hab
    obtain ⟨ha₁,ha₂,ha₃⟩ := mem_filter.mp ha
    obtain ⟨hb₁,_,hb₃⟩ := mem_filter.mp hb
    exact hf a ha₁ b hb₁ (D t) ha₃ hb₃ ha₂ hab
  rw [← sum_filter, sum_const, nsmul_eq_mul, prod_div_distrib, ← Nat.cast_prod]
  exact (mul_le_mul_of_nonneg_right hcnt (hn t ht)).trans_eq (by unfold D F; ring)

end TsMean


namespace TsBig
open Finset Pf09

theorem tot (n : ℕ) (hn : 0 < n) : V n = (n : ℝ) / Nat.totient n := by
  have h := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors n)
  push_cast at h
  unfold V fac
  rw [h, prod_inv_distrib, ← div_div, div_self (by positivity), one_div]

private lemma log_fac {q H : ℕ} (hq : q.Prime) (hH : 0 < H) (hlt : H < q) :
    Real.log (fac q) ≤ 4 / (H : ℝ) * Real.log q := by
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hlt' : (H:ℝ) < q := by exact_mod_cast hlt
  have hfl : 0 < fac q := zero_lt_one.trans_le (fac_bd hq).1
  have hlog : 1/2 ≤ Real.log q :=
    le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log (by norm_num) hq')
  have hform : fac q - 1 = 1 / ((q : ℝ) - 1) := by
    have hq0 : 0 < (q:ℝ) := by linarith
    have hq1 : 0 < (q:ℝ) - 1 := by linarith
    unfold fac
    field_simp
    ring
  refine (Real.log_le_sub_one_of_pos hfl).trans ?_
  rw [hform]
  calc
    _ ≤ 2 / (H : ℝ) := by
      rw [div_le_div_iff₀ (by linarith : 0 < (q:ℝ) - 1) (by positivity)]
      linarith
    _ = 4 / (H : ℝ) * (1 / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)

private lemma large {n H : ℕ} (hn : 0 < n) (hH : 0 < H)
    (hl : Real.log n ≤ 2 * H) :
    (∏ q ∈ n.primeFactors.filter (fun q => ¬ q ≤ H), fac q) ≤ Real.exp 8 := by
  let S := n.primeFactors.filter (fun q => ¬ q ≤ H)
  have hp (q) (hq : q ∈ S) : Nat.Prime q := Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1
  have he : ∑ q ∈ S, Real.log q ≤ Real.log n := by
    rw [← Real.log_prod (fun q h => by exact_mod_cast (hp q h).ne_zero), ← Nat.cast_prod]
    apply Real.log_le_log
    · exact_mod_cast prod_pos (fun q h => (hp q h).pos)
    · exact_mod_cast Nat.le_of_dvd hn ((prod_dvd_prod_of_subset _ _ _
        (show S ⊆ n.primeFactors from filter_subset _ _)).trans (Nat.prod_primeFactors_dvd _))
  have hfac (q) (hq : q ∈ S) : 0 < fac q := zero_lt_one.trans_le (fac_bd (hp q hq)).1
  apply (Real.log_le_iff_le_exp (prod_pos hfac)).mp
  rw [Real.log_prod (fun q h => (hfac q h).ne')]
  refine (sum_le_sum (s := S) (fun q h => log_fac (hp q h) hH
    (lt_of_not_ge (mem_filter.mp h).2))).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (he.trans hl) (by positivity : 0 ≤ 4 / (H:ℝ))).trans ?_
  exact le_of_eq (by field_simp; ring)

theorem tail : ∃ C : ℝ, 0 < C ∧ ∀ (n H p : ℕ), 0 < n → 0 < H →
    Real.log n ≤ 2 * H →
    V n ≤ C * ∏ q ∈ n.primeFactors.filter (fun q => q ≤ H ∧ q ≠ p), fac q := by
  refine ⟨Real.exp 8 * 2, by positivity, ?_⟩
  intro n H p hn hH hl
  let S := n.primeFactors.filter (fun q => q ≤ H)
  have hsmall : (∏ q ∈ S.filter (fun q => q = p), fac q) ≤ 2 := by
    by_cases h : p ∈ S
    · have he : S.filter (fun q => q = p) = {p} := by ext x; simp; grind
      rw [he, prod_singleton]
      exact (fac_bd (Nat.prime_of_mem_primeFactors (mem_filter.mp h).1)).2
    · have he : S.filter (fun q => q = p) = ∅ := by ext x; simp; grind
      rw [he, prod_empty]
      norm_num
  have hpos (q) (hq : q ∈ n.primeFactors) : 0 ≤ fac q :=
    zero_le_one.trans (fac_bd (Nat.prime_of_mem_primeFactors hq)).1
  rw [V, ← prod_filter_not_mul_prod_filter n.primeFactors (fun q => q ≤ H),
    ← prod_filter_mul_prod_filter_not S (fun q => q = p), ← mul_assoc]
  apply mul_le_mul
  · exact mul_le_mul (large hn hH hl) hsmall
      (prod_nonneg fun q h => hpos _ (mem_filter.mp (mem_filter.mp h).1).1)
      (Real.exp_pos _).le
  · unfold S
    rw [filter_filter]
  · exact prod_nonneg fun q h => hpos _ (mem_filter.mp (mem_filter.mp h).1).1
  · positivity

end TsBig


namespace TsPairs

open Finset


theorem bound (J : Finset ℕ) (N p K : ℕ) (hJ : J ⊆ Finset.Icc 1 (N-1))
    (hp : 0 < p) (hk : 1 ≤ K) :
    K * (J.filter (fun x => K < (J.filter fun y => y % p = x % p).card)).card ≤
    2 * ∑ h ∈ Finset.Ioc 0 ((N-1)/p), (J.filter fun x => x + h*p ∈ J).card := by
  let R := fun x y : ℕ => x < y ∧ y % p = x % p
  let up := fun x => J.filter (fun y => R x y)
  let dn := fun x => J.filter (fun y => R y x)
  have large (x : ℕ) :
      K * (if K < (J.filter fun y => y % p = x % p).card then 1 else 0) ≤
      (up x).card + (dn x).card := by
    split
    · rename_i h
      have _ := lt_of_le_of_lt hk h
      have hs : (J.filter fun y => y % p = x % p) ⊆ insert x (up x ∪ dn x) := by
        intro y hy
        obtain ⟨hy,he⟩ := mem_filter.mp hy
        rcases lt_trichotomy x y with hlt | rfl | hgt
        · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨hy,hlt,he⟩))
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨hy,hgt,he.symm⟩))
      have hi := (card_le_card hs).trans (card_insert_le _ _)
      have hu := card_union_le (up x) (dn x)
      omega
    · simp
  -- Reversing the two endpoints identifies the two halves of the count.
  have rev : (∑ x ∈ J, (dn x).card) = ∑ x ∈ J, (up x).card := by
    simp only [dn,up,card_filter]
    rw [sum_comm]
  let H := Finset.Ioc 0 ((N-1)/p)
  -- A larger congruent endpoint determines a unique positive displacement.
  have inj (x : ℕ) :
      (up x).card ≤ (H.filter fun h => x + h*p ∈ J).card := by
    have decomp (y : ℕ) (hy : y ∈ up x) : x + (y/p-x/p)*p = y := by
      obtain ⟨_,hlt,he⟩ := mem_filter.mp hy
      rw [Nat.sub_mul, Nat.mul_comm (y/p) p, Nat.mul_comm (x/p) p]
      have e := Nat.mod_add_div x p
      have e' := Nat.mod_add_div y p
      omega
    apply card_le_card_of_injOn (fun y => y/p-x/p)
    · intro y hy
      change y/p-x/p ∈ H.filter (fun h => x + h*p ∈ J)
      have e := decomp y hy
      obtain ⟨hy',hlt,_⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,?_⟩
      · by_contra hz
        have he : y/p-x/p = 0 := by omega
        rw [he,zero_mul,add_zero] at e
        exact hlt.ne e
      · exact (Nat.le_div_iff_mul_le hp).mpr (by have h := (mem_Icc.mp (hJ hy')).2; omega)
      · simpa only [e] using hy'
    · intro y hy z hz e
      have he := decomp y hy
      rw [show y/p-x/p = z/p-x/p from e] at he
      exact he.symm.trans (decomp z hz)
  have hglobal : (∑ x ∈ J, (up x).card) ≤
      ∑ h ∈ H, (J.filter fun x => x + h*p ∈ J).card := by
    apply le_trans (sum_le_sum fun x _ => inj x)
    simp only [card_filter]
    rw [sum_comm]
  rw [card_filter, mul_sum]
  apply le_trans (sum_le_sum fun x _ => large x)
  rw [sum_add_distrib, rev, two_mul]
  exact Nat.add_le_add hglobal hglobal

end TsPairs


namespace TsCombine

theorem combine {D B N p L R H U K X : ℝ}
    (hD : 0 < D) (hB : 0 < B) (hN : 0 < N) (hp : 0 < p) (hL : 0 < L)
    (hR : 1 ≤ R) (hH : 0 ≤ H) (hH' : H*p ≤ N) (hU : 0 ≤ U) (hU' : U ≤ 2*L)
    (hK : 1 ≤ K) (hX : 0 ≤ X) (hXp : X ≤ p) (hV : R ≤ B * U)
    (hc : K*X*L^4 ≤ D*N*R^2*max H U) :
    X ≤ (Real.sqrt D + 4*B*D) * (N/L^2) * R / Real.sqrt K := by
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hK0), ← mul_div_assoc, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  rcases le_total U H with h | h
  · rw [max_eq_left h] at hc
    have hHX : H * X ≤ N := by
      rw [mul_comm] at hH' ⊢
      exact (mul_le_mul hXp le_rfl hH hp.le).trans hH'
    refine le_trans ?_ (show Real.sqrt D * N * R ≤ _ by gcongr; linarith [mul_pos hB hD])
    apply le_of_sq_le_sq _ (by positivity)
    calc
      _ = K * X * L^4 * X := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hK0.le]
        ring
      _ ≤ D * N * R^2 * H * X := mul_le_mul_of_nonneg_right hc hX
      _ = D * N * R^2 * (H*X) := by ring
      _ ≤ D * N * R^2 * N := mul_le_mul_of_nonneg_left
        hHX (by positivity)
      _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt hD.le]; ring
  · rw [max_eq_right h] at hc
    have hs : Real.sqrt K ≤ K := by
      apply le_of_sq_le_sq _ hK0.le
      rw [Real.sq_sqrt hK0.le]
      nlinarith
    have hv : R * U ≤ 4 * B * L^2 := by
      calc
        _ ≤ B * U * U := mul_le_mul_of_nonneg_right hV hU
        _ ≤ B * (2*L) * (2*L) := by gcongr
        _ = _ := by ring
    apply le_of_mul_le_mul_right _ (show 0 < L^2 by positivity)
    calc
      _ = Real.sqrt K * X * L^4 := by ring
      _ ≤ K * X * L^4 := by gcongr
      _ ≤ D * N * R^2 * U := hc
      _ = D * N * R * (R * U) := by ring
      _ ≤ D * N * R * (4 * B * L^2) := mul_le_mul_of_nonneg_left hv (by positivity)
      _ = 4 * B * D * N * R * L^2 := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (Real.sqrt_nonneg _)

end TsCombine

namespace TsOffset

noncomputable section
open Pf09 Finset Filter
open scoped Classical

def W (H p n : ℕ) : ℝ :=
  ∏ q ∈ n.primeFactors.filter (fun q => q ≤ H ∧ q ≠ p), fac q

lemma Wge (H p n : ℕ) : 1 ≤ W H p n :=
  prod_large fun _ h => Nat.prime_of_mem_primeFactors (mem_filter.mp h).1

def line (a : ℤ) (p h : ℕ) := (a + (h : ℤ) * p).natAbs

lemma congruence (a : ℤ) (H p : ℕ) :
    ∀ i ∈ Ioc 0 H, ∀ j ∈ Ioc 0 H, ∀ d : ℕ, d ∣ line a p i → d ∣ line a p j →
      d.Coprime p → i ≤ j → d ∣ j-i := by
  intro i _ j _ d hi hj hdp hij
  apply hdp.dvd_of_dvd_mul_right
  unfold line at hi hj
  rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs] at hi hj
  rw [← Int.natCast_dvd_natCast, Int.natCast_mul, Int.natCast_sub hij,
    show ((j:ℤ) - i)*p = (a + j*p) - (a + i*p) by ring]
  exact dvd_sub hj hi

def tailOK (A : ℝ) : Prop :=
  ∀ (n H p : ℕ), 0 < n → 0 < H → Real.log n ≤ 2 * H → V n ≤ A * W H p n

def meanOK (B : ℝ) : Prop :=
  ∀ (H p : ℕ) (f : ℕ → ℕ), 0 < H → Nat.Prime p →
    (∀ a ∈ Ioc 0 H, ∀ b ∈ Ioc 0 H, ∀ d : ℕ, d ∣ f a → d ∣ f b →
      d.Coprime p → a ≤ b → d ∣ b-a) →
    ∑ h ∈ Ioc 0 H, (W H p (f h))^50 ≤ B * H

def prodOK (B : ℝ) : Prop :=
  ∀ H : ℕ, 0 < H → (∏ q ∈ H.primesLE, fac q)^50 ≤ B * H

lemma three (x y z : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    (x * y * z)^4 ≤ x^50 + y^50 + z^50 := by
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hz0 : 0 ≤ z := by linarith
  let w := max (max x y) z
  have h1 : x ≤ w := le_trans (le_max_left _ _) (le_max_left _ _)
  have h2 : y ≤ w := le_trans (le_max_right _ _) (le_max_left _ _)
  have h3 : z ≤ w := le_max_right _ _
  have h4 : 1 ≤ w := hx.trans h1
  have h0 : 0 ≤ w := by linarith
  calc
    _ ≤ (w * w * w)^4 := by gcongr
    _ = w^12 := by ring
    _ ≤ w^50 := pow_le_pow_right₀ h4 (by decide)
    _ ≤ _ := by
      have hn1 : 0 ≤ x^50 := by positivity
      have hn2 : 0 ≤ y^50 := by positivity
      have hn3 : 0 ≤ z^50 := by positivity
      rcases max_choice (max x y) z with h|h
      · rw [show w = max x y from h]
        rcases max_choice x y with e|e <;> rw [e] <;> linarith only [hn1, hn2, hn3]
      · rw [show w = z from h]
        linarith only [hn1, hn2, hn3]


lemma bigV {A B : ℝ} (ha : 0 < A) (ht : tailOK A) (hb : prodOK B)
    {N U : ℕ} (hn : 0 < N) (hu : 0 < U) (hl : Real.log N ≤ U) :
    V N ≤ A * B * U := by
  have h := ht N U 0 hn hu (by linarith [Real.log_natCast_nonneg N])
  have hsub : N.primeFactors.filter (fun q => q ≤ U ∧ q ≠ 0) ⊆ U.primesLE := by
    intro i hi
    obtain ⟨h1,h2,_⟩ := mem_filter.mp hi
    exact Nat.mem_primesLE.mpr ⟨h2,Nat.prime_of_mem_primeFactors h1⟩
  have hw : W U 0 N ≤ ∏ q ∈ U.primesLE, fac q := by
    unfold W
    exact prod_le_prod_of_subset_of_one_le₀ hsub
      (fun p hp => zero_le_one.trans (fac_bd (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)).1)
      (fun p hp _ => (fac_bd (Nat.mem_primesLE.mp hp).2).1)
  rw [mul_assoc]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ ha.le)
  exact (le_self_pow₀ (Wge _ _ _) (by decide : 50 ≠ 0)).trans
    ((pow_le_pow_left₀ (zero_le_one.trans (Wge _ _ _)) hw 50).trans (hb U hu))


lemma row {A : ℝ} (ha : 0 < A) (ht : tailOK A)
    {N H p h : ℕ} (hn : 2 ≤ N) (hH : 0 < H) (hl : Real.log N ≤ H)
    (hb : 0 < h*p) (hb' : h*p < N) :
    (V (h*p * (N-h*p) * (N+h*p)))^4 ≤
    A^12 * (W H p (line 0 p h)^50 + W H p (line (-N) p h)^50 +
      W H p (line N p h)^50) := by
  have lim (n : ℕ) (h0 : 0 < n) (h1 : n ≤ 2*N) : V n ≤ A * W H p n := by
    apply ht n H p h0 hH
    have h2 : n ≤ N^2 := le_trans h1 (by nlinarith)
    have hl' := Real.log_le_log (by exact_mod_cast h0 : (0:ℝ) < n)
      (by exact_mod_cast h2 : (n:ℝ) ≤ (N:ℝ)^2)
    rw [Real.log_pow] at hl'
    push_cast at hl'
    linarith
  have e0 : line 0 p h = h*p := by rw [line, zero_add, ← Int.natCast_mul, Int.natAbs_natCast]
  have e1 : line (-(N:ℤ)) p h = N-h*p := by
    rw [line, ← Int.natAbs_neg, show -(-(N:ℤ)+h*p) = (N:ℤ)-↑(h*p) by push_cast; ring,
      ← Int.natCast_sub hb'.le, Int.natAbs_natCast]
  have e2 : line N p h = N+h*p := by rw [line, ← Int.natCast_mul, ← Int.natCast_add, Int.natAbs_natCast]
  rw [e0, e1, e2]
  have h1 : 0 < N-h*p := Nat.sub_pos_of_lt hb'
  have h2 : 0 < N+h*p := by omega
  have bound : V (h*p * (N-h*p) * (N+h*p)) ≤
      A^3 * (W H p (h*p) * W H p (N-h*p) * W H p (N+h*p)) := by
    refine (V_mul (Nat.mul_pos hb h1) h2).trans ?_
    rw [show A^3 * (W H p (h*p) * W H p (N-h*p) * W H p (N+h*p)) =
       A * W H p (h*p) * (A * W H p (N-h*p)) * (A * W H p (N+h*p)) by ring]
    have h3 := lim _ hb (by omega)
    have h4 := lim _ h1 (by omega)
    have h5 := lim _ h2 (by omega)
    exact mul_le_mul ((V_mul hb h1).trans
      (mul_le_mul h3 h4 (Vpos _).le ((Vpos _).le.trans h3))) h5 (Vpos _).le
        (mul_nonneg ((Vpos _).le.trans h3) ((Vpos _).le.trans h4))
  refine (pow_le_pow_left₀ (Vpos _).le bound 4).trans ?_
  rw [mul_pow, ← pow_mul]
  exact mul_le_mul_of_nonneg_left (three _ _ _ (Wge _ _ _) (Wge _ _ _) (Wge _ _ _)) (by positivity)

lemma shifted {A B : ℝ} (ha : 0 < A) (ht : tailOK A) (hm : meanOK B)
    {N H p : ℕ} (hn : 2 ≤ N) (hH : 0 < H) (hl : Real.log N ≤ H)
    (hH' : (N-1)/p ≤ H) (hp : Nat.Prime p) :
    ∑ h ∈ Ioc 0 ((N-1)/p), (V (h*p * (N-h*p) * (N+h*p)))^4 ≤
      A^12 * (B * H + B * H + B * H) := by
  let F := fun (a : ℤ) (h : ℕ) => W H p (line a p h)^50
  have avg (a : ℤ) : ∑ h ∈ Ioc 0 H, F a h ≤ B * H :=
    hm H p (line a p) hH hp (congruence a H p)
  calc
    _ ≤ ∑ h ∈ Ioc 0 ((N-1)/p), A^12 * (F 0 h + F (-N) h + F N h) := by
      apply sum_le_sum
      intro h hh
      obtain ⟨hz, hx⟩ := mem_Ioc.mp hh
      have h' := (Nat.le_div_iff_mul_le hp.pos).mp hx
      exact row ha ht hn hH hl (Nat.mul_pos hz hp.pos) (by omega)
    _ ≤ ∑ h ∈ Ioc 0 H, A^12 * (F 0 h + F (-N) h + F N h) := by
      apply sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right hH')
      intro i _ _
      unfold F
      positivity
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib, sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (avg _) (avg _)) (avg _))
        (by positivity)


theorem large : ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
    ∀ p : ℕ, Nat.Prime p → (TsSieve.J N).card ≤ p → p < 2*(TsSieve.J N).card →
    ∀ K : ℕ, 1 ≤ K →
    (((TsSieve.J N).filter fun x => K < ((TsSieve.J N).filter fun y => y % p = x % p).card).card : ℝ) ≤
    C * ((N:ℝ)/(Real.log N)^2) * V N / Real.sqrt K := by
  obtain ⟨A,hA,ht⟩ := TsBig.tail
  obtain ⟨B,hB,hb⟩ := TsMean.prodBound
  obtain ⟨M,hM,hm⟩ := TsMean.avg
  obtain ⟨C,hC,hc⟩ := TsSieve.bound
  let D := 6 * C * A^12 * M
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨Real.sqrt D + 4*(A*B)*D, by positivity, ?_⟩
  filter_upwards [hc, eventually_ge_atTop 2, Pf09.log_grows.eventually (eventually_ge_atTop 1)]
    with N hs hn hl
  change 1 ≤ Real.log N at hl
  intro p hp hj _ K hk
  let L := Real.log N
  let U := ⌈L⌉₊
  let J := TsSieve.J N
  let X := J.filter fun x => K < (J.filter fun y => y % p = x % p).card
  let H := (N-1)/p
  let Q := max H U
  let I := Ioc 0 H
  let T := fun h => (J.filter fun x => x + h*p ∈ J).card
  let v := fun h => (V (h*p * (N-h*p) * (N+h*p)))^4
  have hL : 0 < L := zero_lt_one.trans_le hl
  have hn0 : 0 < N := by omega
  have hu : 0 < U := Nat.ceil_pos.mpr hL
  have hlU : Real.log N ≤ U := Nat.le_ceil _
  have hu' : (U : ℝ) ≤ 2 * L :=
    (Nat.ceil_lt_add_one hL.le).le.trans (by change L + 1 ≤ 2 * L; change 1 ≤ L at hl; linarith)
  have hQ : 0 < Q := hu.trans_le (le_max_right _ _)
  have hVs := bigV hA (show tailOK A from ht) (show prodOK B from hb) hn0 hu hlU
  have hHQ : H ≤ Q := le_max_left _ _
  have hLQ : Real.log N ≤ Q := hlU.trans (Nat.cast_le.mpr (le_max_right _ _))
  have hs' : ∑ h ∈ I, v h ≤ A^12 * (M * Q + M * Q + M * Q) :=
    shifted hA (show tailOK A from ht) (show meanOK M from hm) hn hQ hLQ hHQ hp
  have hx : X.card ≤ p := (card_filter_le _ _).trans hj
  have hHp : H * p ≤ N := (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
  have hd : (K:ℝ) * X.card ≤ 2 * ∑ h ∈ I, (T h : ℝ) := by
    have h : K * X.card ≤ 2 * ∑ h ∈ I, T h :=
      TsPairs.bound J N p K (filter_subset _ _) hp.pos hk
    exact_mod_cast h
  refine TsCombine.combine (p := (p:ℝ)) hD (mul_pos hA hB) (by exact_mod_cast hn0)
    (by exact_mod_cast hp.pos) hL (Vge N) (Nat.cast_nonneg H) (by exact_mod_cast hHp)
    (Nat.cast_nonneg U) hu' (by exact_mod_cast hk) (Nat.cast_nonneg X.card)
    (by exact_mod_cast hx) hVs ?_
  have he : max (H:ℝ) (U:ℝ) = (Q:ℝ) := by simp [Q]
  rw [he]
  calc
    _ ≤ 2 * ∑ h ∈ I, (T h:ℝ) * L^4 := by
      rw [← sum_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hd (by positivity)
    _ ≤ 2 * ∑ h ∈ I, C * N * V N ^ 2 * v h := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by norm_num)
      intro h hh
      obtain ⟨hh1, hh2⟩ := mem_Ioc.mp hh
      have hh' := (Nat.le_div_iff_mul_le hp.pos).mp hh2
      exact hs.2 (h*p) (Nat.mul_pos hh1 hp.pos) (by omega)
    _ ≤ 2 * (C * N * V N ^ 2 * (A^12 * (M * Q + M * Q + M * Q))) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs' (by positivity)) (by norm_num)
    _ = _ := by dsimp [D]; ring

end
end TsOffset

namespace TsFinish

open Finset Filter
open scoped Classical

private noncomputable def density (N : ℕ) : ℝ :=
  ((N:ℝ)/(Real.log N)^2) * ((N:ℝ)/Nat.totient N)

private def heavy (A : Finset ℕ) (p K : ℕ) : Finset ℕ :=
  A.filter (fun x => K < (A.filter fun y => y % p = x % p).card)

private theorem finite_bound (A : Finset ℕ) (p K : ℕ) (hk : 1 ≤ K)
    (C D : ℝ) (hc : 0 < C) (hd : 0 < D)
    (h : (A.card:ℝ) * Real.sqrt A.card / D ≤ C) :
    ((heavy A p K).card:ℝ) ≤ C * D / Real.sqrt K := by
  have hkp : 0 < (K:ℝ) := by exact_mod_cast hk
  apply (le_div_iff₀ (Real.sqrt_pos.2 hkp)).2
  by_cases hs : K ≤ A.card
  · apply le_trans _ ((div_le_iff₀ hd).mp h)
    have hu : (heavy A p K).card ≤ A.card := card_le_card (filter_subset _ _)
    exact mul_le_mul (by exact_mod_cast hu) (Real.sqrt_le_sqrt (by exact_mod_cast hs))
      (Real.sqrt_nonneg _) (by positivity)
  · have hempty : heavy A p K = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      have hlt := (mem_filter.mp hx).2
      exact hs (hlt.le.trans (card_le_card (filter_subset _ _)))
    rw [hempty,card_empty,Nat.cast_zero,zero_mul]
    exact (mul_pos hc hd).le

theorem finish (large : ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
    ∀ p : ℕ, Nat.Prime p → (TsSieve.J N).card ≤ p → p < 2*(TsSieve.J N).card →
    ∀ K : ℕ, 1 ≤ K →
    (((TsSieve.J N).filter fun x => K < ((TsSieve.J N).filter fun y => y % p = x % p).card).card : ℝ) ≤
      C * ((N:ℝ)/(Real.log N)^2) * Pf09.V N / Real.sqrt K) :
    (open scoped Classical in
let rough := fun n x : ℕ => ∀ p ∈ Finset.Icc 2 n, Nat.Prime p → p^3 ≤ n → ¬ p ∣ x
∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 8 ≤ N → Even N →
 let T := (N:ℝ)/(Real.log N)^2
 let R := (N:ℝ)/Nat.totient N
 let J := (Finset.Icc 1 (N-1)).filter fun x =>
   N ≤ 3*x ∧ 3*x ≤ 2*N ∧ rough N x ∧ rough N (N-x)
 let S := (Finset.Ico J.card (2*J.card)).filter Nat.Prime
 let m := fun p x : ℕ => (J.filter fun y => y % p = x % p).card
 ∀ K : ℕ, 1 ≤ K →
  (∑ p ∈ S, ((J.filter fun x => K < m p x).card:ℝ)) ≤
    S.card * (C*T*R/Real.sqrt K)) := by
  obtain ⟨C,hC,hlarge⟩ := large
  obtain ⟨B,hB⟩ := eventually_atTop.1 hlarge
  -- On the finite initial segment only thresholds up to the set size matter.
  let loss : ℕ → ℝ := fun n =>
    ((TsSieve.J n).card:ℝ) * Real.sqrt (TsSieve.J n).card / density n
  obtain ⟨b,_,hb⟩ := exists_max_image (range (B+1)) loss
    (show (range (B+1)).Nonempty from ⟨0,mem_range.mpr (by omega)⟩)
  let C' := max C (loss b)
  have hle : C ≤ C' := le_max_left _ _
  have hc' : 0 < C' := hC.trans_le hle
  refine ⟨C',hc',?_⟩
  intro N hN _ T R A S m K hk
  have hA : A = TsSieve.J N := by
    ext z
    unfold A TsSieve.J
    rw [mem_filter,mem_filter]
    rfl
  change (∑ p ∈ S, ((heavy A p K).card:ℝ)) ≤
    (S.card:ℝ) * (C' * T * R / Real.sqrt K)
  have hn : 0 < N := by omega
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have ht := Nat.totient_pos.2 hn
  have hd : 0 < density N := by unfold density; positivity
  rw [mul_assoc C']
  change _ ≤ (S.card:ℝ) * (C' * density N / Real.sqrt K)
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro p hp
  by_cases h : B ≤ N
  · obtain ⟨hp',hpr⟩ := mem_filter.mp hp
    obtain ⟨hp1,hp2⟩ := mem_Ico.mp hp'
    rw [hA] at hp1 hp2 ⊢
    have he := hB N h p hpr hp1 hp2 K hk
    rw [TsBig.tot N hn, mul_assoc C] at he
    exact he.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle hd.le)
      (Real.sqrt_nonneg _))
  · rw [hA]
    exact finite_bound (TsSieve.J N) p K hk C' (density N) hc' hd
      ((hb N (mem_range.mpr (by omega))).trans (le_max_right _ _))

end TsFinish


/- Uses the verified sieve package Conjectures.TriangleLogSaving.Pf09.SieveCore. The estimate for large N holds for every prime in the stated band. -/
theorem Conjectures.TriangleLogSaving.Ts02 : (open scoped Classical in
let rough := fun n x : ℕ => ∀ p ∈ Finset.Icc 2 n, Nat.Prime p → p^3 ≤ n → ¬ p ∣ x
∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 8 ≤ N → Even N →
 let T := (N:ℝ)/(Real.log N)^2
 let R := (N:ℝ)/Nat.totient N
 let J := (Finset.Icc 1 (N-1)).filter fun x =>
   N ≤ 3*x ∧ 3*x ≤ 2*N ∧ rough N x ∧ rough N (N-x)
 let S := (Finset.Ico J.card (2*J.card)).filter Nat.Prime
 let m := fun p x : ℕ => (J.filter fun y => y % p = x % p).card
 ∀ K : ℕ, 1 ≤ K →
  (∑ p ∈ S, ((J.filter fun x => K < m p x).card:ℝ)) ≤
    S.card * (C*T*R/Real.sqrt K)) := by
  exact TsFinish.finish TsOffset.large
