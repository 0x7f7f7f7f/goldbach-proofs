import Conjectures.Goldbach.LiLiuRampFloor.Sieve.MassGrid
import Conjectures.Goldbach.LiLiuRampFloor.Sieve.MassCheck

section

/-! An elementary mean bound for d / φ(d) over the odd integers. -/

open Finset

namespace CentralRamp.Explicit.MassTail

noncomputable section

def ratio (d : ℕ) : ℝ := if d % 2 = 1 then d / (d.totient : ℝ) else 0

def moment (N : ℕ) := ∑ d ∈ Icc 1 N, ratio d

theorem ratio_nonneg (d : ℕ) : 0 ≤ ratio d := by
  unfold ratio
  split <;> positivity

private theorem union_bound (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    1 - ∑ p ∈ s, (p : ℝ)⁻¹ ≤ ∏ p ∈ s, (1 - (p : ℝ)⁻¹) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s h ih =>
    have hp : 1 < (p : ℝ) := by exact_mod_cast (hs p (mem_insert_self _ _)).one_lt
    have hq : 0 ≤ 1 - (p : ℝ)⁻¹ := sub_nonneg.mpr (inv_lt_one_of_one_lt₀ hp).le
    have hsum : 0 ≤ ∑ q ∈ s, (q : ℝ)⁻¹ := sum_nonneg fun _ _ => by positivity
    rw [sum_insert h, prod_insert h]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih fun q hq' => hs q (mem_insert_of_mem hq')) hq)
    linarith only [mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) p)) hsum]

private theorem ratio_prime_bound {d : ℕ} (hd : 1 ≤ d) (ho : d % 2 = 1) :
    ratio d ≤ 1 + ∑ p ∈ d.primeFactors, ratio d / p := by
  have hp := union_bound d.primeFactors (fun _ h => Nat.prime_of_mem_primeFactors h)
  have he : (d.totient : ℝ) = (d : ℝ) * ∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have hh := congrArg (fun r : ℚ => (r : ℝ)) (Nat.totient_eq_mul_prod_factors d)
    push_cast at hh
    exact hh
  have hφ : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hid : ratio d * (∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹)) = 1 := by
    rw [ratio, ite_eq_left ho, div_mul_eq_mul_div, ← he, div_self hφ.ne']
  have h := mul_le_mul_of_nonneg_left hp (ratio_nonneg d)
  rw [hid, mul_sub, mul_one, mul_sum] at h
  simp only [div_eq_mul_inv]
  linarith only [h]

private theorem ratio_multiple {p d : ℕ} (hp : p.Prime) (hd : 1 ≤ d) :
    ratio (p*d) / p ≤ ratio d / ((p : ℝ) - 1) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans hp1
  have hφ : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hpp : 0 < (p : ℝ) - 1 := sub_pos.mpr hp1
  by_cases h : (p*d) % 2 = 1
  · have ho : d % 2 = 1 := by
      by_contra hn
      have he := dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (show d % 2 = 0 by omega)) p
      exact (show (p*d) % 2 ≠ 0 by omega) (Nat.dvd_iff_mod_eq_zero.mp he)
    have hle : ((p : ℝ) - 1) * d.totient ≤ (↑(p*d).totient : ℝ) := by
      have h' := Nat.totient_super_multiplicative p d
      rw [Nat.totient_prime hp] at h'
      have hh : (((p-1)*d.totient : ℕ) : ℝ) ≤ ((p*d).totient : ℝ) := Nat.cast_le.mpr h'
      rw [Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one] at hh
      exact hh
    rw [ratio, ite_eq_left h, ratio, ite_eq_left ho, Nat.cast_mul, div_right_comm, mul_div_cancel_left₀ _ hp0.ne',
      div_div, mul_comm (d.totient : ℝ)]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hpp hφ) hle
  · rw [ratio, ite_eq_right h, zero_div]
    exact div_nonneg (ratio_nonneg _) hpp.le

private theorem odd_count (N : ℕ) :
    (∑ d ∈ Icc 1 N, if d % 2 = 1 then (1 : ℝ) else 0) ≤ ((N : ℝ) + 1) / 2 := by
  let S := (Icc 1 N).filter (fun d => d % 2 = 1)
  have hcard : S.card ≤ (N+1)/2 := by
    rw [← card_range ((N+1)/2)]
    refine card_le_card_of_injOn (fun d => d/2) ?_ ?_
    · intro d hd
      obtain ⟨hi, ho⟩ := mem_filter.mp hd
      have := mem_Icc.mp hi
      change d/2 ∈ range ((N+1)/2)
      rw [mem_range]
      omega
    · intro d hd e he h
      have hd' := (mem_filter.mp hd).2
      have he' := (mem_filter.mp he).2
      change d/2 = e/2 at h
      omega
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  change (S.card : ℝ) ≤ _
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  exact_mod_cast (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp hcard

def primes (N : ℕ) := (Icc 3 N).filter Nat.Prime

private theorem ratio_bound {N d : ℕ} (hd : d ∈ Icc 1 N) :
    ratio d ≤ (if d % 2 = 1 then (1 : ℝ) else 0) +
      ∑ p ∈ primes N, if p ∣ d then ratio d / p else 0 := by
  obtain ⟨hd1, hdN⟩ := mem_Icc.mp hd
  rw [← sum_filter]
  by_cases ho : d % 2 = 1
  · rw [ite_eq_left ho]
    refine (ratio_prime_bound hd1 ho).trans (add_le_add le_rfl ?_)
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => div_nonneg (ratio_nonneg d) (Nat.cast_nonneg p))
    intro p hp
    obtain ⟨hprime, hpd, _⟩ := Nat.mem_primeFactors.mp hp
    have hne : p ≠ 2 := by
      rintro rfl
      have := Nat.dvd_iff_mod_eq_zero.mp hpd
      omega
    have := hprime.two_le
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,
      (Nat.le_of_dvd hd1 hpd).trans hdN⟩, hprime⟩, hpd⟩
  · simp [ratio, ho]

theorem moment_recur (N : ℕ) :
    moment N ≤ ((N : ℝ) + 1) / 2 +
      ∑ p ∈ primes N, moment (N/p) / ((p : ℝ) - 1) := by
  have h := sum_le_sum (s := Icc 1 N) fun _ hd => ratio_bound hd
  rw [sum_add_distrib, sum_comm (s := Icc 1 N) (t := primes N)] at h
  refine h.trans (add_le_add (odd_count N) (sum_le_sum ?_))
  intro p hp
  have hpr := (mem_filter.mp hp).2
  have hm := sum_multiples hpr.pos N (fun n => ratio n / p)
  rw [Nat.floor_div_natCast, Nat.floor_natCast] at hm
  rw [← sum_filter, hm, moment, sum_div]
  exact sum_le_sum fun d hd => ratio_multiple hpr (mem_Icc.mp hd).1

private theorem reciprocal_sum {N : ℕ} (hN : 3 ≤ N) :
    (∑ p ∈ primes N, (1 : ℝ) / ((p : ℝ) * (p-1))) ≤ 23/75 := by
  have h3 : 3 ∈ primes N := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hN⟩, Nat.prime_three⟩
  have h : (∑ p ∈ (primes N).erase 3, (1 : ℝ) / ((p : ℝ) * (p-1))) ≤
      ∑ p ∈ (primes N).erase 3, (1 : ℝ) / ((p : ℝ)-1)^2 := by
    refine sum_le_sum fun p hp => ?_
    have hpr := (mem_filter.mp (mem_erase.mp hp).2).2
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hpr.one_lt
    have h0 := sub_pos.mpr hp1
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
  have hm : (∑ p ∈ primes N, (1 : ℝ) / ((p : ℝ)-1)^2) ≤ 39/100 := prime_mass N
  rw [← sum_erase_add _ _ h3] at hm ⊢
  norm_num at h hm ⊢
  linarith only [h, hm]

private theorem moment_step {N : ℕ} (hN : 3 ≤ N)
    (ih : ∀ d < N, moment d ≤ d) :
    moment N ≤ ((N : ℝ) + 1) / 2 + (N : ℝ) * (23/75) := by
  refine (moment_recur N).trans (add_le_add le_rfl ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (reciprocal_sum hN) (Nat.cast_nonneg N))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  have hpr := (mem_filter.mp hp).2
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hpr.one_lt
  have hdiv : (↑(N / p) : ℝ) ≤ (N : ℝ) / p := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < p)]
    exact_mod_cast Nat.div_mul_le_self N p
  refine (div_le_div_of_nonneg_right ((ih _ (Nat.div_lt_self (by omega) hpr.one_lt)).trans hdiv)
    (sub_nonneg.mpr hp1.le)).trans_eq ?_
  rw [div_div, mul_one_div]

theorem moment_le (N : ℕ) : moment N ≤ N := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases h : 3 ≤ N
    · have hn : (3 : ℝ) ≤ N := by exact_mod_cast h
      linarith only [hn, moment_step h ih]
    · have : N ≤ 2 := by omega
      have h12 : Icc (1 : ℕ) 2 = {1, 2} := by decide
      interval_cases N <;> norm_num [moment, ratio, h12]

theorem moment_large {N : ℕ} (hN : 150 ≤ N) : moment N ≤ 81/100 * (N : ℝ) := by
  have hn : (150 : ℝ) ≤ N := by exact_mod_cast hN
  linarith only [hn, moment_step (show 3 ≤ N by omega) (fun d _ => moment_le d)]

end
end CentralRamp.Explicit.MassTail

end

section

/-! Apply the logarithm kernel to the Möbius–totient rows directly.
The smoothing error then costs the first moment over odd d, just once. -/

open Finset ArithmeticFunction AquilaHinge

namespace CentralRamp.Explicit.MassTail

noncomputable section

private def reciprocal : ArithmeticFunction ℝ where
  toFun n := (n : ℝ)⁻¹
  map_zero' := by simp

private theorem inverse_kernel : mobiusKernel * reciprocal = 1 := by
  ext n
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (fun d k => mobiusKernel d * reciprocal k)]
  calc
    _ = ∑ d ∈ n.divisors, (moebius d : ℝ) / n := by
      refine sum_congr rfl fun d hd => ?_
      have he : (d : ℝ) * (↑(n/d) : ℝ) = n := by
        exact_mod_cast Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
      change ((moebius d : ℝ) / d) * (↑(n/d) : ℝ)⁻¹ = _
      rw [← div_eq_mul_inv, div_div, he]
    _ = _ := by
      rw [← sum_div, ← Int.cast_sum, ← ArithmeticFunction.coe_mul_zeta_apply,
        ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply,
        ArithmeticFunction.one_apply]
      by_cases h : n = 1 <;> simp [h]

private theorem correction_id : sievedCoefficient 2 * reciprocal = correctionSequence 2 := by
  rw [← correctionConvolution, mul_comm mobiusKernel, mul_assoc, inverse_kernel, mul_one]

def smooth (x : ℝ) :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, correctionSequence 2 n * shape (n/x)

theorem smooth_eq (x : ℝ) :
    smooth x = ∑ d ∈ Icc 1 ⌊x⌋₊, sievedCoefficient 2 d *
      ∑ k ∈ Icc 1 ⌊x/d⌋₊, shape (k/(x/d)) / k := by
  let S := Icc 1 ⌊x⌋₊
  let g := fun n d : ℕ => sievedCoefficient 2 d * reciprocal (n/d) * shape (n/x)
  have he : smooth x = ∑ n ∈ S, ∑ d ∈ S, if d ∣ n then g n d else 0 := by
    refine sum_congr rfl fun n hn => ?_
    obtain ⟨hl, hu⟩ := mem_Icc.mp hn
    rw [← sum_filter, divisor_filter hl hu, ← correction_id, ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (fun d k => sievedCoefficient 2 d * reciprocal k), sum_mul]
  rw [he, sum_comm]
  refine sum_congr rfl fun d hd => ?_
  have hd0 : 0 < d := (mem_Icc.mp hd).1
  rw [← sum_filter, sum_multiples hd0 x (fun n => g n d), mul_sum]
  refine sum_congr rfl fun k _ => ?_
  unfold g
  rw [Nat.mul_div_cancel_left _ hd0, Nat.cast_mul, div_div_eq_mul_div,
    mul_comm (k : ℝ) (d : ℝ)]
  change sievedCoefficient 2 d * (k : ℝ)⁻¹ * shape _ = _
  ring

theorem coeff_moment {d : ℕ} (hd : 1 ≤ d) :
    |sievedCoefficient 2 d| * d ≤ ratio d := by
  have hφ : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hμ : |(moebius d : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := d)
  change |if d.Coprime 2 then (moebius d : ℝ) / (d.totient : ℝ) else 0| * d ≤ _
  have hc : d.Coprime 2 ↔ d % 2 = 1 := Nat.coprime_two_right.trans Nat.odd_iff
  by_cases ho : d % 2 = 1
  · rw [ite_eq_left (hc.mpr ho), ratio, ite_eq_left ho, abs_div, abs_of_pos hφ]
    refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hμ hφ.le)
      (Nat.cast_nonneg d)).trans_eq ?_
    ring
  · rw [ite_eq_right (mt hc.mp ho), ratio, ite_eq_right ho, abs_zero, zero_mul]

theorem transfer_lower {x : ℝ} (hx : 150 ≤ x) :
    smooth x - 81/2000 ≤ mass 2 x := by
  have hx0 : 0 < x := by linarith
  have hfloor : 150 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx0.le).mpr (by norm_num; exact hx)
  have hb : moment ⌊x⌋₊ ≤ 81/100*x :=
    (moment_large hfloor).trans (mul_le_mul_of_nonneg_left (Nat.floor_le hx0.le) (by norm_num))
  have h : smooth x - mass 2 x ≤ 81/2000 := by
    rw [smooth_eq, mass_eq_sieved, ← sum_sub_distrib]
    calc
      _ ≤ ∑ d ∈ Icc 1 ⌊x⌋₊, ratio d / (20*x) := by
        refine sum_le_sum fun d hd => ?_
        obtain ⟨hd1, hdu⟩ := mem_Icc.mp hd
        have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
        have h1 : 1 ≤ x/d := (one_le_div hd0).mpr ((Nat.le_floor_iff hx0.le).mp hdu)
        rw [← mul_sub, ← Real.log_div hx0.ne' hd0.ne']
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        refine (mul_le_mul_of_nonneg_left (kernel_error h1) (abs_nonneg _)).trans ?_
        refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
          (coeff_moment hd1) (by positivity : 0 ≤ 20*x))
        field_simp
      _ ≤ 81/2000 := by
        rw [← sum_div]
        apply (div_le_iff₀ (by positivity : 0 < 20*x)).mpr
        unfold moment at hb
        linarith only [hb]
  linarith only [h]

theorem shape_nonneg {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) : 0 ≤ shape s := by
  have hg := sub_nonneg.mpr gamma_interval.2
  have h1 := sub_nonneg.mpr hu
  have h : shape s =
      (1-s)*(1/4 + 3/4*(1-s) + 7/4*s*(1-s) + 5/2*s^2*(1-s)) +
      12*(7/12-Real.eulerMascheroniConstant)*s^2*(1-s)^2 := by
    unfold shape qa qb qc
    ring
  rw [h]
  positivity

theorem smooth_parent {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Icc 1 (⌊x⌋₊/3), plus 2 n * (shape (n/x) - 39/100)) ≤ smooth x := by
  let N := ⌊x⌋₊
  let small := Icc 1 (N/3)
  let full := Icc 1 N
  have hs (n : ℕ) (hn : n ∈ full) : 0 ≤ shape (n/x) ∧ shape (n/x) ≤ 1 := by
    have h0 : 0 < x := by linarith
    have hu : (n : ℝ)/x ≤ 1 := (div_le_one h0).mpr ((Nat.le_floor_iff h0.le).mp (mem_Icc.mp hn).2)
    exact ⟨shape_nonneg (by positivity) hu, (shape_bounds (by positivity) hu).2⟩
  have hfull : (∑ n ∈ full, plus 2 n * shape (n/x)) -
      (∑ n ∈ full, max (0 : ℝ) (-correctionSequence 2 n)) ≤ smooth x := by
    rw [← sum_sub_distrib]
    refine sum_le_sum fun n hn => ?_
    unfold plus
    rcases le_total 0 (correctionSequence 2 n) with hp | hp
    · rw [max_eq_right hp, max_eq_left (neg_nonpos.mpr hp), sub_zero]
    · rw [max_eq_left hp, max_eq_right (neg_nonneg.mpr hp), zero_mul, zero_sub, neg_neg]
      simpa only [mul_one] using mul_le_mul_of_nonpos_left (hs n hn).2 hp
  have sub : small ⊆ full := Icc_subset_Icc_right (Nat.div_le_self N 3)
  have hsmall := sum_le_sum_of_subset_of_nonneg (f := fun n => plus 2 n * shape (n/x))
    sub (fun n hn _ => mul_nonneg (le_max_left _ _) (hs n hn).1)
  have hneg : (∑ n ∈ full, max (0 : ℝ) (-correctionSequence 2 n)) ≤
      39/100 * ∑ n ∈ small, plus 2 n := negative_charge 2 N (by decide)
  change (∑ n ∈ small, plus 2 n * (shape (n/x) - 39/100)) ≤ _
  simp_rw [mul_sub]
  rw [sum_sub_distrib, ← sum_mul, mul_comm _ (39/100 : ℝ)]
  exact (sub_le_sub hsmall hneg).trans hfull

end
end CentralRamp.Explicit.MassTail

end

section

/-! A uniform lower bound from the two-adic powers and eight odd seeds. -/

open Finset AquilaHinge

namespace CentralRamp.Explicit.MassTail
noncomputable section

def seeds : Finset ℕ := {15, 21, 33, 35, 39, 45, 63, 75}
def pairs : Finset (ℕ × ℕ) := range 4 ×ˢ seeds
def value (t : ℕ × ℕ) : ℕ := 2^t.1 * t.2
def dyadic : Finset ℕ := (range 11).image (fun j : ℕ => 2^j)
def extra : Finset ℕ := pairs.image value
def samples : Finset ℕ := dyadic ∪ extra

private theorem odd_seed {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ha : ¬p ∣ 2) (hb : ¬q ∣ 2) (hc : (p^(a+1)).Coprime (q^(b+1))) :
    plus 2 (p^(a+1) * q^(b+1)) =
      max 0 ((((p : ℝ)⁻¹ - (p-1 : ℝ)⁻¹) * ((p : ℝ)⁻¹)^a) *
        (((q : ℝ)⁻¹ - (q-1 : ℝ)⁻¹) * ((q : ℝ)⁻¹)^b)) := by
  rw [plus, (correctionSequence_mult 2).map_mul_of_coprime hc,
    correctionSequence_apply_prime_pow _ _ _ hp, correctionSequence_apply_prime_pow _ _ _ hq]
  simp [correction, ha, hb]

set_option maxHeartbeats 800000 in
private theorem seed_sum : (∑ d ∈ seeds, plus 2 d) =
    1/120 + 1/252 + 1/660 + 1/840 + 1/936 + 1/360 + 1/756 + 1/600 := by
  have h15 : plus 2 15 = 1/120 := by
    convert odd_seed (p := 3) (q := 5) (a := 0) (b := 0)
      (by decide) (by decide) (by decide) (by decide) (by decide) using 1 <;> norm_num [max_def]
  have h21 : plus 2 21 = 1/252 := by
    convert odd_seed (p := 3) (q := 7) (a := 0) (b := 0)
      (by decide) (by decide) (by decide) (by decide) (by decide) using 1 <;> norm_num [max_def]
  have h33 : plus 2 33 = 1/660 := by
    convert odd_seed (p := 3) (q := 11) (a := 0) (b := 0)
      (by decide) (by decide) (by decide) (by decide) (by decide) using 1 <;> norm_num [max_def]
  have h35 : plus 2 35 = 1/840 := by
    convert odd_seed (p := 5) (q := 7) (a := 0) (b := 0)
      (by decide) (by decide) (by decide) (by decide) (by decide) using 1 <;> norm_num [max_def]
  have h39 : plus 2 39 = 1/936 := by
    convert odd_seed (p := 3) (q := 13) (a := 0) (b := 0)
      (by decide) (by decide) (by decide) (by decide) (by decide) using 1 <;> norm_num [max_def]
  have h45 : plus 2 45 = 1/360 := by
    convert odd_seed (p := 3) (q := 5) (a := 1) (b := 0)
      (by decide) (by decide) (by decide) (by decide) (by decide) using 1 <;> norm_num [max_def]
  have h63 : plus 2 63 = 1/756 := by
    convert odd_seed (p := 3) (q := 7) (a := 1) (b := 0)
      (by decide) (by decide) (by decide) (by decide) (by decide) using 1 <;> norm_num [max_def]
  have h75 : plus 2 75 = 1/600 := by
    convert odd_seed (p := 3) (q := 5) (a := 0) (b := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) using 1 <;> norm_num [max_def]
  norm_num [seeds, sum_insert, h15, h21, h33, h35, h39, h45, h63, h75]

private theorem seed_shift (j d : ℕ) (hd : d ∈ seeds) :
    plus 2 (2^j * d) = (2 : ℝ)⁻¹^j * plus 2 d := by
  have hc : Nat.Coprime 2 d := (show ∀ n ∈ seeds, Nat.Coprime 2 n by decide) d hd
  have he : correctionSequence 2 (2^j) = (2 : ℝ)⁻¹^j := by
    rw [correctionSequence_apply_prime_pow _ _ _ Nat.prime_two]
    cases j with
    | zero => norm_num [correction]
    | succ k => simp [correction, pow_succ, mul_comm]
  unfold plus
  rw [(correctionSequence_mult 2).map_mul_of_coprime (hc.pow_left j), he,
    mul_max_of_nonneg _ _ (by positivity), mul_zero]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem positive_mass : (20399 : ℝ)/10000 ≤ ∑ d ∈ samples, plus 2 d := by
  have hdis : Disjoint dyadic extra := by
    rw [disjoint_left]
    exact fun d hd => (show ∀ n ∈ dyadic, n ∉ extra by decide +kernel) d hd
  have hinj : Set.InjOn value pairs :=
    injOn_of_card_image_eq (show (pairs.image value).card = pairs.card by decide +kernel)
  have hdy : (∑ d ∈ dyadic, plus 2 d) = 2047/1024 := by
    unfold dyadic
    rw [sum_image (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective.injOn]
    simp_rw [plus_two (by decide : Even 2)]
    norm_num [sum_range_succ]
  have he : (∑ d ∈ extra, plus 2 d) =
      (∑ j ∈ range 4, (2 : ℝ)⁻¹^j) * (∑ d ∈ seeds, plus 2 d) := by
    unfold extra
    rw [sum_image hinj, pairs, sum_product, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun d hd => seed_shift j d hd
  rw [samples, sum_union hdis, hdy, he, seed_sum]
  norm_num [sum_range_succ]

private theorem shape_bound {x : ℝ} {n : ℕ} (hx : 0 < x) {k : ℝ}
    (hk : 1 ≤ k) (hn : (n : ℝ)*k ≤ x) :
    1 - ((1/k)^2 + 13*(1/k)^3)/4 ≤ shape (n/x) := by
  have hk0 := zero_lt_one.trans_le hk
  have h : (n : ℝ)/x ≤ 1/k := (div_le_div_iff₀ hx hk0).mpr (by rwa [one_mul])
  refine le_trans ?_ (shape_bounds (by positivity) (h.trans ((div_le_one hk0).mpr hk))).1
  have h0 : (0 : ℝ) ≤ n/x := by positivity
  linarith only [pow_le_pow_left₀ h0 h 2, pow_le_pow_left₀ h0 h 3]

theorem mass_two_tail {x : ℝ} (hx : 16384 ≤ x) : 6/5 ≤ mass 2 x := by
  let S := Icc 1 (⌊x⌋₊ / 3)
  let pay := fun n : ℕ => plus 2 n * (shape (n/x) - 39/100)
  have hx0 : 0 < x := by linarith
  have hmin : 16384 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx0.le).mpr (by norm_num; exact hx)
  have sampleBounds : ∀ n ∈ samples, 1 ≤ n ∧ n ≤ 1024 := by decide +kernel
  have sub : samples ⊆ S := by
    intro n hn
    have := sampleBounds n hn
    rw [mem_Icc]
    omega
  have hrest : ∀ n ∈ S, n ∉ samples → 0 ≤ pay n := by
    intro n hn _
    have hn' := (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mp (mem_Icc.mp hn).2
    have h3 : (n : ℝ)*3 ≤ x := by exact_mod_cast (Nat.le_floor_iff hx0.le).mp hn'
    apply mul_nonneg (le_max_left _ _)
    linarith only [shape_bound hx0 (by norm_num : (1 : ℝ) ≤ 3) h3]
  have hcredit : (20399 : ℝ)/10000 * (4991/5000 - 39/100) ≤ smooth x := by
    refine le_trans ?_ (smooth_parent (by linarith : 1 ≤ x))
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub hrest)
    refine le_trans (mul_le_mul_of_nonneg_right positive_mass (by norm_num :
      (0 : ℝ) ≤ 4991/5000 - 39/100)) ?_
    rw [sum_mul]
    refine sum_le_sum fun n hn => ?_
    have h1 : (n : ℝ) ≤ 1024 := by exact_mod_cast (sampleBounds n hn).2
    have h16 : (n : ℝ)*16 ≤ x := by linarith
    apply mul_le_mul_of_nonneg_left _ (le_max_left _ _)
    linarith only [shape_bound hx0 (by norm_num : (1 : ℝ) ≤ 16) h16]
  linarith only [hcredit, transfer_lower (by linarith : 150 ≤ x)]

theorem mass_tail {m : ℕ} (he : Even m) {x : ℝ} (hx : 16384 ≤ x) :
    6/5 ≤ mass m x := (mass_two_tail hx).trans (mass_two_le he x)

theorem density_tail {X : ℕ} (he : Even X) (hx : 16384^3 ≤ X) : 6/5 ≤ density X := by
  rw [density_mass (by omega)]
  apply mass_tail he
  have hr : 0 ≤ root X := by unfold root; positivity
  rw [← pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 16384) hr (by decide : 3 ≠ 0), root_cube]
  exact_mod_cast hx

end
end CentralRamp.Explicit.MassTail

end

section

/-! Explicit lower bounds for every modulus and every cutoff in the question. -/

namespace CentralRamp.Explicit

theorem mass_six_fifths {m : ℕ} (he : Even m) {y : ℝ} (hy : 5 ≤ y) :
    6/5 ≤ mass m y := by
  rcases le_total y 16384 with h | h
  · exact le_trans (by norm_num : (6 : ℝ)/5 ≤ 131/100)
      (MassCheck.mass_through_65535 he hy (by linarith))
  · exact MassTail.mass_tail he h

theorem density_six_fifths {X : ℕ} (he : Even X) (hx : 125 ≤ X) : 6/5 ≤ density X := by
  rw [density_mass (by omega)]
  apply mass_six_fifths he
  have hr : 0 ≤ root X := by unfold root; positivity
  rw [← pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 5) hr (by decide : 3 ≠ 0), root_cube]
  exact_mod_cast (show 5^3 ≤ X by omega)

end CentralRamp.Explicit

end
