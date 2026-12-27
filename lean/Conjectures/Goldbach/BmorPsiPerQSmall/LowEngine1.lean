import Conjectures.Goldbach.BmorPsiPerQSmall.LowKernelR
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace Conjectures.Goldbach.BmorPsiPerQSmall

universe u

theorem brk_eq {α : Sort*} (x : α) : brk x = x := rfl

theorem forceSmall_eq {α : Sort u} (n : ℕ) (k : ℕ → α) : forceSmall n k = k n := by
  unfold forceSmall; cases n <;> rfl

theorem totientFast_eq (q : ℕ) : totientFast q = q.totient := by
  unfold totientFast
  rw [Nat.totient_eq_card_coprime]
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  congr 1; ext r
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Nat.beq_eq, Finset.mem_filter,
    Finset.mem_range, Nat.Coprime, Nat.gcd_comm]

theorem forceNat_eq {α : Sort u} (x : ℕ) (k : ℕ → α) : forceNat x k = k x := by
  unfold forceNat; cases Nat.beq x 0 <;> rfl

theorem withBins8to16_eq {α : Sort u} (vec : ℕ) (k : (ℕ → ℕ) → α) :
    withBins8to16 vec k = k (splitBins8to16 vec) := by
  unfold withBins8to16 splitBins8to16 Bins8to16.get
  simp only [forceNat_eq]

theorem two_pow_sub_one_eq (k : ℕ) : Nat.sub (Nat.shiftLeft 1 k) 1 = 2 ^ k - 1 := by
  change (1 <<< k) - 1 = 2 ^ k - 1; rw [Nat.one_shiftLeft]

theorem shiftLeft_one_eq (d : ℕ) : Nat.shiftLeft 1 d = 2 ^ d := by
  change 1 <<< d = 2 ^ d; exact Nat.one_shiftLeft d

theorem two_pow_mod_lt (x k : ℕ) : x % 2 ^ k < 2 ^ k :=
  Nat.mod_lt x (Nat.two_pow_pos k)

theorem two_pow_and_lt (x k : ℕ) : (x &&& (2 ^ k - 1)) < 2 ^ k := by
  rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt x (Nat.two_pow_pos k)

theorem lt_two_pow_mono {x m n : ℕ} (h : x < 2 ^ m) (hmn : m ≤ n) : x < 2 ^ n :=
  h.trans_le (Nat.pow_le_pow_right (by decide) hmn)

theorem two_pow_div_lt {x a b c : ℕ} (hab : a + b = c) (h : x < 2 ^ c) : x / 2 ^ b < 2 ^ a :=
  (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos b)).mpr (by rw [← pow_add, hab]; exact h)

theorem shiftRight_lt_two_pow {x a b c : ℕ} (hab : a + b = c) (h : x < 2 ^ c) : x >>> b < 2 ^ a := by
  rw [Nat.shiftRight_eq_div_pow]
  exact two_pow_div_lt hab h

theorem shiftRight_shiftLeft_lt {w s n : ℕ} (hw : w < 2 ^ n) :
    Nat.shiftLeft (Nat.shiftRight w s) s < 2 ^ n := by
  change (w >>> s) <<< s < 2 ^ n
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  exact (Nat.div_mul_le_self w (2 ^ s)).trans_lt hw

theorem knotSub_mul {sD j : ℕ} (hdiv : sD ∣ knotStep) (_hs : 0 < sD) :
    knotSub sD (sD * j) = knot j := by
  unfold knotSub knot
  rw [← Nat.mul_assoc, Nat.div_mul_cancel hdiv]

noncomputable def mVal (j : ℕ) : ℝ := (mNum j : ℝ) / (mDen : ℝ)

noncomputable def mValSub (sD jj : ℕ) : ℝ := (mNumSub sD jj : ℝ) / ((sD * sD * mDen : ℕ) : ℝ)

theorem mValSub_mul {sD j : ℕ} (hs : 0 < sD) : mValSub sD (sD * j) = mVal j := by
  unfold mValSub mVal mNumSub mNum
  have hd : Nat.div (sD * j) sD = j := Nat.mul_div_right j hs
  rw [hd]
  set s := mSegOf j
  have hsle : 512 * s ≤ j := by
    change 512 * Nat.min (j / 512) 35 ≤ j
    have h1 : Nat.min (j / 512) 35 ≤ j / 512 := Nat.min_le_left _ _
    have h2 : 512 * (j / 512) ≤ j := Nat.mul_div_le j 512
    have h3 : 512 * Nat.min (j / 512) 35 ≤ 512 * (j / 512) := Nat.mul_le_mul_left 512 h1
    omega
  have hu : Nat.sub (sD * j) (Nat.mul sD (Nat.mul 512 s)) = sD * (j - 512 * s) := by
    change sD * j - sD * (512 * s) = sD * (j - 512 * s)
    rw [Nat.mul_sub]
  dsimp only
  rw [hu]
  have hnum : Nat.add
      (Nat.add (Nat.mul (Nat.mul sD sD) (mSegC0 s)) (Nat.mul (Nat.mul sD (mSegC1 s)) (sD * (j - 512 * s))))
      (Nat.mul (Nat.mul (mSegC2 s) (sD * (j - 512 * s))) (sD * (j - 512 * s))) =
      sD * sD * (Nat.add (Nat.add (mSegC0 s) (Nat.mul (mSegC1 s) (Nat.sub j (Nat.mul 512 s))))
        (Nat.mul (Nat.mul (mSegC2 s) (Nat.sub j (Nat.mul 512 s))) (Nat.sub j (Nat.mul 512 s)))) := by
    change (sD * sD * mSegC0 s + sD * mSegC1 s * (sD * (j - 512 * s))) +
      mSegC2 s * (sD * (j - 512 * s)) * (sD * (j - 512 * s)) =
      sD * sD * ((mSegC0 s + mSegC1 s * (j - 512 * s)) + mSegC2 s * (j - 512 * s) * (j - 512 * s))
    ring
  rw [hnum]
  have hsR : (sD : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  push_cast
  field_simp [hsR]

def pairDivisors (n : ℕ) : Finset ℕ :=
  (n.divisors.erase n).filter fun p =>
    p.Prime ∧ cutoff < p ∧ (n / p).Prime ∧ cutoff < n / p

noncomputable def roughWeight (n : ℕ) : ℝ :=
  if cutoff < n.minFac then Real.log (n : ℝ) else 0

noncomputable def smallWeight (n : ℕ) : ℝ :=
  if n.minFac ≤ cutoff then ArithmeticFunction.vonMangoldt n else 0

theorem properFactorPrime {d m : ℕ} (hd : 1 < d) (hm : 1 < m)
    (hrough : cutoff < (d * m).minFac) (hbound : d * m ≤ upper) : m.Prime := by
  change 2160 < (d * m).minFac at hrough
  have hmd : m.minFac ∣ d * m := (Nat.minFac_dvd m).trans (dvd_mul_left m d)
  have hdd : d.minFac ∣ d * m := (Nat.minFac_dvd d).trans (dvd_mul_right d m)
  have hpm := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : m ≠ 1)).two_le hmd
  have hpd := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : d ≠ 1)).two_le hdd
  have hd' : 2161 ≤ d := (Nat.le_trans (by omega : 2161 ≤ d.minFac) (Nat.minFac_le hd.le))
  have hm' : 2161 ≤ m.minFac := by omega
  by_contra hcomp
  have hs := Nat.minFac_sq_le_self (by omega : 0 < m) hcomp
  have hm'' : 2161 ^ 2 ≤ m := (Nat.pow_le_pow_left hm' 2).trans hs
  have hbad := (Nat.mul_le_mul hd' hm'').trans hbound
  norm_num [upper, lastBlock, knotStep] at hbad

theorem pairDivisors_of_small {n : ℕ} (hs : n.minFac ≤ cutoff) :
    pairDivisors n = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p h
  obtain ⟨hp, pp, hpY, qp, hqY⟩ := Finset.mem_filter.mp h
  have hpn := (Nat.mem_divisors.mp (Finset.mem_of_mem_erase hp)).1
  have hn1 : n ≠ 1 := by
    intro e; rw [e] at hpn
    exact Nat.not_prime_one ((Nat.dvd_one.mp hpn) ▸ pp)
  have hfac := Nat.minFac_prime hn1
  have he := Nat.mul_div_cancel' hpn
  have hdiv : n.minFac ∣ p * (n / p) := by rw [he]; exact Nat.minFac_dvd n
  have h2 := hfac.two_le
  rcases hfac.dvd_mul.mp hdiv with h | h
  · rcases (Nat.dvd_prime pp).mp h with e | e <;> omega
  · rcases (Nat.dvd_prime qp).mp h with e | e <;> omega

theorem mangoldtDecomposition (n : ℕ) (hn : n ≤ upper) :
    ArithmeticFunction.vonMangoldt n =
      roughWeight n - ∑ p ∈ pairDivisors n, Real.log (p : ℝ) + smallWeight n := by
  by_cases h : n.minFac ≤ cutoff
  · simp [roughWeight, smallWeight, h, not_lt.mpr h, pairDivisors_of_small h]
  have hr : cutoff < n.minFac := by omega
  have hn0 : n ≠ 0 := by rintro rfl; norm_num [cutoff] at hr
  have hpairs : ∑ p ∈ pairDivisors n, Real.log (p : ℝ) =
      ∑ p ∈ n.divisors.erase n, ArithmeticFunction.vonMangoldt p := by
    unfold pairDivisors
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨hne, hd⟩ := Finset.mem_erase.mp hp
    have hpn := (Nat.mem_divisors.mp hd).1
    have hp0 : 0 < p := Nat.pos_of_dvd_of_pos hpn (by omega)
    have he := Nat.mul_div_cancel' hpn
    by_cases hp1 : p = 1
    · subst p; simp
    have hq : 1 < n / p := by
      have hq0 := Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hp0
      by_contra! hbad
      have he1 : n / p = 1 := by omega
      rw [he1, mul_one] at he
      exact hne he
    have hpprime : p.Prime := properFactorPrime hq (by omega) (by rwa [mul_comm, he]) (by rwa [mul_comm, he])
    have hqprime : (n / p).Prime := properFactorPrime (d := p) (by omega) hq (by rwa [he]) (by rwa [he])
    have hpy := hr.trans_le (Nat.minFac_le_of_dvd hpprime.two_le hpn)
    have hqy := hr.trans_le (Nat.minFac_le_of_dvd hqprime.two_le ⟨p, by simpa only [mul_comm] using he.symm⟩)
    simp [hpprime, hpy, hqprime, hqy, ArithmeticFunction.vonMangoldt_apply_prime hpprime]
  have hlog := ArithmeticFunction.vonMangoldt_sum (n := n)
  have hs := Finset.sum_erase_add n.divisors (fun p => ArithmeticFunction.vonMangoldt p)
    (Nat.mem_divisors.mpr ⟨dvd_refl n, hn0⟩)
  simp only [roughWeight, smallWeight, ite_eq_left hr, ite_eq_right h, hpairs, add_zero]
  linarith

def residueRange (n q a : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter fun k => Nat.mod k q = Nat.mod a q

def largePairs (n q a : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter fun u =>
    u.1.Prime ∧ cutoff < u.1 ∧ u.2.Prime ∧ cutoff < u.2 ∧
      u.1 * u.2 ≤ n ∧ Nat.mod (u.1 * u.2) q = Nat.mod a q

theorem mem_residueRange {m n q a : ℕ} :
    m ∈ residueRange n q a ↔ m ≤ n ∧ Nat.mod m q = Nat.mod a q := by
  simp [residueRange]

theorem mem_largePairs {p r n q a : ℕ} :
    (p, r) ∈ largePairs n q a ↔ p.Prime ∧ cutoff < p ∧ r.Prime ∧ cutoff < r ∧
      p * r ≤ n ∧ Nat.mod (p * r) q = Nat.mod a q := by
  simp only [largePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff]
  refine ⟨And.right, fun h => ⟨⟨?_, ?_⟩, h⟩⟩
  · exact (Nat.le_mul_of_pos_right p h.2.2.1.pos).trans h.2.2.2.2.1
  · exact (Nat.le_mul_of_pos_left r h.1.pos).trans h.2.2.2.2.1

theorem mem_pairDivisors {m p : ℕ} : p ∈ pairDivisors m ↔
    p ≠ m ∧ p ∣ m ∧ m ≠ 0 ∧ p.Prime ∧ cutoff < p ∧ (m / p).Prime ∧ cutoff < m / p := by
  simp only [pairDivisors, Finset.mem_filter, Finset.mem_erase, Nat.mem_divisors]
  tauto

theorem sum_pairs_by_product (n q a : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ m ∈ residueRange n q a, ∑ p ∈ pairDivisors m, f p (m / p)) =
      ∑ u ∈ largePairs n q a, f u.1 u.2 := by
  classical
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun u _ => (u.2, u.1 / u.2)) (fun u _ => ⟨u.1 * u.2, u.1⟩) ?_ ?_ ?_ ?_ ?_
  · intro ⟨m, p⟩ h
    obtain ⟨hm, hp⟩ := Finset.mem_sigma.mp h
    obtain ⟨hmn, hma⟩ := mem_residueRange.mp hm
    obtain ⟨_, hdiv, _, hpp, hyp, hqp, hyq⟩ := mem_pairDivisors.mp hp
    exact (mem_largePairs (n := n) (q := q) (a := a)).mpr ⟨hpp, hyp, hqp, hyq,
      by rwa [Nat.mul_div_cancel' hdiv], by rwa [Nat.mul_div_cancel' hdiv]⟩
  · intro ⟨p, r⟩ h
    obtain ⟨pp, hp, rp, hr, hle, hmod⟩ := mem_largePairs.mp h
    have hd : p * r / p = r := Nat.mul_div_cancel_left r pp.pos
    apply Finset.mem_sigma.mpr
    refine ⟨mem_residueRange.mpr ⟨hle, hmod⟩, mem_pairDivisors.mpr ?_⟩
    exact ⟨by nlinarith [pp.pos, rp.one_lt], dvd_mul_right _ _, Nat.mul_ne_zero pp.ne_zero rp.ne_zero,
      pp, hp, hd.symm ▸ rp, hd.symm ▸ hr⟩
  · intro ⟨m, p⟩ h
    obtain ⟨_, hd, _⟩ := mem_pairDivisors.mp (Finset.mem_sigma.mp h).2
    simp only [Nat.mul_div_cancel' hd]
  · intro ⟨p, r⟩ h
    have hp := (mem_largePairs.mp h).1
    simp only [Nat.mul_div_cancel_left _ hp.pos]
  · intros; rfl

theorem pair_sum_symmetric (n q a : ℕ) :
    (∑ u ∈ largePairs n q a, Real.log (u.1 : ℝ)) =
      ∑ u ∈ largePairs n q a, Real.log (u.2 : ℝ) := by
  refine Finset.sum_bij' (fun u _ => u.swap) (fun u _ => u.swap) ?_ ?_ ?_ ?_ ?_
  · intro ⟨p, r⟩ h
    obtain ⟨pp, hp, rp, hr, hb, hm⟩ := mem_largePairs.mp h
    exact (mem_largePairs (n := n) (q := q) (a := a)).mpr ⟨rp, hr, pp, hp, by rwa [mul_comm], by rwa [mul_comm]⟩
  · intro ⟨p, r⟩ h
    obtain ⟨pp, hp, rp, hr, hb, hm⟩ := mem_largePairs.mp h
    exact (mem_largePairs (n := n) (q := q) (a := a)).mpr ⟨rp, hr, pp, hp, by rwa [mul_comm], by rwa [mul_comm]⟩
  · intros; rfl
  · intros; rfl
  · intros; rfl

theorem rangeDecomposition {n q a : ℕ} (hn : n ≤ upper) :
    (∑ k ∈ residueRange n q a, ArithmeticFunction.vonMangoldt k) =
      (∑ k ∈ residueRange n q a, roughWeight k) -
      (∑ u ∈ largePairs n q a, Real.log ((u.1 : ℝ) * (u.2 : ℝ))) / 2 +
      (∑ k ∈ residueRange n q a, smallWeight k) := by
  have hlog : (∑ u ∈ largePairs n q a, Real.log ((u.1 : ℝ) * (u.2 : ℝ))) =
      (∑ u ∈ largePairs n q a, Real.log (u.1 : ℝ)) + ∑ u ∈ largePairs n q a, Real.log (u.2 : ℝ) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ⟨p, r⟩ h
    obtain ⟨pp, _, rp, _⟩ := mem_largePairs.mp h
    exact Real.log_mul (by exact_mod_cast pp.ne_zero) (by exact_mod_cast rp.ne_zero)
  calc
    _ = ∑ k ∈ residueRange n q a, (roughWeight k -
          (∑ p ∈ pairDivisors k, Real.log (p : ℝ)) + smallWeight k) :=
      Finset.sum_congr rfl fun k hk => mangoldtDecomposition k ((mem_residueRange.mp hk).1.trans hn)
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        sum_pairs_by_product n q a (fun p _ => Real.log (p : ℝ)), hlog, pair_sum_symmetric]
      ring

theorem log_upper {n : ℕ} (hpos : 0 < n) (hn : n ≤ upper) : Real.log (n : ℝ) ≤ 24 := by
  have hpow : (n : ℝ) ≤ (2 : ℝ) ^ 34 := by
    exact_mod_cast (hn.trans (by decide : upper ≤ 2 ^ 34))
  have h := Real.log_le_log (by exact_mod_cast hpos) hpow
  rw [Real.log_pow] at h
  norm_num at h
  linarith [Real.log_two_lt_d9]

def fastPrime (p : ℕ) : Bool :=
  Nat.ble 2 p && (List.range 47).all (fun d =>
    Nat.blt d 2 || Nat.blt p (d * d) || decide (Nat.mod p d ≠ 0))

theorem fastPrime_iff {p : ℕ} (hm : p ≤ cutoff) : fastPrime p = true ↔ p.Prime := by
  simp only [fastPrime, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Nat.blt_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨h2, ht⟩
    by_contra hc
    have hmin := Nat.minFac_prime (by omega : p ≠ 1)
    have hsq := Nat.minFac_sq_le_self (by omega) hc
    have hl : p.minFac < 47 := by
      by_contra! h
      have hbad := (Nat.pow_le_pow_left h 2).trans (hsq.trans hm)
      exact (by decide : ¬ 47 ^ 2 ≤ cutoff) hbad
    have ht' := ht p.minFac hl
    have hd := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p)
    have hh := hmin.two_le
    rw [pow_two] at hsq
    rcases ht' with (h1 | h2) | h3
    · omega
    · omega
    · exact h3 hd
  · intro hp; refine ⟨hp.two_le, ?_⟩; intro d hd
    by_cases h2 : d < 2
    · tauto
    by_cases hs : p < d * d
    · tauto
    have hmod : Nat.mod p d ≠ 0 := by
      intro hm'
      rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hm') with he | he
      · omega
      · subst d; nlinarith [hp.two_le]
    tauto

set_option maxRecDepth 20000 in
private def count_small_primesBox :
    PLift (((Finset.range (cutoff + 1)).filter (fun p => fastPrime p = true)).card = 325) :=
  ⟨by decide +kernel⟩

theorem count_small_primes :
    ((Finset.range (cutoff + 1)).filter (fun p => fastPrime p = true)).card = 325 :=
  count_small_primesBox.down

theorem smallWeight_bounds {n q a : ℕ} (hn : 1 ≤ n) (hu : n ≤ upper) :
    0 ≤ ∑ k ∈ residueRange n q a, smallWeight k ∧
    (∑ k ∈ residueRange n q a, smallWeight k) ≤ 7800 := by
  classical
  let P := (Finset.range (cutoff + 1)).filter Nat.Prime
  let T := (residueRange n q a).filter (fun k => IsPrimePow k ∧ k.minFac ≤ cutoff)
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hrepr {k : ℕ} (hk : k ∈ T) : k.minFac ∈ P ∧
      ∃ j ∈ Finset.Icc 1 (Nat.log k.minFac n), k.minFac ^ j = k := by
    obtain ⟨hkn, hpow, hy⟩ := Finset.mem_filter.mp hk
    have hle := (mem_residueRange.mp hkn).1
    obtain ⟨p, j, hp, hj, rfl⟩ := (isPrimePow_nat_iff k).mp hpow
    rw [Nat.pow_minFac hj.ne', hp.minFac_eq] at hy ⊢
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hy), hp⟩,
      j, Finset.mem_Icc.mpr ⟨hj, Nat.le_log_of_pow_le hp.one_lt hle⟩, rfl⟩
  have hfiber (p : ℕ) (hp : p ∈ P) :
      (∑ k ∈ T.filter (fun k => k.minFac = p), ArithmeticFunction.vonMangoldt k) ≤ Real.log n := by
    have hprime := (Finset.mem_filter.mp hp).2
    let F := T.filter (fun k => k.minFac = p)
    have sub : F ⊆ (Finset.Icc 1 (Nat.log p n)).image (fun j => p ^ j) := by
      intro k hk
      obtain ⟨hT, he⟩ := Finset.mem_filter.mp hk
      have hw := (hrepr hT).2
      rw [he] at hw
      exact Finset.mem_image.mpr hw
    have hc : F.card ≤ Nat.log p n := by
      simpa [Nat.card_Icc] using (Finset.card_le_card sub).trans Finset.card_image_le
    change (∑ k ∈ F, ArithmeticFunction.vonMangoldt k) ≤ _
    calc
      _ = ∑ _k ∈ F, Real.log (p : ℝ) := by
        apply Finset.sum_congr rfl
        intro k hk
        obtain ⟨hT, he⟩ := Finset.mem_filter.mp hk
        rw [ArithmeticFunction.vonMangoldt_apply, ite_eq_left (Finset.mem_filter.mp hT).2.1, he]
      _ ≤ (Nat.log p n : ℝ) * Real.log p := by
        simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_right
          (show (F.card : ℝ) ≤ Nat.log p n by exact_mod_cast hc)
          (Real.log_nonneg (by exact_mod_cast hprime.one_le))
      _ = Real.log ((p : ℝ) ^ Nat.log p n) := (Real.log_pow _ _).symm
      _ ≤ Real.log n := Real.log_le_log (by exact_mod_cast pow_pos hprime.pos _)
        (by exact_mod_cast Nat.pow_log_le_self p (by omega))
  have hc : P.card = 325 := by
    have heqP : P = (Finset.range (cutoff + 1)).filter (fun p => fastPrime p = true) := by
      ext p
      simp only [P, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
      constructor
      · rintro ⟨hle, hp⟩; exact ⟨hle, (fastPrime_iff hle).mpr hp⟩
      · rintro ⟨hle, hf⟩; exact ⟨hle, (fastPrime_iff hle).mp hf⟩
    rw [heqP]
    exact count_small_primes
  have heq : (∑ k ∈ residueRange n q a, smallWeight k) = ∑ k ∈ T, ArithmeticFunction.vonMangoldt k := by
    rw [show T = _ from rfl, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases h1 : IsPrimePow k
    · simp [smallWeight, h1]
    · simp [smallWeight, h1, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h1]
  rw [heq]
  refine ⟨Finset.sum_nonneg (fun k _ => ArithmeticFunction.vonMangoldt_nonneg), ?_⟩
  calc
    _ = ∑ p ∈ P, ∑ k ∈ T.filter (fun k => k.minFac = p), ArithmeticFunction.vonMangoldt k :=
      (Finset.sum_fiberwise_of_maps_to (fun k hk => (hrepr hk).1) _).symm
    _ ≤ ∑ _p ∈ P, Real.log n := Finset.sum_le_sum hfiber
    _ = (P.card : ℝ) * Real.log n := by simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 325 * 24 := by
      rw [hc]
      exact mul_le_mul (le_refl _) (log_upper hn hu) hlog (by norm_num)
    _ = _ := by norm_num

noncomputable def psiMod (n q a : ℕ) : ℝ :=
  ∑ k ∈ residueRange n q a, ArithmeticFunction.vonMangoldt k

theorem psiMod_mono {n m : ℕ} (q a : ℕ) (hm : n ≤ m) : psiMod n q a ≤ psiMod m q a := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi; obtain ⟨hin, ha⟩ := (mem_residueRange (n := n) (q := q) (a := a)).mp hi
    exact mem_residueRange.mpr ⟨hin.trans hm, ha⟩
  · intro _ _ _; exact ArithmeticFunction.vonMangoldt_nonneg

theorem endpoint_from_parts_sub {q a sD jj budR budS : ℕ}
    (hdiv : sD ∣ knotStep) (_hs : 0 < sD) (hjj : jj ≤ sD * knotCount)
    (hR : |(∑ k ∈ residueRange (knotSub sD jj) q a, roughWeight k) -
        ((knotSub sD jj : ℝ) + mValSub sD jj) / (q.totient : ℝ)| ≤ (budR : ℝ))
    (hS : |(∑ u ∈ largePairs (knotSub sD jj) q a, Real.log ((u.1 : ℝ) * (u.2 : ℝ))) / 2 -
        mValSub sD jj / (q.totient : ℝ)| ≤ (budS : ℝ)) :
    |psiMod (knotSub sD jj) q a - (knotSub sD jj : ℝ) / (q.totient : ℝ)| ≤
      (budR : ℝ) + (7800 : ℝ) + (budS : ℝ) := by
  have hn1 : 1 ≤ knotSub sD jj := by
    unfold knotSub firstKnot firstBlock knotStep; omega
  have hnu : knotSub sD jj ≤ upper := by
    unfold knotSub upper firstKnot firstBlock knotCount lastBlock knotStep at *
    have hm : (393216 / sD) * jj ≤ (393216 / sD) * (sD * 18162) := Nat.mul_le_mul_left _ hjj
    have hc : (393216 / sD) * (sD * 18162) = 393216 * 18162 := by
      rw [← Nat.mul_assoc, Nat.div_mul_cancel hdiv]
    omega
  unfold psiMod
  rw [rangeDecomposition hnu]
  obtain ⟨r1, r2⟩ := abs_le.mp hR
  obtain ⟨s1, s2⟩ := abs_le.mp hS
  obtain ⟨e1, e2⟩ := smallWeight_bounds (q := q) (a := a) hn1 hnu
  have hdiv' : ((knotSub sD jj : ℝ) + mValSub sD jj) / (q.totient : ℝ) -
      mValSub sD jj / (q.totient : ℝ) = (knotSub sD jj : ℝ) / (q.totient : ℝ) := by ring
  apply abs_le.mpr
  constructor <;> linarith

def logLower (a b : ℕ) : ℕ := ∑ i ∈ Finset.range 16, logTerm a b i

theorem logLowerPure_eq (a b : ℕ) : logLowerPure a b = logLower a b := by
  unfold logLowerPure logLower
  have hgo : ∀ n acc, logLowerGo a b n acc = acc + ∑ i ∈ Finset.range n, logTerm a b i := by
    intro n; induction n with
    | zero => intro acc; simp [logLowerGo]
    | succ n ih =>
      intro acc
      change logLowerGo a b n (acc + logTerm a b n) = acc + ∑ i ∈ Finset.range (n + 1), logTerm a b i
      rw [ih, Finset.sum_range_succ]; omega
  simpa only [Nat.zero_add] using hgo 16 0

theorem castDivBounds (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) ∧
      (a : ℝ) / (b : ℝ) ≤ ((a / b : ℕ) : ℝ) + 1 := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  constructor
  · apply (le_div_iff₀ hbR).2
    exact_mod_cast Nat.div_mul_le_self a b
  · apply (div_le_iff₀ hbR).2
    have h : a ≤ (a / b + 1) * b := by
      have h1 := Nat.div_add_mod a b
      have h2 := Nat.mod_lt a hb
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (a / b)]
      omega
    exact_mod_cast h

set_option maxHeartbeats 2000000 in
theorem scaledLogInterval {a b : ℕ} (hb : 0 < b) (hba : b ≤ a) (hab : a ≤ 2 * b) :
    (logLower a b : ℝ) ≤ (logScale : ℝ) * Real.log ((a : ℝ) / (b : ℝ)) ∧
    (logScale : ℝ) * Real.log ((a : ℝ) / (b : ℝ)) ≤ (logLower a b : ℝ) + 17 := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hbaR : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hba
  have habR : (a : ℝ) ≤ 2 * (b : ℝ) := by exact_mod_cast hab
  let t : ℝ := ((a : ℝ) - (b : ℝ)) / ((a : ℝ) + (b : ℝ))
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hbaR) (by positivity)
  have ht3 : t ≤ 1 / 3 := by
    apply (div_le_iff₀ (by positivity : 0 < (a : ℝ) + b)).2
    linarith
  have ht : t < 1 := by linarith
  have hratio : (1 + t) / (1 - t) = (a : ℝ) / (b : ℝ) := by
    dsimp [t]
    have habpos : (a : ℝ) + b ≠ 0 := by positivity
    have hdiv : 1 - ((a : ℝ) - (b : ℝ)) / ((a : ℝ) + (b : ℝ)) ≠ 0 := sub_ne_zero.mpr ht.ne'
    field_simp [habpos, ne_of_gt hbR, hdiv]
    ring
  let f : ℕ → ℝ := fun i ↦ 2 * (logScale : ℝ) * (t ^ (2 * i + 1) / (2 * (i : ℝ) + 1))
  have hterms (i : ℕ) : (logTerm a b i : ℝ) ≤ f i ∧ f i ≤ (logTerm a b i : ℝ) + 1 := by
    have hden : 0 < (2 * i + 1) * (a + b) ^ (2 * i + 1) := by positivity
    have hfrac : ((2 * logScale * (a - b) ^ (2 * i + 1) : ℕ) : ℝ) /
        (((2 * i + 1) * (a + b) ^ (2 * i + 1) : ℕ) : ℝ) = f i := by
      push_cast [Nat.cast_sub hba]
      dsimp [f, t]
      rw [div_pow]
      have hplus : (a : ℝ) + b ≠ 0 := by positivity
      have hi : ((2 * i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast at hi ⊢
      field_simp [hplus, hi]
    simpa only [logTerm, hfrac] using castDivBounds (2 * logScale * (a - b) ^ (2 * i + 1)) _ hden
  have hsumLo : (logLower a b : ℝ) ≤ ∑ i ∈ Finset.range 16, f i := by
    unfold logLower; push_cast
    exact Finset.sum_le_sum (fun i _ ↦ (hterms i).1)
  have hsumHi : (∑ i ∈ Finset.range 16, f i) ≤ (logLower a b : ℝ) + 16 := by
    calc
      (∑ i ∈ Finset.range 16, f i) ≤ ∑ i ∈ Finset.range 16, ((logTerm a b i : ℝ) + 1) :=
        Finset.sum_le_sum (fun i _ ↦ (hterms i).2)
      _ = (logLower a b : ℝ) + 16 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range]
        simp only [logLower, Nat.cast_sum, nsmul_eq_mul, mul_one, Nat.cast_ofNat]
  have hscale : 0 ≤ 2 * (logScale : ℝ) := by positivity
  have htail : 2 * (logScale : ℝ) * (t ^ 33 / (1 - t ^ 2)) ≤ 1 := by
    have hpow : t ^ 33 ≤ (1 / 3 : ℝ) ^ 33 := pow_le_pow_left₀ ht0 ht3 _
    have hsq : t ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := pow_le_pow_left₀ ht0 ht3 _
    have hbottom : 0 < 1 - t ^ 2 := by norm_num at hsq; linarith
    rw [← mul_div_assoc, div_le_iff₀ hbottom]
    norm_num [logScale] at hpow hsq ⊢
    linarith
  have hlo := mul_le_mul_of_nonneg_left (Real.sum_range_le_log_div ht0 ht 16) hscale
  have hhi := mul_le_mul_of_nonneg_left (Real.log_div_le_sum_range_add ht0 ht 16) hscale
  rw [hratio] at hlo hhi
  rw [mul_add] at hhi
  rw [Finset.mul_sum] at hlo hhi
  change (∑ i ∈ Finset.range 16, f i) ≤ _ at hlo
  change _ ≤ (∑ i ∈ Finset.range 16, f i) + _ at hhi
  constructor
  · linarith only [hlo, hsumLo]
  · linarith only [hhi, htail, hsumHi]

theorem logResidualBounds {v : ℝ} (hv : 0 ≤ v) :
    v - v ^ 2 ≤ Real.log (1 + v) ∧ Real.log (1 + v) ≤ v := by
  have hpos : 0 < 1 + v := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at h
  have hlo : v / (1 + v) ≤ Real.log (1 + v) := by
    have heq : v / (1 + v) = 1 - (1 + v)⁻¹ := by field_simp; ring
    rw [heq]; linarith
  refine ⟨?_, ?_⟩
  · apply le_trans _ hlo
    apply (le_div_iff₀ hpos).mpr
    nlinarith only [mul_nonneg (sq_nonneg v) hv]
  · linarith only [Real.log_le_sub_one_of_pos hpos]

theorem logResidualHalf {v : ℝ} (hv : 0 ≤ v) :
    v - v ^ 2 / 2 ≤ Real.log (1 + v) ∧ Real.log (1 + v) ≤ v := by
  have hpos : 0 < 1 + v := by linarith
  have h2v : 0 < 2 + v := by linarith
  refine ⟨?_, by linarith only [Real.log_le_sub_one_of_pos hpos]⟩
  set t : ℝ := v / (2 + v)
  have ht0 : 0 ≤ t := div_nonneg hv h2v.le
  have ht1 : t < 1 := (div_lt_one h2v).mpr (by linarith)
  have hratio : (1 + t) / (1 - t) = 1 + v := by
    dsimp only [t]
    have h1mt : 1 - v / (2 + v) ≠ 0 := sub_ne_zero.mpr ht1.ne'
    field_simp [h2v.ne', h1mt]; ring
  have hser := Real.sum_range_le_log_div ht0 ht1 1
  rw [hratio, Finset.sum_range_one] at hser
  have h2t : 2 * t ≤ Real.log (1 + v) := by
    simp only [Nat.mul_zero, Nat.zero_add, pow_one, Nat.cast_zero] at hser; linarith
  have hquad : v - v ^ 2 / 2 ≤ 2 * t := by
    dsimp only [t]
    rw [show 2 * (v / (2 + v)) = (2 * v) / (2 + v) by ring, le_div_iff₀ h2v]
    nlinarith only [mul_nonneg (sq_nonneg v) hv]
  exact hquad.trans h2t

def scaledLog (p : ℕ) : ℕ × ℕ :=
  let e := Nat.log 2 p
  let u := 2 ^ e
  let k := (p * logMantissa) / u
  let r := Nat.mod (p * logMantissa) u
  let z := logScale * r / (u * k)
  let m := e * logLower 2 1 + logLower k logMantissa + z
  (m - logFudge, m + 17 * e + 18)

set_option maxHeartbeats 1500000 in
theorem scaledLogSound {p : ℕ} (hp : 0 < p) :
    ((scaledLog p).1 : ℝ) ≤ (logScale : ℝ) * Real.log (p : ℝ) ∧
      (logScale : ℝ) * Real.log (p : ℝ) ≤ ((scaledLog p).2 : ℝ) := by
  let e := Nat.log 2 p
  let u : ℕ := 2 ^ e
  let k := (p * logMantissa) / u
  let r := Nat.mod (p * logMantissa) u
  let z := logScale * r / (u * k)
  let m := e * logLower 2 1 + logLower k logMantissa + z
  have hu : 0 < u := by dsimp [u]; positivity
  have hbase : 0 < logMantissa := by decide
  have hlow : u ≤ p := Nat.pow_log_le_self 2 hp.ne'
  have hhigh : p < 2 * u := by
    have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) p
    simpa [u, e, pow_succ, Nat.mul_comm] using hh
  have hklo : logMantissa ≤ k := by
    apply (Nat.le_div_iff_mul_le hu).2
    calc logMantissa * u ≤ logMantissa * p := Nat.mul_le_mul_left _ hlow
      _ = p * logMantissa := Nat.mul_comm _ _
  have hkhi : k ≤ 2 * logMantissa := by
    apply Nat.le_of_lt
    apply (Nat.div_lt_iff_lt_mul hu).2
    calc p * logMantissa < (2 * u) * logMantissa := Nat.mul_lt_mul_of_pos_right hhigh hbase
      _ = (2 * logMantissa) * u := by ring
  have hk : 0 < k := hbase.trans_le hklo
  have hr : r < u := Nat.mod_lt _ hu
  let v : ℝ := (r : ℝ) / ((u : ℝ) * (k : ℝ))
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hvhi : v ≤ (logMantissa : ℝ)⁻¹ := by
    dsimp [v]
    have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
    have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hbR : (0 : ℝ) < (logMantissa : ℝ) := by exact_mod_cast hbase
    have hrR : (r : ℝ) ≤ (u : ℝ) := by exact_mod_cast hr.le
    have hkm : (logMantissa : ℝ) ≤ (k : ℝ) := by exact_mod_cast hklo
    rw [← one_div]
    change (r : ℝ) / ((u : ℝ) * (k : ℝ)) ≤ 1 / (logMantissa : ℝ)
    rw [div_le_div_iff₀ (mul_pos huR hkR) hbR, one_mul]
    exact mul_le_mul hrR hkm (by positivity) huR.le
  have hpEq : (p : ℝ) = (u : ℝ) * ((k : ℝ) / (logMantissa : ℝ)) * (1 + v) := by
    have he : p * logMantissa = u * k + r := (Nat.div_add_mod (p * logMantissa) u).symm
    have heR : (p : ℝ) * (logMantissa : ℝ) = (u : ℝ) * (k : ℝ) + (r : ℝ) := by exact_mod_cast he
    have huR : (u : ℝ) ≠ 0 := by exact_mod_cast hu.ne'
    have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    have hbR : (logMantissa : ℝ) ≠ 0 := by exact_mod_cast hbase.ne'
    dsimp [v]
    field_simp [huR, hkR, hbR]
    linear_combination heR
  have heR : 0 ≤ (e : ℝ) := by positivity
  have hscale : 0 ≤ (logScale : ℝ) := by positivity
  have hpLog : Real.log (p : ℝ) =
      (e : ℝ) * Real.log 2 + Real.log ((k : ℝ) / (logMantissa : ℝ)) + Real.log (1 + v) := by
    rw [hpEq, Real.log_mul (by positivity) (by linarith : 1 + v ≠ 0),
      Real.log_mul (by positivity) (by positivity)]
    have huEq : (u : ℝ) = 2 ^ e := by dsimp [u]; push_cast; rfl
    rw [huEq, Real.log_pow]
  have hfloor : (z : ℝ) ≤ (logScale : ℝ) * v ∧ (logScale : ℝ) * v ≤ (z : ℝ) + 1 := by
    have h := castDivBounds (logScale * r) (u * k) (Nat.mul_pos hu hk)
    push_cast at h
    simpa [z, v, mul_div_assoc] using h
  have hremSq : (logScale : ℝ) * v ^ 2 ≤ (logFudge : ℝ) := by
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hvhi 2) hscale
    exact h.trans (by norm_num [logScale, logMantissa, logFudge])
  have hzLow : (z : ℝ) - (logFudge : ℝ) ≤ (logScale : ℝ) * Real.log (1 + v) := by
    have h := mul_le_mul_of_nonneg_left (logResidualBounds hv).1 hscale
    linarith only [h, hfloor.1, hremSq]
  have hzHigh : (logScale : ℝ) * Real.log (1 + v) ≤ (z : ℝ) + 1 :=
    (mul_le_mul_of_nonneg_left (logResidualBounds hv).2 hscale).trans hfloor.2
  have htwo := scaledLogInterval (a := 2) (b := 1) (by decide) (by decide) (by decide)
  have h21 : Real.log (((2 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) = Real.log 2 := by norm_num
  rw [h21] at htwo
  have htwoLo := mul_le_mul_of_nonneg_left htwo.1 heR
  have htwoHi := mul_le_mul_of_nonneg_left htwo.2 heR
  have hkLog := scaledLogInterval hbase hklo hkhi
  have hdist : (logScale : ℝ) * Real.log (p : ℝ) =
      (e : ℝ) * ((logScale : ℝ) * Real.log 2) +
      (logScale : ℝ) * Real.log ((k : ℝ) / (logMantissa : ℝ)) +
      (logScale : ℝ) * Real.log (1 + v) := by
    rw [hpLog]; ring
  have hmR : (m : ℝ) = (e : ℝ) * (logLower 2 1 : ℝ) + (logLower k logMantissa : ℝ) + (z : ℝ) := by
    dsimp [m]; push_cast; ring
  have hmLo : (m : ℝ) - (logFudge : ℝ) ≤ (logScale : ℝ) * Real.log (p : ℝ) := by
    rw [hmR, hdist]
    have hsum := add_le_add (add_le_add htwoLo hkLog.1) hzLow
    exact (le_of_eq (by ring)).trans (hsum.trans (le_of_eq (by ring)))
  have hmHi : (logScale : ℝ) * Real.log (p : ℝ) ≤ (m : ℝ) + 17 * (e : ℝ) + 18 := by
    rw [hmR, hdist]
    have hsum := add_le_add (add_le_add htwoHi hkLog.2) hzHigh
    exact (le_of_eq (by ring)).trans (hsum.trans (le_of_eq (by ring)))
  change ((m - logFudge : ℕ) : ℝ) ≤ _ ∧ _ ≤ ((m + 17 * e + 18 : ℕ) : ℝ)
  refine ⟨?_, by exact_mod_cast hmHi⟩
  by_cases hm : logFudge ≤ m
  · rwa [Nat.cast_sub hm]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hm), Nat.cast_zero]
    exact mul_nonneg hscale (Real.log_nonneg (by exact_mod_cast hp))

def Within (P : ℕ → Prop) (lo hi : ℕ) : Prop := ∀ i, lo ≤ i → i < hi → P i

theorem natEvery_cover (f : ℕ → Bool) (len first : ℕ) (checked : natEvery f len first = true) :
    Within (fun i => f i = true) first (first + len) := by
  induction len generalizing first with
  | zero => intro i h h'; omega
  | succ n ih =>
    rw [natEvery] at checked
    cases h : f first with
    | false => simp only [h, Bool.false_eq_true, ite_false] at checked
    | true =>
      simp only [h, ite_true] at checked
      intro i hlo hhi
      by_cases he : i = first
      · simpa only [he] using h
      · exact ih (first + 1) checked i (by omega) (by omega)

abbrev LogTableOK := Within (fun i => mantissaMatches i = true) 0 512

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private def verifiedLogTableBox : PLift (natEvery mantissaMatches 512 0 = true) :=
  ⟨by decide +kernel⟩

theorem verifiedLogTable : LogTableOK :=
  natEvery_cover mantissaMatches 512 0 verifiedLogTableBox.down

theorem mantissaFast_eq (h : LogTableOK) (k : ℕ) :
    mantissaFast k = logLower k logMantissa := by
  unfold mantissaFast
  by_cases hk : 512 ≤ k ∧ k < 1024
  · have hb : (Nat.ble 512 k && Nat.blt k 1024) = true :=
      Bool.and_eq_true_iff.mpr ⟨Nat.ble_eq.mpr hk.1, Nat.blt_eq.mpr hk.2⟩
    rw [hb]
    have he := Nat.eq_of_beq_eq_true (h (k - 512) (Nat.zero_le _) (by omega))
    rw [logLowerPure_eq] at he
    change mantissaRead (k - 512) = logLower k 512
    simpa only [Nat.add_sub_of_le hk.1] using he
  · have hb : (Nat.ble 512 k && Nat.blt k 1024) = false :=
      Bool.eq_false_iff.mpr fun h' => by
        obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h'
        exact hk ⟨Nat.ble_eq.mp h1, Nat.blt_eq.mp h2⟩
    rw [hb]; exact logLowerPure_eq k 512

private def logLower_two_oneBox : PLift (logLower 2 1 = 195103586505159) := ⟨by decide +kernel⟩

theorem logLower_two_one : logLower 2 1 = 195103586505159 := logLower_two_oneBox.down

theorem fastLogLo_eq (h : LogTableOK) (p : ℕ) : fastLogLo p = (scaledLog p).1 := by
  have hf : mantissaFast = fun x => logLower x logMantissa := funext (mantissaFast_eq h)
  have hsh1 (n : ℕ) : Nat.shiftLeft 1 n = 2 ^ n := by
    change 1 <<< n = 2 ^ n; exact Nat.one_shiftLeft n
  have hsh9 : Nat.shiftLeft p 9 = p * logMantissa := by
    change p <<< 9 = p * 512; rw [Nat.shiftLeft_eq]
  have hsh48 (r : ℕ) : Nat.shiftLeft r 48 = logScale * r := by
    change r <<< 48 = 2 ^ 48 * r; rw [Nat.shiftLeft_eq, Nat.mul_comm]
  have hshr (a n : ℕ) : Nat.shiftRight a n = a / 2 ^ n := Nat.shiftRight_eq_div_pow a n
  have hland (a n : ℕ) : Nat.land a (2 ^ n - 1) = a % 2 ^ n := by
    change a &&& (2 ^ n - 1) = a % 2 ^ n; exact Nat.and_two_pow_sub_one_eq_mod a n
  have hfudge : (1073741824 : ℕ) = logFudge := by decide
  have hmul (a b : ℕ) : Nat.mul a b = a * b := rfl
  have hadd (a b : ℕ) : Nat.add a b = a + b := rfl
  have hsub (a b : ℕ) : Nat.sub a b = a - b := rfl
  have hdiv (a b : ℕ) : Nat.div a b = a / b := rfl
  unfold fastLogLo scaledLog
  simp only [Nat.log2_eq_log_two, hsh1, hsh9, hsh48, hshr, hsub, hland, hf, hmul, hadd, hdiv,
    ← logLower_two_one, hfudge]
  rfl

theorem fastLogHi_eq (h : LogTableOK) (p : ℕ) : fastLogHi p = (scaledLog p).2 := by
  have hf : mantissaFast = fun x => logLower x logMantissa := funext (mantissaFast_eq h)
  have hsh1 (n : ℕ) : Nat.shiftLeft 1 n = 2 ^ n := by
    change 1 <<< n = 2 ^ n; exact Nat.one_shiftLeft n
  have hsh9 : Nat.shiftLeft p 9 = p * logMantissa := by
    change p <<< 9 = p * 512; rw [Nat.shiftLeft_eq]
  have hsh48 (r : ℕ) : Nat.shiftLeft r 48 = logScale * r := by
    change r <<< 48 = 2 ^ 48 * r; rw [Nat.shiftLeft_eq, Nat.mul_comm]
  have hshr (a n : ℕ) : Nat.shiftRight a n = a / 2 ^ n := Nat.shiftRight_eq_div_pow a n
  have hland (a n : ℕ) : Nat.land a (2 ^ n - 1) = a % 2 ^ n := by
    change a &&& (2 ^ n - 1) = a % 2 ^ n; exact Nat.and_two_pow_sub_one_eq_mod a n
  have hmul (a b : ℕ) : Nat.mul a b = a * b := rfl
  have hadd (a b : ℕ) : Nat.add a b = a + b := rfl
  have hsub (a b : ℕ) : Nat.sub a b = a - b := rfl
  have hdiv (a b : ℕ) : Nat.div a b = a / b := rfl
  unfold fastLogHi scaledLog
  simp only [Nat.log2_eq_log_two, hsh1, hsh9, hsh48, hshr, hsub, hland, hf, hmul, hadd, hdiv,
    ← logLower_two_one]
  rfl

theorem ryLogBounds (h : LogTableOK) {a b p : ℕ} (ha : 0 < a) (hap : a ≤ p) (hpb : p ≤ b) :
    (ryLogLo a : ℝ) ≤ (srScale : ℝ) * Real.log (p : ℝ) ∧
    (srScale : ℝ) * Real.log (p : ℝ) ≤ (ryLogHi b : ℝ) := by
  have h1 := scaledLogSound ha
  have h2 := scaledLogSound (ha.trans_le (hap.trans hpb))
  have hlog1 : Real.log (a : ℝ) ≤ Real.log (p : ℝ) :=
    Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast hap)
  have hlog2 : Real.log (p : ℝ) ≤ Real.log (b : ℝ) :=
    Real.log_le_log (by exact_mod_cast (ha.trans_le hap)) (by exact_mod_cast hpb)
  unfold ryLogLo ryLogHi
  rw [fastLogLo_eq h a, fastLogHi_eq h b]
  have hs1 : (scaledLog a).1 >>> srShift = (scaledLog a).1 / 2 ^ 20 := Nat.shiftRight_eq_div_pow _ _
  have hs2 : (scaledLog b).2 >>> srShift = (scaledLog b).2 / 2 ^ 20 := Nat.shiftRight_eq_div_pow _ _
  change (((scaledLog a).1 >>> srShift : ℕ) : ℝ) ≤ _ ∧ _ ≤ (((scaledLog b).2 >>> srShift + 1 : ℕ) : ℝ)
  rw [hs1, hs2]
  have hd1 := (castDivBounds (scaledLog a).1 (2 ^ 20) (by decide)).1
  have hd2 := (castDivBounds (scaledLog b).2 (2 ^ 20) (by decide)).2
  have hsc : (logScale : ℝ) = ((2 ^ 20 : ℕ) : ℝ) * (srScale : ℝ) := by norm_num [logScale, srScale]
  have h20 : (0 : ℝ) < ((2 ^ 20 : ℕ) : ℝ) := by norm_num
  have hsr : (0 : ℝ) ≤ (srScale : ℝ) := by positivity
  constructor
  · have := mul_le_mul_of_nonneg_left hlog1 hsr
    have hmul : (((scaledLog a).1 / 2 ^ 20 : ℕ) : ℝ) * ((2 ^ 20 : ℕ) : ℝ) ≤ (logScale : ℝ) * Real.log (a : ℝ) := by
      have : (((scaledLog a).1 / 2 ^ 20 : ℕ) : ℝ) * ((2 ^ 20 : ℕ) : ℝ) ≤ ((scaledLog a).1 : ℝ) := by
        exact (le_div_iff₀ h20).mp hd1
      exact this.trans h1.1
    rw [hsc] at hmul
    nlinarith
  · have := mul_le_mul_of_nonneg_left hlog2 hsr
    have hmul : (logScale : ℝ) * Real.log (b : ℝ) ≤ ((((scaledLog b).2 / 2 ^ 20 : ℕ) : ℝ) + 1) * ((2 ^ 20 : ℕ) : ℝ) := by
      have : ((scaledLog b).2 : ℝ) ≤ ((((scaledLog b).2 / 2 ^ 20 : ℕ) : ℝ) + 1) * ((2 ^ 20 : ℕ) : ℝ) := by
        exact (div_le_iff₀ h20).mp hd2
      exact h2.2.trans this
    rw [hsc] at hmul
    push_cast
    nlinarith

theorem knot_interp_1042 {q a sD bR0 rS1 bR1 rS2 bS0 sS1 bS1 sS2 : ℕ}
    (ht : LogTableOK) (hq : 0 < q) (hdiv : sD ∣ knotStep) (hs : 0 < sD)
    (hok : checkKnotBudget1042 q.totient sD bR0 rS1 bR1 rS2 bS0 sS1 bS1 sS2 = true)
    (hknots : ∀ jj ≤ sD * knotCount,
      |psiMod (knotSub sD jj) q a - (knotSub sD jj : ℝ) / (q.totient : ℝ)| ≤
        (bud2P bR0 rS1 bR1 rS2 (jj / sD) : ℝ) + 7800 + (bud2P bS0 sS1 bS1 sS2 (jj / sD) : ℝ)) :
    ∀ n : ℕ, 2000000000 ≤ n → n ≤ 9140000000 →
      |psiMod n q a - (n : ℝ) / (q.totient : ℝ)| + 25 ≤ (n : ℝ) / (1042 * Real.log (n : ℝ)) := by
  intro n hlo hhi
  have hbase : firstKnot ≤ n := (by decide : firstKnot ≤ 2000000000).trans hlo
  set step := knotStep / sD
  have hstep_pos : 0 < step := by
    have hs_le : sD ≤ knotStep := Nat.le_of_dvd (by decide) hdiv
    exact Nat.div_pos hs_le hs
  have hstep_mul : step * sD = knotStep := Nat.div_mul_cancel hdiv
  let jj := (n - firstKnot) / step
  have h1 : knotSub sD jj ≤ n := by
    unfold knotSub jj
    have hh := Nat.div_mul_le_self (n - firstKnot) step
    dsimp only [step] at hh ⊢
    rw [Nat.mul_comm] at hh; omega
  have h2 : n < knotSub sD (jj + 1) := by
    unfold knotSub jj
    have hh := Nat.div_add_mod (n - firstKnot) step
    have hr := Nat.mod_lt (n - firstKnot) hstep_pos
    dsimp only [step] at hh hr ⊢
    rw [Nat.mul_add, Nat.mul_one]; omega
  set j := jj / sD
  have hj_lt : j < knotCount := by
    have hkn : knot j ≤ n := by
      have hle : sD * j ≤ jj := Nat.mul_div_le jj sD
      have hk1 : knotSub sD (sD * j) ≤ knotSub sD jj := by
        unfold knotSub; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hle) _
      rw [knotSub_mul hdiv hs] at hk1
      exact hk1.trans h1
    by_contra hge
    have hge' : knotCount ≤ j := by omega
    have hkn' : knot knotCount ≤ knot j := by
      unfold knot; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hge') _
    have hbig : 9140000000 < knot knotCount := by decide
    omega
  have hjj_le : jj + 1 ≤ sD * knotCount := by
    have hlt1 : jj < sD * (j + 1) := by
      have := Nat.div_add_mod jj sD
      have := Nat.mod_lt jj hs
      dsimp only [j]; rw [Nat.mul_succ]; omega
    have hle2 : sD * (j + 1) ≤ sD * knotCount := Nat.mul_le_mul_left sD hj_lt
    omega
  have hj1_le : (jj + 1) / sD ≤ j + 1 := by
    have hlt1 : jj + 1 < sD * (j + 2) := by
      have := Nat.div_add_mod jj sD
      have := Nat.mod_lt jj hs
      have : 2 * sD = sD + sD := by ring
      dsimp only [j]; rw [Nat.mul_add]; omega
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hs).mpr (by rw [Nat.mul_comm]; exact hlt1))
  have hj1_cases : (jj + 1) / sD = j ∨ (jj + 1) / sD = j + 1 := by
    have hge : j ≤ (jj + 1) / sD := Nat.div_le_div_right (Nat.le_succ jj)
    omega
  have hy := abs_le.mp (hknots jj (by omega))
  have hz := abs_le.mp (hknots (jj + 1) hjj_le)
  have hloM := psiMod_mono q a h1
  have hhiM := psiMod_mono q a h2.le
  have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hnr : (knotSub sD jj : ℝ) ≤ n := by exact_mod_cast h1
  have hnx : (n : ℝ) ≤ knotSub sD (jj + 1) := by exact_mod_cast h2.le
  have hstepR : (knotSub sD (jj + 1) : ℝ) = (knotSub sD jj : ℝ) + (step : ℝ) := by
    have he : knotSub sD (jj + 1) = knotSub sD jj + step := by unfold knotSub step; ring
    exact_mod_cast he
  have hdiff1 : ((n : ℝ) - (knotSub sD jj : ℝ)) / (q.totient : ℝ) ≤ (step : ℝ) / (q.totient : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hphi_pos.le
  have hdiff2 : ((knotSub sD (jj + 1) : ℝ) - (n : ℝ)) / (q.totient : ℝ) ≤ (step : ℝ) / (q.totient : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hphi_pos.le
  set bR := Nat.max (bud2P bR0 rS1 bR1 rS2 j) (bud2P bR0 rS1 bR1 rS2 (j + 1))
  set bS := Nat.max (bud2P bS0 sS1 bS1 sS2 j) (bud2P bS0 sS1 bS1 sS2 (j + 1))
  have hbR0 : (bud2P bR0 rS1 bR1 rS2 j : ℝ) ≤ (bR : ℝ) := by exact_mod_cast Nat.le_max_left _ _
  have hbS0 : (bud2P bS0 sS1 bS1 sS2 j : ℝ) ≤ (bS : ℝ) := by exact_mod_cast Nat.le_max_left _ _
  have hbR1 : (bud2P bR0 rS1 bR1 rS2 ((jj + 1) / sD) : ℝ) ≤ (bR : ℝ) := by
    rcases hj1_cases with h | h <;> rw [h]
    · exact_mod_cast Nat.le_max_left _ _
    · exact_mod_cast Nat.le_max_right _ _
  have hbS1 : (bud2P bS0 sS1 bS1 sS2 ((jj + 1) / sD) : ℝ) ≤ (bS : ℝ) := by
    rcases hj1_cases with h | h <;> rw [h]
    · exact_mod_cast Nat.le_max_left _ _
    · exact_mod_cast Nat.le_max_right _ _
  have hbound : |psiMod n q a - (n : ℝ) / (q.totient : ℝ)| + 25 ≤
      (bR : ℝ) + 7800 + (bS : ℝ) + 25 + (step : ℝ) / (q.totient : ℝ) := by
    have eq1 : (knotSub sD (jj + 1) : ℝ) / (q.totient : ℝ) - (n : ℝ) / (q.totient : ℝ) =
        ((knotSub sD (jj + 1) : ℝ) - (n : ℝ)) / (q.totient : ℝ) := (sub_div ..).symm
    have eq2 : (n : ℝ) / (q.totient : ℝ) - (knotSub sD jj : ℝ) / (q.totient : ℝ) =
        ((n : ℝ) - (knotSub sD jj : ℝ)) / (q.totient : ℝ) := (sub_div ..).symm
    have habs : |psiMod n q a - (n : ℝ) / (q.totient : ℝ)| ≤
        (bR : ℝ) + 7800 + (bS : ℝ) + (step : ℝ) / (q.totient : ℝ) := by
      apply abs_le.mpr
      constructor <;> linarith
    linarith
  have hchk := natEvery_cover _ knotCount 0 hok j (Nat.zero_le _) (by simpa using hj_lt)
  unfold checkKnotBudget1042Step at hchk
  have hble : ((bR + 7800 + bS + 25) * q.totient + step) * 1042 * fastLogHi (knot (j + 1)) ≤
      knot j * q.totient * logScale := by
    have h' := Nat.ble_eq.mp hchk
    change ((bR + 7800 + bS + 25) * q.totient + step) * 1042 * fastLogHi (knot (j + 1)) ≤
      (knot j * q.totient) <<< 48 at h'
    rwa [Nat.shiftLeft_eq] at h'
  have hkn_le : knot j ≤ n := by
    have hle : sD * j ≤ jj := Nat.mul_div_le jj sD
    have hk1 : knotSub sD (sD * j) ≤ knotSub sD jj := by
      unfold knotSub; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hle) _
    rw [knotSub_mul hdiv hs] at hk1
    exact hk1.trans h1
  have hn_le_kn1 : n ≤ knot (j + 1) := by
    have hlt1 : jj + 1 ≤ sD * (j + 1) := by
      have := Nat.div_add_mod jj sD
      have := Nat.mod_lt jj hs
      dsimp only [j]; rw [Nat.mul_succ]; omega
    have hk2 : knotSub sD (jj + 1) ≤ knotSub sD (sD * (j + 1)) := by
      unfold knotSub; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hlt1) _
    rw [knotSub_mul hdiv hs] at hk2
    exact h2.le.trans hk2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog_le : (logScale : ℝ) * Real.log (n : ℝ) ≤ (fastLogHi (knot (j + 1)) : ℝ) := by
    have h1' : Real.log (n : ℝ) ≤ Real.log (knot (j + 1) : ℝ) :=
      Real.log_le_log hn_pos (by exact_mod_cast hn_le_kn1)
    have h2' := (scaledLogSound (by unfold knot firstKnot firstBlock knotStep; omega : 0 < knot (j + 1))).2
    rw [fastLogHi_eq ht]
    have hsc : (0 : ℝ) ≤ (logScale : ℝ) := by positivity
    exact (mul_le_mul_of_nonneg_left h1' hsc).trans h2'
  have hbleR : ((((bR : ℝ) + 7800 + (bS : ℝ) + 25) * (q.totient : ℝ) + (step : ℝ)) * 1042) *
      (fastLogHi (knot (j + 1)) : ℝ) ≤ (knot j : ℝ) * (q.totient : ℝ) * (logScale : ℝ) := by
    exact_mod_cast hble
  have hknR : (knot j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn_le
  have htarget : (bR : ℝ) + 7800 + (bS : ℝ) + 25 + (step : ℝ) / (q.totient : ℝ) ≤
      (n : ℝ) / (1042 * Real.log (n : ℝ)) := by
    have hscale_pos : (0 : ℝ) < (logScale : ℝ) := by unfold logScale; positivity
    rw [le_div_iff₀ (by positivity : 0 < 1042 * Real.log (n : ℝ))]
    have hmul1 : (((bR : ℝ) + 7800 + (bS : ℝ) + 25) * (q.totient : ℝ) + (step : ℝ)) *
        (1042 * Real.log (n : ℝ)) * (logScale : ℝ) ≤
        (n : ℝ) * (q.totient : ℝ) * (logScale : ℝ) := by
      have ha : (((bR : ℝ) + 7800 + (bS : ℝ) + 25) * (q.totient : ℝ) + (step : ℝ)) * 1042 ≥ 0 := by positivity
      calc (((bR : ℝ) + 7800 + (bS : ℝ) + 25) * (q.totient : ℝ) + (step : ℝ)) *
            (1042 * Real.log (n : ℝ)) * (logScale : ℝ)
          = ((((bR : ℝ) + 7800 + (bS : ℝ) + 25) * (q.totient : ℝ) + (step : ℝ)) * 1042) *
            ((logScale : ℝ) * Real.log (n : ℝ)) := by ring
        _ ≤ ((((bR : ℝ) + 7800 + (bS : ℝ) + 25) * (q.totient : ℝ) + (step : ℝ)) * 1042) *
            (fastLogHi (knot (j + 1)) : ℝ) := mul_le_mul_of_nonneg_left hlog_le ha
        _ ≤ (knot j : ℝ) * (q.totient : ℝ) * (logScale : ℝ) := hbleR
        _ ≤ (n : ℝ) * (q.totient : ℝ) * (logScale : ℝ) := by gcongr
    have hmul2 : (((bR : ℝ) + 7800 + (bS : ℝ) + 25) * (q.totient : ℝ) + (step : ℝ)) *
        (1042 * Real.log (n : ℝ)) ≤ (n : ℝ) * (q.totient : ℝ) :=
      le_of_mul_le_mul_right hmul1 hscale_pos
    have hmul3 : ((bR : ℝ) + 7800 + (bS : ℝ) + 25 + (step : ℝ) / (q.totient : ℝ)) *
        (1042 * Real.log (n : ℝ)) * (q.totient : ℝ) ≤ (n : ℝ) * (q.totient : ℝ) := by
      have heq : ((bR : ℝ) + 7800 + (bS : ℝ) + 25 + (step : ℝ) / (q.totient : ℝ)) *
          (1042 * Real.log (n : ℝ)) * (q.totient : ℝ) =
          (((bR : ℝ) + 7800 + (bS : ℝ) + 25) * (q.totient : ℝ) + (step : ℝ)) *
          (1042 * Real.log (n : ℝ)) := by field_simp [hphi_pos.ne']
      rw [heq]; exact hmul2
    exact le_of_mul_le_mul_right hmul3 hphi_pos
  exact hbound.trans htarget

theorem double_modulus_1042 {m a n : ℕ} (hm3 : 3 ≤ m) (hodd : Odd m)
    (ha : a < 2 * m) (hcop : a.Coprime (2 * m)) (hn1 : 1 ≤ n) (hnu : n ≤ upper)
    (hodd_bd : |psiMod n m (a % m) - (n : ℝ) / (m.totient : ℝ)| + 25 ≤
      (n : ℝ) / (1042 * Real.log (n : ℝ))) :
    |psiMod n (2 * m) a - (n : ℝ) / ((2 * m).totient : ℝ)| ≤
      (n : ℝ) / (1042 * Real.log (n : ℝ)) := by
  have hm_cop2 : Nat.Coprime 2 m := by
    rcases hodd with ⟨k, rfl⟩
    rw [Nat.coprime_two_left]; exact ⟨k, rfl⟩
  have hphi_eq : (2 * m).totient = m.totient := by
    rw [Nat.totient_mul hm_cop2, Nat.totient_two, one_mul]
  have ha_odd : a % 2 = 1 := by
    have h2 := Nat.Coprime.coprime_dvd_right (dvd_mul_right 2 m) hcop
    rw [Nat.coprime_two_right] at h2
    exact Nat.odd_iff.mp h2
  have hsub : residueRange n (2 * m) a ⊆ residueRange n m (a % m) := by
    intro k hk
    obtain ⟨hkn, hkm⟩ := mem_residueRange.mp hk
    apply mem_residueRange.mpr
    refine ⟨hkn, ?_⟩
    change k % m = (a % m) % m
    rw [Nat.mod_mod]
    have h1 : k % (2 * m) = a % (2 * m) := hkm
    have h2 : (k % (2 * m)) % m = k % m := Nat.mod_mod_of_dvd k (dvd_mul_left m 2)
    have h3 : (a % (2 * m)) % m = a % m := Nat.mod_mod_of_dvd a (dvd_mul_left m 2)
    rw [← h2, h1, h3]
  have hdiff_nonneg : 0 ≤ psiMod n m (a % m) - psiMod n (2 * m) a := by
    unfold psiMod
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => ArithmeticFunction.vonMangoldt k) hsub
      (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    linarith
  have hdiff_le : psiMod n m (a % m) - psiMod n (2 * m) a ≤ 24 := by
    unfold psiMod
    rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
    let E := (residueRange n m (a % m) \ residueRange n (2 * m) a).filter (fun k => IsPrimePow k)
    have heqE : ∑ k ∈ residueRange n m (a % m) \ residueRange n (2 * m) a, ArithmeticFunction.vonMangoldt k =
        ∑ k ∈ E, ArithmeticFunction.vonMangoldt k := by
      rw [show E = _ from rfl, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro k _
      by_cases h1 : IsPrimePow k
      · simp [h1]
      · simp [h1, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h1]
    rw [heqE]
    have hEsub : E ⊆ (Finset.Icc 1 (Nat.log 2 n)).image (fun j => 2 ^ j) := by
      intro k hk
      obtain ⟨hsd, hpp⟩ := Finset.mem_filter.mp hk
      obtain ⟨hmem1, hnot2⟩ := Finset.mem_sdiff.mp hsd
      obtain ⟨hkn, hkm⟩ := mem_residueRange.mp hmem1
      have hk_even : k % 2 = 0 := by
        by_contra hne
        have hk_odd : k % 2 = 1 := by omega
        apply hnot2
        apply mem_residueRange.mpr
        refine ⟨hkn, ?_⟩
        change k % (2 * m) = a % (2 * m)
        change k % m = (a % m) % m at hkm
        rw [Nat.mod_mod] at hkm
        have hdm1 := Nat.div_add_mod k m
        have hdm2 := Nat.div_add_mod a m
        have hm_odd : m % 2 = 1 := Nat.odd_iff.mp hodd
        have hq_par : (k / m) % 2 = (a / m) % 2 := by
          have hk2 : (m * (k / m) + k % m) % 2 = k % 2 := by rw [hdm1]
          have ha2 : (m * (a / m) + a % m) % 2 = a % 2 := by rw [hdm2]
          rw [Nat.add_mod, Nat.mul_mod, hm_odd, one_mul, Nat.mod_mod] at hk2 ha2
          rw [hkm] at hk2
          omega
        have hk_eq : k % (2 * m) = m * ((k / m) % 2) + k % m := by
          have h2 : k = m * (2 * (k / m / 2) + (k / m) % 2) + k % m := by
            rw [Nat.div_add_mod (k / m) 2, hdm1]
          have h3 : k = (m * ((k / m) % 2) + k % m) + 2 * m * (k / m / 2) := by linarith
          have hlt : m * ((k / m) % 2) + k % m < 2 * m := by
            have := Nat.mod_lt k (by omega : 0 < m)
            have : (k / m) % 2 ≤ 1 := by omega
            nlinarith
          have := Nat.add_mul_mod_self_left (m * ((k / m) % 2) + k % m) (2 * m) (k / m / 2)
          rw [← h3] at this
          rw [this, Nat.mod_eq_of_lt hlt]
        have ha_eq : a % (2 * m) = m * ((a / m) % 2) + a % m := by
          have h2 : a = m * (2 * (a / m / 2) + (a / m) % 2) + a % m := by
            rw [Nat.div_add_mod (a / m) 2, hdm2]
          have h3 : a = (m * ((a / m) % 2) + a % m) + 2 * m * (a / m / 2) := by linarith
          have hlt : m * ((a / m) % 2) + a % m < 2 * m := by
            have := Nat.mod_lt a (by omega : 0 < m)
            have : (a / m) % 2 ≤ 1 := by omega
            nlinarith
          have := Nat.add_mul_mod_self_left (m * ((a / m) % 2) + a % m) (2 * m) (a / m / 2)
          rw [← h3] at this
          rw [this, Nat.mod_eq_of_lt hlt]
        rw [hk_eq, ha_eq, hq_par, hkm]
      obtain ⟨p, j, hp, hj, rfl⟩ := (isPrimePow_nat_iff k).mp hpp
      have hp2 : p = 2 := by
        have h2d : 2 ∣ p ^ j := Nat.dvd_of_mod_eq_zero hk_even
        have h2p : 2 ∣ p := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2d
        exact ((Nat.dvd_prime hp).mp h2p).resolve_left (by decide) |>.symm
      subst hp2
      exact Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj, Nat.le_log_of_pow_le (by decide) hkn⟩, rfl⟩
    have hcard : E.card ≤ Nat.log 2 n := by
      simpa [Nat.card_Icc] using (Finset.card_le_card hEsub).trans Finset.card_image_le
    calc
      (∑ k ∈ E, ArithmeticFunction.vonMangoldt k) = ∑ _k ∈ E, Real.log (2 : ℝ) := by
        apply Finset.sum_congr rfl; intro k hk
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (hEsub hk)
        have hjpos : 0 < j := (Finset.mem_Icc.mp hj).1
        rw [ArithmeticFunction.vonMangoldt_apply_pow hjpos.ne', ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]; norm_num
      _ = (E.card : ℝ) * Real.log (2 : ℝ) := by simp [nsmul_eq_mul]
      _ ≤ (Nat.log 2 n : ℝ) * Real.log (2 : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.log_nonneg (by norm_num))
      _ = Real.log ((2 : ℝ) ^ Nat.log 2 n) := (Real.log_pow 2 _).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 (by omega))
      _ ≤ 24 := log_upper hn1 hnu
  rw [hphi_eq]
  have h1 := abs_le.mp (show |psiMod n m (a % m) - (n : ℝ) / (m.totient : ℝ)| ≤
    (n : ℝ) / (1042 * Real.log (n : ℝ)) - 25 by linarith)
  apply abs_le.mpr
  constructor <;> linarith

theorem real_of_nat_1042_low {q a : ℕ} {x : ℝ}
    (hq3 : 3 ≤ q) (ha : a.Coprime q)
    (hx1 : (2 * 10 ^ 9 : ℝ) ≤ x) (hx2 : x ≤ (9140000000 : ℝ))
    (hnat : ∀ a' < q, a'.Coprime q → ∀ n : ℕ, 2000000000 ≤ n → n ≤ 9140000000 →
      |psiMod n q a' - (n : ℝ) / (q.totient : ℝ)| ≤ (n : ℝ) / (1042 * Real.log (n : ℝ))) :
    |(∑ n ∈ Finset.range (Nat.floor x + 1),
        if n % q = a % q then ArithmeticFunction.vonMangoldt n else 0) - x / (q.totient : ℝ)| ≤
      (9600 : ℝ) / 10 ^ 7 * x / Real.log x := by
  have hq0 : 0 < q := by omega
  set n := Nat.floor x
  have hx_nn : 0 ≤ x := le_trans (by positivity) hx1
  have hn_le : (n : ℝ) ≤ x := Nat.floor_le hx_nn
  have hx_lt : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hn_lo : 2000000000 ≤ n := Nat.le_floor (by norm_num at hx1 ⊢; linarith)
  have hn_hi : n ≤ 9140000000 := Nat.floor_le_of_le hx2
  have hcop' : (a % q).Coprime q := by
    unfold Nat.Coprime at ha ⊢; rw [← Nat.gcd_rec, Nat.gcd_comm]; exact ha
  have hbn := hnat (a % q) (Nat.mod_lt a hq0) hcop' n hn_lo hn_hi
  have hpsi_eq : (∑ k ∈ Finset.range (n + 1),
      if k % q = a % q then ArithmeticFunction.vonMangoldt k else 0) = psiMod n q (a % q) := by
    unfold psiMod residueRange
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro k _
    change (if k % q = a % q then _ else _) = (if k % q = (a % q) % q then _ else _)
    rw [Nat.mod_mod]
  rw [hpsi_eq]
  have hphi_ge2 : (2 : ℝ) ≤ (q.totient : ℝ) := by
    have hq2 : 2 ≤ q.totient :=
      Nat.le_of_dvd (Nat.totient_pos.mpr hq0) (Nat.totient_even (by omega : 2 < q)).two_dvd
    exact_mod_cast hq2
  have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := by linarith
  have hdiff_x : |x / (q.totient : ℝ) - (n : ℝ) / (q.totient : ℝ)| ≤ 1 := by
    rw [← sub_div, abs_of_nonneg (div_nonneg (by linarith) hphi_pos.le)]
    rw [div_le_one hphi_pos]; linarith
  have htri : |psiMod n q (a % q) - x / (q.totient : ℝ)| ≤
      |psiMod n q (a % q) - (n : ℝ) / (q.totient : ℝ)| + |x / (q.totient : ℝ) - (n : ℝ) / (q.totient : ℝ)| := by
    have heq : psiMod n q (a % q) - x / (q.totient : ℝ) =
        (psiMod n q (a % q) - (n : ℝ) / (q.totient : ℝ)) - (x / (q.totient : ℝ) - (n : ℝ) / (q.totient : ℝ)) := by ring
    rw [heq]; exact abs_sub _ _
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le hn_pos hn_le
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith [show (1 : ℝ) < (n : ℝ) by exact_mod_cast (by omega : 1 < n)])
  have hlogn_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have he1 : Real.exp 1 ≤ (n : ℝ) :=
      le_trans (le_of_lt (Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 3)))
        (by exact_mod_cast (by omega : 3 ≤ n))
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) he1
  have hnx_ratio : (n : ℝ) / Real.log (n : ℝ) ≤ x / Real.log x := by
    rw [div_le_div_iff₀ hlogn_pos hlogx_pos]
    have hlog_step : Real.log x - Real.log (n : ℝ) ≤ (x - (n : ℝ)) / (n : ℝ) := by
      rw [← Real.log_div hx_pos.ne' hn_pos.ne']
      exact (Real.log_le_sub_one_of_pos (div_pos hx_pos hn_pos)).trans_eq (div_sub_one hn_pos.ne')
    have hmul : (n : ℝ) * (Real.log x - Real.log (n : ℝ)) ≤ x - (n : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hlog_step hn_pos.le
      rwa [mul_div_cancel₀ _ hn_pos.ne'] at h1
    have h2 : x - (n : ℝ) ≤ (x - (n : ℝ)) * Real.log (n : ℝ) :=
      le_mul_of_one_le_right (by linarith) hlogn_ge1
    linarith
  have hlogx_ub : Real.log x ≤ x / 3500000 := by
    set y := Real.sqrt (Real.sqrt (Real.sqrt x))
    have hy_nn : 0 ≤ y := Real.sqrt_nonneg _
    have hy_pos : 0 < y := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx_pos))
    have hy8 : y ^ 8 = x := by
      have h1 : y ^ 2 = Real.sqrt (Real.sqrt x) := Real.sq_sqrt (Real.sqrt_nonneg _)
      have h2 : Real.sqrt (Real.sqrt x) ^ 2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg _)
      have h3 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx_nn
      calc y ^ 8 = ((y ^ 2) ^ 2) ^ 2 := by ring
        _ = (Real.sqrt (Real.sqrt x) ^ 2) ^ 2 := by rw [h1]
        _ = Real.sqrt x ^ 2 := by rw [h2]
        _ = x := h3
    have hlog_y : Real.log x ≤ 8 * y := by
      have h1 : Real.log x = 8 * Real.log y := by
        conv_lhs => rw [← hy8, Real.log_pow]
        norm_num
      have h2 : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hy_pos
      linarith
    have hy_ge14 : (14 : ℝ) ≤ y := by
      have hx_ge : (14 : ℝ) ^ 8 ≤ x := by
        have : (2 * 10 ^ 9 : ℝ) ≤ x := hx1
        linarith [show (14 : ℝ) ^ 8 ≤ 2 * 10 ^ 9 by norm_num]
      by_contra hlt
      push Not at hlt
      have : y ^ 8 < (14 : ℝ) ^ 8 := pow_lt_pow_left₀ hlt hy_nn (by decide : 8 ≠ 0)
      linarith
    have hpow7 : (14 : ℝ) ^ 7 * y ≤ x := by
      have h7 : (14 : ℝ) ^ 7 ≤ y ^ 7 := pow_le_pow_left₀ (by norm_num) hy_ge14 7
      have := mul_le_mul_of_nonneg_right h7 hy_nn
      linarith [show y ^ 7 * y = x by rw [← pow_succ, hy8]]
    have hc : (8 : ℝ) * 3500000 ≤ (14 : ℝ) ^ 7 := by norm_num
    have h8y : 8 * 3500000 * y ≤ x := by
      have := mul_le_mul_of_nonneg_right hc hy_nn
      linarith
    linarith
  have hgap : (1 : ℝ) ≤ ((9600 : ℝ) / 10 ^ 7 - 1 / 1042) * x / Real.log x := by
    rw [le_div_iff₀ hlogx_pos]
    have hcoeff : (1 : ℝ) / 3500000 ≤ (9600 : ℝ) / 10 ^ 7 - 1 / 1042 := by norm_num
    have := mul_le_mul_of_nonneg_right hcoeff hx_nn
    linarith
  have h1042 : (n : ℝ) / (1042 * Real.log (n : ℝ)) ≤ x / (1042 * Real.log x) := by
    have h1 : (n : ℝ) / (1042 * Real.log (n : ℝ)) = (1 / 1042) * ((n : ℝ) / Real.log (n : ℝ)) := by ring
    have h2 : x / (1042 * Real.log x) = (1 / 1042) * (x / Real.log x) := by ring
    rw [h1, h2]; exact mul_le_mul_of_nonneg_left hnx_ratio (by norm_num)
  have hsum : x / (1042 * Real.log x) + ((9600 : ℝ) / 10 ^ 7 - 1 / 1042) * x / Real.log x =
      (9600 : ℝ) / 10 ^ 7 * x / Real.log x := by ring
  linarith

theorem repK_zero (x s : ℕ) : repK 0 x s = x := rfl
theorem repK_succ (k x s : ℕ) : repK (k + 1) x s = repK k (x ||| (x <<< s)) (s + s) := rfl

theorem testBit_repK (k : ℕ) : ∀ x s i : ℕ,
    (repK k x s).testBit i = true ↔ ∃ t < 2 ^ k, s * t ≤ i ∧ x.testBit (i - s * t) = true := by
  induction k with
  | zero =>
    intro x s i; simp only [repK_zero, pow_zero, Nat.lt_one_iff]
    constructor
    · intro h; exact ⟨0, rfl, by simp, by simpa using h⟩
    · rintro ⟨t, rfl, -, h⟩; simpa using h
  | succ k ih =>
    intro x s i; rw [repK_succ, ih]
    constructor
    · rintro ⟨t, ht, hle, hb⟩
      have e1 : (s + s) * t = 2 * (s * t) := by ring
      rw [e1] at hle hb
      rw [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff] at hb
      rcases hb with hb | ⟨hs, hb⟩
      · refine ⟨2 * t, by rw [pow_succ]; omega, ?_, ?_⟩
        · rw [show s * (2 * t) = 2 * (s * t) by ring]; exact hle
        · rw [show s * (2 * t) = 2 * (s * t) by ring]; exact hb
      · refine ⟨2 * t + 1, by rw [pow_succ]; omega, ?_, ?_⟩
        · rw [show s * (2 * t + 1) = 2 * (s * t) + s by ring]; omega
        · rw [show s * (2 * t + 1) = 2 * (s * t) + s by ring,
            show i - (2 * (s * t) + s) = i - 2 * (s * t) - s by omega]; exact hb
    · rintro ⟨t, ht, hle, hb⟩
      rcases Nat.even_or_odd' t with ⟨u, rfl | rfl⟩
      · refine ⟨u, by rw [pow_succ] at ht; omega, ?_, ?_⟩
        · rw [show (s + s) * u = s * (2 * u) by ring]; exact hle
        · rw [Nat.testBit_or, show (s + s) * u = s * (2 * u) by ring, hb, Bool.true_or]
      · refine ⟨u, by rw [pow_succ] at ht; omega, ?_, ?_⟩
        · rw [show (s + s) * u = 2 * (s * u) by ring]
          rw [show s * (2 * u + 1) = 2 * (s * u) + s by ring] at hle; omega
        · rw [show s * (2 * u + 1) = 2 * (s * u) + s by ring] at hle hb
          rw [Nat.testBit_or, Nat.testBit_shiftLeft, show (s + s) * u = 2 * (s * u) by ring]
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff]
          right; refine ⟨by omega, ?_⟩
          rw [show i - 2 * (s * u) - s = i - (2 * (s * u) + s) by omega]; exact hb

theorem repK_one_testBit {k d i : ℕ} (hd : 0 < d) :
    (repK k 1 d).testBit i = true ↔ i / d < 2 ^ k ∧ i % d = 0 := by
  rw [testBit_repK]
  constructor
  · rintro ⟨t, ht, hle, hbit⟩
    have h0 : i - d * t = 0 := by
      have : (1 : ℕ).testBit (i - d * t) = decide (0 = i - d * t) := by
        simpa [pow_zero] using (Nat.testBit_two_pow (n := 0) (m := i - d * t))
      rw [this, decide_eq_true_iff] at hbit; omega
    have ei : i = d * t := by omega
    rw [ei, Nat.mul_div_right _ hd, Nat.mul_mod_right]
    exact ⟨ht, rfl⟩
  · rintro ⟨hlt, hmod⟩
    refine ⟨i / d, hlt, Nat.mul_div_le i d, ?_⟩
    have ei : i - d * (i / d) = 0 := by have := Nat.div_add_mod i d; omega
    rw [ei]; rfl

theorem pat2K_testBit {Lp d i : ℕ} (hd : 0 < d) (hi : i < Lp) :
    (pat2K Lp d).testBit i = true ↔ i % d = 0 := by
  unfold pat2K
  set n := Lp / d + 1 with hn
  set k := Nat.log2 n with hk
  have hn0 : n ≠ 0 := by rw [hn]; exact Nat.succ_ne_zero _
  have hk1 : 2 ^ k ≤ n := Nat.log2_self_le hn0
  have hk2 : n < 2 ^ (k + 1) := Nat.lt_log2_self
  have hk2' : n < 2 * 2 ^ k := by rw [pow_succ] at hk2; omega
  change ((repK k 1 d) ||| ((repK k 1 d) <<< ((n - 1 <<< k) * d))).testBit i = true ↔ _
  rw [Nat.one_shiftLeft k, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_iff, repK_one_testBit hd, repK_one_testBit hd]
  have hq : i / d ≤ n - 1 := by
    have : i / d ≤ Lp / d := Nat.div_le_div_right hi.le
    omega
  constructor
  · rintro (⟨-, h⟩ | ⟨hge, -, h⟩)
    · exact h
    · have e : i = (i - (n - 2 ^ k) * d) + d * (n - 2 ^ k) := by
        have := Nat.mul_comm (n - 2 ^ k) d; omega
      rw [e, Nat.add_mul_mod_self_left]; exact h
  · intro h
    by_cases hlt : i / d < 2 ^ k
    · exact Or.inl ⟨hlt, h⟩
    · right
      have hge' : (n - 2 ^ k) * d ≤ i := by
        have h1' : n - 2 ^ k ≤ i / d := by omega
        calc (n - 2 ^ k) * d ≤ (i / d) * d := Nat.mul_le_mul_right _ h1'
          _ ≤ i := Nat.div_mul_le_self i d
      have e : i = (i - (n - 2 ^ k) * d) + d * (n - 2 ^ k) := by
        have := Nat.mul_comm (n - 2 ^ k) d; omega
      refine ⟨hge', ?_, ?_⟩
      · have hdiv : i / d = (i - (n - 2 ^ k) * d) / d + (n - 2 ^ k) := by
          conv_lhs => rw [e]
          rw [Nat.add_mul_div_left _ _ hd]
        omega
      · have hmod : i % d = (i - (n - 2 ^ k) * d) % d := by
          conv_lhs => rw [e]
          rw [Nat.add_mul_mod_self_left]
        rw [← hmod]; exact h

set_option maxRecDepth 20000 in
private def seeds_checkedBox : PLift (seeds2160.all seedOk = true) := ⟨by decide +kernel⟩

theorem seeds_checked : seeds2160.all seedOk = true := seeds_checkedBox.down

set_option maxRecDepth 20000 in
private def seeds_primesBox : PLift ((seeds2160.map Prod.fst ==
    (List.range (cutoff + 1)).filter (fun p => Nat.ble 5 p && fastPrime p)) = true) :=
  ⟨by decide +kernel⟩

theorem seeds_primes : seeds2160.map Prod.fst =
    (List.range (cutoff + 1)).filter (fun p => Nat.ble 5 p && fastPrime p) :=
  eq_of_beq seeds_primesBox.down

theorem seed_valid {e : ℕ × ℕ × ℕ} (h : e ∈ seeds2160) :
    e.1.Prime ∧ 5 ≤ e.1 ∧ e.1 ≤ cutoff ∧ e.2.1 < e.1 ∧ e.2.2 < e.1 ∧
      e.1 ∣ 6 * e.2.1 + 1 ∧ e.1 ∣ 6 * e.2.2 + 5 := by
  have hp : e.1 ∈ seeds2160.map Prod.fst := List.mem_map.mpr ⟨e, h, rfl⟩
  rw [seeds_primes] at hp
  have hp1 := List.mem_filter.mp hp
  have hp' := (fastPrime_iff (Nat.le_of_lt_succ (List.mem_range.mp hp1.1))).mp
    (Bool.and_eq_true_iff.mp hp1.2).2
  have hw := List.all_eq_true.mp seeds_checked e h
  simp only [seedOk, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at hw
  rcases hw with ⟨⟨⟨⟨⟨h5, hc⟩, h1⟩, h2⟩, h3⟩, h4⟩
  exact ⟨hp', h5, hc, h1, h2, Nat.dvd_of_mod_eq_zero h3, Nat.dvd_of_mod_eq_zero h4⟩

theorem seed_complete {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hc : p ≤ cutoff) :
    ∃ e ∈ seeds2160, e.1 = p := by
  apply List.mem_map.mp
  rw [seeds_primes]
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le hc),
    Bool.and_eq_true_iff.mpr ⟨(by simpa only [Nat.ble_eq] using h5), (fastPrime_iff hc).mpr hp⟩⟩

theorem prime_coprime_six {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : p.Coprime 6 := by
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  have hm := Nat.le_of_dvd (by decide : 0 < 6) h
  have he : p = 5 ∨ p = 6 := by omega
  rcases he with rfl | rfl
  · exact (by decide : ¬(5 : ℕ) ∣ 6) h
  · exact (by decide : ¬Nat.Prime 6) hp

theorem branch_dvd_iff {p o b j r : ℕ} (hp : 0 < p) (hcop : p.Coprime 6)
    (ho : o < p) (hdvd : p ∣ 6 * o + r) :
    p ∣ 6 * (b + j) + r ↔ (j + (Nat.mod b p + (p - o)) % p) % p = 0 := by
  have hsh : (j + (b % p + (p - o)) % p) % p = (b + j + (p - o)) % p := by
    rw [Nat.add_mod j, Nat.mod_mod, ← Nat.add_mod]
    rw [show j + (b % p + (p - o)) = b % p + (j + (p - o)) by omega]
    rw [Nat.add_mod (b % p), Nat.mod_mod, ← Nat.add_mod]
    congr 1; omega
  change p ∣ 6 * (b + j) + r ↔ (j + (b % p + (p - o)) % p) % p = 0
  rw [hsh]
  have heq : (b + j + (p - o)) % p = 0 ↔ (b + j) % p = o := by
    have hlt := Nat.mod_lt (b + j) hp
    have hmod : (b + j + (p - o)) % p = ((b + j) % p + (p - o)) % p := by
      simp only [Nat.add_mod, Nat.mod_mod]
    rw [hmod]
    constructor
    · intro h0
      have hd := Nat.dvd_of_mod_eq_zero h0
      rcases hd with ⟨k, hk⟩
      have hpo : p - o ≤ p := Nat.sub_le p o
      have hk0 : k ≠ 0 := by rintro rfl; omega
      have hk2 : k < 2 := by
        by_contra! h2
        have hpk : 2 * p ≤ p * k := by
          calc 2 * p = p * 2 := Nat.mul_comm 2 p
            _ ≤ p * k := Nat.mul_le_mul_left p h2
        omega
      have hk1 : k = 1 := by omega
      subst hk1; omega
    · intro hEq
      rw [hEq, show o + (p - o) = p by omega, Nat.mod_self]
  rw [heq]
  have h1 : 6 * (b + j) + r = 6 * ((b + j) % p) + r + p * (6 * ((b + j) / p)) := by
    have := Nat.div_add_mod (b + j) p; linarith
  have hred : p ∣ 6 * (b + j) + r ↔ p ∣ 6 * ((b + j) % p) + r := by
    rw [h1]; exact (Nat.dvd_add_iff_left (Dvd.intro _ rfl)).symm
  rw [hred]
  set u := (b + j) % p
  have hu : u < p := Nat.mod_lt _ hp
  constructor
  · intro hdu
    rcases le_total u o with hle | hle
    · have hsub : 6 * o + r = 6 * u + r + 6 * (o - u) := by omega
      have h6 : p ∣ 6 * (o - u) := by rw [hsub] at hdvd; exact (Nat.dvd_add_right hdu).mp hdvd
      have h0 : o - u = 0 := Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_left h6) (by omega)
      omega
    · have hsub : 6 * u + r = 6 * o + r + 6 * (u - o) := by omega
      have h6 : p ∣ 6 * (u - o) := by rw [hsub] at hdu; exact (Nat.dvd_add_right hdvd).mp hdu
      have h0 : u - o = 0 := Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_left h6) (by omega)
      omega
  · intro hEq; rw [hEq]; exact hdvd

noncomputable def rawMark (L b r : ℕ) (seeds : List (ℕ × ℕ × ℕ)) (acc : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun a => a)
    (fun e _ ih a =>
      let p := e.1
      let o := if r = 1 then e.2.1 else e.2.2
      let sh := Nat.mod (Nat.add (Nat.mod b p) (Nat.sub p o)) p
      ih (Nat.lor a (Nat.shiftRight (pat2K (Nat.add L p) p) sh))) seeds acc

theorem rawMark_testBit {L b r j : ℕ} (hr : r = 1 ∨ r = 5) (hj : j < L)
    (seeds : List (ℕ × ℕ × ℕ)) (hsub : ∀ e ∈ seeds, e ∈ seeds2160) :
    ∀ acc : ℕ, (rawMark L b r seeds acc).testBit j = true ↔
      acc.testBit j = true ∨ ∃ e ∈ seeds, e.1 ∣ 6 * (b + j) + r := by
  induction seeds with
  | nil => intro acc; simp [rawMark]
  | cons e rest ih =>
    intro acc
    have heMem : e ∈ seeds2160 := hsub e (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, x ∈ seeds2160 := fun x hx => hsub x (List.mem_cons_of_mem _ hx)
    obtain ⟨hp, h5, -, ho1, ho5, hd1, hd5⟩ := seed_valid heMem
    have hcop := prime_coprime_six hp h5
    set o := if r = 1 then e.2.1 else e.2.2
    set sh := Nat.mod (Nat.add (Nat.mod b e.1) (Nat.sub e.1 o)) e.1
    change (rawMark L b r rest (acc ||| (pat2K (L + e.1) e.1 >>> sh))).testBit j = true ↔ _
    rw [ih hrest]
    have ho : o < e.1 := by rcases hr with rfl | rfl <;> simpa [o] using (by first | exact ho1 | exact ho5)
    have hd : e.1 ∣ 6 * o + r := by rcases hr with rfl | rfl <;> simpa [o] using (by first | exact hd1 | exact hd5)
    have hshlt : sh < e.1 := Nat.mod_lt _ hp.pos
    have hbit : (pat2K (L + e.1) e.1 >>> sh).testBit j = true ↔ e.1 ∣ 6 * (b + j) + r := by
      rw [Nat.testBit_shiftRight, Nat.add_comm sh j, pat2K_testBit hp.pos (by omega)]
      exact (branch_dvd_iff hp.pos hcop ho hd).symm
    rw [Nat.testBit_or, Bool.or_eq_true, hbit]
    constructor
    · rintro ((ha | hcur) | ⟨x, hx, hdx⟩)
      · exact Or.inl ha
      · exact Or.inr ⟨e, List.mem_cons_self .., hcur⟩
      · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, hdx⟩
    · rintro (ha | ⟨x, hx, hdx⟩)
      · exact Or.inl (Or.inl ha)
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact Or.inl (Or.inr hdx)
        · exact Or.inr ⟨x, hx', hdx⟩

theorem markFourGo_eq {α : Sort u} (L b0 b1 b2 b3 : ℕ)
    (k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → α) :
    ∀ (s : List (ℕ × ℕ × ℕ)) (c10 c11 c12 c13 c50 c51 c52 c53 : ℕ),
      markFourGo L b0 b1 b2 b3 k s c10 c11 c12 c13 c50 c51 c52 c53 =
        k (rawMark L b0 1 s c10) (rawMark L b1 1 s c11)
          (rawMark L b2 1 s c12) (rawMark L b3 1 s c13)
          (rawMark L b0 5 s c50) (rawMark L b1 5 s c51)
          (rawMark L b2 5 s c52) (rawMark L b3 5 s c53) := by
  intro s
  induction s with
  | nil => intros; rfl
  | cons e rest ih =>
    intro c10 c11 c12 c13 c50 c51 c52 c53
    change (let p := e.1; let po1 := Nat.sub p e.2.1; let po5 := Nat.sub p e.2.2
      forceNat (pat2K (Nat.add L p) p) fun st =>
      let r0 := Nat.mod b0 p; let r1 := Nat.mod b1 p; let r2 := Nat.mod b2 p; let r3 := Nat.mod b3 p
      forceNat (Nat.lor c10 (Nat.shiftRight st (Nat.mod (Nat.add r0 po1) p))) fun c10' =>
      forceNat (Nat.lor c11 (Nat.shiftRight st (Nat.mod (Nat.add r1 po1) p))) fun c11' =>
      forceNat (Nat.lor c12 (Nat.shiftRight st (Nat.mod (Nat.add r2 po1) p))) fun c12' =>
      forceNat (Nat.lor c13 (Nat.shiftRight st (Nat.mod (Nat.add r3 po1) p))) fun c13' =>
      forceNat (Nat.lor c50 (Nat.shiftRight st (Nat.mod (Nat.add r0 po5) p))) fun c50' =>
      forceNat (Nat.lor c51 (Nat.shiftRight st (Nat.mod (Nat.add r1 po5) p))) fun c51' =>
      forceNat (Nat.lor c52 (Nat.shiftRight st (Nat.mod (Nat.add r2 po5) p))) fun c52' =>
      forceNat (Nat.lor c53 (Nat.shiftRight st (Nat.mod (Nat.add r3 po5) p))) fun c53' =>
      brk (markFourGo L b0 b1 b2 b3 k rest c10' c11' c12' c13' c50' c51' c52' c53')) = _
    simp only [forceNat_eq, brk_eq]
    rw [ih]
    rfl

theorem markFour2Branch_eq {α : Sort u} (L b0 : ℕ) (seeds : List (ℕ × ℕ × ℕ))
    (k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → α) :
    markFour2Branch L b0 seeds k =
      k (rawMark L b0 1 seeds 0)
        (rawMark L (b0 + L) 1 seeds 0)
        (rawMark L (b0 + L + L) 1 seeds 0)
        (rawMark L (b0 + L + L + L) 1 seeds 0)
        (rawMark L b0 5 seeds 0)
        (rawMark L (b0 + L) 5 seeds 0)
        (rawMark L (b0 + L + L) 5 seeds 0)
        (rawMark L (b0 + L + L + L) 5 seeds 0) :=
  markFourGo_eq L b0 (b0 + L) (b0 + L + L) (b0 + L + L + L) k seeds 0 0 0 0 0 0 0 0

theorem markOneGo_eq {α : Sort u} (L b0 : ℕ) (k : ℕ → ℕ → α) :
    ∀ (s : List (ℕ × ℕ × ℕ)) (c1 c5 : ℕ),
      markOneGo L b0 k s c1 c5 = k (rawMark L b0 1 s c1) (rawMark L b0 5 s c5) := by
  intro s
  induction s with
  | nil => intros; rfl
  | cons e rest ih =>
    intro c1 c5
    change (let p := e.1; let po1 := Nat.sub p e.2.1; let po5 := Nat.sub p e.2.2
      forceNat (pat2K (Nat.add L p) p) fun st =>
      let r0 := Nat.mod b0 p
      forceNat (Nat.lor c1 (Nat.shiftRight st (Nat.mod (Nat.add r0 po1) p))) fun c1' =>
      forceNat (Nat.lor c5 (Nat.shiftRight st (Nat.mod (Nat.add r0 po5) p))) fun c5' =>
      brk (markOneGo L b0 k rest c1' c5')) = _
    simp only [forceNat_eq, brk_eq]
    rw [ih]
    rfl

theorem markOne2Branch_eq {α : Sort u} (L b0 : ℕ) (seeds : List (ℕ × ℕ × ℕ))
    (k : ℕ → ℕ → α) :
    markOne2Branch L b0 seeds k = k (rawMark L b0 1 seeds 0) (rawMark L b0 5 seeds 0) :=
  markOneGo_eq L b0 k seeds 0 0

theorem rough_branch_iff {k r : ℕ} (hr : r = 1 ∨ r = 5) (hgt : cutoff < 6 * k + r) :
    cutoff < (6 * k + r).minFac ↔ ∀ e ∈ seeds2160, ¬(e.1 ∣ 6 * k + r) := by
  constructor
  · intro hmin e he hd
    obtain ⟨hp, -, hc, -⟩ := seed_valid he
    have := Nat.minFac_le_of_dvd hp.two_le hd
    omega
  · intro hno
    have hne1 : 6 * k + r ≠ 1 := by change 2160 < 6 * k + r at hgt; omega
    have hmp := Nat.minFac_prime hne1
    have hmd := Nat.minFac_dvd (6 * k + r)
    have h5 : 5 ≤ (6 * k + r).minFac := by
      have h2 := hmp.two_le
      by_contra! hlt
      have hcases : (6 * k + r).minFac = 2 ∨ (6 * k + r).minFac = 3 ∨ (6 * k + r).minFac = 4 := by omega
      rcases hcases with h | h | h
      · rw [h] at hmd; rcases hr with rfl | rfl <;> omega
      · rw [h] at hmd; rcases hr with rfl | rfl <;> omega
      · rw [h] at hmp; exact (by decide : ¬Nat.Prime 4) hmp
    by_contra! hle
    obtain ⟨e, he, heq⟩ := seed_complete hmp h5 hle
    rw [← heq] at hmd
    exact hno e he hmd

theorem extractSurv_lt (comp start len : ℕ) : extractSurv comp start len < 2 ^ len := by
  unfold extractSurv
  change ((1 <<< len) - 1) ^^^ ((comp >>> start) &&& ((1 <<< len) - 1)) < 2 ^ len
  rw [Nat.one_shiftLeft]
  have h1 : 2 ^ len - 1 < 2 ^ len := Nat.sub_lt (Nat.two_pow_pos len) Nat.one_pos
  have h2 : (comp >>> start) &&& (2 ^ len - 1) < 2 ^ len := by
    rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos len)
  exact Nat.xor_lt_two_pow h1 h2

theorem extractSurv_testBit {L b r start len j : ℕ}
    (hr : r = 1 ∨ r = 5) (hj : j < len) (hwin : start + len ≤ L) :
    (extractSurv (rawMark L b r seeds2160 0) start len).testBit j = true ↔
      ∀ e ∈ seeds2160, ¬(e.1 ∣ 6 * (b + start + j) + r) := by
  unfold extractSurv
  change (((1 <<< len) - 1) ^^^ (((rawMark L b r seeds2160 0) >>> start) &&& ((1 <<< len) - 1))).testBit j = true ↔ _
  rw [Nat.one_shiftLeft, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
    decide_eq_true hj, Bool.and_true, Bool.true_xor, Bool.not_eq_true', Bool.eq_false_iff,
    Nat.testBit_shiftRight]
  have hraw := rawMark_testBit (L := L) (b := b) hr (show start + j < L by omega) seeds2160 (fun _ h => h) 0
  rw [ne_eq, hraw]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, not_exists, not_and, Nat.add_assoc]

def slotSum (w n : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ r ∈ Finset.range n, f r * 2 ^ (w * r)

theorem slotSumPure_eq (w n : ℕ) (f : ℕ → ℕ) : slotSumPure w n f = slotSum w n f := by
  induction n with
  | zero => simp [slotSumPure, slotSum]
  | succ n ih =>
    change slotSumPure w n f + (f n <<< (w * n)) = _
    rw [ih, Nat.shiftLeft_eq]; unfold slotSum; rw [Finset.sum_range_succ]

theorem simdH64_eq_slotSum (d : ℕ) : simdH64 d = slotSum 64 d (fun _ => 2 ^ 63) := by
  unfold simdH64
  rw [slotSumPure_eq]
  rfl

theorem slotSum_zero (w n : ℕ) : slotSum w n (fun _ => 0) = 0 := by
  simp [slotSum]

theorem slotSum_congr {w n : ℕ} {f g : ℕ → ℕ} (h : ∀ r < n, f r = g r) :
    slotSum w n f = slotSum w n g :=
  Finset.sum_congr rfl fun r hr => by rw [h r (Finset.mem_range.mp hr)]

theorem slotSum_add (w n : ℕ) (f g : ℕ → ℕ) :
    slotSum w n f + slotSum w n g = slotSum w n (fun r => f r + g r) := by
  unfold slotSum; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => (Nat.add_mul ..).symm

theorem slotSum_mul (w n c : ℕ) (f : ℕ → ℕ) :
    slotSum w n f * c = slotSum w n (fun r => f r * c) := by
  unfold slotSum; rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem slotSum_lt {w n : ℕ} {f : ℕ → ℕ} (hf : ∀ r < n, f r < 2 ^ w) :
    slotSum w n f < 2 ^ (w * n) := by
  induction n with
  | zero => simp [slotSum]
  | succ n ih =>
    unfold slotSum at ih ⊢
    rw [Finset.sum_range_succ]
    have h1 := ih (fun r hr => hf r (Nat.lt_succ_of_lt hr))
    have h2 : f n ≤ 2 ^ w - 1 := Nat.le_sub_one_of_lt (hf n (Nat.lt_succ_self n))
    have h3 : f n * 2 ^ (w * n) ≤ (2 ^ w - 1) * 2 ^ (w * n) := Nat.mul_le_mul_right _ h2
    have h4 : (2 ^ w - 1) * 2 ^ (w * n) + 2 ^ (w * n) = 2 ^ (w * (n + 1)) := by
      rw [Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel
        (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos w)), ← pow_add, Nat.mul_succ, Nat.add_comm]
    omega

theorem slotSum_lt_sub_one {w n : ℕ} {f : ℕ → ℕ} (hn : 0 < n)
    (hf : ∀ r < n, f r < 2 ^ w - 1) :
    slotSum w n f < 2 ^ (w * n) - 1 := by
  have h2 : ∀ r < n, f r < 2 ^ w := fun r hr => by have := hf r hr; omega
  have hlt : slotSum w n (fun r => if r = 0 then f 0 + 1 else f r) < 2 ^ (w * n) := by
    apply slotSum_lt
    intro r hr; split
    · rename_i h0; subst h0; have := hf 0 hn; omega
    · exact h2 r hr
  have hsum : slotSum w n (fun r => if r = 0 then f 0 + 1 else f r) = slotSum w n f + 1 := by
    unfold slotSum
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hn),
      ← Finset.add_sum_erase _ (fun r => f r * 2 ^ (w * r)) (Finset.mem_range.mpr hn)]
    have hrest : ∑ x ∈ (Finset.range n).erase 0, (if x = 0 then f 0 + 1 else f x) * 2 ^ (w * x) =
        ∑ x ∈ (Finset.range n).erase 0, f x * 2 ^ (w * x) := by
      apply Finset.sum_congr rfl; intro x hx
      rw [ite_eq_right (Finset.mem_erase.mp hx).1]
    rw [hrest]; simp only [ite_true, Nat.mul_zero, pow_zero, Nat.mul_one]; omega
  omega

theorem slotSum_testBit {w n i : ℕ} {f : ℕ → ℕ} (hw : 0 < w)
    (hf : ∀ r < n, f r < 2 ^ w) :
    (slotSum w n f).testBit i = true ↔
      i / w < n ∧ (f (i / w)).testBit (i % w) = true := by
  induction n generalizing i with
  | zero => simp [slotSum]
  | succ n ih =>
    unfold slotSum at ih ⊢
    rw [Finset.sum_range_succ]
    have hlt : ∑ r ∈ Finset.range n, f r * 2 ^ (w * r) < 2 ^ (w * n) :=
      slotSum_lt (fun r hr => hf r (Nat.lt_succ_of_lt hr))
    rw [Nat.add_comm, Nat.mul_comm (f n), Nat.testBit_two_pow_mul_add _ hlt]
    by_cases hi : i < w * n
    · have hdiv : i / w < n := (Nat.div_lt_iff_lt_mul hw).mpr (by rw [Nat.mul_comm]; exact hi)
      rw [ite_eq_left hi, ih (fun r hr => hf r (Nat.lt_succ_of_lt hr))]
      exact ⟨fun h => ⟨Nat.lt_succ_of_lt h.1, h.2⟩, fun h => ⟨hdiv, h.2⟩⟩
    · rw [ite_eq_right hi]
      have hge : n ≤ i / w := (Nat.le_div_iff_mul_le hw).mpr (by rw [Nat.mul_comm]; omega)
      by_cases hlt1 : i < w * (n + 1)
      · have hdiv : i / w = n := by
          have : i / w < n + 1 := (Nat.div_lt_iff_lt_mul hw).mpr (by rw [Nat.mul_comm]; exact hlt1)
          omega
        have hsub : i - w * n = i % w := by
          have := Nat.div_add_mod i w; rw [hdiv] at this; omega
        rw [hdiv, hsub]
        exact ⟨fun h => ⟨Nat.lt_succ_self n, h⟩, fun h => h.2⟩
      · have hge1 : n + 1 ≤ i / w := (Nat.le_div_iff_mul_le hw).mpr (by rw [Nat.mul_comm]; omega)
        have hbitf : (f n).testBit (i - w * n) = false :=
          Nat.testBit_lt_two_pow ((hf n (Nat.lt_succ_self n)).trans_le
            (Nat.pow_le_pow_right (by decide) (show w ≤ i - w * n by rw [Nat.mul_succ] at hlt1; omega)))
        rw [hbitf]; simp [show ¬(i / w < n + 1) by omega]

theorem two_pow_mod_sub_one (a b : ℕ) :
    2 ^ (a * b) % (2 ^ a - 1) = 1 % (2 ^ a - 1) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, pow_add, Nat.mul_mod, ih]
    have ha : 2 ^ a % (2 ^ a - 1) = 1 % (2 ^ a - 1) := by
      have hpos : 1 ≤ 2 ^ a := Nat.one_le_two_pow
      conv_lhs => arg 1; rw [show 2 ^ a = 1 + (2 ^ a - 1) by omega]
      rw [Nat.add_mod_right]
    rw [ha, ← Nat.mul_mod, Nat.mul_one]

theorem sum_modEq {ι : Type*} (s : Finset ι) (m : ℕ) (f g : ι → ℕ)
    (h : ∀ i ∈ s, f i ≡ g i [MOD m]) :
    (∑ i ∈ s, f i) ≡ (∑ i ∈ s, g i) [MOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem slotSum_poly_mod {w qp len : ℕ} (hqp : 0 < qp) (f : ℕ → ℕ)
    (hcap : ∀ r < qp, (∑ i ∈ (Finset.range len).filter (fun i => i % qp = r), f i) < 2 ^ w - 1) :
    slotSum w len f % (2 ^ (w * qp) - 1) =
      slotSum w qp (fun r => ∑ i ∈ (Finset.range len).filter (fun i => i % qp = r), f i) := by
  set M := 2 ^ (w * qp) - 1
  have hmod : slotSum w len f ≡
      slotSum w qp (fun r => ∑ i ∈ (Finset.range len).filter (fun i => i % qp = r), f i) [MOD M] := by
    unfold slotSum
    have hfib : (∑ i ∈ Finset.range len, f i * 2 ^ (w * i)) =
        ∑ r ∈ Finset.range qp, ∑ i ∈ (Finset.range len).filter (fun i => i % qp = r), f i * 2 ^ (w * i) :=
      (Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_range.mpr (Nat.mod_lt i hqp)) _).symm
    rw [hfib]
    apply sum_modEq
    intro r _
    rw [Finset.sum_mul]
    apply sum_modEq
    intro i hi
    have hri : i % qp = r := (Finset.mem_filter.mp hi).2
    have hpow : 2 ^ (w * i) ≡ 2 ^ (w * r) [MOD M] := by
      have hiEq : i = qp * (i / qp) + r := by rw [← hri]; exact (Nat.div_add_mod i qp).symm
      conv_lhs => rw [hiEq, Nat.mul_add, ← Nat.mul_assoc, pow_add]
      change (2 ^ (w * qp * (i / qp)) * 2 ^ (w * r)) % M = 2 ^ (w * r) % M
      rw [Nat.mul_mod, two_pow_mod_sub_one (w * qp) (i / qp), ← Nat.mul_mod, Nat.one_mul]
    exact (Nat.ModEq.refl (f i)).mul hpow
  rw [hmod]
  exact Nat.mod_eq_of_lt (slotSum_lt_sub_one hqp hcap)

theorem rotW_slotSum {w qp sh : ℕ} {f : ℕ → ℕ} (hw : 0 < w) (hsh : sh < qp)
    (hf : ∀ r < qp, f r < 2 ^ w) :
    rotW w qp (2 ^ (w * qp) - 1) (slotSum w qp f) sh =
      slotSum w qp (fun r => f ((r + qp - sh) % qp)) := by
  apply Nat.eq_of_testBit_eq; intro i; rw [Bool.eq_iff_iff]
  unfold rotW
  change ((((slotSum w qp f) <<< (w * sh)) &&& (2 ^ (w * qp) - 1)) |||
    ((slotSum w qp f) >>> (w * (qp - sh)))).testBit i = true ↔ _
  rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
    Nat.testBit_shiftRight, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    decide_eq_true_iff, decide_eq_true_iff]
  have hf' : ∀ r < qp, f ((r + qp - sh) % qp) < 2 ^ w :=
    fun r _ => hf _ (Nat.mod_lt _ (by omega))
  rw [slotSum_testBit hw hf, slotSum_testBit hw hf, slotSum_testBit hw hf']
  set r := i / w; set b := i % w
  have hib : i = w * r + b := (Nat.div_add_mod i w).symm
  have hblt : b < w := Nat.mod_lt i hw
  by_cases hrqp : r < qp
  · have hi_lt : i < w * qp := by
      have : w * (r + 1) ≤ w * qp := Nat.mul_le_mul_left w hrqp
      rw [Nat.mul_succ] at this; omega
    by_cases hshle : sh ≤ r
    · have hige : w * sh ≤ i := by
        have := Nat.mul_le_mul_left w hshle; omega
      have hsub : i - w * sh = w * (r - sh) + b := by
        rw [Nat.mul_sub]
        have := Nat.mul_le_mul_left w hshle; omega
      have hdiv1 : (i - w * sh) / w = r - sh := by
        rw [hsub, Nat.mul_add_div hw, Nat.div_eq_of_lt hblt, Nat.add_zero]
      have hmod1 : (i - w * sh) % w = b := by rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt hblt]
      have hadd2 : w * (qp - sh) + i = w * (qp - sh + r) + b := by rw [hib, Nat.mul_add]; omega
      have hdiv2 : (w * (qp - sh) + i) / w = qp - sh + r := by
        rw [hadd2, Nat.mul_add_div hw, Nat.div_eq_of_lt hblt, Nat.add_zero]
      have hnot2 : ¬(qp - sh + r < qp) := by omega
      have hrot : (r + qp - sh) % qp = r - sh := by
        rw [show r + qp - sh = (r - sh) + qp by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hdiv1, hmod1, hdiv2, hrot]
      simp only [hige, hi_lt, hrqp, hnot2, false_and, or_false, true_and, and_true,
        show r - sh < qp by omega]
    · have hnot1 : ¬(w * sh ≤ i) := by
        have : w * (r + 1) ≤ w * sh := Nat.mul_le_mul_left w (by omega)
        rw [Nat.mul_succ] at this; omega
      have hadd : w * (qp - sh) + i = w * (qp - sh + r) + b := by rw [hib, Nat.mul_add]; omega
      have hdiv2 : (w * (qp - sh) + i) / w = qp - sh + r := by
        rw [hadd, Nat.mul_add_div hw, Nat.div_eq_of_lt hblt, Nat.add_zero]
      have hmod2 : (w * (qp - sh) + i) % w = b := by rw [hadd, Nat.mul_add_mod, Nat.mod_eq_of_lt hblt]
      have hlt_qp : qp - sh + r < qp := by clear hdiv2 hmod2 hadd hnot1 hib; omega
      have hrot : (r + qp - sh) % qp = qp - sh + r := by
        have h1 : r + qp - sh = qp - sh + r := by
          rw [Nat.add_comm r qp, Nat.sub_add_comm hsh.le]
        rw [h1, Nat.mod_eq_of_lt hlt_qp]
      rw [hdiv2, hmod2, hrot]
      simp only [hnot1, false_and, false_or, hrqp, true_and, hlt_qp]
  · have hnot_lt : ¬(i < w * qp) := by
      have := Nat.mul_le_mul_left w (show qp ≤ r by omega); omega
    have hadd2 : w * (qp - sh) + i = w * (qp - sh + r) + b := by rw [hib, Nat.mul_add]; omega
    have hdiv2 : (w * (qp - sh) + i) / w = qp - sh + r := by
      rw [hadd2, Nat.mul_add_div hw, Nat.div_eq_of_lt hblt, Nat.add_zero]
    rw [hdiv2]
    simp only [hnot_lt, hrqp, and_false, false_and, show ¬(qp - sh + r < qp) by omega, or_self]

theorem simdLe64_sound {d : ℕ} {f g : ℕ → ℕ}
    (hf : ∀ r < d, f r < 2 ^ 63) (hg : ∀ r < d, g r < 2 ^ 63)
    (hok : simdLe64 (simdH64 d) (slotSum 64 d f) (slotSum 64 d g) = true) :
    ∀ r < d, f r ≤ g r := by
  have hor : Nat.lor (slotSum 64 d g) (simdH64 d) = slotSum 64 d (fun r => g r + 2 ^ 63) := by
    apply Nat.eq_of_testBit_eq; intro i; rw [Bool.eq_iff_iff]
    rw [simdH64_eq_slotSum]
    change ((slotSum 64 d g) ||| (slotSum 64 d (fun _ => 2 ^ 63))).testBit i = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true,
      slotSum_testBit (by decide : 0 < 64) (fun r hr => (hg r hr).trans (by decide)),
      slotSum_testBit (by decide : 0 < 64) (fun _ _ => by decide),
      slotSum_testBit (by decide : 0 < 64) (fun r hr => by have := hg r hr; omega)]
    by_cases hlt : i / 64 < d
    · simp only [hlt, true_and]
      have hadd : (g (i / 64) + 2 ^ 63).testBit (i % 64) =
          if i % 64 < 63 then (g (i / 64)).testBit (i % 64) else (1 : ℕ).testBit (i % 64 - 63) := by
        rw [Nat.add_comm, show (2 ^ 63 : ℕ) = 2 ^ 63 * 1 by omega]
        exact Nat.testBit_two_pow_mul_add 1 (hg (i / 64) hlt) (i % 64)
      rw [hadd, Nat.testBit_two_pow (n := 63) (m := i % 64)]
      by_cases h63 : i % 64 < 63
      · rw [ite_eq_left h63]; simp [show ¬(63 = i % 64) by omega]
      · have heq63 : i % 64 = 63 := by have := Nat.mod_lt i (by decide : 0 < 64); omega
        rw [ite_eq_right h63, heq63]; simp
    · simp [hlt]
  have hsub : Nat.sub (Nat.lor (slotSum 64 d g) (simdH64 d)) (slotSum 64 d f) =
      slotSum 64 d (fun r => g r + 2 ^ 63 - f r) := by
    rw [hor]
    apply Nat.sub_eq_of_eq_add
    rw [slotSum_add]
    exact slotSum_congr fun r hr => by have := hf r hr; omega
  have hdiff_lt (r : ℕ) (hr : r < d) : g r + 2 ^ 63 - f r < 2 ^ 64 := by
    have := hg r hr; have := hf r hr; omega
  have heq := Nat.eq_of_beq_eq_true hok
  rw [hsub] at heq
  intro r hr
  have hbit := congrArg (fun x => x.testBit (64 * r + 63)) heq
  change ((slotSum 64 d (fun r => g r + 2 ^ 63 - f r)) &&& (simdH64 d)).testBit (64 * r + 63) =
    (simdH64 d).testBit (64 * r + 63) at hbit
  have hdiv : (64 * r + 63) / 64 = r := by
    rw [Nat.mul_add_div (by decide : 0 < 64)]; omega
  have hmod : (64 * r + 63) % 64 = 63 := by rw [Nat.mul_add_mod]
  have hmask1 : (simdH64 d).testBit (64 * r + 63) = true := by
    rw [simdH64_eq_slotSum, slotSum_testBit (by decide : 0 < 64) (fun _ _ => by decide), hdiv, hmod]
    exact ⟨hr, by decide⟩
  rw [Nat.testBit_and, hmask1, Bool.and_true] at hbit
  rw [slotSum_testBit (by decide : 0 < 64) hdiff_lt, hdiv, hmod] at hbit
  have hb63 : (g r + 2 ^ 63 - f r).testBit 63 = true := hbit.2
  by_contra! hgt
  have hlt63 : g r + 2 ^ 63 - f r < 2 ^ 63 := by omega
  rw [Nat.testBit_lt_two_pow hlt63] at hb63
  exact Bool.false_ne_true hb63

theorem extract_slice {loPart x hiPart off width : ℕ}
    (hlo : loPart < 2 ^ off) (hx : x < 2 ^ width) :
    Nat.land (Nat.shiftRight (loPart + x * 2 ^ off + hiPart * 2 ^ (off + width)) off) (2 ^ width - 1) = x := by
  change ((loPart + x * 2 ^ off + hiPart * 2 ^ (off + width)) >>> off) &&& (2 ^ width - 1) = x
  rw [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]
  have h1 : loPart + x * 2 ^ off + hiPart * 2 ^ (off + width) =
      loPart + (x + hiPart * 2 ^ width) * 2 ^ off := by rw [pow_add]; ring
  rw [h1, Nat.add_mul_div_right _ _ (Nat.two_pow_pos off), Nat.div_eq_of_lt hlo, Nat.zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]

theorem div_add_mul_two_pow {a b k : ℕ} (ha : a < 2 ^ k) : (a + b * 2 ^ k) / 2 ^ k = b := by
  rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt ha, Nat.zero_add]

theorem slotSum_add_split (w n m : ℕ) (f : ℕ → ℕ) :
    slotSum w (n + m) f = slotSum w n f + slotSum w m (fun i => f (n + i)) * 2 ^ (w * n) := by
  unfold slotSum
  rw [Finset.sum_range_add, Finset.sum_mul]
  congr 1; apply Finset.sum_congr rfl; intro i _
  rw [mul_assoc, ← pow_add, show w * (n + i) = w * i + w * n by ring]

theorem scaledLog_gap {p : ℕ} (hp : p ≤ upper) :
    (scaledLog p).2 ≤ (scaledLog p).1 + (logFudge + 17 * 34 + 18) := by
  have he : Nat.log 2 p ≤ 34 :=
    (Nat.log_monotone (b := 2) hp).trans (by decide : Nat.log 2 upper ≤ 34)
  unfold scaledLog
  dsimp only
  omega

theorem ryLogHi_le (ht : LogTableOK) {p : ℕ} (hp0 : 0 < p) (hpu : p ≤ upper) :
    ryLogHi p ≤ 6500000000 := by
  unfold ryLogHi
  change ((fastLogHi p) >>> srShift) + 1 ≤ 6500000000
  rw [fastLogHi_eq ht p, Nat.shiftRight_eq_div_pow]
  have hs := scaledLogSound hp0
  have hl := log_upper hp0 hpu
  have hg := scaledLog_gap hpu
  have h1 : ((scaledLog p).1 : ℝ) ≤ (logScale : ℝ) * 24 :=
    hs.1.trans (mul_le_mul_of_nonneg_left hl (by positivity))
  have h2 : ((scaledLog p).2 : ℝ) ≤ ((scaledLog p).1 : ℝ) + ((logFudge + 17 * 34 + 18 : ℕ) : ℝ) := by
    exact_mod_cast hg
  have h3 : ((scaledLog p).2 : ℝ) < ((6499999999 * 2 ^ 20 : ℕ) : ℝ) := by
    have hnum : (logScale : ℝ) * 24 + ((logFudge + 17 * 34 + 18 : ℕ) : ℝ) <
        ((6499999999 * 2 ^ 20 : ℕ) : ℝ) := by
      norm_num [logScale, logFudge]
    linarith
  have h4 : (scaledLog p).2 < 6499999999 * 2 ^ 20 := by exact_mod_cast h3
  have h5 : (scaledLog p).2 / 2 ^ 20 < 6499999999 := (Nat.div_lt_iff_lt_mul (by decide)).mpr h4
  change (scaledLog p).2 / 2 ^ 20 + 1 ≤ 6500000000
  omega

theorem roughWeight_zero_of_le_cutoff {n : ℕ} (hn : n ≤ cutoff) : roughWeight n = 0 := by
  unfold roughWeight
  have hle : n.minFac ≤ cutoff := by
    by_cases h0 : n = 0
    · subst h0; decide
    · exact (Nat.minFac_le (Nat.pos_of_ne_zero h0)).trans hn
  exact ite_eq_right (not_lt.mpr hle)

theorem roughWeight_mod_six {n : ℕ} (h : cutoff < n.minFac) :
    n % 6 = 1 ∨ n % 6 = 5 := by
  have hn1 : n ≠ 1 := by rintro rfl; norm_num [cutoff] at h
  have h2 : ¬(2 ∣ n) := fun hd => by
    have := Nat.minFac_le_of_dvd (by decide : 2 ≤ 2) hd; change 2160 < n.minFac at h; omega
  have h3 : ¬(3 ∣ n) := fun hd => by
    have := Nat.minFac_le_of_dvd (by decide : 2 ≤ 3) hd; change 2160 < n.minFac at h; omega
  omega

theorem lor_eq_add_of_and_zero {a b : ℕ} (h : a &&& b = 0) : a ||| b = a + b := by
  suffices ∀ n a b, a < 2 ^ n → a &&& b = 0 → a ||| b = a + b from
    this a a b (Nat.lt_two_pow_self) h
  intro n; induction n with
  | zero =>
    intro a b ha _; have : a = 0 := by omega
    subst this; simp
  | succ n ih =>
    intro a b ha hand
    have hdiv_and : (a / 2) &&& (b / 2) = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      have hi := congrArg (fun x => x.testBit (i + 1)) hand
      rw [Nat.testBit_and, Nat.zero_testBit] at hi
      rw [Nat.testBit_and, Nat.zero_testBit, show a / 2 = a / 2 ^ 1 by rfl,
          show b / 2 = b / 2 ^ 1 by rfl, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
      exact hi
    have hdiv_or : (a ||| b) / 2 = (a / 2) ||| (b / 2) := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_or, show (a ||| b) / 2 = (a ||| b) / 2 ^ 1 by rfl,
          show a / 2 = a / 2 ^ 1 by rfl, show b / 2 = b / 2 ^ 1 by rfl,
          Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.testBit_or]
    have hih : (a / 2) ||| (b / 2) = a / 2 + b / 2 :=
      ih (a / 2) (b / 2) (by rw [pow_succ'] at ha; omega) hdiv_and
    have hmod_and : (a &&& b).testBit 0 = false := by rw [hand]; rfl
    rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero] at hmod_and
    have hmod_or : (a ||| b).testBit 0 = (a.testBit 0 || b.testBit 0) := Nat.testBit_or a b 0
    rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero] at hmod_or
    rcases Nat.mod_two_eq_zero_or_one a with ha2 | ha2 <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb2 | hb2 <;>
    simp only [ha2, hb2] at hmod_and hmod_or
    · have : (a ||| b) % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one (a ||| b) with h | h <;> simp [h] at hmod_or ⊢
      omega
    · have : (a ||| b) % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one (a ||| b) with h | h <;> simp [h] at hmod_or ⊢
      omega
    · have : (a ||| b) % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one (a ||| b) with h | h <;> simp [h] at hmod_or ⊢
      omega
    · exact absurd hmod_and (by decide)

theorem lor_shift_eq_add {a b k : ℕ} (ha : a < 2 ^ k) :
    Nat.lor a (Nat.shiftLeft b k) = a + b * 2 ^ k := by
  have hsh : Nat.shiftLeft b k = b * 2 ^ k := Nat.shiftLeft_eq b k
  rw [hsh]
  change a ||| (b * 2 ^ k) = a + b * 2 ^ k
  have hand : a &&& (b * 2 ^ k) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff]
    by_cases hi : i < k
    · right; rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft, decide_eq_false (by omega), Bool.false_and]
    · left; exact Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  exact lor_eq_add_of_and_zero hand

theorem rawMark_chunk_bits_L {L b0 r : ℕ} (hr : r = 1 ∨ r = 5) :
    ∀ j < L, (rawMark L b0 r seeds2160 0).testBit j = true ↔
      ∃ e ∈ seeds2160, e.1 ∣ 6 * (b0 + j) + r := by
  intro j hj
  rw [rawMark_testBit hr hj seeds2160 (fun _ h => h) 0]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]


theorem minFast_eq (a b : ℕ) : minFast a b = Nat.min a b := by
  unfold minFast Nat.min
  by_cases h : a ≤ b
  · rw [Nat.ble_eq.mpr h]; dsimp only; omega
  · rw [Bool.eq_false_iff.mpr fun hb => h (Nat.ble_eq.mp hb)]; dsimp only; omega

theorem maxFast_eq (a b : ℕ) : maxFast a b = Nat.max a b := by
  unfold maxFast Nat.max
  by_cases h : a ≤ b
  · rw [Nat.ble_eq.mpr h]; dsimp only; omega
  · rw [Bool.eq_false_iff.mpr fun hb => h (Nat.ble_eq.mp hb)]; dsimp only; omega

theorem bud2PF_eq (b0 s1 b1 s2 j : ℕ) : bud2PF b0 s1 b1 s2 j = bud2P b0 s1 b1 s2 j := by
  unfold bud2PF bud2P
  simp only [forceNat_eq]
  exact minFast_eq _ _

theorem bud2P_mono {b0 s1 b1 s2 u1 u2 : ℕ} (h : u1 ≤ u2) :
    bud2P b0 s1 b1 s2 u1 ≤ bud2P b0 s1 b1 s2 u2 := by
  unfold bud2P
  have h1 : b0 + s1 * u1 ≤ b0 + s1 * u2 := Nat.add_le_add_left (Nat.mul_le_mul_left s1 h) b0
  have h2 : b1 + s2 * u1 ≤ b1 + s2 * u2 := Nat.add_le_add_left (Nat.mul_le_mul_left s2 h) b1
  change min (b0 + s1 * u1) (b1 + s2 * u1) ≤ min (b0 + s1 * u2) (b1 + s2 * u2)
  omega

theorem mSegOfF_eq (j : ℕ) : mSegOfF j = mSegOf j := by
  unfold mSegOfF mSegOf
  have hsh : Nat.shiftRight j 9 = Nat.div j 512 := by
    change j >>> 9 = j / 512
    rw [Nat.shiftRight_eq_div_pow]
  rw [hsh]
  exact minFast_eq _ 35

theorem mSegOf_le35 (j : ℕ) : mSegOf j ≤ 35 := by
  unfold mSegOf Nat.min; omega

theorem nat_min_eq_left_of_le {a b : ℕ} (h : a ≤ b) : Nat.min a b = a := by
  unfold Nat.min; omega

theorem mNumF_eq (j : ℕ) : mNumF j = mNum j := by
  unfold mNumF mNum mSegC0F mSegC1F mSegC2F mSegC0 mSegC1 mSegC2
  dsimp only
  rw [mSegOfF_eq]
  have hs : Nat.min (mSegOf j) 35 = mSegOf j := nat_min_eq_left_of_le (mSegOf_le35 j)
  have h512 : Nat.shiftLeft (mSegOf j) 9 = Nat.mul 512 (mSegOf j) := by
    change (mSegOf j) <<< 9 = 512 * mSegOf j; rw [Nat.shiftLeft_eq]; ring
  have h32 : Nat.shiftLeft (mSegOf j) 5 = Nat.mul 32 (mSegOf j) := by
    change (mSegOf j) <<< 5 = 32 * mSegOf j; rw [Nat.shiftLeft_eq]; ring
  have h16 : Nat.shiftLeft (mSegOf j) 4 = Nat.mul 16 (mSegOf j) := by
    change (mSegOf j) <<< 4 = 16 * mSegOf j; rw [Nat.shiftLeft_eq]; ring
  rw [hs, h512, h32, h16]

theorem mNumSubF_eq (sD jj : ℕ) : mNumSubF sD jj = mNumSub sD jj := by
  unfold mNumSubF mNumSub mSegC0F mSegC1F mSegC2F mSegC0 mSegC1 mSegC2
  dsimp only
  rw [mSegOfF_eq]
  set s := mSegOf (Nat.div jj sD)
  have hs : Nat.min s 35 = s := nat_min_eq_left_of_le (mSegOf_le35 _)
  have h512 : Nat.shiftLeft s 9 = Nat.mul 512 s := by
    change s <<< 9 = 512 * s; rw [Nat.shiftLeft_eq]; ring
  have h32 : Nat.shiftLeft s 5 = Nat.mul 32 s := by
    change s <<< 5 = 32 * s; rw [Nat.shiftLeft_eq]; ring
  have h16 : Nat.shiftLeft s 4 = Nat.mul 16 s := by
    change s <<< 4 = 16 * s; rw [Nat.shiftLeft_eq]; ring
  rw [hs, h512, h32, h16]

theorem withSeedsPat_eq {α : Sort u} (L : ℕ) :
    ∀ (s : List (ℕ × ℕ × ℕ)) (k : List (ℕ × ℕ × ℕ × ℕ) → α),
      withSeedsPat L s k = k (s.map fun e => (e.1, Nat.sub e.1 e.2.1, Nat.sub e.1 e.2.2, pat2K (Nat.add L e.1) e.1))
  | [], _ => rfl
  | e :: es, k => by
    unfold withSeedsPat
    simp only [forceNat_eq, withSeedsPat_eq L es, List.map_cons]

theorem markFourPatGo_eq {α : Sort u} (L b0 b1 b2 b3 : ℕ)
    (k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → α) :
    ∀ (s : List (ℕ × ℕ × ℕ)) (c10 c11 c12 c13 c50 c51 c52 c53 : ℕ),
      markFourPatGo b0 b1 b2 b3 k
        (s.map fun e => (e.1, Nat.sub e.1 e.2.1, Nat.sub e.1 e.2.2, pat2K (Nat.add L e.1) e.1))
        c10 c11 c12 c13 c50 c51 c52 c53 =
      markFourGo L b0 b1 b2 b3 k s c10 c11 c12 c13 c50 c51 c52 c53
  | [], _, _, _, _, _, _, _, _ => rfl
  | e :: es, c10, c11, c12, c13, c50, c51, c52, c53 => by
    simp only [List.map_cons]
    change (
      let p := e.1; let po1 := Nat.sub p e.2.1; let po5 := Nat.sub p e.2.2
      let st := pat2K (Nat.add L p) p
      let r0 := Nat.mod b0 p; let r1 := Nat.mod b1 p; let r2 := Nat.mod b2 p; let r3 := Nat.mod b3 p
      forceNat (Nat.lor c10 (Nat.shiftRight st (Nat.mod (Nat.add r0 po1) p))) fun c10' =>
      forceNat (Nat.lor c11 (Nat.shiftRight st (Nat.mod (Nat.add r1 po1) p))) fun c11' =>
      forceNat (Nat.lor c12 (Nat.shiftRight st (Nat.mod (Nat.add r2 po1) p))) fun c12' =>
      forceNat (Nat.lor c13 (Nat.shiftRight st (Nat.mod (Nat.add r3 po1) p))) fun c13' =>
      forceNat (Nat.lor c50 (Nat.shiftRight st (Nat.mod (Nat.add r0 po5) p))) fun c50' =>
      forceNat (Nat.lor c51 (Nat.shiftRight st (Nat.mod (Nat.add r1 po5) p))) fun c51' =>
      forceNat (Nat.lor c52 (Nat.shiftRight st (Nat.mod (Nat.add r2 po5) p))) fun c52' =>
      forceNat (Nat.lor c53 (Nat.shiftRight st (Nat.mod (Nat.add r3 po5) p))) fun c53' =>
      brk (markFourPatGo b0 b1 b2 b3 k (es.map _) c10' c11' c12' c13' c50' c51' c52' c53')) =
      (let p := e.1; let po1 := Nat.sub p e.2.1; let po5 := Nat.sub p e.2.2
       forceNat (pat2K (Nat.add L p) p) fun st =>
       let r0 := Nat.mod b0 p; let r1 := Nat.mod b1 p; let r2 := Nat.mod b2 p; let r3 := Nat.mod b3 p
       forceNat (Nat.lor c10 (Nat.shiftRight st (Nat.mod (Nat.add r0 po1) p))) fun c10' =>
       forceNat (Nat.lor c11 (Nat.shiftRight st (Nat.mod (Nat.add r1 po1) p))) fun c11' =>
       forceNat (Nat.lor c12 (Nat.shiftRight st (Nat.mod (Nat.add r2 po1) p))) fun c12' =>
       forceNat (Nat.lor c13 (Nat.shiftRight st (Nat.mod (Nat.add r3 po1) p))) fun c13' =>
       forceNat (Nat.lor c50 (Nat.shiftRight st (Nat.mod (Nat.add r0 po5) p))) fun c50' =>
       forceNat (Nat.lor c51 (Nat.shiftRight st (Nat.mod (Nat.add r1 po5) p))) fun c51' =>
       forceNat (Nat.lor c52 (Nat.shiftRight st (Nat.mod (Nat.add r2 po5) p))) fun c52' =>
       forceNat (Nat.lor c53 (Nat.shiftRight st (Nat.mod (Nat.add r3 po5) p))) fun c53' =>
       brk (markFourGo L b0 b1 b2 b3 k es c10' c11' c12' c13' c50' c51' c52' c53'))
    simp only [forceNat_eq, brk_eq, markFourPatGo_eq L b0 b1 b2 b3 k es]

theorem markFourPat2Branch_eq {α : Sort u} (L b0 : ℕ) (seeds : List (ℕ × ℕ × ℕ))
    (k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → α) :
    withSeedsPat L seeds (fun pats => markFourPat2Branch L b0 pats k) =
      markFour2Branch L b0 seeds k := by
  rw [withSeedsPat_eq]
  unfold markFourPat2Branch markFour2Branch
  exact markFourPatGo_eq L b0 _ _ _ k seeds 0 0 0 0 0 0 0 0

theorem testBit_shr_eq (x s i : ℕ) : (Nat.shiftRight x s).testBit i = x.testBit (s + i) := by
  change (x >>> s).testBit i = x.testBit (s + i)
  rw [Nat.testBit_shiftRight]

theorem testBit_land_mask_eq (x n i : ℕ) :
    (Nat.land x (Nat.sub (Nat.shiftLeft 1 n) 1)).testBit i = (x.testBit i && decide (i < n)) := by
  have hm : Nat.sub (Nat.shiftLeft 1 n) 1 = 2 ^ n - 1 := by
    change (1 <<< n) - 1 = 2 ^ n - 1
    rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [hm]
  change (x &&& (2 ^ n - 1)).testBit i = _
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]

theorem bin16_shift_eq (vec : ℕ) : Nat.shiftRight vec 165888 = splitBins8to16 vec 16 := by
  unfold splitBins8to16
  apply Nat.eq_of_testBit_eq; intro i
  simp only [testBit_shr_eq,
    show 82944 + (41472 + (20736 + (10368 + (10368 + i)))) = 165888 + i by omega]

theorem withBinsSmall9_15_16_eq {α : Sort u} (vec : ℕ) (k : (ℕ → ℕ) → α) :
    withBinsSmall9_15_16 vec k =
      k (fun b => if b = 9 then splitBins8to16 vec 9 else if b = 15 then splitBins8to16 vec 15 else splitBins8to16 vec 16) := by
  unfold withBinsSmall9_15_16
  simp only [forceNat_eq]
  congr 1; funext b
  have h9 : Nat.land (Nat.shiftRight vec 93312) (Nat.sub (Nat.shiftLeft 1 10368) 1) = splitBins8to16 vec 9 := by
    unfold splitBins8to16
    apply Nat.eq_of_testBit_eq; intro i
    simp only [testBit_land_mask_eq, testBit_shr_eq]
    by_cases hi : i < 10368
    · have h1 : 10368 + i < 20736 := by omega
      have h2 : 10368 + i < 41472 := by omega
      simp [hi, h1, h2, show 82944 + (10368 + i) = 93312 + i by omega]
    · have h1 : ¬(10368 + i < 20736) := by omega
      simp [hi, h1]
  have h15 : Nat.land (Nat.shiftRight vec 155520) (Nat.sub (Nat.shiftLeft 1 10368) 1) = splitBins8to16 vec 15 := by
    unfold splitBins8to16
    apply Nat.eq_of_testBit_eq; intro i
    simp only [testBit_land_mask_eq, testBit_shr_eq,
      show 82944 + (41472 + (20736 + (10368 + i))) = 155520 + i by omega]
  have h16 : Nat.shiftRight (Nat.shiftRight vec 155520) 10368 = splitBins8to16 vec 16 := by
    rw [← bin16_shift_eq]; apply Nat.eq_of_testBit_eq; intro i
    simp only [testBit_shr_eq, show 155520 + (10368 + i) = 165888 + i by omega]
  rw [h9, h15, h16]
  by_cases hb9 : b = 9
  · subst hb9; rfl
  · rw [show Nat.beq b 9 = false from Bool.eq_false_iff.mpr (fun h => hb9 (Nat.beq_eq.mp h)), ite_eq_right hb9]
    by_cases hb15 : b = 15
    · subst hb15; rfl
    · rw [show Nat.beq b 15 = false from Bool.eq_false_iff.mpr (fun h => hb15 (Nat.beq_eq.mp h)), ite_eq_right hb15]

theorem ryBounds64_fst_le_snd {tbl64 sD jj phi : ℕ} (hbud : 0 < budR64For tbl64 phi (jj / sD)) :
    (ryBounds64 tbl64 sD jj phi).1 ≤ (ryBounds64 tbl64 sD jj phi).2 := by
  unfold ryBounds64; dsimp only
  have hsh : 0 < Nat.shiftLeft (budR64For tbl64 phi (Nat.div jj sD)) 28 := by
    change 0 < budR64For tbl64 phi (jj / sD) <<< 28
    rw [Nat.shiftLeft_eq]
    exact Nat.mul_pos hbud (by decide)
  change (Nat.div (Nat.shiftLeft _ 28) _ + 1) - Nat.shiftLeft (budR64For tbl64 phi (Nat.div jj sD)) 28 ≤
    Nat.div (Nat.shiftLeft _ 28) _ + Nat.shiftLeft (budR64For tbl64 phi (Nat.div jj sD)) 28
  omega

theorem ryBounds64_sound {tbl64 sD jj phi lo hi : ℕ} {val : ℝ}
    (hsD : 0 < sD) (hphi : 0 < phi) (hval0 : 0 ≤ val)
    (hloV : (lo : ℝ) ≤ (srScale : ℝ) * val)
    (hhiV : (srScale : ℝ) * val ≤ (hi : ℝ))
    (hlo : (ryBounds64 tbl64 sD jj phi).1 ≤ lo)
    (hhi : hi ≤ (ryBounds64 tbl64 sD jj phi).2) :
    |val - ((knotSub sD jj : ℝ) + mValSub sD jj) / (phi : ℝ)| ≤
      (budR64For tbl64 phi (jj / sD) : ℝ) := by
  set bud := budR64For tbl64 phi (jj / sD)
  set mDS := sD * sD * mDen
  set den := phi * mDS
  set num := knotSub sD jj * mDS + mNumSub sD jj
  have hmDS : 0 < mDS := Nat.mul_pos (Nat.mul_pos hsD hsD) (by decide)
  have hden : 0 < den := Nat.mul_pos hphi hmDS
  set cLo := (num * srScale) / den
  have hdiv : (cLo : ℝ) ≤ ((num * srScale : ℕ) : ℝ) / (den : ℝ) ∧
      ((num * srScale : ℕ) : ℝ) / (den : ℝ) ≤ (cLo : ℝ) + 1 :=
    castDivBounds (num * srScale) den hden
  have hcenter : ((knotSub sD jj : ℝ) + mValSub sD jj) / (phi : ℝ) = (num : ℝ) / (den : ℝ) := by
    unfold mValSub; dsimp only [num, den, mDS]
    have hphiR : (phi : ℝ) ≠ 0 := by exact_mod_cast hphi.ne'
    have hmR : ((sD * sD * mDen : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hmDS.ne'
    push_cast; field_simp [hphiR, hmR]
  have hsh_num : Nat.shiftLeft num 28 = num * srScale := Nat.shiftLeft_eq num 28
  have hsh_bud : Nat.shiftLeft bud 28 = bud * srScale := Nat.shiftLeft_eq bud 28
  have hlo' : cLo + 1 - bud * srScale ≤ lo := by
    unfold ryBounds64 at hlo; dsimp only at hlo
    rw [mNumSubF_eq] at hlo
    change Nat.sub (Nat.add (Nat.div (Nat.shiftLeft num 28) den) 1) (Nat.shiftLeft bud 28) ≤ lo at hlo
    rwa [hsh_num, hsh_bud] at hlo
  have hhi' : hi ≤ cLo + bud * srScale := by
    unfold ryBounds64 at hhi; dsimp only at hhi
    rw [mNumSubF_eq] at hhi
    change hi ≤ Nat.add (Nat.div (Nat.shiftLeft num 28) den) (Nat.shiftLeft bud 28) at hhi
    rwa [hsh_num, hsh_bud] at hhi
  have hsr_pos : (0 : ℝ) < (srScale : ℝ) := by unfold srScale; positivity
  have hratio : ((num * srScale : ℕ) : ℝ) / (den : ℝ) = (srScale : ℝ) * ((num : ℝ) / (den : ℝ)) := by
    push_cast; ring
  rw [hratio] at hdiv
  rw [hcenter]
  apply abs_le.mpr
  constructor
  · have hlower : (srScale : ℝ) * ((num : ℝ) / (den : ℝ)) - (srScale : ℝ) * (bud : ℝ) ≤ (srScale : ℝ) * val := by
      by_cases hge : bud * srScale ≤ cLo + 1
      · have hR : ((cLo + 1 - bud * srScale : ℕ) : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hlo'
        rw [Nat.cast_sub hge, Nat.cast_add, Nat.cast_one, Nat.cast_mul, mul_comm (bud : ℝ)] at hR
        exact (sub_le_sub_right hdiv.2 _).trans (hR.trans hloV)
      · have hR : ((cLo + 1 : ℕ) : ℝ) ≤ ((bud * srScale : ℕ) : ℝ) := by exact_mod_cast (show cLo + 1 ≤ bud * srScale by omega)
        rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, mul_comm (bud : ℝ)] at hR
        have hnn : 0 ≤ (srScale : ℝ) * val := mul_nonneg hsr_pos.le hval0
        exact (sub_nonpos.mpr (hdiv.2.trans hR)).trans hnn
    nlinarith only [hlower, hsr_pos]
  · have hR : (hi : ℝ) ≤ ((cLo + bud * srScale : ℕ) : ℝ) := by exact_mod_cast hhi'
    rw [Nat.cast_add, Nat.cast_mul, mul_comm (bud : ℝ)] at hR
    have hupper : (srScale : ℝ) * val ≤ (srScale : ℝ) * ((num : ℝ) / (den : ℝ)) + (srScale : ℝ) * (bud : ℝ) :=
      hhiV.trans (hR.trans (add_le_add hdiv.1 le_rfl))
    nlinarith only [hupper, hsr_pos]

end Conjectures.Goldbach.BmorPsiPerQSmall
