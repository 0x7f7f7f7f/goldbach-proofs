import Conjectures.Goldbach.LiLiuRampFloor.Sieve.Density
import Conjectures.Goldbach.GmUnsmoothPsiAp

section

open Finset AquilaHinge

namespace CentralRamp.Explicit

/-- Recover the original Möbius–totient sum for an arbitrary real cutoff. -/
theorem mass_eq_sieved (m : ℕ) (y : ℝ) :
    mass m y = ∑ d ∈ Icc 1 ⌊y⌋₊,
      sievedCoefficient m d * (Real.log y - Real.log d) := by
  by_cases hy : 1 ≤ y
  · exact mass_formula m hy
  · simp [mass, Nat.floor_eq_zero.mpr (lt_of_not_ge hy)]

private theorem sievedCoefficient_step (m d : ℕ) {p : ℕ} (hp : p.Prime) :
    sievedCoefficient (m*p) d = if p ∣ d then 0 else sievedCoefficient m d := by
  have hs : d.Coprime p ↔ ¬p ∣ d := Nat.coprime_comm.trans hp.coprime_iff_not_dvd
  by_cases hd : p ∣ d <;> simp [sievedCoefficient, Nat.coprime_mul_iff_right, hs, hd]

/-- The mass lost on removing all multiples of p is the p-conductor term. -/
theorem mass_prime_split (m : ℕ) {p : ℕ} (hp : p.Prime) (y : ℝ) :
    mass m y = conductorCoeff m y p + mass (m*p) y := by
  let S := Icc 1 ⌊y⌋₊
  let w := fun d : ℕ => sievedCoefficient m d * (Real.log y - Real.log d)
  have hrest : (∑ d ∈ S.filter (fun d => ¬p ∣ d), w d) = mass (m*p) y := by
    rw [sum_filter, mass_eq_sieved]
    refine sum_congr rfl fun d _ => ?_
    rw [sievedCoefficient_step m d hp]
    by_cases hd : p ∣ d <;> simp [w, hd]
  rw [← hrest, mass_eq_sieved m y]
  exact (sum_filter_add_sum_filter_not S (fun d => p ∣ d) w).symm

theorem conductor_prime_nonpos {m p : ℕ} (he : Even m) (hp : p.Prime) (y : ℝ) :
    conductorCoeff m y p ≤ 0 := by
  by_cases h : p ≤ ⌊y⌋₊
  · have hq : p ∈ Icc 1 ⌊y⌋₊ := mem_Icc.mpr ⟨hp.one_le, h⟩
    have hsign := conductor_abs he hq
    rw [ArithmeticFunction.moebius_apply_prime hp, Int.cast_neg, Int.cast_one, neg_one_mul] at hsign
    exact neg_nonneg.mp ((abs_nonneg _).trans_eq hsign)
  · have hempty : ((Icc 1 ⌊y⌋₊).filter (fun d => p ∣ d)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro d hd
      obtain ⟨hi, hdvd⟩ := mem_filter.mp hd
      obtain ⟨hl, hu⟩ := mem_Icc.mp hi
      exact h ((Nat.le_of_dvd hl hdvd).trans hu)
    simp [conductorCoeff, hempty]

theorem mass_le_mass_mul_prime {m p : ℕ} (he : Even m) (hp : p.Prime) (y : ℝ) :
    mass m y ≤ mass (m*p) y := by
  rw [mass_prime_split m hp y]
  exact add_le_of_nonpos_left (conductor_prime_nonpos he hp y)

/-- Enlarging an even modulus by any factor can only increase the density.
The zero multiplier is covered by replacing it with the factorial of the cutoff. -/
theorem mass_le_mass_mul {m : ℕ} (he : Even m) (k : ℕ) (y : ℝ) :
    mass m y ≤ mass (m*k) y := by
  have hpos : ∀ a : ℕ, a ≠ 0 → mass m y ≤ mass (m*a) y := by
    refine induction_on_primes (motive := fun a => a ≠ 0 → mass m y ≤ mass (m*a) y)
      (fun h => (h rfl).elim) (by simp) ?_
    intro p a hp ih hpa
    have ha : a ≠ 0 := right_ne_zero_of_mul hpa
    rw [Nat.mul_comm p a, ← Nat.mul_assoc]
    exact (ih ha).trans (mass_le_mass_mul_prime (he.mul_right a) hp y)
  rcases eq_or_ne k 0 with rfl | hk
  · refine (hpos (Nat.factorial ⌊y⌋₊) (Nat.factorial_pos _).ne').trans_eq ?_
    rw [Nat.mul_zero, mass_eq_sieved, mass_eq_sieved]
    refine sum_congr rfl fun d hd => ?_
    obtain ⟨h1, hN⟩ := mem_Icc.mp hd
    have hdvd : d ∣ m * Nat.factorial ⌊y⌋₊ :=
      dvd_mul_of_dvd_right (Nat.dvd_factorial h1 hN) m
    have hiff : d.Coprime (m * Nat.factorial ⌊y⌋₊) ↔ d.Coprime 0 := by
      constructor
      · intro h
        rw [Nat.eq_one_of_dvd_coprimes h (dvd_refl d) hdvd]
        simp
      · intro h
        rw [Nat.eq_one_of_dvd_coprimes h (dvd_refl d) (dvd_zero d)]
        simp
    simp only [sievedCoefficient, ArithmeticFunction.coe_mk, hiff]
  · exact hpos k hk

theorem mass_two_le {m : ℕ} (he : Even m) (y : ℝ) : mass 2 y ≤ mass m y := by
  obtain ⟨k, rfl⟩ := even_iff_two_dvd.mp he
  exact mass_le_mass_mul (by decide : Even 2) k y

end CentralRamp.Explicit

end

section

/-! A finite signed denominator for the odd Möbius–totient coefficient.
The search compares gcd(n, k!) with one to locate the least prime factor. -/

open Finset AquilaHinge ArithmeticFunction

namespace CentralRamp.Explicit.MassCheck

def probe (n : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a + 1
  | k+1, a =>
    let b := a + 2^k
    probe n k (if Nat.gcd n b.factorial = 1 then b else a)

theorem probe_eq {n : ℕ} (hn : n ≠ 1) (k a : ℕ) (ha : a < n.minFac)
    (hb : n.minFac ≤ a + 2^k) : probe n k a = n.minFac := by
  induction k generalizing a with
  | zero =>
    rw [pow_zero] at hb
    rw [probe]
    omega
  | succ k ih =>
    rw [pow_succ] at hb
    change probe n k (if Nat.gcd n (a + 2^k).factorial = 1 then a + 2^k else a) = n.minFac
    have ht : Nat.gcd n (a + 2^k).factorial = 1 ↔ a + 2^k < n.minFac :=
      Nat.coprime_factorial_iff hn
    by_cases h : a + 2^k < n.minFac
    · rw [ite_eq_left (ht.mpr h)]
      exact ih _ h (by omega)
    · rw [ite_eq_right (mt ht.mp h)]
      exact ih a ha (by omega)

def probeOr (n k fallback : ℕ) : ℕ :=
  if Nat.gcd n (2^k : ℕ).factorial = 1 then fallback else probe n k 0

theorem probeOr_eq {n : ℕ} (hn : n ≠ 1) (k fallback : ℕ)
    (hf : 2^k < n.minFac → fallback = n.minFac) : probeOr n k fallback = n.minFac := by
  unfold probeOr
  have ht : Nat.gcd n (2^k : ℕ).factorial = 1 ↔ 2^k < n.minFac :=
    Nat.coprime_factorial_iff hn
  by_cases h : 2^k < n.minFac
  · rw [ite_eq_left (ht.mpr h), hf h]
  · rw [ite_eq_right (mt ht.mp h)]
    exact probe_eq hn k 0 (Nat.minFac_pos n) (by omega)

def smallFactor (n : ℕ) : ℕ :=
  probeOr n 2 (probeOr n 3 (probeOr n 5 (probeOr n 10 n)))

theorem smallFactor_eq {n : ℕ} (hn : 1 < n) (hu : n ≤ 1048576) :
    smallFactor n = n.minFac := by
  unfold smallFactor
  refine probeOr_eq hn.ne' _ _ (fun _ => ?_)
  refine probeOr_eq hn.ne' _ _ (fun _ => ?_)
  refine probeOr_eq hn.ne' _ _ (fun _ => ?_)
  refine probeOr_eq hn.ne' _ _ (fun h => ?_)
  by_cases hp : n.Prime
  · exact hp.minFac_eq.symm
  · have hs := Nat.minFac_sq_le_self (show 0 < n by omega) hp
    have hbig := Nat.pow_le_pow_left (show 1025 ≤ n.minFac by omega) 2
    omega

/-- For squarefree n this returns μ(n)φ(n), and for repeated prime factors
it returns zero. We use the real inverse of zero, which is zero. -/
def signedDen : ℕ → ℕ → ℤ
  | 0, _ => 1
  | k+1, n =>
    if n = 1 then 1 else
    let p := smallFactor n
    let d := n / p
    if d % p = 0 then 0 else (1 - (p : ℤ)) * signedDen k d

theorem signedDen_eq (k n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 1048576) (hk : n < 2^(k+1)) :
    ((signedDen k n : ℤ) : ℝ)⁻¹ = (moebius n : ℝ) / (n.totient : ℝ) := by
  induction k generalizing n with
  | zero =>
    have h : n = 1 := by omega
    simp [h, signedDen]
  | succ k ih =>
    by_cases h1 : n = 1
    · simp [h1, signedDen]
    let p := smallFactor n
    let d := n / p
    have hfac : p = n.minFac := smallFactor_eq (by omega) hu
    have hp : p.Prime := by rw [hfac]; exact Nat.minFac_prime h1
    have hdvd : p ∣ n := by rw [hfac]; exact Nat.minFac_dvd n
    have hpd : p*d = n := Nat.mul_div_cancel' hdvd
    have hd1 : 1 ≤ d := Nat.div_pos (Nat.le_of_dvd hn hdvd) hp.pos
    have hdu : d ≤ 1048576 := (Nat.div_le_self n p).trans hu
    have hdk : d < 2^(k+1) := by
      have hle : 2*d ≤ n := (Nat.mul_le_mul_right d hp.two_le).trans_eq hpd
      rw [pow_succ] at hk
      omega
    rw [signedDen, ite_eq_right h1]
    change (((if d % p = 0 then 0 else (1 - (p : ℤ)) * signedDen k d : ℤ) : ℝ))⁻¹ = _
    by_cases hv : p ∣ d
    · have hs : ¬Squarefree n := by
        rw [← hpd]
        exact fun h => hp.coprime_iff_not_dvd.mp (Nat.coprime_of_squarefree_mul h) hv
      rw [ite_eq_left (Nat.dvd_iff_mod_eq_zero.mp hv), moebius_eq_zero_of_not_squarefree hs]
      simp
    · have hco := hp.coprime_iff_not_dvd.mpr hv
      have hμ : moebius n = -1 * moebius d := by
        rw [← hpd, isMultiplicative_moebius.map_mul_of_coprime hco, moebius_apply_prime hp]
      have hφ : n.totient = (p-1) * d.totient := by
        rw [← hpd, Nat.totient_mul hco, Nat.totient_prime hp]
      rw [ite_eq_right (mt Nat.dvd_iff_mod_eq_zero.mpr hv), Int.cast_mul, mul_inv_rev,
        ih d hd1 hdu hdk, Int.cast_sub, Int.cast_one, Int.cast_natCast, hμ, hφ,
        Int.cast_mul, Int.cast_neg, Int.cast_one, Nat.cast_mul, Nat.cast_sub hp.one_le,
        Nat.cast_one, ← neg_sub (p : ℝ) 1, inv_neg]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

def denominator (n : ℕ) : ℤ :=
  if n % 2 = 0 then 0 else signedDen 19 n

theorem denominator_eq {n : ℕ} (hn : 1 ≤ n) (hu : n < 1048576) :
    ((denominator n : ℤ) : ℝ)⁻¹ = sievedCoefficient 2 n := by
  have hc : n.Coprime 2 ↔ n % 2 = 1 := Nat.coprime_two_right.trans Nat.odd_iff
  change _ = if n.Coprime 2 then (moebius n : ℝ) / (n.totient : ℝ) else 0
  by_cases h : n % 2 = 0
  · have h' : ¬n.Coprime 2 := mt hc.mp (by omega)
    simp [denominator, h, h']
  · rw [denominator, ite_eq_right h, ite_eq_left (hc.mpr (by omega))]
    exact signedDen_eq 19 n hn hu.le hu

/-- Round the signed coefficient down at scale 10^9. -/
def roundedInv (z : ℤ) : ℤ :=
  if z < 0 then (-1000000000 : ℤ) / (-z) else (1000000000 : ℤ) / z

theorem roundedInv_le (z : ℤ) :
    (roundedInv z : ℝ) ≤ 1000000000 * (z : ℝ)⁻¹ := by
  rcases lt_trichotomy z 0 with hz | hz | hz
  · rw [roundedInv, ite_eq_left hz]
    have hpos : 0 < (-z : ℤ) := neg_pos.mpr hz
    have h : (((-1000000000 : ℤ) / (-z) : ℤ) : ℝ) * ((-z : ℤ) : ℝ) ≤ -1000000000 := by
      exact_mod_cast Int.ediv_mul_le (-1000000000) hpos.ne'
    have hp : (0 : ℝ) < ((-z : ℤ) : ℝ) := by exact_mod_cast hpos
    refine ((le_div_iff₀ hp).mpr h).trans_eq ?_
    rw [Int.cast_neg, div_eq_mul_inv, inv_neg, neg_mul_neg]
  · simp [hz, roundedInv]
  · rw [roundedInv, ite_eq_right hz.not_gt, ← div_eq_mul_inv]
    apply (le_div_iff₀ (by exact_mod_cast hz : (0 : ℝ) < z)).mpr
    exact_mod_cast Int.ediv_mul_le 1000000000 hz.ne'

def weight (n : ℕ) : ℤ := roundedInv (denominator n)

theorem weight_le {n : ℕ} (hn : 1 ≤ n) (hu : n < 1048576) :
    (weight n : ℝ) ≤ 1000000000 * sievedCoefficient 2 n := by
  rw [← denominator_eq hn hu]
  exact roundedInv_le _

end CentralRamp.Explicit.MassCheck

end

section

/-! A lower affine function of log y for the mass of modulus 2.
The two integers recording the slope and intercept suffice between blocks. -/

open Finset AquilaHinge Conjectures.Goldbach.GmUnsmoothPsiApAux

namespace CentralRamp.Explicit.MassCheck

def posPart (n : ℕ) : ℕ := (weight n).toNat
def negPart (n : ℕ) : ℕ := (-weight n).toNat

def blockSum (f : ℕ → ℕ) (a w : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i s => s + f (a + i)) w

def carryNeg (a w : ℕ) (s : ℤ × ℤ) : ℤ × ℤ :=
  let q : ℤ := blockSum negPart a w
  (s.1 - q, s.2 - q * logLo a)

def advance (a w : ℕ) (s : ℤ × ℤ) : ℤ × ℤ :=
  let p : ℤ := blockSum posPart a w
  let z := carryNeg a w s
  (z.1 + p, z.2 + p * logHi (a+w-1))

/-- Only charge the new negative rows on the current interval. -/
def pass (a w : ℕ) (s : ℤ × ℤ) : Prop :=
  let z := carryNeg a w s
  a+w ≤ 5 ∨ 1310000000000000 + z.2 ≤
    z.1 * (if z.1 < 0 then (logHi (a+w) : ℤ) else logLo a)

instance (a w : ℕ) (s : ℤ × ℤ) : Decidable (pass a w s) := by
  unfold pass
  infer_instance

def scan (w : ℕ) (out : ℤ × ℤ) : ℕ → ℕ → ℤ × ℤ → Bool
  | 0, _, s => decide (s = out)
  | k+1, a, s => decide (pass a w s) && scan w out k (a+w) (advance a w s)

noncomputable section

def L (y : ℝ) : ℝ := 1000000 * Real.log y

def row (y : ℝ) (d : ℕ) : ℝ :=
  (1000000000 * sievedCoefficient 2 d) * max 0 (L y - L d)

def line (s : ℤ × ℤ) (y : ℝ) : ℝ := (s.1 : ℝ) * L y - s.2

def partialMass (a : ℕ) (y : ℝ) : ℝ := ∑ d ∈ Ico 1 a, row y d

/-- All real cutoffs below a have been checked. The affine bound is carried
forward for every larger cutoff, so the next proof needs no earlier sums. -/
structure Landing (a : ℕ) (s : ℤ × ℤ) : Prop where
  start : 1 ≤ a
  bound : ∀ y : ℝ, (a : ℝ) ≤ y → line s y ≤ partialMass a y
  done : ∀ y : ℝ, 5 ≤ y → y < a → (131 : ℝ)/100 ≤ mass 2 y

theorem blockSum_eq (f : ℕ → ℕ) (a w : ℕ) :
    blockSum f a w = ∑ d ∈ Ico a (a+w), f d := by
  induction w with
  | zero => simp [blockSum]
  | succ w ih =>
    change blockSum f a w + f (a+w) = ∑ d ∈ Ico a (a+w+1), f d
    rw [ih, sum_Ico_succ_top (by omega)]

theorem log_bounds {a : ℕ} (ha : 1 ≤ a) :
    (logLo a : ℝ) ≤ L a ∧ L a ≤ logHi a := by
  obtain ⟨hl, hu⟩ := logLo_le_log_le_logHi ha
  unfold L
  constructor <;> linarith

theorem L_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : L x ≤ L y :=
  mul_le_mul_of_nonneg_left (Real.log_le_log hx hxy) (by norm_num)

theorem prefix_eq {a : ℕ} {y : ℝ} (hy : 1 ≤ y) (ha : y < a) :
    partialMass a y = 1000000000000000 * mass 2 y := by
  have hy0 := zero_le_one.trans hy
  have hfloor : ⌊y⌋₊ < a := (Nat.floor_lt hy0).mpr ha
  have hsub : Icc 1 ⌊y⌋₊ ⊆ Ico 1 a := by
    intro d hd
    have := mem_Icc.mp hd
    rw [mem_Ico]
    omega
  unfold partialMass
  rw [← sum_subset hsub, mass_eq_sieved, mul_sum]
  · refine sum_congr rfl fun d hd => ?_
    obtain ⟨hd1, hd2⟩ := mem_Icc.mp hd
    have hm := L_mono (by exact_mod_cast hd1 : (0 : ℝ) < d) ((Nat.le_floor_iff hy0).mp hd2)
    rw [row, max_eq_right (sub_nonneg.mpr hm)]
    unfold L
    ring
  · intro d hd hnot
    have hd' : ⌊y⌋₊ < d := by
      rw [mem_Icc] at hnot
      have := mem_Ico.mp hd
      omega
    have hm := L_mono (zero_lt_one.trans_le hy) ((Nat.floor_lt hy0).mp hd').le
    rw [row, max_eq_left (sub_nonpos.mpr hm), mul_zero]

theorem row_lower {y u v : ℝ} {d : ℕ} (hd : 1 ≤ d) (hu : d < 1048576)
    (hlo : u ≤ max 0 (L y - L d)) (hhi : max 0 (L y - L d) ≤ v) :
    (posPart d : ℝ) * u - (negPart d : ℝ) * v ≤ row y d := by
  have hsplit : (posPart d : ℤ) - (negPart d : ℤ) = weight d := by
    unfold posPart negPart
    omega
  have hr : (posPart d : ℝ) - (negPart d : ℝ) = (weight d : ℝ) := by
    exact_mod_cast hsplit
  calc
    _ ≤ (posPart d : ℝ) * max 0 (L y - L d) - (negPart d : ℝ) * max 0 (L y - L d) :=
      sub_le_sub (mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg _))
    _ ≤ _ := by
      rw [← sub_mul, hr, row]
      exact mul_le_mul_of_nonneg_right (weight_le hd hu) (le_max_left _ _)

theorem block_lower {a w : ℕ} {y u : ℝ} (ha : 1 ≤ a) (hw : 1 ≤ w)
    (hcap : a+w ≤ 1048576) (hy : (a : ℝ) ≤ y)
    (hu : u ≤ max 0 (L y - logHi (a+w-1))) :
    (blockSum posPart a w : ℝ) * u -
      (blockSum negPart a w : ℝ) * (L y - logLo a) ≤
      ∑ d ∈ Ico a (a+w), row y d := by
  rw [blockSum_eq, blockSum_eq, Nat.cast_sum, Nat.cast_sum, sum_mul, sum_mul, ← sum_sub_distrib]
  refine sum_le_sum fun d hd => ?_
  obtain ⟨hd1, hd2⟩ := mem_Ico.mp hd
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (ha.trans hd1)
  have hdl : (logLo a : ℝ) ≤ L d :=
    (log_bounds ha).1.trans (L_mono ha0 (Nat.cast_le.mpr hd1))
  have hdu : L d ≤ logHi (a+w-1) :=
    (L_mono hd0 (Nat.cast_le.mpr (show d ≤ a+w-1 by omega))).trans (log_bounds (by omega)).2
  have hyl : (logLo a : ℝ) ≤ L y := (log_bounds ha).1.trans (L_mono ha0 hy)
  exact row_lower (ha.trans hd1) (hd2.trans_le hcap)
    (hu.trans (max_le_max le_rfl (sub_le_sub_left hdu _)))
    (max_le (sub_nonneg.mpr hyl) (sub_le_sub_left hdl _))

theorem pass_bound {a w : ℕ} {s : ℤ × ℤ} {y : ℝ} (hp : pass a w s)
    (ha : 1 ≤ a) (hy : 5 ≤ y) (hlo : (a : ℝ) ≤ y) (hhi : y < ((a+w : ℕ) : ℝ)) :
    1310000000000000 ≤ line (carryNeg a w s) y := by
  let z := carryNeg a w s
  have hl : (logLo a : ℝ) ≤ L y :=
    (log_bounds ha).1.trans (L_mono (by exact_mod_cast ha) hlo)
  have hu : L y ≤ logHi (a+w) :=
    (L_mono (by linarith : 0 < y) hhi.le).trans (log_bounds (by omega)).2
  have hlarge : 5 < a+w := by exact_mod_cast (hy.trans_lt hhi)
  have htest : (1310000000000000 : ℤ) + z.2 ≤ z.1 *
      (if z.1 < 0 then (logHi (a+w) : ℤ) else logLo a) :=
    Or.resolve_left hp (not_le.mpr hlarge)
  change 1310000000000000 ≤ (z.1 : ℝ) * L y - z.2
  rw [le_sub_iff_add_le]
  by_cases hz : z.1 < 0
  · rw [ite_eq_left hz] at htest
    refine le_trans ?_ (mul_le_mul_of_nonpos_left hu (by exact_mod_cast hz.le : (z.1 : ℝ) ≤ 0))
    exact_mod_cast htest
  · rw [ite_eq_right hz] at htest
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by exact_mod_cast (not_lt.mp hz) : (0 : ℝ) ≤ z.1))
    exact_mod_cast htest

theorem initial : Landing 1 (0, 0) := by
  refine ⟨le_rfl, ?_, ?_⟩
  · intro y _
    simp [line, partialMass]
  · intro y hy h
    norm_num at h
    linarith

theorem Landing.step {a w : ℕ} {s : ℤ × ℤ} (h : Landing a s)
    (hw : 1 ≤ w) (hcap : a+w ≤ 1048576) (hp : pass a w s) :
    Landing (a+w) (advance a w s) := by
  have ha := h.start
  have hsplit (y : ℝ) : partialMass (a+w) y =
      partialMass a y + ∑ d ∈ Ico a (a+w), row y d :=
    (sum_Ico_consecutive (row y) ha (Nat.le_add_right a w)).symm
  refine ⟨by omega, ?_, ?_⟩
  · intro y hy
    have hlo : (a : ℝ) ≤ y := (Nat.cast_le.mpr (Nat.le_add_right a w)).trans hy
    have hb := block_lower ha hw hcap hlo (le_max_right _ _)
    rw [hsplit]
    refine le_trans (le_of_eq ?_) (add_le_add (h.bound y hlo) hb)
    simp only [line, advance, carryNeg, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    ring
  · intro y hy hhi
    rcases lt_or_ge y (a : ℝ) with hlt | hlo
    · exact h.done y hy hlt
    have hb := block_lower ha hw hcap hlo (le_max_left _ _)
    have hline : line (carryNeg a w s) y ≤ partialMass (a+w) y := by
      rw [hsplit]
      refine le_trans (le_of_eq ?_) (add_le_add (h.bound y hlo) hb)
      simp only [line, carryNeg, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
      ring
    have hc := (pass_bound hp ha hy hlo hhi).trans hline
    rw [prefix_eq (by linarith : 1 ≤ y) hhi] at hc
    linarith only [hc]

theorem Landing.scan {a w n : ℕ} {s out : ℤ × ℤ} (h : Landing a s) (hw : 1 ≤ w)
    (hcap : a+w*n ≤ 1048576) (ht : MassCheck.scan w out n a s = true) :
    Landing (a+w*n) out := by
  induction n generalizing a s with
  | zero =>
    simp only [MassCheck.scan, decide_eq_true_eq] at ht
    subst out
    simpa using h
  | succ n ih =>
    rw [MassCheck.scan, Bool.and_eq_true, decide_eq_true_eq] at ht
    rw [Nat.mul_succ] at hcap ⊢
    rw [show a+(w*n+w) = a+w+w*n by omega]
    exact ih (h.step hw (by omega) ht.1) (by omega) ht.2

end
end CentralRamp.Explicit.MassCheck

end
