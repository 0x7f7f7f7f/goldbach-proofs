import Mathlib

/- Counterexample, certificate data and test bases for A234359 by Dev Singh.
   https://isitsolved.com/journal/2612.00911/suns-conjecture-in-oeis-a234359-with-a-8-n-8-5-fails
   https://github.com/DevSingh05/math/tree/main/oeis-a234359
   The blocks use the MIT-licensed n35408.txt in k order, encoding -1 as 1.
   Adapted the totient code from Refute9d3b70abb621a0e4791d6de3.Verifier
   and the compositeness tests from Refuted96fcf66a0be35d0dd3084a1.Verifier
   in https://github.com/CGandGameEngineLearner/goldbach-proofs
   with exponents 3 * phi k and 3 * (phi (35408 - k) / 2).
-/

/- SPDX-License-Identifier: Apache-2.0
   Adapted from the A234361 checker by chorispora in goldbach-proofs,
   cd6088b4dfe97b8fefd49c88b1a91b13b423ef6b, itself adapted from the
   kernel certificate by tictaqqn, Left to Solve, pull request 334867.
   Copyright 2026 Guillaume Baud and the Left to Solve contributors.
   Apache License 2.0, see LICENSE.
-/

namespace Sun35408.Tot

/-- force x f = f x, but the kernel must evaluate x to a literal before it continues with f. -/
def force {α : Type} (x : ℕ) (f : ℕ → α) : α :=
  Nat.casesOn (motive := fun _ => α) x (f 0) (fun y => f (Nat.succ y))

theorem force_eq {α : Type} (x : ℕ) (f : ℕ → α) : force x f = f x := by
  cases x <;> rfl

/-! ### Totient -/

/-- All primes below 317. -/
def primes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313]

/-- The product of all primes below 317. -/
def primorial : ℕ := 61076929465933196099278943388997855150356143888238371488665496574810764573680243467182799164806563626522181311132959748531230210

theorem small_primes : ∀ q < 19, q.Prime → q ∈ [2, 3, 5, 7, 11, 13, 17] := by
  decide +kernel

theorem prime_small {p : ℕ} (h2 : 2 ≤ p) (h3 : p < 361)
    (h : ∀ d ∈ [2, 3, 5, 7, 11, 13, 17], d ∣ p → d = p) : p.Prime := by
  by_contra hnp
  have hmf : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hsq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hlt : p.minFac < 19 := by
    by_contra hge
    have h19 : 19 ≤ p.minFac := by omega
    have h4 : 19 ^ 2 ≤ p.minFac ^ 2 := Nat.pow_le_pow_left h19 2
    norm_num at h4
    omega
  have heq : p.minFac = p := h _ (small_primes _ hlt hmf) (Nat.minFac_dvd p)
  rw [heq] at hmf
  exact hnp hmf

theorem primes_check : ∀ p ∈ primes,
    2 ≤ p ∧ p < 361 ∧ ∀ d ∈ [2, 3, 5, 7, 11, 13, 17], d ∣ p → d = p := by
  decide +kernel

theorem primes_prime : ∀ p ∈ primes, p.Prime := fun p hp =>
  prime_small (primes_check p hp).1 (primes_check p hp).2.1 (primes_check p hp).2.2

theorem primorial_sieve : ∀ q < 317, q ∣ primorial ∨ q < 2 ∨
    ∃ d ∈ [2, 3, 5, 7, 11, 13, 17], d < q ∧ d ∣ q := by
  decide +kernel

theorem primorial_dvd (q : ℕ) (hq : q < 317) (hp : q.Prime) : q ∣ primorial := by
  rcases primorial_sieve q hq with h | h | ⟨d, hd, hlt, hdvd⟩
  · exact h
  · exact absurd hp.two_le (by omega)
  · rcases (Nat.dvd_prime hp).mp hdvd with h1 | h1
    · rw [h1] at hd
      exact absurd hd (by decide)
    · omega

theorem prime_of_gcd {m : ℕ} (h1 : 1 < m) (h2 : m < 100489) (hg : Nat.gcd m primorial = 1) :
    m.Prime := by
  by_contra hnp
  have hmf : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
  have hlt : m.minFac < 317 := by
    by_contra hge
    have h317 : 317 ≤ m.minFac := by omega
    have h3 : 317 ^ 2 ≤ m.minFac ^ 2 := Nat.pow_le_pow_left h317 2
    norm_num at h3
    omega
  have hd : m.minFac ∣ Nat.gcd m primorial :=
    Nat.dvd_gcd (Nat.minFac_dvd m) (primorial_dvd _ hlt hmf)
  rw [hg] at hd
  exact hmf.one_lt.ne' (Nat.dvd_one.mp hd)

/-- Bit number p of primeMask is set exactly when p is a prime below 317. -/
def primeMask : ℕ := 21120004936653797289958996836891782508097199337656493839345182062015381233175407211930446342316

theorem primeMask_check : ∀ m < 317, Nat.land (Nat.shiftRight primeMask m) 1 = 1 →
    2 ≤ m ∧ m < 361 ∧ ∀ d ∈ [2, 3, 5, 7, 11, 13, 17], d ∣ m → d = m := by
  decide +kernel

/-- The totient of m if m = 1 or m is recognised as a prime (either no prime factor below 317 and
m < 317 ^ 2, or m < 317 and its bit in primeMask is set), and 0 otherwise.  (Written with cond,
Nat.beq, Nat.ble and the bare Nat operations: the kernel evaluates these directly; an if on a
decidable proposition is several times slower.) -/
def totBase (m : ℕ) : ℕ :=
  cond (Nat.beq m 1) 1
    (cond (Nat.beq (Nat.gcd m primorial) 1) (cond (Nat.ble 100489 m) 0 (Nat.sub m 1))
      (cond (Nat.ble m 316)
        (cond (Nat.beq (Nat.land (Nat.shiftRight primeMask m) 1) 1) (Nat.sub m 1) 0) 0))

theorem totBase_sound (m : ℕ) (h : totBase m ≠ 0) : Nat.totient m = totBase m := by
  unfold totBase at h ⊢
  cases h1 : Nat.beq m 1 with
  | true =>
    rw [Nat.eq_of_beq_eq_true h1]
    exact Nat.totient_one
  | false =>
    rw [h1, cond_false] at h
    rw [cond_false]
    cases h2 : Nat.beq (Nat.gcd m primorial) 1 with
    | false =>
      rw [h2, cond_false] at h
      rw [cond_false]
      cases h5 : Nat.ble m 316 with
      | false => rw [h5] at h; exact absurd rfl h
      | true =>
        rw [h5, cond_true] at h
        rw [cond_true]
        cases h6 : Nat.beq (Nat.land (Nat.shiftRight primeMask m) 1) 1 with
        | false => rw [h6] at h; exact absurd rfl h
        | true =>
          rw [cond_true]
          have hle : m ≤ 316 := Nat.le_of_ble_eq_true h5
          obtain ⟨h7, h8, h9⟩ := primeMask_check m (by omega) (Nat.eq_of_beq_eq_true h6)
          exact Nat.totient_prime (prime_small h7 h8 h9)
    | true =>
      rw [h2, cond_true] at h
      rw [cond_true]
      cases h3 : Nat.ble 100489 m with
      | true => rw [h3] at h; exact absurd rfl h
      | false =>
        rw [cond_false]
        have hg : Nat.gcd m primorial = 1 := Nat.eq_of_beq_eq_true h2
        have hm1 : m ≠ 1 := Nat.ne_of_beq_eq_false h1
        have hlt : m < 100489 := by
          have h4 : ¬ (100489 ≤ m) := fun hle => by
            rw [Nat.ble_eq_true_of_le hle] at h3
            exact Bool.noConfusion h3
          omega
        have hm : 1 < m := by
          rcases Nat.lt_or_ge 1 m with h' | h'
          · exact h'
          · have h0 : m = 0 := by omega
            rw [h0, Nat.gcd_zero_left] at hg
            exact absurd hg (by decide)
        exact Nat.totient_prime (prime_of_gcd hm hlt hg)

/-- pe - pe / p is the totient of pe when pe divides a power of the prime p. -/
theorem totient_of_dvd_prime_pow {p pe j : ℕ} (hp : p.Prime) (h : pe ∣ p ^ j) :
    Nat.totient pe = pe - pe / p := by
  obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp h
  cases i with
  | zero => rw [pow_zero, Nat.totient_one, Nat.div_eq_of_lt hp.one_lt, Nat.sub_zero]
  | succ i =>
    rw [Nat.totient_prime_pow_succ hp, pow_succ, Nat.mul_div_cancel _ hp.pos, Nat.mul_sub_one]

/-- Splits m = pe * q, where pe (a power of the prime p) must be coprime to q, multiplies acc by
the totient of pe and finishes with totBase q or continues with k on q.  0 means failure. -/
def strip (p pe m acc : ℕ) (k : ℕ → ℕ → ℕ) : ℕ :=
  force (Nat.div m pe) fun q =>
    cond (Nat.beq (Nat.gcd pe q) 1)
      (force (Nat.mul acc (Nat.sub pe (Nat.div pe p))) fun acc' =>
        force (totBase q) fun t => cond (Nat.ble 1 t) (Nat.mul acc' t) (k q acc'))
      0

/-- totA ps m acc = acc * totient m, by trial division by the primes of the list ps (structural
recursion on the list); the value 0 means failure. -/
def totA : List ℕ → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | p :: rest, m, acc =>
    force (Nat.gcd m (Nat.pow p 17)) fun pe =>
      cond (Nat.beq pe 1) (totA rest m acc) (strip p pe m acc (totA rest))

theorem totA_sound : ∀ (ps : List ℕ) (m acc : ℕ), (∀ p ∈ ps, p.Prime) → totA ps m acc ≠ 0 →
    totA ps m acc = acc * Nat.totient m := by
  intro ps
  induction ps with
  | nil => intro m acc _ h; exact absurd rfl h
  | cons p rest ih =>
    intro m acc hps h
    have hp : p.Prime := hps p (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, q.Prime := fun q hq => hps q (List.mem_cons_of_mem _ hq)
    rw [totA, force_eq] at h ⊢
    cases h1 : Nat.beq (Nat.gcd m (Nat.pow p 17)) 1 with
    | true =>
      rw [h1] at h
      exact ih m acc hrest h
    | false =>
      rw [h1] at h
      have hpe : Nat.totient (Nat.gcd m (Nat.pow p 17)) =
          Nat.gcd m (Nat.pow p 17) - Nat.gcd m (Nat.pow p 17) / p :=
        totient_of_dvd_prime_pow hp (Nat.gcd_dvd_right m (p ^ 17))
      have hm : Nat.gcd m (Nat.pow p 17) * (m / Nat.gcd m (Nat.pow p 17)) = m :=
        Nat.mul_div_cancel' (Nat.gcd_dvd_left m _)
      generalize Nat.gcd m (Nat.pow p 17) = pe at h hpe hm ⊢
      show strip p pe m acc (totA rest) = _
      have h' : strip p pe m acc (totA rest) ≠ 0 := h
      unfold strip at h' ⊢
      rw [force_eq] at h' ⊢
      cases h2 : Nat.beq (Nat.gcd pe (Nat.div m pe)) 1 with
      | false => rw [h2] at h'; exact absurd rfl h'
      | true =>
        rw [h2, cond_true, force_eq, force_eq] at h'
        rw [cond_true, force_eq, force_eq]
        have hcop : Nat.Coprime pe (m / pe) := Nat.eq_of_beq_eq_true h2
        have hphi : Nat.totient m = (pe - pe / p) * Nat.totient (m / pe) := by
          conv_lhs => rw [← hm]
          rw [Nat.totient_mul hcop, hpe]
        rw [hphi, ← Nat.mul_assoc]
        cases h3 : Nat.ble 1 (totBase (Nat.div m pe)) with
        | true =>
          have h0 : totBase (m / pe) ≠ 0 := by
            have h4 : 1 ≤ totBase (m / pe) := Nat.le_of_ble_eq_true h3
            omega
          rw [cond_true]
          show acc * (pe - pe / p) * totBase (m / pe) = acc * (pe - pe / p) * Nat.totient (m / pe)
          rw [totBase_sound _ h0]
        | false =>
          rw [h3, cond_false] at h'
          rw [cond_false]
          exact ih _ _ hrest h'

/-- Kernel-friendly totient: phi m = Nat.totient m unless phi m = 0. -/
def phi (m : ℕ) : ℕ :=
  force (totBase m) fun t => cond (Nat.ble 1 t) t (totA primes m 1)

theorem phi_sound (m : ℕ) (h : phi m ≠ 0) : Nat.totient m = phi m := by
  unfold phi at h ⊢
  rw [force_eq] at h ⊢
  cases h1 : Nat.ble 1 (totBase m) with
  | true =>
    have h0 : totBase m ≠ 0 := by
      have := Nat.le_of_ble_eq_true h1
      omega
    exact totBase_sound m h0
  | false =>
    rw [h1] at h
    show _ = totA primes m 1
    rw [totA_sound primes m 1 primes_prime h, Nat.one_mul]

/-- x ^ 256 % N as eight nested squarings. -/
def sq8 (x N : ℕ) : ℕ :=
  Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow
    (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow x 2) N) 2) N) 2) N) 2) N) 2) N) 2) N) 2)
    N) 2) N

theorem sq8_eq (x N : ℕ) : sq8 x N = x ^ 256 % N := by
  have h : ∀ y k : ℕ, Nat.mod (Nat.pow (y ^ k % N) 2) N = y ^ (k * 2) % N := by
    intro y k
    show (y ^ k % N) ^ 2 % N = y ^ (k * 2) % N
    rw [← Nat.pow_mod, ← pow_mul]
  have h0 : Nat.mod (Nat.pow x 2) N = x ^ 2 % N := rfl
  unfold sq8
  rw [h0, h, h, h, h, h, h, h]

end Sun35408.Tot

/-
Fermat lemma adapted from the A234309 proof by Dev Pratap Singh.
https://github.com/DevSingh05/oeis-a234309
MIT License

Copyright (c) 2026 Dev Pratap Singh

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the Software), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED 'AS IS', WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

namespace Sun35408.Cert

/-- `force f x = f x`, but written so that the kernel evaluates `x` to a numeral before
calling `f`. -/
def force {α : Type} (f : ℕ → α) : ℕ → α
  | 0 => f 0
  | t + 1 => f (t + 1)

theorem force_eq {α : Type} (f : ℕ → α) (x : ℕ) : force f x = f x := by cases x <;> rfl

/- ## Repeated squaring -/

/-- `a ↦ a^2 % m`, `i` times. -/
def sqTail (m : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | i + 1, a => force (sqTail m i) (a * a % m)

theorem sqTail_modEq (m : ℕ) : ∀ i a, sqTail m i a ≡ a ^ 2 ^ i [MOD m] := by
  intro i
  induction i with
  | zero => intro a; simp [sqTail, Nat.ModEq]
  | succ i ih =>
    intro a
    rw [sqTail, force_eq]
    refine (ih _).trans ?_
    have h : a * a % m ≡ a * a [MOD m] := Nat.mod_modEq _ _
    calc (a * a % m) ^ 2 ^ i ≡ (a * a) ^ 2 ^ i [MOD m] := h.pow _
      _ = a ^ 2 ^ (i + 1) := by rw [← pow_two, ← pow_mul, pow_succ, mul_comm]


def batches (m : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | i + 1, a => force (batches m i) (Sun35408.Tot.sq8 a m)

theorem batches_spec (m : ℕ) : ∀ i a, batches m i a ≡ a ^ 2 ^ (8 * i) [MOD m] := by
  intro i
  induction i with
  | zero => intro a; simp [batches, Nat.ModEq]
  | succ i ih =>
    intro a
    rw [batches, force_eq, Sun35408.Tot.sq8_eq]
    refine (ih _).trans ?_
    have hh : a ^ 256 % m ≡ a ^ 256 [MOD m] := Nat.mod_modEq _ _
    refine (hh.pow (2 ^ (8 * i))).trans ?_
    rw [← pow_mul, show 8 * (i + 1) = 8 + 8 * i by omega, pow_add] <;> rfl

def sqLoop (m i a : ℕ) : ℕ :=
  force (sqTail m (i % 8)) (batches m (i / 8) a)

theorem sqLoop_modEq (m i a : ℕ) : sqLoop m i a ≡ a ^ 2 ^ i [MOD m] := by
  rw [sqLoop, force_eq]
  refine (sqTail_modEq _ _ _).trans ?_
  refine ((batches_spec m (i / 8) a).pow (2 ^ (i % 8))).trans ?_
  rw [← pow_mul, ← pow_add, Nat.div_add_mod] <;> rfl

/- ## The Fermat test for `2^(lo+d) + 2^lo - 1` -/

/-- `true` means: `N = 2^(lo+d) + 2^lo - 1` is greater than `b > 0` and `b^(N+1)` is not `b^2`
mod `N`. Here `b^(N+1) = b^(2^lo) * b^(2^(lo+d))` is computed by `lo + d` squarings. -/
def fermatBad (b lo d : ℕ) : Bool :=
  force (fun N =>
    force (fun a =>
      force (fun c => decide (0 < b) && decide (b < N) && (a * c % N != b * b % N)) (sqLoop N d a))
      (sqLoop N lo b))
    (2 ^ (lo + d) + 2 ^ lo - 1)

theorem not_prime_of_fermatBad {b lo d : ℕ} (h : fermatBad b lo d = true) :
    ¬ (2 ^ (lo + d) + 2 ^ lo - 1).Prime := by
  intro hp
  simp only [fermatBad, force_eq, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨hb0, hbN⟩, hne⟩ := h
  set N := 2 ^ (lo + d) + 2 ^ lo - 1 with hN
  have hpos1 : 0 < 2 ^ (lo + d) := Nat.pow_pos (by norm_num)
  have hpos2 : 0 < 2 ^ lo := Nat.pow_pos (by norm_num)
  have hN1 : N + 1 = 2 ^ lo + 2 ^ (lo + d) := by omega
  have ha : sqLoop N lo b ≡ b ^ 2 ^ lo [MOD N] := sqLoop_modEq N lo b
  have hc : sqLoop N d (sqLoop N lo b) ≡ b ^ 2 ^ (lo + d) [MOD N] := by
    refine (sqLoop_modEq N d _).trans ?_
    calc sqLoop N lo b ^ 2 ^ d ≡ (b ^ 2 ^ lo) ^ 2 ^ d [MOD N] := ha.pow _
      _ = b ^ 2 ^ (lo + d) := by rw [← pow_mul, ← pow_add]
  have hprod : sqLoop N lo b * sqLoop N d (sqLoop N lo b) ≡ b ^ (N + 1) [MOD N] := by
    rw [hN1, pow_add]; exact ha.mul hc
  have hf : b ^ (N + 1) ≡ b * b [MOD N] := by
    have hcop : Nat.Coprime b N :=
      ((Nat.Prime.coprime_iff_not_dvd hp).2 fun hd => by
        have := Nat.le_of_dvd hb0 hd; omega).symm
    have h1 : b ^ (N - 1) ≡ 1 [MOD N] := by
      have := Nat.ModEq.pow_totient hcop
      rwa [Nat.totient_prime hp] at this
    have h3 : b ^ (N + 1) = b ^ (N - 1) * (b * b) := by
      rw [show N + 1 = (N - 1) + 2 by omega, pow_add, pow_two]
    rw [h3]
    simpa using h1.mul_right (b * b)
  exact hne (hprod.trans hf)

/- ## Compositeness certificates for `2^x + 2^y - 1` -/

/-- The Fermat test to base `b` for `2^x + 2^y - 1`, whichever of `x`, `y` is larger. -/
def fermatXY (b x y : ℕ) : Bool :=
  if y ≤ x then fermatBad b y (x - y) else fermatBad b x (y - x)

theorem not_prime_of_fermatXY {b x y : ℕ} (h : fermatXY b x y = true) :
    ¬ (2 ^ x + 2 ^ y - 1).Prime := by
  unfold fermatXY at h
  split_ifs at h with hxy
  · have := not_prime_of_fermatBad h
    rwa [show y + (x - y) = x by omega] at this
  · have := not_prime_of_fermatBad h
    rwa [show x + (y - x) = y by omega, add_comm (2 ^ y)] at this

/-- Certificate check for `2^x + 2^y - 1` is not prime: `q = 0` asks for the Fermat test to
base 2, `q = 1` to base 3 (needed when `x = y`: a Mersenne number `2^(x+1) - 1` with `x + 1` prime
passes the base-2 test), and any other `q` must be a nontrivial divisor. -/
def certOK (x y q : ℕ) : Bool :=
  if q = 0 then fermatXY 2 x y
  else if q = 1 then fermatXY 3 x y
  else force (fun N => decide (q < N) && (N % q == 0)) (2 ^ x + 2 ^ y - 1)

theorem not_prime_of_certOK {x y q : ℕ} (h : certOK x y q = true) :
    ¬ (2 ^ x + 2 ^ y - 1).Prime := by
  unfold certOK at h
  split_ifs at h with hq0 hq1
  · exact not_prime_of_fermatXY h
  · exact not_prime_of_fermatXY h
  · intro hp
    simp only [force_eq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨h2, h3⟩ := h
    have hdvd : q ∣ 2 ^ x + 2 ^ y - 1 := Nat.dvd_of_mod_eq_zero h3
    rcases (Nat.dvd_prime hp).1 hdvd with h | h <;> omega

end Sun35408.Cert

namespace Sun35408

def test (x y w : ℕ) : Bool :=
  if w = 0 then Sun35408.Cert.fermatXY (if x = y then 5 else 2) (3*x) (3*y)
  else if w = 1 then
    let t := 8 ^ Nat.gcd x y
    Sun35408.Cert.certOK (3*x) (3*y) (t*t - t + 1)
  else Sun35408.Cert.certOK (3*x) (3*y) w

theorem test_sound {x y w : ℕ} (h : test x y w = true) :
    ¬ Nat.Prime (8^x + 8^y - 1) := by
  have hc : ¬ Nat.Prime (2^(3*x) + 2^(3*y) - 1) := by
    unfold test at h
    split at h
    · exact Sun35408.Cert.not_prime_of_fermatXY h
    · split at h <;> exact Sun35408.Cert.not_prime_of_certOK h
  rw [pow_mul, pow_mul] at hc
  exact hc

def single (k w : ℕ) : Bool :=
  Sun35408.Tot.force (Sun35408.Tot.phi k) fun x =>
    Sun35408.Tot.force (Sun35408.Tot.phi (35408 - k)) fun y =>
      Nat.ble 1 x && (Nat.ble 1 y && test x (y/2) w)

def good (k : ℕ) : Prop :=
  ¬ Nat.Prime (8 ^ Nat.totient k + 8 ^ (Nat.totient (35408-k) / 2) - 1)

theorem single_sound {k w : ℕ} (h : single k w = true) : good k := by
  simp only [single, Sun35408.Tot.force_eq, Bool.and_eq_true] at h
  obtain ⟨hk, hn, ok⟩ := h
  have hk' : Sun35408.Tot.phi k ≠ 0 := Nat.ne_of_gt (Nat.le_of_ble_eq_true hk)
  have hn' : Sun35408.Tot.phi (35408-k) ≠ 0 := Nat.ne_of_gt (Nat.le_of_ble_eq_true hn)
  unfold good
  rw [Sun35408.Tot.phi_sound k hk', Sun35408.Tot.phi_sound (35408-k) hn']
  exact test_sound ok

def check : ℕ → List ℕ → Bool
  | _, [] => true
  | k, w :: rest => single k w && check (k+1) rest

def covers (lo hi : ℕ) : Prop := ∀ k, lo ≤ k → k < hi → good k

theorem block {lo hi : ℕ} (ws : List ℕ) (len : lo + ws.length = hi)
    (ok : check lo ws = true) : covers lo hi := by
  induction ws generalizing lo with
  | nil =>
    simp only [List.length_nil] at len
    intro k hl hh
    omega
  | cons w ws ih =>
    simp only [List.length_cons] at len
    rw [check, Bool.and_eq_true] at ok
    intro k hl hh
    rcases hl.eq_or_lt with h | h
    · subst k
      exact single_sound ok.1
    · exact ih (lo := lo + 1) (by omega) ok.2 k h hh

theorem join {lo mid hi : ℕ} (left : covers lo mid) (right : covers mid hi) :
    covers lo hi := by
  intro k hl hh
  by_cases h : k < mid
  · exact left k hl h
  · exact right k (by omega) hh

end Sun35408
