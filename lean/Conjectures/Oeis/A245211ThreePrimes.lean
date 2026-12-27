import Mathlib

/-!
# Excluding exactly three prime divisors for the fixed points of OEIS A245211

The sequence and original question are due to Jaroslav Krizek (OEIS A245211).
The elementary moment expansion is adapted from this project's earlier proof of
Goldbach L-oeis-a245211-support-region. It is included here in its own namespace.
This proof does not need an upper bound on either the input or its exponents.
The concluding bounded checks are proved by kernel reduction.

Source https://oeis.org/A245211, Jaroslav Krizek and contributors, CC BY-SA 4.0.
The parent statement is from the Formal Conjectures Authors, OEIS/245211.lean.
Mar Allen Sugui, https://doi.org/10.5281/zenodo.24437886, proves the
exclusion of other fixed points with at most six prime factors counted
with multiplicity. Parity and squarefree restrictions occur also in
https://github.com/umaia1234/agentic-conjectures/tree/96ea0039d9dc3a1940b9d5ec1cbe616ed58d1da2/problems/oeis-a245211 .
The present proof treats three different primes, allowing all exponents.
It formalizes the same conclusion as this project's earlier private
allocation and split arguments. No result on larger supports is assumed.
-/

namespace TripleDivisorMoment

namespace OeisAltTwo

open Finset

/-- The full weighted sum, including the top divisor. -/
def moment (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d * d.divisors.card

theorem moment_mul {m n : ℕ} (hc : m.Coprime n) :
    moment (m * n) = moment m * moment n := by
  unfold moment
  rw [hc.divisors_mul, sum_map]
  change (∑ x ∈ (m.divisors ×ˢ n.divisors).attach,
    (x.val.1 * x.val.2) * (x.val.1 * x.val.2).divisors.card) = _
  rw [sum_attach (m.divisors ×ˢ n.divisors)
    (fun x => x.1 * x.2 * (x.1 * x.2).divisors.card), sum_product, sum_mul]
  refine sum_congr rfl fun d hd => ?_
  rw [mul_sum]
  refine sum_congr rfl fun e he => ?_
  have hde := hc.of_dvd (Nat.dvd_of_mem_divisors hd) (Nat.dvd_of_mem_divisors he)
  rw [hde.card_divisors_mul]
  ring

theorem fixed_iff_moment {n : ℕ} (hn : 0 < n) :
    (∑ d ∈ n.properDivisors, d * d.divisors.card) = n ↔
    moment n = (n.divisors.card + 1) * n := by
  unfold moment
  rw [← Nat.insert_self_properDivisors hn.ne', sum_insert Nat.self_notMem_properDivisors]
  rw [Nat.insert_self_properDivisors hn.ne']
  rw [add_mul, one_mul, mul_comm n]
  exact Nat.add_left_cancel_iff.symm

/-- Polynomial giving the full sum on a prime power. -/
def H (p a : ℕ) : ℕ := ∑ i ∈ range (a+1), (i+1) * p^i

theorem tau_prime_pow {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (p^a).divisors.card = a + 1 := by
  rw [Nat.divisors_prime_pow hp, card_map, card_range]

theorem moment_prime_pow {p : ℕ} (hp : p.Prime) (a : ℕ) :
    moment (p^a) = H p a := by
  unfold moment H
  rw [Nat.sum_divisors_prime_pow hp]
  exact sum_congr rfl fun i _ => by rw [tau_prime_pow hp, mul_comm]


end OeisAltTwo
namespace OeisSupportSplit

open OeisAltTwo Finset

theorem moment_expansion {n : ℕ} (hn : 0 < n) :
    moment n = ∏ p ∈ n.primeFactors, H p (n.factorization p) := by
  rw [Nat.multiplicative_factorization moment (fun _ _ => moment_mul) (by decide) hn.ne']
  exact prod_congr n.support_factorization fun _ hp =>
    moment_prime_pow (Nat.prime_of_mem_primeFactors hp) _

theorem tau_expansion {n : ℕ} (hn : 0 < n) :
    n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p + 1) :=
  Nat.card_divisors hn.ne'

theorem fixed_expansion {n : ℕ} (hn : 0 < n)
    (h : moment n = n * (n.divisors.card + 1)) :
    (∏ p ∈ n.primeFactors, H p (n.factorization p)) =
      (∏ p ∈ n.primeFactors, p ^ n.factorization p) *
        ((∏ p ∈ n.primeFactors, (n.factorization p + 1)) + 1) := by
  rw [← moment_expansion hn, ← Nat.prod_primeFactors_pow_factorization hn.ne',
    ← tau_expansion hn, h]


end OeisSupportSplit

def pol (a p : ℕ) : ℕ :=
  (1 + p^(a+1)*((a+1)*p-(a+2))) / (p-1)^2

def H (a b c : ℕ) := (a+1)*(b+1)*(c+1)+1
def A (a b c : ℕ) := a*(b+1)*(c+1)
def U (a b c p : ℕ) := H a b c*p^a
def D (a b c p : ℕ) := U a b c p - (b+1)*(c+1)*pol a p
def V (a b c p : ℕ) := b*(c+1)*pol a p
def W (a b c p : ℕ) := (2*b*c+b+c+1)*pol a p
def E (a b c p q : ℕ) := U a b c p*q^b - (c+1)*pol a p*pol b q

structure Raw (a b c p q s : ℕ) : Prop where
  ap : 0 < a
  bp : 0 < b
  cp : 0 < c
  pp : p.Prime
  qp : q.Prime
  sp : s.Prime
  pq : p < q
  qs : q < s
  rep : 1 < a ∨ 1 < b ∨ 1 < c
  eqn : pol a p*pol b q*pol c s = H a b c*p^a*q^b*s^c

structure Bounds (a b c p q s : ℕ) : Prop where
  hmin : 21 ≤ H a b c
  parity : H a b c % 2 = 1 → a % 4 ≤ 1 ∧ b % 4 ≤ 1 ∧ c % 4 ≤ 1
  pmin : 11 ≤ p
  plo : A a b c < p
  phi : p < 3 * H a b c
  qlo : H a b c < q
  qhi : q < p^3
  dpos : 0 < D a b c p
  vlt : V a b c p < D a b c p*q
  wle : D a b c p*(q-1) ≤ W a b c p
  tail : D a b c p*(q-1)*s < V a b c p*s + U a b c p*(q-1)
  epos : 0 < E a b c p q
  slo : (s-1)*E a b c p q < c*(pol a p*pol b q)
  shi : c*(pol a p*pol b q) ≤ s*E a b c p q

def Cost (e d : ℕ) : Prop := d = e ∨ d = min e 2
def Step (a b c p q s i j k : ℕ) : Prop :=
  (i ≠ a ∧ p^a < p*q^j*s^k) ∨
  (j ≠ b ∧ q^b < p^(i+1)*s^k) ∨
  (k ≠ c ∧ s^c < p^(i+1)*q^j)

structure Motion (a b c p q s : ℕ) : Prop where
  cap : a < 50 ∧ b < 38 ∧ c < 14
  activation : (7 ≤ a → s < p^4*q^(min b 2)) ∧
               (a < 7 → s < p^3*q^(2*min b 2))
  next : ∀ i j k : ℕ, Cost a i → Cost b j → Cost c k →
    (i ≠ a ∨ j ≠ b ∨ k ≠ c) → Step a b c p q s i j k



/-- The weighted divisor polynomial with its denominator cleared. -/
private theorem triple_sum_closed (e z : ℕ) (hz : 2 ≤ z) :
    (∑ i ∈ Finset.range (e+1), (i+1)*z^i) * (z-1)^2 =
      1 + z^(e+1)*((e+1)*z-(e+2)) := by
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le hz
  have hs : 2 + w - 1 = w + 1 := by omega
  have hd (n : ℕ) : (n+1)*(2+w)-(n+2) = n + (n+1)*w := by
    rw [Nat.mul_add]
    omega
  simp only [hs, hd]
  induction e with
  | zero =>
    simp only [Nat.zero_add, Finset.sum_range_one, pow_zero, pow_one]
    ring
  | succ e ih =>
    rw [Finset.sum_range_succ, Nat.add_mul, ih, pow_succ (2+w) (e+1)]
    ring

theorem pol_sum (e z : ℕ) (hz : 2 ≤ z) :
    pol e z = ∑ i ∈ Finset.range (e+1), (i+1)*z^i := by
  unfold pol
  rw [← triple_sum_closed e z hz]
  exact Nat.mul_div_cancel _ (pow_pos (by omega : 0 < z-1) _)

theorem pol_closed (e z : ℕ) (hz : 2 ≤ z) :
    pol e z * (z-1)^2 = 1 + z^(e+1)*((e+1)*z-(e+2)) := by
  rw [pol_sum e z hz, triple_sum_closed e z hz]

theorem pol_zero (z : ℕ) (hz : 2 ≤ z) : pol 0 z = 1 := by
  simp [pol_sum 0 z hz]

theorem pol_succ (e z : ℕ) (hz : 2 ≤ z) :
    pol (e+1) z = pol e z + (e+2)*z^(e+1) := by
  rw [pol_sum (e+1) z hz, pol_sum e z hz, Finset.sum_range_succ]


/-- In a squarefree triple, the two largest primes force a short chain of
exact divisibilities. Either orientation contradicts primality. -/
lemma squarefree_three {p q s : ℕ} (hp : p.Prime) (hq : q.Prime) (hs : s.Prime)
    (hpq : p < q) (hqs : q < s) :
    (2*p+1)*(2*q+1)*(2*s+1) ≠ 9*p*q*s := by
  intro h
  have self (r : ℕ) (hr : r.Prime) : ¬ r ∣ 2*r+1 := by
    intro hd
    exact hr.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_left r 2)).mpr hd)
  have ds : s ∣ (2*p+1)*(2*q+1) :=
    (hs.dvd_or_dvd (show s ∣ (2*p+1)*(2*q+1)*(2*s+1) by rw [h]; exact dvd_mul_left ..)).resolve_right
      (self s hs)
  have dq : q ∣ (2*p+1)*(2*q+1)*(2*s+1) := by
    rw [h]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have pp := hp.two_le
  have qp := hq.pos
  have sp := hs.pos
  rcases hs.dvd_or_dvd ds with hsp | hsq
  · have e := Nat.eq_of_dvd_of_lt_two_mul (by omega) hsp (by omega)
    have qns : ¬ q ∣ 2*p+1 := by
      rw [e]
      exact fun hd => hqs.ne ((Nat.prime_dvd_prime_iff_eq hq hs).mp hd)
    have qd := (hq.dvd_or_dvd dq).resolve_left fun hd =>
      self q hq ((hq.dvd_or_dvd hd).resolve_left qns)
    have t : 2*s+1 = 3*q := by
      obtain ⟨t,ht⟩ := qd
      have t₁ : 2 < t := by
        by_contra! hl
        have := Nat.mul_le_mul_left q hl
        omega
      have t₂ : t < 4 := by
        by_contra! hl
        have := Nat.mul_le_mul_left q hl
        omega
      rw [ht, show t = 3 by omega, mul_comm]
    rw [e,t] at h
    have u : 2*q+1 = 3*p := by
      apply Nat.mul_left_cancel (show 0 < s*3*q by positivity)
      linear_combination (norm := ring) h
    have : p = 9 := by omega
    rw [this] at hp
    exact (by decide : ¬ Nat.Prime 9) hp
  · have e := Nat.eq_of_dvd_of_lt_two_mul (by omega) hsq (by omega)
    rcases hq.dvd_or_dvd dq with ha | hb
    · have qd := (hq.dvd_or_dvd ha).resolve_right (self q hq)
      have u := Nat.eq_of_dvd_of_lt_two_mul (by omega) qd (by omega)
      rw [e,u] at h
      have v : 2*s+1 = 9*p := by
        apply Nat.mul_left_cancel (show 0 < q*s by positivity)
        linear_combination (norm := ring) h
      have : q = 15 := by omega
      rw [this] at hq
      exact (by decide : ¬ Nat.Prime 15) hq
    · rw [show 2*s+1 = 4*q+3 by omega] at hb
      have := Nat.le_of_dvd (by decide : 0 < 3)
        ((Nat.dvd_add_iff_right (dvd_mul_left q 4)).mpr hb)
      rw [show s = 7 by omega, show q = 3 by omega, show p = 2 by omega] at h
      contradiction

/-- An ordered enumeration of a three-element finite support. -/
lemma ordered_triple {S : Finset ℕ} (h : S.card = 3) :
    ∃ p q s : ℕ, p < q ∧ q < s ∧ S = {p,q,s} := by
  let e := S.orderIsoOfFin h
  refine ⟨e 0, e 1, e 2, e.strictMono (by decide : (0 : Fin 3) < 1),
    e.strictMono (by decide : (1 : Fin 3) < 2), ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
    have eq : (e i).val = x := congrArg Subtype.val hi
    rw [← eq]
    fin_cases i <;> simp
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl) <;> exact Subtype.property _

/-- Extract the normalized identity and exclude the squarefree case. -/
theorem raw_of_three {n : ℕ} (hn : 0 < n) (hcard : n.primeFactors.card = 3)
    (hfix : (∑ d ∈ n.properDivisors, d * d.divisors.card) = n) :
    ∃ a b c p q s : ℕ, Raw a b c p q s := by
  obtain ⟨p,q,s,hpq,hqs,hsupp⟩ := ordered_triple hcard
  have local_data (x : ℕ) (hx : x ∈ n.primeFactors) : x.Prime ∧ 0 < n.factorization x := by
    refine ⟨Nat.prime_of_mem_primeFactors hx, ?_⟩
    rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hx
    exact Nat.pos_of_ne_zero hx
  obtain ⟨pp,ap⟩ := local_data p (by simp [hsupp])
  obtain ⟨qp,bp⟩ := local_data q (by simp [hsupp])
  obtain ⟨sp,cp⟩ := local_data s (by simp [hsupp])
  have he := OeisSupportSplit.fixed_expansion hn
    (((OeisAltTwo.fixed_iff_moment hn).mp hfix).trans (mul_comm _ _))
  rw [hsupp] at he
  simp [hpq.ne, hqs.ne, (hpq.trans hqs).ne] at he
  let a := n.factorization p
  let b := n.factorization q
  let c := n.factorization s
  have e : pol a p * pol b q * pol c s = H a b c * p^a * q^b * s^c := by
    rw [pol_sum _ _ pp.two_le, pol_sum _ _ qp.two_le, pol_sum _ _ sp.two_le]
    unfold OeisAltTwo.H at he
    unfold a b c H
    rw [mul_assoc, he]
    simp only [mul_assoc]
    ac_rfl
  refine ⟨a,b,c,p,q,s,ap,bp,cp,pp,qp,sp,hpq,hqs,?_,e⟩
  by_contra! rep
  have pol_one (x : ℕ) (hx : x.Prime) : pol 1 x = 2*x+1 := by
    rw [pol_succ 0 x hx.two_le, pol_zero x hx.two_le]
    ring
  change 0 < a at ap
  change 0 < b at bp
  change 0 < c at cp
  rw [show a = 1 by omega, show b = 1 by omega, show c = 1 by omega,
    pol_one p pp, pol_one q qp, pol_one s sp, pow_one, pow_one, pow_one] at e
  exact squarefree_three pp qp sp hpq hqs e

/- Everything below uses natural arithmetic with explicit positive denominators. -/
namespace TripleBounds

def rem (e z : ℕ) := pol e z - (e+1)*z^e

theorem rem_succ (e z : ℕ) (hz : 2 ≤ z) : rem (e+1) z = pol e z := by
  unfold rem
  rw [pol_succ e z hz]
  exact Nat.add_sub_cancel _ _

theorem split_pol (e z : ℕ) (hz : 2 ≤ z) :
    pol e z = (e+1)*z^e + rem e z := by
  cases e with
  | zero => simp [rem, pol_zero z hz]
  | succ e =>
    rw [rem_succ e z hz, pol_succ e z hz, Nat.add_comm (pol e z)]

theorem pol_pos (e z : ℕ) (hz : 2 ≤ z) : 0 < pol e z := by
  have h : 0 < z := by omega
  rw [split_pol e z hz]
  positivity

theorem rem_pos {e z : ℕ} (he : 0 < e) (hz : 2 ≤ z) : 0 < rem e z := by
  cases e with
  | zero => omega
  | succ e =>
    rw [rem_succ e z hz]
    exact pol_pos e z hz

theorem pol_top_lt {e z : ℕ} (he : 0 < e) (hz : 2 ≤ z) :
    (e+1)*z^e < pol e z := by
  rw [split_pol e z hz]
  exact Nat.lt_add_of_pos_right (rem_pos he hz)

theorem rem_lower {e z : ℕ} (he : 0 < e) (hz : 2 ≤ z) :
    e*z^e ≤ z*rem e z := by
  cases e with
  | zero => omega
  | succ e =>
    rw [rem_succ e z hz, split_pol e z hz, pow_succ]
    calc
      _ = z * ((e+1)*z^e) := by ring
      _ ≤ _ := Nat.mul_le_mul_left z (Nat.le_add_right _ _)

/-- Exact remainder identity, including the term usually dropped in the geometric bound. -/
theorem rem_identity (e z : ℕ) (hz : 2 ≤ z) :
    (z-1)^2 * rem e z + z^e = 1 + e*(z-1)*z^e := by
  have h := pol_closed e z hz
  rw [split_pol e z hz, pow_succ] at h
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le hz
  have hs : 2 + w - 1 = w + 1 := by omega
  have hd : (e+1)*(2+w)-(e+2) = e + (e+1)*w := by rw [Nat.mul_add]; omega
  rw [hs, hd] at h
  rw [hs]
  ring_nf at h ⊢
  omega

theorem rem_upper {e z : ℕ} (he : 0 < e) (hz : 2 ≤ z) :
    (z-1)*rem e z < e*z^e := by
  have h := rem_identity e z hz
  have hx : z ≤ z^e := Nat.le_self_pow he.ne' z
  apply Nat.lt_of_mul_lt_mul_left (a := z-1)
  linarith only [h, hx, hz]

theorem rem_relative {e z : ℕ} (he : 0 < e) (hz : 2 ≤ z) :
    z*rem e z < pol e z := by
  rw [split_pol e z hz]
  have hs : z-1+1=z := by omega
  linarith only [rem_upper he hz, congrArg (fun t : ℕ => t * rem e z) hs,
    Nat.zero_le (z^e)]

theorem pol_relative {e z : ℕ} (he : 0 < e) (hz : 2 ≤ z) :
    z*pol e z - (e+1)*z^(e+1) ≤ pol e z := by
  have h := rem_relative he hz
  unfold rem at h
  rw [Nat.mul_sub] at h
  rw [show (e+1)*z^(e+1) = z*((e+1)*z^e) by ring]
  exact h.le

/-- Retaining the correction gives a lower bound on the first nonzero residual. -/
theorem rem_corrected {e z : ℕ} (he : 0 < e) (hz : 2 ≤ z) :
    z*(z-1)*rem e z + z^e ≤ e*z*z^e := by
  have hs : z-1+1=z := by omega
  apply (Nat.mul_le_mul_left_iff (show 0 < z-1 by omega)).mp
  linarith only [Nat.le_self_pow he.ne' z,
    congrArg (fun t : ℕ => t * z^e) hs,
    congrArg (fun t : ℕ => z * t) (rem_identity e z hz)]

theorem pol_parity (e z : ℕ) (hz : 2 ≤ z) (ho : Odd z) :
    pol e z % 2 = 1 ↔ e % 4 ≤ 1 := by
  induction e with
  | zero => rw [pol_zero z hz]; decide
  | succ e ih =>
    have hpow : z^(e+1) % 2 = 1 := Nat.odd_iff.mp ho.pow
    rw [pol_succ e z hz, Nat.add_mod, Nat.mul_mod (e+2), hpow, Nat.mul_one]
    omega

/-- Peel off one coordinate of a weighted product. The additive term t comes from
    the tail of the preceding coordinate and vanishes at the first step. -/
structure Slot (e z M N t R : ℕ) : Prop where
  pos : 0 < R
  balance : N = R + (e+1)*M
  rem_eq : R*z^e = M*rem e z + t
  lower : e*M*z^e + z*t ≤ z*R*z^e
  upper : (z-1)*R*z^e < e*M*z^e + (z-1)*t
  relative : z*R*z^e < M*pol e z + z*t

theorem peel {e z M N t R : ℕ} (he : 0 < e) (hz : 2 ≤ z) (hM : 0 < M)
    (heq : N*z^e = M*pol e z + t) (hR : R = N - (e+1)*M) :
    Slot e z M N t R := by
  have hx : N*z^e = (e+1)*M*z^e + (M*rem e z + t) := by
    rw [heq, split_pol e z hz]
    ring
  have hpos : (e+1)*M < N := by
    apply Nat.lt_of_mul_lt_mul_right (a := z^e)
    rw [hx]
    have h := rem_pos he hz
    exact Nat.lt_add_of_pos_right (by positivity)
  have hb : N = R + (e+1)*M := by rw [hR, Nat.sub_add_cancel hpos.le]
  have hr : R*z^e = M*rem e z + t := by
    rw [hb, Nat.add_mul] at hx
    omega
  refine ⟨by omega, hb, hr, ?_, ?_, ?_⟩
  · rw [Nat.mul_assoc z R, hr]
    linarith only [Nat.mul_le_mul_left M (rem_lower he hz)]
  · rw [Nat.mul_assoc (z-1) R, hr]
    linarith only [Nat.mul_lt_mul_of_pos_left (rem_upper he hz) hM]
  · rw [Nat.mul_assoc z R, hr]
    linarith only [Nat.mul_lt_mul_of_pos_left (rem_relative he hz) hM]

theorem Slot.top_lt {e z M N t R : ℕ} (sl : Slot e z M N t R)
    (hz : 0 < z) (ht : 0 < t) : e*M < R*z := by
  apply Nat.lt_of_mul_lt_mul_right (a := z^e)
  rw [Nat.mul_comm R z]
  exact lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.mul_pos hz ht)) sl.lower

theorem Slot.bottom {e z M N R : ℕ} (sl : Slot e z M N 0 R)
    (hz : 0 < z) (heq : N*z^e = M*pol e z) :
    (z-1)*R < e*M ∧ e*M ≤ z*R ∧ z*R < N := by
  have hx := pow_pos hz e
  refine ⟨?_, ?_, ?_⟩
  · apply Nat.lt_of_mul_lt_mul_right (a := z^e)
    simpa using sl.upper
  · apply (Nat.mul_le_mul_right_iff hx).mp
    simpa using sl.lower
  · apply Nat.lt_of_mul_lt_mul_right (a := z^e)
    rw [heq]
    simpa using sl.relative

/-- A coefficient of one at the end of the chain forces a lower bound on t. -/
theorem Slot.corrected {e z M N t : ℕ} (sl : Slot e z M N t 1)
    (he : 0 < e) (hz : 2 ≤ z) (ht : 0 < t) : z^e ≤ e*z*t := by
  have hlt : e*M < z := by simpa using sl.top_lt (by omega) ht
  have hr : z^e = M*rem e z + t := by simpa using sl.rem_eq
  have hm := Nat.mul_le_mul_right (z*rem e z) (show e*M ≤ z-1 by omega)
  have hh := congrArg (fun x : ℕ => e*z*x) hr
  linarith only [rem_corrected he hz, hm, hh]

/-- Compare the last two terms after clearing all denominators. -/
theorem Slot.two {e z M N t R : ℕ} (sl : Slot e z M N t R)
    (heq : N*z^e = M*pol e z + t) (hsmall : z*t < N*z^e) : R*z < 2*N := by
  apply Nat.lt_of_mul_lt_mul_right (a := z^e)
  linarith only [sl.relative, heq, hsmall, Nat.zero_le t]

theorem Slot.tail {e z M N t R s : ℕ} (sl : Slot e z M N t R)
    (hz : 2 ≤ z) (hs : 0 < s) (hsmall : s*t < N*z^e) :
    R*(z-1)*s < e*M*s + N*(z-1) := by
  apply Nat.lt_of_mul_lt_mul_right (a := z^e)
  linarith only [Nat.mul_lt_mul_of_pos_right sl.upper hs,
    Nat.mul_lt_mul_of_pos_left hsmall (by omega : 0 < z-1)]

theorem Slot.coarse {b q c s P N t R : ℕ}
    (sl : Slot b q ((c+1)*P) N t R) (hb : 0 < b) (hc : 0 < c) (hq : 2 ≤ q)
    (hqs : q < s) (hbc : b*c ≤ q-1) (hi : (s-1)*t < c*(P*pol b q)) :
    R*(q-1) ≤ (2*b*c+b+c+1)*P := by
  have haux : c*rem b q < q^b := by
    apply Nat.lt_of_mul_lt_mul_left (a := q-1)
    linarith only [Nat.mul_lt_mul_of_pos_left (rem_upper hb hq) hc,
      Nat.mul_le_mul_right (q^b) hbc]
  have ht' : (q-1)*t < c*(P*pol b q) :=
    lt_of_le_of_lt (Nat.mul_le_mul_right t (by omega)) hi
  rw [split_pol b q hq] at ht'
  apply (Nat.mul_le_mul_right_iff (pow_pos (by omega : 0 < q) b)).mp
  linarith only [sl.upper, ht', Nat.mul_le_mul_left P haux.le]

/-- The two smallest coordinates alone rule out q ≤ T+1. -/
theorem lower_second {p q T A' B R x : ℕ} (hgap : p+2 ≤ q)
    (ha : T ≤ 2*A') (hb : T ≤ 2*B) (h₁ : A'*x + p*R ≤ p*x)
    (h₂ : B*x < q*R) (hp : 0 < p) : T+1 < q := by
  have hprod : A'*q + B*p < p*q := by
    apply Nat.lt_of_mul_lt_mul_right (a := x)
    linarith only [Nat.mul_le_mul_left q h₁, Nat.mul_lt_mul_of_pos_left h₂ hp]
  have hband : T*(p+q) < 2*p*q := by
    linarith only [hprod, Nat.mul_le_mul_left q ha, Nat.mul_le_mul_left p hb]
  by_contra! hn
  linarith only [hband, Nat.mul_le_mul_right (p+q) hn, Nat.mul_le_mul_left q hgap, hgap]

theorem upper_second {a p q K T R x : ℕ} (ha : 0 < a) (hp : 4*a < p)
    (hk : a*K < p) (ht : T = (a+1)*K+1)
    (htwo : R*q < 2*(T*x)) (hcor : x ≤ a*p*R) : q < p^3 := by
  have hc : 2*a*T ≤ p^2 := by
    rw [ht]
    linarith only [Nat.mul_le_mul_left (2*(a+1)) (show a*K+1 ≤ p by omega),
      Nat.mul_le_mul_right p (show 2*(a+1) ≤ p by omega)]
  have hp' : 0 < p := by omega
  apply Nat.lt_of_mul_lt_mul_right (a := x)
  linarith only [Nat.mul_lt_mul_of_pos_left htwo (Nat.mul_pos ha hp'),
    Nat.mul_le_mul_left q hcor, Nat.mul_le_mul_right (p*x) hc]

theorem parity_terms {a b c p q s : ℕ} (r : Raw a b c p q s)
    (hp : Odd p) (hq : Odd q) (hs : Odd s) (hh : H a b c % 2 = 1) :
    a % 4 ≤ 1 ∧ b % 4 ≤ 1 ∧ c % 4 ≤ 1 := by
  have h : Odd (pol a p * pol b q * pol c s) := by
    rw [r.eqn]
    exact (((Nat.odd_iff.mpr hh).mul hp.pow).mul hq.pow).mul hs.pow
  rw [Nat.odd_mul, Nat.odd_mul] at h
  exact ⟨(pol_parity a p r.pp.two_le hp).mp (Nat.odd_iff.mp h.1.1),
    (pol_parity b q r.qp.two_le hq).mp (Nat.odd_iff.mp h.1.2),
    (pol_parity c s r.sp.two_le hs).mp (Nat.odd_iff.mp h.2)⟩

theorem height_min {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (rep : 1 < a ∨ 1 < b ∨ 1 < c)
    (parity : H a b c % 2 = 1 → a % 4 ≤ 1 ∧ b % 4 ≤ 1 ∧ c % 4 ≤ 1) :
    21 ≤ H a b c := by
  suffices 20 ≤ (a+1)*(b+1)*(c+1) by exact Nat.succ_le_succ this
  by_cases hh : H a b c % 2 = 1
  · obtain ⟨pa, pb, pc⟩ := parity hh
    rcases rep with h | h | h
    · exact Nat.mul_le_mul (Nat.mul_le_mul (show 5 ≤ a+1 by omega)
        (show 2 ≤ b+1 by omega)) (show 2 ≤ c+1 by omega)
    · exact Nat.mul_le_mul (Nat.mul_le_mul (show 2 ≤ a+1 by omega)
        (show 5 ≤ b+1 by omega)) (show 2 ≤ c+1 by omega)
    · exact Nat.mul_le_mul (Nat.mul_le_mul (show 2 ≤ a+1 by omega)
        (show 2 ≤ b+1 by omega)) (show 5 ≤ c+1 by omega)
  · have hodd : Odd ((a+1)*(b+1)*(c+1)) :=
      Nat.odd_iff.mpr (by unfold H at hh; omega)
    rw [Nat.odd_mul, Nat.odd_mul] at hodd
    have o₁ := Nat.odd_iff.mp hodd.1.1
    have o₂ := Nat.odd_iff.mp hodd.1.2
    have o₃ := Nat.odd_iff.mp hodd.2
    exact le_trans (show 20 ≤ 3*3*3 by decide) <|
      Nat.mul_le_mul (Nat.mul_le_mul (show 3 ≤ a+1 by omega)
        (show 3 ≤ b+1 by omega)) (show 3 ≤ c+1 by omega)

theorem Slot.input {e z M N t R : ℕ} (sl : Slot e z M N t R)
    (hz : 2 ≤ z) : N*z^e = M*pol e z + t := by
  rw [sl.balance, Nat.add_mul, sl.rem_eq, split_pol e z hz]
  ring

/-- The residual after removing the last constant term is E, then D, then 1. -/
structure Residuals (a b c p q s : ℕ) : Prop where
  first : Slot a p ((b+1)*(c+1)) (H a b c) (D a b c p) 1
  middle : Slot b q ((c+1)*pol a p) (U a b c p) (E a b c p q) (D a b c p)
  last : Slot c s (pol a p*pol b q) (U a b c p*q^b) 0 (E a b c p q)

theorem residuals {a b c p q s : ℕ} (r : Raw a b c p q s) :
    Residuals a b c p q s := by
  have ha := pol_pos a p r.pp.two_le
  have hb := pol_pos b q r.qp.two_le
  have last : Slot c s (pol a p*pol b q) (U a b c p*q^b) 0 (E a b c p q) := by
    apply peel r.cp r.sp.two_le (Nat.mul_pos ha hb)
    · exact r.eqn.symm
    · unfold E
      rw [Nat.mul_assoc (c+1)]
  have mid : Slot b q ((c+1)*pol a p) (U a b c p) (E a b c p q) (D a b c p) := by
    apply peel r.bp r.qp.two_le (by positivity)
    · rw [last.balance]
      ring
    · unfold D
      rw [Nat.mul_assoc (b+1)]
  refine ⟨?_, mid, last⟩
  apply peel r.ap r.pp.two_le (by positivity)
  · change U a b c p = _
    rw [mid.balance]
    ring
  · unfold H
    rw [Nat.mul_assoc (a+1)]
    omega

theorem Slot.upper_first {a p K T R : ℕ} (sl : Slot a p K T R 1)
    (hp : 2 ≤ p) (hsmall : p*R < 2*(T*p^a)) : p < 3*T := by
  apply Nat.lt_of_mul_lt_mul_right (a := p^a)
  linarith only [sl.relative, sl.input hp, hsmall, Nat.zero_le R]

theorem small_constraints {a b c p q s : ℕ} (r : Raw a b c p q s)
    (hp : A a b c < p) (hv : V a b c p < D a b c p*q)
    (first : Slot a p ((b+1)*(c+1)) (H a b c) (D a b c p) 1) :
    21 ≤ H a b c ∧ (H a b c % 2 = 1 → a % 4 ≤ 1 ∧ b % 4 ≤ 1 ∧ c % 4 ≤ 1) ∧
      11 ≤ p ∧ H a b c < q ∧ 4*a < p ∧ b*c ≤ q-1 := by
  have ha := r.ap
  have hb := r.bp
  have hc := r.cp
  have hpq := r.pq
  have hqs := r.qs
  have hlo : 4*a ≤ A a b c := by
    unfold A
    rw [Nat.mul_assoc, Nat.mul_comm 4]
    exact Nat.mul_le_mul_left a <| Nat.mul_le_mul (show 2 ≤ b+1 by omega)
      (show 2 ≤ c+1 by omega)
  have hp4 : 4*a < p := lt_of_le_of_lt hlo hp
  have op := r.pp.odd_of_ne_two (by omega)
  have oq := r.qp.odd_of_ne_two (by omega)
  have os := r.sp.odd_of_ne_two (by omega)
  have hgap : p+2 ≤ q := by
    have op' := Nat.odd_iff.mp op
    have oq' := Nat.odd_iff.mp oq
    omega
  have par := parity_terms r op oq os
  have hmin := height_min ha hb hc r.rep par
  have hA : (a+1)*(b+1)*(c+1) ≤ 2*A a b c := by
    unfold A
    linarith only [Nat.mul_le_mul_right ((b+1)*(c+1)) (show a+1 ≤ 2*a by omega)]
  have hB : (a+1)*(b+1)*(c+1) ≤ 2*(b*(c+1)*(a+1)) := by
    linarith only [Nat.mul_le_mul_right ((c+1)*(a+1)) (show b+1 ≤ 2*b by omega)]
  refine ⟨hmin, par, by unfold H at hmin; omega, ?_, hp4, ?_⟩
  · have h₁ : A a b c*p^a + p*D a b c p ≤ p*p^a := by
      simpa only [A, Nat.mul_one, Nat.mul_assoc, Nat.one_mul] using first.lower
    have h₂ : b*(c+1)*(a+1)*p^a < q*D a b c p := by
      unfold V at hv
      linarith only [hv, Nat.mul_le_mul_left (b*(c+1)) (pol_top_lt ha r.pp.two_le).le]
    exact lower_second hgap hA hB h₁ h₂ r.pp.pos
  · have hk : b*c ≤ (b+1)*(c+1) := Nat.mul_le_mul (Nat.le_succ b) (Nat.le_succ c)
    have hka : (b+1)*(c+1) ≤ A a b c := by
      unfold A
      rw [Nat.mul_assoc]
      exact Nat.le_mul_of_pos_left _ ha
    omega

end TripleBounds

/-- The weighted product identity determines all the analytic bounds required by the
    three-prime certificate. The proof involves no logarithms or numerical estimates. -/
theorem bounds_of_raw {a b c p q s : ℕ} (r : Raw a b c p q s) :
    Bounds a b c p q s := by
  have sl := TripleBounds.residuals r
  obtain ⟨slo, shi, hs⟩ := sl.last.bottom r.sp.pos (by simpa using sl.last.input r.sp.two_le)
  have vlt : V a b c p < D a b c p*q := by
    simpa only [V, Nat.mul_assoc] using sl.middle.top_lt r.qp.pos sl.last.pos
  have plo : A a b c < p := by
    simpa only [A, Nat.mul_assoc, Nat.one_mul] using sl.first.top_lt r.pp.pos sl.middle.pos
  obtain ⟨hmin, par, pmin, qlo, hp4, hbc⟩ :=
    TripleBounds.small_constraints r plo vlt sl.first
  have ht := sl.middle.two (sl.middle.input r.qp.two_le)
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ r.qs.le) hs)
  have phi := sl.first.upper_first r.pp.two_le
    (lt_of_le_of_lt (Nat.mul_le_mul_right (D a b c p) r.pq.le)
      (by rw [Nat.mul_comm q]; exact ht))
  have qhi : q < p^3 := by
    apply TripleBounds.upper_second (K := (b+1)*(c+1)) (T := H a b c) r.ap hp4
      _ _ ht (sl.first.corrected r.ap r.pp.two_le sl.middle.pos)
    · simpa only [A, Nat.mul_assoc] using plo
    · unfold H
      ring
  refine ⟨hmin, par, pmin, plo, phi, qlo, qhi, sl.middle.pos, vlt,
    sl.middle.coarse r.bp r.cp r.qp.two_le r.qs hbc slo, ?_, sl.last.pos, slo, shi⟩
  simpa only [V, Nat.mul_assoc] using sl.middle.tail r.qp.two_le r.sp.pos hs

/- All estimates for the rational approximations are integer inequalities.
   We use real logarithms only to compare the sizes of powers. -/

namespace MotionAux

variable {a b c p q s i j k e z h w T : ℕ}

/-- An approximating numerator n with denominator d and cleared error g.
T bounds the product of the other two denominators. w is an error budget
in twentieths of one unit after clearing all three denominators. -/
def Approx (e z i T h w : ℕ) : Prop :=
  ∃ n d g : ℕ, 0 < d ∧ d ≤ z^i ∧ pol e z * d = z^e * n + g ∧
    (i ≠ e → 0 < g) ∧ 20 * h * g * T ≤ w * pol e z

lemma skip_three (bd : Bounds a b c p q s) : a ≠ 3 ∧ b ≠ 3 ∧ c ≠ 3 := by
  refine ⟨fun ha => ?_, fun hb => ?_, fun hc => ?_⟩
  · have hv := bd.parity (by simp [H, ha, Nat.add_mod, Nat.mul_mod])
    omega
  · have hv := bd.parity (by simp [H, hb, Nat.add_mod, Nat.mul_mod])
    omega
  · have hv := bd.parity (by simp [H, hc, Nat.add_mod, Nat.mul_mod])
    omega

lemma budgets (raw : Raw a b c p q s) (bd : Bounds a b c p q s) (hi : Cost a i) :
    ∃ w v : ℕ, 20 * H a b c ≤ w * 5 * p ∧
      (i ≠ a → 20 * H a b c ≤ v * 5 * p) ∧ v + w + w < 20 := by
  have hp := bd.plo
  have he : H a b c = A a b c + (b+1)*(c+1) + 1 := by unfold H A; ring
  have hA (r : ℕ) (hr : r ≤ a) : r * ((b+1)*(c+1)) ≤ A a b c := by
    rw [A, mul_assoc a]
    exact Nat.mul_le_mul_right _ hr
  by_cases ha : 4 ≤ a
  · have hb := hA 4 ha
    exact ⟨5, 5, by omega, by intros; omega, by decide⟩
  · have hb := hA 1 raw.ap
    have hn := (skip_three bd).1
    have hie : i = a := by unfold Cost at hi; omega
    exact ⟨8, 0, by omega, fun h => (h hie).elim, by decide⟩

lemma regular (he : 0 < e) (hz : 2 ≤ z) (he3 : e ≠ 3) (hi : Cost e i)
    (hw : i ≠ e → 20*h ≤ w*5*p) (hb : i ≠ e → p*T ≤ z^e) :
    Approx e z i T h w := by
  by_cases hit : i = e
  · exact ⟨pol e z, z^e, 0, pow_pos (by omega) _, by rw [hit],
      by rw [mul_comm, add_zero], fun h => (h hit).elim, by simp⟩
  have he4 : 4 ≤ e := by unfold Cost at hi; omega
  have hi2 : i = 2 := by unfold Cost at hi; omega
  refine ⟨z*((e+1)*z-(e+2)), (z-1)^2, 1, pow_pos (by omega) _, ?_, ?_, by simp, ?_⟩
  · rw [hi2]
    exact Nat.pow_le_pow_left (Nat.sub_le _ _) _
  · rw [pol_closed e z hz, pow_succ]
    ring
  · calc
      20*h*1*T = 20*h*T := by ring
      _ ≤ w*5*p*T := Nat.mul_le_mul_right _ (hw hit)
      _ = w*(5*(p*T)) := by ring
      _ ≤ w*((e+1)*z^e) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (hb hit))
      _ ≤ w*pol e z := Nat.mul_le_mul_left _ (TripleBounds.pol_top_lt he hz).le

lemma missing (he : 0 < e) (hz : 2 ≤ z) (hp : 11 ≤ p)
    (hw : 20*h ≤ w*5*p) (hb : p^2*T ≤ z) :
    Approx e z 0 T h w := by
  refine ⟨e+1, 1, TripleBounds.rem e z, by decide, by simp, ?_,
    fun _ => TripleBounds.rem_pos he hz, ?_⟩
  · rw [mul_one, mul_comm (z^e)]
    exact TripleBounds.split_pol e z hz
  · have h5 : 5*p ≤ p^2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
    calc
      20*h*TripleBounds.rem e z*T ≤ w*5*p*TripleBounds.rem e z*T :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hw)
      _ = w*(5*p*T*TripleBounds.rem e z) := by ring
      _ ≤ w*(z*TripleBounds.rem e z) := Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ h5).trans hb))
      _ ≤ w*pol e z := Nat.mul_le_mul_left _ (TripleBounds.rem_relative he hz).le

/-- Transfer the relative error bound of one coordinate to the product. -/
lemma error_term {x y r d f g M : ℕ} (hh : 0 < h)
    (he : x*y*r = h*M) (hd : d*f ≤ T) (hb : 20*h*g*T ≤ w*x) :
    20*(g*(y*d)*(r*f)) ≤ w*M := by
  apply (Nat.mul_le_mul_left_iff hh).mp
  calc
    h*(20*(g*(y*d)*(r*f))) = 20*h*g*(d*f)*(y*r) := by ring
    _ ≤ 20*h*g*T*(y*r) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd)
    _ ≤ w*x*(y*r) := Nat.mul_le_mul_right _ hb
    _ = w*(x*y*r) := by ring
    _ = h*(w*M) := by rw [he]; ring

lemma strict_product {x y r X Y Z : ℕ} (hx : x ≤ X) (hy : y ≤ Y) (hr : r ≤ Z)
    (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) (hs : x < X ∨ y < Y ∨ r < Z) :
    x*y*r < X*Y*Z := by
  rcases hs with h | h | h
  · exact lt_of_le_of_lt (show x*y*r ≤ x*Y*Z by gcongr)
      (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h hY) hZ)
  · exact lt_of_le_of_lt (show x*y*r ≤ X*y*Z by gcongr)
      (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left h hX) hZ)
  · exact lt_of_le_of_lt (show x*y*r ≤ X*Y*r by gcongr)
      (Nat.mul_lt_mul_of_pos_left h (Nat.mul_pos hX hY))

/-- Telescoping avoids any lower bound on the approximating numerators. -/
lemma telescope (x y r X Y Z g f l : ℕ)
    (hx : X = x + g) (hy : Y = y + f) (hr : Z = r + l) :
    X*Y*Z ≤ x*y*r + g*Y*Z + f*X*Z + l*X*Y := by
  have ax : x ≤ X := by omega
  have ay : y ≤ Y := by omega
  calc
    X*Y*Z = x*y*r + g*Y*Z + f*x*Z + l*x*y := by rw [hx, hy, hr]; ring
    _ ≤ _ := by gcongr

/-- After clearing denominators the positive gap is an integer, hence ≥ 1. -/
lemma gap {m n l X Y Z x y r h d f g : ℕ}
    (he : X*Y*Z = h*(m*n*l)) (hs : (m*x)*(n*y)*(l*r) < (X*d)*(Y*f)*(Z*g)) :
    (m*x)*(n*y)*(l*r) + m*n*l ≤ (X*d)*(Y*f)*(Z*g) := by
  have e1 : (m*x)*(n*y)*(l*r) = m*n*l*(x*y*r) := by ring
  have e2 : (X*d)*(Y*f)*(Z*g) = m*n*l*(h*(d*f*g)) := by
    rw [show (X*d)*(Y*f)*(Z*g) = X*Y*Z*(d*f*g) by ring, he]
    ring
  rw [e1, e2] at hs ⊢
  have hlt := Nat.lt_of_mul_lt_mul_left hs
  simpa only [Nat.mul_add, mul_one] using
    Nat.mul_le_mul_left (m*n*l) (show x*y*r+1 ≤ h*(d*f*g) from hlt)

lemma cannot_block {v : ℕ} (raw : Raw a b c p q s) (bd : Bounds a b c p q s)
    (hw : v+w+w < 20) (hn : i ≠ a ∨ j ≠ b ∨ k ≠ c)
    (u : Approx a p i (q^j*s^k) (H a b c) v)
    (v' : Approx b q j (p^i*s^k) (H a b c) w)
    (w' : Approx c s k (p^i*q^j) (H a b c) w) : False := by
  obtain ⟨x, d, g, hd, hd', ex, gx, bx⟩ := u
  obtain ⟨y, f, l, hf, hf', ey, gy, by'⟩ := v'
  obtain ⟨r, m, t, hm, hm', er, gr, br⟩ := w'
  have hh : 0 < H a b c := lt_of_lt_of_le (by decide : 0 < 21) bd.hmin
  have hM := Nat.mul_pos (Nat.mul_pos (pow_pos raw.pp.pos a) (pow_pos raw.qp.pos b))
    (pow_pos raw.sp.pos c)
  have he : pol a p * pol b q * pol c s = H a b c * (p^a*q^b*s^c) := by
    rw [raw.eqn]; ring
  have hX := Nat.mul_pos (TripleBounds.pol_pos a p raw.pp.two_le) hd
  have hY := Nat.mul_pos (TripleBounds.pol_pos b q raw.qp.two_le) hf
  have hZ := Nat.mul_pos (TripleBounds.pol_pos c s raw.sp.two_le) hm
  have hs : (p^a*x)*(q^b*y)*(s^c*r) < (pol a p*d)*(pol b q*f)*(pol c s*m) := by
    refine strict_product (by omega) (by omega) (by omega) hX hY hZ ?_
    rcases hn with h | h | h
    · exact .inl (ex.symm ▸ Nat.lt_add_of_pos_right (gx h))
    · exact .inr (.inl (ey.symm ▸ Nat.lt_add_of_pos_right (gy h)))
    · exact .inr (.inr (er.symm ▸ Nat.lt_add_of_pos_right (gr h)))
  have h1 := error_term hh he (Nat.mul_le_mul hf' hm') bx
  have h2 := error_term hh (show pol b q * pol a p * pol c s =
      H a b c * (p^a*q^b*s^c) by rw [mul_comm (pol b q), he])
    (Nat.mul_le_mul hd' hm') by'
  have h3 := error_term hh (show pol c s * pol a p * pol b q =
      H a b c * (p^a*q^b*s^c) by rw [← he]; ring)
    (Nat.mul_le_mul hd' hf') br
  have ht := telescope _ _ _ _ _ _ _ _ _ ex ey er
  linarith only [gap he hs, ht, h1, h2, h3, Nat.mul_lt_mul_of_pos_right hw hM]

/-- Cost zero at s means it has yet to be activated. -/
lemma move (raw : Raw a b c p q s) (bd : Bounds a b c p q s)
    (hi : Cost a i) (hj : Cost b j) (hk : Cost c k ∨ k = 0)
    (hn : i ≠ a ∨ j ≠ b ∨ k ≠ c) :
    (i ≠ a ∧ p^a < p*q^j*s^k) ∨ (j ≠ b ∧ q^b < p^(i+1)*s^k) ∨
    (if k = 0 then s < p^(i+2)*q^j else k ≠ c ∧ s^c < p^(i+1)*q^j) := by
  obtain ⟨w, v, hw, hv, htot⟩ := budgets raw bd hi
  obtain ⟨ha3, hb3, hc3⟩ := skip_three bd
  by_contra h
  apply cannot_block raw bd htot hn
  · apply regular raw.ap raw.pp.two_le ha3 hi hv
    intro hne
    rw [← mul_assoc]
    exact le_of_not_gt (fun hh => h (.inl ⟨hne, hh⟩))
  · apply regular raw.bp raw.qp.two_le hb3 hj (fun _ => hw)
    intro hne
    rw [← mul_assoc, mul_comm p, ← pow_succ]
    exact le_of_not_gt (fun hh => h (.inr (.inl ⟨hne, hh⟩)))
  · by_cases hk0 : k = 0
    · rw [hk0]
      apply missing raw.cp raw.sp.two_le bd.pmin hw
      rw [← mul_assoc, mul_comm (p^2), ← pow_add]
      exact le_of_not_gt (fun hh => h (.inr (.inr (by rwa [ite_eq_left hk0]))))
    · apply regular raw.cp raw.sp.two_le hc3 (hk.resolve_right hk0) (fun _ => hw)
      intro hne
      rw [← mul_assoc, mul_comm p, ← pow_succ]
      exact le_of_not_gt (fun hh => h (.inr (.inr (by rw [ite_eq_right hk0]; exact ⟨hne, hh⟩))))

lemma next_step (raw : Raw a b c p q s) (bd : Bounds a b c p q s)
    (hi : Cost a i) (hj : Cost b j) (hk : Cost c k)
    (hn : i ≠ a ∨ j ≠ b ∨ k ≠ c) : Step a b c p q s i j k := by
  have cp := raw.cp
  have hk0 : k ≠ 0 := by unfold Cost at hk; omega
  simpa only [ite_eq_right hk0, Step] using move raw bd hi hj (.inl hk) hn

/- The remaining argument is linear in the logarithms of all powers. -/

noncomputable def L (x : ℕ) : ℝ := Real.log (x : ℝ)

lemma L_lt {x y : ℕ} (hx : 0 < x) (hy : 0 < y) : L x < L y ↔ x < y := by
  rw [L, L, Real.log_lt_log_iff (by positivity) (by positivity), Nat.cast_lt]

lemma L_mul {x y : ℕ} (hx : 0 < x) (hy : 0 < y) : L (x*y) = L x + L y := by
  rw [L, L, L, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]

lemma L_pow (x i : ℕ) : L (x^i) = i * L x := by simp [L, Real.log_pow]

lemma one_prod {x y r : ℕ} (hx : 0 < x) (hy : 0 < y) (hr : 0 < r) (i j : ℕ) :
    x < y^i*r^j ↔ L x < i * L y + j * L r := by
  rw [← L_lt hx (Nat.mul_pos (pow_pos hy i) (pow_pos hr j)),
    L_mul (pow_pos hy i) (pow_pos hr j), L_pow, L_pow]

/-- P is the log of the smallest prime. X,Y,Z can be permuted. -/
def Reach (a b c : ℕ) (P X Y Z : ℝ) : Prop :=
  ∀ i j k : ℕ, Cost a i → Cost b j → Cost c k →
  (i ≠ a ∨ j ≠ b ∨ k ≠ c) →
    (i ≠ a ∧ a*X < P + j*Y + k*Z) ∨
    (j ≠ b ∧ b*Y < P + i*X + k*Z) ∨
    (k ≠ c ∧ c*Z < P + i*X + j*Y)

lemma reachable (raw : Raw a b c p q s) (bd : Bounds a b c p q s) :
    Reach a b c (L p) (L p) (L q) (L s) := by
  intro i j k hi hj hk hn
  have hp := raw.pp.pos
  have hq := raw.qp.pos
  have hs := raw.sp.pos
  rcases next_step raw bd hi hj hk hn with ⟨hne,h⟩ | ⟨hne,h⟩ | ⟨hne,h⟩
  · refine .inl ⟨hne, ?_⟩
    have hm := (L_lt (pow_pos hp a)
      (Nat.mul_pos (Nat.mul_pos hp (pow_pos hq j)) (pow_pos hs k))).mpr h
    rwa [L_mul (Nat.mul_pos hp (pow_pos hq j)) (pow_pos hs k),
      L_mul hp (pow_pos hq j), L_pow, L_pow, L_pow] at hm
  · refine .inr (.inl ⟨hne, ?_⟩)
    have hm := (one_prod (pow_pos hq b) hp hs (i+1) k).mp h
    rw [L_pow, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm (_ * L p)] at hm
    exact hm
  · refine .inr (.inr ⟨hne, ?_⟩)
    have hm := (one_prod (pow_pos hs c) hp hq (i+1) j).mp h
    rw [L_pow, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm (_ * L p)] at hm
    exact hm

/-- A move from an inactive s, expressed in logarithms. -/
lemma before (raw : Raw a b c p q s) (bd : Bounds a b c p q s)
    (hi : Cost a i) (hj : Cost b j) :
    (i ≠ a ∧ a*L p < L p + j*L q) ∨ (j ≠ b ∧ b*L q < L p + i*L p) ∨
    L s < (i+2:ℝ)*L p + j*L q := by
  have hp := raw.pp.pos
  have hq := raw.qp.pos
  have hm := move raw bd hi hj (.inr rfl) (.inr (.inr raw.cp.ne))
  simp only [pow_zero, mul_one, ite_true] at hm
  rcases hm with ⟨hne,h⟩ | ⟨hne,h⟩ | h
  · refine .inl ⟨hne, ?_⟩
    have ht := (L_lt (pow_pos hp a) (Nat.mul_pos hp (pow_pos hq j))).mpr h
    rwa [L_mul hp (pow_pos hq j), L_pow, L_pow] at ht
  · refine .inr (.inl ⟨hne, ?_⟩)
    have ht := (L_lt (pow_pos hq b) (pow_pos hp (i+1))).mpr h
    rwa [L_pow, L_pow, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm (_ * L p)] at ht
  · right; right
    simpa only [Nat.cast_add, Nat.cast_ofNat] using (one_prod raw.sp.pos hp hq (i+2) j).mp h

variable {P X Y Z W : ℝ}

lemma low (a : ℕ) (h : 0 < X) : (min a 2 : ℕ) * X ≤ 2 * X :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right a 2) h.le

lemma high {n m : ℕ} (h : n ≤ m) (hX : 0 < X) :
    (n : ℝ) * X ≤ (m : ℝ) * X :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast h) hX.le

lemma logs (raw : Raw a b c p q s) (bd : Bounds a b c p q s) :
    0 < L p ∧ L p < L q ∧ L q < L s ∧ L q < 3 * L p := by
  have hp := raw.pp.pos
  have hq := raw.qp.pos
  have hs := raw.sp.pos
  refine ⟨Real.log_pos (by exact_mod_cast raw.pp.one_lt), (L_lt hp hq).mpr raw.pq,
    (L_lt hq hs).mpr raw.qs, ?_⟩
  simpa only [L_pow, Nat.cast_ofNat] using (L_lt hq (pow_pos hp 3)).mpr bd.qhi

/-- At most the p-coordinate can be replaced before s is active. -/
lemma activation_log (raw : Raw a b c p q s) (bd : Bounds a b c p q s) :
    (7 ≤ a → L s < 4*L p + (min b 2 : ℕ)*L q) ∧
    (a < 7 → L s < 3*L p + 2*((min b 2 : ℕ)*L q)) := by
  obtain ⟨hp,pq,_,qhi⟩ := logs raw bd
  have hq := hp.trans pq
  have ha2 := low a hp
  have hb2 := low b hq
  have hb1 : L q ≤ (min b 2 : ℕ) * L q := by
    have bp := raw.bp
    simpa only [Nat.cast_one, one_mul] using high (show 1 ≤ min b 2 by omega) hq
  have hb4 (hh : min b 2 ≠ b) : 4 * L q ≤ b * L q := by
    have hn := (skip_three bd).2.1
    simpa only [Nat.cast_ofNat] using high (show 4 ≤ b by omega) hq
  have hi : Cost a (min a 2) := .inr rfl
  have hj : Cost b (min b 2) := .inr rfl
  rcases before raw bd hi hj with ⟨_,h⟩ | ⟨hm,h⟩ | h
  · have ha : a < 7 := by
      by_contra! h7
      have ha7 : 7 * L p ≤ a * L p := by simpa only [Nat.cast_ofNat] using high h7 hp
      linarith only [h, ha7, hb2, qhi]
    rcases before raw bd (show Cost a a from .inl rfl) hj with ⟨h',_⟩ | ⟨hm,h'⟩ | h'
    · exact (h' rfl).elim
    · linarith only [h, h', hb2, hb4 hm, pq]
    · exact ⟨by omega, fun _ => by linarith only [h, h']⟩
  · linarith only [ha2, h, hb4 hm, pq, hp]
  · exact ⟨fun _ => by linarith only [h, ha2],
      fun _ => by linarith only [h, ha2, hb1, pq]⟩

lemma activated (raw : Raw a b c p q s) (bd : Bounds a b c p q s) :
    (7 ≤ a → s < p^4*q^(min b 2)) ∧ (a < 7 → s < p^3*q^(2*min b 2)) := by
  have h := activation_log raw bd
  constructor
  · intro ha
    apply (one_prod raw.sp.pos raw.pp.pos raw.qp.pos _ _).mpr
    simpa only [Nat.cast_ofNat] using h.1 ha
  · intro ha
    apply (one_prod raw.sp.pos raw.pp.pos raw.qp.pos _ _).mpr
    simpa only [Nat.cast_ofNat, Nat.cast_mul, mul_assoc] using h.2 ha

lemma Reach.swap (h : Reach a b c P X Y Z) : Reach b a c P Y X Z := by
  intro i j k hi hj hk hn
  rcases h j i k hj hi hk (by tauto) with hh | hh | ⟨hne,hlt⟩
  · exact .inr (.inl hh)
  · exact .inl hh
  · exact .inr (.inr ⟨hne, by linarith only [hlt]⟩)

lemma Reach.cycle (h : Reach a b c P X Y Z) : Reach c a b P Z X Y := by
  intro i j k hi hj hk hn
  rcases h j k i hj hk hi (by tauto) with ⟨hne,hlt⟩ | ⟨hne,hlt⟩ | hh
  · exact .inr (.inl ⟨hne, by linarith only [hlt]⟩)
  · exact .inr (.inr ⟨hne, by linarith only [hlt]⟩)
  · exact .inl hh

/-- The two other costs can rise in either order before the first coordinate rises. -/
lemma Reach.weight (h : Reach a b c P X Y Z)
    (hp : 0 < P) (hx : 0 < X) (hy : 0 < Y) (hz : 0 < Z) (hy' : Y ≤ W) (hz' : Z ≤ W) :
    a*X < 4*P + 6*X + 4*W := by
  have ha := low a hx
  have hb := low b hy
  have hc := low c hz
  by_cases hit : min a 2 = a
  · rw [hit] at ha
    linarith only [ha, hp, hx, hy, hy']
  have force (j k : ℕ) (hj : Cost b j) (hk : Cost c k) :=
    h (min a 2) j k (.inr rfl) hj hk (.inl hit)
  have finish : a*X < P + b*Y + c*Z := by
    rcases force b c (.inl rfl) (.inl rfl) with ⟨_,ht⟩ | ⟨h',_⟩ | ⟨h',_⟩
    · exact ht
    · exact (h' rfl).elim
    · exact (h' rfl).elim
  rcases force (min b 2) (min c 2) (.inr rfl) (.inr rfl) with
      ⟨_,ht⟩ | ⟨_,ht⟩ | ⟨_,ht⟩
  · linarith only [ht, hp, hx, hb, hc, hy', hz']
  · rcases force b (min c 2) (.inl rfl) (.inr rfl) with ⟨_,ht'⟩ | ⟨h',_⟩ | ⟨_,ht'⟩
    · linarith only [ht, ht', ha, hc, hz', hp, hx]
    · exact (h' rfl).elim
    · linarith only [ht, ht', finish, ha, hc, hz']
  · rcases force (min b 2) c (.inr rfl) (.inl rfl) with ⟨_,ht'⟩ | ⟨_,ht'⟩ | ⟨h',_⟩
    · linarith only [ht, ht', ha, hb, hy', hp, hx]
    · linarith only [ht, ht', finish, ha, hb, hy']
    · exact (h' rfl).elim

lemma exponents (raw : Raw a b c p q s) (bd : Bounds a b c p q s) :
    a < 50 ∧ b < 38 ∧ c < 14 := by
  obtain ⟨hp,pq,qs,qhi⟩ := logs raw bd
  have hq := hp.trans pq
  have hs := hq.trans qs
  have h := reachable raw bd
  have act := activation_log raw bd
  have hb := low b hq
  refine ⟨?_, ?_, ?_⟩
  · by_contra! ha
    have ha' := high ha hp
    have hA := h.weight hp hp hq hs qs.le le_rfl
    have hS := act.1 (by omega)
    norm_num at ha'
    linarith only [ha', hA, hS, hb, qhi]
  · by_contra! he
    have he' := high he hq
    have hB := h.swap.weight hp hq hp hs (pq.trans qs).le le_rfl
    have hS : L s < 3*L p + 4*L q := by
      rcases le_or_gt 7 a with ha | ha
      · linarith only [act.1 ha, hb, pq, hp]
      · linarith only [act.2 ha, hb]
    norm_num at he'
    linarith only [he', hB, hS, pq]
  · by_contra! hc
    have hc' := high hc hs
    have hC := h.cycle.weight hp hs hp hq pq.le le_rfl
    norm_num at hc'
    linarith only [hc', hC, pq, qs]

end MotionAux

/-- Every nonterminal approximation admits a move. Activating the last prime and
then restarting with all three primes present gives the uniform exponent box. -/
theorem motion {a b c p q s : ℕ} (raw : Raw a b c p q s) (bd : Bounds a b c p q s) :
    Motion a b c p q s where
  cap := MotionAux.exponents raw bd
  activation := MotionAux.activated raw bd
  next _ _ _ hi hj hk hn := MotionAux.next_step raw bd hi hj hk hn

def eye (z : ℕ) : Bool := z.gcd (if z ≤ 43 then 210 else 13082761331670030) == 1
def resid (a b c p : ℕ) := V a b c p / D a b c p
def bound (a b c p : ℕ) := 1 + W a b c p / D a b c p

def far (a b c p q : ℕ) :=
  (c*(pol a p * pol b q) + E a b c p q - 1) / E a b c p q

def trial (a b c p q : ℕ) : Bool :=
  if q ≤ H a b c ∨ q ≤ p then false
  else if !eye q then false
  else if E a b c p q = 0 then false
  else
    let s := far a b c p q
    if s ≤ q then false
    else if !eye s then false
    else pol a p*pol b q*pol c s == H a b c*p^a*q^b*s^c

def near (a b c p : ℕ) : Bool :=
  let L := resid a b c p
  trial a b c p (L+1) || trial a b c p (L+2) || trial a b c p (L+3)

def allNat (t : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k+1 => t k && allNat t k

def anyNat (t : ℕ → Bool) (n : ℕ) : Bool := !(allNat (fun i => !t i) n)
def anyUnit (m : ℕ) (t : ℕ → Bool) := anyNat (fun i => i.gcd m == 1 && t i) m
def fan (x : ℕ) : ℕ → ℕ
  | 0 => 1
  | e+1 => fan x e*x+(e+2)
def fits (a b c m : ℕ) : Bool :=
  anyUnit m fun x => anyUnit m fun y => anyUnit m fun z =>
    fan x a * fan y b * fan z c % m == H a b c % m
def fitP (a b c p m : ℕ) : Bool :=
  anyUnit m fun y => anyUnit m fun z =>
    pol a p * fan y b * fan z c % m == H a b c*p^a % m

def invTest (m : ℕ) : Bool :=
  allNat (fun z => z.gcd m != 1 || anyUnit m (fun r => z*r % m == 1)) m

/- Three forms of affine inequality in x = log_p q and y = log_p s.
   A move on p gives n < 1 + d*x + k*y.
   A move on q gives n*x < 1 + d + k*y.
   A move on s, and the initial ceiling, give k*y < n + d*x. -/
structure Row where
  n : ℕ
  d : ℕ
  k : ℕ

abbrev Endpoint := ℕ × ℕ

def low (a t : Row) : Endpoint :=
  (a.n*t.k - (t.k + a.k*t.n), a.d*t.k + a.k*t.d)
def high (b t : Row) : Endpoint :=
  ((b.d+1)*t.k + b.k*t.n, b.n*t.k - b.k*t.d)
def orderHigh (t : Row) : Endpoint :=
  if t.k ≤ t.d then (3,1) else (t.n, t.k-t.d)

def hull (a b c t : Row) : Endpoint :=
  let f := fun x y : Endpoint => if x.1*y.2 ≤ y.1*x.2 then y else x
  let g := fun x y : Endpoint => if x.1*y.2 ≤ y.1*x.2 then x else y
  let l := f (f (1,1) (low a t)) (low a c)
  let u := g (g (3,1) (high b t)) (g (high b c) (orderHigh c))
  if l.1*u.2 < u.1*l.2 then l else (0,0)
def merge (b c : Endpoint) : Endpoint :=
  if b.2 = 0 then c else if c.2 = 0 then b
  else if b.1*c.2 ≤ c.1*b.2 then b else c

def paths (a b c : ℕ) (t : Row) : ℕ → ℕ → ℕ → ℕ → Row → Row → Row → Endpoint
  | 0, _, _, _, A', B', C' => hull A' B' C' t
  | n+1, i, j, k, A', B', C' =>
    if i = a ∧ j = b ∧ k = c then hull A' B' C' t
    else
      merge
       (if i = a then (0,0) else paths a b c t n a j k ⟨a,j,k⟩ B' C')
       (merge
        (if j = b then (0,0) else paths a b c t n i b k A' ⟨b,i,k⟩ C')
        (if k = c then (0,0) else paths a b c t n i j c A' B' ⟨i+1,j,c⟩))

def initial (a b : ℕ) (short : Bool) : Row :=
  if short then ⟨0,2,1⟩ else
  if 7 ≤ a then ⟨4,min b 2,1⟩ else ⟨3,2*min b 2,1⟩

def schedule (a b c : ℕ) (short : Bool) :=
  let t := initial a b short
  paths a b c t 3 (min a 2) (min b 2) (min c 2) ⟨0,1,1⟩ ⟨0,1,1⟩ t

theorem allNat_at {f : ℕ → Bool} {n : ℕ} (ha : allNat f n = true)
    {x : ℕ} (hx : x < n) : f x = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allNat, Bool.and_eq_true] at ha
    by_cases h : x = n
    · exact h.symm ▸ ha.1
    · exact ih ha.2 (by omega)

theorem allNat_mk {f : ℕ → Bool} {n : ℕ} (ha : ∀ x < n, f x = true) :
    allNat f n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [allNat, Bool.and_eq_true]
    exact ⟨ha n (by omega), ih fun x hx => ha x (by omega)⟩

theorem anyUnit_iff {m : ℕ} {f : ℕ → Bool} :
    anyUnit m f = true ↔ ∃ r < m, r.gcd m = 1 ∧ f r = true := by
  unfold anyUnit anyNat
  constructor
  · intro h
    by_contra! hn
    have hv : allNat (fun i => !(i.gcd m == 1 && f i)) m = true := by
      apply allNat_mk
      intro x hx
      by_cases hu : x.gcd m = 1
      · simp [hu, hn x hx hu]
      · simp [hu]
    rw [hv] at h
    contradiction
  · rintro ⟨i, hi, hu, hf⟩
    cases h : allNat _ m with
    | false => rfl
    | true =>
      have ht := allNat_at h hi
      simp [hu, hf] at ht

def UnitData (m x : ℕ) : Prop := x < m ∧ x.gcd m = 1
theorem get_inverse {m z : ℕ} (hm : 1 < m) (hc : z.Coprime m)
    (hi : invTest m = true) :
    ∃ x, UnitData m x ∧ z*x ≡ 1 [MOD m] := by
  have hz : (z % m).gcd m = 1 := by
    rw [← Nat.gcd_rec, Nat.gcd_comm]
    exact hc.gcd_eq_one
  have hh := allNat_at hi (Nat.mod_lt z (by omega : 0 < m))
  simp only [hz, bne_self_eq_false, Bool.false_or] at hh
  obtain ⟨x, hx, hxm, e⟩ := anyUnit_iff.mp hh
  refine ⟨x, ⟨hx,hxm⟩, ((Nat.mod_modEq z m).mul_right x).symm.trans ?_⟩
  change z % m * x % m = 1 % m
  rw [Nat.mod_eq_of_lt hm]
  exact of_decide_eq_true e

theorem fan_congr (e z x m : ℕ) (hz : 2 ≤ z) (h : z*x ≡ 1 [MOD m]) :
    pol e z*x^e ≡ fan x e [MOD m] := by
  induction e with
  | zero => simp [pol_zero z hz, fan, Nat.ModEq.refl]
  | succ e ih =>
    rw [pol_succ e z hz, fan]
    have ht : z^(e+1)*x^(e+1) ≡ 1 [MOD m] := by
      simpa only [mul_pow, one_pow] using h.pow (e+1)
    have hw := (ih.mul_right x).add (ht.mul_left (e+2))
    simpa only [Nat.add_mul, Nat.mul_assoc, Nat.mul_one, pow_succ] using hw

theorem fits_true {a b c p q s m : ℕ} (r : Raw a b c p q s)
    (hm : 1 < m) (hi : invTest m = true)
    (hp : p.Coprime m) (hq : q.Coprime m) (hs : s.Coprime m) :
    fits a b c m = true := by
  obtain ⟨x, ⟨hx,hxm⟩, hxz⟩ := get_inverse hm hp hi
  obtain ⟨y, ⟨hy,hym⟩, hyz⟩ := get_inverse hm hq hi
  obtain ⟨z, ⟨hz,hzm⟩, hzz⟩ := get_inverse hm hs hi
  unfold fits
  refine anyUnit_iff.mpr ⟨x,hx,hxm, anyUnit_iff.mpr ⟨y,hy,hym,
    anyUnit_iff.mpr ⟨z,hz,hzm,?_⟩⟩⟩
  apply beq_iff_eq.mpr
  have lhs := ((fan_congr a p x m r.pp.two_le hxz).mul
    (fan_congr b q y m r.qp.two_le hyz)).mul (fan_congr c s z m r.sp.two_le hzz)
  apply lhs.symm.trans
  have rhs := (((hxz.pow a).mul (hyz.pow b)).mul (hzz.pow c)).mul_left (H a b c)
  calc
    _ = pol a p*pol b q*pol c s * (x^a*y^b*z^c) := by ring
    _ = H a b c * ((p*x)^a*(q*y)^b*(s*z)^c) := by
      rw [r.eqn, mul_pow, mul_pow, mul_pow]
      ring
    _ ≡ H a b c [MOD m] := by simpa using rhs

theorem fitP_true {a b c p q s m : ℕ} (r : Raw a b c p q s)
    (hm : 1 < m) (hi : invTest m = true)
    (hq : q.Coprime m) (hs : s.Coprime m) : fitP a b c p m = true := by
  obtain ⟨y, ⟨hy,hym⟩, hyz⟩ := get_inverse hm hq hi
  obtain ⟨z, ⟨hz,hzm⟩, hzz⟩ := get_inverse hm hs hi
  unfold fitP
  refine anyUnit_iff.mpr ⟨y,hy,hym, anyUnit_iff.mpr ⟨z,hz,hzm,?_⟩⟩
  apply beq_iff_eq.mpr
  have lhs := ((fan_congr b q y m r.qp.two_le hyz).mul_left
    (pol a p)).mul (fan_congr c s z m r.sp.two_le hzz)
  apply lhs.symm.trans
  have rhs := ((hyz.pow b).mul (hzz.pow c)).mul_left (H a b c*p^a)
  calc
    _ = pol a p*pol b q*pol c s * (y^b*z^c) := by ring
    _ = H a b c*p^a * ((q*y)^b*(s*z)^c) := by
      rw [r.eqn, mul_pow, mul_pow]
      ring
    _ ≡ H a b c*p^a [MOD m] := by simpa using rhs

def Row.First (a : Row) (x y : ℝ) := 0 < a.d ∧ 0 < a.k ∧
    (a.n:ℝ) < 1 + a.d*x + a.k*y
def Row.Second (b : Row) (x y : ℝ) := 0 < b.k ∧ (b.n:ℝ)*x < b.d + 1 + b.k*y
def Row.Upper (t : Row) (x y : ℝ) := 0 < t.k ∧ (t.k:ℝ)*y < t.n + t.d*x
def Live (w : Endpoint) (x : ℝ) : Prop := 0 < w.2 ∧ (w.1:ℝ) < w.2*x
def Below (w : Endpoint) (x : ℝ) : Prop := (w.2:ℝ)*x < w.1

theorem low_sound {a t : Row} {x y : ℝ} (hx : 0 < x) (ha : a.First x y)
    (ht : t.Upper x y) : Live (low a t) x := by
  obtain ⟨hd,hk,he⟩ := ha
  have hk' := ht.1
  have h₁ : (0:ℝ) < a.k := by exact_mod_cast hk
  have h₂ : (0:ℝ) < t.k := by exact_mod_cast hk'
  have hd' : 0 < a.d*t.k+a.k*t.d := by positivity
  refine ⟨hd',?_⟩
  dsimp only [low]
  by_cases h : t.k+a.k*t.n ≤ a.n*t.k
  · rw [Nat.cast_sub h]
    push_cast
    nlinarith only [mul_lt_mul_of_pos_right he h₂, mul_lt_mul_of_pos_right ht.2 h₁]
  · rw [Nat.sub_eq_zero_of_le (lt_of_not_ge h).le, Nat.cast_zero]
    exact mul_pos (by exact_mod_cast hd') hx

theorem high_sound {b t : Row} {x y : ℝ} (hb : b.Second x y)
    (ht : t.Upper x y) : Below (high b t) x := by
  have hk := hb.1
  have hk' := ht.1
  have h₁ : (0:ℝ) < b.k := by exact_mod_cast hk
  have h₂ : (0:ℝ) < t.k := by exact_mod_cast hk'
  dsimp only [Below, high]
  by_cases h : b.k*t.d ≤ b.n*t.k
  · rw [Nat.cast_sub h]
    push_cast
    nlinarith only [mul_lt_mul_of_pos_right hb.2 h₂, mul_lt_mul_of_pos_right ht.2 h₁]
  · rw [Nat.sub_eq_zero_of_le (lt_of_not_ge h).le, Nat.cast_zero, zero_mul]
    positivity

theorem orderHigh_sound {t : Row} {x y : ℝ} (hx : x < 3) (hy : x < y)
    (ht : t.Upper x y) : Below (orderHigh t) x := by
  unfold orderHigh
  split
  · simpa [Below] using hx
  rename_i h
  have hk : (0:ℝ) < t.k := by exact_mod_cast ht.1
  dsimp only [Below]
  rw [Nat.cast_sub (lt_of_not_ge h).le]
  nlinarith only [ht.2, mul_lt_mul_of_pos_left hy hk]

theorem hull_sound {a b c t : Row} {x y : ℝ}
    (hx : 1 < x) (hx' : x < 3) (hy : x < y) (ha : a.First x y)
    (hb : b.Second x y) (hc : c.Upper x y) (ht : t.Upper x y) :
    Live (hull a b c t) x := by
  have selectL : ∀ v w : Endpoint, Live v x → Live w x →
      Live (if v.1*w.2 ≤ w.1*v.2 then w else v) x := by
    intro v w h j
    split <;> assumption
  have selectU : ∀ v w : Endpoint, Below v x → Below w x →
      Below (if v.1*w.2 ≤ w.1*v.2 then v else w) x := by
    intro v w h j
    split <;> assumption
  have h₀ : 0 < x := by linarith
  have hl := selectL _ _
    (selectL (1,1) _ (by simpa [Live] using hx) (low_sound h₀ ha ht)) (low_sound h₀ ha hc)
  have hu := selectU _ _
    (selectU (3,1) _ (by simpa [Below] using hx') (high_sound hb ht))
    (selectU _ _ (high_sound hb hc) (orderHigh_sound hx' hy hc))
  have cut : ∀ l u : Endpoint, Live l x → Below u x →
      Live (if l.1*u.2 < u.1*l.2 then l else (0,0)) x := by
    intro l u h j
    have hd : (0:ℝ) < l.2 := by exact_mod_cast h.1
    have h' : (l.1:ℝ)*u.2 < u.1*l.2 := by
      unfold Below at j
      nlinarith only [mul_le_mul_of_nonneg_right h.2.le (Nat.cast_nonneg u.2),
        mul_lt_mul_of_pos_right j hd]
    rw [ite_eq_left (by exact_mod_cast h' : l.1*u.2 < u.1*l.2)]
    exact h
  exact cut _ _ hl hu

theorem live_of_bound {b c : Endpoint} {x : ℝ}
    (hb : Live b x) (hc : 0 < c.2) (he : c.1*b.2 ≤ b.1*c.2) : Live c x := by
  have h₁ : (c.1:ℝ)*b.2 ≤ b.1*c.2 := by exact_mod_cast he
  have h₂ : (0:ℝ) < b.2 := by exact_mod_cast hb.1
  have h₃ : (0:ℝ) < c.2 := by exact_mod_cast hc
  refine ⟨hc, (mul_lt_mul_iff_left₀ h₂).mp ?_⟩
  nlinarith only [h₁,mul_lt_mul_of_pos_right hb.2 h₃]

theorem merge_left {b c : Endpoint} {x : ℝ} (hb : Live b x) : Live (merge b c) x := by
  unfold merge
  rw [ite_eq_right hb.1.ne']
  split
  · exact hb
  · rename_i hc
    split
    · exact hb
    · rename_i ht
      exact live_of_bound hb (by omega) (by omega)

theorem merge_right {b c : Endpoint} {x : ℝ} (hc : Live c x) : Live (merge b c) x := by
  unfold merge
  split
  · exact hc
  · rename_i hb
    rw [ite_eq_right hc.1.ne']
    split
    · rename_i ht
      exact live_of_bound hc (by omega) ht
    · exact hc

noncomputable def scale (p z : ℕ) : ℝ := Real.log z / Real.log p

theorem scale_mul {p u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    scale p (u*v) = scale p u + scale p v := by
  unfold scale
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity), add_div]

theorem scale_pow (p z e : ℕ) : scale p (z^e) = (e:ℝ)*scale p z := by
  unfold scale
  rw [Nat.cast_pow, Real.log_pow]
  ring

theorem scale_self {p : ℕ} (hp : 1 < p) : scale p p = 1 := by
  have h : 0 < Real.log (p:ℝ) := Real.log_pos (by exact_mod_cast hp)
  exact div_self h.ne'

theorem scale_lt {p m n : ℕ} (hp : 1 < p) (hm : 0 < m) (hn : 0 < n) :
    m < n ↔ scale p m < scale p n := by
  have h : 0 < Real.log (p:ℝ) := Real.log_pos (by exact_mod_cast hp)
  unfold scale
  rw [div_lt_div_iff_of_pos_right h, Real.log_lt_log_iff (by positivity) (by positivity)]
  exact_mod_cast Iff.rfl

theorem initial_sound {a b c p q s : ℕ} (r : Raw a b c p q s) (mo : Motion a b c p q s)
    (short : Bool) (hs : short = true → s < q^2) :
    (initial a b short).Upper (scale p q) (scale p s) := by
  have hp := r.pp.pos
  have hq := r.qp.pos
  have move := fun {z : ℕ} (hz : 0 < z) => (scale_lt r.pp.one_lt r.sp.pos hz).mp
  unfold initial
  split
  · rename_i h
    have he := move (by positivity : 0 < q^2) (hs h)
    rw [scale_pow] at he
    simpa [Row.Upper] using he
  · split
    · rename_i h
      have he := move (by positivity) (mo.activation.1 h)
      rw [scale_mul (by positivity) (by positivity), scale_pow, scale_pow, scale_self r.pp.one_lt] at he
      simpa [Row.Upper] using he
    · rename_i h
      have he := move (by positivity) (mo.activation.2 (by omega))
      rw [scale_mul (by positivity) (by positivity), scale_pow, scale_pow, scale_self r.pp.one_lt] at he
      simpa [Row.Upper] using he

theorem paths_sound {a b c p q s : ℕ} (r : Raw a b c p q s) (bd : Bounds a b c p q s)
    (mo : Motion a b c p q s) (n i j k : ℕ) (A' B' C' t : Row)
    (ha : Cost a i) (hb : Cost b j) (hc : Cost c k)
    (hA : A'.First (scale p q) (scale p s)) (hB : B'.Second (scale p q) (scale p s))
    (hC : C'.Upper (scale p q) (scale p s)) (ht : t.Upper (scale p q) (scale p s)) :
    Live (paths a b c t n i j k A' B' C') (scale p q) := by
  have hp := r.pp.pos
  have hq := r.qp.pos
  have hs := r.sp.pos
  have hx := (scale_lt r.pp.one_lt hp hq).mp r.pq
  have hy := (scale_lt r.pp.one_lt hq hs).mp r.qs
  have hx' := (scale_lt r.pp.one_lt hq (by positivity : 0 < p^3)).mp bd.qhi
  rw [scale_self r.pp.one_lt] at hx
  rw [scale_pow, scale_self r.pp.one_lt, mul_one] at hx'
  norm_num at hx'
  induction n generalizing i j k A' B' C' with
  | zero => exact hull_sound hx hx' hy hA hB hC ht
  | succ n ih =>
    rw [paths]
    split
    · exact hull_sound hx hx' hy hA hB hC ht
    rename_i ni
    have hj : 0 < j := by
      have bp := r.bp
      unfold Cost at hb
      omega
    have hk : 0 < k := by
      have cp := r.cp
      unfold Cost at hc
      omega
    rcases mo.next i j k ha hb hc (by omega) with ⟨ne,step⟩|⟨ne,step⟩|⟨ne,step⟩
    · apply merge_left
      rw [ite_eq_right ne]
      refine ih _ _ _ _ _ _ (Or.inl rfl) hb hc ⟨hj,hk,?_⟩ hB hC
      have he := (scale_lt r.pp.one_lt (by positivity : 0 < p^a)
        (by positivity : 0 < p*q^j*s^k)).mp step
      rw [scale_pow, scale_mul (by positivity) (by positivity),
        scale_mul (by positivity) (by positivity), scale_pow, scale_pow,
        scale_self r.pp.one_lt] at he
      simpa only [mul_one] using he
    · apply merge_right
      apply merge_left
      rw [ite_eq_right ne]
      refine ih _ _ _ _ _ _ ha (Or.inl rfl) hc hA ⟨hk,?_⟩ hC
      have he := (scale_lt r.pp.one_lt (by positivity : 0 < q^b)
        (by positivity : 0 < p^(i+1)*s^k)).mp step
      rw [scale_pow, scale_mul (by positivity) (by positivity), scale_pow, scale_pow,
        scale_self r.pp.one_lt] at he
      simpa only [Nat.cast_add, Nat.cast_one, mul_one] using he
    · apply merge_right
      apply merge_right
      rw [ite_eq_right ne]
      refine ih _ _ _ _ _ _ ha hb (Or.inl rfl) hA hB ⟨r.cp,?_⟩
      have he := (scale_lt r.pp.one_lt (by positivity : 0 < s^c)
        (by positivity : 0 < p^(i+1)*q^j)).mp step
      rw [scale_pow, scale_mul (by positivity) (by positivity), scale_pow, scale_pow,
        scale_self r.pp.one_lt] at he
      simpa only [mul_one] using he

theorem schedule_live {a b c p q s : ℕ} (r : Raw a b c p q s) (bd : Bounds a b c p q s)
    (mo : Motion a b c p q s) (short : Bool) (hs : short = true → s < q^2) :
    Live (schedule a b c short) (scale p q) := by
  have hx := (scale_lt r.pp.one_lt r.pp.pos r.qp.pos).mp r.pq
  have hy := (scale_lt r.pp.one_lt r.qp.pos r.sp.pos).mp r.qs
  rw [scale_self r.pp.one_lt] at hx
  have hi := initial_sound r mo short hs
  apply paths_sound r bd mo _ _ _ _ _ _ _ _ (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) _ _ hi hi
  · simp [Row.First]
    linarith
  · simp [Row.Second]
    linarith

theorem live_powers {p q h : ℕ} {w : Endpoint} (hp : 1 < p) (hq : 0 < q)
    (wh : Live w (scale p q)) (le : q ≤ h) : p^w.1 < h^w.2 := by
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_left le w.2)
  apply (scale_lt hp (by positivity) (by positivity)).mpr
  rw [scale_pow, scale_pow, scale_self hp, mul_one]
  exact wh.2

theorem upper_tail {D V U M Q s : ℕ}
    (hm : 0 < M) (hMQ : M ≤ Q) (hgap : V < D*M)
    (h : D*Q*s < V*s + U*Q) :
    s ≤ U*M/(D*M-V) := by
  have h₁ : D*M*s*Q < V*s*Q + U*M*Q := by
    calc
      D*M*s*Q = D*Q*s*M := by ring
      _ < (V*s + U*Q)*M := Nat.mul_lt_mul_of_pos_right h hm
      _ = V*s*M + U*M*Q := by ring
      _ ≤ V*s*Q + U*M*Q :=
        Nat.add_le_add (Nat.mul_le_mul_left (V*s) hMQ) (Nat.le_refl _)
  have h₂ : (D*M-V)*s*Q + V*s*Q < V*s*Q + U*M*Q := by
    rw [← Nat.add_mul, ← Nat.add_mul, Nat.sub_add_cancel hgap.le]
    exact h₁
  have h₃ : (D*M-V)*s < U*M := by
    by_contra! hn
    have hh := Nat.mul_le_mul_right Q hn
    omega
  apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hgap)).2
  simpa only [Nat.mul_comm] using h₃.le

/-- Put B = c P_a(p) P_b(q). These two inequalities come from the two bounds
    on the final tail, including the equality case c = 1. -/
theorem final_coordinate {B E s : ℕ} (hs : 1 ≤ s) (he : 0 < E)
    (lo : (s-1)*E < B) (hi : B ≤ s*E) :
    s = (B+E-1)/E := by
  have hlo : s*E < B+E := by
    calc
      s*E = (s-1+1)*E := by rw [Nat.sub_add_cancel hs]
      _ = (s-1)*E + E := by ring
      _ < B+E := by omega
  have h₁ : s ≤ (B+E-1)/E := (Nat.le_div_iff_mul_le he).2 (by omega)
  have h₂ : (B+E-1)/E < s+1 := by
    apply (Nat.div_lt_iff_lt_mul he).2
    rw [Nat.add_mul, Nat.one_mul]
    omega
  omega

theorem prime_clean {z m n : ℕ} (hz : z.Prime) (h : n < z) (hd : m ∣ n.factorial) :
    z.Coprime m :=
  hz.coprime_iff_not_dvd.mpr fun d => h.not_ge ((Nat.Prime.dvd_factorial hz).mp (dvd_trans d hd))

theorem eye_true {z : ℕ} (hz : z.Prime) (hm : 11 ≤ z) : eye z = true := by
  unfold eye
  apply beq_iff_eq.mpr
  split
  · exact (prime_clean hz (show 7 < z by omega) (by decide +kernel)).gcd_eq_one
  · exact (prime_clean hz (show 43 < z by omega) (by decide +kernel)).gcd_eq_one

theorem trial_true {a b c p q s : ℕ} (r : Raw a b c p q s) (bd : Bounds a b c p q s) :
    trial a b c p q = true := by
  have eq : s = far a b c p q := final_coordinate r.sp.pos bd.epos bd.slo bd.shi
  have eq₁ := eye_true r.qp (bd.pmin.trans r.pq.le)
  have eq₂ := eye_true r.sp (bd.pmin.trans (r.pq.trans r.qs).le)
  have lo := bd.qlo
  have mid := r.pq
  have hi := r.qs
  have he := bd.epos
  have h : ¬(q ≤ H a b c ∨ q ≤ p) := by omega
  simp [trial, h, eq₁, eq₂, he.ne', ← eq, hi.not_ge, r.eqn]

theorem resid_lt {a b c p q s : ℕ} (bd : Bounds a b c p q s) : resid a b c p < q :=
  (Nat.div_lt_iff_lt_mul bd.dpos).mpr (by simpa only [mul_comm] using bd.vlt)

theorem le_bound {a b c p q s : ℕ} (bd : Bounds a b c p q s) : q ≤ bound a b c p := by
  have h : q - 1 ≤ W a b c p / D a b c p :=
    (Nat.le_div_iff_mul_le bd.dpos).mpr (by simpa only [mul_comm] using bd.wle)
  unfold bound
  omega

theorem gap_short {D V U q s : ℕ} (hd : 0 < D) (hu : U ≤ D + 2 * V)
    (hq : V / D + 4 ≤ q) (ht : D*(q-1)*s < V*s+U*(q-1)) : s < q^2 := by
  have hq4 : 4 ≤ q := (Nat.le_add_left 4 (V / D)).trans hq
  have hv := (Nat.div_lt_iff_lt_mul hd).mp (show V / D < q-3 by omega)
  have h₁ : V+2*D < D*(q-1) := by
    rw [show q-1 = q-3+2 by omega]
    nlinarith
  have h₂ : U < 2*D*q := by
    have hh : D*q = D*(q-1)+D := by
      calc
        D*q = D*(q-1+1) := by rw [Nat.sub_add_cancel (by omega)]
        _ = _ := by ring
    nlinarith only [hu,hh,h₁,hd]
  have h₃ : 2*D*s < U*(q-1) := by
    nlinarith only [ht,Nat.mul_le_mul_right s h₁.le]
  apply (Nat.mul_lt_mul_left (show 0 < 2*D by omega)).mp
  exact h₃.trans_le (calc
    U*(q-1) ≤ (2*D*q)*q := Nat.mul_le_mul h₂.le (by omega)
    _ = _ := by ring)

theorem small_s {a b c p q s : ℕ} (r : Raw a b c p q s) (bd : Bounds a b c p q s)
    (hq : resid a b c p + 4 ≤ q) : s < q^2 := by
  apply gap_short bd.dpos _ hq bd.tail
  have hp := r.bp
  have h : (b+1)*(c+1)*pol a p ≤ 2*V a b c p := calc
    _ ≤ (2*b)*(c+1)*pol a p := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = _ := by unfold V; ring
  unfold D
  omega

theorem pol_one (a p : ℕ) (hp : 2 ≤ p) : pol a p ≡ 1 [MOD p] := by
  induction a with
  | zero => rw [pol_zero p hp]
  | succ a ih =>
    rw [pol_succ a p hp]
    have hm : (a+2)*p^(a+1) ≡ 0 [MOD p] := by
      apply Nat.modEq_zero_iff_dvd.mpr
      rw [pow_succ]
      exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    simpa only [Nat.add_zero] using ih.add hm

theorem pol_dvd {a b c p q s : ℕ} (r : Raw a b c p q s) :
    pol a p ∣ H a b c * q^b * s^c := by
  have ni : ¬p ∣ 1 := r.pp.not_dvd_one
  have co := r.pp.coprime_iff_not_dvd.mpr ((pol_one a p r.pp.two_le).dvd_iff dvd_rfl |>.not.mpr ni)
  apply (co.symm.pow_right a).dvd_of_dvd_mul_left
  rw [show p^a*(H a b c*q^b*s^c) = H a b c*p^a*q^b*s^c by ring, ← r.eqn]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

theorem small_divisor {a b c p q s d : ℕ} (r : Raw a b c p q s)
    (hd : 0 < d) (hq : d < q) (dv : d ∣ pol a p) : d ∣ H a b c := by
  have co : d.Coprime q := (r.qp.coprime_iff_not_dvd.mpr
    fun h => hq.not_ge (Nat.le_of_dvd hd h)).symm
  have co' : d.Coprime s := (r.sp.coprime_iff_not_dvd.mpr
    fun h => (hq.trans r.qs).not_ge (Nat.le_of_dvd hd h)).symm
  exact (co.pow_right b).dvd_of_dvd_mul_right
    ((co'.pow_right c).dvd_of_dvd_mul_right (dvd_trans dv (pol_dvd r)))

/- For every even e in the box, the image of fan x e modulo 32 on units
   is already covered by x = 1, 3, 7. Prove this once, by a small table. -/
def three (f : ℕ → Bool) : Bool := f 1 || f 3 || f 7
def cover32 (e x : ℕ) : Bool := three fun y => fan x e % 32 == fan y e % 32

theorem table32 :
    allNat (fun i => allNat (fun x => x.gcd 32 != 1 || cover32 (2*i) x) 32) 25 = true := by
  decide +kernel

theorem three_mk {f : ℕ → Bool} {x : ℕ} (h : x = 1 ∨ x = 3 ∨ x = 7)
    (hx : f x = true) : three f = true := by
  rcases h with rfl|rfl|rfl <;> simp [three, hx]

theorem reduce32 {e x : ℕ} (he : e < 50) (h : e % 2 = 0) (hx : x < 32) (hg : x.gcd 32 = 1) :
    ∃ u : ℕ, (u = 1 ∨ u = 3 ∨ u = 7) ∧ fan x e ≡ fan u e [MOD 32] := by
  have ht := allNat_at (allNat_at table32 (show e/2 < 25 by omega)) hx
  simp only [hg, bne_self_eq_false, Bool.false_or, show 2*(e/2) = e by omega,
    cover32, three, Bool.or_eq_true, beq_iff_eq] at ht
  rcases ht with (h₁|h₃)|h₇
  · exact ⟨1, Or.inl rfl,h₁⟩
  · exact ⟨3, Or.inr (Or.inl rfl),h₃⟩
  · exact ⟨7, Or.inr (Or.inr rfl),h₇⟩

def pack32 (a b c : ℕ) : Bool :=
  decide (a % 2 ≠ 0 ∨ b % 2 ≠ 0 ∨ c % 2 ≠ 0) ||
  three fun x => three fun y => three fun z =>
    fan x a * fan y b * fan z c % 32 == H a b c % 32

def pack32P (a b c p : ℕ) : Bool :=
  decide (b % 2 ≠ 0 ∨ c % 2 ≠ 0) ||
  three fun y => three fun z =>
    pol a p * fan y b * fan z c % 32 == H a b c*p^a % 32

theorem pack32_true {a b c p q s : ℕ} (mo : Motion a b c p q s)
    (h : fits a b c 32 = true) : pack32 a b c = true := by
  rw [pack32, Bool.or_eq_true, decide_eq_true_eq]
  by_cases he : a % 2 ≠ 0 ∨ b % 2 ≠ 0 ∨ c % 2 ≠ 0
  · exact Or.inl he
  right
  obtain ⟨ha,hb,hc⟩ := mo.cap
  obtain ⟨x,hx,xg,h⟩ := anyUnit_iff.mp h
  obtain ⟨y,hy,yg,h⟩ := anyUnit_iff.mp h
  obtain ⟨z,hz,zg,h⟩ := anyUnit_iff.mp h
  obtain ⟨u,hu,eu⟩ := reduce32 (e:=a) ha (by omega) hx xg
  obtain ⟨v,hv,ev⟩ := reduce32 (e:=b) (by omega) (by omega) hy yg
  obtain ⟨w,hw,ew⟩ := reduce32 (e:=c) (by omega) (by omega) hz zg
  apply three_mk hu
  apply three_mk hv
  apply three_mk hw
  exact beq_iff_eq.mpr (((eu.mul ev).mul ew).symm.trans (beq_iff_eq.mp h))

theorem pack32P_true {a b c p q s : ℕ} (mo : Motion a b c p q s)
    (h : fitP a b c p 32 = true) : pack32P a b c p = true := by
  rw [pack32P, Bool.or_eq_true, decide_eq_true_eq]
  by_cases he : b % 2 ≠ 0 ∨ c % 2 ≠ 0
  · exact Or.inl he
  right
  obtain ⟨_,hb,hc⟩ := mo.cap
  obtain ⟨y,hy,yg,h⟩ := anyUnit_iff.mp h
  obtain ⟨z,hz,zg,h⟩ := anyUnit_iff.mp h
  obtain ⟨v,hv,ev⟩ := reduce32 (e:=b) (by omega) (by omega) hy yg
  obtain ⟨w,hw,ew⟩ := reduce32 (e:=c) (by omega) (by omega) hz zg
  apply three_mk hv
  apply three_mk hw
  exact beq_iff_eq.mpr ((((ev.mul_left (pol a p)).mul ew)).symm.trans (beq_iff_eq.mp h))

/-- A prime divisor of H must divide at least one factor. When p>31, the
    other two factors can again be screened on inverse residues. -/
def zeroImage (e m : ℕ) : Bool := anyUnit m fun u => fan u e % m == 0

def factor31 (a b c p : ℕ) : Bool :=
  decide (p ≤ 31 ∨ ¬31 ∣ H a b c ∨ 31 ∣ pol a p) || zeroImage b 31 || zeroImage c 31

theorem zeroImage_true {z e m : ℕ} (hz : 2 ≤ z) (hm : 1 < m) (hc : z.Coprime m)
    (hi : invTest m = true) (hd : m ∣ pol e z) : zeroImage e m = true := by
  obtain ⟨x,⟨hx,hxm⟩,he⟩ := get_inverse hm hc hi
  apply anyUnit_iff.mpr
  refine ⟨x,hx,hxm,beq_iff_eq.mpr ?_⟩
  apply Nat.mod_eq_zero_of_dvd
  exact ((fan_congr e z x m hz he).dvd_iff dvd_rfl).mp (dvd_mul_of_dvd_left hd _)

theorem factor31_true {a b c p q s : ℕ} (r : Raw a b c p q s) :
    factor31 a b c p = true := by
  rw [factor31, Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  by_cases h : p ≤ 31
  · exact Or.inl (Or.inl (Or.inl h))
  by_cases d : 31 ∣ H a b c
  · have hq : 31 < q := (lt_of_not_ge h).trans r.pq
    have h' : 31 ∣ pol a p*pol b q*pol c s := by
      rw [r.eqn]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left d _) _) _
    have hp : Nat.Prime 31 := by decide +kernel
    have hm : invTest 31 = true := by decide +kernel
    rcases hp.dvd_mul.mp h' with h₁|h₂
    · rcases hp.dvd_mul.mp h₁ with h₃|h₄
      · exact Or.inl (Or.inl (Or.inr (Or.inr h₃)))
      · exact Or.inl (Or.inr (zeroImage_true r.qp.two_le hp.one_lt
          (prime_clean r.qp hq (by decide +kernel)) hm h₄))
    · exact Or.inr (zeroImage_true r.sp.two_le hp.one_lt
        (prime_clean r.sp (hq.trans r.qs) (by decide +kernel)) hm h₂)
  · exact Or.inl (Or.inl (Or.inr (Or.inl d)))

/-- Exclusion by a single decreasing upper bound, for all q ≥ L+512. -/
def tailClear (a b c p : ℕ) : Bool :=
  let m := resid a b c p + 512
  let M := m-1
  let u := U a b c p*M/(D a b c p*M-V a b c p)
  let h := bound a b c p
  decide (V a b c p < D a b c p*M ∧
    (H a b c*h^b*u^c < pol a p ∨
      (4 ≤ a ∧ 4 ≤ b ∧ 4 ≤ c ∧ p*h^2*u^2 ≤ p^a ∧
        p^3*u^2 ≤ m^b ∧ p^3*h^2 ≤ m^c)))

def divisors (a b c p : ℕ) : Bool :=
  [7,11,19,29,53,59,79,257,269,307,397].all fun d : ℕ =>
    decide (0 < d → d ≤ max p (max (H a b c) (resid a b c p)) →
      d ∣ pol a p → d ∣ H a b c)

def coarse (a b c p : ℕ) : Bool :=
  let w := schedule a b c true
  let h := bound a b c p
  decide (0 < w.2 ∧ p < h ∧ H a b c < h ∧ resid a b c p + 4 ≤ h ∧ p^w.1 < h^w.2)

def distant (a b c p : ℕ) : Bool :=
  coarse a b c p && divisors a b c p && fitP a b c p 5 &&
  factor31 a b c p && pack32P a b c p &&
    (!tailClear a b c p || anyNat (fun i => trial a b c p (resid a b c p + 4 + i)) 508)

def atPrime (a b c p : ℕ) : Bool :=
  eye p && (near a b c p || distant a b c p)

def screen (a b c : ℕ) : Bool :=
  decide (H a b c ≥ 21 ∧ (H a b c % 2 = 1 → a % 4 ≤ 1 ∧ b % 4 ≤ 1 ∧ c % 4 ≤ 1)) &&
  fits a b c 3 && ((schedule a b c false).2 != 0) &&
  fits a b c 9 && fits a b c 5 && fits a b c 8 &&
  pack32 a b c

def atTriple (a b c : ℕ) : Bool :=
  let z := (A a b c + 1)/2
  screen a b c && anyNat (fun i => atPrime a b c ((z+i)*2+1)) (3*H a b c/2-z)

def clearSlice (c : ℕ) : Bool :=
  allNat (fun j => allNat (fun i => !(atTriple (i+1) (j+1) c)) 49) 37

theorem tail_limit {a b c p q s : ℕ} (r : Raw a b c p q s) (bd : Bounds a b c p q s)
    (mo : Motion a b c p q s) (ht : tailClear a b c p = true) : q < resid a b c p + 512 := by
  by_contra! hq
  let m := resid a b c p + 512
  let M := m-1
  let u := U a b c p*M/(D a b c p*M-V a b c p)
  let h := bound a b c p
  have hm : 0 < M := by unfold M m; omega
  have hmq : M ≤ q-1 := by unfold M m; omega
  have hb : q ≤ h := le_bound bd
  unfold tailClear at ht
  obtain ⟨hv,hh⟩ := of_decide_eq_true ht
  have hs : s ≤ u := upper_tail hm hmq hv bd.tail
  rcases hh with hw|⟨ha,hb',hc,x,y,z⟩
  · have hp := r.qp.pos
    have hsp := r.sp.pos
    have hH : 0 < H a b c := Nat.lt_of_lt_of_le (by decide : 0 < 21) bd.hmin
    have h₁ : pol a p ≤ H a b c * q^b * s^c :=
      Nat.le_of_dvd (by positivity) (pol_dvd r)
    have h₂ : H a b c * q^b * s^c ≤ H a b c * h^b * u^c :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)) (Nat.pow_le_pow_left hs _)
    exact hw.not_ge (h₁.trans h₂)
  · have jump := mo.next 2 2 2 (Or.inr (by omega)) (Or.inr (by omega))
      (Or.inr (by omega)) (by omega)
    rcases jump with ⟨_,jump⟩|⟨_,jump⟩|⟨_,jump⟩
    · exact jump.not_ge (le_trans
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb 2))
          (Nat.pow_le_pow_left hs 2)) x)
    · have lo : m^b ≤ q^b := Nat.pow_le_pow_left hq _
      exact jump.not_ge ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs 2)).trans (y.trans lo))
    · have lo : m^c ≤ s^c := Nat.pow_le_pow_left (hq.trans r.qs.le) _
      exact jump.not_ge ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb 2)).trans (z.trans lo))

theorem divisors_true {a b c p q s : ℕ} (r : Raw a b c p q s) (bd : Bounds a b c p q s) :
    divisors a b c p = true := by
  apply List.all_eq_true.mpr
  intro d _
  apply decide_eq_true
  intro hd he hdv
  exact small_divisor r hd
    (lt_of_le_of_lt he (max_lt r.pq (max_lt bd.qlo (resid_lt bd)))) hdv

theorem coarse_true {a b c p q s : ℕ} (r : Raw a b c p q s) (bd : Bounds a b c p q s)
    (mo : Motion a b c p q s) (hq : resid a b c p + 4 ≤ q) :
    coarse a b c p = true := by
  have hw := schedule_live r bd mo true (fun _ => small_s r bd hq)
  have hb := le_bound bd
  apply decide_eq_true
  exact ⟨hw.1,r.pq.trans_le hb,bd.qlo.trans_le hb,hq.trans hb,
    live_powers r.pp.one_lt r.qp.pos hw hb⟩

theorem small_coprime {a b c p q s m : ℕ} (r : Raw a b c p q s) (bd : Bounds a b c p q s)
    (hm : m ∣ Nat.factorial 10) :
    p.Coprime m ∧ q.Coprime m ∧ s.Coprime m := by
  have h : 10 < p := bd.pmin
  exact ⟨prime_clean r.pp h hm, prime_clean r.qp (h.trans r.pq) hm,
    prime_clean r.sp ((h.trans r.pq).trans r.qs) hm⟩

theorem fits_small {a b c p q s m : ℕ} (r : Raw a b c p q s) (bd : Bounds a b c p q s)
    (hm : m ∣ Nat.factorial 10) (hh : 1 < m) (hi : invTest m = true) :
    fits a b c m = true := by
  obtain ⟨u,v,w⟩ := small_coprime r bd hm
  exact fits_true r hh hi u v w

theorem fitP_small {a b c p q s m : ℕ} (r : Raw a b c p q s) (bd : Bounds a b c p q s)
    (hm : m ∣ Nat.factorial 10) (hh : 1 < m) (hi : invTest m = true) :
    fitP a b c p m = true := by
  obtain ⟨_,v,w⟩ := small_coprime r bd hm
  exact fitP_true r hh hi v w

theorem anyNat_mk {f : ℕ → Bool} {n x : ℕ} (hx : x < n) (hw : f x = true) :
    anyNat f n = true := by
  unfold anyNat
  cases he : allNat _ n with
  | false => rfl
  | true =>
    have hh := allNat_at he hx
    simp [hw] at hh

theorem distant_true {a b c p q s : ℕ} (r : Raw a b c p q s) (bd : Bounds a b c p q s)
    (mo : Motion a b c p q s) (hq : resid a b c p + 4 ≤ q) :
    distant a b c p = true := by
  unfold distant
  simp only [Bool.and_eq_true, Bool.or_eq_true]
  refine ⟨⟨⟨⟨⟨coarse_true r bd mo hq,divisors_true r bd⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · exact fitP_small r bd (by decide +kernel) (by decide) (by decide +kernel)
  · exact factor31_true r
  · exact pack32P_true mo (fitP_small r bd (by decide +kernel) (by decide) (by decide +kernel))
  · cases ht : tailClear a b c p with
    | false => exact Or.inl rfl
    | true =>
      right
      have upper := tail_limit r bd mo ht
      let i := q - (resid a b c p + 4)
      have hi : i < 508 := by unfold i; omega
      apply anyNat_mk hi
      rw [show resid a b c p + 4 + i = q by unfold i; omega]
      exact trial_true r bd

theorem atPrime_true {a b c p q s : ℕ} (r : Raw a b c p q s) (bd : Bounds a b c p q s)
    (mo : Motion a b c p q s) : atPrime a b c p = true := by
  rw [atPrime,Bool.and_eq_true,Bool.or_eq_true]
  refine ⟨eye_true r.pp bd.pmin,?_⟩
  by_cases h : resid a b c p + 4 ≤ q
  · exact Or.inr (distant_true r bd mo h)
  left
  have lo := resid_lt bd
  have ht := trial_true r bd
  unfold near
  rcases show q = resid a b c p + 1 ∨ q = resid a b c p + 2 ∨ q = resid a b c p + 3 by omega
    with he|he|he <;> rw [he] at ht <;> simp [ht]

theorem screen_true {a b c p q s : ℕ} (r : Raw a b c p q s) (bd : Bounds a b c p q s)
    (mo : Motion a b c p q s) : screen a b c = true := by
  have h := schedule_live r bd mo false (by simp)
  unfold screen
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
  refine ⟨⟨⟨⟨⟨⟨⟨bd.hmin,bd.parity⟩,?_⟩,h.1.ne'⟩,?_⟩,?_⟩,?_⟩,pack32_true mo ?_⟩ <;>
    exact fits_small r bd (by decide +kernel) (by decide) (by decide +kernel)

theorem atTriple_true {a b c p q s : ℕ} (r : Raw a b c p q s) (bd : Bounds a b c p q s)
    (mo : Motion a b c p q s) : atTriple a b c = true := by
  have hp := bd.pmin
  obtain ⟨k,hk⟩ := r.pp.odd_of_ne_two (by omega)
  have lo := bd.plo
  have hi := bd.phi
  let z := (A a b c + 1) / 2
  let i := k - z
  have hi' : i < 3*H a b c/2-z := by unfold i z; omega
  have eq : (z+i)*2+1 = p := by unfold i z; omega
  dsimp only [atTriple]
  rw [Bool.and_eq_true]
  refine ⟨screen_true r bd mo,anyNat_mk hi' ?_⟩
  rw [eq]
  exact atPrime_true r bd mo

private theorem cert01 : clearSlice 1 = true := by decide +kernel
private theorem cert02 : clearSlice 2 = true := by decide +kernel
private theorem cert03 : clearSlice 3 = true := by decide +kernel
private theorem cert04 : clearSlice 4 = true := by decide +kernel
private theorem cert05 : clearSlice 5 = true := by decide +kernel
private theorem cert06 : clearSlice 6 = true := by decide +kernel
private theorem cert07 : clearSlice 7 = true := by decide +kernel
private theorem cert08 : clearSlice 8 = true := by decide +kernel
private theorem cert09 : clearSlice 9 = true := by decide +kernel
private theorem cert10 : clearSlice 10 = true := by decide +kernel
private theorem cert11 : clearSlice 11 = true := by decide +kernel
private theorem cert12 : clearSlice 12 = true := by decide +kernel
private theorem cert13 : clearSlice 13 = true := by decide +kernel

theorem all_slices (c : ℕ) (hp : 0 < c) (hc : c < 14) : clearSlice c = true := by
  interval_cases c
  · exact cert01
  · exact cert02
  · exact cert03
  · exact cert04
  · exact cert05
  · exact cert06
  · exact cert07
  · exact cert08
  · exact cert09
  · exact cert10
  · exact cert11
  · exact cert12
  · exact cert13

theorem exclusion_by {a b c p q s : ℕ} (raw : Raw a b c p q s) (bd : Bounds a b c p q s)
    (mo : Motion a b c p q s) (cert : clearSlice c = true) : False := by
  have hit := atTriple_true raw bd mo
  have ha := raw.ap
  have hb := raw.bp
  obtain ⟨a',b',_⟩ := mo.cap
  have h₁ := allNat_at cert (show b-1 < 37 by omega)
  have h₂ := allNat_at h₁ (show a-1 < 49 by omega)
  simp [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb, hit] at h₂

theorem exclusion {a b c p q s : ℕ} (raw : Raw a b c p q s) (bd : Bounds a b c p q s)
    (mo : Motion a b c p q s) : False := by
  exact exclusion_by raw bd mo (all_slices c raw.cp mo.cap.2.2)

/-- No positive integer with precisely three prime factors counted without
multiplicity is fixed by the proper-divisor moment. -/
theorem no_fixed {n : ℕ} (hn : 0 < n) (hc : n.primeFactors.card = 3) :
    (∑ d ∈ n.properDivisors, d * d.divisors.card) ≠ n := by
  intro eq
  obtain ⟨_, _, _, _, _, _, raw⟩ := raw_of_three hn hc eq
  have bd := bounds_of_raw raw
  exact exclusion raw bd (motion raw bd)

end TripleDivisorMoment

theorem Conjectures.Oeis.A245211ThreePrimes : (by
  classical
  exact ∀ n : ℕ, 0 < n → n.primeFactors.card = 3 →
    (∑ d ∈ n.properDivisors, d * d.divisors.card) ≠ n) := by
  intro n hn hc
  exact TripleDivisorMoment.no_fixed hn hc
