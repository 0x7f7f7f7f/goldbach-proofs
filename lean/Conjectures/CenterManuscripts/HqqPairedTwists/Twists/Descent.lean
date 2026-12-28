import Mathlib
import Conjectures.CenterManuscripts.HqqPairedTwistsPtQuartic
import Conjectures.CenterManuscripts.HqqPairedTwistsPtSquareScale
import Conjectures.Bsd.CongruentDivisorCuts

-- Twists.Kernel
section

/-! Two-descent equations for a squarefree odd area, in additive form.
See Bhargava–Burungale, 2611.16130v2, §2. -/

namespace HqqPT

open scoped Classical

noncomputable def bit (p q : ℕ) : ZMod 2 := if IsSquare (q : ZMod p) then 0 else 1

noncomputable def negBit (p : ℕ) : ZMod 2 := if IsSquare (-1 : ZMod p) then 0 else 1

noncomputable def row (S : Finset ℕ) (f : ℕ → ZMod 2) (p : ℕ) : ZMod 2 :=
  ∑ q ∈ S, bit p q * (f p + f q)

def Equations (S : Finset ℕ) (A B : ℕ → ZMod 2) : Prop :=
  ∀ p ∈ S, row S A p = negBit p * B p ∧
    row S B p = negBit p * B p + bit p 2 * A p

def Rigid (S J : Finset ℕ) : Prop :=
  ∀ A B : ℕ → ZMod 2, Equations S A B →
    (∀ p ∈ S, A p = 0 ∧ B p = 0) ∨
    (∀ p ∈ S, A p = if p ∈ J then 1 else 0)

def Triangle (N : ℕ) : Prop :=
  ∃ x y z : ℚ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x^2 + y^2 = z^2 ∧ x*y = 2*(N:ℚ)

end HqqPT

end

-- Twists.Surface
section

namespace HqqPT

def Pt (d j : ℕ) : Prop :=
  ∃ r y : ℚ, y ≠ 0 ∧ (let x := (j : ℚ) * r ^ 2; y ^ 2 = x ^ 3 - (d : ℚ) ^ 2 * x)

def Target (j k : ℕ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ Squarefree n ∧ n % 8 = 5 ∧ j ∣ n ∧ n.Coprime k ∧
    Pt n j ∧ Pt (n * k) j

def F (j : ℕ) (a : ℚ) : ℚ := a ^ 4 - (j : ℚ) ^ 2

/-- A point on the specified descent class, in normalized coordinates. -/
theorem normalized {j m : ℕ} (hj : 0 < j) :
    Pt (j*m) j ↔ ∃ r u : ℚ, r ≠ 0 ∧ u ≠ 0 ∧
      r^4 - (m : ℚ)^2 = (j : ℚ) * u^2 := by
  have hq : (j : ℚ) ≠ 0 := by positivity
  apply (Conjectures.CenterManuscripts.HqqPairedTwistsPtQuartic (j*m) j).trans
  push_cast
  constructor
  · rintro ⟨r,z,hr,hz,he⟩
    refine ⟨r, z/(j:ℚ)^2, hr, div_ne_zero hz (pow_ne_zero _ hq), ?_⟩
    field_simp
    linear_combination -he
  · rintro ⟨r,u,hr,hu,he⟩
    refine ⟨r,(j:ℚ)^2*u,hr,mul_ne_zero (pow_ne_zero _ hq) hu,?_⟩
    linear_combination -(j:ℚ)^3*he

/-- Transfer the square class to the value of the fixed polynomial T⁴−j². -/
theorem parameter {j m : ℕ} (hj : 0 < j) :
    Pt (j*m) j ↔ ∃ a w : ℚ, a ≠ 0 ∧ w ≠ 0 ∧ F j a = (m : ℚ)*w^2 := by
  rw [normalized hj]
  have hjq : (0 : ℚ) < j := by positivity
  constructor
  · rintro ⟨r,u,hr,hu,he⟩
    have hdiff : r^2-(m:ℚ) ≠ 0 := by
      intro h
      have hh : r^4 = (m:ℚ)^2 := by rw [show r^4 = (r^2)^2 by ring, sub_eq_zero.mp h]
      exact (mul_ne_zero hjq.ne' (pow_ne_zero 2 hu)) (by rw [← he, hh, sub_self])
    let a := (j:ℚ)*u/(r^2-m)
    have ha : a ≠ 0 := div_ne_zero (mul_ne_zero hjq.ne' hu) hdiff
    have hs : a^2 * (r^2-(m:ℚ)) = j * (r^2+(m:ℚ)) := by
      unfold a
      rw [div_pow, sq (r^2-(m:ℚ)), div_mul_eq_div_div, div_mul_cancel₀ _ hdiff]
      apply (div_eq_iff hdiff).mpr
      linear_combination -(j:ℚ)*he
    have hplus : 0 < a^2+(j:ℚ) := by positivity
    refine ⟨a, (a^2+j)/r, ha, div_ne_zero hplus.ne' hr, ?_⟩
    unfold F
    field_simp
    linear_combination (a^2+(j:ℚ))*hs
  · rintro ⟨a,w,ha,hw,he⟩
    have hp : 0 < a^2+(j:ℚ) := by positivity
    refine ⟨(a^2+j)/w, 2*a*(a^2+j)/w^2, div_ne_zero hp.ne' hw,
      div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ha) hp.ne') (pow_ne_zero _ hw), ?_⟩
    unfold F at he
    field_simp
    linear_combination (a^4-(j:ℚ)^2 + (m:ℚ)*w^2)*he

theorem strip {j k m : ℕ} (hj : 0 < j) (hs : Squarefree j)
    (hjk : j.Coprime k) (hm : 0 < m) (h8 : m % 8 = 3) (hj8 : j % 8 = 7)
    (hjm : j.Coprime m) (hmk : m.Coprime k)
    (hp : Pt (j*m) j) (hq : Pt (j*m*k) j) : Target j k := by
  obtain ⟨d,t,hd,ht,he,hsd⟩ := Nat.sq_mul_squarefree_of_pos hm
  have hdv : d ∣ m := ⟨t^2, by rw [← he, mul_comm]⟩
  have hdt : j.Coprime d := hjm.of_dvd_right hdv
  have hk : d.Coprime k := hmk.of_dvd_left hdv
  have hmod : t^2 % 8 * (d % 8) % 8 = 3 := by
    rw [← Nat.mul_mod, he, h8]
  have ht8 : t^2 % 8 = 0 ∨ t^2 % 8 = 1 ∨ t^2 % 8 = 4 := by
    rw [Nat.pow_mod]
    have ht' := Nat.mod_lt t (by decide : 0 < 8)
    generalize t % 8 = r at *
    interval_cases r <;> decide
  have hd8 : d % 8 = 3 := by
    rcases ht8 with h | h | h <;> rw [h] at hmod <;> omega
  refine ⟨j*d, Nat.mul_pos hj hd, (Nat.squarefree_mul hdt).mpr ⟨hs,hsd⟩,
    by rw [Nat.mul_mod, hj8, hd8], dvd_mul_right j d, hjk.mul_left hk, ?_, ?_⟩
  · apply (Conjectures.CenterManuscripts.HqqPairedTwistsPtSquareScale (j*d) j t ht.ne').mp
    rwa [show t^2*(j*d) = j*m by rw [← he]; ring]
  · apply (Conjectures.CenterManuscripts.HqqPairedTwistsPtSquareScale (j*d*k) j t ht.ne').mp
    rwa [show t^2*(j*d*k) = j*m*k by rw [← he]; ring]

/-- The squarefree part of the first value carries the finite-place conditions.
The two other coordinates are tied to it by a single double-cover equation. -/
def Surface (j k : ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ m % 8 = 3 ∧ j.Coprime m ∧ m.Coprime k ∧
    ∃ a b w z : ℚ, a ≠ 0 ∧ b ≠ 0 ∧ w ≠ 0 ∧ z ≠ 0 ∧
      F j a = (m:ℚ)*w^2 ∧ F j a * F j b = (k:ℚ)*z^2

theorem surface_iff {j k : ℕ} (hj : 0 < j) (hs : Squarefree j) (hj8 : j % 8 = 7)
    (hjk : j.Coprime k) : Target j k ↔ Surface j k := by
  constructor
  · rintro ⟨n, hn, hsf, hn8, ⟨m, rfl⟩, hc, hp, hq⟩
    have hm : 0 < m := Nat.pos_of_ne_zero (right_ne_zero_of_mul hn.ne')
    have hm8 : m % 8 = 3 := by
      rw [Nat.mul_mod, hj8] at hn8
      omega
    obtain ⟨a,w,ha,hw,he⟩ := (parameter hj).mp hp
    rw [Nat.mul_assoc] at hq
    obtain ⟨b,v,hb,hv,hf⟩ := (parameter hj).mp hq
    have hmq : (m:ℚ) ≠ 0 := by positivity
    refine ⟨m, hm, hm8, Nat.coprime_of_squarefree_mul hsf,
      hc.of_dvd_left (dvd_mul_left m j), a,b,w,m*w*v,ha,hb,hw,
      mul_ne_zero (mul_ne_zero hmq hw) hv, he, ?_⟩
    rw [he,hf,Nat.cast_mul]
    ring
  · rintro ⟨m,hm,hm8,hjm,hmk,a,b,w,z,ha,hb,hw,hz,he,hf⟩
    refine strip hj hs hjk hm hm8 hj8 hjm hmk ((parameter hj).mpr ⟨a,w,ha,hw,he⟩) ?_
    rw [Nat.mul_assoc]
    have hmq : (m:ℚ) ≠ 0 := by positivity
    refine (parameter hj).mpr ⟨b,z/(m*w),hb,div_ne_zero hz (mul_ne_zero hmq hw),?_⟩
    rw [he] at hf
    rw [Nat.cast_mul]
    field_simp
    linear_combination hf

end HqqPT

end

-- Twists.Symbols
section

/-! Additive quadratic symbols for the descent equations of Bhargava–Burungale,
2611.16130v2, §2. We use Mathlib's Legendre symbol and quadratic reciprocity.
The sign map sends a product of nonzero quadratic character values to a sum
in `ZMod 2`. Squarefreeness lets us take each prime factor exactly once. -/

namespace HqqPT

private def signBit (z : ℤ) : ZMod 2 := if z = -1 then 1 else 0

private theorem signBit_mul {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    signBit (x * y) = signBit x + signBit y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

private theorem bit_eq_signBit {p : ℕ} [Fact p.Prime] (a : ℕ) :
    bit p a = signBit (legendreSym p a) := by
  by_cases h : IsSquare (a : ZMod p) <;>
    simp [bit, signBit, legendreSym.eq_neg_one_iff', h]

private theorem legendre_sign {p a : ℕ} [Fact p.Prime] (ha : ¬ p ∣ a) :
    legendreSym p a = 1 ∨ legendreSym p a = -1 := by
  apply legendreSym.eq_one_or_neg_one
  rwa [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]

theorem bit_mul {p a b : ℕ} (hp : p.Prime) (ha : ¬ p ∣ a) (hb : ¬ p ∣ b) :
    bit p (a*b) = bit p a + bit p b := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [bit_eq_signBit, bit_eq_signBit, bit_eq_signBit, Nat.cast_mul, legendreSym.mul]
  exact signBit_mul (legendre_sign ha) (legendre_sign hb)

/-- Additivity away from multiples of `d` suffices, since each initial product
divides the full product. -/
private theorem sum_primeFactors {d a : ℕ} (ha : Squarefree a) (h : ¬ d ∣ a)
    (f : ℕ → ZMod 2) (h1 : f 1 = 0)
    (hm : ∀ {x y : ℕ}, ¬ d ∣ x → ¬ d ∣ y → f (x*y) = f x + f y) :
    (∑ q ∈ a.primeFactors, f q) = f a := by
  suffices ∀ S : Finset ℕ, ¬ d ∣ ∏ q ∈ S, q → (∑ q ∈ S, f q) = f (∏ q ∈ S, q) by
    simpa only [Nat.prod_primeFactors_of_squarefree ha] using
      this a.primeFactors (by rwa [Nat.prod_primeFactors_of_squarefree ha])
  intro S
  induction S using Finset.induction_on with
  | empty => simp [h1]
  | @insert q S hq ih =>
    rw [Finset.prod_insert hq, Finset.sum_insert hq]
    intro hprod
    have hl : ¬ d ∣ q := fun hd => hprod (dvd_mul_of_dvd_left hd _)
    have hr : ¬ d ∣ ∏ r ∈ S, r := fun hd => hprod (dvd_mul_of_dvd_right hd _)
    rw [hm hl hr, ih hr]

theorem bit_factor_sum {p a : ℕ} (hp : p.Prime) (ha : Squarefree a) (h : ¬ p ∣ a) :
    (∑ q ∈ a.primeFactors, bit p q) = bit p a := by
  exact sum_primeFactors ha h (bit p) (by simp [bit]) (bit_mul hp)

/-! The two supplementary laws give characters on odd numbers, so we can
evaluate them before or after multiplying the prime factors. -/

private theorem negBit_char {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    negBit p = signBit (ZMod.χ₄ p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [← legendreSym.at_neg_one hp2]
  by_cases h : IsSquare (-1 : ZMod p) <;>
    simp [negBit, signBit, legendreSym.eq_neg_one_iff, h]

private theorem bit_two_char {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    bit p 2 = signBit (ZMod.χ₈ p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [bit_eq_signBit, Nat.cast_ofNat, legendreSym.at_two hp2]

private theorem signBit_neg_one_pow (n : ℕ) : signBit ((-1) ^ n) = (n : ZMod 2) := by
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_one_pow, h.natCast_zmod_two]
    decide
  · rw [h.neg_one_pow, h.natCast_zmod_two]
    decide

/-- In additive form the reciprocity sign has exponent
`(p / 2) * (q / 2)`, whose two factors reduce to the respective bits of `-1`. -/
theorem bit_recip {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2)
    (hq2 : q ≠ 2) (hne : p ≠ q) :
    bit p q + bit q p = negBit p * negBit q := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact q.Prime := ⟨hq⟩
  have hpq : ¬ p ∣ q := mt (Nat.prime_dvd_prime_iff_eq hp hq).mp hne
  have hqp : ¬ q ∣ p := mt (Nat.prime_dvd_prime_iff_eq hq hp).mp hne.symm
  rw [bit_eq_signBit, bit_eq_signBit, add_comm,
    ← signBit_mul (legendre_sign hqp) (legendre_sign hpq),
    legendreSym.quadratic_reciprocity hp2 hq2 hne,
    negBit_char hp hp2, negBit_char hq hq2,
    ZMod.χ₄_eq_neg_one_pow (hp.mod_two_eq_one_iff_ne_two.mpr hp2),
    ZMod.χ₄_eq_neg_one_pow (hq.mod_two_eq_one_iff_ne_two.mpr hq2)]
  simp only [signBit_neg_one_pow, Nat.cast_mul]

private theorem four_value (n : ℕ) (ho : n % 2 = 1) :
    ZMod.χ₄ n = if n % 4 = 3 then -1 else 1 := by
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  split_ifs <;> first | rfl | omega

private theorem eight_value (n : ℕ) (ho : n % 2 = 1) :
    ZMod.χ₈ n = if n % 8 = 3 ∨ n % 8 = 5 then -1 else 1 := by
  rw [ZMod.χ₈_nat_eq_if_mod_eight]
  split_ifs <;> first | rfl | omega

private theorem signBit_ite (P : Prop) [Decidable P] :
    signBit (if P then -1 else 1) = if P then 1 else 0 := by
  split <;> decide

theorem negBit_mod {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    negBit p = if p % 4 = 3 then 1 else 0 := by
  rw [negBit_char hp hp2, four_value p (hp.mod_two_eq_one_iff_ne_two.mpr hp2), signBit_ite]

theorem bit_two_mod {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    bit p 2 = if p % 8 = 3 ∨ p % 8 = 5 then 1 else 0 := by
  rw [bit_two_char hp hp2, eight_value p (hp.mod_two_eq_one_iff_ne_two.mpr hp2), signBit_ite]

/-- On odd arguments the character is a sign. At each prime use the
supplementary law, then multiply the character values in the residue ring. -/
private theorem sum_odd_char {a m : ℕ} (ha : Squarefree a) (ho : a % 2 = 1)
    (f : ℕ → ZMod 2) (χ : MulChar (ZMod m) ℤ) (P : ℕ → Prop) [DecidablePred P]
    (value : ∀ n : ℕ, n % 2 = 1 → χ n = if P n then -1 else 1)
    (prime : ∀ {p : ℕ}, p.Prime → p ≠ 2 → f p = signBit (χ p)) :
    (∑ p ∈ a.primeFactors, f p) = if P a then 1 else 0 := by
  have signs (n : ℕ) (hn : ¬ 2 ∣ n) : χ n = 1 ∨ χ n = -1 := by
    rw [value n (by omega)]
    split <;> simp
  calc
    _ = ∑ p ∈ a.primeFactors, signBit (χ p) := by
      refine Finset.sum_congr rfl fun p hp => prime (Nat.prime_of_mem_primeFactors hp) ?_
      exact (Nat.odd_iff.mpr ho).ne_two_of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    _ = signBit (χ a) := by
      refine sum_primeFactors ha (show ¬ 2 ∣ a by omega) (fun n => signBit (χ n)) ?_ ?_
      · rw [Nat.cast_one, map_one]
        decide
      · intro x y hx hy
        rw [Nat.cast_mul, map_mul]
        exact signBit_mul (signs x hx) (signs y hy)
    _ = _ := by rw [value a ho, signBit_ite]

theorem negBit_prod {a : ℕ} (ha : Squarefree a) (ho : a % 2 = 1) :
    (∑ p ∈ a.primeFactors, negBit p) = if a % 4 = 3 then 1 else 0 := by
  exact sum_odd_char ha ho negBit ZMod.χ₄ (fun n => n % 4 = 3) four_value negBit_char

theorem twoBit_prod {a : ℕ} (ha : Squarefree a) (ho : a % 2 = 1) :
    (∑ p ∈ a.primeFactors, bit p 2) = if a % 8 = 3 ∨ a % 8 = 5 then 1 else 0 := by
  exact sum_odd_char ha ho (fun p => bit p 2) ZMod.χ₈
    (fun n => n % 8 = 3 ∨ n % 8 = 5) eight_value bit_two_char

end HqqPT

end

-- Twists.Corners
section

/-!
Local residue calculations for Bhargava–Burungale, arXiv:2611.16130v2,
Lemma 2.4, equation (2.2).  We use the primitive triangle presentation of
CongruentDivisorCuts.  At p dividing one corner the other three corners
have nonzero residues.  Their pairwise products determine the two rows.
-/

namespace HqqPT.Descent

open scoped Classical

private noncomputable def residue {p : ℕ} (u : ZMod p) : ZMod 2 :=
  if IsSquare u then 0 else 1

private theorem neg_two {p : ℕ} [Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0) :
    residue (-2 : ZMod p) = negBit p + bit p 2 := by
  have h1 : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  unfold residue negBit bit
  rw [Nat.cast_ofNat, ← neg_one_mul (2 : ZMod p),
    ← quadraticChar_one_iff_isSquare (mul_ne_zero h1 h2),
    ← quadraticChar_one_iff_isSquare h1, ← quadraticChar_one_iff_isSquare h2, map_mul]
  rcases quadraticChar_dichotomy h1 with ha | ha <;>
    rcases quadraticChar_dichotomy h2 with hb | hb <;>
    norm_num [ha, hb, show (1 : ZMod 2) + 1 = 0 by decide, show (2 : ZMod 2) = 0 by decide]

/-- Cancel the nonzero squares on both sides of the local product. -/
private theorem product_bit {p a b : ℕ} [Fact p.Prime] {x y k u : ZMod p}
    (hk : k ≠ 0) (hu : u ≠ 0)
    (he : ((a : ZMod p) * x ^ 2) * ((b : ZMod p) * y ^ 2) = k * u ^ 2) :
    bit p (a * b) = residue k := by
  have e : ((a : ZMod p) * b) * (x * y) ^ 2 = k * u ^ 2 := by rw [← he]; ring
  have hxy : (x * y) ^ 2 ≠ 0 :=
    right_ne_zero_of_mul (e ▸ mul_ne_zero hk (pow_ne_zero _ hu))
  have hi : IsSquare ((a : ZMod p) * b) ↔ IsSquare k := by
    constructor
    · intro h
      rw [← mul_div_cancel_right₀ k (pow_ne_zero 2 hu), ← e]
      exact (h.mul (IsSquare.sq _)).div (IsSquare.sq _)
    · intro h
      rw [← mul_div_cancel_right₀ ((a : ZMod p) * b) hxy, e]
      exact (h.mul (IsSquare.sq _)).div (IsSquare.sq _)
  by_cases h : IsSquare k <;> simp [bit, residue, hi, h]

/-- The four rows are indexed by the unique factor among a, b, c, d
divisible by p.  The pair of supports is (cd, ac). -/
theorem corner_bits {p m n a b c d : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hm : n ≤ m) (co : m.Coprime n) (hc : CongLocal.Corners m n a b c d) :
    (p ∣ a → bit p (c*d) = negBit p ∧ bit p (b*d) = negBit p) ∧
    (p ∣ b → bit p (c*d) = 0 ∧ bit p (a*c) = 0) ∧
    (p ∣ c → bit p (a*b) = negBit p ∧ bit p (b*d) = negBit p + bit p 2) ∧
    (p ∣ d → bit p (a*b) = 0 ∧ bit p (a*c) = bit p 2) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, y, z, t, hx, hy, hz, ht⟩ := hc
  have h2 : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat (R := ZMod p) (n := 2), Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have ha : (m : ZMod p) = a * (x : ZMod p) ^ 2 := by rw [hx]; push_cast; rfl
  have hb : (n : ZMod p) = b * (y : ZMod p) ^ 2 := by rw [hy]; push_cast; rfl
  have hsum : (m : ZMod p) + n = c * (z : ZMod p) ^ 2 := by
    rw [← Nat.cast_add, hz]; push_cast; rfl
  have hdiff : (m : ZMod p) - n = d * (t : ZMod p) ^ 2 := by
    rw [← Nat.cast_sub hm, ht]; push_cast; rfl
  have h1 : residue (1 : ZMod p) = 0 := by simp [residue]
  have hneg : residue (-1 : ZMod p) = negBit p := rfl
  have htwo : residue (2 : ZMod p) = bit p 2 := by simp only [residue, bit, Nat.cast_ofNat]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have e : (m : ZMod p) = 0 := by rw [ha, (ZMod.natCast_eq_zero_iff ..).mpr h, zero_mul]
    have hn := CongLocal.nz hp co e
    rw [← hneg]
    constructor
    · apply product_bit (x := z) (y := t) (neg_ne_zero.mpr one_ne_zero) hn
      rw [← hsum, ← hdiff, e]; ring
    · apply product_bit (x := y) (y := t) (neg_ne_zero.mpr one_ne_zero) hn
      rw [← hb, ← hdiff, e]; ring
  · intro h
    have e : (n : ZMod p) = 0 := by rw [hb, (ZMod.natCast_eq_zero_iff ..).mpr h, zero_mul]
    have hm' := CongLocal.nz hp co.symm e
    rw [← h1]
    constructor
    · apply product_bit (x := z) (y := t) one_ne_zero hm'
      rw [← hsum, ← hdiff, e]; ring
    · apply product_bit (x := x) (y := z) one_ne_zero hm'
      rw [← ha, ← hsum, e]; ring
  · intro h
    have e : (m : ZMod p) = -n := eq_neg_of_add_eq_zero_left (by
      rw [hsum, (ZMod.natCast_eq_zero_iff ..).mpr h, zero_mul])
    have hn : (n : ZMod p) ≠ 0 := fun h0 => CongLocal.nz hp co (by rw [e, h0, neg_zero]) h0
    constructor
    · rw [← hneg]
      apply product_bit (x := x) (y := y) (neg_ne_zero.mpr one_ne_zero) hn
      rw [← ha, ← hb, e]; ring
    · rw [← neg_two h2]
      apply product_bit (x := y) (y := t) (neg_ne_zero.mpr h2) hn
      rw [← hb, ← hdiff, e]; ring
  · intro h
    have e : (m : ZMod p) = n := sub_eq_zero.mp (by
      rw [hdiff, (ZMod.natCast_eq_zero_iff ..).mpr h, zero_mul])
    have hn : (n : ZMod p) ≠ 0 := fun h0 => CongLocal.nz hp co (e.trans h0) h0
    constructor
    · rw [← h1]
      apply product_bit (x := x) (y := y) one_ne_zero hn
      rw [← ha, ← hb, e]; ring
    · rw [← htwo]
      apply product_bit (x := x) (y := z) h2 hn
      rw [← ha, ← hsum, e]; ring

end HqqPT.Descent

end

-- Twists.Triangle
section

/-!
The four coprime factors of a primitive triangle give the square classes
of x and x - N on the congruent number curve.  The minimal hypotenuse
argument adapts HqqDenominatorGuard.Descent (TwinDown.smaller) to an
arbitrary squarefree area.  The starting triangle may have rational sides.
-/

namespace HqqPT
namespace Descent

private def Scaled (N C : ℕ) : Prop :=
  ∃ A B V : ℕ, 0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < V ∧
    A ^ 2 + B ^ 2 = C ^ 2 ∧ A * B = 2 * N * V ^ 2

private theorem scale {N : ℕ} (ht : Triangle N) : ∃ C, Scaled N C := by
  obtain ⟨x, y, z, hx, hy, hz, hpy, harea⟩ := ht
  let V := x.den * y.den * z.den
  have hv : 0 < V := Nat.mul_pos (Nat.mul_pos x.den_pos y.den_pos) z.den_pos
  have clear (t : ℚ) (ht : 0 < t) (hd : t.den ∣ V) :
      ∃ a : ℕ, 0 < a ∧ (a : ℚ) = t * V := by
    obtain ⟨w, hw⟩ := hd
    have he : ((t.num * (w : ℤ) : ℤ) : ℚ) = t * V := by
      rw [hw]
      push_cast
      rw [← Rat.mul_den_eq_num t, mul_assoc]
    have hpos : 0 < t.num * (w : ℤ) := by
      have h : 0 < ((t.num * (w : ℤ) : ℤ) : ℚ) := by rw [he]; positivity
      exact_mod_cast h
    refine ⟨_, Int.natAbs_pos.mpr hpos.ne', ?_⟩
    rw [← he, ← Int.cast_natCast, Int.natAbs_of_nonneg hpos.le]
  obtain ⟨a, ha, ea⟩ := clear x hx (dvd_mul_of_dvd_left (dvd_mul_right ..) _)
  obtain ⟨b, hb, eb⟩ := clear y hy (dvd_mul_of_dvd_left (dvd_mul_left ..) _)
  obtain ⟨c, hc, ec⟩ := clear z hz (dvd_mul_left ..)
  refine ⟨c, a, b, V, ha, hb, hc, hv, ?_, ?_⟩
  · apply Nat.cast_injective (R := ℚ)
    push_cast
    rw [ea, eb, ec]
    linear_combination (V : ℚ) ^ 2 * hpy
  · apply Nat.cast_injective (R := ℚ)
    push_cast
    rw [ea, eb]
    linear_combination (V : ℚ) ^ 2 * harea

/-- When m and m ± n are squares, z + t and z - t are the legs of
a shorter triangle, and the square factor of its area is y². -/
private theorem smaller {N C m n x y z t : ℕ}
    (hn : 0 < n) (hm : n < m) (bound : m ^ 2 + n ^ 2 ≤ C)
    (hx : m = x ^ 2) (hy : n = N * y ^ 2)
    (hz : m + n = z ^ 2) (ht : m - n = t ^ 2) :
    ∃ C' < C, Scaled N C' := by
  have hx0 : 0 < x := Nat.pos_of_ne_zero (by
    intro e
    simp [e] at hx
    omega)
  have hy0 : 0 < y := Nat.pos_of_ne_zero (by
    intro e
    simp [e] at hy
    omega)
  have htz : t < z := by
    have hsq : t ^ 2 < z ^ 2 := by omega
    exact lt_of_not_ge (fun h => hsq.not_ge (Nat.pow_le_pow_left h 2))
  have hlt : 2 * x < C := by
    have hxm : x ≤ m := by rw [hx]; exact Nat.le_self_pow (by decide) _
    have hmm : 2 * m ≤ m ^ 2 := by nlinarith [show 2 ≤ m by omega]
    have hnn : 0 < n ^ 2 := by positivity
    omega
  refine ⟨2 * x, hlt, z + t, z - t, y, by omega, by omega, by positivity, hy0, ?_, ?_⟩
  · have hsum : z ^ 2 + t ^ 2 = 2 * x ^ 2 := by omega
    have he : (z : ℤ) ^ 2 + (t : ℤ) ^ 2 = 2 * (x : ℤ) ^ 2 := by exact_mod_cast hsum
    apply Nat.cast_injective (R := ℤ)
    push_cast [Nat.cast_sub htz.le]
    linear_combination 2 * he
  · have hdiff : z ^ 2 = t ^ 2 + 2 * (N * y ^ 2) := by omega
    have he : (z : ℤ) ^ 2 = (t : ℤ) ^ 2 + 2 * ((N : ℤ) * (y : ℤ) ^ 2) := by
      exact_mod_cast hdiff
    apply Nat.cast_injective (R := ℤ)
    push_cast [Nat.cast_sub htz.le]
    linear_combination he

/-- A minimal scaled triangle rules out the trivial pair of labels. -/
theorem nontrivial_corners {N : ℕ} (hs : Squarefree N) (ht : Triangle N) :
    ∃ m n a b c d : ℕ, 0 < n ∧ n < m ∧ m.Coprime n ∧
      a * b * c * d = N ∧ CongLocal.Corners m n a b c d ∧
      ¬ (c * d = 1 ∧ a * c = 1) := by
  classical
  have htri := scale ht
  let C := Nat.find htri
  obtain ⟨A, B, V, hA, hB, hC, hV, hpy, harea⟩ :=
    (show Scaled N C from Nat.find_spec htri)
  obtain ⟨m, n, w, hn, hm, co, par, sz, hw, he⟩ :=
    CongNormal.regular N A B C 1 V hA hB hC Nat.one_pos hV hpy (by simpa using harea)
  obtain ⟨a, b, c, d, x, y, z, t, prod, hx, hy, hz, hdiff⟩ :=
    CongSplit.split_four N m n w V hs hn hm co par hw hV he
  refine ⟨m, n, a, b, c, d, hn, hm, co, prod, ⟨x, y, z, t, hx, hy, hz, hdiff⟩, ?_⟩
  rintro ⟨hcd, hac⟩
  have hc : c = 1 := Nat.eq_one_of_dvd_one (hcd ▸ dvd_mul_right c d)
  subst c
  rw [one_mul] at hcd
  rw [mul_one] at hac
  subst a d
  simp only [one_mul, mul_one] at prod hx hz hdiff
  rw [prod] at hy
  obtain ⟨C', hlt, hsmall⟩ := smaller hn hm sz hx hy hz hdiff
  exact Nat.find_min htri hlt hsmall

/-- The abscissa N m/n has square class c d.  In the normalized quartic
the witnesses are a x/y and a z t/y². -/
theorem point_of_corners {N m n a b c d : ℕ} (hn : 0 < n) (hm : n < m)
    (prod : a * b * c * d = N) (hc : CongLocal.Corners m n a b c d) :
    Pt N (c * d) := by
  obtain ⟨x, y, z, t, hx, hy, hz, ht⟩ := hc
  have hmx : 0 < a * x ^ 2 := hx ▸ hn.trans hm
  have hny : 0 < b * y ^ 2 := hy ▸ hn
  have hsz : 0 < c * z ^ 2 := hz ▸ Nat.add_pos_right m hn
  have hdt : 0 < d * t ^ 2 := ht ▸ Nat.sub_pos_of_lt hm
  have ha := Nat.pos_of_mul_pos_right hmx
  have hcd := Nat.mul_pos (Nat.pos_of_mul_pos_right hsz) (Nat.pos_of_mul_pos_right hdt)
  have hx0 : x ≠ 0 := by intro e; simp [e] at hmx
  have hy0 : y ≠ 0 := by intro e; simp [e] at hny
  have hz0 : z ≠ 0 := by intro e; simp [e] at hsz
  have ht0 : t ≠ 0 := by intro e; simp [e] at hdt
  have hplus : (a : ℚ) * x ^ 2 + b * (y : ℚ) ^ 2 = c * (z : ℚ) ^ 2 := by
    rw [hx, hy] at hz
    exact_mod_cast hz
  have hminus : (a : ℚ) * x ^ 2 - b * (y : ℚ) ^ 2 = d * (t : ℚ) ^ 2 := by
    have e : (m : ℚ) - n = d * (t : ℚ) ^ 2 := by
      rw [← Nat.cast_sub hm.le, ht]
      push_cast
      rfl
    rw [hx, hy] at e
    push_cast at e
    exact e
  have hfac : (a : ℚ) ^ 2 * x ^ 4 - (b : ℚ) ^ 2 * y ^ 4 =
      (c : ℚ) * d * ((z : ℚ) * t) ^ 2 := by
    rw [show (c : ℚ) * d * ((z : ℚ) * t) ^ 2 =
      (c * (z : ℚ) ^ 2) * (d * (t : ℚ) ^ 2) by ring, ← hplus, ← hminus]
    ring
  rw [show N = c * d * (a * b) by rw [← prod]; ring, normalized hcd]
  refine ⟨(a : ℚ) * x / y, (a : ℚ) * (z * (t : ℚ)) / y ^ 2, by positivity, by positivity, ?_⟩
  have hyq : (y : ℚ) ≠ 0 := by exact_mod_cast hy0
  push_cast
  field_simp
  linear_combination hfac

end Descent
end HqqPT

end

-- Twists.Descent
section

/-!
The rational-point step of Bhargava–Burungale, arXiv:2611.16130v2,
Theorem 2.3.  We realize the two labels in (2.2) by the supports of cd and
ac from a primitive triangle.  Minimality excludes the zero solution, so
rigidity recovers cd = j, including the exact square class of the abscissa.
-/

namespace HqqPT
namespace Descent

def label (u p : ℕ) : ZMod 2 := if p ∈ u.primeFactors then 1 else 0

/-- On a squarefree product u v, the row at p sums precisely over the part
opposite to p.  This incorporates the diagonal convention in (2.2). -/
private theorem label_rows {N u v p : ℕ} (hs : Squarefree N) (e : u * v = N)
    (hp : p.Prime) :
    (p ∣ u → label u p = 1 ∧ row N.primeFactors (label u) p = bit p v) ∧
    (p ∣ v → label u p = 0 ∧ row N.primeFactors (label u) p = bit p u) := by
  subst N
  have co := Nat.coprime_of_squarefree_mul hs
  obtain ⟨hu, hv⟩ := (Nat.squarefree_mul co).mp hs
  have hdis : ∀ {q : ℕ}, q.Prime → q ∣ u → ¬ q ∣ v :=
    fun {_} hq hqu hqv => (Nat.not_coprime_of_dvd_of_dvd hq.one_lt hqu hqv) co
  have hd : Disjoint u.primeFactors v.primeFactors := by
    apply Finset.disjoint_left.mpr
    intro q hqu hqv
    obtain ⟨hq, hdu, _⟩ := Nat.mem_primeFactors.mp hqu
    exact hdis hq hdu (Nat.mem_primeFactors.mp hqv).2.1
  have he : row (u * v).primeFactors (label u) p =
      (∑ q ∈ u.primeFactors, bit p q * (label u p + 1)) +
      (∑ q ∈ v.primeFactors, bit p q * (label u p + 0)) := by
    rw [row, Nat.primeFactors_mul hu.ne_zero hv.ne_zero, Finset.sum_union hd]
    congr 1
    · refine Finset.sum_congr rfl fun q hq => ?_
      rw [show label u q = 1 by simp [label, hq]]
    · refine Finset.sum_congr rfl fun q hq => ?_
      have hn : q ∉ u.primeFactors := fun h => Finset.disjoint_left.mp hd h hq
      rw [show label u q = 0 by simp [label, hn]]
  constructor
  · intro hpu
    have h : label u p = 1 := ite_eq_left (Nat.mem_primeFactors.mpr ⟨hp, hpu, hu.ne_zero⟩)
    refine ⟨h, ?_⟩
    rw [he, h]
    simpa only [show (1 : ZMod 2) + 1 = 0 by decide, add_zero, mul_zero, mul_one,
      Finset.sum_const_zero, zero_add] using bit_factor_sum hp hv (hdis hp hpu)
  · intro hpv
    have hn : ¬ p ∣ u := fun hpu => hdis hp hpu hpv
    have h : label u p = 0 := ite_eq_right (fun hm => hn (Nat.mem_primeFactors.mp hm).2.1)
    refine ⟨h, ?_⟩
    rw [he, h]
    simpa only [zero_add, mul_one, mul_zero, Finset.sum_const_zero, add_zero] using
      bit_factor_sum hp hu hn

theorem equations {N m n a b c d : ℕ} (hs : Squarefree N) (h8 : N % 8 = 5)
    (hm : n ≤ m) (co : m.Coprime n) (prod : a * b * c * d = N)
    (hc : CongLocal.Corners m n a b c d) :
    Equations N.primeFactors (label (c*d)) (label (a*c)) := by
  intro p hmem
  obtain ⟨hp, hpn, _⟩ := Nat.mem_primeFactors.mp hmem
  have hp2 : p ≠ 2 := by
    intro e
    subst p
    omega
  have A := label_rows hs (show c*d*(a*b) = N by rw [← prod]; ring) hp
  have B := label_rows hs (show a*c*(b*d) = N by rw [← prod]; ring) hp
  obtain ⟨ha, hb, hc', hd⟩ := corner_bits hp hp2 hm co hc
  rw [← prod] at hpn
  rcases hp.dvd_mul.mp hpn with habc | hpd
  · rcases hp.dvd_mul.mp habc with hab | hpc
    · rcases hp.dvd_mul.mp hab with hpa | hpb
      · obtain ⟨ea, ra⟩ := A.2 (dvd_mul_of_dvd_left hpa _)
        obtain ⟨eb, rb⟩ := B.1 (dvd_mul_of_dvd_left hpa _)
        simp only [ra, rb, ea, eb, (ha hpa).1, (ha hpa).2, mul_one, mul_zero, add_zero,
          and_self]
      · obtain ⟨ea, ra⟩ := A.2 (dvd_mul_of_dvd_right hpb _)
        obtain ⟨eb, rb⟩ := B.2 (dvd_mul_of_dvd_left hpb _)
        simp only [ra, rb, ea, eb, (hb hpb).1, (hb hpb).2, mul_zero, add_zero, and_self]
    · obtain ⟨ea, ra⟩ := A.1 (dvd_mul_of_dvd_left hpc _)
      obtain ⟨eb, rb⟩ := B.1 (dvd_mul_of_dvd_right hpc _)
      simp only [ra, rb, ea, eb, (hc' hpc).1, (hc' hpc).2, mul_one, and_self]
  · obtain ⟨ea, ra⟩ := A.1 (dvd_mul_of_dvd_right hpd _)
    obtain ⟨eb, rb⟩ := B.2 (dvd_mul_of_dvd_right hpd _)
    simp only [ra, rb, ea, eb, (hd hpd).1, (hd hpd).2, mul_one, mul_zero, zero_add, and_self]

/-- A squarefree divisor is recovered from its label on the prime support
of the ambient squarefree number. -/
theorem label_inj {N u v : ℕ} (hs : Squarefree N) (hu : u ∣ N) (hv : v ∣ N)
    (he : ∀ p ∈ N.primeFactors, label u p = label v p) : u = v := by
  have eq : u.primeFactors = v.primeFactors := by
    ext p
    constructor
    · intro h
      have e := he p (Nat.primeFactors_mono hu hs.ne_zero h)
      by_contra hn
      simp [label, h, hn] at e
    · intro h
      have e := he p (Nat.primeFactors_mono hv hs.ne_zero h)
      by_contra hn
      simp [label, h, hn] at e
  calc
    u = ∏ p ∈ u.primeFactors, p := (Nat.prod_primeFactors_of_squarefree
      (hs.squarefree_of_dvd hu)).symm
    _ = ∏ p ∈ v.primeFactors, p := by rw [eq]
    _ = v := Nat.prod_primeFactors_of_squarefree (hs.squarefree_of_dvd hv)

end Descent

open Descent in
/-- A triangle supplies the prescribed square class as soon as the descent
system is rigid.  Its zero solution would shorten a minimal triangle. -/
theorem pt_of_rigid {N j : ℕ} (hs : Squarefree N) (h8 : N % 8 = 5) (hj : j ∣ N)
    (hr : Rigid N.primeFactors j.primeFactors) (ht : Triangle N) : Pt N j := by
  obtain ⟨m, n, a, b, c, d, hn, hm, co, prod, hc, hnon⟩ := nontrivial_corners hs ht
  have hcd : c*d ∣ N := ⟨a*b, by rw [← prod]; ring⟩
  have hac : a*c ∣ N := ⟨b*d, by rw [← prod]; ring⟩
  rcases hr _ _ (equations hs h8 hm.le co prod hc) with hzero | hclass
  · apply False.elim
    apply hnon
    have h1 (p : ℕ) : label 1 p = 0 := by simp [label]
    exact ⟨label_inj hs hcd (one_dvd _) (fun p h => (hzero p h).1.trans (h1 p).symm),
      label_inj hs hac (one_dvd _) (fun p h => (hzero p h).2.trans (h1 p).symm)⟩
  · rw [← label_inj hs hcd hj hclass]
    exact point_of_corners hn hm prod hc

end HqqPT

end

-- Twists.Stars
section

/-!
Contraction of the subdivided stars from Bhargava–Burungale,
2611.16130v2, Theorem 2.3. We retain the labels of the inserted
vertices, since it is the actual first square class that is needed.
-/

namespace HqqPT

open Finset

namespace Stars

abbrev F₂ := ZMod 2

variable {S U V L : Finset ℕ} {a b x l : ℕ}

structure Parts (S U V L : Finset ℕ) : Prop where
  union : S = U ∪ V ∪ L
  uv : Disjoint U V
  rest : Disjoint (U ∪ V) L

theorem Parts.swap (h : Parts S U V L) : Parts S V U L :=
  ⟨by rw [h.union, union_comm U V], h.uv.symm, by rw [union_comm V U]; exact h.rest⟩

theorem Parts.first (h : Parts S U V L) : U ⊆ S := by
  rw [h.union]
  exact subset_union_left.trans subset_union_left

theorem Parts.last (h : Parts S U V L) : L ⊆ S := by
  rw [h.union]
  exact subset_union_right

theorem Parts.split (h : Parts S U V L) (f : ℕ → F₂) :
    ∑ p ∈ S, f p = (∑ p ∈ U, f p) + (∑ p ∈ V, f p) + ∑ p ∈ L, f p := by
  rw [h.union, sum_union h.rest, sum_union h.uv]

/-- The leaf x and the centre a are the only neighbours of l.
The leaf itself sees exactly one inserted vertex. -/
structure Link (S U L : Finset ℕ) (a x l : ℕ) : Prop where
  leaf : x ∈ U
  diff : x ≠ a
  aux : l ∈ L
  pair : ∀ q ∈ S, bit l q = if q = a ∨ q = x then 1 else 0
  unique : ∀ t ∈ L, bit x t = if t = l then 1 else 0

def Pin (S : Finset ℕ) (a l : ℕ) : Prop :=
  ∀ q ∈ S, bit l q = if q = a then 1 else 0

/-- Inserted vertices touch at most one block of original vertices. -/
structure Side (S U L : Finset ℕ) (a : ℕ) : Prop where
  center : a ∈ U
  connected : ∀ x ∈ U, x ≠ a → ∃ l, Link S U L a x l
  supported : ∀ l ∈ L, (∀ q ∈ U, bit l q = 0) ∨ (∀ q ∈ S, q ∉ U → bit l q = 0)

structure Neutral (S L : Finset ℕ) : Prop where
  values : ∀ l ∈ L, negBit l = 0 ∧ bit l 2 = 0
  symm : ∀ l ∈ L, ∀ p ∈ S, bit p l = bit l p

theorem cancel (x : F₂) : x+x = 0 := by
  rw [← two_mul, show (2 : F₂) = 0 by decide, zero_mul]

theorem cancel' (x y : F₂) : x + (x + y) = y := by
  rw [← add_assoc, cancel, zero_add]

theorem Link.row_pair (h : Link S U L a x l) (ha : a ∈ S) (hx : x ∈ S)
    (f : ℕ → F₂) : row S f l = f a + f x := by
  have sub : ({a,x} : Finset ℕ) ⊆ S := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact ha
    · exact mem_singleton.mp hp ▸ hx
  unfold row
  rw [← sum_subset sub (fun q hq hn => by
    rw [h.pair q hq, ite_eq_right (by simpa using hn), zero_mul])]
  rw [sum_insert (by simp [h.diff.symm]), sum_singleton, h.pair _ ha, h.pair _ hx]
  simp only [true_or, or_true, ↓reduceIte, one_mul]
  rw [add_add_add_comm, cancel, zero_add]

theorem row_pin (h : Pin S a l) (ha : a ∈ S) (f : ℕ → F₂) :
    row S f l = f l + f a := by
  unfold row
  rw [sum_eq_single_of_mem a ha (by
    intro q hq hn
    rw [h q hq, ite_eq_right hn, zero_mul]), h a ha, ite_eq_left rfl, one_mul]

theorem Side.constant (s : Side S U L a) (hu : U ⊆ S) {f : ℕ → F₂}
    (hz : ∀ l ∈ L, row S f l = 0) : ∀ p ∈ U, f p = f a := by
  intro p hp
  by_cases he : p = a
  · rw [he]
  obtain ⟨l,h⟩ := s.connected p hp he
  exact add_left_cancel ((h.row_pair (hu s.center) (hu hp) f).symm.trans
    ((hz _ h.aux).trans (cancel (f a)).symm))

theorem Side.aux_sum (s : Side S U L a) (hu : U ⊆ S) (h : Neutral S L)
    {f : ℕ → F₂} (hz : ∀ l ∈ L, row S f l = 0) : ∑ p ∈ U, row L f p = 0 := by
  unfold row
  rw [sum_comm]
  apply sum_eq_zero
  intro l hl
  have eq : (∑ p ∈ U, bit p l * (f p + f l)) = row U f l := by
    apply sum_congr rfl
    intro p hp
    rw [h.symm l hl p (hu hp), add_comm]
  rw [eq]
  rcases s.supported l hl with hh | hh
  · exact sum_eq_zero fun p hp => by rw [hh p hp, zero_mul]
  · exact (sum_subset hu fun p hp hn => by rw [hh p hp hn, zero_mul]).trans (hz l hl)

noncomputable def cross (U V : Finset ℕ) : F₂ := ∑ p ∈ U, ∑ q ∈ V, bit p q

theorem block_row (h : Parts S U V L) {f : ℕ → F₂}
    (hu : ∀ p ∈ U, f p = f a) (hv : ∀ p ∈ V, f p = f b) {p : ℕ} (hp : p ∈ U) :
    row S f p = (∑ q ∈ V, bit p q) * (f a + f b) + row L f p := by
  rw [row, h.split, sum_mul]
  have zero : ∑ q ∈ U, bit p q * (f p + f q) = 0 :=
    sum_eq_zero fun q hq => by rw [hu _ hp, hu _ hq, cancel, mul_zero]
  rw [zero, zero_add]
  congr 1
  apply sum_congr rfl
  intro q hq
  rw [hu _ hp, hv _ hq]

theorem block_sum (h : Parts S U V L) (s : Side S U L a) (t : Side S V L b)
    (hl : Neutral S L) {f : ℕ → F₂} (hz : ∀ l ∈ L, row S f l = 0) :
    (∑ p ∈ U, row S f p) = cross U V * (f a + f b) := by
  have hu := s.constant h.first hz
  have hv := t.constant h.swap.first hz
  rw [sum_congr rfl (fun p hp => block_row h hu hv hp), sum_add_distrib, s.aux_sum h.first hl hz, add_zero, ← sum_mul]
  rfl

theorem leaf_row (h : Parts S U V L) (edge : Link S U L a x l)
    {f : ℕ → F₂} (hu : ∀ p ∈ U, f p = f a) (hv : ∀ p ∈ V, f p = f b) :
    row S f x = (∑ q ∈ V, bit x q) * (f a + f b) + (f a + f l) := by
  rw [block_row h hu hv edge.leaf]
  unfold row
  rw [sum_eq_single_of_mem l edge.aux (by
    intro q hq hn
    rw [edge.unique q hq, ite_eq_right hn, zero_mul]), edge.unique l edge.aux,
    ite_eq_left rfl, one_mul, hu _ edge.leaf]

variable {A B : ℕ → F₂}

theorem Neutral.zero_rows (h : Neutral S L) (hl : L ⊆ S) (e : Equations S A B) :
    (∀ l ∈ L, row S A l = 0) ∧ (∀ l ∈ L, row S B l = 0) := by
  constructor <;> intro l hm <;> obtain ⟨u,v⟩ := h.values l hm <;>
    obtain ⟨i,j⟩ := e l (hl hm)
  · rw [i,u,zero_mul]
  · rw [j,u,v,zero_mul,zero_mul,zero_add]

theorem aggregate (h : Parts S U V L) (s : Side S U L a) (t : Side S V L b)
    (hl : Neutral S L) (e : Equations S A B) :
    cross U V * (A a + A b) = (∑ p ∈ U, negBit p) * B a ∧
    cross U V * (B a + B b) = (∑ p ∈ U, negBit p) * B a + (∑ p ∈ U, bit p 2) * A a := by
  obtain ⟨za,zb⟩ := hl.zero_rows h.last e
  have ha := s.constant h.first za
  have hb := s.constant h.first zb
  rw [← block_sum h s t hl za, ← block_sum h s t hl zb, sum_mul, sum_mul, ← sum_add_distrib]
  constructor
  · apply sum_congr rfl
    intro p hp
    rw [(e p (h.first hp)).1, hb _ hp]
  · apply sum_congr rfl
    intro p hp
    rw [(e p (h.first hp)).2, hb _ hp, ha _ hp]

end Stars
end HqqPT

end

-- Twists.Configuration
section

namespace HqqPT.Stars

open Finset

/-- U and V are the original vertices, L the inserted primes. A pin remains
when a leaf of the second star is removed in passing from nk to n. -/
structure Configuration (S U V L : Finset ℕ) (a b : ℕ) : Prop where
  parts : Parts S U V L
  left : Side S U L a
  right : Side S V L b
  neutral : Neutral S L
  cover : ∀ l ∈ L, (∃ x, Link S U L a x l) ∨ (∃ x, Link S V L b x l) ∨ Pin S b l
  negLeft : ∑ p ∈ U, negBit p = 1
  twoLeft : ∑ p ∈ U, bit p 2 = 0
  negRight : ∑ p ∈ V, negBit p = 1
  twoRight : ∑ p ∈ V, bit p 2 = 1
  forward : cross U V = 1
  reverse : cross V U = 0
  fromLeaf : ∀ x ∈ U, x ≠ a → ∑ p ∈ V, bit x p = 1 + negBit x
  toLeaf : ∀ x ∈ V, x ≠ b → ∑ p ∈ U, bit x p = 0

end HqqPT.Stars

end

-- Twists.Primes
section

/-! Prescribing the quadratic characters of a new prime in the star construction.
We use Mathlib's finite-field nonsquare theorem, Chinese remainder theorem and
Dirichlet's theorem on primes in arithmetic progressions. -/

namespace HqqPT

/-- Both bits occur among the units modulo an odd prime. In particular the
square case uses 1, so that it imposes no prime divisor on the progression. -/
private theorem bit_residue {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (b : ZMod 2) :
    ∃ a : ℕ, a.Coprime p ∧ bit p a = b := by
  let _ : Fact p.Prime := ⟨hp⟩
  have binary : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases binary b with rfl | rfl
  · exact ⟨1, Nat.coprime_one_left p, by simp [bit]⟩
  · obtain ⟨x, hx⟩ := FiniteField.exists_nonsquare
      (ne_of_eq_of_ne (ZMod.ringChar_zmod_n p) hp2)
    have hx0 : x ≠ 0 := by
      intro h
      apply hx
      rw [h]
      exact ⟨0, (zero_mul _).symm⟩
    refine ⟨x.val, ?_, ?_⟩
    · rwa [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val, isUnit_iff_ne_zero]
    · simp [bit, hx]

/-- Combine the prescribed units by CRT, then take a prime in that reduced
residue class above every member of the old set. -/
theorem choose_prime (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p ∧ p ≠ 2)
    (f : ℕ → ZMod 2) (r : ℕ) (hr : r = 1 ∨ r = 3) :
    ∃ q : ℕ, Nat.Prime q ∧ q % 8 = r ∧ q ∉ S ∧ ∀ p ∈ S, bit p q = f p := by
  choose! a ha hbit using fun p (hp : p ∈ S) =>
    bit_residue (hs p hp).1 (hs p hp).2 (f p)
  have hn : ∀ p ∈ S, p ≠ 0 := fun p hp => (hs p hp).1.ne_zero
  obtain ⟨b, hb⟩ := Nat.chineseRemainderOfFinset a id S hn (by
    intro p hp t ht hpt
    exact (Nat.coprime_primes (hs p hp).1 (hs t ht).1).mpr hpt)
  let m := ∏ p ∈ S, p
  have hm : Nat.Coprime 8 m := by
    refine Nat.coprime_prod_right_iff.mpr fun p hp => ?_
    have h := (Nat.coprime_primes (hs p hp).1 Nat.prime_two).mpr (hs p hp).2
    exact (h.pow_right 3).symm
  obtain ⟨c, hc8, hcm⟩ := Nat.chineseRemainder hm r b
  have hd : ∀ p ∈ S, p ∣ m := fun p hp => Finset.dvd_prod_of_mem id hp
  have hc : ∀ p ∈ S, c ≡ a p [MOD p] :=
    fun p hp => (hcm.of_dvd (hd p hp)).trans (hb p hp)
  have hcop : c.Coprime (8 * m) := by
    apply Nat.Coprime.mul_right
    · rw [Nat.coprime_iff_gcd_eq_one, hc8.gcd_eq]
      rcases hr with rfl | rfl <;> decide
    · refine Nat.coprime_prod_right_iff.mpr fun p hp => ?_
      rw [Nat.coprime_iff_gcd_eq_one, (hc p hp).gcd_eq]
      exact ha p hp
  have hm0 : m ≠ 0 := Finset.prod_ne_zero_iff.mpr hn
  obtain ⟨q, hgt, hq, hqc⟩ := Nat.forall_exists_prime_gt_and_modEq (S.sup id)
    (mul_ne_zero (by decide : (8 : ℕ) ≠ 0) hm0) hcop
  refine ⟨q, hq, ?_, fun h => hgt.not_ge (Finset.le_sup (f := id) h), ?_⟩
  · have hqr : q ≡ r [MOD 8] := (hqc.of_dvd (dvd_mul_right 8 m)).trans hc8
    exact Eq.trans hqr (Nat.mod_eq_of_lt (by omega : r < 8))
  · intro p hp
    have hqa : q ≡ a p [MOD p] :=
      (hqc.of_dvd (dvd_mul_of_dvd_right (hd p hp) 8)).trans (hc p hp)
    rw [← hbit p hp]
    unfold bit
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr hqa]

end HqqPT

end

-- Twists.Crossing
section

/-! Choice of the centre of the second subdivided star. Only the total
outgoing character and the characters at the noncentral leaves are prescribed. -/

namespace HqqPT

open Finset Stars

structure Input (j k : ℕ) : Prop where
  jpos : 0 < j
  kpos : 0 < k
  jsq : Squarefree j
  ksq : Squarefree k
  cop : j.Coprime k
  j8 : j % 8 = 7
  k8 : k % 8 = 1
  jk : ∀ p : ℕ, Nat.Prime p → p ∣ j → IsSquare (k : ZMod p)
  kj : ∀ p : ℕ, Nat.Prime p → p ∣ k → IsSquare (j : ZMod p)

variable {j k a b : ℕ}

theorem Input.old (h : Input j k) (p : ℕ) (hp : p ∈ j.primeFactors ∪ k.primeFactors) :
    Nat.Prime p ∧ p ≠ 2 := by
  have hj := h.j8
  have hk := h.k8
  rcases mem_union.mp hp with e | e <;>
    exact ⟨Nat.prime_of_mem_primeFactors e, (Nat.odd_iff.mpr (by omega)).ne_two_of_dvd_nat
      (Nat.dvd_of_mem_primeFactors e)⟩

theorem Input.disj (h : Input j k) : Disjoint j.primeFactors k.primeFactors := by
  apply disjoint_left.mpr
  intro p hp hq
  exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one
    (h.cop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hq))

theorem Input.y (h : Input j k) : ∑ p ∈ j.primeFactors, negBit p = 1 := by
  have hj := h.j8
  rw [negBit_prod h.jsq (by omega), ite_eq_left (by omega)]

theorem Input.z (h : Input j k) : ∑ p ∈ j.primeFactors, bit p 2 = 0 := by
  have hj := h.j8
  rw [twoBit_prod h.jsq (by omega), ite_eq_right (by omega)]

structure Pivot (j k a b : ℕ) : Prop where
  first : a ∈ j.primeFactors
  prime : b.Prime
  b8 : b % 8 = 3
  new : b ∉ j.primeFactors ∪ k.primeFactors
  total : ∑ p ∈ j.primeFactors, bit p b = 1
  leaf : ∀ x ∈ j.primeFactors, x ≠ a → bit x b = 1 + negBit x

theorem choose_pivot (h : Input j k) : ∃ a b : ℕ, Pivot j k a b := by
  have hj := h.j8
  obtain ⟨a, hp, hd⟩ := Nat.exists_prime_and_dvd (show j ≠ 1 by omega)
  have ha : a ∈ j.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hd,h.jpos.ne'⟩
  let v : ℕ → F₂ := fun p => 1 + negBit p
  let z := ∑ p ∈ j.primeFactors.erase a, v p
  let f : ℕ → F₂ := fun p => if p = a then 1+z else v p
  obtain ⟨b, hb, h8, hn, he⟩ := choose_prime _ h.old f 3 (.inr rfl)
  have eq (p : ℕ) (hm : p ∈ j.primeFactors) : bit p b = f p :=
    he p (mem_union_left _ hm)
  refine ⟨a,b,ha,hb,h8,hn,?_,?_⟩
  · rw [← add_sum_erase _ _ ha, eq a ha]
    have hs : ∑ p ∈ j.primeFactors.erase a, bit p b = z := by
      apply sum_congr rfl
      intro p hm
      rw [eq p (mem_erase.mp hm).2]
      exact ite_eq_right (mem_erase.mp hm).1
    rw [hs, show f a = 1+z by simp [f], add_assoc, cancel, add_zero]
  · intro p hm hp
    rw [eq p hm]
    exact ite_eq_right hp

namespace Pivot

theorem yb (u : Pivot j k a b) : negBit b = 1 := by
  have hb := u.b8
  rw [negBit_mod u.prime (by omega), ite_eq_left (by omega)]

theorem zb (u : Pivot j k a b) : bit b 2 = 1 := by
  have hb := u.b8
  rw [bit_two_mod u.prime (by omega), ite_eq_left (.inl hb)]

theorem back (u : Pivot j k a b) (h : Input j k) :
    ∑ p ∈ j.primeFactors, bit b p = 0 := by
  have hb := u.b8
  have eq (p : ℕ) (hp : p ∈ j.primeFactors) : bit b p + bit p b = negBit p := by
    obtain ⟨pr,h2⟩ := h.old p (mem_union_left _ hp)
    have hn : b ≠ p := fun e => u.new (e.symm ▸ mem_union_left k.primeFactors hp)
    rw [bit_recip u.prime pr (by omega) h2 hn, u.yb, one_mul]
  have hs : (∑ p ∈ j.primeFactors, (bit b p + bit p b)) = ∑ p ∈ j.primeFactors, negBit p :=
    sum_congr rfl eq
  rw [sum_add_distrib, u.total, h.y] at hs
  exact add_right_cancel (hs.trans (zero_add (1 : F₂)).symm)

variable {R : Finset ℕ}

theorem rows (u : Pivot j k a b) (h : Input j k) (hr : R = ∅ ∨ R = k.primeFactors) :
    (∀ p ∈ j.primeFactors, ∑ q ∈ insert b R, bit p q = bit p b) ∧
    (∀ q ∈ R, ∑ p ∈ j.primeFactors, bit q p = 0) := by
  rcases hr with rfl | rfl
  · simp
  have hn : b ∉ k.primeFactors := fun t => u.new (mem_union_right _ t)
  constructor
  · intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    have he : ¬ p ∣ k := fun hd' => disjoint_left.mp h.disj hp
      (Nat.mem_primeFactors.mpr ⟨pp,hd',h.kpos.ne'⟩)
    rw [sum_insert hn, bit_factor_sum pp h.ksq he, show bit p k = 0 by simp [bit,h.jk p pp hd], add_zero]
  · intro q hq
    have pq := Nat.prime_of_mem_primeFactors hq
    have hd := Nat.dvd_of_mem_primeFactors hq
    have he : ¬ q ∣ j := fun hd' => disjoint_left.mp h.disj.symm hq
      (Nat.mem_primeFactors.mpr ⟨pq,hd',h.jpos.ne'⟩)
    rw [bit_factor_sum pq h.jsq he]
    simp [bit, h.kj q pq hd]

theorem right_sums (u : Pivot j k a b) (h : Input j k) (hr : R = ∅ ∨ R = k.primeFactors) :
    (∑ p ∈ insert b R, negBit p) = 1 ∧ (∑ p ∈ insert b R, bit p 2) = 1 := by
  rcases hr with rfl | rfl
  · simpa using And.intro u.yb u.zb
  have hn : b ∉ k.primeFactors := fun t => u.new (mem_union_right _ t)
  have hk := h.k8
  rw [sum_insert hn, sum_insert hn, u.yb, u.zb, negBit_prod h.ksq (by omega),
    twoBit_prod h.ksq (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  simp

theorem configuration {S L : Finset ℕ} (u : Pivot j k a b) (h : Input j k)
    (hr : R = ∅ ∨ R = k.primeFactors)
    (shape : Parts S j.primeFactors (insert b R) L ∧ Side S j.primeFactors L a ∧
      Side S (insert b R) L b ∧ Neutral S L ∧ (∀ l ∈ L,
        (∃ x, Link S j.primeFactors L a x l) ∨ (∃ x, Link S (insert b R) L b x l) ∨ Pin S b l)) :
    Configuration S j.primeFactors (insert b R) L a b := by
  obtain ⟨parts,left,right,neutral,cover⟩ := shape
  obtain ⟨hy,hz⟩ := u.right_sums h hr
  obtain ⟨fwd,rev⟩ := u.rows h hr
  refine ⟨parts,left,right,neutral,cover,h.y,h.z,hy,hz,?_,?_,?_,?_⟩
  · exact (sum_congr rfl fwd).trans u.total
  · have hn : b ∉ R := by
      rcases hr with rfl | rfl
      · simp
      · exact fun he => u.new (mem_union_right _ he)
    rw [cross, sum_insert hn, u.back h, sum_eq_zero rev, add_zero]
  · exact fun x hx hxa => (fwd x hx).trans (u.leaf x hx hxa)
  · exact fun x hx hxb => rev x ((mem_insert.mp hx).resolve_left hxb)

end Pivot
end HqqPT

end
