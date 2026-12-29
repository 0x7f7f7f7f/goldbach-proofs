import Mathlib

/-!
# Prime-power successors in OEIS A067720

The implication in Formal Conjectures is the motivation. Compare the written
prime-power argument of Agentic Conjectures, and the reductions R1 by LDJAI
and R2 by julianibarz in Open Math Agents. These earlier works include
the prime cutoff, parity restrictions and estimates on Euler factors.
For ordered product comparisons see also P. P. Nielsen, Odd perfect numbers,
Diophantine equations, and upper bounds, Lemmas 1.2 and 1.4.
We give a self-contained proof of the stated restrictions below.
-/

namespace A067720PowerTools

/-!
A reciprocal quartic obstruction, motivated by OEIS A067720.
See also Open Math Agents R2 by julianibarz for the prime-power branch
and LDJAI, R1, for related restrictions on prime-power successors.
This proof is independent and uses neither reduction.
-/

namespace SuccessorSquare

/-- The reciprocal factor gives a second integral order parameter. -/
theorem no_small_order {x y t : ℤ} (hx : 4 ∣ x) (hy : Odd y)
    (hpos : 0 < y) (hxy : 2*y < x) (ht : 4 < t)
    (he : t*(x*y+1) = 2*x^2+y^2-2)
    (hd : x ∣ (t+1)*(y+1)) : False := by
  have hx0 : 0 < x := by omega
  have hc : t+2-y^2 = x*(2*x-t*y) := by linear_combination he
  have ht4 : 4 ∣ t+1 := by
    have h₁ : 4 ∣ t+2-y^2 := hc.symm ▸ (dvd_mul_of_dvd_left hx _)
    have h₂ : 4 ∣ y^2-1 := by
      obtain ⟨a,rfl⟩ := hy
      exact ⟨a^2+a, by ring⟩
    convert dvd_add h₁ h₂ using 1
    ring
  have ht7 : 7 ≤ t := by omega
  have hy3 : 3 ≤ y := by
    by_contra! h
    rw [Int.odd_iff] at hy
    have he1 : y = 1 := by omega
    subst y
    have hv : (x+1) ∣ (1 : ℤ) := by
      refine ⟨t - 2*(x-1), ?_⟩
      linear_combination -he
    have := Int.le_of_dvd (by decide : (0:ℤ)<1) hv
    omega
  have h₁ : 2*x < (t+1)*(y+1) := by
    have he' : 2*x < t*y+t := by nlinarith [show 0 < t*(x-1) by exact mul_pos (by omega) (by omega)]
    nlinarith
  obtain ⟨a,ha⟩ := hd
  have ha3 : 3 ≤ a := by nlinarith
  have h₃ : 3*x ≤ (t+1)*(y+1) := by nlinarith
  have h₄ : 2*t*y < 4*x+y := by
    apply lt_of_mul_lt_mul_left _ hx0.le
    nlinarith [mul_lt_mul_of_pos_right hxy hpos]
  have h₅ : (2*t-7)*(y-2) < 18 := by linarith
  have hyy : y = 3 := by
    rw [Int.odd_iff] at hy
    nlinarith [mul_nonneg (show 0 ≤ 2*t-14 by omega) (show 0 ≤ y-2 by omega)]
  subst y
  have ht12 : t ≤ 12 := by linarith
  have hz : t+2-3^2 = 0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (show x ∣ t+2-3^2 from ⟨_, hc⟩)
    omega
  have het : t = 7 := by omega
  subst t
  have : 2*x = 7*3 := by nlinarith
  omega

/-- A reciprocal quartic and the factor allocation condition together exclude
short multiples. This does not assume either of the two factors is prime. -/
theorem quartic {p x : ℤ} (hp : Odd p) (hx : 0 < x) (h4 : 4 ∣ x)
    (hn : p*x+1 ∣ p^4-2*p^2+2) (hd : x ∣ (p-1)^2*(p+1)) :
    p ≤ 4*x := by
  by_contra! h
  have hp0 : 0 < p := by omega
  have hq : p*x+1 ∣ 2*x^4-2*x^2+1 := by
    obtain ⟨m,hm⟩ := hn
    refine ⟨x^4*m - (p*x-1)*((p*x)^2+1-2*x^2),?_⟩
    linear_combination x^4*hm
  obtain ⟨u,hu⟩ := hq
  have hu0 : 0 < u := by
    apply pos_of_mul_pos_right _ (show 0 ≤ p*x+1 by positivity)
    rw [← hu]
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ x^2-1 by nlinarith)]
  have hx1 : x ∣ u-1 := by
    exact ⟨2*x^3-2*x-p*u, by linear_combination -hu⟩
  obtain ⟨y,hy⟩ := hx1
  have hy0 : 0 ≤ y := by nlinarith
  have hey : 2*x^4-2*x^2+1 = (p*x+1)*(x*y+1) := by
    linear_combination hu + (p*x+1)*hy
  let t := 2*x^2-2-p*y
  have hty : p+y=x*t := by
    apply mul_left_cancel₀ hx.ne'
    dsimp [t]
    linear_combination -hey
  have ht : 4 < t := by nlinarith
  have hxy : 2*y < x := by
    apply lt_of_mul_lt_mul_left _ hx.le
    have he : p*y = 2*x^2-2-t := by dsimp [t]; ring
    nlinarith [mul_le_mul_of_nonneg_right h.le hy0]
  have hodd : Odd y := by
    have h₂ : 2 ∣ p+y := by rw [hty]; exact dvd_mul_of_dvd_left (dvd_trans (by decide) h4) t
    rw [Int.odd_iff] at hp ⊢
    omega
  have hy1 : 0 < y := by rw [Int.odd_iff] at hodd; omega
  have ht' : t*(x*y+1) = 2*x^2+y^2-2 := by
    have e : t = 2*x^2-2-p*y := rfl
    linear_combination e - y*hty
  have hdiv : x ∣ (t+1)*(y+1) := by
    obtain ⟨a,ha⟩ := hd
    refine ⟨(2*x-t*y)*(y+1)+t*(y^2-y*p+p^2+y-p-1)-a, ?_⟩
    linear_combination (y+1)*ht' + (y^2-y*p+p^2+y-p-1)*hty - ha
  exact no_small_order h4 hodd hy1 hxy ht ht' hdiv

/-- A sharp enough size constraint on each pair when the product has a small
totient deficit. -/
theorem pair_mass {p a b c : ℤ} (hp : 2 ≤ p) (ha : p < a) (hb : p < b)
    (hc : 1 < c) (hn : a*b*c < p^4)
    (he : (p-1)*(a*b*c) < p*((a-1)*(b-1)*(c-1))) :
    4*p^2 ≤ a*b := by
  have hp0 : 0 < p := by omega
  have hab : p^2 < a*b := by nlinarith [mul_lt_mul_of_pos_left hb (show 0 < a by omega)]
  have hl : c < p^2 := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg p)
    nlinarith [mul_lt_mul_of_pos_right hab (show 0 < c by omega)]
  have hm : p*(a+b) ≤ a*b := by
    by_contra! h
    have h1 : a*b+1 ≤ p*(a+b) := by omega
    nlinarith only [he, mul_le_mul_of_nonneg_right h1 (show 0 ≤ c-1 by omega),
      mul_nonneg (show 0 ≤ p-1 by omega) (show 0 ≤ a*b-(c-1) by omega)]
  have hs : 4*p^2 ≤ p*(a+b) := by
    have hg : 4*p ≤ a+b := by
      apply le_of_mul_le_mul_right _ (show 0 < a+b by omega)
      nlinarith [sq_nonneg (a-b)]
    nlinarith [mul_le_mul_of_nonneg_left hg hp0.le]
  exact hs.trans hm

/-- In particular the large multiple demanded by the reciprocal obstruction
cannot fit in a product of this size. -/
theorem quartic_triple {p a b x : ℤ} (hp : Odd p) (hp2 : 2 ≤ p)
    (ha : p < a) (hb : p < b) (hx : 0 < x) (h4 : 4 ∣ x)
    (hn : a*b*(p*x+1) = p^4-2*p^2+2) (hd : x ∣ (p-1)^2*(p+1))
    (he : (p-1)*(a*b*(p*x+1)) < p*((a-1)*(b-1)*(p*x))) :
    False := by
  have hp0 : 0 < p := by omega
  have hlt : a*b*(p*x+1) < p^4 := by nlinarith
  have hc : 1 < p*x+1 := by nlinarith
  have hm := pair_mass hp2 ha hb hc hlt (by simpa using he)
  have hq := quartic hp hx h4 ⟨a*b,by rw [← hn];ring⟩ hd
  have hl : p^2 ≤ 4*(p*x+1) := by nlinarith [mul_le_mul_of_nonneg_left hq hp0.le]
  nlinarith only [hlt, mul_le_mul_of_nonneg_right hm (by omega : 0 ≤ p*x+1),
    mul_le_mul_of_nonneg_left hl (sq_nonneg p)]

open Nat Finset

/-- The full divisor sum over a proper divisor avoids the top term. -/
theorem proper_divisor_bound {m d : ℕ} (hd : d ∣ m) (hlt : d < m) :
    m.totient + d ≤ m := by
  have hm : m ≠ 0 := by omega
  have h : insert m d.divisors ⊆ m.divisors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | h
    · exact Nat.mem_divisors.mpr ⟨dvd_refl _, hm⟩
    exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp h).1 hd, hm⟩
  have hnot : m ∉ d.divisors := by
    intro hx
    obtain ⟨dv,ne⟩ := Nat.mem_divisors.mp hx
    exact (not_le_of_gt hlt) (Nat.le_of_dvd (by omega) dv)
  simpa only [Finset.sum_insert hnot, Nat.sum_totient] using
    (Finset.sum_le_sum_of_subset h (f := Nat.totient))

/-- Odd prime divisors of φ(m) absent from m must come from a large prime. -/
theorem source_prime {p m : ℕ} (hp : p.Prime) (ho : 2 < p)
    (hn : ¬ p ∣ m) (h : p ∣ m.totient) :
    ∃ r, r.Prime ∧ r ∣ m ∧ p ∣ r-1 ∧ 2*p < r := by
  have hh := dvd_mul_of_dvd_left h (∏ q ∈ m.primeFactors, q)
  rw [totient_mul_prod_primeFactors] at hh
  have hprod := (hp.dvd_mul.mp hh).resolve_left hn
  obtain ⟨r,hr,hd⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff _).mp hprod
  have hr' := Nat.prime_of_mem_primeFactors hr
  have hr2 : 1 < r := hr'.one_lt
  have hrp := Nat.le_of_dvd (show 0 < r-1 by omega) hd
  have hc : Nat.Coprime 2 p :=
    (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  have hd' : 2*p ∣ r-1 :=
    hc.mul_dvd_of_dvd_of_dvd (even_iff_two_dvd.mp (hr'.even_sub_one (by omega))) hd
  exact ⟨r,hr',Nat.dvd_of_mem_primeFactors hr,hd,
    by have := Nat.le_of_dvd (by omega : 0 < r-1) hd'; omega⟩

/-- Every divisor, including each composite block, exceeds the ratio cutoff. -/
theorem large_block {p n a : ℕ} (hp : 1 < p) (hn : 1 < n)
    (h : (p-1)*n < p*n.totient) (had : a ∣ n) (ha : 1 < a) : p < a := by
  obtain ⟨b,rfl⟩ := had
  have hb : 0 < b := by by_contra! he; simp [show b = 0 by omega] at hn
  have ht := proper_divisor_bound (dvd_mul_left b a) (by nlinarith : b < a*b)
  have h₁ := Nat.mul_le_mul_left p ht
  have h₂ : (p-1)*(a*b) + a*b = p*(a*b) := by
    rw [← Nat.succ_mul, show (p-1).succ = p by omega]
  apply lt_of_mul_lt_mul_right _ hb.le
  linarith

/-- Multiplicativity is automatic on this norm under the specified equality. -/
theorem separate {p k a b : ℕ} (hp : 1 < p) (hk : 1 < k)
    (h : (p-1)*(k^2+1) < p*(k^2+1).totient)
    (he : (k^2+1).totient = k*(p*(p-1)))
    (hd : a*b ∣ k^2+1) : a.Coprime b := by
  apply Nat.coprime_of_dvd'
  intro r hr hra hrb
  have hd₂ : r*r ∣ k^2+1 := dvd_trans (Nat.mul_dvd_mul hra hrb) hd
  have hd₁ := dvd_trans (dvd_mul_right r r) hd₂
  have hrp := large_block hp (by nlinarith) h hd₁ hr.one_lt
  have ht := Nat.totient_dvd_of_dvd (show r^(1+1) ∣ k^2+1 by simpa [sq] using hd₂)
  rw [Nat.totient_prime_pow_succ hr, pow_one, he] at ht
  rcases hr.dvd_mul.mp (dvd_trans (dvd_mul_right r (r-1)) ht) with hrk|hr'
  · exact (Nat.dvd_add_iff_right (dvd_pow hrk (by decide : 2 ≠ 0))).mpr hd₁
  rcases hr.dvd_mul.mp hr' with hr'|hr'
  · have := Nat.le_of_dvd (by omega : 0 < p) hr'; omega
  · have := Nat.le_of_dvd (by omega : 0 < p-1) hr'; omega

/-- With only two factors, a divisor of p would have to exceed p. -/
theorem two_blocks {p k m x : ℕ} (hp : p.Prime) (hp4 : 4 ≤ p)
    (hk : k+1 = p^2) (hm : 1 < m) (hx : 1 < x)
    (hN : k^2+1 = (p*x+1)*m) (hd : k*(p-1) = x*(m-1)) : False := by
  have hs : k*(p-1) = p*x+(m-1) := by
    zify [show 1 ≤ p by omega,show 1 ≤ m by omega] at hk hN hd ⊢
    linear_combination hN - k*hk - p*hd
  obtain ⟨z,hz⟩ : ∃ z, x = z+1 := ⟨x-1,by omega⟩
  subst x
  have he : z*(m-1) = p*z+p := by nlinarith
  have hdv : z ∣ p := (Nat.dvd_add_iff_right (dvd_mul_left z p)).mpr ⟨_,he.symm⟩
  have hzle := Nat.le_of_dvd hp.pos hdv
  have hmle : m-1 ≤ 2*p := by
    apply le_of_mul_le_mul_left _ (by omega : 0 < z)
    nlinarith
  have hbd := Nat.mul_le_mul (show z+1 ≤ p+1 by omega) hmle
  have hf : k*(p-1) = (p+1)*(p-1)^2 := by
    zify [show 1 ≤ p by omega] at hk ⊢
    linear_combination ((p:ℤ)-1)*hk
  have hlow : 2*p < (p-1)^2 := by
    zify [show 1 ≤ p by omega]
    nlinarith
  exact (not_lt_of_ge (show (p+1)*(p-1)^2 ≤ (p+1)*(2*p) by rw [← hf, hd]; exact hbd))
    (Nat.mul_lt_mul_of_pos_left hlow (by omega))

theorem odd_factor {k p c : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hc : c.Prime)
    (hc2 : 2 < c) (hd : c ∣ k^2+1) (h : p ∣ c-1) :
    ∃ x : ℕ, 1 < x ∧ 4 ∣ x ∧ c = p*x+1 := by
  have : Fact c.Prime := ⟨hc⟩
  have hs : (k : ZMod c)^2 + 1 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ c).mpr hd
  have hn := ZMod.mod_four_ne_three_of_sq_eq_neg_one (show (k : ZMod c)^2 = -1 from
    eq_neg_of_add_eq_zero_left hs)
  have hc4 : 4 ∣ c-1 := by have := hc.eq_two_or_odd; omega
  have hop := hp.odd_of_ne_two (by omega)
  have hcp : Nat.Coprime 4 p := (Nat.coprime_two_left.mpr hop).pow_left 2
  obtain ⟨x,hx⟩ := h
  rw [hx] at hc4
  have hd4 := hcp.dvd_of_dvd_mul_left hc4
  have hx0 : 0 < x := by by_contra! hv; simp [show x=0 by omega] at hx; omega
  exact ⟨x,by omega,hd4,by omega⟩

/-- A composite cofactor supplies two unrelated large blocks. -/
theorem composite_cofactor {p k x m : ℕ} (hp : p.Prime) (hp4 : 4 ≤ p)
    (hk : k+1 = p^2) (hx : 1 < x) (h4 : 4 ∣ x)
    (hN : k^2+1 = (p*x+1)*m)
    (h : (p-1)*(k^2+1) < p*(k^2+1).totient)
    (he : (k^2+1).totient = k*(p*(p-1))) (hd : k*(p-1) = x*m.totient)
    (hm : 1 < m) (hnp : ¬ m.Prime) : False := by
  have hk1 : 1 < k := by nlinarith
  have hn1 : 1 < k^2+1 := by nlinarith
  obtain ⟨a,had,ha,hal⟩ := Nat.exists_dvd_of_not_prime2 hm hnp
  obtain ⟨b,rfl⟩ := had
  have hb : 1 < b := by by_contra! hle; nlinarith
  have hdab : a*b ∣ k^2+1 := by rw [hN]; exact dvd_mul_left _ _
  have hpa := large_block (by omega) hn1 h (dvd_trans (dvd_mul_right a b) hdab) ha
  have hpb := large_block (by omega) hn1 h (dvd_trans (dvd_mul_left b a) hdab) hb
  have hcp := separate (by omega) hk1 h he hdab
  have htm : (a*b).totient ≤ (a-1)*(b-1) := by
    rw [Nat.totient_mul hcp]
    exact Nat.mul_le_mul (Nat.le_sub_one_of_lt (Nat.totient_lt a ha))
      (Nat.le_sub_one_of_lt (Nat.totient_lt b hb))
  have hr : (p-1)*(a*b*(p*x+1)) < p*((a-1)*(b-1)*(p*x)) := by
    rw [Nat.mul_comm (a*b), ← hN]
    apply lt_of_lt_of_le h
    rw [he,show k*(p*(p-1)) = (a*b).totient*(p*x) by
      calc
        _ = p*(k*(p-1)) := by ring
        _ = _ := by rw [hd];ring]
    gcongr
  have hx' : x ∣ (p-1)^2*(p+1) := by
    refine ⟨(a*b).totient,?_⟩
    rw [← hd]
    zify [show 1 ≤ p by omega] at hk ⊢
    linear_combination -((p:ℤ)-1)*hk
  zify [show 1 ≤ a by omega,show 1 ≤ b by omega,show 1 ≤ p by omega]
    at hr hx' hN hk h4 hpa hpb hp4 hx
  apply quartic_triple (hp.odd_of_ne_two (by omega)).natCast (by omega)
    hpa hpb (by omega) h4 _ hx' hr
  linear_combination -hN + ((k:ℤ)+p^2-1)*hk

/-- The prime-square successor case of OEIS A067720. -/
theorem classification {k p : ℕ} (hp : p.Prime) (hk : k+1 = p^2)
    (heq : (k^2+1).totient = k*(k+1).totient) : k = 8 := by
  have hp2 : 2 < p := by
    have := hp.two_le
    by_contra! h
    have ep : p = 2 := by omega
    subst p
    have ek : k = 3 := by omega
    subst k
    exact absurd heq (by decide)
  by_contra hne
  have hp4 : 4 ≤ p := by
    by_contra! h
    rw [show p = 3 by omega] at hk
    omega
  have hk1 : 1 < k := by nlinarith
  have hn1 : 1 < k^2+1 := by nlinarith
  have he : (k^2+1).totient = k*(p*(p-1)) := by
    rw [heq,hk,Nat.totient_prime_pow_succ hp 1,pow_one]
  have h : (p-1)*(k^2+1) < p*(k^2+1).totient := by
    rw [he]
    calc
      _ < (p-1)*(k*(k+1)) := Nat.mul_lt_mul_of_pos_left (by nlinarith) (by omega)
      _ = _ := by rw [hk]; ring
  have hpn : ¬ p ∣ k^2+1 := fun hv => (lt_irrefl _) (large_block hp.one_lt hn1 h hv hp.one_lt)
  have hpφ : p ∣ (k^2+1).totient := by rw [he]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  obtain ⟨c,hc,hd,hpd,hpc⟩ := source_prime hp hp2 hpn hpφ
  obtain ⟨x,hx,h4,hcx⟩ := odd_factor hp hp2 hc (by omega) hd hpd
  obtain ⟨m,hN⟩ := hd
  have hsep := separate hp.one_lt hk1 h he (show c*m ∣ k^2+1 by rw [hN])
  have hv : k*(p-1) = x*m.totient := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    calc
      _ = (k^2+1).totient := by rw [he]; ring
      _ = _ := by rw [hN, Nat.totient_mul hsep, Nat.totient_prime hc, hcx]; simp [mul_assoc]
  rw [hcx] at hN
  have hm : 1 < m := by
    have hm0 : 0 < m := Nat.pos_of_mul_pos_left (by rw [← hN];omega : 0 < (p*x+1)*m)
    by_contra! hle
    have hm1 : m = 1 := by omega
    rw [hm1,Nat.totient_one,mul_one] at hv
    rw [hm1,mul_one,← hv] at hN
    have hk2 : k = p*(p-1) := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < k by omega)
      nlinarith
    zify [show 1 ≤ p by omega] at hk2
    zify at hk
    linarith
  by_cases hpm : m.Prime
  · rw [Nat.totient_prime hpm] at hv
    exact two_blocks hp hp4 hk hm hx hN hv
  exact composite_cofactor hp hp4 hk hx h4 hN h he hv hm hpm

end SuccessorSquare

/-!
Allocation of the p part of the Euler product at prime-power successors.
-/

namespace SuccessorSplit

open Nat Finset SuccessorSquare

/-- Multiplying the norm by the square of the multiplier produces
a short positive integer divisible by the chosen divisor. -/
theorem large_multiple {p u k x : ℕ} (hp : 3 ≤ p) (hu : p^2 ≤ u)
    (hl : 6*p+24 ≤ u) (hk : k+1 = p*u)
    (hx : 4 ≤ x) (hd : u*x+1 ∣ k^2+1) :
    u ≤ 3*x := by
  have hv : u*x+1 ∣ p^2+2*p*x+2*x^2 := by
    obtain ⟨m,hm⟩ := hd
    rw [← Int.natCast_dvd_natCast]
    push_cast
    zify at hk hm
    refine ⟨(x:ℤ)^2*m - p*(k*x-(p+x)), ?_⟩
    linear_combination (x:ℤ)^2*hm - x*(k*x-(p+x))*hk
  have hvv := Nat.le_of_dvd (by positivity) hv
  by_contra! hh
  have he := mul_nonneg (show 0 ≤ (x:ℤ)-4 by omega) (show 0 ≤ (u:ℤ)-3*x by omega)
  zify at hp hu hl hk hx hvv hh
  nlinarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ (x:ℤ) by omega)]

/-- A product of two surviving distinct blocks must have large mass. -/
theorem pair_mass {a b p : ℤ} (hp : 2 ≤ p) (ha : p < a) (hb : p < b)
    (h : p*(a+b-1) < a*b) : 3*p^2 < a*b := by
  have h₁ : 4*p - 2 < a+b := by
    by_contra! hh
    have h₂ : 0 ≤ a+b-2*p := by omega
    have h₃ : a+b-2*p ≤ 2*p-2 := by omega
    have h₄ := pow_le_pow_left₀ h₂ h₃ 2
    nlinarith [sq_nonneg (a-b)]
  nlinarith [mul_le_mul_of_nonneg_left (show 4*p-1 ≤ a+b by omega) (show 0 ≤ p by omega)]

/-- Two factors cannot realize the prescribed mass even when both
factors are allowed to be composite. -/
theorem two_blocks {p u k x m : ℕ} (hp : 3 ≤ p) (hu : p^2 ≤ u)
    (hk : k+1 = p*u) (hx : 4 ≤ x) (hm : p < m)
    (hn : k^2+1 = (u*x+1)*m) (hd : k*(p-1) = x*(m-1)) : False := by
  zify [show 1 ≤ p by omega,show 1 ≤ m by omega] at hp hu hk hx hm hn hd
  have hp0 : 0 < (p:ℤ) := by omega
  have hu0 : 0 < (u:ℤ) := by nlinarith
  have hmass : (k:ℤ)*(u-1) = u*x+(m-1) := by
    linear_combination hn - k*hk - u*hd
  have hx1 : (x:ℤ) < (p-1)*u := by
    apply lt_of_mul_lt_mul_left _ hp0.le
    nlinarith [mul_le_mul_of_nonneg_left (show (p:ℤ) ≤ m-1 by omega)
      (show 0 ≤ (x:ℤ) by omega),
      mul_lt_mul_of_pos_left (show (k:ℤ) < p*u by linarith) (show 0 < (p:ℤ)-1 by omega)]
  have hm1 : 4*((m:ℤ)-1) ≤ (u:ℤ)^2 := calc
    _ ≤ (x:ℤ)*(m-1) := by gcongr; omega
    _ = (k:ℤ)*(p-1) := hd.symm
    _ ≤ ((p:ℤ)*u)*p := by gcongr <;> omega
    _ ≤ (u:ℤ)^2 := by nlinarith [mul_le_mul_of_nonneg_right hu hu0.le]
  have hu1 : 4*((p:ℤ)+1) ≤ 3*u := by nlinarith
  nlinarith only [hmass,hm1,mul_lt_mul_of_pos_left hx1 hu0,
    mul_le_mul_of_nonneg_right hu1 hu0.le,hk,congrArg (fun z : ℤ => z*u) hk]

theorem apart {p u k a b : ℕ} (hp : 3 ≤ p) (hk : k+1 = p*u) (hk1 : 1 < k)
    (h : (p-1)*(k^2+1) < p*(k^2+1).totient)
    (he : (k^2+1).totient = k*(u*(p-1)))
    (hd : a*b ∣ k^2+1) : a.Coprime b := by
  apply Nat.coprime_of_dvd'
  intro r hr hra hrb
  have hd₂ : r*r ∣ k^2+1 := dvd_trans (Nat.mul_dvd_mul hra hrb) hd
  have hd₁ := dvd_trans (dvd_mul_right r r) hd₂
  have hrp := large_block (by omega) (by nlinarith) h hd₁ hr.one_lt
  have ht := Nat.totient_dvd_of_dvd (show r^(1+1) ∣ k^2+1 by simpa [sq] using hd₂)
  rw [Nat.totient_prime_pow_succ hr, pow_one, he] at ht
  rcases hr.dvd_mul.mp (dvd_trans (dvd_mul_right r (r-1)) ht) with hrk|hr'
  · exact (Nat.dvd_add_iff_right (dvd_pow hrk (by decide : 2 ≠ 0))).mpr hd₁
  rcases hr.dvd_mul.mp hr' with hru|hrp'
  · have hd₃ : r ∣ k+1 := hk.symm ▸ dvd_mul_of_dvd_right hru p
    have hr₂ : r ∣ 2 := by
      rw [show k^2+1 = (k+1)*(k-1)+2 by zify [show 1 ≤ k by omega]; ring] at hd₁
      exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hd₃ _)).mpr hd₁
    have := Nat.le_of_dvd (by decide : 0 < (2:ℕ)) hr₂
    omega
  · have := Nat.le_of_dvd (by omega : 0 < p-1) hrp'
    omega

theorem ratio_mass {p u k c m : ℕ} (hp : 3 ≤ p) (hk : k+1 = p*u) (hk1 : 1 < k)
    (h : (p-1)*(k^2+1) < p*(k^2+1).totient)
    (he : (k^2+1).totient = k*(u*(p-1)))
    (hd : k^2+1 = c*m) (hm : 1 < m) (hm' : ¬ m.Prime) : 3*p^2 < m := by
  have hn : 1 < k^2+1 := by nlinarith
  have hc : 0 < c := Nat.pos_of_mul_pos_right (by omega : 0 < c*m)
  have hc' := apart hp hk hk1 h he (show c*m ∣ k^2+1 by rw [hd])
  have hr : (p-1)*m < p*m.totient := by
    apply lt_of_mul_lt_mul_left _ hc.le
    rw [mul_left_comm,← hd]
    apply lt_of_lt_of_le h
    rw [hd,totient_mul hc',mul_left_comm c p]
    exact Nat.mul_le_mul_left p (Nat.mul_le_mul_right _ (Nat.totient_le c))
  obtain ⟨a,had,ha,hal⟩ := Nat.exists_dvd_of_not_prime2 hm hm'
  obtain ⟨b,rfl⟩ := had
  have hb : 1 < b := by by_contra! hle; nlinarith
  have hab : a*b ∣ k^2+1 := hd.symm ▸ dvd_mul_left (a*b) c
  have hpa := large_block (by omega) hn h (dvd_trans (dvd_mul_right a b) hab) ha
  have hpb := large_block (by omega) hn h (dvd_trans (dvd_mul_left b a) hab) hb
  rw [totient_mul (apart hp hk hk1 h he hab)] at hr
  have h₁ := Nat.totient_lt a ha
  have h₂ := Nat.totient_lt b hb
  zify [show 1 ≤ p by omega] at hp hr hpa hpb h₁ h₂ ⊢
  apply pair_mass (by omega) hpa hpb
  have hh : (a.totient:ℤ)*b.totient ≤ ((a:ℤ)-1)*(b-1:ℤ) := by
    apply mul_le_mul <;> omega
  nlinarith only [hr, mul_le_mul_of_nonneg_left hh (show (0:ℤ) ≤ p by omega)]

/-- Exclusion when a single factor carries the whole large divisor u. -/
theorem concentrated {p u k c x : ℕ} (hp : 3 ≤ p) (hu : p^2 ≤ u)
    (hl : 6*p + 24 ≤ u) (hk : k+1 = p*u)
    (he : (k^2+1).totient = k*(u*(p-1)))
    (hc : c.Prime) (hx : 4 ≤ x) (hc' : c = u*x + 1) (hd : c ∣ k^2+1) :
    False := by
  have hk1 : 1 < k := by nlinarith
  have hn : 1 < k^2+1 := by nlinarith
  have h : (p-1)*(k^2+1) < p*(k^2+1).totient := by
    rw [he]
    calc
      _ < (p-1)*(k*(k+1)) := Nat.mul_lt_mul_of_pos_left (by nlinarith) (by omega)
      _ = _ := by rw [hk]; ring
  have hxl := large_multiple hp hu hl hk hx (show u*x+1 ∣ k^2+1 by rwa [← hc'])
  obtain ⟨m,hm⟩ := hd
  have hcp := apart hp hk hk1 h he (show c*m ∣ k^2+1 by rw [hm])
  have ht : k*(p-1)=x*m.totient := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < u by omega)
    calc
      _ = (k^2+1).totient := by rw [he]; ring
      _ = _ := by rw [hm,totient_mul hcp,totient_prime hc,hc']; simp [mul_assoc]
  have hm1 : 1 < m := by
    have hm0 : 0 < m := Nat.pos_of_mul_pos_left (by omega : 0 < c*m)
    by_contra! hle
    rw [show m = 1 by omega, mul_one] at hm
    rw [hm,totient_prime hc,← hm] at he
    have hlt : u*(p-1) < k := by
      zify [show 1 ≤ p by omega] at hk ⊢
      nlinarith
    rw [Nat.add_sub_cancel, sq] at he
    exact (Nat.mul_lt_mul_of_pos_left hlt (by omega : 0 < k)).ne he.symm
  have hpm := large_block (by omega) hn h (dvd_trans (dvd_mul_left m c)
    (show c*m ∣ k^2+1 by rw [hm])) hm1
  by_cases hmp : m.Prime
  · rw [totient_prime hmp] at ht
    rw [hc'] at hm
    exact two_blocks hp hu hk hx hpm hm ht
  have hb := ratio_mass hp hk hk1 h he hm hm1 hmp
  have hm' : k^2+1 < p^2*u^2 := by rw [← mul_pow,← hk]; nlinarith
  rw [hm,hc'] at hm'
  nlinarith only [hm',mul_le_mul_of_nonneg_left hxl (show 0 ≤ p^2*u by omega),
    Nat.mul_le_mul_left (u*x) hb.le,Nat.zero_le m]

/-- The inequality needed for the reciprocal bound fails only at
a few prime powers, each settled by the original equality. -/
theorem growth {p k j : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hj : 2 ≤ j)
    (hk : k+1 = p*p^j) (he : (k^2+1).totient = k*(p^j*(p-1))) :
    6*p+24 ≤ p^j := by
  by_contra! h
  have hb := Nat.pow_le_pow_right hp.pos hj
  have hps : p < 9 := by nlinarith
  have hpo := hp.eq_two_or_odd
  have hpc : p = 3 ∨ p = 5 ∨ p = 7 := by omega
  rcases hpc with rfl | rfl | rfl
  · have hj' : j < 4 := by
      by_contra! hg
      have := Nat.pow_le_pow_right hp.pos hg
      omega
    interval_cases j
    · have : k = 26 := by omega
      subst k
      rw [Nat.totient_prime (show Nat.Prime (26^2+1) by norm_num)] at he
      omega
    · have : k = 80 := by omega
      subst k
      rw [show (80:ℕ)^2+1=37*173 by decide, Nat.totient_mul (by decide),
        Nat.totient_prime (by norm_num),Nat.totient_prime (by norm_num)] at he
      omega
  · have hj' : j < 3 := by
      by_contra! hg
      have := Nat.pow_le_pow_right hp.pos hg
      omega
    have : j = 2 := by omega
    subst j
    have : k = 124 := by omega
    subst k
    rw [Nat.totient_prime (show Nat.Prime (124^2+1) by norm_num)] at he
    omega
  · have hj' : j < 3 := by
      by_contra! hg
      have := Nat.pow_le_pow_right hp.pos hg
      omega
    have : j = 2 := by omega
    subst j
    have : k = 342 := by omega
    subst k
    rw [show (342:ℕ)^2+1=5*(149*157) by decide, Nat.totient_mul (by decide),
      Nat.totient_mul (by decide), Nat.totient_prime (by norm_num),
      Nat.totient_prime (by norm_num),Nat.totient_prime (by norm_num)] at he
    omega

theorem profile {k p j : ℕ} (hp : p.Prime) (hj : 0 < j) (hk : k+1 = p^(j+1))
    (h : (k^2+1).totient = k*(k+1).totient) :
    1 < k ∧ 3 ≤ p ∧ (p-1)*(k^2+1) < p*(k^2+1).totient := by
  have hp2 := hp.two_le
  have hpow := Nat.pow_le_pow_right hp.pos (show 1 ≤ j by omega)
  rw [pow_one] at hpow
  have he : (k^2+1).totient = k*(p^j*(p-1)) := by
    rw [h,hk, Nat.totient_prime_pow_succ hp]
  rw [pow_succ',mul_comm p] at hk
  have hk1 : 1 < k := by nlinarith
  have hr : (p-1)*(k^2+1) < p*(k^2+1).totient := by
    rw [he]
    calc
      _ < (p-1)*(k*(k+1)) := Nat.mul_lt_mul_of_pos_left (by nlinarith) (by omega)
      _ = _ := by rw [hk]; ring
  refine ⟨hk1,?_,hr⟩
  by_contra! hh
  have : p = 2 := by omega
  subst p
  have hd : 2 ∣ k^2+1 := by
    have hk' : k % 2 = 1 := by omega
    rw [sq, Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mul_mod,hk']
  exact (lt_irrefl _) (large_block (by omega) (by nlinarith) hr hd (by omega))

/-- The p part of the Euler product cannot be contributed by a single
prime when the successor is a higher power of p. -/
theorem no_concentration {p k j : ℕ} (hp : p.Prime) (hj : 2 ≤ j)
    (hk : k+1 = p^(j+1)) (heq : (k^2+1).totient = k*(k+1).totient)
    {c : ℕ} (hc : c.Prime) (hd : c ∣ k^2+1) : ¬ p^j ∣ c-1 := by
  intro hdv
  obtain ⟨hk1,hp3,hr⟩ := profile hp (by omega) hk heq
  have he : (k^2+1).totient = k*(p^j*(p-1)) := by
    rw [heq,hk,Nat.totient_prime_pow_succ hp]
  rw [pow_succ'] at hk
  have hl := growth hp hp3 hj hk he
  have hc2 := large_block (by omega) (by nlinarith) hr hd hc.one_lt
  obtain ⟨z,_,hz,hec⟩ := odd_factor hp (by omega) hc (by omega) hd
    (dvd_trans (dvd_pow_self p (by omega : j ≠ 0)) hdv)
  have hc4 : 4 ∣ c-1 := by rw [hec,Nat.add_sub_cancel]; exact dvd_mul_of_dvd_right hz _
  obtain ⟨x,hx⟩ := hdv
  have hcp : Nat.Coprime 4 (p^j) :=
    ((Nat.coprime_two_left.mpr (hp.odd_of_ne_two (by omega))).pow_left 2).pow_right j
  rw [hx] at hc4
  have h4 := hcp.dvd_of_dvd_mul_left hc4
  have hx0 : 0 < x := by by_contra! ht; simp [show x=0 by omega] at hx; omega
  exact concentrated hp3 (Nat.pow_le_pow_right hp.pos hj) hl hk he hc (by omega : 4 ≤ x)
    (by omega) hd

theorem outside {k p : ℕ} (hp : p.Prime) (h : p ∣ k+1)
    (hs : Squarefree (k^2+1)) :
    ∃ c ∈ (k^2+1).primeFactors, ¬ p ∣ c-1 := by
  by_contra! hc
  have hh : 1 ≡ k^2+1 [MOD p] := by
    have h₁ := Nat.ModEq.prod (s := (k^2+1).primeFactors) (f := fun _ => 1) (g := fun x => x)
      (fun x hx => Nat.modEq_of_dvd' (Nat.prime_of_mem_primeFactors hx).one_lt.le (hc x hx))
    simpa only [Finset.prod_const_one,Nat.prod_primeFactors_of_squarefree hs] using h₁
  have h₂ : p ∣ k^2 := by
    have := (Nat.modEq_iff_dvd' (by omega : 1 ≤ k^2+1)).mp hh
    simpa using this
  exact hp.not_dvd_one ((Nat.dvd_add_iff_right (hp.dvd_of_dvd_pow h₂)).mpr h)

theorem split {p k j : ℕ} (hp : p.Prime) (hj : 0 < j) (hk : k+1 = p^(j+1))
    (heq : (k^2+1).totient = k*(k+1).totient) (hne : k ≠ 8) :
    2 ≤ j ∧ Squarefree (k^2+1) ∧
    (∃ a b : ℕ, a ≠ b ∧ a ∈ (k^2+1).primeFactors ∧ b ∈ (k^2+1).primeFactors ∧
        p ∣ a-1 ∧ p ∣ b-1) ∧
    ∃ c ∈ (k^2+1).primeFactors, ¬ p ∣ c-1 := by
  have hj2 : 2 ≤ j := by
    by_contra! h
    apply hne
    exact SuccessorSquare.classification hp (by rwa [show j=1 by omega] at hk) heq
  have hn1 : 0 < k^2+1 := by omega
  obtain ⟨hk1,hp3,hr⟩ := profile hp hj hk heq
  have he : (k^2+1).totient = k*(p^j*(p-1)) := by
    rw [heq,hk,Nat.totient_prime_pow_succ hp]
  have hs : Squarefree (k^2+1) := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro r hrp hd
    have hcp := apart hp3 (by rwa [pow_succ'] at hk) hk1 hr he hd
    exact hrp.ne_one ((Nat.coprime_self r).mp hcp)
  refine ⟨hj2,hs,?_,outside hp (hk.symm ▸ dvd_pow_self p (by omega : j+1 ≠ 0)) hs⟩
  have hpn : ¬ p ∣ k^2+1 := fun h =>
    (lt_irrefl _) (large_block hp.one_lt (by nlinarith) hr h hp.one_lt)
  have hpd : p^j ∣ (k^2+1).totient := by rw [he];exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  obtain ⟨a,ha,had,hpa,_⟩ := source_prime hp hp3 hpn
    (dvd_trans (dvd_pow_self p hj.ne') hpd)
  have ha' := no_concentration hp hj2 hk heq ha had
  obtain ⟨m,hm⟩ := had
  have hcp := apart hp3 (by rwa [pow_succ'] at hk) hk1 hr he (show a*m ∣ k^2+1 by rw [hm])
  rw [hm,totient_mul hcp,totient_prime ha] at hpd
  have hpφ : p ∣ m.totient := by
    by_contra h
    exact ha' (((hp.coprime_iff_not_dvd.mpr h).pow_left j).dvd_of_dvd_mul_right hpd)
  have hdm : m ∣ k^2+1 := hm.symm ▸ dvd_mul_left m a
  obtain ⟨b,hb,hbd,hpb,_⟩ := source_prime hp hp3 (fun h => hpn (dvd_trans h hdm)) hpφ
  refine ⟨a,b,?_,Nat.mem_primeFactors.mpr ⟨ha,hm.symm ▸ dvd_mul_right a m,hn1.ne'⟩,
    Nat.mem_primeFactors.mpr ⟨hb,dvd_trans hbd hdm,hn1.ne'⟩,hpa,hpb⟩
  rintro rfl
  exact ha.coprime_iff_not_dvd.mp hcp hbd

end SuccessorSplit

/-! The three-factor obstruction for prime-power successors in OEIS A067720. -/

namespace SuccessorSplit

open Nat Finset SuccessorSquare

/-- Three blocks spread too thinly cannot have enough deficit. -/
theorem dispersed {p k a b c : ℤ} (hp : 3 ≤ p) (hk : 6*p ≤ k)
    (ha : 4*p ≤ a) (hb : 4*p ≤ b) (hc : 3*p ≤ c)
    (hn : a*b*c = k^2+1)
    (he : p*((a-1)*(b-1)*(c-1)) = (p-1)*(k^2+k)) : False := by
  have hpa : 3*(4*p)*(b*c) ≤ 3*(a*b*c) := by
    have := mul_le_mul_of_nonneg_right ha (show 0 ≤ b*c from mul_nonneg (by omega) (by omega))
    linarith
  have hpb : 3*(4*p)*(a*c) ≤ 3*(a*b*c) := by
    have := mul_le_mul_of_nonneg_right hb (show 0 ≤ a*c from mul_nonneg (by omega) (by omega))
    linarith
  have hpc : 4*(3*p)*(a*b) ≤ 4*(a*b*c) := by
    have := mul_le_mul_of_nonneg_right hc (show 0 ≤ a*b from mul_nonneg (by omega) (by omega))
    linarith
  have h₁ := mul_nonneg (show 0 ≤ p by omega) (show 0 ≤ a+b+c-1 by omega)
  have h₂ := mul_le_mul_of_nonneg_right hk (show 0 ≤ k by omega)
  have h₃ : p*(a*b*c)=p*(k^2+1) := by rw [hn]
  linarith

/-- The small exterior block would make an integral rectangle too large. -/
theorem rectangle {p k a b U : ℤ} (hp : 3 ≤ p) (hk : p^4 ≤ k+1)
    (ha : 1 < a) (hb : 1 < b) (hu : U = p*(p+1)) (heven : 2 ∣ U)
    (hn : a*b*(p+2) = k^2+1)
    (he : p*((a-1)*(b-1)*(p+1)) = (p-1)*(k^2+k)) : False := by
  have hu0 : 0 < U := by nlinarith
  have hk1 : 1 < k := by nlinarith [show (3:ℤ)^4 ≤ p^4 from pow_le_pow_left₀ (by decide) hp _]
  have eq : U*(a+b-1) = 2*a*b-(p-1)*(k-1) := by
    rw [hu]
    linear_combination (p-1)*hn - he
  have hd : U*(a+b-1) < 2*a*b := by
    nlinarith [mul_pos (show 0 < p-1 by omega) (show 0 < k-1 by omega)]
  have ha₁ : U < 2*a := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ b by omega)
    nlinarith
  have hb₁ : U < 2*b := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ a by omega)
    nlinarith
  have hprod := mul_nonneg (show 0 ≤ 2*a-U-2 by omega) (show 0 ≤ 2*b-U-2 by omega)
  have heq : (U+2)*(U^2+2*(p-1)*(k-1)) =
      8*a*b+U*((2*a-U-2)*(2*b-U-2)) := by
    linear_combination 2*(U+2)*eq
  have h₂ : U^2 ≤ 2*k := by
    rw [hu]
    nlinarith [show 0 ≤ (p-3)^4 by positivity,show 0 ≤ (p-3)^3 from pow_nonneg (by omega) _,
      sq_nonneg (p-3)]
  have h₃ : (p+2)*(U+2) ≤ k := by
    rw [hu]
    nlinarith [show 0 ≤ (p-3)^4 by positivity,show 0 ≤ (p-3)^3 from pow_nonneg (by omega) _,
      sq_nonneg (p-3)]
  have h₄ : (p+2)*(U+2)*(p-1) ≤ 2*k := by
    have hh : (p+2)*(U+2)*(p-1) = U^2-4 := by rw [hu];ring
    omega
  have h₅ := mul_le_mul h₃ h₂ (sq_nonneg U) (by omega)
  have h₆ := mul_le_mul_of_nonneg_right h₄ (show 0 ≤ k-1 by omega)
  have h₇ := mul_nonneg hu0.le hprod
  have h₈ := mul_nonneg (show 0 ≤ p+2 by omega) h₇
  have h₉ := congrArg (fun z : ℤ => (p+2)*z) heq
  nlinarith only [h₅,h₆,h₈,h₉,hn,hk1,sq_nonneg k]

theorem outside_block {a b c k p : ℕ} (hcp : p < c) (hp : 3 ≤ p)
    (hpo : Odd p) (hco : Odd c) (hk : p ∣ k+1) (ha : p ∣ a-1) (hb : p ∣ b-1)
    (ha1 : 1 < a) (hb1 : 1 < b) (hn : k^2+1 = a*b*c) :
    c = p+2 ∨ 3*p ≤ c := by
  have h₁ : 1 ≡ a [MOD p] := Nat.modEq_of_dvd' ha1.le ha
  have h₂ : 1 ≡ b [MOD p] := Nat.modEq_of_dvd' hb1.le hb
  have hc : c ≡ k^2+1 [MOD p] := by simpa [hn] using (h₁.mul h₂).mul_right c
  have hk1 : k^2+1 ≡ 2 [MOD p] := by
    rw [Nat.modEq_iff_dvd]
    obtain ⟨m,hm⟩ := hk
    zify at hm
    push_cast
    exact ⟨(1-k)*m, by linear_combination (1-(k:ℤ))*hm⟩
  have hc2 := (Nat.modEq_iff_dvd' (by omega : 2 ≤ c)).mp (hc.trans hk1).symm
  obtain ⟨t,ht⟩ := hc2
  have ht0 : 0 < t := by by_contra! he; simp [show t=0 by omega] at ht; omega
  by_cases h : t ≤ 2
  · rw [Nat.odd_iff] at hpo hco
    interval_cases t <;> omega
  · right
    have := Nat.mul_le_mul_left p (show 3 ≤ t by omega)
    rw [mul_comm p 3] at this
    omega

theorem plus_two {p j k : ℕ} (hp : 3 ≤ p) (hj : 2 ≤ j)
    (hk : k+1 = p*p^j) (hg : 6*p+24 ≤ p^j)
    (hd : p+1 ∣ k*(p^j*(p-1))) : p^4 ≤ k+1 := by
  by_cases h : 3 ≤ j
  · rw [hk, show (4:ℕ)=3+1 by rfl, Nat.pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h)
  have he : j=2 := by omega
  subst j
  have hp4 : 4 ≤ p := by
    by_contra! ht
    rw [show p = 3 by omega] at hg
    omega
  have hd' : (p:ℤ)+1 ∣ 4 := by
    obtain ⟨d,he⟩ := hd
    zify [show 1 ≤ p by omega] at hk he
    refine ⟨(d:ℤ)-(p^5-2*p^4+2*p^3-3*p^2+4*p-4),?_⟩
    linear_combination he - ((p:ℤ)^2*(p-1))*hk
  have := Int.le_of_dvd (by decide : (0:ℤ)<4) hd'
  omega

/-- Two primes congruent to one modulo p require at least two
additional prime factors, all under the original equality. -/
theorem four_primes {k p j : ℕ} (hp : p.Prime) (hj : 0 < j)
    (hk : k+1 = p^(j+1)) (heq : (k^2+1).totient = k*(k+1).totient)
    (hne : k ≠ 8) : 4 ≤ (k^2+1).primeFactors.card := by
  by_contra! h
  obtain ⟨hj2,hs,⟨a,b,hab,ha,hb,hpa,hpb⟩,⟨c,hc,hpc⟩⟩ := split hp hj hk heq hne
  have hac : a ≠ c := fun e => hpc (e ▸ hpa)
  have hbc : b ≠ c := fun e => hpc (e ▸ hpb)
  have ht : (k^2+1).primeFactors = {a,b,c} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      simp only [Finset.mem_insert,Finset.mem_singleton] at hr
      rcases hr with rfl|rfl|rfl <;> assumption
    · simp [hab,hac,hbc];omega
  have hn : k^2+1 = a*b*c := by
    rw [← Nat.prod_primeFactors_of_squarefree hs,ht]
    simp [hab,hac,hbc,mul_assoc]
  have hφ : (k^2+1).totient = (a-1)*(b-1)*(c-1) := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < k^2+1 by omega)
    calc
      _ = (k^2+1) * ∏ r ∈ (k^2+1).primeFactors, (r-1) := by
        have hm := Nat.totient_mul_prod_primeFactors (k^2+1)
        rw [Nat.prod_primeFactors_of_squarefree hs] at hm
        exact hm
      _ = _ := by rw [ht];simp [hab,hac,hbc];ring
  have he : (k^2+1).totient = k*(p^j*(p-1)) := by
    rw [heq,hk, Nat.totient_prime_pow_succ hp]
  have hpm : p*((a-1)*(b-1)*(c-1)) = (p-1)*(k^2+k) := by
    rw [← hφ,he,show k^2+k=k*(k+1) by ring,hk,Nat.pow_succ']
    ring
  obtain ⟨hk1,hp3,hr⟩ := profile hp hj hk heq
  rw [Nat.pow_succ'] at hk
  have hg := growth hp hp3 hj2 hk he
  have hlarge : ∀ r ∈ (k^2+1).primeFactors, p < r :=
    fun r h => large_block hp.one_lt (by nlinarith) hr (Nat.dvd_of_mem_primeFactors h)
      (Nat.prime_of_mem_primeFactors h).one_lt
  have hpa' := hlarge a ha
  have hpb' := hlarge b hb
  have hpc' := hlarge c hc
  have hoc := (Nat.prime_of_mem_primeFactors hc).odd_of_ne_two (by omega)
  rcases outside_block hpc' hp3 (hp.odd_of_ne_two (by omega)) hoc ⟨_,hk⟩ hpa hpb
      (by omega) (by omega) hn with hsmall|hbig
  · have hd : p+1 ∣ k*(p^j*(p-1)) := by
      rw [← he,hφ, hsmall, show p+2-1=p+1 by omega]
      exact dvd_mul_left _ _
    have hp4 := plus_two hp3 hj2 hk hg hd
    have hu : 2 ∣ p*(p+1) := dvd_mul_of_dvd_right (by have := hp.eq_two_or_odd; omega) _
    rw [hsmall,show p+2-1=p+1 by omega] at hpm
    rw [hsmall] at hn
    zify [show 1 ≤ p by omega,show 1 ≤ a by omega,show 1 ≤ b by omega] at hpm hn hp4 hu hp3 hpa' hpb'
    exact rectangle hp3 hp4 (by omega) (by omega) rfl hu hn.symm hpm
  obtain ⟨x,hx1,hx,hax⟩ := odd_factor hp hp3 (Nat.prime_of_mem_primeFactors ha)
    (by omega) (Nat.dvd_of_mem_primeFactors ha) hpa
  obtain ⟨y,hy1,hy,hby⟩ := odd_factor hp hp3 (Nat.prime_of_mem_primeFactors hb)
    (by omega) (Nat.dvd_of_mem_primeFactors hb) hpb
  have hax4 : 4*p ≤ a := by
    have : 4 ≤ x := by omega
    nlinarith
  have hby4 : 4*p ≤ b := by
    have : 4 ≤ y := by omega
    nlinarith
  have hk6 : 6*p ≤ k := by nlinarith
  zify [show 1 ≤ p by omega,show 1 ≤ a by omega,show 1 ≤ b by omega,show 1 ≤ c by omega]
    at hax4 hby4 hbig hn hpm hp3 hk6
  exact dispersed hp3 hk6 hax4 hby4 hbig hn.symm hpm

end SuccessorSplit

/-!
An Euler product bound with an excess fixed by a quadratic norm.

The comparison principle is motivated by Pace P. Nielsen, Odd perfect
numbers, Diophantine equations, and upper bounds, Lemmas 1.2 and 1.4.
We use a logarithmic inequality to propagate an accumulated comparison
and handle the final two factors using the quadratic constraint.
-/

namespace EulerCrossing

open Real Finset

theorem tangent {x y : ℝ} (hx : 1 < x) (hy : 1 < y) :
    log x-log y ≤ (x-1)*(log (x-1)+log y-log x-log (y-1)) := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hx1 : 0 < x-1 := by linarith
  have hy1 : 0 < y-1 := by linarith
  have h := Real.log_le_sub_one_of_pos (show 0 < x/y by positivity)
  have hv := Real.log_le_sub_one_of_pos (show 0 < x*(y-1)/((x-1)*y) by positivity)
  rw [log_div hx0.ne' hy0.ne'] at h
  rw [log_div (by positivity) (by positivity),log_mul hx0.ne' hy1.ne',
    log_mul hx1.ne' hy0.ne'] at hv
  have he : (x-1)*(x*(y-1)/((x-1)*y)-1) = 1-x/y := by field_simp;ring
  linarith only [h,he,mul_le_mul_of_nonneg_left hv hx1.le]

def Ahead (a b A B z : ℕ) : Prop :=
  log a - log A ≤ ((z:ℝ)-1)*(log b+log A-log a-log B)

theorem start {a b z : ℕ} (ha : a < b) (hz : 1 < z) : Ahead a b a (a+1) z := by
  have h := Real.log_le_log (by positivity : (0:ℝ) < (↑(a+1 : ℕ) : ℝ))
    (Nat.cast_le.mpr (show a+1 ≤ b by omega))
  unfold Ahead
  rw [sub_self]
  exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hz.le)) (by linarith)

theorem margin {a b A B z : ℕ} (ha : 0 < A) (hA : A ≤ a) (hz : 1 < z)
    (h : Ahead a b A B z) : 0 ≤ log b+log A-log a-log B := by
  have h0 := Real.log_le_log (show 0 < (A:ℝ) by positivity) (Nat.cast_le.mpr hA)
  have hz' : 1 < (z:ℝ) := by exact_mod_cast hz
  exact nonneg_of_mul_nonneg_right (le_trans (sub_nonneg.mpr h0) h) (by linarith : 0 < (z:ℝ)-1)

theorem advance {a b A B x y z : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hA : 0 < A) (hB : 0 < B) (hx : 1 < x) (hy : 1 < y) (hz : x ≤ z)
    (h : Ahead a b A B x) (hs : A*y ≤ a*x) :
    Ahead (a*x) (b*(x-1)) (A*y) (B*(y-1)) z := by
  have hi : Ahead (a*x) (b*(x-1)) (A*y) (B*(y-1)) x := by
    have h₁ : 1 < (x:ℝ) := by exact_mod_cast hx
    have h₂ : 1 < (y:ℝ) := by exact_mod_cast hy
    have ht := tangent h₁ h₂
    unfold Ahead at h ⊢
    simp only [Nat.cast_mul,Nat.cast_sub hx.le,Nat.cast_sub hy.le,Nat.cast_one]
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (sub_pos.mpr h₁).ne',log_mul (by positivity) (sub_pos.mpr h₂).ne']
    linarith only [h,ht]
  have hm := margin (by positivity) hs hx hi
  exact le_trans hi (mul_le_mul_of_nonneg_right
    (sub_le_sub (by exact_mod_cast hz : (x:ℝ) ≤ z) le_rfl) hm)

theorem conclude {a b A B z : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hA : 0 < A) (hB : 0 < B) (hz : 1 < z) (h : Ahead a b A B z) (hs : A ≤ a) :
    a*B ≤ b*A := by
  have hm := margin hA hs hz h
  have hi : log ((a:ℝ)*B) ≤ log ((b:ℝ)*A) := by
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
    linarith
  exact_mod_cast (Real.log_le_log_iff (by positivity) (by positivity)).mp hi

/-- Two final factors may be compared in either order. -/
theorem crossing {a b A B x y u v : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hA : 0 < A) (hB : 0 < B) (hx : 1 < x) (hy : 1 < y)
    (hu : 1 < u) (hv : 1 < v) (h : Ahead a b A B (min x y))
    (h₁ : A*u ≤ a*min x y) (h₂ : A*u*v ≤ a*x*y)
    (ht : A*u*v ≤ B*(u-1)*(v-1)) : a*x*y ≤ b*(x-1)*(y-1) := by
  have hm : 1 < min x y := lt_min hx hy
  have hM : 1 < max x y := lt_of_lt_of_le hx (le_max_left _ _)
  have hxy : a*min x y*max x y = a*x*y := by rw [mul_assoc,min_mul_max,mul_assoc]
  have hxy' : b*(min x y-1)*(max x y-1) = b*(x-1)*(y-1) := by
    rcases le_total x y with hxy|hxy
    · rw [min_eq_left hxy,max_eq_right hxy]
    rw [min_eq_right hxy,max_eq_left hxy];ring
  rw [← hxy] at h₂
  have h₃ := advance ha hb hA hB hm hu (min_le_max) h h₁
  have h₄ := advance (by positivity) (Nat.mul_pos hb (by omega)) (by positivity)
    (Nat.mul_pos hB (by omega)) hM hv le_rfl h₃ h₂
  have he := conclude (by positivity) (Nat.mul_pos (Nat.mul_pos hb (by omega)) (by omega)) (by positivity)
    (Nat.mul_pos (Nat.mul_pos hB (by omega)) (by omega))
    hM h₄ h₂
  rw [hxy,hxy'] at he
  exact Nat.le_of_mul_le_mul_right (le_trans (Nat.mul_le_mul_left _ ht) he) (by positivity)

theorem last_mass {a b q k d : ℕ} (hd : 6 ≤ d)
    (hq : 1 < q) (hgap : a+2 ≤ b) (hN : a*q = d*(k^2+1))
    (hF : b*(q-1) = d*k*(k+1)) : 3*k ≤ 2*a := by
  have h : 2*q ≤ a+d*k := by
    have h1 := Nat.mul_le_mul_right (q-1) hgap
    linarith only [h1,hN,hF,hd,congrArg ((a+2) * ·) (Nat.sub_add_cancel hq.le)]
  by_contra! hlt
  have hk4 : 4*a < d*k := by nlinarith
  have h1 : 8*q ≤ 5*d*k := by nlinarith
  have h2 := Nat.mul_le_mul h1 hlt.le
  linarith only [hN,h2,Nat.zero_le (d*k^2),hd]

theorem last {a b q k d A : ℕ} (ha : 0 < a) (hA : 0 < A)
    (hk : 1 < k) (hd : 6 ≤ d) (hq : 1 < q) (hgap : a+2 ≤ b)
    (hN : a*q = d*(k^2+1)) (hF : b*(q-1) = d*k*(k+1))
    (hi : Ahead a b A (A+1) (min q (k+2))) : k < A := by
  by_contra! ht
  let u := (3*(A+1))/2
  have hu : 1 < u := by unfold u;omega
  have hu₁ : 2*u ≤ 3*(A+1) := by unfold u;omega
  have hu₂ : 3*(A+1) ≤ 2*u+1 := by unfold u;omega
  have ht₁ : A*u*(3*(A+1)) ≤ (A+1)*(u-1)*(3*(A+1)-1) := by
    zify [show 1 ≤ u by omega,show 1 ≤ 3*(A+1) by omega] at hu₂ ⊢
    nlinarith [mul_le_mul_of_nonneg_left hu₂ (show (0:ℤ) ≤ (A:ℤ)+1 by omega)]
  have hu₃ : 2*(A*u) ≤ 3*k*(k+1) := by
    nlinarith only [Nat.mul_le_mul ht (show 2*u ≤ 3*(k+1) by omega)]
  have hq₁ : 6*(k^2+1) ≤ a*q := by rw [hN];exact Nat.mul_le_mul_right _ hd
  have hmin : A*u ≤ a * min q (k+2) := by
    rw [mul_min_of_nonneg _ _ (by omega : 0 ≤ a)]
    apply le_min
    · nlinarith
    have h₁ := last_mass hd hq hgap hN hF
    nlinarith [Nat.mul_le_mul_right (k+1) h₁]
  have ht₂ : A*u*(3*(A+1)) ≤ a*q*(k+2) := by
    have h₁ := Nat.mul_le_mul_right (3*(A+1)) hu₃
    have h₂ := Nat.mul_le_mul_left (3*k*(k+1)) (show 3*(A+1) ≤ 3*(k+1) by omega)
    linarith only [h₁,h₂,Nat.mul_le_mul_right (k+2) hq₁,Nat.zero_le (k^3),
      Nat.zero_le (k^2),Nat.zero_le k]
  have he := crossing ha (by omega) hA (by omega) hq (by omega) hu
    (by omega : 1 < 3*(A+1)) hi hmin ht₂ ht₁
  rw [show k+2-1 = k+1 by omega,hN,hF] at he
  nlinarith only [he,hd]

theorem strict_gap {a b d k : ℕ} (hd : 6 ≤ d) (hk : 1 < k) (s : Finset ℕ)
    (hN : a*(∏ x ∈ s, x) = d*(k^2+1))
    (hF : b*(∏ x ∈ s, (x-1)) = d*k*(k+1)) : a < b := by
  by_contra! h
  have ht := Nat.mul_le_mul h (prod_le_prod (s := s) (fun x _ => Nat.sub_le x 1))
  linarith only [hN,hF,ht,Nat.mul_lt_mul_of_pos_left hk (by omega : 0 < d)]

theorem compare_next {a b A x z : ℕ} (ha : 0 < a) (hb : 0 < b) (hA : 0 < A)
    (hx : 1 < x) (hz : x ≤ z) (h : Ahead a b A (A+1) x)
    (hgap : a*x < b*(x-1)) :
    let C := min (a*x) (A*(A+2))
    Ahead (a*x) (b*(x-1)) C (C+1) z := by
  dsimp only
  rcases le_total (a*x) (A*(A+2)) with hc|hc
  · rw [min_eq_left hc]
    exact start hgap (by omega)
  rw [min_eq_right hc,show A*(A+2)+1=(A+1)*(A+2-1) by
    rw [show A+2-1=A+1 by omega];ring]
  exact advance ha hb hA (by omega) hx (by omega) hz h hc

theorem descent {k d : ℕ} (hk : 1 < k) (hd : 6 ≤ d)
    (s : Finset ℕ) (hs : ∀ x ∈ s, 1 < x ∧ Odd x)
    (hn : s.Nonempty) {a b A : ℕ} (ha : d ≤ a) (hA : 0 < A)
    (hea : Even a) (heb : s.card = 1 → Even b)
    (hN : a*(∏ x ∈ s, x) = d*(k^2+1))
    (hF : b*(∏ x ∈ s, (x-1)) = d*k*(k+1))
    (hi : ∀ z, z ∈ s ∨ z = k+2 → Ahead a b A (A+1) z) :
    k+1 < (A+1)^(2^(s.card-1)) := by
  induction s using Finset.strongInductionOn generalizing a b A with
  | _ s ih =>
    have hgap := strict_gap hd hk s hN hF
    have ha' : 0 < a := by omega
    by_cases hc : s.card = 1
    · have hb := heb hc
      have hg : a+2 ≤ b := by rw [Nat.even_iff] at hea hb; omega
      rw [hc,Nat.sub_self,pow_zero,pow_one]
      obtain ⟨q,rfl⟩ := card_eq_one.mp hc
      simp only [prod_singleton] at hN hF
      have hh := hi (min q (k+2)) (by rw [mem_singleton];omega)
      exact Nat.succ_lt_succ (last ha' hA hk hd (hs q (mem_singleton_self q)).1 hg hN hF hh)
    let q := s.min' hn
    have hm : q ∈ s := min'_mem s hn
    obtain ⟨hq,ho⟩ := hs q hm
    have hle : ∀ z ∈ s, q ≤ z := fun z hz => min'_le s z hz
    have hc' := card_erase_of_mem hm
    have hn' : (s.erase q).Nonempty := card_pos.mp (by have := card_pos.mpr hn; omega)
    have hNe : (a*q)*(∏ x ∈ s.erase q, x) = d*(k^2+1) := by
      rw [mul_assoc,mul_prod_erase _ (fun x => x) hm,hN]
    have hFe : (b*(q-1))*(∏ x ∈ s.erase q, (x-1)) = d*k*(k+1) := by
      rw [mul_assoc,mul_prod_erase _ (fun x => x-1) hm,hF]
    have hqk : q ≤ k+2 := by
      obtain ⟨z,hz⟩ := hn'
      have hp : q ≤ ∏ x ∈ s.erase q, x := (hle z (mem_of_mem_erase hz)).trans <|
        single_le_prod (f := fun i => i) (fun i hi => (hs i (mem_of_mem_erase hi)).1.le) hz
      have hh : d*q*q ≤ d*(k^2+1) := by rw [← hNe]; exact Nat.mul_le_mul (Nat.mul_le_mul_right q ha) hp
      rw [mul_assoc d] at hh
      nlinarith [Nat.le_of_mul_le_mul_left hh (by omega : 0 < d)]
    let C := min (a*q) (A*(A+2))
    have hC : 0 < C := by unfold C;positivity
    have hI (z : ℕ) (hz : z ∈ s.erase q ∨ z = k+2) : Ahead (a*q) (b*(q-1)) C (C+1) z := by
      have hh : q ≤ z := by
        rcases hz with hz|rfl
        · exact hle z (mem_of_mem_erase hz)
        exact hqk
      exact compare_next ha' (by omega) hA hq hh (hi q (Or.inl hm))
        (strict_gap hd hk _ hNe hFe)
    have he : Even (q-1) := by rw [Nat.odd_iff] at ho;rw [Nat.even_iff];omega
    have hle' : d ≤ a*q := ha.trans (Nat.le_mul_of_pos_right a (by omega))
    have hres := ih _ (erase_ssubset hm) (fun i h => hs i (mem_of_mem_erase h)) hn'
      hle' hC (hea.mul_right q) (fun _ => he.mul_left b) hNe hFe hI
    have hp := card_pos.mpr hn'
    have ht : C+1 ≤ (A+1)^2 := by
      rw [show (A+1)^2 = A*(A+2)+1 by ring]
      exact Nat.add_le_add_right (min_le_right _ _) 1
    apply lt_of_lt_of_le hres
    have hr : 2^(s.card-1) = 2*2^((s.erase q).card-1) := by
      rw [← hc',← pow_succ',Nat.sub_add_cancel hp]
    rw [hr,pow_mul]
    exact Nat.pow_le_pow_left ht _

/-- Uniform Euler product bound with an arbitrary initial multiplier.
The quadratic norm allows the exponent to depend on the number of odd
factors minus one. Neither primality nor pairwise coprimality is required. -/
theorem size {d g k : ℕ} (s : Finset ℕ) (hs : ∀ x ∈ s, 1 < x ∧ Odd x)
    (hr : 2 ≤ s.card) (hk : 1 < k) (hd : 6 ≤ d) (he : Even d)
    (hN : (∏ x ∈ s, x) = k^2+1)
    (hF : g*(∏ x ∈ s, (x-1)) = d*k*(k+1)) :
    k+1 < (d+1)^(2^(s.card-1)) := by
  have heq : d*(∏ x ∈ s, x) = d*(k^2+1) := by rw [hN]
  have hg := strict_gap hd hk s heq hF
  apply descent hk hd s hs (card_pos.mp (by omega)) le_rfl (by omega) he
    (by omega) heq hF
  rintro z (hz|rfl)
  · exact start hg (hs z hz).1
  exact start hg (by omega)

end EulerCrossing

namespace PowerGrowth

open Nat Finset

/-- A uniform upper bound, with equality for even exponents. -/
theorem two_order {p a : ℕ} (hp : 1 < p) (ho : ¬ 2 ∣ p) (ha : a ≠ 0) :
    multiplicity 2 (p^a-1)+1 ≤
      multiplicity 2 (p+1)+multiplicity 2 (p-1)+multiplicity 2 a := by
  have hp1 : 1 < p^a := Nat.one_lt_pow ha hp
  have h2a : 2*a ≠ 0 := by omega
  have he := Nat.multiplicity_pow_two_sub_one hp ho h2a (even_two_mul a)
  have h1 : 1 ≤ multiplicity 2 (p^a+1) := by
    rw [← multiplicity_dvd_iff_le (by omega : p^a+1 ≠ 0),pow_one]
    have h := (Nat.not_even_iff_odd.mp (fun h => ho (even_iff_two_dvd.mp h))).pow (n := a)
    rw [Nat.odd_iff] at h
    omega
  have hmul : p^(2*a)-1=(p^a+1)*(p^a-1) := by
    rw [Nat.mul_comm 2 a,pow_mul,← Nat.pow_two_sub_pow_two]
  rw [hmul,Nat.multiplicity_mul (by omega) (by omega),
      Nat.multiplicity_mul (by omega) ha,Nat.Prime.multiplicity_self (p := 2)] at he
  omega

theorem four_part {k : ℕ} (hk : Even k) (s : Finset ℕ)
    (hs : ∀ q ∈ s, q.Prime ∧ q ∣ k^2+1) :
    4^s.card ∣ (∏ q ∈ s, (q-1)) := by
  rw [← Finset.prod_const]
  apply Finset.prod_dvd_prod_of_dvd
  intro q hq
  obtain ⟨hqp,hd⟩ := hs q hq
  have : Fact q.Prime := ⟨hqp⟩
  have hn : q ≠ 2 := by
    rintro rfl
    have h2 := dvd_pow (even_iff_two_dvd.mp hk) (by decide : 2 ≠ 0)
    omega
  have hm : (k : ZMod q)^2+1 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ q).mpr hd
  have hz := ZMod.mod_four_ne_three_of_sq_eq_neg_one
    (show (k : ZMod q)^2 = -1 from eq_neg_of_add_eq_zero_left hm)
  have hodd := hqp.eq_two_or_odd
  omega

end PowerGrowth

namespace PrimeSpectrum

open Nat Finset PowerGrowth

theorem ceiling {k p r a : ℕ} (hp : 3 ≤ p) (hr : 4 ≤ r)
    (hk : k+1 = p^a)
    (h : ∀ c : ℕ, 6 ≤ c*(p-1) → k+1 < (c*(p-1)+1)^(2^(r-1)))
    (hl : 2*r+1 ≤ 2*multiplicity 2 (p-1)+multiplicity 2 (p+1)+multiplicity 2 a)
    (ha : 0 < a) :
    r+3 ≤ 2*multiplicity 2 (p-1)+multiplicity 2 (p+1) ∧ a < 2^(r-1) := by
  have hp1 : 1 < p := by omega
  have hu := h 3 (by omega)
  rw [hk] at hu
  have h₁ : a < 2^r := by
    have ht : 3*(p-1)+1 ≤ p^2 := by nlinarith [Nat.sub_add_cancel hp1.le]
    have hh := lt_of_lt_of_le hu (Nat.pow_le_pow_left ht _)
    rw [← pow_mul,mul_comm 2,← pow_succ,show r-1+1 = r by omega] at hh
    exact (Nat.pow_lt_pow_iff_right hp1).mp hh
  have ha₁ := Nat.le_of_dvd ha (pow_multiplicity_dvd 2 a)
  have hv := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp (lt_of_le_of_lt ha₁ h₁)
  have hp7 : 7 ≤ p := by
    have h₁ (a : ℕ) := (@multiplicity_dvd_iff_le 2 _ (p-1) a (by omega)).symm
    have h₂ (a : ℕ) := (@multiplicity_dvd_iff_le 2 _ (p+1) a (by omega)).symm
    have h4 := h₁ 2
    have h4' := h₂ 2
    have h8 := h₁ 3
    have h8' := h₂ 3
    omega
  have h₂ := h 1 (by omega)
  rw [hk,one_mul,Nat.sub_add_cancel hp1.le,Nat.pow_lt_pow_iff_right hp1] at h₂
  have hv' := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    (lt_of_le_of_lt ha₁ h₂)
  exact ⟨by omega,h₂⟩

theorem bounds {k p j : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hk : k+1 = p^(j+1)) (hk1 : 1 < k)
    (heq : (k^2+1).totient = k * (k+1).totient)
    (hs : Squarefree (k^2+1)) {r : ℕ} (hr : 4 ≤ r)
    (hr' : (k^2+1).primeFactors.card = r) :
    r+3 ≤ 2*multiplicity 2 (p-1)+multiplicity 2 (p+1) ∧ j+1 < 2^(r-1) ∧
    2*r+1 ≤ 2*multiplicity 2 (p-1)+multiplicity 2 (p+1)+multiplicity 2 (j+1) := by
  have hpo := hp.odd_of_ne_two (by omega)
  have ho : ¬ 2 ∣ p := fun h => (Nat.not_even_iff_odd.mpr hpo) (even_iff_two_dvd.mpr h)
  have heven : Even k := by
    have h := hpo.pow (n := j+1)
    rw [← hk,Nat.odd_iff] at h
    exact Nat.even_iff.mpr (by omega)
  have hprod := Nat.prod_primeFactors_of_squarefree hs
  have hphi : (∏ q ∈ (k^2+1).primeFactors, (q-1)) = k*(p^j*(p-1)) := by
    have h := totient_mul_prod_primeFactors (k^2+1)
    rw [hprod,mul_comm,heq,hk,Nat.totient_prime_pow_succ hp] at h
    exact (Nat.eq_of_mul_eq_mul_left (by omega) h).symm
  have hf : p*(∏ q ∈ (k^2+1).primeFactors, (q-1)) = (p-1)*k*(k+1) := by
    rw [hphi,hk,pow_succ]; ring
  have hodd (q : ℕ) (hq : q ∈ (k^2+1).primeFactors) : 1 < q ∧ Odd q := by
    have hx := prime_of_mem_primeFactors hq
    refine ⟨hx.one_lt,hx.odd_of_ne_two ?_⟩
    have hd := dvd_of_mem_primeFactors hq
    rintro rfl
    have hh := dvd_pow (even_iff_two_dvd.mp heven) (by decide : 2 ≠ 0)
    omega
  have hu : ∀ c : ℕ, 6 ≤ c*(p-1) → k+1 < (c*(p-1)+1)^(2^(r-1)) := by
    intro c hc
    rw [← hr']
    refine EulerCrossing.size (g := c*p) _ hodd (by omega) hk1 hc
      (Even.mul_left (hp.even_sub_one (by omega)) c) hprod ?_
    rw [mul_assoc c,hf];ring
  have hl := four_part heven (k^2+1).primeFactors (fun q hq =>
    ⟨prime_of_mem_primeFactors hq,dvd_of_mem_primeFactors hq⟩)
  rw [hphi,hr',mul_left_comm] at hl
  have hc : Coprime (4^r) (p^j) :=
    (((Nat.coprime_two_left.mpr hpo).pow_left 2).pow_left r).pow_right j
  have hv := hc.dvd_of_dvd_mul_left hl
  rw [show (4:ℕ)=2^2 by decide,← pow_mul,multiplicity_dvd_iff_le
      (by exact mul_ne_zero (by omega) (by omega) : k*(p-1) ≠ 0),
    Nat.multiplicity_mul (by omega) (by omega)] at hv
  have ht := two_order hp.one_lt ho (show j+1 ≠ 0 by omega)
  rw [← hk,Nat.add_sub_cancel] at ht
  have hlow : 2*r+1 ≤ 2*multiplicity 2 (p-1)+multiplicity 2 (p+1)+multiplicity 2 (j+1) :=
    by omega
  obtain ⟨h₁,h₂⟩ := ceiling hp3 hr hk hu hlow (by omega)
  exact ⟨h₁,h₂,hlow⟩

theorem residue {p : ℕ} (hp : 3 ≤ p)
    (hs : 7 ≤ 2*multiplicity 2 (p-1) + multiplicity 2 (p+1)) :
    p % 8 = 1 ∨ p % 32 = 31 := by
  have h₁ (a : ℕ) := (@multiplicity_dvd_iff_le 2 _ (p-1) a (by omega)).symm
  have h₂ (a : ℕ) := (@multiplicity_dvd_iff_le 2 _ (p+1) a (by omega)).symm
  have h4 := h₁ 2
  have h4' := h₂ 2
  have h8 := h₁ 3
  have h32 := h₂ 5
  omega

end PrimeSpectrum

namespace EvenDonor

/-- A common divisor of the reciprocal variables compels a large
congruence modulus for the otherwise free parameter. -/
theorem common_order {x y t d : ℤ} (hd : 17 ≤ d) (hdx : d ∣ x)
    (hdy : d ∣ y) (hy : Odd y) (hpos : 0 < y) (hxy : 2*y < x) (ht : 4 < t)
    (he : t*(x*y+1) = 2*x^2+y^2-2) (hv : x ∣ d*((t+1)*(y+1))) : False := by
  have hx : 0 < x := by omega
  have hdd : d^2 ∣ t+2 := by
    have h1 := pow_dvd_pow_of_dvd hdx 2
    have h2 := pow_dvd_pow_of_dvd hdy 2
    have h3 : d^2 ∣ x*y := by rw [sq];exact mul_dvd_mul hdx hdy
    rw [show t+2 = 2*x^2+y^2-t*(x*y) by linarith]
    exact dvd_sub (dvd_add (dvd_mul_of_dvd_right h1 _) h2) (dvd_mul_of_dvd_right h3 _)
  have hdt := Int.le_of_dvd (by omega : 0 < t+2) hdd
  have hb : 2*t*y < 4*x+y := by
    apply lt_of_mul_lt_mul_left _ hx.le
    nlinarith [mul_lt_mul_of_pos_right hxy hpos]
  have hsmall : y < 3*d := by
    let M := (t+1)*(y+1)-2*x
    have hM : 0 < M := by
      have : 2*x < t*y+t := by nlinarith [show 0 < t*(x-1) by exact mul_pos (by omega) (by omega)]
      unfold M
      nlinarith
    have hdx' : x ∣ d*M := by
      unfold M
      rw [mul_sub]
      exact dvd_sub hv (dvd_mul_of_dvd_right (dvd_mul_left x _) _)
    have hdm := Int.le_of_dvd (mul_pos (by omega) hM) hdx'
    have hm : 2*M < 3*y+2*t+2 := by unfold M;linarith
    have hu : (2*t-1-6*d)*y < 4*d*(t+1) := by
      linarith only [hb,hdm,mul_lt_mul_of_pos_left hm (by omega : 0 < d)]
    by_contra! h
    have hl : (2*t-1-6*d)*(3*d) < 4*d*(t+1) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (by nlinarith)) hu
    have hf : 3*(2*t-1-6*d) < 4*(t+1) := by
      apply lt_of_mul_lt_mul_left _ (show (0:ℤ) ≤ d by omega)
      linarith
    nlinarith
  have heq : y = d := by
    obtain ⟨a,ha⟩ := hdy
    have ha' : 0 < a ∧ a < 3 := by constructor <;> by_contra! h <;> nlinarith
    rw [Int.odd_iff] at hy
    rcases show a = 1 ∨ a = 2 by omega with rfl | rfl <;> omega
  subst d
  have htx : t < x := by
    nlinarith [mul_nonneg (show 0 ≤ y-3 by omega) (show 0 ≤ 2*t-1 by omega)]
  have hz : t+2-y^2 = 0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      (show x ∣ t+2-y^2 from ⟨2*x-t*y,by linarith⟩)
    have hy1 : 2 ≤ y^2 := by nlinarith
    omega
  have hty : 2*x = t*y := by nlinarith
  have ht' : Odd t := by rw [show t=y^2-2 by omega];exact (hy.pow).sub_even (by decide)
  have hh := ht'.mul hy
  rw [← hty,Int.odd_iff] at hh
  omega

theorem quartic_scaled {p x d : ℤ} (hp : Odd p) (hx : 0 < x) (h4 : 4 ∣ x)
    (hn : p*x+1 ∣ p^4-2*p^2+2) (hd : x ∣ d*((p-1)^2*(p+1)))
    (hs : d = 1 ∨ 17 ≤ d) (hdx : d ∣ x) (hdp : d ∣ p) :
    p ≤ 4*x := by
  by_contra! h
  have hp0 : 0 < p := by omega
  have hq : p*x+1 ∣ 2*x^4-2*x^2+1 := by
    obtain ⟨m,hm⟩ := hn
    refine ⟨x^4*m - (p*x-1)*((p*x)^2+1-2*x^2),?_⟩
    linear_combination x^4*hm
  obtain ⟨u,hu⟩ := hq
  have hu0 : 0 < u := by
    apply pos_of_mul_pos_right _ (show 0 ≤ p*x+1 by positivity)
    rw [← hu]
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ x^2-1 by nlinarith)]
  have hx1 : x ∣ u-1 := by
    exact ⟨2*x^3-2*x-p*u, by linear_combination -hu⟩
  obtain ⟨y,hy⟩ := hx1
  have hy0 : 0 ≤ y := by nlinarith
  have hey : 2*x^4-2*x^2+1 = (p*x+1)*(x*y+1) := by
    linear_combination hu + (p*x+1)*hy
  let t := 2*x^2-2-p*y
  have hty : p+y=x*t := by
    apply mul_left_cancel₀ hx.ne'
    dsimp [t]
    linear_combination -hey
  have ht : 4 < t := by nlinarith
  have hxy : 2*y < x := by
    apply lt_of_mul_lt_mul_left _ hx.le
    have he : p*y = 2*x^2-2-t := by dsimp [t]; ring
    nlinarith [mul_le_mul_of_nonneg_right h.le hy0]
  have hodd : Odd y := by
    have h₂ : 2 ∣ p+y := by rw [hty]; exact dvd_mul_of_dvd_left (dvd_trans (by decide) h4) t
    rw [Int.odd_iff] at hp ⊢
    omega
  have hy1 : 0 < y := by rw [Int.odd_iff] at hodd; omega
  have ht' : t*(x*y+1) = 2*x^2+y^2-2 := by
    have e : t = 2*x^2-2-p*y := rfl
    linear_combination e - y*hty
  have hdiv : x ∣ d*((t+1)*(y+1)) := by
    obtain ⟨a,ha⟩ := hd
    refine ⟨d*((2*x-t*y)*(y+1)+t*(y^2-y*p+p^2+y-p-1))-a, ?_⟩
    linear_combination d*(y+1)*ht' + d*(y^2-y*p+p^2+y-p-1)*hty - ha
  rcases hs with rfl|hs
  · rw [one_mul] at hdiv
    exact SuccessorSquare.no_small_order h4 hodd hy1 hxy ht ht' hdiv
  have hdy : d ∣ y := (dvd_add_right hdp).mp (hty.symm ▸ dvd_mul_of_dvd_left hdx _)
  exact common_order hs hdx hdy hodd hy1 hxy ht ht' hdiv

/-- A divisor congruent to one modulo the square root of the
successor cannot be small if its shift divides the totient target. -/
theorem lower {k p P q x m : ℕ} (hp : p.Prime) (hp17 : 17 ≤ p)
    (hP : P = p^m) (hk : k+1 = P^2) (hq : q = P*x+1) (hx : 0 < x)
    (h4 : 4 ∣ x) (hd : q ∣ k^2+1) (hv : q-1 ∣ P^2*k*(p-1)) :
    k+1 ≤ 4*(q-1) := by
  have hP0 : 0 < P := by rw [hP];exact pow_pos hp.pos _
  rw [hq,Nat.add_sub_cancel] at hv
  rw [hq,Nat.add_sub_cancel]
  have hZ : x ∣ P*((P-1)^2*(P+1)) := by
    apply Nat.dvd_of_mul_dvd_mul_left hP0
    apply dvd_trans hv
    have hh : p-1 ∣ P-1 := by
      rw [hP]
      simpa using Nat.sub_dvd_pow_sub_pow p 1 m
    have he : P*(P*((P-1)^2*(P+1))) = P^2*k*(P-1) := by
      zify [show 1 ≤ P by omega] at hk ⊢
      linear_combination -((P:ℤ)^2*(P-1))*hk
    rw [he]
    exact Nat.mul_dvd_mul_left _ hh
  let D := Nat.gcd x P
  have hdiv : x ∣ D*((P-1)^2*(P+1)) := by
    unfold D
    rw [← Nat.gcd_mul_right]
    exact Nat.dvd_gcd (dvd_mul_right _ _) hZ
  have hdx : D ∣ x := Nat.gcd_dvd_left _ _
  have hdp : D ∣ P := Nat.gcd_dvd_right _ _
  have hs : D = 1 ∨ 17 ≤ D := by
    obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hp).mp (hP ▸ hdp : D ∣ p^m)
    by_cases hi0 : i = 0
    · left;rw [hi,hi0,pow_zero]
    right
    rw [hi]
    exact hp17.trans (by simpa using Nat.pow_le_pow_right hp.pos (show 1 ≤ i by omega))
  have hpo : Odd P := by rw [hP];exact (hp.odd_of_ne_two (by omega)).pow
  rw [hq] at hd
  zify [show 1 ≤ P by omega] at hk hd hdx hdp h4 hs hdiv hx ⊢
  have hn : (P:ℤ)*x+1 ∣ (P:ℤ)^4-2*P^2+2 := by
    convert hd using 1
    linear_combination -((k:ℤ)+P^2-1)*hk
  have ht := quartic_scaled hpo.natCast hx h4 hn hdiv hs hdx hdp
  nlinarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ (P:ℤ) by omega)]

/-- Congruences force an integral gap incompatible with a large
prime factor. The cofactor contributes a multiple of p. -/
theorem upper {p k s q W : ℤ} (hp : 17 ≤ p) (ho : Odd p)
    (hk : 1 < k) (hs : 2 < s) (hq : 1 < q)
    (hN : s*q = k^2+1) (hF : p*W*(q-1) = (p-1)*k*(k+1))
    (hc : p^2 ∣ s-2) (hd : p ∣ W) (he : 2 ∣ W) : 4*(q-1) < k+1 := by
  by_contra! h
  let D := p*W-(p-1)*(s-2)
  have ht : D*(q-1) = (p-1)*(s+k-1+2*(q-1)) := by
    unfold D
    linear_combination hF - (p-1)*hN
  have hq0 : 0 < q-1 := by omega
  have hD : 0 < D := by
    apply pos_of_mul_pos_left _ hq0.le
    rw [ht]
    exact mul_pos (by omega) (by omega)
  have hP : p^2 ∣ D := by
    have hv : p^2 ∣ p*W := by rw [sq];exact mul_dvd_mul (dvd_refl _) hd
    exact dvd_sub hv (dvd_mul_of_dvd_right hc _)
  have h2 : 2 ∣ D := by
    have hv : 2 ∣ p-1 := by rw [Int.odd_iff] at ho;omega
    exact dvd_sub (dvd_mul_of_dvd_right he _) (dvd_mul_of_dvd_left hv _)
  have hlow : 2*p^2 ≤ D := by
    obtain ⟨z,hz⟩ := hP
    have hz0 : 0 < z := pos_of_mul_pos_right (by rwa [← hz]) (sq_nonneg p)
    have hn : z ≠ 1 := by
      intro h1
      rw [hz,h1,mul_one] at h2
      have hh := ho.pow (n := 2)
      rw [Int.odd_iff] at hh
      omega
    rw [hz,mul_comm]
    exact mul_le_mul_of_nonneg_left (show 2 ≤ z by omega) (sq_nonneg p)
  have hs4 : s ≤ 4*k := by
    apply le_of_mul_le_mul_right _ (show (0:ℤ) < k by omega)
    nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ s by omega)]
  have hu : D ≤ 22*(p-1) := by
    apply le_of_mul_le_mul_right _ hq0
    linarith only [ht,mul_le_mul_of_nonneg_left
      (show s+k-1+2*(q-1) ≤ 22*(q-1) by omega) (show 0 ≤ p-1 by omega)]
  nlinarith

open SuccessorSquare SuccessorSplit

/-- Half the exponent cannot be supplied by the shift of one prime. -/
theorem half {k p q m j : ℕ} (hp : p.Prime) (hp17 : 17 ≤ p) (hm : 2 ≤ m)
    (hj : j+1 = m*2) (hk : k+1 = p^(j+1))
    (heq : (k^2+1).totient = k * (k+1).totient)
    (hq : q.Prime) (hd : q ∣ k^2+1) : ¬ p^m ∣ q-1 := by
  intro hv
  obtain ⟨hk1,_,hr⟩ := profile hp (by omega) hk heq
  have he : (k^2+1).totient = k*(p^j*(p-1)) := by
    rw [heq,hk,Nat.totient_prime_pow_succ hp]
  have hk' : k+1 = p*p^j := by rw [hk,pow_succ']
  have hpq := large_block hp.one_lt (by nlinarith) hr hd hq.one_lt
  have hm2 : p^2 ∣ p^m := pow_dvd_pow p hm
  have hn := no_concentration hp (by omega) hk heq hq hd
  have hP : k+1 = (p^m)^2 := by rw [hk,hj,pow_mul]
  have hpo := hp.odd_of_ne_two (by omega)
  have h₁ : k+1 ≤ 4*(q-1) := by
    have ht := Nat.totient_dvd_of_dvd hd
    rw [Nat.totient_prime hq,he] at ht
    have ht' : q-1 ∣ (p^m)^2*k*(p-1) := by
      rw [← hP,hk']
      convert dvd_mul_of_dvd_left ht p using 1
      ring
    have h4 : 4 ∣ q-1 := by
      obtain ⟨y,_,hy,hqy⟩ := odd_factor hp (by omega) hq (by omega) hd
        (dvd_trans (dvd_pow_self p (by omega : m ≠ 0)) hv)
      rw [hqy,Nat.add_sub_cancel]
      exact dvd_mul_of_dvd_right hy _
    obtain ⟨x,hx⟩ := hv
    rw [hx] at h4
    have hc : Nat.Coprime 4 (p^m) := ((Nat.coprime_two_left.mpr hpo).pow_left 2).pow_right m
    have hx0 : 0 < x := by by_contra! ho;rw [show x=0 by omega,mul_zero] at hx;omega
    exact lower hp hp17 rfl hP (by omega) hx0 (hc.dvd_of_dvd_mul_left h4) hd ht'
  obtain ⟨s,hqs⟩ := hd
  have hcp := apart (by omega) hk' hk1 hr he (show q*s ∣ k^2+1 by rw [hqs])
  have h2 : p^j ∣ (q-1)*s.totient := by
    rw [← Nat.totient_prime hq,← Nat.totient_mul hcp,← hqs,he]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hsw : p ∣ s.totient := by
    by_contra h
    exact hn (((hp.coprime_iff_not_dvd.mpr h).pow_left j).dvd_of_dvd_mul_right h2)
  have hs0 : 0 < s := Nat.pos_of_mul_pos_left (by rw [← hqs];omega : 0 < q*s)
  have hs : 2 < s := by
    have hL := Nat.le_of_dvd (Nat.totient_pos.mpr hs0) hsw
    have := Nat.totient_le s
    omega
  have hew := even_iff_two_dvd.mp (Nat.totient_even hs)
  have hcs : p^2 ∣ s-2 := by
    have hm₁ : 1 ≡ q [MOD p^2] := Nat.modEq_of_dvd' (by omega) (dvd_trans hm2 hv)
    have hm₂ : 2 ≡ q*s [MOD p^2] := by
      rw [← hqs,show k^2+1 = (k+1)*(k-1)+2 by zify [show 1 ≤ k by omega];ring]
      apply Nat.modEq_of_dvd' (by omega)
      rw [Nat.add_sub_cancel,hk]
      exact dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) _
    have hm₃ := hm₂.trans (hm₁.mul_right s).symm
    rw [one_mul] at hm₃
    exact (Nat.modEq_iff_dvd' (by omega)).mp hm₃
  have hF : p*s.totient*(q-1) = (p-1)*k*(k+1) := by
    rw [hqs,Nat.totient_mul hcp,Nat.totient_prime hq] at he
    rw [hk']
    linear_combination p*he
  rw [mul_comm] at hqs
  zify [show 1 ≤ q by omega,show 1 ≤ p by omega,show 2 ≤ s by omega]
    at hF hqs h₁ hsw hew hcs
  exact (not_lt_of_ge h₁) (upper (by omega) hpo.natCast (by omega) (by omega)
    (by omega) hqs.symm hF hcs hsw hew)

end EvenDonor

namespace PrimeBoundary

theorem loss_step {G w v m u q : ℕ} (hq : 1 ≤ q) (hg : G ≤ v*q)
    (hu : u ≤ m) (h : G*m ≤ G*u+w*m) :
    G*(m*q) ≤ G*(u*(q-1))+(w+v)*(m*q) := by
  linarith only [Nat.mul_le_mul_right q h, Nat.mul_le_mul hg hu,
    congrArg (G*u * ·) (Nat.sub_add_cancel hq)]

theorem four_loss {p k a b d c : ℕ} (hp : 17 ≤ p) (hk : 24*p ≤ k)
    (ha : 4*p ≤ a) (hb : 8*p ≤ b) (hd : 4*p ≤ d) (hc : 3*p ≤ c)
    (hN : k^2+1 = a*b*d*c)
    (hF : p*((a-1)*(b-1)*(d-1)*(c-1)) = (p-1)*k*(k+1)) : False := by
  have h₁ : 24*p*a ≤ 24*p*(a-1)+6*a := by
    linarith only [ha,congrArg ((24*p) * ·) (Nat.sub_add_cancel (by omega : 1 ≤ a))]
  have h₂ := loss_step (v := 3) (q := b) (by omega) (by omega) (Nat.sub_le _ _) h₁
  have h₃ := loss_step (v := 6) (q := d) (by omega) (by omega)
    (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)) h₂
  have h₄ := loss_step (v := 8) (q := c) (by omega) (by omega)
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)) (Nat.sub_le _ _)) h₃
  rw [← hN] at h₄
  have he := congrArg (fun x : ℕ => x*k*(k+1)) (Nat.sub_add_cancel (by omega : 1 ≤ p))
  linarith only [h₄,he,hF,Nat.mul_le_mul_right k hk,hp,Nat.zero_le k]

open Nat Finset SuccessorSquare SuccessorSplit

theorem exterior {k p : ℕ} (hp : p.Prime) (hp17 : 17 ≤ p)
    (hk : k+1 = p^4) (hc : (p+2).Prime) (hd : p+2 ∣ k^2+1) : False := by
  have h1 : p+2 ∣ 226 := by
    have hv : p^4 ≡ 16 [MOD p+2] := by
      have hs : p^2 ≡ 4 [MOD p+2] := by
        rw [Nat.modEq_iff_dvd]
        push_cast
        exact ⟨2-p,by ring⟩
      simpa [← pow_mul] using hs.pow 2
    rw [← hk] at hv
    have hh : k ≡ 15 [MOD p+2] := Nat.ModEq.add_right_cancel' 1 hv
    exact Nat.modEq_zero_iff_dvd.mp (((hh.pow 2).add_right 1).symm.trans
      (Nat.modEq_zero_iff_dvd.mpr hd))
  have h := hc.dvd_mul.mp (show p+2 ∣ 2*113 from h1)
  rcases h with h|h
  · have := Nat.le_of_dvd (by decide : 0 < (2:ℕ)) h;omega
  have h2 := (Nat.prime_dvd_prime_iff_eq hc (by norm_num : Nat.Prime 113)).mp h
  exact absurd (show p=111 by omega) (by rintro rfl;norm_num at hp)

theorem complete_four {s : Finset ℕ} {a b c : ℕ}
    (hc4 : s.card = 4) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) :
    ∃ d ∈ s, a ≠ d ∧ b ≠ d ∧ d ≠ c ∧ s = {a,b,d,c} := by
  have ht : ¬ s ⊆ {a,b,c} := by
    intro hs
    have := card_le_card hs
    simp [hc4,hab,hac,hbc] at this
  obtain ⟨d,hd,hn⟩ := Finset.not_subset.mp ht
  simp only [mem_insert,mem_singleton,not_or] at hn
  have had := Ne.symm hn.1
  have hbd := Ne.symm hn.2.1
  refine ⟨d,hd,had,hbd,hn.2.2,?_⟩
  symm
  apply eq_of_subset_of_card_le
  · intro y hy
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl <;> assumption
  simp [hc4,hab,hac,hbc,had,hbd,hn.2.2]

theorem third {p m j x y z c : ℕ} (hp : p.Prime) (hj : j+1 = m*2)
    (hx : ¬ p^m ∣ x) (hy : ¬ p^m ∣ y) (hc : ¬ p ∣ c)
    (h : p^j ∣ x*y*z*c) : p ∣ z := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra hz
  have hxy := ((hp.coprime_iff_not_dvd.mpr hz).pow_left j).dvd_of_dvd_mul_right
    (((hp.coprime_iff_not_dvd.mpr hc).pow_left j).dvd_of_dvd_mul_right h)
  have hx0 : x ≠ 0 := by intro he;rw [he] at hx;exact hx (dvd_zero _)
  have hy0 : y ≠ 0 := by intro he;rw [he] at hy;exact hy (dvd_zero _)
  rw [multiplicity_dvd_iff_le hx0] at hx
  rw [multiplicity_dvd_iff_le hy0] at hy
  rw [multiplicity_dvd_iff_le (mul_ne_zero hx0 hy0),Nat.multiplicity_mul hx0 hy0] at hxy
  omega

theorem exterior_six {k p : ℕ} (hp : p.Prime) (hp17 : 17 ≤ p)
    (hk : k+1 = p^6) (hc : (p+2).Prime) (hd : p+2 ∣ k^2+1) : False := by
  have h1 : p+2 ∣ 3970 := by
    have hv : p^6 ≡ 64 [MOD p+2] := by
      have hs : p^2 ≡ 4 [MOD p+2] := by
        rw [Nat.modEq_iff_dvd]
        push_cast
        exact ⟨2-p,by ring⟩
      simpa [← pow_mul] using hs.pow 3
    rw [← hk] at hv
    have hh : k ≡ 63 [MOD p+2] := Nat.ModEq.add_right_cancel' 1 hv
    exact Nat.modEq_zero_iff_dvd.mp (((hh.pow 2).add_right 1).symm.trans
      (Nat.modEq_zero_iff_dvd.mpr hd))
  have h := hc.dvd_mul.mp (show p+2 ∣ 2*(5*397) from h1)
  rcases h with h|h
  · have := Nat.le_of_dvd (by decide : 0 < (2:ℕ)) h;omega
  rcases hc.dvd_mul.mp h with h|h
  · have := Nat.le_of_dvd (by decide : 0 < (5:ℕ)) h;omega
  have h2 := (Nat.prime_dvd_prime_iff_eq hc (by norm_num : Nat.Prime 397)).mp h
  exact absurd (show p=395 by omega) (by rintro rfl;norm_num at hp)

theorem four_even {k p j m : ℕ} (hp : p.Prime) (hp17 : 17 ≤ p)
    (hm : 2 ≤ m) (hu : m ≤ 3) (hj : j+1 = m*2)
    (hk : k+1 = p^(j+1)) (heq : (k^2+1).totient = k*(k+1).totient)
    (hne : k ≠ 8) (hr4 : (k^2+1).primeFactors.card = 4) : False := by
  obtain ⟨_,hs,⟨a,b,hab,ha,hb,hpa,hpb⟩,⟨c,hc,hpc⟩⟩ := split hp
    (by omega : 0 < j) hk heq hne
  have hac : a ≠ c := fun e => hpc (e ▸ hpa)
  have hbc : b ≠ c := fun e => hpc (e ▸ hpb)
  obtain ⟨d,hd,had,hbd,hdc,ht⟩ := complete_four hr4 hab hac hbc ha hb hc
  have hn : k^2+1 = a*b*d*c := by
    rw [← Nat.prod_primeFactors_of_squarefree hs,ht]
    simp [hab,hac,hbc,had,hbd,hdc,mul_assoc]
  have hφ : (k^2+1).totient = (a-1)*(b-1)*(d-1)*(c-1) := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < k^2+1 by omega)
    calc
      _ = (k^2+1) * ∏ r ∈ (k^2+1).primeFactors, (r-1) := by
        have hm := Nat.totient_mul_prod_primeFactors (k^2+1)
        rw [Nat.prod_primeFactors_of_squarefree hs] at hm
        exact hm
      _ = _ := by rw [ht];simp [hab,hac,hbc,had,hbd,hdc];ring
  have he : (k^2+1).totient = k*(p^j*(p-1)) := by
    rw [heq,hk, Nat.totient_prime_pow_succ hp j]
  have hpm : p*((a-1)*(b-1)*(d-1)*(c-1)) = (p-1)*(k*(k+1)) := by
    rw [← hφ,he,hk,Nat.pow_succ']
    ring
  obtain ⟨hk1,hp3,hr⟩ := profile hp (by omega : 0 < j) hk heq
  have hlarge (r : ℕ) (h : r ∈ (k^2+1).primeFactors) : p < r :=
    large_block hp.one_lt (by nlinarith) hr (Nat.dvd_of_mem_primeFactors h)
      (Nat.prime_of_mem_primeFactors h).one_lt
  have hno (r : ℕ) (h : r ∈ (k^2+1).primeFactors) : ¬ p^m ∣ r-1 :=
    EvenDonor.half hp hp17 hm hj hk heq
      (prime_of_mem_primeFactors h) (dvd_of_mem_primeFactors h)
  have hpd : p ∣ d-1 := by
    apply third hp hj (hno _ ha) (hno _ hb) hpc
    rw [← hφ,he]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hap := hlarge a ha
  have hbp := hlarge b hb
  have hcp := hlarge c hc
  have hdp := hlarge d hd
  have hc3 : 3*p ≤ c := by
    have hbd' : p ∣ b*d-1 := by
      have heq' := (Nat.modEq_of_dvd' (by omega : 1 ≤ b) hpb).mul
        (Nat.modEq_of_dvd' (by omega : 1 ≤ d) hpd)
      exact (Nat.modEq_iff_dvd' (by nlinarith : 1 ≤ b*d)).mp heq'
    have hpk : p ∣ k+1 := by rw [hk];exact dvd_pow_self _ (by omega)
    have hcp' := prime_of_mem_primeFactors hc
    have hq := outside_block hcp hp3 (hp.odd_of_ne_two (by omega))
      (hcp'.odd_of_ne_two (by omega)) hpk hpa hbd' (by omega) (by nlinarith only [hbp,hdp,hp17])
      (by rw [hn];ring)
    rcases hq with rfl|h
    · rcases show j+1 = 4 ∨ j+1 = 6 by omega with h|h
      · exact (exterior hp hp17 (by rwa [h] at hk) hcp' (dvd_of_mem_primeFactors hc)).elim
      · exact (exterior_six hp hp17 (by rwa [h] at hk) hcp' (dvd_of_mem_primeFactors hc)).elim
    exact h
  have hx (r : ℕ) (h : r ∈ (k^2+1).primeFactors) (ht : p ∣ r-1) :
      4*p ≤ r ∧ (r = 4*p+1 ∨ 8*p ≤ r) := by
    have := hlarge _ h
    obtain ⟨v,hv,h4,hv'⟩ := odd_factor hp hp3 (prime_of_mem_primeFactors h)
      (by omega) (dvd_of_mem_primeFactors h) ht
    rcases show v = 4 ∨ 8 ≤ v by omega with rfl|h8
    · rw [hv',Nat.mul_comm p];omega
    have h8' : 8*p ≤ r := by linarith only [hv',Nat.mul_le_mul_left p h8]
    exact ⟨by omega,Or.inr h8'⟩
  obtain ⟨ha4,ha8⟩ := hx a ha hpa
  obtain ⟨hb4,hb8⟩ := hx b hb hpb
  have hd4 := (hx d hd hpd).1
  have hk24 : 24*p ≤ k := by
    have hu := Nat.pow_le_pow_right hp.pos (show 3 ≤ j+1 by omega)
    have : 5^2 ≤ p^2 := Nat.pow_le_pow_left (by omega) 2
    linarith only [hk,hu,hp17,Nat.mul_le_mul_right p this]
  rw [← mul_assoc (p-1)] at hpm
  by_cases h8 : 8*p ≤ b
  · exact four_loss hp17 hk24 ha4 h8 hd4 hc3 hn hpm
  rw [Nat.mul_comm a b] at hn
  rw [Nat.mul_comm (a-1) (b-1)] at hpm
  exact four_loss hp17 hk24 hb4 (by omega) hd4 hc3 hn hpm

/-- Odd support yields one more factor of two when the product is one
modulo eight and all terms are one modulo four. -/
theorem extra_two (s : Finset ℕ) (h : ∀ x ∈ s, 1 ≤ x ∧ 4 ∣ x-1)
    (ho : Odd s.card) (hs : (∏ x ∈ s, x) ≡ 1 [MOD 8]) :
    2*4^s.card ∣ (∏ x ∈ s, (x-1)) := by
  by_cases he : ∃ x ∈ s, 8 ∣ x-1
  · obtain ⟨x,hx,h8⟩ := he
    have hv : 4^(s.erase x).card ∣ (∏ y ∈ s.erase x, (y-1)) := by
      rw [← Finset.prod_const]
      exact prod_dvd_prod_of_dvd _ _ (fun y hy => (h y (mem_of_mem_erase hy)).2)
    have hc : s.card = (s.erase x).card+1 := by have := card_pos.mpr (show s.Nonempty from ⟨x,hx⟩);rw [card_erase_of_mem hx]; omega
    rw [hc,Nat.pow_succ',← mul_assoc,← mul_prod_erase s (fun y => y-1) hx]
    exact Nat.mul_dvd_mul h8 hv
  push Not at he
  have hh := Nat.ModEq.prod (s := s) (f := fun x => x) (g := fun _ => 5) (n := 8)
    (fun x hx => by have := h x hx;have := he x hx;unfold Nat.ModEq;omega)
  rw [prod_const] at hh
  have h5 : 5^s.card ≡ 5 [MOD 8] := by
    obtain ⟨i,hi⟩ := ho
    rw [hi,pow_succ,pow_mul]
    simpa using (((by decide : 5^2 ≡ 1 [MOD 8]).pow i).mul_right 5)
  exact absurd ((hs.symm.trans hh).trans h5) (by decide)

theorem odd_support {k p j : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hk : k+1 = p^(j+1)) (hk1 : 1 < k)
    (heq : (k^2+1).totient = k * (k+1).totient)
    (hs : Squarefree (k^2+1)) {r : ℕ} (hr : 4 ≤ r)
    (hr' : (k^2+1).primeFactors.card = r) (hro : Odd r) :
    2*r+2 ≤ 2*multiplicity 2 (p-1)+multiplicity 2 (p+1)+multiplicity 2 (j+1) := by
  have hpo := hp.odd_of_ne_two (by omega)
  have ho : ¬ 2 ∣ p := fun h => (Nat.not_even_iff_odd.mpr hpo) (even_iff_two_dvd.mpr h)
  have heven : Even k := by
    have h := hpo.pow (n := j+1)
    rw [← hk,Nat.odd_iff] at h
    exact Nat.even_iff.mpr (by omega)
  have hprod := Nat.prod_primeFactors_of_squarefree hs
  have hphi : (∏ q ∈ (k^2+1).primeFactors, (q-1)) = k*(p^j*(p-1)) := by
    have h := totient_mul_prod_primeFactors (k^2+1)
    rw [hprod,mul_comm,heq,hk,Nat.totient_prime_pow_succ hp] at h
    exact (Nat.eq_of_mul_eq_mul_left (by omega) h).symm
  have hc : ∀ i : ℕ, 2^i ∣ (∏ q ∈ (k^2+1).primeFactors, (q-1)) →
      i ≤ multiplicity 2 k + multiplicity 2 (p-1) := by
    intro i hi
    rw [hphi,mul_left_comm] at hi
    have hv := (((Nat.coprime_two_left.mpr hpo).pow_left i).pow_right j).dvd_of_dvd_mul_left hi
    rw [multiplicity_dvd_iff_le (mul_ne_zero (by omega : k ≠ 0) (by omega)),
      Nat.multiplicity_mul (by omega) (by omega)] at hv
    exact hv
  have hh := PowerGrowth.four_part heven (k^2+1).primeFactors (fun q hq =>
    ⟨prime_of_mem_primeFactors hq,dvd_of_mem_primeFactors hq⟩)
  rw [show (4:ℕ) = 2^2 by decide,← pow_mul,hr'] at hh
  have h₁ := hc _ hh
  have hm : p-1 ∣ k := by
    have h := Nat.sub_dvd_pow_sub_pow p 1 (j+1)
    rwa [← hk,one_pow,Nat.add_sub_cancel] at h
  have h₂ := (multiplicity_dvd_iff_le (by omega : k ≠ 0)).mp
    (dvd_trans (pow_multiplicity_dvd 2 _) hm)
  have h₃ : 2^2 ∣ k := (multiplicity_dvd_iff_le (by omega : k ≠ 0)).mpr (by omega)
  have h4 : ∀ x ∈ (k^2+1).primeFactors, 1 ≤ x ∧ 4 ∣ x-1 := by
    intro x hx
    have xp := prime_of_mem_primeFactors hx
    have hd := dvd_of_mem_primeFactors hx
    have : Fact x.Prime := ⟨xp⟩
    have hv : (k : ZMod x)^2+1 = 0 := by
      exact_mod_cast (ZMod.natCast_eq_zero_iff _ x).mpr hd
    have hz := ZMod.mod_four_ne_three_of_sq_eq_neg_one
      (show (k : ZMod x)^2 = -1 from eq_neg_of_add_eq_zero_left hv)
    have hnx : x ≠ 2 := by
      rintro rfl
      have := dvd_pow (even_iff_two_dvd.mp heven) (by decide : 2 ≠ 0)
      omega
    have := xp.eq_two_or_odd
    omega
  have h8 : 8 ∣ k^2 := dvd_trans (show 8 ∣ (2^2)^2 by decide) (pow_dvd_pow_of_dvd h₃ 2)
  have h8' : (∏ x ∈ (k^2+1).primeFactors, x) ≡ 1 [MOD 8] := by
    rw [hprod]
    exact ((Nat.modEq_zero_iff_dvd.mpr h8).add_right 1)
  have hx := extra_two _ h4 (hr'.symm ▸ hro) h8'
  rw [hr',show (4:ℕ) = 2^2 by decide,← pow_mul,← Nat.pow_succ'] at hx
  have hu := hc _ hx
  have ht := PowerGrowth.two_order hp.one_lt ho (show j+1 ≠ 0 by omega)
  rw [← hk,Nat.add_sub_cancel] at ht
  omega

theorem base_class {p : ℕ} (hp : 3 ≤ p)
    (hs : 9 ≤ 2*multiplicity 2 (p-1) + multiplicity 2 (p+1)) :
    p % 16 = 1 ∨ p % 128 = 127 := by
  have h₁ (a : ℕ) := (@multiplicity_dvd_iff_le 2 _ (p-1) a (by omega)).symm
  have h₂ (a : ℕ) := (@multiplicity_dvd_iff_le 2 _ (p+1) a (by omega)).symm
  have h4 := h₁ 2
  have h4' := h₂ 2
  have h16 := h₁ 4
  have h128 := h₂ 7
  omega

theorem shape {k p j r : ℕ} (hp : p.Prime) (hj : 0 < j)
    (hk : k+1 = p^(j+1)) (heq : (k^2+1).totient = k*(k+1).totient)
    (hne : k ≠ 8) (hr' : (k^2+1).primeFactors.card = r) :
    let H := 2*multiplicity 2 (p-1)+multiplicity 2 (p+1)
    3 ≤ j+1 ∧ Squarefree (k^2+1) ∧ 4 ≤ r ∧ j+1 < 2^(r-1) ∧
      (r = 4 → Odd (j+1)) ∧ r+3+r % 2 ≤ H ∧
      2^(2*r+1+r % 2-H) ∣ j+1 ∧ (p % 16 = 1 ∨ p % 128 = 127) := by
  obtain ⟨hk1,hp3,_⟩ := profile hp hj hk heq
  obtain ⟨hj2,hs,_⟩ := split hp hj hk heq hne
  have hr := four_primes hp hj hk heq hne
  rw [hr'] at hr
  obtain ⟨hh,hu,hv⟩ := PrimeSpectrum.bounds hp hp3 hk hk1 heq hs hr hr'
  have hp17 : 17 ≤ p := by
    have hf := PrimeSpectrum.residue hp3 (by omega)
    have h9 : p ≠ 9 := by rintro rfl;norm_num at hp
    omega
  have h4 : r = 4 → Odd (j+1) := by
    intro h
    rw [h] at hu hr'
    by_contra ho
    obtain ⟨m,hm⟩ := Nat.not_odd_iff_even.mp ho
    exact four_even hp hp17 (by omega : 2 ≤ m) (by omega) (by omega : j+1 = m*2)
      hk heq hne hr'
  let H := 2*multiplicity 2 (p-1)+multiplicity 2 (p+1)
  have hV : 2*r+1+r % 2 ≤ H+multiplicity 2 (j+1) := by
    by_cases ho : Odd r
    · have ht := odd_support hp hp3 hk hk1 heq hs hr hr' ho
      unfold H
      omega
    rw [Nat.odd_iff] at ho
    unfold H
    omega
  have hmul := Nat.le_of_dvd (by omega : 0 < j+1) (pow_multiplicity_dvd 2 (j+1))
  have hvt := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp (lt_of_le_of_lt hmul hu)
  have h9 : 9 ≤ H := by
    by_cases h : r = 4
    · have h1 : ¬ 1 ≤ multiplicity 2 (j+1) := by
        rw [← multiplicity_dvd_iff_le (by omega : j+1 ≠ 0),pow_one]
        exact (Nat.not_even_iff_odd.mpr (h4 h)) ∘ even_iff_two_dvd.mpr
      omega
    omega
  exact ⟨by omega,hs,hr,hu,h4,by change r+3+r % 2 ≤ H;omega,
    (multiplicity_dvd_iff_le (by omega : j+1 ≠ 0)).mpr
      (by change 2*r+1+r % 2-H ≤ _;omega),base_class hp3 h9⟩

end PrimeBoundary

namespace A067720Sieve

theorem sieve (k p a : ℕ) (hp : p.Prime) (ha : 2 ≤ a) (hk : k+1 = p^a)
    (heq : (k^2+1).totient = k*(k+1).totient) :
    let N := k^2+1
    let r := N.primeFactors.card
    let H := 2*multiplicity 2 (p-1)+multiplicity 2 (p+1)
    k = 8 ∨ ((p % 16 = 1 ∨ p % 128 = 127) ∧
      Squarefree N ∧ 4 ≤ r ∧ 3 ≤ a ∧ a < 2^(r-1) ∧
      r+3+r % 2 ≤ H ∧ 2^(2*r+1+r % 2-H) ∣ a ∧
      (Even a → 5 ≤ r ∧ ∀ q : ℕ, q.Prime → q ∣ N → ¬ p^(a/2) ∣ q-1)) := by
  by_cases hne : k = 8
  · exact Or.inl hne
  obtain ⟨j,rfl⟩ : ∃ j, a=j+1 := ⟨a-1,by omega⟩
  obtain ⟨ha3,hs,hr,hu,ho,hH,hd,hc⟩ := PrimeBoundary.shape hp (by omega) hk heq hne rfl
  refine Or.inr ⟨hc,hs,hr,ha3,hu,hH,hd,?_⟩
  intro hev
  have hp17 : 17 ≤ p := by have := hp.one_lt;omega
  refine ⟨?_,fun q hq hqd => ?_⟩
  · by_contra! hl
    exact (Nat.not_even_iff_odd.mpr (ho (by omega))) hev
  rw [Nat.even_iff] at hev
  exact EvenDonor.half hp hp17 (by omega) (by omega) hk heq hq hqd

end A067720Sieve

end A067720PowerTools

theorem Conjectures.Oeis.A067720PrimePowerSieve : (by
  classical
  exact
    ∀ k p a : ℕ, p.Prime → 2 ≤ a → k+1 = p^a →
      (k^2+1).totient = k*(k+1).totient →
      let N := k^2+1
      let r := N.primeFactors.card
      let H := 2*multiplicity 2 (p-1)+multiplicity 2 (p+1)
      k = 8 ∨ ((p % 16 = 1 ∨ p % 128 = 127) ∧
        Squarefree N ∧ 4 ≤ r ∧ 3 ≤ a ∧ a < 2^(r-1) ∧
        r+3+r % 2 ≤ H ∧ 2^(2*r+1+r % 2-H) ∣ a ∧
        (Even a → 5 ≤ r ∧ ∀ q : ℕ, q.Prime → q ∣ N → ¬ p^(a/2) ∣ q-1))) :=
  A067720PowerTools.A067720Sieve.sieve
