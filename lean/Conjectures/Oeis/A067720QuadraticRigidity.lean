import Mathlib

/-!
A rigidity statement for a quadratic norm with a repeated block.
The variables are positive integers and neither base is assumed prime.

Motivation: OEIS A067720, Formal Conjectures, OeisA67720.prime_add_one_of_a.
Earlier work in lefttosolve2/open-math-agents includes LDJAI, R1,
semiprime_defect_bound, which already implies the linear exponent estimate.
See also julianibarz, R2, the R2.H1 proof by yy5652-hash and the R2.H3.R1
reduction by forever-Ark for cases of the stronger totient equality.
The classification here uses only divisibility. This proof is independent.
-/

namespace QuadraticRigidity

open Nat

theorem divisor_four {k p : ℕ} (hd : p ∣ k^2+1) (ho : ¬ 2 ∣ p) : p % 4 = 1 := by
  induction p using Nat.recOnMul with
  | zero => exact (ho (dvd_zero _)).elim
  | one => rfl
  | prime p hp =>
    have : Fact p.Prime := ⟨hp⟩
    have h₁ : (k : ZMod p)^2 + 1 = 0 := by
      exact_mod_cast (ZMod.natCast_eq_zero_iff _ p).mpr hd
    have h₂ := ZMod.mod_four_ne_three_of_sq_eq_neg_one (show (k : ZMod p)^2 = -1 from
      eq_neg_of_add_eq_zero_left h₁)
    omega
  | mul a b ha hb =>
    have ha' := ha (dvd_trans (dvd_mul_right _ _) hd) (fun h => ho (dvd_mul_of_dvd_left h _))
    have hb' := hb (dvd_trans (dvd_mul_left _ _) hd) (fun h => ho (dvd_mul_of_dvd_right h _))
    rw [Nat.mul_mod,ha',hb']

theorem sq_four (s : ℕ) : s^2 % 4 = 0 ∨ s^2 % 4 = 1 := by
  rw [sq,Nat.mul_mod]
  have h := Nat.mod_lt s (by decide : 0 < 4)
  interval_cases s % 4 <;> decide

theorem residue_conditions {p q k a s : ℕ} (ha : 2 ≤ a) (hn : k^2+1 = p^a*q)
    (hs : k*s = (p-1)*(q-1)) :
    p % 4 = 1 ∧ ((q % 4 = 1 ∧ (s^2 % 4 = 0 ∨ s^2 % 4 = 1)) ∨ (q % 4 = 2 ∧ s^2 % 4 = 0)) := by
  have hpd : p^2 ∣ k^2+1 := by rw [hn]; exact dvd_mul_of_dvd_left (pow_dvd_pow _ ha) _
  have hk := sq_four k
  have hp := divisor_four (dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hpd) (by
    intro h
    have : 4 ∣ k^2+1 := dvd_trans (pow_dvd_pow_of_dvd h 2) hpd
    omega)
  have he := congrArg (· % 4) hn
  rw [Nat.mul_mod,Nat.pow_mod p,hp,one_pow] at he
  simp only [Nat.mod_eq_of_lt (by decide : 1 < 4),one_mul,Nat.mod_mod] at he
  refine ⟨hp,?_⟩
  rcases hk with hk|hk
  · exact Or.inl ⟨by omega,sq_four s⟩
  have h4 : 4 ∣ k*s := by rw [hs];exact dvd_mul_of_dvd_left (by omega : 4 ∣ p-1) _
  have hc : Nat.Coprime 2 k := Nat.coprime_two_left.mpr
    (Nat.odd_iff.mpr (by
      by_contra! h'
      have : 2 ∣ k := by omega
      have : 4 ∣ k^2 := pow_dvd_pow_of_dvd this 2
      omega))
  have h2 := hc.dvd_of_dvd_mul_left (dvd_trans (by decide : 2 ∣ 4) h4)
  exact Or.inr ⟨by omega, Nat.mod_eq_zero_of_dvd (pow_dvd_pow_of_dvd h2 2)⟩

/-- Removing the repeated prime turns the residual totient into a witness for
a second sum of squares. -/
theorem residual_squares {k p q d s : ℕ} (hp : 2 < p) (hq : 1 < q)
    (hk : k ^ 2 + 1 = d*p*q) (hs : k*s = (p-1)*(q-1)) :
    q ∣ (p-1)^2 + s^2 ∧
    (∀ a : ℕ, 0 < a → a*p ≤ d → a*s^2 < q) ∧
    d*p*q*s^2 + 2*(p-1)^2*q = (p-1)^2*q^2 + ((p-1)^2+s^2) := by
  have hv : d*p*q*s^2 + 2*(p-1)^2*q = (p-1)^2*q^2 + ((p-1)^2+s^2) := by
    rw [← hk,add_mul,← mul_pow,hs]
    zify [show 1 ≤ q by omega]
    ring
  refine ⟨?_,?_,hv⟩
  · apply (Nat.dvd_add_iff_right
      (dvd_mul_of_dvd_right (dvd_pow_self q (by decide : 2 ≠ 0)) ((p-1)^2))).mpr
    rw [← hv]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (dvd_mul_left _ _)
  intro a ha had
  have h₁ : a*(p-1)^2 ≤ d*p := calc
    a*(p-1)^2 ≤ a*p^2 := by gcongr; omega
    _ = (a*p)*p := by ring
    _ ≤ d*p := Nat.mul_le_mul_right _ had
  have hd : 0 < d := lt_of_lt_of_le (by positivity) had
  have hdp : 0 < d*p := by positivity
  have h₂ : d*p*(q-1) ≤ k^2 := by
    rw [Nat.mul_sub,mul_one]
    omega
  have hk' : 0 < k := by
    by_contra! h0
    have : 2 ≤ d*p*q := by
      nlinarith
    nlinarith
  apply Nat.lt_of_mul_lt_mul_left (a := k^2)
  calc
    k^2*(a*s^2) = a*(k*s)^2 := by ring
    _ = a*(p-1)^2*(q-1)^2 := by rw [hs,mul_pow,mul_assoc]
    _ ≤ d*p*(q-1)^2 := Nat.mul_le_mul_right _ h₁
    _ = d*p*(q-1)*(q-1) := by ring
    _ ≤ k^2*(q-1) := Nat.mul_le_mul_right _ h₂
    _ < k^2*q := by gcongr; omega

/-- Outside the square box, an integral quotient is forced to equal one.
Eliminating it leaves the constant nine. -/
theorem box_exception {k p q s : ℕ} (hp : 2 < p) (hq : 1 < q)
    (hk : k ^ 2 + 1 = p*p*q) (hs : k*s = (p-1)*(q-1))
    (hh : p^2 < q) : p = 5 ∧ q = 41 ∧ k = 32 := by
  obtain ⟨hd,hb,he⟩ := residual_squares hp hq hk hs
  have hlt := hb 1 (by decide) (by simp)
  have hu : (p-1)^2 < q := lt_trans (by gcongr;omega : (p-1)^2 < p^2) hh
  have hq' : q = (p-1)^2 + s^2 := by
    obtain ⟨t,ht⟩ := hd
    have ht' : t < 2 := by
      by_contra! ht₀
      have := Nat.mul_le_mul_left q ht₀
      omega
    have : t ≠ 0 := by
      intro ht₀
      rw [ht₀,mul_zero] at ht
      have : 0 < (p-1)^2 := by have : 0 < p-1 := (by omega); positivity
      omega
    simpa [show t = 1 by omega] using ht.symm
  have he' : p*p*s^2 + 2*(p-1)^2 = (p-1)^2*q + 1 := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < q)
    nlinarith only [he, hq']
  have rel : (2*p-1)*(16*q+12*p^2+14*p) =
      (2*p-1)*(8*p^3+25)+9 := by
    zify [show 1 ≤ 2*p by omega, show 1 ≤ p by omega] at he' hq' ⊢
    linear_combination 16 * he' + 16 * p^2 * hq'
  have hd9 : 2*p-1 ∣ 9 := by
    apply (Nat.dvd_add_iff_right (dvd_mul_right (2*p-1) (8*p^3+25))).mpr
    rw [← rel]; exact dvd_mul_right _ _
  have hp₅ := Nat.le_of_dvd (by decide : 0 < 9) hd9
  have hp₆ : p ≤ 5 := by omega
  have hp' : p = 5 := by interval_cases p <;> omega
  subst p
  norm_num at rel
  have : q = 41 := by omega
  refine ⟨rfl,this,?_⟩
  rw [this] at hk
  nlinarith only [hk]

theorem cube_box {k p q d s : ℕ} (hp : 2 < p) (hq : 1 < q)
    (hk : k ^ 2 + 1 = d*p*q) (hs : k*s = (p-1)*(q-1))
    (hh : p^2 ≤ d) : q < p^2 := by
  obtain ⟨hd,hb,_⟩ := residual_squares hp hq hk hs
  have hlt := hb p (by omega) (by rwa [← sq])
  have hu : q ≤ (p-1)^2 + s^2 := Nat.le_of_dvd
    (by have : 0 < p-1 := (by omega); positivity) hd
  by_contra! h
  have hq' := Nat.mul_le_mul_left (p-1) h
  have hp' := Nat.mul_le_mul_left p hu
  zify [show 1 ≤ p by omega] at hp' hq' hlt hp
  nlinarith only [hp', hq', hlt, hp]

/-- Two integral quotients locate the two possible sides of a small residual
factor. Their mod-four residues coincide, even when the cofactor is even. -/
theorem square_box {p q k s : ℤ} (hp : 2 < p) (hq : 1 < q)
    (hn : k^2+1 = p*p*q) (hs : k*s = (p-1)*(q-1))
    (hp4 : p % 4 = 1) (hv4 : (q-1-s^2) % 4 ≠ 2) :
    p^2 < q := by
  let v := q-1-s^2
  let u := v + 2*(p-1-k*s+(p+1)*s^2)
  have hsq := congrArg (fun z : ℤ => z^2) hs
  have hv : k^2*v = (q-1)*((2*p-1)*q + p*(p-2)) := by
    unfold v
    linear_combination (q-1)*hn - hsq
  have hu : k^2*u = (p^2+q-2)*(q+2*p-3) := by
    unfold u v
    linear_combination (q+2*p-3-2*k*s)*hn - 2*(p*p*q-1)*hs + (2*p+1)*hsq
  have huv : u % 4 = v % 4 := by
    have h2 : 2 ∣ k*s := by rw [hs]; exact dvd_mul_of_dvd_left (by omega : 2 ∣ p-1) _
    have h2' : 2 ∣ (p+1)*s^2 := dvd_mul_of_dvd_left (by omega : 2 ∣ p+1) _
    unfold u
    omega
  have hv₀ : 0 < v := by
    apply pos_of_mul_pos_right _ (sq_nonneg k)
    rw [hv]
    have : 0 < 2*p-1 := by omega
    have : 0 < p-2 := by omega
    have : 0 < q-1 := by omega
    positivity
  have hu₁ : 1 < u := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg k)
    rw [hu,mul_one]
    have h := mul_le_mul (show p*p ≤ p^2+q-2 by nlinarith)
      (show q ≤ q+2*p-3 by omega) (by omega) (by nlinarith)
    linarith
  change v % 4 ≠ 2 at hv4
  have hu₃ : 3 ≤ u := by omega
  have hv₁ : v ≠ 1 := by
    intro hv'
    rw [hv',mul_one] at hv
    have hc : p*(2*(q-1)^2-p) = q^2-q-1 := by linear_combination -hv + hn
    have ht : 0 < 2*(q-1)^2-p := by
      apply pos_of_mul_pos_right _ (by omega : 0 ≤ p)
      rw [hc]
      nlinarith
    have hw : (p-1)*(2*(q-1)^2-p-1) + (q-1)*(q-2) = 0 := by
      linear_combination hc
    have hw' := mul_nonneg (show 0 ≤ p-1 by omega) (show 0 ≤ 2*(q-1)^2-p-1 by omega)
    have hq' : q = 2 := by nlinarith
    subst q
    nlinarith
  have hv₃ : 3 ≤ v := by omega
  have hqp : p < q := by
    by_contra! hh
    have hl : (2*p-1)*q + p*(p-2) ≤ 3*p^2 := by
      nlinarith [mul_nonneg (show 0 ≤ 2*p-1 by omega) (sub_nonneg.mpr hh)]
    have h₁ := mul_le_mul_of_nonneg_left hl (by omega : 0 ≤ q-1)
    have h₂ := mul_le_mul_of_nonneg_left hv₃ (sq_nonneg k)
    nlinarith only [hv,hn,h₁,h₂,hp]
  by_contra! hle
  have h₀ : 0 ≤ 2*p^2 - 3*p + 5 - q := by nlinarith
  have h₁ := mul_nonneg (show 0 ≤ q-p by omega) h₀
  have h₂ := mul_le_mul_of_nonneg_left hu₃ (sq_nonneg k)
  nlinarith only [hn,hu,h₁,h₂,hp]

theorem cube_forbidden {p q s : ℤ} (hp : 2 < p) (hs : 0 < s)
    (ht : p*s^2 < q) (hl : q ≤ (p-1)^2+s^2)
    (hr : (p^3*q-1)*s^2 = (p-1)^2*(q-1)^2)
    (hp4 : p % 4 = 1)
    (hq4 : (q % 4 = 1 ∧ (s^2 % 4 = 0 ∨ s^2 % 4 = 1)) ∨
      (q % 4 = 2 ∧ s^2 % 4 = 0)) : False := by
  have hs₂ : 1 ≤ s^2 := by nlinarith
  have hqp : p < q := lt_of_le_of_lt (by nlinarith : p ≤ p*s^2) ht
  have hb : s^2 ≤ p-2 := by
    by_contra! h
    nlinarith only [ht,hl,mul_le_mul_of_nonneg_left (show p-1 ≤ s^2 by omega)
      (show 0 ≤ p-1 by omega)]
  let w := q - 2 - (p+2)*s^2
  have he : (q*(p-1)^2)*w = q*((3*p-2)*s^2)-((p-1)^2+s^2) := by
    unfold w
    linear_combination -hr
  have hc : 0 < q*(p-1)^2 := by
    have : 0 < q := by omega
    have : 0 < p-1 := by omega
    positivity
  have hw : 0 < w := by
    apply pos_of_mul_pos_right _ hc.le
    rw [he]
    have h1 := mul_le_mul_of_nonneg_left hs₂ (show 0 ≤ 3*p-2 by omega)
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ q by omega)
    nlinarith only [hb,h2,hp,hqp,mul_pos (show 0 < q-p by omega)
      (show 0 < 3*p-2 by omega)]
  have hw' : w < 3 := by
    apply lt_of_mul_lt_mul_left _ hc.le
    rw [he]
    have h : (3*p-2)*s^2 < 3*(p-1)^2 := by
      nlinarith only [hp,mul_le_mul_of_nonneg_left hb (show 0 ≤ 3*p-2 by omega)]
    nlinarith only [mul_lt_mul_of_pos_left h (show 0 < q by omega),sq_nonneg (p-1),hs₂]
  have hv : (p+2)*s^2 % 4 = 3*(s^2 % 4) % 4 := by
    rw [Int.mul_emod (p+2),show (p+2) % 4 = 3 by omega]
  unfold w at *
  omega

/-- Exact solution of the divisibility problem. Primality of either base,
coprimality of the bases and a parity hypothesis on k are unnecessary. -/
theorem norm_classification {k p q a : ℕ}
    (hp : 1 < p) (hq : 1 < q) (ha : 2 ≤ a)
    (hn : k^2+1 = p^a*q) (hd : k ∣ (p-1)*(q-1)) :
    k = 32 ∧ p = 5 ∧ q = 41 ∧ a = 2 := by
  obtain ⟨s,hs⟩ := hd
  have hsp : 0 < s := Nat.pos_of_mul_pos_left (by
    rw [← hs]
    exact Nat.mul_pos (by omega) (by omega) : 0 < k*s)
  obtain ⟨hp4,hq4⟩ := residue_conditions ha hn hs.symm
  have hp' : 2 < p := by omega
  have hs4 : (s:ℤ)^2 = ↑(s^2) := by simp
  by_cases h₂ : a = 2
  · subst a
    rw [sq p] at hn
    have hbig : p^2 < q := by
      zify [show 1 ≤ p by omega,show 1 ≤ q by omega] at hn hs hp' hq ⊢
      refine square_box hp' hq hn hs.symm ?_ ?_ <;> omega
    obtain ⟨h1,h2,h3⟩ := box_exception hp' hq hn hs.symm hbig
    exact ⟨h3,h1,h2,rfl⟩
  have haa : 3 ≤ a := by omega
  by_cases h₃ : a = 3
  · subst a
    have hv := residual_squares hp' hq (by rw [← pow_succ]; exact hn : k^2+1 = p^2*p*q) hs.symm
    have ht := hv.2.1 p (by omega) (by rw [sq])
    have hl : q ≤ (p-1)^2+s^2 := Nat.le_of_dvd (by positivity) hv.1
    have he : (p^3*q-1)*s^2 = (p-1)^2*(q-1)^2 := by
      rw [← hn,Nat.add_sub_cancel,← mul_pow,← hs,mul_pow]
    have hl' : 1 ≤ p^3*q := by rw [← hn]; omega
    zify [hl',show 1 ≤ p by omega,show 1 ≤ q by omega] at ht hl he hp' hsp
    exact (cube_forbidden hp' hsp ht hl he (by omega) (by omega)).elim
  have hl : p^2 ≤ p^(a-1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h₄ : k^2+1 = p^(a-1)*p*q := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ a),hn]
  have hq' := cube_box hp' hq h₄ hs.symm hl
  have hx : k < p*q := calc
    k ≤ k*s := Nat.le_mul_of_pos_right _ hsp
    _ = (p-1)*(q-1) := hs.symm
    _ < p*q := by gcongr <;> omega
  have hd' : p^4 ≤ p^a := Nat.pow_le_pow_right (by omega) (by omega)
  have hu : k^2+1 ≤ (p*q)^2 := by nlinarith
  have hb : (p*q)^2 < p^4*q := by
    have := Nat.mul_lt_mul_of_pos_left hq' (by positivity : 0 < p^2*q)
    nlinarith only [this]
  exact (not_lt_of_ge (Nat.mul_le_mul_right q hd')) (by rw [← hn];exact lt_of_le_of_lt hu hb) |>.elim

/-- A single descent bounds the jump by its conjugate root. -/
theorem jump_le {u v k l : ℕ} (hu : 0 < u) (hk : 0 < k)
    (hprod : u*v + (u+v) = k^2) (hsum : u+v = k*l) : k*l ≤ u^2 := by
  have huv : k ∣ u*v := by
    apply (Nat.dvd_add_iff_left (show k ∣ u+v by rw [hsum];exact dvd_mul_right _ _)).mpr
    rw [hprod,sq];exact dvd_mul_right _ _
  have hud : k ∣ u^2 := by
    apply (Nat.dvd_add_iff_left huv).mpr
    rw [sq, ← mul_add,hsum]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  obtain ⟨a,ha⟩ := hud
  have hroot : k+a = (u+1)*l := by
    apply Nat.eq_of_mul_eq_mul_left hk
    rw [mul_add,← sq,← ha,← hprod]
    nlinarith only [congrArg (fun w => (u+1)*w) hsum]
  have hfac : (u+1) ∣ a^2+1 := by
    have h1 : (u+1) ∣ k^2+1 := by
      use v+1
      rw [← hprod]; ring
    have h2 : (u+1) ∣ k+a := ⟨l,hroot⟩
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left h2 k)).mpr
    rw [show (k+a)*k + (a^2+1) = (k^2+1) + (k+a)*a by ring]
    exact dvd_add h1 (dvd_mul_of_dvd_left h2 _)
  have hlu : u ≤ a^2 := by
    have := Nat.le_of_dvd (by omega : 0 < a^2+1) hfac
    omega
  have hka : k ≤ u*a := by
    have hpos : 0 < a := Nat.pos_of_mul_pos_left (by rw [← ha]; positivity : 0 < k*a)
    apply Nat.le_of_mul_le_mul_right _ hpos
    rw [← ha,mul_assoc,← sq,sq u]
    exact Nat.mul_le_mul_left _ hlu
  have hla : l ≤ a := Nat.le_of_mul_le_mul_left (c := u+1) (by nlinarith) (by omega)
  rw [ha]; exact Nat.mul_le_mul_left k hla

theorem linear_case {k p q : ℕ} (hp : 1 < p) (hq : 1 < q)
    (hN : k^2+1 = p*q) (hd : k ∣ (p-1)*(q-1)) :
    ((p-1)+(q-1))^3 ≤ k^4 := by
  set u := p-1
  set v := q-1
  have hk : 0 < k := by nlinarith
  have hu : 0 < u := by omega
  have hv : 0 < v := by omega
  have hprod : u*v + (u+v) = k^2 := by
    rw [← show u+1=p by omega,← show v+1=q by omega] at hN
    nlinarith
  have hs : k ∣ u+v := (Nat.dvd_add_iff_right hd).mpr (by rw [hprod,sq]; exact dvd_mul_right _ _)
  obtain ⟨l,hl⟩ := hs
  have h₁ := jump_le hu hk hprod hl
  have h₂ := jump_le hv hk (by rwa [mul_comm,add_comm v]) (by rwa [add_comm v] : v+u = k*l)
  rw [← hl] at h₁ h₂
  zify at h₁ h₂ hprod ⊢
  rw [show (k:ℤ)^4 = ((k:ℤ)^2)^2 by ring,← hprod]
  nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]

theorem coprime_successor_sq (k : ℕ) : k.Coprime (k^2+1) := by
  rw [sq, add_comm,Nat.coprime_add_mul_right_right]
  simp

/-- Removing the full repeated part preserves divisibility by k. -/
theorem strip_factor {k d a b : ℕ} (hk : 0 < k)
    (hN : k^2+1 = d*a) (h : (k^2+1).totient * a = (k^2+1)*b)
    (hd : k ∣ (k^2+1).totient) (hb : 0 < b) :
    (k^2+1).totient = d*b ∧ d ≤ k ∧ k ∣ b := by
  have ha : 0 < a := Nat.pos_of_mul_pos_left (show 0 < d*a by rw [← hN]; omega)
  have hc : Nat.Coprime k d :=
    Nat.Coprime.of_dvd_right (hN ▸ dvd_mul_right d a) (coprime_successor_sq k)
  have he : (k^2+1).totient = d*b := by
    apply Nat.eq_of_mul_eq_mul_right ha
    rw [h,hN]; ring
  have hkb : k ∣ b := hc.dvd_of_dvd_mul_left (by rw [← he]; exact hd)
  have hbd := Nat.le_of_dvd hb hkb
  have htot := Nat.totient_lt (k^2+1) (by nlinarith)
  have ht : d*k ≤ k*k := by
    have := Nat.mul_le_mul_left d hbd
    rw [← sq]
    omega
  exact ⟨he,Nat.le_of_mul_le_mul_right ht hk,hkb⟩

theorem single_prime {k p : ℕ} (hk : 0 < k)
    (hp : (k^2+1).primeFactors = {p})
    (h : k ∣ (k^2+1).totient) : (k^2+1).Prime := by
  have hv : p ∈ (k^2+1).primeFactors := by simp [hp]
  obtain ⟨pp,⟨d,hd⟩,hne⟩ := Nat.mem_primeFactors.mp hv
  rw [mul_comm] at hd
  have ht := Nat.totient_mul_prod_primeFactors (k^2+1)
  simp only [hp,Finset.prod_singleton] at ht
  have hu : 0 < p-1 := by have := pp.two_le; omega
  obtain ⟨_,hdle,hkp⟩ := strip_factor hk hd ht h hu
  have hdk := Nat.le_of_dvd hu hkp
  have hd1 : d = 1 := by
    by_contra hn
    obtain ⟨r,pr,dv⟩ := Nat.exists_prime_and_dvd hn
    have hr : r ∈ (k^2+1).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨pr, hd ▸ dvd_mul_of_dvd_left dv _,hne⟩
    rw [hp,Finset.mem_singleton] at hr
    have hd0 := Nat.pos_of_mul_pos_right (show 0 < d*p by rw [← hd]; omega)
    have := Nat.le_of_dvd hd0 dv
    omega
  rw [hd,hd1,one_mul]
  exact pp

theorem only_repeated {k p q d : ℕ} (pp : 1 < p) (pq : 1 < q)
    (hn : k^2+1 = d*(p*q)) (hd : d ≠ 1)
    (hf : ∀ r : ℕ, r.Prime → r ∣ d → r = p) (hs : k ∣ (p-1)*(q-1)) : k = 32 := by
  have h0 : d ≠ 0 := by rintro rfl; simp at hn
  obtain ⟨a,ha⟩ : ∃ a, d = p^a :=
    ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd h0 (fun {r} => hf r)⟩
  have hpos : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp [ha] at hd)
  rw [ha,← mul_assoc,← pow_succ] at hn
  exact (norm_classification pp pq (by omega) hn hs).1

/-- Sharp cubic bound in the case of at most two prime divisors. The unique
repeated-factor exception is certified by the product classification. -/
theorem totient_gap {k : ℕ} (hk : 0 < k) (hdv : k ∣ (k^2+1).totient)
    (h : (k^2+1).primeFactors.card ≤ 2) :
    k = 32 ∨ (Squarefree (k^2+1) ∧ (k^2-(k^2+1).totient)^3 ≤ k^4) := by
  have hpos : 0 < (k^2+1).primeFactors.card := by
    by_contra! h'
    have := Nat.primeFactors_eq_empty.mp (Finset.card_eq_zero.mp (by omega : (k^2+1).primeFactors.card = 0))
    rcases this with hh|hh <;> nlinarith
  by_cases htwo : (k^2+1).primeFactors.card = 2
  swap
  · obtain ⟨p,hp⟩ := Finset.card_eq_one.mp (by omega : (k^2+1).primeFactors.card = 1)
    have hn := single_prime hk hp hdv
    right
    exact ⟨(Nat.prime_iff.mp hn).squarefree, by simp [Nat.totient_prime hn]⟩
  obtain ⟨p,q,hpq,hF⟩ := Finset.card_eq_two.mp htwo
  obtain ⟨pp,hp,_⟩ := Nat.mem_primeFactors.mp (show p ∈ (k^2+1).primeFactors by simp [hF])
  obtain ⟨pq,hq,_⟩ := Nat.mem_primeFactors.mp (show q ∈ (k^2+1).primeFactors by simp [hF])
  have hc := (Nat.coprime_primes pp pq).mpr hpq
  obtain ⟨d,hd⟩ := hc.mul_dvd_of_dvd_of_dvd hp hq
  rw [mul_comm] at hd
  have ht := Nat.totient_mul_prod_primeFactors (k^2+1)
  simp only [hF,Finset.prod_pair hpq] at ht
  have hp1 := pp.one_lt
  have hq1 := pq.one_lt
  obtain ⟨he,hle,hkp⟩ := strip_factor hk hd ht hdv
    (Nat.mul_pos (by omega) (by omega))
  by_cases hd1 : d = 1
  · rw [hd1,one_mul] at hd he
    right
    constructor
    · rw [hd,Nat.squarefree_mul hc]
      exact ⟨(Nat.prime_iff.mp pp).squarefree,(Nat.prime_iff.mp pq).squarefree⟩
    have hh : (p-1)*(q-1) + ((p-1)+(q-1)) = k^2 := by
      zify [hp1.le,hq1.le] at hd ⊢
      nlinarith only [hd]
    rw [he,show k^2-(p-1)*(q-1) = (p-1)+(q-1) by omega]
    exact linear_case hp1 hq1 hd hkp
  left
  have hdiv : ∀ r : ℕ, r.Prime → r ∣ d → r = p ∨ r = q := by
    intro r hr hrd
    have hv := Nat.mem_primeFactors.mpr
      ⟨hr,show r ∣ k^2+1 by rw [hd];exact dvd_mul_of_dvd_left hrd _, by omega⟩
    simpa [hF] using hv
  by_cases hp' : p ∣ d
  · have hq' : ¬ q ∣ d := by
      intro hq'
      have hd0 : 0 < d := Nat.pos_of_mul_pos_right (by rw [← hd];omega : 0 < d*(p*q))
      have hh := (Nat.le_of_dvd hd0 (hc.mul_dvd_of_dvd_of_dvd hp' hq')).trans hle
      have := Nat.mul_le_mul hle hh
      rw [← hd,← sq] at this
      omega
    exact only_repeated hp1 hq1 hd hd1
      (fun r hr hv => (hdiv r hr hv).resolve_right fun h' => hq' (h' ▸ hv)) hkp
  rw [mul_comm p q] at hd
  rw [mul_comm (p-1) (q-1)] at hkp
  exact only_repeated hq1 hp1 hd hd1
    (fun r hr hv => (hdiv r hr hv).resolve_left fun h' => hp' (h' ▸ hv)) hkp

end QuadraticRigidity

theorem Conjectures.Oeis.A067720QuadraticRigidity : (by
  classical
  exact
    (∀ k p q a : ℕ, 0 < k → 1 < p → 1 < q → 1 ≤ a →
      k^2 + 1 = p^a * q → k ∣ (p-1)*(q-1) →
      (a = 1 ∧ ((p-1)+(q-1))^3 ≤ k^4) ∨
        (k = 32 ∧ p = 5 ∧ q = 41 ∧ a = 2)) ∧
    (∀ k : ℕ, 0 < k → k ∣ (k^2+1).totient → (k^2+1).primeFactors.card ≤ 2 →
      k = 32 ∨ (Squarefree (k^2+1) ∧ (k^2-(k^2+1).totient)^3 ≤ k^4))) := by
  constructor
  · intro k p q a _ hp hq ha hn hd
    by_cases h : a = 1
    · subst a
      rw [pow_one] at hn
      exact Or.inl ⟨rfl, QuadraticRigidity.linear_case hp hq hn hd⟩
    exact Or.inr (QuadraticRigidity.norm_classification hp hq (by omega) hn hd)
  · intro k hk hv hs
    exact QuadraticRigidity.totient_gap hk hv hs
