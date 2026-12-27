import Conjectures.GaussianBeal.FourthSum.SieveDefs

namespace G4S.Scan

structure Witness (r : Nat) (a b d e : GaussianInt) : Prop where
  bd : d.norm.natAbs^r < 2^64
  be : e.norm.natAbs^r < 2^64
  dd : d.norm.natAbs % 2 = 1
  an : a ≠ 0
  bn : b ≠ 0
  ha : a^2 = 2*(d^r+e^r)
  hb : b^2 = 2*I*(e^r-d^r)

variable {r : Nat} {a b d e : GaussianInt}

theorem flip (w : Witness r a b d e) :
    Witness r (star a) (I * star b) (star d) (star e) := by
  refine ⟨by rw [Zsqrtd.norm_conj]; exact w.bd, by rw [Zsqrtd.norm_conj]; exact w.be,
    by rw [Zsqrtd.norm_conj]; exact w.dd, by simpa using w.an,
    mul_ne_zero ineg (by simpa using w.bn), ?_, ?_⟩
  · simpa only [star_add,star_mul,star_pow,star_ofNat,mul_comm,mul_left_comm,mul_assoc]
      using congrArg star w.ha
  · have h := congrArg star w.hb
    simp only [star_mul,star_pow,star_ofNat,star_sub,show star I = -I by decide] at h
    rw [mul_pow, isq, h]
    ring

theorem rot (ho : Odd r) (w : Witness r a b d e) :
    ∃ A B : GaussianInt, Witness r A B (I*d) (-I*e) := by
  obtain ⟨u, hu, un⟩ : ∃ u : GaussianInt, u^2 = I * I^r ∧ u ≠ 0 := by
    obtain ⟨k,hk⟩ := ho
    refine ⟨I^(k+1), ?_, pow_ne_zero _ ineg⟩
    rw [← pow_mul, ← pow_succ', show (k+1)*2=r+1 by omega]
  refine ⟨u*b, I*u*a, ?_, ?_, ?_, mul_ne_zero un w.bn, mul_ne_zero (mul_ne_zero ineg un) w.an,
    ?_, ?_⟩
  · simpa only [Zsqrtd.norm_mul, Int.natAbs_mul, show I.norm.natAbs = 1 by decide,
      one_mul] using w.bd
  · simpa only [Zsqrtd.norm_mul, Int.natAbs_mul, show (-I).norm.natAbs = 1 by decide,
      one_mul] using w.be
  · simpa only [Zsqrtd.norm_mul, Int.natAbs_mul, show I.norm.natAbs = 1 by decide,
      one_mul] using w.dd
  · rw [mul_pow, hu, w.hb, mul_pow I d, mul_pow (-I) e, ho.neg_pow]
    calc
      _ = 2 * I^2 * I^r * (e^r-d^r) := by ring
      _ = _ := by rw [isq]; ring
  · rw [mul_pow, mul_pow I u, hu, isq, w.ha, mul_pow I d, mul_pow (-I) e, ho.neg_pow]
    ring

theorem sector (ho : Odd r) (w : Witness r a b d e) :
    ∃ A B D E : GaussianInt, Witness r A B D E ∧ 0 ≤ D.im ∧ D.im ≤ D.re := by
  obtain ⟨a1,b1,w1⟩ := rot ho w
  obtain ⟨a2,b2,w2⟩ := rot ho w1
  obtain ⟨a3,b3,w3⟩ := rot ho w2
  have q : (0 ≤ d.im ∧ d.im ≤ d.re) ∨
      (0 ≤ -d.im ∧ -d.im ≤ d.re) ∨ (0 ≤ -d.im ∧ -d.im ≤ -d.re) ∨
      (0 ≤ d.im ∧ d.im ≤ -d.re) ∨ (0 ≤ -d.re ∧ -d.re ≤ d.im) ∨
      (0 ≤ -d.re ∧ -d.re ≤ -d.im) ∨ (0 ≤ d.re ∧ d.re ≤ -d.im) ∨
      (0 ≤ d.re ∧ d.re ≤ d.im) := by omega
  rcases q with h|h|h|h|h|h|h|h
  · exact ⟨_,_,_,_,w,h⟩
  · exact ⟨_,_,_,_,flip w,h⟩
  · refine ⟨_,_,_,_,w2,?_⟩
    simpa [I] using h
  · refine ⟨_,_,_,_,flip w2,?_⟩
    simpa [I] using h
  · refine ⟨_,_,_,_,w3,?_⟩
    simpa [I] using h
  · refine ⟨_,_,_,_,flip w1,?_⟩
    simpa [I] using h
  · refine ⟨_,_,_,_,w1,?_⟩
    simpa [I] using h
  · refine ⟨_,_,_,_,flip w3,?_⟩
    simpa [I] using h

theorem exclude {x y s : Nat} (hr : 5 ≤ r) (ho : Odd r) (w : Witness r a b d e)
    (hx : d.re = x) (hy : d.im = y) (hxy : y ≤ x)
    (h : test r x y s = true) : False := by
  have be : e.norm.natAbs ≤ 7224 := by
    by_contra! hge
    have : 2^64 ≤ e.norm.natAbs^r := (show 2^64 ≤ (7225:Nat)^5 by decide).trans
      ((Nat.pow_le_pow_left hge 5).trans (Nat.pow_le_pow_right (by omega) hr))
    exact Nat.not_lt_of_le this w.be
  have hx84 : x ≤ 84 := by
    by_contra! hlo
    have hh := w.bd
    rw [GaussianInt.natAbs_norm_eq, hx, hy] at hh
    simp only [Int.natAbs_natCast] at hh
    have h1 : (85 * 85 : Nat) ≤ x*x+y*y := (Nat.mul_le_mul hlo hlo).trans (by omega)
    have h2 : 2^64 ≤ (x*x+y*y)^r :=
      (show 2^64 ≤ (85*85:Nat)^5 by decide).trans
        ((Nat.pow_le_pow_left h1 5).trans (Nat.pow_le_pow_right (by omega) hr))
    omega
  obtain ⟨hr1,hr2,hi1,hi2⟩ := b_box be
  have hbit := sieve_bit gatesOK hx hy w.ha w.hb hr1 hr2 hi1 hi2 ((s >>> (5*y)) % 32)
  rw [test, beq_iff_eq] at h
  have hex : (extra x y).testBit ((e.im+84).toNat*480+100+(e.re+84).toNat) = true := by
    have hh := congrArg (fun q : Nat => q.testBit ((e.im+84).toNat*480+100+(e.re+84).toNat)) h
    simp only [Nat.testBit_or, hbit, Bool.true_or] at hh
    exact hh.symm
  simp only [extra,Nat.testBit_or,Bool.or_eq_true,Nat.shiftLeft_eq,Nat.one_mul,
    Nat.testBit_two_pow, decide_eq_true_eq] at hex
  rcases hex with hp|hn
  · have he : e = d := by
      apply Zsqrtd.ext
      · omega
      · omega
    have H := w.hb
    rw [he, sub_self, mul_zero] at H
    exact pow_ne_zero 2 w.bn H
  · have he : e = -d := by
      apply Zsqrtd.ext
      · change e.re = -d.re
        omega
      · change e.im = -d.im
        omega
    have H := w.ha
    rw [he, ho.neg_pow, add_neg_cancel, mul_zero] at H
    exact pow_ne_zero 2 w.an H

end G4S.Scan
