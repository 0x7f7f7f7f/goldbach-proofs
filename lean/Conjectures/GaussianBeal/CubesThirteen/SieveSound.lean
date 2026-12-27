import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

theorem normPow (z : GaussianInt) (n : Nat) :
    (z^n).norm.natAbs = z.norm.natAbs^n := by
  have he : (z^n).norm = z.norm^n := map_pow Zsqrtd.normMonoidHom z n
  rw [he, Int.natAbs_pow]

structure Witness (r k : Nat) (d e t : GaussianInt) : Prop where
  bd : d.norm.natAbs^r < 2^138
  be : e.norm.natAbs^r < 2^264
  dn : d ≠ 0
  eqn : t^2 + 3*d^(2*r) = 12*27^k*e^r
  exc : k = 0 → e ≠ d^2
  mul3 : k = 1 → (3:GaussianInt) ∣ d

variable {r k : Nat} {d e t : GaussianInt}

theorem flip (w : Witness r k d e t) :
    Witness r k (star d) (star e) (star t) := by
  refine ⟨by rw [Zsqrtd.norm_conj]; exact w.bd, by rw [Zsqrtd.norm_conj]; exact w.be,
    by simpa using w.dn, ?_, ?_, ?_⟩
  · simpa only [star_add,star_mul,star_pow,star_ofNat,mul_comm,mul_left_comm,mul_assoc]
      using congrArg star w.eqn
  · intro hk H
    apply w.exc hk
    simpa using congrArg star H
  · intro hk
    obtain ⟨v,hv⟩ := w.mul3 hk
    exact ⟨star v, by rw [hv, star_mul, star_ofNat, mul_comm]⟩

theorem rotate (w : Witness r k d e t) (u : GaussianInt) (hu : u.norm.natAbs = 1) :
    Witness r k (u*d) (u^2*e) (u^r*t) := by
  have un : u ≠ 0 := by
    rintro rfl
    exact absurd hu (by decide)
  refine ⟨?_, ?_, mul_ne_zero un w.dn, ?_, ?_, ?_⟩
  · simpa only [Zsqrtd.norm_mul, Int.natAbs_mul, hu, one_mul] using w.bd
  · simpa only [Zsqrtd.norm_mul, Int.natAbs_mul, normPow, hu, one_pow, one_mul] using w.be
  · calc
      _ = u^(2*r) * (t^2 + 3*d^(2*r)) := by ring
      _ = _ := by rw [w.eqn]; ring
  · intro hk H
    rw [mul_pow] at H
    exact w.exc hk (mul_left_cancel₀ (pow_ne_zero 2 un) H)
  · intro hk
    exact dvd_mul_of_dvd_right (w.mul3 hk) _

theorem sector (w : Witness r k d e t) :
    ∃ D E T : GaussianInt, Witness r k D E T ∧ 0 ≤ D.im ∧ D.im ≤ D.re := by
  rcases d with ⟨x,y⟩
  have q : (0 ≤ y ∧ y ≤ x) ∨
      (0 ≤ -y ∧ -y ≤ x) ∨ (0 ≤ -y ∧ -y ≤ -x) ∨
      (0 ≤ y ∧ y ≤ -x) ∨ (0 ≤ -x ∧ -x ≤ y) ∨
      (0 ≤ -x ∧ -x ≤ -y) ∨ (0 ≤ x ∧ x ≤ -y) ∨
      (0 ≤ x ∧ x ≤ y) := by omega
  rcases q with h|h|h|h|h|h|h|h
  · exact ⟨_,_,_,w,h⟩
  · exact ⟨_,_,_,flip w,h⟩
  · refine ⟨_,_,_,rotate w (-1) (by decide), ?_⟩
    simpa using h
  · refine ⟨_,_,_,rotate (flip w) (-1) (by decide), ?_⟩
    simpa using h
  · refine ⟨_,_,_,rotate w ⟨0,-1⟩ (by decide), ?_⟩
    simpa using h
  · refine ⟨_,_,_,rotate (flip w) ⟨0,-1⟩ (by decide), ?_⟩
    simpa using h
  · refine ⟨_,_,_,rotate w ⟨0,1⟩ (by decide), ?_⟩
    simpa using h
  · refine ⟨_,_,_,rotate (flip w) ⟨0,1⟩ (by decide), ?_⟩
    simpa using h

theorem exclude {x y s : Nat} (hr : 13 ≤ r) (w : Witness r k d e t)
    (hx : d.re = x) (hy : d.im = y) (hxy : y ≤ x)
    (h : test r k x y s = true) : False := by
  have be : e.norm.natAbs ≤ 1299600 := by
    by_contra! hge
    have : 2^264 ≤ e.norm.natAbs^r := (show 2^264 ≤ (1299601:Nat)^13 by decide).trans
      ((Nat.pow_le_pow_left hge 13).trans (Nat.pow_le_pow_right (by omega) hr))
    exact Nat.not_lt_of_le this w.be
  obtain ⟨hr1,hr2,hi1,hi2⟩ := b_box be
  have hbit := sieve_bit gatesOK hx hy w.eqn hr1 hr2 hi1 hi2 ((s >>> (6*y)) % 64)
  rw [test, beq_iff_eq] at h
  rw [h, extra] at hbit
  split at hbit
  next hp =>
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at hbit
    have hsq : y*y ≤ x*x := Nat.mul_le_mul hxy hxy
    have re : e.re + 1140 = (x:ℤ)*x+1140-(y:ℤ)*y := by
      have hidx : (e.re+1140).toNat = x*x+1140-y*y := by omega
      have heq : (e.re+1140).toNat + y*y = x*x+1140 := by omega
      have heq' : (((e.re+1140).toNat:ℤ))+(y:ℤ)*y = (x:ℤ)*x+1140 := by exact_mod_cast heq
      omega
    have im : e.im = 2*(x:ℤ)*y := by
      have heq : (e.im+1140).toNat = 2*x*y+1140 := by omega
      have heq' : (((e.im+1140).toNat:ℤ)) = 2*(x:ℤ)*y+1140 := by exact_mod_cast heq
      omega
    apply w.exc hp.1
    apply Zsqrtd.ext
    · rw [sq, Zsqrtd.re_mul, hx, hy]
      linarith
    · rw [sq, Zsqrtd.im_mul, hx, hy, im]
      ring
  next => simp at hbit

theorem divisible {x y : Nat} (hx : d.re = x) (hy : d.im = y)
    (h3 : (3:GaussianInt) ∣ d) : x % 3 = 0 ∧ y % 3 = 0 := by
  obtain ⟨z,hz⟩ := h3
  rw [hz, Zsqrtd.re_mul, show (3:GaussianInt).re = 3 by decide,
    show (3:GaussianInt).im = 0 by decide] at hx
  rw [hz, Zsqrtd.im_mul, show (3:GaussianInt).re = 3 by decide,
    show (3:GaussianInt).im = 0 by decide] at hy
  simp only [mul_zero,zero_mul,add_zero] at hx hy
  omega

end CubesThirteen.Scan
