import Conjectures.GaussianBeal.CubesSeven.SieveDefs

namespace CubesSeven.Scan

theorem normPow (z : GaussianInt) (n : Nat) :
    (z^n).norm.natAbs = z.norm.natAbs^n := by
  have he : (z^n).norm = z.norm^n := map_pow Zsqrtd.normMonoidHom z n
  rw [he, Int.natAbs_pow]

theorem cube_int (z : ℤ) : ∃ q : ℤ, z^3 = z+3*q := by
  have h : (3:ℤ) ∣ (z-1)*z*(z+1) := by
    rcases (show (3:ℤ) ∣ z-1 ∨ (3:ℤ) ∣ z ∨ (3:ℤ) ∣ z+1 by omega) with h|h|h
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _
    · exact dvd_mul_of_dvd_right h _
  obtain ⟨q,hq⟩ := h
  exact ⟨q,by rw [← hq]; ring⟩

theorem cube_mod (z : GaussianInt) : ∃ q : GaussianInt, z^3 = star z + 3*q := by
  obtain ⟨a,ha⟩ := cube_int z.re
  obtain ⟨b,hb⟩ := cube_int z.im
  refine ⟨⟨a-z.re*z.im^2,z.re^2*z.im-b⟩,?_⟩
  rw [show z^3 = z*z*z by ring]
  apply Zsqrtd.ext <;>
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_add, Zsqrtd.im_add,
      Zsqrtd.re_star, Zsqrtd.im_star, show (3:GaussianInt).re = 3 by decide,
      show (3:GaussianInt).im = 0 by decide] <;>
    linarith

theorem seven_twice (z : GaussianInt) : ∃ q : GaussianInt, (z^7)^7 = z + 3*q := by
  obtain ⟨a,ha⟩ := cube_mod z
  obtain ⟨b,hb⟩ := cube_mod (star z)
  rw [star_star] at hb
  have h9 : z^9 = z+3*(b+a*(z^6+z^3*star z+(star z)^2)) := by
    calc
      _ = (star z)^3+(z^3-star z)*(z^6+z^3*star z+(star z)^2) := by ring
      _ = _ := by rw [hb,ha]; ring
  let s := z^40+z^32+z^24+z^16+z^8+1
  refine ⟨(b+a*(z^6+z^3*star z+(star z)^2))*s,?_⟩
  calc
    _ = z+(z^9-z)*s := by unfold s; ring
    _ = _ := by rw [h9]; ring

theorem aligned {a b d e : GaussianInt}
    (hd : a+b = d^7) (he : a^2-a*b+b^2 = e^7) :
    ∃ q : GaussianInt, e = d^2 + 3*q := by
  obtain ⟨u,hu⟩ := seven_twice (d^2)
  obtain ⟨v,hv⟩ := seven_twice e
  have h : e^7 - (d^2)^7 = -3*a*b := by
    rw [← he, ← pow_mul, Nat.mul_comm 2 7, pow_mul, ← hd]
    ring
  let sum := fun x y : GaussianInt =>
    x^6+x^5*y+x^4*y^2+x^3*y^3+x^2*y^4+x*y^5+y^6
  have hs (x y : GaussianInt) : x^7-y^7=(x-y)*sum x y := by unfold sum; ring
  refine ⟨u-v-a*b*sum (e^7) ((d^2)^7), ?_⟩
  calc
    _ = d^2 + ((e^7)^7-((d^2)^7)^7) + 3*(u-v) := by rw [hu,hv]; ring
    _ = _ := by rw [hs (e^7),h]; ring

structure Witness (r k : Nat) (d e t : GaussianInt) : Prop where
  bd : d.norm.natAbs^r < 2^82
  be : e.norm.natAbs^r < 2^154
  dn : d ≠ 0
  eqn : t^2 + 3*d^(2*r) = 12*27^k*e^r
  exc : k = 0 → e ≠ d^2
  mod3 : k = 0 → ∃ v : GaussianInt, e = d^2 + 3*v
  mul3 : k = 1 → (3:GaussianInt) ∣ d

variable {r k : Nat} {d e t : GaussianInt}

theorem flip (w : Witness r k d e t) :
    Witness r k (star d) (star e) (star t) := by
  refine ⟨by rw [Zsqrtd.norm_conj]; exact w.bd, by rw [Zsqrtd.norm_conj]; exact w.be,
    by simpa using w.dn, ?_, ?_, ?_, ?_⟩
  · simpa only [star_add,star_mul,star_pow,star_ofNat,mul_comm,mul_left_comm,mul_assoc]
      using congrArg star w.eqn
  · intro hk H
    apply w.exc hk
    simpa using congrArg star H
  · intro hk
    obtain ⟨v,hv⟩ := w.mod3 hk
    refine ⟨star v, ?_⟩
    simpa only [star_add,star_pow,star_mul,star_ofNat,mul_comm] using congrArg star hv
  · intro hk
    obtain ⟨v,hv⟩ := w.mul3 hk
    exact ⟨star v, by rw [hv, star_mul, star_ofNat, mul_comm]⟩

theorem rotate (w : Witness r k d e t) (u : GaussianInt) (hu : u.norm.natAbs = 1) :
    Witness r k (u*d) (u^2*e) (u^r*t) := by
  have un : u ≠ 0 := by
    rintro rfl
    exact absurd hu (by decide)
  refine ⟨?_, ?_, mul_ne_zero un w.dn, ?_, ?_, ?_, ?_⟩
  · simpa only [Zsqrtd.norm_mul, Int.natAbs_mul, hu, one_mul] using w.bd
  · simpa only [Zsqrtd.norm_mul, Int.natAbs_mul, normPow, hu, one_pow, one_mul] using w.be
  · calc
      _ = u^(2*r) * (t^2 + 3*d^(2*r)) := by ring
      _ = _ := by rw [w.eqn]; ring
  · intro hk H
    rw [mul_pow] at H
    exact w.exc hk (mul_left_cancel₀ (pow_ne_zero 2 un) H)
  · intro hk
    obtain ⟨v,hv⟩ := w.mod3 hk
    exact ⟨u^2*v, by rw [hv]; ring⟩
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

theorem exclude {x y A B s : Nat} (w : Witness 7 k d e t)
    (hx : d.re = x) (hy : d.im = y) (hxy : y ≤ x)
    (hA : A < 3) (hB : B < 3) (hf : e.re = 3*(e.re / 3) + A)
    (hg : e.im = 3*(e.im / 3) + B)
    (h : test k x y A B s = true) : False := by
  have be : e.norm.natAbs ≤ 4194304 := by
    by_contra! hge
    have : 2^154 ≤ e.norm.natAbs^7 := (show 2^154 ≤ (4194305:Nat)^7 by decide).trans
      (Nat.pow_le_pow_left hge 7)
    exact Nat.not_lt_of_le this w.be
  obtain ⟨hr1,hr2,hi1,hi2⟩ := b_box be
  let f : GaussianInt := ⟨e.re/3,e.im/3⟩
  have hbit := sieve_bit (f := f) gatesOK hx hy hf hg w.eqn
    (by change -684 ≤ e.re/3; omega) (by change e.re/3 ≤ 684; omega)
    (by change -684 ≤ e.im/3; omega) (by change e.im/3 ≤ 684; omega)
    ((s >>> (6*(if k=0 then y else 9*y+A+3*B))) % 64)
  rw [test, beq_iff_eq] at h
  rw [h, extra] at hbit
  split at hbit
  next hp =>
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at hbit
    have hsq : y*y ≤ x*x := Nat.mul_le_mul hxy hxy
    obtain ⟨v,hv⟩ := w.mod3 hp.1
    have hr : e.re = ((x*x:Nat):ℤ) - ((y*y:Nat):ℤ) + 3*v.re := by
      rw [hv, sq, Zsqrtd.re_add, Zsqrtd.re_mul, Zsqrtd.re_mul, hx, hy,
        show (3:GaussianInt).re = 3 by decide, show (3:GaussianInt).im = 0 by decide]
      push_cast
      ring
    have hi : e.im = (2*x*y:Nat) + 3*v.im := by
      rw [hv, sq, Zsqrtd.im_add, Zsqrtd.im_mul, Zsqrtd.im_mul, hx, hy,
        show (3:GaussianInt).re = 3 by decide, show (3:GaussianInt).im = 0 by decide]
      push_cast
      ring
    have hfr : f.re = e.re/3 := rfl
    have hfi : f.im = e.im/3 := rfl
    have hz : v = 0 := by
      apply Zsqrtd.ext
      · change v.re = 0
        omega
      · change v.im = 0
        omega
    apply w.exc hp.1
    rw [hv, hz, mul_zero, add_zero]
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

end CubesSeven.Scan
