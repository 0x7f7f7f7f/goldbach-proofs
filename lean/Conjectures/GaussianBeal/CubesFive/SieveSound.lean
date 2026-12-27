import Conjectures.GaussianBeal.CubesFive.SieveDefs

namespace CubesFive.Scan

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

theorem five_twice (z : GaussianInt) : ∃ q : GaussianInt, (z^5)^5 = z + 3*q := by
  obtain ⟨a,ha⟩ := cube_mod z
  obtain ⟨b,hb⟩ := cube_mod (star z)
  rw [star_star] at hb
  have h9 : z^9 = z+3*(b+a*(z^6+z^3*star z+(star z)^2)) := by
    calc
      _ = (star z)^3+(z^3-star z)*(z^6+z^3*star z+(star z)^2) := by ring
      _ = _ := by rw [hb,ha]; ring
  let s := z^16+z^8+1
  refine ⟨(b+a*(z^6+z^3*star z+(star z)^2))*s,?_⟩
  calc
    _ = z+(z^9-z)*s := by unfold s; ring
    _ = _ := by rw [h9]; ring

theorem aligned {a b d e : GaussianInt}
    (hd : a+b = d^5) (he : a^2-a*b+b^2 = e^5) :
    ∃ q : GaussianInt, e = d^2 + 3*q := by
  obtain ⟨u,hu⟩ := five_twice (d^2)
  obtain ⟨v,hv⟩ := five_twice e
  have h : e^5 - (d^2)^5 = -3*a*b := by
    rw [← he, ← pow_mul, Nat.mul_comm 2 5, pow_mul, ← hd]
    ring
  let sum := fun x y : GaussianInt =>
    x^4+x^3*y+x^2*y^2+x*y^3+y^4
  have hs (x y : GaussianInt) : x^5-y^5=(x-y)*sum x y := by unfold sum; ring
  refine ⟨u-v-a*b*sum (e^5) ((d^2)^5), ?_⟩
  calc
    _ = d^2 + ((e^5)^5-((d^2)^5)^5) + 3*(u-v) := by rw [hu,hv]; ring
    _ = _ := by rw [hs (e^5),h]; ring

theorem axis {a b d e : GaussianInt}
    (hd : 3*(a+b) = d^5) (he : a^2-a*b+b^2 = 3*e^5) (h3 : (3:GaussianInt) ∣ d) :
    ∃ z q : GaussianInt, e = z^2 + 3*q := by
  obtain ⟨m,hm⟩ := h3
  let n := 27*m^5
  have hh : a+b = 3*n := by
    apply mul_left_cancel₀ (by decide : (3:GaussianInt) ≠ 0)
    rw [hd,hm]
    unfold n
    ring
  have hb : b = 3*n-a := by rw [← hh]; ring
  have h : e^5-a^2 = 3*(n^2-a*n) := by
    apply mul_left_cancel₀ (by decide : (3:GaussianInt) ≠ 0)
    rw [mul_sub,← he,hb]
    ring
  obtain ⟨aa,ha⟩ := cube_mod a
  obtain ⟨bb,hb'⟩ := cube_mod (star a)
  rw [star_star] at hb'
  let u := bb+aa*(a^6+a^3*star a+(star a)^2)
  have h9 : a^9 = a+3*u := by
    calc
      _ = (star a)^3+(a^3-star a)*(a^6+a^3*star a+(star a)^2) := by ring
      _ = _ := by unfold u; rw [hb',ha]; ring
  obtain ⟨v,hv⟩ := five_twice e
  let sum := fun x y : GaussianInt => x^4+x^3*y+x^2*y^2+x*y^3+y^4
  have hs (x y : GaussianInt) : x^5-y^5=(x-y)*sum x y := by unfold sum; ring
  refine ⟨a, a*u-v+(n^2-a*n)*sum (e^5) (a^2), ?_⟩
  calc
    _ = (e^5)^5-(a^2)^5 + a*a^9-3*v := by rw [hv]; ring
    _ = _ := by rw [hs (e^5),h,h9]; ring

theorem coords {e z q : GaussianInt} (he : e = z^2 + 3*q) :
    (e.re % 3).toNat = 0 ∨ (e.im % 3).toNat = 0 := by
  have h1 : e.re = (z.re-z.im)*(z.re+z.im)+3*q.re := by
    rw [he,sq,Zsqrtd.re_add,Zsqrtd.re_mul,Zsqrtd.re_mul,
      show (3:GaussianInt).re = 3 by decide,show (3:GaussianInt).im = 0 by decide]
    ring
  have h2 : e.im = 2*(z.re*z.im)+3*q.im := by
    rw [he,sq,Zsqrtd.im_add,Zsqrtd.im_mul,Zsqrtd.im_mul,
      show (3:GaussianInt).re = 3 by decide,show (3:GaussianInt).im = 0 by decide]
    ring
  have cases3 (n : ℤ) : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases (show (3:ℤ) ∣ z.re ∨ (3:ℤ) ∣ z.im ∨ (3:ℤ) ∣ z.re-z.im ∨
      (3:ℤ) ∣ z.re+z.im by
        rcases cases3 z.re with h|h|h <;> rcases cases3 z.im with j|j|j <;> omega) with a|a|a|a
  · have hh := dvd_mul_of_dvd_left a z.im
    right; omega
  · have hh := dvd_mul_of_dvd_right a z.re
    right; omega
  · have hh := dvd_mul_of_dvd_left a (z.re+z.im)
    left; omega
  · have hh := dvd_mul_of_dvd_right a (z.re-z.im)
    left; omega

theorem odd_coordinate {e : GaussianInt} (h : ¬ 2 ∣ e.norm.natAbs) :
    (e.re + e.im) % 2 = 1 := by
  have ee (x : ℤ) : (2:ℤ) ∣ x*x-x := by
    rw [show x*x-x = x*(x-1) by ring]
    rcases (show (2:ℤ) ∣ x ∨ (2:ℤ) ∣ x-1 by omega) with hx|hx
    · exact dvd_mul_of_dvd_left hx _
    · exact dvd_mul_of_dvd_right hx _
  have h1 := ee e.re
  have h2 := ee e.im
  have h3 : e.norm = e.re*e.re+e.im*e.im := by rw [Zsqrtd.norm_def]; ring
  omega

theorem projected (s : Nat) (z : GaussianInt) :
    ∃ q : ℤ, z.re + (s:ℤ)*z.im = ((val 25 s z % 5 : Nat) : ℤ) + 5*q := by
  let u := z.re+(s:ℤ)*z.im
  have hu : 0 ≤ u % 25 := Int.emod_nonneg _ (by decide)
  have hr : ((val 25 s z:Nat):ℤ) = u % 25 := Int.toNat_of_nonneg hu
  refine ⟨5*(u/25)+((val 25 s z)/5:Nat),?_⟩
  have hm := Int.emod_add_mul_ediv u 25
  change u = _
  omega

theorem offsets {e : GaussianInt} (be : e.norm.natAbs ≤ 134217728)
    (ho : ¬ 2 ∣ e.norm.natAbs)
    {u v : Nat} (hu : (e.re % 3).toNat = u) (hv : (e.im % 3).toNat = v) :
    let i := val 25 7 e % 5
    let j := val 25 18 e % 5
    let B := stepI v i j
    let A := liftR (stepR u i j) B
    ∃ f : GaussianInt, e.re = 15*(f.re-f.im)+A ∧ e.im = 15*(f.re+f.im)+B ∧
      -549 ≤ f.re ∧ f.re ≤ 549 ∧ -549 ≤ f.im ∧ f.im ≤ 549 := by
  intro i j B A
  obtain ⟨r,hr⟩ := projected 7 e
  obtain ⟨s,hs⟩ := projected 18 e
  change e.re + 7*e.im = (i:ℤ)+5*r at hr
  change e.re + 18*e.im = (j:ℤ)+5*s at hs
  let a := stepR u i j
  have h1 : ((10*u+18*(i+j))/15)*15+a = 10*u+18*(i+j) := by
    unfold a stepR; omega
  have h2 : ((10*v+6*(4*i+j))/15)*15+B = 10*v+6*(4*i+j) := by
    unfold B stepI; omega
  have ha : a < 15 := Nat.mod_lt _ (by decide)
  have hB : B < 15 := Nat.mod_lt _ (by decide)
  have hA : A < 30 := by change a+15*((a+B+1) % 2) < 30; omega
  have p : ∃ q : ℤ, e.re = (A:ℤ)+15*q := by
    refine ⟨-3*e.re - 30*e.im + 2*(e.re/3)+6*(r+s) +
      (((10*u+18*(i+j))/15:Nat):ℤ) - (((a+B+1) % 2:Nat):ℤ), ?_⟩
    change e.re = ((a + 15*((a+B+1) % 2):Nat):ℤ) + _
    omega
  have q : ∃ w : ℤ, e.im = (B:ℤ)+15*w := by
    refine ⟨-2*e.re - 19*e.im + 2*(e.im/3)+2*(4*r+s) +
      (((10*v+6*(4*i+j))/15:Nat):ℤ), ?_⟩
    omega
  obtain ⟨x,hx⟩ := p
  obtain ⟨y,hy⟩ := q
  have hp := odd_coordinate ho
  have hpar : (x+y) % 2 = 0 := by
    have hh : (A+B) % 2 = 1 := by change (a+15*((a+B+1) % 2)+B) % 2 = 1; omega
    omega
  have hnr : e.norm = e.re * e.re + e.im * e.im := by rw [Zsqrtd.norm_def]; ring
  have H : e.re*e.re + e.im*e.im ≤ 134217728 := by omega
  have hl : (e.re+e.im)^2 ≤ 268435456 := by nlinarith [sq_nonneg (e.re-e.im)]
  have hm : (e.im-e.re)^2 ≤ 268435456 := by nlinarith [sq_nonneg (e.re+e.im)]
  have coord (n : ℤ) (hn : n^2 ≤ 268435456) : -16384 ≤ n ∧ n ≤ 16384 := by
    constructor <;> nlinarith
  have l := coord _ hl
  have m := coord _ hm
  refine ⟨⟨(x+y)/2,(y-x)/2⟩,?_⟩
  change e.re = 15*((x+y)/2-(y-x)/2)+A ∧ e.im = 15*((x+y)/2+(y-x)/2)+B ∧
    -549 ≤ (x+y)/2 ∧ (x+y)/2 ≤ 549 ∧ -549 ≤ (y-x)/2 ∧ (y-x)/2 ≤ 549
  omega

structure Witness (r k : Nat) (d e t : GaussianInt) : Prop where
  bd : d.norm.natAbs^r < 2^(if k=0 then 68 else 64)
  be : e.norm.natAbs^r < 2^135
  dn : d ≠ 0
  eqn : t^2 + 3*d^(2*r) = 12*27^k*e^r
  exc : k = 0 → e ≠ d^2
  mod3 : k = 0 → ∃ v : GaussianInt, e = d^2 + 3*v
  ax : k = 1 → ∃ z q : GaussianInt, e = z^2 + 3*q
  no3 : ¬((3:GaussianInt) ∣ d ∧ (3:GaussianInt) ∣ e)
  oddN : ¬2 ∣ e.norm.natAbs
  mul3 : k = 1 → (3:GaussianInt) ∣ d

variable {r k : Nat} {d e t : GaussianInt}

theorem flip (w : Witness r k d e t) :
    Witness r k (star d) (star e) (star t) := by
  refine ⟨by rw [Zsqrtd.norm_conj]; exact w.bd, by rw [Zsqrtd.norm_conj]; exact w.be,
    by simpa using w.dn, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    obtain ⟨z,v,hv⟩ := w.ax hk
    refine ⟨star z,star v, ?_⟩
    simpa only [star_add,star_pow,star_mul,star_ofNat,mul_comm] using congrArg star hv
  · rintro ⟨hd,he⟩
    have aux (z : GaussianInt) (hz : (3:GaussianInt) ∣ star z) : (3:GaussianInt) ∣ z := by
      obtain ⟨v,hv⟩ := hz
      refine ⟨star v,?_⟩
      simpa only [star_star,star_mul,star_ofNat,mul_comm] using congrArg star hv
    exact w.no3 ⟨aux d hd,aux e he⟩
  · rw [Zsqrtd.norm_conj]; exact w.oddN
  · intro hk
    obtain ⟨v,hv⟩ := w.mul3 hk
    exact ⟨star v, by rw [hv, star_mul, star_ofNat, mul_comm]⟩

theorem rotate (w : Witness r k d e t) (u : GaussianInt) (hu : u.norm.natAbs = 1) :
    Witness r k (u*d) (u^2*e) (u^r*t) := by
  have un : u ≠ 0 := by
    rintro rfl
    exact absurd hu (by decide)
  refine ⟨?_, ?_, mul_ne_zero un w.dn, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    obtain ⟨z,v,hv⟩ := w.ax hk
    exact ⟨u*z,u^2*v, by rw [hv]; ring⟩
  · rintro ⟨hd,he⟩
    have aux (z : GaussianInt) (hz : (3:GaussianInt) ∣ u*z) : (3:GaussianInt) ∣ z := by
      obtain ⟨v,hv⟩ := Zsqrtd.norm_eq_one_iff.mp hu
      have eq : ↑(v⁻¹) * u = (1:GaussianInt) := by rw [← hv]; simp
      have h := dvd_mul_of_dvd_right hz (↑(v⁻¹) : GaussianInt)
      rwa [← mul_assoc,eq,one_mul] at h
    rw [sq,mul_assoc] at he
    exact w.no3 ⟨aux d hd,aux e (aux _ he)⟩
  · simpa only [Zsqrtd.norm_mul,Int.natAbs_mul,normPow,hu,one_pow,one_mul] using w.oddN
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

theorem flagged {x y A B : Nat} {f : GaussianInt} (hx : d.re = x) (hy : d.im = y)
    (hf : e.re = 15*(f.re-f.im)+A) (hg : e.im = 15*(f.re+f.im)+B)
    (hr : -549 ≤ f.re) (hr' : f.re ≤ 549) (hi : -549 ≤ f.im) (hi' : f.im ≤ 549)
    (h : (extra k x y A B).testBit
      ((f.im+549).toNat * 1628 + 192 + (f.re+549).toNat) = true) :
    k = 0 ∧ e = d^2 := by
  simp only [extra] at h
  split at h
  next hp =>
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at h
    refine ⟨hp.1, ?_⟩
    have he1 : e.re = ((x*x:Nat):ℤ)-((y*y:Nat):ℤ) := by omega
    have he2 : e.im = ((2*x*y:Nat):ℤ) := by omega
    apply Zsqrtd.ext
    · rw [he1, sq, Zsqrtd.re_mul,hx,hy]; push_cast; ring
    · rw [he2, sq, Zsqrtd.im_mul,hx,hy]; push_cast; ring
  next => simp at h

theorem exclude {x y u v s : Nat} (w : Witness 5 k d e t) (hk : k ≤ 1)
    (hx : d.re = x) (hy : d.im = y)
    (hu : (e.re % 3).toNat = u) (hv : (e.im % 3).toNat = v)
    (h : groupOK k x y u v s = true) : False := by
  have be : e.norm.natAbs ≤ 134217728 := by
    by_contra! hge
    have : 2^135 ≤ e.norm.natAbs^5 := (show 2^135 ≤ (134217729:Nat)^5 by decide).trans
      (Nat.pow_le_pow_left hge 5)
    exact Nat.not_lt_of_le this w.be
  obtain ⟨f,hf,hg,hr,hr',hi,hi'⟩ := offsets be w.oddN hu hv
  have hi1 := local5 (s := 7) hk w.eqn hx hy (by decide)
  have hi2 := local5 (s := 18) hk w.eqn hx hy (by decide)
  simp only [groupOK] at h
  have hc := List.all_eq_true.mp h _ hi1
  have ht := List.all_eq_true.mp hc _ hi2
  simp only [test,beq_iff_eq] at ht
  have hb := sieve_bit gatesOK hk hx hy hf hg w.eqn hr hr' hi hi'
    ((s >>> (6*(4*(u+3*v)+y % 4))) % 64)
  rw [ht] at hb
  obtain ⟨hz,he⟩ := flagged hx hy hf hg hr hr' hi hi' hb
  exact w.exc hz he

theorem divisible {x y : Nat} (hx : d.re = x) (hy : d.im = y)
    (h3 : (3:GaussianInt) ∣ d) : x % 3 = 0 ∧ y % 3 = 0 := by
  obtain ⟨z,hz⟩ := h3
  rw [hz, Zsqrtd.re_mul, show (3:GaussianInt).re = 3 by decide,
    show (3:GaussianInt).im = 0 by decide] at hx
  rw [hz, Zsqrtd.im_mul, show (3:GaussianInt).re = 3 by decide,
    show (3:GaussianInt).im = 0 by decide] at hy
  simp only [mul_zero,zero_mul,add_zero] at hx hy
  omega

theorem three_of_coords {z : GaussianInt} (hx : z.re % 3 = 0) (hy : z.im % 3 = 0) :
    (3:GaussianInt) ∣ z := by
  refine ⟨⟨z.re / 3, z.im / 3⟩,?_⟩
  apply Zsqrtd.ext <;>
    simp only [Zsqrtd.re_mul,Zsqrtd.im_mul,
      show (3:GaussianInt).re = 3 by decide,show (3:GaussianInt).im = 0 by decide,
      mul_zero,zero_mul,add_zero] <;> omega

end CubesFive.Scan
