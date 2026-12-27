import Conjectures.GaussianBeal.QuarticSevenLow.Fourth
import Conjectures.GaussianBeal.QuarticSevenLow.Lines
import Conjectures.GaussianBeal.QuarticSevenLow.BoxBound

namespace GQ7L.AtZero

/-- Cancel the part of b over two, so that b = u B and u v = 2. -/
structure Base where
  b : G
  B : G
  u : G
  v : G

def ready (b : G) (a : Base) : Bool :=
  decide (a.b = b ∧ b = a.u*a.B ∧ a.u*a.v = 2 ∧
    a.B ≠ 0 ∧ Nat.gcd (N a.B) (N a.v) = 1)

/-- The mask lists the quadratic residues modulo p. -/
private def absent (p m : ℕ) (x : ℤ) : Bool :=
  ((m >>> (x % (p : ℤ)).toNat) &&& 1) == 0

private def blocked (p i m : ℕ) (d : G) : Bool :=
  absent p m (d.re+i*d.im) || absent p m (d.re+(-(i : ℤ))*d.im)

def reject (d : G) : Bool :=
  blocked 5 2 19 d || blocked 13 5 5659 d || blocked 17 4 107287 d ||
  blocked 29 12 332473075 d || blocked 37 6 96068509339 d ||
  blocked 41 9 1870503675703 d || blocked 53 23 5310023542746835 d ||
  blocked 61 11 1662926210933060155 d || blocked 73 27 9059857384996697084767 d ||
  blocked 89 34 526807005835216593886842679 d

private def multiple (b q : G) : Bool :=
  let w := q*star b
  let r : G := ⟨w.re / b.norm, w.im / b.norm⟩
  decide (q = b*r)

def fac (m : ℕ) : List G :=
  (circle m).filter fun e => m % N e == 0

private def special (b v t c q : G) : Bool :=
  decide (b = 1 ∧ v = 2 ∧ t = c ∧
    ((c = ⟨0,3⟩ ∧ q = 1) ∨ (c = ⟨0,9⟩ ∧ q = 27)))

private theorem no_special (b v t c q x : G) (hx : Fourth (x^3+c^7))
    (he : q*(3*x+v^2*t*q^2) = -b*c^3) : special b v t c q = false := by
  have ident (z w h k : G) (hw : w ≠ 0)
      (hh : w*(3*h+2^2*z*w^2) = -1*z^3)
      (hk : w*(3*k+2^2*z*w^2) = -1*z^3) : h = k :=
    mul_left_cancel₀ (show (3:G) ≠ 0 by decide)
      (add_right_cancel (mul_left_cancel₀ hw (hh.trans hk.symm)))
  apply Bool.eq_false_iff.mpr
  intro ht
  obtain ⟨hb,hv,ht,hc⟩ := of_decide_eq_true ht
  subst b
  subst v
  subst t
  have hk := Fourth.sound _ hx
  rcases hc with ⟨hc,hq⟩|⟨hc,hq⟩
  · subst c
    subst q
    rw [ident _ _ _ ⟨0,5⟩ (by decide) he (by decide)] at hk
    revert hk
    decide +kernel
  · subst c
    subst q
    rw [ident _ _ _ ⟨0,-8739⟩ (by decide) he (by decide)] at hk
    revert hk
    decide +kernel

def one (b v t c q : G) : Bool :=
  decide (160000^2 < N q) || (decide (1 < N b) && multiple b q) ||
    reject (-(3*v^2*t*q^4 + 12*b*c^3*q)) || special b v t c q

def branch (a : Base) (t z : G) (m : ℕ) : Bool :=
  let c := a.B^2*t
  decide (c.re < 0 ∨ c.im < 0 ∨ N c < 2 ∨ 31238 < N c) ||
    (fac m).all fun w => one a.b a.v t c (z*w)

def smallScan (a : Base) (z : G) : Bool :=
  let p := z^3
  branch a z p 1 && branch a (3*z) p 1 &&
    (decide (681 < N z) || branch a (3*z) (3^2*p) 9)

def row (a : Base) (i : ℕ) : Bool :=
  (List.range' (4*i) 4).all fun (j : ℕ) => (List.range 109).all fun (k : ℕ) =>
    let z : G := ⟨(j:ℤ)-54,(k:ℤ)-54⟩
    decide (2947 < N z) || smallScan a z

def pass (a : Base) : Bool := (List.range 28).all (row a)

private theorem pass_at (a : Base) (ha : pass a = true) (z : G)
    (hz : N z ≤ 2947) : smallScan a z = true := by
  have hs := hz
  rw [N,GaussianInt.natAbs_norm_eq] at hs
  have hr : z.re.natAbs ≤ 54 := by nlinarith
  have hi : z.im.natAbs ≤ 54 := by nlinarith
  let j := (z.re+54).toNat
  let k := (z.im+54).toNat
  have hj : j < 109 := by unfold j; omega
  have hk : k < 109 := by unfold k; omega
  have h1 : row a (j/4) = true :=
    List.all_eq_true.mp ha _ (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 j (List.mem_range'_1.mpr (by omega))
  have h3 := List.all_eq_true.mp h2 k (List.mem_range.mpr hk)
  have he : (⟨(j:ℤ)-54,(k:ℤ)-54⟩:G) = z := by
    apply Zsqrtd.ext <;> dsimp only [j,k] <;> omega
  dsimp only at h3
  rw [he] at h3
  rcases Bool.or_eq_true_iff.mp h3 with h|h
  · exact False.elim ((of_decide_eq_true h).not_ge hz)
  · exact h

def base0 : Base := ⟨⟨1,0⟩,⟨1,0⟩,⟨1,0⟩,⟨2,0⟩⟩
def base1 : Base := ⟨⟨1,1⟩,⟨1,0⟩,⟨1,1⟩,⟨1,-1⟩⟩
def base2 : Base := ⟨⟨1,2⟩,⟨1,2⟩,⟨1,0⟩,⟨2,0⟩⟩
def base3 : Base := ⟨⟨1,3⟩,⟨2,1⟩,⟨1,1⟩,⟨1,-1⟩⟩
def base4 : Base := ⟨⟨1,4⟩,⟨1,4⟩,⟨1,0⟩,⟨2,0⟩⟩
def base6 : Base := ⟨⟨2,0⟩,⟨1,0⟩,⟨2,0⟩,⟨1,0⟩⟩
def base7 : Base := ⟨⟨2,1⟩,⟨2,1⟩,⟨1,0⟩,⟨2,0⟩⟩
def base8 : Base := ⟨⟨2,2⟩,⟨1,1⟩,⟨2,0⟩,⟨1,0⟩⟩
def base9 : Base := ⟨⟨2,3⟩,⟨2,3⟩,⟨1,0⟩,⟨2,0⟩⟩
def base12 : Base := ⟨⟨3,0⟩,⟨3,0⟩,⟨1,0⟩,⟨2,0⟩⟩
def base13 : Base := ⟨⟨3,1⟩,⟨2,-1⟩,⟨1,1⟩,⟨1,-1⟩⟩
def base14 : Base := ⟨⟨3,2⟩,⟨3,2⟩,⟨1,0⟩,⟨2,0⟩⟩
def base15 : Base := ⟨⟨3,3⟩,⟨3,0⟩,⟨1,1⟩,⟨1,-1⟩⟩
def base17 : Base := ⟨⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨1,0⟩⟩
def base18 : Base := ⟨⟨4,1⟩,⟨4,1⟩,⟨1,0⟩,⟨2,0⟩⟩
def bases : List Base := [base0, base1, base2, base3, base4, base6, base7, base8, base9, base12, base13, base14, base15, base17, base18]

private theorem ab_sq (p m : ℕ) (hp : 0 < p)
    (h : ∀ k : Fin p, absent p m ((k.val : ℤ)^2) = false)
    (j : ℤ) (hj : (p : ℤ) ∣ j^2 + 1) (w : G) :
    absent p m ((w^2).re + j*(w^2).im) = false := by
  let x := w.re+j*w.im
  have hpos : (0:ℤ) < p := by exact_mod_cast hp
  let k : Fin p := ⟨(x % p).toNat, by
    have hs := Int.emod_lt_of_pos x hpos
    omega⟩
  have hmod : Int.ModEq (p : ℤ) x (k.val : ℤ) := by
    change x % p = ((x % p).toNat : ℤ) % p
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne'), Int.emod_emod]
  have he : Int.ModEq (p : ℤ) ((w^2).re + j*(w^2).im) (x^2) := by
    apply Int.modEq_iff_dvd.mpr
    rw [show x^2 - ((w^2).re + j*(w^2).im) = (j^2+1)*w.im^2 by
      unfold x
      rw [pow_two w, Zsqrtd.re_mul, Zsqrtd.im_mul]
      ring]
    exact hj.mul_right _
  have hf : ((w^2).re+j*(w^2).im) % p = (k.val : ℤ)^2 % p := he.trans (hmod.pow 2)
  unfold absent
  rw [hf]
  exact h k

private theorem b_sq (p i m : ℕ) (hp : 0 < p)
    (hi : (p : ℤ) ∣ (i : ℤ)^2+1)
    (ht : ∀ k : Fin p, absent p m ((k.val : ℤ)^2) = false) (w : G) :
    blocked p i m (w^2) = false := by
  have hi' : (p : ℤ) ∣ (-(i : ℤ))^2+1 := by rw [neg_sq]; exact hi
  unfold blocked
  rw [ab_sq p m hp ht _ hi, ab_sq p m hp ht _ hi']
  rfl

private theorem sq_ok (w : G) : reject (w^2) = false := by
  unfold reject
  rw [b_sq 5 2 19 (by decide) (by decide) (by decide),
      b_sq 13 5 5659 (by decide) (by decide) (by decide),
      b_sq 17 4 107287 (by decide) (by decide) (by decide),
      b_sq 29 12 332473075 (by decide) (by decide) (by decide),
      b_sq 37 6 96068509339 (by decide) (by decide) (by decide),
      b_sq 41 9 1870503675703 (by decide) (by decide) (by decide),
      b_sq 53 23 5310023542746835 (by decide) (by decide) (by decide),
      b_sq 61 11 1662926210933060155 (by decide) (by decide) (by decide),
      b_sq 73 27 9059857384996697084767 (by decide) (by decide) (by decide),
      b_sq 89 34 526807005835216593886842679 (by decide) (by decide) (by decide)]
  rfl

private theorem nm (x y : G) : N (x*y) = N x * N y := by
  unfold N
  rw [Zsqrtd.norm_mul, Int.natAbs_mul]

private theorem np (x : G) (n : ℕ) : N (x^n) = N x ^ n := by
  induction n with
  | zero => simp [N]
  | succ n ih => rw [pow_succ, nm, ih, pow_succ]

private theorem nf {u t : G} (ht : u ∣ t) (h0 : 0 < N t) : u ∈ fac (N t) := by
  have hn : N u ∣ N t := by
    obtain ⟨w,hw⟩ := ht
    exact ⟨N w, by rw [hw, nm]⟩
  exact List.mem_filter.mpr ⟨inCircle u _ (Nat.le_of_dvd h0 hn),
    beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hn)⟩

private theorem find (b : G) (hb : Reg b) (h : N b ≤ 18) :
    ∃ a ∈ bases, ready b a = true := by
  have ht : ((circle 18).all fun x =>
    decide (x.re ≤ 0 ∨ x.im < 0) || bases.any (ready x)) = true := by decide +kernel
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp ht _ (inCircle b 18 h)) with hn|ha
  · rcases of_decide_eq_true hn with hn|hn
    · exact False.elim (hb.1.not_ge hn)
    · exact False.elim (hn.not_ge hb.2)
  · exact List.any_eq_true.mp ha

private theorem one_bad {b v t c q w : G} (hp : IsCoprime b q) (hq : N q ≤ 160000^2)
    (hd : -(3*v^2*t*q^4 + 12*b*c^3*q) = w^2)
    (hsp : special b v t c q = false) (ht : one b v t c q = true) : False := by
  unfold one at ht
  rw [hd, sq_ok, hsp] at ht
  simp only [Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ht
  rcases ht with h|⟨h,hb⟩
  · exact h.not_ge hq
  · have hdv : b ∣ q := by
      refine ⟨⟨(q*star b).re / b.norm,(q*star b).im / b.norm⟩, ?_⟩
      exact of_decide_eq_true hb
    have he : N b = 1 := Zsqrtd.norm_eq_one_iff.mpr (hp.isUnit_of_dvd hdv)
    exact h.ne' he

private theorem run_bad {a : Base} {t c q w z u : G} {m : ℕ}
    (hp : IsCoprime a.b q) (hq : N q ≤ 160000^2)
    (hd : -(3*a.v^2*t*q^4 + 12*a.b*c^3*q) = w^2)
    (hsp : special a.b a.v t c q = false)
    (hc : c = a.B^2*t) (h0 : 2 ≤ N c) (h1 : N c ≤ 31238)
    (hr : 0 ≤ c.re) (hi : 0 ≤ c.im)
    (hqu : q = z*u) (hu : u ∈ fac m) (ht : branch a t z m = true) : False := by
  unfold branch at ht
  dsimp only at ht
  rw [← hc] at ht
  rcases Bool.or_eq_true_iff.mp ht with he|he
  · rcases of_decide_eq_true he with k|k|k|k
    · exact k.not_ge hr
    · exact k.not_ge hi
    · exact k.not_ge h0
    · exact k.not_ge h1
  · have h := List.all_eq_true.mp he u hu
    rw [← hqu] at h
    exact one_bad hp hq hd hsp h

private theorem extract {x q m : G} (hq : q ≠ 0) (hm : 0 < N m)
    (h1 : x ∣ q) (h2 : q ∣ x*m) : ∃ u ∈ fac (N m), q = x*u := by
  obtain ⟨u,hu⟩ := h1
  have hx : x ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at hu
    contradiction
  rw [hu] at h2
  exact ⟨u, nf ((mul_dvd_mul_iff_left hx).mp h2) hm, hu⟩

private theorem cases3 {q t H A : G}
    (hq : q ≠ 0) (h : IsCoprime H t)
    (hd : q ∣ t^3) (hy : t^3 ∣ q*(3*H+A*t*q^2)) :
    (∃ u ∈ fac 1, q = t^3*u) ∨
    ∃ z : G, t = 3*z ∧ ((∃ u ∈ fac 1, q = z^3*u) ∨
      (∃ u ∈ fac 9, q = 3^2*z^3*u)) := by
  have p3 : Prime (3 : G) := by
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    simpa using GaussianInt.prime_of_nat_prime_of_mod_four_eq_three 3 (by decide)
  by_cases ht : (3 : G) ∣ t
  · obtain ⟨z,hz⟩ := ht
    right
    refine ⟨z,hz,?_⟩
    have hD : t^3 = 3*(3^2*z^3) := by rw [hz]; ring
    by_cases hq3 : (3 : G) ∣ q
    · right
      obtain ⟨y,hyq⟩ := hq3
      have he : 3*H+A*t*q^2 = 3*(H+t*(A*y*q)) := by rw [hyq]; ring
      rw [he, mul_left_comm q, hD] at hy
      have hk : IsCoprime (3^2*z^3) (H+t*(A*y*q)) := by
        apply ((h.add_mul_left_left _).symm.pow_left (m := 3)).of_isCoprime_of_dvd_left
        rw [hD]
        exact dvd_mul_left _ _
      have hk' := hk.dvd_of_dvd_mul_right ((mul_dvd_mul_iff_left p3.ne_zero).mp hy)
      refine extract (m := 3) hq (by decide) hk' ?_
      rwa [mul_comm, ← hD]
    · left
      have hcop : IsCoprime q (3^3) := (p3.coprime_iff_not_dvd.mpr hq3).symm.pow_right
      rw [hz, mul_pow] at hd
      have hqz := hcop.dvd_of_dvd_mul_left hd
      have he : 3*H+A*t*q^2 = 3*(H+z*(A*q^2)) := by rw [hz]; ring
      rw [he, mul_left_comm q, hD] at hy
      have hk : IsCoprime (z^3) (H+z*(A*q^2)) := by
        have hz' : z ∣ t := ⟨3,by rw [hz];ring⟩
        exact ((h.of_isCoprime_of_dvd_right hz').add_mul_left_left _).symm.pow_left
      have hz' : z^3 ∣ q*(H+z*(A*q^2)) :=
        (dvd_mul_left _ _).trans ((mul_dvd_mul_iff_left p3.ne_zero).mp hy)
      exact extract (m := 1) hq (by decide) (hk.dvd_of_dvd_mul_right hz') (by simpa)
  · left
    have hh := (p3.coprime_iff_not_dvd.mpr ht).mul_left h
    rw [show 3*H+A*t*q^2 = 3*H+t*(A*q^2) by ring] at hy
    have hx : IsCoprime (t^3) (3*H+t*(A*q^2)) := (hh.add_mul_left_left _).symm.pow_left
    exact extract (m := 1) hq (by decide) (hx.dvd_of_dvd_mul_right hy) (by simpa)

private theorem scan_sound (a : Base) (c q t w : G) (ha : pass a = true)
    (hp : IsCoprime a.b q) (hq : N q ≤ 160000^2) (hne : q ≠ 0)
    (hd : -(3*a.v^2*t*q^4 + 12*a.b*c^3*q) = w^2)
    (hsp : special a.b a.v t c q = false)
    (hc : c = a.B^2*t) (h0 : 2 ≤ N c) (h1 : N c ≤ 31238)
    (hr : 0 ≤ c.re) (hi : 0 ≤ c.im)
    (hcases : (∃ u ∈ fac 1, q = t^3*u) ∨
      ∃ z : G, t = 3*z ∧ ((∃ u ∈ fac 1, q = z^3*u) ∨
        (∃ u ∈ fac 9, q = 3^2*z^3*u))) : False := by
  have ht (z : G) (hz : z^3 ∣ q) : smallScan a z = true := by
    have hN : N (z^3) ∣ N q := by
      obtain ⟨k,hk⟩ := hz
      exact ⟨N k, by rw [hk,nm]⟩
    have hn : 0 < N q := by
      rw [Nat.pos_iff_ne_zero,N,Ne,Int.natAbs_eq_zero,GaussianInt.norm_eq_zero]
      exact hne
    have hb := (Nat.le_of_dvd hn hN).trans hq
    rw [np] at hb
    have hs : N z ≤ 2947 := by
      by_contra! hh
      exact (show 160000^2 < (2948:ℕ)^3 by decide).not_ge
        ((Nat.pow_le_pow_left hh 3).trans hb)
    exact pass_at a ha z hs
  rcases hcases with ⟨u,hu,he⟩|⟨z,hz,⟨u,hu,he⟩|⟨u,hu,he⟩⟩
  · have hcheck := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (ht t ⟨u,he⟩)).1).1
    exact run_bad hp hq hd hsp hc h0 h1 hr hi he hu hcheck
  · have hcheck := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (ht z ⟨u,he⟩)).1).2
    rw [← hz] at hcheck
    exact run_bad hp hq hd hsp hc h0 h1 hr hi he hu hcheck
  · have hzq : z^3 ∣ q := ⟨3^2*u, by rw [he]; ring⟩
    have hcheck := (Bool.and_eq_true_iff.mp (ht z hzq)).2
    rcases Bool.or_eq_true_iff.mp hcheck with hbig|hsmall
    · have hnu : 0 < N u := by
        rw [Nat.pos_iff_ne_zero,N,Ne,Int.natAbs_eq_zero,GaussianInt.norm_eq_zero]
        intro h
        rw [h,mul_zero] at he
        contradiction
      rw [he,nm,nm,np,np,show N 3 = 9 by decide] at hq
      have hle := Nat.mul_le_mul (Nat.mul_le_mul_left (9^2)
        (Nat.pow_le_pow_left (show 682 ≤ N z from of_decide_eq_true hbig) 3)) hnu
      exact (show 160000^2 < 9^2*(682:ℕ)^3*1 by decide).not_ge (hle.trans hq)
    · rw [← hz] at hsmall
      exact run_bad hp hq hd hsp hc h0 h1 hr hi he hu hsmall

private theorem base_factor (a : Base) (b c d : G) (hb : b = a.u*a.B)
    (hu : a.u*a.v = 2) (hn : a.B ≠ 0) (hc : Nat.gcd (N a.B) (N a.v) = 1)
    (hd : b^2*d = 4*c) :
    ∃ t : G, c = a.B^2*t ∧ d = a.v^2*t := by
  have hne : a.u ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at hu
    exact (by decide : (0:G) ≠ 2) hu
  have h : a.B^2*d = a.v^2*c := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hne)
    calc
      _ = b^2*d := by rw [hb]; ring
      _ = 4*c := hd
      _ = (a.u*a.v)^2*c := by rw [hu]; ring
      _ = _ := by ring
  have hp : IsCoprime (a.B^2) (a.v^2) := (Lines.norm_cop hc).pow
  obtain ⟨t,ht⟩ := hp.dvd_of_dvd_mul_left (show a.B^2 ∣ a.v^2*c from ⟨d,h.symm⟩)
  refine ⟨t,ht,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hn)
  rw [h,ht]
  ring

theorem exclude_with (hcovers : ∀ a ∈ bases, pass a = true)
    (c : G) (f : Form) (p q : G) (h0 : 2 ≤ N c) (h1 : N c ≤ 31238)
    (hr : 0 ≤ c.re) (hi : 0 ≤ c.im) (ha : f.a = 0) (hb : Reg f.b)
    (h : Hit c f p q) : False := by
  have hnb : N f.b ≤ 18 := by
    have hx := h.ma.trans (Nat.mul_le_mul_left _ h1)
    rw [M,ha,zero_mul,sub_zero,np] at hx
    by_contra! hh
    exact (show 4*31238 < ((19:ℕ)^2)^2 by decide).not_ge
      ((Nat.pow_le_pow_left (Nat.pow_le_pow_left hh 2) 2).trans hx)
  obtain ⟨a,ham,hbase⟩ := find _ hb hnb
  obtain ⟨he,hb',hu,hn,hc⟩ := of_decide_eq_true hbase
  have hd : f.b^2*(4*f.b*f.e - 3*f.d^2) = 4*c := by
    rw [← h.dc, Disc, ha]
    ring
  obtain ⟨t,ht,hde⟩ := base_factor a _ _ _ hb' hu hn hc hd
  have hv := h.value
  rw [V,ha] at hv
  have hqK : q ∣ c^3 := by
    refine ⟨-(3*f.b*p^2 + 3*f.d*p*q + f.e*q^2), ?_⟩
    linear_combination hv
  have hqn : q ≠ 0 := by
    intro hz
    rw [hz,zero_dvd_iff] at hqK
    have hcn : c ≠ 0 := by
      intro hzc
      rw [hzc,show N 0 = 0 by decide] at h0
      contradiction
    exact pow_ne_zero 3 hcn hqK
  have hcop : IsCoprime f.b q := by
    have hh : IsCoprime (H f p q) q :=
      (h.cop.pow_right (n := 3)).of_isCoprime_of_dvd_right hqK
    rw [show H f p q = f.b*(f.b*p^2)+q*(f.b*f.d*p+(f.d^2-f.b*f.e)*q) by
      rw [H, ha]; ring] at hh
    exact hh.of_add_mul_left_left.of_mul_left_left
  have hqt : q ∣ t^3 := by
    have hqb : IsCoprime q a.B := hcop.symm.of_isCoprime_of_dvd_right
      ⟨a.u,by rw [hb']; ring⟩
    rw [ht,mul_pow] at hqK
    exact (hqb.pow_right.pow_right (n := 3)).dvd_of_dvd_mul_left hqK
  have hv' : q*(3*H f p q+a.v^2*t*q^2) = -f.b*c^3 := by
    rw [← hde,H,ha]
    linear_combination f.b*hv
  have hsp : special a.b a.v t c q = false :=
    no_special _ _ _ _ _ _ h.congruent (by rw [he]; exact hv')
  have hhy : t^3 ∣ q*(3*H f p q+a.v^2*t*q^2) := by
    rw [hv',ht,mul_pow]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hD : -(3*a.v^2*t*q^4 + 12*a.b*c^3*q) = (6*f.b*p*q+3*f.d*q^2)^2 := by
    rw [he, mul_assoc 3 (a.v^2) t, ← hde]
    linear_combination (-12*f.b*q)*hv
  have hcpt := h.cop.of_isCoprime_of_dvd_right (show t ∣ c from ⟨a.B^2, by rw [ht]; ring⟩)
  exact scan_sound a c q t _ (hcovers a ham) (he.symm ▸ hcop) h.small hqn hD hsp ht h0 h1 hr hi
    (cases3 hqn hcpt hqt hhy)

end GQ7L.AtZero
