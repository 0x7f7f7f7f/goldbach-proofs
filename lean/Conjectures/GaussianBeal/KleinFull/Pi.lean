import Conjectures.GaussianBeal.KleinFull.Field
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/- The ramified neighbor of a Klein basis. Identify the residue direction,
   divide the dodecic by the sixth power of 1+i, and retain integrality
   including the normalized middle coefficient. -/
open OAI.NumberTheory.Beal.Edwards GKlein.Ed
namespace GKlein.Pi
noncomputable section


abbrev dy : G := ⟨1,1⟩

def bit : G →+* ZMod 2 :=
  Zsqrtd.lift (d := -1) ⟨1, by decide⟩

lemma bit_zero {a : G} : bit a = 0 ↔ dy ∣ a := by
  constructor
  · intro h
    change (a.re : ZMod 2) + (a.im : ZMod 2) * 1 = 0 at h
    rw [mul_one, ← Int.cast_add, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    norm_num at h
    refine ⟨⟨(a.re+a.im)/2, (a.im-a.re)/2⟩, ?_⟩
    apply Zsqrtd.ext
    · change a.re = 1*((a.re+a.im)/2) + (-1)*1*((a.im-a.re)/2)
      omega
    · change a.im = 1*((a.im-a.re)/2) + 1*((a.re+a.im)/2)
      omega
  · rintro ⟨b,rfl⟩
    rw [map_mul, show bit dy=0 by decide, zero_mul]

lemma dy_prime : Prime dy := by
  refine ⟨by decide, fun hu => ?_, ?_⟩
  · exact (by decide : dy.norm.natAbs ≠ 1) (Zsqrtd.norm_eq_one_iff.mpr hu)
  · intro a b
    simp only [← bit_zero, map_mul]
    exact (show ∀ u v : ZMod 2, u*v=0 → u=0 ∨ v=0 by decide) _ _

lemma dy_sq : dy^2 ∣ (2:G) := ⟨⟨0,-1⟩,by decide⟩

lemma bit_one {a : G} (h : ¬ dy ∣ a) : bit a=1 := by
  have : bit a ≠ 0 := mt bit_zero.mp h
  exact (show ∀ t : ZMod 2, t ≠ 0 → t = 1 by decide) _ this

lemma bit_pres : Preserves bit := by
  constructor <;> intros <;> simp

private def thin (k : ZMod 2) : Form (ZMod 2) :=
  ⟨0,1,0,k,0,k,0,k,0,k,0,k,0⟩

set_option maxRecDepth 65536 in
lemma ydetect (s t k : ZMod 2) :
    (Ed.eval ((chartY 1 1 0).shear k) s t).2=0 → s+k*t=0 := by
  have c : (chartY 1 1 0 : Form (ZMod 2)) = thin 0 := by
    refine Form.ext fun i => ?_
    cases i <;> simp only [Form.get,chartY,thin,nsmul_eq_mul,Nat.cast_ofNat] <;> decide
  have small : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
  have e : (thin 0).shear k = thin k := by
    refine Form.ext fun i => ?_
    rcases small k with rfl|rfl <;> cases i <;>
      simp only [Form.get,Form.shear,thin,nsmul_eq_mul,Nat.cast_ofNat] <;> decide
  rw [c,e]
  simp only [Ed.eval,Ed.hor10,thin,nsmul_eq_mul,Nat.cast_ofNat,mul_zero,add_zero,zero_add,mul_one]
  rcases small s with rfl|rfl <;> rcases small t with rfl|rfl <;>
    rcases small k with rfl|rfl <;> decide

lemma yline {f : Form G} {x y z k s t : G}
    (hy : f.scale y = (chartY x y z).shear k)
    (hx : ¬ dy ∣ x) (oy : ¬ dy ∣ y) (hz : dy ∣ z)
    (hodd : dy ∣ (Ed.eval f s t).2) : dy ∣ y*s+k*t := by
  have e₁ := congrArg (Form.map bit) hy
  rw [bit_pres.scale, bit_pres.shear, bit_pres.map_chartY, bit_one hx,
    bit_one oy, bit_zero.mpr hz] at e₁
  have one : (f.map bit).scale 1 = f.map bit := by
    apply Form.ext
    intro i
    rw [Form.get_scale,one_pow,one_mul]
  rw [one] at e₁
  have e₂ : bit (Ed.eval f s t).2 = (Ed.eval (f.map bit) (bit s) (bit t)).2 := by
    simp only [Form.map,Ed.eval,Ed.hor10,map_add,map_mul,map_sub,map_pow,map_nsmul]
  rw [bit_zero.mpr hodd, e₁] at e₂
  rw [← bit_zero,map_add,map_mul,map_mul,bit_one oy,one_mul]
  exact ydetect _ _ _ e₂.symm

def row (f : Form G) (m n : G) := ((f.scale n).shear m).swap

lemma row_scale (f : Form G) (a m n : G) :
    (row f m n).swap.scale a = ((f.scale a).scale n).shear (a*m) := by
  refine Form.ext fun i => ?_
  cases i <;> simp only [row,Form.get,Form.swap,Form.scale,Form.shear,nsmul_eq_mul,Nat.cast_ofNat] <;> ring

set_option maxHeartbeats 4000000 in
lemma row_shear (f : Form G) (b m n : G) :
    ((f.shear b).scale n).shear m = (f.scale n).shear (m+b*n) := by
  refine Form.ext fun i => ?_
  cases i <;> simp only [Form.get,Form.scale,Form.shear,nsmul_eq_mul,Nat.cast_ofNat] <;> ring

lemma row_chart {f g : Form G} {a b : G} (h : f.scale a=g.shear b)
    (m n : G) : (row f m n).swap.scale a = (row g (a*m+b*n) n).swap := by
  rw [row_scale,h,row_shear]
  rfl


private lemma part {d : G} {w K : ℕ} (a b : ℕ) (c : G) (hd : dy^w ∣ d)
    (le : K ≤ 2*a+w*b) : dy^K ∣ 2^a * d^b * c := by
  have h := mul_dvd_mul (pow_dvd_pow_of_dvd dy_sq a) (pow_dvd_pow_of_dvd hd b)
  rw [← pow_mul, ← pow_mul, ← pow_add] at h
  exact dvd_mul_of_dvd_left ((pow_dvd_pow _ le).trans h) _

/- Along the first chart collect the terms in powers of m²+y n².
   The leading term controls the next jump in the valuation. -/

set_option maxHeartbeats 1200000 in
private lemma errorZ (x y z m n : G) (w K : ℕ)
    (hw : (w=0 ∧ K=1) ∨ (w=1 ∧ K=7) ∨ (w=2 ∧ K=12))
    (hd : dy^w ∣ m^2+y*n^2) :
    dy^K ∣ (row (chartZ x y z) m n).a0 - (-11*z)*(m^2+y*n^2)^6 := by
  let d := m^2+y*n^2
  change dy^w ∣ d at hd
  have h :
    (row (chartZ x y z) m n).a0 - (-11*z)*(m^2+y*n^2)^6 =
      2^2 * d^5 * (165*m^2*z) +
      2^3 * d^4 * (-825*m^4*z + 15*m*n^3*x*z) +
      2^6 * d^0 * (385*d^3*m^6*z - 35*d^3*m^3*n^3*x*z + 176*d^3*n^6*z^6 - 660*d^2*m^8*z + 168*d^2*m^5*n^3*x*z - 2607*d^2*m^2*n^6*z^6 + 528*d*m^10*z - 288*d*m^7*n^3*x*z + 5676*d*m^4*n^6*z^6 - 960*d*m*n^9*x*z^6 - 160*m^12*z + 160*m^9*n^3*x*z - 3080*m^6*n^6*z^6 + 3160*m^3*n^9*x*z^6 + 1600*n^12*z^11) := by
    simp only [row, Form.swap, Form.shear, Form.scale, chartZ, nsmul_eq_mul, Nat.cast_ofNat,d]
    ring
  rw [h]
  rcases hw with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    exact (dvd_add (dvd_add (part 2 5 _ hd (by decide))     (part 3 4 _ hd (by decide)))     (part 6 0 _ hd (by decide)))

set_option maxHeartbeats 1200000 in
private lemma z1 (x y z m n : G) (j : ℕ) (hj : j=1 ∨ j=2)
    (hd : dy^j ∣ m^2+y*n^2) :
    dy^(5*j) ∣ (row (chartZ x y z) m n).a1 := by
  let d := m^2+y*n^2
  change dy^j ∣ d at hd
  have h : (row (chartZ x y z) m n).a1 =
      2^0 * d^5 * (99*m*z) +
      2^1 * d^4 * (-825*m^3*z + 5*n^3*x*z) +
      2^4 * d^1 * (495*d^2*m^5*z) +
      2^5 * d^0 * (-15*d^3*m^2*n^3*x*z - 495*d^2*m^7*z + 105*d^2*m^4*n^3*x*z - 693*d^2*m*n^6*z^6 + 440*d*m^9*z - 224*d*m^6*n^3*x*z + 2046*d*m^3*n^6*z^6 - 160*d*n^9*x*z^6 - 144*m^11*z + 144*m^8*n^3*x*z - 1188*m^5*n^6*z^6 + 1260*m^2*n^9*x*z^6) := by
    simp only [row, Form.swap, Form.shear, Form.scale, chartZ, nsmul_eq_mul, Nat.cast_ofNat,d]
    ring
  rw [h]
  rcases hj with rfl|rfl <;> exact (dvd_add (dvd_add (dvd_add (part 0 5 _ hd (by decide))     (part 1 4 _ hd (by decide)))     (part 4 1 _ hd (by decide)))     (part 5 0 _ hd (by decide)))

set_option maxHeartbeats 1200000 in
private lemma z2 (x y z m n : G) (j : ℕ) (hj : j=1 ∨ j=2)
    (hd : dy^j ∣ m^2+y*n^2) :
    dy^(4*j) ∣ (row (chartZ x y z) m n).a2 := by
  let d := m^2+y*n^2
  change dy^j ∣ d at hd
  have h : (row (chartZ x y z) m n).a2 =
      2^0 * d^4 * (9*d*z) +
      2^3 * d^1 * (-45*d^3*m^2*z) +
      2^4 * d^0 * (150*d^3*m^4*z - 5*d^3*m*n^3*x*z - 360*d^2*m^6*z + 60*d^2*m^3*n^3*x*z - 126*d^2*n^6*z^6 + 360*d*m^8*z - 168*d*m^5*n^3*x*z + 612*d*m^2*n^6*z^6 - 128*m^10*z + 128*m^7*n^3*x*z - 336*m^4*n^6*z^6 + 400*m*n^9*x*z^6) := by
    simp only [row, Form.swap, Form.shear, Form.scale, chartZ, nsmul_eq_mul, Nat.cast_ofNat,d]
    ring
  rw [h]
  rcases hj with rfl|rfl <;> exact (dvd_add (dvd_add (part 0 4 _ hd (by decide))     (part 3 1 _ hd (by decide)))     (part 4 0 _ hd (by decide)))

set_option maxHeartbeats 1200000 in
private lemma z3 (x y z m n : G) (hd : dy^1 ∣ m^2+y*n^2) :
    dy^3 ∣ (row (chartZ x y z) m n).a3 := by
  let d := m^2+y*n^2
  change dy^1 ∣ d at hd
  have h : (row (chartZ x y z) m n).a3 =
      2^0 * d^3 * (-63*d*m*z) +
      2^2 * d^0 * (168*d^3*m^3*z - 2*d^3*n^3*x*z - 504*d^2*m^5*z + 60*d^2*m^2*n^3*x*z + 576*d*m^7*z - 240*d*m^4*n^3*x*z + 288*d*m*n^6*z^6 - 224*m^9*z + 224*m^6*n^3*x*z - 48*m^3*n^6*z^6 + 160*n^9*x*z^6) := by
    simp only [row, Form.swap, Form.shear, Form.scale, chartZ, nsmul_eq_mul, Nat.cast_ofNat,d]
    ring
  rw [h]
  exact (dvd_add (part 0 3 _ hd (by decide))
    (part 2 0 _ hd (by decide)))

set_option maxHeartbeats 1200000 in
private lemma z4 (x y z m n : G) (hd : dy^1 ∣ m^2+y*n^2) :
    dy^2 ∣ (row (chartZ x y z) m n).a4 := by
  let d := m^2+y*n^2
  change dy^1 ∣ d at hd
  have h : (row (chartZ x y z) m n).a4 =
      2^0 * d^2 * (-7*d^2*z) +
      2^1 * d^0 * (84*d^3*m^2*z - 336*d^2*m^4*z + 24*d^2*m*n^3*x*z + 448*d*m^6*z - 160*d*m^3*n^3*x*z + 64*d*n^6*z^6 - 192*m^8*z + 192*m^5*n^3*x*z + 96*m^2*n^6*z^6) := by
    simp only [row, Form.swap, Form.shear, Form.scale, chartZ, nsmul_eq_mul, Nat.cast_ofNat,d]
    ring
  rw [h]
  exact (dvd_add (part 0 2 _ hd (by decide))
    (part 1 0 _ hd (by decide)))

set_option maxHeartbeats 1200000 in
private lemma z5 (x y z m n : G) (hd : dy^1 ∣ m^2+y*n^2) :
    dy^1 ∣ (row (chartZ x y z) m n).a5 := by
  let d := m^2+y*n^2
  change dy^1 ∣ d at hd
  have h : (row (chartZ x y z) m n).a5 =
      2^0 * d^1 * (35*d^2*m*z) +
      2^1 * d^0 * (-105*d^2*m^3*z + 3*d^2*n^3*x*z + 168*d*m^5*z - 48*d*m^2*n^3*x*z - 80*m^7*z + 80*m^4*n^3*x*z + 40*m*n^6*z^6) := by
    simp only [row, Form.swap, Form.shear, Form.scale, chartZ, nsmul_eq_mul, Nat.cast_ofNat,d]
    ring
  rw [h]
  exact (dvd_add (part 0 1 _ hd (by decide))
    (part 1 0 _ hd (by decide)))

/- In the other chart the evenness of both z and m gives
   thirteen factors on the leading coefficient. -/
set_option maxHeartbeats 1200000 in
private lemma y0 (x y z m n : G) (hz : dy ∣ z) (hm : dy ∣ m) :
    dy^13 ∣ (row (chartY x y z) m n).a0 := by
  obtain ⟨z,rfl⟩ := hz
  obtain ⟨m,rfl⟩ := hm
  let d := dy
  have hd : dy^1 ∣ d := by simpa only [pow_one] using (dvd_refl dy)
  have h : (row (chartY x y (d*z)) (d*m) n).a0 =
      2^0 * d^13 * (d^6*n^12*z^19 - 66*d^5*m^2*n^10*z^16 + 495*d^4*m^4*n^8*z^13 - 924*d^3*m^6*n^6*z^10 + 12*d^3*m*n^11*x*z^15 + 495*d^2*m^8*n^4*z^7 - 220*d^2*m^3*n^9*x*z^12 - 66*d*m^10*n^2*z^4 + 792*d*m^5*n^7*x*z^9 + 380*d*n^12*y^3*z^14 + m^12*z - 792*m^7*n^5*x*z^6 - 13200*m^2*n^10*y^3*z^11) +
      2^1 * d^11 * (110*d*m^9*n^3*x*z^3 + 21780*d*m^4*n^8*y^3*z^8 - 6*m^11*n*x - 12936*m^6*n^6*y^3*z^5 + 1680*m*n^11*x*y^3*z^10) +
      2^2 * d^9 * (495*d*m^8*n^4*y^3*z^2 - 7480*d*m^3*n^9*x*y^3*z^7 + 10296*m^5*n^7*x*y^3*z^4 - 1748*n^12*y^6*z^9) +
      2^3 * d^7 * (-1188*d*m^7*n^5*x*y^3*z + 10164*d*m^2*n^10*y^6*z^6 - 2970*m^4*n^8*y^6*z^3) +
      2^4 * d^5 * (-1188*d*m^6*n^6*y^6 - 2484*d*m*n^11*x*y^6*z^5 + 5940*m^3*n^9*x*y^6*z^2) +
      2^5 * d^3 * (-3078*d*n^12*y^9*z^4 + 7128*m^2*n^10*y^9*z) +
      2^6 * d^1 * (-3888*m*n^11*x*y^9) := by
    simp only [row, Form.swap, Form.shear, Form.scale, chartY, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  change dy^13 ∣ (row (chartY x y (d*z)) (d*m) n).a0
  rw [h]
  exact (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (part 0 13 _ hd (by decide))
    (part 1 11 _ hd (by decide)))
    (part 2 9 _ hd (by decide)))
    (part 3 7 _ hd (by decide)))
    (part 4 5 _ hd (by decide)))
    (part 5 3 _ hd (by decide)))
    (part 6 1 _ hd (by decide)))

set_option maxHeartbeats 1200000 in
private lemma y1 (x y z m n : G) (hz : dy ∣ z) (hm : dy ∣ m) :
    dy^10 ∣ (row (chartY x y z) m n).a1 := by
  obtain ⟨z,rfl⟩ := hz
  obtain ⟨m,rfl⟩ := hm
  let d := dy
  have hd : dy^1 ∣ d := by simpa only [pow_one] using (dvd_refl dy)
  have h : (row (chartY x y (d*z)) (d*m) n).a1 =
      2^0 * d^10 * (-11*d^7*m*n^10*z^16 + 165*d^6*m^3*n^8*z^13 - 462*d^5*m^5*n^6*z^10 + d^5*n^11*x*z^15 + 330*d^4*m^7*n^4*z^7 - 55*d^4*m^2*n^9*x*z^12 - 55*d^3*m^9*n^2*z^4 + 330*d^3*m^4*n^7*x*z^9 + d^2*m^11*z - 462*d^2*m^6*n^5*x*z^6 - 2200*d^2*m*n^10*y^3*z^11 + 165*d*m^8*n^3*x*z^3 + 14520*d*m^3*n^8*y^3*z^8 - 11*m^10*n*x - 12936*m^5*n^6*y^3*z^5 + 280*n^11*x*y^3*z^10) +
      2^1 * d^8 * (660*d*m^7*n^4*y^3*z^2 - 3740*d*m^2*n^9*x*y^3*z^7 + 8580*m^4*n^7*x*y^3*z^4) +
      2^2 * d^6 * (-1386*d*m^6*n^5*x*y^3*z + 3388*d*m*n^10*y^6*z^6 - 1980*m^3*n^8*y^6*z^3) +
      2^3 * d^4 * (-1188*d*m^5*n^6*y^6 - 414*d*n^11*x*y^6*z^5 + 2970*m^2*n^9*x*y^6*z^2) +
      2^4 * d^2 * (2376*m*n^10*y^9*z) +
      2^5 * d^0 * (-648*n^11*x*y^9) := by
    simp only [row, Form.swap, Form.shear, Form.scale, chartY, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  change dy^10 ∣ (row (chartY x y (d*z)) (d*m) n).a1
  rw [h]
  exact (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (part 0 10 _ hd (by decide))
    (part 1 8 _ hd (by decide)))
    (part 2 6 _ hd (by decide)))
    (part 3 4 _ hd (by decide)))
    (part 4 2 _ hd (by decide)))
    (part 5 0 _ hd (by decide)))

set_option maxHeartbeats 1200000 in
private lemma y2 (x y z m n : G) (hz : dy ∣ z) (hm : dy ∣ m) :
    dy^8 ∣ (row (chartY x y z) m n).a2 := by
  obtain ⟨z,rfl⟩ := hz
  obtain ⟨m,rfl⟩ := hm
  let d := dy
  have hd : dy^1 ∣ d := by simpa only [pow_one] using (dvd_refl dy)
  have h : (row (chartY x y (d*z)) (d*m) n).a2 =
      2^0 * d^8 * (-d^8*n^10*z^16 + 45*d^7*m^2*n^8*z^13 - 210*d^6*m^4*n^6*z^10 + 210*d^5*m^6*n^4*z^7 - 10*d^5*m*n^9*x*z^12 - 45*d^4*m^8*n^2*z^4 + 120*d^4*m^3*n^7*x*z^9 + d^3*m^10*z - 252*d^3*m^5*n^5*x*z^6 - 200*d^3*n^10*y^3*z^11 + 120*d^2*m^7*n^3*x*z^3 + 3960*d^2*m^2*n^8*y^3*z^8 - 10*d*m^9*n*x - 5880*d*m^4*n^6*y^3*z^5 + 840*m^6*n^4*y^3*z^2 - 1360*m*n^9*x*y^3*z^7) +
      2^1 * d^6 * (3120*d*m^3*n^7*x*y^3*z^4 - 1512*m^5*n^5*x*y^3*z + 616*n^10*y^6*z^6) +
      2^2 * d^4 * (-540*d*m^2*n^8*y^6*z^3 - 1080*m^4*n^6*y^6) +
      2^3 * d^2 * (540*d*m*n^9*x*y^6*z^2) +
      2^4 * d^0 * (216*d*n^10*y^9*z) := by
    simp only [row, Form.swap, Form.shear, Form.scale, chartY, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  change dy^8 ∣ (row (chartY x y (d*z)) (d*m) n).a2
  rw [h]
  exact (dvd_add (dvd_add (dvd_add (dvd_add (part 0 8 _ hd (by decide))
    (part 1 6 _ hd (by decide)))
    (part 2 4 _ hd (by decide)))
    (part 3 2 _ hd (by decide)))
    (part 4 0 _ hd (by decide)))

set_option maxHeartbeats 1200000 in
private lemma y3 (x y z m n : G) (hz : dy ∣ z) (hm : dy ∣ m) :
    dy^3 ∣ (row (chartY x y z) m n).a3 := by
  obtain ⟨z,rfl⟩ := hz
  obtain ⟨m,rfl⟩ := hm
  let d := dy
  have hd : dy^1 ∣ d := by simpa only [pow_one] using (dvd_refl dy)
  have h : (row (chartY x y (d*z)) (d*m) n).a3 =
      2^0 * d^3 * (9*d^11*m*n^8*z^13 - 84*d^10*m^3*n^6*z^10 + 126*d^9*m^5*n^4*z^7 - d^9*n^9*x*z^12 - 36*d^8*m^7*n^2*z^4 + 36*d^8*m^2*n^7*x*z^9 + d^7*m^9*z - 126*d^7*m^4*n^5*x*z^6 + 84*d^6*m^6*n^3*x*z^3 + 792*d^6*m*n^8*y^3*z^8 - 9*d^5*m^8*n*x - 2352*d^5*m^3*n^6*y^3*z^5 + 504*d^4*m^5*n^4*y^3*z^2 - 136*d^4*n^9*x*y^3*z^7 + 1872*d^3*m^2*n^7*x*y^3*z^4 - 1512*d^2*m^4*n^5*x*y^3*z - 432*d*m*n^8*y^6*z^3 - 1728*m^3*n^6*y^6) +
      2^1 * d^1 * (216*d*n^9*x*y^6*z^2) := by
    simp only [row, Form.swap, Form.shear, Form.scale, chartY, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  change dy^3 ∣ (row (chartY x y (d*z)) (d*m) n).a3
  rw [h]
  exact (dvd_add (part 0 3 _ hd (by decide))
    (part 1 1 _ hd (by decide)))

set_option maxHeartbeats 1200000 in
private lemma y4 (x y z m n : G) (hz : dy ∣ z) (hm : dy ∣ m) :
    dy^2 ∣ (row (chartY x y z) m n).a4 := by
  obtain ⟨z,rfl⟩ := hz
  obtain ⟨m,rfl⟩ := hm
  let d := dy
  have hd : dy^1 ∣ d := by simpa only [pow_one] using (dvd_refl dy)
  have h : (row (chartY x y (d*z)) (d*m) n).a4 =
      2^0 * d^2 * (d^11*n^8*z^13 - 28*d^10*m^2*n^6*z^10 + 70*d^9*m^4*n^4*z^7 - 28*d^8*m^6*n^2*z^4 + 8*d^8*m*n^7*x*z^9 + d^7*m^8*z - 56*d^7*m^3*n^5*x*z^6 + 56*d^6*m^5*n^3*x*z^3 + 88*d^6*n^8*y^3*z^8 - 8*d^5*m^7*n*x - 784*d^5*m^2*n^6*y^3*z^5 + 280*d^4*m^4*n^4*y^3*z^2 + 416*d^3*m*n^7*x*y^3*z^4 - 672*d^2*m^3*n^5*x*y^3*z - 48*d*n^8*y^6*z^3 - 576*m^2*n^6*y^6) := by
    simp only [row, Form.swap, Form.shear, Form.scale, chartY, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  change dy^2 ∣ (row (chartY x y (d*z)) (d*m) n).a4
  rw [h]
  exact (part 0 2 _ hd (by decide))

set_option maxHeartbeats 1200000 in
private lemma y5 (x y z m n : G) (hz : dy ∣ z) (hm : dy ∣ m) :
    dy^1 ∣ (row (chartY x y z) m n).a5 := by
  obtain ⟨z,rfl⟩ := hz
  obtain ⟨m,rfl⟩ := hm
  let d := dy
  have hd : dy^1 ∣ d := by simpa only [pow_one] using (dvd_refl dy)
  have h : (row (chartY x y (d*z)) (d*m) n).a5 =
      2^0 * d^1 * (-7*d^10*m*n^6*z^10 + 35*d^9*m^3*n^4*z^7 - 21*d^8*m^5*n^2*z^4 + d^8*n^7*x*z^9 + d^7*m^7*z - 21*d^7*m^2*n^5*x*z^6 + 35*d^6*m^4*n^3*x*z^3 - 7*d^5*m^6*n*x - 196*d^5*m*n^6*y^3*z^5 + 140*d^4*m^3*n^4*y^3*z^2 + 52*d^3*n^7*x*y^3*z^4 - 252*d^2*m^2*n^5*x*y^3*z - 144*m*n^6*y^6) := by
    simp only [row, Form.swap, Form.shear, Form.scale, chartY, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  change dy^1 ∣ (row (chartY x y (d*z)) (d*m) n).a5
  rw [h]
  exact (part 0 1 _ hd (by decide))


private lemma commonZ (x y z m n : G) (oz : ¬ dy ∣ z) :
    let c := (row (chartZ x y z) m n).a0
    (dy ∣ c → dy^6 ∣ c ∧ dy ∣ m^2+y*n^2) ∧
      (dy^7 ∣ c → dy^12 ∣ c ∧ dy^2 ∣ m^2+y*n^2) := by
  let d := m^2+y*n^2
  let c := (row (chartZ x y z) m n).a0
  have ho : IsCoprime dy (-11*z) := by
    apply dy_prime.coprime_iff_not_dvd.mpr
    rw [← bit_zero, map_mul, bit_one oz, mul_one]
    decide
  have h1 (hc : dy ∣ c) : dy ∣ d := by
    have h := errorZ x y z m n 0 1 (by decide) (by simp)
    rw [pow_one] at h
    have hb := dvd_sub hc h
    change dy ∣ c-(c-(-11*z)*d^6) at hb
    rw [sub_sub_cancel] at hb
    exact dy_prime.dvd_of_dvd_pow (ho.dvd_of_dvd_mul_left hb)
  constructor
  · intro hc
    have hd := h1 hc
    have h := errorZ x y z m n 1 7 (by decide) (by simpa using hd)
    have he := dvd_add ((pow_dvd_pow dy (by decide : 6 ≤ 7)).trans h)
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hd 6) (-11*z))
    change dy^6 ∣ c-(-11*z)*d^6+(-11*z)*d^6 at he
    exact ⟨by rwa [sub_add_cancel] at he,hd⟩
  · intro hc
    have hd := h1 ((dvd_pow_self dy (by decide : 7 ≠ 0)).trans hc)
    have h := errorZ x y z m n 1 7 (by decide) (by simpa using hd)
    have hb := dvd_sub hc h
    change dy^7 ∣ c-(c-(-11*z)*d^6) at hb
    rw [sub_sub_cancel] at hb
    have hv : dy^7 ∣ d^6 := ho.pow_left.dvd_of_dvd_mul_left hb
    have hd2 : dy^2 ∣ d := by
      obtain ⟨e,he⟩ := hd
      rw [he,mul_pow,pow_succ dy 6] at hv
      have he' := dy_prime.dvd_of_dvd_pow ((mul_dvd_mul_iff_left
        (pow_ne_zero 6 dy_prime.ne_zero)).mp hv)
      rw [he,sq]
      exact mul_dvd_mul_left _ he'
    have hd12 : dy^12 ∣ d^6 := by
      simpa only [← pow_mul] using pow_dvd_pow_of_dvd hd2 6
    have he := dvd_add (errorZ x y z m n 2 12 (by decide) hd2)
      (dvd_mul_of_dvd_right hd12 (-11*z))
    change dy^12 ∣ c-(-11*z)*d^6+(-11*z)*d^6 at he
    exact ⟨by rwa [sub_add_cancel] at he,hd2⟩

def Good (v : Form G) : Prop := ∀ i : Slot, dy^6 ∣ (v.scale dy).get i

private lemma good_pack (v : Form G) (h0 : dy^6 ∣ v.a0)
    (h1 : dy^5 ∣ v.a1) (h2 : dy^4 ∣ v.a2) (h3 : dy^3 ∣ v.a3)
    (h4 : dy^2 ∣ v.a4) (h5 : dy^1 ∣ v.a5) : Good v := by
  intro i
  rw [Form.get_scale]
  cases i <;> simp only [Slot.deg, Form.get]
  · simpa using h0
  · rw [show 6=1+5 by decide,pow_add]; exact mul_dvd_mul_left _ h1
  · rw [show 6=2+4 by decide,pow_add]; exact mul_dvd_mul_left _ h2
  · rw [show 6=3+3 by decide,pow_add]; exact mul_dvd_mul_left _ h3
  · rw [show 6=4+2 by decide,pow_add]; exact mul_dvd_mul_left _ h4
  · rw [show 6=5+1 by decide,pow_add]; exact mul_dvd_mul_left _ h5
  all_goals exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by decide)) _

private lemma goodZ (x y z m n : G) (hd : dy ∣ m^2+y*n^2) :
    Good (row (chartZ x y z) m n) := by
  rw [← pow_one dy] at hd
  refine good_pack _ ?_ (z1 x y z m n 1 (by decide) hd)
    (z2 x y z m n 1 (by decide) hd)
    (z3 x y z m n hd) (z4 x y z m n hd) (z5 x y z m n hd)
  have h := errorZ x y z m n 1 7 (by decide) hd
  rw [pow_one] at hd
  have e := dvd_add ((pow_dvd_pow dy (by decide : 6 ≤ 7)).trans h)
    (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hd 6) (-11*z))
  rwa [sub_add_cancel] at e

private lemma goodY (x y z m n : G) (hz : dy ∣ z) (hm : dy ∣ m) :
    Good (row (chartY x y z) m n) :=
  good_pack _ ((pow_dvd_pow dy (by decide : 6 ≤ 13)).trans (y0 x y z m n hz hm))
    ((pow_dvd_pow dy (by decide : 5 ≤ 10)).trans (y1 x y z m n hz hm))
    ((pow_dvd_pow dy (by decide : 4 ≤ 8)).trans (y2 x y z m n hz hm)) (y3 x y z m n hz hm)
    (y4 x y z m n hz hm) (y5 x y z m n hz hm)


private lemma forward {a : G} {u v : Form G} (h : u.swap.scale a=v.swap) (i : Slot) :
    v.get i = a^(12-i.deg)*u.get i := by
  have e : v=(u.swap.scale a).swap := by rw [h]; rfl
  rw [e]
  cases i <;> rfl

private lemma good_pull {a : G} {u v : Form G}
    (h : u.swap.scale a=v.swap) (ha : ¬ dy ∣ a) (hv : Good v) : Good u := by
  intro i
  have e := hv i
  rw [Form.get_scale, forward h, mul_left_comm] at e
  rw [Form.get_scale]
  exact (dy_prime.coprime_iff_not_dvd.mpr ha).pow.dvd_of_dvd_mul_left e

private lemma transport {a : G} {u v : Form G}
    (h : u.swap.scale a=v.swap) (ha : ¬ dy ∣ a) (K : ℕ) :
    dy^K ∣ u.a0 ↔ dy^K ∣ v.a0 := by
  have e : v.a0=a^12*u.a0 := forward h .i0
  rw [e]
  exact ⟨fun hu => dvd_mul_of_dvd_right hu _,
    fun hv => (dy_prime.coprime_iff_not_dvd.mpr ha).pow.dvd_of_dvd_mul_left hv⟩

theorem special (f : Form G) (x y z h k : G) (cop : IsCoprime y z)
    (hz : f.scale z = (chartZ x y z).shear h)
    (hy : f.scale y = (chartY x y z).shear k) :
    ∃ r : G, Good ((f.shear r).swap) := by
  have aux (r : G) : row f r 1=(f.shear r).swap := by
    have e : f.scale 1=f := by
      refine Form.ext fun i => ?_
      rw [Form.get_scale,one_pow,one_mul]
    rw [row,e]
  by_cases ez : dy ∣ z
  · have oy : ¬dy ∣ y := fun ey => dy_prime.not_isUnit (cop.isUnit_of_dvd' ey ez)
    refine ⟨-k, ?_⟩
    rw [← aux]
    apply good_pull (row_chart hy (-k) 1) oy
    apply goodY _ _ _ _ _ ez
    rw [← bit_zero,mul_one,map_add,map_mul,map_neg,bit_one oy,one_mul,neg_add_cancel]
  · refine ⟨y-h, ?_⟩
    rw [← aux]
    apply good_pull (row_chart hz (y-h) 1) ez
    apply goodZ
    rw [← bit_zero,one_pow,mul_one,mul_one,map_add,map_pow,map_add,map_mul,map_sub,
      bit_one ez,one_mul,sub_add_cancel]
    exact (show ∀ a : ZMod 2, a^2+a = 0 by decide) _

/- The two depth levels have exponents (6,5,4) and (12,10,8).
   The Hessian then has valuation at least ten and twenty, respectively. -/
private lemma depth {a : G} {u v : Form G} {M t : G}
    (h : u.swap.scale a=v.swap) (ha : ¬ dy ∣ a) (ot : ¬dy ∣ t)
    (he : M*t^2=u.a0*u.a2-u.a1^2)
    (j : ℕ) (h0 : dy^(6*j) ∣ v.a0) (h1 : dy^(5*j) ∣ v.a1) (h2 : dy^(4*j) ∣ v.a2) :
    dy^(6*j) ∣ u.a0 ∧ dy^(10*j) ∣ M := by
  have h0' := (transport h ha _).mpr h0
  have e1 : v.a1 = a^11*u.a1 := forward h .i1
  have e2 : v.a2 = a^10*u.a2 := forward h .i2
  rw [e1] at h1
  rw [e2] at h2
  have cp := dy_prime.coprime_iff_not_dvd.mpr ha
  have h1' : dy^(5*j) ∣ u.a1 := cp.pow.dvd_of_dvd_mul_left h1
  have h2' : dy^(4*j) ∣ u.a2 := cp.pow.dvd_of_dvd_mul_left h2
  refine ⟨h0', ((dy_prime.coprime_iff_not_dvd.mpr ot).pow (n:=2)).dvd_of_dvd_mul_right ?_⟩
  rw [he]
  apply dvd_sub
  · rw [show 10*j=6*j+4*j by omega,pow_add]
    exact mul_dvd_mul h0' h2'
  · rw [show 10*j=5*j*2 by omega,pow_mul]
    exact pow_dvd_pow_of_dvd h1' 2

private lemma right_unit {a b s t : G} (cop : IsCoprime s t) (ha : ¬dy ∣ a)
    (hm : dy ∣ t → dy ∣ a*s+b*t) : ¬dy ∣ t := by
  intro ht
  have h := dvd_sub (hm ht) (dvd_mul_of_dvd_right ht b)
  rw [add_sub_cancel_right] at h
  have hs := (dy_prime.dvd_or_dvd h).resolve_left ha
  exact dy_prime.not_isUnit (cop.isUnit_of_dvd' hs ht)

private lemma support (f : Form G) (x y z h k s t : G)
    (cop : IsCoprime y z) (eq : z^5+y^3+x^2=0)
    (hz : f.scale z = (chartZ x y z).shear h)
    (hy : f.scale y = (chartY x y z).shear k)
    (st : IsCoprime s t)
    (he : (Ed.eval f s t).2*t^2 =
      (row f s t).a0*(row f s t).a2-(row f s t).a1^2)
    (ey : dy ∣ (Ed.eval f s t).2)
    (j : ℕ) (hj : j=1 ∨ j=2) (ec : dy^(6*j-5) ∣ (row f s t).a0) :
    dy^(6*j) ∣ (row f s t).a0 ∧ dy^(10*j) ∣ (Ed.eval f s t).2 := by
  by_cases ez : dy ∣ z
  · have oy : ¬dy ∣ y := fun e => dy_prime.not_isUnit (cop.isUnit_of_dvd' e ez)
    have ox : ¬dy ∣ x := by
      intro ex
      have e := congrArg bit eq
      rw [map_add,map_add,map_pow,map_pow,map_pow,bit_zero.mpr ez,
        bit_one oy,bit_zero.mpr ex,map_zero] at e
      exact (by decide : ¬ ((0:ZMod 2)^5+1^3+0^2=0)) e
    have hh := yline hy ox oy ez ey
    have ot := right_unit (b:=k) st oy (fun _ => hh)
    exact depth (row_chart hy s t) oy ot he j
      ((pow_dvd_pow dy (by omega : 6*j ≤ 13)).trans (y0 x y z _ t ez hh))
      ((pow_dvd_pow dy (by omega : 5*j ≤ 10)).trans (y1 x y z _ t ez hh))
      ((pow_dvd_pow dy (by omega : 4*j ≤ 8)).trans (y2 x y z _ t ez hh))
  · have hc := (transport (row_chart hz s t) ez _).mp ec
    have hv := commonZ x y z (z*s+h*t) t ez
    have hpair : dy^(6*j) ∣ (row (chartZ x y z) (z*s+h*t) t).a0 ∧
        dy^j ∣ (z*s+h*t)^2+y*t^2 := by
      rcases hj with rfl|rfl
      · rw [show 6*1-5=1 by decide,pow_one] at hc
        rw [pow_one]
        exact hv.1 hc
      · exact hv.2 hc
    have ot : ¬dy ∣ t := by
      apply right_unit (b:=h) st ez
      intro ht
      have hd := (dvd_pow_self dy (by omega : j ≠ 0)).trans hpair.2
      have h' := dvd_sub hd (dvd_mul_of_dvd_right (dvd_pow ht (by decide : 2 ≠ 0)) y)
      rw [add_sub_cancel_right] at h'
      exact dy_prime.dvd_of_dvd_pow h'
    exact depth (row_chart hz s t) ez ot he j hpair.1
      (z1 x y z _ t j hj hpair.2) (z2 x y z _ t j hj hpair.2)

private lemma row_map (P Q : Point) (f : Form G)
    (hf : f.map GaussianInt.toComplex = polar P Q) (s t : G) :
    (row f s t).map GaussianInt.toComplex =
    polar (add (dil s P) (dil t Q)) P := by
  have h : add (dil s P) (dil t Q) = add (dil t Q) (dil s P) := by
    apply Point.ext <;> exact add_comm _ _
  rw [row,Form.map_swap,preserves.shear,preserves.scale,hf,h,
    swap_polar P (add (dil t Q) (dil s P)),shear_polar,scale_polar]

private lemma row_hessian (P Q : Point) (hd : det P Q = 1) (f : Form G)
    (hf : f.map GaussianInt.toComplex = polar P Q) (s t : G) :
    (Ed.eval f s t).2*t^2 = (row f s t).a0*(row f s t).a2-(row f s t).a1^2 := by
  let R := add (dil s P) (dil t Q)
  have H := row_map P Q f hf s t
  have h0 : ((row f s t).a0 : ℂ) = Z R := congrArg Form.a0 H
  have h1 : ((row f s t).a1 : ℂ) = polarCoeff1 R P := congrArg Form.a1 H
  have h2 : ((row f s t).a2 : ℂ) = polarCoeff2 R P := congrArg Form.a2 H
  have hY : ((Ed.eval f s t).2 : ℂ) =
      (Ed.eval (f.map GaussianInt.toComplex) (s : ℂ) (t : ℂ)).2 :=
    congrArg Prod.snd (map_eval f s t)
  rw [hf,eval_polar,hd,one_pow,mul_one] at hY
  have hdet : det R P = -(t:ℂ) := by
    simp only [R,det,add,dil] at hd ⊢
    linear_combination -(t:ℂ)*hd
  apply GaussianInt.toComplex_injective
  rw [map_mul,map_pow,hY,map_sub,map_mul,map_pow,h0,h1,h2]
  simpa only [hdet,neg_sq] using hessian R P

private lemma polar_left (P Q : Point) (a : ℂ) (i : Slot) :
    (polar (dil a P) Q).get i = a^(12-i.deg)*(polar P Q).get i := by
  rw [swap_polar Q (dil a P),scale_polar,swap_polar P Q]
  cases i <;> rfl

private lemma dil_get (P Q : Point) {η : ℂ} (he : η^2=(dy:ℂ))
    (hn : η ≠ 0) (i : Slot) :
    (dy:ℂ)^6*(polar (dil η⁻¹ P) (dil η Q)).get i =
    ((polar P Q).scale (dy:ℂ)).get i := by
  rw [scale_polar,Form.get_scale,polar_left,Form.get_scale,← he,inv_pow]
  have e : 12-i.deg+i.deg=12 := Nat.sub_add_cancel (by cases i <;> decide)
  have h : (η^2)^6=η^(12-i.deg)*η^i.deg := by
    rw [← pow_mul,← pow_add,e]
  rw [h,← pow_mul,two_mul,pow_add]
  field_simp <;> ring

private lemma dy_nonzero : (dy:ℂ) ≠ 0 := by
  exact mt GaussianInt.toComplex_eq_zero.mp dy_prime.ne_zero

private lemma neighbor {P Q : Point} {v : Form G} (hv : v.map GaussianInt.toComplex=polar P Q)
    (good : Good v) {η : ℂ} (he : η^2=(dy:ℂ)) (hn : η ≠ 0) :
    Integral (dil η⁻¹ P) (dil η Q) := by
  refine ⟨Form.ofFn fun i => (good i).choose, Form.ext fun i => ?_⟩
  rw [Form.get_map,Form.get_ofFn]
  apply mul_left_cancel₀ (pow_ne_zero 6 dy_nonzero)
  rw [dil_get _ _ he hn,← hv,← preserves.scale,Form.get_map]
  have hm := congrArg GaussianInt.toComplex (good i).choose_spec
  rw [map_mul,map_pow] at hm
  exact hm.symm

private lemma adjacent {P Q : Point} {f : Form G} (hf : f.map GaussianInt.toComplex=polar P Q)
    (r : G) (good : Good ((f.shear r).swap)) (s t p q : G) (e : s*q-t*p=1)
    {η : ℂ} (he : η^2=(dy:ℂ)) (hn : η ≠ 0) (line : dy ∣ s-r*t) :
    Integral (dil η⁻¹ (add (dil s P) (dil t Q))) (dil η (add (dil p P) (dil q Q))) := by
  let R := add Q (dil r P)
  have hR : (f.shear r).swap.map GaussianInt.toComplex = polar R P := by
    rw [Form.map_swap,preserves.shear,hf,← shear_polar,← swap_polar]
  have h := neighbor hR good he hn
  obtain ⟨w,hw⟩ := line
  have hc : IsCoprime t w := by
    refine ⟨r*q-p,dy*q,?_⟩
    linear_combination e - q * hw
  have H := h.change_of_coprime t w (dy*q) (p-r*q) hc
  have hs : add (dil t (dil η⁻¹ R)) (dil w (dil η P)) =
      dil η⁻¹ (add (dil s P) (dil t Q)) := by
    have Hs : (s:ℂ) = (r:ℂ)*t+η^2*w := by
      rw [he,←map_mul,←map_mul,←map_add]
      exact congrArg GaussianInt.toComplex (by linear_combination hw)
    apply Point.ext <;> simp only [add,dil,R,Hs] <;> field_simp <;> ring
  have hq : add (dil (↑(dy*q : G) : ℂ) (dil η⁻¹ R))
      (dil (↑(p-r*q : G) : ℂ) (dil η P)) = dil η (add (dil p P) (dil q Q)) := by
    apply Point.ext <;> simp only [add,dil,R,map_mul,map_sub,←he] <;> field_simp <;> ring
  rwa [hs,hq] at H


private lemma det_new (P Q : Point) (hd : det P Q = 1)
    (s t p q : G) (e : s*q-t*p=1) (η : ℂ) (hn : η ≠ 0) :
    det (dil η⁻¹ (add (dil s P) (dil t Q))) (dil η (add (dil p P) (dil q Q)))=1 := by
  have ec := congrArg GaussianInt.toComplex e
  simp only [map_sub,map_mul,map_one] at ec
  calc
    _ = (η⁻¹*η) * ((s:ℂ)*q-(t:ℂ)*p) * det P Q := by
      simp only [det,dil,add]
      ring
    _ = 1 := by rw [hd,ec,inv_mul_cancel₀ hn,one_mul,one_mul]

private lemma coordinates (P Q : Point) (hd : det P Q = 1) (f : Form G)
    (hf : f.map GaussianInt.toComplex = polar P Q) (s t : G)
    (a : G) (η : ℂ) (hn : η ≠ 0) (he : η^2=(a:ℂ)) (z' y' : G)
    (hz' : Z (dil η⁻¹ (add (dil s P) (dil t Q)))=(z':ℂ))
    (hy' : Y (dil η⁻¹ (add (dil s P) (dil t Q)))=(y':ℂ)) :
    (row f s t).a0 = a^6*z' ∧ (Ed.eval f s t).2 = a^10*y' := by
  have ez : ((row f s t).map GaussianInt.toComplex).get .i0 =
      (polar (add (dil s P) (dil t Q)) P).get .i0 :=
    congrArg (fun v : Form ℂ => v.get .i0) (row_map P Q f hf s t)
  rw [Form.get_map] at ez
  have ey : ((Ed.eval f s t).2 : ℂ) =
      (Ed.eval (f.map GaussianInt.toComplex) (s : ℂ) (t : ℂ)).2 :=
    congrArg Prod.snd (map_eval f s t)
  rw [hf,eval_polar,hd,one_pow,mul_one] at ey
  rw [Z_dil,inv_pow] at hz'
  rw [Y_dil,inv_pow] at hy'
  constructor
  · apply GaussianInt.toComplex_injective
    rw [map_mul,map_pow,← he,←pow_mul]
    exact ez.trans ((inv_mul_eq_iff_eq_mul₀ (pow_ne_zero 12 hn)).mp hz')
  · apply GaussianInt.toComplex_injective
    rw [map_mul,map_pow,← he,←pow_mul]
    exact ey.trans ((inv_mul_eq_iff_eq_mul₀ (pow_ne_zero 20 hn)).mp hy')

theorem select (P Q : Point) (hd : det P Q = 1) (f : Form G)
    (hf : f.map GaussianInt.toComplex = polar P Q)
    (x y z h k : G) (cop : IsCoprime y z) (eq : z^5+y^3+x^2=0)
    (hz : f.scale z = (chartZ x y z).shear h)
    (hy : f.scale y = (chartY x y z).shear k) :
    ∃ r : G, ∀ (s t p q : G), s*q-t*p=1 →
    ∀ η : ℂ, η=1 ∨ (η^2=(dy:ℂ) ∧ dy ∣ s-r*t) →
    let R := dil η⁻¹ (add (dil s P) (dil t Q))
    let S := dil η (add (dil p P) (dil q Q))
    det R S=1 ∧ Integral R S ∧
    (∀ z' y' : G, Z R=(z':ℂ) → Y R=(y':ℂ) → dy ∣ z' → dy ∣ y' → dy^6 ∣ z' ∧ dy^10 ∣ y') := by
  obtain ⟨r,good⟩ := special f x y z h k cop hz hy
  refine ⟨r, ?_⟩
  intro s t p q e η heta
  have hn : η ≠ 0 := by
    rcases heta with he|⟨he,_⟩
    · rw [he]; exact one_ne_zero
    · intro h0
      exact dy_nonzero (by rw [←he,h0]; simp)
  refine ⟨det_new P Q hd s t p q e η hn,?_,?_⟩
  · rcases heta with he|⟨he,hl⟩
    · rw [he,inv_one,dil_one,dil_one]
      exact (show Integral P Q from ⟨f,hf⟩).change s t p q e
    · exact adjacent hf r good s t p q e he hn hl
  · intro z' y' hz' hy' dz dy'
    have st : IsCoprime s t := ⟨q,-p,by rw [mul_comm q,neg_mul,mul_comm p,←sub_eq_add_neg,e]⟩
    have H := row_hessian P Q hd f hf s t
    rcases heta with he|⟨he,_⟩
    · obtain ⟨ez,ey⟩ := coordinates P Q hd f hf s t 1 η hn
        (by rw [he,one_pow,map_one]) z' y' hz' hy'
      rw [one_pow,one_mul] at ez ey
      have hh := support f x y z h k s t cop eq hz hy st H (by rw [ey]; exact dy')
        1 (by decide) (by rw [ez,show 6*1-5=1 by decide,pow_one]; exact dz)
      rw [ez,ey] at hh
      exact hh
    · obtain ⟨ez,ey⟩ := coordinates P Q hd f hf s t dy η hn he z' y' hz' hy'
      have h7 : dy^7 ∣ (row f s t).a0 := by
        rw [ez,pow_succ dy 6]
        exact mul_dvd_mul_left _ dz
      obtain ⟨h12,h20⟩ := support f x y z h k s t cop eq hz hy st H
        (by rw [ey]; exact dvd_mul_of_dvd_right dy' _) 2 (by decide) h7
      rw [ez,show 6*2=6+6 by decide,pow_add] at h12
      rw [ey,show 10*2=10+10 by decide,pow_add] at h20
      exact ⟨(mul_dvd_mul_iff_left (pow_ne_zero _ dy_prime.ne_zero)).mp h12,
        (mul_dvd_mul_iff_left (pow_ne_zero _ dy_prime.ne_zero)).mp h20⟩

end
end GKlein.Pi
