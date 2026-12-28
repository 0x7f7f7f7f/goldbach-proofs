import Conjectures.GaussianBeal.KleinFull.Normalize
import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity
import Mathlib.Tactic.LinearCombination

open OAI.NumberTheory.Beal.Edwards
namespace GKlein.Ed
namespace AtThree

private lemma pr : Prime (3:G) := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  simpa using GaussianInt.prime_of_nat_prime_of_mod_four_eq_three 3 (by decide)

private def row (f : Form G) (m n : G) : Form G :=
  ((f.scale n).shear m).swap

private def Deep (r : Form G) : Prop :=
  (3:G)^4 ∣ r.a0 ∧ (3:G)^3 ∣ r.a1 ∧ (3:G)^2 ∣ r.a2

/- In the Z chart homogenize with b = y n² and d = x n³ − m³.
   The leading coefficient divided by z is d⁴ modulo 3. Each coefficient
   of d of degree below four supplies the missing powers of 3. -/

private def F0 (m b d : G) : G :=
  91125*b^6 + 133650*b^5*m^2 + 61560*b^4*d*m - 5265*b^4*m^4 + 193536*b^3*d^2 + 244512*b^3*d*m^3 +
  45036*b^3*m^6 + 133056*b^2*d^2*m^2 + 270864*b^2*d*m^5 + 136323*b^2*m^8 + 61440*b*d^3*m +
  120960*b*d^2*m^4 + 54432*b*d*m^7 - 5022*b*m^10 + 102400*d^4 + 268800*d^3*m^3 + 181440*d^2*m^6 -
  33480*d*m^9 - 48519*m^12

private def F1 (m b d : G) : G :=
  22275*b^5*m + 5130*b^4*d - 17145*b^4*m^3 - 35640*b^3*d*m^2 - 38610*b^3*m^5 + 22176*b^2*d^2*m +
  46332*b^2*d*m^4 + 23166*b^2*m^7 + 5120*b*d^3 - 5760*b*d^2*m^3 - 28728*b*d*m^6 - 17793*b*m^9 -
  35200*d^3*m^2 - 110880*d^2*m^5 - 115830*d*m^8 - 40149*m^11

private def F2 (m b d : G) : G :=
  2025*b^5 - 6075*b^4*m^2 - 6480*b^3*d*m - 7830*b^3*m^4 + 2016*b^2*d^2 + 4752*b^2*d*m^3 + 2106*b^2*m^6
  - 5760*b*d^2*m^2 - 12528*b*d*m^5 - 6723*b*m^8 - 6400*d^3*m - 21600*d^2*m^4 - 23760*d*m^7 - 8559*m^10

set_option maxHeartbeats 3000000 in
private lemma id0 (x y z m n : G) (e : z^5+y^3+x^2=0) :
    (row (chartZ x y z) m n).a0 = z * F0 m (y*n^2) (x*n^3-m^3) := by
  have hc : z^5= -(y^3+x^2) := by linear_combination e
  simp only [row,Form.swap,Form.shear,Form.scale,chartZ,nsmul_eq_mul,Nat.cast_ofNat,F0,
    show z^11=z*(z^5)^2 by ring,show z^6=z*z^5 by ring,hc]
  ring

set_option maxHeartbeats 3000000 in
private lemma id1 (x y z m n : G) (e : z^5+y^3+x^2=0) :
    (row (chartZ x y z) m n).a1 = z * F1 m (y*n^2) (x*n^3-m^3) := by
  have hc : z^5= -(y^3+x^2) := by linear_combination e
  simp only [row,Form.swap,Form.shear,Form.scale,chartZ,nsmul_eq_mul,Nat.cast_ofNat,F1,
    show z^11=z*(z^5)^2 by ring,show z^6=z*z^5 by ring,hc]
  ring

set_option maxHeartbeats 3000000 in
private lemma id2 (x y z m n : G) (e : z^5+y^3+x^2=0) :
    (row (chartZ x y z) m n).a2 = z * F2 m (y*n^2) (x*n^3-m^3) := by
  have hc : z^5= -(y^3+x^2) := by linear_combination e
  simp only [row,Form.swap,Form.shear,Form.scale,chartZ,nsmul_eq_mul,Nat.cast_ofNat,F2,
    show z^11=z*(z^5)^2 by ring,show z^6=z*z^5 by ring,hc]
  ring

private lemma mod3 (m b d : G) : (3:G) ∣ F0 m b d - d^4 := by
  refine ⟨30375*b^6 + 44550*b^5*m^2 + 20520*b^4*d*m - 1755*b^4*m^4 + 64512*b^3*d^2 + 81504*b^3*d*m^3 +
      15012*b^3*m^6 + 44352*b^2*d^2*m^2 + 90288*b^2*d*m^5 + 45441*b^2*m^8 + 20480*b*d^3*m + 40320*b*d^2*m^4
      + 18144*b*d*m^7 - 1674*b*m^10 + 34133*d^4 + 89600*d^3*m^3 + 60480*d^2*m^6 - 11160*d*m^9 - 16173*m^12,?_⟩
  unfold F0
  ring


private lemma div0 (m b d : G) (h : (3:G) ∣ d) : (3:G)^4 ∣ F0 m b d := by
  obtain ⟨u,rfl⟩ := h
  refine ⟨1125*b^6 + 1650*b^5*m^2 - 65*b^4*m^4 + 2280*b^4*m*u + 556*b^3*m^6 + 9056*b^3*m^3*u + 21504*b^3*u^2 +
      1683*b^2*m^8 + 10032*b^2*m^5*u + 14784*b^2*m^2*u^2 - 62*b*m^10 + 2016*b*m^7*u + 13440*b*m^4*u^2 +
      20480*b*m*u^3 - 599*m^12 - 1240*m^9*u + 20160*m^6*u^2 + 89600*m^3*u^3 + 102400*u^4,?_⟩
  unfold F0
  ring

private lemma div1 (m b d : G) (h : (3:G) ∣ d) : (3:G)^3 ∣ F1 m b d := by
  obtain ⟨u,rfl⟩ := h
  refine ⟨825*b^5*m - 635*b^4*m^3 + 570*b^4*u - 1430*b^3*m^5 - 3960*b^3*m^2*u + 858*b^2*m^7 + 5148*b^2*m^4*u +
      7392*b^2*m*u^2 - 659*b*m^9 - 3192*b*m^6*u - 1920*b*m^3*u^2 + 5120*b*u^3 - 1487*m^11 - 12870*m^8*u -
      36960*m^5*u^2 - 35200*m^2*u^3,?_⟩
  unfold F1
  ring

private lemma div2 (m b d : G) (h : (3:G) ∣ d) : (3:G)^2 ∣ F2 m b d := by
  obtain ⟨u,rfl⟩ := h
  refine ⟨225*b^5 - 675*b^4*m^2 - 870*b^3*m^4 - 2160*b^3*m*u + 234*b^2*m^6 + 1584*b^2*m^3*u + 2016*b^2*u^2 -
      747*b*m^8 - 4176*b*m^5*u - 5760*b*m^2*u^2 - 951*m^10 - 7920*m^7*u - 21600*m^4*u^2 - 19200*m*u^3,?_⟩
  unfold F2
  ring

private lemma sideZ (x y z m n : G) (e : z^5+y^3+x^2=0) (hz : ¬(3:G) ∣ z)
    (hu : (3:G) ∣ (row (chartZ x y z) m n).a0) : Deep (row (chartZ x y z) m n) := by
  rw [id0 _ _ _ _ _ e] at hu
  have hf := (pr.dvd_or_dvd hu).resolve_left hz
  have hd := dvd_sub hf (mod3 m (y*n^2) (x*n^3-m^3))
  rw [sub_sub_cancel] at hd
  have h := pr.dvd_of_dvd_pow hd
  unfold Deep
  rw [id0 _ _ _ _ _ e,id1 _ _ _ _ _ e,id2 _ _ _ _ _ e]
  exact ⟨dvd_mul_of_dvd_right (div0 _ _ _ h) _,dvd_mul_of_dvd_right (div1 _ _ _ h) _,
    dvd_mul_of_dvd_right (div2 _ _ _ h) _⟩

/- When z is a multiple of 3, the Y chart has only slot 1 nonzero
   modulo 3. The next row coefficient detects the special direction. -/

set_option maxHeartbeats 2500000 in
private lemma reducedY (x y z m n : G) (hz : (3:G) ∣ z) :
    (3:G) ∣ (row (chartY x y z) m n).a1 - x*n*m^10 := by
  obtain ⟨w,rfl⟩ := hz
  refine ⟨m^11*w - 4*m^10*n*x - 1485*m^9*n^2*w^4 + 1485*m^8*n^3*w^3*x + 240570*m^7*n^4*w^7 +
      3960*m^7*n^4*w^2*y^3 - 112266*m^6*n^5*w^6*x - 5544*m^6*n^5*w*x*y^3 - 9093546*m^5*n^6*w^10 -
      1047816*m^5*n^6*w^5*y^3 - 3168*m^5*n^6*y^6 + 2165130*m^4*n^7*w^9*x + 463320*m^4*n^7*w^4*x*y^3 +
      87687765*m^3*n^8*w^13 + 31755240*m^3*n^8*w^8*y^3 - 71280*m^3*n^8*w^3*y^6 - 9743085*m^2*n^9*w^12*x -
      5452920*m^2*n^9*w^7*x*y^3 + 71280*m^2*n^9*w^2*x*y^6 - 157837977*m*n^10*w^16 -
      129907800*m*n^10*w^11*y^3 + 3293136*m*n^10*w^6*y^6 + 38016*m*n^10*w*y^9 + 4782969*n^11*w^15*x +
      5511240*n^11*w^10*x*y^3 - 268272*n^11*w^5*x*y^6 - 6912*n^11*x*y^9,?_⟩
  simp only [row,Form.swap,Form.shear,Form.scale,chartY,nsmul_eq_mul,Nat.cast_ofNat]
  ring

set_option maxHeartbeats 2500000 in
private lemma divY0 (x y z m n : G) (hz : (3:G) ∣ z) (hm : (3:G) ∣ m) :
    (3:G)^4 ∣ (row (chartY x y z) m n).a0 := by
  obtain ⟨w,rfl⟩ := hz
  obtain ⟨u,rfl⟩ := hm
  refine ⟨14348907*n^12*w^19 + 22438620*n^12*w^14*y^3 - 1699056*n^12*w^9*y^6 - 98496*n^12*w^4*y^9 +
      6377292*n^11*u*w^15*x + 7348320*n^11*u*w^10*x*y^3 - 357696*n^11*u*w^5*x*y^6 - 9216*n^11*u*x*y^9 -
      315675954*n^10*u^2*w^16 - 259815600*n^10*u^2*w^11*y^3 + 6586272*n^10*u^2*w^6*y^6 +
      76032*n^10*u^2*w*y^9 - 38972340*n^9*u^3*w^12*x - 21811680*n^9*u^3*w^7*x*y^3 +
      285120*n^9*u^3*w^2*x*y^6 + 789189885*n^8*u^4*w^13 + 285797160*n^8*u^4*w^8*y^3 -
      641520*n^8*u^4*w^3*y^6 + 46766808*n^7*u^5*w^9*x + 10007712*n^7*u^5*w^4*x*y^3 - 491051484*n^6*u^6*w^10
      - 56582064*n^6*u^6*w^5*y^3 - 171072*n^6*u^6*y^6 - 15588936*n^5*u^7*w^6*x - 769824*n^5*u^7*w*x*y^3 +
      87687765*n^4*u^8*w^7 + 1443420*n^4*u^8*w^2*y^3 + 1443420*n^3*u^9*w^3*x - 3897234*n^2*u^10*w^4 -
      26244*n*u^11*x + 19683*u^12*w,?_⟩
  simp only [row,Form.swap,Form.shear,Form.scale,chartY,nsmul_eq_mul,Nat.cast_ofNat]
  ring

set_option maxHeartbeats 2500000 in
private lemma divY1 (x y z m n : G) (hz : (3:G) ∣ z) (hm : (3:G) ∣ m) :
    (3:G)^3 ∣ (row (chartY x y z) m n).a1 := by
  obtain ⟨w,rfl⟩ := hz
  obtain ⟨u,rfl⟩ := hm
  refine ⟨531441*n^11*w^15*x + 612360*n^11*w^10*x*y^3 - 29808*n^11*w^5*x*y^6 - 768*n^11*x*y^9 -
      52612659*n^10*u*w^16 - 43302600*n^10*u*w^11*y^3 + 1097712*n^10*u*w^6*y^6 + 12672*n^10*u*w*y^9 -
      9743085*n^9*u^2*w^12*x - 5452920*n^9*u^2*w^7*x*y^3 + 71280*n^9*u^2*w^2*x*y^6 + 263063295*n^8*u^3*w^13
      + 95265720*n^8*u^3*w^8*y^3 - 213840*n^8*u^3*w^3*y^6 + 19486170*n^7*u^4*w^9*x +
      4169880*n^7*u^4*w^4*x*y^3 - 245525742*n^6*u^5*w^10 - 28291032*n^6*u^5*w^5*y^3 - 85536*n^6*u^5*y^6 -
      9093546*n^5*u^6*w^6*x - 449064*n^5*u^6*w*x*y^3 + 58458510*n^4*u^7*w^7 + 962280*n^4*u^7*w^2*y^3 +
      1082565*n^3*u^8*w^3*x - 3247695*n^2*u^9*w^4 - 24057*n*u^10*x + 19683*u^11*w,?_⟩
  simp only [row,Form.swap,Form.shear,Form.scale,chartY,nsmul_eq_mul,Nat.cast_ofNat]
  ring

set_option maxHeartbeats 2500000 in
private lemma divY2 (x y z m n : G) (hz : (3:G) ∣ z) (hm : (3:G) ∣ m) :
    (3:G)^2 ∣ (row (chartY x y z) m n).a2 := by
  obtain ⟨w,rfl⟩ := hz
  obtain ⟨u,rfl⟩ := hm
  refine ⟨-4782969*n^10*w^16 - 3936600*n^10*w^11*y^3 + 99792*n^10*w^6*y^6 + 1152*n^10*w*y^9 -
      1771470*n^9*u*w^12*x - 991440*n^9*u*w^7*x*y^3 + 12960*n^9*u*w^2*x*y^6 + 71744535*n^8*u^2*w^13 +
      25981560*n^8*u^2*w^8*y^3 - 58320*n^8*u^2*w^3*y^6 + 7085880*n^7*u^3*w^9*x + 1516320*n^7*u^3*w^4*x*y^3
      - 111602610*n^6*u^4*w^10 - 12859560*n^6*u^4*w^5*y^3 - 38880*n^6*u^4*y^6 - 4960116*n^5*u^5*w^6*x -
      244944*n^5*u^5*w*x*y^3 + 37200870*n^4*u^6*w^7 + 612360*n^4*u^6*w^2*y^3 + 787320*n^3*u^7*w^3*x -
      2657205*n^2*u^8*w^4 - 21870*n*u^9*x + 19683*u^10*w,?_⟩
  simp only [row,Form.swap,Form.shear,Form.scale,chartY,nsmul_eq_mul,Nat.cast_ofNat]
  ring

private lemma sideY (x y z m n : G) (hz : (3:G) ∣ z) (hx : ¬(3:G) ∣ x) (hn : ¬(3:G) ∣ n)
    (hu : (3:G) ∣ (row (chartY x y z) m n).a1) : Deep (row (chartY x y z) m n) := by
  have hd := dvd_sub hu (reducedY x y z m n hz)
  rw [sub_sub_cancel] at hd
  have h := pr.dvd_of_dvd_pow ((pr.dvd_or_dvd hd).resolve_left
    (fun h => hn ((pr.dvd_or_dvd h).resolve_left hx)))
  exact ⟨divY0 _ _ _ _ _ hz h,divY1 _ _ _ _ _ hz h,divY2 _ _ _ _ _ hz h⟩

private lemma row_map {V W : Point} {f : Form G}
    (hf : f.map GaussianInt.toComplex=polar V W) (m n : G) :
    (row f m n).map GaussianInt.toComplex =
      polar (add (dil n W) (dil m V)) V := by
  rw [row,Form.map_swap,preserves.shear,preserves.scale,hf,
      swap_polar V (add (dil n W) (dil m V)),shear_polar,scale_polar]

private lemma recover {P V : Point} (z x q d : G)
    (hz : Z P= -(z:ℂ)) (hx : Y P= -(x:ℂ)) (hq : det V P=(q:ℂ))
    (dz : (3:G) ∣ z) (dx : (3:G) ∣ x) (uq : ¬(3:G) ∣ q) (ud : ¬(3:G) ∣ d)
    (r : Form G) (h : r.map GaussianInt.toComplex=polar (dil d P) V)
    (deep : (3:G) ∣ r.a0 → (3:G) ∣ r.a1 → Deep r) :
    (3:G)^4 ∣ z ∧ (3:G)^6 ∣ x := by
  have h0 : r.a0 = d^12 * (-z) := by
    apply GaussianInt.toComplex_injective
    have h₀ : (r.a0:ℂ)=Z (dil d P) := congrArg Form.a0 h
    rw [h₀,Z_dil,hz,map_mul,map_pow,map_neg]
  have h1 : r.a0*r.a2-r.a1^2 = (d^22*q^2)*(-x) := by
    apply GaussianInt.toComplex_injective
    have hdet : det (dil d P) V = -(d:ℂ)*(q:ℂ) := by
      rw [← hq]
      simp only [det,dil]
      ring
    have eq : Y (dil d P) * (det (dil d P) V)^2 =
        (polar (dil d P) V).a0 * (polar (dil d P) V).a2 - (polar (dil d P) V).a1^2 :=
      hessian _ _
    rw [← h,hdet,Y_dil,hx] at eq
    simp only [Form.map] at eq
    simp only [map_neg,map_mul,map_pow,map_sub]
    rw [← eq]
    ring
  have hu : (3:G) ∣ r.a0 := h0.symm ▸ dvd_mul_of_dvd_right (dvd_neg.mpr dz) _
  have hv : (3:G) ∣ r.a1 := by
    apply pr.dvd_of_dvd_pow (n:=2)
    have hq' := dvd_sub (dvd_mul_of_dvd_left hu r.a2)
      (show (3:G) ∣ r.a0*r.a2-r.a1^2 by rw [h1];exact dvd_mul_of_dvd_right (dvd_neg.mpr dx) _)
    rwa [sub_sub_cancel] at hq'
  obtain ⟨h₀,h₁,h₂⟩ := deep hu hv
  have hh : (3:G)^6 ∣ r.a0*r.a2-r.a1^2 := by
    have a := mul_dvd_mul h₀ h₂
    have b := pow_dvd_pow_of_dvd h₁ 2
    rw [← pow_add] at a
    rw [← pow_mul] at b
    exact dvd_sub a b
  rw [h0] at h₀
  rw [h1] at hh
  have cd := pr.coprime_iff_not_dvd.mpr ud
  have cq := pr.coprime_iff_not_dvd.mpr uq
  exact ⟨dvd_neg.mp (cd.pow.dvd_of_dvd_mul_left h₀),
    dvd_neg.mp ((cd.pow_right.mul_right cq.pow_right).pow_left.dvd_of_dvd_mul_left hh)⟩

private lemma choose {P V : Point} (z x q A B C : G)
    (hz : Z P= -(z:ℂ)) (hx : Y P= -(x:ℂ)) (hq : det V P=(q:ℂ))
    (dz : (3:G) ∣ z) (dx : (3:G) ∣ x) (uq : ¬(3:G) ∣ q)
    (hA : X V=(A:ℂ)) (hB : Y V=(B:ℂ)) (hC : Z V=(C:ℂ))
    (hi : Integral V P) (ho : (3:G) ∣ C → ¬(3:G) ∣ B) :
    (3:G)^4 ∣ z ∧ (3:G)^6 ∣ x := by
  have eq : C^5+B^3+A^2=0 := by
    apply GaussianInt.toComplex_injective
    rw [map_zero,map_add,map_add,map_pow,map_pow,map_pow,←hA,←hB,←hC]
    exact syzygy V
  obtain ⟨f,hf⟩ := hi
  have h₁ : polarCoeff1 V P=(f.a1:ℂ) := congrArg Form.a1 hf.symm
  by_cases h : (3:G) ∣ C
  · have h₂ : polarCoeff2 V P=(f.a2:ℂ) := congrArg Form.a2 hf.symm
    have h₃ : polarCoeff3 V P=(f.a3:ℂ) := congrArg Form.a3 hf.symm
    have hb := ho h
    have ha : ¬(3:G) ∣ A := by
      intro h'
      apply hb
      apply pr.dvd_of_dvd_pow (n:=3)
      rw [show B^3= -(C^5+A^2) by linear_combination eq]
      exact dvd_neg.mpr (dvd_add (dvd_pow h (by decide)) (dvd_pow h' (by decide)))
    have two : ¬ (3:G) ∣ 2 := by
      intro h'
      have hp : IsCoprime (3:G) 2 := ⟨1,-1,by decide⟩
      exact pr.not_isUnit (hp.isUnit_of_dvd' (dvd_refl _) h')
    let d := 2*B*q^2
    let m := C*f.a3-f.a1*f.a2
    let n := 2*q^3
    have ud : ¬(3:G) ∣ d := by
      have u : IsCoprime (3:G) d := ((pr.coprime_iff_not_dvd.mpr two).mul_right
        (pr.coprime_iff_not_dvd.mpr hb)).mul_right (pr.coprime_iff_not_dvd.mpr uq).pow_right
      exact pr.coprime_iff_not_dvd.mp u
    have un : ¬(3:G) ∣ n := fun e => uq (pr.dvd_of_dvd_pow ((pr.dvd_or_dvd e).resolve_left two))
    have hm : dil d P = add (dil n (WY V)) (dil m V) := by
      have hh := Y_vector V P
      rw [hq,h₁,h₂,h₃,hB,hC] at hh
      simp only [d,m,n,map_mul,map_pow,map_ofNat,map_sub]
      rw [hh]
      apply Point.ext <;> simp only [add,dil] <;> ring
    refine recover z x q d hz hx hq dz dx uq ud (row (chartY A B C) m n) ?_
      (fun _ ht => sideY A B C m n h ha un ht)
    rw [hm]
    apply row_map
    rw [preserves.map_chartY,←hA,←hB,←hC,polar_WY]
  · have hm : dil C P = add (dil q (WZ V)) (dil f.a1 V) := by
      rw [←hC,Z_vector,hq,h₁]
    refine recover z x q C hz hx hq dz dx uq h (row (chartZ A B C) f.a1 q) ?_
      (fun ht _ => sideZ A B C f.a1 q eq h ht)
    rw [hm]
    apply row_map
    rw [preserves.map_chartZ,←hA,←hB,←hC,polar_WZ]

private lemma small {d : G} (hd : d.norm.natAbs ≤ 7) (h : (3:G) ∣ d) : d=0 := by
  obtain ⟨r,rfl⟩ := h
  rw [Zsqrtd.norm_mul,Int.natAbs_mul,show (3:G).norm.natAbs=9 by decide] at hd
  have hr := GaussianInt.norm_eq_zero.mp (show r.norm=0 by omega)
  rw [hr,mul_zero]

end AtThree

open AtThree in
theorem threeBound (s : State) (e : G) (he : s.η^2=(e:ℂ))
    (hl : 1≤e.norm.natAbs) (hu : e.norm.natAbs≤2) (z x : G)
    (hz : Z s.P= -(z:ℂ)) (hx : Y s.P= -(x:ℂ)) (dz : (3:G) ∣ z) (dx : (3:G) ∣ x) :
    (3:G)^4 ∣ z ∧ (3:G)^6 ∣ x := by
  let V := dil s.η s.R
  let C := e^6 * (-s.c)
  let B := e^10 * s.a
  let A := e^15 * s.b^2
  have hC : Z V=(C:ℂ) := by
    simp only [V,C,Z_dil,s.ec,map_mul,map_pow,map_neg,← he,← pow_mul]
  have hB : Y V=(B:ℂ) := by
    simp only [V,B,Y_dil,s.ea,map_mul,map_pow,← he,← pow_mul]
  have hA : X V=(A:ℂ) := by
    simp only [V,A,X_dil,s.eb,map_mul,map_pow,← he,← pow_mul]
  have ce : IsCoprime (3:G) e := by
    apply pr.coprime_iff_not_dvd.mpr
    intro hd
    rw [small (by omega) hd] at hl
    exact (by decide : ¬1≤(0:G).norm.natAbs) hl
  have ho : (3:G) ∣ C → ¬(3:G) ∣ B := by
    intro hc hb
    exact pr.not_isUnit (s.hac.isUnit_of_dvd' (ce.pow_right.dvd_of_dvd_mul_left hb)
      (dvd_neg.mp (ce.pow_right.dvd_of_dvd_mul_left hc)))
  have uq : ¬(3:G) ∣ -s.n := by
    intro h
    have hn := small s.hn (dvd_neg.mp h)
    have hh : V=dil s.m s.P := by
      rw [show V=add (dil s.m s.P) (dil s.n s.Q) from s.hm,hn,map_zero]
      apply Point.ext <;> simp [add,dil]
    have c : C=s.m^12*(-z) := by
      apply GaussianInt.toComplex_injective
      rw [←hC,hh,Z_dil,hz,map_mul,map_pow,map_neg]
    have b : B=s.m^20*(-x) := by
      apply GaussianInt.toComplex_injective
      rw [←hB,hh,Y_dil,hx,map_mul,map_pow,map_neg]
    exact ho (by rw [c];exact dvd_mul_of_dvd_right (dvd_neg.mpr dz) _)
      (by rw [b];exact dvd_mul_of_dvd_right (dvd_neg.mpr dx) _)
  have hd : det V s.P=((-s.n:G):ℂ) := by
    rw [show V=add (dil s.m s.P) (dil s.n s.Q) from s.hm,map_neg]
    have h := s.hd
    unfold det at h ⊢
    simp only [add,dil]
    linear_combination -(s.n:ℂ)*h
  have hi : Integral V s.P := by
    obtain ⟨f,hf⟩ := s.hi
    refine ⟨row f s.m s.n,?_⟩
    rw [row_map hf]
    have h : V=add (dil s.m s.P) (dil s.n s.Q) := s.hm
    rw [h]
    congr 1
    apply Point.ext <;> exact add_comm _ _
  exact AtThree.choose z x (-s.n) A B C hz hx hd dz dx uq hA hB hC hi ho

end GKlein.Ed
