import Conjectures.GaussianBeal.KleinFull.Cubics
import Conjectures.GaussianBeal.KleinFull.Symbols

namespace GKlein.Ed
open scoped ComplexConjugate

namespace Geom

private abbrev G := GaussianInt

private lemma even (z : G) (hz : (z.re+z.im) % 2 = 0) :
    (⟨1,1⟩ : G) ∣ z := by
  refine ⟨⟨(z.re+z.im)/2,(z.im-z.re)/2⟩,?_⟩
  apply Zsqrtd.ext <;> simp only [Zsqrtd.re_mul,Zsqrtd.im_mul,one_mul,neg_one_mul] <;> omega

private lemma odd (z : G) (hz : ¬(⟨1,1⟩ : G) ∣ z) :
    (⟨1,1⟩ : G) ∣ z-1 := by
  have ht := mt (even z) hz
  apply even
  simp only [Zsqrtd.re_sub,Zsqrtd.im_sub,Zsqrtd.re_one,Zsqrtd.im_one]
  omega

private lemma other (u v w : G) (hu : ¬(⟨1,1⟩ : G) ∣ u)
    (hv : ¬(⟨1,1⟩ : G) ∣ v) (hw : (⟨1,1⟩ : G) ∣ w-1) :
    (⟨1,1⟩ : G) ∣ v - w*u := by
  rw [show v-w*u = (v-1)-((u-1)+(w-1)*u) by ring]
  exact dvd_sub (odd _ hv) (dvd_add (odd _ hu) (dvd_mul_of_dvd_left hw _))

/- In the reduced square, the larger component x controls both the
   closest point and its nearest neighbour of the opposite parity. -/
private lemma estimate (a x y : ℝ) (ha : 11/10 ≤ a) (hb : a^2 ≤ 2)
    (hx : x ≤ a/2) (hy : |y| ≤ x) (hl : a^2 ≤ 1+x^2+y^2) :
    1+x^2+y^2 ≤ 14/9 * a ∧ 1+(x-a)^2+y^2 ≤ 14/9 * a := by
  have hxy : y^2 ≤ x^2 := sq_le_sq.mpr (hy.trans (le_abs_self _))
  have ha' : a ≤ 3/2 := by nlinarith only [hb]
  have hq : a^2-28/9*a+179/81 ≤ 0 := by
    linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr ha'),ha]
  have ht : a-7/9 ≤ x := by
    have he : (a-7/9)^2 ≤ x^2 := by linarith only [hxy,hl,hq]
    exact (le_abs_self _).trans ((sq_le_sq.mp he).trans
      (abs_of_nonneg ((abs_nonneg _).trans hy)).le)
  have hne : x + (a-7/9) ≤ a := by linarith only [ha',hx]
  have h : 1+(x-a)^2+y^2 ≤ 14/9 * a := by
    linarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hne),hq,hxy]
  refine ⟨?_,h⟩
  linarith only [h, mul_nonneg (show 0 ≤ a by linarith only [ha])
    (show 0 ≤ a-2*x by linarith only [hx])]

private lemma neighbour (a x y : ℝ) (ha : 11/10 ≤ a) (hb : a^2 ≤ 2)
    (hx : |x| ≤ a/2) (hy : |y| ≤ a/2) (hl : a^2 ≤ 1+x^2+y^2) :
    1+x^2+y^2 ≤ 14/9 * a ∧
    ∃ w : G, (⟨1,1⟩ : G) ∣ w-1 ∧
      1+(x-(w.re:ℝ)*a)^2+(y-(w.im:ℝ)*a)^2 ≤ 14/9 * a := by
  rcases le_total |y| |x| with hs | hs
  · obtain ⟨h₁,h₂⟩ := estimate a |x| y ha hb hx hs (by rw [sq_abs];exact hl)
    rw [sq_abs] at h₁
    refine ⟨h₁,?_⟩
    rcases le_total 0 x with hs | hs
    · rw [abs_of_nonneg hs] at h₂
      exact ⟨⟨1,0⟩,⟨0,by decide⟩,by simpa using h₂⟩
    · rw [abs_of_nonpos hs] at h₂
      refine ⟨⟨-1,0⟩,⟨⟨-1,1⟩,by decide⟩,?_⟩
      norm_num
      linarith only [h₂]
  · obtain ⟨h₁,h₂⟩ := estimate a |y| x ha hb hy hs (by rw [sq_abs];linarith only [hl])
    rw [sq_abs] at h₁
    refine ⟨by linarith only [h₁],?_⟩
    rcases le_total 0 y with hs | hs
    · rw [abs_of_nonneg hs] at h₂
      refine ⟨⟨0,1⟩,⟨⟨0,1⟩,by decide⟩,?_⟩
      norm_num
      linarith only [h₂]
    · rw [abs_of_nonpos hs] at h₂
      refine ⟨⟨0,-1⟩,⟨⟨-1,0⟩,by decide⟩,?_⟩
      norm_num
      linarith only [h₂]

private lemma near (a x : ℝ) (ha : 0 < a) :
    ∃ m : ℤ, |x-(m:ℝ)*a| ≤ a/2 := by
  refine ⟨round (x/a),?_⟩
  rw [show x-(round (x/a):ℝ)*a = (x/a-(round (x/a):ℝ))*a by
    rw [sub_mul,div_mul_cancel₀ _ ha.ne'],abs_mul,abs_of_pos ha]
  linarith only [mul_le_mul_of_nonneg_right (abs_sub_round (x/a)) ha.le]

private lemma gram (j k l n : ℂ) :
    (‖j‖^2 + ‖k‖^2) * (‖l‖^2 + ‖n‖^2) =
      ‖j*n-k*l‖^2 + ‖conj j*l+conj k*n‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.sq_norm,
    Complex.normSq_eq_conj_mul_self, map_add, map_sub, map_mul, starRingEnd_self_apply]
  ring

private lemma project (j k l n : ℂ) (hd : j*n-k*l = 1) (a : ℝ)
    (ha : a = ‖j‖^2+‖k‖^2) :
    ∃ x y : ℝ, ∀ m : G, a*(‖l-(m:ℂ)*j‖^2+‖n-(m:ℂ)*k‖^2) =
      1+(x-(m.re:ℝ)*a)^2+(y-(m.im:ℝ)*a)^2 := by
  let z := conj j*l+conj k*n
  refine ⟨z.re,z.im,?_⟩
  intro m
  have he : (a:ℂ) = conj j*j+conj k*k := by
    rw [ha]
    simp only [Complex.ofReal_add,Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
  have hi : conj j*(l-(m:ℂ)*j)+conj k*(n-(m:ℂ)*k) = z-(m:ℂ)*(a:ℂ) := by
    rw [he]
    unfold z
    ring
  have hg := gram j k (l-(m:ℂ)*j) (n-(m:ℂ)*k)
  rw [← ha,show j*(n-(m:ℂ)*k)-k*(l-(m:ℂ)*j) = j*n-k*l by ring,hd,norm_one,
    one_pow,hi] at hg
  rw [hg,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    GaussianInt.re_toComplex,GaussianInt.im_toComplex]
  ring

private lemma adjacent (j k l n : ℂ) (hd : j*n-k*l = 1) (a : ℝ)
    (ha : a = ‖j‖^2+‖k‖^2) (hl : 11/10 ≤ a) (hb : a^2 ≤ 2)
    (hs : Cub.Shortest j k l n) :
    ∃ m w : G, (⟨1,1⟩ : G) ∣ w-1 ∧
      ‖l-(m:ℂ)*j‖^2+‖n-(m:ℂ)*k‖^2 ≤ 14/9 ∧
      ‖l-((m+w:G):ℂ)*j‖^2+‖n-((m+w:G):ℂ)*k‖^2 ≤ 14/9 := by
  have hp : 0 < a := by linarith only [hl]
  obtain ⟨x,y,h⟩ := project j k l n hd a ha
  obtain ⟨r,hr⟩ := near a x hp
  obtain ⟨s,hs'⟩ := near a y hp
  let m : G := ⟨r,s⟩
  have hm : a ≤ ‖l-(m:ℂ)*j‖^2+‖n-(m:ℂ)*k‖^2 := by
    have he := hs (-m) 1 ⟨0,1,by simp⟩
    rw [GaussianInt.toComplex_neg,GaussianInt.toComplex_one,
      show j*(-(m:ℂ))+l*1 = l-(m:ℂ)*j by ring,
      show k*(-(m:ℂ))+n*1 = n-(m:ℂ)*k by ring,← ha] at he
    exact he
  have ht := mul_le_mul_of_nonneg_left hm hp.le
  rw [← sq,h m] at ht
  obtain ⟨ho,w,hw,hw'⟩ := neighbour a _ _ hl hb hr hs' ht
  refine ⟨m,w,hw,?_,?_⟩
  · apply (mul_le_mul_iff_right₀ hp).mp
    rw [h m,mul_comm a]
    exact ho
  · apply (mul_le_mul_iff_right₀ hp).mp
    rw [h (m+w),mul_comm a,Zsqrtd.re_add,Zsqrtd.im_add,Int.cast_add,Int.cast_add]
    dsimp only [m]
    linarith only [hw']


private lemma select (a b d e : ℂ) (hd : a*e-b*d = 1) (u v : G) :
    ∃ r s : G, IsCoprime r s ∧
      (‖a*(r:ℂ)+b*(s:ℂ)‖^2 + ‖d*(r:ℂ)+e*(s:ℂ)‖^2 ≤ 11/10 ∨
        (⟨1,1⟩ : G) ∣ u*r+v*s ∧
        ‖a*(r:ℂ)+b*(s:ℂ)‖^2 + ‖d*(r:ℂ)+e*(s:ℂ)‖^2 ≤ 11/10*Real.sqrt 2) := by
  obtain ⟨r,s,t,p,hr,hb,hs⟩ := Cub.hermite a b d e (by rw [hd]; exact one_ne_zero)
  rw [hd,norm_one,one_pow,mul_one] at hb
  let j := a*(r:ℂ)+b*(s:ℂ)
  let k := d*(r:ℂ)+e*(s:ℂ)
  let l := a*(t:ℂ)+b*(p:ℂ)
  let n := d*(t:ℂ)+e*(p:ℂ)
  let A := ‖j‖^2+‖k‖^2
  change A^2 ≤ 2 at hb
  have hc : IsCoprime r s := ⟨p,-t,by linear_combination hr⟩
  by_cases ha : A ≤ 11/10
  · exact ⟨r,s,hc,Or.inl ha⟩
  have hroot : (14:ℝ)/9 ≤ 11/10*Real.sqrt 2 := by
    have h : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
    nlinarith only [h,Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  by_cases h₁ : (⟨1,1⟩ : G) ∣ u*r+v*s
  · have ht : A ≤ 14/9 := by nlinarith only [hb]
    exact ⟨r,s,hc,Or.inr ⟨h₁,ht.trans hroot⟩⟩
  have he : j*n-k*l = 1 := by
    have h := congrArg GaussianInt.toComplex hr
    simp only [map_sub,map_mul,map_one] at h
    calc
      _ = (a*e-b*d)*((r:ℂ)*(p:ℂ)-(t:ℂ)*(s:ℂ)) := by unfold j k l n;ring
      _ = _ := by rw [hd,h,one_mul]
  obtain ⟨m,w,hw,hm,hw'⟩ := adjacent j k l n he A rfl (le_of_not_ge ha) hb hs
  have hsel : ∃ z : G, (⟨1,1⟩ : G) ∣ u*t+v*p - z*(u*r+v*s) ∧
      ‖l-(z:ℂ)*j‖^2+‖n-(z:ℂ)*k‖^2 ≤ 14/9 := by
    by_cases ht : (⟨1,1⟩ : G) ∣ u*t+v*p - m*(u*r+v*s)
    · exact ⟨m,ht,hm⟩
    · refine ⟨m+w,?_,hw'⟩
      rw [add_mul,← sub_sub]
      exact other _ _ _ h₁ ht hw
  obtain ⟨z,hz,hz'⟩ := hsel
  refine ⟨t-z*r,p-z*s,⟨-s,r,by linear_combination hr⟩,Or.inr ⟨?_,?_⟩⟩
  · rw [show u*(t-z*r)+v*(p-z*s) = u*t+v*p-z*(u*r+v*s) by ring]
    exact hz
  · simp only [GaussianInt.toComplex_sub,GaussianInt.toComplex_mul]
    rw [show a*((t:ℂ)-(z:ℂ)*(r:ℂ))+b*((p:ℂ)-(z:ℂ)*(s:ℂ)) = l-(z:ℂ)*j by
          unfold l j;ring,
        show d*((t:ℂ)-(z:ℂ)*(r:ℂ))+e*((p:ℂ)-(z:ℂ)*(s:ℂ)) = n-(z:ℂ)*k by
          unfold n k;ring]
    exact hz'.trans hroot

end Geom

/-- A primitive short column in the original lattice or in the prescribed
    dyadic neighbour, before the square-root rescaling. -/
theorem shortColumn (P Q : Point) (hd : det P Q = 1) (u v : GaussianInt) :
    ∃ s t : GaussianInt, IsCoprime s t ∧
      (len (add (dil (s:ℂ) P) (dil (t:ℂ) Q)) ≤ 11/10 ∨
        (⟨1,1⟩ : GaussianInt) ∣ u*s+v*t ∧
        len (add (dil (s:ℂ) P) (dil (t:ℂ) Q)) ≤ 11/10*Real.sqrt 2) := by
  obtain ⟨s,t,hc,ht⟩ := Geom.select P.u Q.u P.v Q.v
    (by rw [mul_comm Q.u P.v]; exact hd) u v
  refine ⟨s,t,hc,?_⟩
  simp only [len,add,dil]
  rw [mul_comm (s:ℂ) P.u,mul_comm (s:ℂ) P.v,mul_comm (t:ℂ) Q.u,mul_comm (t:ℂ) Q.v]
  exact ht

end GKlein.Ed
