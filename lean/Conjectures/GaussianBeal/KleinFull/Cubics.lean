import Mathlib

namespace GKlein.Cub

abbrev G := GaussianInt

def N (x : G) : ℕ := x.norm.natAbs

structure Form where
  a : G
  b : G
  d : G
  e : G

def V (f : Form) (p q : G) : G :=
  f.a*p^3 + 3*f.b*p^2*q + 3*f.d*p*q^2 + f.e*q^3

def H (f : Form) (p q : G) : G :=
  (f.b^2 - f.a*f.d)*p^2 + (f.b*f.d - f.a*f.e)*p*q + (f.d^2 - f.b*f.e)*q^2

def M (f : Form) : G := f.b^2 - f.a*f.d

def U2 (f : Form) : G := 2*f.b^3 - 3*f.a*f.b*f.d + f.a^2*f.e

def Disc (f : Form) : G :=
  (f.a*f.e)^2 - 6*f.a*f.b*f.d*f.e + 4*f.a*f.d^3 + 4*f.b^3*f.e - 3*(f.b*f.d)^2

/-- A half-Jacobian with an integral multiple of the original cubic removed. -/
def J (f : Form) (p q : G) : G :=
  (f.b^3 - 2*f.a*f.b*f.d)*p^3 - 3*f.a*f.d^2*p^2*q +
    3*(f.b^2*f.e - f.a*f.d*f.e - f.b*f.d^2)*p*q^2 +
    (f.b*f.d*f.e - f.d^3 - f.a*f.e^2)*q^3

def UAt (f : Form) (p q : G) : G :=
  2*J f p q + (f.b*f.d+f.a*f.e)*V f p q

def Minimal (c : G) (f : Form) : Prop :=
  ∃ C L : ℝ, 0 ≤ C ∧ C^2 = (N c : ℝ) ∧ 0 ≤ L ∧ L^2 ≤ 8*C ∧
    2*L^3 = (N (U2 f) : ℝ) + 4*C*(N f.a : ℝ) + 6*L*(N (M f) : ℝ) ∧
    ∀ r s : G, IsCoprime r s →
      2*L^3 ≤ (N (UAt f r s) : ℝ) + 4*C*(N (V f r s) : ℝ) + 6*L*(N (H f r s) : ℝ)

/- Cubic reduction adapted from the Gaussian quartic descent. We keep
   the input Hessian exactly, and allow arbitrary common divisors. -/
structure Hit (c x : G) (f : Form) (p q : G) : Prop where
  dc : Disc f = 4*c
  ma : N (M f)^2 ≤ 4*N c
  aa : N f.a^4 ≤ 1024*N c
  value : V f p q = c^2
  hess : H f p q = x
  minimal : Minimal c f
  content : ∀ (l : G) (m : ℕ), Prime l → l^(3*m) ∣ c^2 → l^(2*m) ∣ x →
    l^m ∣ p ∧ l^m ∣ q

def Reg (z : G) : Prop := 0 < z.re ∧ 0 ≤ z.im

def Rep (z t : G) : Prop :=
  (0 ≤ (z * star t).re ∧ (z * star t).re < t.norm) ∧
  (0 ≤ (z * star t).im ∧ (z * star t).im < t.norm)

def front (z : G) : Bool := decide (0 < z.re ∨ z.re = 0 ∧ 0 ≤ z.im)

def stride (a : G) : G :=
  if a.re % 2 = 0 ∧ a.im % 2 = 0 then 1 else
  if a.re % 2 = 1 ∧ a.im % 2 = 1 then ⟨1,1⟩ else 2

def orient (a : G) : G := star (a^2 * stride a)

def Canon (f : Form) : Prop :=
  (Reg f.a ∧ Rep f.b f.a ∧ front ((U2 f)*orient f.a) = true) ∨
  (f.a = 0 ∧ Reg f.b ∧ Rep f.d (2 * f.b))

end GKlein.Cub

namespace GKlein.Cub

def Shortest (j k l n : ℂ) : Prop :=
  ∀ r s : G, IsCoprime r s →
    ‖j‖^2 + ‖k‖^2 ≤ ‖j*(r:ℂ)+l*(s:ℂ)‖^2 + ‖k*(r:ℂ)+n*(s:ℂ)‖^2

set_option maxHeartbeats 1600000 in
theorem uAt_square (f : Form) (r s : G) :
    UAt f r s ^ 2 = 4*H f r s^3 + Disc f * V f r s^2 := by
  unfold UAt J H Disc V
  ring

namespace Least

theorem castN (z : G) : (N z : ℝ) = ‖(z : ℂ)‖ ^ 2 := by
  have hz : (z.norm : ℝ) = ‖(z : ℂ)‖ ^ 2 := by
    rw [GaussianInt.intCast_real_norm, Complex.normSq_eq_norm_sq]
  calc
    (N z : ℝ) = |(z.norm : ℝ)| := by
      unfold N
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    _ = ‖(z : ℂ)‖ ^ 2 := by rw [hz, abs_of_nonneg (sq_nonneg _)]

theorem length_id (c : G) (f : Form) (hD : Disc f = 4*c) (δ : ℂ)
    (hd : δ^2 = (c:ℂ)) (r s : G) (x y : ℂ)
    (hh : (H f r s : ℂ) = x*y) (hv : 2*δ*(V f r s:ℂ) = x^3-y^3) :
    2*(‖x‖^2+‖y‖^2)^3 =
      (N (UAt f r s) : ℝ) + 4*‖δ‖^2*(N (V f r s) : ℝ) +
        6*(‖x‖^2+‖y‖^2)*(N (H f r s) : ℝ) := by
  have hsq : (UAt f r s:ℂ)^2 = (x^3+y^3)^2 := by
    calc
      _ = ((4*H f r s^3 + Disc f * V f r s^2 : G) : ℂ) := by
        rw [← uAt_square, map_pow]
      _ = 4*(x*y)^3 + (2*δ*(V f r s:ℂ))^2 := by
        rw [hD]
        simp only [map_add, map_mul, map_pow, map_ofNat, hh, ← hd]
        ring
      _ = _ := by rw [hv]; ring
  have hu : ‖(UAt f r s:ℂ)‖ = ‖x^3+y^3‖ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · rw [h]
    · rw [h, norm_neg]
  have hn : ‖x^3-y^3‖^2 = 4*‖δ‖^2*‖(V f r s:ℂ)‖^2 := by
    rw [← hv, norm_mul, norm_mul, show ‖(2:ℂ)‖ = 2 by norm_num]
    ring
  rw [castN, castN, castN, hu, ← hn, parallelogram_law_with_norm ℝ,
      hh, norm_mul, norm_pow, norm_pow]
  ring

theorem compare (x y z B A : ℝ) (hp : 0 ≤ x) (hl : x ≤ y)
    (hz : 0 ≤ z) (hm : 4*z ≤ y^2) (he : 2*y^3 = B + A + 6*y*z) :
    2*x^3 ≤ B + A + 6*x*z := by
  have hu : 0 ≤ y^2 + y*x + x^2 - 3*z := by
    linarith only [mul_nonneg (hp.trans hl) hp, sq_nonneg x, hz, hm]
  nlinarith only [he, mul_nonneg (sub_nonneg.mpr hl) hu]

theorem make (c : G) (f : Form) (hD : Disc f = 4*c) (δ j k l n : ℂ)
    (hd : δ^2 = (c:ℂ))
    (hlen : (‖j‖^2+‖k‖^2)^2 ≤ 2*‖-2*δ‖^2)
    (hmin : Shortest j k l n)
    (ev : ∀ r s : G,
      (H f r s : ℂ) = (j*(r:ℂ)+l*(s:ℂ))*(k*(r:ℂ)+n*(s:ℂ)) ∧
      2*δ*(V f r s:ℂ) = (j*(r:ℂ)+l*(s:ℂ))^3 - (k*(r:ℂ)+n*(s:ℂ))^3) :
    Minimal c f := by
  have hp : 0 ≤ ‖j‖^2 + ‖k‖^2 := by positivity
  refine ⟨‖δ‖^2, ‖j‖^2+‖k‖^2, sq_nonneg _, ?_, hp, ?_, ?_, ?_⟩
  · rw [castN, ← hd, norm_pow]
  · refine hlen.trans (le_of_eq ?_)
    rw [norm_mul, norm_neg, show ‖(2:ℂ)‖ = 2 by norm_num]
    ring
  · have hh : H f 1 0 = M f := by simp [H, M]
    have hv : V f 1 0 = f.a := by simp [V]
    have hu : UAt f 1 0 = U2 f := by simp [UAt, J, V, U2]; ring
    obtain ⟨he,ve⟩ := ev 1 0
    have h := length_id c f hD δ hd 1 0 _ _ he ve
    rw [hu, hv, hh] at h
    simpa only [map_one, map_zero, mul_one, mul_zero, add_zero] using h
  · intro r s hcop
    obtain ⟨he,ve⟩ := ev r s
    have h := length_id c f hD δ hd r s _ _ he ve
    refine compare _ _ _ _ _ hp (hmin r s hcop) (by positivity) ?_ h
    rw [castN, he, norm_mul]
    exact (by
      nlinarith only [sq_nonneg (‖j*(r:ℂ)+l*(s:ℂ)‖^2 - ‖k*(r:ℂ)+n*(s:ℂ)‖^2)])

theorem transfer {c : G} {f g : Form} (h : Minimal c f)
    (hd : Disc g = Disc f) (hu : N (U2 g) = N (U2 f))
    (ha : N g.a = N f.a) (hm : N (M g) = N (M f))
    (ht : ∀ r s : G, IsCoprime r s → ∃ p q : G, IsCoprime p q ∧
      V g r s = V f p q ∧ H g r s = H f p q) : Minimal c g := by
  obtain ⟨C,L,h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  refine ⟨C,L,h₁,h₂,h₃,h₄,by rw [hu,ha,hm]; exact h₅,?_⟩
  intro r s hcop
  obtain ⟨p,q,hpq,hv,hh⟩ := ht r s hcop
  have usq : UAt g r s ^ 2 = UAt f p q ^ 2 := by
    rw [uAt_square, uAt_square, hv, hh, hd]
  have uh : N (UAt g r s) = N (UAt f p q) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp usq with e | e
    · rw [e]
    · simp only [e, N, Zsqrtd.norm_neg]
  rw [uh, hv, hh]
  exact h₆ p q hpq

end Least

end GKlein.Cub

namespace GKlein.Cub

open scoped ComplexConjugate

namespace Hermite

private theorem gram (j k l n : ℂ) :
    (‖j‖^2 + ‖k‖^2) * (‖l‖^2 + ‖n‖^2) =
      ‖j*n-k*l‖^2 + ‖conj j*l+conj k*n‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.sq_norm,
    Complex.normSq_eq_conj_mul_self, map_add, map_sub, map_mul, starRingEnd_self_apply]
  ring

theorem det_bound (j k l n : ℂ) :
    ‖j*n-k*l‖^2 ≤ (‖j‖^2 + ‖k‖^2) * (‖l‖^2 + ‖n‖^2) := by
  rw [gram]
  exact le_add_of_nonneg_right (sq_nonneg _)

private theorem box (B : ℝ) : {z : G | ‖(z : ℂ)‖^2 ≤ B}.Finite := by
  let m : ℤ := ⌈Real.sqrt B⌉
  have hI := Set.finite_Icc (-m) m
  refine ((hI.prod hI).image (fun p : ℤ × ℤ => (⟨p.1,p.2⟩ : G))).subset ?_
  intro z hz
  change ‖(z : ℂ)‖^2 ≤ B at hz
  have hb : ‖(z : ℂ)‖ ≤ (m : ℝ) := (Real.le_sqrt_of_sq_le hz).trans (Int.le_ceil _)
  have aux (u : ℤ) (hu : |(u : ℝ)| ≤ ‖(z : ℂ)‖) : u ∈ Set.Icc (-m) m := by
    have h : |u| ≤ m := by exact_mod_cast hu.trans hb
    exact abs_le.mp h
  refine ⟨(z.re,z.im), ⟨aux z.re ?_, aux z.im ?_⟩, rfl⟩
  · rw [GaussianInt.intCast_re]
    exact Complex.abs_re_le_norm _
  · rw [GaussianInt.intCast_im]
    exact Complex.abs_im_le_norm _

-- Both inverse coordinates are bounded on every sublevel set.
private theorem bounded (a b d e : ℂ) (h : a*e-b*d ≠ 0) :
    Northcott (fun p : G × G =>
      ‖a*(p.1 : ℂ)+b*(p.2 : ℂ)‖^2 + ‖d*(p.1 : ℂ)+e*(p.2 : ℂ)‖^2) := by
  constructor
  intro B
  have hd : 0 < ‖a*e-b*d‖^2 := pow_pos (norm_pos_iff.mpr h) 2
  refine ((box (B * (‖b‖^2 + ‖e‖^2) / ‖a*e-b*d‖^2)).prod
    (box ((‖a‖^2 + ‖d‖^2) * B / ‖a*e-b*d‖^2))).subset ?_
  rintro ⟨r,s⟩ hrs
  let u := a*(r : ℂ) + b*(s : ℂ)
  let v := d*(r : ℂ) + e*(s : ℂ)
  change ‖u‖^2 + ‖v‖^2 ≤ B at hrs
  constructor
  · change ‖(r : ℂ)‖^2 ≤ B * (‖b‖^2 + ‖e‖^2) / ‖a*e-b*d‖^2
    apply (le_div_iff₀ hd).2
    have h₁ := det_bound u v b e
    rw [show u*e-v*b = (r : ℂ)*(a*e-b*d) by dsimp only [u,v]; ring,
        Complex.norm_mul, mul_pow] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_right hrs (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  · change ‖(s : ℂ)‖^2 ≤ (‖a‖^2 + ‖d‖^2) * B / ‖a*e-b*d‖^2
    apply (le_div_iff₀ hd).2
    have h₂ := det_bound a d u v
    rw [show a*v-d*u = (s : ℂ)*(a*e-b*d) by dsimp only [u,v]; ring,
        Complex.norm_mul, mul_pow] at h₂
    exact h₂.trans (mul_le_mul_of_nonneg_left hrs (add_nonneg (sq_nonneg _) (sq_nonneg _)))

-- Minimize among first columns of determinant-one bases.
private theorem minimum (a b d e : ℂ) (h : a*e-b*d ≠ 0) :
    ∃ r s r' s' : G, r*s' - r'*s = 1 ∧
      ∀ u v i j : G, u*j - i*v = 1 →
        ‖a*(r:ℂ)+b*(s:ℂ)‖^2 + ‖d*(r:ℂ)+e*(s:ℂ)‖^2 ≤
        ‖a*(u:ℂ)+b*(v:ℂ)‖^2 + ‖d*(u:ℂ)+e*(v:ℂ)‖^2 := by
  let f := fun p : G × G =>
    ‖a*(p.1 : ℂ)+b*(p.2 : ℂ)‖^2 + ‖d*(p.1 : ℂ)+e*(p.2 : ℂ)‖^2
  let S : Set (G × G) := {p | ∃ i j : G, p.1*j - i*p.2 = 1}
  have hS : S.Nonempty := ⟨(1,0), 0, 1, by simp⟩
  letI : Northcott f := bounded a b d e h
  obtain ⟨⟨r,s⟩, hm, hbest⟩ := Northcott.exists_min_image f S hS
  obtain ⟨r',s',hd⟩ := hm
  refine ⟨r,s,r',s',hd,?_⟩
  intro u v i j hij
  exact hbest (u,v) ⟨i,j,hij⟩

private theorem nearest (x : ℂ) : ∃ m : G, ‖x-(m:ℂ)‖^2 ≤ (1:ℝ)/2 := by
  refine ⟨⟨round x.re, round x.im⟩,?_⟩
  have half (t : ℝ) : (t - (round t : ℝ))^2 ≤ ((1:ℝ)/2)^2 := by
    apply sq_le_sq.mpr
    rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    exact abs_sub_round t
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    GaussianInt.re_toComplex, GaussianInt.im_toComplex]
  linarith only [half x.re, half x.im]

private theorem length (j k l n : ℂ) (hd : j*n-k*l ≠ 0)
    (hmin : ∀ m : G, ‖j‖^2 + ‖k‖^2 ≤ ‖l-(m:ℂ)*j‖^2 + ‖n-(m:ℂ)*k‖^2) :
    (‖j‖^2 + ‖k‖^2)^2 ≤ 2 * ‖j*n-k*l‖^2 := by
  let L := ‖j‖^2 + ‖k‖^2
  let X := conj j*l + conj k*n
  have hp : 0 < L := by
    have ht := lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hd) 2) (det_bound j k l n)
    exact pos_of_mul_pos_left ht (add_nonneg (sq_nonneg _) (sq_nonneg _))
  obtain ⟨m, hm⟩ := nearest (X / (L : ℂ))
  have hi : conj j*(l-(m:ℂ)*j) + conj k*(n-(m:ℂ)*k) =
      (X/(L:ℂ) - (m:ℂ)) * (L:ℂ) := by
    rw [sub_mul, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')]
    have hc : (L:ℂ) = conj j*j + conj k*k := by
      simp only [L, Complex.ofReal_add, Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
    rw [hc]
    dsimp only [X]
    ring
  have hg := gram j k (l-(m:ℂ)*j) (n-(m:ℂ)*k)
  rw [show j*(n-(m:ℂ)*k) - k*(l-(m:ℂ)*j) = j*n-k*l by ring,
      hi, Complex.norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp] at hg
  have h₀ := mul_le_mul_of_nonneg_right hm (sq_nonneg L)
  have h₁ := mul_le_mul_of_nonneg_left (hmin m) hp.le
  dsimp only [L] at h₀ h₁ hg
  linarith only [h₀,h₁,hg]

end Hermite

theorem hermite (a b d e : ℂ) (h : a*e-b*d ≠ 0) :
    ∃ r s r' s' : G, r*s' - r'*s = 1 ∧
      (‖a*(r:ℂ)+b*(s:ℂ)‖^2 + ‖d*(r:ℂ)+e*(s:ℂ)‖^2)^2 ≤
        2 * ‖a*e-b*d‖^2 ∧
      Shortest (a*(r:ℂ)+b*(s:ℂ)) (d*(r:ℂ)+e*(s:ℂ))
        (a*(r':ℂ)+b*(s':ℂ)) (d*(r':ℂ)+e*(s':ℂ)) := by
  obtain ⟨r,s,r',s',hs,hmin⟩ := Hermite.minimum a b d e h
  refine ⟨r,s,r',s',hs,?_,?_⟩
  swap
  · intro p q hpq
    obtain ⟨u,v,huv⟩ := hpq
    have hc : (r*p+r'*q)*(s'*u-s*v) - (r'*u-r*v)*(s*p+s'*q) = 1 := by
      calc
        _ = (r*s'-r'*s)*(u*p+v*q) := by ring
        _ = 1 := by rw [hs, huv, one_mul]
    have h₁ := hmin _ _ _ _ hc
    simp only [GaussianInt.toComplex_add, GaussianInt.toComplex_mul] at h₁
    have aux (x y : ℂ) :
        x*((r:ℂ)*(p:ℂ)+(r':ℂ)*(q:ℂ)) + y*((s:ℂ)*(p:ℂ)+(s':ℂ)*(q:ℂ)) =
        (x*(r:ℂ)+y*(s:ℂ))*(p:ℂ) + (x*(r':ℂ)+y*(s':ℂ))*(q:ℂ) := by ring
    rw [aux a b, aux d e] at h₁
    exact h₁
  have hd : (r:ℂ)*(s':ℂ) - (r':ℂ)*(s:ℂ) = 1 := by
    simpa only [GaussianInt.toComplex_sub, GaussianInt.toComplex_mul,
      GaussianInt.toComplex_one] using congrArg GaussianInt.toComplex hs
  let j := a*(r:ℂ) + b*(s:ℂ)
  let k := d*(r:ℂ) + e*(s:ℂ)
  let l := a*(r':ℂ) + b*(s':ℂ)
  let n := d*(r':ℂ) + e*(s':ℂ)
  have he : j*n-k*l = a*e-b*d := by
    calc
      _ = (a*e-b*d)*((r:ℂ)*(s':ℂ) - (r':ℂ)*(s:ℂ)) := by
        dsimp only [j,k,l,n]
        ring
      _ = _ := by rw [hd,mul_one]
  rw [← he]
  apply Hermite.length j k l n (by rw [he]; exact h)
  intro m
  have hm := hmin (r'-m*r) (s'-m*s) (-r) (-s) (by rw [← hs]; ring)
  simp only [GaussianInt.toComplex_sub, GaussianInt.toComplex_mul] at hm
  rw [show a*((r':ℂ)-(m:ℂ)*(r:ℂ)) + b*((s':ℂ)-(m:ℂ)*(s:ℂ)) = l-(m:ℂ)*j by
        dsimp only [l,j]; ring,
      show d*((r':ℂ)-(m:ℂ)*(r:ℂ)) + e*((s':ℂ)-(m:ℂ)*(s:ℂ)) = n-(m:ℂ)*k by
        dsimp only [n,k]; ring] at hm
  exact hm

end GKlein.Cub

namespace GKlein.Cub

/- The denominator τ is the negative of the oriented determinant. -/
private theorem cubicHessian (τ j k l n a b d e : ℂ)
    (nz : τ ≠ 0) (ht : τ = k*l-j*n)
    (ha : τ*a = j^3-k^3) (hb : τ*b = j^2*l-k^2*n)
    (hd : τ*d = j*l^2-k*n^2) (he : τ*e = l^3-n^3) :
    b^2-a*d = j*k ∧ b*d-a*e = j*n+k*l ∧ d^2-b*e = l*n := by
  refine ⟨?_, ?_, ?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero 2 nz)
    calc
      τ^2*(b^2-a*d) = (τ*b)^2-(τ*a)*(τ*d) := by ring
      _ = τ^2*(j*k) := by rw [hb, ha, hd, ht]; ring
  · apply mul_left_cancel₀ (pow_ne_zero 2 nz)
    calc
      τ^2*(b*d-a*e) = (τ*b)*(τ*d)-(τ*a)*(τ*e) := by ring
      _ = τ^2*(j*n+k*l) := by rw [hb, hd, ha, he, ht]; ring
  · apply mul_left_cancel₀ (pow_ne_zero 2 nz)
    calc
      τ^2*(d^2-b*e) = (τ*d)^2-(τ*b)*(τ*e) := by ring
      _ = τ^2*(l*n) := by rw [hd, hb, he, ht]; ring

private theorem cubicInvariant (τ j k l n a b d e : ℂ)
    (nz : τ ≠ 0) (ht : τ = k*l-j*n)
    (ha : τ*a = j^3-k^3) (hb : τ*b = j^2*l-k^2*n)
    (hd : τ*d = j*l^2-k*n^2) (he : τ*e = l^3-n^3) :
    2*b^3-3*a*b*d+a^2*e = j^3+k^3 := by
  apply mul_left_cancel₀ (pow_ne_zero 3 nz)
  calc
    τ^3*(2*b^3-3*a*b*d+a^2*e) =
        2*(τ*b)^3-3*(τ*a)*(τ*b)*(τ*d)+(τ*a)^2*(τ*e) := by ring
    _ = τ^3*(j^3+k^3) := by rw [hb, ha, hd, he, ht]; ring

private theorem cubicDisc (j k l n a b d e : ℂ)
    (hm : b^2-a*d = j*k) (hl : b*d-a*e = j*n+k*l)
    (hn : d^2-b*e = l*n) :
    (a*e)^2-6*a*b*d*e+4*a*d^3+4*b^3*e-3*(b*d)^2 = (j*n-k*l)^2 := by
  calc
    (a*e)^2-6*a*b*d*e+4*a*d^3+4*b^3*e-3*(b*d)^2 =
        (b*d-a*e)^2-4*(b^2-a*d)*(d^2-b*e) := by ring
    _ = (j*n-k*l)^2 := by rw [hm, hl, hn]; ring

private theorem cubicEval (τ j k l n a b d e p q : ℂ)
    (ha : τ*a = j^3-k^3) (hb : τ*b = j^2*l-k^2*n)
    (hd : τ*d = j*l^2-k*n^2) (he : τ*e = l^3-n^3) :
    τ*(a*p^3+3*b*p^2*q+3*d*p*q^2+e*q^3) =
      (j*p+l*q)^3-(k*p+n*q)^3 := by
  calc
    τ*(a*p^3+3*b*p^2*q+3*d*p*q^2+e*q^3) =
        (τ*a)*p^3+3*(τ*b)*p^2*q+3*(τ*d)*p*q^2+(τ*e)*q^3 := by ring
    _ = (j*p+l*q)^3-(k*p+n*q)^3 := by rw [ha, hb, hd, he]; ring

theorem cubicFacts (c : G) (δ j k l n : ℂ) (hd : δ^2 = (c : ℂ)) (hd0 : δ ≠ 0)
    (det : j*n-k*l = -2*δ) (f : Form)
    (ha : 2*δ*(f.a:ℂ) = j^3-k^3)
    (hb : 2*δ*(f.b:ℂ) = j^2*l-k^2*n)
    (hD : 2*δ*(f.d:ℂ) = j*l^2-k*n^2)
    (he : 2*δ*(f.e:ℂ) = l^3-n^3) :
    Disc f = 4*c ∧ (M f : ℂ) = j*k ∧
    ∀ p q : G,
      (H f p q : ℂ) = (j*(p:ℂ)+l*(q:ℂ))*(k*(p:ℂ)+n*(q:ℂ)) ∧
      2*δ*(V f p q : ℂ) =
        (j*(p:ℂ)+l*(q:ℂ))^3 - (k*(p:ℂ)+n*(q:ℂ))^3 := by
  have nz : 2*δ ≠ 0 := mul_ne_zero (by norm_num) hd0
  have ht : 2*δ = k*l-j*n := by
    calc
      2*δ = -(j*n-k*l) := by rw [det]; ring
      _ = k*l-j*n := by ring
  obtain ⟨hm, hl, hn⟩ := cubicHessian (2*δ) j k l n
    (f.a:ℂ) (f.b:ℂ) (f.d:ℂ) (f.e:ℂ) nz ht ha hb hD he
  refine ⟨?_, ?_, ?_⟩
  · apply GaussianInt.toComplex_injective
    simp only [Disc, map_mul, map_pow, map_sub, map_add, map_ofNat]
    rw [cubicDisc j k l n (f.a:ℂ) (f.b:ℂ) (f.d:ℂ) (f.e:ℂ) hm hl hn, det, ← hd]
    ring
  · change GaussianInt.toComplex (M f) = j*k
    simpa only [M, map_sub, map_pow, map_mul] using hm
  · intro p q
    constructor
    · change GaussianInt.toComplex (H f p q) = _
      simp only [H, map_add, map_sub, map_mul, map_pow]
      rw [hm, hl, hn]
      ring
    · change 2*δ*GaussianInt.toComplex (V f p q) = _
      simp only [V, map_add, map_mul, map_pow, map_ofNat]
      exact cubicEval (2*δ) j k l n (f.a:ℂ) (f.b:ℂ) (f.d:ℂ) (f.e:ℂ)
        (p:ℂ) (q:ℂ) ha hb hD he

end GKlein.Cub

namespace GKlein.Cub

namespace Est

theorem castN (z : G) : (N z : ℝ) = ‖(z : ℂ)‖ ^ 2 := by
  have hz : (z.norm : ℝ) = ‖(z : ℂ)‖ ^ 2 := by
    rw [GaussianInt.intCast_real_norm, Complex.normSq_eq_norm_sq]
  calc
    (N z : ℝ) = |(z.norm : ℝ)| := by
      unfold N
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    _ = ‖(z : ℂ)‖ ^ 2 := by rw [hz, abs_of_nonneg (sq_nonneg _)]

private theorem cubeSum (u v : ℝ) :
    (u^3 + v^3)^2 ≤ (u^2 + v^2)^3 := by
  calc
    _ ≤ (u^3 + v^3)^2 + (u*v)^2 * ((u-v)^2 + 2*(u^2+v^2)) :=
      le_add_of_nonneg_right (by positivity)
    _ = _ := by ring

private theorem mBound (u v d : ℝ) (hl : (u^2+v^2)^2 ≤ 8*d^2) :
    ((u*v)^2)^2 ≤ 4*d^4 := by
  have h : (u*v)^2 ≤ 2*d^2 := by
    nlinarith only [hl, sq_nonneg (u^2-v^2)]
  calc
    _ ≤ (2*d^2)^2 := pow_le_pow_left₀ (sq_nonneg _) h 2
    _ = _ := by ring

private theorem aBound (u v d z : ℝ) (hd : 0 < d) (hz : 0 ≤ z)
    (hl : (u^2+v^2)^2 ≤ 8*d^2) (h3 : 2*d*z ≤ u^3+v^3) :
    (z^2)^4 ≤ 1024*d^4 := by
  have hu : z^2 ≤ 2*(u^2+v^2) := by
    apply le_of_mul_le_mul_left _ (show 0 < 4*d^2 by positivity)
    calc
      _ = (2*d*z)^2 := by ring
      _ ≤ (u^3+v^3)^2 := pow_le_pow_left₀ (by positivity) h3 2
      _ ≤ (u^2+v^2)^3 := cubeSum u v
      _ = (u^2+v^2)^2 * (u^2+v^2) := by ring
      _ ≤ 8*d^2 * (u^2+v^2) := mul_le_mul_of_nonneg_right hl (by positivity)
      _ = _ := by ring
  calc
    _ ≤ (2*(u^2+v^2))^4 := pow_le_pow_left₀ (sq_nonneg _) hu 4
    _ = 16*((u^2+v^2)^2)^2 := by ring
    _ ≤ 16*(8*d^2)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sq_nonneg _) hl 2) (by norm_num)
    _ = _ := by ring


end Est

theorem estimates (c a m : G) (δ j k : ℂ) (hd0 : δ ≠ 0)
    (hd : δ^2 = (c:ℂ)) (hl : (‖j‖^2+‖k‖^2)^2 ≤ 2*‖-2*δ‖^2)
    (hm : (m:ℂ) = j*k) (h3 : j^3-k^3 = 2*δ*(a:ℂ)) :
    N m^2 ≤ 4*N c ∧ N a^4 ≤ 1024*N c := by
  have hc : (N c : ℝ) = ‖δ‖^4 := by
    rw [Est.castN, ← hd, norm_pow]
    ring
  have hd0 := norm_pos_iff.mpr hd0
  have htwo : ‖(2:ℂ)‖ = 2 := by norm_num
  have hL : (‖j‖^2+‖k‖^2)^2 ≤ 8*‖δ‖^2 := by
    refine hl.trans (le_of_eq ?_)
    rw [norm_mul, norm_neg, htwo]
    ring
  refine ⟨?_, ?_⟩
  · have hval : (N m : ℝ)^2 ≤ 4*(N c : ℝ) := by
      rw [Est.castN m, hm, norm_mul, hc]
      exact Est.mBound _ _ _ hL
    exact_mod_cast hval
  · have hval : (N a : ℝ)^4 ≤ 1024*(N c : ℝ) := by
      rw [Est.castN a, hc]
      apply Est.aBound ‖j‖ ‖k‖ _ _ hd0 (norm_nonneg _) hL
      have ht := norm_sub_le (j^3) (k^3)
      rw [h3, norm_mul, norm_mul, htwo, norm_pow, norm_pow] at ht
      exact ht
    exact_mod_cast hval

end GKlein.Cub

namespace GKlein.Cub

variable {x : G}
namespace NormForms

private def i : G := ⟨0, 1⟩

private theorem i_sq : i ^ 2 = -1 := by
  rw [sq]
  apply Zsqrtd.ext <;> norm_num [i]

private theorem n_mul (a b : G) : N (a * b) = N a * N b := by
  simp only [N, Zsqrtd.norm_mul, Int.natAbs_mul]

private theorem n_neg (a : G) : N (-a) = N a := by
  simp only [N, Zsqrtd.norm_neg]

private theorem n_star (a : G) : N (star a) = N a := by
  simp only [N, Zsqrtd.norm_conj]

private theorem n_unit {j : G} (hj : j ^ 2 = -1) : N j = 1 := by
  apply Zsqrtd.norm_eq_one_iff.mpr
  apply isUnit_iff_exists_inv.mpr
  refine ⟨-j, ?_⟩
  rw [mul_neg, ← sq, hj, neg_neg]

private theorem quadrant {P : G → Prop} {z : G} (hz : z ≠ 0) (hp : P z)
    (step : ∀ w j : G, P w → j ^ 2 = -1 → P (j*w)) :
    ∃ w, P w ∧ Reg w := by
  have hn : z.re ≠ 0 ∨ z.im ≠ 0 := by
    by_contra! h
    exact hz (Zsqrtd.ext h.1 h.2)
  have cases' : Reg z ∨ Reg (-z) ∨ Reg (i*z) ∨ Reg ((-i)*z) := by
    simp [Reg, i] <;> omega
  rcases cases' with h | h | h | h
  · exact ⟨z, hp, h⟩
  · have hh := step _ i (step _ i hp i_sq) i_sq
    rw [← mul_assoc, ← sq, i_sq, neg_one_mul] at hh
    exact ⟨-z, hh, h⟩
  · exact ⟨_, step _ i hp i_sq, h⟩
  · exact ⟨_, step _ (-i) hp (by rw [neg_sq, i_sq]), h⟩

private theorem representative (z t : G) (ht : t ≠ 0) :
    ∃ n : G, Rep (z + t*n) t := by
  have hpos : 0 < t.norm := GaussianInt.norm_pos.mpr ht
  let w : G := z * star t
  let n : G := ⟨w.re / t.norm, w.im / t.norm⟩
  have hprod : (z + t * (-n)) * star t = w - (t.norm : G) * n := by
    rw [Zsqrtd.norm_eq_mul_conj]
    dsimp only [w]
    ring
  have hr : w.re - t.norm * n.re = w.re % t.norm :=
    (Int.emod_def _ _).symm
  have hi : w.im - t.norm * n.im = w.im % t.norm :=
    (Int.emod_def _ _).symm
  refine ⟨-n, ?_⟩
  unfold Rep
  rw [hprod, Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_smul, Zsqrtd.im_smul, hr, hi]
  exact ⟨⟨Int.emod_nonneg _ hpos.ne', Int.emod_lt_of_pos _ hpos⟩,
    ⟨Int.emod_nonneg _ hpos.ne', Int.emod_lt_of_pos _ hpos⟩⟩

private def turn (j : G) (f : Form) : Form :=
  ⟨-j * f.a, j * f.b, -j * f.d, j * f.e⟩

private theorem turn_hit (c : G) (f : Form) (p q j : G)
    (hj : j ^ 2 = -1) (h : Hit c x f p q) :
    Hit c x (turn j f) (-j*p) (j*q) := by
  have h4 : j ^ 4 = 1 := by
    rw [show j ^ 4 = (j ^ 2) ^ 2 by ring, hj]
    ring
  have hd : Disc (turn j f) = Disc f := by
    calc
      _ = j ^ 4 * Disc f := by simp only [Disc, turn]; ring
      _ = _ := by rw [h4, one_mul]
  have hm : M (turn j f) = -M f := by
    calc
      _ = j ^ 2 * M f := by simp only [M, turn]; ring
      _ = _ := by rw [hj, neg_one_mul]
  have hu : U2 (turn j f) = j ^ 3 * U2 f := by
    simp only [U2, turn]
    ring
  have hv : V (turn j f) (-j*p) (j*q) = V f p q := by
    calc
      _ = j ^ 4 * V f p q := by simp only [V, turn]; ring
      _ = _ := by rw [h4, one_mul]
  have hh : H (turn j f) (-j*p) (j*q) = H f p q := by
    calc
      _ = j ^ 4 * H f p q := by simp only [H, turn]; ring
      _ = _ := by rw [h4, one_mul]
  refine ⟨hd.trans h.dc, ?_, ?_, hv.trans h.value, hh.trans h.hess, ?_,by
      intro l k hl h1 h2
      obtain ⟨hu,hv⟩ := h.content l k hl h1 h2
      exact ⟨dvd_mul_of_dvd_right hu _,dvd_mul_of_dvd_right hv _⟩⟩
  · rw [hm, n_neg]
    exact h.ma
  · change N (-j * f.a) ^ 4 ≤ _
    rw [n_mul, n_neg, n_unit hj, one_mul]
    exact h.aa
  · refine Least.transfer h.minimal hd ?_ ?_ ?_ ?_
    · rw [hu, n_mul, pow_three', n_mul, n_mul, n_unit hj, one_mul, one_mul, one_mul]
    · change N (-j * f.a) = _
      rw [n_mul, n_neg, n_unit hj, one_mul]
    · rw [hm, n_neg]
    · intro r s hrs
      refine ⟨j*r, -j*s, ?_, ?_, ?_⟩
      · obtain ⟨u,v,huv⟩ := hrs
        refine ⟨-j*u, j*v, ?_⟩
        calc
          _ = -(j^2)*(u*r+v*s) := by ring
          _ = 1 := by rw [hj, huv, neg_neg, one_mul]
      · calc
          _ = -(j^2)*V (turn j f) r s := by rw [hj, neg_neg, one_mul]
          _ = _ := by simp only [V, turn]; ring
      · simp only [H, turn]; ring

private def shift (f : Form) (n : G) : Form :=
  ⟨f.a, f.b + f.a*n, f.d + 2*f.b*n + f.a*n^2,
    f.e + 3*f.d*n + 3*f.b*n^2 + f.a*n^3⟩

private theorem shift_disc (f : Form) (n : G) : Disc (shift f n) = Disc f := by
  simp only [Disc, shift]
  ring

private theorem shift_hit (c : G) (f : Form) (p q n : G)
    (h : Hit c x f p q) : Hit c x (shift f n) (p-n*q) q := by
  have hm : M (shift f n) = M f := by simp only [M, shift]; ring
  have hu : U2 (shift f n) = U2 f := by simp only [U2, shift]; ring
  have hv : V (shift f n) (p-n*q) q = V f p q := by simp only [V, shift]; ring
  have hh : H (shift f n) (p-n*q) q = H f p q := by simp only [H, shift]; ring
  refine ⟨(shift_disc f n).trans h.dc, ?_, h.aa, hv.trans h.value, hh.trans h.hess, ?_,by
      intro l k hl h1 h2
      obtain ⟨hu,hv⟩ := h.content l k hl h1 h2
      exact ⟨dvd_sub hu (dvd_mul_of_dvd_right hv _),hv⟩⟩
  · rw [hm]
    exact h.ma
  · refine Least.transfer h.minimal (shift_disc f n) (congrArg N hu) rfl (congrArg N hm) ?_
    intro r s hrs
    refine ⟨r+n*s, s, ?_, ?_, ?_⟩
    · obtain ⟨u,v,huv⟩ := hrs
      refine ⟨u,v-u*n,?_⟩
      calc
        _ = u*r + v*s := by ring
        _ = _ := huv
    · simp only [V, shift]; ring
    · simp only [H, shift]; ring

private theorem regular_ne {z : G} (h : Reg z) : z ≠ 0 := by
  intro hz
  have := h.1
  rw [hz, Zsqrtd.re_zero] at this
  exact lt_irrefl _ this

private theorem at_zero (c : G) (f : Form) (p q : G) (hc : 1 ≤ N c)
    (h : Hit c x f p q) (ha : f.a = 0) :
    ∃ (g : Form) (u v : G), Canon g ∧ Hit c x g u v := by
  have hb : f.b ≠ 0 := by
    intro hzero
    have hdc := h.dc
    have hc0 : c ≠ 0 := by
      intro he
      simp [N, he] at hc
    have h4 : (4 : G) ≠ 0 := by norm_num
    have he : 4 * c = 0 := hdc.symm.trans (by simp [Disc, ha, hzero])
    exact mul_ne_zero h4 hc0 he
  let P : G → Prop := fun z => ∃ (g : Form) (u v : G),
    Hit c x g u v ∧ g.a = 0 ∧ g.b = z
  have step : ∀ w j : G, P w → j ^ 2 = -1 → P (j*w) := by
    rintro w j ⟨g, u, v, hg, hga, hgb⟩ hj
    exact ⟨_, _, _, turn_hit c g u v j hj hg,
      by simp [turn, hga], by simp only [turn, hgb]⟩
  obtain ⟨z, ⟨g, u, v, hg, hga, hgb⟩, hz⟩ :=
    quadrant (P := P) hb ⟨f,p,q,h,ha,rfl⟩ step
  have hreg : Reg g.b := hgb.symm ▸ hz
  have h2 : 2 * g.b ≠ 0 := mul_ne_zero (by norm_num) (regular_ne hreg)
  obtain ⟨n, hn⟩ := representative g.d (2 * g.b) h2
  refine ⟨shift g n, u-n*v, v, Or.inr ⟨?_, ?_, ?_⟩, shift_hit c g u v n hg⟩
  · exact hga
  · simpa [shift, hga] using hreg
  · simpa [shift, hga] using hn

private def flip (f : Form) : Form := ⟨f.a,-f.b,f.d,-f.e⟩

private theorem signFix (c : G) (f : Form) (p q : G) (h : Hit c x f p q) (ha : Reg f.a) :
    ∃ (g : Form) (u v : G), Hit c x g u v ∧ Reg g.a ∧ front ((U2 g)*orient g.a) = true := by
  by_cases hf : front ((U2 f)*orient f.a) = true
  · exact ⟨f,p,q,h,ha,hf⟩
  have hd : Disc (flip f) = Disc f := by simp only [Disc,flip]; ring
  have hm : M (flip f) = M f := by simp only [M,flip]; ring
  have he : U2 (flip f) = -U2 f := by simp only [U2,flip]; ring
  have hv : V (flip f) p (-q) = V f p q := by simp only [V,flip]; ring
  have hh : H (flip f) p (-q) = H f p q := by simp only [H,flip]; ring
  refine ⟨flip f,p,-q,?_,ha,?_⟩
  · refine ⟨hd.trans h.dc, ?_, h.aa, hv.trans h.value, hh.trans h.hess, ?_,by
      intro l k hl h1 h2
      obtain ⟨hu,hv⟩ := h.content l k hl h1 h2
      exact ⟨hu,dvd_neg.mpr hv⟩⟩
    · rw [hm]; exact h.ma
    · refine Least.transfer h.minimal hd (by rw [he,n_neg]) rfl (congrArg N hm) ?_
      intro r s hrs
      refine ⟨r,-s,hrs.neg_right,?_,?_⟩
      · simp only [V,flip]; ring
      · simp only [H,flip]; ring
  · rw [he, show (flip f).a = f.a from rfl, neg_mul]
    simp only [front, decide_eq_true_eq, Zsqrtd.re_neg, Zsqrtd.im_neg] at hf ⊢
    omega

private theorem away_zero (c : G) (f : Form) (p q : G)
    (h : Hit c x f p q) (ha : f.a ≠ 0) :
    ∃ (g : Form) (u v : G), Canon g ∧ Hit c x g u v := by
  let P : G → Prop := fun z => ∃ (g : Form) (u v : G), Hit c x g u v ∧ g.a = z
  have step : ∀ w j : G, P w → j ^ 2 = -1 → P (j*w) := by
    rintro w j ⟨g, u, v, hg, hga⟩ hj
    exact ⟨_, _, _, turn_hit c g u v (-j) (by rw [neg_sq, hj]) hg,
      by simp only [turn, neg_neg, hga]⟩
  obtain ⟨z, ⟨g, u, v, hg, hga⟩, hz⟩ :=
    quadrant (P := P) ha ⟨f,p,q,h,rfl⟩ step
  have hreg : Reg g.a := hga.symm ▸ hz
  obtain ⟨g, u, v, hg, hreg, hf⟩ := signFix c g u v hg hreg
  obtain ⟨n, hn⟩ := representative g.b g.a (regular_ne hreg)
  have hshift : U2 (shift g n) = U2 g := by simp only [U2,shift]; ring
  exact ⟨shift g n, u-n*v, v, Or.inl ⟨hreg, hn, by rw [hshift]; exact hf⟩, shift_hit c g u v n hg⟩

end NormForms

theorem normalize (c : G) (f : Form) (p q : G) (hc : 1 ≤ N c)
    (h : Hit c x f p q) : ∃ (g : Form) (u v : G), Canon g ∧ Hit c x g u v := by
  by_cases ha : f.a = 0
  · exact NormForms.at_zero c f p q hc h ha
  · exact NormForms.away_zero c f p q h ha


end GKlein.Cub
