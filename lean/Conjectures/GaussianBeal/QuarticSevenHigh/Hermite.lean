import Conjectures.GaussianBeal.QuarticSevenHigh.Minimality

namespace GQ7H

open scoped ComplexConjugate

namespace Hermite

private theorem gram (j k l n : ℂ) :
    (‖j‖^2 + ‖k‖^2) * (‖l‖^2 + ‖n‖^2) =
      ‖j*n-k*l‖^2 + ‖conj j*l+conj k*n‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.sq_norm,
    Complex.normSq_eq_conj_mul_self, map_add, map_sub, map_mul, starRingEnd_self_apply]
  ring

private theorem det_bound (j k l n : ℂ) :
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

end GQ7H
