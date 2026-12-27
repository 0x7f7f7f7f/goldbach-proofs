import Mathlib
import Conjectures.GaussianBeal.QuarticThirteen.CQDefs

namespace QuarticOdd

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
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

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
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

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem cubicDisc (j k l n a b d e : ℂ)
    (hm : b^2-a*d = j*k) (hl : b*d-a*e = j*n+k*l)
    (hn : d^2-b*e = l*n) :
    (a*e)^2-6*a*b*d*e+4*a*d^3+4*b^3*e-3*(b*d)^2 = (j*n-k*l)^2 := by
  calc
    (a*e)^2-6*a*b*d*e+4*a*d^3+4*b^3*e-3*(b*d)^2 =
        (b*d-a*e)^2-4*(b^2-a*d)*(d^2-b*e) := by ring
    _ = (j*n-k*l)^2 := by rw [hm, hl, hn]; ring

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem cubicEval (τ j k l n a b d e p q : ℂ)
    (ha : τ*a = j^3-k^3) (hb : τ*b = j^2*l-k^2*n)
    (hd : τ*d = j*l^2-k*n^2) (he : τ*e = l^3-n^3) :
    τ*(a*p^3+3*b*p^2*q+3*d*p*q^2+e*q^3) =
      (j*p+l*q)^3-(k*p+n*q)^3 := by
  calc
    τ*(a*p^3+3*b*p^2*q+3*d*p*q^2+e*q^3) =
        (τ*a)*p^3+3*(τ*b)*p^2*q+3*(τ*d)*p*q^2+(τ*e)*q^3 := by ring
    _ = (j*p+l*q)^3-(k*p+n*q)^3 := by rw [ha, hb, hd, he]; ring

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem cubic (c : G) (δ j k l n : ℂ) (hd : δ^2 = (c : ℂ)) (hd0 : δ ≠ 0)
    (det : j*n-k*l = -2*δ) (f : Form) (u v w t : G)
    (h0 : j^3 = (u:ℂ)+δ*(f.a:ℂ)) (g0 : k^3 = (u:ℂ)-δ*(f.a:ℂ))
    (h1 : j^2*l = (v:ℂ)+δ*(f.b:ℂ)) (g1 : k^2*n = (v:ℂ)-δ*(f.b:ℂ))
    (h2 : j*l^2 = (w:ℂ)+δ*(f.d:ℂ)) (g2 : k*n^2 = (w:ℂ)-δ*(f.d:ℂ))
    (h3 : l^3 = (t:ℂ)+δ*(f.e:ℂ)) (g3 : n^3 = (t:ℂ)-δ*(f.e:ℂ)) :
    Disc f = 4*c ∧ U2 f = 2*u ∧ (M f : ℂ) = j*k ∧
    ∀ p q : G,
      (H f p q : ℂ) = (j*(p:ℂ)+l*(q:ℂ))*(k*(p:ℂ)+n*(q:ℂ)) ∧
      2*δ*(V f p q : ℂ) =
        (j*(p:ℂ)+l*(q:ℂ))^3 - (k*(p:ℂ)+n*(q:ℂ))^3 := by
  have nz : 2*δ ≠ 0 := mul_ne_zero (by norm_num) hd0
  have ht : 2*δ = k*l-j*n := by
    calc
      2*δ = -(j*n-k*l) := by rw [det]; ring
      _ = k*l-j*n := by ring
  have ha : 2*δ*(f.a:ℂ) = j^3-k^3 := by rw [h0, g0]; ring
  have hb : 2*δ*(f.b:ℂ) = j^2*l-k^2*n := by rw [h1, g1]; ring
  have hD : 2*δ*(f.d:ℂ) = j*l^2-k*n^2 := by rw [h2, g2]; ring
  have he : 2*δ*(f.e:ℂ) = l^3-n^3 := by rw [h3, g3]; ring
  obtain ⟨hm, hl, hn⟩ := cubicHessian (2*δ) j k l n
    (f.a:ℂ) (f.b:ℂ) (f.d:ℂ) (f.e:ℂ) nz ht ha hb hD he
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply GaussianInt.toComplex_injective
    simp only [Disc, map_mul, map_pow, map_sub, map_add, map_ofNat]
    rw [cubicDisc j k l n (f.a:ℂ) (f.b:ℂ) (f.d:ℂ) (f.e:ℂ) hm hl hn, det, ← hd]
    ring
  · apply GaussianInt.toComplex_injective
    simp only [U2, map_mul, map_pow, map_sub, map_add, map_ofNat]
    rw [cubicInvariant (2*δ) j k l n (f.a:ℂ) (f.b:ℂ) (f.d:ℂ) (f.e:ℂ)
      nz ht ha hb hD he, h0, g0]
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

end QuarticOdd
