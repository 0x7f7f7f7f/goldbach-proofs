import Mathlib
import Conjectures.GaussianBeal.QuarticThirteen.CQDefs

namespace QuarticOdd
variable {k0 : ℕ}
namespace IntegralStep

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private def Paired (δ z z' : ℂ) : Prop :=
  ∃ j k : G, z = (j : ℂ) + δ * (k : ℂ) ∧ z' = (j : ℂ) - δ * (k : ℂ)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem scalar (δ : ℂ) (j : G) : Paired δ (j : ℂ) (j : ℂ) := by
  refine ⟨j, 0, ?_, ?_⟩ <;> simp [GaussianInt.toComplex_zero]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem line (δ : ℂ) (r s : G) :
    Paired δ ((r : ℂ) + (s : ℂ) * δ) ((r : ℂ) - (s : ℂ) * δ) := by
  exact ⟨r, s, by rw [mul_comm (s : ℂ) δ], by rw [mul_comm (s : ℂ) δ]⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem flipLine (δ : ℂ) (r s : G) :
    Paired δ ((r : ℂ) - (s : ℂ) * δ) ((r : ℂ) + (s : ℂ) * δ) := by
  refine ⟨r, -s, ?_, ?_⟩ <;> rw [GaussianInt.toComplex_neg] <;> ring

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem addPair {δ z z' t t' : ℂ} (hz : Paired δ z z') (ht : Paired δ t t') :
    Paired δ (z + t) (z' + t') := by
  obtain ⟨a, b, rfl, rfl⟩ := hz
  obtain ⟨d, e, rfl, rfl⟩ := ht
  refine ⟨a + d, b + e, ?_, ?_⟩ <;> simp only [GaussianInt.toComplex_add] <;> ring

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem mulPair {c : G} {δ z z' t t' : ℂ} (hd : δ ^ 2 = (c : ℂ))
    (hz : Paired δ z z') (ht : Paired δ t t') : Paired δ (z * t) (z' * t') := by
  obtain ⟨a, b, rfl, rfl⟩ := hz
  obtain ⟨d, e, rfl, rfl⟩ := ht
  refine ⟨a * d + c * (b * e), a * e + b * d, ?_, ?_⟩ <;>
    simp only [GaussianInt.toComplex_add, GaussianInt.toComplex_mul, ← hd] <;> ring

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem liftLine {x K y r s a : G} (δ : ℂ) (he : K * r - y * s = x * a) :
    (K : ℂ) * ((r : ℂ) + (s : ℂ) * δ) =
      (x : ℂ) * (a : ℂ) + (s : ℂ) * ((y : ℂ) + (K : ℂ) * δ) ∧
    (K : ℂ) * ((r : ℂ) - (s : ℂ) * δ) =
      (x : ℂ) * (a : ℂ) + (s : ℂ) * ((y : ℂ) - (K : ℂ) * δ) := by
  have hc := congrArg GaussianInt.toComplex he
  simp only [map_sub, map_mul] at hc
  constructor <;> linear_combination hc

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem reconstruct {x K L R r t v s u w a b d e f : ℂ}
    (hx : x ≠ 0) (hz : e * x ^ 3 + f * K ^ 3 = 1) (hLR : L * R = x ^ 3)
    (h1 : K * r = x * a + s * L) (h2 : K * t = x * b + u * L)
    (h3 : K * v = x * d + w * L) :
    r * t * v / L = e * (R * (r * t * v)) +
      f * (a * b * d * R + s * (K * t) * (K * v) +
        (x * a) * u * (K * v) + (x * a) * (x * b) * w) := by
  have hL : L ≠ 0 := by
    intro h
    exact (pow_ne_zero 3 hx) (hLR.symm.trans (by rw [h, zero_mul]))
  have hK : K ^ 3 * (r * t * v) =
      (a * b * d * R + s * (K * t) * (K * v) +
        (x * a) * u * (K * v) + (x * a) * (x * b) * w) * L := by
    linear_combination (K * t) * (K * v) * h1 + (x * a) * (K * v) * h2 +
      (x * a) * (x * b) * h3 - (a * b * d) * hLR
  apply (div_eq_iff hL).mpr
  linear_combination f * hK - (r * t * v) * hz - (e * r * t * v) * hLR

end IntegralStep

open IntegralStep in
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem integral (x y c : G) (h : Input k0 x y c)
    (δ A B : ℂ) (hd : δ^2 = (c:ℂ))
    (ha : A^3 = (y:ℂ)+(c:ℂ)^k0*δ) (hb : B^3 = (y:ℂ)-(c:ℂ)^k0*δ)
    (r s t u v w : G)
    (h1 : x ∣ c^k0*r - y*s) (h2 : x ∣ c^k0*t - y*u)
    (h3 : x ∣ c^k0*v - y*w) :
    ∃ j k : G,
      (((r:ℂ)+(s:ℂ)*δ)/A) * (((t:ℂ)+(u:ℂ)*δ)/A) * (((v:ℂ)+(w:ℂ)*δ)/A) =
        (j:ℂ)+δ*(k:ℂ) ∧
      (((r:ℂ)-(s:ℂ)*δ)/B) * (((t:ℂ)-(u:ℂ)*δ)/B) * (((v:ℂ)-(w:ℂ)*δ)/B) =
        (j:ℂ)-δ*(k:ℂ) := by
  let K : G := c ^k0
  have hx : (x : ℂ) ≠ 0 := by
    intro hzero
    have hx' := h.hx
    rw [GaussianInt.toComplex_eq_zero.mp hzero] at hx'
    simp [N] at hx'
  have hn : A ^ 3 * B ^ 3 = (x : ℂ) ^ 3 := by
    have hc := congrArg GaussianInt.toComplex h.eqn
    simp only [map_sub, map_pow, map_mul] at hc
    rw [ha, hb]
    linear_combination hc - ((c : ℂ) ^ k0)^2 * hd
  have hk : (K : ℂ) = (c : ℂ)^k0 := map_pow GaussianInt.toComplex c k0
  rw [← hk] at ha hb
  have cop : IsCoprime x K := h.cop.pow_right
  have cop3 : IsCoprime (x ^ 3) (K ^ 3) := cop.pow
  obtain ⟨e, f, he⟩ := cop3
  have hz := congrArg GaussianInt.toComplex he
  simp only [map_add, map_mul, map_pow, map_one] at hz
  obtain ⟨a, ha'⟩ := h1
  obtain ⟨b, hb'⟩ := h2
  obtain ⟨d, hd'⟩ := h3
  obtain ⟨ap, am⟩ := liftLine (K := K) δ ha'
  obtain ⟨bp, bm⟩ := liftLine (K := K) δ hb'
  obtain ⟨dp, dm⟩ := liftLine (K := K) δ hd'
  rw [← ha] at ap bp dp
  rw [← hb] at am bm dm
  have hp := reconstruct hx hz hn ap bp dp
  have hm := reconstruct hx hz ((mul_comm (B^3) (A^3)).trans hn) am bm dm
  have hR : Paired δ (B ^ 3) (A ^ 3) := by
    rw [ha, hb]
    exact flipLine δ y K
  have ht := line δ t u
  have hv := line δ v w
  have hprod := mulPair hd (mulPair hd (line δ r s) ht) hv
  have hKt := mulPair hd (scalar δ K) ht
  have hKv := mulPair hd (scalar δ K) hv
  have hxa := mulPair hd (scalar δ x) (scalar δ a)
  have hxb := mulPair hd (scalar δ x) (scalar δ b)
  have hzero := mulPair hd (mulPair hd (mulPair hd (scalar δ a)
    (scalar δ b)) (scalar δ d)) hR
  have hone := mulPair hd (mulPair hd (scalar δ s) hKt) hKv
  have htwo := mulPair hd (mulPair hd hxa (scalar δ u)) hKv
  have hthree := mulPair hd (mulPair hd hxa hxb) (scalar δ w)
  have result := addPair (mulPair hd (scalar δ e) (mulPair hd hR hprod))
    (mulPair hd (scalar δ f) (addPair (addPair (addPair hzero hone) htwo) hthree))
  rw [← hp, ← hm] at result
  simpa only [Paired, div_mul_div_comm, show A * A * A = A ^ 3 by ring,
    show B * B * B = B ^ 3 by ring] using result

end QuarticOdd
