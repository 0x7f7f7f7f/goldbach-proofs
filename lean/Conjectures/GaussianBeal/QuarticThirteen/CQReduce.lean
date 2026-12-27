import Conjectures.GaussianBeal.QuarticThirteen.CQHermite
import Conjectures.GaussianBeal.QuarticThirteen.CQCubic
import Conjectures.GaussianBeal.QuarticThirteen.CQIntegral
import Conjectures.GaussianBeal.QuarticThirteen.CQCost
import Conjectures.GaussianBeal.QuarticThirteen.CQSide
import Conjectures.GaussianBeal.QuarticThirteen.CQNormalize

namespace QuarticOdd

variable {k0 : ℕ}
namespace BridgeAux

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem nonzero (z : G) (hz : 2 ≤ N z) : (z : ℂ) ≠ 0 := by
  intro he
  have h := GaussianInt.toComplex_eq_zero.mp he
  rw [h] at hz
  norm_num [N, Zsqrtd.norm_zero] at hz

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem roots (x y c : G) (h : Input k0 x y c) :
    ∃ δ A B : ℂ, δ ^ 2 = (c : ℂ) ∧ δ ≠ 0 ∧
      A ^ 3 = (y : ℂ) + (c : ℂ) ^k0 * δ ∧
      B ^ 3 = (y : ℂ) - (c : ℂ) ^k0 * δ ∧
      A * B = (x : ℂ) ∧ A ≠ 0 ∧ B ≠ 0 := by
  have hx := nonzero x h.hx
  have hc := nonzero c h.hc
  obtain ⟨δ, hd⟩ := IsAlgClosed.exists_pow_nat_eq (c : ℂ) (n := 2) (by decide)
  have hd0 : δ ≠ 0 := by
    intro e
    apply hc
    rw [← hd, e]
    norm_num
  obtain ⟨A, ha⟩ := IsAlgClosed.exists_pow_nat_eq
    ((y : ℂ) + (c : ℂ) ^k0 * δ) (n := 3) (by decide)
  have eqn : (y : ℂ) ^ 2 - ((c : ℂ)^k0)^2*(c:ℂ) = (x : ℂ) ^ 3 := by
    simpa only [map_sub, map_pow, map_mul] using congrArg GaussianInt.toComplex h.eqn
  have hh : A ^ 3 * ((y : ℂ) - (c : ℂ) ^k0 * δ) = (x : ℂ) ^ 3 := by
    rw [ha, ← eqn]
    linear_combination -((c : ℂ) ^ k0)^2 * hd
  have ha0 : A ≠ 0 := by
    intro e
    apply pow_ne_zero 3 hx
    rw [← hh, e]
    ring
  refine ⟨δ, A, (x : ℂ) / A, hd, hd0, ha, ?_, mul_div_cancel₀ _ ha0, ha0,
    div_ne_zero hx ha0⟩
  rw [div_pow, div_eq_iff (pow_ne_zero 3 ha0), mul_comm]
  exact hh.symm

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem seed (x y c : G) (h : Input k0 x y c) :
    ∃ t : G, x ∣ c ^k0 * t - y := by
  have cop : IsCoprime x (c ^k0) := h.cop.pow_right
  obtain ⟨u, v, huv⟩ := cop
  refine ⟨v * y, -u * y, ?_⟩
  linear_combination y * huv

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem column (x y c t : G) (ht : x ∣ c ^k0 * t - y) (r s : G) :
    x ∣ c ^k0 * (x * r + t * s) - y * s := by
  obtain ⟨m, hm⟩ := ht
  refine ⟨c ^k0 * r + m * s, ?_⟩
  linear_combination s * hm

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem basis (x y c : G) (h : Input k0 x y c) (δ A B : ℂ)
    (hd0 : δ ≠ 0) (hab : A * B = (x : ℂ)) (ha0 : A ≠ 0) (hb0 : B ≠ 0) :
    ∃ r s t u : G, x ∣ c ^k0 * r - y * s ∧ x ∣ c ^k0 * t - y * u ∧
      IsCoprime u (-s) ∧ r * u - t * s = x ∧
      (‖((r : ℂ) + (s : ℂ) * δ) / A‖ ^ 2 +
       ‖((r : ℂ) - (s : ℂ) * δ) / B‖ ^ 2) ^ 2 ≤ 2 * ‖-2 * δ‖ ^ 2 := by
  obtain ⟨w, hw⟩ := seed x y c h
  let a := (x : ℂ) / A
  let b := ((w : ℂ) + δ) / A
  let d := (x : ℂ) / B
  let e := ((w : ℂ) - δ) / B
  have det : a * e - b * d = -2 * δ := by
    calc
      a * e - b * d = -2 * δ * (x : ℂ) / (A * B) := by
        dsimp only [a, b, d, e]
        field_simp
        <;> ring
      _ = -2 * δ := by
        rw [← hab]
        exact mul_div_cancel_right₀ _ (mul_ne_zero ha0 hb0)
  have ne : a * e - b * d ≠ 0 := by
    rw [det]
    exact mul_ne_zero (by norm_num) hd0
  obtain ⟨i, s, j, u, hij, hl⟩ := hermite a b d e ne
  refine ⟨x * i + w * s, s, x * j + w * u, u, column x y c w hw i s,
    column x y c w hw j u, ⟨i, j, ?_⟩, ?_, ?_⟩
  · linear_combination hij
  · linear_combination x * hij
  · have hp : a * (i : ℂ) + b * (s : ℂ) =
        (((x * i + w * s : G) : ℂ) + (s : ℂ) * δ) / A := by
      dsimp only [a, b]
      simp only [GaussianInt.toComplex_add, GaussianInt.toComplex_mul]
      ring
    have hn : d * (i : ℂ) + e * (s : ℂ) =
        (((x * i + w * s : G) : ℂ) - (s : ℂ) * δ) / B := by
      dsimp only [d, e]
      simp only [GaussianInt.toComplex_add, GaussianInt.toComplex_mul]
      ring
    rw [hp, hn, det] at hl
    exact hl

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem coords (r s t u : G) (δ A B j k l n : ℂ)
    (ha0 : A ≠ 0) (hb0 : B ≠ 0)
    (hd : (r : ℂ) * (u : ℂ) - (t : ℂ) * (s : ℂ) = A * B)
    (hj : A * j = (r : ℂ) + (s : ℂ) * δ)
    (hk : B * k = (r : ℂ) - (s : ℂ) * δ)
    (hl : A * l = (t : ℂ) + (u : ℂ) * δ)
    (hn : B * n = (t : ℂ) - (u : ℂ) * δ) :
    j * n - k * l = -2 * δ ∧
    j * (u : ℂ) + l * ((-s : G) : ℂ) = B ∧
    k * (u : ℂ) + n * ((-s : G) : ℂ) = A ∧
    A * j - B * k = 2 * δ * (s : ℂ) := by
  rw [GaussianInt.toComplex_neg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply mul_left_cancel₀ (mul_ne_zero ha0 hb0)
    calc
      (A * B) * (j * n - k * l) = (A * j) * (B * n) - (B * k) * (A * l) := by ring
      _ = (A * B) * (-2 * δ) := by
        rw [hj, hn, hk, hl]
        linear_combination -2 * δ * hd
  · apply mul_left_cancel₀ ha0
    rw [mul_add, ← mul_assoc, ← mul_assoc A l, hj, hl]
    linear_combination hd
  · apply mul_left_cancel₀ hb0
    rw [mul_add, ← mul_assoc, ← mul_assoc B n, hk, hn]
    linear_combination hd
  · rw [hj, hk]
    ring

end BridgeAux

open BridgeAux

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem bridgeTight (x y c : G) (h : Input k0 x y c) {B0 : ℕ} (y2 : N y=B0^2) :
    ∃ (f : Form) (p q : G), Tight k0 c f p q := by
  obtain ⟨δ, A, B, hd, hd0, ha, hb, hab, ha0, hb0⟩ := roots x y c h
  obtain ⟨r, s, t, u, hrs, htu, prim, hdet, hlen⟩ := basis x y c h δ A B hd0 hab ha0 hb0
  let j := ((r : ℂ) + (s : ℂ) * δ) / A
  let k := ((r : ℂ) - (s : ℂ) * δ) / B
  let l := ((t : ℂ) + (u : ℂ) * δ) / A
  let n := ((t : ℂ) - (u : ℂ) * δ) / B
  have hdet' : (r : ℂ) * (u : ℂ) - (t : ℂ) * (s : ℂ) = A * B := by
    rw [hab]
    simpa only [map_mul, map_sub] using congrArg GaussianInt.toComplex hdet
  obtain ⟨det, hlin, hlin', hj⟩ := coords r s t u δ A B j k l n ha0 hb0 hdet'
    (mul_div_cancel₀ _ ha0) (mul_div_cancel₀ _ hb0)
    (mul_div_cancel₀ _ ha0) (mul_div_cancel₀ _ hb0)
  obtain ⟨u₀, a, ha₁, ha₂⟩ := integral x y c h δ A B hd ha hb r s r s r s hrs hrs hrs
  obtain ⟨u₁, b, hb₁, hb₂⟩ := integral x y c h δ A B hd ha hb r s r s t u hrs hrs htu
  obtain ⟨u₂, d, hd₁, hd₂⟩ := integral x y c h δ A B hd ha hb r s t u t u hrs htu htu
  obtain ⟨u₃, e, he₁, he₂⟩ := integral x y c h δ A B hd ha hb t u t u t u htu htu htu
  let f : Form := ⟨a, b, d, e⟩
  have h0 : j ^ 3 = (u₀ : ℂ) + δ * (a : ℂ) := by rw [pow_three']; exact ha₁
  have g0 : k ^ 3 = (u₀ : ℂ) - δ * (a : ℂ) := by rw [pow_three']; exact ha₂
  obtain ⟨dc, eu, hm, eval⟩ := cubic c δ j k l n hd hd0 det f u₀ u₁ u₂ u₃ h0 g0
    (by rw [pow_two]; exact hb₁) (by rw [pow_two]; exact hb₂)
    (by rw [pow_two, ← mul_assoc]; exact hd₁) (by rw [pow_two, ← mul_assoc]; exact hd₂)
    (by rw [pow_three']; exact he₁) (by rw [pow_three']; exact he₂)
  have h3 : j ^ 3 - k ^ 3 = 2 * δ * (a : ℂ) := by rw [h0, g0]; ring
  obtain ⟨ma, aa, small⟩ :=
    estimates x y c a (M f) s h δ A B j k hd ha hb hj hlen hm h3
  obtain ⟨heval, veval⟩ := eval u (-s)
  have heq : H f u (-s) = x := by
    apply GaussianInt.toComplex_injective
    rw [heval, hlin, hlin', mul_comm B A, hab]
  have veq : V f u (-s) = -(c ^k0) := by
    apply GaussianInt.toComplex_injective
    rw [map_neg, map_pow]
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hd0)
    rw [veval, hlin, hlin', hb, ha]
    ring
  have henergy : N (H f u (-s)^3+(c^k0)^2*c) < 2^202 := by
    rw [heq,←h.eqn,sub_add_cancel,pow_two, N,Zsqrtd.norm_mul,Int.natAbs_mul]
    change N y * N y < 2^202
    exact lt_of_lt_of_eq (Nat.mul_self_lt_mul_self_iff.mpr h.hy) (by decide)
  have hfourth : N (H f u (-s)^3+(c^k0)^2*c) = B0^4 := by
    rw [heq,←h.eqn,sub_add_cancel,pow_two, N,Zsqrtd.norm_mul,Int.natAbs_mul]
    change N y * N y = B0^4
    rw [y2];ring
  exact ⟨f, u, -s, ⟨dc, ma, aa, ⟨u₀, eu⟩, veq, heq.symm ▸ h.hx,
    heq.symm ▸ h.cop, prim, small⟩,henergy,⟨_,hfourth⟩,
    refined_q h hd hd0 ha hb hj hlen,cost_estimate hd h0 g0 hlen eu hm⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem reduce_odd (a b c : G) (ha : 2 ≤ N a) (hb : 2 ≤ N b) (hc : 2 ≤ N c)
    (ac : IsCoprime a c) (hB : N b^4<2^202) (hC : N c^(k0*2+1)<2^194)
    (eqn : a^3+b^4=c^(k0*2+1)) :
    ∃ z : G, ∃ f : Form, ∃ p q : G, 0≤z.re ∧ 0≤z.im ∧
      N z=N c ∧ 2≤N z ∧ N z^(k0*2+1)<2^194 ∧ Canon f ∧ Tight k0 z f p q := by
  obtain ⟨x,y,z,h,rx,ry,nc,ye⟩ := initial a b c ha hb hc ac hB hC eqn
  obtain ⟨f,p,q,t⟩ := bridgeTight x y z h ye
  obtain ⟨g,u,v,w,r⟩ := tight_normalize z f p q h.hc t
  exact ⟨z,g,u,v,rx,ry,nc,h.hc,h.bound,w,r⟩

end QuarticOdd
