import Conjectures.GaussianBeal.QuarticSevenHigh.Hermite
import Conjectures.GaussianBeal.QuarticSevenHigh.Cubic
import Conjectures.GaussianBeal.QuarticSevenHigh.Integral
import Conjectures.GaussianBeal.QuarticSevenHigh.Estimates

namespace GQ7H
namespace BridgeAux

private theorem nonzero (z : G) (hz : 2 ≤ N z) : (z : ℂ) ≠ 0 := by
  intro he
  have h := GaussianInt.toComplex_eq_zero.mp he
  rw [h] at hz
  norm_num [N, Zsqrtd.norm_zero] at hz

set_option maxHeartbeats 600000 in
private theorem roots (x y c : G) (h : Input x y c) :
    ∃ δ A B : ℂ, δ ^ 2 = (c : ℂ) ∧ δ ≠ 0 ∧
      A ^ 3 = (y : ℂ) + (c : ℂ) ^3 * δ ∧
      B ^ 3 = (y : ℂ) - (c : ℂ) ^3 * δ ∧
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
    ((y : ℂ) + (c : ℂ) ^3 * δ) (n := 3) (by decide)
  have eqn : (y : ℂ) ^ 2 - (c : ℂ) ^ 7 = (x : ℂ) ^ 3 := by
    simpa only [map_sub, map_pow] using congrArg GaussianInt.toComplex h.eqn
  have hh : A ^ 3 * ((y : ℂ) - (c : ℂ) ^3 * δ) = (x : ℂ) ^ 3 := by
    rw [ha, ← eqn]
    linear_combination -(c : ℂ) ^ 6 * hd
  have ha0 : A ≠ 0 := by
    intro e
    apply pow_ne_zero 3 hx
    rw [← hh, e]
    ring
  refine ⟨δ, A, (x : ℂ) / A, hd, hd0, ha, ?_, mul_div_cancel₀ _ ha0, ha0,
    div_ne_zero hx ha0⟩
  rw [div_pow, div_eq_iff (pow_ne_zero 3 ha0), mul_comm]
  exact hh.symm

private theorem seed (x y c : G) (h : Input x y c) :
    ∃ t : G, x ∣ c ^3 * t - y := by
  have cop : IsCoprime x (c ^3) := h.cop.pow_right
  obtain ⟨u, v, huv⟩ := cop
  refine ⟨v * y, -u * y, ?_⟩
  linear_combination y * huv

private theorem column (x y c t : G) (ht : x ∣ c ^3 * t - y) (r s : G) :
    x ∣ c ^3 * (x * r + t * s) - y * s := by
  obtain ⟨m, hm⟩ := ht
  refine ⟨c ^3 * r + m * s, ?_⟩
  linear_combination s * hm

set_option maxHeartbeats 1200000 in
private theorem basis (x y c : G) (h : Input x y c) (δ A B : ℂ)
    (hd0 : δ ≠ 0) (hab : A * B = (x : ℂ)) (ha0 : A ≠ 0) (hb0 : B ≠ 0) :
    ∃ r s t u : G, x ∣ c ^3 * r - y * s ∧ x ∣ c ^3 * t - y * u ∧
      IsCoprime u (-s) ∧ r * u - t * s = x ∧
      (‖((r : ℂ) + (s : ℂ) * δ) / A‖ ^ 2 +
       ‖((r : ℂ) - (s : ℂ) * δ) / B‖ ^ 2) ^ 2 ≤ 2 * ‖-2 * δ‖ ^ 2 ∧
      Shortest (((r:ℂ)+(s:ℂ)*δ)/A) (((r:ℂ)-(s:ℂ)*δ)/B)
        (((t:ℂ)+(u:ℂ)*δ)/A) (((t:ℂ)-(u:ℂ)*δ)/B) := by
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
  obtain ⟨i, s, j, u, hij, hl, hshort⟩ := hermite a b d e ne
  have hp (r s : G) : a * (r : ℂ) + b * (s : ℂ) =
      (((x * r + w * s : G) : ℂ) + (s : ℂ) * δ) / A := by
    dsimp only [a, b]
    simp only [GaussianInt.toComplex_add, GaussianInt.toComplex_mul]
    ring
  have hn (r s : G) : d * (r : ℂ) + e * (s : ℂ) =
      (((x * r + w * s : G) : ℂ) - (s : ℂ) * δ) / B := by
    dsimp only [d, e]
    simp only [GaussianInt.toComplex_add, GaussianInt.toComplex_mul]
    ring
  rw [hp, hn, det] at hl
  rw [hp i s, hn i s, hp j u, hn j u] at hshort
  refine ⟨x * i + w * s, s, x * j + w * u, u, column x y c w hw i s,
    column x y c w hw j u, ⟨i, j, ?_⟩, ?_, hl, hshort⟩
  · linear_combination hij
  · linear_combination x * hij

set_option maxHeartbeats 1000000 in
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

set_option maxHeartbeats 1600000 in
theorem bridge (x y c : G) (h : Input x y c) :
    ∃ (f : Form) (p q : G), Hit c f p q := by
  obtain ⟨δ, A, B, hd, hd0, ha, hb, hab, ha0, hb0⟩ := roots x y c h
  obtain ⟨r, s, t, u, hrs, htu, prim, hdet, hlen, hshort⟩ := basis x y c h δ A B hd0 hab ha0 hb0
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
  obtain ⟨ma, aa, small, sharp⟩ :=
    estimates x y c a (M f) s h δ A B j k hd ha hb hj hlen hm h3
  obtain ⟨heval, veval⟩ := eval u (-s)
  have heq : H f u (-s) = x := by
    apply GaussianInt.toComplex_injective
    rw [heval, hlin, hlin', mul_comm B A, hab]
  have veq : V f u (-s) = -(c ^3) := by
    apply GaussianInt.toComplex_injective
    rw [map_neg, map_pow]
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hd0)
    rw [veval, hlin, hlin', hb, ha]
    ring
  exact ⟨f, u, -s, dc, ma, aa, ⟨u₀, eu⟩, veq, heq.symm ▸ h.hx,
    heq.symm ▸ h.cop, prim, small, sharp, by rw [heq]; exact h.congruent,
    by rw [heq]; exact h.height, h.heightC, Least.make c f dc δ j k l n hd hlen hshort eval⟩

end GQ7H
