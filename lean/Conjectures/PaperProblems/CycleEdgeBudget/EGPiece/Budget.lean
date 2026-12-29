import Mathlib

namespace CyclePartitionProof

/-!
# Numerical bounds for the two path closures

The choice (64/3) * √(r/H) allows one request per vertex. In particular
the parity proof can use its original count bounds without rounding a
fractional request cap.
-/

namespace EGSharp

structure PieceBudget (r H p : ℝ) (k : ℕ) (L : ℝ) : Prop where
  two : 2 ≤ k
  capacity : 8*r ≤ (k : ℝ)*(p*H)
  spare : (k : ℝ) ≤ H/4
  quota : 4 ≤ p*H/2
  length : ∀ t : ℝ, 0 ≤ t → t ≤ 33/32*p*r →
    6*Real.sqrt (t/(p*H/8))+4 ≤ L
  positive : 0 < L
  width : 12*((k : ℝ)+k+L+4) ≤ p*H/8
  area : 48*(r*L) ≤ (p*H/8)^2

theorem pieceBudget {r H p : ℝ} (hH : 2^60 ≤ H) (hr : H ≤ r)
    (hp : 0 < p) (small : p ≤ 1/256)
    (power : 2^16*r*Real.sqrt r ≤ p^2*H^2*Real.sqrt H) :
    ∃ k L, PieceBudget r H p k L := by
  have h0 : 1024 ≤ H := by linarith
  have h : 0 < H := by linarith
  have r0 : 0 < r := h.trans_le hr
  let x := Real.sqrt (r/H)
  let q := p*H/8
  let k := ⌈r/q⌉₊
  have q0 : 0 < q := by unfold q; positivity
  have x0 : 0 ≤ x := Real.sqrt_nonneg _
  have hx : x^2 = r/H := Real.sq_sqrt (by positivity)
  have x1 : 1 ≤ x := by
    have hx' : 1 ≤ x^2 := by rw [hx]; exact (one_le_div h).mpr hr
    nlinarith only [hx', x0]
  have sq : 1024*r*x ≤ q^2 := by
    have hs := Real.sqrt_pos.mpr h
    apply le_of_mul_le_mul_right _ hs
    calc
      1024*r*x*Real.sqrt H = 1024*r*Real.sqrt r := by
        rw [show x = _ from Real.sqrt_div r0.le H]
        field_simp
      _ ≤ q^2 * Real.sqrt H := by unfold q; linarith
  have qr : 1024*r ≤ q^2 := by nlinarith only [sq,r0,x1]
  have qx : 1024*x ≤ q := by
    have rx : x^2*H = r := (eq_div_iff h.ne').mp hx
    have hx' : 1024*x^2 ≤ r := by
      nlinarith only [rx,mul_le_mul_of_nonneg_right h0 (sq_nonneg x)]
    apply le_of_sq_le_sq _ q0.le
    nlinarith only [hx',qr]
  have qH : q ≤ H/2048 := by
    unfold q
    linarith only [mul_le_mul_of_nonneg_right small h.le]
  have klo : r/q ≤ (k : ℝ) := Nat.le_ceil _
  have khi : (k : ℝ) < q/1024+1 := by
    have hk := Nat.ceil_lt_add_one (show 0 ≤ r/q by positivity)
    have hrq : r/q ≤ q/1024 := (div_le_iff₀ q0).mpr (by nlinarith only [qr])
    exact hk.trans_le (by linarith)
  have k2 : 2 ≤ k := by
    have t : (2 : ℝ) ≤ r/q := (le_div_iff₀ q0).mpr (by linarith)
    exact_mod_cast t.trans klo
  refine ⟨k, 64/3*x, k2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hcap := (div_le_iff₀ q0).mp klo
    unfold q at hcap
    linarith only [hcap]
  · linarith only [khi,qH,h0]
  · unfold q at qx
    linarith only [qx,x1]
  · intro t ht ht'
    have hratio : t / q ≤ (33/4)*(r/H) := by
      apply (div_le_iff₀ q0).mpr
      calc
        _ ≤ 33/32*p*r := ht'
        _ = 33/4*(r/H)*q := by unfold q; field_simp; ring
    have hlen : Real.sqrt (t / q) ≤ 26/9*x := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [Real.sq_sqrt (by positivity)]
      nlinarith only [hratio,hx,sq_nonneg x]
    change 6*Real.sqrt (t/q)+4 ≤ 64/3*x
    linarith only [hlen,x1]
  · linarith only [x1]
  · change 12*((k : ℝ)+k+64/3*x+4) ≤ q
    linarith only [khi,qx,x1]
  · change 48*(r*(64/3*x)) ≤ q^2
    linarith only [sq]

end EGSharp

end CyclePartitionProof
