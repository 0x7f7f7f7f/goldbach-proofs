import Conjectures.TriangleLogSaving.Eu06.SignSpec
import Conjectures.TriangleLogSaving.Eu06.SignCut
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset
open scoped Classical

noncomputable section
namespace EU6.SignCut

lemma getScale {Y n t z C M u : ℕ} (hy : 0 < Y) (hz : 0 < z) (hc : 0 < C)
    (eq : 100*z*C = M) (hlo : M^16 ≤ u) (hhi : u ≤ 3*M^16)
    (h1 : 2*Y^2000 ≤ n) (h2 : n ≤ 4*Y^2000)
    (ht1 : C*Y^125 < t) (ht2 : t ≤ 2*C*Y^125) : Scale (u*n) t z := by
  have ep : (M*Y^125)^16 = M^16 * Y^2000 := by rw [mul_pow,←pow_mul]
  constructor
  · intro k hk
    have hbase : k*t ≤ M*Y^125 := by
      refine (Nat.mul_le_mul hk ht2).trans_eq ?_
      rw [←eq]
      ring
    exact (Nat.pow_le_pow_left hbase 16).trans
      (ep.trans_le (Nat.mul_le_mul hlo (by omega)))
  · intro k hk
    let W := z*C*Y^125
    have hw : 0 < W := by unfold W; positivity
    have hbase : 125*W ≤ k*t := by
      calc
        _ = 125*z*(C*Y^125) := by unfold W; ring
        _ ≤ _ := Nat.mul_le_mul hk ht1.le
    calc
      _ ≤ 3*M^16 * (4*Y^2000) := Nat.mul_le_mul hhi h2
      _ = 12 * (M*Y^125)^16 := by rw [ep]; ring
      _ = 12 * (100*W)^16 := by rw [show M*Y^125 = 100*W by rw [←eq]; unfold W; ring]
      _ < (125*W)^16 := by
        rw [mul_pow 100 W 16,mul_pow 125 W 16,←mul_assoc]
        exact Nat.mul_lt_mul_of_pos_right (by decide : 12 * 100^16 < (125:ℕ)^16) (pow_pos hw 16)
      _ ≤ (k*t)^16 := Nat.pow_le_pow_left hbase _

/-- The prime t gives the only incomplete part of the divisor sum.
The adjusting prime and the factor h are both invisible below the resulting cutoff. -/
lemma reduceWeight {Y n t h r z C Q u D a : ℕ}
    (s : Scale (u*n) t z) (hdiv : ∀ i : ℕ, 0 < i → i < 125*z → i ∣ Q)
    (hD : 1 < D) (ha : 0 < a) (hu : u = D*a) (hq : Q.Coprime a)
    (hy : 4 ≤ Y) (huy : u ≤ Y) (hc : 0 < C)
    (h1 : 2*Y^2000 ≤ n) (h2 : n ≤ 4*Y^2000) (ht : t.Prime) (ht1 : C*Y^125 < t)
    (hh : 0 < h) (hhy : h ≤ Y^7) (hqh : Q.Coprime h) (hr : r.Prime) (hr1 : Y^400 < r) :
    wt (u*n) (u*t*h*r) = HD04.SW.f (u*n) D t := by
  have yp : 0 < Y := by omega
  have up : 1 < u := by rw [hu]; exact hD.trans_le (Nat.le_mul_of_pos_right _ ha)
  have hp : u*h ≤ Y^8 := by
    refine (Nat.mul_le_mul huy hhy).trans_eq ?_
    exact Nat.pow_succ'.symm
  have ht' : u*h < t :=
    hp.trans_lt (((Nat.pow_le_pow_right yp (by decide : 8 ≤ 125)).trans
      (Nat.le_mul_of_pos_left _ hc)).trans_lt ht1)
  have hn : (u*h)^16 ≤ u*n := by
    have hpow := Nat.pow_le_pow_left hp 16
    rw [←pow_mul] at hpow
    exact hpow.trans ((Nat.pow_le_pow_right yp (by decide : 8*16 ≤ 2000)).trans
      (((Nat.le_mul_of_pos_left (Y^2000) Nat.zero_lt_two).trans h1).trans
        (Nat.le_mul_of_pos_left n (Nat.zero_lt_one.trans up))))
  have hu' : u*n < r^16 := by
    have hb : u*n ≤ Y^2002 := by
      calc
        _ ≤ Y*(4*Y^2000) := Nat.mul_le_mul huy h2
        _ ≤ Y*(Y*Y^2000) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hy)
        _ = Y^2002 := by rw [←Nat.pow_succ',←Nat.pow_succ']
    have hl := Nat.pow_lt_pow_left hr1 (by decide : (16:ℕ) ≠ 0)
    rw [←pow_mul] at hl
    exact (hb.trans (Nat.pow_le_pow_right yp (by decide : 2002 ≤ 400*16))).trans_lt hl
  change HD04.wt _ _ = _
  rw [HD04.Cell.wt_prime (C := u*h) (t := t) (by ring)
      (up.trans_le (Nat.le_mul_of_pos_right _ hh)) ht ht' hn hr hu',
      show u*h = D*(a*h) by rw [hu,mul_assoc]]
  apply strip (by omega) (Nat.mul_pos ha hh)
  intro i hi hcut
  exact (hq.mul_right hqh).of_dvd_left (hdiv i hi (s.lt hcut))

end EU6.SignCut
