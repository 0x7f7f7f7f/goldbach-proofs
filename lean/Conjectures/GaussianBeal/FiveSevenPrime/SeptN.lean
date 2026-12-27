import Conjectures.GaussianBeal.SeventeenThreeHigh.Core

noncomputable section

namespace SeptN
open SeventeenThreeHighMaster

open Real Filter Finset NumberField
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple OrderTriple.Quadratic OrderTriple.Completion
open Neighbours
open scoped BigOperators Classical
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def Regular (c : GaussianInt) (n : ℕ) : Prop :=
  (¬2 ∣ gN c ∧ ¬(2 : ℤ) ∣ (c^n).re ∧ (2 : ℤ) ∣ (c^n).im) ∨ 2 ∣ gN c

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma two_div_a_or_b {a b c : GaussianInt} {l m n : ℕ} (hl : 5 ≤ l) (hm : 5 ≤ m)
    (hc2 : ¬ 2 ∣ gN c) (heqn : a ^ l + b ^ m = c ^ n) :
    (2 ∣ gN a ∧ ¬ 2 ∣ gN b) ∨ (2 ∣ gN b ∧ ¬ 2 ∣ gN a) := by
  have h1i_not_c : ¬ (⟨1, 1⟩ : GaussianInt) ∣ c := mt one_add_i_dvd_iff.mp hc2
  have hodd_pow (z : GaussianInt) (m : ℕ) (h : ¬ 2 ∣ gN z) : ¬ 2 ∣ gN (z ^ m) := by
    rw [gN_pow]
    exact fun hd => h (Nat.prime_two.dvd_of_dvd_pow hd)
  have hc_odd : ¬ 2 ∣ gN (c ^ n) := hodd_pow c n hc2
  by_cases ha2 : 2 ∣ gN a
  · left; refine ⟨ha2, ?_⟩
    intro hb2
    apply hc_odd
    rw [← heqn]
    have h1 := one_add_i_dvd_iff.mpr ha2
    have h2 := one_add_i_dvd_iff.mpr hb2
    exact one_add_i_dvd_iff.mp (dvd_add (dvd_pow h1 (by omega)) (dvd_pow h2 (by omega)))
  · right; refine ⟨?_, ha2⟩
    by_contra hb2
    have hpar (z : GaussianInt) (h : ¬ 2 ∣ gN z) : (z.re - z.im) % 2 = 1 := by
      have hnd : ¬ (2 : ℤ) ∣ (z.re - z.im) := mt two_dvd_gN_iff.mpr h
      omega
    have h1 := hpar (a ^ l) (hodd_pow a l ha2)
    have h2 := hpar (b ^ m) (hodd_pow b m hb2)
    have h3 := hpar (c ^ n) hc_odd
    have hre : (c ^ n).re = (a ^ l).re + (b ^ m).re := by rw [← heqn]; rfl
    have him : (c ^ n).im = (a ^ l).im + (b ^ m).im := by rw [← heqn]; rfl
    omega

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma b5_even_im_of_a_even {a b c : GaussianInt} {l m n : ℕ} (hl : 5 ≤ l)
    (ha2 : 2 ∣ gN a) (hc_re : ¬ (2 : ℤ) ∣ (c ^ n).re) (hc_im : (2 : ℤ) ∣ (c ^ n).im)
    (heqn : a ^ l + b ^ m = c ^ n) :
    ¬ (2 : ℤ) ∣ (b ^ m).re ∧ (2 : ℤ) ∣ (b ^ m).im := by
  obtain ⟨q, hq⟩ := one_add_i_dvd_iff.mpr ha2
  have ha3 : (2 : ℤ) ∣ (a ^ l).re ∧ (2 : ℤ) ∣ (a ^ l).im := by
    have hs : (⟨1, 1⟩ : GaussianInt) ^ 2 = ⟨0, 2⟩ := by decide
    let w := (⟨1, 1⟩ : GaussianInt) ^ (l-2) * q ^ l
    have h1 : a ^ l = ⟨0, 2⟩ * w := by
      rw [hq, mul_pow, ← hs]; unfold w
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : 2 ≤ l)]
    rw [h1]
    constructor
    · refine ⟨-w.im, ?_⟩; simp <;> ring
    · refine ⟨w.re, ?_⟩; simp <;> ring
  have hre : (b ^ m).re = (c ^ n).re - (a ^ l).re := by
    have := congrArg Zsqrtd.re heqn; simp at this; linarith
  have him : (b ^ m).im = (c ^ n).im - (a ^ l).im := by
    have := congrArg Zsqrtd.im heqn; simp at this; linarith
  refine ⟨?_, ?_⟩
  · intro hb; apply hc_re; rw [show (c ^ n).re = (b ^ m).re + (a ^ l).re by linarith]
    exact dvd_add hb ha3.1
  · rw [him]; exact dvd_sub hc_im ha3.2

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma unit_rotate_even_im {a b c : GaussianInt} {l m n : ℕ} (hl : 5 ≤ l) (ol : Odd l) (om : Odd m)
    (hc2 : ¬ 2 ∣ gN c) (heqn : a ^ l + b ^ m = c ^ n) :
    ∃ a' b' c' : GaussianInt,
      gN a' = gN a ∧ gN b' = gN b ∧ gN c' = gN c ∧
      (IsCoprime a b → IsCoprime a' b') ∧
      (IsCoprime a c → IsCoprime a' c') ∧
      (IsCoprime b c → IsCoprime b' c') ∧
      ¬ (2 : ℤ) ∣ (c' ^ n).re ∧ (2 : ℤ) ∣ (c' ^ n).im ∧
      a' ^ l + b' ^ m = c' ^ n := by
  have hodd_pow : ¬ 2 ∣ gN (c ^ n) := by
    rw [gN_pow]; exact fun hd => hc2 (Nat.prime_two.dvd_of_dvd_pow hd)
  by_cases him : (2 : ℤ) ∣ (c ^ n).im
  · have hre : ¬ (2 : ℤ) ∣ (c ^ n).re := by
      intro hre; apply hodd_pow; rw [two_dvd_gN_iff]; exact dvd_sub hre him
    exact ⟨a, b, c, rfl, rfl, rfl, id, id, id, hre, him, heqn⟩
  · have hre : (2 : ℤ) ∣ (c ^ n).re := by
      have hnd : ¬ (2 : ℤ) ∣ ((c ^ n).re - (c ^ n).im) := mt two_dvd_gN_iff.mpr hodd_pow
      omega
    have hn_odd : Odd n := by
      rcases Nat.even_or_odd n with ⟨m, hm⟩ | hodd
      · exfalso; apply him
        have hc2_even : ¬ (2 : ℤ) ∣ (c ^ 2).re ∧ (2 : ℤ) ∣ (c ^ 2).im := by
          have hpar : ¬ (2 : ℤ) ∣ (c.re - c.im) := mt two_dvd_gN_iff.mpr hc2
          refine ⟨?_, ⟨c.re * c.im, by simp [sq]; ring⟩⟩
          have : (c ^ 2).re = c.re ^ 2 - c.im ^ 2 := by simp [sq]; ring
          rw [this]; intro ⟨k, hk⟩
          have : (c.re - c.im) * (c.re + c.im) = 2 * k := by linarith
          have h1 : (c.re - c.im) % 2 = 1 := by omega
          have h2 : (c.re + c.im) % 2 = 1 := by omega
          have h3 : ((c.re - c.im) * (c.re + c.im)) % 2 = 1 := by
            rw [Int.mul_emod, h1, h2]; decide
          omega
        have hpow_even : ∀ k : ℕ, (2 : ℤ) ∣ ((c ^ 2) ^ k).im := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            rw [pow_succ]
            change (2 : ℤ) ∣ (((c ^ 2) ^ k).re * (c ^ 2).im + ((c ^ 2) ^ k).im * (c ^ 2).re)
            exact dvd_add (dvd_mul_of_dvd_right hc2_even.2 _) (dvd_mul_of_dvd_left ih _)
        rw [show n = 2 * m by omega, pow_mul]
        exact hpow_even m
      · exact hodd
    let u : GaussianInt := ⟨0, -1⟩
    have hu4 : u ^ 4 = 1 := by decide
    have huN : gN u = 1 := by decide
    have hu_unit : IsUnit u :=
      ⟨⟨u, u ^ 3, by rw [← pow_succ', hu4], by rw [← pow_succ, hu4]⟩, rfl⟩
    have hpow_mod : ∀ m : ℕ, u ^ m = u ^ (m % 4) := by
      intro m
      conv_lhs => rw [← Nat.div_add_mod m 4, pow_add, pow_mul, hu4, one_pow, one_mul]
    have hnn_mod : (n * n) % 4 = 1 := by
      obtain ⟨m, rfl⟩ := hn_odd
      have : (2 * m + 1) * (2 * m + 1) = 4 * (m * m + m) + 1 := by ring
      rw [this]; omega
    have hll : (l * l) % 4 = 1 := by
      obtain ⟨j,rfl⟩ := ol
      rw [show (2*j+1)*(2*j+1) = 4*(j*j+j)+1 by ring]; omega
    let a' := u ^ l * a
    have hmm : (m * m) % 4 = 1 := by
      obtain ⟨j,rfl⟩ := om
      rw [show (2*j+1)*(2*j+1) = 4*(j*j+j)+1 by ring]; omega
    let b' := u ^ m * b
    let c' := u ^ n * c
    have ha'N : gN a' = gN a := by simp [a', gN_mul, gN_pow, huN]
    have hb'N : gN b' = gN b := by simp [b', gN_mul, gN_pow, huN]
    have hc'N : gN c' = gN c := by simp [c', gN_mul, gN_pow, huN]
    have hcop_mul : ∀ {x y : GaussianInt} {u1 u2 : GaussianInt},
        IsUnit u1 → IsUnit u2 → IsCoprime x y → IsCoprime (u1 * x) (u2 * y) := by
      intro x y u1 u2 ⟨w1, hw1⟩ ⟨w2, hw2⟩ ⟨s, t, hst⟩
      refine ⟨s * ↑w1⁻¹, t * ↑w2⁻¹, ?_⟩
      rw [← hw1, ← hw2]
      calc s * ↑w1⁻¹ * (↑w1 * x) + t * ↑w2⁻¹ * (↑w2 * y)
          = s * (((↑w1⁻¹ * ↑w1 : GaussianInt)) * x) + t * (((↑w2⁻¹ * ↑w2 : GaussianInt)) * y) := by ring
        _ = s * x + t * y := by simp
        _ = 1 := hst
    have hc'n : c' ^ n = u * c ^ n := by
      dsimp [c']
      rw [mul_pow, ← pow_mul, hpow_mod (n * n), hnn_mod, pow_one]
    have heqn' : a' ^ l + b' ^ m = c' ^ n := by
      rw [hc'n]; dsimp [a', b']
      rw [mul_pow, mul_pow, ← pow_mul, hpow_mod (l*l), hll, ← pow_mul, hpow_mod (m*m), hmm]
      simp only [pow_one]; linear_combination u * heqn
    have hre' : ¬ (2 : ℤ) ∣ (c' ^ n).re := by
      rw [hc'n]; simp [u]; omega
    have him' : (2 : ℤ) ∣ (c' ^ n).im := by
      rw [hc'n]; simp [u]; exact hre
    refine ⟨a', b', c', ha'N, hb'N, hc'N,
      fun h => hcop_mul (hu_unit.pow l) (hu_unit.pow m) h,
      fun h => hcop_mul (hu_unit.pow l) (hu_unit.pow n) h,
      fun h => hcop_mul (hu_unit.pow m) (hu_unit.pow n) h,
      hre', him', heqn'⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma normalize {a b c : GaussianInt} {l m n : ℕ} (hl : 5 ≤ l) (ol : Odd l) (om : Odd m)
    (heqn : a ^ l + b ^ m = c ^ n) :
    ∃ a' b' c' : GaussianInt,
      gN a' = gN a ∧ gN b' = gN b ∧ gN c' = gN c ∧
      (IsCoprime a b → IsCoprime a' b') ∧
      (IsCoprime a c → IsCoprime a' c') ∧
      (IsCoprime b c → IsCoprime b' c') ∧
      Regular c' n ∧ a' ^ l + b' ^ m = c' ^ n := by
  by_cases ht : 2 ∣ gN c
  · exact ⟨a,b,c,rfl,rfl,rfl,id,id,id,.inr ht,heqn⟩
  obtain ⟨a', b', c', e₁, e₂, e₃, ab, ac, bc, re, im, he⟩ := unit_rotate_even_im hl ol om ht heqn
  exact ⟨a',b',c',e₁,e₂,e₃,ab,ac,bc,.inl ⟨e₃ ▸ ht, re, im⟩, he⟩

end SeptN
