import Mathlib

/-!
Fixed fractional windows of the reflected integer m = N - p.
The two margins allow both the prime and the switched product to be
estimated with the interior constants.
-/

noncomputable section
open Finset
open scoped Classical

namespace J13

structure Band where
  A : ℝ
  B : ℝ
  left : 0.0011 ≤ A
  right : B ≤ 0.99898
  wide : 0.000001 ≤ B - A

namespace Band

theorem pos (u : Band) : 0 < u.A := by linarith [u.left]
theorem len_pos (u : Band) : 0 < u.B - u.A := by linarith [u.wide]
theorem lt (u : Band) : u.A < u.B := sub_pos.mp u.len_pos
theorem lt_one (u : Band) : u.B < 1 := by linarith [u.right]

def lo (u : Band) (N : ℕ) := ⌈(1-u.B) * (N:ℝ)⌉₊ - 1
def hi (u : Band) (N : ℕ) := ⌊(1-u.A) * (N:ℝ)⌋₊

theorem hi_le (u : Band) (N : ℕ) : 1000 * u.hi N ≤ 999 * N := by
  have ha := u.lt.trans u.lt_one
  have hx := Nat.floor_le (mul_nonneg (sub_nonneg.mpr ha.le) (Nat.cast_nonneg (α:=ℝ) N))
  unfold hi
  have hb := mul_le_mul_of_nonneg_right u.left (Nat.cast_nonneg (α:=ℝ) N)
  exact_mod_cast (show 1000 * (⌊(1-u.A)*(N:ℝ)⌋₊:ℝ) ≤ 999 * (N:ℝ) by
    linarith only [hx,hb,Nat.cast_nonneg (α:=ℝ) N])

theorem hi_lt (u : Band) {N : ℕ} (hn : 0 < N) : u.hi N < N := by
  have := u.hi_le N
  omega

theorem lo_le (u : Band) (N : ℕ) : N / 100000 ≤ u.lo N := by
  have hc := Nat.le_ceil ((1-u.B)*(N:ℝ))
  have h : N ≤ 1000 * ⌈(1-u.B)*(N:ℝ)⌉₊ := by
    exact_mod_cast (show (N:ℝ) ≤ 1000 * (⌈(1-u.B)*(N:ℝ)⌉₊:ℝ) by
      linarith only [hc,mul_le_mul_of_nonneg_right u.right (Nat.cast_nonneg (α:=ℝ) N),
        Nat.cast_nonneg (α:=ℝ) N])
  unfold lo
  omega

theorem hinges (u : Band) {N p : ℕ} :
    p ∈ Ioc (u.lo N) (u.hi N) ↔
    (N < 100000*p ∧ p < N ∧ u.A * (N:ℝ) ≤ ((N-p:ℕ):ℝ) ∧ ((N-p:ℕ):ℝ) ≤ u.B * N) := by
  have hx := mul_nonneg (sub_nonneg.mpr (u.lt.trans u.lt_one).le) (Nat.cast_nonneg (α:=ℝ) N)
  rw [mem_Ioc]
  constructor
  · rintro ⟨hl,hh⟩
    have hh' := (Nat.le_floor_iff hx).mp hh
    have hl' : ⌈(1-u.B)*(N:ℝ)⌉₊ ≤ p := by unfold lo at hl; omega
    have hl'' := Nat.ceil_le.mp hl'
    have hm : N < 100000*p := by have := u.lo_le N; omega
    have hn : p < N := by have := u.hi_le N; omega
    refine ⟨hm,hn,?_⟩
    rw [Nat.cast_sub hn.le]
    constructor <;> linarith only [hh',hl'']
  · rintro ⟨hm,hn,ha,hb⟩
    rw [Nat.cast_sub hn.le] at ha hb
    have hl : ⌈(1-u.B)*(N:ℝ)⌉₊ ≤ p := Nat.ceil_le.mpr (by linarith only [hb])
    exact ⟨by unfold lo; omega, (Nat.le_floor_iff hx).mpr (by linarith only [ha])⟩

end Band

namespace WinCount

def pool (u : Band) (N : ℕ) : Finset ℕ :=
  (Ioc (u.lo N) (u.hi N)).filter fun p => p.Prime ∧ N.Coprime p

def volume (u : Band) (N : ℕ) : ℝ := ∑ p ∈ pool u N, Real.log p

lemma mem_pool {u : Band} {N p : ℕ} : p ∈ pool u N ↔
    (N < 100000*p ∧ p < N ∧ u.A * (N:ℝ) ≤ ((N-p:ℕ):ℝ) ∧ ((N-p:ℕ):ℝ) ≤ u.B * N) ∧
      p.Prime ∧ N.Coprime p := by
  rw [pool,mem_filter,u.hinges]

lemma pool_lt {u : Band} {N p : ℕ} (hp : p ∈ pool u N) : p < N :=
  (mem_pool.mp hp).1.2.1

end WinCount
end J13
end
