import Mathlib

noncomputable section
open Finset
open scoped ComplexConjugate
namespace Heads

def χ (n : ℕ) : ℝ := (ZMod.χ₄ (n : ZMod 4) : ℤ)
def L (B : ℕ) : ℝ := ∑ d ∈ Icc 1 B, χ d / d
def W (m : ℕ) : ℝ := ∑ d ∈ m.divisors, χ d
def small (m B : ℕ) : ℝ := ∑ d ∈ Icc 1 B, if d ∣ m then χ d else 0
def count (P : ℕ → ℕ) (T B n : ℕ) : ℝ :=
  ∑ j ∈ range T, ∑ d ∈ Icc 1 B, if n ≡ P j [MOD d] then χ d else 0

def fr (q : ℕ) := (Icc 1 q).filter (fun r => Nat.Coprime r q)
def ph (q r n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((r*n : ℕ) : ℝ) / (q : ℝ)))
def waves (P : ℕ → ℕ) (T q r : ℕ) : ℂ := ∑ j ∈ range T, conj (ph q r (P j))
def mode (P : ℕ → ℕ) (q r : ℕ) : ℂ := waves P q q r / q
def roots (P : ℕ → ℕ) (n q : ℕ) : ℕ :=
  ((range q).filter fun j => n ≡ P j [MOD q]).card
def ram (P : ℕ → ℕ) (n q : ℕ) : ℝ :=
  ∑ d ∈ q.divisors, (ArithmeticFunction.moebius (q/d) : ℤ) * (roots P n d : ℝ)
def Ps (Z : ℕ) := (Icc 2 Z).filter Nat.Prime
def big (Z : ℕ) := ∏ p ∈ Ps Z, p ^ Nat.log p Z
def mainTerm (P : ℕ → ℕ) (n Z : ℕ) : ℝ :=
  ∑ q ∈ (big Z).divisors, χ q * ram P n q / q
def periodic (P : ℕ → ℕ) := ∀ q i j : ℕ, i ≡ j [MOD q] → P i ≡ P j [MOD q]

def step (r j : ℕ) := r + 96 * (j + 1)
def yy (a t : ℕ) := t * (a + 6 * t)
def poly (a r j : ℕ) := a ^ 4 + yy a (step r j) ^ 2
def head (n : ℕ) := if n % 4 = 1 ∨ n % 16 = 8 then 2 else 1
open scoped Classical in
def good (D n : ℕ) := (Icc 1 n).filter fun t =>
    (yy (head n) t : ℝ) ≤ Real.log (n : ℝ) ^ (2 * D) ∧
      ∃ z w : ℕ, z ≤ w ∧ n = head n ^ 4 + yy (head n) t ^ 2 + z ^ 2 + w ^ 2

lemma χ_mul (a b : ℕ) : χ (a*b) = χ a * χ b := by
  unfold χ
  rw [Nat.cast_mul, map_mul,Int.cast_mul]

lemma χ_one : χ 1 = 1 := by simp [χ]

lemma χ_choices (a : ℕ) : χ a = 0 ∨ χ a = 1 ∨ χ a = -1 := by
  unfold χ
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  split_ifs <;> simp

lemma abs_χ (a : ℕ) : |χ a| ≤ 1 := by
  rcases χ_choices a with h|h|h <;> simp [h]

lemma χ_even {a : ℕ} (h : 2 ∣ a) : χ a = 0 := by
  obtain ⟨a,rfl⟩ := h
  rw [χ_mul,show χ 2 = 0 by unfold χ; rw [ZMod.χ₄_nat_eq_if_mod_four]; norm_num,zero_mul]
