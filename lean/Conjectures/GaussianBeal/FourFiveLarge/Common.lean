import Conjectures.GaussianBeal.CubeLargePair.CrossAway
import Conjectures.GaussianBeal.FiveLargePair.FiveN

/-
The local orbit and its transport are adapted from
Conjectures.GaussianBeal.CubeLargePair.PairX. The four fourth roots rotate
the local problem, and summing all four directions makes the estimate
independent of the root chosen at each place.
-/

noncomputable section

namespace G45Large
open GaussCross (cross_two cross_three cross_away two w2 j2 f2 r2)
open SeventeenThreeHighMaster

open Real Filter Finset NumberField
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple OrderTriple.Quadratic OrderTriple.Completion
open Neighbours
open scoped BigOperators Classical

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def rot4 {K : Type*} [CommRing K] (i y : K) : Fin 4 → K
  | 0 => y
  | 1 => i * y
  | 2 => -y
  | 3 => -(i * y)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma rot4_pow {K : Type*} [CommRing K] (i y : K) (hi : i ^ 2 = -1) (k : Fin 4) :
    rot4 i y k ^ 4 = y ^ 4 := by
  fin_cases k
  · rfl
  · simp only [rot4]; rw [mul_pow, show (4 : ℕ) = 2 * 2 by decide, pow_mul, hi]; ring
  · simp only [rot4]; ring
  · simp only [rot4]; rw [neg_pow, show (-1 : K) ^ 4 = 1 by norm_num, one_mul, mul_pow,
        show (4 : ℕ) = 2 * 2 by decide, pow_mul, hi]; ring

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma rot4_map {K L : Type*} [CommRing K] [CommRing L] (σ : K →+* L) (i y : K) (k : Fin 4) :
    σ (rot4 i y k) = rot4 (σ i) (σ y) k := by
  fin_cases k <;> simp [rot4]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def orbitPN {p : Nat.Primes} (w i r : PadicAlgCl p.val) (g : ℝ) : Prop :=
  ∃ d0 d1 d2 d3 : ℝ,
    LocalPN p w (i * (1 + r)) (1 - r) d0 ∧
    LocalPN p w (i * (1 + i * r)) (1 - i * r) d1 ∧
    LocalPN p w (i * (1 + -r)) (1 - -r) d2 ∧
    LocalPN p w (i * (1 + -(i * r))) (1 - -(i * r)) d3 ∧
    g ≤ d0 + d1 + d2 + d3

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma orbitPN_neg {p : Nat.Primes} {w i r : PadicAlgCl p.val} {g : ℝ}
    (h : orbitPN (p := p) w i (-r) g) : orbitPN (p := p) w i r g := by
  obtain ⟨d0, d1, d2, d3, h0, h1, h2, h3, hg⟩ := h
  simp only [mul_neg, neg_neg] at h1 h2 h3
  exact ⟨d2, d3, d0, d1, h2, h3, h0, h1, by linarith⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma orbitPN_i {p : Nat.Primes} {w i r : PadicAlgCl p.val} {g : ℝ}
    (hi : i ^ 2 = -1) (h : orbitPN (p := p) w i (i * r) g) : orbitPN (p := p) w i r g := by
  obtain ⟨d0, d1, d2, d3, h0, h1, h2, h3, hg⟩ := h
  rw [show i * (i * r) = -r by rw [← mul_assoc, ← sq, hi, neg_one_mul]] at h1 h3
  rw [neg_neg] at h3
  exact ⟨d3, d0, d1, d2, h3, h0, h1, h2, by linarith⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma orbitPN_to_fin4 {p : Nat.Primes} {w i x y : PadicAlgCl p.val} {g : ℝ}
    (hx : VExact p.val x 0) (h : orbitPN (p := p) w i (y / x) g) :
    ∃ d : Fin 4 → ℝ, (∀ k, LocalPN p w (i * (x + rot4 i y k)) (x - rot4 i y k) (d k)) ∧
      g ≤ ∑ k : Fin 4, d k := by
  obtain ⟨d0, d1, d2, d3, h0, h1, h2, h3, hg⟩ := h
  refine ⟨![d0, d1, d2, d3], ?_, ?_⟩
  · intro k
    fin_cases k
    · simpa [rot4] using localPN_lift hx h0
    · have h1' : LocalPN p w (i * (1 + i * y / x)) (1 - i * y / x) d1 := by
        simpa [mul_div_assoc] using h1
      simpa [rot4] using localPN_lift hx h1'
    · have h2' : LocalPN p w (i * (1 + (-y) / x)) (1 - (-y) / x) d2 := by
        simpa [neg_div] using h2
      simpa [rot4] using localPN_lift hx h2'
    · have h3' : LocalPN p w (i * (1 + (-(i * y)) / x)) (1 - (-(i * y)) / x) d3 := by
        simpa [neg_div, mul_div_assoc] using h3
      simpa [rot4] using localPN_lift hx h3'
  · simp [Fin.sum_univ_four]; linarith


end G45Large
end
