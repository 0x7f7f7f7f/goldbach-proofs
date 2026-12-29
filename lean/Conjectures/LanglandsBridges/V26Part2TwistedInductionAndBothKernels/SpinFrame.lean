import Mathlib

/-!
An oriented hyperbolic basis in the ternary quadratic space.
The cofactor identities determine the third column even in characteristic
two, where the polar form has a radical.
-/

namespace TJ.Spin

abbrev Vec (k : Type) := Fin 3 → k
abbrev M3 (k : Type) := Matrix (Fin 3) (Fin 3) k
abbrev M2 (k : Type) := Matrix (Fin 2) (Fin 2) k

variable {k : Type} [Field k]

def Q (d : k) (x : Vec k) : k := x 0 * x 1 + d * x 2 ^ 2

def ad (d : k) (x : Vec k) : M2 k := !![x 2, x 0 / d; x 1, -x 2]

def Rel (d : k) (X : M3 k) (D : M2 k) : Prop :=
  ∀ x, D * ad d x = ad d (X.mulVec x) * D

def value (d : k) (X : M3 k) (ord : k → ℤ) (s c : ℂ) : Prop :=
  ∃ D : M2 k, D.det ≠ 0 ∧ c = s ^ ord D.det ∧ Rel d X D

def polar (d : k) (u v : Vec k) : k :=
  u 0 * v 1 + u 1 * v 0 + 2 * d * u 2 * v 2

def volume (u v w : Vec k) : k :=
  u 0 * v 1 * w 2 - u 0 * w 1 * v 2 - v 0 * u 1 * w 2 +
    v 0 * w 1 * u 2 + w 0 * u 1 * v 2 - w 0 * v 1 * u 2

structure Frame (d : k) (u v w : Vec k) : Prop where
  first : Q d u = 0
  second : Q d v = 0
  third : Q d w = d
  pair : polar d u v = 1
  left : polar d u w = 0
  right : polar d v w = 0
  oriented : volume u v w = 1

theorem frame_of (d : k) (X : M3 k) (hdet : X.det = 1) (hQ : ∀ x, Q d (X.mulVec x) = Q d x) :
    Frame d (X.col 0) (X.col 1) (X.col 2) := by
  have hpol (x y : Vec k) : polar d x y = Q d (x+y) - Q d x - Q d y := by
    simp [polar, Q]
    ring
  have hp (i j : Fin 3) :
      polar d (X.col i) (X.col j) = polar d (Pi.single i 1) (Pi.single j 1) := by
    rw [hpol, hpol, ← X.mulVec_single_one i, ← X.mulVec_single_one j, ← X.mulVec_add,
      hQ, hQ, hQ]
  constructor
  · rw [← X.mulVec_single_one, hQ]
    simp [Q]
  · rw [← X.mulVec_single_one, hQ]
    simp [Q]
  · rw [← X.mulVec_single_one, hQ]
    simp [Q]
  · rw [hp]
    simp [polar]
  · rw [hp]
    simp [polar]
  · rw [hp]
    simp [polar]
  · rw [Matrix.det_fin_three] at hdet
    exact hdet

namespace Frame

variable {d : k} {u v w : Vec k} (h : Frame d u v w)

include h in
theorem nonzero (hd : d ≠ 0) : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
  by_contra! hz
  have hu := h.first
  rw [Q, hz.1, zero_mul, zero_add] at hu
  have hu₂ : u 2 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hu).resolve_left hd)
  have hp := h.pair
  simp [polar, hz.1, hz.2, hu₂] at hp

include h in
theorem third_col (hd : d ≠ 0) :
    w 0 = 2 * d * (u 2 * v 0 - u 0 * v 2) ∧
    w 1 = 2 * d * (u 1 * v 2 - u 2 * v 1) ∧
    w 2 = u 0 * v 1 - u 1 * v 0 := by
  obtain ⟨_, _, hw, huv, huw, hvw, hdet⟩ := h
  unfold Q at hw
  unfold polar at huv huw hvw
  unfold volume at hdet
  have hw₀ : w 0 = 2 * d * (u 2 * v 0 - u 0 * v 2) := by
    linear_combination -w 0 * hdet + (w 0 * v 2 - v 0 * w 2) * huw +
      (u 0 * w 2 - w 0 * u 2) * hvw + 2 * (u 2 * v 0 - u 0 * v 2) * hw
  have hw₁ : w 1 = 2 * d * (u 1 * v 2 - u 2 * v 1) := by
    linear_combination -w 1 * hdet + (v 1 * w 2 - w 1 * v 2) * huw +
      (w 1 * u 2 - u 1 * w 2) * hvw + 2 * (u 1 * v 2 - u 2 * v 1) * hw
  refine ⟨hw₀, hw₁, ?_⟩
  by_cases h₂ : (2 : k) = 0
  · have hm : u 0 * v 1 - u 1 * v 0 = 1 := by
      linear_combination huv - (u 1 * v 0 + d * u 2 * v 2) * h₂
    have hvol : (u 0 * v 1 - u 1 * v 0) * w 2 = 1 := by
      rw [← hdet, hw₀, hw₁, h₂]
      ring
    rw [hm, one_mul] at hvol
    exact hvol.trans hm.symm
  · apply mul_left_cancel₀ (mul_ne_zero h₂ hd)
    linear_combination -(2 * d * w 2) * hdet + (v 0 * w 1 - w 0 * v 1) * huw +
      (w 0 * u 1 - u 0 * w 1) * hvw + 2 * (u 0 * v 1 - u 1 * v 0) * hw

end Frame
end TJ.Spin
