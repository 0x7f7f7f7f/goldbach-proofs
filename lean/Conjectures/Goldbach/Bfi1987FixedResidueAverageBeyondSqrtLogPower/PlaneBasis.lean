import Mathlib
-- SPDX-License-Identifier: Apache-2.0

/- Elementary functions on the plane, with the interface used by
Brice Pouly, Kloosterman fractions with weights on linear forms and
primes in a fixed residue class, https://doi.org/10.5281/zenodo.25686544.
The identities below are proved directly by polynomial normalization. -/
namespace Complements
section
variable {K : Type*} [CommRing K]

def dot (r v : K × K) : K := r.1 * v.1 + r.2 * v.2
def det (v w : K × K) : K := v.1 * w.2 - v.2 * w.1
def perp (v : K × K) : K × K := (-v.2, v.1)
def act (M : (K × K) × (K × K)) (v : K × K) : K × K := (dot M.1 v, dot M.2 v)
def shift (x v : K × K) (t : K) : K × K := (x.1 + t*v.1, x.2 + t*v.2)

lemma shift_eval (r x v : K × K) (t : K) : dot r (shift x v t) = dot r x + t * dot r v := by
  simp [dot,shift,mul_add,add_assoc,mul_left_comm]
  ring

lemma shift_det (x v : K × K) (t : K) : det x (shift v x t) = det x v := by
  unfold det shift
  dsimp
  ring

lemma minor (a b u v : K × K) :
    dot a u * dot b v - dot a v * dot b u = det a b * det u v := by
  unfold dot det
  ring
end

section
variable {K : Type*} [Field K]

def correction (r h w : K × K) := -(dot r w) / dot r h

lemma valid (r h w : K × K) (z : K) (hr : dot r h ≠ 0) :
    dot r (shift w h z) = 0 ↔ z = correction r h w := by
  simp only [shift_eval, correction, eq_div_iff hr]
  constructor <;> intro hz <;> linear_combination hz

lemma difference (u v h w : K × K) (hu : dot u h ≠ 0) (hv : dot v h ≠ 0) :
    correction u h w - correction v h w =
      det h w * det u v / (dot u h * dot v h) := by
  unfold correction
  field_simp
  unfold det dot
  ring
end

end Complements
