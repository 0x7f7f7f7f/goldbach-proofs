import Conjectures.Bsd.ClosureShaInitialV2.W2aNsaResidue

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Adapted from openai/math, NSA.StdPart, Apache-2.0
   25d68c071b4859f800ddbe07a3d51f37830104d2. -/
noncomputable section
namespace Conjectures.Bsd.ShaAvArenaV2.NSA
open Growth

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [EmbedStd K]

namespace EmbedStd

variable (K) in
abbrev hom : ℝ →+* K where
  toFun := up
  map_zero' := zero
  map_one' := one
  map_add' := add
  map_mul' := mul

lemma ofNat (n : ℕ) [n.AtLeastTwo] : (up (ofNat(n)) : K) = ofNat(n) :=
  map_ofNat (hom K) n
lemma natCast (n : ℕ) : (up (↑n) : K) = ↑n :=
  map_natCast (hom K) n
lemma intCast (n : ℤ) : (up (↑n) : K) = ↑n :=
  map_intCast (hom K) n
lemma ratCast (n : ℚ) : (up (↑n) : K) = ↑n :=
  map_ratCast (hom K) n
lemma neg (a : ℝ) : (up (-a) : K) = -(up a) :=
  map_neg (hom K) a
lemma inv (a : ℝ) : (up (a⁻¹) : K) = (up a)⁻¹ :=
  map_inv₀ (hom K) a
lemma abs (a : ℝ) : (up (|a|) : K) = |(up a)| :=
  by rw [abs_eq_max_neg, abs_eq_max_neg, mono.monotone.map_max, neg]
lemma sub (a b : ℝ) : (up (a-b) : K) = (up a)-(up b) :=
  map_sub (hom K) a b
lemma div (a b : ℝ) : (up (a/b) : K) = (up a)/(up b) :=
  map_div₀ (hom K) a b
lemma pow (a : ℝ) (n : ℕ) : (up (a^n) : K) = (up a)^n :=
  map_pow (hom K) a n
lemma min (a b : ℝ) : (up (min a b) : K) = min (up a) (up b) :=
  mono.monotone.map_min
lemma max (a b : ℝ) : (up (max a b) : K) = max (up a) (up b) :=
  mono.monotone.map_max

lemma eq (a b : ℝ) : (up a : K) = up b ↔ a = b := mono.injective.eq_iff
lemma lt (a b : ℝ) : (up a : K) < up b ↔ a < b := mono.lt_iff_lt
lemma le (a b : ℝ) : (up a : K) ≤ up b ↔ a ≤ b := mono.le_iff_le

lemma bounded (a : ℝ) : Grow 2 (up a : K) 1 := by
  obtain ⟨n,h⟩ := pow_unbounded_of_one_lt |a| (by norm_num : (1:ℝ)<2)
  refine ⟨n, ?_⟩
  have l := (le (K := K) ..).mpr h.le
  rw [abs, pow, ofNat] at l
  simpa using l

end EmbedStd
end Conjectures.Bsd.ShaAvArenaV2.NSA
