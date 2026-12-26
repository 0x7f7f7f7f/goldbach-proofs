import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut2Scale
import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut2Residue
import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut2StdPart

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Residue square roots and the defining equations of the real functions.
   Adapted from openai/math, RankCircuits.NSA.{Real,Scale,ResidueLaw}
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/
noncomputable section
namespace Conjectures.Bsd.ShaAvArenaV2.NSA
open Filter Growth

def hfloor (x : Hy ℝ) : Hy ℤ := hyMap Int.floor x
def hceil (x : Hy ℝ) : Hy ℤ := hyMap Int.ceil x
def hnfloor (x : Hy ℝ) : Hy ℕ := hyMap Nat.floor x

theorem grow_std (x : ℝ) : Grow 2 (std x) 1 := EmbedStd.bounded x
theorem trop_std (x : ℝ) : Grow 2 (std x) 1 ∧ (std x = 0 ∨ Grow 2 1 (std x)) :=
  EmbedStd.estimates x

theorem trop_hsqrt (x : Hy ℝ) : 0 ≤ hsqrt x ∧ (hsqrt x)^2 = max x 0 := by
  obtain ⟨j,v,rfl⟩ := hy_single_germ x
  constructor
  · change std (0:ℝ) ≤ hyMap Real.sqrt (germ j v)
    rw [← germ_const j (0:ℝ), hyMap_germ]
    exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun _ => Real.sqrt_nonneg _)
  · rw [pow_two]
    change hyMap₂ (· * ·) (hyMap Real.sqrt (germ j v)) (hyMap Real.sqrt (germ j v)) =
      hyMap₂ max (germ j v) (std (0:ℝ))
    rw [← germ_const j (0:ℝ), hyMap_germ, hyMap₂_germ, hyMap₂_germ, germ_eq]
    exact Eventually.of_forall fun i => by simpa only [pow_two] using (Real.sq_sqrt' (x := v i))

end Conjectures.Bsd.ShaAvArenaV2.NSA

namespace Conjectures.Bsd.ShaInitialV2.W1.Scale
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA (trop_hsqrt)
variable {G : Scale}

theorem Mod.sqrt {x : Hy ℝ} (h : G.Mod x) : G.Mod (hsqrt x) := by
  obtain ⟨hp,he⟩ := trop_hsqrt x
  rcases le_total (hsqrt x) 1 with e|e
  · exact Growth.Grow.of_abs_le (by rw [abs_of_nonneg hp, abs_one]; exact e)
  · have ht : hsqrt x ≤ Max.max x 0 := by
      rw [← he, pow_two]
      exact le_mul_of_one_le_right hp e
    apply Growth.Grow.trans _ (show Growth.Grow G.v (Max.max x 0) 1 from h.max G.mod_zero)
    apply Growth.Grow.of_abs_le
    rw [abs_of_nonneg hp, abs_of_nonneg (le_max_right _ _)]
    exact ht

def R.sqrt (x : G.R) : G.R := G.res (hsqrt x.val)

theorem res_sqrt_props {x : Hy ℝ} (hx : G.Mod x) :
    0 ≤ G.res (hsqrt x) ∧ (G.res (hsqrt x))^2 = max (G.res x) 0 := by
  constructor
  · rw [← G.res_zero, res_le_iff G.mod_zero hx.sqrt]
    exact Growth.AlmostLE.of_le (trop_hsqrt _).1
  · rw [← res_pow hx.sqrt, (trop_hsqrt _).2, res_max hx G.mod_zero, res_zero]

theorem R.sqrt_props (x : G.R) : 0 ≤ x.sqrt ∧ x.sqrt^2 = max x 0 := by
  simpa only [sqrt, res_val] using res_sqrt_props x.mod

@[simp] theorem R.val_sqrt (x : G.R) : x.sqrt.val = hsqrt x.val := by
  have t : 0 ≤ x.sqrt.val := x.sqrt_props.1
  apply (sq_eq_sq₀ t (trop_hsqrt _).1).mp
  rw [(trop_hsqrt _).2, ← R.val_pow, x.sqrt_props.2]
  rfl

theorem res_sqrt {x : Hy ℝ} (hx : G.Mod x) :
    G.res (hsqrt x) = (G.res x).sqrt :=
  have h := res_sqrt_props hx
  have k := (G.res x).sqrt_props
  (sq_eq_sq₀ h.1 k.1).mp (h.2.trans k.2.symm)

end Conjectures.Bsd.ShaInitialV2.W1.Scale
