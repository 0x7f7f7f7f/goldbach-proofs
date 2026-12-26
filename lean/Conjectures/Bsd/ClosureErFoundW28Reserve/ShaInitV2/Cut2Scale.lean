import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut2Growth

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Ordered polynomial scales for the W1 quotient. Based on openai/math
   RankCircuits.NSA.Scale, 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/
noncomputable section
namespace Conjectures.Bsd.ShaAvArenaV2.Growth
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {g x y z : K}

theorem Grow.scale_of (h : Grow g x 1) : Grow g (scale x) 1 := by
  rcases le_total 2 |x| with e|e
  · rw [scale, max_eq_right e]
    exact (Grow.of_abs_le (abs_abs x).le).trans h
  · rw [scale, max_eq_left e]
    exact ⟨1, by rw [pow_one, abs_one, mul_one, abs_of_pos zero_lt_two]; exact two_le_scale _⟩

theorem Grow.change (h : Grow x y z) (e : Grow g x 1) : Grow g y z :=
  h.mono_scale e.scale_of

theorem Grow.base_of_le (h : |x| ≤ |y|) : Grow y x 1 :=
  ⟨1, by rw [pow_one, abs_one, mul_one]; exact h.trans (le_max_right ..)⟩

end Conjectures.Bsd.ShaAvArenaV2.Growth

namespace Conjectures.Bsd.ShaInitialV2.W1.Scale
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaInitialV2.W2
open Growth

variable {G H : Scale} {x y : Hy ℝ}

theorem ext (e : G.cls = H.cls) : G = H := by
  cases G
  cases H
  congr

theorem of_eq_of {x y : Hy ℝ} {h : BelowHorizon x} {k : BelowHorizon y} :
    of x h = of y k ↔ Grow y x 1 ∧ Grow x y 1 :=
  ⟨fun e => Quotient.exact (congrArg Scale.cls e), fun e => ext (Quotient.sound e)⟩

@[simp] theorem v_bot : v ⊥ = 2 := by simp [v]
theorem two_le (G : Scale) : 2 ≤ G.v := ScaleExt.two_le_v G
theorem v_pos (G : Scale) : 0 < G.v := ScaleExt.v_pos G

theorem below (G : Scale) : BelowHorizon G.v := by
  unfold v
  split
  · exact fun h => G.bound (Growth.Grow.weaken h)
  · exact fun h => G.bound (Growth.Grow.change h (Growth.Grow.scale_self _))

@[simp] theorem of_v (G : Scale) : of G.v G.below = G := by
  apply ext
  change Quotient.mk scaleSetoid G.v = G.cls
  by_cases e : G = ⊥
  · subst G
    rw [v_bot]
    rfl
  rw [v, ite_eq_right e]
  refine Eq.trans (b := Quotient.mk scaleSetoid G.cls.out) (Quotient.sound ?_) (Quotient.out_eq _)
  exact ⟨Growth.Grow.scale_self _, Growth.Grow.base_of_le
    ((le_max_right 2 |G.cls.out|).trans (le_abs_self _))⟩

theorem v_of (x : Hy ℝ) (h : BelowHorizon x) :
    Grow x (of x h).v 1 ∧ Grow (of x h).v x 1 := of_eq_of.mp (of_v _)

theorem le_def : G ≤ H ↔ Grow H.v G.v 1 := Iff.rfl
theorem lt_def : G < H ↔ Much G.v 1 H.v := Iff.rfl

theorem eq_def : G = H ↔ Grow H.v G.v 1 ∧ Grow G.v H.v 1 := by
  rw [← of_eq_of (h:=G.below) (k:=H.below), of_v, of_v]

private theorem total (G H : Scale) : G ≤ H ∨ H ≤ G :=
  (le_total |G.v| |H.v|).imp Growth.Grow.base_of_le Growth.Grow.base_of_le

instance : LinearOrder Scale where
  le_refl G := Growth.Grow.base_of_le le_rfl
  le_trans _ _ _ h k := Growth.Grow.change h k
  le_antisymm _ _ f g := eq_def.mpr ⟨f,g⟩
  le_total := total
  lt := (· < ·)
  lt_iff_le_not_ge G H :=
    ⟨fun h => ⟨(total G H).resolve_right h,h⟩,fun h => h.2⟩
  toDecidableLE _ _ := Classical.propDecidable _

instance : OrderBot Scale where
  bot_le G := by
    rw [le_def, v_bot]
    exact ScaleExt.mod_two G

instance : Inhabited Scale := ⟨⊥⟩

theorem v_strictMono : StrictMono v := by
  intro G H h
  exact lt_of_not_ge fun e => h (Growth.Grow.base_of_le (by
    rw [abs_of_pos H.v_pos, abs_of_pos G.v_pos]
    exact e))

theorem of_le {h : BelowHorizon x} : of x h ≤ G ↔ G.Mod x :=
  ⟨fun e => Growth.Grow.change (v_of x h).2 e, fun e => Growth.Grow.change (v_of x h).1 e⟩

theorem mod_iff : G.Mod x ↔ ∃ n : ℕ, |x| ≤ G.v ^ n := ScaleExt.mod_iff
theorem tiny_iff : G.Tiny x ↔ ∀ n : ℕ, |x| < (G.v ^ n)⁻¹ := ScaleExt.tiny_iff
theorem Mod.mono (h : G.Mod x) (e : G ≤ H) : H.Mod x := Growth.Grow.change h e
theorem Tiny.mono (h : G.Tiny x) (e : H ≤ G) : H.Tiny x := fun k => h (Growth.Grow.change k e)
theorem mod_one (G : Scale) : G.Mod 1 := ScaleExt.mod_one G
theorem mod_zero (G : Scale) : G.Mod 0 := ScaleExt.mod_zero G
theorem Tiny.mod (h : G.Tiny x) : G.Mod x := ScaleExt.mod_of_tiny h
theorem Mod.mul (h : G.Mod x) (j : G.Mod y) : G.Mod (x*y) := ScaleExt.mod_mul h j
theorem Tiny.mul_mod (h : G.Tiny x) (j : G.Mod y) : G.Tiny (x*y) := ScaleExt.tiny_mul_mod h j
theorem Mod.neg (h : G.Mod x) : G.Mod (-x) := ScaleExt.mod_neg h
theorem Mod.abs (h : G.Mod x) : G.Mod |x| := ScaleExt.mod_abs h
theorem Mod.add (h : G.Mod x) (j : G.Mod y) : G.Mod (x+y) := ScaleExt.mod_add h j
theorem Mod.sub (h : G.Mod x) (j : G.Mod y) : G.Mod (x-y) := ScaleExt.mod_sub h j
theorem Mod.max (h : G.Mod x) (j : G.Mod y) : G.Mod (max x y) := by
  rcases le_total x y with e|e
  · rwa [max_eq_right e]
  · rwa [max_eq_left e]
theorem Mod.min (h : G.Mod x) (j : G.Mod y) : G.Mod (min x y) := by
  rcases le_total x y with e|e
  · rwa [min_eq_left e]
  · rwa [min_eq_right e]
theorem tiny_zero (G : Scale) : G.Tiny 0 := fun h => one_ne_zero (Growth.Grow.eq_zero h)
theorem Tiny.neg (h : G.Tiny x) : G.Tiny (-x) := ScaleExt.tiny_neg h
theorem Tiny.abs (h : G.Tiny x) : G.Tiny |x| := ScaleExt.tiny_abs h
theorem Tiny.add (h : G.Tiny x) (j : G.Tiny y) : G.Tiny (x+y) := ScaleExt.tiny_add h j
theorem Tiny.sub (h : G.Tiny x) (j : G.Tiny y) : G.Tiny (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add j.neg
theorem Tiny.max (h : G.Tiny x) (j : G.Tiny y) : G.Tiny (max x y) := by
  rcases le_total x y with e|e
  · rwa [max_eq_right e]
  · rwa [max_eq_left e]
theorem Tiny.min (h : G.Tiny x) (j : G.Tiny y) : G.Tiny (min x y) := by
  rcases le_total x y with e|e
  · rwa [min_eq_left e]
  · rwa [min_eq_right e]

theorem Mod.pow (h : G.Mod x) (n : ℕ) : G.Mod (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact mod_one G
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem mod_std (G : Scale) (a : ℝ) : G.Mod (std a) :=
  ScaleExt.mod_mem (ScaleExt.std_mem G a)

end Conjectures.Bsd.ShaInitialV2.W1.Scale
