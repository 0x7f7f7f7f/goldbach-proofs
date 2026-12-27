import Conjectures.Bsd.ClosureErVerbatimHxArchiveW28P757Part1Reserve.V003
import Conjectures.Bsd.LfunctionRational.Part12
import Mathlib.Algebra.Order.Field.Subfield
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Group.Prod
import Mathlib.NumberTheory.NumberField.Discriminant.Defs

/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
-/
/- Explicit proof references from cadamcat/tate-shafarevich-finiteness-lean4
   at 7f684fc5d47bc2c0db67b59a84d9485c237994bf, adapted to the pinned declarations. -/

/- Residue proofs also follow Cut2Growth, Cut2Residue and Cut2ResidueLaw at 76a0e5de,
   specialized here to the pinned model with unrestricted index universes. -/
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Growth

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {g x y z w : K}

theorem AlmostEq.bounded (h : AlmostEq g x y) (b : Grow g y 1) : Grow g x 1 := by
  simpa using (Much.grow h).add b

theorem AlmostEq.neg (h : AlmostEq g x y) : AlmostEq g (-x) (-y) := by
  unfold AlmostEq
  rw [neg_sub_neg]
  exact h.symm

theorem AlmostEq.sub (h : AlmostEq g x y) (k : AlmostEq g z w) :
    AlmostEq g (x-z) (y-w) := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

theorem AlmostEq.abs (h : AlmostEq g x y) : AlmostEq g |x| |y| :=
  (Grow.of_abs_le (abs_abs_sub_abs_le x y)).trans_much h

theorem AlmostLE.max_right (h : AlmostLE g x y) (z : K) : AlmostLE g x (max y z) :=
  h.trans (.of_le (le_max_left ..))

omit [IsStrictOrderedRing K] in
theorem AlmostLE.max_lub (h : AlmostLE g x z) (k : AlmostLE g y z) :
    AlmostLE g (max x y) z := by
  rcases le_total x y with e|e
  · rwa [max_eq_right e]
  · rwa [max_eq_left e]

theorem AlmostEq.max (h : AlmostEq g x y) (k : AlmostEq g z w) :
    AlmostEq g (max x z) (max y w) :=
  AlmostLE.antisymm
    ((h.le.max_right w).max_lub (k.le.trans (.of_le (le_max_right ..))))
    ((h.symm.le.max_right z).max_lub (k.symm.le.trans (.of_le (le_max_right ..))))

theorem AlmostEq.min (h : AlmostEq g x y) (k : AlmostEq g z w) :
    AlmostEq g (min x z) (min y w) := by
  have flip (a b : K) : -Max.max (-a) (-b) = Min.min a b := by
    rcases le_total a b with e|e
    · rw [max_eq_left (neg_le_neg e), min_eq_left e, neg_neg]
    · rw [max_eq_right (neg_le_neg e), min_eq_right e, neg_neg]
  simpa only [flip] using (h.neg.max k.neg).neg

theorem AlmostEq.congr (h : AlmostEq g x y) (k : AlmostEq g z w) :
    AlmostEq g x z ↔ AlmostEq g y w :=
  ⟨fun e => h.symm.trans (e.trans k), fun e => h.trans (e.trans k.symm)⟩

theorem AlmostEq.congr_le (h : AlmostEq g x y) (k : AlmostEq g z w) :
    AlmostLE g x z ↔ AlmostLE g y w :=
  ⟨fun e => h.symm.le.trans (e.trans k.le), fun e => h.le.trans (e.trans k.symm.le)⟩

theorem AlmostLE.le_of_gap (h : AlmostLE g x y)
    (gap : AlmostEq g x y → x = y) : x ≤ y := by
  rcases le_total x y with e|e
  · exact e
  · exact (gap (h.antisymm (.of_le e))).le

theorem Grow.inv_bounded (h : Grow g 1 x) : Grow g x⁻¹ 1 := by
  have hx := h.nonzero one_ne_zero
  simpa [hx] using h.mul (Grow.refl x⁻¹)

end OAI.NumberTheory.RankCircuits.Growth
end

-- OAI.NumberTheory.RankCircuits.NSA.Residue
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter

open Growth

namespace Scale

def R (G : Scale) := ↥G.coefficient

variable {G : Scale}

instance : Field G.R := inferInstanceAs (Field ↥G.coefficient)
instance : LinearOrder G.R := inferInstanceAs (LinearOrder ↥G.coefficient)
instance : IsStrictOrderedRing G.R := inferInstanceAs (IsStrictOrderedRing ↥G.coefficient)
instance : Inhabited G.R := ⟨0⟩

def R.val (x : G.R) : (fixed Real) := Subtype.val x
instance : CoeHTCT G.R (fixed Real) := ⟨R.val⟩

theorem R.val_injective : Function.Injective (val : G.R → _) :=
  fun _ _ => Subtype.ext

theorem R.mod (x : G.R) : G.Mod x := mod_mem x.property

variable {x y : (fixed Real)}

open Classical in

def res (G : Scale) (x : (fixed Real)) : G.R :=
  if h : G.Mod x then ⟨_,(coefficient_surj h).choose_spec.1⟩ else 0

namespace R

@[simp] theorem val_zero :
    (0 : G.R).val = 0 := rfl
@[simp] theorem val_one :
    (1 : G.R).val = 1 := rfl
@[simp] theorem val_ofNat (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : G.R).val = ofNat(n) := rfl
@[simp] theorem val_natCast (n : ℕ) :
    (↑n : G.R).val = ↑n := rfl
@[simp] theorem val_intCast (n : ℤ) :
    (↑n : G.R).val = ↑n := rfl
@[simp] theorem val_ratCast (n : ℚ) :
    (↑n : G.R).val = ↑n := rfl
@[simp] theorem val_add (x y : G.R) :
    (x+y : G.R).val = x.val+y.val := rfl
@[simp] theorem val_mul (x y : G.R) :
    (x*y : G.R).val = x.val*y.val := rfl
@[simp] theorem val_sub (x y : G.R) :
    (x-y : G.R).val = x.val-y.val := rfl
@[simp] theorem val_div (x y : G.R) :
    (x/y : G.R).val = x.val/y.val := rfl
@[simp] theorem val_neg (x : G.R) :
    (-x : G.R).val = -x.val := rfl
@[simp] theorem val_inv (x : G.R) :
    (x⁻¹ : G.R).val = x.val⁻¹ := rfl
@[simp] theorem val_pow (x : G.R) (n : ℕ) :
    (x^n : G.R).val = x.val^n := rfl
@[simp] theorem val_zpow (x : G.R) (n : ℤ) :
    (x^n : G.R).val = x.val^n := rfl
@[simp] theorem val_max (x y : G.R) :
    (max x y : G.R).val = max x.val y.val := rfl
@[simp] theorem val_min (x y : G.R) :
    (min x y : G.R).val = min x.val y.val := rfl
@[simp] theorem val_abs (x : G.R) :
    (|x| : G.R).val = |x.val| := rfl

@[simp] theorem val_eq {x y : G.R} : x.val = y.val ↔ x = y :=
  val_injective.eq_iff
@[simp] theorem val_le {x y : G.R} : x.val ≤ y.val ↔ x ≤ y := .rfl
@[simp] theorem val_lt {x y : G.R} : x.val < y.val ↔ x < y := .rfl

theorem gap (x y : G.R) :
    x.val ≠ y.val → ¬ G.Tiny (x.val-y.val) :=
  fun h => nontiny_mem (x-y).property (sub_ne_zero.mpr h)

theorem eq_iff {x y : G.R} : x = y ↔ AlmostEq G.v x.val y.val := by
  constructor
  · rintro rfl
    exact AlmostEq.refl _
  · exact fun h => val_eq.mp (Classical.byContradiction fun e => gap x y e h)

theorem le_iff {x y : G.R} : x ≤ y ↔ AlmostLE G.v x.val y.val :=
  by
    rw [← val_le]
    change x.val ≤ y.val ↔ Growth.AlmostLE G.v x.val y.val
    exact ⟨Growth.AlmostLE.of_le, fun h => h.le_of_gap fun e =>
      (val_eq (x:=x) (y:=y)).mpr ((eq_iff (x:=x) (y:=y)).mpr e)⟩

theorem lt_iff {x y : G.R} : x < y ↔ ¬ AlmostLE G.v y.val x.val := by
  rw [← le_iff, not_le]

end R

theorem res_approx (hx : G.Mod x) : AlmostEq G.v x (G.res x).val := by
  have e : G.res x = (⟨_,(coefficient_surj hx).choose_spec.1⟩ : G.R) := dif_pos hx
  rw [e]
  exact (coefficient_surj hx).choose_spec.2

@[simp] theorem res_val (x : G.R) : G.res x = x :=
  R.eq_iff.mpr (res_approx x.mod).symm

def ofReal (G : Scale) (x : ℝ) : G.R := ⟨std x, G.std_mem x⟩
@[simp] theorem val_ofReal (x : ℝ) :
    (G.ofReal x).val = std x := rfl
@[simp] theorem res_std (x : ℝ) : G.res (std x) = G.ofReal x := res_val (G.ofReal x)

@[simp] theorem res_zero : G.res 0 = 0 := res_val (0 : G.R)
@[simp] theorem res_one : G.res 1 = 1 := res_val (1 : G.R)
@[simp] theorem res_natCast (n : ℕ) : G.res n = n := res_val (n : G.R)
@[simp] theorem res_intCast (n : ℤ) : G.res n = n := res_val (n : G.R)
@[simp] theorem res_ratCast (n : ℚ) : G.res n = n := res_val (n : G.R)
@[simp] theorem res_ofNat (n : ℕ) [n.AtLeastTwo] :
    G.res (ofNat(n)) = ofNat(n) := res_val (ofNat(n) : G.R)


theorem mod_inv_of_nontiny (h : ¬ G.Tiny x) : G.Mod x⁻¹ :=
  Grow.inv_bounded (Classical.byContradiction h)

theorem res_eq_iff (hx : G.Mod x) (hy : G.Mod y) :
    G.res x = G.res y ↔ AlmostEq G.v x y :=
  R.eq_iff.trans (AlmostEq.congr (res_approx hx) (res_approx hy)).symm

theorem res_le_iff (hx : G.Mod x) (hy : G.Mod y) :
    G.res x ≤ G.res y ↔ AlmostLE G.v x y :=
  R.le_iff.trans (AlmostEq.congr_le (res_approx hx) (res_approx hy)).symm

theorem res_eq {z : G.R} (h : AlmostEq G.v x z.val) : G.res x = z :=
  R.eq_iff.mpr (AlmostEq.trans (AlmostEq.symm (res_approx (AlmostEq.bounded h z.mod))) h)

theorem res_of_not_mod (h : ¬ G.Mod x) : G.res x = 0 := by
  unfold res
  exact dite_eq_right h

theorem res_neg (x : Hy ℝ) : G.res (-x) = -G.res x := by
  by_cases h : G.Mod x
  · exact res_eq (AlmostEq.neg (res_approx h))
  · have hn : ¬ G.Mod (-x) := fun hn => h (by simpa using hn.neg)
    rw [res_of_not_mod hn, res_of_not_mod h, neg_zero]

theorem res_add (hx : G.Mod x) (hy : G.Mod y) : G.res (x+y) = G.res x + G.res y :=
  res_eq (AlmostEq.add (res_approx hx) (res_approx hy))

theorem res_sub (hx : G.Mod x) (hy : G.Mod y) : G.res (x-y) = G.res x - G.res y :=
  res_eq (AlmostEq.sub (res_approx hx) (res_approx hy))

theorem res_max (hx : G.Mod x) (hy : G.Mod y) : G.res (max x y) = max (G.res x) (G.res y) :=
  res_eq (AlmostEq.max (res_approx hx) (res_approx hy))

theorem res_min (hx : G.Mod x) (hy : G.Mod y) : G.res (min x y) = min (G.res x) (G.res y) :=
  res_eq (AlmostEq.min (res_approx hx) (res_approx hy))

theorem res_abs (hx : G.Mod x) : G.res |x| = |G.res x| :=
  res_eq (AlmostEq.abs (res_approx hx))

theorem res_mul (hx : G.Mod x) (hy : G.Mod y) : G.res (x*y) = G.res x * G.res y :=
  res_eq (AlmostEq.mul (res_approx hx) (res_approx hy) hx hy)

theorem res_pow (hx : G.Mod x) (n : ℕ) : G.res (x^n) = G.res x ^ n :=
  res_eq (AlmostEq.pow (res_approx hx) hx n)

theorem res_inv (hx : G.Mod x) (h : ¬ G.Tiny x) : G.res x⁻¹ = (G.res x)⁻¹ := by
  have hn : x ≠ 0 := (not_not.mp (show ¬ ¬ Growth.Grow G.v 1 x from h)).nonzero one_ne_zero
  apply eq_inv_of_mul_eq_one_left
  rw [← res_mul (mod_inv_of_nontiny h) hx, inv_mul_cancel₀ hn, res_one]

theorem res_div (hx : G.Mod x) (hy : G.Mod y) (h : ¬ G.Tiny y) :
    G.res (x/y) = G.res x / G.res y := by
  rw [div_eq_mul_inv, div_eq_mul_inv, res_mul hx (mod_inv_of_nontiny h), res_inv hy h]

end Scale
end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.RankCircuits.NSA.ResidueLaw
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter

open Growth

namespace Scale

instance (G : Scale) : Law G.R (Space.witness (internalSpace Dyn.{0})) :=
  Law.present (fun x y => G.Mod x ∧ y = G.res x)

instance (G : Scale) : AllLegal G.R :=
  ⟨fun x => legal_present (legal_all x.val) ⟨x.mod,(res_val _).symm⟩⟩

variable {I : Obj} {G : Scale}

theorem legal_res_of_mod {f : I → (fixed Real)} (hf : Legal f) (hm : ∀ i, G.Mod (f i)) :
    Legal (fun i => G.res (f i)) :=
  legal_family_present _ _ _ hf fun i => ⟨hm i,rfl⟩

end Scale

variable {G : Scale}

theorem Legal.liftRes {I : Obj} [Testable I] {f : I → G.R} (hf : Legal f) :
    ∃ g : (Arr I (fixed Real)), (∀ i, G.Mod (g i)) ∧ f = fun i => G.res (g i) := by
  obtain ⟨g,hg,h⟩ := (legal_family_present_iff _ f).mp hf
  obtain ⟨g,rfl⟩ := hg.internal
  exact ⟨g,fun i => (h i).1,funext fun i => (h i).2⟩

theorem legal_of_approx {I : Obj} {f : I → G.R}
    (g : I → (fixed Real)) (hg : Legal g) (h : ∀ i, AlmostEq G.v (g i) (f i).val) :
    Legal f :=
  legal_family_present _ _ _ hg fun i =>
    ⟨AlmostEq.bounded (h i) (f i).mod, (Scale.res_eq (h i)).symm⟩

theorem Legal.approxRes {I : Obj} [Testable I] {f : I → G.R} (hf : Legal f) :
    ∃ g : (Arr I (fixed Real)), ∀ i, AlmostEq G.v (g i) (f i).val := by
  obtain ⟨g,h,rfl⟩ := hf.liftRes
  exact ⟨g,fun i => Scale.res_approx (h i)⟩

namespace Scale

theorem plot_iff {J : Probe} {x : J → G.R} :
    Plot x ↔ ∃ w : J → Hy ℝ, Plot w ∧ ∀ i, G.Mod (w i) ∧ x i = G.res (w i) :=
  plot_present (fun _ (a : Hy ℝ) (b : G.R) => G.Mod a ∧ b = G.res a) x

theorem legal_map₂ (g : ℝ → ℝ → ℝ) : Legal (Lift.map₂ g) :=
  legal_fun fun _ _ hx => plot_fun fun _ r _ hy => Lift.plot_map₂ g (hx.reindex r) hy

def res' (G : Scale) (x : (fixed Real)) (_h : G.Mod x) := G.res x

theorem legal_res' : Legal (res' G) :=
  legal_fun fun _ _ hx => plot_fun fun _ r h _ =>
    plot_iff.mpr ⟨_,hx.reindex r,fun i => ⟨h i,rfl⟩⟩

theorem legal_binary {f : G.R → G.R → G.R} (g : Hy ℝ → Hy ℝ → Hy ℝ) (lg : Legal g)
    (h : ∀ x y, G.Mod x → G.Mod y →
      G.Mod (g x y) ∧ G.res (g x y) = f (G.res x) (G.res y)) : Legal f := by
  apply legal_fun
  intro J x hx
  apply plot_fun
  intro K r y hy
  obtain ⟨a,ha,ea⟩ := plot_iff.mp (hx.reindex r)
  obtain ⟨b,hb,eb⟩ := plot_iff.mp hy
  refine plot_iff.mpr ⟨_,(lg.map ha).app hb, fun i => ?_⟩
  rw [(ea i).2, (eb i).2]
  exact (h _ _ (ea i).1 (eb i).1).imp id Eq.symm

theorem legal_add : Legal (fun x y : G.R => x+y) :=
  legal_binary (· + ·) (legal_map₂ (fun x y : ℝ => x+y))
    fun _ _ h k => ⟨h.add k, res_add h k⟩

theorem legal_sub : Legal (fun x y : G.R => x-y) :=
  legal_binary (· - ·) (legal_map₂ (fun x y : ℝ => x-y))
    fun _ _ h k => ⟨h.sub k, res_sub h k⟩

theorem legal_mul : Legal (fun x y : G.R => x*y) :=
  legal_binary (· * ·) (legal_map₂ (fun x y : ℝ => x*y))
    fun _ _ h k => ⟨h.mul k, res_mul h k⟩

theorem legal_max : Legal (fun x y : G.R => max x y) :=
  legal_binary max (legal_map₂ (fun x y : ℝ => max x y))
    fun _ _ h k => ⟨h.max k, res_max h k⟩

theorem legal_min : Legal (fun x y : G.R => min x y) :=
  legal_binary min (legal_map₂ (fun x y : ℝ => min x y))
    fun _ _ h k => ⟨h.min k, res_min h k⟩

theorem legal_neg : Legal (fun x : G.R => -x) := by
  simp_rw [← zero_sub]
  exact legal_sub.app (legal_auto _)

theorem legal_abs : Legal (fun x : G.R => |x|) :=
  legal_fun fun _ _ hx => (legal_max.map hx).app (legal_neg.map hx)

theorem legal_pow (n : ℕ) : Legal (fun x : G.R => x ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact legal_fun fun _ _ _ => (legal_auto _).plot
  | succ n ih =>
    simp only [pow_succ]
    exact legal_fun fun _ _ hx => (legal_mul.map (ih.map hx)).app hx

theorem legal_div_const (y : G.R) : Legal (fun x : G.R => x/y) := by
  simp_rw [div_eq_mul_inv]
  exact legal_fun fun _ _ hx => (legal_mul.map hx).app (legal_auto y⁻¹).plot

def invNZ (x : G.R) (_h : x ≠ 0) : G.R := x⁻¹

theorem legal_invNZ : Legal (invNZ (G:=G)) := by
  apply legal_fun
  intro J x hx
  apply plot_fun
  intro K r h _
  obtain ⟨a,ha,e⟩ := plot_iff.mp (hx.reindex r)
  refine plot_iff.mpr ⟨_,Lift.plot_map (fun t : ℝ => t⁻¹) ha, fun i => ?_⟩
  have hi : ¬ G.Tiny (a i) := by
    intro ht
    apply h i
    rw [(e i).2]
    apply res_eq
    change G.Tiny (a i - (0 : G.R).val)
    rwa [R.val_zero, sub_zero]
  change G.Mod (a i)⁻¹ ∧ (x (r i))⁻¹ = G.res (a i)⁻¹
  rw [(e i).2, res_inv (e i).1 hi]
  exact ⟨mod_inv_of_nontiny hi,rfl⟩

class Small (G : Scale) (I : Obj.{u}) : Prop where
  finite : HFinite I
  mod : G.Mod (hcard I)

theorem small_hFinite (G : Scale) (I : Obj.{u}) [G.Small I] : HFinite I :=
  Small.finite G

theorem small_mod (G : Scale) (I : Obj.{u}) [G.Small I] : G.Mod (hcard I) :=
  Small.mod


theorem testable_of_bound {I : Obj} [fin : HFinite I]
    (h : (hcard I : fixed Real) ≤ horizonH) : Testable I := by
  apply (testable_iff_card I).mpr
  apply Grow.trans _ (Grow.base_of_le (x := horizonH) le_rfl)
  exact Grow.of_abs_le (by rw [abs_of_nonneg (trop_hnatCast _),abs_of_pos horizon_inf.1]; exact h)

theorem Small.testable (G : Scale) (I : Obj) [G.Small I] : Testable I := by
  have : HFinite I := G.small_hFinite I
  apply testable_of_bound
  have b := Much.abs_lt (Grow.trans_much (G.small_mod I) G.below)
  rw [abs_of_nonneg (trop_hnatCast _),abs_of_pos horizon_inf.1] at b
  exact b.le

private theorem mod_sqrt {x : Hy ℝ} (hx : G.Mod x) : G.Mod (hsqrt x) := by
  have y := (trop_hsqrt x).1
  have z := (trop_hsqrt x).2
  have h : G.Mod (hsqrt x ^ 2) := z.symm ▸ hx.max G.mod_zero
  rcases le_total (hsqrt x) 1 with e|e
  · exact Grow.of_abs_le (by rw [abs_of_nonneg y,abs_one]; exact e)
  · exact Grow.trans (Grow.of_abs_le (by
      rw [abs_of_nonneg y,abs_of_nonneg (sq_nonneg _),pow_two]
      exact le_mul_of_one_le_right y e)) h

instance (priority := 6) (I : Obj) [(⊥ : Scale).Small I] : Testable I :=
  Small.testable ⊥ I

def R.sqrt (x : G.R) : G.R := G.res (hsqrt x.val)

theorem res_sqrt_props {x : (fixed Real)} (hx : G.Mod x) :
    0 ≤ G.res (hsqrt x) ∧ (G.res (hsqrt x))^2 = max (G.res x) 0 := by
  have h := mod_sqrt hx
  constructor
  · rw [← G.res_zero, res_le_iff G.mod_zero h]; exact AlmostLE.of_le (trop_hsqrt _).1
  · rw [← res_pow h, (trop_hsqrt _).2, res_max hx G.mod_zero, res_zero]

theorem R.sqrt_props (x : G.R) : 0 ≤ x.sqrt ∧ x.sqrt^2 = max x 0 := by
  simpa [sqrt] using res_sqrt_props x.mod

@[simp] theorem R.val_sqrt (x : G.R) :
    x.sqrt.val = hsqrt x.val := by
  have t : 0 ≤ x.sqrt.val := x.sqrt_props.1
  apply (sq_eq_sq₀ t (trop_hsqrt _).1).mp
  rw [(trop_hsqrt _).2, ← R.val_pow, x.sqrt_props.2]
  rfl

theorem res_sqrt {x : (fixed Real)} (hx : G.Mod x) :
    G.res (hsqrt x) = (G.res x).sqrt :=
  have h := res_sqrt_props hx
  have k := (G.res x).sqrt_props
  (sq_eq_sq₀ h.1 k.1).mp (h.2.trans k.2.symm)


theorem legal_sqrt : Legal (R.sqrt (G:=G)) := by
  apply legal_fun
  intro I x hx
  obtain ⟨a,ha,e⟩ := plot_iff.mp hx
  refine plot_iff.mpr ⟨fun i => hsqrt (a i), ?_,fun i => ?_⟩
  · exact Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun _ => ℝ) (fun ρ => Real.sqrt ρ.2)
      (Transfer.Prog.plot_push PUnit.{1} (fun _ => ℝ) (legal_auto Transfer.Prog.empty I) ha)
  · exact ⟨mod_sqrt (e i).1,by rw [(e i).2,res_sqrt (e i).1]⟩

end Scale
end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.RankCircuits.NSA.RTrop
section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter

open Growth Scale

namespace RTrop

variable {G : Scale}

theorem eq (x y : G.R) : (x = y) ↔ x.val = y.val := R.val_eq.symm
theorem le (x y : G.R) : (x ≤ y) ↔ x.val ≤ y.val := .rfl
theorem lt (x y : G.R) : (x < y) ↔ x.val < y.val := .rfl
theorem ge (x y : G.R) : (x ≥ y) ↔ y.val ≤ x.val := .rfl
theorem gt (x y : G.R) : (x > y) ↔ y.val < x.val := .rfl
theorem grow (g x y : G.R) :
    Grow g x y ↔ Grow g.val x.val y.val := .rfl

theorem val_nsmul (n : ℕ) (x : G.R) : (n • x).val = n • x.val := rfl

end RTrop

end OAI.NumberTheory.RankCircuits.NSA
end

-- OAI.NumberTheory.RankCircuits.HX.Obs
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA

open Growth

structure Obs (G : Scale) where
  q : Scale
  le : q ≤ G
  unit : G.R := 1
  pos : 0 < unit := by exact zero_lt_one

variable {G : Scale}

theorem Obs.q_mod (s : Obs G) : G.Mod s.q.v := s.le

instance : Top (Obs G) := ⟨{ q := G, le := le_rfl }⟩

@[simp] theorem Obs.top_q : (⊤ : Obs G).q = G := rfl
@[simp] theorem Obs.top_unit : (⊤ : Obs G).unit = 1 := rfl

def Obs.Vanish (s : Obs G) (x : G.R) :=
  Much s.q.v x.val s.unit.val

theorem Obs.vanish_iff (s : Obs G) (x : G.R) :
    s.Vanish x ↔ s.q.Tiny (x / s.unit).val := by
  have hu : s.unit.val ≠ 0 := ne_of_gt (show (0 : Hy ℝ) < s.unit.val from s.pos)
  change (¬ Grow s.q.v s.unit.val x.val) ↔ ¬ Grow s.q.v 1 (x.val / s.unit.val)
  apply not_congr
  constructor
  · intro h
    simpa only [mul_inv_cancel₀ hu,div_eq_mul_inv] using h.mul (Grow.refl s.unit.val⁻¹)
  intro h
  simpa only [one_mul,div_mul_cancel₀ _ hu] using h.mul (Grow.refl s.unit.val)

@[simp] theorem vanish_top {x : G.R} : (⊤ : Obs G).Vanish x ↔ x = 0 := by
  rw [Obs.vanish_iff, Obs.top_q, Obs.top_unit, div_one]
  constructor
  · intro h
    exact (Scale.R.val_eq (y:=(0 : G.R))).mp (Classical.byContradiction fun e => Scale.nontiny_mem x.property e h)
  · rintro rfl
    exact G.tiny_zero

theorem Obs.small (s : Obs G) (I : NSA.Obj) [s.q.Small I] : G.Small I :=
  ⟨s.q.small_hFinite I, (s.q.small_mod I).mono s.le⟩

end OAI.NumberTheory.RankCircuits.HX
end
end

-- OAI.NumberTheory.RankCircuits.HX.ObsOrder
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA

class ObsOrder (L : Type*) (G : outParam Scale) [LE L] where
  holds : Obs G → L → L → Prop
  holdsTop (u v) : holds ⊤ u v ↔ u ≤ v
  spec (s) {u v} : u ≤ v → holds s u v
  transitive (s) {u v w} : holds s u v → holds s v w → holds s u w

variable {L : Type*} {G : Scale} [PartialOrder L] [ObsOrder L G]
variable {s : Obs G} {u v w : L}

def LeAt (s : Obs G) (u v : L) : Prop := ObsOrder.holds s u v
def EqAt (s : Obs G) (u v : L) : Prop := LeAt s u v ∧ LeAt s v u

@[simp] theorem leAt_top : LeAt ⊤ u v ↔ u ≤ v := ObsOrder.holdsTop ..
@[simp] theorem eqAt_top : EqAt ⊤ u v ↔ u = v := by
  simp [EqAt, le_antisymm_iff]

theorem LeAt.of_le (h : u ≤ v) : LeAt s u v := ObsOrder.spec s h

@[simp] theorem LeAt.refl (u : L) : LeAt s u u := .of_le le_rfl

theorem LeAt.trans (h : LeAt s u v) (g : LeAt s v w) : LeAt s u w :=
  ObsOrder.transitive s h g

theorem LeAt.antisymm (h : LeAt s u v) (g : LeAt s v u) : EqAt s u v := ⟨h,g⟩

@[simp] theorem EqAt.refl (u : L) : EqAt s u u := ⟨.refl _,.refl _⟩

theorem EqAt.symm (h : EqAt s u v) : EqAt s v u := ⟨h.2,h.1⟩

theorem EqAt.trans (h : EqAt s u v) (g : EqAt s v w) : EqAt s u w :=
  ⟨h.1.trans g.1,g.2.trans h.2⟩

instance : Trans (LeAt s) (LeAt s) (LeAt (L := L) s) := ⟨LeAt.trans⟩
instance : Trans (EqAt s) (EqAt s) (EqAt (L := L) s) := ⟨EqAt.trans⟩

instance : Trans (LeAt s) (EqAt s) (LeAt (L := L) s) := ⟨fun h g => h.trans g.1⟩
instance : Trans (EqAt s) (LeAt s) (LeAt (L := L) s) := ⟨fun h g => h.1.trans g⟩
instance : Trans (LeAt s) (· ≤ ·) (LeAt (L := L) s) := ⟨fun h g => h.trans (.of_le g)⟩
instance : Trans (· ≤ ·) (LeAt s) (LeAt (L := L) s) := ⟨fun h g => (LeAt.of_le h).trans g⟩

end OAI.NumberTheory.RankCircuits.HX
end
end

-- OAI.NumberTheory.RankCircuits.NSA.Between
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter

namespace Scale
open Growth

private theorem dense_aux (G : Scale) (b : (fixed Real)) (hp : 0 < b)
    (h : Much G.v 1 b) (hb : Grow horizonH b 1) :
    ∃ H, G < H ∧ Much H.v 1 b := by
    have g : 1 < G.v := lt_of_lt_of_le one_lt_two G.two_le
    obtain ⟨t,ht⟩ := saturation
      (fun n t => 2 ≤ t ∧ G.v ^ n < t ∧ t ^ n < b)
      (by
        intro n
        apply legal_fun
        intro I v hv
        have a : Plot (fun i => 2 ≤ v i) :=
          legal_truth.map (Lift.plot_map₂ (fun x y : ℝ => x ≤ y) (legal_auto (2 : Hy ℝ) I) hv)
        have z : Plot (fun i => G.v ^ n < v i) :=
          legal_truth.map (Lift.plot_map₂ (fun x y : ℝ => x < y) (legal_auto (G.v ^ n) I) hv)
        have c : Plot (fun i => v i ^ n < b) :=
          legal_truth.map (Lift.plot_map₂ (fun x y : ℝ => x < y)
            (Lift.plot_map (fun x : ℝ => x ^ n) hv) (legal_auto b I))
        exact (legal_and.map a).app ((legal_and.map z).app c)) (by
        intro n
        refine ⟨G.v ^ (n+1),fun m hm => ⟨?_,pow_lt_pow_right₀ g (by omega),?_⟩⟩
        · exact G.two_le.trans (le_self_pow₀ g.le (by omega))
        · have z := ((show G.Mod G.v from Grow.base_of_le le_rfl).pow (n+1)).pow m
          have u := Much.abs_lt (Grow.trans_much z h)
          rw [abs_of_pos hp] at u
          exact lt_of_le_of_lt (le_abs_self _) u)
    have u : Much t 1 b := by
      have ht2 := (ht 0).1
      intro ⟨n,h⟩
      apply not_le_of_gt (ht n).2.2
      simpa [abs_of_pos (show 0 < b from hp), abs_of_pos (show 0 < t from lt_of_lt_of_le zero_lt_two ht2),
        max_eq_right ht2] using h

    have ht' : BelowHorizon t := fun e => u (hb.change e)
    refine ⟨of t ht', ?_, fun k => u (Grow.change k (v_of t ht').1)⟩
    · rw [← not_le, of_le, mod_iff]
      exact fun ⟨n,h⟩ => (not_lt_of_ge h) ((ht n).2.1.trans_le (le_abs_self _))

instance : DenselyOrdered Scale where
  dense G H h := by
    obtain ⟨K,lo,hi⟩ := dense_aux G H.v H.v_pos h (Grow.base_of_le (le_of_not_ge fun e => H.below (Grow.base_of_le e)))
    exact ⟨K,lo,hi⟩

instance : NoMaxOrder Scale where
  exists_gt G := by
    obtain ⟨K,lo,_⟩ := dense_aux G horizonH horizon_inf.1 G.below (Grow.base_of_le le_rfl)
    exact ⟨K,lo⟩

def mid (G H : Scale) : Scale := if h : G < H then (exists_between h).choose else G

theorem mid_gap {G H} (h : G < H) :
    (Much G.v 1 (mid G H).v) ∧ (Much (mid G H).v 1 H.v) := by
  unfold mid
  rw [dite_eq_left h]
  exact (exists_between h).choose_spec

end Scale

end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.RankCircuits.NSA.Opack
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v
open ShelfModel
variable {j : Stage}

def opack {A : Obj.{u}} {B : Obj.{v}} (f : A → B) : (Arr A B) := ipack f

theorem opack_apply {A : Obj} {B : Obj} [Testable A]
    {f : A → B} (h : Legal f) (a : A) : opack f a = f a :=
  ipack_apply h a

theorem plot_opack {I : Probe} {A : I → Obj} {B : I → Obj} [∀ i, Testable (A i)]
    {f : ∀ i, A i → B i} (hA : Plot A) (hB : Plot B) (hf : Plot f) :
    Plot (fun i => opack (f i)) := plot_ipack hA hB hf

private theorem ieval_rep {A : Obj.{u}} {B : Obj.{v}}
    {a : Sample → Type u} {b : Sample → Type v} {f : (Arr A B)} {g : ∀ i, a i → b i}
    {x : A} {y : ∀ i, a i} (ha : Rep j A a) (hb : Rep j B b)
    (hf : Rep j f g) (hx : Rep j x y) :
    Rep j (f x) (fun i => g i (y i)) := rep_ieval ha hb hf hx

private theorem opack_impl (A : Obj.{u}) (B : Obj.{v}) (f : A → B)
    (a : Sample → Type u) (b : Sample → Type v) (g : ∀ i, a i → b i)
    (ha : Rep j A a) (hb : Rep j B b)
    (hf : ∀ (x : A) (r : Reidx j) (y : ∀ i, a (r i)), Rep r.stage x y →
      Rep r.stage (f x) (fun i => g (r i) (y i))) :
    IsInternal f ∧ Rep j (opack f) g := by
  have h : Rep j ((Arr A B)) (fun i => a i → b i) := rep_arr ha hb
  obtain ⟨e, he⟩ := h.exists_represented g
  have eq : f = e := by
    funext x
    obtain ⟨r,y,hx⟩ := ha.exists_rep x
    exact (hf x r y hx).unique (ieval_rep (ha.reidx r) (hb.reidx r) (he.reidx r) hx)
  have eq' : opack f = e := arr_ext fun x =>
    (ipack_apply_of_internal ⟨_,eq⟩ _).trans (congrFun eq x)
  exact ⟨⟨_,eq⟩,eq'.symm ▸ he⟩

theorem opack_rep (A : Obj.{u}) (B : Obj.{v}) (f : A → B)
    (a : Sample → Type u) (b : Sample → Type v) (g : ∀ i, a i → b i)
    (ha : Rep j A a) (hb : Rep j B b)
    (hf : ∀ (x : A) (r : Reidx j) (y : ∀ i, a (r i)), Rep r.stage x y →
      Rep r.stage (f x) (fun i => g (r i) (y i))) :
    Rep j (opack f) g := (opack_impl A B f a b g ha hb hf).2

def opackOn {A : Obj.{u}} {B : Obj.{v}} (p : IPred A) (f : A → B) : (Arr A B) := by
  classical
  exact if IsInternal f then opack f
    else if h : ∃ g : (Arr A B), ∀ i ∈ p, g i = f i then h.choose
    else opack f

theorem opackOn_spec {A : Obj} {B : Obj} {p : IPred A} {f : A → B}
    (h : ∃ g : (Arr A B), ∀ i ∈ p, g i = f i) (i : A) (hi : i ∈ p) :
    opackOn p f i = f i := by
  unfold opackOn
  split
  · exact ipack_apply_of_internal ‹_› i
  exact h.choose_spec i hi

theorem opackOn_rep (A : Obj.{u}) (B : Obj.{v}) (f : A → B)
    (a : Sample → Type u) (b : Sample → Type v) (g : ∀ i, a i → b i)
    (ha : Rep j A a) (hb : Rep j B b)
    (hf : ∀ (x : A) (r : Reidx j) (y : ∀ i, a (r i)), Rep r.stage x y →
      Rep r.stage (f x) (fun i => g (r i) (y i)))
    (p : IPred A) : Rep j (opackOn p f) g := by
  obtain ⟨h,r⟩ := opack_impl A B f a b g ha hb hf
  rwa [opackOn,ite_eq_left h]

theorem opack_arr {A : Obj} {B : Obj} (f : (Arr A B)) :
    opack (fun i => f i) = f := arr_ext fun x => ipack_apply_of_internal (isInternal_arr f) x

end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.RankCircuits.NSA.Extrema
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter ShelfModel Transfer Transfer.Prog

open Growth

theorem Scale.exists_tiny (G : Scale) : ∃ ε, 0 < ε ∧ G.Tiny ε := by
  let v := G.v
  have p : 1 < v := lt_of_lt_of_le (by norm_num) G.two_le
  refine ⟨(v ^ (idx+1))⁻¹, ?_, tiny_iff.mpr fun n => ?_⟩

  · obtain ⟨j,a,b,hv,hi⟩ := pair_rep_hy v idx
    apply (plt (pz j) (pii (ppow hv (pa hi (po j))))).mpr
    filter_upwards [(plt (po j) hv).mp p] with i e
    exact inv_pos.mpr (pow_pos (zero_lt_one.trans e) _)
  · obtain ⟨j,a,b,hv,hi⟩ := pair_rep_hy v idx
    have u := pii (ppow hv (pa hi (po j)))
    apply (plt (pmax u (pn u)) (pii (pnp n hv))).mpr
    filter_upwards [(plt (po j) hv).mp p, (ple (rep_std j n) hi).mp (idx_large n)] with i e h
    have w := zero_lt_one.trans e
    change |(a i ^ (b i + 1))⁻¹| < (a i ^ n)⁻¹
    rw [abs_of_pos (by positivity)]
    exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr (pow_lt_pow_right₀ e (by omega))

variable {I : Obj.{u}}

private theorem max_real {α : Type u} [e : Nonempty α] (f : α → ℝ)
    {ε : ℝ} (p : 0 < ε) (hb : ∃ b, ∀ x, f x ≤ b) :
    ∃ y, ∀ x, f x ≤ f y + ε := by
  have h : BddAbove (Set.range f) := by
    obtain ⟨b,h⟩ := hb
    exact ⟨b,by rintro _ ⟨x,rfl⟩; exact h _⟩
  obtain ⟨_,⟨y,rfl⟩,hy⟩ := exists_lt_of_lt_csSup (Set.range_nonempty f) (sub_lt_self _ p)
  exact ⟨y,fun x => (le_csSup h ⟨x,rfl⟩).trans (sub_lt_iff_lt_add.mp hy).le⟩

theorem nearMax_exists [e : Nonempty I] (f : (Arr I (fixed Real))) {ε : (fixed Real)} (p : 0 < ε)
    (hb : ∃ b, ∀ x, f x ≤ b) :
    ∃ y, ∀ x, f x ≤ f y + ε := by

  obtain ⟨b,hb⟩ := hb
  obtain ⟨j,a,d,ha,hd⟩ := pair_rep_hy I ε
  obtain ⟨r,B,hB⟩ := (rep_std j ℝ).exists_rep b
  obtain ⟨s,F,hF⟩ := (rep_arr (ha.reidx r) (rep_std r.stage ℝ)).exists_rep f
  have hi := (ha.reidx r).reidx s
  have he := (hd.reidx r).reidx s
  have h₁ := (tr_all I _ (fun x => f x ≤ b) (fun k x => F k x ≤ B (s k)) hi
    (fun x t y hy => ple (rep_ieval (hi.reidx t) (rep_std t.stage ℝ) (hF.reidx t) hy)
      ((hB.reidx s).reidx t))).mp hb
  apply (tr_ex I _ (fun y => ∀ x, f x ≤ f y + ε)
    (fun k y => ∀ x, F k x ≤ F k y + d (r (s k))) hi ?_).mpr
  · filter_upwards [h₁,(tr_nonempty _ _ hi).mp e,(plt (pz s.stage) he).mp p] with k hk ne hp
    exact max_real (F k) hp ⟨_,hk⟩
  · intro y t Y hY
    have H := hi.reidx t
    have U := hF.reidx t
    have w := pa (rep_ieval H (rep_std t.stage ℝ) U hY) (he.reidx t)
    apply tr_all _ _ _ _ H
    intro x q X hX
    exact ple (rep_ieval (H.reidx q) (rep_std q.stage ℝ) (U.reidx q) hX) (w.reidx q)

variable {G : Scale}

theorem mod_bdd {f : I → fixed Real} (h : ∀ x, G.Mod (f x)) :
    ∃ b, ∀ x, f x ≤ b := by
  obtain ⟨ε,p,t⟩ := G.exists_tiny
  refine ⟨ε⁻¹, fun x => ?_⟩
  have u := Much.abs_lt (t.mul_mod (h x))
  rw [abs_one,abs_mul,abs_of_pos p] at u
  rw [← one_div,le_div_iff₀' p]
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) p.le).trans u.le

theorem Legal.exists_mod_bound {f : I → (fixed Real)} (hf : Legal f)
    (h : ∀ x, G.Mod (f x)) :
    ∃ b, G.Mod b ∧ 0 ≤ b ∧ ∀ x, |f x| ≤ b := by
  have p : 1 ≤ G.v := one_le_two.trans G.two_le
  suffices t : ∃ n : ℕ, ∀ x, |f x| ≤ G.v ^ n by
    obtain ⟨n,k⟩ := t
    exact ⟨_,(show G.Mod G.v from Grow.base_of_le le_rfl).pow n,pow_nonneg (zero_le_one.trans p) _,k⟩
  by_contra! ht
  obtain ⟨x,k⟩ := saturation (fun n x => G.v ^ n < |f x|) (by
    intro n
    exact legal_fun fun J _ hx => legal_truth.map
      (Lift.plot_map₂ (fun x y : ℝ => x < y) (legal_auto (G.v ^ n) J) (legal_abs.map (hf.map hx))))
    (fun n => by obtain ⟨x,e⟩ := ht n; exact ⟨x,fun _ l => lt_of_le_of_lt (pow_le_pow_right₀ p l) e⟩)
  obtain ⟨n,e⟩ := Scale.mod_iff.mp (h x)
  exact (k n).not_ge e

set_option maxHeartbeats 1600000 in
theorem Legal.exists_tiny_bound [Testable I] {f : I → (fixed Real)} (hf : Legal f)
    (h : ∀ x, G.Tiny (f x)) :
    ∃ b, G.Tiny b ∧ 0 < b ∧ ∀ x, |f x| ≤ b := by
  obtain ⟨ε,p,t⟩ := G.exists_tiny
  by_cases e : Nonempty I
  · let g := ipack fun x => |f x|
    have eg (x) : g x = |f x| := ipack_apply (f := fun k => |f k|) (legal_fun fun _ _ hx => (legal_abs (α:=ℝ)).map (hf.map hx)) x
    have m x : G.Tiny (g x) := eg x ▸ (h x).abs
    obtain ⟨y,hy⟩ := nearMax_exists g p (mod_bdd (fun x => (m x).mod))
    refine ⟨g y + ε, (m y).add t, by rw [eg]; positivity, fun x => ?_⟩
    rw [← eg]; exact hy _
  · exact ⟨ε,t,p,fun x => (e ⟨x⟩).elim⟩

theorem Scale.res_near {x y ε : Hy ℝ} (hx : G.Mod x) (hy : G.Mod y)
    (hε : G.Tiny ε) (h : x ≤ y + ε) : G.res x ≤ G.res y := by
  apply (Scale.res_le_iff hx hy).mpr
  apply (AlmostLE.of_le h).trans
  apply AlmostEq.le
  unfold AlmostEq
  rw [add_sub_cancel_left]
  exact hε

theorem Legal.exists_max [Testable I] [Nonempty I] {f : I → G.R} (hf : Legal f) :
    ∃ y, ∀ x, f x ≤ f y := by
  obtain ⟨f,h,rfl⟩ := hf.liftRes
  obtain ⟨ε,p,t⟩ := G.exists_tiny
  obtain ⟨y,hy⟩ := nearMax_exists f p (mod_bdd h)
  exact ⟨y,fun x => Scale.res_near (h x) (h y) t (hy x)⟩

theorem Legal.exists_min [Testable I] [Nonempty I] {f : I → G.R} (hf : Legal f) :
    ∃ y, ∀ x, f y ≤ f x := by
  simpa using Legal.exists_max (f:=fun x => -f x) (legal_fun fun _ _ hx => Scale.legal_neg.map (hf.map hx))

variable {J : I → Obj.{v}} {f : ∀ i, J i → G.R}


def curryISigma {I : Obj.{u}} {B : Arr I (fixed (Type v))} {C : Obj.{w}} (g : Arr (ISigma B) C) (k : I) : Arr (B k) C :=
  Prog.read ((ρ : ((ρ : ((_ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v))) × (Type w))) × (Sigma ρ.1.2 → ρ.2))) × (ρ.1.1.1.2)) (fun ρ => ρ.1.1.1.2 ρ.2 → ρ.1.1.2) (fun ρ => fun y => ρ.1.2 ⟨ρ.2,y⟩) (push _ _ I (push _ _ (Arr (ISigma B) C) (push _ _ (fixed (Type w)) (push _ _ (Arr I (fixed (Type v))) (push _ _ (fixed (Type u)) empty I) B) C) g) k) (Arr (B k) C) (by
    obtain ⟨j, aI, hI⟩ := exists_rep_hy I
    obtain ⟨r1, aA, hA⟩ := (rep_arr hI (rep_std j (Type v))).exists_rep B
    obtain ⟨r2, aC, hC⟩ := (rep_std r1.stage (Type w)).exists_rep C
    obtain ⟨r3, ag, hg⟩ := (rep_arr (rep_sigma ((hI.reidx r1).reidx r2) (hA.reidx r2)) hC).exists_rep g
    obtain ⟨r4, ak, hk⟩ := ((((hI.reidx r1).reidx r2).reidx r3)).exists_rep k
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r4.stage)) ((((hI.reidx r1).reidx r2).reidx r3).reidx r4)) (((hA.reidx r2).reidx r3).reidx r4)) ((hC.reidx r3).reidx r4)) (hg.reidx r4)) hk) (rep_arr (rep_ieval ((((hI.reidx r1).reidx r2).reidx r3).reidx r4) (rep_std r4.stage (Type v)) (((hA.reidx r2).reidx r3).reidx r4) hk) ((hC.reidx r3).reidx r4)))

set_option maxHeartbeats 1500000 in
theorem rep_curry {j : Stage}
    {I : Obj.{u}} {aI : (i : Sample) → Type u} (hI : Rep j I aI)
    {B : Arr I (fixed (Type v))} {aA : (i : Sample) → (aI i) → Type v} (hA : Rep j B aA)
    {C : Obj.{w}} {aC : (i : Sample) → Type w} (hC : Rep j C aC)
    {g : Arr (ISigma B) C} {ag : (i : Sample) → Sigma (aA i) → (aC i)} (hg : Rep j g ag)
    {k : I} {ak : (i : Sample) → (aI i)} (hk : Rep j k ak) :
    Rep j (curryISigma g k) (fun i => fun y => (ag i) ⟨(ak i),y⟩) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hI) hA) hC) hg) hk)

set_option maxHeartbeats 1500000 in
theorem legal_curry {B : Arr I (fixed (Type v))} {C : Obj.{w}} (g : Arr (ISigma B) C) :
    Legal (curryISigma g) :=
  legal_fun fun W k hk => plot_read ((ρ : ((ρ : ((_ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v))) × (Type w))) × (Sigma ρ.1.2 → ρ.2))) × (ρ.1.1.1.2)) (fun ρ => ρ.1.1.1.2 ρ.2 → ρ.1.1.2) (fun ρ => fun y => ρ.1.2 ⟨ρ.2,y⟩) (plot_push ((ρ : ((_ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v))) × (Type w))) × (Sigma ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.1.2) (plot_push ((_ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v))) × (Type w)) (fun ρ => Sigma ρ.1.2 → ρ.2) (plot_push ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v)) (fun ρ => Type w) (plot_push ((_ : PUnit.{1}) × (Type u)) (fun ρ => ρ.2 → Type v) (plot_push PUnit.{1} (fun ρ => Type u) (legal_auto empty W) (legal_auto I W)) (legal_auto B W)) (legal_auto C W)) (legal_auto g W)) hk)

theorem eval_curry {B : Arr I (fixed (Type v))} {C : Obj.{w}} (g : Arr (ISigma B) C)
    (k : I) (y : B k) : curryISigma g k y = g (ISigma.mk k y) := by
  obtain ⟨j, aI, hI⟩ := exists_rep_hy I
  obtain ⟨r1, aA, hA⟩ := (rep_arr hI (rep_std j (Type v))).exists_rep B
  obtain ⟨r2, aC, hC⟩ := (rep_std r1.stage (Type w)).exists_rep C
  obtain ⟨r3, ag, hg⟩ := (rep_arr (rep_sigma ((hI.reidx r1).reidx r2) (hA.reidx r2)) hC).exists_rep g
  obtain ⟨r4, ak, hk⟩ := ((((hI.reidx r1).reidx r2).reidx r3)).exists_rep k
  have ha := ((((hI.reidx r1).reidx r2).reidx r3).reidx r4)
  have hb := (((hA.reidx r2).reidx r3).reidx r4)
  have hc := ((hC.reidx r3).reidx r4)
  have hu := hk
  have hf := (hg.reidx r4)
  have he := rep_curry ha hb hc hf hu
  obtain ⟨r,Y,hy⟩ := (rep_ieval ha (rep_std r4.stage (Type v)) hb hu).exists_rep y
  have ix := ha.reidx r
  have ax := hb.reidx r
  have cx := hc.reidx r
  have kx := hu.reidx r
  exact ((rep_ieval (rep_ieval ix (rep_std r.stage (Type v)) ax kx) cx (he.reidx r) hy).eq_iff
    (rep_ieval (rep_sigma ix ax) cx (hf.reidx r) (rep_smk ix ax kx hy))).mpr (Eventually.of_forall fun _ => rfl)

variable [Testable I] [∀ i, Testable (J i)]

theorem Legal.approxRes2 (hf : Legal f) (hJ : Legal J) :
    ∃ g : ∀ i, Arr (J i) (fixed Real), Legal g ∧ ∀ i j, AlmostEq G.v (g i j) (f i j).val := by
  obtain ⟨J,rfl⟩ := hJ.internal
  have l : Legal (fun p : ISigma J => f (ISigma.fst p) (ISigma.snd p)) := by
    apply legal_fun
    intro W p hp
    have h := plot_push ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) (fun ρ => Sigma ρ.2)
      (legal_auto (push ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 → Type v) (Arr I (fixed (Type v)))
        (push PUnit.{1} (fun _ => Type u) (fixed (Type u)) empty I) J) W) hp
    exact (hf.map (plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × Sigma ρ.2)
      (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) h)).app
      (plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × Sigma ρ.2)
        (fun ρ => ρ.1.2 ρ.2.1) (fun ρ => ρ.2.2) h)
  obtain ⟨g,hg⟩ := l.approxRes
  refine ⟨curryISigma g, legal_curry g, fun i j => ?_⟩
  rw [eval_curry]
  simpa only [ISigma.apply_mk] using hg (ISigma.mk i j)

theorem Legal.liftRes2 (hf : Legal f) (hJ : Legal J) :
    ∃ g : ∀ i, Arr (J i) (fixed Real), Legal g ∧ (∀ i j, G.Mod (g i j)) ∧
      f = fun i j => G.res (g i j) := by
  obtain ⟨g,lg,h⟩ := hf.approxRes2 hJ
  exact ⟨g,lg,fun i j => AlmostEq.bounded (h i j) (f i j).mod,
    funext fun i => funext fun j => (Scale.res_eq (h i j)).symm⟩


theorem tr_near {j : Stage} {K : Obj.{v}} {a : Sample → Type v} (hK : Rep j K a)
    {g : Arr K (fixed ℝ)} {u : ∀ i, a i → ℝ} (hg : Rep j g u)
    {e : Hy ℝ} {b : Sample → ℝ} (he : Rep j e b) :
    Tr j (∃ y, ∀ x, g x ≤ g y + e) (fun i => ∃ y, ∀ x, u i x ≤ u i y + b i) := by
  apply tr_ex _ _ _ _ hK
  intro y s Y hy
  have hv := pa (rep_ieval (hK.reidx s) (rep_std s.stage ℝ) (hg.reidx s) hy) (he.reidx s)
  apply tr_all _ _ _ _ (hK.reidx s)
  intro x t X hx
  exact ple (rep_ieval ((hK.reidx s).reidx t) (rep_std t.stage ℝ) ((hg.reidx s).reidx t) hx) (hv.reidx t)


def pickNear {K : Obj.{v}} (g : Arr K (fixed ℝ)) (e : Hy ℝ) (h : ∃ y, ∀ x, g x ≤ g y + e) : K :=
  Prog.read { ρ : ((_ : ((ρ : ((_ : PUnit.{1}) × (Type v))) × (ρ.2 → ℝ))) × (ℝ)) // ∃ y, ∀ x, ρ.1.2 x ≤ ρ.1.2 y + ρ.2 } (fun ρ => ρ.1.1.1.2) (fun ρ => ρ.2.choose) (assumeProof ((_ : ((ρ : ((_ : PUnit.{1}) × (Type v))) × (ρ.2 → ℝ))) × (ℝ)) (fun ρ => ∃ y, ∀ x, ρ.1.2 x ≤ ρ.1.2 y + ρ.2) (∃ y, ∀ x, g x ≤ g y + e) (push _ _ (fixed ℝ) (push _ _ (Arr K (fixed ℝ)) (push _ _ (fixed (Type v)) empty K) g) e) h) K (by
    obtain ⟨j, aK, hK⟩ := exists_rep_hy K
    obtain ⟨r1, ag, hg⟩ := (rep_arr hK (rep_std j ℝ)).exists_rep g
    obtain ⟨r2, ae, he⟩ := (rep_std r1.stage ℝ).exists_rep e
    obtain ⟨r3, _, ah⟩ := reindex_of_eventually ((tr_near ((hK.reidx r1).reidx r2) (hg.reidx r2) he).mp h)
    exact fits _ _ _ _ _ _ (models_assumeProof ((_ : ((ρ : ((_ : PUnit.{1}) × (Type v))) × (ρ.2 → ℝ))) × (ℝ)) (fun ρ => ∃ y, ∀ x, ρ.1.2 x ≤ ρ.1.2 y + ρ.2) (∃ y, ∀ x, g x ≤ g y + e) _ h _ ah (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r3.stage)) (((hK.reidx r1).reidx r2).reidx r3)) ((hg.reidx r2).reidx r3)) (he.reidx r3))) (((hK.reidx r1).reidx r2).reidx r3))

set_option maxHeartbeats 1500000 in
theorem rep_pick {j : Stage}
    {K : Obj.{v}} {aK : (i : Sample) → Type v} (hK : Rep j K aK)
    {g : Arr K (fixed ℝ)} {ag : (i : Sample) → (aK i) → ℝ} (hg : Rep j g ag)
    {e : Hy ℝ} {ae : (i : Sample) → ℝ} (he : Rep j e ae)
    (h : ∃ y, ∀ x, g x ≤ g y + e) (ah : ∀ i, ∃ y, ∀ x, (ag i) x ≤ (ag i) y + (ae i)) :
    Rep j (pickNear g e h) (fun i => (ah i).choose) :=
  rep_read _ _ _ _ _ _ _ (models_assumeProof ((_ : ((ρ : ((_ : PUnit.{1}) × (Type v))) × (ρ.2 → ℝ))) × (ℝ)) (fun ρ => ∃ y, ∀ x, ρ.1.2 x ≤ ρ.1.2 y + ρ.2) (∃ y, ∀ x, g x ≤ g y + e) _ h _ ah (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hK) hg) he))

theorem pickNear_spec {K : Obj.{v}} (g : Arr K (fixed ℝ)) (e : Hy ℝ)
    (h : ∃ y, ∀ x, g x ≤ g y + e) (x : K) : g x ≤ g (pickNear g e h) + e := by
  obtain ⟨j, aK, hK⟩ := exists_rep_hy K
  obtain ⟨r1, ag, hg⟩ := (rep_arr hK (rep_std j ℝ)).exists_rep g
  obtain ⟨r2, ae, he⟩ := (rep_std r1.stage ℝ).exists_rep e
  obtain ⟨r3, _, ah⟩ := reindex_of_eventually ((tr_near ((hK.reidx r1).reidx r2) (hg.reidx r2) he).mp h)
  have ht := rep_pick (((hK.reidx r1).reidx r2).reidx r3) ((hg.reidx r2).reidx r3) (he.reidx r3) h ah
  have hk := (((hK.reidx r1).reidx r2).reidx r3)
  have hu := ((hg.reidx r2).reidx r3)
  have m := pa (rep_ieval hk (rep_std r3.stage ℝ) hu ht) (he.reidx r3)
  obtain ⟨s,X,hx⟩ := hk.exists_rep x
  exact (ple (rep_ieval (hk.reidx s) (rep_std s.stage ℝ) (hu.reidx s) hx) (m.reidx s)).mpr
    (Eventually.of_forall fun i => (ah (s i)).choose_spec (X i))

theorem Legal.choose_max [∀ i, Nonempty (J i)] (hf : Legal f) (hJ : Legal J) :
    ∃ y : ∀ i, J i, Legal y ∧ ∀ i x, f i x ≤ f i (y i) := by
  obtain ⟨g,lg,h,rfl⟩ := hf.liftRes2 hJ
  obtain ⟨ε,p,t⟩ := G.exists_tiny
  have e i := nearMax_exists (g i) p (mod_bdd (h i))
  let y i := pickNear (g i) ε (e i)
  refine ⟨y,?_, fun i x => Scale.res_near (h i x) (h i (y i)) t (pickNear_spec ..)⟩
  apply legal_fun
  intro W k hk
  exact plot_read { ρ : ((_ : ((ρ : ((_ : PUnit.{1}) × (Type v))) × (ρ.2 → ℝ))) × (ℝ)) // ∃ y, ∀ x, ρ.1.2 x ≤ ρ.1.2 y + ρ.2 } (fun ρ => ρ.1.1.1.2) (fun ρ => ρ.2.choose) (plot_assumeProof ((_ : ((ρ : ((_ : PUnit.{1}) × (Type v))) × (ρ.2 → ℝ))) × (ℝ)) (fun ρ => ∃ y, ∀ x, ρ.1.2 x ≤ ρ.1.2 y + ρ.2) (plot_push ((ρ : ((_ : PUnit.{1}) × (Type v))) × (ρ.2 → ℝ)) (fun ρ => ℝ) (plot_push ((_ : PUnit.{1}) × (Type v)) (fun ρ => ρ.2 → ℝ) (plot_push PUnit.{1} (fun ρ => Type v) (legal_auto empty W) (hJ.map hk)) (lg.map hk)) (legal_auto ε W)))

theorem Legal.choose_min [∀ i, Nonempty (J i)] (hf : Legal f) (hJ : Legal J) :
    ∃ y : ∀ i, J i, Legal y ∧ ∀ i x, f i (y i) ≤ f i x := by
  simpa using Legal.choose_max (f:=fun i j => -f i j)
    (legal_fun fun _ _ hi => plot_fun fun _ r _ hj =>
      Scale.legal_neg.map ((hf.map (hi.reindex r)).app hj)) hJ

end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.RankCircuits.NSA.FMeasure
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter

open Classical

structure FMeasure (I : Type u) where
  eval : (I → ℝ) → ℝ
  eval_add (f g) : eval (fun i => f i + g i) = eval f + eval g
  eval_mul (a : ℝ) (f) : eval (fun i => a * f i) = a * eval f
  mono {f g} : (∀ i, f i ≤ g i) → eval f ≤ eval g
  finite_support : ∃ s : Finset I, ∀ f g, (∀ i ∈ s, f i = g i) → eval f = eval g

variable {I : Type u} {J : Type v}

namespace FMeasure

section

variable (μ : FMeasure I)

def mass := μ.eval (fun _ => 1)

@[simp] theorem eval_one : μ.eval (fun _ => 1) = μ.mass := rfl

theorem eval_const (c : ℝ) : μ.eval (fun _ => c) = μ.mass * c := by
  rw [mul_comm]
  simpa using μ.eval_mul c (fun _ => 1)

@[simp] theorem eval_zero : μ.eval (fun _ => 0) = 0 := by rw [eval_const, mul_zero]

theorem nonneg {f} (hf : ∀ i, 0 ≤ f i) : 0 ≤ μ.eval f :=
  μ.eval_zero ▸ μ.mono (f:=fun _ => 0) hf

theorem mass_nonneg : 0 ≤ μ.mass := μ.nonneg (fun _ => zero_le_one)

theorem eval_neg (f) : μ.eval (fun i => -f i) = -μ.eval f := by
  simpa using μ.eval_mul (-1) f

theorem eval_sub (f g) : μ.eval (fun i => f i - g i) = μ.eval f - μ.eval g := by
  simp only [sub_eq_add_neg, eval_add, eval_neg]

theorem eval_sum (s : Finset J) (f : I → J → ℝ) :
    μ.eval (fun i => ∑ j ∈ s, f i j) = ∑ j ∈ s, μ.eval (fun i => f i j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s na ih => simp [na, eval_add, ih]

def weight (i : I) := μ.eval fun x => if i = x then 1 else 0

theorem weight_nonneg (i : I) : 0 ≤ μ.weight i :=
  μ.nonneg (fun _ => by split; exact zero_le_one; exact le_rfl)

def supp : Finset I := μ.finite_support.choose.filter (fun i => μ.weight i ≠ 0)

theorem mem_supp_iff {i} : i ∈ μ.supp ↔ μ.weight i ≠ 0 := by
  rw [supp, Finset.mem_filter, and_iff_right_iff_imp]
  contrapose!
  intro h
  rw [weight, μ.finite_support.choose_spec _ (fun _ => 0), eval_zero]
  intro j hj
  exact ite_eq_right (fun e : i = j => h (e ▸ hj))

theorem mem_supp_iff_pos {i} : i ∈ μ.supp ↔ 0 < μ.weight i := by
  rw [mem_supp_iff, (μ.weight_nonneg i).lt_iff_ne, ne_comm]

theorem spike (i : I) (c : ℝ) :
    μ.eval (fun x => if i = x then c else 0) = μ.weight i * c := by
  rw [mul_comm, weight, ← eval_mul]
  simp [mul_ite]

theorem eval_eq (f) : μ.eval f = ∑ i ∈ μ.supp, μ.weight i * f i := by
  let s := μ.finite_support.choose
  suffices μ.eval f = ∑ i ∈ s, μ.weight i * f i by
    rw [this, supp, Finset.sum_filter]
    exact Finset.sum_congr rfl (fun i _ => by split <;> simp_all only [not_not, zero_mul])
  simp_rw [← μ.spike]
  rw [← μ.eval_sum s (fun x i => if i = x then f i else 0)]
  refine μ.finite_support.choose_spec _ _ ?_
  intro x hx
  simp [s, hx]

theorem eval_eq_of_subset {s : Finset I} (hs : μ.supp ⊆ s) (f) :
    μ.eval f = ∑ i ∈ s, μ.weight i * f i := by
  rw [eval_eq]
  exact Finset.sum_subset hs fun i _ hi => by
    rw [mem_supp_iff, not_not] at hi; rw [hi,zero_mul]

theorem mono_on {f g} (h : ∀ i ∈ μ.supp, f i ≤ g i) : μ.eval f ≤ μ.eval g := by
  rw [eval_eq, eval_eq]
  exact Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (h i hi) (μ.weight_nonneg i))

theorem mono_on_strict {f g} (h : ∀ i ∈ μ.supp, f i ≤ g i)
    (s : ∃ i ∈ μ.supp, f i < g i) : μ.eval f < μ.eval g := by
  rw [eval_eq, eval_eq]
  obtain ⟨j,hj,v⟩ := s
  exact Finset.sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left (h i hi) (μ.weight_nonneg i))
    ⟨j,hj,mul_lt_mul_of_pos_left v (μ.mem_supp_iff_pos.mp hj)⟩

theorem congr {f g} (h : ∀ i ∈ μ.supp, f i = g i) : μ.eval f = μ.eval g :=
  (μ.mono_on fun i hi => (h i hi).le).antisymm (μ.mono_on fun i hi => (h i hi).ge)

theorem supp_nonempty_iff : μ.supp.Nonempty ↔ 0 < μ.mass := by
  constructor
  · rintro ⟨i,hi⟩
    rw [← μ.eval_zero, ← μ.eval_one]
    exact μ.mono_on_strict (fun _ _ => zero_le_one) ⟨i,hi,zero_lt_one⟩
  · intro h
    contrapose! h
    rw [mass, eval_eq, h]
    simp

theorem eval_comm (ν : FMeasure J) (f : I → J → ℝ) :
    μ.eval (fun i => ν.eval (f i)) = ν.eval (fun j => μ.eval (fun i => f i j)) := by
  simp_rw [μ.eval_eq, ν.eval_sum, ν.eval_mul]

theorem cs (f g : I → ℝ) :
    μ.eval (fun i => f i * g i) ^ 2 ≤
      μ.eval (fun i => f i ^ 2) * μ.eval (fun i => g i ^ 2) := by
  simp_rw [eval_eq]
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun i _ => mul_nonneg (μ.weight_nonneg i) (sq_nonneg _))
    (fun i _ => mul_nonneg (μ.weight_nonneg i) (sq_nonneg _))
    (fun i _ => le_of_eq (by ring))

end

theorem ext {μ ν : FMeasure I} (h : μ.eval = ν.eval) : μ = ν := by
  cases μ
  cases ν
  congr

theorem eq_of_weight {μ ν : FMeasure I} (h : ∀ i, μ.weight i = ν.weight i) : μ = ν := by
  have e : μ.supp = ν.supp := Finset.ext fun i => by simp only [mem_supp_iff, h]
  apply FMeasure.ext
  funext f
  rw [eval_eq, eval_eq, e]
  simp_rw [h]

def count (s : Finset I) : FMeasure I where
  eval f := ∑ i ∈ s, f i
  eval_add _ _ := Finset.sum_add_distrib
  eval_mul _ _ := (Finset.mul_sum ..).symm
  mono h := Finset.sum_le_sum (fun i _ => h i)
  finite_support := ⟨s,fun _ _ => Finset.sum_congr rfl⟩

@[simp] theorem eval_count (s : Finset I) (f) :
    (count s).eval f = ∑ i ∈ s, f i := rfl

@[simp] theorem mass_count (s : Finset I) : (count s).mass = s.card := by simp [mass]

theorem weight_count (s : Finset I) (i : I) :
    (count s).weight i = if i ∈ s then 1 else 0 := by simp [weight]

@[simp] theorem supp_count (s : Finset I) : (count s).supp = s := by
  ext; simp [mem_supp_iff, weight_count]

def dirac (i : I) : FMeasure I where
  eval f := f i
  eval_add _ _ := rfl
  eval_mul _ _ := rfl
  mono h := h i
  finite_support := ⟨{i},fun _ _ h => h i (by simp)⟩

@[simp] theorem eval_dirac (i : I) (f) : (dirac i).eval f = f i := rfl
@[simp] theorem mass_dirac (i : I) : (dirac i).mass = 1 := rfl

def bind (μ : FMeasure I) (ν : I → FMeasure J) : FMeasure J where
  eval f := μ.eval (fun i => (ν i).eval f)
  eval_add _ _ := by simp only [eval_add]
  eval_mul _ _ := by simp only [eval_mul]
  mono h := μ.mono fun i => (ν i).mono h
  finite_support :=
    ⟨μ.supp.biUnion fun i => (ν i).supp,
     fun _ _ h => μ.congr fun i hi => (ν i).congr fun j hj =>
       h j (Finset.mem_biUnion.mpr ⟨i,hi,hj⟩)⟩

@[simp] theorem eval_bind (μ : FMeasure I) (ν : I → FMeasure J) (f) :
    (μ.bind ν).eval f = μ.eval (fun i => (ν i).eval f) := rfl

theorem weight_bind (μ : FMeasure I) (ν : I → FMeasure J) (j : J) :
    (μ.bind ν).weight j = μ.eval fun i => (ν i).weight j := rfl

@[simp] theorem mass_bind (μ : FMeasure I) (ν : I → FMeasure J) :
    (μ.bind ν).mass = μ.eval fun i => (ν i).mass := rfl

def map (μ : FMeasure I) (g : I → J) : FMeasure J := μ.bind fun i => dirac (g i)

@[simp] theorem eval_map (μ : FMeasure I) (g : I → J) (f) :
    (μ.map g).eval f = μ.eval (fun i => f (g i)) := rfl

@[simp] theorem mass_map (μ : FMeasure I) (g : I → J) : (μ.map g).mass = μ.mass := rfl

def prod (μ : FMeasure I) (ν : FMeasure J) : FMeasure (I × J) :=
  μ.bind fun i => ν.map (Prod.mk i)

@[simp] theorem eval_prod (μ : FMeasure I) (ν : FMeasure J) (f) :
    (μ.prod ν).eval f = μ.eval (fun i => ν.eval (fun j => f (i,j))) := rfl

@[simp] theorem mass_prod (μ : FMeasure I) (ν : FMeasure J) :
    (μ.prod ν).mass = μ.mass * ν.mass := by simp [prod, eval_const]

def density (μ : FMeasure I) (w : I → ℝ) (h : ∀ i ∈ μ.supp, 0 ≤ w i) : FMeasure I where
  eval f := μ.eval (fun i => w i * f i)
  eval_add _ _ := by simp only [mul_add, eval_add]
  eval_mul _ _ := by rw [← eval_mul]; exact congrArg _ (funext fun _ => mul_left_comm ..)
  mono k := μ.mono_on fun i hi => mul_le_mul_of_nonneg_left (k i) (h i hi)
  finite_support := ⟨μ.supp, fun _ _ e => μ.congr fun i hi => by rw [e i hi]⟩

@[simp] theorem eval_density (μ : FMeasure I) (w) (h) (f) :
    (μ.density w h).eval f = μ.eval (fun i => w i * f i) := rfl

@[simp] theorem mass_density (μ : FMeasure I) (w) (h) :
    (μ.density w h).mass = μ.eval w := by simp [mass]

theorem weight_density (μ : FMeasure I) (w) (h) (i) :
    (μ.density w h).weight i = μ.weight i * w i := by
  rw [← spike, weight, eval_density]
  refine congrArg _ (funext fun j => ?_)
  by_cases e : i = j <;> simp [e]

end FMeasure

structure FProb (I : Type u) extends FMeasure I where
  mass_eq_one : toFMeasure.mass = 1

def FMeasure.normalize (μ : FMeasure I) (h : 0 < μ.mass) : FProb I where
  toFMeasure := μ.density (fun _ => μ.mass⁻¹) (fun _ _ => (inv_pos.mpr h).le)
  mass_eq_one := by rw [mass_density, eval_const, mul_inv_cancel₀ h.ne']

theorem FMeasure.eval_normalize (μ : FMeasure I) (h : 0 < μ.mass) (f) :
    (μ.normalize h).eval f = μ.eval f / μ.mass := by
  rw [div_eq_inv_mul]
  exact μ.eval_mul _ _

namespace FProb

@[simp] theorem eval_const (P : FProb I) (c : ℝ) :
    P.eval (fun _ => c) = c := by rw [FMeasure.eval_const,mass_eq_one,one_mul]

theorem supp_nonempty (P : FProb I) : P.supp.Nonempty :=
  P.supp_nonempty_iff.mpr (by simp [FProb.mass_eq_one])

def dirac (i : I) : FProb I := ⟨.dirac i,rfl⟩

def map (P : FProb I) (g : I → J) : FProb J :=
  ⟨P.toFMeasure.map g,P.mass_eq_one⟩

def bind (P : FProb I) (Q : I → FProb J) : FProb J :=
  ⟨P.toFMeasure.bind (fun i => (Q i).toFMeasure), by simp [FProb.mass_eq_one]⟩

def prod (P : FProb I) (Q : FProb J) : FProb (I × J) :=
  ⟨P.toFMeasure.prod Q.toFMeasure, by simp [FProb.mass_eq_one]⟩

def uniform (s : Finset I) (h : s.Nonempty) : FProb I :=
  (FMeasure.count s).normalize <| by
    rw [FMeasure.mass_count]
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr h)

theorem eval_uniform (s : Finset I) (h : s.Nonempty) (f) :
    (uniform s h).eval f = (∑ i ∈ s, f i) / s.card := by
  rw [uniform, FMeasure.eval_normalize, FMeasure.eval_count, FMeasure.mass_count]

end FProb

end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.RankCircuits.NSA.HMeasure
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter ShelfModel Transfer Transfer.Prog


def HFinset (I : Obj.{u}) : Obj :=
  readType ((_ : PUnit.{1}) × (Type u)) (fun ρ => Finset ρ.2) (push _ _ (fixed (Type u)) empty I)

set_option maxHeartbeats 1500000 in
theorem rep_hFinset {j : Stage}
    {I : Obj.{u}} {aI : (i : Sample) → Type u} (hI : Rep j I aI) :
    Rep j (HFinset I) (fun i => Finset (aI i)) :=
  rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hI)

def HMeasure (I : Obj.{u}) : Obj :=
  readType ((_ : PUnit.{1}) × (Type u)) (fun ρ => FMeasure ρ.2) (push _ _ (fixed (Type u)) empty I)

set_option maxHeartbeats 1500000 in
theorem rep_hMeasure {j : Stage}
    {I : Obj.{u}} {aI : (i : Sample) → Type u} (hI : Rep j I aI) :
    Rep j (HMeasure I) (fun i => FMeasure (aI i)) :=
  rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hI)

def HDist (I : Obj.{u}) : Obj :=
  readType ((_ : PUnit.{1}) × (Type u)) (fun ρ => FProb ρ.2) (push _ _ (fixed (Type u)) empty I)

set_option maxHeartbeats 1500000 in
theorem rep_hDist {j : Stage}
    {I : Obj.{u}} {aI : (i : Sample) → Type u} (hI : Rep j I aI) :
    Rep j (HDist I) (fun i => FProb (aI i)) :=
  rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hI)

variable {I : Obj.{u}} {J : Obj.{v}}

namespace HFinset
open Classical

def mem (s : HFinset I) (k : I) : Prop :=
  readProp ((ρ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (Finset ρ.2))) × (ρ.1.2)) (fun ρ => ρ.2 ∈ ρ.1.2) (push _ _ I (push _ _ (HFinset I) (push _ _ (fixed (Type u)) empty I) s) k)

set_option maxHeartbeats 1500000 in
theorem rep_mem {j : Stage}
    {I : Obj.{u}} {aI : (i : Sample) → Type u} (hI : Rep j I aI)
    {s : HFinset I} {as : (i : Sample) → Finset (aI i)} (hs : Rep j s as)
    {k : I} {ak : (i : Sample) → (aI i)} (hk : Rep j k ak) :
    Tr j (mem s k) (fun i => (ak i) ∈ (as i)) :=
  tr_readProp _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hI) hs) hk)
instance : Membership I (HFinset I) := ⟨mem⟩
instance : HasSubset (HFinset I) := ⟨fun s t => ∀ ⦃i⦄, i ∈ s → i ∈ t⟩

def emptySet (I : Obj.{u}) : HFinset I :=
  Prog.read ((_ : PUnit.{1}) × (Type u)) (fun ρ => Finset ρ.2) (fun ρ => (∅ : Finset ρ.2)) (push _ _ (fixed (Type u)) empty I) (HFinset I) (by
    obtain ⟨j, aI, hI⟩ := exists_rep_hy I
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hI) (rep_hFinset hI))

set_option maxHeartbeats 1500000 in
theorem rep_emptySet {j : Stage}
    {I : Obj.{u}} {aI : (i : Sample) → Type u} (hI : Rep j I aI) :
    Rep j (emptySet I) (fun i => (∅ : Finset (aI i))) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hI)
instance : EmptyCollection (HFinset I) := ⟨emptySet I⟩

def sing (k : I) : HFinset I :=
  Prog.read ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2)) (fun ρ => Finset ρ.1.2) (fun ρ => ({ρ.2} : Finset ρ.1.2)) (push _ _ I (push _ _ (fixed (Type u)) empty I) k) (HFinset I) (by
    obtain ⟨j, aI, hI⟩ := exists_rep_hy I
    obtain ⟨r1, ak, hk⟩ := hI.exists_rep k
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r1.stage)) (hI.reidx r1)) hk) (rep_hFinset (hI.reidx r1)))

set_option maxHeartbeats 1500000 in
theorem rep_sing {j : Stage}
    {I : Obj.{u}} {aI : (i : Sample) → Type u} (hI : Rep j I aI)
    {k : I} {ak : (i : Sample) → (aI i)} (hk : Rep j k ak) :
    Rep j (sing k) (fun i => ({(ak i)} : Finset (aI i))) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hI) hk)
instance : Singleton I (HFinset I) := ⟨sing⟩

def ins (k : I) (s : HFinset I) : HFinset I :=
  Prog.read ((ρ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2))) × (Finset ρ.1.2)) (fun ρ => Finset ρ.1.1.2) (fun ρ => insert ρ.1.2 ρ.2) (push _ _ (HFinset I) (push _ _ I (push _ _ (fixed (Type u)) empty I) k) s) (HFinset I) (by
    obtain ⟨j, aI, hI⟩ := exists_rep_hy I
    obtain ⟨r1, ak, hk⟩ := hI.exists_rep k
    obtain ⟨r2, as, hs⟩ := (rep_hFinset (hI.reidx r1)).exists_rep s
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r2.stage)) ((hI.reidx r1).reidx r2)) (hk.reidx r2)) hs) (rep_hFinset ((hI.reidx r1).reidx r2)))

set_option maxHeartbeats 1500000 in
theorem rep_ins {j : Stage}
    {I : Obj.{u}} {aI : (i : Sample) → Type u} (hI : Rep j I aI)
    {k : I} {ak : (i : Sample) → (aI i)} (hk : Rep j k ak)
    {s : HFinset I} {as : (i : Sample) → Finset (aI i)} (hs : Rep j s as) :
    Rep j (ins k s) (fun i => insert (ak i) (as i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hI) hk) hs)
instance : Insert I (HFinset I) := ⟨ins⟩

def binary (f : ∀ X : Type u, Finset X → Finset X → Finset X) (s t : HFinset I) : HFinset I :=
  Prog.read ((ρ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (Finset ρ.2))) × (Finset ρ.1.2)) (fun ρ => Finset ρ.1.1.2) (fun ρ => f ρ.1.1.2 ρ.1.2 ρ.2) (push _ _ (HFinset I) (push _ _ (HFinset I) (push _ _ (fixed (Type u)) empty I) s) t) (HFinset I) (by
    obtain ⟨j, aI, hI⟩ := exists_rep_hy I
    obtain ⟨r1, as, hs⟩ := (rep_hFinset hI).exists_rep s
    obtain ⟨r2, aT, ht⟩ := (rep_hFinset (hI.reidx r1)).exists_rep t
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r2.stage)) ((hI.reidx r1).reidx r2)) (hs.reidx r2)) ht) (rep_hFinset ((hI.reidx r1).reidx r2)))

instance : Union (HFinset I) := ⟨binary (fun _ a b => a ∪ b)⟩
instance : Inter (HFinset I) := ⟨binary (fun _ a b => a ∩ b)⟩
instance : SDiff (HFinset I) := ⟨binary (fun _ a b => a \ b)⟩
variable {s t : HFinset I}

theorem ext : (∀ k, k ∈ s ↔ k ∈ t) → s = t := by
  intro h
  obtain ⟨j,a,ha⟩ := exists_rep_hy I
  obtain ⟨r,S,hs⟩ := (rep_hFinset ha).exists_rep s
  obtain ⟨q,T,ht⟩ := (rep_hFinset (ha.reidx r)).exists_rep t
  have hi := (ha.reidx r).reidx q
  apply ((hs.reidx q).eq_iff ht).mpr
  have e := tr_all _ _ (fun k => k ∈ s ↔ k ∈ t) (fun i k => k ∈ S (q i) ↔ k ∈ T i) hi
    (fun k w K hk => tr_iff _ _ _ _ (rep_mem (hi.reidx w) ((hs.reidx q).reidx w) hk)
      (rep_mem (hi.reidx w) (ht.reidx w) hk))
  exact (e.mp h).mono fun _ => Finset.ext


def card (s : HFinset I) : fixed Nat :=
  Prog.read ((ρ : ((_ : PUnit.{1}) × (Type u))) × (Finset ρ.2)) (fun _ => ℕ) (fun ρ => ρ.2.card) (push _ _ (HFinset I) (push _ _ (fixed (Type u)) empty I) s) (fixed ℕ) (by
    obtain ⟨j, aI, hI⟩ := exists_rep_hy I
    obtain ⟨r1, as, hs⟩ := (rep_hFinset hI).exists_rep s
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r1.stage)) (hI.reidx r1)) hs) (rep_std r1.stage ℕ))

set_option maxHeartbeats 1500000 in
theorem rep_card {j : Stage}
    {I : Obj.{u}} {aI : (i : Sample) → Type u} (hI : Rep j I aI)
    {s : HFinset I} {as : (i : Sample) → Finset (aI i)} (hs : Rep j s as) :
    Rep j (card s) (fun i => (as i).card) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hI) hs)

def pred (s : HFinset I) : IPred I :=
  Prog.read ((ρ : ((_ : PUnit.{1}) × (Type u))) × (Finset ρ.2)) (fun ρ => ρ.1.2 → Prop) (fun ρ => fun k => k ∈ ρ.2) (push _ _ (HFinset I) (push _ _ (fixed (Type u)) empty I) s) (IPred I) (by
    obtain ⟨j, aI, hI⟩ := exists_rep_hy I
    obtain ⟨r1, as, hs⟩ := (rep_hFinset hI).exists_rep s
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r1.stage)) (hI.reidx r1)) hs) (rep_arr (hI.reidx r1) (rep_std r1.stage Prop)))

set_option maxHeartbeats 1500000 in
theorem rep_pred {j : Stage}
    {I : Obj.{u}} {aI : (i : Sample) → Type u} (hI : Rep j I aI)
    {s : HFinset I} {as : (i : Sample) → Finset (aI i)} (hs : Rep j s as) :
    Rep j (pred s) (fun i => fun k => k ∈ (as i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hI) hs)

instance (s : HFinset I) : HFinite (ISub (pred s)) := by
  obtain ⟨j, aI, hI⟩ := exists_rep_hy I
  obtain ⟨r1, as, hs⟩ := (rep_hFinset hI).exists_rep s
  refine ⟨(rep_finite (rep_isubtype (hI.reidx r1) (rep_pred (hI.reidx r1) hs))).mpr ?_⟩
  exact Eventually.of_forall fun _ => inferInstance

@[simp] theorem mem_pred {i : I} : i ∈ pred s ↔ i ∈ s := by
  obtain ⟨j, aI, hI⟩ := exists_rep_hy I
  obtain ⟨r1, as, hs⟩ := (rep_hFinset hI).exists_rep s
  obtain ⟨r2, ak, hk⟩ := ((hI.reidx r1)).exists_rep i
  exact (rep_truth (rep_ieval ((hI.reidx r1).reidx r2) (rep_std r2.stage Prop) (rep_pred ((hI.reidx r1).reidx r2) (hs.reidx r2)) hk)).trans (rep_mem ((hI.reidx r1).reidx r2) (hs.reidx r2) hk).symm

@[simp] theorem hcard_sub (s : HFinset I) : hcard (ISub (pred s)) = card s := by
  obtain ⟨j, aI, hI⟩ := exists_rep_hy I
  obtain ⟨r1, as, hs⟩ := (rep_hFinset hI).exists_rep s
  apply ((rep_hcard (rep_isubtype (hI.reidx r1) (rep_pred (hI.reidx r1) hs))).eq_iff (rep_card (hI.reidx r1) hs)).mpr
  exact Eventually.of_forall fun _ => by simp


def product (s : HFinset I) (t : HFinset J) : HFinset (ProdObj I J) :=
  Prog.read ((ρ : ((ρ : ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v))) × (Finset ρ.1.2))) × (Finset ρ.1.2)) (fun ρ => Finset (ρ.1.1.1.2 × ρ.1.1.2)) (fun ρ => ρ.1.2 ×ˢ ρ.2) (push _ _ (HFinset J) (push _ _ (HFinset I) (push _ _ (fixed (Type v)) (push _ _ (fixed (Type u)) empty I) J) s) t) (HFinset (ProdObj I J)) (by
    obtain ⟨j, aI, hI⟩ := exists_rep_hy I
    obtain ⟨r1, aJ, hJ⟩ := (rep_std j (Type v)).exists_rep J
    obtain ⟨r2, as, hs⟩ := (rep_hFinset (hI.reidx r1)).exists_rep s
    obtain ⟨r3, aT, ht⟩ := (rep_hFinset (hJ.reidx r2)).exists_rep t
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r3.stage)) (((hI.reidx r1).reidx r2).reidx r3)) ((hJ.reidx r2).reidx r3)) (hs.reidx r3)) ht) (rep_hFinset (rep_prod (((hI.reidx r1).reidx r2).reidx r3) ((hJ.reidx r2).reidx r3))))

set_option maxHeartbeats 1500000 in
theorem rep_product {j : Stage}
    {I : Obj.{u}} {aI : (i : Sample) → Type u} (hI : Rep j I aI)
    {J : Obj.{v}} {aJ : (i : Sample) → Type v} (hJ : Rep j J aJ)
    {s : HFinset I} {as : (i : Sample) → Finset (aI i)} (hs : Rep j s as)
    {t : HFinset J} {aT : (i : Sample) → Finset (aJ i)} (ht : Rep j t aT) :
    Rep j (product s t) (fun i => (as i) ×ˢ (aT i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hI) hJ) hs) ht)
def allS (I : Obj.{u}) (h : IsHFinite I) : HFinset I :=
  Prog.read { ρ : ((_ : PUnit.{1}) × (Type u)) // Finite ρ.2 } (fun ρ => Finset ρ.1.2) (fun ρ => letI := ρ.2; letI := Fintype.ofFinite ρ.1.2; (Finset.univ : Finset ρ.1.2)) (assumeProof ((_ : PUnit.{1}) × (Type u)) (fun ρ => Finite ρ.2) (IsHFinite I) (push _ _ (fixed (Type u)) empty I) h) (HFinset I) (by
    obtain ⟨j, aI, hI⟩ := exists_rep_hy I
    obtain ⟨r1, _, ah⟩ := reindex_of_eventually ((rep_finite hI).mp h)
    exact fits _ _ _ _ _ _ (models_assumeProof ((_ : PUnit.{1}) × (Type u)) (fun ρ => Finite ρ.2) (IsHFinite I) _ h _ ah (models_push _ _ _ _ _ _ _ (models_empty (j := r1.stage)) (hI.reidx r1))) (rep_hFinset (hI.reidx r1)))

set_option maxHeartbeats 1500000 in
theorem rep_allS {j : Stage}
    {I : Obj.{u}} {aI : (i : Sample) → Type u} (hI : Rep j I aI)
    (h : IsHFinite I) (ah : ∀ i, Finite (aI i)) :
    Rep j (allS I h) (fun i => letI := (ah i); letI := Fintype.ofFinite (aI i); (Finset.univ : Finset (aI i))) :=
  rep_read _ _ _ _ _ _ _ (models_assumeProof ((_ : PUnit.{1}) × (Type u)) (fun ρ => Finite ρ.2) (IsHFinite I) _ h _ ah (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hI))

def univ (I : Obj) [h : HFinite I] : HFinset I := allS I h.out

@[simp] theorem mem_univ [h : HFinite I] (i : I) : i ∈ univ I := by
  obtain ⟨j,a,ha⟩ := exists_rep_hy I
  obtain ⟨r,X,hx⟩ := ha.exists_rep i
  obtain ⟨s,_,hs⟩ := reindex_of_eventually ((rep_finite (ha.reidx r)).mp h.out)
  have hi := (ha.reidx r).reidx s
  apply (rep_mem hi (rep_allS hi h.out hs) (hx.reidx s)).mpr
  exact Eventually.of_forall fun k => by
    letI := hs k
    letI := Fintype.ofFinite (a (r (s k)))
    exact Finset.mem_univ _

@[simp] theorem card_univ [h : HFinite I] : card (univ I) = hcard I := by
  obtain ⟨j,a,ha⟩ := exists_rep_hy I
  obtain ⟨r,_,hr⟩ := reindex_of_eventually ((rep_finite ha).mp h.out)
  have hi := ha.reidx r
  apply ((rep_card hi (rep_allS hi h.out hr)).eq_iff (rep_hcard hi)).mpr
  exact Eventually.of_forall fun i => by
    letI := hr i
    letI := Fintype.ofFinite (a (r i))
    simp [Nat.card_eq_fintype_card]

@[simp] theorem mem_singleton {k l : I} : k ∈ ({l} : HFinset I) ↔ k = l := by
  obtain ⟨j, aI, hI⟩ := exists_rep_hy I
  obtain ⟨r1, ak, hk⟩ := hI.exists_rep k
  obtain ⟨r2, al, hl⟩ := ((hI.reidx r1)).exists_rep l
  exact (rep_mem ((hI.reidx r1).reidx r2) (rep_sing ((hI.reidx r1).reidx r2) hl) (hk.reidx r2)).trans ((eventually_congr
    (Eventually.of_forall fun _ => Finset.mem_singleton)).trans ((hk.reidx r2).eq_iff hl).symm)

@[simp] theorem mem_insert {k l : I} : k ∈ insert l s ↔ k = l ∨ k ∈ s := by
  obtain ⟨j, aI, hI⟩ := exists_rep_hy I
  obtain ⟨r1, ak, hk⟩ := hI.exists_rep k
  obtain ⟨r2, al, hl⟩ := ((hI.reidx r1)).exists_rep l
  obtain ⟨r3, as, hs⟩ := (rep_hFinset ((hI.reidx r1).reidx r2)).exists_rep s
  exact (rep_mem (((hI.reidx r1).reidx r2).reidx r3) (rep_ins (((hI.reidx r1).reidx r2).reidx r3) (hl.reidx r3) hs) ((hk.reidx r2).reidx r3)).trans ((eventually_congr
    (Eventually.of_forall fun _ => Finset.mem_insert)).trans
    (tr_or _ _ _ _ (((hk.reidx r2).reidx r3).eq_iff (hl.reidx r3)) (rep_mem (((hI.reidx r1).reidx r2).reidx r3) hs ((hk.reidx r2).reidx r3))).symm)

theorem card_le [h : HFinite I] (s : HFinset I) : card s ≤ hcard I := by
  obtain ⟨j,a,ha⟩ := exists_rep_hy I
  obtain ⟨r,S,hs⟩ := (rep_hFinset ha).exists_rep s
  have hi := ha.reidx r
  apply (ple (rep_card hi hs) (rep_hcard hi)).mpr
  filter_upwards [(rep_finite hi).mp h.out] with i e
  letI := Fintype.ofFinite (a (r i))
  simpa [Nat.card_eq_fintype_card] using Finset.card_le_card (Finset.subset_univ (S i))

end HFinset

namespace HMeasure

def eval (m : HMeasure I) (f : Arr I (fixed ℝ)) : fixed ℝ :=
  Prog.read ((ρ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (FMeasure ρ.2))) × (ρ.1.2 → ℝ)) (fun ρ => ℝ) (fun ρ => ρ.1.2.eval ρ.2) (push _ _ (Arr I (fixed ℝ)) (push _ _ (HMeasure I) (push _ _ (fixed (Type u)) empty I) m) f) (fixed ℝ) (by
    obtain ⟨j, aI, hI⟩ := exists_rep_hy I
    obtain ⟨r1, am, hm⟩ := (rep_hMeasure hI).exists_rep m
    obtain ⟨r2, af, hf⟩ := (rep_arr (hI.reidx r1) (rep_std r1.stage ℝ)).exists_rep f
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r2.stage)) ((hI.reidx r1).reidx r2)) (hm.reidx r2)) hf) (rep_std r2.stage ℝ))

set_option maxHeartbeats 1500000 in
theorem rep_eval {j : Stage}
    {I : Obj.{u}} {aI : (i : Sample) → Type u} (hI : Rep j I aI)
    {m : HMeasure I} {am : (i : Sample) → FMeasure (aI i)} (hm : Rep j m am)
    {f : Arr I (fixed ℝ)} {af : (i : Sample) → (aI i) → ℝ} (hf : Rep j f af) :
    Rep j (eval m f) (fun i => (am i).eval (af i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hI) hm) hf)

def mass (m : HMeasure I) : fixed ℝ :=
  Prog.read ((ρ : ((_ : PUnit.{1}) × (Type u))) × (FMeasure ρ.2)) (fun ρ => ℝ) (fun ρ => ρ.2.mass) (push _ _ (HMeasure I) (push _ _ (fixed (Type u)) empty I) m) (fixed ℝ) (by
    obtain ⟨j, aI, hI⟩ := exists_rep_hy I
    obtain ⟨r1, am, hm⟩ := (rep_hMeasure hI).exists_rep m
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r1.stage)) (hI.reidx r1)) hm) (rep_std r1.stage ℝ))

set_option maxHeartbeats 1500000 in
theorem rep_mass {j : Stage}
    {I : Obj.{u}} {aI : (i : Sample) → Type u} (hI : Rep j I aI)
    {m : HMeasure I} {am : (i : Sample) → FMeasure (aI i)} (hm : Rep j m am) :
    Rep j (mass m) (fun i => (am i).mass) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hI) hm)

def weight (m : HMeasure I) (k : I) : fixed ℝ :=
  Prog.read ((ρ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (FMeasure ρ.2))) × (ρ.1.2)) (fun ρ => ℝ) (fun ρ => ρ.1.2.weight ρ.2) (push _ _ I (push _ _ (HMeasure I) (push _ _ (fixed (Type u)) empty I) m) k) (fixed ℝ) (by
    obtain ⟨j, aI, hI⟩ := exists_rep_hy I
    obtain ⟨r1, am, hm⟩ := (rep_hMeasure hI).exists_rep m
    obtain ⟨r2, ak, hk⟩ := ((hI.reidx r1)).exists_rep k
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r2.stage)) ((hI.reidx r1).reidx r2)) (hm.reidx r2)) hk) (rep_std r2.stage ℝ))

set_option maxHeartbeats 1500000 in
theorem rep_weight {j : Stage}
    {I : Obj.{u}} {aI : (i : Sample) → Type u} (hI : Rep j I aI)
    {m : HMeasure I} {am : (i : Sample) → FMeasure (aI i)} (hm : Rep j m am)
    {k : I} {ak : (i : Sample) → (aI i)} (hk : Rep j k ak) :
    Rep j (weight m k) (fun i => (am i).weight (ak i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hI) hm) hk)

def supp (m : HMeasure I) : HFinset I :=
  Prog.read ((ρ : ((_ : PUnit.{1}) × (Type u))) × (FMeasure ρ.2)) (fun ρ => Finset ρ.1.2) (fun ρ => ρ.2.supp) (push _ _ (HMeasure I) (push _ _ (fixed (Type u)) empty I) m) (HFinset I) (by
    obtain ⟨j, aI, hI⟩ := exists_rep_hy I
    obtain ⟨r1, am, hm⟩ := (rep_hMeasure hI).exists_rep m
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r1.stage)) (hI.reidx r1)) hm) (rep_hFinset (hI.reidx r1)))

set_option maxHeartbeats 1500000 in
theorem rep_supp {j : Stage}
    {I : Obj.{u}} {aI : (i : Sample) → Type u} (hI : Rep j I aI)
    {m : HMeasure I} {am : (i : Sample) → FMeasure (aI i)} (hm : Rep j m am) :
    Rep j (supp m) (fun i => (am i).supp) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hI) hm)

def count (s : HFinset I) : HMeasure I :=
  Prog.read ((ρ : ((_ : PUnit.{1}) × (Type u))) × (Finset ρ.2)) (fun ρ => FMeasure ρ.1.2) (fun ρ => FMeasure.count ρ.2) (push _ _ (HFinset I) (push _ _ (fixed (Type u)) empty I) s) (HMeasure I) (by
    obtain ⟨j, aI, hI⟩ := exists_rep_hy I
    obtain ⟨r1, as, hs⟩ := (rep_hFinset hI).exists_rep s
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r1.stage)) (hI.reidx r1)) hs) (rep_hMeasure (hI.reidx r1)))

set_option maxHeartbeats 1500000 in
theorem rep_count {j : Stage}
    {I : Obj.{u}} {aI : (i : Sample) → Type u} (hI : Rep j I aI)
    {s : HFinset I} {as : (i : Sample) → Finset (aI i)} (hs : Rep j s as) :
    Rep j (count s) (fun i => FMeasure.count (as i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hI) hs)

def dirac (k : I) : HMeasure I :=
  Prog.read ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2)) (fun ρ => FMeasure ρ.1.2) (fun ρ => FMeasure.dirac ρ.2) (push _ _ I (push _ _ (fixed (Type u)) empty I) k) (HMeasure I) (by
    obtain ⟨j, aI, hI⟩ := exists_rep_hy I
    obtain ⟨r1, ak, hk⟩ := hI.exists_rep k
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r1.stage)) (hI.reidx r1)) hk) (rep_hMeasure (hI.reidx r1)))

set_option maxHeartbeats 1500000 in
theorem rep_dirac {j : Stage}
    {I : Obj.{u}} {aI : (i : Sample) → Type u} (hI : Rep j I aI)
    {k : I} {ak : (i : Sample) → (aI i)} (hk : Rep j k ak) :
    Rep j (dirac k) (fun i => FMeasure.dirac (ak i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hI) hk)

theorem mass_nonneg (m : HMeasure I) : 0 ≤ mass m := by
  obtain ⟨j, aI, hI⟩ := exists_rep_hy I
  obtain ⟨r1, am, hm⟩ := (rep_hMeasure hI).exists_rep m
  exact (ple (pz r1.stage) (rep_mass (hI.reidx r1) hm)).mpr (Eventually.of_forall fun i => (am i).mass_nonneg)
theorem weight_nonneg (m : HMeasure I) (k : I) : 0 ≤ weight m k := by
  obtain ⟨j, aI, hI⟩ := exists_rep_hy I
  obtain ⟨r1, am, hm⟩ := (rep_hMeasure hI).exists_rep m
  obtain ⟨r2, ak, hk⟩ := ((hI.reidx r1)).exists_rep k
  exact (ple (pz r2.stage) (rep_weight ((hI.reidx r1).reidx r2) (hm.reidx r2) hk)).mpr (Eventually.of_forall fun i => (am (r2 i)).weight_nonneg (ak i))
theorem mem_supp {m : HMeasure I} {k : I} : k ∈ supp m ↔ 0 < weight m k := by
  obtain ⟨j, aI, hI⟩ := exists_rep_hy I
  obtain ⟨r1, am, hm⟩ := (rep_hMeasure hI).exists_rep m
  obtain ⟨r2, ak, hk⟩ := ((hI.reidx r1)).exists_rep k
  exact (HFinset.rep_mem ((hI.reidx r1).reidx r2) (rep_supp ((hI.reidx r1).reidx r2) (hm.reidx r2)) hk).trans ((eventually_congr
    (Eventually.of_forall fun i => (am (r2 i)).mem_supp_iff_pos)).trans (plt (pz r2.stage) (rep_weight ((hI.reidx r1).reidx r2) (hm.reidx r2) hk)).symm)

variable {K : Obj.{v}}

theorem tr_nemp {j : Stage} {a : Sample → Type u} (hi : Rep j I a)
    {s : HFinset I} {S : ∀ i, Finset (a i)} (hs : Rep j s S) :
    Tr j (∃ i, i ∈ s) (fun i => (S i).Nonempty) :=
  tr_ex _ _ (fun i => i ∈ s) (fun i k => k ∈ S i) hi
    fun _ r _ hk => HFinset.rep_mem (hi.reidx r) (hs.reidx r) hk

theorem exists_mem_supp {m : HMeasure I} : (∃ i, i ∈ supp m) ↔ 0 < mass m := by
  obtain ⟨j, aI, hI⟩ := exists_rep_hy I
  obtain ⟨r1, am, hm⟩ := (rep_hMeasure hI).exists_rep m
  exact (tr_nemp (hI.reidx r1) (rep_supp (hI.reidx r1) hm)).trans ((eventually_congr
    (Eventually.of_forall fun i => (am i).supp_nonempty_iff)).trans (plt (pz r1.stage) (rep_mass (hI.reidx r1) hm)).symm)

theorem tr_density {j : Stage} {a : Sample → Type u} (hi : Rep j I a)
    {m : HMeasure I} {M : ∀ i, FMeasure (a i)} (hm : Rep j m M)
    {f : Arr I (fixed ℝ)} {F : ∀ i, a i → ℝ} (hf : Rep j f F) :
    Tr j (∀ k ∈ supp m, 0 ≤ f k) (fun i => ∀ k ∈ (M i).supp, 0 ≤ F i k) := by
  apply tr_all _ _ _ _ hi
  intro k r x hx
  exact tr_arrow _ _ _ _ (HFinset.rep_mem (hi.reidx r) ((rep_supp hi hm).reidx r) hx)
    (ple (pz _) (rep_ieval (hi.reidx r) (rep_std _ ℝ) (hf.reidx r) hx))

def mapArr (m : HMeasure I) (g : Arr I K) : HMeasure K :=
  Prog.read ((ρ : ((ρ : ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v))) × (FMeasure ρ.1.2))) × (ρ.1.1.2 → ρ.1.2)) (fun ρ => FMeasure ρ.1.1.2) (fun ρ => ρ.1.2.map ρ.2) (push _ _ (Arr I K) (push _ _ (HMeasure I) (push _ _ (fixed (Type v)) (push _ _ (fixed (Type u)) empty I) K) m) g) (HMeasure K) (by
    obtain ⟨j, aI, hI⟩ := exists_rep_hy I
    obtain ⟨r1, aK, hK⟩ := (rep_std j (Type v)).exists_rep K
    obtain ⟨r2, am, hm⟩ := (rep_hMeasure (hI.reidx r1)).exists_rep m
    obtain ⟨r3, ag, hg⟩ := (rep_arr ((hI.reidx r1).reidx r2) (hK.reidx r2)).exists_rep g
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r3.stage)) (((hI.reidx r1).reidx r2).reidx r3)) ((hK.reidx r2).reidx r3)) (hm.reidx r3)) hg) (rep_hMeasure ((hK.reidx r2).reidx r3)))

set_option maxHeartbeats 1500000 in
theorem rep_mapArr {j : Stage}
    {I : Obj.{u}} {aI : (i : Sample) → Type u} (hI : Rep j I aI)
    {K : Obj.{v}} {aK : (i : Sample) → Type v} (hK : Rep j K aK)
    {m : HMeasure I} {am : (i : Sample) → FMeasure (aI i)} (hm : Rep j m am)
    {g : Arr I K} {ag : (i : Sample) → (aI i) → (aK i)} (hg : Rep j g ag) :
    Rep j (mapArr m g) (fun i => (am i).map (ag i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hI) hK) hm) hg)
def map (m : HMeasure I) (g : I → K) : HMeasure K := mapArr m (opack g)

def bindArr (m : HMeasure I) (b : Arr I (HMeasure K)) : HMeasure K :=
  Prog.read ((ρ : ((ρ : ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v))) × (FMeasure ρ.1.2))) × (ρ.1.1.2 → FMeasure ρ.1.2)) (fun ρ => FMeasure ρ.1.1.2) (fun ρ => ρ.1.2.bind ρ.2) (push _ _ (Arr I (HMeasure K)) (push _ _ (HMeasure I) (push _ _ (fixed (Type v)) (push _ _ (fixed (Type u)) empty I) K) m) b) (HMeasure K) (by
    obtain ⟨j, aI, hI⟩ := exists_rep_hy I
    obtain ⟨r1, aK, hK⟩ := (rep_std j (Type v)).exists_rep K
    obtain ⟨r2, am, hm⟩ := (rep_hMeasure (hI.reidx r1)).exists_rep m
    obtain ⟨r3, ab, hb⟩ := (rep_arr ((hI.reidx r1).reidx r2) (rep_hMeasure (hK.reidx r2))).exists_rep b
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r3.stage)) (((hI.reidx r1).reidx r2).reidx r3)) ((hK.reidx r2).reidx r3)) (hm.reidx r3)) hb) (rep_hMeasure ((hK.reidx r2).reidx r3)))

set_option maxHeartbeats 1500000 in
theorem rep_bindArr {j : Stage}
    {I : Obj.{u}} {aI : (i : Sample) → Type u} (hI : Rep j I aI)
    {K : Obj.{v}} {aK : (i : Sample) → Type v} (hK : Rep j K aK)
    {m : HMeasure I} {am : (i : Sample) → FMeasure (aI i)} (hm : Rep j m am)
    {b : Arr I (HMeasure K)} {ab : (i : Sample) → (aI i) → FMeasure (aK i)} (hb : Rep j b ab) :
    Rep j (bindArr m b) (fun i => (am i).bind (ab i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hI) hK) hm) hb)
def bind (m : HMeasure I) (b : I → HMeasure K) : HMeasure K := bindArr m (opack b)

def prod (m : HMeasure I) (n : HMeasure K) : HMeasure (ProdObj I K) :=
  Prog.read ((ρ : ((ρ : ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v))) × (FMeasure ρ.1.2))) × (FMeasure ρ.1.2)) (fun ρ => FMeasure (ρ.1.1.1.2 × ρ.1.1.2)) (fun ρ => ρ.1.2.prod ρ.2) (push _ _ (HMeasure K) (push _ _ (HMeasure I) (push _ _ (fixed (Type v)) (push _ _ (fixed (Type u)) empty I) K) m) n) (HMeasure (ProdObj I K)) (by
    obtain ⟨j, aI, hI⟩ := exists_rep_hy I
    obtain ⟨r1, aK, hK⟩ := (rep_std j (Type v)).exists_rep K
    obtain ⟨r2, am, hm⟩ := (rep_hMeasure (hI.reidx r1)).exists_rep m
    obtain ⟨r3, an, hn⟩ := (rep_hMeasure (hK.reidx r2)).exists_rep n
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r3.stage)) (((hI.reidx r1).reidx r2).reidx r3)) ((hK.reidx r2).reidx r3)) (hm.reidx r3)) hn) (rep_hMeasure (rep_prod (((hI.reidx r1).reidx r2).reidx r3) ((hK.reidx r2).reidx r3))))

set_option maxHeartbeats 1500000 in
theorem rep_measureProd {j : Stage}
    {I : Obj.{u}} {aI : (i : Sample) → Type u} (hI : Rep j I aI)
    {K : Obj.{v}} {aK : (i : Sample) → Type v} (hK : Rep j K aK)
    {m : HMeasure I} {am : (i : Sample) → FMeasure (aI i)} (hm : Rep j m am)
    {n : HMeasure K} {an : (i : Sample) → FMeasure (aK i)} (hn : Rep j n an) :
    Rep j (prod m n) (fun i => (am i).prod (an i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hI) hK) hm) hn)

def density (m : HMeasure I) (f : Arr I (fixed ℝ)) (h : ∀ i ∈ supp m, 0 ≤ f i) : HMeasure I :=
  Prog.read { ρ : ((ρ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (FMeasure ρ.2))) × (ρ.1.2 → ℝ)) // ∀ x ∈ ρ.1.2.supp, 0 ≤ ρ.2 x } (fun ρ => FMeasure ρ.1.1.1.2) (fun ρ => ρ.1.1.2.density ρ.1.2 ρ.2) (assumeProof ((ρ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (FMeasure ρ.2))) × (ρ.1.2 → ℝ)) (fun ρ => ∀ x ∈ ρ.1.2.supp, 0 ≤ ρ.2 x) (∀ i ∈ supp m, 0 ≤ f i) (push _ _ (Arr I (fixed ℝ)) (push _ _ (HMeasure I) (push _ _ (fixed (Type u)) empty I) m) f) h) (HMeasure I) (by
    obtain ⟨j, aI, hI⟩ := exists_rep_hy I
    obtain ⟨r1, am, hm⟩ := (rep_hMeasure hI).exists_rep m
    obtain ⟨r2, af, hf⟩ := (rep_arr (hI.reidx r1) (rep_std r1.stage ℝ)).exists_rep f
    obtain ⟨r3, _, ah⟩ := reindex_of_eventually ((tr_density ((hI.reidx r1).reidx r2) (hm.reidx r2) hf).mp h)
    exact fits _ _ _ _ _ _ (models_assumeProof ((ρ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (FMeasure ρ.2))) × (ρ.1.2 → ℝ)) (fun ρ => ∀ x ∈ ρ.1.2.supp, 0 ≤ ρ.2 x) (∀ i ∈ supp m, 0 ≤ f i) _ h _ ah (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r3.stage)) (((hI.reidx r1).reidx r2).reidx r3)) ((hm.reidx r2).reidx r3)) (hf.reidx r3))) (rep_hMeasure (((hI.reidx r1).reidx r2).reidx r3)))

set_option maxHeartbeats 1500000 in
theorem rep_density {j : Stage}
    {I : Obj.{u}} {aI : (i : Sample) → Type u} (hI : Rep j I aI)
    {m : HMeasure I} {am : (i : Sample) → FMeasure (aI i)} (hm : Rep j m am)
    {f : Arr I (fixed ℝ)} {af : (i : Sample) → (aI i) → ℝ} (hf : Rep j f af)
    (h : ∀ i ∈ supp m, 0 ≤ f i) (ah : ∀ i, ∀ x ∈ (am i).supp, 0 ≤ (af i) x) :
    Rep j (density m f h) (fun i => (am i).density (af i) (ah i)) :=
  rep_read _ _ _ _ _ _ _ (models_assumeProof ((ρ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (FMeasure ρ.2))) × (ρ.1.2 → ℝ)) (fun ρ => ∀ x ∈ ρ.1.2.supp, 0 ≤ ρ.2 x) (∀ i ∈ supp m, 0 ≤ f i) _ h _ ah (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hI) hm) hf))

def normalize (m : HMeasure I) (h : 0 < mass m) : HDist I :=
  Prog.read { ρ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (FMeasure ρ.2)) // 0 < ρ.2.mass } (fun ρ => FProb ρ.1.1.2) (fun ρ => ρ.1.2.normalize ρ.2) (assumeProof ((ρ : ((_ : PUnit.{1}) × (Type u))) × (FMeasure ρ.2)) (fun ρ => 0 < ρ.2.mass) (0 < mass m) (push _ _ (HMeasure I) (push _ _ (fixed (Type u)) empty I) m) h) (HDist I) (by
    obtain ⟨j, aI, hI⟩ := exists_rep_hy I
    obtain ⟨r1, am, hm⟩ := (rep_hMeasure hI).exists_rep m
    obtain ⟨r2, _, ah⟩ := reindex_of_eventually ((plt (pz r1.stage) (rep_mass (hI.reidx r1) hm)).mp h)
    exact fits _ _ _ _ _ _ (models_assumeProof ((ρ : ((_ : PUnit.{1}) × (Type u))) × (FMeasure ρ.2)) (fun ρ => 0 < ρ.2.mass) (0 < mass m) _ h _ ah (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r2.stage)) ((hI.reidx r1).reidx r2)) (hm.reidx r2))) (rep_hDist ((hI.reidx r1).reidx r2)))

set_option maxHeartbeats 1500000 in
theorem rep_normalize {j : Stage}
    {I : Obj.{u}} {aI : (i : Sample) → Type u} (hI : Rep j I aI)
    {m : HMeasure I} {am : (i : Sample) → FMeasure (aI i)} (hm : Rep j m am)
    (h : 0 < mass m) (ah : ∀ i, 0 < (am i).mass) :
    Rep j (normalize m h) (fun i => (am i).normalize (ah i)) :=
  rep_read _ _ _ _ _ _ _ (models_assumeProof ((ρ : ((_ : PUnit.{1}) × (Type u))) × (FMeasure ρ.2)) (fun ρ => 0 < ρ.2.mass) (0 < mass m) _ h _ ah (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hI) hm))

@[simp] theorem mass_count (s : HFinset I) : mass (count s) = HFinset.card s := by
  obtain ⟨j, aI, hI⟩ := exists_rep_hy I
  obtain ⟨r1, as, hs⟩ := (rep_hFinset hI).exists_rep s
  exact ((rep_mass (hI.reidx r1) (rep_count (hI.reidx r1) hs)).eq_iff (phnat (α := ℝ) (HFinset.rep_card (hI.reidx r1) hs))).mpr (Eventually.of_forall fun _ => FMeasure.mass_count _)

@[simp] theorem supp_count (s : HFinset I) : supp (count s) = s := by
  obtain ⟨j, aI, hI⟩ := exists_rep_hy I
  obtain ⟨r1, as, hs⟩ := (rep_hFinset hI).exists_rep s
  exact ((rep_supp (hI.reidx r1) (rep_count (hI.reidx r1) hs)).eq_iff (hs)).mpr (Eventually.of_forall fun _ => FMeasure.supp_count _)

@[simp] theorem mass_dirac (k : I) : mass (dirac k) = 1 := by
  obtain ⟨j, aI, hI⟩ := exists_rep_hy I
  obtain ⟨r1, ak, hk⟩ := hI.exists_rep k
  exact ((rep_mass (hI.reidx r1) (rep_dirac (hI.reidx r1) hk)).eq_iff (po r1.stage)).mpr (Eventually.of_forall fun _ => rfl)

@[simp] theorem mass_map (m : HMeasure I) (g : I → K) : mass (map m g) = mass m := by
  obtain ⟨j, aI, hI⟩ := exists_rep_hy I
  obtain ⟨r1, aK, hK⟩ := (rep_std j (Type v)).exists_rep K
  obtain ⟨r2, am, hm⟩ := (rep_hMeasure (hI.reidx r1)).exists_rep m
  obtain ⟨r3, ag, hg⟩ := (rep_arr ((hI.reidx r1).reidx r2) (hK.reidx r2)).exists_rep (opack g)
  exact ((rep_mass ((hK.reidx r2).reidx r3) (rep_mapArr (((hI.reidx r1).reidx r2).reidx r3) ((hK.reidx r2).reidx r3) (hm.reidx r3) hg)).eq_iff (rep_mass (((hI.reidx r1).reidx r2).reidx r3) (hm.reidx r3))).mpr (Eventually.of_forall fun _ => rfl)

@[simp] theorem mass_prod (m : HMeasure I) (n : HMeasure K) : mass (prod m n) = mass m * mass n := by
  obtain ⟨j, aI, hI⟩ := exists_rep_hy I
  obtain ⟨r1, aK, hK⟩ := (rep_std j (Type v)).exists_rep K
  obtain ⟨r2, am, hm⟩ := (rep_hMeasure (hI.reidx r1)).exists_rep m
  obtain ⟨r3, an, hn⟩ := (rep_hMeasure (hK.reidx r2)).exists_rep n
  exact ((rep_mass (rep_prod (((hI.reidx r1).reidx r2).reidx r3) ((hK.reidx r2).reidx r3)) (rep_measureProd (((hI.reidx r1).reidx r2).reidx r3) ((hK.reidx r2).reidx r3) (hm.reidx r3) hn)).eq_iff (pm (rep_mass (((hI.reidx r1).reidx r2).reidx r3) (hm.reidx r3)) (rep_mass ((hK.reidx r2).reidx r3) hn))).mpr (Eventually.of_forall fun _ => FMeasure.mass_prod _ _)

end HMeasure

open HMeasure
namespace HDist
variable {K : Obj.{v}}

def measure (P : HDist I) : HMeasure I :=
  Prog.read ((ρ : ((_ : PUnit.{1}) × (Type u))) × (FProb ρ.2)) (fun ρ => FMeasure ρ.1.2) (fun ρ => ρ.2.toFMeasure) (push _ _ (HDist I) (push _ _ (fixed (Type u)) empty I) P) (HMeasure I) (by
    obtain ⟨j, aI, hI⟩ := exists_rep_hy I
    obtain ⟨r1, aP, hP⟩ := (rep_hDist hI).exists_rep P
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r1.stage)) (hI.reidx r1)) hP) (rep_hMeasure (hI.reidx r1)))

set_option maxHeartbeats 1500000 in
theorem rep_measure {j : Stage}
    {I : Obj.{u}} {aI : (i : Sample) → Type u} (hI : Rep j I aI)
    {P : HDist I} {aP : (i : Sample) → FProb (aI i)} (hP : Rep j P aP) :
    Rep j (measure P) (fun i => (aP i).toFMeasure) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hI) hP)

@[simp] theorem mass_eq (P : HDist I) : mass (measure P) = 1 := by
  obtain ⟨j, aI, hI⟩ := exists_rep_hy I
  obtain ⟨r1, aP, hP⟩ := (rep_hDist hI).exists_rep P
  exact ((rep_mass (hI.reidx r1) (rep_measure (hI.reidx r1) hP)).eq_iff (po r1.stage)).mpr (Eventually.of_forall fun i => (aP i).mass_eq_one)
theorem exists_mem (P : HDist I) : ∃ i, i ∈ supp (measure P) := by simp [exists_mem_supp]

theorem nonempty (P : HDist I) : Nonempty I := ⟨(exists_mem P).choose⟩

theorem measure_inj {P Q : HDist I} : measure P = measure Q → P = Q := by
  intro e
  obtain ⟨j, aI, hI⟩ := exists_rep_hy I
  obtain ⟨r1, aP, hP⟩ := (rep_hDist hI).exists_rep P
  obtain ⟨r2, aQ, hQ⟩ := (rep_hDist (hI.reidx r1)).exists_rep Q
  apply ((hP.reidx r2).eq_iff hQ).mpr
  exact (((rep_measure ((hI.reidx r1).reidx r2) (hP.reidx r2)).eq_iff (rep_measure ((hI.reidx r1).reidx r2) hQ)).mp e).mono fun i h => by
    cases p : aP (r2 i)
    cases q : aQ i
    rw [p,q] at h
    exact (FProb.mk.injEq ..).mpr h

def mk (m : HMeasure I) (h : mass m = 1) : HDist I :=
  Prog.read { ρ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (FMeasure ρ.2)) // ρ.2.mass = 1 } (fun ρ => FProb ρ.1.1.2) (fun ρ => FProb.mk ρ.1.2 ρ.2) (assumeProof ((ρ : ((_ : PUnit.{1}) × (Type u))) × (FMeasure ρ.2)) (fun ρ => ρ.2.mass = 1) (mass m = 1) (push _ _ (HMeasure I) (push _ _ (fixed (Type u)) empty I) m) h) (HDist I) (by
    obtain ⟨j, aI, hI⟩ := exists_rep_hy I
    obtain ⟨r1, am, hm⟩ := (rep_hMeasure hI).exists_rep m
    obtain ⟨r2, _, ah⟩ := reindex_of_eventually (((rep_mass (hI.reidx r1) hm).eq_iff (po r1.stage)).mp h)
    exact fits _ _ _ _ _ _ (models_assumeProof ((ρ : ((_ : PUnit.{1}) × (Type u))) × (FMeasure ρ.2)) (fun ρ => ρ.2.mass = 1) (mass m = 1) _ h _ ah (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r2.stage)) ((hI.reidx r1).reidx r2)) (hm.reidx r2))) (rep_hDist ((hI.reidx r1).reidx r2)))

set_option maxHeartbeats 1500000 in
theorem rep_mk {j : Stage}
    {I : Obj.{u}} {aI : (i : Sample) → Type u} (hI : Rep j I aI)
    {m : HMeasure I} {am : (i : Sample) → FMeasure (aI i)} (hm : Rep j m am)
    (h : mass m = 1) (ah : ∀ i, (am i).mass = 1) :
    Rep j (mk m h) (fun i => FProb.mk (am i) (ah i)) :=
  rep_read _ _ _ _ _ _ _ (models_assumeProof ((ρ : ((_ : PUnit.{1}) × (Type u))) × (FMeasure ρ.2)) (fun ρ => ρ.2.mass = 1) (mass m = 1) _ h _ ah (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hI) hm))

def uniform (s : HFinset I) (h : ∃ i, i ∈ s) : HDist I :=
  Prog.read { ρ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (Finset ρ.2)) // ρ.2.Nonempty } (fun ρ => FProb ρ.1.1.2) (fun ρ => FProb.uniform ρ.1.2 ρ.2) (assumeProof ((ρ : ((_ : PUnit.{1}) × (Type u))) × (Finset ρ.2)) (fun ρ => ρ.2.Nonempty) (∃ i, i ∈ s) (push _ _ (HFinset I) (push _ _ (fixed (Type u)) empty I) s) h) (HDist I) (by
    obtain ⟨j, aI, hI⟩ := exists_rep_hy I
    obtain ⟨r1, as, hs⟩ := (rep_hFinset hI).exists_rep s
    obtain ⟨r2, _, ah⟩ := reindex_of_eventually ((tr_nemp (hI.reidx r1) hs).mp h)
    exact fits _ _ _ _ _ _ (models_assumeProof ((ρ : ((_ : PUnit.{1}) × (Type u))) × (Finset ρ.2)) (fun ρ => ρ.2.Nonempty) (∃ i, i ∈ s) _ h _ ah (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r2.stage)) ((hI.reidx r1).reidx r2)) (hs.reidx r2))) (rep_hDist ((hI.reidx r1).reidx r2)))

set_option maxHeartbeats 1500000 in
theorem rep_uniform {j : Stage}
    {I : Obj.{u}} {aI : (i : Sample) → Type u} (hI : Rep j I aI)
    {s : HFinset I} {as : (i : Sample) → Finset (aI i)} (hs : Rep j s as)
    (h : ∃ i, i ∈ s) (ah : ∀ i, (as i).Nonempty) :
    Rep j (uniform s h) (fun i => FProb.uniform (as i) (ah i)) :=
  rep_read _ _ _ _ _ _ _ (models_assumeProof ((ρ : ((_ : PUnit.{1}) × (Type u))) × (Finset ρ.2)) (fun ρ => ρ.2.Nonempty) (∃ i, i ∈ s) _ h _ ah (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hI) hs))

def unif (I : Obj) [HFinite I] [Nonempty I] : HDist I :=
  uniform (HFinset.univ I) ⟨Classical.ofNonempty,HFinset.mem_univ _⟩

def dirac (k : I) : HDist I :=
  Prog.read ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2)) (fun ρ => FProb ρ.1.2) (fun ρ => FProb.dirac ρ.2) (push _ _ I (push _ _ (fixed (Type u)) empty I) k) (HDist I) (by
    obtain ⟨j, aI, hI⟩ := exists_rep_hy I
    obtain ⟨r1, ak, hk⟩ := hI.exists_rep k
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r1.stage)) (hI.reidx r1)) hk) (rep_hDist (hI.reidx r1)))

set_option maxHeartbeats 1500000 in
theorem rep_dirac {j : Stage}
    {I : Obj.{u}} {aI : (i : Sample) → Type u} (hI : Rep j I aI)
    {k : I} {ak : (i : Sample) → (aI i)} (hk : Rep j k ak) :
    Rep j (dirac k) (fun i => FProb.dirac (ak i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hI) hk)

def mapArr (P : HDist I) (g : Arr I K) : HDist K :=
  Prog.read ((ρ : ((ρ : ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v))) × (FProb ρ.1.2))) × (ρ.1.1.2 → ρ.1.2)) (fun ρ => FProb ρ.1.1.2) (fun ρ => ρ.1.2.map ρ.2) (push _ _ (Arr I K) (push _ _ (HDist I) (push _ _ (fixed (Type v)) (push _ _ (fixed (Type u)) empty I) K) P) g) (HDist K) (by
    obtain ⟨j, aI, hI⟩ := exists_rep_hy I
    obtain ⟨r1, aK, hK⟩ := (rep_std j (Type v)).exists_rep K
    obtain ⟨r2, aP, hP⟩ := (rep_hDist (hI.reidx r1)).exists_rep P
    obtain ⟨r3, ag, hg⟩ := (rep_arr ((hI.reidx r1).reidx r2) (hK.reidx r2)).exists_rep g
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r3.stage)) (((hI.reidx r1).reidx r2).reidx r3)) ((hK.reidx r2).reidx r3)) (hP.reidx r3)) hg) (rep_hDist ((hK.reidx r2).reidx r3)))

set_option maxHeartbeats 1500000 in
theorem rep_mapArr {j : Stage}
    {I : Obj.{u}} {aI : (i : Sample) → Type u} (hI : Rep j I aI)
    {K : Obj.{v}} {aK : (i : Sample) → Type v} (hK : Rep j K aK)
    {P : HDist I} {aP : (i : Sample) → FProb (aI i)} (hP : Rep j P aP)
    {g : Arr I K} {ag : (i : Sample) → (aI i) → (aK i)} (hg : Rep j g ag) :
    Rep j (mapArr P g) (fun i => (aP i).map (ag i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hI) hK) hP) hg)
def map (P : HDist I) (g : I → K) : HDist K := mapArr P (opack g)

def bindArr (P : HDist I) (b : Arr I (HDist K)) : HDist K :=
  Prog.read ((ρ : ((ρ : ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v))) × (FProb ρ.1.2))) × (ρ.1.1.2 → FProb ρ.1.2)) (fun ρ => FProb ρ.1.1.2) (fun ρ => ρ.1.2.bind ρ.2) (push _ _ (Arr I (HDist K)) (push _ _ (HDist I) (push _ _ (fixed (Type v)) (push _ _ (fixed (Type u)) empty I) K) P) b) (HDist K) (by
    obtain ⟨j, aI, hI⟩ := exists_rep_hy I
    obtain ⟨r1, aK, hK⟩ := (rep_std j (Type v)).exists_rep K
    obtain ⟨r2, aP, hP⟩ := (rep_hDist (hI.reidx r1)).exists_rep P
    obtain ⟨r3, ab, hb⟩ := (rep_arr ((hI.reidx r1).reidx r2) (rep_hDist (hK.reidx r2))).exists_rep b
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r3.stage)) (((hI.reidx r1).reidx r2).reidx r3)) ((hK.reidx r2).reidx r3)) (hP.reidx r3)) hb) (rep_hDist ((hK.reidx r2).reidx r3)))

set_option maxHeartbeats 1500000 in
theorem rep_bindArr {j : Stage}
    {I : Obj.{u}} {aI : (i : Sample) → Type u} (hI : Rep j I aI)
    {K : Obj.{v}} {aK : (i : Sample) → Type v} (hK : Rep j K aK)
    {P : HDist I} {aP : (i : Sample) → FProb (aI i)} (hP : Rep j P aP)
    {b : Arr I (HDist K)} {ab : (i : Sample) → (aI i) → FProb (aK i)} (hb : Rep j b ab) :
    Rep j (bindArr P b) (fun i => (aP i).bind (ab i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hI) hK) hP) hb)
def bind (P : HDist I) (b : I → HDist K) : HDist K := bindArr P (opack b)

def prod (P : HDist I) (Q : HDist K) : HDist (ProdObj I K) :=
  Prog.read ((ρ : ((ρ : ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v))) × (FProb ρ.1.2))) × (FProb ρ.1.2)) (fun ρ => FProb (ρ.1.1.1.2 × ρ.1.1.2)) (fun ρ => ρ.1.2.prod ρ.2) (push _ _ (HDist K) (push _ _ (HDist I) (push _ _ (fixed (Type v)) (push _ _ (fixed (Type u)) empty I) K) P) Q) (HDist (ProdObj I K)) (by
    obtain ⟨j, aI, hI⟩ := exists_rep_hy I
    obtain ⟨r1, aK, hK⟩ := (rep_std j (Type v)).exists_rep K
    obtain ⟨r2, aP, hP⟩ := (rep_hDist (hI.reidx r1)).exists_rep P
    obtain ⟨r3, aQ, hQ⟩ := (rep_hDist (hK.reidx r2)).exists_rep Q
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r3.stage)) (((hI.reidx r1).reidx r2).reidx r3)) ((hK.reidx r2).reidx r3)) (hP.reidx r3)) hQ) (rep_hDist (rep_prod (((hI.reidx r1).reidx r2).reidx r3) ((hK.reidx r2).reidx r3))))

set_option maxHeartbeats 1500000 in
theorem rep_distProd {j : Stage}
    {I : Obj.{u}} {aI : (i : Sample) → Type u} (hI : Rep j I aI)
    {K : Obj.{v}} {aK : (i : Sample) → Type v} (hK : Rep j K aK)
    {P : HDist I} {aP : (i : Sample) → FProb (aI i)} (hP : Rep j P aP)
    {Q : HDist K} {aQ : (i : Sample) → FProb (aK i)} (hQ : Rep j Q aQ) :
    Rep j (prod P Q) (fun i => (aP i).prod (aQ i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hI) hK) hP) hQ)

@[simp] theorem measure_mk (m : HMeasure I) (h) : measure (mk m h) = m := by
  obtain ⟨j, aI, hI⟩ := exists_rep_hy I
  obtain ⟨r1, am, hm⟩ := (rep_hMeasure hI).exists_rep m
  obtain ⟨r2, _, ah⟩ := reindex_of_eventually (((rep_mass (hI.reidx r1) hm).eq_iff (po r1.stage)).mp h)
  exact (rep_measure ((hI.reidx r1).reidx r2) (rep_mk ((hI.reidx r1).reidx r2) (hm.reidx r2) h ah)).unique (hm.reidx r2)
end HDist
def heval (μ : HMeasure I) (f : I → (fixed Real)) : (fixed Real) :=
  eval μ (opackOn (HFinset.pred (supp μ)) f)

abbrev hsumOn (s : HFinset I) (f : I → (fixed Real)) : (fixed Real) := heval (count s) f

abbrev hsum [HFinite I] (f : I → (fixed Real)) : (fixed Real) := hsumOn (HFinset.univ I) f

abbrev hexpect (P : HDist I) (f : I → (fixed Real)) : (fixed Real) := heval (HDist.measure P) f

namespace HMeasure

abbrev SupportObj (μ : HMeasure I) := ISub (HFinset.pred (supp μ))

class SlimSupport (μ : HMeasure I) : Prop where
  test : Testable (SupportObj μ)

instance (priority := low) slim_of_testable (μ : HMeasure I) [Testable I] : SlimSupport μ :=
  ⟨inferInstance⟩

open Classical


def pad (m : HMeasure I) (g : Arr (SupportObj m) (fixed ℝ)) : Arr I (fixed ℝ) :=
  Prog.read ((ρ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (FMeasure ρ.2))) × ((Subtype (fun k => k ∈ ρ.2.supp)) → ℝ)) (fun ρ => ρ.1.1.2 → ℝ) (fun ρ => fun k => if w : k ∈ ρ.1.2.supp then ρ.2 ⟨k,w⟩ else 0) (push _ _ (Arr (SupportObj m) (fixed ℝ)) (push _ _ (HMeasure I) (push _ _ (fixed (Type u)) empty I) m) g) (Arr I (fixed ℝ)) (by
    obtain ⟨j, aI, hI⟩ := exists_rep_hy I
    obtain ⟨r1, am, hm⟩ := (rep_hMeasure hI).exists_rep m
    obtain ⟨r2, ag, hg⟩ := (rep_arr (rep_isubtype ((hI.reidx r1)) (HFinset.rep_pred (hI.reidx r1) (rep_supp (hI.reidx r1) hm))) (rep_std r1.stage ℝ)).exists_rep g
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r2.stage)) ((hI.reidx r1).reidx r2)) (hm.reidx r2)) hg) (rep_arr ((hI.reidx r1).reidx r2) (rep_std r2.stage ℝ)))

set_option maxHeartbeats 1500000 in
theorem rep_pad {j : Stage}
    {I : Obj.{u}} {aI : (i : Sample) → Type u} (hI : Rep j I aI)
    {m : HMeasure I} {am : (i : Sample) → FMeasure (aI i)} (hm : Rep j m am)
    {g : Arr (SupportObj m) (fixed ℝ)} {ag : (i : Sample) → (Subtype (fun k => k ∈ (am i).supp)) → ℝ} (hg : Rep j g ag) :
    Rep j (pad m g) (fun i => fun k => if w : k ∈ (am i).supp then (ag i) ⟨k,w⟩ else 0) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hI) hm) hg)

theorem pad_apply (m : HMeasure I) (g : Arr (SupportObj m) (fixed ℝ)) (k : I)
    (h : k ∈ HFinset.pred (supp m)) : pad m g k = g (isub k h) := by
  obtain ⟨j, aI, hI⟩ := exists_rep_hy I
  obtain ⟨r1, am, hm⟩ := (rep_hMeasure hI).exists_rep m
  obtain ⟨r2, ag, hg⟩ := (rep_arr (rep_isubtype ((hI.reidx r1)) (HFinset.rep_pred (hI.reidx r1) (rep_supp (hI.reidx r1) hm))) (rep_std r1.stage ℝ)).exists_rep g
  obtain ⟨r3, ak, hk⟩ := (((hI.reidx r1).reidx r2)).exists_rep k
  obtain ⟨r4, _, ah⟩ := reindex_of_eventually ((HFinset.rep_mem (((hI.reidx r1).reidx r2).reidx r3) (rep_supp (((hI.reidx r1).reidx r2).reidx r3) ((hm.reidx r2).reidx r3)) hk).mp (HFinset.mem_pred.mp h))
  have p := HFinset.rep_pred ((((hI.reidx r1).reidx r2).reidx r3).reidx r4) (rep_supp ((((hI.reidx r1).reidx r2).reidx r3).reidx r4) (((hm.reidx r2).reidx r3).reidx r4))
  apply ((rep_ieval ((((hI.reidx r1).reidx r2).reidx r3).reidx r4) (rep_std r4.stage ℝ) (rep_pad ((((hI.reidx r1).reidx r2).reidx r3).reidx r4) (((hm.reidx r2).reidx r3).reidx r4) ((hg.reidx r3).reidx r4)) (hk.reidx r4)).eq_iff
    (rep_ieval (rep_isubtype ((((hI.reidx r1).reidx r2).reidx r3).reidx r4) p) (rep_std r4.stage ℝ) ((hg.reidx r3).reidx r4) (rep_isub ((((hI.reidx r1).reidx r2).reidx r3).reidx r4) p (hk.reidx r4) h ah))).mpr
  exact Eventually.of_forall fun i => dite_eq_left (ah i)
theorem plot_ival {W : Probe} {A : W → Obj.{u}} {p : ∀ i, IPred (A i)}
    {x : ∀ i, ISub (p i)} (ha : Plot A) (hp : Plot p) (hx : Plot x) :
    Plot (fun i => ival (x i)) :=
  plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W) ha) hp) hx)

theorem legal_ival {p : IPred I} : Legal (fun i : ISub p => ival i) :=
  legal_fun fun W _ h => plot_ival (legal_auto I W) (legal_auto p W) h

theorem legal_subfun {p : IPred I} {A : Type v} {Y : Space} [Law A Y]
    {f : I → A} (hf : Legal f) : Legal (fun j : ISub p => f (ival j)) :=
  legal_fun fun _ _ h => hf.map (legal_ival.map h)

def padPack (μ : HMeasure I) (f : I → (fixed Real)) : (Arr I (fixed Real)) :=
  pad μ (ipack (fun j => f (ival j)))

theorem padPack_spec (μ : HMeasure I) [SlimSupport μ] {f : I → (fixed Real)} (hf : Legal f)
    (i : I) (hi : i ∈ supp μ) : padPack μ f i = f i := by
  have := SlimSupport.test (μ := μ)
  rw [padPack,pad_apply _ _ _ (HFinset.mem_pred.mpr hi),
    ipack_apply (legal_subfun hf), ival_isub]

end HMeasure

theorem Legal.on_supp (μ : HMeasure I) [SlimSupport μ] {f : I → (fixed Real)} (hf : Legal f) :
    ∃ a : (Arr I (fixed Real)), ∀ i ∈ supp μ, a i = f i :=
  ⟨_,padPack_spec μ hf⟩

theorem heval_eq_eval (μ : HMeasure I) {f : I → (fixed Real)} (a : (Arr I (fixed Real)))
    (ha : ∀ i ∈ supp μ, a i = f i) : heval μ f = eval μ a := by
  have aux {b : Arr I (fixed ℝ)} (e : ∀ k ∈ supp μ, b k = a k) : eval μ b = eval μ a := by
    obtain ⟨j, aI, hI⟩ := exists_rep_hy I
    obtain ⟨r1, am, hm⟩ := (rep_hMeasure hI).exists_rep μ
    obtain ⟨r2, af, hf⟩ := (rep_arr (hI.reidx r1) (rep_std r1.stage ℝ)).exists_rep a
    obtain ⟨r3, ag, hg⟩ := (rep_arr ((hI.reidx r1).reidx r2) (rep_std r2.stage ℝ)).exists_rep b
    have hi := (((hI.reidx r1).reidx r2).reidx r3)
    have hu := rep_supp (((hI.reidx r1).reidx r2).reidx r3) ((hm.reidx r2).reidx r3)
    apply ((rep_eval hi ((hm.reidx r2).reidx r3) hg).eq_iff (rep_eval hi ((hm.reidx r2).reidx r3) (hf.reidx r3))).mpr
    have h := tr_all _ _ (fun k => k ∈ supp μ → b k = a k)
      (fun i k => k ∈ (am (r2 (r3 i))).supp → ag i k = af (r3 i) k) hi (by
        intro k r a hk
        exact tr_arrow _ _ _ _ (HFinset.rep_mem (hi.reidx r) (hu.reidx r) hk)
          ((rep_ieval (hi.reidx r) (rep_std _ ℝ) (hg.reidx r) hk).eq_iff
            (rep_ieval (hi.reidx r) (rep_std _ ℝ) ((hf.reidx r3).reidx r) hk)))
    exact (h.mp e).mono fun _ he => FMeasure.congr _ he
  apply aux
  intro i hi
  rw [opackOn_spec ⟨a,fun _ h => ha _ (HFinset.mem_pred.mp h)⟩ i (HFinset.mem_pred.mpr hi),ha i hi]

theorem heval_arr (m : HMeasure I) (f : Arr I (fixed ℝ)) :
    heval m f = eval m f := heval_eq_eval m f (fun _ _ => rfl)

theorem rep_heval {j : Stage} {a : Sample → Type u} (hi : Rep j I a)
    {m : HMeasure I} {M : ∀ i, FMeasure (a i)} (hm : Rep j m M)
    (f : I → fixed ℝ) (F : ∀ i, a i → ℝ)
    (h : ∀ (k : I) (r : Reidx j) (x : ∀ i, a (r i)), Rep r.stage k x →
      Rep r.stage (f k) (fun i => F (r i) (x i))) :
    Rep j (heval m f) (fun i => (M i).eval (F i)) :=
  rep_eval hi hm (opackOn_rep _ _ _ _ _ _ hi (rep_std j ℝ) h _)

theorem plot_supp {W : Probe} {A : W → Obj.{u}} {m : ∀ i, HMeasure (A i)}
    (ha : Plot A) (hm : Plot m) : Plot (fun i => supp (m i)) :=
  plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W) ha) hm)

theorem plot_pred {W : Probe} {A : W → Obj.{u}} {s : ∀ i, HFinset (A i)}
    (ha : Plot A) (hs : Plot s) : Plot (fun i => HFinset.pred (s i)) :=
  plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W) ha) hs)

theorem plot_support {W : Probe} {A : W → Obj.{u}} {m : ∀ i, HMeasure (A i)}
    (ha : Plot A) (hm : Plot m) : Plot (fun i => SupportObj (m i)) :=
  plot_readType _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W) ha) (plot_pred ha (plot_supp ha hm)))

theorem plot_pad {W : Probe} {A : W → Obj.{u}} {m : ∀ i, HMeasure (A i)}
    {g : ∀ i, Arr (SupportObj (m i)) (fixed ℝ)} (ha : Plot A) (hm : Plot m) (hg : Plot g) :
    Plot (fun i => pad (m i) (g i)) :=
  plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W) ha) hm) hg)

theorem plot_eval {W : Probe} {A : W → Obj.{u}} {m : ∀ i, HMeasure (A i)}
    {f : ∀ i, Arr (A i) (fixed ℝ)} (ha : Plot A) (hm : Plot m) (hf : Plot f) :
    Plot (fun i => eval (m i) (f i)) :=
  plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W) ha) hm) hf)

theorem plot_heval {P : Probe} {K : P → Obj} {μ : ∀ i, HMeasure (K i)}
    [∀ i, SlimSupport (μ i)] {f : ∀ i, K i → (fixed Real)}
    (lK : Plot K) (lμ : Plot μ) (lf : Plot f) :
    Plot (fun i => heval (μ i) (f i)) := by
  rw [funext fun i => heval_eq_eval _ _ (padPack_spec (μ i) (lf.legal i))]
  have : ∀ i, Testable (SupportObj (μ i)) := fun _ => SlimSupport.test
  refine plot_eval lK lμ (plot_pad lK lμ (plot_ipack (plot_support lK lμ) (legal_auto (fixed ℝ) P) ?_))
  exact plot_fun fun W r x hx => (lf.reindex r).app
    (plot_ival (lK.reindex r) ((plot_pred lK (plot_supp lK lμ)).reindex r) hx)


theorem legalK {X : Type u} {Y : Type v} {U V : Space} [Law X U] [Law Y V] [AllLegal Y]
    (y : Y) : Legal (fun _ : X => y) := legal_fun fun W _ _ => legal_auto y W

theorem legalR₂ {f g : I → fixed ℝ} (b : ℝ → ℝ → ℝ) (hf : Legal f) (hg : Legal g) :
    Legal (fun k => Lift.map₂ b (f k) (g k)) :=
  legal_fun fun _ _ h => Lift.plot_map₂ b (hf.map h) (hg.map h)

theorem legalR_sq {f : I → fixed ℝ} (hf : Legal f) : Legal (fun k => f k ^ 2) :=
  legal_fun fun _ _ h => Lift.plot_map (fun x : ℝ => x ^ 2) (hf.map h)

section
variable (μ : HMeasure I)

theorem heval_const (c : fixed ℝ) : heval μ (fun _ => c) = mass μ * c := by
  obtain ⟨j, aI, hI⟩ := exists_rep_hy I
  obtain ⟨r1, am, hm⟩ := (rep_hMeasure hI).exists_rep μ
  obtain ⟨r2, ac, hc⟩ := (rep_std r1.stage ℝ).exists_rep c
  have hI := ((hI.reidx r1).reidx r2)
  have hm := (hm.reidx r2)
  apply ((rep_heval hI hm (fun _ => c) (fun i _ => ac i) (fun _ r _ _ => hc.reidx r)).eq_iff
    (pm (rep_mass hI hm) hc)).mpr
  exact Eventually.of_forall fun _ => FMeasure.eval_const _ _
@[simp] theorem heval_one : heval μ (fun _ => 1) = mass μ := by rw [heval_const,mul_one]

@[simp] theorem heval_zero : heval μ (fun _ => 0) = 0 := by rw [heval_const,mul_zero]

theorem hexpect_const (P : HDist I) (c : (fixed Real)) : hexpect P (fun _ => c) = c := by
  rw [hexpect,heval_const,HDist.mass_eq,one_mul]

section
variable [SlimSupport μ] {f g : I → (fixed Real)}

theorem heval_mono_on (hf : Legal f) (hg : Legal g) :
    (∀ i ∈ supp μ, f i ≤ g i) → heval μ f ≤ heval μ g := by
  obtain ⟨a,ha⟩ := hf.on_supp μ
  obtain ⟨b,hb⟩ := hg.on_supp μ
  rw [heval_eq_eval _ a ha,heval_eq_eval _ b hb]
  intro h
  have t : ∀ i ∈ supp μ, a i ≤ b i := by
    intro i hi
    rw [ha i hi, hb i hi]
    exact h i hi
  obtain ⟨j, aI, hI⟩ := exists_rep_hy I
  obtain ⟨r1, am, hm⟩ := (rep_hMeasure hI).exists_rep μ
  obtain ⟨r2, af, hf⟩ := (rep_arr (hI.reidx r1) (rep_std r1.stage ℝ)).exists_rep a
  obtain ⟨r3, ag, hg⟩ := (rep_arr ((hI.reidx r1).reidx r2) (rep_std r2.stage ℝ)).exists_rep b
  have hI := (((hI.reidx r1).reidx r2).reidx r3)
  have hm := ((hm.reidx r2).reidx r3)
  have hf := (hf.reidx r3)
  apply (ple (rep_eval hI hm hf) (rep_eval hI hm hg)).mpr
  have hsup := rep_supp hI hm
  have v := tr_all _ _ (fun k => k ∈ supp μ → a k ≤ b k)
    (fun i k => k ∈ (am (r2 (r3 i))).supp → af (r3 i) k ≤ ag i k) hI (by
      intro k r x hx
      exact tr_arrow _ _ _ _ (HFinset.rep_mem (hI.reidx r) (hsup.reidx r) hx)
        (ple (rep_ieval (hI.reidx r) (rep_std _ ℝ) (hf.reidx r) hx)
          (rep_ieval (hI.reidx r) (rep_std _ ℝ) (hg.reidx r) hx)))
  exact (v.mp t).mono fun _ e => FMeasure.mono_on _ e

theorem heval_mono (hf : Legal f) (hg : Legal g) (h : ∀ i, f i ≤ g i) :
    heval μ f ≤ heval μ g := heval_mono_on μ hf hg fun i _ => h i

theorem heval_congr (hf : Legal f) (hg : Legal g) (h : ∀ i ∈ supp μ, f i = g i) :
    heval μ f = heval μ g :=
  (heval_mono_on μ hf hg fun i hi => (h i hi).le).antisymm
    (heval_mono_on μ hg hf fun i hi => (h i hi).ge)

theorem heval_add (hf : Legal f) (hg : Legal g) :
    heval μ (fun i => f i + g i) = heval μ f + heval μ g := by
  obtain ⟨a,ha⟩ := hf.on_supp μ
  obtain ⟨b,hb⟩ := hg.on_supp μ
  rw [← heval_congr μ (f:=fun i => a i + b i) (g:=fun i => f i + g i)
    (legalR₂ (· + ·) (legal_ieval_const a) (legal_ieval_const b)) (legalR₂ (· + ·) hf hg)
    (fun i hi => by rw [ha i hi,hb i hi]), heval_eq_eval _ a ha, heval_eq_eval _ b hb]
  obtain ⟨j, aI, hI⟩ := exists_rep_hy I
  obtain ⟨r1, am, hm⟩ := (rep_hMeasure hI).exists_rep μ
  obtain ⟨r2, af, hf⟩ := (rep_arr (hI.reidx r1) (rep_std r1.stage ℝ)).exists_rep a
  obtain ⟨r3, ag, hg⟩ := (rep_arr ((hI.reidx r1).reidx r2) (rep_std r2.stage ℝ)).exists_rep b
  have hI := (((hI.reidx r1).reidx r2).reidx r3)
  have hm := ((hm.reidx r2).reidx r3)
  have hf := (hf.reidx r3)
  have u := rep_heval hI hm (fun k => a k + b k) (fun i k => af (r3 i) k + ag i k)
    (fun _ r _ hx => pa (rep_ieval (hI.reidx r) (rep_std _ ℝ) (hf.reidx r) hx)
      (rep_ieval (hI.reidx r) (rep_std _ ℝ) (hg.reidx r) hx))
  exact (u.eq_iff (pa (rep_eval hI hm hf) (rep_eval hI hm hg))).mpr
    (Eventually.of_forall fun _ => FMeasure.eval_add _ _ _)

theorem heval_sub (hf : Legal f) (hg : Legal g) :
    heval μ (fun i => f i - g i) = heval μ f - heval μ g := by
  rw [eq_sub_iff_add_eq, ← heval_add μ (f:=fun i => f i - g i) (legalR₂ (· - ·) hf hg) hg]
  simp

theorem heval_mul (c : fixed ℝ) (hf : Legal f) :
    heval μ (fun i => c * f i) = c * heval μ f := by
  obtain ⟨a,ha⟩ := hf.on_supp μ
  rw [← heval_congr μ (f:=fun i => c * a i) (g:=fun i => c * f i)
    (legalR₂ (· * ·) (legalK c) (legal_ieval_const a)) (legalR₂ (· * ·) (legalK c) hf)
    (fun i hi => by rw [ha i hi]), heval_eq_eval _ a ha]
  obtain ⟨j, aI, hI⟩ := exists_rep_hy I
  obtain ⟨r1, am, hm⟩ := (rep_hMeasure hI).exists_rep μ
  obtain ⟨r2, af, hf⟩ := (rep_arr (hI.reidx r1) (rep_std r1.stage ℝ)).exists_rep a
  obtain ⟨r3, ac, hc⟩ := (rep_std r2.stage ℝ).exists_rep c
  have hI := (((hI.reidx r1).reidx r2).reidx r3)
  have hm := ((hm.reidx r2).reidx r3)
  have hf := (hf.reidx r3)
  have u := rep_heval hI hm (fun k => c * a k) (fun i k => ac i * af (r3 i) k)
    (fun _ r _ hx => pm (hc.reidx r) (rep_ieval (hI.reidx r) (rep_std _ ℝ) (hf.reidx r) hx))
  exact (u.eq_iff (pm hc (rep_eval hI hm hf))).mpr
    (Eventually.of_forall fun _ => FMeasure.eval_mul _ _ _)

theorem heval_cs (hf : Legal f) (hg : Legal g) :
    heval μ (fun i => f i * g i) ^ 2 ≤
      heval μ (fun i => f i ^ 2) * heval μ (fun i => g i ^ 2) := by
  obtain ⟨a,ha⟩ := hf.on_supp μ
  obtain ⟨b,hb⟩ := hg.on_supp μ
  have la := legal_ieval_const a
  have lb := legal_ieval_const b
  rw [← heval_congr μ (f:=fun i => a i * b i) (g:=fun i => f i * g i)
      (legalR₂ (· * ·) la lb) (legalR₂ (· * ·) hf hg) (fun i hi => by rw [ha i hi,hb i hi]),
    ← heval_congr μ (legalR_sq la) (legalR_sq hf) (fun i hi => by rw [ha i hi]),
    ← heval_congr μ (legalR_sq lb) (legalR_sq hg) (fun i hi => by rw [hb i hi])]
  obtain ⟨j, aI, hI⟩ := exists_rep_hy I
  obtain ⟨r1, am, hm⟩ := (rep_hMeasure hI).exists_rep μ
  obtain ⟨r2, af, hf⟩ := (rep_arr (hI.reidx r1) (rep_std r1.stage ℝ)).exists_rep a
  obtain ⟨r3, ag, hg⟩ := (rep_arr ((hI.reidx r1).reidx r2) (rep_std r2.stage ℝ)).exists_rep b
  have hI := (((hI.reidx r1).reidx r2).reidx r3)
  have hm := ((hm.reidx r2).reidx r3)
  have hf := (hf.reidx r3)
  have u := rep_heval hI hm (fun k => a k * b k) (fun i k => af (r3 i) k * ag i k)
    (fun _ r _ hx => pm (rep_ieval (hI.reidx r) (rep_std _ ℝ) (hf.reidx r) hx)
      (rep_ieval (hI.reidx r) (rep_std _ ℝ) (hg.reidx r) hx))
  have v := rep_heval hI hm (fun k => a k ^ 2) (fun i k => af (r3 i) k ^ 2)
    (fun _ r _ hx => pnp 2 (rep_ieval (hI.reidx r) (rep_std _ ℝ) (hf.reidx r) hx))
  have w := rep_heval hI hm (fun k => b k ^ 2) (fun i k => ag i k ^ 2)
    (fun _ r _ hx => pnp 2 (rep_ieval (hI.reidx r) (rep_std _ ℝ) (hg.reidx r) hx))
  exact (ple (pnp 2 u) (pm v w)).mpr (Eventually.of_forall fun _ => FMeasure.cs _ _ _)
end
end


variable {K : Obj.{v}}

section
variable [Testable I] {f : I → fixed ℝ} (m : HMeasure I)

theorem heval_dirac (i : I) (hf : Legal f) : heval (dirac i) f = f i := by
  obtain ⟨f,rfl⟩ := hf.internal
  rw [heval_arr]
  obtain ⟨j, aI, hI⟩ := exists_rep_hy I
  obtain ⟨r1, ak, hk⟩ := hI.exists_rep i
  obtain ⟨r2, af, hf⟩ := (rep_arr (hI.reidx r1) (rep_std r1.stage ℝ)).exists_rep f
  have hI := ((hI.reidx r1).reidx r2)
  have hk := (hk.reidx r2)
  exact (rep_eval hI (rep_dirac hI hk) hf).unique (rep_ieval hI (rep_std _ ℝ) hf hk)

theorem heval_normalize (h) (hf : Legal f) :
    hexpect (normalize m h) f = heval m f / mass m := by
  obtain ⟨f,rfl⟩ := hf.internal
  rw [hexpect,heval_arr,heval_arr]
  obtain ⟨j, aI, hI⟩ := exists_rep_hy I
  obtain ⟨r1, am, hm⟩ := (rep_hMeasure hI).exists_rep m
  obtain ⟨r2, af, hf⟩ := (rep_arr (hI.reidx r1) (rep_std r1.stage ℝ)).exists_rep f
  obtain ⟨r3, _, ah⟩ := reindex_of_eventually ((plt (pz r2.stage) (rep_mass ((hI.reidx r1).reidx r2) (hm.reidx r2))).mp h)
  have hI := (((hI.reidx r1).reidx r2).reidx r3)
  have hm := ((hm.reidx r2).reidx r3)
  have hf := (hf.reidx r3)
  apply ((rep_eval hI (HDist.rep_measure hI (rep_normalize hI hm h ah)) hf).eq_iff
    (pd (rep_eval hI hm hf) (rep_mass hI hm))).mpr
  exact Eventually.of_forall fun i => FMeasure.eval_normalize _ (ah i) _

variable [Testable K] {k : K → fixed ℝ}

theorem heval_map {g : I → K} (hg : Legal g) (hk : Legal k) :
    heval (HMeasure.map m g) k = heval m (fun i => k (g i)) := by
  obtain ⟨g,rfl⟩ := hg.internal
  obtain ⟨k,rfl⟩ := hk.internal
  rw [heval_arr,HMeasure.map,opack_arr]
  obtain ⟨j, aI, hI⟩ := exists_rep_hy I
  obtain ⟨r1, aK, hK⟩ := (rep_std j (Type v)).exists_rep K
  obtain ⟨r2, am, hm⟩ := (rep_hMeasure (hI.reidx r1)).exists_rep m
  obtain ⟨r3, ag, hg⟩ := (rep_arr ((hI.reidx r1).reidx r2) (hK.reidx r2)).exists_rep g
  obtain ⟨r4, ak, hk⟩ := (rep_arr ((hK.reidx r2).reidx r3) (rep_std r3.stage ℝ)).exists_rep k
  have hI := ((((hI.reidx r1).reidx r2).reidx r3).reidx r4)
  have hK := (((hK.reidx r2).reidx r3).reidx r4)
  have hm := ((hm.reidx r3).reidx r4)
  have hg := (hg.reidx r4)
  apply (rep_eval hK (rep_mapArr hI hK hm hg) hk).unique
  exact rep_heval hI hm _ (fun i x => ak i (ag (r4 i) x))
    (fun _ r _ hx => rep_ieval (hK.reidx r) (rep_std _ ℝ) (hk.reidx r)
      (rep_ieval (hI.reidx r) (hK.reidx r) (hg.reidx r) hx))

theorem heval_bind {ν : I → HMeasure K} (hν : Legal ν) (hk : Legal k) :
    heval (bind m ν) k = heval m (fun i => heval (ν i) k) := by
  obtain ⟨b,rfl⟩ := hν.internal
  obtain ⟨k,rfl⟩ := hk.internal
  simp only [heval_arr,HMeasure.bind,opack_arr]
  obtain ⟨j, aI, hI⟩ := exists_rep_hy I
  obtain ⟨r1, aK, hK⟩ := (rep_std j (Type v)).exists_rep K
  obtain ⟨r2, am, hm⟩ := (rep_hMeasure (hI.reidx r1)).exists_rep m
  obtain ⟨r3, ab, hb⟩ := (rep_arr ((hI.reidx r1).reidx r2) (rep_hMeasure (hK.reidx r2))).exists_rep b
  obtain ⟨r4, ak, hk⟩ := (rep_arr ((hK.reidx r2).reidx r3) (rep_std r3.stage ℝ)).exists_rep k
  have hI := ((((hI.reidx r1).reidx r2).reidx r3).reidx r4)
  have hK := (((hK.reidx r2).reidx r3).reidx r4)
  have hm := ((hm.reidx r3).reidx r4)
  have hb := (hb.reidx r4)
  apply (rep_eval hK (rep_bindArr hI hK hm hb) hk).unique
  exact rep_heval hI hm _ (fun i x => (ab (r4 i) x).eval (ak i))
    (fun _ r _ hx => rep_eval (hK.reidx r)
      (rep_ieval (hI.reidx r) (rep_hMeasure (hK.reidx r)) (hb.reidx r) hx) (hk.reidx r))
end

private theorem supp_product {A : Type u} {B : Type v} (μ : FMeasure A) (ν : FMeasure B) :
    (μ.prod ν).supp = μ.supp ×ˢ ν.supp := by
  classical
  ext ⟨i,j⟩
  rw [Finset.mem_product,FMeasure.mem_supp_iff,FMeasure.mem_supp_iff,FMeasure.mem_supp_iff,
    ← mul_ne_zero_iff]
  refine iff_of_eq (congrArg (· ≠ (0 : ℝ)) ?_)
  rw [FMeasure.weight,FMeasure.eval_prod, ← μ.spike]
  congr 1; funext x
  by_cases h : i = x
  · subst x; simp [FMeasure.weight]
  · simp [h]

theorem HMeasure.supp_prod (m : HMeasure I) (n : HMeasure K) :
    supp (prod m n) = HFinset.product (supp m) (supp n) := by
  obtain ⟨j, aI, hI⟩ := exists_rep_hy I
  obtain ⟨r1, aK, hK⟩ := (rep_std j (Type v)).exists_rep K
  obtain ⟨r2, am, hm⟩ := (rep_hMeasure (hI.reidx r1)).exists_rep m
  obtain ⟨r3, an, hn⟩ := (rep_hMeasure (hK.reidx r2)).exists_rep n
  have hI := (((hI.reidx r1).reidx r2).reidx r3)
  have hK := ((hK.reidx r2).reidx r3)
  have hm := (hm.reidx r3)
  exact ((rep_supp (rep_prod hI hK) (rep_measureProd hI hK hm hn)).eq_iff
    (HFinset.rep_product hI hK (rep_supp hI hm) (rep_supp hK hn))).mpr
      (Eventually.of_forall fun _ => supp_product _ _)

theorem HMeasure.prod_mem {m : HMeasure I} {n : HMeasure K} {k : I} {l : K}
    (hi : k ∈ supp m) (hj : l ∈ supp n) : ipair k l ∈ supp (prod m n) := by
  rw [supp_prod]
  obtain ⟨j, aI, hI⟩ := exists_rep_hy I
  obtain ⟨r1, aK, hK⟩ := (rep_std j (Type v)).exists_rep K
  obtain ⟨r2, am, hm⟩ := (rep_hMeasure (hI.reidx r1)).exists_rep m
  obtain ⟨r3, an, hn⟩ := (rep_hMeasure (hK.reidx r2)).exists_rep n
  obtain ⟨r4, ak, hk⟩ := ((((hI.reidx r1).reidx r2).reidx r3)).exists_rep k
  obtain ⟨r5, al, hl⟩ := ((((hK.reidx r2).reidx r3).reidx r4)).exists_rep l
  have hI := (((((hI.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5)
  have hK := ((((hK.reidx r2).reidx r3).reidx r4).reidx r5)
  have hm := (((hm.reidx r3).reidx r4).reidx r5)
  have hn := ((hn.reidx r4).reidx r5)
  have hk := (hk.reidx r5)
  have s := rep_supp hI hm
  have t := rep_supp hK hn
  apply (HFinset.rep_mem (rep_prod hI hK) (HFinset.rep_product hI hK s t) (rep_ipair hI hK hk hl)).mpr
  exact (((HFinset.rep_mem hI s hk).mp hi).and ((HFinset.rep_mem hK t hl).mp hj)).mono
    fun _ h => Finset.mem_product.mpr h

theorem hcard_prod (I : Obj.{u}) (K : Obj.{v}) :
    hcard (ProdObj I K) = hcard I * hcard K := by
  obtain ⟨_,_,_,h,g⟩ := pair_rep_hy I K
  exact ((rep_hcard (rep_prod h g)).eq_iff (pm (rep_hcard h) (rep_hcard g))).mpr
    (Eventually.of_forall fun _ => Nat.card_prod _ _)

theorem HFinset.card_product (s : HFinset I) (t : HFinset K) :
    HFinset.card (HFinset.product s t) = HFinset.card s * HFinset.card t := by
  obtain ⟨j, aI, hI⟩ := exists_rep_hy I
  obtain ⟨r1, aK, hK⟩ := (rep_std j (Type v)).exists_rep K
  obtain ⟨r2, as, hs⟩ := (rep_hFinset (hI.reidx r1)).exists_rep s
  obtain ⟨r3, aT, ht⟩ := (rep_hFinset (hK.reidx r2)).exists_rep t
  have hI := (((hI.reidx r1).reidx r2).reidx r3)
  have hK := ((hK.reidx r2).reidx r3)
  have hs := (hs.reidx r3)
  exact ((HFinset.rep_card (rep_prod hI hK) (HFinset.rep_product hI hK hs ht)).eq_iff
    (pm (HFinset.rep_card hI hs) (HFinset.rep_card hK ht))).mpr
      (Eventually.of_forall fun _ => Finset.card_product _ _)

instance slim_prod (m : HMeasure I) (n : HMeasure K) [SlimSupport m] [SlimSupport n] :
    SlimSupport (prod m n) := by
  have : Testable (SupportObj m) := SlimSupport.test
  have : Testable (SupportObj n) := SlimSupport.test
  refine ⟨inferInstance,?_⟩
  have h : hcard (SupportObj (prod m n)) = hcard (ProdObj (SupportObj m) (SupportObj n)) := by
    unfold SupportObj
    rw [supp_prod,HFinset.hcard_sub,HFinset.card_product,hcard_prod,HFinset.hcard_sub,HFinset.hcard_sub]
  rw [h]
  exact Testable.card


variable {K : Obj.{v}}

theorem legal_ipair : Legal (fun i : I => fun k : K => ipair i k) :=
  legal_fun fun _ _ hi => plot_fun fun W r _ hk => plot_read _ _ _
    (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W)
      (legal_auto I W)) (legal_auto K W)) (hi.reindex r)) hk)

theorem legal_ifst : Legal (fun z : ProdObj I K => ifst z) :=
  legal_fun fun W _ hz => plot_read _ _ _ (plot_push _ _ (plot_push _ _
    (plot_push _ _ (legal_auto empty W) (legal_auto I W)) (legal_auto K W)) hz)

theorem legal_isnd : Legal (fun z : ProdObj I K => isnd z) :=
  legal_fun fun W _ hz => plot_read _ _ _ (plot_push _ _ (plot_push _ _
    (plot_push _ _ (legal_auto empty W) (legal_auto I W)) (legal_auto K W)) hz)

theorem Legal.uncurryPair {A : Type w} {Y : Space} [Law A Y]
    {f : I → K → A} (hf : Legal f) : Legal (fun z => f (ifst z) (isnd z)) :=
  legal_fun fun _ _ h => (hf.map (legal_ifst.map h)).app (legal_isnd.map h)

theorem Legal.curryPair {A : Type w} {Y : Space} [Law A Y]
    {f : ProdObj I K → A} (hf : Legal f) : Legal (fun i k => f (ipair i k)) :=
  legal_fun fun _ _ h => plot_fun fun _ r _ hk => hf.map ((legal_ipair.map (h.reindex r)).app hk)

theorem Legal.flipPair {A : Type w} {Y : Space} [Law A Y]
    {f : I → K → A} (hf : Legal f) : Legal (fun k i => f i k) :=
  legal_fun fun _ _ hk => plot_fun fun _ r _ hi => (hf.map hi).app (hk.reindex r)

theorem Legal.innerEval (n : HMeasure K) [SlimSupport n]
    {f : I → K → fixed ℝ} (hf : Legal f) : Legal (fun i => heval n (f i)) :=
  legal_fun fun W _ h => plot_heval (legal_auto K W) (legal_auto n W) (hf.map h)

private theorem eval_both (m : HMeasure I) (n : HMeasure K) (a : Arr (ProdObj I K) (fixed ℝ)) :
    eval (prod m n) a = heval m (fun i => heval n (fun k => a (ipair i k))) ∧
    eval (prod m n) a = heval n (fun k => heval m (fun i => a (ipair i k))) := by
  obtain ⟨j, aI, hI⟩ := exists_rep_hy I
  obtain ⟨r1, aK, hK⟩ := (rep_std j (Type v)).exists_rep K
  obtain ⟨r2, am, hm⟩ := (rep_hMeasure (hI.reidx r1)).exists_rep m
  obtain ⟨r3, an, hn⟩ := (rep_hMeasure (hK.reidx r2)).exists_rep n
  obtain ⟨r4, aa, ha⟩ := (rep_arr (rep_prod (((hI.reidx r1).reidx r2).reidx r3) ((hK.reidx r2).reidx r3)) (rep_std r3.stage ℝ)).exists_rep a
  have hI := ((((hI.reidx r1).reidx r2).reidx r3).reidx r4)
  have hK := (((hK.reidx r2).reidx r3).reidx r4)
  have hm := ((hm.reidx r3).reidx r4)
  have hn := (hn.reidx r4)
  have e := rep_eval (rep_prod hI hK) (rep_measureProd hI hK hm hn) ha
  constructor
  · apply e.unique
    refine rep_heval hI hm _ (fun i x => (an (r4 i)).eval (fun y => aa i (x,y))) ?_
    intro x r X hx
    refine rep_heval (hK.reidx r) (hn.reidx r) _ (fun i y => aa (r i) (X i,y)) ?_
    intro y s Y hy
    have u := (hI.reidx r).reidx s
    have v := (hK.reidx r).reidx s
    exact rep_ieval (rep_prod u v) (rep_std _ ℝ) ((ha.reidx r).reidx s) (rep_ipair u v (hx.reidx s) hy)
  · have l := rep_heval hK hn (fun k => heval m (fun i => a (ipair i k)))
      (fun i y => (am (r3 (r4 i))).eval (fun x => aa i (x,y))) (by
        intro y r Y hy
        refine rep_heval (hI.reidx r) (hm.reidx r) _ (fun i x => aa (r i) (x,Y i)) ?_
        intro x s X hx
        have u := (hI.reidx r).reidx s
        have v := (hK.reidx r).reidx s
        exact rep_ieval (rep_prod u v) (rep_std _ ℝ) ((ha.reidx r).reidx s) (rep_ipair u v hx (hy.reidx s)))
    exact (e.eq_iff l).mpr (Eventually.of_forall fun i =>
      FMeasure.eval_comm _ _ (fun x y => aa i (x,y)))

theorem heval_prod (μ : HMeasure I) (ν : HMeasure K) [SlimSupport μ] [SlimSupport ν]
    {f : ProdObj I K → fixed ℝ} (hf : Legal f) :
    heval (prod μ ν) f = heval μ (fun i => heval ν (fun k => f (ipair i k))) := by
  obtain ⟨a,ha⟩ := hf.on_supp (prod μ ν)
  have la := (legal_ieval_const a).curryPair
  have l := hf.curryPair
  rw [heval_eq_eval _ a ha,(eval_both μ ν a).1]
  exact heval_congr μ (la.innerEval ν) (l.innerEval ν) fun i hi =>
    heval_congr ν (la.app (legal_auto i)) (l.app (legal_auto i)) (fun _ hj => ha _ (prod_mem hi hj))

theorem Legal.internal_pair [Testable (ProdObj I K)] {L : Obj}
    {f : I → K → L} (hf : Legal f) :
    ∃ g : Arr (ProdObj I K) L, f = fun i j => g (ipair i j) := by
  obtain ⟨g,h⟩ := hf.uncurryPair.internal
  exact ⟨g,by rw [← h]; simp⟩

theorem heval_comm (μ : HMeasure I) (ν : HMeasure K) [SlimSupport μ] [SlimSupport ν]
    {f : I → K → fixed ℝ} (hf : Legal f) :
    heval μ (fun i => heval ν (f i)) = heval ν (fun k => heval μ (fun i => f i k)) := by
  obtain ⟨a,ha⟩ := hf.uncurryPair.on_supp (prod μ ν)
  have h i k (hi : i ∈ supp μ) (hj : k ∈ supp ν) : a (ipair i k) = f i k :=
    by simpa using ha _ (prod_mem hi hj)
  have l := (legal_ieval_const a).curryPair
  have e := eval_both μ ν a
  refine Eq.trans ?_ ((e.1.symm.trans e.2).trans ?_)
  · exact heval_congr μ (hf.innerEval ν) (l.innerEval ν) fun i hi =>
      heval_congr ν (hf.app (legal_auto i)) (l.app (legal_auto i)) (fun k hk => (h i k hi hk).symm)
  · exact heval_congr ν (l.flipPair.innerEval μ) (hf.flipPair.innerEval μ) fun k hk =>
      heval_congr μ (l.flipPair.app (legal_auto k)) (hf.flipPair.app (legal_auto k)) (fun i hi => h i k hi hk)


end OAI.NumberTheory.RankCircuits.NSA
end
end

