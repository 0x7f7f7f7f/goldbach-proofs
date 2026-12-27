import Conjectures.Bsd.ClosureErVerbatimHxArchiveW28P757Part1Reserve.V002
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Algebra.Polynomial.Derivative

/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
-/
/- Selected scale lemmas follow Cut2Scale and Cut2Testable at 76a0e5de.
   All operations use the pinned model and the six planned providers. -/

-- OAI.NumberTheory.RankCircuits.Trop.Expand
namespace OAI.NumberTheory.RankCircuits.Tropic.Expand

section

variable (k : Kit) (x y z t r v : k.K)

theorem insOne : 1*x = x := one_mul _
theorem insNil : x*1 = x := mul_one _
theorem insSwap (h : x*t = v) : x*(y*t) = y*v := by rw [← h, mul_left_comm]
theorem insComm : x*y = y*x := mul_comm _ _

theorem root (h : x*y = z) (g : x*y = v) : z = v := h.symm.trans g

theorem add (h : x+y = z) (hx : x*t = r) (hy : y*t = v) :
    r+v = z*t := by rw [← hx, ← hy, ← h, add_mul]

theorem sub (h : z+y = x) (hx : x*t = r) (hy : y*t = v) :
    z*t+v = r := by rw [← hx, ← hy, ← h, add_mul]

theorem mul (h : x*y = z) (hy : y*t = r) (hx : x*r = v) :
    z*t = v := by rw [← h, mul_assoc, hy, hx]

theorem scale (n m : Nat) (h : n • z = m • x) (hx : x*t = v) :
    n • (z*t) = m • v := by
  simp only [nsmul_eq_mul] at *
  rw [← mul_assoc, h, mul_assoc, hx]

end

end OAI.NumberTheory.RankCircuits.Tropic.Expand

-- OAI.NumberTheory.RankCircuits.Trop
section

namespace OAI.NumberTheory.RankCircuits.Growth

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {g x y z w : K}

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


theorem Much.mul_bounded (h : Much g x 1) (j : Grow g y 1) : Much g (x*y) 1 :=
  fun e => h (e.trans (by simpa only [mul_one] using (Grow.refl x).mul j))

theorem AlmostLE.of_le (h : x ≤ y) : AlmostLE g x y := by
  unfold AlmostLE
  rw [max_eq_right (sub_nonpos.mpr h)]
  exact fun b => one_ne_zero b.eq_zero

theorem AlmostLE.refl (x : K) : AlmostLE g x x := .of_le le_rfl

theorem almost_shift {a b c d : K} (h : AlmostLE g a b) (j : AlmostLE g c d)
    (e : x - y = (a - b) + (c - d)) : AlmostLE g x y := by
  apply Grow.trans_much _ (Much.add h j)
  apply Grow.of_abs_le
  have u := le_max_right (a-b) (0:K)
  have v := le_max_right (c-d) (0:K)
  rw [abs_of_nonneg (le_max_right ..),abs_of_nonneg (add_nonneg u v),e]
  exact max_le (add_le_add (le_max_left ..) (le_max_left ..)) (add_nonneg u v)

theorem AlmostLE.trans (h : AlmostLE g x y) (j : AlmostLE g y z) : AlmostLE g x z :=
  almost_shift h j (by ring)

theorem AlmostLE.antisymm (h : AlmostLE g x y) (j : AlmostLE g y x) : AlmostEq g x y := by
  rcases le_total x y with e|e
  · unfold AlmostLE at j
    rw [max_eq_left (sub_nonneg.mpr e)] at j
    exact Grow.trans_much (Grow.of_abs_le (abs_sub_comm x y).le) j
  · unfold AlmostLE at h
    rwa [max_eq_left (sub_nonneg.mpr e)] at h

theorem AlmostEq.refl (x : K) : AlmostEq g x x :=
  AlmostLE.antisymm (.refl x) (.refl x)

theorem AlmostEq.symm (h : AlmostEq g x y) : AlmostEq g y x :=
  Grow.trans_much (Grow.of_abs_le (abs_sub_comm y x).le) h

theorem AlmostEq.trans (h : AlmostEq g x y) (j : AlmostEq g y z) : AlmostEq g x z := by
  unfold AlmostEq
  rw [← sub_add_sub_cancel x y z]
  exact Much.add h j

theorem AlmostEq.le (h : AlmostEq g x y) : AlmostLE g x y := by
  rcases le_total x y with e|e
  · exact .of_le e
  · unfold AlmostLE
    rwa [max_eq_left (sub_nonneg.mpr e)]

theorem AlmostLE.add (h : AlmostLE g x y) (j : AlmostLE g z w) : AlmostLE g (x+z) (y+w) :=
  almost_shift h j (by ring)

theorem AlmostEq.add (h : AlmostEq g x y) (j : AlmostEq g z w) : AlmostEq g (x+z) (y+w) :=
  (h.le.add j.le).antisymm (h.symm.le.add j.symm.le)

theorem AlmostLE.mul_right_nonneg (h : AlmostLE g x y) (p : 0 ≤ z) (b : Grow g z 1) :
    AlmostLE g (x*z) (y*z) := by
  unfold AlmostLE
  rw [← sub_mul, ← zero_mul z, ← max_mul_of_nonneg _ _ p]
  exact Much.mul_bounded h b

theorem AlmostLE.mul_left_nonneg (h : AlmostLE g x y) (p : 0 ≤ z) (b : Grow g z 1) :
    AlmostLE g (z*x) (z*y) := by rw [mul_comm z, mul_comm z]; exact h.mul_right_nonneg p b

theorem AlmostEq.mul_right (h : AlmostEq g x y) (b : Grow g z 1) : AlmostEq g (x*z) (y*z) := by
  unfold AlmostEq
  rw [← sub_mul]
  exact Much.mul_bounded h b

theorem AlmostEq.mul_left (h : AlmostEq g x y) (b : Grow g z 1) : AlmostEq g (z*x) (z*y) :=
  by rw [mul_comm z, mul_comm z]; exact h.mul_right b

theorem AlmostEq.mul (h : AlmostEq g x y) (j : AlmostEq g z w) (a : Grow g x 1) (b : Grow g z 1) :
    AlmostEq g (x*z) (y*w) :=
  (h.mul_right b).trans (j.mul_left (by simpa using (Much.grow h.symm).add a))

theorem AlmostEq.pow (h : AlmostEq g x y) (a : Grow g x 1) (n : ℕ) :
    AlmostEq g (x^n) (y^n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact .refl _
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul h (by simpa using a.pow n) a

scoped instance : Trans (Grow g) (Grow g) (Grow g) := ⟨Grow.trans⟩
scoped instance : Trans (Grow g) (Much g) (Much g) := ⟨Grow.trans_much⟩
scoped instance : Trans (Much g) (Grow g) (Much g) := ⟨Much.trans_grow⟩
scoped instance : Trans (Much g) (Much g) (Much g) := ⟨Much.trans⟩

scoped instance : Trans (AlmostLE g) (AlmostLE g) (AlmostLE g) := ⟨AlmostLE.trans⟩
scoped instance : Trans (AlmostEq g) (AlmostEq g) (AlmostEq g) := ⟨AlmostEq.trans⟩
scoped instance : Trans (AlmostLE g) (AlmostEq g) (AlmostLE g) :=
  ⟨fun h j => h.trans j.le⟩
scoped instance : Trans (AlmostEq g) (AlmostLE g) (AlmostLE g) :=
  ⟨fun h j => h.le.trans j⟩

scoped instance : Trans ((· ≤ ·) : K → K → Prop) (AlmostLE g) (AlmostLE g) :=
  ⟨fun h j => (AlmostLE.of_le h).trans j⟩
scoped instance : Trans (AlmostLE g) ((· ≤ ·) : K → K → Prop) (AlmostLE g) :=
  ⟨fun h j => h.trans (.of_le j)⟩
scoped instance : Trans ((· ≤ ·) : K → K → Prop) (AlmostEq g) (AlmostLE g) :=
  ⟨fun h j => (AlmostLE.of_le h).trans j.le⟩
scoped instance : Trans (AlmostEq g) ((· ≤ ·) : K → K → Prop) (AlmostLE g) :=
  ⟨fun h j => h.le.trans (.of_le j)⟩

end OAI.NumberTheory.RankCircuits.Growth
end


-- OAI.NumberTheory.RankCircuits.NSA.Scale
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
open Filter Growth
universe u v w

def scaleSetoid : Setoid (fixed Real) where
  r x y := Grow y x 1 ∧ Grow x y 1
  iseqv := by
    constructor
    · intro x; exact ⟨Grow.base_of_le le_rfl,Grow.base_of_le le_rfl⟩
    · exact fun h => h.symm
    · intro x y z h j; exact ⟨h.1.change j.1,j.2.change h.2⟩

def horizonH : fixed Real := horizonN

theorem horizon_inf : 0 < horizonH ∧ Much 2 1 horizonH := by
  have p : (0 : Hy ℝ) < horizonH := by
    have e := (hnatCast_lt (α:=ℝ)).mpr (horizonN_gt 0)
    rw [hnatCast_std, Nat.cast_zero] at e
    exact e
  refine ⟨p,?_⟩
  rintro ⟨n,h⟩
  have e := (hnatCast_lt (α:=ℝ)).mpr (horizonN_gt (2^n))
  rw [hnatCast_std, Nat.cast_pow, Nat.cast_ofNat] at e
  rw [abs_of_pos p,abs_one,mul_one,abs_of_pos zero_lt_two,max_self] at h
  exact not_le_of_gt e h

def BelowHorizon (x : fixed Real) := Much x 1 horizonH

structure Scale where
  cls : Quotient scaleSetoid
  bound : BelowHorizon cls.out

namespace Scale
variable {G H : Scale} {x y : Hy ℝ}

def of (x : fixed Real) (h : BelowHorizon x := by assumption) : Scale :=
  ⟨Quotient.mk _ x, by
    let y := (Quotient.mk scaleSetoid x).out
    have r : Grow x y 1 ∧ Grow y x 1 :=
      @Quotient.exact _ scaleSetoid _ _ (Quotient.out_eq _)
    exact fun k => h (Grow.change k r.1)⟩

instance : Bot Scale := ⟨of 2 horizon_inf.2⟩

def v (G : Scale) : fixed Real := by
  classical
  exact if G = ⊥ then 2 else max 2 |G.cls.out|

theorem ext (e : G.cls = H.cls) : G = H := by
  cases G
  cases H
  congr

theorem ext_iff : G = H ↔ G.cls = H.cls :=
  ⟨congrArg Scale.cls, ext⟩

theorem of_eq_of {x y : Hy ℝ} {h : BelowHorizon x} {k : BelowHorizon y} :
    of x h = of y k ↔ Grow y x 1 ∧ Grow x y 1 :=
  ⟨fun e => Quotient.exact (congrArg Scale.cls e), fun e => ext (Quotient.sound e)⟩

@[simp] theorem v_bot : v ⊥ = 2 := by simp [v]
theorem two_le (G : Scale) : 2 ≤ G.v := by
  unfold v
  split
  · exact le_rfl
  · exact le_max_left ..
theorem v_pos (G : Scale) : 0 < G.v := lt_of_lt_of_le zero_lt_two G.two_le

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


instance : LE Scale := ⟨fun G H => Grow H.v G.v 1⟩
instance : LT Scale := ⟨fun G H => Much G.v 1 H.v⟩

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
    exact ⟨1, by rw [pow_one,abs_one,mul_one,abs_of_pos zero_lt_two]; exact le_max_left ..⟩

instance : Inhabited Scale := ⟨⊥⟩

theorem v_strictMono : StrictMono v := by
  intro G H h
  exact lt_of_not_ge fun e => h (Growth.Grow.base_of_le (by
    rw [abs_of_pos H.v_pos, abs_of_pos G.v_pos]
    exact e))


def Mod (G : Scale) (x : fixed Real) : Prop := Grow G.v x 1
def Tiny (G : Scale) (x : fixed Real) : Prop := Much G.v x 1

theorem of_le {x : fixed Real} {h} : of x h ≤ G ↔ G.Mod x :=
  ⟨fun e => Growth.Grow.change (v_of x h).2 e, fun e => Growth.Grow.change (v_of x h).1 e⟩

theorem mod_iff {x : fixed Real} : G.Mod x ↔ ∃ n : ℕ, |x| ≤ G.v ^ n := by
  unfold Mod Grow
  rw [abs_of_pos G.v_pos, max_eq_right G.two_le]
  simp

theorem tiny_iff {x : fixed Real} : G.Tiny x ↔ ∀ n : ℕ, |x| < (G.v ^ n)⁻¹ := by
  unfold Tiny Much Grow
  rw [abs_of_pos G.v_pos, max_eq_right G.two_le, abs_one]
  simp [← one_div, lt_div_iff₀' (pow_pos G.v_pos _)]

theorem Mod.mono (h : G.Mod x) (e : G ≤ H) : H.Mod x := Growth.Grow.change h e
theorem Tiny.mono (h : G.Tiny x) (e : H ≤ G) : H.Tiny x := fun k => h (Growth.Grow.change k e)
theorem mod_one (G : Scale) : G.Mod 1 := Grow.refl 1
theorem mod_zero (G : Scale) : G.Mod 0 := Grow.zero 1
theorem Tiny.mod (h : G.Tiny x) : G.Mod x := Much.grow h
theorem Mod.mul (h : G.Mod x) (j : G.Mod y) : G.Mod (x*y) := by unfold Mod; simpa only [mul_one] using Grow.mul h j
theorem Tiny.mul_mod (h : G.Tiny x) (j : G.Mod y) : G.Tiny (x*y) := Much.mul_bounded h j
theorem Mod.neg (h : G.Mod x) : G.Mod (-x) := Grow.trans (Grow.of_abs_le (abs_neg x).le) h
theorem Mod.abs (h : G.Mod x) : G.Mod |x| := Grow.trans (Grow.of_abs_le (abs_abs x).le) h
theorem Mod.add (h : G.Mod x) (j : G.Mod y) : G.Mod (x+y) := Grow.add h j
theorem Mod.sub (h : G.Mod x) (j : G.Mod y) : G.Mod (x-y) := by rw [sub_eq_add_neg]; exact h.add j.neg
theorem Mod.max (h : G.Mod x) (j : G.Mod y) : G.Mod (max x y) := by
  rcases le_total x y with e|e
  · rwa [max_eq_right e]
  · rwa [max_eq_left e]
theorem Mod.min (h : G.Mod x) (j : G.Mod y) : G.Mod (min x y) := by
  rcases le_total x y with e|e
  · rwa [min_eq_left e]
  · rwa [min_eq_right e]
theorem tiny_zero (G : Scale) : G.Tiny 0 := fun h => one_ne_zero (Growth.Grow.eq_zero h)
theorem Tiny.neg (h : G.Tiny x) : G.Tiny (-x) := Grow.trans_much (Grow.of_abs_le (abs_neg x).le) h
theorem Tiny.abs (h : G.Tiny x) : G.Tiny |x| := Grow.trans_much (Grow.of_abs_le (abs_abs x).le) h
theorem Tiny.add (h : G.Tiny x) (j : G.Tiny y) : G.Tiny (x+y) := Much.add h j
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


end Scale

theorem grow_std (x : ℝ) : Grow 2 (std x) 1 := by
  obtain ⟨n,h⟩ := pow_unbounded_of_one_lt |x| (by norm_num : (1:ℝ)<2)
  refine ⟨n, ?_⟩
  rw [abs_one,mul_one,abs_of_pos (show (0 : Hy ℝ) < 2 from zero_lt_two),max_self,← std_abs]
  have ht := std_le.mpr h.le
  rw [std_pow,std_ofNat] at ht
  exact ht

theorem trop_std (x : ℝ) :
    Grow 2 (std x) 1 ∧ (std x = 0 ∨ Grow 2 1 (std x)) := by
  refine ⟨grow_std x, ?_⟩
  by_cases hx : std x = 0
  · exact Or.inl hx
  have t := grow_std x⁻¹
  rw [std_inv] at t
  exact Or.inr (by simpa only [inv_mul_cancel₀ hx,one_mul] using t.mul (Grow.refl (std x)))

theorem Scale.mod_std (G : Scale) (x : ℝ) : G.Mod (std x) := Grow.weaken (grow_std x)

open Transfer Transfer.Prog ShelfModel

theorem trop_hsqrt (x : fixed Real) :
    0 ≤ hsqrt x ∧ (hsqrt x)^2 = max x 0 := by
  obtain ⟨j,a,hx⟩ := exists_rep_hy x
  have hs : Rep j (hsqrt x) (fun i => Real.sqrt (a i)) :=
    rep_read _ (fun _ : (_ : PUnit.{1}) × ℝ => ℝ) (fun ρ => Real.sqrt ρ.2) _
      (fixed ℝ) _ _ (models_push _ (fun _ => ℝ) (fixed ℝ) _ x _ _ models_empty hx)
  exact ⟨(ple (pz j) hs).mpr (Eventually.of_forall fun _ => Real.sqrt_nonneg _),
    ((pnp 2 hs).eq_iff (pmax hx (pz j))).mpr (Eventually.of_forall fun _ => Real.sq_sqrt')⟩

theorem trop_hnatCast (n : fixed Nat) : 0 ≤ (n : fixed Real) := by
  obtain ⟨j,a,ha⟩ := exists_rep_hy n
  exact (ple (pz j) (phnat (α:=ℝ) ha)).mpr (Eventually.of_forall fun _ => Nat.cast_nonneg _)

theorem testable_iff_card (I : Obj) [fin : HFinite I] :
    Testable I ↔ Grow horizonH (hnatCast (hcard I)) 1 := by
  have e := (hnatCast_lt (α:=ℝ)).mpr (horizonN_gt 2)
  rw [hnatCast_std, Nat.cast_ofNat] at e
  change 2 < horizonH at e
  unfold Grow
  rw [abs_of_pos horizon_inf.1, max_eq_right e.le, abs_of_nonneg (trop_hnatCast _),abs_one]
  simp only [mul_one]
  have h (n : ℕ) : (hnatCast (hcard I) : Hy ℝ) ≤ horizonH ^ n ↔ underN horizonN (hcard I) n := by
    change _ ≤ (hnatCast horizonN : Hy ℝ) ^ n ↔ _
    rw [← hnatCast_pow, hnatCast_le]
    obtain ⟨j,a,b,ha,hb⟩ := pair_rep_hy (hcard I) horizonN
    exact (ple ha (pnp n hb)).trans (rep_under hb ha n).symm
  simp only [h]
  exact ⟨fun a => a.card,fun t => ⟨fin,t⟩⟩

theorem testable_card (I : Obj) [Testable I] : Grow horizonH (hnatCast (hcard I)) 1 :=
  have : HFinite I := Testable.finite
  (testable_iff_card I).mp inferInstance

end OAI.NumberTheory.RankCircuits.NSA
end
-- OAI.NumberTheory.RankCircuits.NSA.Coefficient
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter ShelfModel Transfer Transfer.Prog

open Growth Polynomial IntermediateField

namespace Scale

def IsModField (G : Scale) (K : Subfield (fixed Real)) : Prop := ∀ x ∈ K, G.Mod x

def coefficientChoice (G : Scale) : {K : Subfield (fixed Real) //
    (stdRingHom ℝ).fieldRange ≤ K ∧ Maximal G.IsModField K} := by
  apply Classical.indefiniteDescription
  refine zorn_le_nonempty₀ {K | G.IsModField K} ?_ _ ?_
  · intro c h hc K hK
    have : Nonempty c := ⟨⟨K,hK⟩⟩
    refine ⟨⨆ x : c, x.val, ?_, fun x hx => le_iSup (ι:=c) Subtype.val ⟨x,hx⟩⟩
    intro x hx
    obtain ⟨L,hL⟩ := (Subfield.mem_iSup_of_directed hc.directedOn.directed_val).mp hx
    exact h L.2 x hL
  · rintro _ ⟨x,rfl⟩
    exact mod_std _ x

def coefficient (G : Scale) : Subfield (fixed Real) := G.coefficientChoice.val

theorem std_mem (G : Scale) (x : ℝ) : std x ∈ G.coefficient :=
  G.coefficientChoice.property.1 ⟨x,rfl⟩

variable {G : Scale} {x y : (fixed Real)}

theorem mod_mem (h : x ∈ G.coefficient) : G.Mod x :=
  G.coefficientChoice.property.2.1 x h

theorem nontiny_mem (h : x ∈ G.coefficient) (hx : x ≠ 0) : ¬ G.Tiny x := by
  have a := mod_mem (G.coefficient.inv_mem h)
  intro e
  have q := e.mul_mod a
  rw [mul_inv_cancel₀ hx] at q
  exact q (Grow.refl _)

private theorem mod_eval (hx : G.Mod x) (p : Polynomial G.coefficient) : G.Mod (aeval x p) := by
  induction p using Polynomial.induction_on with
  | C a => rw [aeval_C]; exact mod_mem a.property
  | add p q h g => rw [map_add]; exact h.add g
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    exact h.mul hx

private theorem denominator (hx : G.Mod x) (hn : x ∉ G.coefficient) :
    ∃ p : Polynomial G.coefficient, aeval x p ≠ 0 ∧ G.Tiny (aeval x p) := by
  let L := IntermediateField.adjoin G.coefficient {x}
  have : ¬ G.IsModField L.toSubfield := by
    intro h
    have hl : G.coefficient ≤ L.toSubfield :=
      fun z hz => L.algebraMap_mem ⟨z,hz⟩
    have hl' := G.coefficientChoice.property.2.2 h hl
    exact hn (hl' (mem_adjoin_simple_self G.coefficient x))
  unfold IsModField at this
  push Not at this
  obtain ⟨z,hz,h⟩ := this
  obtain ⟨r,s,rfl⟩ := (mem_adjoin_simple_iff G.coefficient _).mp hz
  have hr := mod_eval hx r
  refine ⟨s,?_⟩
  constructor
  · intro e
    rw [e, div_zero] at h
    exact h (mod_zero G)
  · intro e
    have he : Grow G.v 1 (aeval x s) := e
    have hs := he.nonzero one_ne_zero
    have hi : G.Mod (aeval x s)⁻¹ := by
      unfold Mod
      simpa [hs] using he.mul (Grow.refl (aeval x s)⁻¹)
    rw [div_eq_mul_inv] at h
    exact h (hr.mul hi)

private theorem shift (hx : G.Mod x) {d : (fixed Real)} (hd : G.Mod d) (p : Polynomial G.coefficient) :
    ∃ m, G.Mod m ∧ aeval (x+d) p =
      aeval x p + d * (aeval x (derivative p) + d*m) := by
  induction p using Polynomial.induction_on with
  | C a => exact ⟨0, G.mod_zero, by simp⟩
  | add p q h g =>
    obtain ⟨m,hm,e⟩ := h
    obtain ⟨n,hn,f⟩ := g
    refine ⟨m+n,hm.add hn,?_⟩
    simp only [map_add,e,f]
    ring
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc]
    generalize C a * X^n = p at *
    obtain ⟨m,hm,e⟩ := h
    refine ⟨aeval x (derivative p) + (x+d)*m, (mod_eval hx _).add ((hx.add hd).mul hm),?_⟩
    rw [derivative_mul, derivative_X, mul_one]
    simp only [map_add, map_mul, aeval_X,e]
    ring


def realContinuous (f : Arr (fixed ℝ) (fixed ℝ)) : Prop :=
  readProp ((_ : PUnit.{1}) × (ℝ → ℝ)) (fun ρ => Continuous ρ.2) (push PUnit.{1} (fun ρ => ℝ → ℝ) (Arr (fixed ℝ) (fixed ℝ)) empty f)

set_option maxHeartbeats 1500000 in
theorem rep_realContinuous {j : Stage}
    {f : Arr (fixed ℝ) (fixed ℝ)} {af : (i : Sample) → ℝ → ℝ} (hf : Rep j f af) :
    Tr j (realContinuous f) (fun i => Continuous (af i)) :=
  tr_readProp ((_ : PUnit.{1}) × (ℝ → ℝ)) (fun ρ => Continuous ρ.2) (push PUnit.{1} (fun ρ => ℝ → ℝ) (Arr (fixed ℝ) (fixed ℝ)) empty f) _ (models_push PUnit.{1} (fun ρ => ℝ → ℝ) (Arr (fixed ℝ) (fixed ℝ)) _ f _ _ (models_empty (j := j)) hf)

private theorem pfeval {j : Stage} {f : Arr (fixed ℝ) (fixed ℝ)} {F : Sample → ℝ → ℝ}
    {x : Hy ℝ} {a : Sample → ℝ} (hf : Rep j f F) (hx : Rep j x a) :
    Rep j (f x) (fun k => F k (a k)) :=
  rep_ieval (rep_std j ℝ) (rep_std j ℝ) hf hx

private theorem eval_internal (p : Polynomial G.coefficient) :
    ∃ f : Arr (fixed ℝ) (fixed ℝ), realContinuous f ∧ ∀ x, aeval x p = f x := by
  induction p using Polynomial.induction_on with
  | C a =>
    let b : Hy ℝ := algebraMap G.coefficient (Hy ℝ) a
    obtain ⟨j,B,hB⟩ := exists_rep_hy b
    obtain ⟨f,hf⟩ := (rep_arr (rep_std j ℝ) (rep_std j ℝ)).exists_represented (fun k _ => B k)
    refine ⟨f,(rep_realContinuous hf).mpr (Eventually.of_forall fun _ => continuous_const),fun x => ?_⟩
    rw [aeval_C]
    obtain ⟨r,X,hx⟩ := (rep_std j ℝ).exists_rep x
    exact (hB.reidx r).unique (pfeval (hf.reidx r) hx)
  | add p q h g =>
    obtain ⟨f,hf,e⟩ := h
    obtain ⟨k,hk,s⟩ := g
    obtain ⟨r,F,hF⟩ := (rep_arr (rep_std .first ℝ) (rep_std .first ℝ)).exists_rep f
    obtain ⟨t,K,hK⟩ := (rep_arr (rep_std r.stage ℝ) (rep_std r.stage ℝ)).exists_rep k
    have h := hF.reidx t
    obtain ⟨l,hl⟩ := (rep_arr (rep_std t.stage ℝ) (rep_std t.stage ℝ)).exists_represented
      (fun i x => F (t i) x + K i x)
    refine ⟨l,(rep_realContinuous hl).mpr ?_,fun x => ?_⟩
    · exact (((rep_realContinuous h).mp hf).and ((rep_realContinuous hK).mp hk)).mono
        fun _ e => e.1.add e.2
    · rw [map_add,e,s]
      obtain ⟨u,X,hx⟩ := (rep_std t.stage ℝ).exists_rep x
      have H := pfeval (hl.reidx u) hx
      exact (pa (pfeval (h.reidx u) hx) (pfeval (hK.reidx u) hx)).unique H
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc]
    generalize C a * X^n = p at *
    obtain ⟨f,hf,e⟩ := h
    obtain ⟨r,F,hF⟩ := (rep_arr (rep_std .first ℝ) (rep_std .first ℝ)).exists_rep f
    obtain ⟨k,hk⟩ := (rep_arr (rep_std r.stage ℝ) (rep_std r.stage ℝ)).exists_represented
      (fun i x => F i x * x)
    refine ⟨k,(rep_realContinuous hk).mpr ?_,fun x => ?_⟩
    · exact ((rep_realContinuous hF).mp hf).mono fun _ h => h.mul continuous_id'
    · rw [map_mul,e,aeval_X]
      obtain ⟨u,Y,hy⟩ := (rep_std r.stage ℝ).exists_rep x
      have H := pfeval (hk.reidx u) hy
      exact (pm (pfeval (hF.reidx u) hy) hy).unique H

private theorem iv (p : Polynomial G.coefficient) :
    (min (aeval x p) (aeval y p) ≤ 0 ∧ 0 ≤ max (aeval x p) (aeval y p)) →
    ∃ z, (min x y ≤ z ∧ z ≤ max x y) ∧ aeval z p = 0 := by
  obtain ⟨f,h,e⟩ := eval_internal p
  simp only [e]
  intro b
  obtain ⟨j,X,Y,hx,hy⟩ := pair_rep_hy x y
  obtain ⟨r,F,hF⟩ := (rep_arr (rep_std j ℝ) (rep_std j ℝ)).exists_rep f
  have hu := hx.reidx r
  have hv := hy.reidx r
  have hf := pfeval hF hu
  have hg := pfeval hF hv
  apply (tr_ex (fixed ℝ) _ (fun z => (min x y ≤ z ∧ z ≤ max x y) ∧ f z = 0)
    (fun i z => (min (X (r i)) (Y (r i)) ≤ z ∧ z ≤ max (X (r i)) (Y (r i))) ∧ F i z = 0)
    (rep_std r.stage ℝ) ?_).mpr
  · filter_upwards [(rep_realContinuous hF).mp h, (ple (pmin hf hg) (pz r.stage)).mp b.1,
      (ple (pz r.stage) (pmax hf hg)).mp b.2] with i hi e₁ e₂
    exact intermediate_value_uIcc hi.continuousOn ⟨e₁,e₂⟩
  · intro z t Z hz
    exact tr_and _ _ _ _
      (tr_and _ _ _ _ (ple ((pmin hu hv).reidx t) hz) (ple hz ((pmax hu hv).reidx t)))
      ((pfeval (hF.reidx t) hz).eq_iff (pz t.stage))


set_option maxHeartbeats 1600000 in
private theorem newton (hx : G.Mod x) (p : Polynomial G.coefficient)
    (hp : G.Tiny (aeval x p)) (hder : ¬ G.Tiny (aeval x (derivative p))) :
    ∃ z, AlmostEq G.v x z ∧ aeval z p = 0 := by
  let v := aeval x (derivative p)
  let t := aeval x p
  have hv : Grow G.v 1 v := Classical.byContradiction hder
  have hn : v ≠ 0 := hv.nonzero one_ne_zero
  have hi : G.Mod v⁻¹ := by
    unfold Mod
    simpa [hn] using hv.mul (Grow.refl v⁻¹)
  let k := -(2 : Hy ℝ) * v⁻¹
  let d := -(2 * t) / v
  have hk : G.Mod k := by
    have two : G.Mod 2 := by simpa only [one_add_one_eq_two] using (G.mod_one.add G.mod_one)
    exact two.neg.mul hi
  have e₀ : d = t*k := by dsimp [d,k]; rw [div_eq_mul_inv]; ring
  have hd : G.Tiny d := e₀.symm ▸ hp.mul_mod hk
  obtain ⟨m,hm,e⟩ := shift hx hd.mod p
  have hd' : d * v = -(2 * t) := div_mul_cancel₀ _ hn
  change aeval (x+d) p = t + d * (v + d*m) at e
  have he : aeval (x+d) p = t * (d*(k*m)-1) := by
    rw [e,mul_add,hd']
    rw [e₀]
    ring
  have l : d * (k*m) - 1 ≤ 0 := by
    have H := Much.abs_lt (hd.mul_mod (hk.mul hm))
    rw [abs_one] at H
    exact sub_nonpos.mpr ((le_abs_self _).trans H.le)
  obtain ⟨z,hz,h⟩ := iv (x:=x) (y:=x+d) p (by
    rw [he]
    rcases le_total t 0 with a | a
    · exact ⟨(min_le_left ..).trans a,(mul_nonneg_of_nonpos_of_nonpos a l).trans (le_max_right ..)⟩
    · exact ⟨(min_le_right ..).trans (mul_nonpos_of_nonneg_of_nonpos a l),a.trans (le_max_left ..)⟩)
  refine ⟨z,Grow.trans_much (Grow.of_abs_le ?_) hd,h⟩
  apply abs_le.mpr
  have h1 := hz.1
  have h2 := hz.2
  have ll : x - |d| ≤ z := (le_min (by linarith [abs_nonneg d]) (by linarith [neg_le_abs d])).trans h1
  have rr : z ≤ x + |d| := h2.trans (max_le (by linarith [abs_nonneg d]) (by linarith [le_abs_self d]))
  constructor <;> linarith

private theorem lift_induct (n : ℕ) :
    ∀ x, G.Mod x → ∀ p : Polynomial G.coefficient, p.natDegree = n → p ≠ 0 → G.Tiny (aeval x p) →
      ∃ z ∈ G.coefficient, AlmostEq G.v x z := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx p pn pne pe
    have pd : p.natDegree ≠ 0 := by
      intro h0
      have eq := eq_C_of_natDegree_eq_zero h0
      rw [eq, aeval_C] at pe
      have hc : (p.coeff 0 : (fixed Real)) ≠ 0 := by
        intro h
        have : p.coeff 0 = 0 := Subtype.ext h
        exact pne (eq.trans (by rw [this,map_zero]))
      exact nontiny_mem (p.coeff 0).property hc pe
    subst n
    by_cases hd : G.Tiny (aeval x (derivative p))
    · exact ih _ (natDegree_derivative_lt pd) _ hx _ rfl (derivative_ne_zero.mpr pd) hd
    obtain ⟨z,e,hz⟩ := newton hx p pe hd
    by_cases h : z ∈ G.coefficient
    · exact ⟨z,h,e⟩
    have zm : G.Mod z := by
      unfold Mod
      simpa using (Much.grow e.symm).add hx
    obtain ⟨q,qn,qt⟩ := denominator zm h
    have ev : aeval z q = aeval z (q % p) := by
      calc
        _ = aeval z (q % p + p * (q/p)) := by rw [EuclideanDomain.mod_add_div]
        _ = _ := by rw [map_add,map_mul,hz,zero_mul,add_zero]
    rw [ev] at qn qt
    have pn : q % p ≠ 0 := fun h => qn (by rw [h,map_zero])
    obtain ⟨w,hw,ew⟩ := ih _ (natDegree_mod_lt q pd) _ zm _ rfl pn qt
    exact ⟨w,hw,e.trans ew⟩

theorem coefficient_surj (hx : G.Mod x) : ∃ z ∈ G.coefficient, AlmostEq G.v x z := by
  by_cases h : x ∈ G.coefficient
  · exact ⟨x,h,.refl _⟩
  obtain ⟨p,n,t⟩ := denominator hx h
  exact lift_induct _ x hx p rfl (fun h => n (by rw [h,map_zero])) t

end Scale
end OAI.NumberTheory.RankCircuits.NSA
end
end
