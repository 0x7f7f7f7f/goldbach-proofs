import Conjectures.Bsd.ClosureErVerbatimHxArchiveW28P757Part1Reserve.V013

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

-- OAI.NumberTheory.RankCircuits.Flags.Planes
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena
open NSA
variable {g : Scale} {A : Arena g} {V : A.Obj}

theorem Obj.mass_nonneg (V : A.Obj) : 0 ≤ V.mass := by
  let j := (0 : V.Pt).joint 0
  exact j.stat_le j.stat_zero j.stat_mass (j.of_all fun _ _ => zero_le_one)

@[simp] theorem Obj.const_zero : V.const 0 = 0 := rfl

namespace Pt
variable (X Y : V.Pt)

theorem d_nonneg : 0 ≤ X.d Y := (Scale.R.sqrt_props _).1

theorem norm_nonneg : 0 ≤ X.norm := d_nonneg ..

theorem d₁_nonneg : 0 ≤ X.d₁ Y := by
  let j := X.joint Y
  exact j.stat_le j.stat_zero (j.stat_d₁ j.rep_X j.rep_Y) (j.of_all fun _ _ => abs_nonneg _)

theorem owe_nonneg (a : g.R) : 0 ≤ X.owe Y a := by
  let j := X.joint Y
  exact j.stat_le j.stat_zero (j.stat_owe a j.rep_X j.rep_Y) (j.of_all fun _ _ => le_max_right _ _)

theorem tail_nonneg (a : g.R) : 0 ≤ X.tail Y a := d_nonneg ..

theorem d_comm : X.d Y = Y.d X := by
  let j := X.joint Y
  have e := j.stat_eq (j.stat_d j.rep_X j.rep_Y) (j.stat_d j.rep_Y j.rep_X)
    (j.of_all fun _ _ => by ring)
  nlinarith [d_nonneg X Y,d_nonneg Y X]

@[simp] theorem d_eq_zero : X.d Y = 0 ↔ X = Y := by
  let j := X.joint Y
  constructor
  · intro h
    have e := j.strict j.stat_zero (j.stat_d j.rep_X j.rep_Y)
      (j.of_all fun _ _ => sq_nonneg _) (by rw [h]; simp)
    exact (j.rep_eq j.rep_X j.rep_Y).mpr (j.ae_mono e (fun _ _ he => sub_eq_zero.mp (sq_eq_zero_iff.mp he.symm)))
  · rintro rfl
    let k := X.joint X
    exact sq_eq_zero_iff.mp (k.stat_eq (k.stat_d k.rep_X k.rep_X) k.stat_zero
      (k.of_all fun _ _ => by simp))

@[simp] theorem d_self : X.d X = 0 := (d_eq_zero ..).mpr rfl
@[simp] theorem d_zero : X.d 0 = X.norm := rfl
@[simp] theorem zero_d : (0 : V.Pt).d X = X.norm := d_comm ..
@[simp] theorem norm_eq_zero : X.norm = 0 ↔ X = 0 := d_eq_zero ..
@[simp] theorem norm_zero : (0 : V.Pt).norm = 0 := d_self _

theorem pair_comm : X.pair Y = Y.pair X := by
  let j := X.joint Y
  apply j.stat_eq (j.stat_pair j.rep_X j.rep_Y) (j.stat_pair j.rep_Y j.rep_X)
  exact j.of_all fun x y => by ring
@[simp] theorem pair_zero : X.pair 0 = 0 := by
  let j := X.joint 0
  apply j.stat_eq (j.stat_pair j.rep_X j.rep_zero) j.stat_zero
  exact j.of_all fun x y => by simp
@[simp] theorem zero_pair : (0 : V.Pt).pair X = 0 := by rw [pair_comm,pair_zero]
@[simp] theorem tr_zero : (0 : V.Pt).tr = 0 := by
  let j := (0 : V.Pt).joint 0
  apply j.stat_eq (j.stat_tr j.rep_zero) j.stat_zero
  exact j.of_all fun x y => by rfl
@[simp] theorem pair_self : X.pair X = X.norm ^ 2 := by
  let j := X.joint 0
  apply j.stat_eq (j.stat_pair j.rep_X j.rep_X) (j.stat_norm j.rep_X)
  exact j.of_all fun x y => by ring
theorem d_sq : X.d Y ^ 2 = X.norm ^ 2 + Y.norm ^ 2 - 2 * X.pair Y := by
  let j := X.joint Y
  apply j.stat_eq (j.stat_d j.rep_X j.rep_Y) (j.stat_sub (j.stat_add (j.stat_norm j.rep_X) (j.stat_norm j.rep_Y)) (j.stat_mul 2 (j.stat_pair j.rep_X j.rep_Y)))
  exact j.of_all fun x y => by ring
theorem d_sq_pair : X.d Y ^ 2 = X.pair X + Y.pair Y - 2 * X.pair Y := by rw [d_sq,pair_self,pair_self]

theorem d₁_comm : X.d₁ Y = Y.d₁ X := by unfold d₁; rw [add_comm]
@[simp] theorem d₁_self : X.d₁ X = 0 := by
  let j := X.joint 0
  apply j.stat_eq (j.stat_d₁ j.rep_X j.rep_X) j.stat_zero
  exact j.of_all fun x y => by simp
@[simp] theorem d₁_eq_zero : X.d₁ Y = 0 ↔ X = Y := by
  let j := X.joint Y
  refine ⟨fun h => ?_,by rintro rfl; exact d₁_self X⟩
  have e := j.strict j.stat_zero (j.stat_d₁ j.rep_X j.rep_Y)
    (j.of_all fun _ _ => abs_nonneg _) h.le
  exact (j.rep_eq j.rep_X j.rep_Y).mpr (j.ae_mono e (fun _ _ he => sub_eq_zero.mp (abs_eq_zero.mp he.symm)))

@[simp] theorem add_zero_pt : X + 0 = X := by
  let j := X.joint 0
  apply (j.rep_eq (j.rep_add j.rep_X j.rep_zero) j.rep_X).mpr
  exact j.of_all fun x y => by simp
@[simp] theorem zero_add_pt : 0 + X = X := by
  let j := X.joint 0
  apply (j.rep_eq (j.rep_add j.rep_zero j.rep_X) j.rep_X).mpr
  exact j.of_all fun x y => by simp
theorem add_comm_pt : X + Y = Y + X := by
  let j := X.joint Y
  apply (j.rep_eq (j.rep_add j.rep_X j.rep_Y) (j.rep_add j.rep_Y j.rep_X)).mpr
  exact j.of_all fun x y => by ring

@[simp] theorem zero_smul_pt : (0 : g.R) • X = 0 := by
  let j := X.joint 0
  apply (j.rep_eq (j.rep_smul 0 j.rep_X) j.rep_zero).mpr
  exact j.of_all fun x y => by simp
@[simp] theorem one_smul_pt : (1 : g.R) • X = X := by
  let j := X.joint 0
  apply (j.rep_eq (j.rep_smul 1 j.rep_X) j.rep_X).mpr
  exact j.of_all fun x y => by simp
@[simp] theorem smul_zero_pt (a : g.R) : a • (0 : V.Pt) = 0 := by
  let j := (0 : V.Pt).joint 0
  apply (j.rep_eq (j.rep_smul a j.rep_zero) j.rep_zero).mpr
  exact j.of_all fun x y => by simp
theorem smul_add_pt (a : g.R) : a • (X + Y) = a • X + a • Y := by
  let j := X.joint Y
  apply (j.rep_eq (j.rep_smul a (j.rep_add j.rep_X j.rep_Y)) (j.rep_add (j.rep_smul a j.rep_X) (j.rep_smul a j.rep_Y))).mpr
  exact j.of_all fun x y => by ring
@[simp] theorem shift_zero : X.shift 0 = X := by simp [shift]
@[simp] theorem zero_shift (a : g.R) : (0 : V.Pt).shift a = V.const a := by simp [shift]
@[simp] theorem shift_shift (a b : g.R) : (X.shift a).shift b = X.shift (a+b) := by
  let j := X.joint 0
  apply (j.rep_eq (j.rep_shift b (j.rep_shift a j.rep_X)) (j.rep_shift (a+b) j.rep_X)).mpr
  exact j.of_all fun x y => by ring
@[simp] theorem shift_neg_shift (a : g.R) : (X.shift a).shift (-a) = X := by simp
theorem shift_add (a : g.R) : X.shift a + Y = (X + Y).shift a := by
  let j := X.joint Y
  apply (j.rep_eq (j.rep_add (j.rep_shift a j.rep_X) j.rep_Y) (j.rep_shift a (j.rep_add j.rep_X j.rep_Y))).mpr
  exact j.of_all fun x y => by ring

theorem seg_eq {t : g.R} (h : 0 ≤ t) (k : t ≤ 1) : X.seg Y t = (1-t) • X + t • Y := by simp only [seg,max_eq_left h,min_eq_left k]
@[simp] theorem seg_self (t : g.R) : X.seg X t = X := by
  let j := X.joint 0
  apply (j.rep_eq (j.rep_seg t j.rep_X j.rep_X) j.rep_X).mpr
  exact j.of_all fun x y => by ring
@[simp] theorem seg_zero : X.seg Y 0 = X := by simp [seg]
@[simp] theorem seg_one : X.seg Y 1 = Y := by simp [seg]
theorem seg_comm (t : g.R) : X.seg Y t = Y.seg X (1-t) := by
  let j := X.joint Y
  apply (j.rep_eq (j.rep_seg t j.rep_X j.rep_Y) (j.rep_seg (1-t) j.rep_Y j.rep_X)).mpr
  have h : min (max (1-t) 0) 1 = 1 - min (max t 0) 1 := by
    rcases le_total t 0 with h|h
    · rw [max_eq_right h,min_eq_left zero_le_one,
        max_eq_left (by linarith : 0 ≤ 1-t),min_eq_right (by linarith : 1 ≤ 1-t)]; ring
    rw [max_eq_left h]
    rcases le_total t 1 with k|k
    · rw [max_eq_left (sub_nonneg.mpr k),min_eq_left (by linarith : 1-t ≤ 1),min_eq_left k]
    · rw [max_eq_right (sub_nonpos.mpr k),min_eq_left zero_le_one,min_eq_right k]; ring
  exact j.of_all fun _ _ => by rw [h]; ring

@[simp] theorem tr_const (a : g.R) : (V.const a).tr = a * V.mass := by
  let j := (0 : V.Pt).joint 0
  apply j.stat_eq (j.stat_tr (j.rep_const a)) (j.stat_mul a j.stat_mass)
  exact j.of_all fun x y => by simp
@[simp] theorem pair_const (a : g.R) : X.pair (V.const a) = a * X.tr := by
  let j := X.joint 0
  apply j.stat_eq (j.stat_pair j.rep_X (j.rep_const a)) (j.stat_mul a (j.stat_tr j.rep_X))
  exact j.of_all fun x y => by ring
@[simp] theorem const_pair (a : g.R) : (V.const a).pair X = a * X.tr := by rw [pair_comm,pair_const]
@[simp] theorem tr_add : (X+Y).tr = X.tr + Y.tr := by
  let j := X.joint Y
  apply j.stat_eq (j.stat_tr (j.rep_add j.rep_X j.rep_Y)) (j.stat_add (j.stat_tr j.rep_X) (j.stat_tr j.rep_Y))
  exact j.of_all fun x y => by rfl
@[simp] theorem tr_shift (a : g.R) : (X.shift a).tr = X.tr + a * V.mass := by rw [shift,tr_add,tr_const]
@[simp] theorem tr_smul (t : g.R) : (t • X).tr = max t 0 * X.tr := by
  let j := X.joint 0
  apply j.stat_eq (j.stat_tr (j.rep_smul t j.rep_X)) (j.stat_mul (max t 0) (j.stat_tr j.rep_X))
  exact j.of_all fun x y => by rfl
theorem tr_seg {t : g.R} (h : 0 ≤ t) (k : t ≤ 1) : (X.seg Y t).tr = (1-t)*X.tr + t*Y.tr := by rw [seg_eq _ _ h k,tr_add,tr_smul,tr_smul,max_eq_left h,max_eq_left (sub_nonneg.mpr k)]
theorem tr_inf_add_tr_sup : (X ⊓ Y).tr + (X ⊔ Y).tr = X.tr + Y.tr := by
  let j := X.joint Y
  apply j.stat_eq (j.stat_add (j.stat_tr (j.rep_inf j.rep_X j.rep_Y)) (j.stat_tr (j.rep_sup j.rep_X j.rep_Y))) (j.stat_add (j.stat_tr j.rep_X) (j.stat_tr j.rep_Y))
  exact j.of_all fun x y => by exact min_add_max _ _

@[simp] theorem pair_shift (a : g.R) : X.pair (Y.shift a) = X.pair Y + a * X.tr := by
  let j := X.joint Y
  apply j.stat_eq (j.stat_pair j.rep_X (j.rep_shift a j.rep_Y)) (j.stat_add (j.stat_pair j.rep_X j.rep_Y) (j.stat_mul a (j.stat_tr j.rep_X)))
  exact j.of_all fun x y => by ring
@[simp] theorem shift_pair (a : g.R) : (X.shift a).pair Y = X.pair Y + a * Y.tr := by rw [pair_comm,pair_shift,pair_comm]
@[simp] theorem pair_smul (t : g.R) : X.pair (t • Y) = max t 0 * X.pair Y := by
  let j := X.joint Y
  apply j.stat_eq (j.stat_pair j.rep_X (j.rep_smul t j.rep_Y)) (j.stat_mul (max t 0) (j.stat_pair j.rep_X j.rep_Y))
  exact j.of_all fun x y => by ring
@[simp] theorem smul_pair (t : g.R) : (t • X).pair Y = max t 0 * X.pair Y := by rw [pair_comm,pair_smul,pair_comm]

@[simp] theorem shift_le_shift (a : g.R) : X.shift a ≤ Y.shift a ↔ X ≤ Y := by
  let j := X.joint Y
  rw [j.rep_le (j.rep_shift a j.rep_X) (j.rep_shift a j.rep_Y),j.rep_le j.rep_X j.rep_Y]
  simp
theorem owe_eq (a : g.R) : X.owe Y a = (X.shift a ⊔ Y).tr - Y.tr := rfl
@[simp] theorem owe_eq_zero (a : g.R) : X.owe Y a = 0 ↔ X.shift a ≤ Y := by
  let j := X.joint Y
  rw [j.rep_le (j.rep_shift a j.rep_X) j.rep_Y]
  have s := j.stat_owe a j.rep_X j.rep_Y
  constructor
  · intro h
    have e := j.strict j.stat_zero s (j.of_all fun _ _ => le_max_right ..) h.le
    exact j.ae_mono e fun x y he => by linarith [le_max_left (x-y+a) 0]
  · intro h
    exact j.stat_eq s j.stat_zero (j.ae_mono h fun x y he => max_eq_right (by linarith))
@[simp] theorem owe_self (a : g.R) : X.owe X a = max a 0 * V.mass := by
  let j := X.joint 0
  exact j.stat_eq (j.stat_owe a j.rep_X j.rep_X) (j.stat_mul (max a 0) j.stat_mass)
    (j.of_all fun _ _ => by simp)
theorem owe_neg (a : g.R) : X.owe Y a - Y.owe X (-a) = X.tr - Y.tr + a * V.mass := by
  let j := X.joint Y
  apply j.stat_eq (j.stat_sub (j.stat_owe a j.rep_X j.rep_Y) (j.stat_owe (-a) j.rep_Y j.rep_X))
    (j.stat_add (j.stat_sub (j.stat_tr j.rep_X) (j.stat_tr j.rep_Y)) (j.stat_mul a j.stat_mass))
  refine j.of_all fun x y => ?_
  rcases le_total (x-y+a) 0 with h|h
  · rw [max_eq_right h,max_eq_left (by linarith : 0 ≤ y-x+ -a)]; ring
  · rw [max_eq_left h,max_eq_right (by linarith : y-x+ -a ≤ 0)]; ring
theorem owe_shift (a b : g.R) : (X.shift b).owe Y a = X.owe Y (a+b) := by
  let j := X.joint Y
  apply j.stat_eq (j.stat_owe a (j.rep_shift b j.rep_X) j.rep_Y) (j.stat_owe (a+b) j.rep_X j.rep_Y)
  exact j.of_all fun _ _ => by congr 1; ring
theorem owe_shift_right (a b : g.R) : X.owe (Y.shift b) a = X.owe Y (a-b) := by
  let j := X.joint Y
  apply j.stat_eq (j.stat_owe a j.rep_X (j.rep_shift b j.rep_Y)) (j.stat_owe (a-b) j.rep_X j.rep_Y)
  exact j.of_all fun _ _ => by congr 1; ring
@[simp] theorem owe_shift_shift (a b : g.R) : (X.shift b).owe (Y.shift b) a = X.owe Y a := by
  let j := X.joint Y
  apply j.stat_eq (j.stat_owe a (j.rep_shift b j.rep_X) (j.rep_shift b j.rep_Y)) (j.stat_owe a j.rep_X j.rep_Y)
  exact j.of_all fun _ _ => by congr 1; ring
theorem tail_eq (a : g.R) : X.tail Y a = (X.shift a ⊔ Y).d Y := rfl
@[simp] theorem tail_eq_zero (a : g.R) : X.tail Y a = 0 ↔ X.shift a ≤ Y := by simp [tail_eq]
theorem tail_sum (a : g.R) : X.tail Y a ^ 2 + Y.tail X (-a) ^ 2 = (X.shift a).d Y ^ 2 := by
  let j := X.joint Y
  apply j.stat_eq (j.stat_add (j.stat_tail a j.rep_X j.rep_Y) (j.stat_tail (-a) j.rep_Y j.rep_X))
    (j.stat_d (j.rep_shift a j.rep_X) j.rep_Y)
  refine j.of_all fun x y => ?_
  rcases le_total (x-y+a) 0 with h|h
  · rw [max_eq_right h,max_eq_left (by linarith : 0 ≤ y-x+ -a)]; ring
  · rw [max_eq_left h,max_eq_right (by linarith : y-x+ -a ≤ 0)]; ring

variable {X Y}

theorem tr_mono (h : X ≤ Y) : X.tr ≤ Y.tr := by
  let j := X.joint Y
  exact j.stat_le (j.stat_tr j.rep_X) (j.stat_tr j.rep_Y) ((j.rep_le j.rep_X j.rep_Y).mp h)

theorem eq_of_le_of_tr_ge (h : X ≤ Y) (e : Y.tr ≤ X.tr) : X = Y := by
  let j := X.joint Y
  exact (j.rep_eq j.rep_X j.rep_Y).mpr (j.strict (j.stat_tr j.rep_X) (j.stat_tr j.rep_Y)
    ((j.rep_le j.rep_X j.rep_Y).mp h) e)

theorem shift_mono (h : X ≤ Y) {a b : g.R} (e : a ≤ b) : X.shift a ≤ Y.shift b := by
  let j := X.joint Y
  exact (j.rep_le (j.rep_shift a j.rep_X) (j.rep_shift b j.rep_Y)).mpr
    (j.ae_mono ((j.rep_le j.rep_X j.rep_Y).mp h) fun _ _ he => add_le_add he e)

theorem smul_mono (h : X ≤ Y) (t : g.R) : t • X ≤ t • Y := by
  let j := X.joint Y
  exact (j.rep_le (j.rep_smul t j.rep_X) (j.rep_smul t j.rep_Y)).mpr
    (j.ae_mono ((j.rep_le j.rep_X j.rep_Y).mp h) fun _ _ he =>
      mul_le_mul_of_nonneg_left he (le_max_right ..))

theorem seg_mono {U Z : V.Pt} (h : X ≤ Y) (k : U ≤ Z) (t : g.R) :
    X.seg U t ≤ Y.seg Z t :=
  (add_le_add_pt (smul_mono h _) (smul_mono k _))

theorem box.mono {a b : g.R} (h : X.box a) (e : a ≤ b) : X.box b := by
  let j := X.joint 0
  exact (j.rep_box b j.rep_X).mpr (j.ae_mono ((j.rep_box a j.rep_X).mp h)
    fun _ _ e' => e'.trans e)

theorem box.add {a b : g.R} (h : X.box a) (k : Y.box b) : (X+Y).box (a+b) := by
  let j := X.joint Y
  exact (j.rep_box _ (j.rep_add j.rep_X j.rep_Y)).mpr
    (j.ae_mono (j.ae_and.mpr ⟨(j.rep_box a j.rep_X).mp h,(j.rep_box b j.rep_Y).mp k⟩) fun _ _ e =>
      (abs_add_le ..).trans (add_le_add e.1 e.2))

theorem box.smul {a : g.R} (h : X.box a) (t : g.R) : (t • X).box (max t 0 * a) := by
  let j := X.joint 0
  apply (j.rep_box _ (j.rep_smul t j.rep_X)).mpr
  refine j.ae_mono ((j.rep_box a j.rep_X).mp h) fun x _ e => ?_
  rw [abs_mul,abs_of_nonneg (le_max_right t 0)]
  exact mul_le_mul_of_nonneg_left e (le_max_right ..)

theorem box.seg {a : g.R} (h : X.box a) (k : Y.box a) (t : g.R) :
    (X.seg Y t).box a :=
  ⟨by simpa using seg_mono h.1 k.1 t, by simpa using seg_mono h.2 k.2 t⟩

theorem box.clip {a : g.R} (h : X.box a) : X.clip a = X := by rw [Pt.clip,sup_eq_left.mpr h.1,inf_eq_left.mpr h.2]

theorem box_zero {a : g.R} (h : 0 ≤ a) : (0 : V.Pt).box a := by
  let j := (0 : V.Pt).joint 0
  exact (j.rep_box a j.rep_zero).mpr (j.of_all fun _ _ => by simpa using h)

theorem clip_box (X : V.Pt) {a : g.R} (h : 0 ≤ a) : (X.clip a).box a := by
  let j := X.joint 0
  apply (j.rep_box a (j.rep_clip a j.rep_X)).mpr
  exact j.of_all fun _ _ => abs_le.mpr ⟨le_min (le_max_right ..) (by linarith), min_le_right ..⟩

theorem box.norm_sq {a : g.R} (h : X.box a) : X.norm ^ 2 ≤ a^2 * V.mass := by
  let j := X.joint 0
  apply j.stat_le (j.stat_norm j.rep_X) (j.stat_mul (a^2) j.stat_mass)
  refine j.ae_mono ((j.rep_box a j.rep_X).mp h) fun x _ e => ?_
  rw [mul_one,← sq_abs x]
  exact pow_le_pow_left₀ (abs_nonneg _) e 2

theorem box.tail_zero {a b c : g.R} (h : X.box a) (k : Y.box b) (e : a+b+c ≤ 0) :
    X.tail Y c = 0 := by
  let j := X.joint Y
  rw [tail_eq_zero,j.rep_le (j.rep_shift c j.rep_X) j.rep_Y]
  refine j.ae_mono (j.ae_and.mpr ⟨(j.rep_box a j.rep_X).mp h,(j.rep_box b j.rep_Y).mp k⟩) fun x y he => ?_
  linarith [(abs_le.mp he.1).2,(abs_le.mp he.2).1]

theorem box.d_sq_le {a b : g.R} (h : X.box a) (k : Y.box b) :
    X.d Y ^ 2 ≤ (a+b) * X.d₁ Y := by
  let j := X.joint Y
  apply j.stat_le (j.stat_d j.rep_X j.rep_Y) (j.stat_mul (a+b) (j.stat_d₁ j.rep_X j.rep_Y))
  refine j.ae_mono (j.ae_and.mpr ⟨(j.rep_box a j.rep_X).mp h,(j.rep_box b j.rep_Y).mp k⟩) fun x y e => ?_
  rw [← sq_abs (x-y),sq]
  exact mul_le_mul_of_nonneg_right ((abs_sub x y).trans (add_le_add e.1 e.2)) (abs_nonneg _)

theorem subsingleton_of_mass_zero (h : V.mass = 0) : Subsingleton V.Pt := by
  constructor
  intro X Y
  let j := X.joint Y
  have d := j.strict j.stat_zero j.stat_mass (j.of_all fun _ _ => zero_le_one) h.le
  exact (j.rep_eq j.rep_X j.rep_Y).mpr (j.ae_mono d fun _ _ e => (zero_ne_one e).elim)

end Pt
end OAI.NumberTheory.RankCircuits.Arena
end
end

-- OAI.NumberTheory.RankCircuits.Tally.Core
section
namespace OAI.NumberTheory.RankCircuits.Tally.Engine

structure Kit (K : Type*) where
  add : K → K → K
  sub : K → K → K
  mul : K → K → K
  div : K → K → K
  neg : K → K
  inv : K → K
  zero : K
  one : K
  pow : K → Nat → K
  two : Nat

abbrev kit (K : Type*) [Field K] : Kit K :=
  ⟨HAdd.hAdd, HSub.hSub, HMul.hMul, HDiv.hDiv, Neg.neg, Inv.inv, 0, 1, HPow.hPow, 2⟩

end OAI.NumberTheory.RankCircuits.Tally.Engine
end

-- OAI.NumberTheory.RankCircuits.Tally.Normal
section
namespace OAI.NumberTheory.RankCircuits.Tally.Engine

namespace Rule

variable {K : Type*} [Field K]

theorem addL (x y z : K) : (x + y) * z = x * z + y * z := add_mul x y z
theorem addR (x y z : K) : z * (x + y) = z * x + z * y := mul_add z x y
theorem subL (x y z : K) : (x - y) * z = x * z - y * z := sub_mul x y z
theorem subR (x y z : K) : z * (x - y) = z * x - z * y := mul_sub z x y
theorem negL (x z : K) : (-x) * z = -(x * z) := neg_mul x z
theorem negR (x z : K) : z * (-x) = -(z * x) := mul_neg z x

theorem leftL (c x z : K) : (c * x) * z = c * (x * z) := mul_assoc c x z
theorem leftR (c x z : K) : z * (c * x) = c * (z * x) := mul_left_comm z c x
theorem rightL (c x z : K) : (x * c) * z = (x * z) * c := mul_right_comm x c z
theorem rightR (c x z : K) : z * (x * c) = (z * x) * c := (mul_assoc z x c).symm
theorem divL (c x z : K) : (x / c) * z = (x * z) / c := by
  simpa only [div_eq_mul_inv] using rightL c⁻¹ x z
theorem divR (c x z : K) : z * (x / c) = (z * x) / c := by
  simpa only [div_eq_mul_inv] using rightR c⁻¹ x z

theorem comm (x y : K) : x * y = y * x := mul_comm x y
theorem inverse (x y : K) : x / y = x * y⁻¹ := div_eq_mul_inv x y
theorem square (x : K) : x ^ 2 = x * x := pow_two x

end Rule

end OAI.NumberTheory.RankCircuits.Tally.Engine
end

-- OAI.NumberTheory.RankCircuits.Tally.Atom
section
namespace OAI.NumberTheory.RankCircuits.Tally.Engine

universe u v

theorem argEq {K : Type u} {ι : Sort v} (S : (ι → K) → K) (f g : ι → K)
    (h : ∀ i, f i = g i) : S f = S g :=
  congrArg S (funext h)

end OAI.NumberTheory.RankCircuits.Tally.Engine
end

-- OAI.NumberTheory.RankCircuits.Tally.Bounds
section
namespace OAI.NumberTheory.RankCircuits.Tally

open Growth
open Summator (Valid mass)

universe u v
variable {K : Type u} [Field K] [LinearOrder K] {ι : Sort v}

class Attains (S : (ι → K) → K) [Summator S] (full : Bool)
    (Q : outParam ((ι → Prop) → Prop)) : Prop where
  sure {p} : (∀ i, p i) → Q p
  bound {p f} : Q p → Valid S f →
    (mass S = 0 ∧ S f = 0) ∨
    (0 < mass S ∧ ∃ i, p i ∧ S f ≤ mass S * f i)

namespace Attains

variable (S : (ι → K) → K) [Summator S] (full : Bool)
  {Q : (ι → Prop) → Prop} [t : Attains S full Q]
include t
variable {p : ι → Prop} {f g : ι → K}

theorem diff (h : Q p) (hf : Valid S f) (hg : Valid S g) :
    (mass S = 0 ∧ S f - S g = 0) ∨
    (0 < mass S ∧ ∃ i, p i ∧ S f - S g ≤ mass S * (f i - g i)) := by
  have k := Sums.sub S (Sums.self S f hf) (Sums.self S g hg)
  rw [← k.eq]
  exact t.bound h k.valid

variable [IsStrictOrderedRing K]

theorem le (h : Q p) (hf : Valid S f) (hg : Valid S g) (r : ∀ i, p i → f i ≤ g i) :
    S f ≤ S g := by
  rcases diff S full h hf hg with k | ⟨e,i,hi,k⟩
  · exact (sub_eq_zero.mp k.2).le
  · exact sub_nonpos.mp (k.trans (mul_nonpos_of_nonneg_of_nonpos e.le (sub_nonpos.mpr (r i hi))))

instance (priority := low) : Ascend S (· ≤ ·) full where
  Along := Q
  surely := t.sure
  lift _ {_ _} hf hg h := le S full h hf hg fun _ e => e

instance (priority := low) : Ascend S Eq full where
  Along := Q
  surely := t.sure
  lift _ {_ _} hf hg h := (le S full h hf hg fun _ e => e.le).antisymm
    (le S full h hg hf fun _ e => e.ge)

instance (priority := low) {m} [d : Display S m] : Ascend S (· < ·) full where
  Side := 0 < m
  Along := Q
  surely := t.sure
  lift pos {f g} hf hg h := by
    rw [d.eq_mass] at pos
    rcases diff S full h hf hg with k | ⟨e,i,hi,k⟩
    · exact (pos.ne' k.1).elim
    · exact sub_neg.mp (k.trans_lt (mul_neg_of_pos_of_neg e (sub_neg.mpr hi)))

theorem ale {s} (h : Q p) (hf : Valid S f) (hg : Valid S g)
    (small : Grow s (mass S) 1) (r : ∀ i, p i → AlmostLE s (f i) (g i)) :
    AlmostLE s (S f) (S g) := by
  rcases diff S full h hf hg with k | ⟨e,i,hi,k⟩
  · exact AlmostLE.of_le (sub_eq_zero.mp k.2).le
  · have d := ((r i hi).mul_left_nonneg e.le small).add (AlmostLE.refl (S g - mass S * g i))
    rw [add_sub_cancel] at d
    exact (AlmostLE.of_le (by linarith only [k])).trans d

instance (priority := low) (s) {m} [d : Display S m] : Ascend S (AlmostLE s) full where
  Side := Grow s m 1
  Along := Q
  surely := t.sure
  lift small {_ _} hf hg h := ale S full h hf hg (d.eq_mass ▸ small) fun _ e => e

instance (priority := low) (s) {m} [d : Display S m] : Ascend S (AlmostEq s) full where
  Side := Grow s m 1
  Along := Q
  surely := t.sure
  lift small {_ _} hf hg h :=
    (ale S full h hf hg (d.eq_mass ▸ small) fun _ e => e.le).antisymm
    (ale S full h hg hf (d.eq_mass ▸ small) fun _ e => e.symm.le)

end Attains
end OAI.NumberTheory.RankCircuits.Tally
end

-- OAI.NumberTheory.RankCircuits.NSA.CapMesh
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA.Scale
open Growth Filter ShelfModel Transfer Transfer.Prog Lift

def capMesh (G : Scale) (t : MeshIndex) := meshWeight t * G.v

variable {G : Scale}

theorem legal_capMesh : Legal G.capMesh := by
  refine legal_fun fun W x h => ?_
  have e : Plot (fun i => hval (x i)) :=
    plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W) (legal_auto horizonN W)) h)
  exact Lift.plot_map₂ (fun a b : ℝ => a*b) (Lift.plot_map₂ (fun a b : ℝ => a/b)
    (Lift.plot_map (fun n : ℕ => (n : ℝ)) e) (legal_auto horizonH W)) (legal_auto G.v W)

theorem capMesh_nonneg (t : MeshIndex) : 0 ≤ G.capMesh t := by
  exact mul_nonneg (meshWeight_bounds t).1 G.v_pos.le

theorem capMesh_mod (t : MeshIndex) : G.Mod (G.capMesh t) := by
  exact (Mod.of_between G.mod_one (meshWeight_bounds t).1 (meshWeight_bounds t).2).mul (Grow.base_of_le le_rfl)

theorem capMesh_res_surject {x : G.R} (hx : 0 ≤ x) (h : x ≤ G.res G.v) :
    ∃ t, G.res (G.capMesh t) = x := by
  obtain ⟨t,e⟩ := probeMesh_surject hx h
  refine ⟨t, ?_⟩
  unfold probeMesh probeDial res' at e
  unfold capMesh
  rw [res_mul (Mod.of_between G.mod_one (meshWeight_bounds t).1 (meshWeight_bounds t).2) (Grow.base_of_le le_rfl)]
  simpa only [zero_add, sub_zero] using e

end OAI.NumberTheory.RankCircuits.NSA.Scale
end
end

-- OAI.NumberTheory.RankCircuits.Lens.Eye
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA HX Growth

def NSA.Scale.eye (g G : Scale) : Obs G := ⟨min g G,min_le_right ..,1,zero_lt_one⟩

namespace HX

variable {g h G : Scale} {kx : Sig G} {C : HX G kx}

theorem Obs.eye_vanish {x : G.R} :
    (g.eye G).Vanish x ↔ g.Tiny x.val := by
  change (min g G).Tiny x.val ↔ _
  rcases le_total g G with e|e
  · rw [min_eq_left e]
  rw [min_eq_right e]
  refine ⟨fun h => ?_,fun h => h.mono e⟩
  have x0 : x = 0 := vanish_top.mp h
  rw [x0,Scale.R.val_zero]
  exact g.tiny_zero

variable {X : C.Obj} {U V : X.Sub}

theorem Obj.Sub.leAt_eye : LeAt (g.eye G) U V ↔ g.Tiny (U.leak V).val := by
  rw [leAt_iff_vanish, Obs.eye_vanish]

theorem LeAt.tiny (e : LeAt (g.eye G) U V) : g.Tiny (U.leak V).val := Obj.Sub.leAt_eye.mp e

theorem LeAt.weaken_eye (e : LeAt (g.eye G) U V) (hg : h ≤ g) : LeAt (h.eye G) U V := by
  exact Obj.Sub.leAt_eye.mpr (e.tiny.mono hg)

theorem EqAt.weaken_eye (e : EqAt (g.eye G) U V) (hg : h ≤ g) : EqAt (h.eye G) U V :=
  ⟨e.1.weaken_eye hg,e.2.weaken_eye hg⟩

theorem LeAt.approx_dim (e : LeAt (g.eye G) U V) : AlmostLE g.v U.dim.val V.dim.val := by
  refine (AlmostLE.of_le (Scale.R.val_le.mpr (U.dim_le_add_leak V))).trans ?_
  apply AlmostEq.le
  unfold AlmostEq
  rw [Scale.R.val_add,add_sub_cancel_left]
  exact e.tiny

theorem EqAt.approx_dim (e : EqAt (g.eye G) U V) : AlmostEq g.v U.dim.val V.dim.val := by
  exact e.1.approx_dim.antisymm e.2.approx_dim


private theorem tiny_reverse_dim {a b c : Hy ℝ}
    (h : g.Tiny (b-c)) (e : AlmostLE g.v a b) (p : 0 ≤ a-c) :
    g.Tiny (a-c) := by
  have he : g.Tiny (max (a-b) 0) := e
  have u : a-c ≤ max (a-b) 0 + (b-c) := by
    calc
      a-c = (a-b)+(b-c) := (sub_add_sub_cancel a b c).symm
      _ ≤ _ := add_le_add_left (le_max_left _ _) _
  have v := he.add h
  have l : |a-c| ≤ |max (a-b) 0 + (b-c)| := by
    rw [abs_of_nonneg p,abs_of_nonneg (p.trans u)]
    exact u
  exact Grow.trans_much (Grow.of_abs_le l) v

theorem LeAt.eq_of_approx_dim (e : LeAt (g.eye G) U V)
    (d : AlmostLE g.v V.dim.val U.dim.val) : EqAt (g.eye G) U V := by
  refine ⟨e, Obj.Sub.leAt_eye.mpr ?_⟩
  have u := e.tiny
  have v := (Scale.R.val_le (x:=(0:G.R)) (y:=V.leak U)).mpr (V.leak_nonneg U)
  rw [Obj.Sub.leak, Scale.R.val_sub,inf_comm U V] at u
  rw [Obj.Sub.leak, Scale.R.val_sub,Scale.R.val_zero] at v
  rw [Obj.Sub.leak, Scale.R.val_sub]
  exact tiny_reverse_dim (a:=V.dim.val) (b:=U.dim.val) (c:=(V ⊓ U).dim.val) u d v

end HX
end OAI.NumberTheory.RankCircuits
end
end

-- OAI.NumberTheory.RankCircuits.Tally.NSAOps
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Tally

open Growth NSA NSA.HMeasure

universe u v
variable {I : Obj.{u}} {J : Obj.{v}} {G : Scale} (μ : HMeasure I)

abbrev moderateRes (G : Scale) (x : (fixed Real)) (_ : G.Mod x) : G.R := G.res x

theorem legal_moderateRes : Legal (moderateRes G) := Scale.legal_res'

class Support (μ : HMeasure I) (s : outParam (HFinset I)) : Prop where
  eq : supp μ = s

instance (priority := low) : Support μ (supp μ) := ⟨rfl⟩

instance (s : HFinset I) : Support (count s) s := ⟨supp_count s⟩

variable [SlimSupport μ]

section Hyper

instance : Summator (heval μ) where
  Valid := Legal
  valid_const x := legalK x
  valid_add hf hg := legalR₂ (· + ·) hf hg
  valid_mul x {_} hf := legalR₂ (· * ·) (legalK x) hf
  mass := mass μ
  map_const := heval_const μ
  map_add := heval_add μ
  map_mul x {_} := heval_mul μ x

instance (priority := low) : Display (heval μ) (mass μ) := ⟨rfl⟩

instance (P : HDist I) [SlimSupport (HDist.measure P)] : Display (hexpect P) 1 := ⟨(HDist.mass_eq P).symm⟩

instance (s : HFinset I) [SlimSupport (count s)] : Display (hsumOn s) (HFinset.card s : (fixed Real)) :=
  ⟨(mass_count s).symm⟩

instance (priority := high) [HFinite I] [Testable I] : Display (hsum (I:=I)) (hcard I : (fixed Real)) :=
  ⟨(by rw [← HFinset.card_univ]; exact (mass_count _).symm)⟩

instance {s} [h : Support μ s] : Attains (heval μ) false (fun p => ∀ i ∈ s, p i) where
  sure k i _ := k i
  bound {p f} hp hf := by
    rcases heval_bounds μ hf with b | ⟨pos,_,_,i,hi,_,b⟩
    · exact .inl b
    · exact .inr ⟨pos,i,hp i (h.eq ▸ hi),b⟩

instance (ν : HMeasure J) [SlimSupport ν] :
    Exchange (heval μ) (heval ν) where
  Side := Legal
  swap {f} h _ := ⟨h.flipPair.innerEval ν, (heval_comm ν μ h).symm⟩

end Hyper

section Residue

instance [G.ModMass μ] : Summator (reval (G:=G) μ) where
  Valid := Legal
  valid_const x := legalK x
  valid_add hf hg := legal_bin Scale.legal_add hf hg
  valid_mul x {_} hf := legal_bin Scale.legal_mul (legalK x) hf
  mass := moderateRes G _ (G.mod_mass μ)
  map_const := reval_const μ
  map_add := reval_add μ
  map_mul x {_} := reval_mul μ x

instance (priority := low) [G.ModMass μ] :
    Display (reval μ) (moderateRes G _ (G.mod_mass μ)) := ⟨rfl⟩

instance (P : HDist I) [SlimSupport (HDist.measure P)] : Display (rexpect (G:=G) P) 1 := by
  constructor
  change 1 = G.res (mass (HDist.measure P))
  rw [HDist.mass_eq, Scale.res_one]

instance (s : HFinset I) [SlimSupport (count s)] [G.ModMass (count s)] :
    Display (reval (count s))
      (moderateRes G (HFinset.card s) (by rw [← mass_count]; exact G.mod_mass _)) :=
  ⟨congrArg G.res (mass_count s).symm⟩

instance (priority := high) [HFinite I] [Testable I] [G.ModMass (count (HFinset.univ I))] :
    Display (reval (count (HFinset.univ I))) (moderateRes G (hcard I)
      (by rw [← HFinset.card_univ, ← mass_count]; exact G.mod_mass _)) :=
  ⟨congrArg G.res (by rw [mass_count, HFinset.card_univ])⟩

variable [G.ModMass μ]

theorem interval {f : I → G.R} (hf : Legal f) :
    (G.res (mass μ) = 0 ∧ reval μ f = 0) ∨
    (0 < G.res (mass μ) ∧ ∃ i ∈ supp μ, reval μ f ≤ G.res (mass μ) * f i) := by
  have e : 0 ≤ G.res (mass μ) := by
    rw [← reval_one μ]
    exact reval_nonneg μ (legalK 1) (fun _ => zero_le_one)
  have : Testable (SupportObj μ) := SlimSupport.test
  by_cases ne : Nonempty (SupportObj μ)
  · have l : Legal (fun i : SupportObj μ => f (ival i)) := legal_subfun hf
    obtain ⟨j,hj⟩ := l.exists_max
    have u : reval μ f ≤ G.res (mass μ) * f (ival j) := by
      rw [← reval_const]
      refine reval_mono_on μ hf (legalK _) fun i hi => ?_
      simpa using hj (isub i (HFinset.mem_pred.mpr hi))
    rcases e.eq_or_lt with z|p
    · have n : Legal (fun i : SupportObj μ => -f (ival i)) :=
        legal_fun fun _ _ h => Scale.legal_neg.map (l.map h)
      obtain ⟨k,hk⟩ := n.exists_max
      have d : G.res (mass μ) * f (ival k) ≤ reval μ f := by
        rw [← reval_const]
        refine reval_mono_on μ (legalK _) hf fun i hi => ?_
        simpa using hk (isub i (HFinset.mem_pred.mpr hi))
      rw [← z,zero_mul] at u d
      exact .inl ⟨z.symm,u.antisymm d⟩
    · exact .inr ⟨p,_,HFinset.mem_pred.mp (ival_mem j),u⟩
  · have emp (i : I) (h : i ∈ supp μ) : False :=
      ne ⟨isub i (HFinset.mem_pred.mpr h)⟩
    left
    constructor
    · rw [← reval_one μ,← reval_zero μ]
      exact reval_congr μ (legalK _) (legalK _) fun i h => (emp i h).elim
    · rw [← reval_zero μ]
      exact reval_congr μ hf (legalK _) fun i h => (emp i h).elim

instance {s} [h : Support μ s] :
    Attains (reval (G:=G) μ) false (fun p => ∀ i ∈ s, p i) where
  sure k i _ := k i
  bound {p f} hp hf := by
    rcases interval μ hf with b | ⟨pos,i,hi,b⟩
    · exact .inl b
    · exact .inr ⟨pos,i,hp i (h.eq ▸ hi),b⟩

instance (ν : HMeasure J) [SlimSupport ν] [G.ModMass ν] :
    Exchange (reval (G:=G) μ) (reval ν) where
  Side := Legal
  swap {f} h _ := ⟨h.flipPair.innerReval ν, (reval_comm ν μ h).symm⟩

end Residue

end OAI.NumberTheory.RankCircuits.Tally
end
end

-- OAI.NumberTheory.RankCircuits.Tally.NSA
section

namespace OAI.NumberTheory.RankCircuits.Tally.Engine

open NSA Growth

theorem strict_prob {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    (0 : K) < 1 := zero_lt_one

end OAI.NumberTheory.RankCircuits.Tally.Engine
end
-- OAI.NumberTheory.RankCircuits.Flags.AE
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA
open Tally Growth HMeasure Filter Classical

universe u v
variable {I : Obj.{u}} [Testable I]


theorem legal_switch {α : Type v} {R : Space} [Law α R] {p : I → Prop}
    [∀ i, Decidable (p i)] {x y : I → α} (l : Legal p) (hx : Legal x) (hy : Legal y) :
    Legal (fun i => if p i then x i else y i) :=
  legal_fun fun _ _ h => plot_ite (l.map h) (hx.map h) (hy.map h)

theorem legal_miss {p : I → Prop} (l : Legal p) {G : Scale} :
    Legal (fun i => if p i then 0 else (1 : G.R)) :=
  legal_switch l (legalK _) (legalK _)

def Scale.ae (G : Scale) (μ : HMeasure I) [G.ModMass μ] : Filter I where
  sets := {s | ∃ q : I → Prop, Legal q ∧
    reval μ (fun i => if q i then 0 else (1 : G.R)) ≤ 0 ∧ (∀ i, q i → i ∈ s)}
  univ_sets := ⟨fun _ => True,legalK _,by simp,by simp⟩
  sets_of_superset := fun ⟨q,l,e,h⟩ k => ⟨q,l,e,fun i b => k (h i b)⟩
  inter_sets := by
    rintro _ _ ⟨q,l,e,h⟩ ⟨q',l',e',h'⟩
    refine ⟨fun i => q i ∧ q' i,(l.predicate.and l'.predicate).legal,?_,fun i b => ⟨h i b.1,h' i b.2⟩⟩
    refine le_trans ?_ (add_nonpos e e')
    have y : Legal (fun i => q i ∧ q' i) := (l.predicate.and l'.predicate).legal
    rw [← reval_add μ (legal_miss l) (legal_miss l')]
    apply reval_mono μ (legal_miss y) (legal_bin Scale.legal_add (legal_miss l) (legal_miss l'))
    intro i
    by_cases a : q i <;> by_cases b : q' i <;> simp [a,b]

variable {G : Scale} {μ : HMeasure I} [G.ModMass μ]

theorem ae_interval {p : I → Prop} (hp : ∀ᶠ i in G.ae μ, p i)
    {f : I → G.R} (hf : Legal f) :
    (G.res (mass μ) = 0 ∧ reval μ f = 0) ∨
    (0 < G.res (mass μ) ∧ ∃ i, p i ∧ reval μ f ≤ G.res (mass μ) * f i) := by
  obtain ⟨q,l,e,h⟩ := hp
  rcases Tally.interval μ hf with k|⟨pos,x,_,_⟩
  · exact .inl k
  have : Nonempty I := ⟨x⟩
  obtain ⟨a,b⟩ := hf.exists_max
  obtain ⟨c,d⟩ := hf.exists_min
  let n := f a - f c + 1
  let g i := f i - n * (if q i then 0 else 1)
  have lg : Legal g := legal_bin Scale.legal_sub hf
    (legal_bin Scale.legal_mul (legalK n) (legal_miss l))
  have fg : reval μ f ≤ reval μ g := by
    unfold g
    rw [reval_sub μ hf (legal_bin Scale.legal_mul (legalK n) (legal_miss l)),
      reval_mul μ n (legal_miss l)]
    exact le_sub_iff_add_le.mpr (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
      (add_nonneg (sub_nonneg.mpr (b c)) zero_le_one) e))
  rcases Tally.interval μ lg with k|⟨_,i,_,k⟩
  · exact (pos.ne' k.1).elim
  have lo : G.res (mass μ) * f c ≤ reval μ f := by
    rw [← reval_const]
    exact reval_mono μ (legalK _) hf d
  have qi : q i := by
    by_contra z
    have : g i < f c := by unfold g; rw [ite_eq_right z]; unfold n; linarith only [b i]
    exact (mul_lt_mul_of_pos_left this pos).not_ge (lo.trans (fg.trans k))
  exact .inr ⟨pos,i,h i qi, fg.trans (by simpa [g,qi] using k)⟩

instance : Attains (reval (G:=G) μ) true (fun p => ∀ᶠ i in G.ae μ, p i) where
  sure h := Eventually.of_forall h
  bound h k := ae_interval h k


theorem reval_ae_le {f g : I → G.R} (lf : Legal f) (lg : Legal g)
    (h : ∀ᶠ i in G.ae μ, f i ≤ g i) : reval μ f ≤ reval μ g :=
  Attains.le (reval (G:=G) μ) true (p := fun i => f i ≤ g i) h lf lg (fun _ e => e)

theorem reval_ae_eq {f g : I → G.R} (lf : Legal f) (lg : Legal g)
    (h : ∀ᶠ i in G.ae μ, f i = g i) : reval μ f = reval μ g :=
  (reval_ae_le lf lg (h.mono (fun _ e => e.le))).antisymm
    (reval_ae_le lg lf (h.mono (fun _ e => e.ge)))

theorem ae_iff_legal {p : I → Prop} (lp : Legal p) :
    (∀ᶠ i in G.ae μ, p i) ↔
      reval μ (fun i => if p i then 0 else (1 : G.R)) ≤ 0 := by
  refine ⟨fun h => ?_,fun h => ⟨p,lp,h,fun _ b => b⟩⟩
  refine le_trans ?_ (reval_zero μ).le
  exact reval_ae_le (legal_miss lp) (legalK _) (h.mono fun i hi => (if_pos hi).le)

theorem Scale.ae_supp (G : Scale) (μ : HMeasure I) [G.ModMass μ] :
    ∀ᶠ i in G.ae μ, i ∈ supp μ := by
  have l : Legal (fun i => i ∈ supp μ) :=
    IsPredicate.legal ⟨HFinset.pred (supp μ), fun _ => HFinset.mem_pred.symm⟩
  rw [ae_iff_legal l]
  refine le_trans ?_ (reval_zero μ).le
  exact reval_mono_on μ (legal_miss l) (legalK _) (fun i h => (if_pos h).le)

theorem ae_neBot_iff : (G.ae μ).NeBot ↔ 0 < G.res (mass μ) := by
  rw [← frequently_true_iff_neBot]
  change (¬∀ᶠ _ in G.ae μ, ¬True) ↔ _
  rw [ae_iff_legal (legalK _)]
  simp

instance (P : HDist I) : (G.ae (HDist.measure P)).NeBot := by simp [ae_neBot_iff]

theorem ae_tiny_of_nonneg {f : I → (fixed Real)} (lf : Legal f) (p : ∀ i, 0 ≤ f i)
    (m : G.Tiny (heval μ f)) :
    ∀ᶠ i in G.ae μ, G.Tiny (f i) := by
  obtain ⟨ε,e,t⟩ := G.exists_tiny
  let b := hsqrt (heval μ f + ε)
  have n : 0 ≤ heval μ f := by
    rw [← heval_zero μ]
    exact heval_mono μ (legalK _) lf p
  have sqb : b*b = heval μ f + ε := by
    rw [← sq, (trop_hsqrt _).2,max_eq_left (add_nonneg n e.le)]
  have pb : 0 < b := lt_of_le_of_ne (trop_hsqrt _).1 (by
    intro h
    rw [← h,zero_mul] at sqb
    exact (add_pos_of_nonneg_of_pos n e).ne sqb)
  have tb : G.Tiny b := by
    intro k
    have v := k.mul k
    rw [one_mul,sqb] at v
    exact (m.add t) v
  let g (i) : (fixed Real) := if f i ≤ b then 0 else 1
  have l : Legal (fun i => f i ≤ b) := legal_fun fun W _ h =>
    legal_truth.map (Lift.plot_map₂ (fun a b : ℝ => a ≤ b) (lf.map h) (legal_auto b W))
  have lg : Legal g := legal_switch l (legalK _) (legalK _)
  have k : b * heval μ g ≤ heval μ f := by
    rw [← heval_mul μ b lg]
    apply heval_mono μ (legalR₂ (· * ·) (legalK b) lg) lf
    intro i
    change b * g i ≤ f i
    unfold g
    split
    · rw [mul_zero]; exact p i
    · rw [mul_one]; exact le_of_not_ge ‹_›
  have u : heval μ g < b :=
    lt_of_mul_lt_mul_left (k.trans_lt (show heval μ f < b*b by rw [sqb]; exact lt_add_of_pos_right _ e)) pb.le
  have nn : 0 ≤ heval μ g := by
    rw [← heval_zero μ]
    apply heval_mono μ (legalK _) lg
    intro i
    unfold g
    split <;> norm_num
  refine ⟨fun i => f i ≤ b,l,?_,fun i h => ?_⟩
  · have a := reval_approx μ (g := g) lg
      (f := fun i => if f i ≤ b then 0 else (1 : G.R))
      (by intro i; unfold g; split <;> exact AlmostEq.refl _)
    have t' : AlmostEq G.v (heval μ g) (0 : G.R).val := by
      unfold AlmostEq
      rw [Scale.R.val_zero,sub_zero]
      exact Grow.trans_much (Grow.of_abs_le (by rw [abs_of_nonneg nn,abs_of_pos pb]; exact u.le)) tb
    exact (Scale.R.eq_iff.mpr (a.symm.trans t')).le
  · exact Grow.trans_much (Grow.of_abs_le (by rw [abs_of_nonneg (p i),abs_of_pos pb]; exact h)) tb

theorem reval_eq_zero_iff {f : I → G.R} (lf : Legal f)
    (p : ∀ᶠ i in G.ae μ, 0 ≤ f i) :
    reval μ f = 0 ↔ ∀ᶠ i in G.ae μ, f i = 0 := by
  refine ⟨fun e => ?_,fun h => (reval_ae_eq lf (legalK _) h).trans (reval_zero μ)⟩
  obtain ⟨g,u⟩ := lf.approxRes
  have a : reval μ (fun i => |f i|) = reval μ f :=
    reval_ae_eq (legal_fun fun _ _ z => Scale.legal_abs.map (lf.map z)) lf
      (p.mono fun _ hi => abs_of_nonneg hi)
  have lg : Legal (fun i => |g i|) :=
    legal_fun fun _ _ z => legal_abs.map ((legal_ieval_const g).map z)
  have m : G.Tiny (heval μ (fun i => |g i|)) := by
    have k := reval_approx μ (g := fun i => |g i|) (f := fun i => |f i|) lg
      (fun i => (u i).abs)
    rw [a,e,Scale.R.val_zero] at k
    unfold AlmostEq at k
    rwa [sub_zero] at k
  refine (ae_tiny_of_nonneg lg (fun _ => abs_nonneg _) m).mono fun i h => ?_
  apply Scale.R.eq_iff.mpr
  apply (u i).symm.trans
  unfold AlmostEq
  rw [Scale.R.val_zero,sub_zero]
  exact Grow.trans_much (Grow.of_abs_le (abs_abs _).ge) h

theorem ae_eq_of_reval_ge {f g : I → G.R} (lf : Legal f) (lg : Legal g)
    (h : ∀ᶠ i in G.ae μ, f i ≤ g i) (e : reval μ g ≤ reval μ f) :
    ∀ᶠ i in G.ae μ, f i = g i := by
  have b : reval μ f ≤ reval μ g := reval_ae_le lf lg h
  exact ((reval_eq_zero_iff (f := fun i => g i - f i) (legal_bin Scale.legal_sub lg lf)
    (h.mono fun _ hi => sub_nonneg.mpr hi)).mp (by rw [reval_sub _ lg lf,e.antisymm b,sub_self])).mono
    fun _ hi => (sub_eq_zero.mp hi).symm

theorem ae_iff_tiny {p : I → Prop} (lp : Legal p) :
    (∀ᶠ i in G.ae μ, p i) ↔ G.Tiny (heval μ (fun i => if p i then 0 else 1)) := by
  rw [ae_iff_legal lp]
  have n : 0 ≤ reval μ (fun i => if p i then 0 else (1 : G.R)) := by
    apply reval_nonneg μ (legal_miss lp)
    intro i
    split <;> norm_num
  have k := reval_approx μ (f := fun i => if p i then 0 else (1 : G.R))
    (g := fun i => if p i then 0 else 1) (legal_switch lp (legalK _) (legalK _))
    (by intro i; split <;> exact AlmostEq.refl _)
  rw [show (reval μ (fun i => if p i then 0 else (1 : G.R)) ≤ 0) ↔
    reval μ (fun i => if p i then 0 else (1 : G.R)) = 0 from ⟨fun h => h.antisymm n,Eq.le⟩,
    Scale.R.eq_iff,← k.congr (AlmostEq.refl _)]
  simp only [AlmostEq,Scale.R.val_zero,sub_zero,Scale.Tiny]

theorem ae_mono {g : Scale} [g.ModMass μ] (h : g ≤ G) :
    g.ae μ ≤ G.ae μ := by
  rintro s ⟨q,l,e,r⟩
  have m := (ae_iff_tiny l).mp ((ae_iff_legal l).mpr e)
  exact ((ae_iff_tiny (G := g) (μ := μ) l).mpr (m.mono h)).mono r

end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.RankCircuits.Flags.Grain
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA
open Growth Filter ShelfModel Transfer Transfer.Prog Lift

structure Grain (G : Scale) where
  points : HFinset (fixed Real)
  light : G.Light points
  nonempty : ∃ x, x ∈ points
  mod : ∀ {x}, x ∈ points → G.Mod x

namespace Grain
variable {G : Scale}

instance : Law (Grain G) (internalSpace Dyn.{0}) := Law.pull points
instance : AllLegal (Grain G) := ⟨fun s => legal_all s.points⟩

instance instLight (s : Grain G) : G.Light s.points := s.light
theorem legal_points : Legal (@points G) := legal_fun fun _ _ hx => hx
theorem legal_mk : Legal (@Grain.mk G) := by
  exact legal_fun fun _ _ hx => plot_fun fun _ r _ _ => plot_fun fun _ t _ _ =>
    plot_fun fun _ u _ _ => ((hx.reindex r).reindex t).reindex u

variable {s t : Grain G} {x y : (fixed Real)}

instance : Membership (fixed Real) (Grain G) := ⟨fun s x => x ∈ s.points⟩

def index (s : Grain G) := ISub (HFinset.pred s.points)

def weight (s : Grain G) (i : s.index) := ival i

instance : G.Small s.index := G.light_small _

@[simp] theorem weight_mem (i : s.index) : s.weight i ∈ s :=
  HFinset.mem_pred.mp (ival_mem i)

theorem weight_mod (i : s.index) : G.Mod (s.weight i) :=
  s.mod (weight_mem i)

theorem exists_weight_eq (h : x ∈ s) : ∃ i, s.weight i = x :=
  ⟨isub x (HFinset.mem_pred.mpr h), ival_isub ..⟩

def card (s : Grain G) := hcard s.index

theorem card_mod (s : Grain G) : G.Mod s.card := G.small_mod _

def low (s : Finset ℝ) : ℝ := if h : s.Nonempty then s.min' h else 0
def high (s : Finset ℝ) : ℝ := if h : s.Nonempty then s.max' h else 0


theorem points_type : HFinset (fixed ℝ) = fixed (Finset ℝ) :=
  ((rep_hFinset (rep_std .first ℝ)).eq_iff (rep_std _ (Finset ℝ))).mpr
    (Eventually.of_forall fun _ => rfl)

def pointSet (s : Grain G) : Hy (Finset ℝ) := itransport _ _ points_type s.points

theorem point_rep {j : Stage} {S : Sample → Finset ℝ} (t : Rep j s.points S) :
    Rep j s.pointSet S :=
  rep_itransport (rep_hFinset (rep_std _ ℝ)) (rep_std _ (Finset ℝ)) points_type
    (fun _ => rfl) t

def lo (s : Grain G) : (fixed Real) := Lift.map low s.pointSet
def hi (s : Grain G) : (fixed Real) := Lift.map high s.pointSet

theorem point_ne {j : Stage} {S : Sample → Finset ℝ} (t : Rep j s.points S) :
    ∀ᶠ n in base j, (S n).Nonempty := by
  exact (tr_ex (fixed ℝ) _ (fun x => x ∈ s.points) (fun n x => x ∈ S n) (rep_std _ ℝ)
    (fun _ z _ hx => HFinset.rep_mem (rep_std _ ℝ) (t.reidx z) hx)).mp s.nonempty

@[simp] theorem lo_mem (s : Grain G) : s.lo ∈ s := by
  obtain ⟨p,S,t⟩ := (rep_hFinset (rep_std .first ℝ)).exists_rep s.points
  apply (HFinset.rep_mem (rep_std _ ℝ) t (rep_map low (s.point_rep t))).mpr
  exact (s.point_ne t).mono fun _ h => by rw [low,dif_pos h]; exact Finset.min'_mem ..

@[simp] theorem hi_mem (s : Grain G) : s.hi ∈ s := by
  obtain ⟨p,S,t⟩ := (rep_hFinset (rep_std .first ℝ)).exists_rep s.points
  apply (HFinset.rep_mem (rep_std _ ℝ) t (rep_map high (s.point_rep t))).mpr
  exact (s.point_ne t).mono fun _ h => by rw [high,dif_pos h]; exact Finset.max'_mem ..

theorem lo_mod (s : Grain G) : G.Mod s.lo := s.mod s.lo_mem
theorem hi_mod (s : Grain G) : G.Mod s.hi := s.mod s.hi_mem

theorem lo_le (h : x ∈ s) : s.lo ≤ x := by
  obtain ⟨p,S,t⟩ := (rep_hFinset (rep_std .first ℝ)).exists_rep s.points
  obtain ⟨z,X,hx⟩ := (rep_std p.stage ℝ).exists_rep x
  have t := t.reidx z
  apply (ple (rep_map low (s.point_rep t)) hx).mpr
  refine ((HFinset.rep_mem (rep_std _ ℝ) t hx).mp h).mono fun i h => ?_
  rw [low,dif_pos (show (S (z i)).Nonempty from ⟨_,h⟩)]
  exact Finset.min'_le _ _ h

theorem le_hi (h : x ∈ s) : x ≤ s.hi := by
  obtain ⟨p,S,t⟩ := (rep_hFinset (rep_std .first ℝ)).exists_rep s.points
  obtain ⟨z,X,hx⟩ := (rep_std p.stage ℝ).exists_rep x
  have t := t.reidx z
  apply (ple hx (rep_map high (s.point_rep t))).mpr
  refine ((HFinset.rep_mem (rep_std _ ℝ) t hx).mp h).mono fun i h => ?_
  rw [high,dif_pos (show (S (z i)).Nonempty from ⟨_,h⟩)]
  exact Finset.le_max' _ _ h

theorem lo_le_hi (s : Grain G) : s.lo ≤ s.hi := lo_le s.hi_mem

instance : Nonempty s.index := (exists_weight_eq s.lo_mem).nonempty

instance : HasSubset (Grain G) := ⟨fun s t => ∀ ⦃x⦄, x ∈ s → x ∈ t⟩

def single (x : (fixed Real)) (m : G.Mod x) : Grain G :=
  ⟨{x}, inferInstance, ⟨x, HFinset.mem_singleton.mpr rfl⟩,
    fun h => (HFinset.mem_singleton.mp h).symm ▸ m⟩

theorem legal_single : Legal (@single G) := by
  refine legal_fun fun _ x h => plot_fun fun W r _ _ => ?_
  change Plot (fun i => HFinset.sing (x (r i)))
  exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W)
    (legal_auto (fixed ℝ) W)) (h.reindex r))

@[simp] theorem mem_single (m : G.Mod x) : y ∈ single x m ↔ y = x :=
  HFinset.mem_singleton

@[simp] theorem single_lo (m : G.Mod x) : (single x m).lo = x :=
  (mem_single m).mp (lo_mem _)
@[simp] theorem single_hi (m : G.Mod x) : (single x m).hi = x :=
  (mem_single m).mp (hi_mem _)

instance : Union (Grain G) := ⟨fun s t =>
  ⟨s.points ∪ t.points, inferInstance,
    ⟨_, HFinset.mem_union.mpr (.inl s.lo_mem)⟩,
    fun h => (HFinset.mem_union.mp h).elim s.mod t.mod⟩⟩

@[simp] theorem mem_union : x ∈ s ∪ t ↔ x ∈ s ∨ x ∈ t :=
  HFinset.mem_union

theorem legal_union : Legal (fun s t : Grain G => s ∪ t) := by
  refine legal_fun fun _ s h => plot_fun fun W r t k => ?_
  change Plot (fun i => (s (r i)).points ∪ (t i).points)
  exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _
    (legal_auto empty W) (legal_auto (fixed ℝ) W)) ((legal_points.map h).reindex r)) (legal_points.map k))

theorem subset_union_left : s ⊆ s ∪ t := fun _ h => mem_union.mpr (.inl h)
theorem subset_union_right : t ⊆ s ∪ t := fun _ h => mem_union.mpr (.inr h)

section
variable {I : Obj.{0}}


def pointsOf (w : HFinset I) (r : Arr I (fixed ℝ)) : HFinset (fixed ℝ) :=
  Prog.read ((ρ : ((ρ : ((_ : PUnit.{1}) × Type)) × (Finset ρ.2))) × (ρ.1.2 → ℝ))
    (fun _ => Finset ℝ) (fun ρ => ρ.1.2.image ρ.2)
    (push _ _ (Arr I (fixed ℝ)) (push _ _ (HFinset I) (push _ _ (fixed (Type 0)) empty I) w) r)
    (HFinset (fixed ℝ)) (by
      obtain ⟨j,A,a⟩ := exists_rep_hy I
      obtain ⟨p,U,u⟩ := (rep_hFinset a).exists_rep w
      obtain ⟨q,F,t⟩ := (rep_arr (a.reidx p) (rep_std _ ℝ)).exists_rep r
      exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
        (models_push _ _ _ _ _ _ _ (models_empty (j:=q.stage)) ((a.reidx p).reidx q))
        (u.reidx q)) t) (rep_hFinset (rep_std _ ℝ)))

theorem rep_pointsOf {j : Stage} {A : Sample → Type} (a : Rep j I A)
    {w : HFinset I} {U : ∀ n, Finset (A n)} (u : Rep j w U)
    {r : Arr I (fixed ℝ)} {F : ∀ n, A n → ℝ} (t : Rep j r F) :
    Rep j (pointsOf w r) (fun n => (U n).image (F n)) :=
  Prog.rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) a) u) t)

def imagePoints [HFinite I] (f : I → (fixed Real)) : HFinset (fixed Real) :=
  pointsOf (HFinset.univ I) (opack f)

theorem mem_imagePoints [HFinite I] [Testable I] {f : I → (fixed Real)} (l : Legal f) :
    x ∈ imagePoints f ↔ ∃ i, f i = x := by
  obtain ⟨f,rfl⟩ := l.internal
  unfold imagePoints
  rw [opack_arr]
  obtain ⟨j,A,a⟩ := exists_rep_hy I
  obtain ⟨r,F,t⟩ := (rep_arr a (rep_std _ ℝ)).exists_rep f
  obtain ⟨s,X,hx⟩ := (rep_std r.stage ℝ).exists_rep x
  have a := (a.reidx r).reidx s
  have t := t.reidx s
  obtain ⟨z,_,e⟩ := reindex_of_eventually ((rep_finite a).mp (inferInstance : HFinite I).out)
  have a := a.reidx z
  have t := t.reidx z
  have hx := hx.reidx z
  have h := HFinset.rep_allS a (inferInstance : HFinite I).out e
  refine (HFinset.rep_mem (rep_std _ ℝ) (rep_pointsOf a h t) hx).trans ?_
  have k := tr_ex I _ (fun i => f i = x) (fun n i => F (s (z n)) i = X (z n)) a
    (fun _ v _ hv => (rep_ieval (a.reidx v) (rep_std _ ℝ) (t.reidx v) hv).eq_iff (hx.reidx v))
  refine Iff.trans (eventually_congr (Eventually.of_forall fun n => ?_)) k.symm
  letI := e n
  letI := Fintype.ofFinite (A (r (s (z n))))
  simp only [Finset.mem_image, Finset.mem_univ, true_and]

theorem card_imagePoints [HFinite I] (f : I → (fixed Real)) :
    (HFinset.card (imagePoints f) : (fixed Real)) ≤ hcard I := by
  obtain ⟨j,A,a⟩ := exists_rep_hy I
  obtain ⟨r,F,t⟩ := (rep_arr a (rep_std _ ℝ)).exists_rep (opack f)
  have a := a.reidx r
  obtain ⟨z,_,e⟩ := reindex_of_eventually ((rep_finite a).mp (inferInstance : HFinite I).out)
  have a := a.reidx z
  have h := HFinset.rep_allS a (inferInstance : HFinite I).out e
  have u := HFinset.rep_card (rep_std _ ℝ) (rep_pointsOf a h (t.reidx z))
  apply (ple (phnat (α:=ℝ) u) (phnat (rep_hcard a))).mpr
  refine Eventually.of_forall fun n => ?_
  letI := e n
  letI := Fintype.ofFinite (A (r (z n)))
  rw [Nat.card_eq_fintype_card,← Finset.card_univ]
  exact_mod_cast Finset.card_image_le

theorem plot_imagePoints {W : Probe} {A : W → Obj.{0}} [∀ i, HFinite (A i)]
    [∀ i, Testable (A i)] {f : ∀ i, A i → fixed ℝ} (h : Plot A) (l : Plot f) :
    Plot (fun i => imagePoints (f i)) :=
  plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W) h)
    (Scale.plot_univ h)) (plot_opack h (legal_auto (fixed ℝ) W) l))

variable [G.Small I] [Nonempty I]

def image (f : I → (fixed Real)) (m : ∀ i, G.Mod (f i)) (l : Legal f := by assumption) : Grain G :=
  have := G.small_hFinite I
  have := Scale.Small.testable G I
  ⟨imagePoints f,
    ⟨Scale.Mod.of_between (G.small_mod I) (trop_hnatCast _) (card_imagePoints f)⟩,
    ⟨_,(mem_imagePoints l).mpr ⟨Classical.ofNonempty,rfl⟩⟩,
    fun h => let ⟨i,e⟩ := (mem_imagePoints l).mp h; e ▸ m i⟩

theorem legal_image : Legal (@image G) := by
  refine legal_fun fun W A h => plot_fun fun V r d _ => ?_
  have : ∀ i, G.Small (A (r i)) := d
  refine plot_fun fun P q _ _ => plot_fun fun Q z f l =>
    plot_fun fun T w _ _ => plot_fun fun L y _ _ => ?_
  have : ∀ i, HFinite (A (r (q (z i)))) := fun _ => G.small_hFinite _
  have : ∀ i, Testable (A (r (q (z i)))) := fun _ => Scale.Small.testable G _
  exact ((plot_imagePoints (((h.reindex r).reindex q).reindex z) l).reindex w).reindex y

@[simp] theorem mem_image {f : I → (fixed Real)} {m l} :
    x ∈ image (G := G) f m l ↔ ∃ i, f i = x :=
  have := G.small_hFinite I
  have := Scale.Small.testable G I
  mem_imagePoints l

end


theorem plot_index {W : Probe} {s : W → Grain G} (h : Plot s) :
    Plot (fun i => (s i).index) :=
  plot_readType _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W)
    (legal_auto (fixed ℝ) W)) (plot_pred (legal_auto (fixed ℝ) W) (legal_points.map h)))

theorem plot_weight {W : Probe} {s : W → Grain G} {k : ∀ i, (s i).index} (h : Plot s) (l : Plot k) :
    Plot (fun i => (s i).weight (k i)) :=
  HMeasure.plot_ival (legal_auto (fixed ℝ) W)
    (plot_pred (legal_auto (fixed ℝ) W) (legal_points.map h)) l

theorem legal_weight (s : Grain G) : Legal s.weight := HMeasure.legal_ival

theorem plot_img {W : Probe} {A : W → Obj.{0}} [∀ i, G.Small (A i)]
    {f : ∀ i, A i → fixed ℝ} (h : Plot A) (l : Plot f) :
    letI : ∀ i, HFinite (A i) := fun _ => G.small_hFinite _
    Plot (fun i => imagePoints (f i)) := by
  have : ∀ i, HFinite (A i) := fun _ => G.small_hFinite _
  have : ∀ i, Testable (A i) := fun _ => Scale.Small.testable G _
  exact plot_imagePoints h l

def map (s : Grain G) (f : (fixed Real) → (fixed Real)) (m : ∀ x ∈ s, G.Mod (f x))
    (l : Legal f := by assumption) : Grain G :=
  image (fun i => f (s.weight i)) (fun i => m _ (weight_mem i))
    (legal_fun fun _ _ h => l.map (s.legal_weight.map h))

theorem legal_map : Legal (@map G) := by
  refine legal_fun fun _ s h => plot_fun fun W r f l => plot_fun fun P q _ _ => plot_fun fun Q z _ _ => ?_
  have t := h.reindex r
  have k : Plot (fun i => fun u : (s (r i)).index => f i ((s (r i)).weight u)) :=
    plot_fun fun _ b _ w => (l.reindex b).app (plot_weight (t.reindex b) w)
  exact ((plot_img (G:=G) (plot_index t) k).reindex q).reindex z

@[simp] theorem mem_map {f : (fixed Real) → (fixed Real)} {m l} :
    y ∈ s.map f m l ↔ ∃ x ∈ s, f x = y := by
  rw [map,mem_image]
  refine ⟨fun ⟨i,e⟩ => ⟨_,weight_mem i,e⟩, ?_⟩
  rintro ⟨x,h,e⟩
  obtain ⟨i,rfl⟩ := exists_weight_eq h
  exact ⟨i,e⟩

local instance : Nonempty ((ProdObj s.index t.index)) :=
  ⟨ipair Classical.ofNonempty Classical.ofNonempty⟩
instance : Add (Grain G) := ⟨fun s t =>
  image (I := (ProdObj s.index t.index))
    (fun p => s.weight (ifst p) + t.weight (isnd p))
    (fun _ => (weight_mod _).add (weight_mod _))
    (legal_fun fun _ _ h => Lift.plot_map₂ (fun a b : ℝ => a+b)
      (s.legal_weight.map (first_internal.legal.map h))
      (t.legal_weight.map (second_internal.legal.map h)))⟩

theorem legal_add : Legal (fun s t : Grain G => s+t) := by
  refine legal_fun fun _ s h => plot_fun fun W r t k => ?_
  have h := h.reindex r
  have a := plot_index h
  have b := plot_index k
  have d : Plot (fun i => ProdObj (s (r i)).index (t i).index) :=
    plot_readType _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W) a) b)
  have u : Plot (fun i => fun p : ProdObj (s (r i)).index (t i).index =>
      (s (r i)).weight (ifst p) + (t i).weight (isnd p)) := by
    refine plot_fun fun Z w p e => ?_
    exact Lift.plot_map₂ (fun a b : ℝ => a+b)
      (plot_weight (h.reindex w) (k := fun i => ifst (p i)) (plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty Z)
      (a.reindex w)) (b.reindex w)) e)))
      (plot_weight (k.reindex w) (k := fun i => isnd (p i)) (plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty Z)
      (a.reindex w)) (b.reindex w)) e)))
  exact plot_img (G:=G) d u

@[simp] theorem mem_add : x ∈ s+t ↔ ∃ a ∈ s, ∃ b ∈ t, a+b = x := by
  refine mem_image.trans ⟨fun ⟨p,e⟩ => ⟨_,weight_mem _,_,weight_mem _,e⟩, ?_⟩
  rintro ⟨a,h,b,k,rfl⟩
  obtain ⟨i,rfl⟩ := exists_weight_eq h
  obtain ⟨j,rfl⟩ := exists_weight_eq k
  exact ⟨ipair i j,by simp⟩

theorem add_mem (hx : x ∈ s) (hy : y ∈ t) : x+y ∈ s+t :=
  mem_add.mpr ⟨_,hx,_,hy,rfl⟩


def ceilStd (p : Finset ℝ) (x : ℝ) : ℝ := low (p.filter (x ≤ ·))

def ceil (s : Grain G) (x : (fixed Real)) : (fixed Real) :=
  Lift.map₂ ceilStd s.pointSet x

theorem ceil_spec (h : x ≤ s.hi) :
    s.ceil x ∈ s ∧ x ≤ s.ceil x ∧ ∀ y ∈ s, x ≤ y → s.ceil x ≤ y := by
  obtain ⟨p,S,t⟩ := (rep_hFinset (rep_std .first ℝ)).exists_rep s.points
  obtain ⟨z,X,hx⟩ := (rep_std p.stage ℝ).exists_rep x
  have t := t.reidx z
  have m := rep_map high (s.point_rep t)
  have c := rep_map₂ ceilStd (s.point_rep t) hx
  have w := ((ple hx m).mp h).and ((HFinset.rep_mem (rep_std _ ℝ) t m).mp s.hi_mem)
  have b : ∀ᶠ n in base z.stage, ceilStd (S (z n)) (X n) ∈ S (z n) ∧
      X n ≤ ceilStd (S (z n)) (X n) ∧
      ∀ y ∈ S (z n), X n ≤ y → ceilStd (S (z n)) (X n) ≤ y := by
    refine w.mono ?_
    intro n e
    unfold ceilStd low
    rw [dif_pos (show ((S (z n)).filter (X n ≤ ·)).Nonempty from
      ⟨_,Finset.mem_filter.mpr ⟨e.2,e.1⟩⟩)]
    rw [← and_assoc]
    exact ⟨Finset.mem_filter.mp (Finset.min'_mem ..),
      fun _ hy hy' => Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hy,hy'⟩)⟩
  refine (tr_and _ _ _ _ (HFinset.rep_mem (rep_std _ ℝ) t c)
    (tr_and _ _ _ _ (ple hx c) (tr_all (fixed ℝ) _ _ _ (rep_std _ ℝ) ?_))).mpr b
  intro y r Y hy
  exact tr_arrow _ _ _ _ (HFinset.rep_mem (rep_std _ ℝ) (t.reidx r) hy)
    (tr_arrow _ _ _ _ (ple (hx.reidx r) hy) (ple (c.reidx r) hy))

theorem ceil_mem (h : x ≤ s.hi) : s.ceil x ∈ s := (ceil_spec h).1
theorem le_ceil (h : x ≤ s.hi) : x ≤ s.ceil x := (ceil_spec h).2.1
theorem ceil_le (hy : y ∈ s) (h : x ≤ y) : s.ceil x ≤ y :=
  (ceil_spec (h.trans (le_hi hy))).2.2 _ hy h
theorem ceil_of_mem (h : x ∈ s) : s.ceil x = x :=
  le_antisymm (ceil_le h le_rfl) (le_ceil (le_hi h))

end Grain
end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.RankCircuits.Flags.Flag
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA Growth

namespace NSA.Grain
variable {G : Scale}

theorem legal_pointSet : Legal (@pointSet G) := by
  have t : IsInternal (fun x : HFinset (fixed ℝ) => itransport _ _ points_type x) :=
    fixed_internal (fun j => rep_hFinset (rep_std j ℝ)) (fun j => rep_std j (Finset ℝ))
      _ id (fun h => rep_itransport (rep_hFinset (rep_std _ ℝ)) (rep_std _ (Finset ℝ))
        points_type (fun _ => rfl) h)
  exact legal_fun fun _ _ h => t.legal.map (legal_points.map h)

theorem legal_lo : Legal (@lo G) :=
  legal_fun fun _ _ h => Lift.plot_map low (legal_pointSet.map h)

theorem legal_hi : Legal (@hi G) :=
  legal_fun fun _ _ h => Lift.plot_map high (legal_pointSet.map h)

theorem legal_ceil : Legal (@ceil G) :=
  legal_fun fun _ _ h => plot_fun fun _ r _ t =>
    Lift.plot_map₂ ceilStd (legal_pointSet.map (h.reindex r)) t

end NSA.Grain
end OAI.NumberTheory.RankCircuits

namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

structure Grained (f : (fixed Real) → V.Sub) (s : Grain G) : Prop where
  le {t u} (h : ∀ x ∈ s, t ≤ x → u ≤ x) : f t ≤ f u
  full {t} (h : ∀ x ∈ s, t ≤ x) : f t = ⊤
  empty {t} (h : ∀ x ∈ s, x < t) : f t = ⊥

structure Flag (V : C.Obj) where
  cut : (fixed Real) → V.Sub
  legal : Legal cut
  support : ∃ s, Grained cut s

namespace Flag

structure Within (X : V.Flag) (a b : (fixed Real)) : Prop where
  low {t} (h : t ≤ a) : X.cut t = ⊤
  high {t} (h : b < t) : X.cut t = ⊥

abbrev box (X : V.Flag) (a : (fixed Real)) := X.Within (-a) a

abbrev On (X : V.Flag) (s : Grain G) := Grained X.cut s

variable {X Y : V.Flag} {s : Grain G} {a b t : (fixed Real)}

theorem ext (e : ∀ t, X.cut t = Y.cut t) : X = Y := by
  cases X; cases Y; congr; exact funext e

instance : PartialOrder V.Flag where
  le X Y := ∀ t, X.cut t ≤ Y.cut t
  le_refl _ _ := le_rfl
  le_trans _ _ _ h k t := (h t).trans (k t)
  le_antisymm _ _ h k := ext fun t => le_antisymm (h t) (k t)

theorem le_iff : X ≤ Y ↔ ∀ t, X.cut t ≤ Y.cut t := .rfl

theorem grain (X : V.Flag) : ∃ s, X.On s := X.support

theorem antitone (X : V.Flag) : Antitone X.cut :=
  let ⟨_,hx⟩ := X.grain
  fun _ _ h => hx.le fun _ _ k => h.trans k

theorem On.mono (hx : X.On s) {r} (h : s ⊆ r) : X.On r where
  le k := hx.le fun _ w => k _ (h w)
  full k := hx.full fun _ w => k _ (h w)
  empty k := hx.empty fun _ w => k _ (h w)

theorem On.within (hx : X.On s) : X.Within s.lo s.hi where
  low h := hx.full fun _ w => h.trans (Grain.lo_le w)
  high h := hx.empty fun _ w => (Grain.le_hi w).trans_lt h

theorem On.low (hx : X.On s) (h : t ≤ s.lo) : X.cut t = ⊤ := hx.within.low h
theorem On.high (hx : X.On s) (h : s.hi < t) : X.cut t = ⊥ := hx.within.high h

theorem On.ceil (hx : X.On s) (h : t ≤ s.hi) : X.cut (s.ceil t) = X.cut t :=
  le_antisymm (X.antitone (Grain.le_ceil h)) (hx.le fun _ w => Grain.ceil_le w)

theorem On.le_of (hx : X.On s) (k : ∀ t ∈ s, X.cut t ≤ Y.cut t) : X ≤ Y := by
  intro t
  rcases le_or_gt t s.hi with h | h
  · rw [← hx.ceil h]
    exact (k _ (Grain.ceil_mem h)).trans (Y.antitone (Grain.le_ceil h))
  · rw [hx.high h]; exact bot_le

theorem Within.mono (hx : X.Within a b) {c d} (l : c ≤ a) (r : b ≤ d) :
    X.Within c d where
  low h := hx.low (h.trans l)
  high h := hx.high (r.trans_lt h)

theorem box.mono (hx : X.box a) (l : a ≤ b) : X.box b :=
  Within.mono hx (neg_le_neg l) l

theorem On.box (hx : X.On s) : X.box (max (-s.lo) s.hi) :=
  hx.within.mono (neg_le.mp (le_max_left _ _)) (le_max_right _ _)

theorem exists_box (X : V.Flag) : ∃ b, G.Mod b ∧ 0 ≤ b ∧ X.box b :=
  let ⟨s,h⟩ := X.grain
  ⟨_,s.lo_mod.neg.max s.hi_mod,by
    rcases le_total 0 s.hi with e|e
    · exact e.trans (le_max_right ..)
    · exact (neg_nonneg.mpr (s.lo_le_hi.trans e)).trans (le_max_left ..),h.box⟩

theorem common (X Y : V.Flag) : ∃ s, X.On s ∧ Y.On s :=
  let ⟨s,h⟩ := X.grain
  let ⟨r,k⟩ := Y.grain
  ⟨s ∪ r,h.mono Grain.subset_union_left,k.mono Grain.subset_union_right⟩

def Rep (p : Grain G × ((fixed Real) → V.Sub)) (X : V.Flag) : Prop :=
  X.On p.1 ∧ p.2 = X.cut

abbrev space (C : HX G κ) :=
  let t := internalSpace Dyn.{0}
  (t.prod (t.hom C.zoneSpace)).witness

instance : Law V.Flag (space C) := Law.present Rep

instance : AllLegal V.Flag := by
  constructor
  intro X
  obtain ⟨s,h⟩ := X.grain
  have := X.legal
  exact legal_present (R := Rep) (a := (s,X.cut)) (fun W => plot_pair (legal_auto s W) (X.legal W)) ⟨h,rfl⟩

section
variable {I : NSA.Obj} [Testable I] {U : I → C.Obj} {x : ∀ i, (U i).Flag}

theorem legal_iff (x : ∀ i, (U i).Flag) :
    Legal x ↔ Legal (fun i => (x i).cut) ∧
      ∃ s : I → Grain G, Legal s ∧ ∀ i, (x i).On (s i) := by
  refine (legal_family_present_iff (fun _ => Rep) x).trans ?_
  constructor
  · rintro ⟨p,l,r⟩
    rw [← funext fun i => (r i).2]
    exact ⟨legal_fun fun _ _ h => plot_snd (l.map h),fun i => (p i).1,
      legal_fun (fun _ _ h => plot_fst (l.map h)),fun i => (r i).1⟩
  · rintro ⟨l,s,k,r⟩
    exact ⟨fun i => (s i,(x i).cut),legal_fun (fun _ _ h => plot_pair (k.map h) (l.map h)),fun i => ⟨r i,rfl⟩⟩

theorem grains (h : Legal x) : ∃ s : I → Grain G, Legal s ∧ ∀ i, (x i).On (s i) :=
  ((legal_iff x).mp h).2

theorem boxes (h : Legal x) : ∃ b, G.Mod b ∧ 0 ≤ b ∧ ∀ i, (x i).box b := by
  obtain ⟨s,ls,r⟩ := grains h
  obtain ⟨b,m,p,k⟩ := Legal.exists_mod_bound (f := fun i => max (-(s i).lo) (s i).hi)
    (legal_fun fun _ _ e => Lift.plot_map₂ (fun a b : ℝ => max a b)
      (Lift.plot_map (fun a : ℝ => -a) (Grain.legal_lo.map (ls.map e)))
      (Grain.legal_hi.map (ls.map e))) (fun i => (s i).lo_mod.neg.max (s i).hi_mod)
  exact ⟨b,m,p,fun i => (r i).box.mono (le_of_abs_le (k i))⟩

end

theorem plot_of {I : Probe} {U : I → C.Obj} {x : ∀ i, (U i).Flag} (s : I → Grain G)
    (h : ∀ i, (x i).On (s i))
    (l : Plot (fun i => (x i).cut)) (ls : Legal s := by assumption) :
    Plot x :=
  plot_iff_legal.mpr ((legal_iff x).mpr ⟨l.asLegal,s,ls,h⟩)

theorem legal_cut : Legal (@cut G κ C) := by
  refine legal_fun fun _ _ _ => plot_fun fun I _ x hx => ?_
  exact plot_iff_legal.mpr ((legal_iff x).mp hx.asLegal).1

def make (s : Grain G) (f : (fixed Real) → V.Sub) (h : Grained f s)
    (l : Legal f := by assumption) : V.Flag := ⟨f,l,s,h⟩

theorem make_on (s : Grain G) (f : (fixed Real) → V.Sub) (h l) : (make s f h l).On s := h

theorem legal_make : Legal (@make G κ C) := by
  refine legal_fun fun _ _ _ => plot_fun fun _ _ s hs => plot_fun fun _ u f hf =>
    plot_fun fun _ v r _ => plot_fun fun _ w l _ => ?_
  exact plot_of (fun i => s (u (v (w i)))) (fun i => r (w i))
    ((hf.reindex v).reindex w) (((hs.reindex u).reindex v).reindex w).asLegal

end Flag

def const (V : C.Obj) (a : (fixed Real)) (ma : G.Mod a := by assumption) : V.Flag :=
  Flag.make (.single a ma) (fun t => if t ≤ a then ⊤ else ⊥) {
    le h := by
      split
      · rw [ite_eq_left (h a (by simp) ‹_›)]
      · exact bot_le
    full h := ite_eq_left (h a (by simp))
    empty h := ite_eq_right (not_le.mpr (h a (by simp)))
  } (legal_fun fun W _ h => plot_ite
      (legal_truth.map (Lift.plot_map₂ (fun x y : ℝ => x ≤ y) h (legal_auto a W)))
      (legal_auto _ W) (legal_auto _ W))

theorem legal_const : Legal (@const G κ C) := by
  refine legal_fun fun _ V hv => plot_fun fun _ r a ha => plot_fun fun W b m hm => ?_
  refine Flag.plot_of (fun i => Grain.single (a (b i)) (m i))
    (fun i => Flag.make_on ..) ?_ (((Grain.legal_single.map (ha.reindex b)).app hm).asLegal)
  refine plot_fun fun _ c _ ht => ?_
  have u := ((hv.reindex r).reindex b).reindex c
  exact plot_ite (legal_truth.map (Lift.plot_map₂ (fun x y : ℝ => x ≤ y) ht
    ((ha.reindex b).reindex c))) (Sub.legal_top.map u) (Sub.legal_bot.map u)

namespace Flag

@[simp] theorem cut_const (V : C.Obj) (a ma t) :
    (V.const a ma).cut t = if t ≤ a then ⊤ else ⊥ := rfl

instance : Zero V.Flag := ⟨V.const 0 G.mod_zero⟩
instance : Inhabited V.Flag := ⟨0⟩
theorem legal_zero : Legal (fun V : C.Obj => (0 : V.Flag)) :=
  legal_fun fun W _ h => ((legal_const.map h).app (legal_auto (0 : Hy ℝ) W)).app
    (plot_proof (fun _ => G.mod_zero))

@[simp] theorem const_zero (V : C.Obj) : V.const 0 G.mod_zero = 0 := rfl

@[simp] theorem cut_zero (V : C.Obj) (t) :
    (0 : V.Flag).cut t = if t ≤ 0 then ⊤ else ⊥ := rfl

variable {a b : (fixed Real)} {ma : G.Mod a} {mb : G.Mod b} {s : Grain G}

theorem on_const (h : a ∈ s) : (V.const a ma).On s :=
  (show (V.const a ma).On (.single a ma) from make_on ..).mono
    (fun _ g => ((Grain.mem_single ma).mp g).symm ▸ h)

theorem on_zero (h : 0 ∈ s) : (0 : V.Flag).On s := on_const h

theorem const_mono (h : a ≤ b) : V.const a ma ≤ V.const b mb := by
  intro t; simp only [cut_const]
  split
  · rw [ite_eq_left (le_trans ‹_› h)]
  · exact bot_le

theorem within_iff (X : V.Flag) (a b)
    (ma : G.Mod a := by assumption) (mb : G.Mod b := by assumption) :
    X.Within a b ↔ V.const a ma ≤ X ∧ X ≤ V.const b mb := by
  constructor
  · intro h
    constructor <;> intro t <;> rw [cut_const] <;> split
    · rw [h.low ‹_›]
    · exact bot_le
    · exact le_top
    · rw [h.high (not_le.mp ‹_›)]
  · rintro ⟨l,r⟩
    constructor <;> intro t h
    · simpa [h] using l t
    · simpa [not_le.mpr h] using r t

end Flag
end OAI.NumberTheory.RankCircuits.HX.Obj
end
end

-- OAI.NumberTheory.RankCircuits.Flags.Zip
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA Growth

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ}

variable {κ₁ : HX.Sig G} {D : HX G κ₁} {κ₂ : HX.Sig G} {E : HX G κ₂} {V : C.Obj} {W : D.Obj} {U : E.Obj} {s : Grain G} {a b : (fixed Real)}

structure CutMap (V : C.Obj) (W : D.Obj) where
  toFun : V.Sub → W.Sub
  mono : Monotone toFun
  bot : toFun ⊥ = ⊥
  top : toFun ⊤ = ⊤
  legal : Legal toFun

namespace Obj.Flag

structure ZipOK (f : V.Sub → W.Sub → U.Sub) : Prop where
  mono {x y x' y'} : x ≤ x' → y ≤ y' → f x y ≤ f x' y'
  bot : f ⊥ ⊥ = ⊥
  top : f ⊤ ⊤ = ⊤

section
variable {X : V.Flag} {Y : W.Flag} {f : V.Sub → W.Sub → U.Sub}

theorem ZipOK.grained (h : ZipOK f) (hx : X.On s) (hy : Y.On s) :
    Grained (fun t => f (X.cut t) (Y.cut t)) s where
  le k := h.mono (hx.le k) (hy.le k)
  full k := by rw [hx.full k,hy.full k,h.top]
  empty k := by rw [hx.empty k,hy.empty k,h.bot]

def zip (X : V.Flag) (Y : W.Flag) (f : V.Sub → W.Sub → U.Sub)
    (h : ZipOK f) (l : Legal f := by assumption) : U.Flag :=
  ⟨_, legal_fun (fun _ _ t => (l.map (X.legal.map t)).app (Y.legal.map t)),
    let ⟨_,x⟩ := X.grain
    let ⟨_,y⟩ := Y.grain
    ⟨_,h.grained (x.mono Grain.subset_union_left) (y.mono Grain.subset_union_right)⟩⟩

variable {h : ZipOK f} {l : Legal f}

@[simp] theorem cut_zip (t) : (X.zip Y f h l).cut t = f (X.cut t) (Y.cut t) := rfl

theorem On.zip (hx : X.On s) (hy : Y.On s) : (X.zip Y f h l).On s :=
  h.grained hx hy

theorem Within.zip (hx : X.Within a b) (hy : Y.Within a b) :
    (X.zip Y f h l).Within a b where
  low k := by rw [cut_zip,hx.low k,hy.low k,h.top]
  high k := by rw [cut_zip,hx.high k,hy.high k,h.bot]

end

theorem legal_zip : Legal (@zip G κ C κ₁ D κ₂ E) := by
  refine legal_fun fun _ v hv =>
    plot_fun fun _ r1 w hw =>
    plot_fun fun _ r2 u hu =>
    plot_fun fun _ r3 x hx =>
    plot_fun fun _ r4 y hy =>
    plot_fun fun _ r5 f hf =>
    plot_fun fun _ r6 a ha =>
    plot_fun fun P r7 b hb => ?_
  have dx := ((((hx.reindex r4).reindex r5).reindex r6).reindex r7)
  have dy := (((hy.reindex r5).reindex r6).reindex r7)
  obtain ⟨lx,r,lr,rx⟩ := (legal_iff _).mp dx.asLegal
  obtain ⟨ly,t,lt,ty⟩ := (legal_iff _).mp dy.asLegal
  refine plot_of (fun i => r i ∪ t i) (fun i =>
    ((rx i).mono Grain.subset_union_left).zip ((ty i).mono Grain.subset_union_right)) ?_
    (legal_bin Grain.legal_union lr lt)
  have fx := plot_iff_legal.mpr lx
  have fy := plot_iff_legal.mpr ly
  exact plot_fun fun _ q _ e =>
    ((((hf.reindex r6).reindex r7).reindex q).app ((fx.reindex q).app e)).app ((fy.reindex q).app e)

instance : Min V.Flag := ⟨fun X Y => X.zip Y (· ⊓ ·)
  ⟨fun x y => inf_le_inf x y, inf_idem _, inf_idem _⟩ (Sub.legal_inf.app (legal_auto V))⟩

instance : Max V.Flag := ⟨fun X Y => X.zip Y (· ⊔ ·)
  ⟨fun x y => sup_le_sup x y, sup_idem _, sup_idem _⟩ (Sub.legal_sup.app (legal_auto V))⟩

instance : Lattice V.Flag where
  sup := (· ⊔ ·)
  inf := (· ⊓ ·)
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ x y t := le_inf (x t) (y t)
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ x y t := sup_le (x t) (y t)

variable {X Y : V.Flag}

@[simp] theorem cut_inf (X Y : V.Flag) (t) : (X ⊓ Y).cut t = X.cut t ⊓ Y.cut t := rfl

theorem legal_inf : Legal (fun (V : C.Obj) (X Y : V.Flag) => X ⊓ Y) := by
  refine legal_fun fun _ _ v => plot_fun fun _ r _ x => plot_fun fun _ u _ y => ?_
  have t := (v.reindex r).reindex u
  exact (((((((legal_zip.map t).app t).app t).app (x.reindex u)).app y).app
    (Sub.legal_inf.map t)).app (plot_proof _)).app (plot_proof _)

theorem On.inf (hx : X.On s) (hy : Y.On s) : (X ⊓ Y).On s := hx.zip hy

theorem Within.inf (hx : X.Within a b) (hy : Y.Within a b) :
    (X ⊓ Y).Within a b := hx.zip hy

@[simp] theorem cut_sup (X Y : V.Flag) (t) : (X ⊔ Y).cut t = X.cut t ⊔ Y.cut t := rfl

theorem legal_sup : Legal (fun (V : C.Obj) (X Y : V.Flag) => X ⊔ Y) := by
  refine legal_fun fun _ _ v => plot_fun fun _ r _ x => plot_fun fun _ u _ y => ?_
  have t := (v.reindex r).reindex u
  exact (((((((legal_zip.map t).app t).app t).app (x.reindex u)).app y).app
    (Sub.legal_sup.map t)).app (plot_proof _)).app (plot_proof _)

theorem On.sup (hx : X.On s) (hy : Y.On s) : (X ⊔ Y).On s := hx.zip hy

theorem Within.sup (hx : X.Within a b) (hy : Y.Within a b) :
    (X ⊔ Y).Within a b := hx.zip hy

instance : IsModularLattice V.Flag where
  sup_inf_le_assoc_of_le := by
    intro X Y Z h t
    exact IsModularLattice.sup_inf_le_assoc_of_le _ (h t)

end Obj.Flag

namespace CutMap

instance : CoeFun (CutMap V W) (fun _ => V.Sub → W.Sub) := ⟨toFun⟩

instance : Law (CutMap V W) (C.zoneSpace.hom D.zoneSpace) := Law.pull toFun
instance : AllLegal (CutMap V W) := ⟨fun f => f.legal⟩

theorem legal_mk : Legal (@CutMap.mk G κ C κ₁ D) := by
  refine legal_fun fun _ v hv =>
    plot_fun fun _ r1 w hw =>
    plot_fun fun _ r2 f hf =>
    plot_fun fun _ r3 m hm =>
    plot_fun fun _ r4 b hb =>
    plot_fun fun _ r5 t ht =>
    plot_fun fun P r6 l hl => ?_
  exact ((((hf.reindex r3).reindex r4).reindex r5).reindex r6)

theorem legal_toFun : Legal (@toFun G κ C κ₁ D) := by
  refine legal_fun fun _ v hv =>
    plot_fun fun _ r1 w hw =>
    plot_fun fun P r2 f hf => ?_
  exact hf

theorem ext {f g : CutMap V W} (e : ∀ x, f x = g x) : f = g := by
  cases f; cases g; congr; exact funext e

variable (f : CutMap V W)

def map (X : V.Flag) : W.Flag :=
  X.zip X (fun x _ => f x) ⟨fun h _ => f.mono h, f.bot, f.top⟩
    (legal_fun fun _ _ h => plot_fun fun _ r _ _ => (f.legal.map h).reindex r)

theorem legal_map : Legal (@map G κ C κ₁ D) := by
  refine legal_fun fun _ v hv =>
    plot_fun fun _ r1 w hw =>
    plot_fun fun _ r2 f hf =>
    plot_fun fun P r3 x hx => ?_
  have v' := (((hv.reindex r1).reindex r2).reindex r3)
  have w' := ((hw.reindex r2).reindex r3)
  have d := (((legal_toFun.map v').app w').app (hf.reindex r3))
  exact (((((((Obj.Flag.legal_zip.map v').app v').app w').app hx).app hx).app
    (plot_fun fun _ q _ e => plot_fun fun _ t _ _ => ((d.reindex q).app e).reindex t)).app
      (plot_proof _)).app (plot_proof _)

@[simp] theorem cut_map (X : V.Flag) (t) : (f.map X).cut t = f (X.cut t) := rfl

theorem map_mono : Monotone f.map := fun _ _ h t => f.mono (h t)

@[simp] theorem map_const (a ma) : f.map (V.const a ma) = W.const a ma := by
  apply Obj.Flag.ext
  intro t
  rw [cut_map,Obj.Flag.cut_const,Obj.Flag.cut_const]
  split <;> first | exact f.top | exact f.bot

@[simp] theorem map_zero : f.map 0 = 0 := f.map_const _ _

def id (V : C.Obj) : CutMap V V :=
  ⟨fun x => x,monotone_id,rfl,rfl,legal_fun fun _ _ k => k⟩

@[simp] theorem id_apply (x : V.Sub) : id V x = x := rfl
@[simp] theorem id_map (X : V.Flag) : (id V).map X = X := rfl

def comp (g : CutMap W U) (f : CutMap V W) : CutMap V U :=
  ⟨fun x => g (f x), g.mono.comp f.mono, by rw [f.bot,g.bot], by rw [f.top,g.top], legal_fun fun _ _ h => g.legal.map (f.legal.map h)⟩

theorem legal_id : Legal (@id G κ C) := legal_fun fun _ _ _ => plot_fun fun _ _ _ h => h
theorem legal_comp : Legal (@comp G κ C κ₁ D κ₂ E) := by
  refine legal_fun fun _ v hv =>
    plot_fun fun _ r1 w hw =>
    plot_fun fun _ r2 u hu =>
    plot_fun fun _ r3 g hg =>
    plot_fun fun P r4 f hf => ?_
  have w' := (((hw.reindex r2).reindex r3).reindex r4)
  have d := (((legal_toFun.map w').app ((hu.reindex r3).reindex r4)).app (hg.reindex r4))
  have e := (((legal_toFun.map ((((hv.reindex r1).reindex r2).reindex r3).reindex r4)).app w').app hf)
  exact plot_fun fun _ q _ a => (d.reindex q).app ((e.reindex q).app a)

variable (g : CutMap W U)
@[simp] theorem comp_apply (x : V.Sub) : (g.comp f) x = g (f x) := rfl
@[simp] theorem comp_map (X : V.Flag) : (g.comp f).map X = g.map (f.map X) := rfl

end CutMap
namespace Obj.Flag
variable {X : V.Flag}

theorem On.map (hx : X.On s) (f : CutMap V W) : (f.map X).On s := hx.zip hx
theorem Within.map (hx : X.Within a b) (f : CutMap V W) : (f.map X).Within a b := hx.zip hx

def boxCuts (X : V.Flag) (f : V.Sub → W.Sub) (a b t : (fixed Real)) : W.Sub :=
  if b < t then ⊥ else if t ≤ a then ⊤ else f (X.cut t)

theorem legal_boxCuts : Legal (@boxCuts G κ C κ₁ D) := by
  refine legal_fun fun _ v hv =>
    plot_fun fun _ r1 w hw =>
    plot_fun fun _ r2 x hx =>
    plot_fun fun _ r3 f hf =>
    plot_fun fun _ r4 a ha =>
    plot_fun fun _ r5 b hb =>
    plot_fun fun P r6 t ht => ?_
  have w' := (((((hw.reindex r2).reindex r3).reindex r4).reindex r5).reindex r6)
  have c := (((legal_cut.map ((((((hv.reindex r1).reindex r2).reindex r3).reindex r4).reindex r5).reindex r6)).app ((((hx.reindex r3).reindex r4).reindex r5).reindex r6)).app ht)
  exact plot_ite (legal_truth.map (Lift.plot_map₂ (fun x y : ℝ => x < y) (hb.reindex r6) ht))
    (Sub.legal_bot.map w')
    (plot_ite (legal_truth.map (Lift.plot_map₂ (fun x y : ℝ => x ≤ y) ht ((ha.reindex r5).reindex r6)))
      (Sub.legal_top.map w') ((((hf.reindex r4).reindex r5).reindex r6).app c))

theorem On.boxCuts (hx : X.On s) (ha : a ∈ s) (hb : b ∈ s)
    (f : V.Sub → W.Sub) (m : Monotone f) :
    Grained (X.boxCuts f a b) s := by
  unfold Flag.boxCuts
  constructor
  · intro t u h
    split
    · exact bot_le
    next nt =>
      rw [ite_eq_right (not_lt.mpr (h _ hb (not_lt.mp nt)))]
      split
      · rw [ite_eq_left (h _ ha ‹_›)]
      · split
        · exact le_top
        · exact m (hx.le h)
  · intro t h
    rw [ite_eq_right (not_lt.mpr (h _ hb)),ite_eq_left (h _ ha)]
  · intro t h
    rw [ite_eq_left (h _ hb)]

def boxMap (X : V.Flag) (f : V.Sub → W.Sub) (a b : (fixed Real))
    (m : Monotone f) (l : Legal f := by assumption)
    (ma : G.Mod a := by assumption) (mb : G.Mod b := by assumption) : W.Flag :=
  ⟨X.boxCuts f a b,
    (((((legal_boxCuts.app (legal_auto _)).app (legal_auto _)).app (legal_auto X)).app l).app
      (legal_auto a)).app (legal_auto b),
    let ⟨s,h⟩ := X.grain
    ⟨s ∪ (.single a ma ∪ .single b mb),
      (h.mono Grain.subset_union_left).boxCuts (by simp) (by simp) f m⟩⟩

theorem On.boxMap (hx : X.On s) (ha : a ∈ s) (hb : b ∈ s)
    {f : V.Sub → W.Sub} {m l ma mb} :
    (X.boxMap f a b m l ma mb).On s := hx.boxCuts ha hb f m

@[simp] theorem cut_boxMap {f : V.Sub → W.Sub} {m l ma mb t} :
    (X.boxMap f a b m l ma mb).cut t =
      if b < t then ⊥ else if t ≤ a then ⊤ else f (X.cut t) := rfl

theorem within_boxMap {f : V.Sub → W.Sub} {m l ma mb} (h : a ≤ b) :
    (X.boxMap f a b m l ma mb).Within a b where
  low k := by rw [cut_boxMap,ite_eq_right (not_lt.mpr (k.trans h)),ite_eq_left k]
  high k := by rw [cut_boxMap,ite_eq_left k]

theorem legal_boxMap : Legal (@boxMap G κ C κ₁ D) := by
  refine legal_fun fun _ v hv =>
    plot_fun fun _ r1 w hw =>
    plot_fun fun _ r2 x hx =>
    plot_fun fun _ r3 f hf =>
    plot_fun fun _ r4 a ha =>
    plot_fun fun _ r5 b hb =>
    plot_fun fun _ r6 m hm =>
    plot_fun fun _ r7 l hl =>
    plot_fun fun _ r8 u hu =>
    plot_fun fun P r9 z hz => ?_
  have dx := (((((((hx.reindex r3).reindex r4).reindex r5).reindex r6).reindex r7).reindex r8).reindex r9)
  have ha' := (((((ha.reindex r5).reindex r6).reindex r7).reindex r8).reindex r9)
  have hb' := ((((hb.reindex r6).reindex r7).reindex r8).reindex r9)
  obtain ⟨r,lr,h⟩ := grains dx.asLegal
  have d := (Grain.legal_single.map ha').app (hu.reindex r9)
  have e := (Grain.legal_single.map hb').app hz
  refine plot_of (fun i => r i ∪ (.single _ (u (r9 i)) ∪ .single _ (z i))) (fun i =>
    ((h i).mono Grain.subset_union_left).boxMap (by simp) (by simp)) ?_
    (legal_bin Grain.legal_union lr (legal_bin Grain.legal_union d.asLegal e.asLegal))
  exact ((((((legal_boxCuts.map (((((((((hv.reindex r1).reindex r2).reindex r3).reindex r4).reindex r5).reindex r6).reindex r7).reindex r8).reindex r9)).app ((((((((hw.reindex r2).reindex r3).reindex r4).reindex r5).reindex r6).reindex r7).reindex r8).reindex r9)).app dx).app ((((((hf.reindex r4).reindex r5).reindex r6).reindex r7).reindex r8).reindex r9)).app ha').app hb')

end Obj.Flag

namespace Obj.Sub

def flag (x : V.Sub) :=
  (0 : V.Flag).boxMap (fun _ => x) 0 1 (fun _ _ _ => le_rfl) (legalK _) G.mod_zero G.mod_one

theorem legal_flag : Legal (@flag G κ C) := by
  refine legal_fun fun _ _ v => plot_fun fun W r _ h => ?_
  have t := v.reindex r
  exact (((((((((Flag.legal_boxMap.map t).app t).app (Flag.legal_zero.map t)).app
    (plot_fun fun _ u _ _ => h.reindex u)).app (legal_auto _ W)).app
      (legal_auto _ W)).app (plot_proof _)).app (plot_proof _)).app
        (plot_proof _)).app (plot_proof _)

@[simp] theorem cut_flag (x : V.Sub) (t) :
    x.flag.cut t = if 1 < t then ⊥ else if t ≤ 0 then ⊤ else x := rfl

theorem flag_on (x : V.Sub) (h₀ : 0 ∈ s) (h₁ : 1 ∈ s) :
    x.flag.On s := (Flag.on_zero h₀).boxMap h₀ h₁

theorem flag_within (x : V.Sub) : x.flag.Within 0 1 := Flag.within_boxMap zero_le_one

@[simp] theorem flag_le_flag {x y : V.Sub} : x.flag ≤ y.flag ↔ x ≤ y := by
  constructor
  · intro h; simpa [show ¬ (1 : (fixed Real)) ≤ 0 from not_le.mpr zero_lt_one] using h 1
  · intro h t; simp only [cut_flag]; split_ifs <;> first | rfl | assumption

@[simp] theorem flag_bot : (⊥ : V.Sub).flag = 0 := by
  apply Flag.ext; intro t; simp only [cut_flag, Flag.cut_zero]; split
  · rw [ite_eq_right (not_le.mpr (zero_lt_one.trans ‹_›))]
  · rfl
@[simp] theorem flag_top : (⊤ : V.Sub).flag = V.const 1 G.mod_one := by
  apply Flag.ext; intro t; simp [← not_le]

end Obj.Sub
end OAI.NumberTheory.RankCircuits.HX
end
end
-- OAI.NumberTheory.RankCircuits.Flags.Combine
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

section
variable {I : NSA.Obj.{0}} [G.Small I] {w : I → (fixed Real)} {u : I → V.Sub}

def spanCuts (w : I → (fixed Real)) (u : I → V.Sub) (t : (fixed Real)) : V.Sub :=
  Sub.join (fun i => if t ≤ w i then u i else ⊥)

theorem legal_spanCuts : Legal (@spanCuts G κ C) := by
  refine legal_fun fun _ v hv =>
    plot_fun fun _ r1 i hi =>
    plot_fun fun _ r2 m hm =>
    plot_fun fun _ r3 w hw =>
    plot_fun fun _ r4 u hu =>
    plot_fun fun P r5 t ht => ?_
  have v' := (((((hv.reindex r1).reindex r2).reindex r3).reindex r4).reindex r5)
  have z := ((hw.reindex r4).reindex r5)
  have d := (hu.reindex r5)
  refine (((Sub.legal_join.map ((((hi.reindex r2).reindex r3).reindex r4).reindex r5)).app (((hm.reindex r3).reindex r4).reindex r5)).app v').app ?_
  exact plot_fun fun _ q _ b => plot_ite
    (legal_truth.map (Lift.plot_map₂ (fun x y : ℝ => x ≤ y) (ht.reindex q) ((z.reindex q).app b)))
    ((d.reindex q).app b) (Sub.legal_bot.map (v'.reindex q))

theorem spanCuts_le {t : (fixed Real)} {p : V.Sub}
    (lw : Legal w := by assumption) (lu : Legal u := by assumption) :
    spanCuts w u t ≤ p ↔ ∀ i, t ≤ w i → u i ≤ p := by
  have l : Legal (fun i => if t ≤ w i then u i else (⊥ : V.Sub)) :=
    legal_fun fun W _ h => plot_ite
      (legal_truth.map (Lift.plot_map₂ (fun x y : ℝ => x ≤ y) (legal_auto t W) (lw.map h)))
      (lu.map h) (legal_auto _ W)
  rw [spanCuts,Sub.join_le_iff l]; refine forall_congr' fun i => ?_
  by_cases h : t ≤ w i <;> simp [h]

theorem spanCuts_grained (s : Grain G) (h : ∀ i, w i ∈ s) (g : Sub.join u = ⊤)
    (lw : Legal w := by assumption) (lu : Legal u := by assumption) :
    Grained (spanCuts w u) s where
  le k := (spanCuts_le lw lu).mpr fun i hi => (spanCuts_le lw lu).mp le_rfl i (k _ (h i) hi)
  full k := top_unique (g ▸ Sub.join_le (fun i =>
    (spanCuts_le lw lu).mp le_rfl i (k _ (h i))) lu)
  empty k := bot_unique ((spanCuts_le lw lu).mpr fun i hi =>
    (not_le.mpr (k _ (h i)) hi).elim)

variable [Nonempty I]

def span (w : I → (fixed Real)) (u : I → V.Sub)
    (m : ∀ i, G.Mod (w i)) (g : Sub.join u = ⊤)
    (lw : Legal w := by assumption) (lu : Legal u := by assumption) : V.Flag :=
  make (Grain.image w m lw) (spanCuts w u)
    (spanCuts_grained _ (fun i => Grain.mem_image.mpr ⟨i,rfl⟩) g lw lu)
    (((((legal_spanCuts.app (legal_auto V)).app (legal_auto I)).app
      (fun _ => plot_proof _)).app lw).app lu)

theorem legal_span : Legal (@span G κ C) := by
  refine legal_fun fun _ v hv =>
    plot_fun fun _ r1 i hi =>
    plot_fun fun _ r2 d hd =>
    plot_fun fun _ r3 n hn =>
    plot_fun fun _ r4 w hw =>
    plot_fun fun _ r5 u hu =>
    plot_fun fun _ r6 m hm =>
    plot_fun fun _ r7 g hg =>
    plot_fun fun _ r8 l hl =>
    plot_fun fun P r9 k hk => ?_
  have b := ((((((((hi.reindex r2).reindex r3).reindex r4).reindex r5).reindex r6).reindex r7).reindex r8).reindex r9)
  have hi' := (((((((hd.reindex r3).reindex r4).reindex r5).reindex r6).reindex r7).reindex r8).reindex r9)
  have z := (((((hw.reindex r5).reindex r6).reindex r7).reindex r8).reindex r9)
  have a := ((((((Grain.legal_image.map b).app hi').app ((((((hn.reindex r4).reindex r5).reindex r6).reindex r7).reindex r8).reindex r9)).app z).app (((hm.reindex r7).reindex r8).reindex r9)).app (hl.reindex r9))
  have e := (((((legal_spanCuts.map (((((((((hv.reindex r1).reindex r2).reindex r3).reindex r4).reindex r5).reindex r6).reindex r7).reindex r8).reindex r9)).app b).app hi').app z).app ((((hu.reindex r6).reindex r7).reindex r8).reindex r9))
  exact (((((legal_make.map (((((((((hv.reindex r1).reindex r2).reindex r3).reindex r4).reindex r5).reindex r6).reindex r7).reindex r8).reindex r9)).app a).app e).app (plot_proof _)).app (plot_proof _))

theorem cut_span_le {m g lw lu t p} :
    (span w u m g lw lu).cut t ≤ p ↔ ∀ i, t ≤ w i → u i ≤ p :=
  spanCuts_le lw lu

theorem span_on {s : Grain G} (h : ∀ i, w i ∈ s) {m g lw lu} :
    (span w u m g lw lu).On s :=
  spanCuts_grained s h g lw lu

theorem span_le {X : V.Flag} {m g lw lu} :
    span w u m g lw lu ≤ X ↔ ∀ i, u i ≤ X.cut (w i) :=
  ⟨fun h i => cut_span_le.mp (h (w i)) i le_rfl,
   fun h _ => cut_span_le.mpr fun i hi => (h i).trans (X.antitone hi)⟩

end

structure CanCombine (G : Scale) (f : (fixed Real) → (fixed Real) → (fixed Real)) : Prop where
  mono {x y x' y'} : x ≤ x' → y ≤ y' → f x y ≤ f x' y'
  mod {x y} : G.Mod x → G.Mod y → G.Mod (f x y)
  legal : Legal f

namespace Rect

abbrev grid (s r : Grain G) := (ProdObj s.index r.index)

variable {s r : Grain G}

def x (p : grid s r) := s.weight (ifst p)
def y (p : grid s r) := r.weight (isnd p)

@[simp] theorem x_mem (p : grid s r) : x p ∈ s := Grain.weight_mem _
@[simp] theorem y_mem (p : grid s r) : y p ∈ r := Grain.weight_mem _
theorem x_mod (p : grid s r) : G.Mod (x p) := s.mod (x_mem _)
theorem y_mod (p : grid s r) : G.Mod (y p) := r.mod (y_mem _)

theorem exists_xy {a b} (ha : a ∈ s) (hb : b ∈ r) :
    ∃ p : grid s r, x p = a ∧ y p = b := by
  obtain ⟨i,rfl⟩ := Grain.exists_weight_eq ha
  obtain ⟨j,rfl⟩ := Grain.exists_weight_eq hb
  exact ⟨ipair i j, by simp [x,y]⟩

instance : Nonempty (grid s r) := (exists_xy s.lo_mem r.lo_mem).nonempty


open NSA.Transfer NSA.Transfer.Prog

theorem plot_grid {P : Probe} {s r : P → Grain G} (a : Plot s) (b : Plot r) :
    Plot (fun i => grid (s i) (r i)) :=
  plot_readType _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty P)
    (Grain.plot_index a)) (Grain.plot_index b))

theorem plot_x {P : Probe} {s r : P → Grain G} {p : ∀ i, grid (s i) (r i)}
    (a : Plot s) (b : Plot r) (e : Plot p) : Plot (fun i => x (p i)) :=
  Grain.plot_weight a (k := fun i => ifst (p i)) (plot_read _ _ _
    (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty P)
      (Grain.plot_index a)) (Grain.plot_index b)) e))

theorem plot_y {P : Probe} {s r : P → Grain G} {p : ∀ i, grid (s i) (r i)}
    (a : Plot s) (b : Plot r) (e : Plot p) : Plot (fun i => y (p i)) :=
  Grain.plot_weight b (k := fun i => isnd (p i)) (plot_read _ _ _
    (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty P)
      (Grain.plot_index a)) (Grain.plot_index b)) e))

def lo (X Y : V.Flag) (p : grid s r) := X.cut (x p) ⊓ Y.cut (y p)

theorem legal_lo : Legal (@lo G κ C) := by
  refine legal_fun fun _ v hv =>
    plot_fun fun _ r1 a ha =>
    plot_fun fun _ r2 b hb =>
    plot_fun fun _ r3 x hx =>
    plot_fun fun _ r4 y hy =>
    plot_fun fun P r5 k hk => ?_
  have v' := (((((hv.reindex r1).reindex r2).reindex r3).reindex r4).reindex r5)
  have a' := ((((ha.reindex r2).reindex r3).reindex r4).reindex r5)
  have b' := (((hb.reindex r3).reindex r4).reindex r5)
  exact ((Sub.legal_inf.map v').app (((legal_cut.map v').app ((hx.reindex r4).reindex r5)).app
    (plot_x a' b' hk))).app (((legal_cut.map v').app (hy.reindex r5)).app (plot_y a' b' hk))

theorem join_lo {X Y : V.Flag} (hx : X.On s) (hy : Y.On r) :
    (Sub.join (fun p : grid s r => lo X Y p)) = ⊤ := by
  obtain ⟨p,a,b⟩ := exists_xy s.lo_mem r.lo_mem
  exact top_unique (le_trans (by simp [lo,a,b,hx.low le_rfl,hy.low le_rfl])
    (Sub.le_join _ p))

end Rect

open Rect
variable {X Y : V.Flag} {f : (fixed Real) → (fixed Real) → (fixed Real)} {s r : Grain G}

def combineVia (h : CanCombine G f) (hx : X.On s) (hy : Y.On r) : V.Flag :=
  have := h.legal
  span (fun p => f (x p) (y p)) _ (fun _ => h.mod (x_mod _) (y_mod _)) (join_lo hx hy)
    (legal_fun fun W _ e => (h.legal.map (plot_x (legal_auto s W) (legal_auto r W) e)).app
      (plot_y (legal_auto s W) (legal_auto r W) e))
    (((((legal_lo.app (legal_auto V)).app (legal_auto s)).app (legal_auto r)).app
      (legal_auto X)).app (legal_auto Y))

theorem legal_combineVia : Legal (@combineVia G κ C) := by
  refine legal_fun fun _ v hv =>
    plot_fun fun _ r1 xx hxx =>
    plot_fun fun _ r2 yy hyy =>
    plot_fun fun _ r3 op hop =>
    plot_fun fun _ r4 ss hss =>
    plot_fun fun _ r5 rr hrr =>
    plot_fun fun _ r6 hh hhh =>
    plot_fun fun _ r7 uu huu =>
    plot_fun fun P r8 vv hvv => ?_
  have v' := ((((((((hv.reindex r1).reindex r2).reindex r3).reindex r4).reindex r5).reindex r6).reindex r7).reindex r8)
  have s' := ((((hss.reindex r5).reindex r6).reindex r7).reindex r8)
  have r' := (((hrr.reindex r6).reindex r7).reindex r8)
  have op' := (((((hop.reindex r4).reindex r5).reindex r6).reindex r7).reindex r8)
  have k := (((((legal_lo.map v').app s').app r').app (((((((hxx.reindex r2).reindex r3).reindex r4).reindex r5).reindex r6).reindex r7).reindex r8)).app ((((((hyy.reindex r3).reindex r4).reindex r5).reindex r6).reindex r7).reindex r8))
  unfold combineVia
  refine (((((((((legal_span.map v').app (plot_grid s' r')).app (plot_proof _)).app (plot_proof _)).app
    ?_).app k).app (plot_proof _)).app (plot_proof _)).app (plot_proof _)).app (plot_proof _)
  exact plot_fun fun _ q _ e =>
    ((op'.reindex q).app (plot_x (s'.reindex q) (r'.reindex q) e)).app
      (plot_y (s'.reindex q) (r'.reindex q) e)

theorem combineVia_spec (h : CanCombine G f) (hx : X.On s) (hy : Y.On r) {t u} :
    (combineVia h hx hy).cut t ≤ u ↔
      ∀ a b, t ≤ f a b → X.cut a ⊓ Y.cut b ≤ u := by
  rw [combineVia,cut_span_le]
  refine ⟨?_, fun k p e => k _ _ e⟩
  intro k a b ht
  rcases lt_or_ge s.hi a with h₁|h₁
  · simp [hx.high h₁]
  rcases lt_or_ge r.hi b with h₂|h₂
  · simp [hy.high h₂]
  rw [← hx.ceil h₁, ← hy.ceil h₂]
  obtain ⟨p,e,g⟩ := exists_xy (Grain.ceil_mem h₁) (Grain.ceil_mem h₂)
  rw [← e, ← g]
  apply k p
  rw [e,g]
  exact ht.trans (h.mono (Grain.le_ceil h₁) (Grain.le_ceil h₂))

def combine (X Y : V.Flag) (f : (fixed Real) → (fixed Real) → (fixed Real)) (h : CanCombine G f) : V.Flag :=
  combineVia h X.grain.choose_spec Y.grain.choose_spec

theorem cut_combine_le {h t u} :
    (X.combine Y f h).cut t ≤ u ↔ ∀ a b, t ≤ f a b → X.cut a ⊓ Y.cut b ≤ u :=
  combineVia_spec ..

theorem le_cut_combine {a b t} {h} (ht : t ≤ f a b) :
    X.cut a ⊓ Y.cut b ≤ (X.combine Y f h).cut t :=
  cut_combine_le.mp le_rfl a b ht

theorem combine_le {h} {Z : V.Flag} :
    X.combine Y f h ≤ Z ↔ ∀ a b, X.cut a ⊓ Y.cut b ≤ Z.cut (f a b) :=
  ⟨fun k a b => cut_combine_le.mp (k _) a b le_rfl,
   fun k _ => cut_combine_le.mpr fun a b ht => (k a b).trans (Z.antitone ht)⟩

theorem combine_eq (h : CanCombine G f) (hx : X.On s) (hy : Y.On r) :
    X.combine Y f h = combineVia h hx hy :=
  ext fun _ => eq_of_forall_ge_iff fun _ => by rw [cut_combine_le,combineVia_spec]

theorem legal_combine : Legal (@combine G κ C) := by
  refine legal_fun fun _ v hv =>
    plot_fun fun _ r1 xx hxx =>
    plot_fun fun _ r2 yy hyy =>
    plot_fun fun _ r3 op hop =>
    plot_fun fun P r4 hh hhh => ?_
  have u := (((hxx.reindex r2).reindex r3).reindex r4)
  have t := ((hyy.reindex r3).reindex r4)
  obtain ⟨a,la,ha⟩ := grains u.asLegal
  obtain ⟨b,lb,hb⟩ := grains t.asLegal
  rw [funext fun i => combine_eq (hh i) (ha i) (hb i)]
  exact (((((((((legal_combineVia.map ((((hv.reindex r1).reindex r2).reindex r3).reindex r4)).app u).app t).app (hop.reindex r4)).app (plot_iff_legal.mpr la)).app (plot_iff_legal.mpr lb)).app hhh).app (plot_proof ha)).app (plot_proof hb))

theorem On.combine (hx : X.On s) (hy : Y.On r) {g : Grain G}
    (w : ∀ a ∈ s, ∀ b ∈ r, f a b ∈ g) {h} :
    (X.combine Y f h).On g := by
  rw [combine_eq h hx hy]; simp only [combineVia]
  exact span_on fun p => w _ (x_mem p) _ (y_mem p)

theorem Within.combine {a b c d} (hx : X.Within a b) (hy : Y.Within c d)
    {h : CanCombine G f} :
    (X.combine Y f h).Within (f a c) (f b d) where
  low k := top_unique (le_trans (by rw [hx.low le_rfl,hy.low le_rfl,inf_idem])
    (le_cut_combine k))
  high k := by
    rw [eq_bot_iff,cut_combine_le]
    intro i j e
    rcases lt_or_ge b i with x | x
    · simp [hx.high x]
    rcases lt_or_ge d j with y | y
    · simp [hy.high y]
    exact (not_le.mpr k (e.trans (h.mono x y))).elim

theorem combine_mono {X' Y' : V.Flag} (hx : X ≤ X') (hy : Y ≤ Y') {h} :
    X.combine Y f h ≤ X'.combine Y' f h :=
  combine_le.mpr fun a b => (inf_le_inf (hx a) (hy b)).trans (le_cut_combine le_rfl)

def rescore (X : V.Flag) (f : (fixed Real) → (fixed Real)) (m : Monotone f)
    (b : ∀ ⦃x⦄, G.Mod x → G.Mod (f x)) (l : Legal f := by assumption) : V.Flag :=
  X.combine X (fun x _ => f x) ⟨fun h _ => m h, fun h _ => b h, legal_fun fun _ _ e => plot_fun fun _ r _ _ => (l.map e).reindex r⟩

theorem legal_rescore : Legal (@rescore G κ C) := by
  refine legal_fun fun _ v hv =>
    plot_fun fun _ r1 xx hxx =>
    plot_fun fun _ r2 op hop =>
    plot_fun fun _ r3 m hm =>
    plot_fun fun _ r4 b hb =>
    plot_fun fun P r5 l hl => ?_
  have u := ((((hxx.reindex r2).reindex r3).reindex r4).reindex r5)
  have d := (((hop.reindex r3).reindex r4).reindex r5)
  let g := fun i : P => op (r3 (r4 (r5 i)))
  have z : Plot (fun i : P => fun x _ : fixed ℝ => g i x) :=
    plot_fun fun _ q _ e => plot_fun fun _ r _ _ =>
      ((d.reindex q).reindex r).app (e.reindex r)
  have c (i : P) : CanCombine G (fun x _ => g i x) :=
    ⟨fun h _ => m (r4 (r5 i)) h,fun h _ => b (r5 i) h,
      legal_fun fun _ _ a => plot_fun fun _ r _ _ => (l i).map (a.reindex r)⟩
  exact ((((legal_combine.map (((((hv.reindex r1).reindex r2).reindex r3).reindex r4).reindex r5)).app u).app u).app z).app (plot_proof c)

variable {p : (fixed Real) → (fixed Real)} {m : Monotone p} {b : ∀ ⦃x⦄, G.Mod x → G.Mod (p x)} {l : Legal p}

theorem cut_rescore_le {t u} :
    (X.rescore p m b l).cut t ≤ u ↔ ∀ a, t ≤ p a → X.cut a ≤ u := by
  rw [rescore,cut_combine_le]
  exact ⟨fun h a e => (inf_idem _).symm.le.trans (h a a e),
    fun h a _ e => inf_le_left.trans (h a e)⟩

theorem le_cut_rescore {a t} (h : t ≤ p a) :
    X.cut a ≤ (X.rescore p m b l).cut t :=
  cut_rescore_le.mp le_rfl a h

theorem On.rescore (hx : X.On s) (w : ∀ a ∈ s, p a ∈ r) :
    (X.rescore p m b l).On r :=
  hx.combine hx (fun a e _ _ => w a e)

theorem Within.rescore {a c} (hx : X.Within a c) :
    (X.rescore p m b l).Within (p a) (p c) :=
  hx.combine hx

theorem rescore_mono (hx : X ≤ Y) :
    X.rescore p m b l ≤ Y.rescore p m b l := combine_mono hx hx


open Filter NSA.ShelfModel NSA.Transfer NSA.Lift

def backStd (s : Finset ℝ) (p : ℝ → ℝ) (t : ℝ) : ℝ :=
  let v := s.filter (fun i => t ≤ p i)
  if h : v.Nonempty then v.min' h else Grain.high s + 1

theorem packed_type : Arr (fixed ℝ) (fixed ℝ) = fixed (ℝ → ℝ) :=
  ((rep_arr (rep_std .first ℝ) (rep_std _ ℝ)).eq_iff (rep_std _ (ℝ → ℝ))).mpr
    (Eventually.of_forall fun _ => rfl)

def backFn (r : Arr (fixed ℝ) (fixed ℝ)) : Hy (ℝ → ℝ) :=
  itransport _ _ packed_type r

def backOn (s : Grain G) (r : Arr (fixed ℝ) (fixed ℝ)) (t : Hy ℝ) :=
  Lift.map₂ (fun (f : ℝ → ℝ) (x : ℝ) => f x) (Lift.map₂ backStd s.pointSet (backFn r)) t

set_option maxHeartbeats 850000 in
theorem back_on_le {a t : Hy ℝ} {f : Arr (fixed ℝ) (fixed ℝ)} (w : a ∈ s)
    (k : ∀ x ∈ s, ∀ y ∈ s, x ≤ y → f x ≤ f y) :
    backOn s f t ≤ a ↔ t ≤ f a := by
  obtain ⟨j,P,u⟩ := (rep_hFinset (rep_std .first ℝ)).exists_rep s.points
  obtain ⟨r,F,hf⟩ := (rep_arr (rep_std j.stage ℝ) (rep_std _ ℝ)).exists_rep f
  obtain ⟨b,A,ha⟩ := (rep_std r.stage ℝ).exists_rep a
  obtain ⟨q,T,ht⟩ := (rep_std b.stage ℝ).exists_rep t
  have u := ((u.reidx r).reidx b).reidx q
  have hf := (hf.reidx b).reidx q
  have ha := ha.reidx q
  have h := Grain.le_hi w
  have v : NSA.Rep q.stage (backFn f) (fun n => F (b (q n))) :=
    rep_itransport (rep_arr (rep_std _ ℝ) (rep_std _ ℝ)) (rep_std _ (ℝ → ℝ)) packed_type
      (fun _ => rfl) hf
  have g : NSA.Rep q.stage (backOn s f t)
      (fun n => backStd (P (r (b (q n)))) (F (b (q n))) (T n)) :=
    rep_map₂ (fun (f : ℝ → ℝ) (x : ℝ) => f x) (rep_map₂ backStd (s.point_rep u) v) ht
  have m := (tr_all (fixed ℝ) _ (fun x => x ∈ s → ∀ y ∈ s, x ≤ y → f x ≤ f y)
    (fun n x => x ∈ P (r (b (q n))) → ∀ y ∈ P (r (b (q n))),
      x ≤ y → F (b (q n)) x ≤ F (b (q n)) y) (rep_std _ ℝ) (by
      intro x z X hx
      refine tr_arrow _ _ _ _ (HFinset.rep_mem (rep_std _ ℝ) (u.reidx z) hx) ?_
      refine tr_all (fixed ℝ) _ _ _ (rep_std _ ℝ) ?_
      intro y l Y hy
      have d := (hf.reidx z).reidx l
      exact tr_arrow _ _ _ _ (HFinset.rep_mem (rep_std _ ℝ) ((u.reidx z).reidx l) hy)
        (tr_arrow _ _ _ _ (ple (hx.reidx l) hy)
          (ple (rep_ieval (rep_std _ ℝ) (rep_std _ ℝ) d (hx.reidx l))
            (rep_ieval (rep_std _ ℝ) (rep_std _ ℝ) d hy))))).mp k
  apply (tr_iff _ _ _ _ (ple g ha) (ple ht (rep_ieval (rep_std _ ℝ) (rep_std _ ℝ) hf ha))).mpr
  refine (((HFinset.rep_mem (rep_std _ ℝ) u ha).mp w).and
    (((ple ha (rep_map Grain.high (s.point_rep u))).mp h).and m)).mono ?_
  rintro n ⟨w,h,k⟩
  unfold backStd
  dsimp only
  split
  · next e =>
      exact ⟨fun d => (Finset.mem_filter.mp (Finset.min'_mem _ e)).2.trans
        (k _ (Finset.mem_filter.mp (Finset.min'_mem _ e)).1 _ w d),
        fun he => Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨w,he⟩)⟩
  · next e =>
      exact iff_of_false (not_le.mpr (h.trans_lt (lt_add_one _)))
        (fun d => e ⟨_,Finset.mem_filter.mpr ⟨w,d⟩⟩)

open HMeasure in
def back (s : Grain G) (p : (fixed Real) → (fixed Real)) (t : (fixed Real)) : (fixed Real) :=
  backOn s (padPack (count s.points) p) t

open HMeasure in
theorem back_le (m : Monotone p) {a t} (w : a ∈ s) (l : Legal p := by assumption) :
    back s p t ≤ a ↔ t ≤ p a := by
  have : SlimSupport (count s.points) := G.count_slim _
  have hp : ∀ x ∈ s, padPack (count s.points) p x = p x := by
    intro x hx
    exact padPack_spec _ l x (by rwa [supp_count])
  unfold back
  let f := padPack (count s.points) p
  change ∀ x ∈ s, f x = p x at hp
  have k : ∀ x ∈ s, ∀ y ∈ s, x ≤ y → f x ≤ f y := by
    intro x hx y hy e
    rw [hp x hx,hp y hy]; exact m e
  rw [← hp a w]
  exact back_on_le w k

theorem On.cut_rescore_of (hx : X.On s) {t c} (h : ∀ a ∈ s, c ≤ a ↔ t ≤ p a) :
    (X.rescore p m b l).cut t = X.cut c := by
  apply le_antisymm
  · rw [cut_rescore_le]
    exact fun _ e => hx.le fun a w v => (h a w).mpr (e.trans (m v))
  · rcases le_or_gt c s.hi with v|v
    · rw [← hx.ceil v]
      exact le_cut_rescore ((h _ (Grain.ceil_mem v)).mp (Grain.le_ceil v))
    · rw [hx.high v]; exact bot_le

theorem On.cut_rescore (hx : X.On s) {t} :
    (X.rescore p m b l).cut t = X.cut (back s p t) :=
  hx.cut_rescore_of fun _ w => back_le m w l

theorem cut_rescore_of {t c} (h : ∀ a, c ≤ a ↔ t ≤ p a) :
    (X.rescore p m b l).cut t = X.cut c :=
  let ⟨_,hx⟩ := X.grain; hx.cut_rescore_of fun _ _ => h _

end OAI.NumberTheory.RankCircuits.HX.Obj.Flag

namespace OAI.NumberTheory.RankCircuits.HX
open NSA Growth
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
variable {p : (fixed Real) → (fixed Real)} {m : Monotone p} {b : ∀ ⦃x⦄, G.Mod x → G.Mod (p x)} {l : Legal p}
theorem CutMap.map_rescore
    {κ₁ : HX.Sig G} {D : HX G κ₁} {W : D.Obj} (g : CutMap V W) (X : V.Flag) :
    g.map (X.rescore p m b l) = (g.map X).rescore p m b l := by
  obtain ⟨_,hx⟩ := X.grain
  apply Obj.Flag.ext
  intro t
  rw [CutMap.cut_map,hx.cut_rescore,(hx.map g).cut_rescore,CutMap.cut_map]
end OAI.NumberTheory.RankCircuits.HX
end
end

-- OAI.NumberTheory.RankCircuits.Flags.Cone
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth

variable {G: Scale} {κ: HX.Sig G} {C: HX G κ} {V: C.Obj}

instance: Add V.Flag:= ⟨fun X Y =>
  X.combine Y (· + ·) ⟨fun h k => add_le_add h k, fun m n => m.add n,
    legal_fun fun _ _ a => plot_fun fun _ r _ b => Lift.plot_map₂ (· + ·: ℝ → ℝ → ℝ) (a.reindex r) b⟩⟩

def shift (X: V.Flag) (a: (fixed Real)) (ma: G.Mod a:= by first | assumption | exact Scale.mod_zero _ | exact Scale.mod_one _): V.Flag :=
  X.rescore (· + a) (fun _ _ h => add_le_add h le_rfl) (fun _ m => m.add ma)
    (legal_fun fun _ _ k => Lift.plot_map₂ (· + ·: ℝ → ℝ → ℝ) k (legal_auto a _))

def scale (X: V.Flag) (a: (fixed Real)) (ma: G.Mod a:= by first | assumption | exact Scale.mod_zero _ | exact Scale.mod_one _): V.Flag :=
  X.rescore (fun x => max a 0 * x)
    (fun _ _ h => mul_le_mul_of_nonneg_left h (le_max_right ..))
    (fun _ m => (ma.max G.mod_zero).mul m)
    (legal_fun fun _ _ k => Lift.plot_map₂ (· * ·: ℝ → ℝ → ℝ) (legal_auto (max a 0) _) k)

theorem factorMod (G: Scale) (t: fixed ℝ): G.Mod (min (max t 0) 1) :=
  G.mod_one.of_between (le_min (le_max_right ..) zero_le_one) (min_le_right ..)

def seg (X Y: V.Flag) (t: (fixed Real)) :=
  X.scale (1 - min (max t 0) 1) (G.mod_one.sub (factorMod G t)) +
    Y.scale (min (max t 0) 1) (factorMod G t)

def clamp (X: V.Flag) (a b: (fixed Real))
    (ma: G.Mod a:= by first | assumption | exact Scale.mod_zero _ | exact Scale.mod_one _) (mb: G.Mod b:= by first | assumption | exact Scale.mod_zero _ | exact Scale.mod_one _) :=
  (X ⊔ V.const a ma) ⊓ V.const b mb

def clip (X: V.Flag) (b: (fixed Real)) (mb: G.Mod b:= by first | assumption | exact Scale.mod_zero _ | exact Scale.mod_one _):= X.clamp (-b) b mb.neg mb

theorem legal_add: Legal (fun (V: C.Obj) (X Y: V.Flag) => X + Y):= by
  refine legal_fun fun _ _ v => plot_fun fun _ r _ x => plot_fun fun P s _ y => ?_
  have c: CanCombine G (· + ·):=
    ⟨fun h k => add_le_add h k, fun m n => m.add n,
      legal_fun fun _ _ a => plot_fun fun _ u _ b => Lift.plot_map₂ (· + · : ℝ → ℝ → ℝ) (a.reindex u) b⟩
  exact ((((legal_combine.map ((v.reindex r).reindex s)).app (x.reindex s)).app y).app
    (c.legal P)).app (plot_proof fun _ => c)

theorem legal_shift: Legal (@shift G κ C):= by
  refine legal_fun fun _ v₀ hv₀ => plot_fun fun _ R1 x₀ hx₀ =>
    plot_fun fun _ R2 a₀ ha₀ => plot_fun fun P R3 m₀ hm₀ => ?_
  have hv := (((hv₀.reindex R1).reindex R2).reindex R3)
  have hx := ((hx₀.reindex R2).reindex R3)
  let a := fun j : P => a₀ (R3 j)
  have ha := (ha₀.reindex R3)
  let m := fun j : P => m₀ j
  have z: Plot (fun i:P => fun w:fixed ℝ => w + a i):=
    plot_fun fun _ r _ e => Lift.plot_map₂ (· + · : ℝ → ℝ → ℝ) e (ha.reindex r)
  have j (i:P): Monotone (fun w:fixed ℝ => w + a i):= fun _ _ h => add_le_add h le_rfl
  have q (i:P): ∀ ⦃w⦄, G.Mod w → G.Mod (w+a i):= fun _ h => h.add (m i)
  have l (i:P): Legal (fun w:fixed ℝ => w + a i):= legal_fun fun _ _ e =>
    Lift.plot_map₂ (· + · : ℝ → ℝ → ℝ) e (legal_auto _ _)
  exact (((((legal_rescore.map hv).app hx).app z).app (plot_proof j)).app (plot_proof q)).app (plot_proof l)
theorem legal_scale: Legal (@scale G κ C):= by
  refine legal_fun fun _ v₀ hv₀ => plot_fun fun _ R1 x₀ hx₀ =>
    plot_fun fun _ R2 a₀ ha₀ => plot_fun fun P R3 m₀ hm₀ => ?_
  have hv := (((hv₀.reindex R1).reindex R2).reindex R3)
  have hx := ((hx₀.reindex R2).reindex R3)
  let a := fun j : P => a₀ (R3 j)
  have ha := (ha₀.reindex R3)
  let m := fun j : P => m₀ j
  have z: Plot (fun i:P => fun w:fixed ℝ => max (a i) 0 * w):=
    plot_fun fun _ r _ e => Lift.plot_map₂ (· * · : ℝ → ℝ → ℝ)
      (Lift.plot_map₂ (max : ℝ → ℝ → ℝ) (ha.reindex r) (legal_auto 0 _)) e
  have j (i:P): Monotone (fun w:fixed ℝ => max (a i) 0 * w):=
    fun _ _ h => mul_le_mul_of_nonneg_left h (le_max_right ..)
  have q (i:P): ∀ ⦃w⦄, G.Mod w → G.Mod (max (a i) 0 * w):=
    fun _ h => ((m i).max G.mod_zero).mul h
  have l (i:P): Legal (fun w:fixed ℝ => max (a i) 0 * w):= legal_fun fun _ _ e =>
    Lift.plot_map₂ (· * · : ℝ → ℝ → ℝ) (legal_auto _ _) e
  exact (((((legal_rescore.map hv).app hx).app z).app (plot_proof j)).app (plot_proof q)).app (plot_proof l)
theorem legal_seg: Legal (@seg G κ C):= by
  refine legal_fun fun _ v₀ hv₀ => plot_fun fun _ R1 x₀ hx₀ =>
    plot_fun fun _ R2 y₀ hy₀ => plot_fun fun P R3 a₀ ha₀ => ?_
  have hv:= (((hv₀.reindex R1).reindex R2).reindex R3)
  have hx:= ((hx₀.reindex R2).reindex R3)
  have hy:= (hy₀.reindex R3)
  have ha:= ha₀
  have z:= Lift.plot_map₂ (min: ℝ → ℝ → ℝ)
    (Lift.plot_map₂ (max: ℝ → ℝ → ℝ) ha (legal_auto 0 P)) (legal_auto 1 P)
  have q:= Lift.plot_map₂ (· - ·: ℝ → ℝ → ℝ) (legal_auto 1 P) z
  unfold seg
  exact ((legal_add.map hv).app ((((legal_scale.map hv).app hx).app q).app (plot_proof _))).app
    ((((legal_scale.map hv).app hy).app z).app (plot_proof _))
theorem legal_clamp: Legal (@clamp G κ C):= by
  refine legal_fun fun _ v₀ hv₀ => plot_fun fun _ R1 x₀ hx₀ =>
    plot_fun fun _ R2 a₀ ha₀ => plot_fun fun _ R3 b₀ hb₀ =>
    plot_fun fun _ R4 m₀ hm₀ => plot_fun fun P R5 n₀ hn₀ => ?_
  have hv:= (((((hv₀.reindex R1).reindex R2).reindex R3).reindex R4).reindex R5)
  have hx:= ((((hx₀.reindex R2).reindex R3).reindex R4).reindex R5)
  have ha:= (((ha₀.reindex R3).reindex R4).reindex R5)
  have hb:= ((hb₀.reindex R4).reindex R5)
  have hm:= (hm₀.reindex R5)
  have hn:= hn₀
  exact ((legal_inf.map hv).app (((legal_sup.map hv).app hx).app
    (((legal_const.map hv).app ha).app hm))).app (((legal_const.map hv).app hb).app hn)
theorem legal_clip: Legal (@clip G κ C):= by
  refine legal_fun fun _ v₀ hv₀ => plot_fun fun _ R1 x₀ hx₀ =>
    plot_fun fun _ R2 a₀ ha₀ => plot_fun fun P R3 m₀ hm₀ => ?_
  have hv:= (((hv₀.reindex R1).reindex R2).reindex R3)
  have hx:= ((hx₀.reindex R2).reindex R3)
  have ha:= (ha₀.reindex R3)
  have hm:= hm₀
  unfold clip
  exact (((((legal_clamp.map hv).app hx).app (Lift.plot_map (Neg.neg: ℝ → ℝ) ha)).app ha).app
    (plot_proof _)).app hm

variable {X Y X' Y': V.Flag} {s r: Grain G} {u: V.Sub}
variable {a b c d t: (fixed Real)} {ma: G.Mod a} {mb: G.Mod b}

theorem cut_add_le: (X + Y).cut t ≤ u ↔
    ∀ x y, t ≤ x + y → X.cut x ⊓ Y.cut y ≤ u :=
  cut_combine_le

theorem le_cut_add (h: t ≤ a + b): X.cut a ⊓ Y.cut b ≤ (X + Y).cut t :=
  cut_add_le.mp le_rfl a b h

theorem add_mono (h: X ≤ X') (k: Y ≤ Y'): X + Y ≤ X' + Y':= combine_mono h k

theorem On.add (h: X.On s) (k: Y.On r): (X + Y).On (s+r) :=
  h.combine k fun _ x _ y => Grain.add_mem x y

theorem Within.add (h: X.Within a b) (k: Y.Within c d) :
    (X + Y).Within (a+c) (b+d):= h.combine k

theorem box.add (h: X.box a) (k: Y.box b): (X + Y).box (a+b):= by
  unfold box; rw [neg_add]; exact Within.add h k

@[simp] theorem cut_shift: (X.shift a ma).cut t = X.cut (t - a) :=
  cut_rescore_of fun _ => sub_le_iff_le_add

theorem shift_mono (h: X ≤ X') (k: a ≤ b): X.shift a ma ≤ X'.shift b mb :=
  fun t => by rw [cut_shift,cut_shift]; exact (h _).trans (X'.antitone (sub_le_sub_left k t))

theorem On.shift (hx: X.On s) (h: ∀ x ∈ s, x + a ∈ r) :
    (X.shift a ma).On r:= hx.rescore h

theorem Within.shift (hx: X.Within c d) (a) (ma: G.Mod a:= by first | assumption | exact Scale.mod_zero _ | exact Scale.mod_one _) :
    (X.shift a ma).Within (c+a) (d+a):= hx.rescore

theorem box.shift (hx: X.box c) (a) (ma: G.Mod a:= by first | assumption | exact Scale.mod_zero _ | exact Scale.mod_one _) :
    (X.shift a ma).box (c + |a|) :=
  (Within.shift hx a ma).mono (by linarith [neg_le_abs a]) (add_le_add le_rfl (le_abs_self _))

theorem cut_scale (h: 0 < a): (X.scale a ma).cut t = X.cut (t / a) :=
  cut_rescore_of fun x => by simp only [max_eq_left h.le,div_le_iff₀' h]

theorem scale_mono (h: X ≤ X'): X.scale a ma ≤ X'.scale a ma:= rescore_mono h

theorem On.scale (hx: X.On s) (h: ∀ x ∈ s, max a 0 * x ∈ r) :
    (X.scale a ma).On r:= hx.rescore h

theorem Within.scale (hx: X.Within c d) (a) (ma: G.Mod a:= by first | assumption | exact Scale.mod_zero _ | exact Scale.mod_one _) :
    (X.scale a ma).Within (max a 0 * c) (max a 0 * d):= hx.rescore

theorem box.scale (hx: X.box c) (a) (ma: G.Mod a:= by first | assumption | exact Scale.mod_zero _ | exact Scale.mod_one _) :
    (X.scale a ma).box (max a 0 * c):= by
  unfold box; rw [← mul_neg]; exact Within.scale hx a ma

theorem seg_mono (h: X ≤ X') (k: Y ≤ Y'): X.seg Y t ≤ X'.seg Y' t :=
  (add_mono (scale_mono h) (scale_mono k))

theorem Within.seg (hx: X.Within a b) (hy: Y.Within a b) (t) :
    (X.seg Y t).Within a b:= by
  let z:= min (max t 0) 1
  have ez: 0 ≤ z ∧ z ≤ 1:= ⟨le_min (le_max_right ..) zero_le_one,min_le_right ..⟩
  have h:= (hx.scale (1-z) (G.mod_one.sub (factorMod G t))).add (hy.scale z (factorMod G t))
  rw [max_eq_left ez.1,max_eq_left (sub_nonneg.mpr ez.2),
    ← add_mul, ← add_mul, sub_add_cancel, one_mul, one_mul] at h
  exact h

@[simp] theorem cut_clamp: (X.clamp a b ma mb).cut t =
    if b < t then ⊥ else if t ≤ a then ⊤ else X.cut t:= by
  simp only [clamp,cut_inf,cut_sup,cut_const,← not_le]
  split_ifs <;> simp

@[simp] theorem cut_clip: (X.clip b mb).cut t =
    if b < t then ⊥ else if t ≤ -b then ⊤ else X.cut t:= cut_clamp

theorem On.clamp (hx: X.On s) (ha: a ∈ s) (hb: b ∈ s) :
    (X.clamp a b ma mb).On s :=
  (hx.sup (on_const ha)).inf (on_const hb)

theorem clamp_within (h: a ≤ b): (X.clamp a b ma mb).Within a b where
  low k:= by rw [cut_clamp, ite_eq_right (not_lt.mpr (k.trans h)), ite_eq_left k]
  high k:= by rw [cut_clamp, ite_eq_left k]

theorem Within.clamp (hx: X.Within a b): X.clamp a b ma mb = X :=
  let ⟨h,k⟩:= (within_iff X a b ma mb).mp hx
  by rw [Flag.clamp,sup_eq_left.mpr h,inf_eq_left.mpr k]

theorem clip_box (h: 0 ≤ b): (X.clip b mb).box b:= clamp_within (neg_le_self h)

theorem box.clip (hx: X.box b): X.clip b mb = X:= hx.clamp

theorem scale_of_nonpos (h: a ≤ 0): X.scale a ma = 0:= by
  obtain ⟨_,_,_,hx⟩:= X.exists_box
  have k:= hx.scale a ma
  rw [max_eq_right h,zero_mul] at k
  obtain ⟨l,r⟩:= (within_iff _ (-0) 0 G.mod_zero.neg G.mod_zero).mp k
  exact le_antisymm r (by simpa using l)

theorem On.trim (hx: X.On s) (hx': X.Within a b)
    (h: ∀ x ∈ s, min (max x a) b ∈ r): X.On r:= by

  constructor
  · intro t u k
    rcases le_or_gt u a with l | l
    · rw [hx'.low l]; exact le_top
    rcases lt_or_ge b t with m | m
    · rw [hx'.high m]; exact bot_le
    exact hx.le fun x e w =>
      (le_max_iff.mp ((k _ (h x e) (le_min (le_max_of_le_left w) m)).trans
        (min_le_left ..))).resolve_right (not_le.mpr l)
  · intro t k
    rcases le_or_gt t a with l | l
    · exact hx'.low l
    exact hx.full fun x e =>
      (le_max_iff.mp ((k _ (h x e)).trans (min_le_left ..))).resolve_right (not_le.mpr l)
  · intro t k
    rcases lt_or_ge b t with l | l
    · exact hx'.high l
    exact hx.empty fun x e =>
      lt_of_le_of_lt (le_max_left x a) ((min_lt_iff.mp (k _ (h x e))).resolve_right (not_lt.mpr l))

theorem Within.trim (hx: X.Within a b) (hab: a ≤ b)
    (ma: G.Mod a:= by first | assumption | exact Scale.mod_zero _ | exact Scale.mod_one _) (mb: G.Mod b:= by first | assumption | exact Scale.mod_zero _ | exact Scale.mod_one _) :
    ∃ s, X.On s ∧ ∀ x ∈ s, a ≤ x ∧ x ≤ b:= by
  obtain ⟨s,h⟩:= X.grain
  refine ⟨s.map (fun x => min (max x a) b) (fun _ e => ((s.mod e).max ma).min mb)
      (legal_fun fun _ _ k => Lift.plot_map₂ (min: ℝ → ℝ → ℝ)
        (Lift.plot_map₂ (max: ℝ → ℝ → ℝ) k (legal_auto a _)) (legal_auto b _)),
    h.trim hx (fun x e => Grain.mem_map.mpr ⟨x,e,rfl⟩), ?_⟩
  intro x e
  obtain ⟨y,_,rfl⟩:= Grain.mem_map.mp e
  exact ⟨le_min (le_max_right ..) hab,min_le_right ..⟩

end OAI.NumberTheory.RankCircuits.HX.Obj.Flag

namespace OAI.NumberTheory.RankCircuits.HX.CutMap
open NSA
variable {G: Scale} {κ: HX.Sig G} {C: HX G κ} {κ₁: HX.Sig G} {D: HX G κ₁} {V: C.Obj} {W: D.Obj}
variable (f: CutMap V W) (X: V.Flag)

@[simp] theorem map_shift (a ma): f.map (X.shift a ma) = (f.map X).shift a ma :=
  f.map_rescore X

@[simp] theorem map_scale (a ma): f.map (X.scale a ma) = (f.map X).scale a ma :=
  f.map_rescore X

@[simp] theorem map_clamp (a b ma mb) :
    f.map (X.clamp a b ma mb) = (f.map X).clamp a b ma mb:= by
  apply Obj.Flag.ext
  intro t
  rw [cut_map,Obj.Flag.cut_clamp,Obj.Flag.cut_clamp,cut_map]
  split_ifs <;> first | exact f.bot | exact f.top | rfl
@[simp] theorem map_clip (b mb) :
    f.map (X.clip b mb) = (f.map X).clip b mb:= f.map_clamp ..

end OAI.NumberTheory.RankCircuits.HX.CutMap
end
end

-- OAI.NumberTheory.RankCircuits.NSA.MeasureOps
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

open Classical

namespace FMeasure

variable {I: Type*}

instance: Zero (FMeasure I) where
  zero:= {
    eval:= fun _ => 0
    eval_add:= by simp
    eval_mul:= by simp
    mono:= fun _ => le_rfl
    finite_support:= ⟨∅, fun _ _ _ => rfl⟩
  }

instance: Add (FMeasure I) where
  add μ ν:= {
    eval:= fun f => μ.eval f + ν.eval f
    eval_add:= by intros; rw [eval_add,eval_add]; exact add_add_add_comm ..
    eval_mul:= by intros; rw [eval_mul,eval_mul,mul_add]
    mono:= fun h => add_le_add (μ.mono h) (ν.mono h)
    finite_support:= by
      obtain ⟨s,hs⟩:= μ.finite_support
      obtain ⟨t,ht⟩:= ν.finite_support
      exact ⟨s ∪ t, fun f g h => congrArg₂ (· + ·)
        (hs f g fun _ hi => h _ (Finset.mem_union_left _ hi))
        (ht f g fun _ hi => h _ (Finset.mem_union_right _ hi))⟩
  }

def scale (a: ℝ) (μ: FMeasure I): FMeasure I where
  eval f:= max a 0 * μ.eval f
  eval_add:= by intros; rw [eval_add,mul_add]
  eval_mul:= by intros; rw [eval_mul,mul_left_comm]
  mono h:= mul_le_mul_of_nonneg_left (μ.mono h) (le_max_right ..)
  finite_support:= by
    obtain ⟨s,hs⟩:= μ.finite_support
    exact ⟨s, fun f g h => by rw [hs f g h]⟩

end FMeasure

namespace HMeasure

universe u v
variable {I : Obj.{u}} {J : Obj.{v}}

open ShelfModel Transfer Transfer.Prog Filter

instance: Zero (HMeasure I):= ⟨Prog.read ((_: PUnit.{1}) × Type u) (fun z => FMeasure z.2)
  (fun _ => 0) (push _ _ (fixed (Type u)) empty I) (HMeasure I) (by
    obtain ⟨j,X,h⟩:= exists_rep_hy I
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h) (rep_hMeasure h))⟩

instance: Add (HMeasure I):= ⟨fun μ ν =>
  Prog.read ((z: (y: (_: PUnit.{1}) × Type u) × FMeasure y.2) × FMeasure z.1.2)
    (fun z => FMeasure z.1.1.2) (fun z => z.1.2+z.2)
    (push _ _ (HMeasure I) (push _ _ (HMeasure I) (push _ _ (fixed (Type u)) empty I) μ) ν)
    (HMeasure I) (by
      obtain ⟨j,X,a⟩:= exists_rep_hy I
      obtain ⟨r,M,b⟩:= (rep_hMeasure a).exists_rep μ
      obtain ⟨s,N,c⟩:= (rep_hMeasure (a.reidx r)).exists_rep ν
      have d:= (a.reidx r).reidx s
      exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
        (models_push _ _ _ _ _ _ _ models_empty d) (b.reidx s)) c) (rep_hMeasure d))⟩

def scale (a: fixed Real) (μ: HMeasure I): HMeasure I :=
  Prog.read ((z: (_: (_: PUnit.{1}) × Type u) × ℝ) × FMeasure z.1.2)
    (fun z => FMeasure z.1.1.2) (fun z => FMeasure.scale z.1.2 z.2)
    (push _ _ (HMeasure I) (push _ _ (fixed ℝ) (push _ _ (fixed (Type u)) empty I) a) μ)
    (HMeasure I) (by
      obtain ⟨j,X,A,h,e⟩:= pair_rep_hy I a
      obtain ⟨r,M,b⟩:= (rep_hMeasure h).exists_rep μ
      exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
        (models_push _ _ _ _ _ _ _ models_empty (h.reidx r)) (e.reidx r)) b) (rep_hMeasure (h.reidx r)))

def sum [HFinite J] (μ: J → HMeasure I): HMeasure I :=
  bind (count (HFinset.univ J)) μ

section
variable {j: Stage} {X : Sample → Type u} {Y : Sample → Type v} {μ ν: HMeasure I} {M N: ∀ i, FMeasure (X i)}

theorem repZero (h: Rep j I X): Rep j (0: HMeasure I) (fun i => (0 : FMeasure (X i))) :=
  rep_read ((_ : PUnit.{1}) × Type u) (fun z => FMeasure z.2)
    (fun _ => 0) (push _ _ (fixed (Type u)) empty I) (HMeasure I) _ _
    (models_push _ _ _ _ _ _ _ models_empty h)

theorem repAdd (a: Rep j I X) (b: Rep j μ M) (c: Rep j ν N) :
    Rep j (μ+ν) (fun i => M i+N i) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ models_empty a) b) c)

theorem repScale {x: fixed ℝ} {A: Sample → ℝ}
    (a: Rep j I X) (b: Rep j x A) (c: Rep j μ M) :
    Rep j (scale x μ) (fun i => FMeasure.scale (A i) (M i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ models_empty a) b) c)

theorem repSum [HFinite J] {u: Arr J (HMeasure I)} {F: ∀ i, Y i → FMeasure (X i)}
    (a: Rep j I X) (b: Rep j J Y) (c: Rep j u F)
    {S: ∀ i, Finset (Y i)} (d: Rep j (HFinset.univ J) S) :
    Rep j (sum (fun k => u k)) (fun i => (FMeasure.count (S i)).bind (F i)):= by
  rw [sum,bind,opack_arr]
  exact rep_bindArr b a (rep_count b d) c

end

@[simp] theorem mass_zero: mass (0: HMeasure I) = 0:= by
  obtain ⟨j,X,a⟩:= exists_rep_hy I
  exact (rep_mass a (repZero a)).unique (pz _)

@[simp] theorem mass_add (μ ν: HMeasure I) :
    mass (μ + ν) = mass μ + mass ν:= by
  obtain ⟨j,X,a⟩:= exists_rep_hy I
  obtain ⟨r,M,b⟩:= (rep_hMeasure a).exists_rep μ
  obtain ⟨s,N,c⟩:= (rep_hMeasure (a.reidx r)).exists_rep ν
  have d:= (a.reidx r).reidx s
  exact (rep_mass d (repAdd d (b.reidx s) c)).unique
    (pa (rep_mass d (b.reidx s)) (rep_mass d c))

@[simp] theorem mass_scale (a: fixed Real) (μ: HMeasure I) :
    mass (scale a μ) = max a 0 * mass μ:= by
  obtain ⟨j,X,A,h,e⟩:= pair_rep_hy I a
  obtain ⟨r,M,b⟩:= (rep_hMeasure h).exists_rep μ
  have d:= h.reidx r
  exact (rep_mass d (repScale d (e.reidx r) b)).unique
    (pm (pmax (e.reidx r) (pz _)) (rep_mass d b))

theorem mass_sum [Testable J] [HFinite J] {μ: J → HMeasure I} (h: Legal μ) :
    mass (sum μ) = hsum (fun j => mass (μ j)):= by
  obtain ⟨u,rfl⟩:= h.internal
  obtain ⟨j,X,Y,a,b⟩:= pair_rep_hy I J
  obtain ⟨s,F,c⟩:= (rep_arr b (rep_hMeasure a)).exists_rep u
  obtain ⟨r,S,d⟩:= (rep_hFinset (b.reidx s)).exists_rep (HFinset.univ J)
  have A:= (a.reidx s).reidx r
  have B:= (b.reidx s).reidx r
  exact (rep_mass A (repSum A B (c.reidx r) d)).unique
    (rep_heval B (rep_count B d) (fun k => mass (u k)) (fun i k => (F (r i) k).mass)
      (fun _ o _ e => rep_mass (A.reidx o) (rep_ieval (B.reidx o) (rep_hMeasure (A.reidx o))
        ((c.reidx r).reidx o) e)))

theorem zero_eval (f: I → fixed Real): heval 0 f = 0:= by
  unfold heval
  generalize opackOn _ f = g
  obtain ⟨j,X,a⟩:= exists_rep_hy I
  obtain ⟨r,F,b⟩:= (rep_arr a (rep_std _ ℝ)).exists_rep g
  exact (rep_eval (a.reidx r) (repZero (a.reidx r)) b).unique (pz _)

@[simp] theorem supp_zero: supp (0: HMeasure I) = ∅:= by
  obtain ⟨j,X,a⟩:= exists_rep_hy I
  apply ((rep_supp a (repZero a)).eq_iff (HFinset.rep_emptySet a)).mpr
  exact Eventually.of_forall fun i => by
    ext
    simp [FMeasure.mem_supp_iff]
    rfl

theorem supp_add (μ ν: HMeasure I): supp (μ + ν) = supp μ ∪ supp ν:= by
  obtain ⟨j,X,a⟩:= exists_rep_hy I
  obtain ⟨r,M,b⟩:= (rep_hMeasure a).exists_rep μ
  obtain ⟨s,N,c⟩:= (rep_hMeasure (a.reidx r)).exists_rep ν
  have d:= (a.reidx r).reidx s
  apply ((rep_supp d (repAdd d (b.reidx s) c)).eq_iff
    (HFinset.rep_binary (fun _ x y => x ∪ y) d (rep_supp d (b.reidx s)) (rep_supp d c))).mpr
  refine Eventually.of_forall fun i => ?_
  ext k
  simp only [FMeasure.mem_supp_iff_pos,Finset.mem_union]
  change 0 < (M (s i)).weight k + (N i).weight k ↔ _
  have:= (M (s i)).weight_nonneg k
  have:= (N i).weight_nonneg k
  grind

theorem supp_scale (a: fixed Real) (μ: HMeasure I): supp (scale a μ) ⊆ supp μ:= by
  intro i
  rw [mem_supp,mem_supp]
  obtain ⟨j,X,A,h,e⟩:= pair_rep_hy I a
  obtain ⟨r,M,b⟩:= (rep_hMeasure h).exists_rep μ
  obtain ⟨s,K,c⟩:= (h.reidx r).exists_rep i
  have d:= (h.reidx r).reidx s
  intro p
  apply (plt (pz _) (rep_weight d (b.reidx s) c)).mpr
  exact ((plt (pz _) (rep_weight d (repScale d ((e.reidx r).reidx s) (b.reidx s)) c)).mp p).mono
    fun _ v => pos_of_mul_pos_right v (le_max_right ..)

theorem supp_sum [Testable J] [d: HFinite J] {μ: J → HMeasure I} (h: Legal μ) {i: I} :
    i ∈ supp (sum μ) ↔ ∃ j, i ∈ supp (μ j):= by
  obtain ⟨u,rfl⟩:= h.internal
  obtain ⟨j,X,Y,a,b⟩:= pair_rep_hy I J
  obtain ⟨s,F,c⟩:= (rep_arr b (rep_hMeasure a)).exists_rep u
  obtain ⟨r,K,e⟩:= (a.reidx s).exists_rep i
  obtain ⟨v,_,f⟩:= reindex_of_eventually ((rep_finite ((b.reidx s).reidx r)).mp d.out)
  have A:= ((a.reidx s).reidx r).reidx v
  have B:= ((b.reidx s).reidx r).reidx v
  have C:= (c.reidx r).reidx v
  have E:= e.reidx v
  have w:= repSum A B C (HFinset.rep_allS B d.out f)
  have k:= tr_ex _ _ (fun l => i ∈ supp (u l))
    (fun z l => K (v z) ∈ (F (r (v z)) l).supp) B
    fun _ o _ p => HFinset.rep_mem (A.reidx o) (rep_supp (A.reidx o)
      (rep_ieval (B.reidx o) (rep_hMeasure (A.reidx o)) (C.reidx o) p)) (E.reidx o)
  refine Iff.trans (HFinset.rep_mem A (rep_supp A w) E)
    (Iff.trans (eventually_congr ?_) (Iff.symm k))
  refine Eventually.of_forall fun z => ?_
  letI:= f z
  letI:= Fintype.ofFinite (Y (s (r (v z))))
  simp [FMeasure.mem_supp_iff,FMeasure.weight_bind,Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => FMeasure.weight_nonneg _ _)]

@[simp] theorem supp_dirac (i: I): supp (dirac i) = {i}:= by
  obtain ⟨j,X,a⟩:= exists_rep_hy I
  obtain ⟨r,K,b⟩:= a.exists_rep i
  have d:= a.reidx r
  apply ((rep_supp d (rep_dirac d b)).eq_iff (HFinset.rep_sing d b)).mpr
  exact Eventually.of_forall fun z => by ext; simp [FMeasure.mem_supp_iff,FMeasure.weight]

open Growth

theorem boundedCard {x y : fixed ℝ} (a : 0 ≤ x) (h : x ≤ y) : Grow horizonH x y :=
  Grow.of_abs_le (by rw [abs_of_nonneg a,abs_of_nonneg (a.trans h)]; exact h)

theorem slim_iff (μ: HMeasure I) :
    SlimSupport μ ↔ Grow horizonH (HFinset.card (supp μ): (fixed Real)) 1:= by
  rw [← HFinset.hcard_sub,← testable_iff_card]
  exact ⟨fun _ => SlimSupport.test,fun h => ⟨h⟩⟩

instance: SlimSupport (0: HMeasure I):= by
  rw [slim_iff,supp_zero]
  obtain ⟨j,X,h⟩:= exists_rep_hy I
  have e: (HFinset.card (∅: HFinset I): (fixed Real)) = 0 :=
    ((phnat (α:=ℝ) (HFinset.rep_card h (HFinset.rep_emptySet h))).eq_iff (pz _)).mpr
      (Eventually.of_forall fun _ => by simp)
  rw [e]
  exact Grow.zero _

instance (i: I): SlimSupport (dirac i):= by
  rw [slim_iff,supp_dirac]
  obtain ⟨j,X,h⟩:= exists_rep_hy I
  obtain ⟨r,K,b⟩:= h.exists_rep i
  have a:= h.reidx r
  have e: (HFinset.card ({i}: HFinset I): (fixed Real)) = 1 :=
    ((phnat (α:=ℝ) (HFinset.rep_card a (HFinset.rep_sing a b))).eq_iff (po _)).mpr
      (Eventually.of_forall fun _ => by simp)
  rw [e]
  exact Grow.refl _

instance (μ ν: HMeasure I) [SlimSupport μ] [SlimSupport ν]: SlimSupport (μ+ν):= by
  rw [slim_iff,supp_add]
  have e: (HFinset.card (supp μ ∪ supp ν): (fixed Real)) ≤
      (HFinset.card (supp μ): (fixed Real)) + HFinset.card (supp ν):= by
    obtain ⟨j,a,b⟩:= exists_rep_hy I
    obtain ⟨r,S,c⟩:= (rep_hFinset b).exists_rep (supp μ)
    obtain ⟨w,T,d⟩:= (rep_hFinset (b.reidx r)).exists_rep (supp ν)
    have g:= (b.reidx r).reidx w
    have l:= c.reidx w
    open HFinset in
      apply (ple (phnat (α:=ℝ) (rep_card g (rep_binary (fun _ x y => x ∪ y) g l d)))
        (pa (phnat (rep_card g l)) (phnat (rep_card g d)))).mpr
    exact Eventually.of_forall fun i => by exact_mod_cast Finset.card_union_le (S (w i)) (T i)
  exact (boundedCard (trop_hnatCast _) e).trans
    (((slim_iff μ).mp inferInstance).add ((slim_iff ν).mp inferInstance))

instance (a: fixed Real) (μ: HMeasure I) [SlimSupport μ]: SlimSupport (scale a μ):= by
  rw [slim_iff]
  have e:= supp_scale a μ
  have h: (HFinset.card (supp (scale a μ)): (fixed Real)) ≤ HFinset.card (supp μ):= by
    obtain ⟨j,X,b⟩:= exists_rep_hy I
    obtain ⟨r,S,c⟩:= (rep_hFinset b).exists_rep (supp (scale a μ))
    obtain ⟨w,T,d⟩:= (rep_hFinset (b.reidx r)).exists_rep (supp μ)
    have g:= (b.reidx r).reidx w
    have l:= c.reidx w
    have k:= tr_all _ _ (fun i => i ∈ supp (scale a μ) → i ∈ supp μ)
      (fun i x => x ∈ S (w i) → x ∈ T i) g
      (fun _ v _ x => tr_arrow _ _ _ _ (HFinset.rep_mem (g.reidx v) (l.reidx v) x)
        (HFinset.rep_mem (g.reidx v) (d.reidx v) x))
    apply hnatCast_le.mpr
    apply (ple (HFinset.rep_card g l) (HFinset.rep_card g d)).mpr
    exact (k.mp fun _ z => e z).mono fun i f => Finset.card_le_card fun _ => f _
  exact (boundedCard (trop_hnatCast _) h).trans ((slim_iff μ).mp inferInstance)

set_option maxHeartbeats 1500000 in
theorem slim_sum [Testable J] [d: HFinite J] {μ: J → HMeasure I} [∀ j, SlimSupport (μ j)]
    (h: Legal μ): SlimSupport (sum μ):= by
  obtain ⟨u,rfl⟩:= h.internal
  let B:= opack (fun j => SupportObj (u j))
  have eB: ∀ j, ieval B j = SupportObj (u j) :=
    opack_apply (legal_fun fun _ _ k => plot_support (legal_auto I _) ((legal_ieval_const u).map k))
  haveI: ∀ j, Testable (ieval B j):= fun j => by rw [eB]; exact SlimSupport.test
  have b:= testable_card (ISigma B)
  have e: ∀ i ∈ supp (sum u), ∃ j, i ∈ supp (u j) :=
    fun _ => (supp_sum (μ:=u) (legal_ieval_const u)).mp
  have x: (HFinset.card (supp (sum u)): (fixed Real)) ≤ hcard (ISigma B):= by
    obtain ⟨j,X,Y,a,y⟩:= pair_rep_hy I J
    obtain ⟨s,F,c⟩:= (rep_arr y (rep_hMeasure a)).exists_rep u
    obtain ⟨v,S,hS⟩:= (rep_hFinset (a.reidx s)).exists_rep (supp (sum u))
    have A:= (a.reidx s).reidx v
    have D:= (y.reidx s).reidx v
    have C:= c.reidx v
    let p:= fun i k => (F (v i) k).supp
    have r: Rep v.stage B (fun i k => {x // x ∈ p i k}) :=
      opack_rep _ _ _ _ _ _ D (rep_std _ (Type u)) fun _ o _ w =>
        rep_isubtype (A.reidx o) (HFinset.rep_pred (A.reidx o)
          (rep_supp (A.reidx o) (rep_ieval (D.reidx o) (rep_hMeasure (A.reidx o)) (C.reidx o) w)))
    have z:= tr_all _ _ (fun i => i ∈ supp (sum u) → ∃ k, i ∈ supp (u k))
      (fun i x => x ∈ S i → ∃ k, x ∈ p i k) A fun x o X' w =>
        tr_arrow _ _ _ _ (HFinset.rep_mem (A.reidx o) (hS.reidx o) w)
          (tr_ex _ _ (fun k => x ∈ supp (u k)) (fun i k => X' i ∈ p (o i) k) (D.reidx o)
            fun _ q _ t => HFinset.rep_mem ((A.reidx o).reidx q)
              (rep_supp ((A.reidx o).reidx q) (rep_ieval ((D.reidx o).reidx q)
                (rep_hMeasure ((A.reidx o).reidx q)) ((C.reidx o).reidx q) t)) (w.reidx q))
    apply hnatCast_le.mpr
    apply (ple (HFinset.rep_card A hS) (rep_hcard (rep_sigma D r))).mpr
    filter_upwards [z.mp e,(rep_finite D).mp d.out] with i m hn
    letI:= hn
    have size (s: Finset (X (s (v i)))): s.card = Nat.card s:= by simp
    rw [size]
    choose f hf using m
    apply Nat.card_le_card_of_injective
      (fun a => ⟨f a.val a.property,a.val,hf a.val a.property⟩)
    exact fun _ _ q => Subtype.ext (congrArg (fun z => z.2.val) q)
  rw [slim_iff]
  exact (boundedCard (trop_hnatCast _) x).trans b

end HMeasure

end OAI.NumberTheory.RankCircuits.NSA
end
end
