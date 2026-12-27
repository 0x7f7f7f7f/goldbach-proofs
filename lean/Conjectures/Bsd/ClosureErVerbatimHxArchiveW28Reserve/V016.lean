import Conjectures.Bsd.ClosureErVerbatimHxArchiveW28P757Part1Reserve.V015

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2. -/

-- OAI.NumberTheory.RankCircuits.Flags.Pair

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX.Obj

open NSA Growth Tally

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

namespace Flag

set_option synthInstance.maxSize 2048 in
def moment (X : V.Flag) (a : V.Sub) := X.lift fun b => (a ⊓ b).dim

set_option synthInstance.maxSize 2048 in
def pair (X Y : V.Flag) := X.lift Y.moment

set_option synthInstance.maxSize 2048 in
theorem legal_moment : Legal (@moment G κ C) := by
  refine legal_fun fun _ _ v => plot_fun fun _ r _ p => plot_fun fun _ q _ u => ?_
  have d := (v.reindex r).reindex q
  exact ((legal_lift.map d).app (p.reindex q)).app
    (plot_fun fun _ o _ a => (Sub.legal_dim.map (d.reindex o)).app
      (((Sub.legal_inf.map (d.reindex o)).app (u.reindex o)).app a))

theorem legal_cap_dim (V : C.Obj) : Legal (fun a b : V.Sub => (a ⊓ b).dim) :=
  legal_fun fun _ _ a => plot_fun fun P r _ b =>
    (Sub.legal_dim.map (legal_auto V P)).app
      (((Sub.legal_inf.map (legal_auto V P)).app (a.reindex r)).app b)

theorem legal_moment_at (X : V.Flag) : Legal X.moment :=
  (legal_moment.app (legal_auto V)).app (legal_auto X)

theorem legal_dim_at (a : V.Sub) : Legal (fun b => (a ⊓ b).dim) :=
  (legal_cap_dim V).app (legal_auto a)

set_option synthInstance.maxSize 2048 in
theorem legal_pair : Legal (@pair G κ C) := by
  refine legal_fun fun _ _ v => plot_fun fun _ r _ p => plot_fun fun _ q _ u => ?_
  have d := (v.reindex r).reindex q
  exact ((legal_lift.map d).app (p.reindex q)).app ((legal_moment.map d).app u)

variable (X Y Z T : V.Flag)

set_option synthInstance.maxSize 2048 in
@[simp] theorem moment_bot : X.moment ⊥ = 0 := by
  rw [moment,lift_layer _ _ (legal_dim_at ⊥),← Piece.integral_zero]
  apply congrArg Piece.integral
  apply Piece.ext
  intro t
  simp [density_val,Piece.zero_val]

set_option synthInstance.maxSize 2048 in
@[simp] theorem moment_top : X.moment ⊤ = X.tr := by simp [moment,tr]

set_option synthInstance.maxSize 2048 in
theorem pair_comm : X.pair Y = Y.pair X := by
  have e := lift_comm X Y (fun a b => (a ⊓ b).dim) (legal_cap_dim V)
  refine e.trans ?_
  rw [pair]
  congr 1; funext b; simp only [moment,inf_comm _ b]

set_option synthInstance.maxSize 2048 in
theorem moment_sort (a b) :
    X.moment a + Y.moment b ≤
      (X ⊓ Y).moment (a ⊓ b) + (X ⊔ Y).moment (a ⊔ b) := by
  unfold moment
  simp only [lift_layer _ _ (legal_dim_at _),← Piece.integral_add]
  apply Piece.integral_le
  intro t
  simp only [Piece.add_val,density_val]
  have k := dim_sort a (X.cut t) b (Y.cut t)
  rw [cut_inf,cut_sup,cut_zero]
  split
  · simp only [inf_top_eq]; linarith [Sub.dim_inf_add_sup a b]
  · simpa using k

set_option synthInstance.maxSize 2048 in
theorem supermodular_moment : Supermodular X.moment :=
  fun a b => by simpa using moment_sort X X a b

set_option synthInstance.maxSize 2048 in
theorem pair_superadd : X.pair Z + Y.pair Z ≤ (X + Y).pair Z :=
  Z.supermodular_moment.lift_add X Y Z.legal_moment_at

set_option synthInstance.maxSize 2048 in
theorem pair_sort :
    X.pair Y + Z.pair T ≤ (X ⊓ Z).pair (Y ⊓ T) + (X ⊔ Z).pair (Y ⊔ T) := by
  unfold pair
  simp only [lift_layer _ _ (legal_moment_at _),← Piece.integral_add]
  apply Piece.integral_le
  intro t
  simp only [Piece.add_val,density_val]
  have k := moment_sort Y T (X.cut t) (Z.cut t)
  rw [cut_inf,cut_sup,cut_zero]
  split
  · simp only [moment_top]; linarith [tr_sort Y T]
  · simpa using k

set_option synthInstance.maxSize 2048 in
@[simp] theorem pair_zero : X.pair 0 = 0 := by rw [pair_comm,pair,lift_zero]

set_option synthInstance.maxSize 2048 in
@[simp] theorem zero_pair : (0 : V.Flag).pair X = 0 := lift_zero _

set_option synthInstance.maxSize 2048 in
@[simp] theorem const_pair (a ma) : (V.const a ma).pair X = G.res a * X.tr := by
  rw [pair,lift_const _ _ _ X.legal_moment_at]; simp

set_option synthInstance.maxSize 2048 in
@[simp] theorem pair_const (a ma) : X.pair (V.const a ma) = G.res a * X.tr :=
  (pair_comm ..).trans (const_pair ..)

set_option synthInstance.maxSize 2048 in
@[simp] theorem scale_pair (a ma) :
    (X.scale a ma).pair Y = max (G.res a) 0 * X.pair Y :=
  X.lift_scale _ a ma Y.legal_moment_at

set_option synthInstance.maxSize 2048 in
@[simp] theorem shift_pair (a ma) : (X.shift a ma).pair Y = X.pair Y + G.res a * Y.tr := by
  rw [pair,X.lift_shift _ a ma Y.legal_moment_at,pair]; simp

set_option synthInstance.maxSize 2048 in
theorem moment_mono_slope {X Y : V.Flag} (k : X ≤ Y) {u v : V.Sub} (e : u ≤ v) :
    X.moment v - X.moment u ≤ Y.moment v - Y.moment u := by
  have h := moment_sort X Y v u
  rw [inf_of_le_left k,sup_of_le_right k,inf_of_le_right e,sup_of_le_left e] at h
  linarith

set_option synthInstance.maxSize 2048 in
@[simp] theorem moment_const (a ma) (u : V.Sub) :
    (V.const a ma).moment u = G.res a * u.dim := by
  rw [moment,lift_const _ _ _ (legal_dim_at u)]; simp

variable {Z} {b : (fixed Real)}

set_option synthInstance.maxSize 2048 in
theorem box.moment_slope (hz : Z.box b) {u v : V.Sub} (e : u ≤ v)
    (mb : G.Mod b := by assumption) :
    |Z.moment v - Z.moment u| ≤ G.res b * (v.dim - u.dim) := by
  obtain ⟨l,r⟩ := (within_iff _ _ _ mb.neg mb).mp hz
  have k := moment_mono_slope l e
  have j := moment_mono_slope r e
  simp only [moment_const,Scale.res_neg] at k j
  rw [abs_le]; constructor <;> linarith

set_option synthInstance.maxSize 2048 in
theorem box.pair_sub_le (hz : Z.box b) (mb : G.Mod b := by assumption) :
    X.pair Z - Y.pair Z ≤ G.res b * X.d₁ Y :=
  lift_sub_le X Y Z.moment _ (fun _ _ e => hz.moment_slope e mb) Z.legal_moment_at

set_option synthInstance.maxSize 2048 in
theorem box.pair_lip (hz : Z.box b) (mb : G.Mod b := by assumption) :
    |X.pair Z - Y.pair Z| ≤ G.res b * X.d₁ Y :=
  abs_sub_le_iff.mpr ⟨hz.pair_sub_le X Y mb, X.d₁_comm Y ▸ hz.pair_sub_le Y X mb⟩

end Flag

namespace Frame
variable {F : V.Frame} {X Y : V.Flag} (x : F.Code X) (y : F.Code Y)
namespace Code

set_option synthInstance.maxSize 2048 in
theorem moment {a p} [DecidablePred p] (m : F.Marks a p) :
    X.moment a = Scale.sum (fun i => if p i then x.res i * F.mass i else 0) := by
  have lp : Legal p := m.legal
  have : Testable F.index := Scale.Small.testable G _
  refine (x.lift_eq (fun b => (a ⊓ b).dim) (fun i => if p i then F.mass i else 0) ?_
    (Flag.legal_dim_at a) (legal_switch lp F.legal_mass (legalK _))).trans ?_
  · intro b q _ n
    have lq : Legal q := n.legal
    rw [inf_bot_eq,Sub.dim_bot,sub_zero,(m.inf n).dim]
    apply congrArg Scale.sum
    funext i
    by_cases h : q i <;> simp [h]
  · apply congrArg Scale.sum; funext i; split <;> simp

set_option synthInstance.maxSize 2048 in
theorem pair : X.pair Y = Scale.sum (fun i => x.res i * y.res i * F.mass i) := by
  simp only [mul_assoc]
  refine x.lift_eq Y.moment (fun i => y.res i * F.mass i) ?_ Y.legal_moment_at
    (legal_bin Scale.legal_mul y.legal_res F.legal_mass)
  intro a p _ m
  rw [Flag.moment_bot,sub_zero,y.moment m]

end Code
set_option synthInstance.maxSize 2048 in
theorem Code.over : X.over Y = Scale.sum (fun i => max (x.res i - y.res i) 0 * F.mass i) := by
  rw [Flag.over_eq,(x.sup y).tr,y.tr]
  rw [← Scale.sum_sub (legal_bin Scale.legal_mul (x.sup y).legal_res F.legal_mass)
    (legal_bin Scale.legal_mul y.legal_res F.legal_mass)]
  apply congrArg Scale.sum
  funext i
  rw [Code.res_sup,← sub_mul,← max_sub_sub_right,sub_self]

namespace Code
theorem legal_over_term : Legal (fun i => max (x.res i - y.res i) 0 * F.mass i) :=
  legal_bin Scale.legal_mul (legal_bin Scale.legal_max
    (legal_bin Scale.legal_sub x.legal_res y.legal_res) (legalK _)) F.legal_mass

set_option synthInstance.maxSize 2048 in
theorem d₁ : X.d₁ Y = Scale.sum (fun i => |x.res i - y.res i| * F.mass i) := by
  rw [Flag.d₁,x.over y,y.over x]
  rw [← Scale.sum_add (x.legal_over_term y) (y.legal_over_term x)]
  apply congrArg Scale.sum
  funext i
  rw [← add_mul]
  congr 1
  rcases le_total (x.res i) (y.res i) with e|e
  · rw [max_eq_right (sub_nonpos.mpr e),max_eq_left (sub_nonneg.mpr e),
      zero_add,abs_of_nonpos (sub_nonpos.mpr e),neg_sub]
  · rw [max_eq_left (sub_nonneg.mpr e),max_eq_right (sub_nonpos.mpr e),
      abs_of_nonneg (sub_nonneg.mpr e)]
    simp

end Code
end Frame

end OAI.NumberTheory.RankCircuits.HX.Obj

end
end

-- OAI.NumberTheory.RankCircuits.Flags.Score

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag

open NSA Growth Tally

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

variable (X Y : V.Flag) {a b : (fixed Real)} {ma : G.Mod a} {mb : G.Mod b}

set_option synthInstance.maxSize 2048 in
theorem plus_comm : X + Y = Y + X := by
  obtain ⟨F,x,y,_⟩ := X.frame Y
  rw [(x.add y).eq_iff (y.add x)]
  intro i _; simp [add_comm]

set_option synthInstance.maxSize 2048 in
@[simp] theorem zero_plus : (0 : V.Flag) + X = X := by
  obtain ⟨F,x,_⟩ := X.ordered_frame
  rw [(F.zero.add x).eq_iff (x)]
  intro i _; simp

set_option synthInstance.maxSize 2048 in
@[simp] theorem plus_const : X + (V.const a ma) = X.shift a ma := by
  obtain ⟨F,x,_⟩ := X.ordered_frame
  rw [(x.add (F.const a ma)).eq_iff (x.shift a ma)]
  intro i _; simp

set_option synthInstance.maxSize 2048 in
@[simp] theorem shift_zero : X.shift 0 = X := by
  obtain ⟨F,x,_⟩ := X.ordered_frame
  rw [(x.shift 0 G.mod_zero).eq_iff (x)]
  intro i _; simp

set_option synthInstance.maxSize 2048 in
@[simp] theorem zero_shift : (0 : V.Flag).shift a ma = V.const a ma := by
  obtain ⟨F,x,_⟩ := (0 : V.Flag).ordered_frame
  rw [(F.zero.shift a ma).eq_iff (F.const a ma)]
  intro i _; simp

set_option synthInstance.maxSize 2048 in
@[simp] theorem const_shift : (V.const a ma).shift b mb = V.const (a+b) (ma.add mb) := by
  obtain ⟨F,x,_⟩ := (0 : V.Flag).ordered_frame
  rw [((F.const a ma).shift b mb).eq_iff (F.const (a+b) (ma.add mb))]
  intro i _; simp

set_option synthInstance.maxSize 2048 in
@[simp] theorem shift_shift : (X.shift a ma).shift b mb = X.shift (a+b) (ma.add mb) := by
  obtain ⟨F,x,_⟩ := X.ordered_frame
  rw [((x.shift a ma).shift b mb).eq_iff (x.shift (a+b) (ma.add mb))]
  intro i _; simp [add_assoc]

set_option synthInstance.maxSize 2048 in
theorem shift_add : (X.shift a ma) + Y = (X + Y).shift a ma := by
  obtain ⟨F,x,y,_⟩ := X.frame Y
  rw [((x.shift a ma).add y).eq_iff ((x.add y).shift a ma)]
  intro i _; simp; ring

set_option synthInstance.maxSize 2048 in
@[simp] theorem scale_one : X.scale 1 G.mod_one = X := by
  obtain ⟨F,x,_⟩ := X.ordered_frame
  rw [(x.scale 1 G.mod_one).eq_iff (x)]
  intro i _; simp

set_option synthInstance.maxSize 2048 in
@[simp] theorem scale_zero : X.scale 0 G.mod_zero = (0 : V.Flag) := by
  obtain ⟨F,x,_⟩ := X.ordered_frame
  rw [(x.scale 0 G.mod_zero).eq_iff (F.zero)]
  intro i _; simp

set_option synthInstance.maxSize 2048 in
@[simp] theorem zero_scale : (0 : V.Flag).scale a ma = (0 : V.Flag) := by
  obtain ⟨F,x,_⟩ := (0 : V.Flag).ordered_frame
  rw [(F.zero.scale a ma).eq_iff (F.zero)]
  intro i _; simp

set_option synthInstance.maxSize 2048 in
@[simp] theorem const_scale :
    (V.const b mb).scale a ma = V.const (max a 0 * b) ((ma.max G.mod_zero).mul mb) := by
  obtain ⟨F,x,_⟩ := (0 : V.Flag).ordered_frame
  rw [((F.const b mb).scale a ma).eq_iff (F.const (max a 0 * b) ((ma.max G.mod_zero).mul mb))]
  intro i _; simp

set_option synthInstance.maxSize 2048 in
theorem scale_add : (X + Y).scale a ma = (X.scale a ma) + (Y.scale a ma) := by
  obtain ⟨F,x,y,_⟩ := X.frame Y
  rw [((x.add y).scale a ma).eq_iff ((x.scale a ma).add (y.scale a ma))]
  intro i _; simp [mul_add]

set_option synthInstance.maxSize 2048 in
@[simp] theorem seg_zero : X.seg Y 0 = X := by
  obtain ⟨F,x,y,_⟩ := X.frame Y
  rw [(x.seg y 0).eq_iff (x)]
  intro i _; simp

set_option synthInstance.maxSize 2048 in
@[simp] theorem seg_one : X.seg Y 1 = Y := by
  obtain ⟨F,x,y,_⟩ := X.frame Y
  rw [(x.seg y 1).eq_iff (y)]
  intro i _; simp

set_option synthInstance.maxSize 2048 in
@[simp] theorem seg_self (t) : X.seg X t = X := by
  obtain ⟨F,x,_⟩ := X.ordered_frame
  rw [(x.seg x t).eq_iff (x)]
  intro i _; simp; ring

set_option synthInstance.maxSize 2048 in
theorem seg_comm (t) : X.seg Y t = Y.seg X (1-t) := by
  obtain ⟨F,x,y,_⟩ := X.frame Y
  rw [(x.seg y t).eq_iff (y.seg x (1-t))]
  have z : min (max (1-t) 0) 1 = 1 - min (max t 0) 1 := by
    rcases le_total t 0 with e|e
    · rw [max_eq_right e,min_eq_left zero_le_one,sub_zero]
      exact min_eq_right ((by linarith only [e] : 1 ≤ 1-t).trans (le_max_left ..))
    rw [max_eq_left e]
    rcases le_total t 1 with h|h
    · rw [max_eq_left (sub_nonneg.mpr h),min_eq_left h,min_eq_left (sub_le_self _ e)]
    · rw [max_eq_right (sub_nonpos.mpr h),min_eq_left zero_le_one,min_eq_right h,sub_self]
  intro i _
  rw [Frame.Code.val_seg,Frame.Code.val_seg,z]
  ring

set_option synthInstance.maxSize 2048 in
theorem sup_scale : (X ⊔ Y).scale a ma = (X.scale a ma) ⊔ (Y.scale a ma) := by
  obtain ⟨F,x,y,_⟩ := X.frame Y
  rw [((x.sup y).scale a ma).eq_iff ((x.scale a ma).sup (y.scale a ma))]
  intro i _
  simp only [Frame.Code.val_scale,Frame.Code.val_sup]
  rcases le_total (x.val i) (y.val i) with e|e
  · rw [max_eq_right e,max_eq_right (mul_le_mul_of_nonneg_left e (le_max_right ..))]
  · rw [max_eq_left e,max_eq_left (mul_le_mul_of_nonneg_left e (le_max_right ..))]

set_option synthInstance.maxSize 2048 in
theorem sup_shift : (X ⊔ Y).shift a ma = X.shift a ma ⊔ Y.shift a ma := by apply Obj.Flag.ext; intro t; simp

set_option synthInstance.maxSize 2048 in
theorem inf_shift : (X ⊓ Y).shift a ma = X.shift a ma ⊓ Y.shift a ma := by apply Obj.Flag.ext; intro t; simp

set_option synthInstance.maxSize 2048 in
@[simp] theorem over_scale : (X.scale a ma).over (Y.scale a ma) =
    max (G.res a) 0 * X.over Y := by rw [over_eq, ← sup_scale, tr_scale,tr_scale,over_eq,mul_sub]

set_option synthInstance.maxSize 2048 in
@[simp] theorem over_shift : (X.shift a ma).over (Y.shift a ma) = X.over Y := by
  rw [over_eq,← sup_shift,tr_shift,tr_shift,over_eq]; ring

set_option synthInstance.maxSize 2048 in
@[simp] theorem d₁_scale : (X.scale a ma).d₁ (Y.scale a ma) =
    max (G.res a) 0 * X.d₁ Y := by simp [d₁,mul_add]

set_option synthInstance.maxSize 2048 in
@[simp] theorem d₁_shift : (X.shift a ma).d₁ (Y.shift a ma) = X.d₁ Y := by simp [d₁]

set_option synthInstance.maxSize 2048 in
@[simp] theorem over_const : (V.const a ma).over (V.const b mb) =
    max (G.res a - G.res b) 0 * V.dim := by
  obtain ⟨F,_,_⟩ := (0 : V.Flag).ordered_frame
  rw [(F.const a ma).over (F.const b mb), ← F.sum_mass]
  rw [← Scale.sum_mul _ F.legal_mass]
  apply congrArg Scale.sum
  funext i
  simp only [Frame.Code.res_const]

set_option synthInstance.maxSize 2048 in
@[simp] theorem d₁_const : (V.const a ma).d₁ (V.const b mb) =
    |G.res a - G.res b| * V.dim := by
  rw [d₁,over_const,over_const,← add_mul]; congr 1
  rcases le_total (G.res a) (G.res b) with e|e
  · rw [max_eq_right (sub_nonpos.mpr e),max_eq_left (sub_nonneg.mpr e),
      zero_add,abs_of_nonpos (sub_nonpos.mpr e),neg_sub]
  · rw [max_eq_left (sub_nonneg.mpr e),max_eq_right (sub_nonpos.mpr e),
      abs_of_nonneg (sub_nonneg.mpr e)]
    simp

variable (Z T : V.Flag)

set_option synthInstance.maxSize 2048 in
theorem over_add_add : (X+Z).over (Y+T) ≤ X.over Y + Z.over T := by
  have e := tr_mono (show ((X+Z) ⊔ (Y+T)) ≤ (X ⊔ Y) + (Z ⊔ T) from
    sup_le (add_mono le_sup_left le_sup_left) (add_mono le_sup_right le_sup_right))
  simp only [over_eq,tr_add]
  rw [tr_add] at e; linarith

set_option synthInstance.maxSize 2048 in
theorem over_inf_inf : (X ⊓ Z).over (Y ⊓ T) ≤ X.over Y + Z.over T :=
  (le_add_of_nonneg_right (over_nonneg ..)).trans (over_sort ..)

set_option synthInstance.maxSize 2048 in
theorem over_sup_sup : (X ⊔ Z).over (Y ⊔ T) ≤ X.over Y + Z.over T :=
  (le_add_of_nonneg_left (over_nonneg ..)).trans (over_sort ..)

set_option synthInstance.maxSize 2048 in
theorem d₁_add_add : (X + Z).d₁ (Y + T) ≤ X.d₁ Y + Z.d₁ T := by
  unfold d₁; rw [add_add_add_comm (X.over Y)]
  exact add_le_add (over_add_add ..) (over_add_add ..)

set_option synthInstance.maxSize 2048 in
theorem d₁_inf_inf : (X ⊓ Z).d₁ (Y ⊓ T) ≤ X.d₁ Y + Z.d₁ T := by
  unfold d₁; rw [add_add_add_comm (X.over Y)]
  exact add_le_add (over_inf_inf ..) (over_inf_inf ..)

set_option synthInstance.maxSize 2048 in
theorem d₁_sup_sup : (X ⊔ Z).d₁ (Y ⊔ T) ≤ X.d₁ Y + Z.d₁ T := by
  unfold d₁; rw [add_add_add_comm (X.over Y)]
  exact add_le_add (over_sup_sup ..) (over_sup_sup ..)

variable {X Y} {c : (fixed Real)}

set_option synthInstance.maxSize 2048 in
theorem over_le_of_le_shift (h : X ≤ Y.shift a ma) :
    X.over Y ≤ max (G.res a) 0 * V.dim := by
  refine (over_mono_left h Y).trans ?_
  obtain ⟨F,y,_⟩ := Y.ordered_frame
  rw [(y.shift _ ma).over y, ← F.sum_mass]
  rw [← Scale.sum_mul _ F.legal_mass]
  apply le_of_eq
  apply congrArg Scale.sum
  funext i
  rw [Frame.Code.res_shift, add_sub_cancel_left]

set_option synthInstance.maxSize 2048 in
theorem legal_dist_term {F : V.Frame} (x : F.Code X) (y : F.Code Y) :
    Legal (fun i => |x.res i - y.res i| * F.mass i) :=
  legal_bin Scale.legal_mul (legal_fun fun _ _ p => Scale.legal_abs.map
    ((Scale.legal_sub.map (x.legal_res.map p)).app (y.legal_res.map p))) F.legal_mass

theorem d₁_le_of_bracket (l : X.shift (-a) ma.neg ≤ Y)
    (r : Y ≤ X.shift a ma) :
    X.d₁ Y ≤ max (G.res a) 0 * V.dim := by
  obtain ⟨F,x,y,_⟩ := X.frame Y
  rw [x.d₁ y, ← F.sum_mass]
  rw [← Scale.sum_mul _ F.legal_mass]
  apply Scale.sum_mono (legal_dist_term x y) (legal_bin Scale.legal_mul (legalK _) F.legal_mass)
  intro i
  rcases (F.mass_nonneg i).eq_or_lt with e|e
  · rw [← e]; simp
  apply mul_le_mul_of_nonneg_right _ e.le
  have p := ((x.shift _ ma.neg).le_iff y).mp l i e
  have q := (y.le_iff (x.shift _ ma)).mp r i e
  simp only [Frame.Code.val_shift] at p q
  have u := Piece.resMonoSand ((x.mod i).add ma.neg) (y.mod i) p
  have v := Piece.resMonoSand (y.mod i) ((x.mod i).add ma) q
  rw [Scale.res_add (x.mod i) ma.neg, Scale.res_neg] at u
  rw [Scale.res_add (x.mod i) ma] at v
  simp only [Frame.Code.res_eq]
  apply le_trans _ (le_max_left ..)
  apply abs_le.mpr
  constructor <;> linarith only [u,v]

set_option synthInstance.maxSize 2048 in
theorem box.d₁_zero (hx : X.box c) (mc : G.Mod c := by assumption) :
    X.d₁ 0 ≤ max (G.res c) 0 * V.dim := by
  obtain ⟨h,k⟩ := (within_iff _ _ _ mc.neg mc).mp hx
  rw [d₁_comm]
  exact d₁_le_of_bracket (ma := mc) (zero_shift.trans_le h) (k.trans_eq zero_shift.symm)

set_option synthInstance.maxSize 2048 in
theorem abs_tr_sub_le : |Z.tr - T.tr| ≤ Z.d₁ T :=
  abs_sub_le_iff.mpr ⟨(Z.tr_sub_le_over T).trans (over_le_d₁ ..),
    (T.tr_sub_le_over Z).trans ((over_le_d₁ ..).trans_eq (d₁_comm ..))⟩

set_option synthInstance.maxSize 2048 in
theorem box.pair_bound (hx : X.box c) (hy : Y.box c) (n : 0 ≤ c)
    (m : G.Mod c := by assumption) :
    |X.pair Y| ≤ G.res c ^ 2 * V.dim := by
  have e := hy.pair_lip X 0 m
  rw [zero_pair,sub_zero] at e
  have k := hx.d₁_zero m
  have p : 0 ≤ G.res c := by simpa only [Scale.res_zero] using Piece.resMonoSand G.mod_zero m n
  rw [max_eq_left p] at k
  rw [sq,mul_assoc]; exact e.trans (mul_le_mul_of_nonneg_left k p)

set_option synthInstance.maxSize 2048 in
theorem box.d₁_scale_le (hx : X.box c) (mc : G.Mod c := by assumption) :
    (X.scale a ma).d₁ (X.scale b mb) ≤
      |G.res a - G.res b| * G.res c * V.dim := by
  obtain ⟨F,x,_⟩ := X.ordered_frame
  rw [(x.scale _ ma).d₁ (x.scale _ mb), ← F.sum_mass]
  rw [← Scale.sum_mul _ F.legal_mass]
  apply Scale.sum_mono (legal_dist_term (x.scale _ ma) (x.scale _ mb)) (legal_bin Scale.legal_mul (legalK _) F.legal_mass)
  intro i
  rcases (F.mass_nonneg i).eq_or_lt with e|e
  · rw [← e]; simp
  apply mul_le_mul_of_nonneg_right _ e.le
  rw [Frame.Code.res_scale,Frame.Code.res_scale, ← sub_mul,abs_mul]
  have z := Piece.resMonoSand (x.mod i).abs mc ((x.box_iff c).mp hx i e)
  rw [Scale.res_abs (x.mod i)] at z
  have k : |max (G.res a) 0 - max (G.res b) 0| ≤ |G.res a - G.res b| := by
    rcases le_total 0 (G.res a) with u|u <;> rcases le_total 0 (G.res b) with v|v
    · rw [max_eq_left u,max_eq_left v]
    · rw [max_eq_left u,max_eq_right v,sub_zero,abs_of_nonneg u]
      exact (show G.res a ≤ G.res a - G.res b by linarith only [v]).trans (le_abs_self _)
    · rw [max_eq_right u,max_eq_left v,zero_sub,abs_neg,abs_of_nonneg v]
      exact (show G.res b ≤ -(G.res a-G.res b) by linarith only [u]).trans (neg_le_abs _)
    · rw [max_eq_right u,max_eq_right v,sub_zero,abs_zero]
      exact abs_nonneg _
  exact mul_le_mul k z
    (abs_nonneg _) (abs_nonneg _)

end OAI.NumberTheory.RankCircuits.HX.Obj.Flag

end
end

-- OAI.NumberTheory.RankCircuits.Flags.Via

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag

open NSA Growth

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

variable {W U : C.Obj}

set_option synthInstance.maxSize 2048 in
def Via (X : V.Flag) (f : (Hom V W)) (Y : W.Flag) : Prop :=
  ∀ t, f.image (X.cut t) ≤ Y.cut t

set_option synthInstance.maxSize 2048 in
def feed (X : V.Flag) (f : (Hom V W)) (Y : W.Flag) :=
  X.zip Y (fun a b => f.image a ⊔ b)
    ⟨fun l r => sup_le_sup (f.image_mono l) r,by simp,by simp⟩
    (legal_fun fun P _ e => (Sub.legal_sup.map (legal_auto W P)).app
      ((((Hom.legal_image.map (legal_auto V P)).app (legal_auto W P)).app (legal_auto f P)).app e))

set_option synthInstance.maxSize 2048 in
theorem legal_feed : Legal (@feed G κ C) := by
  refine legal_fun fun _ _ v => plot_fun fun _ r _ w => plot_fun fun _ q _ p =>
    plot_fun fun _ s _ f => plot_fun fun _ t _ h => ?_
  have a := (((v.reindex r).reindex q).reindex s).reindex t
  have b := ((w.reindex q).reindex s).reindex t
  have m := ((Hom.legal_image.map a).app b).app (f.reindex t)
  unfold feed
  exact (((((((legal_zip.map a).app b).app b).app ((p.reindex s).reindex t)).app h).app
    (plot_fun fun _ z _ e => (Sub.legal_sup.map (b.reindex z)).app
      ((m.reindex z).app e))).app (plot_proof _)).app (plot_proof _)

variable {X Z : V.Flag} {f : (Hom V W)} {Y T : W.Flag}

set_option synthInstance.maxSize 2048 in
@[simp] theorem cut_feed (t) : (X.feed f Y).cut t = f.image (X.cut t) ⊔ Y.cut t := rfl

set_option synthInstance.maxSize 2048 in
theorem feed_le : X.feed f Y ≤ T ↔ X.Via f T ∧ Y ≤ T :=
  ⟨fun h => ⟨fun t => le_sup_left.trans (h t),fun t => le_sup_right.trans (h t)⟩,
    fun h t => sup_le (h.1 t) (h.2 t)⟩

set_option synthInstance.maxSize 2048 in
theorem via_iff : X.Via f Y ↔ ∀ t, X.cut t ≤ f.preimage (Y.cut t) :=
  forall_congr' fun _ => Hom.image_le

set_option synthInstance.maxSize 2048 in
theorem Via.leak (h : X.Via f Y) : X.leak f Y = 0 := leak_eq_zero _ _ _ h

set_option synthInstance.maxSize 2048 in
theorem Via.comp (h : X.Via f Y) {S : U.Flag} {g : (Hom W U)}
    (k : Y.Via g S) : X.Via (g.comp f) S :=
  fun t => by rw [Hom.image_comp]; exact (g.image_mono (h t)).trans (k t)

set_option synthInstance.maxSize 2048 in
theorem Via.combine (h : X.Via f Y) (k : Z.Via f T) (p m) :
    (X.combine Z p m).Via f (Y.combine T p m) := by
  rw [via_iff]; intro t
  rw [cut_combine_le]
  intro a b e
  rw [← Hom.image_le]
  exact (le_inf ((f.image_mono inf_le_left).trans (h a))
    ((f.image_mono inf_le_right).trans (k b))).trans (le_cut_combine e)

set_option synthInstance.maxSize 2048 in
theorem Via.plus (h : X.Via f Y) (k : Z.Via f T) : (X+Z).Via f (Y+T) := h.combine k _ _

variable (X f Y)

set_option synthInstance.maxSize 2048 in
theorem via_feed : X.Via f (X.feed f Y) := (feed_le.mp le_rfl).1

set_option synthInstance.maxSize 2048 in
theorem le_feed : Y ≤ X.feed f Y := (feed_le.mp le_rfl).2

set_option synthInstance.maxSize 2048 in
theorem leak_tr : X.leak f Y = (X.feed f Y).tr - Y.tr := by
  rw [leak_layer,tr_layer,tr_layer,← Piece.integral_sub]
  apply congrArg Piece.integral
  apply Piece.ext
  intro t
  rw [leakDensity_val,Piece.sub_val,density_val,density_val,cut_feed,Sub.leak_eq]
  ring

set_option synthInstance.maxSize 2048 in
theorem leak_d₁ : X.leak f Y = Y.d₁ (X.feed f Y) := by
  rw [leak_tr,d₁_of_le (le_feed _ _ _)]

set_option synthInstance.maxSize 2048 in
theorem leak_add_add (Z T) :
    (X+Z).leak f (Y+T) ≤ X.leak f Y + Z.leak f T := by
  have h := tr_mono (feed_le.mpr
    ⟨(X.via_feed f Y).plus (Z.via_feed f T),add_mono (le_feed _ _ _) (le_feed _ _ _)⟩)
  rw [tr_add] at h; simp only [leak_tr,tr_add]; linarith

set_option synthInstance.maxSize 2048 in
theorem feed_shift (a ma) :
    (X.shift a ma).feed f (Y.shift a ma) = (X.feed f Y).shift a ma := by apply Obj.Flag.ext; intro t; simp

set_option synthInstance.maxSize 2048 in
theorem feed_scale (a ma) :
    (X.scale a ma).feed f (Y.scale a ma) = (X.feed f Y).scale a ma := by
  rcases lt_or_ge 0 a with h|h
  · apply Obj.Flag.ext; intro t; simp [cut_scale h]
  · simp only [scale_of_nonpos h]; apply Obj.Flag.ext; intro t; simp; split <;> simp

set_option synthInstance.maxSize 2048 in
@[simp] theorem leak_shift (a ma) :
    (X.shift a ma).leak f (Y.shift a ma) = X.leak f Y := by simp [leak_tr,feed_shift]

set_option synthInstance.maxSize 2048 in
@[simp] theorem leak_scale (a ma) :
    (X.scale a ma).leak f (Y.scale a ma) = max (G.res a) 0 * X.leak f Y := by
  simp [leak_tr,feed_scale,mul_sub]

set_option synthInstance.maxSize 2048 in
theorem leak_seg (Z T) {a} (l : 0 ≤ a) (r : a ≤ 1) :
    (X.seg Z a).leak f (Y.seg T a) ≤
      (1 - G.res a) * X.leak f Y + G.res a * Z.leak f T := by
  have m : G.Mod a := Scale.Mod.of_between G.mod_one l r
  have u : 0 ≤ G.res a := by
    simpa only [Scale.res_zero] using Piece.resMonoSand G.mod_zero m l
  have v : G.res a ≤ 1 := by
    simpa only [Scale.res_one] using Piece.resMonoSand m G.mod_one r
  unfold seg; refine (leak_add_add ..).trans ?_
  rw [leak_scale,leak_scale,max_eq_left l,min_eq_left r,
    Scale.res_sub G.mod_one m,Scale.res_one,max_eq_left (sub_nonneg.mpr v),max_eq_left u]

set_option synthInstance.maxSize 2048 in
theorem leak_clamp (a b ma mb) :
    (X.clamp a b ma mb).leak f (Y.clamp a b ma mb) ≤ X.leak f Y := by
  rw [leak_layer,leak_layer]
  apply Piece.integral_le
  intro t
  simp only [leakDensity_val,cut_clamp]; split_ifs <;> simp [Sub.leak_nonneg]

set_option synthInstance.maxSize 2048 in
theorem leak_clip (b mb) :
    (X.clip b mb).leak f (Y.clip b mb) ≤ X.leak f Y := leak_clamp ..

end OAI.NumberTheory.RankCircuits.HX.Obj.Flag

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Iso

open NSA

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V W : C.Obj} (u : (Iso V W)) (X Y : V.Flag)

@[simp] theorem moment_move (a : V.Sub) :
    (u.move X).moment (u.image a) = X.moment a := by
  unfold Flag.moment; rw [lift_move _ _ _ (Flag.legal_dim_at _)]; simp only [← image_inf,dim_image]

@[simp] theorem pair_move : (u.move X).pair (u.move Y) = X.pair Y := by
  unfold Flag.pair; rw [lift_move _ _ _ (Flag.legal_moment_at _)]; simp

end OAI.NumberTheory.RankCircuits.HX.Obj.Iso

end
end
-- OAI.NumberTheory.RankCircuits.Flags.Chart

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX

open NSA Growth

variable {G g : Scale} {κ : HX.Sig G} {C : HX G κ}

namespace Obj.Flag

variable {V : C.Obj} {X Y : V.Flag}

set_option synthInstance.maxSize 2048 in
def Fits (X : V.Flag) (g : Scale) := ∃ b, g.Mod b ∧ X.box b

set_option synthInstance.maxSize 2048 in
theorem box.fits {b} (hx : X.box b) (mb : g.Mod b) : X.Fits g := ⟨_,mb,hx⟩

set_option synthInstance.maxSize 2048 in
theorem Within.fits {a b} (hx : X.Within a b) (ma : g.Mod a) (mb : g.Mod b) : X.Fits g :=
  ⟨_,ma.neg.max mb,hx.mono (by simpa using neg_le_neg (le_max_left (-a) b)) (le_max_right ..)⟩

set_option synthInstance.maxSize 2048 in
@[simp] theorem fits_same (X : V.Flag) : X.Fits G :=
  let ⟨_,m,_,h⟩ := X.exists_box; ⟨_,m,h⟩

set_option synthInstance.maxSize 2048 in
theorem Fits.up {g' : Scale} (h : X.Fits g) (l : g ≤ g') : X.Fits g' :=
  let ⟨b,m,k⟩ := h; ⟨b,m.mono l,k⟩

set_option synthInstance.maxSize 2048 in
theorem Fits.bound (h : X.Fits g) : ∃ b, 0 ≤ b ∧ g.Mod b ∧ X.box b :=
  let ⟨_,m,k⟩ := h; ⟨_,le_max_left ..,g.mod_zero.max m,k.mono (le_max_right ..)⟩

variable {κ₁ : HX.Sig G} {D : HX G κ₁} {W : D.Obj}

set_option synthInstance.maxSize 2048 in
theorem Fits.both {Z : W.Flag} (h : X.Fits g) (k : Z.Fits g) :
    ∃ b, 0 ≤ b ∧ g.Mod b ∧ X.box b ∧ Z.box b :=
  let ⟨_,n,m,x⟩ := h.bound
  let ⟨_,r,z⟩ := k
  ⟨_,n.trans (le_max_left ..),m.max r,x.mono (le_max_left ..),z.mono (le_max_right ..)⟩

set_option synthInstance.maxSize 2048 in
theorem Fits.map (f : CutMap V W) (h : X.Fits g) : (f.map X).Fits g :=
  let ⟨_,m,x⟩ := h; ⟨_,m,x.map f⟩

set_option synthInstance.maxSize 2048 in
theorem Fits.inf (h : X.Fits g) (k : Y.Fits g) : (X ⊓ Y).Fits g :=
  let ⟨_,_,m,x,y⟩ := h.both k; ⟨_,m,x.inf y⟩

set_option synthInstance.maxSize 2048 in
theorem Fits.sup (h : X.Fits g) (k : Y.Fits g) : (X ⊔ Y).Fits g :=
  let ⟨_,_,m,x,y⟩ := h.both k; ⟨_,m,x.sup y⟩

set_option synthInstance.maxSize 2048 in
theorem Fits.add (h : X.Fits g) (k : Y.Fits g) : (X + Y).Fits g :=
  let ⟨_,m,x⟩ := h; let ⟨_,r,y⟩ := k; ⟨_,m.add r,x.add y⟩

set_option synthInstance.maxSize 2048 in
theorem Fits.seg (h : X.Fits g) (k : Y.Fits g) (t) : (X.seg Y t).Fits g :=
  let ⟨_,_,m,x,y⟩ := h.both k; ⟨_,m,x.seg y t⟩

variable {a : (fixed Real)} {ma : G.Mod a}

set_option synthInstance.maxSize 2048 in
theorem fits_const (m : g.Mod a) : (V.const a ma).Fits g :=
  Within.fits ((within_iff _ _ _ ma ma).mpr ⟨le_rfl,le_rfl⟩) m m

set_option synthInstance.maxSize 2048 in
@[simp] theorem fits_zero : (0 : V.Flag).Fits g := fits_const g.mod_zero

set_option synthInstance.maxSize 2048 in
theorem Fits.shift (h : X.Fits g) (m : g.Mod a) : (X.shift a ma).Fits g :=
  plus_const X ▸ h.add (fits_const m)

set_option synthInstance.maxSize 2048 in
theorem Fits.scale (h : X.Fits g) (m : g.Mod a) : (X.scale a ma).Fits g :=
  let ⟨_,r,x⟩ := h; ⟨_,(m.max g.mod_zero).mul r,x.scale a ma⟩

set_option synthInstance.maxSize 2048 in
theorem fits_clip (m : g.Mod a) (p : 0 ≤ a) : (X.clip a ma).Fits g :=
  (clip_box p).fits m

set_option synthInstance.maxSize 2048 in
theorem Fits.feed (h : X.Fits g) {W : C.Obj} {Z : W.Flag} (k : Z.Fits g) (f) :
    (X.feed f Z).Fits g :=
  let ⟨_,_,m,x,z⟩ := h.both k; ⟨_,m,x.zip z⟩

end Obj.Flag

set_option synthInstance.maxSize 2048 in
structure Chart (C : HX G κ) (g : Scale) where
  carrier : C.Obj
  unit : G.R
  pos : 0 < unit
  bounded : g.Mod (carrier.dim / unit).val
  le : g ≤ G

theorem Chart.ext {x y : Chart C g} (hc : x.carrier = y.carrier) (hu : x.unit = y.unit) : x = y := by
  cases x
  cases y
  cases hc
  cases hu
  rfl

namespace Chart

set_option synthInstance.maxSize 2048 in
abbrev space (C : HX G κ) : Space.{2} :=
  ((internalSpace Dyn.{1}).prod (C.zoneSpace.prod C.zoneSpace)).prod
    (internalSpace Dyn.{0}).witness

set_option synthInstance.maxSize 2048 in
instance : Law (C.Chart g) (space C) := Law.pull fun v => (v.carrier,v.unit)

set_option synthInstance.maxSize 2048 in
instance : AllLegal (C.Chart g) := ⟨fun v => legal_all (v.carrier,v.unit)⟩

set_option synthInstance.maxSize 2048 in
theorem legal_carrier : Legal (@carrier G κ C g) := by
  exact legal_fun fun _ _ hv => hv.1

set_option synthInstance.maxSize 2048 in
theorem legal_unit : Legal (@unit G κ C g) := by
  exact legal_fun fun _ _ hv => hv.2

set_option synthInstance.maxSize 2048 in
theorem legal_mk : Legal (@Chart.mk G κ C g) := by
  exact legal_fun fun _ _ hx => plot_fun fun _ r _ hd => plot_fun fun _ s _ _ =>
    plot_fun fun _ q _ _ => plot_fun fun _ t _ _ =>
      ⟨(((hx.reindex r).reindex s).reindex q).reindex t,((hd.reindex s).reindex q).reindex t⟩

variable (V : C.Chart g)

set_option synthInstance.maxSize 2048 in
def obs : Obs G := ⟨g,V.le,V.unit,V.pos⟩

set_option synthInstance.maxSize 2048 in
@[simp] theorem obs_q : V.obs.q = g := rfl

set_option synthInstance.maxSize 2048 in
@[simp] theorem obs_unit : V.obs.unit = V.unit := rfl

set_option synthInstance.maxSize 2048 in
def rel (x : G.R) := x / V.unit

set_option synthInstance.maxSize 2048 in
theorem legal_rel : Legal (@rel G g κ C) := by
  unfold rel; simp only [div_eq_mul_inv]
  change Legal (fun (v : C.Chart g) x => x * Scale.invNZ v.unit v.pos.ne')
  exact legal_fun fun _ _ h => plot_fun fun _ r _ p =>
    (Scale.legal_mul.map p).app ((Scale.legal_invNZ.map
      (legal_unit.map (h.reindex r))).app (plot_proof _))

set_option synthInstance.maxSize 2048 in
abbrev Small (x : G.R) := g.Mod (V.rel x).val

set_option synthInstance.maxSize 2048 in
abbrev Tiny (x : G.R) := g.Tiny (V.rel x).val

set_option synthInstance.maxSize 2048 in
def read (x : G.R) := g.res (V.rel x).val

set_option synthInstance.maxSize 2048 in
def read' (x) (_ : V.Small x) := V.read x

set_option synthInstance.maxSize 2048 in
theorem legal_read' : Legal (@read' G g κ C) := by
  refine legal_fun fun _ v hv => plot_fun fun _ r x hx => plot_fun fun I s m _ => ?_
  have z := (legal_rel.map ((hv.reindex r).reindex s)).app (hx.reindex s)
  obtain ⟨f,e⟩ := z.asLegal.approxRes
  refine plot_iff_legal.mpr (legal_of_approx (fun i => f i) (legal_ieval_const f) ?_)
  intro i
  exact AlmostEq.trans (Scale.Tiny.mono (G:=G) (H:=g) (e i) (v (r (s i))).le)
    (Scale.res_approx (m i))

set_option synthInstance.maxSize 2048 in
theorem small_dim : V.Small V.carrier.dim := V.bounded

set_option synthInstance.maxSize 2048 in
theorem read_add {x y} (m : V.Small x) (n : V.Small y) :
    V.read (x+y) = V.read x + V.read y := by
  unfold read rel; rw [add_div,Scale.R.val_add]; exact Scale.res_add m n

set_option synthInstance.maxSize 2048 in
theorem read_sub {x y} (m : V.Small x) (n : V.Small y) :
    V.read (x-y) = V.read x - V.read y := by
  unfold read rel; rw [sub_div,Scale.R.val_sub]; exact Scale.res_sub m n

set_option synthInstance.maxSize 2048 in
theorem read_mono {x y} (m : V.Small x) (n : V.Small y) (h : x ≤ y) :
    V.read x ≤ V.read y := by
  have : V.rel x ≤ V.rel y := div_le_div_of_nonneg_right h V.pos.le
  exact Piece.resMonoSand m n (Scale.R.val_le.mpr this)

set_option synthInstance.maxSize 2048 in
@[simp] theorem read_zero : V.read 0 = 0 := by simp [read,rel]

set_option synthInstance.maxSize 2048 in
theorem read_eq_zero {x} (m : V.Small x) : V.read x = 0 ↔ V.Tiny x := by
  unfold read Tiny
  rw [← g.res_zero, Scale.res_eq_iff m g.mod_zero]
  simp only [AlmostEq,sub_zero,Scale.Tiny]

set_option synthInstance.maxSize 2048 in
theorem read_eq {x y} (m : V.Small x) (n : V.Small y) :
    V.read x = V.read y ↔ V.Tiny (x-y) := by
  rw [← sub_eq_zero,← V.read_sub m n,V.read_eq_zero (by unfold Small rel; rw [sub_div,Scale.R.val_sub]; exact m.sub n)]

set_option synthInstance.maxSize 2048 in
include V in
theorem up {a : (fixed Real)} (m : g.Mod a) : G.Mod a := m.mono V.le

variable {X Y : V.carrier.Flag}

set_option synthInstance.maxSize 2048 in
theorem res_small {a : Hy ℝ} (h : g.Mod a) (w : g ≤ G) : g.Mod (G.res a).val := by
  have e : AlmostEq g.v a (G.res a).val :=
    Scale.Tiny.mono (G:=G) (H:=g) (Scale.res_approx (h.mono w)) w
  exact e.symm.bounded h

set_option maxHeartbeats 800000 in
theorem small_between {x y : G.R} (m : V.Small y) (p : 0 ≤ x) (q : x ≤ y) : V.Small x :=
  Scale.Mod.of_between (G:=g) (x:=(V.rel x).val) (y:=(V.rel y).val) m ((Scale.R.val_le (x:=(0:G.R)) (y:=V.rel x)).mpr (div_nonneg p V.pos.le))
    (Scale.R.val_le.mpr (div_le_div_of_nonneg_right q V.pos.le))

theorem small_bound {x k : G.R} (m : g.Mod k.val) (h : |x| ≤ k*V.carrier.dim) : V.Small x := by
  have r : |V.rel x| ≤ k * V.rel V.carrier.dim := by
    unfold rel
    rw [abs_div,abs_of_pos V.pos,← mul_div_assoc]
    exact div_le_div_of_nonneg_right h V.pos.le
  exact Grow.trans (Grow.of_abs_le ((Scale.R.val_le.mpr r).trans (le_abs_self _)))
    (m.mul V.small_dim)

set_option maxHeartbeats 800000 in
theorem small_pair (hx : X.Fits g) (hy : Y.Fits g) : V.Small (X.pair Y) := by
  obtain ⟨b,n,m,x,y⟩ := hx.both hy
  refine V.small_bound (k:=G.res b ^ (2:ℕ)) ?_ (x.pair_bound y n (V.up m))
  rw [Scale.R.val_pow]
  exact (res_small m V.le).pow 2

set_option synthInstance.maxSize 2048 in
theorem small_d₁ (hx : X.Fits g) (hy : Y.Fits g) : V.Small (X.d₁ Y) := by
  obtain ⟨b,n,m,x,y⟩ := hx.both hy
  have t : 0 ≤ G.res b := by
    simpa only [Scale.res_zero] using Piece.resMonoSand G.mod_zero (V.up m) n
  apply V.small_bound (k := G.res b + G.res b) ((res_small m V.le).add (res_small m V.le))
  rw [abs_of_nonneg (X.d₁_nonneg Y),add_mul]
  have p := x.d₁_zero (V.up m)
  have q := y.d₁_zero (V.up m)
  rw [max_eq_left t] at p q
  rw [Y.d₁_comm] at q
  exact (X.d₁_triangle 0 Y).trans (add_le_add p q)

set_option synthInstance.maxSize 2048 in
theorem small_over (hx : X.Fits g) (hy : Y.Fits g) : V.Small (X.over Y) := by
  exact V.small_between (V.small_d₁ hx hy) (X.over_nonneg Y) (X.over_le_d₁ Y)

set_option synthInstance.maxSize 2048 in
theorem small_tr (hx : X.Fits g) : V.Small X.tr := by
  have k := V.small_pair hx (Obj.Flag.fits_const (ma := G.mod_one) g.mod_one)
  simpa using k

end Chart

end OAI.NumberTheory.RankCircuits.HX

end
end

-- OAI.NumberTheory.RankCircuits.Flags.Show
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Chart
open NSA Growth
variable {G g: Scale} {κ: HX.Sig G} {C: HX G κ}
open Obj
variable (V: C.Chart g) {X Y: V.carrier.Flag}
private theorem tinyBound {x y z: G.R} (hx: V.Tiny x) (hy: V.Tiny y)
    (a: 0 ≤ z) (b: z ≤ x+y): V.Tiny z := by
  have l := div_nonneg a V.pos.le
  have u := div_le_div_of_nonneg_right b V.pos.le
  rw [add_div] at u
  rw [Tiny,rel,Scale.tiny_iff]
  intro n
  have e := Scale.tiny_iff.mp (Scale.Tiny.add hx hy) n
  exact lt_of_le_of_lt (by rw [abs_of_nonneg (Scale.R.val_le.mpr l)]; exact (Scale.R.val_le.mpr u).trans (le_abs_self _)) e
private theorem smallSum {x y: G.R} (a: V.Small x) (b: V.Small y): V.Small (x+y) := by
  unfold Small rel; rw [add_div,Scale.R.val_add]; exact Scale.Mod.add a b
include V in
private theorem smallRes {a : Hy ℝ} (m : g.Mod a) : g.Mod (G.res a).val := res_small m V.le

private def lower (X: V.carrier.Flag): Set V.carrier.Flag := {Z | V.Tiny (Z.over X)}
def Point :=
  {s: Set V.carrier.Flag // ∃ X,X.Fits g ∧ lower V X = s}
set_option synthInstance.maxSize 2048 in
instance : PartialOrder V.Point:= by unfold Point; infer_instance
def showFlag (X: V.carrier.Flag) (hx: X.Fits g): V.Point :=
  ⟨_,X,hx,rfl⟩
theorem show_surj (p: V.Point): ∃ X hx,V.showFlag X hx = p :=
  let ⟨X,hx,e⟩ := p.2
  ⟨X,hx,Subtype.ext e⟩
variable {hx: X.Fits g} {hy: Y.Fits g}
theorem show_le: V.showFlag X hx ≤ V.showFlag Y hy ↔ V.Tiny (X.over Y) := by
  change lower V X ⊆ lower V Y ↔ _
  constructor
  · exact fun h => h (show X ∈ lower V X from show V.Tiny _ by simpa [Tiny,rel] using g.tiny_zero)
  · intro h Z e; change V.Tiny (Z.over X) at e
    change V.Tiny (Z.over Y)
    exact V.tinyBound e h (Z.over_nonneg Y) (Z.over_triangle X Y)
theorem show_eq: V.showFlag X hx = V.showFlag Y hy ↔ V.Tiny (X.d₁ Y) := by
  rw [le_antisymm_iff,V.show_le,V.show_le,Flag.d₁]
  have z: V.Tiny 0:= by simpa [Tiny,rel] using g.tiny_zero
  constructor
  · rintro ⟨a,b⟩; exact V.tinyBound a b (add_nonneg (X.over_nonneg Y) (Y.over_nonneg X)) le_rfl
  · intro h
    exact ⟨V.tinyBound h z (X.over_nonneg Y) (by linarith [Y.over_nonneg X]),
      V.tinyBound h z (Y.over_nonneg X) (by linarith [X.over_nonneg Y])⟩
theorem show_mono (h: X ≤ Y): V.showFlag X hx ≤ V.showFlag Y hy := by
  rw [V.show_le,Flag.over_of_le h]; simpa [Tiny,rel] using g.tiny_zero
set_option synthInstance.maxSize 2048 in
instance : Law V.Point (Flag.space C).witness :=
  Law.present (fun X p => ∃ hx,V.showFlag X hx = p)
set_option synthInstance.maxSize 2048 in
instance : AllLegal V.Point :=
  ⟨fun p => let ⟨X,hx,e⟩ := V.show_surj p; legal_present (legal_all X) ⟨hx,e⟩⟩
theorem legal_showFlag: Legal (@showFlag G g κ C) := by
  refine legal_fun fun I v hv => plot_fun fun I r0 x hx => plot_fun fun I r1 f hf => ?_
  have hx := hx |>.reindex r1
  exact (plot_present _ _).mpr ⟨_,hx,fun i => ⟨f i,rfl⟩⟩
theorem exists_showFlag {I: NSA.Obj} [Testable I] {v: I → C.Chart g}
    {p: ∀ i,(v i).Point} (h: Legal p) :
    ∃ x: ∀ i,(v i).carrier.Flag,Legal x ∧ ∃ hx: ∀ i,(x i).Fits g,
      p = fun i => (v i).showFlag (x i) (hx i) := by
  obtain ⟨x,l,e⟩ := (legal_family_present_iff _ p).mp h
  choose hx k using e
  exact ⟨x,l,hx,(funext k).symm⟩
end OAI.NumberTheory.RankCircuits.HX.Chart
end
end

-- OAI.NumberTheory.RankCircuits.Flags.ShowOps
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Chart
open NSA Growth
variable {G g: Scale} {κ: HX.Sig G} {C: HX G κ}
open Obj
variable (V: C.Chart g)
variable {X Y Z T: V.carrier.Flag} {hx: X.Fits g} {hy: Y.Fits g}
  {hz: Z.Fits g} {ht: T.Fits g}
def rep (p: V.Point) := (V.show_surj p).choose
theorem repFits (p): (V.rep p).Fits g := (V.show_surj p).choose_spec.choose
theorem show_rep (p): V.showFlag (V.rep p) (V.repFits p) = p :=
  (V.show_surj p).choose_spec.choose_spec
private theorem tiny_rep (X: V.carrier.Flag) (hx: X.Fits g) :
    V.Tiny (X.d₁ (V.rep (V.showFlag X hx))) :=
  V.show_eq.mp (V.show_rep _).symm
set_option synthInstance.maxSize 2048 in
instance : Min V.Point :=
  ⟨fun p q => V.showFlag _ ((V.repFits p).inf (V.repFits q))⟩
set_option synthInstance.maxSize 2048 in
private theorem show_inf_mono
    (h: V.showFlag X hx ≤ V.showFlag Y hy)
    (k: V.showFlag Z hz ≤ V.showFlag T ht) :
    V.showFlag _ (hx.inf hz) ≤ V.showFlag _ (hy.inf ht) := by
  rw [V.show_le] at h k ⊢
  exact V.tinyBound h k ((X ⊓ Z).over_nonneg (Y ⊓ T)) (X.over_inf_inf Y Z T)
theorem show_inf (hx: X.Fits g) (hy: Y.Fits g) :
    V.showFlag (X ⊓ Y) (hx.inf hy) = V.showFlag X hx ⊓ V.showFlag Y hy :=
  le_antisymm
    (V.show_inf_mono (V.show_rep _).ge (V.show_rep _).ge)
    (V.show_inf_mono (V.show_rep _).le (V.show_rep _).le)
theorem legalPoint_inf: Legal (fun (v: C.Chart g) (p q: v.Point) => p ⊓ q) := by
  refine legal_fun fun I v hv => plot_fun fun I r0 p hp => plot_fun fun I r1 q hq => ?_
  have hv := hv |>.reindex r0 |>.reindex r1
  have hp := hp |>.reindex r1
  obtain ⟨x,l,m,ex⟩ := exists_showFlag hp.asLegal
  have eqp := fun i => congrFun ex i
  simp only [eqp]
  obtain ⟨y,l',m',rfl⟩ := exists_showFlag hq.asLegal
  simp only [← show_inf]; exact (Plot.app (Plot.app (Plot.app (legal_showFlag I) hv) (Plot.app (Plot.app (Plot.app (Flag.legal_inf I) (Plot.app (legal_carrier I) hv)) (Plot.app (l I) (plot_id I))) (Plot.app (l' I) (plot_id I)))) (plot_proof fun i => Flag.Fits.inf (m i) (m' i)))
set_option synthInstance.maxSize 2048 in
instance : Max V.Point :=
  ⟨fun p q => V.showFlag _ ((V.repFits p).sup (V.repFits q))⟩
set_option synthInstance.maxSize 2048 in
private theorem show_sup_mono
    (h: V.showFlag X hx ≤ V.showFlag Y hy)
    (k: V.showFlag Z hz ≤ V.showFlag T ht) :
    V.showFlag _ (hx.sup hz) ≤ V.showFlag _ (hy.sup ht) := by
  rw [V.show_le] at h k ⊢
  exact V.tinyBound h k ((X ⊔ Z).over_nonneg (Y ⊔ T)) (X.over_sup_sup Y Z T)
theorem show_sup (hx: X.Fits g) (hy: Y.Fits g) :
    V.showFlag (X ⊔ Y) (hx.sup hy) = V.showFlag X hx ⊔ V.showFlag Y hy :=
  le_antisymm
    (V.show_sup_mono (V.show_rep _).ge (V.show_rep _).ge)
    (V.show_sup_mono (V.show_rep _).le (V.show_rep _).le)
theorem legalPoint_sup: Legal (fun (v: C.Chart g) (p q: v.Point) => p ⊔ q) := by
  refine legal_fun fun I v hv => plot_fun fun I r0 p hp => plot_fun fun I r1 q hq => ?_
  have hv := hv |>.reindex r0 |>.reindex r1
  have hp := hp |>.reindex r1
  obtain ⟨x,l,m,ex⟩ := exists_showFlag hp.asLegal
  have eqp := fun i => congrFun ex i
  simp only [eqp]
  obtain ⟨y,l',m',rfl⟩ := exists_showFlag hq.asLegal
  simp only [← show_sup]; exact (Plot.app (Plot.app (Plot.app (legal_showFlag I) hv) (Plot.app (Plot.app (Plot.app (Flag.legal_sup I) (Plot.app (legal_carrier I) hv)) (Plot.app (l I) (plot_id I))) (Plot.app (l' I) (plot_id I)))) (plot_proof fun i => Flag.Fits.sup (m i) (m' i)))
set_option synthInstance.maxSize 2048 in
instance : Add V.Point :=
  ⟨fun p q => V.showFlag _ ((V.repFits p).add (V.repFits q))⟩
set_option synthInstance.maxSize 2048 in
private theorem show_add_mono
    (h: V.showFlag X hx ≤ V.showFlag Y hy)
    (k: V.showFlag Z hz ≤ V.showFlag T ht) :
    V.showFlag _ (hx.add hz) ≤ V.showFlag _ (hy.add ht) := by
  rw [V.show_le] at h k ⊢
  exact V.tinyBound h k ((X + Z).over_nonneg (Y + T)) (X.over_add_add Y Z T)
theorem show_add (hx: X.Fits g) (hy: Y.Fits g) :
    V.showFlag (X + Y) (hx.add hy) = V.showFlag X hx + V.showFlag Y hy :=
  le_antisymm
    (V.show_add_mono (V.show_rep _).ge (V.show_rep _).ge)
    (V.show_add_mono (V.show_rep _).le (V.show_rep _).le)
theorem legalPoint_add: Legal (fun (v: C.Chart g) (p q: v.Point) => p + q) := by
  refine legal_fun fun I v hv => plot_fun fun I r0 p hp => plot_fun fun I r1 q hq => ?_
  have hv := hv |>.reindex r0 |>.reindex r1
  have hp := hp |>.reindex r1
  obtain ⟨x,l,m,ex⟩ := exists_showFlag hp.asLegal
  have eqp := fun i => congrFun ex i
  simp only [eqp]
  obtain ⟨y,l',m',rfl⟩ := exists_showFlag hq.asLegal
  simp only [← show_add]; exact (Plot.app (Plot.app (Plot.app (legal_showFlag I) hv) (Plot.app (Plot.app (Plot.app (Flag.legal_add I) (Plot.app (legal_carrier I) hv)) (Plot.app (l I) (plot_id I))) (Plot.app (l' I) (plot_id I)))) (plot_proof fun i => Flag.Fits.add (m i) (m' i)))
set_option synthInstance.maxSize 2048 in
instance : Lattice V.Point where
  sup := (· ⊔ ·)
  inf := (· ⊓ ·)
  le_sup_left p q := by
    rw [← V.show_rep p,← V.show_rep q,← show_sup]
    exact V.show_mono le_sup_left
  le_sup_right p q := by
    rw [← V.show_rep p,← V.show_rep q,← show_sup]
    exact V.show_mono le_sup_right
  inf_le_left p q := by
    rw [← V.show_rep p,← V.show_rep q,← show_inf]
    exact V.show_mono inf_le_left
  inf_le_right p q := by
    rw [← V.show_rep p,← V.show_rep q,← show_inf]
    exact V.show_mono inf_le_right
  sup_le := by
    intro p q r
    rw [← V.show_rep p,← V.show_rep q,← V.show_rep r,← show_sup]
    exact fun h k => (V.show_sup_mono h k).trans (V.show_mono (le_of_eq (sup_idem _)))
  le_inf := by
    intro p q r
    rw [← V.show_rep p,← V.show_rep q,← V.show_rep r,← show_inf]
    exact fun h k => le_trans (V.show_mono (inf_idem _).ge) (V.show_inf_mono h k)
theorem addPoint_mono {p q z t: V.Point}: p ≤ q → z ≤ t → p + z ≤ q + t := by
  rw [← V.show_rep p,← V.show_rep q,← V.show_rep z,← V.show_rep t,
      ← show_add,← show_add]
  exact V.show_add_mono
def constant (a: g.R) :=
  V.showFlag (V.carrier.const a.val (V.up a.mod)) (Flag.fits_const a.mod)
theorem show_const {a: (fixed ℝ)} (m: g.Mod a) {ma: G.Mod a} :
    V.showFlag (V.carrier.const a ma) (Flag.fits_const m) = V.constant (g.res a) := by
  rw [constant,V.show_eq,Flag.d₁_const]
  have t: g.Tiny (a - (g.res a).val) := Scale.res_approx m
  have u: G.Tiny (a - (G.res a).val) := Scale.res_approx ma
  have v: G.Tiny ((g.res a).val - (G.res (g.res a).val).val) := Scale.res_approx (V.up (g.res a).mod)
  have w := ((u.mono V.le).neg.add t).add (v.mono V.le)
  have z: g.Tiny ((G.res a).val - (G.res (g.res a).val).val):= by convert w using 1; ring
  unfold Tiny rel; rw [mul_div_assoc,Scale.R.val_mul,Scale.R.val_abs,Scale.R.val_sub]
  exact z.abs.mul_mod V.small_dim
theorem legalPoint_const: Legal (@constant G g κ C) := by
  refine legal_fun fun I v hv => plot_fun fun I r0 a ha => ?_
  have hv := hv |>.reindex r0
  let v := fun j => v (r0 (j))
  obtain ⟨x,m,rfl⟩ := ha.asLegal.liftRes
  rw [funext fun i => ((v i).show_const (m i) (ma := (v i).up (m i))).symm]
  exact (Plot.app (Plot.app (Plot.app (legal_showFlag I) hv) (Plot.app (Plot.app (Plot.app (Obj.legal_const I) (Plot.app (legal_carrier I) hv)) (Plot.app (legal_ieval_const x I) (plot_id I))) (plot_proof fun i => up (v i) (m i)))) (plot_proof fun i => Flag.fits_const (m i)))
set_option synthInstance.maxSize 2048 in
instance : SMul g.R V.Point := ⟨fun a p =>
  V.showFlag ((V.rep p).scale a.val (V.up a.mod)) ((V.repFits p).scale a.mod)⟩
private theorem tiny_scale_scale {a: (fixed ℝ)} (m: g.Mod a) {ma: G.Mod a}
    (hx: X.Fits g) (e: V.Tiny (X.d₁ Y)) :
    V.Tiny ((X.scale a ma).d₁ (Y.scale (g.res a).val (V.up (g.res a).mod))) := by
  let b := g.res a
  have mb := V.up b.mod
  obtain ⟨_,_,n,x⟩ := hx.bound
  have k := (X.scale a ma).d₁_triangle (X.scale b.val mb) (Y.scale b.val mb)
  rw [Flag.d₁_scale] at k
  have l := x.d₁_scale_le (ma := ma) (mb := mb) (V.up n)
  unfold b at k l
  refine V.tinyBound ?_ ?_ ((X.scale a ma).d₁_nonneg (Y.scale (g.res a).val mb)) k
  · have h: g.Tiny (a - (g.res a).val) := Scale.res_approx m
    unfold Tiny rel
    simp only [Scale.R.val_div,Scale.R.val_mul,Scale.R.val_abs,Scale.R.val_sub] at *
    apply Scale.tiny_iff.mpr
    intro j
    have u := div_le_div_of_nonneg_right l V.pos.le
    rw [mul_div_assoc] at u
    have w := Scale.R.val_le.mpr u
    have l₁ : AlmostEq g.v a (G.res a).val :=
      Scale.Tiny.mono (G:=G) (H:=g) (Scale.res_approx ma) V.le
    have l₂ : AlmostEq g.v (g.res a).val (G.res (g.res a).val).val :=
      Scale.Tiny.mono (G:=G) (H:=g) (Scale.res_approx (V.up (g.res a).mod)) V.le
    have h₀ : AlmostEq g.v a (g.res a).val := h
    have h₁ : g.Tiny ((G.res a).val - (G.res (g.res a).val).val) :=
      l₁.symm.trans (h₀.trans l₂)
    have q := Scale.tiny_iff.mp ((Scale.Tiny.mul_mod (Scale.Tiny.abs h₁) (V.smallRes n)).mul_mod V.small_dim) j
    have pos : 0 ≤ ((X.scale a ma).d₁ (X.scale (g.res a).val mb)).val := Flag.d₁_nonneg _ _
    rw [abs_of_nonneg (div_nonneg pos (show 0 ≤ V.unit.val from V.pos.le))]
    exact lt_of_le_of_lt (w.trans (le_abs_self _)) q
  · unfold Tiny rel; rw [mul_div_assoc,Scale.R.val_mul]
    rw [mul_comm]; exact Scale.Tiny.mul_mod e ((V.smallRes b.mod).max g.mod_zero)
theorem show_scale (hx: X.Fits g) {a: (fixed ℝ)} (m: g.Mod a) {ma: G.Mod a} :
    V.showFlag (X.scale a ma) (hx.scale m) = g.res a • V.showFlag X hx :=
  V.show_eq.mpr (V.tiny_scale_scale m hx (V.tiny_rep X hx))
theorem legalPoint_smul: Legal (fun (v: C.Chart g) (a: g.R) (p: v.Point) => a • p) := by
  refine legal_fun fun I v hv => plot_fun fun I r0 a ha => plot_fun fun I r1 p hp => ?_
  have hv := hv |>.reindex r0 |>.reindex r1
  let v := fun j => v (r0 (r1 (j)))
  have ha := ha |>.reindex r1
  obtain ⟨f,m,ef⟩ := ha.asLegal.liftRes
  have eqa := fun i => congrFun ef i
  simp only [eqa]
  obtain ⟨x,l,n,rfl⟩ := exists_showFlag hp.asLegal
  rw [funext fun i => ((v i).show_scale (n i) (m i) (ma := (v i).up (m i))).symm]
  exact (Plot.app (Plot.app (Plot.app (legal_showFlag I) hv) (Plot.app (Plot.app (Plot.app (Plot.app (Flag.legal_scale I) (Plot.app (legal_carrier I) hv)) (Plot.app (l I) (plot_id I))) (Plot.app (legal_ieval_const f I) (plot_id I))) (plot_proof fun i => up (v i) (m i)))) (plot_proof fun i => Flag.Fits.scale (n i) (m i)))
end OAI.NumberTheory.RankCircuits.HX.Chart
end
end

-- OAI.NumberTheory.RankCircuits.Flags.ShowPair
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Chart
open NSA Growth
variable {G g: Scale} {κ: HX.Sig G} {C: HX G κ}
open Obj
variable (V: C.Chart g)
variable {X Y Z T: V.carrier.Flag} {hx: X.Fits g} {hy: Y.Fits g}
  {hz: Z.Fits g} {ht: T.Fits g}
def weight := V.read V.carrier.dim
theorem weight_eq: V.weight = V.read V.carrier.dim := Eq.refl _
theorem legalPoint_weight: Legal (@weight G g κ C) := by
  change Legal (fun v: C.Chart g => v.read' _ v.small_dim)
  exact legal_fun fun I v hv => ((legal_read'.map hv).app (Obj.legal_dim.map (legal_carrier.map hv))).app (plot_proof _)
def pairing (p q: V.Point) := V.read ((V.rep p).pair (V.rep q))
private theorem pairing_left (hz: Z.Fits g) (e: V.showFlag X hx = V.showFlag Y hy) :
    V.read (X.pair Z) = V.read (Y.pair Z) := by
  rw [V.read_eq (V.small_pair hx hz) (V.small_pair hy hz)]
  obtain ⟨_,_,m,h⟩ := hz.bound
  have q := h.pair_lip X Y (V.up m)
  have t := V.show_eq.mp e
  rw [Tiny,Scale.tiny_iff]
  intro j
  have a := Scale.tiny_iff.mp (Scale.Tiny.mul_mod t (V.smallRes m)) j
  have u := div_le_div_of_nonneg_right q V.pos.le
  rw [mul_div_assoc,mul_comm] at u
  unfold rel
  rw [← Scale.R.val_abs,abs_div,abs_of_pos V.pos]
  exact lt_of_le_of_lt ((Scale.R.val_le.mpr u).trans (le_abs_self _)) a
theorem pairing_show: V.pairing (V.showFlag X hx) (V.showFlag Y hy) = V.read (X.pair Y) := by
  rw [pairing,V.pairing_left (V.repFits _) (V.show_rep _),
    Flag.pair_comm,V.pairing_left hx (V.show_rep _),Flag.pair_comm]
theorem legalPoint_pairing: Legal (@pairing G g κ C) := by
  refine legal_fun fun I v hv => plot_fun fun I r0 p hp => plot_fun fun I r1 q hq => ?_
  have hv := hv |>.reindex r0 |>.reindex r1
  let v := fun j => v (r0 (r1 (j)))
  have hp := hp |>.reindex r1
  let p := fun j => p (r1 (j))
  obtain ⟨x,l,m,ex⟩ := exists_showFlag hp.asLegal
  have eqp := fun i => congrFun ex i
  simp only [eqp]
  obtain ⟨y,l',m',rfl⟩ := exists_showFlag hq.asLegal
  simp only [pairing_show]
  change Plot (fun i => (v i).read' _ ((v i).small_pair (m i) (m' i)))
  exact ((legal_read'.map hv).app (((Flag.legal_pair.map (legal_carrier.map hv)).app (l.map (plot_id I))).app (l'.map (plot_id I)))).app (plot_proof _)
variable (p q r s: V.Point)
theorem pairing_superadd: V.pairing p r + V.pairing q r ≤ V.pairing (p+q) r := by
  obtain ⟨x,m,rfl⟩ := V.show_surj p
  obtain ⟨y,n,rfl⟩ := V.show_surj q
  obtain ⟨z,k,rfl⟩ := V.show_surj r
  simp only [← show_add,pairing_show]
  have a := V.small_pair m k
  have b := V.small_pair n k
  rw [← V.read_add a b]
  exact V.read_mono (V.smallSum a b) (V.small_pair (m.add n) k) (Flag.pair_superadd ..)
set_option synthInstance.maxSize 2048 in
theorem pairing_sort :
    V.pairing p q + V.pairing r s ≤
      V.pairing (p ⊓ r) (q ⊓ s) + V.pairing (p ⊔ r) (q ⊔ s) := by
  obtain ⟨x,m,rfl⟩ := V.show_surj p
  obtain ⟨y,n,rfl⟩ := V.show_surj q
  obtain ⟨z,k,rfl⟩ := V.show_surj r
  obtain ⟨t,f,rfl⟩ := V.show_surj s
  simp only [← show_inf,← show_sup,pairing_show]
  have a := V.small_pair m n
  have b := V.small_pair k f
  have c := V.small_pair (m.inf k) (n.inf f)
  have d := V.small_pair (m.sup k) (n.sup f)
  rw [← V.read_add a b,← V.read_add c d]
  exact V.read_mono (V.smallSum a b) (V.smallSum c d) (Flag.pair_sort ..)
theorem show_box {a} (x: X.box a) (m: g.Mod a) :
    V.constant (-g.res a) ≤ V.showFlag X hx ∧ V.showFlag X hx ≤ V.constant (g.res a) := by
  rw [← Scale.res_neg,← V.show_const m.neg (ma := V.up m.neg),
    ← V.show_const m (ma := V.up m)]
  obtain ⟨h,k⟩ := (Flag.within_iff _ _ _ (V.up m.neg) (V.up m)).mp x
  exact ⟨V.show_mono h,V.show_mono k⟩
private def price (X: V.carrier.Flag) (t: MeshIndex): G.R :=
  G.res' _ (G.capMesh_mod t) + G.res G.v * V.rel (X.d₁ (X.clip _ (G.capMesh_mod t)))
set_option maxHeartbeats 800000 in
private theorem cheap_cap {t} (e: g < G) (h: ∀ s,V.price X t ≤ V.price X s)
    (hx: X.Fits g) :
    g.Mod (G.capMesh t) ∧ V.Tiny (X.d₁ (X.clip _ (G.capMesh_mod t))) := by
  obtain ⟨b,n,m,w⟩ := hx.bound
  have mb := (V.up m).add G.mod_one
  have lt: b+1 ≤ G.v := by
    by_contra! l
    have ub := Scale.mod_iff.mp (m.add g.mod_one)
    obtain ⟨k,hk⟩ := ub
    exact (not_le_of_gt e) (Scale.mod_iff.mpr ⟨k,by rw [abs_of_nonneg (by linarith [G.two_le])]; exact l.le.trans ((le_abs_self _).trans hk)⟩)
  have mv: G.Mod G.v := Scale.le_def.mp le_rfl
  obtain ⟨j,p⟩ := G.capMesh_res_surject (x := G.res (b+1))
    (Scale.res_zero.symm.trans_le (Piece.resMonoSand G.mod_zero mb (by linarith))) (Piece.resMonoSand mb mv lt)
  have q: OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (G.v) (G.capMesh j) (b+1) := (Scale.res_eq_iff (G.capMesh_mod j) mb).mp p
  have w': X.box (G.capMesh j) := w.mono (by have q1 := Scale.tiny_iff.mp (show G.Tiny _ from q) 0; simp at q1; linarith [(abs_lt.mp q1).1])
  specialize h j; unfold price at h
  rw [w'.clip,Flag.d₁_self] at h
  simp only [Scale.res',p] at h
  have a := G.capMesh_nonneg t
  have u := G.capMesh_mod t
  have v := X.d₁_nonneg (X.clip _ u)
  have r := Scale.res_zero.symm.trans_le (Piece.resMonoSand G.mod_zero u a)
  have wv := Scale.res_zero.symm.trans_le (Piece.resMonoSand G.mod_zero mv (show 0 ≤ G.v by linarith [G.two_le]))
  simp only [Scale.res',rel,zero_div,mul_zero,add_zero] at h
  have y := mul_nonneg wv (div_nonneg v V.pos.le)
  have z := Scale.R.val_le.mpr (by linarith: G.res (G.capMesh t) ≤ G.res (b+1))
  have hlim := Scale.tiny_iff.mp (show G.Tiny _ from Scale.res_approx u) 0
  constructor
  · apply Scale.mod_iff.mpr
    obtain ⟨k,hk⟩ := Scale.mod_iff.mp ((V.smallRes (m.add g.mod_one)).add g.mod_one)
    refine ⟨k,le_trans ?_ hk⟩
    simp only [pow_zero,inv_one,abs_lt] at hlim
    rw [abs_of_nonneg a]; exact le_trans (by linarith: G.capMesh t ≤ (G.res (b+1)).val+1) (le_abs_self _)
  · have hdiv := Scale.R.val_le.mpr (show G.res G.v * (X.d₁ (X.clip _ u) / V.unit) ≤ G.res (b+1) by linarith)
    have hc := Scale.tiny_iff.mp (show G.Tiny _ from Scale.res_approx mv) 0
    rw [Tiny,Scale.tiny_iff]
    intro j
    by_contra! hz
    have gmod := (V.smallRes (m.add g.mod_one)).mul ((show g.Mod g.v from Scale.le_def.mp le_rfl).pow j)
    apply (not_le_of_gt e)
    apply Scale.mod_iff.mpr
    obtain ⟨k,hk⟩ := Scale.mod_iff.mp (gmod.add g.mod_one)
    refine ⟨k,le_trans ?_ hk⟩
    rw [abs_of_nonneg (show 0 ≤ G.v by linarith [G.two_le])]
    have hp := pow_pos (show 0 < g.v by linarith [g.two_le]) j
    unfold rel at hz
    rw [abs_of_nonneg (Scale.R.val_le.mpr (div_nonneg v V.pos.le))] at hz
    have hu := (inv_le_iff_one_le_mul₀ hp).mp hz
    simp only [pow_zero,inv_one,abs_lt] at hc
    apply le_trans _ (le_abs_self _)
    have nonneg : 0 ≤ (G.res G.v).val := wv
    have c₁ := mul_le_mul_of_nonneg_left hu nonneg
    have c₂ := mul_le_mul_of_nonneg_right hdiv hp.le
    simp only [Scale.R.val_mul] at c₂
    nlinarith only [c₁,c₂,hc.2]
theorem boundedPoint {I: Probe} {v: I → C.Chart g} {p: ∀ i,(v i).Point}
    (l: Legal v) (k: Legal p) :
    ∃ a,0 ≤ a ∧ ∀ i,(v i).constant (-a) ≤ p i ∧ p i ≤ (v i).constant a := by
  obtain ⟨x,lx,m,rfl⟩ := exists_showFlag k
  rcases lt_or_ge g G with e | e
  · have lp : Legal (fun i => (v i).price (x i)) := by
      refine plot_iff_legal.mp ?_
      refine plot_fun fun P r t h => ?_
      have a := (l.map (plot_id I)).reindex r
      have b := (lx.map (plot_id I)).reindex r
      have c := legal_carrier.map a
      have d := G.legal_capMesh.map h
      have z := plot_proof (fun i => G.capMesh_mod (t i))
      have y := (((Flag.legal_clip.map c).app b).app d).app z
      exact (Scale.legal_add.map ((G.legal_res'.map d).app z)).app
        ((Scale.legal_mul.map (legal_auto (G.res G.v) _)).app
          ((legal_rel.map a).app (((Flag.legal_d₁.map c).app b).app y)))
    obtain ⟨f,lf,h⟩ := lp.choose_min (legalK MeshIndex)
    have cheap i := (v i).cheap_cap e (h i) (m i)
    obtain ⟨a,b,n,w⟩ := (show Legal (fun i => G.capMesh (f i)) from legal_fun fun _ _ h => G.legal_capMesh.map (lf.map h)).exists_mod_bound
      (fun i => (cheap i).1)
    refine ⟨g.res a,Scale.res_zero.symm.trans_le (Piece.resMonoSand g.mod_zero b n),fun i => ?_⟩
    have r: ((x i).clip _ (G.capMesh_mod (f i))).box a :=
      (Flag.clip_box (G.capMesh_nonneg (f i))).mono ((le_abs_self _).trans (w i))
    dsimp only
    rw [((v i).show_eq (hy := r.fits b)).mpr (cheap i).2]
    exact (v i).show_box r b
  · obtain ⟨a,d,n,r⟩ := Flag.boxes lx
    have b: g.Mod a := d.mono e
    exact ⟨g.res a,Scale.res_zero.symm.trans_le (Piece.resMonoSand g.mod_zero b n),fun i => (v i).show_box (r i) b⟩
end OAI.NumberTheory.RankCircuits.HX.Chart
end
end

-- OAI.NumberTheory.RankCircuits.Rich.Wealth

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX

open NSA

variable {G : Scale} {κ : HX.Sig G}

set_option synthInstance.maxSize 2048 in
class Wealth (C : HX G κ) : Prop where
  pull {I J : NSA.Obj.{3}} {a : I → κ.Wire} {x : ∀ i, C.Zone (a i)} (f : J → I) :
    Petit a → C.rplot x → IsInternal f → C.rplot (fun j => x (f j))
  split {I : NSA.Obj.{3}} {a : I → κ.Wire} {x : ∀ i, C.Zone (a i)} (p : IPred I) :
    Petit a →
    C.rplot (fun j : ISub p => x (ival j)) →
    C.rplot (fun j : ISub (otherSide p) => x (ival j)) → C.rplot x
  probe {P : Probe} {a : P → κ.Wire} {x : ∀ i, C.Zone (a i)} :
    Legal a → (C.rplot x ↔ Legal x)
  length {I : NSA.Obj.{3}} {P : Probe} {a : P → κ.Wire}
      (g : I → P) {x : ∀ i, C.Zone (a (g i))} :
    IsInternal g → Legal a → C.rplot x → TwoWay (fun i => (x i).dim)

  prod {I : NSA.Obj.{3}} {P : Probe} {a b : P → κ.Wire} (g : I → P)
      {x : ∀ i, C.Zone (a (g i))} {y : ∀ i, C.Zone (b (g i))} :
    IsInternal g → Legal a → Legal b → C.rplot x → C.rplot y →
    C.rplot (fun i => (x i).prod (y i))
  imageKer {I : NSA.Obj.{3}} {P : Probe} {a b : P → κ.Wire} (g : I → P)
      (f : ∀ p, κ.Arr (a p) (b p)) {x : ∀ i, C.Zone (a (g i))} :
    IsInternal g → Legal a → Legal b → Legal f → C.rplot x →
    C.rplot (fun i => (x i).image (f (g i))) ∧
    C.rplot (fun i => (x i).ker (f (g i)))
  pi {I : NSA.Obj.{3}} {P : Probe}
      {D : P → NSA.Obj.{0}} [∀ p, G.Small (D p)] {a : ∀ p, D p → κ.Wire}
      (g : I → P) (x : ∀ i k, C.Zone (a (g i) k)) :
    IsInternal g → Legal D → Legal a →
    (∀ {J : NSA.Obj.{3}} (u : J → I) (_ : IsInternal u)
       (k : ∀ j, D (g (u j))), Boxed k →
       C.rplot (fun j => x (u j) (k j))) →
    C.rplot (fun i => C.piZone (x i))

variable {C : HX G κ}

section

variable {I : NSA.Obj.{3}}

set_option synthInstance.maxSize 2048 in
def rzoneSpace (C : HX G κ) : RSpace where
  carrier := Σ a, C.Zone a
  live x := Petit (fun i => (x i).1) ∧ (C.Wealth → C.rplot (fun i => (x i).2))
  pull f h hf := ⟨h.1.pull f hf, fun w => Wealth.pull f h.1 (h.2 w) hf⟩
  split p x h k :=
    have l := Petit.split (x := fun i => (x i).1) p h.1 k.1
    ⟨l, fun w => Wealth.split p l (h.2 w) (k.2 w)⟩

set_option synthInstance.maxSize 2048 in
instance {a} : RLaw (C.Zone a) C.rzoneSpace := ⟨fun x => ⟨_,x⟩⟩

set_option synthInstance.maxSize 2048 in
theorem rich_zone_iff [w : C.Wealth] {a : I → κ.Wire} {x : ∀ i, C.Zone (a i)} :
    Richly x ↔ Petit a ∧ C.rplot x := by
  refine ⟨fun h => ⟨h.live.1,h.live.2 w⟩, fun h => ⟨legal_fun fun P f hf => ?_,h.1,fun _ => h.2⟩⟩
  have := h.1.pull f hf.internal
  exact plot_iff_legal.mpr ((Wealth.probe this.legal).mp
    (Wealth.pull _ h.1 h.2 hf.internal))

set_option synthInstance.maxSize 2048 in
instance {X : C.Obj} : RLaw X.Sub C.rzoneSpace := RLaw.pull Obj.Sub.zone

set_option synthInstance.maxSize 2048 in
theorem rich_sub_iff {X : I → C.Obj} {x : ∀ i, (X i).Sub} :
    Richly x ↔ Richly (fun i => (x i).zone) :=
  ⟨fun h => ⟨h.legal,h.live⟩, fun h => ⟨h.legal,h.live⟩⟩

end

set_option synthInstance.maxSize 2048 in
class FullStock (C : HX G κ) : Prop extends C.Wealth where
  minted {P : Probe} (X : P → C.Obj) : Legal X → Minted (fun i => (X i).Sub)

set_option synthInstance.maxSize 2048 in
theorem minted_sub [C.FullStock] {I : NSA.Obj} [Testable I] (X : I → C.Obj)
    (h : Legal X := by assumption) : Minted (fun i => (X i).Sub) :=
  Minted.of_probe fun P r => FullStock.minted (fun i => X (r i))
    (legal_fun fun _ _ e => h.map ((legal_ieval_const r).map e))

set_option synthInstance.maxSize 2048 in
theorem stocked_sub [C.FullStock] {I : NSA.Obj} [Testable I] (X : I → C.Obj)
    (h : Legal X := by assumption) : Stocked (fun i => (X i).Sub) :=
  (minted_sub X h).stocked

end OAI.NumberTheory.RankCircuits.HX

end
end

-- OAI.NumberTheory.RankCircuits.Rectangle.Solvent

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA

set_option synthInstance.maxSize 2048 in
structure Chassis.Solvent (z : Chassis) : Prop where
  stock : z.C.FullStock
  warm : z.H.Wealth
  height {I : NSA.Obj.{3}} {A : I → z.sigX.Wire} {U : ∀ i, z.C.Zone (A i)} :
    Petit A → Richly U → Penalty (fun i => z.height (U i))
  red₂ {I : NSA.Obj.{3}} {A : I → z.sigX.Wire} {U : ∀ i, z.C.Zone (A i)} {p : I → HPrime} :
    Petit A → Richly U → Petit p → Richly (fun i => z.red₂ (p i) (U i))

end OAI.NumberTheory.RankCircuits.Square

end
end
-- OAI.NumberTheory.RankCircuits.Flags.Receipt
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Chart
open NSA Growth NSA.Transfer
variable {G g: Scale} {κ: HX.Sig G} {C: HX G κ}
open Obj Tally HMeasure Filter
variable (V: C.Chart g) {X Y: V.carrier.Flag} (F: V.carrier.Frame)
set_option synthInstance.maxSize 2048 in
structure Receipt where
  μ: HMeasure F.index
  [finite: g.ModMass μ]
  total {f: F.index → (fixed ℝ)} (l: Legal f) (m: ∀ i,g.Mod (f i)) :
    V.read (Scale.sum (fun i => G.res (f i) * F.mass i)) = reval μ (fun i => g.res (f i))
instance (r : Receipt V F) : g.ModMass r.μ := r.finite
set_option synthInstance.maxSize 2048 in
private theorem weight_exists :
    ∃ w: Arr F.index (fixed ℝ),(∀ i,0 ≤ w i) ∧
      ∀ i,OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (G.v) (w i) ((V.rel (F.mass i)).val) := by
  letI := Scale.Small.testable G F.index
  obtain ⟨w,h⟩ := (show Legal (fun i => V.rel (F.mass i)) by exact legal_fun fun _ _ k => (Chart.legal_rel.map (legal_auto V _)).app (F.legal_mass.map k)).approxRes
  obtain ⟨b,e⟩ := (show Legal (fun i => max (w i) 0) by exact legalR₂ max (legal_ieval_const w) (legalK _)).internal
  refine ⟨b,fun i => ?_,fun i => ?_⟩
  · rw [← congrFun e i]; exact le_max_right ..
  rw [← congrFun e i]
  have p: 0 ≤ (V.rel (F.mass i)).val := (show 0 ≤ V.rel (F.mass i) from div_nonneg (F.mass_nonneg i) V.pos.le)
  have q := AlmostEq.max (h i) (AlmostEq.refl 0)
  rw [max_eq_left p] at q
  exact q
private theorem mean_approx [HFinite F.index] (w: Arr F.index (fixed ℝ))
    (h: ∀ i,OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (G.v) (w i) ((V.rel (F.mass i)).val))
    {f: F.index → (fixed ℝ)} (l: Legal f) (m: ∀ i,g.Mod (f i)) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (G.v) (hsum (fun i => w i * f i)) ((V.rel (Scale.sum (fun i => G.res (f i) * F.mass i))).val) := by
  have e: V.rel (Scale.sum (fun i => G.res (f i) * F.mass i)) =
      Scale.sum (fun i => V.rel (F.mass i) * G.res (f i)) := by
    have lf: Legal (fun i => G.res (f i)) := Scale.legal_res_of_mod l (fun i => V.up (m i))
    unfold rel
    rw [div_eq_inv_mul,← Scale.sum_mul _ (legal_bin Scale.legal_mul lf F.legal_mass)]
    refine congrArg Scale.sum (funext fun i => ?_)
    ring
  rw [e]
  refine Scale.sum_approx (I := F.index) (G := G)
    (g := fun i => w i * f i) (f := fun i => V.rel (F.mass i) * G.res (f i)) (legalR₂ (· * ·) (legal_ieval_const w) l) ?_
  intro i
  rw [Scale.R.val_mul]
  exact AlmostEq.mul (h i) (Scale.res_approx (V.up (m i)))
    (AlmostEq.bounded (h i) (V.rel (F.mass i)).mod) (V.up (m i))
open ShelfModel in
private theorem evalWeight {K:NSA.Obj} (μ:HMeasure K) (w f:Arr K (fixed ℝ)) (n:∀ i ∈ supp μ,0 ≤ w i):
    heval (density μ w n) f = heval μ (fun i => w i * f i) := by
  rw [heval_arr]
  obtain ⟨j,aI,hI⟩ := exists_rep_hy K
  obtain ⟨r1,am,hm⟩ := (rep_hMeasure hI).exists_rep μ
  obtain ⟨r2,aw,hw⟩ := (rep_arr (hI.reidx r1) (rep_std r1.stage ℝ)).exists_rep w
  obtain ⟨r3,af,hf⟩ := (rep_arr ((hI.reidx r1).reidx r2) (rep_std r2.stage ℝ)).exists_rep f
  have i := ((hI.reidx r1).reidx r2).reidx r3
  have m := (hm.reidx r2).reidx r3
  obtain ⟨q,_,b⟩ := reindex_of_eventually ((tr_density i m (hw.reidx r3)).mp n)
  have d := i.reidx q
  have p := (hw.reidx r3).reidx q
  have k := hf.reidx q
  have u := rep_heval d (m.reidx q) (fun x => w x * f x)
    (fun j x => aw (r3 (q j)) x * af (q j) x)
    (fun _ r _ x => pm (rep_ieval (d.reidx r) (rep_std _ ℝ) (p.reidx r) x)
      (rep_ieval (d.reidx r) (rep_std _ ℝ) (k.reidx r) x))
  exact (rep_eval d (rep_density d (m.reidx q) p n b) k).unique u
set_option synthInstance.maxSize 2048 in
local instance testIndex : Testable F.index := Scale.Small.testable G _
set_option maxHeartbeats 700000 in
instance : Nonempty (Receipt V F) := by
  obtain ⟨w,n,h⟩ := weight_exists V F
  have := G.small_hFinite F.index
  let μ := density (count (HFinset.univ F.index)) w (fun i _ => n i)
  have k {f: F.index → (fixed ℝ)} (l: Legal f) (m: ∀ i,g.Mod (f i)) :
      OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (G.v) (heval μ f) ((V.rel (Scale.sum (fun i => G.res (f i) * F.mass i))).val) := by
    have e: heval μ f = hsum (fun i => w i * f i) := by
      obtain ⟨f,rfl⟩ := l.internal
      exact evalWeight _ _ _ _
    rw [e]; exact mean_approx V F w h l m
  have mg: g.ModMass μ := by
    have one := k (f := fun _ => 1) (legalK 1) (fun _ => g.mod_one)
    simp only [heval_one,Scale.res_one,one_mul,F.sum_mass] at one
    have d := V.small_dim
    have t: AlmostEq G.v (mass μ) (V.rel V.carrier.dim).val := one
    have t' : AlmostEq g.v (mass μ) (V.rel V.carrier.dim).val :=
      Scale.Tiny.mono (G:=G) (H:=g) t V.le
    exact ⟨t'.bounded d⟩
  refine ⟨⟨μ,?_⟩⟩
  intro f l m
  have e := reval_approx μ (f:=fun i => g.res (f i)) l (fun i => Scale.res_approx (m i))
  unfold read
  apply Scale.res_eq
  have t : AlmostEq g.v (heval μ f) (V.rel (Scale.sum (fun i => G.res (f i) * F.mass i))).val :=
    Scale.Tiny.mono (G:=G) (H:=g) (k l m) V.le
  exact t.symm.trans e
def Displays (p: V.Point) (f: F.index → g.R): Prop :=
  ∃ X hx,∃ (x: F.Code X),p = V.showFlag X hx ∧
    (∀ i,g.Mod (x.val i)) ∧ f = fun i => g.res (x.val i)
namespace Displays
variable {V F} {p q: V.Point} {f k: F.index → g.R}
theorem legal (h: V.Displays F p f): Legal f :=
  by
    obtain ⟨_,_,x,_,m,rfl⟩ := h
    exact Scale.legal_res_of_mod x.legal_val m
theorem constant (a): V.Displays F (V.constant a) (fun _ => a) := by
  have e := V.show_const a.mod (ma := V.up a.mod)
  rw [Scale.res_val] at e
  exact ⟨_,_,F.const _ _,e.symm,fun _ => a.mod,by simp⟩
theorem add (h: V.Displays F p f) (j: V.Displays F q k) :
    V.Displays F (p + q) (fun i => f i + k i) := by
  obtain ⟨_,_,x,rfl,m,rfl⟩ := h
  obtain ⟨_,_,y,rfl,n,rfl⟩ := j
  exact ⟨_,_,x.add y,(V.show_add ..).symm,fun i => (m i).add (n i),
    funext (fun i => (Scale.res_add (m i) (n i)).symm)⟩
theorem inf (h: V.Displays F p f) (j: V.Displays F q k) :
    V.Displays F (p ⊓ q) (fun i => min (f i) (k i)) := by
  obtain ⟨_,_,x,rfl,m,rfl⟩ := h
  obtain ⟨_,_,y,rfl,n,rfl⟩ := j
  exact ⟨_,_,x.inf y,(V.show_inf ..).symm,fun i => (m i).min (n i),
    funext (fun i => (Scale.res_min (m i) (n i)).symm)⟩
theorem sup (h: V.Displays F p f) (j: V.Displays F q k) :
    V.Displays F (p ⊔ q) (fun i => max (f i) (k i)) := by
  obtain ⟨_,_,x,rfl,m,rfl⟩ := h
  obtain ⟨_,_,y,rfl,n,rfl⟩ := j
  exact ⟨_,_,x.sup y,(V.show_sup ..).symm,fun i => (m i).max (n i),
    funext (fun i => (Scale.res_max (m i) (n i)).symm)⟩
theorem smul (a) (h: V.Displays F p f) :
    V.Displays F (a • p) (fun i => max a 0 * f i) := by
  obtain ⟨_,hx,x,rfl,m,rfl⟩ := h
  have e := V.show_scale hx a.mod (ma := V.up a.mod)
  rw [Scale.res_val] at e
  refine ⟨_,_,x.scale _ _,e.symm,fun i => (a.mod.max g.mod_zero).mul (m i),?_⟩
  funext i
  rw [Frame.Code.val_scale,Scale.res_mul (a.mod.max g.mod_zero) (m i),
    Scale.res_max a.mod g.mod_zero,Scale.res_val,Scale.res_zero]
variable (r: Receipt V F)
theorem pairing (h: V.Displays F p f) (j: V.Displays F q k) :
    V.pairing p q = reval r.μ (fun i => f i * k i) := by
  obtain ⟨_,_,x,rfl,m,rfl⟩ := h
  obtain ⟨_,_,y,rfl,n,rfl⟩ := j
  have e := r.total (f := fun i => x.val i * y.val i) (legalR₂ (· * ·) x.legal_val y.legal_val)
    (fun i => (m i).mul (n i))
  simp only [Scale.res_mul (x.mod _) (y.mod _),Scale.res_mul (m _) (n _)] at e
  rw [pairing_show,x.pair y]; exact e
theorem le (h: V.Displays F p f) (j: V.Displays F q k) :
    p ≤ q ↔ ∀ᶠ i in Scale.ae.{0} g r.μ,f i ≤ k i := by
  have lf: Legal f := h.legal
  have lk: Legal k := j.legal
  suffices p ≤ q ↔ reval r.μ (fun i => max (f i - k i) 0) = 0 by
    rw [this,reval_eq_zero_iff.{0} (legal_fun fun _ _ d => (Scale.legal_max.map ((Scale.legal_sub.map (lf.map d)).app (lk.map d))).app (legal_auto 0 _)) (.of_forall (fun _ => le_max_right ..))]
    exact eventually_congr (.of_forall (fun i => by simp))
  obtain ⟨_,hx,x,rfl,m,rfl⟩ := h
  obtain ⟨_,hy,y,rfl,n,rfl⟩ := j
  have e := r.total (f := fun i => max (x.val i - y.val i) 0) (legalR₂ max (legalR₂ (· - ·) x.legal_val y.legal_val) (legalK 0))
    (fun i => ((m i).sub (n i)).max g.mod_zero)
  simp only [Scale.res_max ((x.mod _).sub (y.mod _)) G.mod_zero,
    Scale.res_max ((m _).sub (n _)) g.mod_zero,Scale.res_sub (x.mod _) (y.mod _),
    Scale.res_sub (m _) (n _),Scale.res_zero] at e
  rw [V.show_le,← V.read_eq_zero (V.small_over hx hy),x.over y,← e]
  rfl
def joint (hf: V.Displays F p f) (hk: V.Displays F q k) :
    Arena.Joint V.weight V.constant V.pairing p q where
  Rep a u := V.Displays F a (fun i => u (f i) (k i))
  Stat s u := Legal (fun i => u (f i) (k i)) ∧ s = reval r.μ (fun i => u (f i) (k i))
  AE t := ∀ᶠ i in Scale.ae.{0} g r.μ,t (f i) (k i)
  of_all h := .of_forall (fun _ => h _ _)
  mp := Eventually.mp
  rep_X := hf
  rep_Y := hk
  rep_const := constant
  rep_inf := inf
  rep_sup := sup
  rep_add := add
  rep_smul a := smul a
  rep_le := le r
  stat_pair := by
    intro _ u _ v h j
    have lh: Legal (fun i => u (f i) (k i)) := Displays.legal h
    have lj: Legal (fun i => v (f i) (k i)) := Displays.legal j
    exact ⟨legal_bin Scale.legal_mul lh lj,pairing r h j⟩
  stat_mass := ⟨legalK 1,by
    rw [weight_eq]
    simpa using r.total (f := fun _ => 1) (legalK 1) (fun _ => g.mod_one)⟩
  stat_add := by
    rintro _ _ _ _ ⟨l,rfl⟩ ⟨m,rfl⟩
    exact ⟨legal_fun fun _ _ d => (Scale.legal_add.map (l.map d)).app (m.map d),(reval_add _ l m).symm⟩
  stat_mul := by
    rintro c _ _ ⟨l,rfl⟩
    exact ⟨legal_bin Scale.legal_mul (legalK c) l,(reval_mul _ c l).symm⟩
  stat_le := by
    rintro _ _ _ _ ⟨l,rfl⟩ ⟨m,rfl⟩ h
    exact reval_ae_le l m h
  strict := by
    rintro _ _ _ _ ⟨l,rfl⟩ ⟨m,rfl⟩ h e
    exact ae_eq_of_reval_ge.{0} l m h e
end Displays
theorem displays_pair (p q: V.Point) :
    ∃ F,∃ f k,V.Displays F p f ∧ V.Displays F q k := by
  obtain ⟨X,hx,rfl⟩ := V.show_surj p
  obtain ⟨Y,hy,rfl⟩ := V.show_surj q
  obtain ⟨b,n,m,u,w⟩ := hx.both hy
  obtain ⟨_,su,l⟩ := u.trim (neg_le_self n) (V.up m.neg) (V.up m)
  obtain ⟨_,sw,r⟩ := w.trim (neg_le_self n) (V.up m.neg) (V.up m)
  obtain ⟨F,x,y,_,memX,memY,_⟩ := su.frame sw
  exact ⟨F,_,_,
    ⟨_,_,x,rfl,fun i => by
      obtain ⟨j,k⟩ := l _ (memX i)
      obtain ⟨n,t⟩ := Scale.mod_iff.mp m
      exact Scale.mod_iff.mpr ⟨n,(abs_le.mpr ⟨j,k⟩).trans ((le_abs_self b).trans t)⟩,rfl⟩,
    ⟨_,_,y,rfl,fun i => by
      obtain ⟨j,k⟩ := r _ (memY i)
      obtain ⟨n,t⟩ := Scale.mod_iff.mp m
      exact Scale.mod_iff.mpr ⟨n,(abs_le.mpr ⟨j,k⟩).trans ((le_abs_self b).trans t)⟩,rfl⟩⟩
theorem jointPoint (p q: V.Point) :
    Nonempty (Arena.Joint V.weight V.constant V.pairing p q) := by
  obtain ⟨_,_,_,h,k⟩ := V.displays_pair p q
  exact ⟨Displays.joint Classical.ofNonempty h k⟩
end OAI.NumberTheory.RankCircuits.HX.Chart
end
end

-- OAI.NumberTheory.RankCircuits.Rich.Zone
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G: Scale} {κ: HX.Sig G} {C: HX G κ} [C.Wealth] {I: NSA.Obj.{3}}
namespace Zone
variable {A B: I → κ.Wire} {U V: ∀ i,C.Zone (A i)} {W: ∀ i,C.Zone (B i)}
    {f: ∀ i,κ.Arr (A i) (B i)}
theorem rich_petit (ha: Petit A) (hu: Petit U) :
    Richly U := by
  obtain ⟨P,r,g,e⟩ := (ha.small.and hu.small).factor
  have E: (fun i => (⟨A i,U i⟩: Σ a,C.Zone a)) = (fun i => ⟨A (r (g i)),U (r (g i))⟩) :=
    funext fun i => Sigma.ext (eq_of_heq (e i).1).symm (e i).2.symm
  change (fun z: I → Σ a,C.Zone a => Richly (fun i => (z i).2)) (fun i => ⟨A i,U i⟩)
  rw [E]
  have h: Richly (fun j => U (r j)) :=
    rich_zone_iff.mpr ⟨ha.pull r (isInternal_arr r),(Wealth.probe (ha.pull r (isInternal_arr r)).legal).mpr (hu.pull r (isInternal_arr r)).legal⟩
  exact h.pull g (isInternal_arr g)
theorem twoway_dim (hu: Richly U): TwoWay (fun i => (U i).dim) := by
  obtain ⟨ha,hu⟩ := rich_zone_iff.mp hu
  revert U
  obtain ⟨P,r,g,e⟩ := ha.small.factor
  rw [show A = fun i => A (r (g i)) from funext fun i => (eq_of_heq (e i)).symm]
  exact fun _ h => Wealth.length (a := fun j => A (r j)) g (isInternal_arr g) (ha.pull r (isInternal_arr r)).legal h
theorem rich_prod (hu: Richly U) (hw: Richly W) :
    Richly (fun i => (U i).prod (W i)) := by
  obtain ⟨ha,hu⟩ := rich_zone_iff.mp hu
  obtain ⟨hb,hw⟩ := rich_zone_iff.mp hw
  refine rich_zone_iff.mpr ⟨⟨?_,(ha.small.and hb.small).mp ?_⟩,?_⟩
  · exact legal_fun fun _ _ u => (Knobs.Coherent.legal_prod.map (ha.legal.map u)).app (hb.legal.map u)
  · intro i j h; exact heq_of_eq (by rw [eq_of_heq h.1,eq_of_heq h.2])
  revert U W
  obtain ⟨P,r,g,e⟩ := (ha.small.and hb.small).factor
  rw [show A = fun i => A (r (g i)) from funext fun i => (eq_of_heq (e i).1).symm,
    show B = fun i => B (r (g i)) from funext fun i => (eq_of_heq (e i).2).symm]
  intros
  exact Wealth.prod (a := fun j => A (r j)) (b := fun j => B (r j))
    g (isInternal_arr g) (ha.pull r (isInternal_arr r)).legal (hb.pull r (isInternal_arr r)).legal (by assumption) (by assumption)
theorem rich_both (hu: Richly U) (hb: Petit B) (hf: Petit f) :
    Richly (fun i => (U i).image (f i)) ∧ Richly (fun i => (U i).ker (f i)) := by
  obtain ⟨ha,h⟩ := rich_zone_iff.mp hu
  rw [rich_zone_iff,rich_zone_iff]
  simp only [ha,hb,true_and]
  clear hu
  revert U
  obtain ⟨P,r,g,e⟩ := (ha.small.and (hb.small.and hf.small)).factor
  have E: (fun i => (⟨A i,B i,f i⟩: Σ a b,κ.Arr a b)) = fun i => ⟨A (r (g i)),B (r (g i)),f (r (g i))⟩ := by
    funext i
    obtain ⟨a,b,c⟩ := e i
    have h: ∀ {u v w z:κ.Wire} {x:κ.Arr u v} {y:κ.Arr w z}, u=w → v=z → HEq x y →
      (⟨w,z,y⟩: Σ a b,κ.Arr a b) = ⟨u,v,x⟩ := by
      rintro _ _ _ _ _ _ rfl rfl k
      rw [eq_of_heq k]
    exact h (eq_of_heq a) (eq_of_heq b) c
  change (fun z: I → Σ a b,κ.Arr a b => ∀ {U: ∀ i,C.Zone (z i).1},C.rplot U →
    C.rplot (fun i => (U i).image (z i).2.2) ∧ C.rplot (fun i => (U i).ker (z i).2.2)) (fun i => ⟨A i,B i,f i⟩)
  rw [E]
  exact fun {_} h => Wealth.imageKer g (fun j => f (r j))
    (isInternal_arr g) (ha.pull r (isInternal_arr r)).legal (hb.pull r (isInternal_arr r)).legal (hf.pull r (isInternal_arr r)).legal h
theorem rich_image (hu: Richly U) (hb: Petit B) (hf: Petit f) :
    Richly (fun i => (U i).image (f i)) := (rich_both hu hb hf).1
theorem rich_ker (hu: Richly U) (hb: Petit B) (hf: Petit f) :
    Richly (fun i => (U i).ker (f i)) := (rich_both hu hb hf).2
theorem petitFst (ha:Petit A) (hb:Petit B):
    Petit (fun i => Knobs.fst (A i) (B i)) :=
  ⟨legal_fun fun _ _ u => (Knobs.Coherent.legal_fst.map (ha.legal.map u)).app (hb.legal.map u),
   (ha.small.and hb.small).mp fun i j e => by rw [eq_of_heq e.1,eq_of_heq e.2]⟩
theorem rich_inf (hu: Richly U) (hv: Richly V) :
    Richly (fun i => U i ⊓ V i) := by
  have a := (rich_zone_iff.mp hu).1
  change Richly (fun i => (((U i).prod (V i)).ker (Knobs.sub _)).image (Knobs.fst ..))
  have d : Petit (fun i => Knobs.sub (A i)) :=
    ⟨legal_fun fun _ _ u => Knobs.legal_sub.map (a.legal.map u),
     a.small.mp fun i j e => by rw [eq_of_heq e]⟩
  exact rich_image (rich_ker (rich_prod hu hv) a d) a (petitFst a a)
theorem rich_sup (hu: Richly U) (hv: Richly V) :
    Richly (fun i => U i ⊔ V i) := by
  have a := (rich_zone_iff.mp hu).1
  change Richly (fun i => ((U i).prod (V i)).image (Knobs.add _))
  have d : Petit (fun i => Knobs.add (A i)) :=
    ⟨legal_fun fun _ _ u => Knobs.legal_add.map (a.legal.map u),
     a.small.mp fun i j e => by rw [eq_of_heq e]⟩
  exact rich_image (rich_prod hu hv) a d
theorem rich_whereIn (hu: Richly U) (hw: Richly W) (hf: Petit f) :
    Richly (fun i => (U i).whereIn (f i) (W i)) := by
  have ha := (rich_zone_iff.mp hu).1
  have hb := (rich_zone_iff.mp hw).1
  unfold whereIn
  refine rich_image (rich_ker (rich_prod hu hw) hb ?_) ha (petitFst ha hb)
  refine ⟨legal_fun fun _ _ u => ?_,(ha.small.and (hb.small.and hf.small)).mp ?_⟩
  · have a := ha.legal.map u
    have b := hb.legal.map u
    have p := (Knobs.Coherent.legal_prod.map a).app b
    have c := ((((Knobs.Coherent.legal_comp.map p).app a).app b).app (hf.legal.map u)).app
      ((Knobs.Coherent.legal_fst.map a).app b)
    exact (((Knobs.Coherent.legal_hsub.map p).app b).app c).app ((Knobs.Coherent.legal_snd.map a).app b)
  · intro i j h
    have e : ∀ {a b c d:κ.Wire} {x:κ.Arr a b} {y:κ.Arr c d},
        a = c → b = d → HEq x y →
        HEq (x.comp (Knobs.fst a b) - Knobs.snd a b) (y.comp (Knobs.fst c d) - Knobs.snd c d) := by
      rintro _ _ _ _ _ _ rfl rfl k
      rw [eq_of_heq k]
    exact e (eq_of_heq h.1) (eq_of_heq h.2.1) h.2.2
end Zone
namespace Obj.Sub
variable {X: I → C.Obj} {U V: ∀ i,(X i).Sub} {W: ∀ i,C.Zone (X i).wire}
theorem rich_petit (hx: Petit X) (hu: Petit U) :
    Richly U := by
  have a : Petit (fun i => (X i).wire) :=
    ⟨legal_fun fun _ _ u => legal_wire.map (hx.legal.map u),
     hx.small.mp fun _ _ h => by rw [eq_of_heq h]⟩
  refine rich_sub_iff.mpr (Zone.rich_petit a ⟨?_,(hx.small.and hu.small).mp ?_⟩)
  · exact legal_fun fun _ _ k => (legal_zone.map (hx.legal.map k)).app (hu.legal.map k)
  · intro i j e
    have h : ∀ {A B:C.Obj} {x:A.Sub} {y:B.Sub}, A=B → HEq x y → HEq x.zone y.zone := by
      rintro _ _ _ _ rfl q
      rw [eq_of_heq q]
    exact h (eq_of_heq e.1) e.2
set_option synthInstance.maxSize 2048 in
omit [C.Wealth] in
theorem rich_zone (hu: Richly U): Richly (fun i => (U i).zone) :=
  rich_sub_iff.mp hu
set_option synthInstance.maxSize 2048 in
omit [C.Wealth] in
theorem rich_mk (hw: Richly W) (lo: ∀ i,(X i).den ≤ W i)
    (hi: ∀ i,W i ≤ (X i).num) :
    Richly (fun i => (⟨W i,lo i,hi i⟩: (X i).Sub)) := rich_sub_iff.mpr hw
theorem rich_inf (hu: Richly U) (hv: Richly V) :
    Richly (fun i => U i ⊓ V i) :=
  rich_sub_iff.mpr (Zone.rich_inf (rich_zone hu) (rich_zone hv))
theorem rich_sup (hu: Richly U) (hv: Richly V) :
    Richly (fun i => U i ⊔ V i) :=
  rich_sub_iff.mpr (Zone.rich_sup (rich_zone hu) (rich_zone hv))
theorem wirePetit (hx:Petit X) : Petit (fun i => (X i).wire) :=
  ⟨legal_fun fun _ _ u => legal_wire.map (hx.legal.map u),hx.small.mp fun _ _ h => by rw [eq_of_heq h]⟩
theorem richDen (hx:Petit X): Richly (fun i => (X i).den) :=
  Zone.rich_petit (wirePetit hx) ⟨legal_fun fun _ _ u => legal_den.map (hx.legal.map u),
    hx.small.mp fun _ _ h => by rw [eq_of_heq h]⟩
theorem richNum (hx:Petit X): Richly (fun i => (X i).num) :=
  Zone.rich_petit (wirePetit hx) ⟨legal_fun fun _ _ u => legal_num.map (hx.legal.map u),
    hx.small.mp fun _ _ h => by rw [eq_of_heq h]⟩
theorem rich_hull (hx: Petit X) (hw: Richly W) :
    Richly (fun i => (X i).hull (W i)) :=
  rich_sub_iff.mpr (Zone.rich_sup (Zone.rich_inf hw (richNum hx)) (richDen hx))
theorem twoway_dim (hx: Petit X) (hu: Richly U) :
    TwoWay (fun i => (U i).dim) :=
  TwoWay.sub (Zone.twoway_dim (rich_zone hu)) (Zone.twoway_dim (richDen hx))
theorem twoway_leak (hx: Petit X) (hu: Richly U) (hv: Richly V) :
    TwoWay (fun i => (U i).leak (V i)) :=
  TwoWay.sub (twoway_dim hx hu) (twoway_dim hx (rich_inf hu hv))
end Obj.Sub
end OAI.NumberTheory.RankCircuits.HX
end
end

-- OAI.NumberTheory.RankCircuits.Rich.Image
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G: Scale} {κ: HX.Sig G} {C: HX G κ} [C.Wealth] {I: NSA.Obj.{3}}
variable {X Y Z: I → C.Obj} {U: ∀ i,(X i).Sub} {V: ∀ i,(Y i).Sub}
variable (hx: Petit X) (hy: Petit Y) (hz: Petit Z) (hu: Richly U) (hv: Richly V)
namespace Descends
variable {f: ∀ i,κ.Arr (X i).wire (Y i).wire}
    (hf: Petit f) (q: ∀ i,Descends (X i) (Y i) (f i))
include hx hy hf
set_option synthInstance.maxSize 2048 in
include hu in
theorem rich_push: Richly (fun i => (q i).push (U i)):=
  rich_sub_iff.mpr (Zone.rich_sup (Zone.rich_image (Obj.Sub.rich_zone hu) (Obj.Sub.wirePetit hy) hf) (Obj.Sub.richDen hy))
set_option synthInstance.maxSize 2048 in
include hv in
theorem rich_pull: Richly (fun i => (q i).pull (V i)):=
  rich_sub_iff.mpr (Zone.rich_whereIn (Obj.Sub.richNum hx) (Obj.Sub.rich_zone hv) hf)
end Descends
namespace Obj.Sub
theorem petitProdObj (a:Petit X) (b:Petit Y) : Petit (fun i => Obj.prod (X i) (Y i)) :=
  ⟨legal_fun fun _ _ k => (Obj.legal_prod.map (a.legal.map k)).app (b.legal.map k),
    (a.small.and b.small).mp fun i j e => by rw [eq_of_heq e.1,eq_of_heq e.2]⟩
theorem pfst (a:Petit X) (b:Petit Y) : Petit (fun i => Knobs.fst (X i).wire (Y i).wire) :=
  ⟨legal_fun fun _ _ k => (Knobs.Coherent.legal_fst.map ((wirePetit a).legal.map k)).app ((wirePetit b).legal.map k),
    (a.small.and b.small).mp fun i j e => by rw [eq_of_heq e.1,eq_of_heq e.2]⟩
theorem psnd (a:Petit X) (b:Petit Y) : Petit (fun i => Knobs.snd (X i).wire (Y i).wire) :=
  ⟨legal_fun fun _ _ k => (Knobs.Coherent.legal_snd.map ((wirePetit a).legal.map k)).app ((wirePetit b).legal.map k),
    (a.small.and b.small).mp fun i j e => by rw [eq_of_heq e.1,eq_of_heq e.2]⟩
theorem pinl (a:Petit X) (b:Petit Y) : Petit (fun i => Knobs.inl (X i).wire (Y i).wire) :=
  ⟨legal_fun fun _ _ k => (Knobs.Coherent.legal_inl.map ((wirePetit a).legal.map k)).app ((wirePetit b).legal.map k),
    (a.small.and b.small).mp fun i j e => by rw [eq_of_heq e.1,eq_of_heq e.2]⟩
theorem pinr (a:Petit X) (b:Petit Y) : Petit (fun i => Knobs.inr (X i).wire (Y i).wire) :=
  ⟨legal_fun fun _ _ k => (Knobs.Coherent.legal_inr.map ((wirePetit a).legal.map k)).app ((wirePetit b).legal.map k),
    (a.small.and b.small).mp fun i j e => by rw [eq_of_heq e.1,eq_of_heq e.2]⟩
theorem pswap (a:Petit X) (b:Petit Y) : Petit (fun i => Knobs.swap (X i).wire (Y i).wire) :=
  ⟨legal_fun fun _ _ k => (Knobs.legal_swap.map ((wirePetit a).legal.map k)).app ((wirePetit b).legal.map k),
    (a.small.and b.small).mp fun i j e => by rw [eq_of_heq e.1,eq_of_heq e.2]⟩
theorem pFirst (a:Petit X) (b:Petit Y) (c:Petit Z):
    Petit (fun i => (Knobs.fst (X i).wire (Knobs.prod (Y i).wire (Z i).wire)).pair
      ((Knobs.fst (Y i).wire (Z i).wire).comp (Knobs.snd ..))) := by
  refine ⟨legal_fun fun _ _ k => ?_,(a.small.and (b.small.and c.small)).mp ?_⟩
  · have x := (wirePetit a).legal.map k
    have y := (wirePetit b).legal.map k
    have z := (wirePetit c).legal.map k
    have j := (Knobs.Coherent.legal_prod.map y).app z
    have i := (Knobs.Coherent.legal_prod.map x).app j
    have f := (Knobs.Coherent.legal_fst.map x).app j
    have g := (Knobs.Coherent.legal_snd.map x).app j
    have l := (Knobs.Coherent.legal_fst.map y).app z
    have r := ((((Knobs.Coherent.legal_comp.map i).app j).app y).app l).app g
    exact ((((Knobs.Coherent.legal_pair.map x).app y).app i).app f).app r
  · intro i j e
    rw [eq_of_heq e.1,eq_of_heq e.2.1,eq_of_heq e.2.2]
theorem pLast (a:Petit X) (b:Petit Y) (c:Petit Z):
    Petit (fun i => (Knobs.fst (X i).wire (Knobs.prod (Y i).wire (Z i).wire)).pair
      ((Knobs.snd (Y i).wire (Z i).wire).comp (Knobs.snd ..))) := by
  refine ⟨legal_fun fun _ _ k => ?_,(a.small.and (b.small.and c.small)).mp ?_⟩
  · have x := (wirePetit a).legal.map k
    have y := (wirePetit b).legal.map k
    have z := (wirePetit c).legal.map k
    have j := (Knobs.Coherent.legal_prod.map y).app z
    have i := (Knobs.Coherent.legal_prod.map x).app j
    have f := (Knobs.Coherent.legal_fst.map x).app j
    have g := (Knobs.Coherent.legal_snd.map x).app j
    have l := (Knobs.Coherent.legal_snd.map y).app z
    have r := ((((Knobs.Coherent.legal_comp.map i).app j).app z).app l).app g
    exact ((((Knobs.Coherent.legal_pair.map x).app z).app i).app f).app r
  · intro i j e
    rw [eq_of_heq e.1,eq_of_heq e.2.1,eq_of_heq e.2.2]
set_option synthInstance.maxSize 2048 in
include hu hv in
theorem rich_prod: Richly (fun i => (U i).prod (V i)):=
  rich_sub_iff.mpr (Zone.rich_prod (rich_zone hu) (rich_zone hv))
variable {R: ∀ i,(HX.Obj.prod (X i) (Y i)).Sub} (hr: Richly R)
theorem richTop (h:Petit X): Richly (fun i => (⊤:(X i).Sub)) := rich_sub_iff.mpr (richNum h)
theorem richBot (h:Petit X): Richly (fun i => (⊥:(X i).Sub)) := rich_sub_iff.mpr (richDen h)
include hx hy hr
theorem rich_dom: Richly (fun i => (R i).dom):=
  Descends.rich_push (hx:=petitProdObj hx hy) (hy:=hx) (hu:=hr) (hf:=pfst hx hy) (q:=fun i => Descends.fst (X i) (Y i))
theorem rich_range: Richly (fun i => (R i).range):=
  Descends.rich_push (hx:=petitProdObj hx hy) (hy:=hy) (hu:=hr) (hf:=psnd hx hy) (q:=fun i => Descends.snd (X i) (Y i))
theorem rich_inv: Richly (fun i => (R i).inv):=
  Descends.rich_pull (hx:=petitProdObj hy hx) (hy:=petitProdObj hx hy) (hv:=hr) (hf:=pswap hy hx) (q:=fun i => (Descends.snd (Y i) (X i)).pair (Descends.fst (Y i) (X i)))
theorem rich_vert: Richly (fun i => (R i).vert):=
  Descends.rich_pull (hx:=hy) (hy:=petitProdObj hx hy) (hv:=hr) (hf:=pinr hx hy) (q:=fun i => Descends.inr (X i) (Y i))
theorem rich_ker: Richly (fun i => (R i).ker):=
  Descends.rich_pull (hx:=hx) (hy:=petitProdObj hx hy) (hv:=hr) (hf:=pinl hx hy) (q:=fun i => Descends.inl (X i) (Y i))
set_option synthInstance.maxSize 2048 in
include hu in
theorem rich_relImage: Richly (fun i => (R i).relImage (U i)):=
  rich_range hx hy (rich_inf hr (rich_prod hu (richTop hy)))
set_option synthInstance.maxSize 2048 in
include hv in
theorem rich_relPreimage: Richly (fun i => (R i).relPreimage (V i)) :=
  rich_dom hx hy (rich_inf hr (rich_prod (richTop hx) hv))
include hz
theorem rich_after {S: ∀ i,(HX.Obj.prod (Y i) (Z i)).Sub} (hs: Richly S) :
    Richly (fun i => (S i).after (R i)):=
  Descends.rich_push (hx:=petitProdObj hx (petitProdObj hy hz)) (hy:=petitProdObj hx hz) (hu:=rich_inf (Descends.rich_pull (hx:=petitProdObj hx (petitProdObj hy hz)) (hy:=petitProdObj hx hy) (hv:=hr) (hf:=pFirst hx hy hz) (q:=fun i => (Descends.fst (X i) (Obj.prod (Y i) (Z i))).pair ((Descends.fst (Y i) (Z i)).comp (Descends.snd ..)))) (Descends.rich_pull (hx:=petitProdObj hx (petitProdObj hy hz)) (hy:=petitProdObj hy hz) (hv:=hs) (hf:=psnd hx (petitProdObj hy hz)) (q:=fun i => Descends.snd (X i) (Obj.prod (Y i) (Z i))))) (hf:=pLast hx hy hz) (q:=fun i => (Descends.fst (X i) (Obj.prod (Y i) (Z i))).pair ((Descends.snd (Y i) (Z i)).comp (Descends.snd ..)))
theorem rich_pair {S: ∀ i,(HX.Obj.prod (X i) (Z i)).Sub} (hs: Richly S) :
    Richly (fun i => (R i).pair (S i)):=
  rich_inf (Descends.rich_pull (hx:=petitProdObj hx (petitProdObj hy hz)) (hy:=petitProdObj hx hy) (hv:=hr) (hf:=pFirst hx hy hz) (q:=fun i => (Descends.fst (X i) (Obj.prod (Y i) (Z i))).pair ((Descends.fst (Y i) (Z i)).comp (Descends.snd ..)))) (Descends.rich_pull (hx:=petitProdObj hx (petitProdObj hy hz)) (hy:=petitProdObj hx hz) (hv:=hs) (hf:=pLast hx hy hz) (q:=fun i => (Descends.fst (X i) (Obj.prod (Y i) (Z i))).pair ((Descends.snd (Y i) (Z i)).comp (Descends.snd ..))))
end Obj.Sub
namespace Hom
variable {f: ∀ i,HX.Hom (X i) (Y i)} (hf: Richly (fun i => (f i).graph))
include hx hy hf
set_option synthInstance.maxSize 2048 in
include hu in
theorem rich_image: Richly (fun i => (f i).image (U i)):=
  Obj.Sub.rich_relImage (hx:=hx) (hy:=hy) (hu:=hu) (hr:=hf)
set_option synthInstance.maxSize 2048 in
include hv in
theorem rich_preimage: Richly (fun i => (f i).preimage (V i)):=
  Obj.Sub.rich_relPreimage (hx:=hx) (hy:=hy) (hv:=hv) (hr:=hf)
theorem rich_ker: Richly (fun i => (f i).ker):=
  Obj.Sub.rich_relPreimage (hx:=hx) (hy:=hy) (hv:=Obj.Sub.richBot hy) (hr:=hf)
theorem rich_range: Richly (fun i => (f i).range):=
  Obj.Sub.rich_relImage (hx:=hx) (hy:=hy) (hu:=Obj.Sub.richTop hx) (hr:=hf)
theorem twoway_rank: TwoWay (fun i => (f i).rank):=
  Obj.Sub.twoway_dim hy (rich_range hx hy hf)
end Hom
end OAI.NumberTheory.RankCircuits.HX
end
end

-- OAI.NumberTheory.RankCircuits.Rich.Tuple
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w
private theorem subtype_internal {I J: Obj.{3}} {p: IPred I} {f: J → I}
    (hf: IsInternal f) (h: ∀ j,f j ∈ p) : IsInternal (fun j => isub _ (h j)) := by
  obtain ⟨v,rfl⟩ := hf
  exact predicate_lift v h
theorem split_after {I J: Obj.{3}} (p: IPred I) {M: ∀ {K: Obj.{3}},(K → I) → Prop}
    (l: ∀ {K: Obj.{3}} (r: K → ISub p),IsInternal r → M (fun k => ival (r k)))
    (r: ∀ {K: Obj.{3}} (r: K → ISub (otherSide p)),IsInternal r → M (fun k => ival (r k)))
    {f: J → I} (hf: IsInternal f) :
    ∃ q: IPred J,M (fun k: ISub q => f (ival k)) ∧
                    M (fun k: ISub (otherSide q) => f (ival k)) := by
  obtain ⟨f,rfl⟩ := hf
  refine ⟨icomp p f,?_,?_⟩
  · have h (j:ISub (icomp p f)) : f (ival j) ∈ p := by
      change Truth (p (f (ival j)))
      rw [← icomp_apply]; exact ival_mem j
    simpa only [ival_isub] using l _ (subtype_internal ((isInternal_arr f).comp sub_val_internal) h)
  · have h (j:ISub (otherSide (icomp p f))) : f (ival j) ∈ otherSide p := by
      apply mem_other.mpr
      change ¬Truth (p (f (ival j)))
      rw [← icomp_apply]; exact mem_other.mp (ival_mem j)
    simpa only [ival_isub] using r _ (subtype_internal ((isInternal_arr f).comp sub_val_internal) h)
def RSpace.tuple (U: RSpace.{v}): RSpace where
  carrier := Σ D: Obj.{u},D → U.carrier
  live x := Petit (fun i => (x i).1) ∧
    ∀ {J: Obj.{3}} (r: J → _) (_: IsInternal r) (k: ∀ j,(x (r j)).1),
      Petit k → U.live (fun j => (x (r j)).2 (k j))
  pull f h hf := ⟨h.1.pull f hf,fun _ hr => h.2 _ (IsInternal.comp hf hr)⟩
  split p x l r := by
    refine ⟨Petit.split p l.1 r.1,?_⟩
    intro J f hf k hk
    obtain ⟨q,a,b⟩ := split_after (M := fun g =>
      ∀ k: ∀ j,(x (g j)).1,Petit k → U.live (fun j => (x (g j)).2 (k j))) p l.2 r.2 hf
    exact U.split q (a _ (hk.pull _ sub_val_internal)) (b _ (hk.pull _ sub_val_internal))
instance {D : Obj} {α : D → Type v} {U : RSpace} [∀ k,RLaw (α k) U] :
    RLaw (∀ k,α k) U.tuple := ⟨fun x => ⟨D,fun k => RLaw.mark (x k)⟩⟩
variable {I: Obj.{3}} {D: I → Obj} {α: ∀ i,D i → Type v}
    {S: Space} [∀ i k,Law (α i k) S] {U: RSpace} [∀ i k,RLaw (α i k) U]
    {x: ∀ i k,α i k}
theorem Richly.tuple (hd: Petit D)
    (h: ∀ (J: Obj.{3}) (r: J → I),IsInternal r → ∀ k: ∀ j,D (r j),
       Petit k → Richly (fun j => x (r j) (k j))) :
    Richly (fun i k => x i k) := by
  refine ⟨?_,hd,fun _ hr _ hk => (h _ _ hr _ hk).live⟩
  refine legal_fun fun P r hr => plot_fun fun P r0 k hk => ?_
  have hr := hr |>.reindex r0
  let r := fun j => r (r0 (j))
  exact plot_iff_legal.mpr (h _ _ hr.internal k ((plot_iff_legal.mp hk).petit)).legal
theorem Richly.petit_index (hx: Richly x): Petit D := hx.live.1
theorem Richly.eval (hx: Richly x) {k} (hk: Petit k) :
    Richly (fun i => x i (k i)) :=
  ⟨legal_fun fun _ _ h => (hx.legal.map h).app (hk.legal.map h),hx.live.2 (fun i => i) IsInternal.id _ hk⟩
example (h : Richly x) {k} (hk : Petit k) :
    Richly (fun i => x i (k i)) := h.eval hk
example (h : Richly x) {E : I → Obj} (hd : Petit D) (he : Petit E)
    (f: ∀ i,E i → D i) (hf: Petit f) :
    Richly (fun i k => x i (f i k)) := by
  refine Richly.tuple he fun J r hr k hk => (h.pull r hr).eval ?_
  have a := hf.pull r hr
  refine ⟨legal_fun fun _ _ l => (a.legal.map l).app (hk.legal.map l),?_⟩
  refine (((he.pull r hr).small.and (hd.pull r hr).small).and (a.small.and hk.small)).mp ?_
  intro i j z
  have d: ∀ {A B C D:Obj} {x:A → B} {y:C → D} {u:A} {v:C},
      A=C → B=D → HEq x y → HEq u v → HEq (x u) (y v) := by
    rintro _ _ _ _ _ _ _ _ rfl rfl e b
    rw [eq_of_heq e,eq_of_heq b]
  exact d (eq_of_heq z.1.1) (eq_of_heq z.1.2) z.2.1 z.2.2
end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.RankCircuits.Rich.Meet
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G: Scale} {κ: HX.Sig G} {C: HX G κ} [C.Wealth] {I: NSA.Obj.{3}}
variable {D: I → NSA.Obj.{0}} [sm: ∀ i,G.Small (D i)]
namespace Zone
variable {A: ∀ i,D i → κ.Wire} {U: ∀ i k,C.Zone (A i k)}
theorem rich_pi (ha: Petit A) (hu: Richly (fun i k => U i k)) :
    Richly (fun i => pi (U i)) := by
  have hd := hu.petit_index
  have l (i): Legal (A i) ∧ Legal (U i) := ⟨ha.legal.app (legal_auto i),hu.legal.app (legal_auto i)⟩
  simp only [pi,if_pos (l _)]
  clear l
  have a : Petit (fun i => Knobs.pi (A i)) := by
    refine ⟨legal_fun fun _ u k =>
      ((Knobs.Coherent.legal_pi.map (hd.legal.map k)).app (plot_proof fun i => κ.arity)).app (ha.legal.map k),
      (hd.small.and ha.small).mp ?_⟩
    intro i j e
    have h : ∀ {a b:NSA.Obj.{0}} {x:a → κ.Wire} {y:b → κ.Wire},
        a=b → HEq x y → HEq (Knobs.pi x) (Knobs.pi y) := by
      rintro _ _ _ _ rfl z
      rw [eq_of_heq z]
    exact h (eq_of_heq e.1) e.2
  refine rich_zone_iff.mpr ⟨a,?_⟩
  change Richly U at hu
  revert U
  obtain ⟨P,r,g,e⟩ := (hd.small.and ha.small).factor
  let T := Σ d:{d:NSA.Obj.{0} // G.Small d}, d.val → κ.Wire
  let z : I → T := fun i => ⟨⟨D i,sm i⟩,A i⟩
  have E: z = fun i => z (r (g i)) := by
    funext i
    have q : ∀ {a b:NSA.Obj.{0}} (ha:G.Small a) (hb:G.Small b)
        {x:a → κ.Wire} {y:b → κ.Wire}, a=b → HEq x y →
        (⟨⟨b,hb⟩,y⟩:T) = ⟨⟨a,ha⟩,x⟩ := by
      rintro _ _ _ _ _ _ rfl k
      rw [eq_of_heq k]
    exact q _ _ (eq_of_heq (e i).1) (e i).2
  let Goal (w:I → T) : Prop :=
    letI h : ∀ i,G.Small (w i).1.val := fun i => (w i).1.property
    ∀ {U:∀ i k,C.Zone ((w i).2 k)},Richly U → C.rplot (fun i => C.piZone (U i))
  change Goal z
  rw [E]
  intro U hu
  apply Wealth.pi (D:=fun p => D (r p)) (a := fun p => A (r p)) g U (isInternal_arr g)
    (hd.pull r (isInternal_arr r)).legal (ha.pull r (isInternal_arr r)).legal
  intro J f hf k hk
  haveI : ∀ j,Testable (D (r (g (f j)))) := fun _ => Scale.Small.testable G _
  have kp : Petit k := hk.petit ((hd.pull _ ((isInternal_arr r).comp ((isInternal_arr g).comp hf))).knotted)
  exact (rich_zone_iff.mp ((hu.pull f hf).eval kp)).2
end Zone
namespace Obj.Sub
theorem pPi {X:∀ i,D i → C.Obj} (hd:Petit D) (hx:Petit X) :
    Petit (fun i => Obj.pi (X i)) := by
  refine ⟨legal_fun fun _ u k => ((Obj.legal_pi.map (hd.legal.map k)).app
    (plot_proof fun i => sm (u i))).app (hx.legal.map k), (hd.small.and hx.small).mp ?_⟩
  intro i j e
  have q : ∀ {a b:NSA.Obj.{0}} [G.Small a] [G.Small b] {x:a → C.Obj} {y:b → C.Obj},
      a=b → HEq x y → HEq (Obj.pi x) (Obj.pi y) := by
    rintro _ _ _ _ _ _ rfl h
    rw [eq_of_heq h]
  exact q (eq_of_heq e.1) e.2
theorem pConst {X:I → C.Obj} (hd:Petit D) (hx:Petit X) :
    Petit (fun i (_:D i) => X i) :=
  ⟨legal_fun fun _ _ k => plot_fun fun _ r _ _ => (hx.legal.map k).reindex r,
   (hd.small.and hx.small).mp fun _ _ e => by rw [eq_of_heq e.1,eq_of_heq e.2]⟩
theorem rich_pi {X: ∀ i,D i → C.Obj} {U: ∀ i k,(X i k).Sub}
    (hx: Petit X) (hu: Richly (fun i k => U i k)) :
    Richly (fun i => pi (U i)) := by
  change Richly U at hu
  have hd := hu.petit_index
  apply rich_hull (pPi hd hx)
  have hw : Petit (fun i k => (X i k).wire) := by
    refine ⟨legal_fun fun _ _ k => plot_fun fun _ r _ u =>
      legal_wire.map (((hx.legal.map k).reindex r).app u),(hd.small.and hx.small).mp ?_⟩
    intro i j e
    have q : ∀ {a b:NSA.Obj.{0}} {x:a → C.Obj} {y:b → C.Obj}, a=b → HEq x y →
        HEq (fun k => (x k).wire) (fun k => (y k).wire) := by
      rintro _ _ _ _ rfl h
      rw [eq_of_heq h]
    exact q (eq_of_heq e.1) e.2
  exact Zone.rich_pi hw (Richly.tuple hd fun _ r w k p => rich_zone ((hu.pull r w).eval p))
theorem rich_meet {X: I → C.Obj} {U: ∀ i,D i → (X i).Sub}
    (hx: Petit X) (hu: Richly (fun i k => U i k)) :
    Richly (fun i => meet (U i)) := by
  change Richly U at hu
  have hd := hu.petit_index
  have t : Petit (fun i => Knobs.diag (D i) (X i).wire) := by
    refine ⟨legal_fun fun _ _ k => ((Knobs.Coherent.legal_diag.map (hd.legal.map k)).app
      (plot_proof fun _ => κ.arity)).app ((wirePetit hx).legal.map k),
      (hd.small.and hx.small).mp ?_⟩
    intro i j e
    rw [eq_of_heq e.1,eq_of_heq e.2]
  simp only [meet,Hom.diag,← Descends.pull_eq_preimage]
  exact Descends.rich_pull (hx:=hx) (hy:=pPi hd (pConst hd hx)) (hf:=t)
    (q:=fun i => Descends.diag (D i) (X i)) (hv:=rich_pi (pConst hd hx) hu)
end Obj.Sub
end OAI.NumberTheory.RankCircuits.HX
end
end

-- OAI.NumberTheory.RankCircuits.Rich.Join
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G: Scale} {κ: HX.Sig G} {C: HX G κ} [C.Wealth] {I: NSA.Obj.{3}}
namespace Obj.Sub
theorem rich_join {D: I → NSA.Obj.{0}} [sm:∀ i,G.Small (D i)]
    {X: I → C.Obj} {U: ∀ i,D i → (X i).Sub}
    (hx: Petit X) (hu: Richly (fun i k => U i k)) :
    Richly (fun i => join (U i)) := by
  change Richly U at hu
  have hd := hu.petit_index
  have l (i): Legal (U i) := hu.legal.app (legal_auto i)
  simp only [join,if_pos (l _)]
  have t : Petit (fun i => Knobs.codiag (D i) (X i).wire) := by
    refine ⟨legal_fun fun _ _ k => ((Knobs.legal_codiag.map (hd.legal.map k)).app
      (plot_proof fun _ => κ.arity)).app ((wirePetit hx).legal.map k),
      (hd.small.and hx.small).mp ?_⟩
    intro i j e
    rw [eq_of_heq e.1,eq_of_heq e.2]
  simp only [Hom.codiag,← Descends.push_eq_image]
  exact Descends.rich_push (hx:=pPi hd (pConst hd hx)) (hy:=hx) (hf:=t)
    (q:=fun i => Descends.codiag (D i) (X i)) (hu:=rich_pi (pConst hd hx) hu)
end Obj.Sub
end OAI.NumberTheory.RankCircuits.HX
end
end

-- OAI.NumberTheory.RankCircuits.Rich.Supply
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w
def RSpace.prod (U V: RSpace): RSpace where
  carrier := U.carrier × V.carrier
  live x := U.live (fun i => (x i).1) ∧ V.live (fun i => (x i).2)
  pull f h hf := ⟨U.pull f h.1 hf,V.pull f h.2 hf⟩
  split p _ l r := ⟨U.split p l.1 r.1,V.split p l.2 r.2⟩
instance {α : Type u} {β : Type v} {U V : RSpace} [RLaw α U] [RLaw β V] :
    RLaw (α × β) (U.prod V) :=
  ⟨fun x => (RLaw.mark x.1,RLaw.mark x.2)⟩
section
variable {I: Obj.{3}}
    {α: I → Type u} {β: I → Type v}
    {S: Space} [∀ i,Law (α i) S] {T: Space} [∀ i,Law (β i) T]
    {U: RSpace} [∀ i,RLaw (α i) U] {V: RSpace} [∀ i,RLaw (β i) V]
theorem Richly.pair {a: ∀ i,α i} {b: ∀ i,β i} (ha: Richly a) (hb: Richly b) :
    Richly (fun i => (a i,b i)) := ⟨legal_fun fun _ _ h => ⟨ha.legal.map h,hb.legal.map h⟩,ha.live,hb.live⟩
variable {x: ∀ i,α i × β i}
theorem Richly.fst (hx: Richly x): Richly (fun i => (x i).1) :=
  ⟨legal_fun fun _ _ h => (hx.legal.map h).1,hx.live.1⟩
theorem Richly.snd (hx: Richly x): Richly (fun i => (x i).2) :=
  ⟨legal_fun fun _ _ h => (hx.legal.map h).2,hx.live.2⟩
end
variable {I: Obj}
    {α: I → Type u} {β: I → Type v}
    {S: Space} [∀ i,Law (α i) S] {T: Space} [∀ i,Law (β i) T]
    {U: RSpace} [∀ i,RLaw (α i) U] {V: RSpace} [∀ i,RLaw (β i) V]
theorem TokenRack.legal_get (a: TokenRack α): Legal a.get := by
  refine legal_fun fun P r hr => plot_fun fun P r0 t ht => ?_
  have hr := hr |>.reindex r0
  let r := fun j => r (r0 (j))
  exact plot_iff_legal.mpr (a.rich _ _ hr.internal ht.internal).legal
theorem Stocked.nonempty (s: Stocked α) (i: I): Nonempty (α i) :=
  let ⟨a⟩ := s; a.ne.map (a.get i)
theorem Stocked.of_probe [Testable I] (h: ∀ (P: Probe) (r: Arr P I),
    Stocked (fun i => α (r i))): Stocked α := by
  obtain ⟨P,r,s,e⟩ := Testable.exists_retract (A := I)
  exact Eq.mp (congrArg (fun g: I → I => Stocked (fun i => α (g i))) (funext e))
    ((h P r).pull s (isInternal_arr s))
def SendsRich (f: ∀ i,α i → β i) :=
  ∀ (J: Obj.{3}) (r: J → I),IsInternal r → ∀ x: ∀ j,α (r j),Richly x →
    Richly (fun j => f (r j) (x j))
def TokenRack.image (a: TokenRack α) (f: ∀ i,α i → β i) (hf: SendsRich f)
    (s: ∀ i,Function.Surjective (f i)): TokenRack β where
  T := a.T
  ne := a.ne
  get i t := f i (a.get i t)
  rich _ _ hr ht := hf _ _ hr _ (a.rich _ _ hr ht)
  surj i := (s i).comp (a.surj i)
theorem Stocked.image (a: Stocked α) (f: ∀ i,α i → β i) (hf: SendsRich f)
    (s: ∀ i,Function.Surjective (f i)): Stocked β :=
  Nonempty.map (fun t => t.image f hf s) a
theorem Minted.image (a: Minted α) (f: ∀ i,α i → β i) (hf: SendsRich f)
    (s: ∀ i,Function.Surjective (f i))
    (l: ∀ (J: Obj.{3}) (r: J → I),IsInternal r → ∀ y: ∀ j,β (r j),Richly y →
      ∃ x: ∀ j,α (r j),Richly x ∧ y = fun j => f (r j) (x j)) :
    Minted β := by
  obtain ⟨t⟩ := a
  refine ⟨t.image f hf s,?_⟩
  intro J r y hr hy
  obtain ⟨x,hx,rfl⟩ := l J r hr y hy
  obtain ⟨_,h,rfl⟩ := t.lift _ _ hr hx
  exact ⟨_,h,rfl⟩
theorem Minted.retract (a: Minted α) (f: ∀ i,α i → β i) (g: ∀ i,β i → α i)
    (hf: SendsRich f) (hg: SendsRich g) (e: ∀ i y,f i (g i y) = y): Minted β :=
  a.image f hf (fun i y => ⟨_,e i y⟩)
    fun _ _ hr _ hy => ⟨_,hg _ _ hr _ hy,funext fun _ => (e _ _).symm⟩
def TokenRack.prod (a: TokenRack α) (b: TokenRack β): TokenRack (fun i => α i × β i) where
  T := ProdObj a.T b.T
  ne := ⟨ipair a.ne.some b.ne.some⟩
  get i t := (a.get i (ifst t),b.get i (isnd t))
  rich := by
    intro J r t hr ht
    exact Richly.pair (a.rich r (fun j => ifst (t j)) hr (first_internal.comp ht)) (b.rich r (fun j => isnd (t j)) hr (second_internal.comp ht))
  surj := by
    rintro i ⟨x,y⟩
    obtain ⟨t,rfl⟩ := a.surj i x
    obtain ⟨s,rfl⟩ := b.surj i y
    exact ⟨ipair t s,by simp⟩
theorem Stocked.prod (a: Stocked α) (b: Stocked β): Stocked (fun i => α i × β i) :=
  let ⟨a⟩ := a; let ⟨b⟩ := b; ⟨a.prod b⟩
theorem Minted.prod (a: Minted α) (b: Minted β): Minted (fun i => α i × β i) := by
  obtain ⟨a⟩ := a; obtain ⟨b⟩ := b
  refine ⟨a.prod b.toTokenRack,?_⟩
  intro J r x hr hx
  obtain ⟨s,hs,es⟩ := a.lift _ _ hr hx.fst
  obtain ⟨t,ht,et⟩ := b.lift _ _ hr hx.snd
  refine ⟨fun j => ipair (s j) (t j),?_,?_⟩
  · change IsInternal (fun j => ipair (s j) (t j)); obtain ⟨u,rfl⟩ := hs; obtain ⟨v,rfl⟩ := ht; exact pair_internal u v
  · exact funext fun j => by simp [TokenRack.prod,←congrFun es j,←congrFun et j]
end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.RankCircuits.Rich.Glue
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w
theorem reunite {I: Obj} (A: I → Sort u) (p: IPred I)
    (l: ∀ i: ISub p,A (ival i))
    (r: ∀ i: ISub (otherSide p),A (ival i)) :
    ∃ x: ∀ i,A i,
      (fun i => x (ival i)) = l ∧ (fun i => x (ival i)) = r := by
  classical
  have back (p: IPred I) (l: ∀ i: ISub p,A (ival i)) :
      ∃ y: ∀ i,i ∈ p → A i,∀ j h,y (ival j) h = l j := by
    refine ⟨fun i h => (ival_isub i h) ▸ l (isub i h),fun j h => ?_⟩
    have e: isub _ h = j:= by apply ival_inj; simp [ival_isub]
    refine eq_of_heq ((eqRec_heq _ _).trans ?_)
    rw [e]
  obtain ⟨y,ey⟩ := back p l
  obtain ⟨z,ez⟩ := back _ r
  refine ⟨fun i => if h: i ∈ p then y i h else z i (mem_other.mpr h),
    funext fun i => ?_,funext fun i => ?_⟩
  · have h: ival i ∈ p := ival_mem i
    simp only [dif_pos h,ey]
  · have h: ival i ∉ p := mem_other.mp (ival_mem i)
    simp only [dif_neg h,ez]
theorem ival_cover {I: Obj} {R: I → Prop} (p: IPred I)
    (l: ∀ i: ISub p,R (ival i))
    (r: ∀ i: ISub (otherSide p),R (ival i)) :
    ∀ i,R i := by
  intro i
  by_cases h: i ∈ p
  · rw [←ival_isub _ h]; apply l
  · rw [←ival_isub _ (mem_other.mpr h)]; apply r
end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.RankCircuits.Rich.Flag
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth NSA.Transfer
variable {G: Scale} {κ: HX.Sig G} {C: HX G κ} {I: NSA.Obj.{3}}
variable {v: I → C.Obj} {x y: ∀ i,(v i).Flag}
def rspace (C: HX G κ): RSpace where
  carrier := Σ V: C.Obj,V.Flag
  live z := Petit (fun i => (z i).1) ∧ Richly (fun i => (z i).2.cut) ∧
    ∃ s,Petit s ∧ ∀ i,(z i).2.On (s i)
  pull f h hf :=
    let ⟨ha,hx,s,hs,e⟩ := h
    ⟨ha.pull f hf,hx.pull f hf,_,hs.pull f hf,fun i => e _⟩
  split p z l r := by
    obtain ⟨a,c,s,hs,es⟩ := l; obtain ⟨b,d,t,ht,et⟩ := r
    obtain ⟨_,rfl,rfl⟩ := reunite (fun _ => Grain G) p s t
    exact ⟨.split p a b,.split p c d,_,.split p hs ht,ival_cover p es et⟩
set_option synthInstance.maxSize 2048 in
instance {V : C.Obj} : RLaw V.Flag (rspace C) := ⟨fun x => ⟨_,x⟩⟩
theorem petit_ambient (h: Richly x): Petit v := h.live.1
theorem rich_cut (h: Richly x): Richly (fun i => (x i).cut) :=
  h.live.2.1
theorem rich_cut_apply {t} (h: Richly x) (ht: Petit t) :
    Richly (fun i => (x i).cut (t i)) := (rich_cut h).eval ht
theorem petit_grain (h: Richly x) :
    ∃ s,Petit s ∧ ∀ i,(x i).On (s i) := h.live.2.2
theorem rich_of (s: I → Grain G) (on: ∀ i,(x i).On (s i))
    (hx: Richly (fun i t => (x i).cut t))
    (hv: Petit v:= by assumption) (hs: Petit s:= by assumption) :
    Richly x := by
  change Richly (fun i => (x i).cut) at hx
  refine ⟨legal_fun fun P r hr => ?_,hv,hx,s,hs,on⟩
  exact plot_of _ (fun i => on (r i)) (hx.legal.map hr) (hs.pull _ hr.internal).legal
theorem rich_make {s: I → Grain G} {f: ∀ i,(fixed ℝ) → (v i).Sub}
    {h: ∀ i,Grained (f i) (s i)} {l: ∀ i,Legal (f i)}
    (hv: Petit v) (hs: Petit s) (hf: Richly (fun i t => f i t)) :
    Richly (fun i => make (s i) (f i) (h i) (l i)) :=
  rich_of s (fun i => h i) hf hv hs
theorem petit_real : Petit (fun _ : I => fixed ℝ) :=
  Petit.of_knotted (Knotted.const _) (legalK _)
theorem petit_union {a b : I → Grain G} (ha : Petit a) (hb : Petit b) :
    Petit (fun i => a i ∪ b i) :=
  ⟨legal_bin Grain.legal_union ha.legal hb.legal,(ha.small.and hb.small).mp
    fun _ _ e => by rw [eq_of_heq e.1,eq_of_heq e.2]⟩
theorem petit_single {a : I → fixed ℝ} (ha : Petit a) (m : ∀ i,G.Mod (a i)) :
    Petit (fun i => Grain.single (a i) (m i)) := by
  refine ⟨legal_fun fun _ u k => (Grain.legal_single.map (ha.legal.map k)).app
    (plot_proof fun i => m (u i)),ha.small.mp ?_⟩
  intro i j e
  exact (show ∀ {a b : fixed ℝ} (ma : G.Mod a) (mb : G.Mod b), a = b →
    HEq (Grain.single a ma) (Grain.single b mb) by rintro _ _ _ _ rfl; rfl) _ _ (eq_of_heq e)
theorem rich_petit [C.Wealth] (hv: Petit v) (hx: Petit x) :
    Richly x := by
  obtain ⟨P,r,f,e⟩ := (hv.small.and hx.small).factor
  have E: (fun i => (⟨v i,x i⟩: Σ a: C.Obj,a.Flag)) = (fun i => ⟨v (r (f i)),x (r (f i))⟩) :=
    funext fun i => Sigma.ext (eq_of_heq (e i).1).symm (e i).2.symm
  change (fun z: I → Σ a: C.Obj,a.Flag => Richly (fun i => (z i).2)) (fun i => ⟨v i,x i⟩)
  rw [E]
  obtain ⟨s,ls,h⟩ := ((legal_iff _).mp (hx.pull r (isInternal_arr r)).legal).2
  refine rich_of _ (fun i => h (f i)) ?_ (hv.pull _ ((isInternal_arr r).comp (isInternal_arr f))) (ls.petit.pull f (isInternal_arr f))
  apply Richly.tuple
  · exact petit_real
  intro J u hu k hk
  have j := (isInternal_arr r).comp ((isInternal_arr f).comp hu)
  have a := hv.pull _ j
  have b := hx.pull _ j
  apply Sub.rich_petit a
  refine ⟨legal_fun fun _ _ w =>
    ((legal_cut.map (a.legal.map w)).app (b.legal.map w)).app (hk.legal.map w),
    (a.small.and (b.small.and hk.small)).mp ?_⟩
  intro i l d
  have h : ∀ {U V : C.Obj} {x : U.Flag} {y : V.Flag} {s t : fixed ℝ},
      U = V → HEq x y → s = t → HEq (x.cut s) (y.cut t) := by
    rintro _ _ _ _ _ _ rfl q rfl
    rw [eq_of_heq q]
  exact h (eq_of_heq d.1) d.2.1 (eq_of_heq d.2.2)
theorem petit_common (hx: Richly x) (hy: Richly y) :
    ∃ s,Petit s ∧ (∀ i,(x i).On (s i)) ∧ (∀ i,(y i).On (s i)) := by
  obtain ⟨s,hs,a⟩ := petit_grain hx
  obtain ⟨t,ht,b⟩ := petit_grain hy
  exact ⟨fun i => s i ∪ t i,petit_union hs ht,fun i => (a i).mono Grain.subset_union_left,
    fun i => (b i).mono Grain.subset_union_right⟩
theorem rich_boxes (hx: Richly x): ∃ b,G.Mod b ∧ 0 ≤ b ∧ ∀ i,(x i).box b := by
  obtain ⟨s,hs,h⟩ := petit_grain hx
  obtain ⟨P,r,s,l,rfl⟩ := hs.factor
  obtain ⟨b,m,p,k⟩ := Legal.exists_mod_bound (f := fun i => max (-(s i).lo) (s i).hi)
    (legal_fun fun _ _ e => Lift.plot_map₂ (fun a b : ℝ => max a b)
      (Lift.plot_map (fun a : ℝ => -a) (Grain.legal_lo.map (l.map e)))
      (Grain.legal_hi.map (l.map e))) (fun i => (s i).lo_mod.neg.max (s i).hi_mod)
  exact ⟨b,m,p,fun i => (h i).box.mono (le_of_abs_le (k _))⟩
end OAI.NumberTheory.RankCircuits.HX.Obj.Flag
end
end

-- OAI.NumberTheory.RankCircuits.Rich.Zip
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth NSA.Transfer
variable {G: Scale} {κ: HX.Sig G} {C: HX G κ} {I: NSA.Obj.{3}}
variable {v: I → C.Obj} {x y: ∀ i,(v i).Flag}
variable {κ': HX.Sig G} {D: HX G κ'} {w: I → D.Obj}
    {κ'': HX.Sig G} {E: HX G κ''} {u: I → E.Obj}
theorem rich_zip {z: ∀ i,(w i).Flag}
    {f: ∀ i,(v i).Sub → (w i).Sub → (u i).Sub}
    {h: ∀ i,ZipOK (f i)} {l: ∀ i,Legal (f i)}
    (hu: Petit u) (hx: Richly x) (hz: Richly z)
    (hf: ∀ (J: NSA.Obj.{3}) (r: J → I),IsInternal r →
      ∀ a b,Richly a → Richly b → Richly (fun j => f (r j) (a j) (b j))) :
    Richly (fun i => zip (x i) (z i) (f i) (h i) (l i)) := by
  obtain ⟨s,hs,a⟩ := petit_grain hx
  obtain ⟨t,ht,b⟩ := petit_grain hz
  refine rich_of (fun i => s i ∪ t i) (fun i => .zip
    ((a i).mono Grain.subset_union_left) ((b i).mono Grain.subset_union_right)) ?_ hu (petit_union hs ht)
  simp only [cut_zip]
  apply Richly.tuple
  · exact petit_real
  intro J r hr t ht
  exact hf _ r hr _ _ (rich_cut_apply (hx.pull r hr) ht) (rich_cut_apply (hz.pull r hr) ht)
theorem rich_map {f: ∀ i,CutMap (v i) (w i)}
    (hw: Petit w) (hf: SendsRich (fun i => (f i).toFun)) (hx: Richly x) :
    Richly (fun i => (f i).map (x i)):= by
  unfold CutMap.map
  exact rich_zip hw hx hx fun _ r hr _ _ ha _ => hf _ r hr _ ha
theorem petit_lt {a b : I → fixed ℝ} (ha : Petit a) (hb : Petit b) :
    IsPredicate (fun i => a i < b i) :=
  Petit.predicate ⟨legal_fun fun _ _ h =>
    legal_truth.map (Lift.plot_map₂ (fun x y : ℝ => x < y) (ha.legal.map h) (hb.legal.map h)),
    (ha.small.and hb.small).mp fun _ _ z => by rw [eq_of_heq z.1,eq_of_heq z.2]⟩
theorem petit_le {a b : I → fixed ℝ} (ha : Petit a) (hb : Petit b) :
    IsPredicate (fun i => a i ≤ b i) :=
  Petit.predicate ⟨legal_fun fun _ _ h =>
    legal_truth.map (Lift.plot_map₂ (fun x y : ℝ => x ≤ y) (ha.legal.map h) (hb.legal.map h)),
    (ha.small.and hb.small).mp fun _ _ z => by rw [eq_of_heq z.1,eq_of_heq z.2]⟩
set_option maxHeartbeats 450000 in
private theorem boxContents [D.Wealth] {a b : I → fixed ℝ} {f: ∀ i,(v i).Sub → (w i).Sub}
    (hw: Petit w) (hx: Richly x) (ha: Petit a) (hb: Petit b) (hf: SendsRich f) :
    Richly (fun i (t : fixed ℝ) => if b i < t then (⊥ : (w i).Sub)
      else if t ≤ a i then ⊤ else f i ((x i).cut t)) := by
  apply Richly.tuple
  · exact petit_real
  intro J r hr t ht
  have d := hw.pull r hr
  have c := rich_cut_apply (hx.pull r hr) ht
  have u := hf J r hr (fun j => (x (r j)).cut (t j)) c
  have e := Richly.ifRule (α:=fun i => (w (r i)).Sub) (fun i => t i ≤ a (r i)) _ _
    (petit_le ht (ha.pull r hr)) (Sub.richTop d) u
  exact Richly.ifRule (α:=fun i => (w (r i)).Sub) (fun i => b (r i) < t i) _ _
    (petit_lt (hb.pull r hr) ht) (Sub.richBot d) e
set_option maxHeartbeats 450000 in
theorem rich_boxMap [D.Wealth] {a b : I → fixed ℝ} {f: ∀ i,(v i).Sub → (w i).Sub}
    {m: ∀ i,Monotone (f i)} {l: ∀ i,Legal (f i)}
    {ma: ∀ i,G.Mod (a i)} {mb: ∀ i,G.Mod (b i)}
    (hw: Petit w) (hx: Richly x) (ha: Petit a) (hb: Petit b) (hf: SendsRich f) :
    Richly (fun i => (x i).boxMap (f i) (a i) (b i) (m i) (l i) (ma i) (mb i)) := by
  obtain ⟨s,hs,h⟩ := petit_grain hx
  let z i := s i ∪ (Grain.single _ (ma i) ∪ Grain.single _ (mb i))
  have lz : Petit z := petit_union hs (petit_union (petit_single ha ma) (petit_single hb mb))
  have on (i : I) : ((x i).boxMap (f i) (a i) (b i) (m i) (l i) (ma i) (mb i)).On (z i) := by
    have d : (x i).On (z i) := (h i).mono Grain.subset_union_left
    exact d.boxMap (a:=a i) (b:=b i) (by simp [z]) (by simp [z])
  exact rich_of (v:=w) (x:=fun i => (x i).boxMap (f i) (a i) (b i) (m i) (l i) (ma i) (mb i))
    z on (boxContents (f:=f) hw hx ha hb hf) hw lz
variable [C.Wealth]
theorem rich_inf (hx: Richly x) (hy: Richly y) :
    Richly (fun i => x i ⊓ y i) := by
  obtain ⟨s,hs,a,b⟩ := petit_common hx hy
  have := petit_ambient hx
  refine rich_of s (fun i => (a i).inf (b i)) ?_
  simp only [cut_inf]
  apply Richly.tuple
  · exact (rich_cut hx).petit_index
  exact fun _ r hr _ ht => Sub.rich_inf (rich_cut_apply (hx.pull r hr) ht) (rich_cut_apply (hy.pull r hr) ht)
theorem rich_sup (hx: Richly x) (hy: Richly y) :
    Richly (fun i => x i ⊔ y i) := by
  obtain ⟨s,hs,a,b⟩ := petit_common hx hy
  have := petit_ambient hx
  refine rich_of s (fun i => (a i).sup (b i)) ?_
  simp only [cut_sup]
  apply Richly.tuple
  · exact (rich_cut hx).petit_index
  exact fun _ r hr _ ht => Sub.rich_sup (rich_cut_apply (hx.pull r hr) ht) (rich_cut_apply (hy.pull r hr) ht)
theorem rich_flag {p: ∀ i,(v i).Sub} (hv: Petit v) (hp: Richly p) :
    Richly (fun i => (p i).flag):= by
  have z : Petit (fun _ : I => (0 : fixed ℝ)) := Petit.of_knotted (Knotted.const _) (legalK _)
  have o : Petit (fun _ : I => (1 : fixed ℝ)) := Petit.of_knotted (Knotted.const _) (legalK _)
  refine rich_of (fun _ => Grain.single _ G.mod_zero ∪ Grain.single _ G.mod_one)
    (fun i => (p i).flag_on (by simp) (by simp)) ?_ hv
    (petit_union (petit_single z (fun _ => G.mod_zero)) (petit_single o (fun _ => G.mod_one)))
  simp only [Sub.cut_flag]
  refine Richly.tuple petit_real fun J r hr t ht => ?_
  have a := hv.pull r hr
  exact Richly.ifRule _ _ _ (petit_lt (o.pull r hr) ht) (Sub.richBot a)
    (Richly.ifRule _ _ _ (petit_le ht (z.pull r hr)) (Sub.richTop a) (hp.pull r hr))
end OAI.NumberTheory.RankCircuits.HX.Obj.Flag
end
end

-- OAI.NumberTheory.RankCircuits.Rich.Cone
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth NSA.Transfer
variable {G: Scale} {κ: HX.Sig G} {C: HX G κ} [C.Wealth] {I: NSA.Obj.{3}}
variable {v: I → C.Obj} {x y: ∀ i,(v i).Flag}
open Rect
theorem pVal {D:I → NSA.Obj} {f:∀ i,D i → fixed ℝ} {k:∀ i,D i}
    (a:Petit D) (b:Petit f) (c:Petit k): Petit (fun i => f i (k i)) := by
  refine ⟨legal_fun fun _ _ q => (b.legal.map q).app (c.legal.map q),
    (a.small.and (b.small.and c.small)).mp ?_⟩
  intro i j e
  have h : ∀ {a b:NSA.Obj} {f:a → fixed ℝ} {g:b → fixed ℝ} {x:a} {y:b},
      a=b → HEq f g → HEq x y → HEq (f x) (g y) := by
    rintro _ _ _ _ _ _ rfl l r
    rw [eq_of_heq l,eq_of_heq r]
  exact h (eq_of_heq e.1) e.2.1 e.2.2
set_option maxHeartbeats 600000 in
theorem rich_span {D: I → NSA.Obj.{0}} [sm:∀ i,G.Small (D i)]
    [ne:∀ i,Nonempty (D i)] {w: ∀ i,D i → (fixed ℝ)} {u: ∀ i,D i → (v i).Sub}
    {m: ∀ i k,G.Mod (w i k)} {g: ∀ i,Sub.join (u i) = ⊤}
    {lw: ∀ i,Legal (w i)} {lu: ∀ i,Legal (u i)}
    (hv: Petit v) (hw: Petit w) (hu: Richly (fun i k => u i k)) :
    Richly (fun i => span (w i) (u i) (m i) (g i) (lw i) (lu i)) := by
  change Richly u at hu
  have hd := hu.petit_index
  have p : Petit (fun i => Grain.image (w i) (m i) (lw i)) := by
    refine ⟨legal_fun fun _ t z =>
      (((((Grain.legal_image.map (hd.legal.map z)).app (plot_proof fun i => sm (t i))).app (plot_proof fun i => ne (t i))).app
        (hw.legal.map z)).app (plot_proof fun i => m (t i))).app (plot_proof fun i => lw (t i)),(hd.small.and hw.small).mp ?_⟩
    intro i j e
    have h : ∀ {a b:NSA.Obj.{0}} [G.Small a] [G.Small b] [Nonempty a] [Nonempty b]
        {f:a → fixed ℝ} {k:b → fixed ℝ} {l r d q},a=b → HEq f k →
        HEq (Grain.image (G:=G) f l d) (Grain.image (G:=G) k r q) := by
      rintro _ _ _ _ _ _ _ _ _ _ _ _ rfl z
      cases eq_of_heq z
      rfl
    exact h (eq_of_heq e.1) e.2
  unfold span spanCuts
  refine rich_make hv p (Richly.tuple petit_real ?_)
  intro J r hr t ht
  refine Sub.rich_join (hv.pull r hr) (Richly.tuple (hd.pull r hr) ?_)
  intro K s hs k hk
  have a := hr.comp hs
  exact Richly.ifRule _ _ _ (petit_le (ht.pull s hs) (pVal (hd.pull _ a) (hw.pull _ a) hk))
    ((hu.pull _ a).eval hk) (Sub.richBot (hv.pull _ a))
set_option maxHeartbeats 600000 in
theorem rich_combine {f: I → (fixed ℝ) → (fixed ℝ) → (fixed ℝ)} {h: ∀ i,CanCombine G (f i)}
    (hx: Richly x) (hy: Richly y) (hf: Petit f) :
    Richly (fun i => (x i).combine (y i) (f i) (h i)) := by
  obtain ⟨s,ls,a,b⟩ := petit_common hx hy
  rw [funext fun i => combine_eq (h i) (a i) (b i)]
  have d : Petit (fun i => grid (s i) (s i)) :=
    ⟨legal_fun fun _ _ k => plot_grid (ls.legal.map k) (ls.legal.map k),
      ls.small.mp fun _ _ e => by rw [eq_of_heq e]⟩
  have l : Petit (fun i (p:grid (s i) (s i)) => f i (Rect.x p) (Rect.y p)) := by
    refine ⟨legal_fun fun _ _ u => plot_fun fun _ q _ hp => ?_,(ls.small.and hf.small).mp ?_⟩
    · have z:= (ls.legal.map u).reindex q
      have a := plot_x z z hp
      have b := plot_y z z hp
      exact (((hf.legal.map u).reindex q).app a).app b
    · intro i j e
      rw [eq_of_heq e.1,eq_of_heq e.2]
  unfold combineVia
  refine rich_span (petit_ambient hx) l (Richly.tuple d ?_)
  intro J r hr k hk
  have z := ls.pull r hr
  have e : OnKernel (fun i j => HEq (Rect.x (k i)) (Rect.x (k j)) ∧ HEq (Rect.y (k i)) (Rect.y (k j))) := by
    refine (z.small.and hk.small).mp ?_
    intro i j a
    have u : ∀ {s t:Grain G} {p:grid s s} {q:grid t t},s=t → HEq p q →
        HEq (Rect.x p) (Rect.x q) ∧ HEq (Rect.y p) (Rect.y q) := by
      rintro _ _ _ _ rfl h
      rw [eq_of_heq h]; exact ⟨.refl _,.refl _⟩
    exact u (eq_of_heq a.1) a.2
  exact Sub.rich_inf (rich_cut_apply (hx.pull r hr)
    ⟨legal_fun fun _ _ u => plot_x (z.legal.map u) (z.legal.map u) (hk.legal.map u),
      e.mp fun _ _ q => q.1⟩)
    (rich_cut_apply (hy.pull r hr) ⟨legal_fun fun _ _ u =>
      plot_y (z.legal.map u) (z.legal.map u) (hk.legal.map u),e.mp fun _ _ q => q.2⟩)
theorem rich_add (hx: Richly x) (hy: Richly y) :
    Richly (fun i => x i + y i) :=
  rich_combine hx hy ⟨legal_fun fun _ _ _ => plot_fun fun _ _ _ a => plot_fun fun _ q _ b => Lift.plot_map₂ (fun x y : ℝ => x + y) (a.reindex q) b,Knotted.const _⟩
theorem rich_rescore {f: I → (fixed ℝ) → (fixed ℝ)} {m: ∀ i,Monotone (f i)}
    {b: ∀ i ⦃x⦄,G.Mod x → G.Mod (f i x)} {l: ∀ i,Legal (f i)}
    (hx: Richly x) (hf: Petit f) :
    Richly (fun i => (x i).rescore (f i) (m i) (b i) (l i)):= by
  unfold rescore
  apply rich_combine hx hx
  exact ⟨legal_fun fun _ _ z => plot_fun fun _ r _ a => plot_fun fun _ q _ _ =>
    (((hf.legal.map z).reindex r).app a).reindex q,hf.small.mp fun _ _ e => by rw [eq_of_heq e]⟩
variable {a b: I → (fixed ℝ)} {ma: ∀ i,G.Mod (a i)} {mb: ∀ i,G.Mod (b i)}
theorem rich_shift (hx: Richly x) (ha: Petit a) :
    Richly (fun i => (x i).shift (a i) (ma i)):= by
  unfold shift
  apply rich_rescore hx
  exact ⟨legal_fun fun _ _ z => plot_fun fun _ r _ x =>
    Lift.plot_map₂ (· + ·:ℝ → ℝ → ℝ) x ((ha.legal.map z).reindex r),
    ha.small.mp fun _ _ e => by rw [eq_of_heq e]⟩
theorem rich_scale (hx: Richly x) (ha: Petit a) :
    Richly (fun i => (x i).scale (a i) (ma i)):= by
  unfold scale
  apply rich_rescore hx
  exact ⟨legal_fun fun _ _ z => plot_fun fun _ r _ x =>
    Lift.plot_map₂ (· * ·:ℝ → ℝ → ℝ) (Lift.plot_map₂ (max:ℝ → ℝ → ℝ)
      ((ha.legal.map z).reindex r) (legal_auto 0 _)) x,
    ha.small.mp fun _ _ e => by rw [eq_of_heq e]⟩
theorem rich_seg (hx: Richly x) (hy: Richly y) (ha: Petit a) :
    Richly (fun i => (x i).seg (y i) (a i)):= by
  have p : Petit (fun i => min (max (a i) 0) 1) :=
    ⟨legalR₂ min (legalR₂ max ha.legal (legalK _)) (legalK _),
      ha.small.mp fun _ _ e => by rw [eq_of_heq e]⟩
  unfold seg
  exact rich_add (rich_scale hx ⟨legalR₂ (· - ·) (legalK _) p.legal,
    ha.small.mp fun _ _ e => by rw [eq_of_heq e]⟩) (rich_scale hy p)
theorem pConstFlag (hv:Petit v) (ha:Petit a) (m:∀ i,G.Mod (a i)) :
    Petit (fun i => (v i).const (a i) (m i)) := by
  refine ⟨legal_fun fun _ u k => ((Obj.legal_const.map (hv.legal.map k)).app
    (ha.legal.map k)).app (plot_proof fun i => m (u i)),(hv.small.and ha.small).mp ?_⟩
  intro i j e
  have h : ∀ {x y:C.Obj} {a b:fixed ℝ} (m:G.Mod a) (n:G.Mod b),x=y → a=b →
    HEq (x.const a m) (y.const b n) := by rintro _ _ _ _ _ _ rfl rfl; rfl
  exact h _ _ (eq_of_heq e.1) (eq_of_heq e.2)
theorem rich_clamp (hx: Richly x) (ha: Petit a) (hb: Petit b) :
    Richly (fun i => (x i).clamp (a i) (b i) (ma i) (mb i)) := by
  have z := petit_ambient hx
  exact rich_inf (rich_sup hx (rich_petit z (pConstFlag z ha ma))) (rich_petit z (pConstFlag z hb mb))
theorem rich_clip (hx: Richly x) (ha: Petit a) :
    Richly (fun i => (x i).clip (a i) (ma i)):= by
  unfold clip
  exact rich_clamp hx ⟨legal_fun fun _ _ z => Lift.plot_map (Neg.neg:ℝ → ℝ) (ha.legal.map z),
    ha.small.mp fun _ _ e => by rw [eq_of_heq e]⟩ ha
end OAI.NumberTheory.RankCircuits.HX.Obj.Flag
end
end
