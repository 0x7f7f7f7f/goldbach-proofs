import Conjectures.Bsd.ClosureErVerbatimHxArchiveW28Reserve.V018

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2. -/

-- OAI.NumberTheory.RankCircuits.Dynamo.Weights
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Dynamo
open NSA Growth Tally
open NSA.Transfer
inductive Pin | a | b | c
deriving DecidableEq,Inhabited
instance : Law Pin (internalSpace Dyn.{0}):= Law.pull std
instance : AllLegal Pin:= ⟨fun p=>legal_all (std p)⟩
def Pin.hyp (p:Pin):Hy Pin:= std p
theorem legal_std_pin:Legal Pin.hyp:= legal_fun fun _ _ h=>h
theorem legal_eq_pin:Legal (fun p q:Pin=>p= q):=by
  have : Legal (fun p q : Pin => p.hyp = q.hyp) :=
    legal_fun fun I p hp => plot_fun fun J r q hq =>
    ((legal_internal_eq.map (legal_auto (fixed Pin) J)).app (legal_std_pin.map (hp.reindex r))).app (legal_std_pin.map hq)
  simpa only [Pin.hyp,std_inj] using this
variable {α:Type*} {S:Space} [Law α S]
@[simp] def triple (x y z:α):Pin→ α
  | .a=>x
  | .b=>y
  | .c=>z
theorem legal_triple:Legal (triple (α:= α)):=by
  rw [show triple (α:=α)= fun x y z p=>if p= .a then x else if p= .b then y else z from by
    funext x y z p; cases p <;> rfl]
  refine legal_fun fun _ x hx => plot_fun fun _ r y hy => plot_fun fun _ s z hz => plot_fun fun J t p hp => ?_
  exact plot_ite ((legal_eq_pin.map hp).app (legal_auto Pin.a J)) (((hx.reindex r).reindex s).reindex t)
    (plot_ite ((legal_eq_pin.map hp).app (legal_auto Pin.b J)) ((hy.reindex s).reindex t) (hz.reindex t))
instance [AllLegal α] : AllLegal (Pin→ α):=by
  constructor; intro f
  rw [show f= triple (f .a) (f .b) (f .c) from funext (fun p=>by cases p <;> rfl)]
  exact ((legal_triple.app (legal_auto _)).app (legal_auto _)).app (legal_auto _)
structure Distribution where
  a:ℝ
  b:ℝ
  c:ℝ
  spec:0≤ a ∧ 0≤ b ∧ 0≤ c ∧ a+b+c= 1
def Distribution.avg (w:Distribution) (x y z:ℝ):= w.a*x + w.b*y + w.c*z
abbrev Weights:= Hy Distribution
namespace Weights
def a (w:Weights):(fixed ℝ):= Lift.map Distribution.a w
def b (w:Weights):(fixed ℝ):= Lift.map Distribution.b w
def c (w:Weights):(fixed ℝ):= Lift.map Distribution.c w
def make (a b c:(fixed ℝ)) (h:0≤ a ∧ 0≤ b ∧ 0≤ c ∧ a+b+c= 1):Weights :=
  Lift.map₂ (fun (p:ℝ × ℝ) (v:ℝ) =>
      if t:0≤ p.1 ∧ 0≤ p.2 ∧ 0≤ v ∧ p.1+p.2+v= 1 then
        (⟨p.1,p.2,v,t⟩: Distribution)
      else ⟨1,0,0,by norm_num⟩) (Lift.map₂ Prod.mk a b) c
private theorem components (x y z:(fixed ℝ)) (h:0≤ x ∧ 0≤ y ∧ 0≤ z ∧ x+y+z=1) :
    (make x y z h).a= x ∧ (make x y z h).b= y ∧ (make x y z h).c= z:=by
  obtain ⟨j,u,v,hx,hy⟩ := pair_rep_hy x y
  obtain ⟨r,t,hz⟩ := (rep_std j ℝ).exists_rep z
  have hx:= hx.reidx r
  have hy:= hy.reidx r
  let f (p : ℝ × ℝ) (v : ℝ) := if t : 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 0 ≤ v ∧ p.1+p.2+v = 1 then
      (⟨p.1,p.2,v,t⟩ : Distribution) else ⟨1,0,0,by norm_num⟩
  have w := Lift.rep_map₂ f (Lift.rep_map₂ Prod.mk hx hy) hz
  have h0 := (ple (pz _) hx).mp h.1
  have h1 := (ple (pz _) hy).mp h.2.1
  have h2 := (ple (pz _) hz).mp h.2.2.1
  have h3 := ((pa (pa hx hy) hz).eq_iff (po _)).mp h.2.2.2
  refine ⟨((Lift.rep_map Distribution.a w).eq_iff hx).mpr ?_,
    ((Lift.rep_map Distribution.b w).eq_iff hy).mpr ?_,
    ((Lift.rep_map Distribution.c w).eq_iff hz).mpr ?_⟩ <;>
    filter_upwards [h0,h1,h2,h3] with i a0 b0 c0 e <;> simp [f,a0,b0,c0,e]
@[simp] theorem a_make (x y z:(fixed ℝ)) (h):(make x y z h).a= x:= (components x y z h).1
@[simp] theorem b_make (x y z:(fixed ℝ)) (h):(make x y z h).b= y:= (components x y z h).2.1
@[simp] theorem c_make (x y z:(fixed ℝ)) (h):(make x y z h).c= z:= (components x y z h).2.2
variable (w:Weights) {g:Scale}
theorem spec :
    0≤ w.a ∧ 0≤ w.b ∧ 0≤ w.c ∧ w.a + w.b + w.c= 1:=by
  obtain ⟨j,a,ha⟩ := exists_rep_hy w
  have x := Lift.rep_map Distribution.a ha
  have y := Lift.rep_map Distribution.b ha
  have z := Lift.rep_map Distribution.c ha
  exact ⟨(ple (pz _) x).mpr (Filter.Eventually.of_forall fun i => (a i).spec.1),
    (ple (pz _) y).mpr (Filter.Eventually.of_forall fun i => (a i).spec.2.1),
    (ple (pz _) z).mpr (Filter.Eventually.of_forall fun i => (a i).spec.2.2.1),
    ((pa (pa x y) z).eq_iff (po _)).mpr (Filter.Eventually.of_forall fun i => (a i).spec.2.2.2)⟩
private theorem ranges :
    |w.a|≤ 1 ∧ |w.b|≤ 1 ∧ |w.c|≤ 1:=by
  obtain ⟨a,b,c,t⟩ := w.spec
  rw [abs_of_nonneg a,abs_of_nonneg b,abs_of_nonneg c]
  exact ⟨by linarith,by linarith,by linarith⟩
theorem mods (g:Scale):g.Mod w.a ∧ g.Mod w.b ∧ g.Mod w.c :=
  ⟨Scale.mod_iff.mpr ⟨0,by simpa using w.ranges.1⟩,Scale.mod_iff.mpr ⟨0,by simpa using w.ranges.2.1⟩,
    Scale.mod_iff.mpr ⟨0,by simpa using w.ranges.2.2⟩⟩
def avg3 (x y z:(fixed ℝ)):= w.a*x + w.b*y + w.c*z
def avg (f:Pin→ (fixed ℝ)):= w.avg3 (f .a) (f .b) (f .c)
theorem legal_avg:Legal avg:=by
  refine legal_fun fun I w hw => plot_fun fun J r f hf => ?_
  have h := hw.reindex r
  exact Lift.plot_map₂ (fun x y : ℝ => x+y) (Lift.plot_map₂ (fun x y : ℝ => x+y)
    (Lift.plot_map₂ (fun x y : ℝ => x*y) (Lift.plot_map Distribution.a h) (hf.app (legal_auto Pin.a J)))
    (Lift.plot_map₂ (fun x y : ℝ => x*y) (Lift.plot_map Distribution.b h) (hf.app (legal_auto Pin.b J))))
    (Lift.plot_map₂ (fun x y : ℝ => x*y) (Lift.plot_map Distribution.c h) (hf.app (legal_auto Pin.c J)))
def E (f:Pin→ g.R) :=
  (g.res w.a)*f .a + (g.res w.b)*f .b + (g.res w.c)*f .c
theorem legal_E:Legal (E (g:=g)):=by
  change Legal (fun (w:Weights) (f:Pin→ g.R) =>
    g.res' w.a (w.mods g).1 * f .a + g.res' w.b (w.mods g).2.1 * f .b + g.res' w.c (w.mods g).2.2 * f .c)
  refine legal_fun fun I w hw => plot_fun fun J r f hf => ?_
  have h := hw.reindex r
  have A := (g.legal_res'.map (Lift.plot_map Distribution.a h)).app (plot_proof fun i => ((w (r i)).mods g).1)
  have B := (g.legal_res'.map (Lift.plot_map Distribution.b h)).app (plot_proof fun i => ((w (r i)).mods g).2.1)
  have C := (g.legal_res'.map (Lift.plot_map Distribution.c h)).app (plot_proof fun i => ((w (r i)).mods g).2.2)
  exact (Scale.legal_add.map ((Scale.legal_add.map ((Scale.legal_mul.map A).app (hf.app (legal_auto Pin.a J)))).app
    ((Scale.legal_mul.map B).app (hf.app (legal_auto Pin.b J))))).app ((Scale.legal_mul.map C).app (hf.app (legal_auto Pin.c J)))
theorem res_spec (g:Scale) :
    0≤ g.res w.a ∧ 0≤ g.res w.b ∧ 0≤ g.res w.c ∧
    g.res w.a + g.res w.b + g.res w.c= 1:=by
  obtain ⟨ha,hb,hc⟩ := w.mods g
  obtain ⟨a,b,c,t⟩ := w.spec
  refine ⟨?_,?_,?_,?_⟩
  · simpa using Piece.resMonoSand g.mod_zero ha a
  · simpa using Piece.resMonoSand g.mod_zero hb b
  · simpa using Piece.resMonoSand g.mod_zero hc c
  rw [← Scale.res_add ha hb,← Scale.res_add (ha.add hb) hc,t,Scale.res_one]
theorem avg_const (x:(fixed ℝ)):w.avg (fun _=>x)= x:=by
  unfold avg avg3
  rw [← add_mul,← add_mul,(w.spec).2.2.2,one_mul]
theorem E_const (x:g.R):w.E (fun _=>x)= x:=by
  unfold E
  rw [← add_mul,← add_mul,(w.res_spec g).2.2.2,one_mul]
instance : Summator w.avg where
  Valid _:= True
  valid_const _:= trivial
  valid_add _ _:= trivial
  valid_mul _ {_} _:= trivial
  mass:= 1
  map_const _:=by rw [avg_const,one_mul]
  map_add _ _:=by unfold avg avg3; ring
  map_mul _ {_} _:=by unfold avg avg3; ring
instance : Ascend w.avg (·≤ ·) where
  lift _ {_ _} _ _ h:=by
    obtain ⟨a,b,c,e⟩ := w.spec
    unfold avg avg3
    have u:= h .a
    have v:= h .b
    have w:= h .c
    gcongr
instance : Ascend w.avg (· < ·) where
  lift _ {_ _} _ _ h:=by
    obtain ⟨a,b,c,e⟩ := w.spec
    unfold avg avg3
    have u:= h .a
    have v:= h .b
    have w:= h .c
    rcases a.eq_or_lt with a|a <;> rcases b.eq_or_lt with b|b <;> rcases c.eq_or_lt with c|c <;> nlinarith
instance : Summator (w.E (g:=g)) where
  Valid _:= True
  valid_const _:= trivial
  valid_add _ _:= trivial
  valid_mul _ {_} _:= trivial
  mass:= 1
  map_const _:=by rw [E_const,one_mul]
  map_add _ _:=by unfold E; ring
  map_mul _ {_} _:=by unfold E; ring
instance : Ascend (w.E (g:=g)) (·≤ ·) where
  lift _ {_ _} _ _ h:=by
    obtain ⟨a,b,c,e⟩ := w.res_spec g
    unfold E
    have u:= h .a
    have v:= h .b
    have w:= h .c
    gcongr
instance : Ascend (w.E (g:=g)) (· < ·) where
  lift _ {_ _} _ _ h:=by
    obtain ⟨a,b,c,e⟩ := w.res_spec g
    unfold E
    have u:= h .a
    have v:= h .b
    have w:= h .c
    rcases a.eq_or_lt with a|a <;> rcases b.eq_or_lt with b|b <;> rcases c.eq_or_lt with c|c <;> nlinarith
instance (k : (fixed ℝ)) : Ascend w.avg (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE k) where
  lift _ {x y} _ _ h := by
    have ha : Growth.Grow k w.a 1 := Growth.Grow.of_abs_le (by rw [abs_one]; exact w.ranges.1)
    have ma := AlmostLE.mul_left_nonneg (h .a) w.spec.1 ha
    have hb : Growth.Grow k w.b 1 := Growth.Grow.of_abs_le (by rw [abs_one]; exact w.ranges.2.1)
    have mb := AlmostLE.mul_left_nonneg (h .b) w.spec.2.1 hb
    have hc : Growth.Grow k w.c 1 := Growth.Grow.of_abs_le (by rw [abs_one]; exact w.ranges.2.2)
    have mc := AlmostLE.mul_left_nonneg (h .c) w.spec.2.2.1 hc
    exact AlmostLE.add (AlmostLE.add ma mb) mc
instance (k : (fixed ℝ)) : Ascend w.avg (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq k) where
  lift _ {x y} _ _ h := by
    have ha : Growth.Grow k w.a 1 := Growth.Grow.of_abs_le (by rw [abs_one]; exact w.ranges.1)
    have ma := AlmostEq.mul_left (h .a) ha
    have hb : Growth.Grow k w.b 1 := Growth.Grow.of_abs_le (by rw [abs_one]; exact w.ranges.2.1)
    have mb := AlmostEq.mul_left (h .b) hb
    have hc : Growth.Grow k w.c 1 := Growth.Grow.of_abs_le (by rw [abs_one]; exact w.ranges.2.2)
    have mc := AlmostEq.mul_left (h .c) hc
    exact AlmostEq.add (AlmostEq.add ma mb) mc
theorem E_approx (f:Pin→ g.R) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (g.v) ((w.E f).val) (w.avg (fun p=>(f p).val)):=by
  unfold E avg avg3
  push_cast
  apply AlmostEq.add
  · apply AlmostEq.add
    · exact AlmostEq.mul_right (Scale.res_approx (w.mods g).1).symm (f .a).mod
    · exact AlmostEq.mul_right (Scale.res_approx (w.mods g).2.1).symm (f .b).mod
  · exact AlmostEq.mul_right (Scale.res_approx (w.mods g).2.2).symm (f .c).mod
theorem res_avg {f:Pin→ (fixed ℝ)} (m: ∀ p,g.Mod (f p)) :
    g.res (w.avg f)= w.E (fun p=>g.res (f p)):=by
  apply Scale.res_eq
  refine AlmostEq.trans ?_ (AlmostEq.symm (E_approx (g:=g) w (fun p => g.res (f p))))
  exact AlmostEq.add (AlmostEq.add
    (AlmostEq.mul_left (Scale.res_approx (m .a)) (w.mods g).1)
    (AlmostEq.mul_left (Scale.res_approx (m .b)) (w.mods g).2.1))
    (AlmostEq.mul_left (Scale.res_approx (m .c)) (w.mods g).2.2)
def two (t:(fixed ℝ)) (ht:0≤ t ∧ t≤ 1):Weights :=
  make (1-t) t 0 (by exact ⟨sub_nonneg.mpr ht.2,ht.1,le_rfl,by ring⟩)
theorem E_two (t:(fixed ℝ)) (ht) (f:Pin→ g.R) :
    (two t ht).E f= (1-g.res t)*f .a + g.res t * f .b:=by
  have m : g.Mod t := Scale.mod_iff.mpr ⟨0,by simpa [abs_of_nonneg ht.1] using ht.2⟩
  simp [E,two,Scale.res_sub g.mod_one m]
theorem avg_two (t:(fixed ℝ)) (ht) (f:Pin→ (fixed ℝ)) :
    (two t ht).avg f= (1-t)*f .a + t * f .b:=by
  simp [avg,avg3,two]
def unary:= two 0 ⟨le_rfl,zero_le_one⟩
theorem E_unary (f:Pin→ g.R):unary.E f= f .a:=by simp [unary,E_two]
theorem avg_unary (f:Pin→ (fixed ℝ)):unary.avg f= f .a:=by simp [unary,avg_two]
end Weights
end OAI.NumberTheory.RankCircuits.Dynamo
end
end
-- OAI.NumberTheory.RankCircuits.Flags.Curvature
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Arena
open NSA
variable {g:Scale} {A:Arena g} {V:A.Obj}
namespace Pt
variable (X Y Z W:V.Pt)
theorem d_shift_sq (a:g.R) :
    (X.shift a).d Y ^ 2= X.d Y ^ 2 + 2*a*(X.tr-Y.tr) + a^2 * V.mass:=by
  let j := X.joint Y
  apply j.stat_eq (j.stat_d (j.rep_shift a j.rep_X) j.rep_Y) (j.stat_add (j.stat_add (j.stat_d j.rep_X j.rep_Y) (j.stat_mul (2*a) (j.stat_sub (j.stat_tr j.rep_X) (j.stat_tr j.rep_Y)))) (j.stat_mul (a^2) j.stat_mass))
  apply j.of_all
  intro x y
  ring
@[simp] theorem d_shift_shift (a:g.R):(X.shift a).d (Y.shift a)= X.d Y:=by
  apply (sq_eq_sq₀ (d_nonneg ..) (d_nonneg ..)).mp
  let j := X.joint Y
  apply j.stat_eq (j.stat_d (j.rep_shift a j.rep_X) (j.rep_shift a j.rep_Y)) (j.stat_d j.rep_X j.rep_Y)
  apply j.of_all
  intro x y
  ring
@[simp] theorem d_smul (t:g.R):(t • X).d (t • Y)= max t 0 * X.d Y:=by
  apply (sq_eq_sq₀ (d_nonneg ..) (mul_nonneg (le_max_right ..) (d_nonneg ..))).mp
  rw [mul_pow]
  let j := X.joint Y
  apply j.stat_eq (j.stat_d (j.rep_smul t j.rep_X) (j.rep_smul t j.rep_Y)) (j.stat_mul (max t 0 ^ 2) (j.stat_d j.rep_X j.rep_Y))
  apply j.of_all
  intro x y
  ring
@[simp] theorem norm_smul (t:g.R):(t • X).norm= max t 0 * X.norm:=by
  simpa using X.d_smul 0 t
theorem norm_add_sq :
    (X+Y).norm ^ 2= X.norm ^ 2 + Y.norm ^ 2 + 2 * X.pair Y:=by
  let j := X.joint Y
  apply j.stat_eq (j.stat_norm (j.rep_add j.rep_X j.rep_Y)) (j.stat_add (j.stat_add (j.stat_norm j.rep_X) (j.stat_norm j.rep_Y)) (j.stat_mul 2 (j.stat_pair j.rep_X j.rep_Y)))
  apply j.of_all
  intro x y
  ring
theorem pair_superadd_right :
    X.pair Y + X.pair Z≤ X.pair (Y+Z):=by
  simpa only [pair_comm] using Y.pair_superadd Z X
theorem d_add_sq :
    (X+Z).d (Y+W) ^ 2≤ X.d Y ^ 2 + Z.d W ^ 2 +
      2 * (X.pair Z + Y.pair W - X.pair W - Y.pair Z):=by
  simp only [d_sq,norm_add_sq]
  nlinarith [X.pair_superadd Z (Y+W),X.pair_superadd_right Y W,
    Z.pair_superadd_right Y W,Y.pair_comm Z]
theorem pair_diff_cs :
    X.pair Z + Y.pair W - X.pair W - Y.pair Z≤ X.d Y * Z.d W:=by
  rcases (X.d_nonneg Y).eq_or_lt with h|h
  · rw [(d_eq_zero ..).mp h.symm,d_self]; nlinarith
  rcases (Z.d_nonneg W).eq_or_lt with k|k
  · rw [(d_eq_zero ..).mp k.symm,d_self]; nlinarith
  have f:= (sq_nonneg _).trans
    (d_add_sq (Z.d W • X) (Z.d W • Y) (X.d Y • W) (X.d Y • Z))
  simp only [d_smul,pair_smul,smul_pair,max_eq_left h.le,max_eq_left k.le,W.d_comm Z] at f
  apply (mul_le_mul_iff_right₀ (mul_pos h k)).mp; nlinarith
theorem d_quad :
    X.d W ^ 2 + Y.d Z ^ 2≤ X.d Z ^ 2 + Y.d W ^ 2 + 2 * X.d Y * Z.d W:=by
  simp only [d_sq]
  nlinarith [X.pair_diff_cs Y Z W]
theorem d_triangle:X.d Z≤ X.d Y + Y.d Z:=by
  apply (sq_le_sq₀ (X.d_nonneg Z) (add_nonneg (X.d_nonneg Y) (Y.d_nonneg Z))).mp
  nlinarith [X.d_quad Y Y Z]
theorem d_add:(X+Z).d (Y+W)≤ X.d Y + Z.d W:=by
  apply (sq_le_sq₀ (d_nonneg ..) (add_nonneg (X.d_nonneg Y) (Z.d_nonneg W))).mp
  linarith [X.d_add_sq Y Z W,X.pair_diff_cs Y Z W]
theorem abs_pair_diff :
    |X.pair Z + Y.pair W - X.pair W - Y.pair Z|≤ X.d Y * Z.d W:=by
  have h:= X.pair_diff_cs Y W Z
  rw [W.d_comm Z] at h
  apply abs_le.mpr; constructor <;> linarith [X.pair_diff_cs Y Z W]
theorem abs_pair_sub :
    |X.pair Z - Y.pair Z|≤ X.d Y * Z.norm:=by
  simpa using X.abs_pair_diff Y Z 0
theorem abs_pair :
    |X.pair Y|≤ X.norm * Y.norm:=by simpa using X.abs_pair_sub 0 Y
theorem abs_tr_sub :
    |X.tr - Y.tr|≤ X.d Y * V.mass.sqrt:=by
  have h:(V.const 1).norm= V.mass.sqrt:=by
    apply (sq_eq_sq₀ (norm_nonneg ..) V.mass.sqrt_props.1).mp
    rw [V.mass.sqrt_props.2,max_eq_left V.mass_nonneg]
    let j := X.joint X
    apply j.stat_eq (j.stat_norm (j.rep_const 1)) (j.stat_mass)
    apply j.of_all
    intro x y
    ring
  simpa [h] using X.abs_pair_sub Y (V.const 1)
theorem abs_d_sub: |X.d Z - Y.d Z|≤ X.d Y:=by
  apply abs_le.mpr; constructor <;> linarith [X.d_triangle Y Z,Y.d_triangle X Z,Y.d_comm X]
theorem abs_d_sub_pair :
    |X.d Z - Y.d W|≤ X.d Y + Z.d W:=by
  obtain ⟨a,b⟩ := abs_le.mp (X.abs_d_sub Y Z)
  have c := abs_le.mp (Z.abs_d_sub W Y)
  rw [Z.d_comm Y,W.d_comm Y] at c
  apply abs_le.mpr; constructor <;> linarith [c.1,c.2]
theorem abs_norm_sub: |X.norm - Y.norm|≤ X.d Y:= X.abs_d_sub Y 0
theorem d_le:X.d Y≤ X.norm + Y.norm:=by simpa using X.d_triangle 0 Y
theorem norm_add:(X+Y).norm≤ X.norm + Y.norm:=by simpa using X.d_add 0 Y 0
theorem d_add_right:(X+Z).d (Y+Z)≤ X.d Y:=by simpa using X.d_add Y Z Z
section
variable {t:g.R} (h:0≤ t) (k:t≤ 1)
include h k
theorem pair_seg :
    (1-t)*X.pair Z + t*Y.pair Z≤ (X.seg Y t).pair Z:=by
  rw [seg_eq X Y h k]
  simpa [max_eq_left h,max_eq_left (sub_nonneg.mpr k)] using
    pair_superadd ((1-t) • X) (t • Y) Z
theorem norm_seg_sq :
    (X.seg Y t).norm ^ 2= (1-t)*X.norm ^ 2 + t*Y.norm ^ 2 - t*(1-t)*X.d Y ^ 2:=by
  let j := X.joint Y
  apply j.stat_eq (j.stat_norm (j.rep_seg t j.rep_X j.rep_Y)) (j.stat_sub (j.stat_add (j.stat_mul (1-t) (j.stat_norm j.rep_X)) (j.stat_mul t (j.stat_norm j.rep_Y))) (j.stat_mul (t*(1-t)) (j.stat_d j.rep_X j.rep_Y)))
  apply j.of_all
  intro x y
  simp only [max_eq_left h,min_eq_left k]
  ring
theorem d_seg_sq :
    (X.seg Y t).d Z ^ 2≤ (1-t)*X.d Z ^ 2 + t*Y.d Z ^ 2 - t*(1-t)*X.d Y ^ 2:=by
  rw [d_sq,norm_seg_sq _ _ h k,d_sq X Z,d_sq Y Z]
  nlinarith [X.pair_seg Y Z h k]
theorem d_seg_diag :
    (X.seg Y t).d (Z.seg W t)≤ (1-t)*X.d Z + t*Y.d W:=by
  rw [seg_eq _ _ h k,seg_eq _ _ h k]
  exact (d_add ..).trans (by simp [max_eq_left h,max_eq_left (sub_nonneg.mpr k)])
theorem d_seg :
    (X.seg Y t).d Z≤ (1-t)*X.d Z + t*Y.d Z:=by simpa using X.d_seg_diag Y Z Z h k
theorem d_seg_same {s:g.R} (p:0≤ s) (q:s≤ 1) :
    (X.seg Y t).d (X.seg Y s)= |t-s| * X.d Y:=by
  apply (sq_eq_sq₀ (d_nonneg ..) (mul_nonneg (abs_nonneg _) (d_nonneg ..))).mp
  rw [mul_pow,sq_abs]
  let j := X.joint Y
  apply j.stat_eq (j.stat_d (j.rep_seg t j.rep_X j.rep_Y) (j.rep_seg s j.rep_X j.rep_Y)) (j.stat_mul ((t-s)^2) (j.stat_d j.rep_X j.rep_Y))
  apply j.of_all
  intro x y
  simp only [max_eq_left h,min_eq_left k,max_eq_left p,min_eq_left q]
  ring
theorem d_seg_start:(X.seg Y t).d X= t * X.d Y:=by
  simpa [abs_of_nonneg h] using X.d_seg_same Y h k (s:= 0) le_rfl zero_le_one
theorem d_seg_end:(X.seg Y t).d Y= (1-t) * X.d Y:=by
  rw [seg_comm,Y.d_seg_start X (by nlinarith) (by nlinarith),Y.d_comm X]
theorem d_seg_diag_sq_gap :
    (X.seg Y t).d (Z.seg W t) ^ 2 ≤
      (1-t)*X.d Z ^ 2 + t*Y.d W ^ 2 - t*(1-t)*(X.d Y - Z.d W)^2:=by
  have f :=
    X.d_seg_sq Y (Z.seg W t) h k
  have f₁:= mul_le_mul_of_nonneg_left (Z.d_seg_sq W X h k) (sub_nonneg.mpr k)
  have f₂:= mul_le_mul_of_nonneg_left (Z.d_seg_sq W Y h k) h
  have f₃:= mul_le_mul_of_nonneg_left (X.d_quad Y Z W) (mul_nonneg h (sub_nonneg.mpr k))
  simp only [d_comm] at f f₁ f₂ f₃ ⊢
  linarith only [f,f₁,f₂,f₃]
theorem d_seg_diag_sq :
    (X.seg Y t).d (Z.seg W t) ^ 2≤ (1-t)*X.d Z ^ 2 + t*Y.d W ^ 2 :=
  (d_seg_diag_sq_gap X Y Z W h k).trans
    (sub_le_self _ (mul_nonneg (mul_nonneg h (sub_nonneg.mpr k)) (sq_nonneg _)))
end
theorem d_sort :
    (X ⊓ Y).d (Z ⊓ W) ^ 2 + (X ⊔ Y).d (Z ⊔ W) ^ 2≤ X.d Z ^ 2 + Y.d W ^ 2:=by
  have aux (U U': V.Pt) :
      (U ⊓ U').norm ^ 2 + (U ⊔ U').norm ^ 2= U.norm ^ 2 + U'.norm ^ 2:=by
    let j := U.joint U'
    apply j.stat_eq (j.stat_add (j.stat_norm (j.rep_inf j.rep_X j.rep_Y)) (j.stat_norm (j.rep_sup j.rep_X j.rep_Y))) (j.stat_add (j.stat_norm j.rep_X) (j.stat_norm j.rep_Y))
    apply j.of_all
    intro x y
    rcases le_total x y with h|h
    · rw [min_eq_left h,max_eq_right h]
    · rw [min_eq_right h,max_eq_left h,add_comm]
  simp only [d_sq]
  nlinarith [aux X Y,aux Z W,pair_sort X Z Y W]
theorem d_sup:(X ⊔ Z).d (Y ⊔ Z)≤ X.d Y:=by
  have h:= d_sort X Z Y Z
  rw [d_self] at h
  apply (sq_le_sq₀ (d_nonneg ..) (X.d_nonneg Y)).mp
  nlinarith [sq_nonneg ((X ⊓ Z).d (Y ⊓ Z)),sq_nonneg ((X ⊔ Z).d (Y ⊔ Z))]
theorem d_inf:(X ⊓ Z).d (Y ⊓ Z)≤ X.d Y:=by
  have h:= d_sort X Z Y Z
  rw [d_self] at h
  apply (sq_le_sq₀ (d_nonneg ..) (X.d_nonneg Y)).mp
  nlinarith [sq_nonneg ((X ⊓ Z).d (Y ⊓ Z)),sq_nonneg ((X ⊔ Z).d (Y ⊔ Z))]
theorem d_clip (a:g.R):(X.clip a).d (Y.clip a)≤ X.d Y :=
  (d_inf ..).trans (d_sup ..)
end Pt
end OAI.NumberTheory.RankCircuits.Arena
end
end
-- OAI.NumberTheory.RankCircuits.Flags.Hinge
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Arena
open NSA
variable {g:Scale} {A:Arena g} {V:A.Obj}
namespace Pt
variable (X Y Z W:V.Pt)
private theorem moveSum (P Q : V.Pt) (a b : g.R) :
    (P+Q).shift (a+b) = P.shift a + Q.shift b := by
  let j := P.joint Q
  apply (j.rep_eq (j.rep_shift (a+b) (j.rep_add j.rep_X j.rep_Y))
    (j.rep_add (j.rep_shift a j.rep_X) (j.rep_shift b j.rep_Y))).mpr
  exact j.of_all fun x y => by ring
private theorem moveSup (P Q : V.Pt) (a : g.R) :
    (P ⊔ Q).shift a = P.shift a ⊔ Q.shift a := by
  let j := P.joint Q
  apply (j.rep_eq (j.rep_shift a (j.rep_sup j.rep_X j.rep_Y))
    (j.rep_sup (j.rep_shift a j.rep_X) (j.rep_shift a j.rep_Y))).mpr
  exact j.of_all fun x y => by simp only [max_add_add_right]
theorem owe_bound {a:g.R} (hx:X.shift a≤ Z) (hy:Y≤ Z) :
    X.owe Y a≤ Z.tr - Y.tr :=
  sub_le_sub (tr_mono (sup_le hx hy)) le_rfl
theorem tail_bound {a:g.R} (hx:X.shift a≤ Z) (hy:Y≤ Z) :
    X.tail Y a≤ Z.d Y:=by
  rw [tail_eq]
  simpa only [inf_eq_right.mpr (sup_le hx hy),
      inf_eq_left.mpr (le_sup_right:Y≤ X.shift a ⊔ Y)]
    using Z.d_inf Y (X.shift a ⊔ Y)
theorem owe_add (a b:g.R) :
    (X+Z).owe (Y+W) (a+b)≤ X.owe Y a + Z.owe W b:=by
  refine ((X+Z).owe_bound _ ((X.shift a ⊔ Y) + (Z.shift b ⊔ W)) ?_
    (add_le_add_pt le_sup_right le_sup_right)).trans ?_
  · rw [moveSum]
    exact add_le_add_pt le_sup_left le_sup_left
  · rw [tr_add,tr_add,owe_eq,owe_eq]; nlinarith
theorem tail_add (a b:g.R) :
    (X+Z).tail (Y+W) (a+b)≤ X.tail Y a + Z.tail W b:=by
  refine ((X+Z).tail_bound _ ((X.shift a ⊔ Y) + (Z.shift b ⊔ W)) ?_
    (add_le_add_pt le_sup_right le_sup_right)).trans (d_add ..)
  rw [moveSum]
  exact add_le_add_pt le_sup_left le_sup_left
theorem owe_smul (a:g.R) {t:g.R} (h:0≤ t) :
    (t • X).owe (t • Y) (t*a)= t * X.owe Y a:=by
  let j := X.joint Y
  apply j.stat_eq (j.stat_owe (t*a) (j.rep_smul t j.rep_X) (j.rep_smul t j.rep_Y)) (j.stat_mul t (j.stat_owe a j.rep_X j.rep_Y))
  apply j.of_all
  intro x y
  rw [max_eq_left h, mul_max_of_nonneg _ _ h,mul_zero,mul_add,mul_sub]
theorem tail_smul (a:g.R) {t:g.R} (h:0≤ t) :
    (t • X).tail (t • Y) (t*a)= t * X.tail Y a:=by
  have e:(t • X).shift (t*a) ⊔ t • Y= t • (X.shift a ⊔ Y):=by
    let j := X.joint Y
    apply (j.rep_eq (j.rep_sup (j.rep_shift (t*a) (j.rep_smul t j.rep_X)) (j.rep_smul t j.rep_Y))
      (j.rep_smul t (j.rep_sup (j.rep_shift a j.rep_X) j.rep_Y))).mpr
    exact j.of_all fun x y => by rw [max_eq_left h,mul_max_of_nonneg _ _ h,mul_add]
  rw [tail_eq,tail_eq,e,d_smul,max_eq_left h]
theorem owe_seg_var (a b:g.R) {t:g.R} (h:0≤ t) (k:t≤ 1) :
    (X.seg Z t).owe (Y.seg W t) ((1-t)*a+t*b)≤ (1-t)*X.owe Y a + t*Z.owe W b:=by
  rw [seg_eq _ _ h k,seg_eq _ _ h k,← owe_smul X Y a (sub_nonneg.mpr k),← owe_smul _ _ _ h]
  exact owe_add ..
theorem owe_seg (a:g.R) {t:g.R} (h:0≤ t) (k:t≤ 1) :
    (X.seg Z t).owe (Y.seg W t) a≤ (1-t)*X.owe Y a + t*Z.owe W a:=by
  simpa only [show (1-t)*a+t*a=a by ring] using owe_seg_var X Y Z W a a h k
theorem tail_seg_var (a b:g.R) {t:g.R} (h:0≤ t) (k:t≤ 1) :
    (X.seg Z t).tail (Y.seg W t) ((1-t)*a+t*b)≤ (1-t)*X.tail Y a + t*Z.tail W b:=by
  rw [seg_eq _ _ h k,seg_eq _ _ h k,← tail_smul X Y a (sub_nonneg.mpr k),← tail_smul _ _ _ h]
  exact tail_add ..
theorem tail_seg (a:g.R) {t:g.R} (h:0≤ t) (k:t≤ 1) :
    (X.seg Z t).tail (Y.seg W t) a≤ (1-t)*X.tail Y a + t*Z.tail W a:=by
  simpa only [show (1-t)*a+t*a=a by ring] using tail_seg_var X Y Z W a a h k
theorem owe_sort (a:g.R) :
    (X ⊓ Y).owe (Z ⊓ W) a + (X ⊔ Y).owe (Z ⊔ W) a≤ X.owe Z a + Y.owe W a:=by
  have h₁:= (X ⊓ Y).owe_bound (Z ⊓ W) ((X.shift a ⊔ Z) ⊓ (Y.shift a ⊔ W)) (a:= a)
    (le_inf ((shift_mono inf_le_left le_rfl).trans le_sup_left)
      ((shift_mono inf_le_right le_rfl).trans le_sup_left))
    (inf_le_inf le_sup_right le_sup_right)
  have h₂:= (X ⊔ Y).owe_bound (Z ⊔ W) ((X.shift a ⊔ Z) ⊔ (Y.shift a ⊔ W)) (a:= a)
    (by rw [moveSup]
        exact sup_le_sup le_sup_left le_sup_left)
    (sup_le_sup le_sup_right le_sup_right)
  calc
    _≤ _:= add_le_add h₁ h₂
    _= _:=by
      rw [owe_eq,owe_eq]
      nlinarith only [Z.tr_inf_add_tr_sup W,(X.shift a ⊔ Z).tr_inf_add_tr_sup (Y.shift a ⊔ W)]
theorem tail_sort (a:g.R) :
    (X ⊓ Y).tail (Z ⊓ W) a ^ 2 + (X ⊔ Y).tail (Z ⊔ W) a ^ 2 ≤
      X.tail Z a ^ 2 + Y.tail W a ^ 2:=by
  refine le_trans ?_ ((X.shift a ⊔ Z).d_sort (Y.shift a ⊔ W) Z W)
  exact add_le_add
    (pow_le_pow_left₀ (tail_nonneg ..) (tail_bound _ _ _
      (le_inf ((shift_mono inf_le_left le_rfl).trans le_sup_left)
        ((shift_mono inf_le_right le_rfl).trans le_sup_left))
      (inf_le_inf le_sup_right le_sup_right)) _)
    (pow_le_pow_left₀ (tail_nonneg ..) (tail_bound _ _ _
      (by rw [moveSup]
          exact sup_le_sup le_sup_left le_sup_left)
      (sup_le_sup le_sup_right le_sup_right)) _)
theorem owe_antitone (h:Y≤ Z) (a:g.R):X.owe Z a≤ X.owe Y a:=by
  rw [owe_eq,owe_eq]
  have u:X.shift a ⊔ Z≤ (X.shift a ⊔ Y) ⊔ Z:= sup_le_sup le_sup_left le_rfl
  nlinarith [tr_mono u,tr_mono (show Y≤ (X.shift a ⊔ Y) ⊓ Z from le_inf le_sup_right h),
    (X.shift a ⊔ Y).tr_inf_add_tr_sup Z]
theorem tail_antitone (h:Y≤ Z) (a:g.R):X.tail Z a≤ X.tail Y a:=by
  have d:= (X.shift a ⊔ Y).d_sup Y Z
  rw [sup_eq_right.mpr h] at d
  exact le_trans (tail_bound _ _ _ (le_sup_left.trans le_sup_left) le_sup_right) d
theorem tail_shift (a b:g.R):(X.shift b).tail Y a= X.tail Y (a+b):=by
  rw [add_comm,tail_eq,shift_shift,tail_eq]
@[simp] theorem tail_shift_shift (a b:g.R) :
    (X.shift b).tail (Y.shift b) a= X.tail Y a:=by
  have e:(X.shift b).shift a ⊔ Y.shift b= (X.shift a ⊔ Y).shift b:=by rw [moveSup,shift_shift,shift_shift,add_comm b a]
  rw [tail_eq,e,d_shift_shift,tail_eq]
theorem owe_triangle (a b:g.R) :
    X.owe Z (a+b)≤ X.owe Y a + Y.owe Z b:=by
  rw [← owe_shift,← owe_shift_shift X Y a b]
  let U:= Y.shift b ⊔ Z
  have t:= (X.shift b).owe_antitone _ U le_sup_left a
  have h:= (X.shift b).owe_bound Z ((X.shift b).shift a ⊔ U) le_sup_left
    (le_sup_right.trans le_sup_right)
  rw [owe_eq] at t
  change _≤ _ + (U.tr - Z.tr)
  nlinarith
theorem tail_triangle (a b:g.R) :
    X.tail Z (a+b)≤ X.tail Y a + Y.tail Z b:=by
  rw [← tail_shift,← tail_shift_shift X Y a b]
  let U:= Y.shift b ⊔ Z
  exact ((X.shift b).tail_bound Z ((X.shift b).shift a ⊔ U) le_sup_left
    (le_sup_right.trans le_sup_right)).trans
      ((d_triangle _ U Z).trans (add_le_add ((X.shift b).tail_antitone _ U le_sup_left a) le_rfl))
theorem owe_mono (h:X≤ Z) (k:W≤ Y) {a b:g.R} (m:a≤ b) :
    X.owe Y a≤ Z.owe W b :=
  (owe_antitone _ _ _ k a).trans
    (owe_bound _ _ _ ((shift_mono h m).trans le_sup_left) le_sup_right)
theorem tail_mono (h:X≤ Z) (k:W≤ Y) {a b:g.R} (m:a≤ b) :
    X.tail Y a≤ Z.tail W b :=
  (tail_antitone _ _ _ k a).trans
    (tail_bound _ _ _ ((shift_mono h m).trans le_sup_left) le_sup_right)
theorem d₁_triangle:X.d₁ Z≤ X.d₁ Y + Y.d₁ Z:=by
  unfold d₁
  have h:= X.owe_triangle Y Z 0 0
  have k:= Z.owe_triangle Y X 0 0
  simp only [add_zero] at h k
  nlinarith
theorem d₁_sort :
    (X ⊓ Y).d₁ (Z ⊓ W) + (X ⊔ Y).d₁ (Z ⊔ W)≤ X.d₁ Z + Y.d₁ W:=by
  unfold d₁
  nlinarith [X.owe_sort Y Z W 0,Z.owe_sort W X Y 0]
theorem d₁_add:(X+Z).d₁ (Y+W)≤ X.d₁ Y + Z.d₁ W:=by
  unfold d₁
  have h:= X.owe_add Y Z W 0 0
  have k:= Y.owe_add X W Z 0 0
  simp only [add_zero] at h k
  nlinarith
theorem d₁_seg {t:g.R} (h:0≤ t) (k:t≤ 1) :
    (X.seg Z t).d₁ (Y.seg W t)≤ (1-t)*X.d₁ Y + t*Z.d₁ W:=by
  unfold d₁
  nlinarith [X.owe_seg Y Z W 0 h k,Y.owe_seg X W Z 0 h k]
theorem tail_le_d:X.tail Y 0≤ X.d Y:=by
  have h:= X.tail_sum Y 0
  rw [shift_zero] at h
  apply (sq_le_sq₀ (X.tail_nonneg Y 0) (X.d_nonneg Y)).mp
  linarith [sq_nonneg (Y.tail X (-0))]
theorem owe_le_d₁:X.owe Y 0≤ X.d₁ Y:= le_add_of_nonneg_right (Y.owe_nonneg X 0)
theorem owe_le_tail (a:g.R):X.owe Y a≤ X.tail Y a * V.mass.sqrt :=
  (le_abs_self _).trans (abs_tr_sub ..)
theorem d₁_le_d:X.d₁ Y≤ X.d Y * V.mass.sqrt:=by
  have e:X.d Y= (X ⊔ Y).d (X ⊓ Y):=by
    apply (sq_eq_sq₀ (d_nonneg ..) (d_nonneg ..)).mp
    let j := X.joint Y
    apply j.stat_eq (j.stat_d j.rep_X j.rep_Y) (j.stat_d (j.rep_sup j.rep_X j.rep_Y) (j.rep_inf j.rep_X j.rep_Y))
    apply j.of_all
    intro x y
    rcases le_total x y with h|h
    · rw [min_eq_left h,max_eq_right h]; ring
    · rw [min_eq_right h,max_eq_left h]
  rw [e,show X.d₁ Y= (X ⊔ Y).tr - (X ⊓ Y).tr by simp only [d₁,owe_eq,shift_zero,sup_comm Y X]; linarith [X.tr_inf_add_tr_sup Y]]
  exact (le_abs_self _).trans (abs_tr_sub ..)
theorem abs_tr_sub_le_d₁: |X.tr - Y.tr|≤ X.d₁ Y :=
  by
    rw [d₁,owe_eq,owe_eq,shift_zero,shift_zero,sup_comm Y X]
    apply abs_le.mpr
    constructor <;> linarith [tr_mono (show X ≤ X ⊔ Y from le_sup_left),tr_mono (show Y ≤ X ⊔ Y from le_sup_right)]
theorem owe_lipschitz_one_side (a:g.R) :
    X.owe Y a≤ Z.owe W a + (X.owe Z 0 + W.owe Y 0):=by
  have h:= X.owe_triangle Z Y 0 a
  have k:= Z.owe_triangle W Y a 0
  simp only [add_zero,zero_add] at h k
  nlinarith
theorem abs_owe_sub (a:g.R) :
    |X.owe Y a - Z.owe W a|≤ X.d₁ Z + Y.d₁ W:=by
  apply abs_le.mpr; constructor <;> linarith [X.owe_lipschitz_one_side Y Z W a,Z.owe_lipschitz_one_side W X Y a,
    X.owe_le_d₁ Z,Z.owe_le_d₁ X,X.d₁_comm Z,
    W.owe_le_d₁ Y,Y.owe_le_d₁ W,Y.d₁_comm W]
theorem tail_lipschitz_one_side (a:g.R) :
    X.tail Y a≤ Z.tail W a + (X.tail Z 0 + W.tail Y 0):=by
  have h:= X.tail_triangle Z Y 0 a
  have k:= Z.tail_triangle W Y a 0
  simp only [add_zero,zero_add] at h k
  nlinarith
theorem abs_tail_sub (a:g.R) :
    |X.tail Y a - Z.tail W a|≤ X.d Z + Y.d W:=by
  apply abs_le.mpr; constructor <;> linarith [X.tail_lipschitz_one_side Y Z W a,Z.tail_lipschitz_one_side W X Y a,
    X.tail_le_d Z,Z.tail_le_d X,X.d_comm Z,
    W.tail_le_d Y,Y.tail_le_d W,Y.d_comm W]
theorem owe_sup {a:g.R} (ha:a≤ 0) :
    (X ⊔ Z).owe (Y ⊔ Z) a≤ X.owe Y a:=by
  have e:Z.owe Z a= 0:=by rw [owe_eq_zero]; simpa only [shift_zero] using shift_mono (X:=Z) le_rfl ha
  have h:= X.owe_sort Z Y Z a
  rw [e] at h
  linarith [owe_nonneg (X ⊓ Z) (Y ⊓ Z) a,owe_nonneg (X ⊔ Z) (Y ⊔ Z) a]
theorem owe_inf {a:g.R} (ha:a≤ 0) :
    (X ⊓ Z).owe (Y ⊓ Z) a≤ X.owe Y a:=by
  have e:Z.owe Z a= 0:=by rw [owe_eq_zero]; simpa only [shift_zero] using shift_mono (X:=Z) le_rfl ha
  have h:= X.owe_sort Z Y Z a
  rw [e] at h
  linarith [owe_nonneg (X ⊓ Z) (Y ⊓ Z) a,owe_nonneg (X ⊔ Z) (Y ⊔ Z) a]
theorem owe_clip (b:g.R) {a:g.R} (ha:a≤ 0) :
    (X.clip b).owe (Y.clip b) a≤ X.owe Y a :=
  (owe_inf _ _ _ ha).trans (owe_sup _ _ _ ha)
theorem tail_sup {a:g.R} (ha:a≤ 0) :
    (X ⊔ Z).tail (Y ⊔ Z) a≤ X.tail Y a:=by
  have e:Z.tail Z a= 0:=by rw [tail_eq_zero]; simpa only [shift_zero] using shift_mono (X:=Z) le_rfl ha
  have h:= X.tail_sort Z Y Z a
  rw [e] at h
  apply (sq_le_sq₀ (tail_nonneg ..) (X.tail_nonneg Y a)).mp
  nlinarith [sq_nonneg ((X ⊓ Z).tail (Y ⊓ Z) a),sq_nonneg ((X ⊔ Z).tail (Y ⊔ Z) a)]
theorem tail_inf {a:g.R} (ha:a≤ 0) :
    (X ⊓ Z).tail (Y ⊓ Z) a≤ X.tail Y a:=by
  have e:Z.tail Z a= 0:=by rw [tail_eq_zero]; simpa only [shift_zero] using shift_mono (X:=Z) le_rfl ha
  have h:= X.tail_sort Z Y Z a
  rw [e] at h
  apply (sq_le_sq₀ (tail_nonneg ..) (X.tail_nonneg Y a)).mp
  nlinarith [sq_nonneg ((X ⊓ Z).tail (Y ⊓ Z) a),sq_nonneg ((X ⊔ Z).tail (Y ⊔ Z) a)]
theorem tail_clip (b:g.R) {a:g.R} (ha:a≤ 0) :
    (X.clip b).tail (Y.clip b) a≤ X.tail Y a :=
  (tail_inf _ _ _ ha).trans (tail_sup _ _ _ ha)
theorem d₁_clip (b:g.R):(X.clip b).d₁ (Y.clip b)≤ X.d₁ Y:= add_le_add (X.owe_clip Y b le_rfl) (Y.owe_clip X b le_rfl)
end Pt
end OAI.NumberTheory.RankCircuits.Arena
end
end
-- OAI.NumberTheory.RankCircuits.Rich.Club
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u v
structure Club (α:Type u) where
  member {I:Obj.{3}} (x:I→ α):Prop
  empty {I:Obj.{3}} (x:I→ α):(¬ Nonempty I)→ member x
  pull {I J:Obj.{3}} {x:I→ α} (f:J→ I) :
    member x→ IsInternal f→ member (fun j=>x (f j))
  split {I:Obj.{3}} {x:I→ α} (p:IPred I) :
    member (fun i:ISub p=>x (ival i)) →
    member (fun i:ISub (otherSide p)=>x (ival i)) →
    member x
namespace Club
variable {I J:Obj.{3}} {α:Type u} {β:Type v}
def map (t:Club β) (f:α→ β):Club α where
  member x:= t.member (fun i=>f (x i))
  empty _:= t.empty _
  pull p h:= t.pull p h
  split {_ x} p:= t.split (x:=fun i=>f (x i)) p
def space (s:Club α):Space where
  Carrier:= α
  plot x:= s.member x
  empty h x:= s.empty x h
  reindex h r:= s.pull r h (isInternal_arr _)
  patch:=by
    intro I p x y z hx hy l r
    apply s.split p
    · rw [show (fun i:ISub p=>z (ival i))= fun i=>x (ival i)
          from funext fun i=>l _ (ival_mem i)]
      exact s.pull _ hx sub_val_internal
    · rw [show (fun i:ISub (otherSide p)=>z (ival i))= fun i=>y (ival i)
          from funext fun i=>r _ (mem_other.mp (ival_mem i))]
      exact s.pull _ hy sub_val_internal
theorem viaKernel (s:Club α) {x:I→ α}
    (h:OnKernel (fun i j=>x i= x j))
    (l: ∀ (P:Probe) (r:Arr P I),s.member (fun p=>x (r p))):s.member x:=by
  obtain ⟨_,r,q,e⟩ := h.factor
  exact (funext e) ▸ s.pull (fun i=>q i) (l _ r) (isInternal_arr q)
variable {X:α→ Type v}
private def imp (s t:Club (Σ a,X a)) (x:I→ α) :=
  ∀ y:(i:I)→ X (x i),s.member (fun i=>⟨_,y i⟩)→ t.member (fun i=>⟨_,y i⟩)
def Preserves (s t:Club (Σ a,X a)) (x:I→ α) :=
  ∀ (J:Obj.{3}) (u:J→ I),IsInternal u →
    ∀ y:(j:J)→ X (x (u j)),
      s.member (fun j=>⟨_,y j⟩)→ t.member (fun j=>⟨_,y j⟩)
def guard (s t:Club (Σ a,X a)):Club α where
  member x:= Preserves s t x
  empty _ e _ u _ _ _:= t.empty _ (fun ⟨j⟩=>e ⟨u j⟩)
  pull _ h f _ _ g:= h _ _ (IsInternal.comp f g)
  split:=by
    intro I x p l r J u w
    obtain ⟨q,L,R⟩ := split_after p (M:=fun {_} a => imp s t (fun j => x (a j))) (fun {_} => l _) (fun {_} => r _) w
    intro y hy
    apply t.split q
    · exact L _ (s.pull _ hy sub_val_internal)
    · exact R _ (s.pull _ hy sub_val_internal)
end Club
def penaltyClub (G:Scale):Club G.R where
  member:= Penalty
  empty _ e:= (Reward.const 0).congr (fun i=>(e ⟨i⟩).elim)
  pull u h e:= Reward.pull h u e
  split {_ x} p:= Reward.split (x:=fun i=> - x i) p
end OAI.NumberTheory.RankCircuits.NSA
end
end
-- OAI.NumberTheory.RankCircuits.Rich.Plots
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Arena
open NSA Growth
open NSA.Transfer NSA.Transfer.Prog
variable {g:Scale} {A:Arena g}
namespace Pt
theorem bounded_large {I:NSA.Obj} {v:I→ A.Obj} {x: ∀ i,(v i).Pt}
    (lv:Legal v) (lx:Legal x): ∃ b,0≤ b ∧ ∀ i,(x i).box b:=by
  by_contra! h
  have m (n:ℕ):g.Mod (g.v ^ n):= g.mod_iff.mpr ⟨n,by rw [abs_of_nonneg (pow_nonneg (by linarith [g.two_le]) n)]⟩
  have (n:ℕ): ∃ i,¬(x i).box (g.res (g.v ^ n)):= h _ (by simpa using Piece.resMonoSand g.mod_zero (m n) (pow_nonneg (by linarith [g.two_le]) n))
  choose s hs using this
  obtain ⟨f,e⟩ := extend_seq s
  have d : Legal (fun j : HFin horizonN => f (hval j)) :=
    legal_fun fun P _ h => (legal_ieval_const f).map
      (plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty P) (legal_auto horizonN P)) h))
  obtain ⟨b,_,hb⟩ := bounded (x:= fun j : HFin horizonN => x (f (hval j)))
    (legal_fun fun _ _ h => lv.map (d.map h)) (legal_fun fun _ _ h => lx.map (d.map h))
  obtain ⟨n,k⟩ := g.mod_iff.mp (show g.Mod b.val from b.mod)
  obtain ⟨j,hj⟩: ∃ j:HFin horizonN,hval j= std n:=by
    have p:= horizonN_gt n
    obtain ⟨j,a,ha⟩ := exists_rep_hy horizonN
    refine (tr_ex _ _ (fun x : HFin horizonN => hval x = std n) (fun i (x : Fin (a i)) => x.val = n)
      (rep_hfin ha) (fun x r y h => (rep_hval (ha.reidx r) h).eq_iff (rep_std _ n))).mpr ?_
    exact ((plt (rep_std _ n) ha).mp p).mono fun i h => ⟨⟨n,h⟩,rfl⟩
  have z:= hb j
  rw [hj,e] at z
  exact hs n (z.mono (by simpa using Piece.resMonoSand b.mod (m n) ((le_abs_self _).trans k)))
variable {I:NSA.Obj.{3}} {v:I→ A.Obj}
    {x y: ∀ i,(v i).Pt} {t:I→ g.R}
theorem petit_ambient (hx:Richly x):Petit v:= A.petit_ambient hx
private theorem little (t : g.R) : Petit (fun _ : I => t) :=
  ⟨legal_fun fun P _ _ => legal_auto t P,.all fun _ _ => HEq.rfl⟩
private theorem richConst (h : Petit v) (p : Petit t) : Richly (fun i => (v i).const (t i)) := by
  refine A.rich_petit h ⟨legal_fun fun _ _ l => (Obj.legal_const.map (h.legal.map l)).app (p.legal.map l),
    (h.small.and p.small).mp ?_⟩
  rintro i j ⟨a,b⟩
  rw [eq_of_heq a,eq_of_heq b]
private theorem littleMap {f : g.R → g.R} (l : Legal f) (h : Petit t) : Petit (fun i => f (t i)) :=
  ⟨legal_fun fun _ _ p => l.map (h.legal.map p), h.small.mp fun _ _ e => heq_of_eq (congrArg f (eq_of_heq e))⟩
theorem rich_shift (hx:Richly x) (ht:Petit t) :
    Richly (fun i=>(x i).shift (t i)):=by
  have:= petit_ambient hx
  exact A.rich_add hx (richConst this ht)
theorem rich_clip (hx:Richly x) (ht:Petit t) :
    Richly (fun i=>(x i).clip (t i)):=by
  have:= petit_ambient hx
  exact A.rich_inf (A.rich_sup hx (richConst this (littleMap Scale.legal_neg ht))) (richConst this ht)
theorem rich_seg (hx:Richly x) (hy:Richly y) (ht:Petit t) :
    Richly (fun i=>(x i).seg (y i) (t i)):=by
  have m : Petit (fun i => min (max (t i) 0) 1) :=
    littleMap (f:=fun r => min (max r 0) 1) (legal_fun fun J _ p =>
      (Scale.legal_min.map ((Scale.legal_max.map p).app (legal_auto 0 J))).app (legal_auto 1 J)) ht
  exact A.rich_add (A.rich_smul (littleMap (f:=fun x => 1-x)
    (legal_fun fun J _ p => (Scale.legal_sub.map (legal_auto 1 J)).app p) m) hx) (A.rich_smul m hy)
theorem twoway_pair (hx:Richly x) (hy:Richly y) :
    TwoWay (fun i=>(x i).pair (y i)) :=
  A.twoway_pairing hx hy
theorem twoway_tr (hx:Richly x) :
    TwoWay (fun i=>(x i).tr):=by
  have:= petit_ambient hx
  exact twoway_pair hx (richConst this (little 1))
theorem twoway_owe (hx:Richly x) (hy:Richly y) (ht:Petit t) :
    TwoWay (fun i=>(x i).owe (y i) (t i)):= (twoway_tr (A.rich_sup (rich_shift hx ht) hy)).sub (twoway_tr hy)
theorem twoway_d₁ (hx:Richly x) (hy:Richly y) :
    TwoWay (fun i=>(x i).d₁ (y i)):= (twoway_owe hx hy (little 0)).add (twoway_owe hy hx (little 0))
theorem twoway_d_sq (hx:Richly x) (hy:Richly y) :
    TwoWay (fun i=>(x i).d (y i)^2):=by
  simp only [d_sq_pair]
  exact ((twoway_pair hx hx).add (twoway_pair hy hy)).sub ((twoway_pair hx hy).mul_left (Global.const 2))
theorem twoway_norm_sq (hx:Richly x) :
    TwoWay (fun i=>(x i).norm^2):=by
  have:= petit_ambient hx
  exact twoway_d_sq hx (richConst this (little 0))
theorem twoway_tail_sq (hx:Richly x) (hy:Richly y) (ht:Petit t) :
    TwoWay (fun i=>(x i).tail (y i) (t i)^2):= twoway_d_sq (A.rich_sup (rich_shift hx ht) hy) hy
end Pt
def ptClub (A:Arena g):Club (Σ v:A.Obj,v.Pt) where
  member y:= Richly (fun i=>(y i).2)
  empty:=by
    intro I y e
    refine A.rich_petit ?_ ?_
    all_goals
      refine ⟨legal_fun fun P f _=>?_,.all fun i=>(e ⟨i⟩).elim⟩
      exact Space.empty _ (fun ⟨p⟩=>e ⟨f p⟩) _
  pull f h hf:= h.pull f hf
  split {_ x} p:= Richly.split (x:= fun i=>(x i).2) p
end OAI.NumberTheory.RankCircuits.Arena
end
end
-- OAI.NumberTheory.RankCircuits.Rich.Gates
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Arena
open NSA Growth
variable {g:Scale} {A:Arena g}
universe u v
def gates {α:Type u} {β:Type v} (dom:α→ A.Obj) (t:Club β)
    (f: ∀ a,(dom a).Pt→ β):Space :=
  (Club.guard (X:= fun a=>(dom a).Pt)
    (A.ptClub.map (fun p=>⟨_,p.2⟩)) (t.map (fun p=>f _ p.2))).space
end OAI.NumberTheory.RankCircuits.Arena
end
end
-- OAI.NumberTheory.RankCircuits.Flags.Iso
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Arena
open NSA
variable {g:Scale} {A:Arena g} {V:A.Obj}
namespace Pt
variable (X Y Z:V.Pt)
theorem eq_seg {t:g.R} (p:0≤ t) (q:t≤ 1)
    (x:X.d Z≤ t * X.d Y) (y:Y.d Z≤ (1-t) * X.d Y):Z= X.seg Y t:=by
  have u:= pow_le_pow_left₀ (d_nonneg ..) x 2
  have v:= pow_le_pow_left₀ (d_nonneg ..) y 2
  symm
  rw [← d_eq_zero]
  have A := mul_le_mul_of_nonneg_left u (sub_nonneg.mpr q)
  have B := mul_le_mul_of_nonneg_left v p
  apply sq_eq_zero_iff.mp
  nlinarith [d_seg_sq X Y Z p q]
theorem d_sq_join :
    X.d (X ⊔ Y) ^ 2 + Y.d (X ⊔ Y) ^ 2= X.d Y ^ 2:=by
  let j := X.joint Y
  apply j.stat_eq (j.stat_add (j.stat_d j.rep_X (j.rep_sup j.rep_X j.rep_Y)) (j.stat_d j.rep_Y (j.rep_sup j.rep_X j.rep_Y))) (j.stat_d j.rep_X j.rep_Y)
  apply j.of_all
  intro x y
  rcases le_total x y with h|h
  · rw [max_eq_right h]; ring
  · rw [max_eq_left h]; ring
theorem d_sq_meet :
    (X ⊓ Y).d X ^ 2 + (X ⊓ Y).d Y ^ 2= X.d Y ^ 2:=by
  let j := X.joint Y
  apply j.stat_eq (j.stat_add (j.stat_d (j.rep_inf j.rep_X j.rep_Y) j.rep_X) (j.stat_d (j.rep_inf j.rep_X j.rep_Y) j.rep_Y)) (j.stat_d j.rep_X j.rep_Y)
  apply j.of_all
  intro x y
  rcases le_total x y with h|h
  · rw [min_eq_left h]; ring
  · rw [min_eq_right h]; ring
theorem d_sq_chain (h:X≤ Y) (k:Y≤ Z) :
    X.d Y ^ 2 + Y.d Z ^ 2≤ X.d Z ^ 2:=by
  have d:= X.d_sort Y Z Y
  simpa [inf_eq_left.mpr h,sup_eq_right.mpr h,inf_eq_right.mpr k,sup_eq_left.mpr k] using d
end Pt
variable {B C:Arena g} {W:B.Obj} {U:C.Obj}
structure Embeds (f:V.Pt→ W.Pt):Prop where
  d (X Y):(f X).d (f Y)= X.d Y
  mono:Monotone f
  const (a):f (V.const a)= W.const a
namespace Embeds
variable {f:V.Pt→ W.Pt} (h:Embeds f) (X Y:V.Pt)
include h
theorem zero:f 0= 0:= h.const 0
theorem norm:(f X).norm= X.norm:=by simpa [h.zero] using h.d X 0
theorem pair:(f X).pair (f Y)= X.pair Y:=by
  have z:= (f X).d_sq (f Y)
  rw [h.d,h.norm,h.norm] at z
  nlinarith [X.d_sq Y]
theorem tr:(f X).tr= X.tr:=by simpa [h.const] using h.pair X (V.const 1)
theorem mass:W.mass= V.mass:=by simpa [h.const] using h.tr (V.const 1)
theorem smul (a:g.R):f (a • X)= a • f X:=by
  have z:= (f (a • X)).d_sq (a • f X)
  rw [h.norm,Pt.norm_smul,Pt.norm_smul,h.norm,Pt.pair_smul,h.pair,Pt.smul_pair,Pt.pair_self] at z
  rw [← Pt.d_eq_zero]
  nlinarith
theorem add:f (X+Y)= f X + f Y:=by
  have z:= (f (X+Y)).d_sq (f X + f Y)
  rw [h.norm,Pt.norm_add_sq,Pt.norm_add_sq,h.norm,h.norm,h.pair] at z
  have b:= Pt.pair_superadd_right (f (X+Y)) (f X) (f Y)
  rw [h.pair,h.pair] at b
  have a:(X+Y).pair X + (X+Y).pair Y =
      X.norm ^ 2 + Y.norm ^ 2 + 2 * X.pair Y := by
    let j := X.joint Y
    apply j.stat_eq (j.stat_add (j.stat_pair (j.rep_add j.rep_X j.rep_Y) j.rep_X)
      (j.stat_pair (j.rep_add j.rep_X j.rep_Y) j.rep_Y))
      (j.stat_add (j.stat_add (j.stat_norm j.rep_X) (j.stat_norm j.rep_Y)) (j.stat_mul 2 (j.stat_pair j.rep_X j.rep_Y)))
    exact j.of_all fun x y => by ring
  rw [← Pt.d_eq_zero]
  nlinarith
theorem shift (a:g.R):f (X.shift a)= (f X).shift a:=by
  unfold Pt.shift; rw [h.add,h.const]
theorem seg (t:g.R):f (X.seg Y t)= (f X).seg (f Y) t:=by
  unfold Pt.seg; rw [h.add,h.smul,h.smul]
theorem injective:Function.Injective f:=by
  intro x y e
  rw [← Pt.d_eq_zero,← h.d,e,Pt.d_self]
theorem sup:f (X ⊔ Y)= f X ⊔ f Y:=by
  have b:f X ⊔ f Y≤ f (X ⊔ Y):= sup_le (h.mono le_sup_left) (h.mono le_sup_right)
  have u:= Pt.d_sq_chain (f X) _ _ le_sup_left b
  have v:= Pt.d_sq_chain (f Y) _ _ le_sup_right b
  have a:= Pt.d_sq_join (f X) (f Y)
  rw [h.d] at u v a
  symm; rw [← Pt.d_eq_zero]
  nlinarith [X.d_sq_join Y]
theorem inf:f (X ⊓ Y)= f X ⊓ f Y:=by
  have b:f (X ⊓ Y)≤ f X ⊓ f Y:= le_inf (h.mono inf_le_left) (h.mono inf_le_right)
  have u:= Pt.d_sq_chain _ _ (f X) b inf_le_left
  have v:= Pt.d_sq_chain _ _ (f Y) b inf_le_right
  have a:= Pt.d_sq_meet (f X) (f Y)
  rw [h.d] at u v a
  rw [← Pt.d_eq_zero]
  nlinarith [X.d_sq_meet Y]
theorem le_iff:f X≤ f Y ↔ X≤ Y:=by
  rw [← sup_eq_right,← h.sup,h.injective.eq_iff,sup_eq_right]
theorem clip (a:g.R):f (X.clip a)= (f X).clip a:=by
  unfold Pt.clip; rw [h.inf,h.sup,h.const,h.const]
theorem box (a:g.R):(f X).box a ↔ X.box a:=by
  unfold Pt.box; rw [← h.const,← h.const,h.le_iff,h.le_iff]
theorem owe (a:g.R):(f X).owe (f Y) a= X.owe Y a:=by
  unfold Pt.owe; rw [← h.shift,← h.sup,h.tr,h.tr]
theorem tail (a:g.R):(f X).tail (f Y) a= X.tail Y a:=by
  unfold Pt.tail; rw [← h.shift,← h.sup,h.d]
theorem d₁:(f X).d₁ (f Y)= X.d₁ Y:=by
  unfold Pt.d₁; rw [h.owe,h.owe]
theorem then_embeds {k:W.Pt→ U.Pt} (m:Embeds k):Embeds (fun x=>k (f x)) where
  d _ _:= (m.d ..).trans (h.d ..)
  mono:= m.mono.comp h.mono
  const a:=by rw [h.const,m.const]
theorem inverse {r:W.Pt→ V.Pt} (e: ∀ y,f (r y)= y):Embeds r where
  d x y:=by rw [← h.d,e,e]
  mono:= fun x y p=>(h.le_iff ..).mp (by rwa [e,e])
  const a:= h.injective (by rw [e,h.const])
end Embeds
namespace Obj
structure Iso (V:A.Obj) (W:B.Obj) where
  toFun:V.Pt→ W.Pt
  invFun:W.Pt→ V.Pt
  left_inv (x):invFun (toFun x)= x
  right_inv (y):toFun (invFun y)= y
  embeds:Embeds toFun
  legal_to:Legal toFun
  legal_inv:Legal invFun
  rich_to (J:NSA.Obj.{3}) (x:J→ V.Pt):Richly x→ Richly (fun j=>toFun (x j))
  rich_inv (J:NSA.Obj.{3}) (y:J→ W.Pt):Richly y→ Richly (fun j=>invFun (y j))
abbrev Aut (V:A.Obj):= V.Iso V
namespace Iso
instance : CoeFun (V.Iso W) (fun _=>V.Pt→ W.Pt):= ⟨toFun⟩
def space (A B:Arena g):Space :=
  let S:= Σ V:A.Obj,Σ W:B.Obj,V.Iso W
  ((A.ptSpace.hom B.ptSpace).prod (B.ptSpace.hom A.ptSpace)).prod
    ((gates (fun p:S=>p.1) B.ptClub (fun p x=>⟨_,p.2.2 x⟩)).prod
     (gates (fun p:S=>p.2.1) A.ptClub (fun p y=>⟨_,p.2.2.invFun y⟩)))
instance : Law (V.Iso W) (space A B) where
  code i:= ((Law.code i.toFun,Law.code i.invFun),⟨_,_,i⟩,⟨_,_,i⟩)
instance : AllLegal (V.Iso W) :=
  ⟨fun i I=>⟨⟨i.legal_to I,i.legal_inv I⟩,fun J _ _=>i.rich_to J,fun J _ _=>i.rich_inv J⟩⟩
private theorem sameIso {v v' : A.Obj} {w w' : B.Obj} {i : v.Iso w} {i' : v'.Iso w'}
    (a : v' = v) (b : w' = w) (c : HEq i' i) :
    (⟨v,w,i⟩ : Σ a:A.Obj,Σ b:B.Obj,a.Iso b) = ⟨v',w',i'⟩ := by
  cases a
  cases b
  cases c
  rfl
theorem plot {I:Probe} {v:I→ A.Obj} {w:I→ B.Obj} {t: ∀ i,(v i).Iso (w i)}
    (l:Plot (fun i=>(t i).toFun)) (r:Plot (fun i=>(t i).invFun))
    (a: ∀ (J:NSA.Obj.{3}) (u:Arr J I) (x: ∀ j,(v (u j)).Pt),
      Richly x→ Richly (fun j=>t (u j) (x j)))
    (b: ∀ (J:NSA.Obj.{3}) (u:Arr J I) (y: ∀ j,(w (u j)).Pt),
      Richly y→ Richly (fun j=>(t (u j)).invFun (y j))):Plot t :=
  ⟨⟨l,r⟩,by rintro J _ ⟨u,rfl⟩; exact a J u,
         by rintro J _ ⟨u,rfl⟩; exact b J u⟩
section
variable {I:NSA.Obj.{3}} {v:I→ A.Obj} {w:I→ B.Obj} {t: ∀ i,(v i).Iso (w i)}
theorem rich_toFun (hv:Petit v) (hw:Petit w) (ht:Petit t)
    {x: ∀ i,(v i).Pt} (hx:Richly x):Richly (fun i=>t i (x i)):=by
  revert x hx
  obtain ⟨P,r,u,e⟩ := (hv.small.and (hw.small.and ht.small)).factor
  have E:(fun i=>(⟨v i,w i,t i⟩: Σ a:A.Obj,Σ b:B.Obj,a.Iso b))= fun i=>⟨v (r (u i)),w (r (u i)),t (r (u i))⟩ :=by
      funext i; obtain ⟨a,b,c⟩ := e i; exact sameIso (eq_of_heq a) (eq_of_heq b) c
  change (fun z:I→ Σ a:A.Obj,Σ b:B.Obj,a.Iso b=>∀ {x: ∀ i,(z i).1.Pt},Richly x→ Richly (fun i=>(z i).2.2 (x i))) (fun i=>⟨v i,w i,t i⟩)
  rw [E]
  intro x
  exact (show Plot (fun p=>t (r p)) from plot_iff_legal.mpr (ht.pull r (isInternal_arr r)).legal).2.1 I u (isInternal_arr u) x
theorem rich_invFun (hv:Petit v) (hw:Petit w) (ht:Petit t)
    {y: ∀ i,(w i).Pt} (hy:Richly y):Richly (fun i=>(t i).invFun (y i)):=by
  revert y hy
  obtain ⟨P,r,u,e⟩ := (hv.small.and (hw.small.and ht.small)).factor
  have E:(fun i=>(⟨v i,w i,t i⟩: Σ a:A.Obj,Σ b:B.Obj,a.Iso b))= fun i=>⟨v (r (u i)),w (r (u i)),t (r (u i))⟩ :=by
      funext i; obtain ⟨a,b,c⟩ := e i; exact sameIso (eq_of_heq a) (eq_of_heq b) c
  change (fun z:I→ Σ a:A.Obj,Σ b:B.Obj,a.Iso b=>∀ {y: ∀ i,(z i).2.1.Pt},Richly y→ Richly (fun i=>(z i).2.2.invFun (y i))) (fun i=>⟨v i,w i,t i⟩)
  rw [E]
  intro x
  exact (show Plot (fun p=>t (r p)) from plot_iff_legal.mpr (ht.pull r (isInternal_arr r)).legal).2.2 I u (isInternal_arr u) x
end
theorem legal_toFun:Legal (@toFun _ A B):=by
  refine legal_fun fun I v _hv=>plot_fun fun I r0 w _hw=>plot_fun fun I r1 i hi=>?_
  exact hi.1.1
theorem legal_invFun:Legal (@invFun _ A B):=by
  refine legal_fun fun I v _hv=>plot_fun fun I r0 w _hw=>plot_fun fun I r1 i hi=>?_
  exact hi.1.2
theorem ext {i j:V.Iso W} (h: ∀ x,i x= j x):i= j:=by
  have k:i.invFun= j.invFun:= funext fun _ =>
    i.embeds.injective (by rw [i.right_inv,h,j.right_inv])
  cases i; cases j
  cases k
  congr
  exact funext h
def refl (V:A.Obj):V.Iso V :=
  ⟨fun x=>x,fun x=>x,fun _=>rfl,fun _=>rfl,
    ⟨fun _ _ => rfl,monotone_id,fun _ => rfl⟩,legal_fun fun _ _ h => h,
    legal_fun fun _ _ h => h,fun _ _ h => h,fun _ _ h => h⟩
def symm (i:V.Iso W):W.Iso V :=
  ⟨i.invFun,i.toFun,i.right_inv,i.left_inv,i.embeds.inverse i.right_inv,i.legal_inv,i.legal_to,i.rich_inv,i.rich_to⟩
def trans (i:V.Iso W) (j:W.Iso U):V.Iso U :=
  ⟨fun x=>j (i x),fun z=>i.invFun (j.invFun z),
    fun x=>(congrArg i.invFun (j.left_inv _)).trans (i.left_inv x),
    fun z=>(congrArg j.toFun (i.right_inv _)).trans (j.right_inv z),
    i.embeds.then_embeds j.embeds,legal_fun fun _ _ h => j.legal_to.map (i.legal_to.map h),
    legal_fun fun _ _ h => i.legal_inv.map (j.legal_inv.map h),
    fun J _ h => j.rich_to J _ (i.rich_to J _ h),fun J _ h => i.rich_inv J _ (j.rich_inv J _ h)⟩
theorem legal_refl:Legal (@refl _ A):=by
  refine legal_fun fun I v hv=>?_
  exact plot (plot_fun fun _ _ _ p => p) (plot_fun fun _ _ _ p => p) (fun _ _ _ p => p) (fun _ _ _ p => p)
theorem legal_symm:Legal (fun (v:A.Obj) (w:B.Obj) (i:v.Iso w)=>i.symm):=by
  refine legal_fun fun I v hv=>plot_fun fun I r0 w hw=>plot_fun fun I r1 i hi=>?_
  exact ⟨⟨hi.1.2,hi.1.1⟩,hi.2.2,hi.2.1⟩
theorem legal_trans:Legal (fun (v:A.Obj) (w:B.Obj) (u:C.Obj)
    (i:v.Iso w) (j:w.Iso u)=>i.trans j):=by
  refine legal_fun fun I v hv=>plot_fun fun I r0 w hw=>plot_fun fun I r1 z hz=>plot_fun fun I r2 i hi=>plot_fun fun I r3 j hj=>?_
  have hi := hi.reindex r3
  have f : Plot (fun k => (i (r3 k)).toFun) := hi.1.1
  have a : Plot (fun k => (i (r3 k)).invFun) := hi.1.2
  have g : Plot (fun k => (j k).toFun) := hj.1.1
  have b : Plot (fun k => (j k).invFun) := hj.1.2
  refine plot (plot_fun fun _ r _ h => (g.reindex r).app ((f.reindex r).app h))
    (plot_fun fun _ r _ h => (a.reindex r).app ((b.reindex r).app h)) ?_ ?_
  · exact fun J u x h => hj.2.1 J _ (isInternal_arr u) _ (hi.2.1 J _ (isInternal_arr u) x h)
  · exact fun J u x h => hi.2.2 J _ (isInternal_arr u) _ (hj.2.2 J _ (isInternal_arr u) x h)
variable (i:V.Iso W) (X Y:V.Pt)
@[simp] theorem refl_apply:refl V X= X:= rfl
@[simp] theorem trans_apply (j:W.Iso U):i.trans j X= j (i X):= rfl
@[simp] theorem symm_symm:i.symm.symm= i:= rfl
@[simp] theorem symm_apply:i.symm (i X)= X:= i.left_inv X
@[simp] theorem apply_symm (Z:W.Pt):i (i.symm Z)= Z:= i.right_inv Z
theorem bijective:Function.Bijective i :=
  ⟨i.embeds.injective,fun y=>⟨_,i.right_inv y⟩⟩
@[simp] theorem inj:i X= i Y ↔ X= Y:= i.bijective.1.eq_iff
include i in
theorem mass:W.mass= V.mass:= i.embeds.mass
theorem map_add:i (X + Y)= i X + i Y:= i.embeds.add ..
theorem map_smul (a:g.R):i (a • X)= a • i X:= i.embeds.smul ..
theorem map_shift (a:g.R):i (X.shift a)= (i X).shift a:= i.embeds.shift ..
theorem map_seg (a:g.R):i (X.seg Y a)= (i X).seg (i Y) a:= i.embeds.seg ..
theorem map_sup:i (X ⊔ Y)= i X ⊔ i Y:= i.embeds.sup ..
theorem map_inf:i (X ⊓ Y)= i X ⊓ i Y:= i.embeds.inf ..
theorem map_clip (a:g.R):i (X.clip a)= (i X).clip a:= i.embeds.clip ..
@[simp] theorem map_zero:i 0= 0:= i.embeds.zero
@[simp] theorem map_const (a:g.R):i (V.const a)= W.const a:= i.embeds.const _
@[simp] theorem le_iff:i X≤ i Y ↔ X≤ Y:= i.embeds.le_iff ..
@[simp] theorem box (a:g.R):(i X).box a ↔ X.box a:= i.embeds.box ..
@[simp] theorem tr:(i X).tr= X.tr:= i.embeds.tr _
@[simp] theorem norm:(i X).norm= X.norm:= i.embeds.norm _
@[simp] theorem pair:(i X).pair (i Y)= X.pair Y:= i.embeds.pair ..
@[simp] theorem d:(i X).d (i Y)= X.d Y:= i.embeds.d ..
@[simp] theorem d₁:(i X).d₁ (i Y)= X.d₁ Y:= i.embeds.d₁ ..
@[simp] theorem owe (a:g.R):(i X).owe (i Y) a= X.owe Y a:= i.embeds.owe ..
@[simp] theorem tail (a:g.R):(i X).tail (i Y) a= X.tail Y a:= i.embeds.tail ..
instance : Group V.Aut where
  one:= refl V
  mul i j:= j.trans i
  inv i:= i.symm
  one_mul _:= rfl
  mul_one _:= rfl
  mul_assoc _ _ _:= rfl
  inv_mul_cancel i:= ext i.symm_apply
instance : MulAction V.Aut V.Pt where
  smul i x:= i x
  one_smul _:= rfl
  mul_smul _ _ _:= rfl
@[simp] theorem one_apply:(1:V.Aut) X= X:= rfl
theorem mul_apply (j k:V.Aut):(j*k) X= j (k X):= rfl
theorem inv_eq (j:V.Aut):j⁻¹= j.symm:= rfl
@[simp] theorem inv_apply_apply (j:V.Aut):j⁻¹ (j X)= X:= j.symm_apply _
@[simp] theorem apply_inv_apply (j:V.Aut):j (j⁻¹ X)= X:= j.apply_symm _
@[simp] theorem smul_eq (j:V.Aut):j • X= j X:= rfl
theorem legal_one:Legal (fun v:A.Obj=>(1:v.Aut)):= legal_refl
theorem legal_mul:Legal (fun (v:A.Obj) (j k:v.Aut)=>j * k):=by
  change Legal (fun (v:A.Obj) (j k:v.Aut)=>k.trans j)
  refine legal_fun fun _ _ h => plot_fun fun _ r _ a => plot_fun fun _ s _ b => ?_
  have p := (h.reindex r).reindex s
  exact ((((legal_trans.map p).app p).app p).app b).app (a.reindex s)
theorem legal_inverse:Legal (fun (v:A.Obj) (j:v.Aut)=>j⁻¹):=by
  refine legal_fun fun _ _ h => plot_fun fun _ r _ a => ?_
  exact ((legal_symm.map (h.reindex r)).app (h.reindex r)).app a
theorem legal_smul:Legal (fun (v:A.Obj) (j:v.Aut) (x:v.Pt)=>j • x):=by
  refine legal_fun fun _ _ _ => plot_fun fun _ _ j a => plot_fun fun _ s _ b => ?_
  have f : Plot (fun k => (j k).toFun) := a.1.1
  exact (f.reindex s).app b
theorem rich_smul {I:NSA.Obj.{3}} {v:I→ A.Obj} {j: ∀ i,(v i).Aut}
    {x: ∀ i,(v i).Pt} (hv:Petit v) (hj:Petit j) (hx:Richly x) :
    Richly (fun i=>j i • x i):= rich_toFun hv hv hj hx
end Iso
end Obj
end OAI.NumberTheory.RankCircuits.Arena
end
end
-- OAI.NumberTheory.RankCircuits.Flags.Loss
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Arena
open NSA
variable {g:Scale} {A:Arena g} {V:A.Obj}
def Convex (f:V.Pt→ g.R):Prop :=
  ∀ (X Y:V.Pt) {t:g.R},0≤ t→ t≤ 1 →
    f (X.seg Y t)≤ (1-t)*f X + t*f Y
structure Loss (V:A.Obj) where
  toFun:V.Pt→ g.R
  legal_to:Legal toFun
  convex:Convex toFun
  shift (X a):toFun (X.shift a)= toFun X
  sort (X Y):toFun (X ⊓ Y) + toFun (X ⊔ Y)≤ toFun X + toFun Y
  nonneg (X):0≤ toFun X
  zero:toFun 0= 0
  penalty (J:NSA.Obj.{3}) (x:J→ V.Pt):Richly x→ Penalty (fun j=>toFun (x j))
namespace Loss
instance : CoeFun (Loss V) (fun _=>V.Pt→ g.R):= ⟨toFun⟩
def space (A:Arena g):Space :=
  (A.ptSpace.hom (Space.witness (internalSpace Dyn.{0}))).prod
    (gates (fun p:Σ v:A.Obj,Loss v=>p.1) (penaltyClub g) (fun p x=>p.2 x))
instance : Law (Loss V) (space A) where
  code L:= (Law.code L.toFun,⟨_,L⟩)
instance : AllLegal (Loss V):= ⟨fun L I=>⟨L.legal_to I,fun J _ _=>L.penalty J⟩⟩
@[simp] theorem shift_apply (L:Loss V) (X a):L (X.shift a)= L X:= L.shift X a
@[simp] theorem apply_zero (L:Loss V):L 0= 0:= L.zero
theorem plot {I:Probe} {v:I→ A.Obj} {l: ∀ i,Loss (v i)}
    (pl:Plot (fun i=>(l i).toFun))
    (pn: ∀ (J:NSA.Obj.{3}) (u:Arr J I) (x: ∀ j,(v (u j)).Pt),
      Richly x→ Penalty (fun j=>l (u j) (x j))):Plot l :=
  ⟨pl,by rintro J _ ⟨u,rfl⟩; exact pn J u⟩
theorem penalty_toFun {I:NSA.Obj.{3}} {v:I→ A.Obj} {l: ∀ i,Loss (v i)}
    (hv:Petit v) (hl:Petit l)
    {x: ∀ i,(v i).Pt} (hx:Richly x):Penalty (fun i=>l i (x i)):=by
  revert x hx
  obtain ⟨P,r,u,e⟩ := (hv.small.and hl.small).factor
  have E:(fun i=>(⟨v i,l i⟩: Σ a:A.Obj,Loss a))= fun i=>⟨v (r (u i)),l (r (u i))⟩ := funext fun i=>Sigma.ext (eq_of_heq (e i).1).symm (e i).2.symm
  change (fun z:I→ Σ a:A.Obj,Loss a=>∀ {x: ∀ i,(z i).1.Pt},Richly x→ Penalty (fun i=>(z i).2 (x i))) (fun i=>⟨v i,l i⟩)
  rw [E]
  intro x
  exact (show Plot (fun p=>l (r p)) from plot_iff_legal.mpr (hl.pull r (isInternal_arr r)).legal).2 I u (isInternal_arr u) x
theorem legal_toFun:Legal (@toFun _ A):=by
  refine legal_fun fun I v _hv=>plot_fun fun I r0 f hf=>?_
  exact hf.1
theorem ext {L M:Loss V} (h: ∀ X,L X= M X):L= M:=by
  cases L; cases M; congr; exact funext h
variable (L M:Loss V)
@[simp] theorem const (a:g.R):L (V.const a)= 0:=by simpa using L.shift 0 a
theorem clip (X:V.Pt) (a:g.R):L (X.clip a)≤ L X:=by
  have h:= L.sort X (V.const (-a))
  have k:= L.sort (X ⊔ V.const (-a)) (V.const a)
  rw [const] at h k
  unfold Pt.clip
  linarith [L.nonneg (X ⊓ V.const (-a)),L.nonneg ((X ⊔ V.const (-a)) ⊔ V.const a)]
theorem sort_shifted (X Y:V.Pt) (a:g.R) :
    L (X ⊓ Y.shift a) + L (X.shift (-a) ⊔ Y)≤ L X + L Y:=by
  have e : (X.shift (-a) ⊔ Y).shift a = X ⊔ Y.shift a := by
    let j := X.joint Y
    apply (j.rep_eq (j.rep_shift a (j.rep_sup (j.rep_shift (-a) j.rep_X) j.rep_Y))
      (j.rep_sup j.rep_X (j.rep_shift a j.rep_Y))).mpr
    exact j.of_all fun x y => by rw [← max_add_add_right,neg_add_cancel_right]
  rw [← L.shift (_ ⊔ _) a,e]
  simpa using L.sort X (Y.shift a)
def nil (V:A.Obj):Loss V :=
  ⟨fun _ => 0,legal_fun fun I _ _ => legal_auto 0 I,fun _ _ _ _ => by simp,fun _ _ => rfl,fun _ _ => le_rfl,
   fun _ => le_rfl,rfl,fun _ _ _ => (TwoWay.const 0).penalty⟩
def plus:Loss V where
  toFun X:= L X + M X
  legal_to := legal_fun fun _ _ h => (Scale.legal_add.map (L.legal_to.map h)).app (M.legal_to.map h)
  penalty J x h := (L.penalty J x h).add (M.penalty J x h)
  convex X Y _ p q:=by nlinarith [L.convex X Y p q,M.convex X Y p q]
  shift _ _:=by simp
  sort X Y:=by nlinarith [L.sort X Y,M.sort X Y]
  nonneg _:= add_nonneg (L.nonneg _) (M.nonneg _)
  zero:=by simp
def scale (a:g.R):Loss V where
  toFun X:= max a 0 * L X
  legal_to := legal_fun fun I _ h => (Scale.legal_mul.map (legal_auto (max a 0) I)).app (L.legal_to.map h)
  penalty J x h := (L.penalty J x h).mul_left (Global.const (max a 0)) (fun _ => le_max_right ..)
  convex X Y _ p q := by linarith [mul_le_mul_of_nonneg_left (L.convex X Y p q) (le_max_right a 0)]
  shift _ _:=by simp
  sort X Y := by linarith [mul_le_mul_of_nonneg_left (L.sort X Y) (le_max_right a 0)]
  nonneg _:= mul_nonneg (le_max_right ..) (L.nonneg _)
  zero:=by simp
instance : Zero (Loss V):= ⟨nil V⟩
instance : Add (Loss V):= ⟨plus⟩
instance : SMul g.R (Loss V):= ⟨fun a L=>L.scale a⟩
@[simp] theorem zero_apply (X:V.Pt):(0:Loss V) X= 0:= rfl
@[simp] theorem add_apply (X:V.Pt):(L+M) X= L X + M X:= rfl
@[simp] theorem smul_apply (a:g.R) (X:V.Pt):(a • L) X= max a 0 * L X:= rfl
instance : AddCommMonoid (Loss V):= {
  zero_add _:=by apply ext; intro; simp,add_zero _:=by apply ext; intro; simp,add_assoc _ _ _:=by apply ext; intro; simp [add_assoc],add_comm _ _:=by apply ext; intro; simp [add_comm],
  nsmul:= nsmulRec }
@[simp] theorem sum_apply {ι} (s:Finset ι) (f:ι→ Loss V) (X:V.Pt) :
    (∑ i ∈ s,f i) X= ∑ i ∈ s,f i X:=by
  classical
  induction s using Finset.induction_on <;> simp_all
theorem legal_zero:Legal (fun v:A.Obj=>(0:Loss v)):=by
  change Legal (@nil _ A)
  refine legal_fun fun I v hv=>?_
  exact plot (plot_fun fun J _ _ _ => legal_auto 0 J) (fun J _ _ _ => (TwoWay.const 0).penalty)
theorem legal_add:Legal (fun (v:A.Obj) (l m:Loss v)=>l + m):=by
  change Legal (@plus _ A)
  refine legal_fun fun I v hv=>plot_fun fun I r0 l hl=>plot_fun fun I r1 m hm=>?_
  have p := hl.reindex r1
  have f0 : Plot (fun k => (l (r1 k)).toFun) := p.1
  have f1 : Plot (fun k => (m k).toFun) := hm.1
  refine plot (plot_fun fun _ s _ h =>
    (Scale.legal_add.map ((f0.reindex s).app h)).app ((f1.reindex s).app h)) ?_
  exact fun J u x h => (p.2 J _ (isInternal_arr u) x h).add (hm.2 J _ (isInternal_arr u) x h)
theorem legal_smul:Legal (fun (v:A.Obj) (a:g.R) (l:Loss v)=>a • l):=by
  change Legal (fun (v:A.Obj) (a:g.R) (l:Loss v)=>l.scale a)
  refine legal_fun fun I v hv=>plot_fun fun I r0 a ha=>plot_fun fun I r1 l hl=>?_
  have p := (Scale.legal_max.map (ha.reindex r1)).app (legal_auto 0 I)
  have f0 : Plot (fun k => (l k).toFun) := hl.1
  refine plot (plot_fun fun _ s _ h => (Scale.legal_mul.map (p.reindex s)).app ((f0.reindex s).app h)) ?_
  intro J u x h
  exact (hl.2 J _ (isInternal_arr u) x h).mul_left
    ((p.asLegal.petit.pull _ (isInternal_arr u)).global) (fun _ => le_max_right ..)
variable {B:Arena g} {U:B.Obj}
def pull (i:U.Iso V):Loss U where
  toFun X:= L (i X)
  legal_to := legal_fun fun _ _ h => L.legal_to.map (i.legal_to.map h)
  penalty J x h := L.penalty J _ (i.rich_to J x h)
  convex _ _ _ p q:=by dsimp only; rw [i.map_seg]; exact L.convex _ _ p q
  shift _ _:=by rw [i.map_shift,L.shift]
  sort _ _:=by rw [i.map_inf,i.map_sup]; exact L.sort ..
  nonneg _:= L.nonneg _
  zero:=by simp
@[simp] theorem pull_apply (i:U.Iso V) (X):L.pull i X= L (i X):= rfl
theorem legal_pull :
    Legal (fun (v:A.Obj) (l:Loss v) (u:B.Obj) (i:u.Iso v)=>l.pull i):=by
  refine legal_fun fun I v hv=>plot_fun fun I r0 l hl=>plot_fun fun I r1 u hu=>plot_fun fun I r2 i hi=>?_
  have p := (hl.reindex r1).reindex r2
  have f0 : Plot (fun k => (l (r1 (r2 k))).toFun) := p.1
  have f1 : Plot (fun k => (i k).toFun) := hi.1.1
  refine plot (plot_fun fun _ s _ h => (f0.reindex s).app ((f1.reindex s).app h)) ?_
  exact fun J u x h => p.2 J _ (isInternal_arr u) _ (hi.2.1 J _ (isInternal_arr u) x h)
def owe (i:V.Aut) (a:g.R):Loss V where
  toFun X:= (i X).owe X (min a 0)
  legal_to := legal_fun fun J _ h =>
    (((Pt.legal_owe.map (legal_auto V J)).app (i.legal_to.map h)).app h).app (legal_auto (min a 0) J)
  penalty J x h := (Pt.twoway_owe (i.rich_to J x h) h
    (show Petit (fun _ : J => min a 0) from ⟨legal_fun fun I _ _ => legal_auto (min a 0) I,.all fun _ _ => HEq.rfl⟩)).penalty
  convex _ _ _ p q:=by dsimp only; rw [i.map_seg]; exact Pt.owe_seg _ _ _ _ _ p q
  shift _ _:=by rw [i.map_shift,Pt.owe_shift_shift]
  sort _ _:=by rw [i.map_inf,i.map_sup]; exact Pt.owe_sort ..
  nonneg _:= Pt.owe_nonneg ..
  zero := by
    rw [i.map_zero,Pt.owe_eq_zero]
    simpa only [Pt.shift_zero] using Pt.shift_mono (X:=(0:V.Pt)) le_rfl (min_le_right a 0)
@[simp] theorem owe_apply (i:V.Aut) (a) (X):owe i a X= (i X).owe X (min a 0):= rfl
theorem legal_owe:Legal (@owe _ A):=by
  refine legal_fun fun I v hv=>plot_fun fun I r0 i hi=>plot_fun fun I r1 a ha=>?_
  have p := (Scale.legal_min.map ha).app (legal_auto 0 I)
  have k := hi.reindex r1
  have d := (hv.reindex r0).reindex r1
  have f0 : Plot (fun k => (i (r1 k)).toFun) := k.1.1
  refine plot (plot_fun fun _ s _ h =>
    (((Pt.legal_owe.map (d.reindex s)).app ((f0.reindex s).app h)).app h).app (p.reindex s)) ?_
  exact fun J u x h =>
    (Pt.twoway_owe (k.2.1 J _ (isInternal_arr u) x h) h (p.asLegal.petit.pull _ (isInternal_arr u))).penalty
end Loss
end OAI.NumberTheory.RankCircuits.Arena
end
end
