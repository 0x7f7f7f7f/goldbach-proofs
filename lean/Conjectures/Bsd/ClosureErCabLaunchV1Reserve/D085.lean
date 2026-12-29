import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D083
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
-- OAI.NumberTheory.EllipticRank.Ambient.Gallery.Readout
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
open Gate Gems FQ NSA Growth HX
namespace Production
variable (P:Production) {R T:P.Shape}
set_option synthInstance.maxSize 2048 in
structure Plain (x:P.Ore R):Prop where
  cue:P.Cue x
  size:x.l.size ≤ P.frame.s.M ^ 5
lemma fresh {x:P.Ore R} (h:P.Plain x) {w} (hw:P.frame.Good w)
    (v d t) :
    P.reader.fresh ⟨x.ctx,v,d,t⟩ w = P.cast.x.physical ⟨x.ctx,v,d,t⟩ :=
  (Cast.unwrap (m := P.cast.meets) hw).1.plain _ h.size h.cue
open OAI.NumberTheory.RankCircuits.Flow (Test)
open DeskTheory DeskTheory.Proof
abbrev entryUnit := P.stage.E P.shard
set_option maxHeartbeats 1200000 in
lemma cold {x:P.Ore R} (h:P.Plain x) {w} (hw:P.frame.Good w)
    {A:Type} (f:R.Label → A) :
    P.reader.fresh ⟨x.ctx,none,0,.exact 1 f⟩ w =
      (P.floor x).ent (f ∘ P.call x) / P.entryUnit:=by
  rw [P.fresh h hw]
  simp only [Cast.physical,Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero]
  have e := Kit.cold_scale (P.floor x) 0 (Test.exact 1 (f ∘ P.call x)) P.stage.n_pos.le
  calc
    _ = (P.stage.n:ℝ) * (P.floor x).ent (f ∘ P.call x) / P.stage.Z P.shard :=
      congrArg (· / P.stage.Z P.shard) e
    _ = _:=by
      rw [Stage.Z, entryUnit]
      field_simp [P.stage.n_pos.ne']
def heardEnt (x:P.Ore R) (f:R.Hom T) :=
  (P.floor x).ent (P.hear x f) / P.entryUnit
lemma cold_heard {x:P.Ore R} (h:P.Plain x) {w} (hw:P.frame.Good w)
    (f:R.Hom T):P.frame.feeMap x f w = P.heardEnt x f :=
  P.cold h hw (fun z i => f (z i))
end Production
end OAI.NumberTheory.EllipticRank.Casting
end
end
-- OAI.NumberTheory.EllipticRank.Ambient.Sections.Audition
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
open Gate Gems DeskTheory Real
namespace Production.Panel
variable {z:Production} {S:z.Shape} (p:z.Panel S)
open FQ
variable {R:z.Shape} {x:z.Ore R} {k:z.U} {g:R.Hom p.Sock}
    {f:Flyer z.toScenery}
local instance (z:Production):AddCommMonoid z.Rim.Sig := z.Rim.add.toAddCommMonoid
local instance (z:Production):Module z.frame.g.𝕜 z.Rim.Sig := z.Rim.mod
local instance (z:Production):AddCommMonoid (z.Raw z.shard).Sig :=
  (z.Raw z.shard).add.toAddCommMonoid
lemma released_blend (m:Projects x (p.lot k) g)
    (print:f.Print (z.item k).sku z.tix) (cover:z.Curtained)
    (a:z.Path) :
    p.Blend (z.floor x) (z.n * (f.span a - z.fold))
      (p.replay ∘ z.hear x ((p.spool a).comp g)):=by
  let line := p.replay ∘ z.hear x ((p.spool a).comp g)
  suffices h:∀ j, (∀ t, z.Range (z.n * (f.span a - z.fold)) (line t j))
      ∧ z.Timbre (z.floor x) (fun t => line t j) from
    ⟨fun t j => (h j).1 t, fun j => (h j).2⟩
  intro j
  obtain ⟨i,h,k,t,e⟩ := z.tuner (m.trans (p.projects_pocket _ j))
  have l := Flyer.release cover print t
  have b (t):line t j = z.album (h ((z.floor x).sym i t)) a :=
    (p.replay_spool a _ j).trans (congrArg (z.album · a) (congrFun e t))
  simp only [b]
  exact ⟨fun t => l.span a _, Scenery.timbre_of
    (i := i) (f := fun u => z.album (h u) a) (z.hue_album l.tone a)⟩
end Panel
end Production
end Casting
end EllipticRank
end NumberTheory
end OAI
end
end
-- OAI.NumberTheory.EllipticRank.Ambient.Sections.Polyphony
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
open Gate Gems DeskTheory Real
namespace Production.Panel
variable {z:Production} {S:z.Shape} (p:z.Panel S)
local instance rimAdd106 (z:Production):AddCommMonoid z.Rim.Sig := z.Rim.add.toAddCommMonoid
local instance rimMod106 (z:Production):Module z.frame.g.𝕜 z.Rim.Sig := z.Rim.mod
local instance rawAdd106 (z:Production):AddCommMonoid (z.Raw z.shard).Sig :=
  (z.Raw z.shard).add.toAddCommMonoid
open Glaze
open scoped Classical
def mix (M:z.Beam):p.Line →+ p.Line where
  toFun x j v := z.decode (M.mulVec (z.encode (x j v)))
  map_zero':=by funext j v; simp
  map_add' x y:=by funext j v; simp [Matrix.mulVec_add]
lemma mix_encode (M:z.Beam) (x j v) :
    z.encode (p.mix M x j v) = M.mulVec (z.encode (x j v)) :=
  z.encode.apply_symm_apply _
lemma mix_track (A:Matrix z.L z.L z.K) (x j v) :
    p.mix (z.kit.table A) x j v = Track.act A (x j v) :=
  z.encode.injective (by rw [mix_encode,Kit.table_coord])
lemma mix_nat (m:ℕ) (x):p.mix (m • 1) x = m • x:=by
  funext j v
  apply z.encode.injective
  rw [mix_encode,Matrix.smul_mulVec,Matrix.one_mulVec]
  exact (map_nsmul ..).symm
lemma mix_record (M:z.Beam) (x i) :
    p.record (p.mix M x) i = p.strut M (p.record x i):=by
  apply p.ext
  intro j
  rw [strut_ear,record_ear,record_ear]
  apply (z.Raw z.shard).coord.injective
  funext a
  obtain ⟨s,r⟩ := a
  rw [Scenery.strut_coord]
  simp only [z.record_coord _ (i,s), mix_encode, finsum_eq_sum_of_fintype]
  simp [Matrix.mulVec,dotProduct]
variable {p}
variable {w u:ℝ} {M:z.Beam}
def Budgeted (p:z.Panel S) (M:z.Beam) (u:ℝ) :=
  ∀ w x, p.Box w x → p.Box (w+u) (p.mix M x)
lemma Box.mix {x} (h:p.Box w x) (b:p.Budgeted M u) :
    p.Box (w+u) (p.mix M x) := b _ _ h
lemma Timbre.mix {c:z.StageDoor} {x} (h:p.Timbre c x) (M:z.Beam) :
    p.Timbre c (p.mix M ∘ x) :=
  fun j v => (h j v).by_eq fun _ _ =>
    congrArg (fun t => z.decode (M.mulVec (z.encode t)))
lemma Blend.mix {c:z.StageDoor} {x} (h:p.Blend c w x) (b:p.Budgeted M u) :
    p.Blend c (w+u) (p.mix M ∘ x) :=
  ⟨fun t => (h.range t).mix b, h.timbre.mix M⟩
variable (p)
lemma budgeted_guard (g:Guard u (pushZ M)):p.Budgeted M u:=by
  intro w x h j v i
  rw [mix_encode]
  exact g.box _ (h j v) _
lemma budgeted_track {A:Matrix z.L z.L z.K} (ok:Integral A) :
    p.Budgeted (z.kit.table A) (rowHt A + 2*z.kit.surcharge):=by
  intro w x h j v i
  rw [mix_track,← add_assoc]
  exact z.kit.size_act ok (h j v) _
lemma strut_nat (m:ℕ) (x):p.strut (m • 1) x = m • x:=by
  apply p.ext
  intro j
  rw [strut_ear,map_nsmul]
  apply (z.Raw z.shard).coord.injective
  funext a
  obtain ⟨s,r⟩ := a
  rw [Scenery.strut_coord,map_nsmul]
  simp [finsum_eq_sum_of_fintype,Matrix.one_apply]
lemma strut_nil:p.strut ((2^z.dial.k:ℕ) • 1) = 0:=by
  apply LinearMap.ext
  intro x
  rw [strut_nat,LinearMap.zero_apply]
  apply p.ext
  intro j
  rw [map_nsmul,map_zero]
  apply (z.Raw z.shard).coord.injective
  funext a
  rw [map_nsmul,map_zero]
  change (2^z.dial.k:ℕ) • _ = (0:ZMod (2^z.dial.k:ℕ))
  exact (show ∀ a:ZMod (2^z.dial.k:ℕ), (2^z.dial.k:ℕ) • a = 0 from
    fun a => by rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]) _
end Panel
end Production
end Casting
end EllipticRank
end NumberTheory
end OAI
end
end
-- OAI.NumberTheory.EllipticRank.Ambient.Sections.ZipNotes
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
open Gate Gems DeskTheory Real
namespace Production.Panel
variable {z:Production} {S:z.Shape} (p:z.Panel S)
variable {p}
variable {x y x' y' : p.Line} {u w:ℝ} {m:ℕ}
lemma box_smul (pos:0 < m) :
    p.Box (u + log m) (m • x) ↔ p.Box u x:=by
  simp only [Box,Scenery.Range,Pi.smul_apply,map_nsmul]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro v
  apply forall_congr'
  intro i
  rw [nsmul_eq_mul,exp_add,exp_log (by positivity),
    Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_pos (show (0:ℝ) < m by positivity),
    mul_comm (exp u),mul_le_mul_iff_right₀ (show (0:ℝ) < m by positivity)]
lemma Box.pack {x y:p.Line} (hx:p.Box u x) (hy:p.Box w y) (pos:0 < m) :
    p.Box (max u (w + log m) + 1) (x + m • y) :=
  hx.add ((box_smul pos).mpr hy)
lemma separate (pos:0 < m) (lo:u+4 ≤ log m)
    (hi:max u (w+log m) + 4 ≤ z.dial.k * log 2)
    (hx:p.Box u x) (hy:p.Box w y) (hx' : p.Box u x') (hy' : p.Box w y')
    (e:p.record (x + m • y) = p.record (x' + m • y')) :
    x = x' ∧ y = y':=by
  have l := (hx.pack hy pos).eq_of_record (hx'.pack hy' pos) (by
    rw [← Real.log_lt_log_iff (by positivity) (by positivity),log_pow,
        log_mul (by norm_num) (by positivity),log_exp]
    linarith only [hi,Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]) e
  have h:p.Box (u+1-log m) (y-y'):=by
    rw [← box_smul pos, sub_add_cancel,smul_sub,show m • y = -x + (x' + m • y') by rw [← l]; abel,
      ← add_assoc,add_sub_cancel_right]
    simpa using hx.neg.add hx'
  obtain rfl := sub_eq_zero.mp (h.zero (by linarith))
  exact ⟨add_right_cancel l,rfl⟩
end Panel
end Production
end Casting
end EllipticRank
end NumberTheory
end OAI
end
end
-- OAI.NumberTheory.EllipticRank.Apex.Leak.Roll
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
namespace Roll
variable {k:ℕ}
def read (x:Bits k) (j:Fin k):Dig :=
  finFunctionFinEquiv.symm ⟨x.val,x.val_lt⟩ j
lemma sum_read (x:Bits k) :
    ∑ j, ((read x j).val:Bits k) * 2 ^ j.val = x:=by
  convert congrArg (fun n:ℕ => (n:Bits k)) (finFunctionFinEquiv_apply
    (finFunctionFinEquiv.symm (⟨x.val,x.val_lt⟩ : Fin (2^k)))).symm using 1
  · push_cast; rfl
  · simp
lemma ext {x y:Bits k} (h:∀ j, read x j = read y j):x = y:=by
  rw [← sum_read x, ← sum_read y]
  simp_rw [h]
lemma vanish {n:ℕ} (e:k ≤ n):(2:Bits k)^n = 0:=by
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    (ZMod.natCast_eq_zero_iff (2^n) (2^k)).mpr (pow_dvd_pow 2 e)
lemma two_dies:(2:Bits k)^(k-1) + (2:Bits k)^(k-1) = 0:=by
  rw [← mul_two, ← pow_succ]
  exact vanish (by omega)
lemma cases (x:Dig):x = 0 ∨ x = 1:=by
  fin_cases x
  · exact .inl rfl
  · exact .inr rfl
def lift (_j:Fin k):Dig →+ Bits k where
  toFun x := (x.val:Bits k) * 2^(k-1)
  map_zero':=by simp
  map_add' x y:=by
    rcases cases x with rfl|rfl
    · simp
    rcases cases y with rfl|rfl
    · simp
    change (↑(0:ℕ):Bits k) * _ = (↑(1:ℕ):Bits k) * _ + (↑(1:ℕ):Bits k) * _
    simp [two_dies (k := k)]
lemma inj (j:Fin k):Function.Injective (lift j):=by
  rw [injective_iff_map_eq_zero]
  intro x e
  rcases cases x with rfl|rfl
  · rfl
  change (↑(1:ℕ):Bits k) * _ = _ at e
  rw [Nat.cast_one, one_mul] at e
  have := j.pos
  have:(2:ℕ)^(k-1) < 2^k := pow_lt_pow_right₀ (by decide) (by omega)
  exact (this.not_ge (Nat.le_of_dvd (by positivity)
    ((ZMod.natCast_eq_zero_iff ..).mp (by push_cast;exact e)))).elim
lemma link (j:Fin k) (x y:Dig) :
    lift j (x*y) = lift j x * y.val:=by
  rcases cases y with rfl|rfl
  · simp
  rw [mul_one,show (1:Dig).val=1 from rfl,Nat.cast_one,mul_one]
def scale (j:Fin k):Bits k := 2^(k-1-j.val)
def low (j:Fin k) (x:Bits k):Bits k :=
  ∑ i, if i < j then ((read x i).val:Bits k) * 2 ^ i.val * scale j else 0
lemma peel (j:Fin k) (x:Bits k) :
    scale j * x = low j x + lift j (read x j):=by
  nth_rw 1 [mul_comm, ← sum_read x]
  rw [Finset.sum_mul,low,
    show lift j (read x j) = ∑ i, if i = j then lift j (read x j) else 0 by simp,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rcases lt_trichotomy i j with l|rfl|l
  · rw [ite_eq_left l,ite_eq_right l.ne,add_zero]
  · rw [ite_eq_right (lt_irrefl _),ite_eq_left rfl,zero_add,scale,mul_assoc,
      ← pow_add,show i.val+_ = k-1 by omega]
    rfl
  · rw [ite_eq_right (not_lt.mpr l.le),ite_eq_right l.ne',zero_add,scale,mul_assoc,
      ← pow_add,vanish (by omega),mul_zero]
end Roll
end OAI.NumberTheory.EllipticRank.Apex
end
end
-- OAI.NumberTheory.EllipticRank.LEX.Declare
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open OAI.NumberTheory.RankCircuits.Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField
namespace Env
variable {E:Env}
namespace Trace
variable {v:E.Mode} {X Y:Test (E.port v) E.Ω} {x:ℝ} {A B:Exact E.Ω}
lemma Discount.of_bill (τ:E.Trace)
    (h:∀ᶠ c in E.charts, ∀ᶠ κ in τ.far, ∀ T,
      τ.bill c v (X+T) κ ≤ τ.bill c v (Y+T) κ + x) :
    τ.Discount v X Y x :=
  fun _ l => h.mono fun _ g => g.mono fun _ k T =>
    (k T).trans (add_le_add le_rfl l.le)
lemma Discount.of_raw (τ:E.Trace)
    (h:∀ᶠ c in E.charts, ∀ᶠ κ in τ.far, ∀ T, widen (τ.prolog c κ) ≤ T →
      c.q v (τ.origin κ) (T + X) ≤ c.q v (τ.origin κ) (T + Y) + x) :
    τ.Discount v X Y x:=by
  apply of_bill
  filter_upwards [h] with c g
  filter_upwards [g] with κ k
  intro T
  rw [add_comm X,add_comm Y,bill_eq,bill_eq,← add_assoc,← add_assoc _ T Y]
  linarith only [k (widen (τ.prolog c κ)+T) Test.fst_le]
lemma Discount.prefetch (τ:E.Trace)
    (h:∀ᶠ c in E.charts, ∀ᶠ κ in τ.far, X ≤ widen (τ.prolog c κ) + Y) :
    τ.Discount v X Y 0 :=
  .of_raw τ (h.mono fun c g => g.mono fun κ k T t => by
    rw [add_zero]
    exact c.mono _ _ (Test.add_le.mpr ⟨Test.fst_le,k.trans (add_le_add t le_rfl)⟩))
lemma May.of_raw (τ:E.Trace)
    (h:∀ᶠ c:E.Chart in E.charts, ∀ v u (T:Test (E.port v) E.Ω),
      c.q v u (T + widen A) ≤ c.q v u (T + widen B) + x) :
    τ.May A B x :=
  of_discount fun v => .of_raw τ (h.mono fun _ g => .of_forall fun _ T _ => g v _ T)
lemma May.prefetch (τ:E.Trace)
    (h:∀ᶠ c in E.charts, ∀ᶠ κ in τ.far, A ≤ τ.prolog c κ + B) :
    τ.May A B :=
  of_discount fun _ => .prefetch τ (h.mono fun _ g =>
    g.mono fun _ l => by rw [← map_add]; exact Test.widen_mono l)
lemma Discount.of_ctx (τ:E.Trace)
    (h:∀ᶠ c:E.Chart in E.charts, ∀ u T,
      c.ctx.Q v (fun _ => u) (T + (X.dil E.D).pull c.emb) ≤
        c.ctx.Q v (fun _ => u) (T + (Y.dil E.D).pull c.emb) + x * E.Z) :
    τ.Discount v X Y x:=by
  apply of_raw
  filter_upwards [h] with c g
  refine .of_forall fun _ T _ => ?_
  unfold Chart.q
  rw [div_le_iff₀ E.Z_pos, add_mul, div_mul_cancel₀ _ E.Z_pos.ne']
  simp only [Test.add_dil, Test.add_pull]
  exact g _ _
local instance cabLaunchInst0155x1:(fun {t:Sort _} (_:t) => t) (@Kit.flow_laws) := @Kit.flow_laws
lemma May.cap (τ:E.Trace) {F:Type} {f:E.Ω → F}
    (h:∀ᶠ c:E.Chart in E.charts, c.e f ≤ x)
    {a b:ℝ} (l:a ≤ b) :
    τ.May (tap f b) (tap f a) ((b-a)*x):=by
  refine of_discount fun v => .of_ctx τ ?_
  filter_upwards [h] with c g
  intro u T
  simp only [tap,widen_exact,Test.exact_dil,Test.exact_pull]
  have p := sub_nonneg.mpr l
  have k := c.ctx.Q_growth v (fun _ => u) T (f := f ∘ c.emb) (d := E.D*a)
    le_rfl (mul_nonneg E.D_pos.le p)
  rw [Test.exact_shift,show E.D*a + E.D*(b-a) = E.D*b by ring] at k
  refine k.trans (add_le_add le_rfl ?_)
  unfold Chart.e at g
  rw [← mul_div_assoc, div_le_iff₀ E.Z_pos] at g
  linarith only [mul_le_mul_of_nonneg_left g p]
lemma may_pad (τ:E.Trace) {a} (h:∀ᶠ c in E.charts, Spot.key a ∈ c) (d) :
    τ.May (tap a.pad d) (tap a.arg d):=by
  refine Trace.May.of_discount fun v => .of_raw τ ?_
  filter_upwards [h, eventually_sound] with c m g
  filter_upwards [τ.far_z.eventually (eventually_ge_atTop d)] with κ l
  intro T t
  simp only [tap,widen_exact,add_zero]
  have r:tap a.res d ≤ τ.prolog c κ :=
    (Test.exact_mono l).trans ((Chart.part m _ _).trans Test.fst_le)
  have gift:c.Gift v (τ.origin κ) (T + .exact d a.arg) (.exact d a.pad) :=
    .pad g m (.le Test.snd_le) (.le ((Test.widen_mono r).trans (t.trans Test.fst_le)))
  exact (c.mono _ _ (add_le_add Test.fst_le le_rfl)).trans (gift _ le_rfl)
end Trace
namespace Enabled
variable {k:E.Kind} {f:E.Ω → E.Arg k}
lemma pad (h:Enabled k f) (τ:E.Trace) (d) :
    τ.May (tap (E.split k f) d) (tap f d):=by
  by_cases const:∀ x y, f x = f y
  · rw [split_of_const const]
    exact .le (Test.exact_le.mpr fun _ _ _ => rfl)
  push Not at const
  obtain ⟨n,u,j⟩ := h.support.exists_first const
  rw [j.split_eq, ← j.2.1]
  exact τ.may_pad (h.key_charts j) d
lemma live (h:Enabled k f) (τ:E.Trace):τ.Live (tap f) (E.split k f) :=
  Trace.Knows.mk'
    (fun _ b => Based.exact_iff.mpr ((Based.exact_iff.mp b).split h))
    (h.pad τ)
lemma residual (h:Enabled k f) (τ:E.Trace) (d) :
    τ.May (tap (fun x => E.residual k (f x) (E.split k f x)) d) 0:=by
  by_cases const:∀ x y, f x = f y
  · rw [split_of_const const]
    exact .le (Test.exact_le.mpr fun _ _ _ => congrArg₂ _ (const _ _) rfl)
  push Not at const
  obtain ⟨n,u,j⟩ := h.support.exists_first const
  rw [j.split_eq, ← j.2.1]
  refine .prefetch τ ?_
  filter_upwards [h.key_charts j] with c m
  filter_upwards [τ.far_z.eventually (eventually_ge_atTop d)] with κ l
  rw [add_zero]
  exact (Test.exact_mono l).trans ((Chart.part m _ _).trans Test.fst_le)
end Enabled
lemma Trace.Live.split {k:E.Kind} {f:E.Ω → E.Arg k}
    {τ:E.Trace} {A} (l:τ.Live A f) (h:Enabled k f) :
    τ.Live A (E.split k f) := (h.live τ).trans l
end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
-- OAI.NumberTheory.RankCircuits.Torque.Relay.Carry
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V W U:C.Obj}
namespace HX.Obj.Flag
variable (X:V.Flag) (Y:W.Flag) (Z:U.Flag)
lemma leak_pair (f:(HX.Hom (V) (W))) (g:(HX.Hom (V) (U))) :
    X.leak (f.pair g) (Y.prod Z) ≤ X.leak f Y + X.leak g Z:=by
  rw [leak_layer,leak_layer,leak_layer,← Piece.integral_add]
  apply Piece.integral_le
  intro t
  simp only [Piece.add_val,leakDensity_val]
  rw [cut_prod, ←Sub.leak_prod]
  apply Sub.leak_mono_left
  rw [Hom.image_le_iff]
  intro w hw
  rw [Hom.pair_apply,Sub.mem_prod,El.fst_pair,El.snd_pair]
  exact ⟨Hom.mem_image.mpr ⟨_,hw,rfl⟩, Hom.mem_image.mpr ⟨_,hw,rfl⟩⟩
lemma leak_copair (f:(HX.Hom (V) (U))) (g:(HX.Hom (W) (U))) :
    (X.prod Y).leak (f.copair g) Z ≤ X.leak f Z + Y.leak g Z:=by
  rw [leak_layer,leak_layer,leak_layer,← Piece.integral_add]
  apply Piece.integral_le
  intro t
  simp only [Piece.add_val,leakDensity_val]
  rw [cut_prod]
  refine le_trans ?_ (Sub.leak_sup_le _ _ _ _)
  rw [sup_idem]
  apply Sub.leak_mono_left
  rw [Hom.image_le_iff]
  intro w hw
  rw [Sub.mem_prod] at hw
  rw [Hom.copair_apply,Sub.mem_sup]
  exact ⟨_, Hom.mem_image.mpr ⟨_,hw.1,rfl⟩, _, Hom.mem_image.mpr ⟨_,hw.2,rfl⟩, rfl⟩
def dbl (X:V.Flag) := X.prod X
lemma dbl_prod (X:V.Flag):X.dbl = X.prod X := rfl
end HX.Obj.Flag
namespace Pas.Board.Covers
variable {S:NSA.Obj.{0}} [HIdx S] {b:Board S V} {ok}
  (h:b.Covers ok) (p:Bit S)
def send (X:V.Flag) := h.relay p • X.dbl
lemma return_send (X:V.Flag):h.relay p • h.send p X = X.dbl :=
  h.return_relay ..
lemma relay_le {X Y:Bool → V.Flag}
    (e:∀ i j t, (b.leg p i j).image ((X i).cut t) ≤ (Y j).cut t) (t) :
    (h.relay p • (X false).prod (X true)).cut t ≤ ((Y false).prod (Y true)).cut t:=by
  change ((h.relay p).move _).cut _ ≤ _
  rw [Iso.cut_move,Flag.cut_prod,Flag.cut_prod,Hom.image_le_iff]
  intro w hw
  rw [Sub.mem_prod] at hw
  simp only [h.relay_hom,remix_apply,Sub.mem_prod, El.fst_pair,El.snd_pair]
  constructor <;> exact Sub.add_mem _ (Hom.image_le_iff.mp (e _ _ t) hw.1) (Hom.image_le_iff.mp (e _ _ t) hw.2)
lemma send_eq (X:V.Flag) (Y:Bool → V.Flag)
    (e:∀ i j t, (b.leg p i j).image (X.cut t) ≤ (Y j).cut t)
    (f:∀ i j t, (b.leg p i j).image ((Y i).cut t) ≤ X.cut t) :
    h.send p X = (Y false).prod (Y true):=by
  apply HX.Obj.Flag.ext
  intro t
  apply le_antisymm (h.relay_le p (X := fun _ => X) e t)
  rw [← h.return_relay p ((Y false).prod (Y true))]
  change ((h.relay p).move _).cut _ ≤ ((h.relay p).move _).cut _
  rw [Iso.cut_move,Iso.cut_move]
  exact Hom.image_mono _ (h.relay_le p (Y := fun _ => X) f t)
lemma relay_over (X Y:Bool → V.Flag) {r:G.R}
    (e:∀ i j, (X i).leak (b.leg p i j) (Y j) ≤ r) :
    (h.relay p • (X false).prod (X true)).over ((Y false).prod (Y true)) ≤ 4*r:=by
  change ((h.relay p).move _).over _ ≤ _
  rw [← Iso.leak_eq_over,h.relay_hom, remix]
  refine (Flag.leak_pair ..).trans ?_
  have l j := ((X false).leak_copair (X true) (Y j) ..).trans
    (add_le_add (e false j) (e true j))
  exact (add_le_add (l false) (l true)).trans_eq (by ring)
end Pas.Board.Covers
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.EllipticRank.Ambient.Blues.StageRight
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square Gate Gems FQ
open DeskTheory
namespace Production.Panel
variable {P:Production} {S:P.Shape} (F:P.Panel S)
  {B:P.Shape} (x:P.Ore B)
abbrev voiced (f:B.Hom S):(P.floor x).Ω → F.Line :=
  F.replay ∘ P.hear x f
lemma voiced_record (f:B.Hom S) (a) :
    F.record (F.voiced x f a) = P.hear x f a :=
  F.record_replay _
variable {x}
lemma active {k g} {l:Flyer P.toScenery}
    (m:Projects x (F.lot k) g)
    (stamp:l.Print (P.item k).sku P.tix) (cover:P.Curtained)
    (j:F.T) :
    ∃ (i:(P.floor x).I)
      (s:P.theater.P.flow.Sym ((P.floor x).desk i) → P.Satchel.Label)
      (h:Function.Injective s),
      l.Released (r := P.shard) ⟨_,s,h⟩ ∧
      ∀ a t, F.voiced x ((F.spool a).comp g) t j =
        P.album (s ((P.floor x).sym i t)) a:=by
  obtain ⟨i,s,h,d,e⟩ := P.tuner (m.trans (F.projects_pocket _ j))
  exact ⟨i,s,h, Flyer.release cover stamp d, fun a t =>
    (F.replay_spool a _ j).trans (congrArg (P.album · a) (congrFun e t))⟩
end Production.Panel
namespace Flyer
variable {z:Scenery} {r:Shard} {l:Flyer z}
    {p:z.Demo r}
lemma Released.linear (h:l.Released p) (i)
    (span:∀ j ≠ i, l.span (.inl j) = 0) (u) :
    l.flicker (p.signal u) =
      z.sing (z.album (p.signal u) (.inr 0)) -
      z.play (l.A i) (z.sing (z.album (p.signal u) (.inl i))):=by
  unfold Flyer.flicker
  rw [Finset.sum_eq_single i]
  · intro j _ ne
    rw [h.zero (span j ne),map_zero,map_zero]
  · simp
end Flyer
end Casting
end EllipticRank
end NumberTheory
end OAI
end
end
-- OAI.NumberTheory.EllipticRank.Ambient.Marina.DialPrice
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
open Gate Gems FQ NumberField WPrism DeskTheory
open OAI.NumberTheory.RankCircuits.Flow (Test)
namespace Production
variable (P:Production) {R:P.Shape} {p:Nat.Primes}
abbrev dialFee (p:Nat.Primes) (a:FinEmb P.K p → ℝ) :=
  (∑ v, wt P.K * a v) / P.stage.Z P.shard
variable (x:P.Ore R) {r:FQ.Voice R}
open Classical in
def earshot (t:P.frame.Cmd r) (v:FinEmb P.K p) :
    Sheet P.scene p (P.floor x).Ω :=
  if h:p ∈ P.primes then
    (((t (P.emb h v)).shift P.frame.depth).retime (P.n * ·)).pull (r.code ∘ P.call x)
  else 0
lemma earshot_add (t u:P.frame.Cmd r) (v:FinEmb P.K p) :
    P.earshot x (t+u) v = P.earshot x t v + P.earshot x u v:=by
  unfold earshot
  by_cases h:p ∈ P.primes
  · simp [h,Test.add_shift,Test.add_retime,Test.add_pull]
    erw [Test.add_shift,Test.add_retime,Test.add_pull]
    rfl
  · simp [h]
def fee (p:Nat.Primes) (t:P.frame.Cmd r) :=
  P.dialFee p fun v => rate (P.floor x) v (P.earshot x t v)
variable {x}
set_option maxHeartbeats 1100000 in
lemma heard_once (hp:p ∈ P.primes) (h:P.Plain x) {w} (hw:P.frame.Good w)
    (t:P.frame.Cmd r) (v:FinEmb P.K p) :
    P.reader.fresh (P.frame.beam x t (P.emb hp v)) w =
      rate (P.floor x) v (P.earshot x t v) / P.stage.Z P.shard:=by
  unfold Frame.beam
  refine (P.fresh h hw (some (P.emb hp v)) 0 (((t (P.emb hp v)).shift P.frame.depth).pull r.code)).trans ?_
  simp [earshot, hp]
  simp only [Cast.physical,Pi.zero_apply,zero_mul,mul_zero,Finset.sum_const_zero,add_zero]
  let T := (t (P.emb hp v)).shift P.frame.depth
  change rate (P.floor x) v (((T.pull r.code).retime (P.n * ·)).pull (P.call x)) /
    P.stage.Z P.shard = _
  rw [Test.pull_retime,Test.pull_pull]
lemma meter (hp:p ∈ P.primes) (h:P.Plain x) {w} (hw:P.frame.Good w)
    (t:P.frame.Cmd r):P.frame.meter p x t w = P.fee x p t:=by
  change ∑ v ∈ P.group p, wt P.K * P.reader.fresh _ w = _
  rw [P.group_eq hp,Finset.sum_map]
  rw [fee,dialFee,Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [P.heard_once hp h hw, ← mul_div_assoc]
lemma dial_mono {a b} (h:∀ v, a v ≤ b v):P.dialFee p a ≤ P.dialFee p b:=by
  apply div_le_div_of_nonneg_right _ (P.stage.Z_pos _).le
  exact Finset.sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_left (h v) (by unfold wt; positivity)
def Bonus (x:P.Ore R) (p:Nat.Primes) (t u:P.frame.Cmd r) :=
  ∀ v:FinEmb P.K p,
    Pays (P.floor x) v (P.earshot x t v) (P.earshot x u v) 0
set_option maxHeartbeats 1800000 in
lemma bonus_le {t u:P.frame.Cmd r} (h:P.Bonus x p t u) :
    P.fee x p (t+u) ≤ P.fee x p t:=by
  unfold fee
  apply P.dial_mono
  intro v
  rw [P.earshot_add]
  have m:=h v 0
  erw [add_zero,add_zero] at m
  exact m
end Production
end OAI.NumberTheory.EllipticRank.Casting
end
end
-- OAI.NumberTheory.EllipticRank.Ambient.Sections.Concertino
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
open Gate Gems DeskTheory Real
namespace Production.Panel
variable {z:Production} {S:z.Shape} (p:z.Panel S)
open FQ
open scoped Classical
abbrev duo (k l:z.U) := (p.lot k).prod (p.lot l)
abbrev Twin := p.Sock.prod p.Sock
local instance:Module z.frame.g.𝕜 p.Sock.Sig := p.Sock.mod
def linkLeft (a:z.Path):p.Twin.Hom S :=
  (p.spool a).comp (LinearMap.fst ..)
def linkRight (b:z.Path):p.Twin.Hom S :=
  (p.spool b).comp (LinearMap.snd ..)
def zip (a b:z.Path) (M:z.Beam):p.Twin.Hom S :=
  p.linkLeft a + (p.strut M).comp (p.linkRight b)
abbrev stems (k l:z.U) (s:p.Twin.Hom S) := p.replay ∘ z.hear (p.duo k l) s
variable {k l:z.U} {f g:Flyer z.toScenery}
variable (x:f.Print (z.item k).sku z.tix) (y:g.Print (z.item l).sku z.tix)
  (h:z.Curtained)
include h x in
lemma blendLeft (a:z.Path) :
    p.Blend (z.floor (p.duo k l)) (z.n * (f.span a - z.fold))
      (p.stems k l (p.linkLeft a)) :=
  p.released_blend (Projects.fst ..) x h a
include h y in
lemma blendRight (b:z.Path) :
    p.Blend (z.floor (p.duo k l)) (z.n * (g.span b - z.fold))
      (p.stems k l (p.linkRight b)) :=
  p.released_blend (Projects.snd ..) y h b
lemma hear_zip (a b M) (t:(z.floor (p.duo k l)).Ω) :
    z.hear (p.duo k l) (p.zip a b M) t =
      p.record (p.stems k l (p.linkLeft a) t + p.mix M (p.stems k l (p.linkRight b) t)):=by
  funext i
  simp only [stems,Function.comp_apply,map_add,Pi.add_apply,mix_record,record_replay]
  rfl
include x y h
lemma hear_cap [Laws z.theater.P] (a b) {u:ℝ} {M} (B:p.Budgeted M u)
    (nn:0 ≤ f.span a) :
    (z.floor (p.duo k l)).ent (z.hear _ (p.zip a b M)) / z.stage.E z.shard ≤
      Nat.card p.T * (max (f.span a) (g.span b + u/z.n) + 3/z.n):=by
  have n := z.stage.n_pos
  change 0 < (z.n:ℝ) at n
  let w := max (f.span a) (g.span b + u/z.n)
  have wn := nn.trans (le_max_left (b := g.span b + u/z.n) _)
  have r:z.n * (f.span a - z.fold) ≤ z.n * w :=
    mul_le_mul_of_nonneg_left ((sub_le_self _ z.fold_pos.le).trans (le_max_left _ _)) n.le
  have s:z.n * (g.span b - z.fold) + u ≤ z.n * w:=by
    rw [← div_le_iff₀' n,add_div,mul_div_cancel_left₀ _ n.ne']
    exact (add_le_add_left (sub_le_self _ z.fold_pos.le) _).trans (le_max_right _ _)
  have c := ((p.blendLeft x h a).add ((p.blendRight y h b).mix B)).mono
    (add_le_add_left (max_le r s) 1)
  rw [funext (p.hear_zip a b M)]
  apply (c.record_cap (by positivity)).trans
  rw [add_assoc,add_div,mul_div_cancel_left₀ _ n.ne']
  norm_num [w]
lemma hear_recover (a:z.Path) (m:ℕ) (pos:0 < m)
    (empty:∀ i, i ≠ a → f.span i = 0 ∧ g.span i = 0)
    (lo:z.n * (f.span a - z.fold) + 4 ≤ log m)
    (hi:max (z.n * (f.span a - z.fold)) (z.n * (g.span a - z.fold) + log m) + 4 ≤
      z.dial.k * log 2) :
    Function.Injective (z.hear (p.duo k l) (p.zip a a (m • 1))):=by
  intro t s e
  rw [p.hear_zip,p.hear_zip,p.mix_nat,p.mix_nat] at e
  suffices E:∀ i, p.stems k l (p.linkLeft i) t = p.stems k l (p.linkLeft i) s ∧
      p.stems k l (p.linkRight i) t = p.stems k l (p.linkRight i) s by
    apply z.call_injective
    funext j
    apply Prod.ext
    · apply p.spool_ext
      intro i
      have h := congrArg p.record (E i).1
      simp only [stems,Function.comp_apply,record_replay] at h
      exact congrFun h j
    · apply p.spool_ext
      intro i
      have h := congrArg p.record (E i).2
      simp only [stems,Function.comp_apply,record_replay] at h
      exact congrFun h j
  intro i
  have L := (p.blendLeft (l := l) x h i).range
  have R := (p.blendRight (k := k) y h i).range
  by_cases eq:i = a
  · subst i
    exact separate pos lo hi (L t) (R t) (L s) (R s) e
  rw [(empty i eq).1] at L
  rw [(empty i eq).2] at R
  have neg:z.n * (0 - z.fold) < 0 :=
    mul_neg_of_pos_of_neg z.stage.n_pos (sub_neg.mpr z.fold_pos)
  rw [(L t).zero neg,(L s).zero neg,(R t).zero neg,(R s).zero neg]
  exact ⟨rfl,rfl⟩
end Panel
end Production
end Casting
end EllipticRank
end NumberTheory
end OAI
end
end
-- OAI.NumberTheory.EllipticRank.LEX.Start
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open OAI.NumberTheory.RankCircuits.Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField
namespace Env
variable {E:Env}
variable {P:Flow.Ports} {s:Finset E.Root} {v:E.Mode}
namespace Chart
def feed (c:E.Chart) (t:E.Spot → ℝ):Exact E.Ω :=
  ∑ p ∈ c, Test.exact (t p) p.sym
lemma scoped_feed (c:E.Chart) (t):Scoped c (c.feed t) :=
  Scoped.sum_iff.mpr fun _ m => Scoped.exact_iff.mpr (Uses.spot m)
lemma ready_feed (c:E.Chart) (v:E.Mode) {u:ℝ} (T)
    {t:E.Spot → ℝ} (h:∀ p ∈ c, u ≤ t p) :
    c.q v u (widen (c.feed t) + T) =
      c.atQ v t T + ∑ p ∈ c, (t p - u)*p.e:=by
  rw [add_comm]
  simpa [feed] using ready c v u T h
lemma read_le_feed (c:E.Chart) (d):tap c.read d ≤ c.feed (fun _ => d) :=
  Test.exact_le.mpr fun _ _ a => funext fun p => a.eq (Test.le_sum
    (T := fun p => Test.exact d p.sym) p.2)
lemma le_feed {c:E.Chart} {X:Exact E.Ω} (h:Scoped c X) (d) :
    X.stamp d ≤ c.feed (fun _ => d):=by
  induction X using Test.plain_induction with
  | zero => exact Test.nonneg
  | exact =>
    exact Test.exact_le.mpr fun _ _ a => Scoped.exact_iff.mp h fun _ m =>
      a.eq (Test.le_sum (T := fun p => Test.exact d p.sym) m)
  | add _ _ i j =>
    rw [Test.add_stamp]
    obtain ⟨g,k⟩ := Scoped.add_iff.mp h
    exact Test.add_le.mpr ⟨i g,j k⟩
@[simp] lemma roots_feed (s:Finset E.Root) (d) :
    (roots s).feed (fun _ => d) = rootsTest s d:=by
  unfold feed roots
  rw [Finset.sum_map]; rfl
@[simp] lemma feed_stamp (c:E.Chart) (t) (d) :
    (c.feed t).stamp d = c.feed (fun _ => d):=by simp [feed]
lemma sum_roots_e (s:Finset E.Root) :
    ∑ p ∈ roots s, p.e = ∑ r ∈ s, r.e:=by
  rw [roots,Finset.sum_map]; rfl
lemma roots_inc (s:Finset E.Root) (v:E.Mode) {w:ℝ} (h:0 ≤ w) (z T) :
    (roots s).inc v w z T = (roots s).q v (-w) T:=by
  have e:(roots s).lead w z = (roots s).feed (fun _ => -w):=by
    unfold lead feed roots
    rw [Finset.sum_map,Finset.sum_map]; rfl
  rw [inc,e,ready_feed _ _ _ (fun _ _ => show -(2*w) ≤ -w by linarith),
    atQ_const,add_sub_assoc,add_eq_left]
  unfold tax roots
  rw [sub_eq_zero,Finset.sum_map,Finset.sum_map]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [show -w - -(2*w) = w by ring]
  rfl
end Chart
@[simp] lemma rootsTest_stamp (s:Finset E.Root) (d b) :
    (rootsTest s d).stamp b = rootsTest s b:=by simp [rootsTest]
lemma scoped_rootsTest (s:Finset E.Root) (d) :
    Scoped (Chart.roots s) (rootsTest s d):=by
  simpa using (Chart.roots s).scoped_feed (fun _ => d)
lemma Scoped.based {T:Test P E.Ω} {c:E.Chart} {s:Set E.Root}
    (h:Scoped c T) (g:c.Sound) (w:c.Within s):Based s T :=
  fun _ m => ⟨_,g,w,h _ m⟩
lemma Scoped.roots_based {T:Test P E.Ω} (h:Scoped (Chart.roots s) T) :
    Based s T := h.based (Chart.sound_roots _) (Chart.within_roots _)
namespace Trace
@[simp] lemma roots_start (s:Finset E.Root):(start s).roots = s := rfl
@[simp] lemma rows_start (s:Finset E.Root):(start s).rows = [] := rfl
@[simp] lemma earned_start (s:Finset E.Root):(start s).earned = 0 := rfl
@[simp] lemma credit_start (s:Finset E.Root) (v):(start s).credit v = 0:=by
  cases v <;> rfl
@[simp] lemma frozen_start (s:Finset E.Root) (κ):(start s).frozen κ = 0 := rfl
@[simp] lemma fee_start (s:Finset E.Root) (κ) :
    (start s).fee κ = (start s).w κ * ∑ r ∈ s, r.e:=by simp [fee,feesAt]
lemma bill_start (s:Finset E.Root) (c:E.Chart) (v T κ) :
    (start s).bill c v T κ =
      c.inc v ((start s).w κ) ((start s).z κ) T - (start s).w κ * ∑ r ∈ s, r.e:=by
  simp [bill]
lemma start_limit {T:Test (E.port v) E.Ω} (h:Scoped (Chart.roots s) T) (t:E.Spot → ℝ) :
    (start s).Limit v (widen ((Chart.roots s).feed t) + T)
      ((Chart.roots s).atQ v t T + ∑ p ∈ Chart.roots s, t p * p.e):=by
  have g:(start s).Holds (Chart.roots s) := ⟨Chart.sound_roots _, by simp⟩
  refine (g.limit_iff ((Scoped.widen_iff.mpr (Chart.scoped_feed _ t)).add h)).mpr ?_
  apply tendsto_const_nhds.congr'
  obtain ⟨b,low⟩ := ((Chart.roots s).finite_toSet.image t).bddBelow
  filter_upwards [(start s).far_pos, (start s).far_w.eventually (eventually_ge_atTop (-b))]
    with κ pos l
  rw [bill_start,Chart.roots_inc _ _ pos.1.le,
    Chart.ready_feed _ _ _ (fun _ m => (neg_le.mp l).trans (low (Set.mem_image_of_mem _ m)))]
  simp only [sub_neg_eq_add,add_mul, Finset.sum_add_distrib, ← Finset.mul_sum,Chart.sum_roots_e]
  ring
lemma start_q {T:Test (E.port v) E.Ω} (h:Scoped (Chart.roots s) T) (t:E.Spot → ℝ) :
    (start s).q v (widen ((Chart.roots s).feed t) + T) =
      (Chart.roots s).atQ v t T + ∑ p ∈ Chart.roots s, t p * p.e :=
  (start_limit h t).q_eq
lemma start_q_roots {T:Test (E.port v) E.Ω} (h:Scoped (Chart.roots s) T) (d) :
    (start s).q v (widen (rootsTest s d) + T) =
      (Chart.roots s).q v d T + d * ∑ r ∈ s, r.e:=by
  simpa [← Finset.mul_sum, Chart.sum_roots_e] using start_q h (fun _ => d)
lemma price_roots (s:Finset E.Root) (d) (v) :
    (start s).q v (widen (rootsTest s d)) = d * ∑ r ∈ s, r.e:=by
  simpa using start_q_roots (s := s) (v := v) Scoped.zero d
lemma good_roots (s:Finset E.Root) (d):(start s).Good (rootsTest s d) where
  supported:=by simp [Supported]
  based := (scoped_rootsTest s d).roots_based
  base v:=by
    simpa using start_limit (s := s) (v := v) Scoped.zero (fun _ => 0)
lemma knows_roots (τ:E.Trace) {A} (h:Scoped (Chart.roots s) A) (d) :
    τ.Knows A (rootsTest s d) :=
  .blind (by simpa using Chart.le_feed h 0)
lemma live_uses {τ:E.Trace} {A:Exact E.Ω} {c:E.Chart}
    {F:Type} {f:E.Ω → F} (h:Uses c f)
    (l:∀ p ∈ c, τ.Live A p.sym):τ.Live A f :=
  (Knows.sum l).down (Test.exact_le.mpr fun _ _ a =>
    h fun _ m => a.eq (Test.le_sum (T := fun p => Test.exact 0 p.sym) m))
lemma live_spot (τ:E.Trace) {c:E.Chart} (g:c.Sound) (w:c.Within s)
    (d) (p) (m:p ∈ c):τ.Live (rootsTest s d) p.sym:=by
  induction p using (measure (Spot.level (E := E))).wf.induction with
  | h p ih =>
    cases p with
    | root r =>
      exact τ.knows_roots (Scoped.exact_iff.mpr (Uses.spot (Chart.mem_roots.mpr (w _ m)))) d
    | key a =>
      obtain ⟨leg,arg⟩ := g a m
      have free:τ.Live (tap a.arg) a.pad :=
        Knows.mk' (fun _ b => Based.exact_iff.mpr ((Based.exact_iff.mp b).pad leg))
          (τ.may_pad (g.charts.mono fun _ l => l m))
      let c' := c.filter fun p => p.level ≤ a.n
      have u:Uses c' a.arg := arg.level fun _ t l => Finset.mem_filter.mpr ⟨t,l⟩
      refine free.trans (live_uses u fun p m' => ?_)
      obtain ⟨t,l⟩ := Finset.mem_filter.mp m'
      exact ih p (Nat.lt_succ_of_le l) t
lemma live_on (τ:E.Trace) {F:Type} {f:E.Ω → F}
    (h:On s f) (d):τ.Live (rootsTest s d) f:=by
  obtain ⟨_,g,w,u⟩ := h
  exact live_uses u (τ.live_spot g w d)
lemma knows_based (τ:E.Trace) {A} (h:Based s A) (d):τ.Knows A (rootsTest s d):=by
  induction A using Test.plain_induction with
  | zero => exact .zero
  | exact => exact (τ.live_on (Based.exact_iff.mp h) d).tap _
  | add _ _ i j =>
    obtain ⟨l,r⟩ := Based.add_iff.mp h
    exact (i l).add (j r)
lemma good_start {A} (h:Based s A) (l:rootsTest s 0 ≤ A.stamp 0) :
    (start s).Good A :=
  (good_roots s 0).transfer ((start s).knows_based h _) (.blind (by simpa))
lemma valid_start {T} (h:Based s T) (l:widen (rootsTest s 0) ≤ T.stamp 0) :
    (start s).Valid v T :=
  (good_roots s 0).contains ((start s).knows_based (Based.solid_iff.mpr h) _) (by simpa)
lemma good_feed (s:Finset E.Root) (t) :
    (start s).Good ((Chart.roots s).feed t) :=
  good_start (Chart.scoped_feed _ _).roots_based (by simp)
end Trace
@[simp] lemma rootsTest_empty (d):rootsTest (E := E) ∅ d = 0:=by simp [rootsTest]
@[simp] lemma rootsTest_singleton (r:E.Root) (d):rootsTest {r} d = tap r.sym d:=by
  simp [rootsTest,tap]
lemma rootsTest_union [DecidableEq E.Root] {t} (g:Disjoint s t) (d) :
    rootsTest (s ∪ t) d = rootsTest s d + rootsTest t d := Finset.sum_union g
lemma rootsTest_insert [DecidableEq E.Root] {r} (m:r ∉ s) (d) :
    rootsTest (insert r s) d = tap r.sym d + rootsTest s d := Finset.sum_insert m
namespace Trace
lemma good_nil:(nil E).Good 0:=by simpa [nil] using good_roots (E := E) ∅ 0
lemma good_single (r:E.Root) (d):(start {r}).Good (tap r.sym d):=by
  simpa using good_roots {r} d
lemma price_single (r:E.Root) (d) (v) :
    (start {r}).q v (widen (tap r.sym d)) = d * r.e:=by
  simpa using price_roots {r} d v
end Trace
end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
-- OAI.NumberTheory.RankCircuits.Torque.Relay.Stats
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj} (m:V.unitView.mass = 1)
namespace HX.Obj
include m
lemma volume_pair:((HX.Obj.prod (V) (V))).volumeUnit = 2 * V.volumeUnit:=by
  rw [mass_unitView,div_eq_one_iff_eq V.volumeUnit_pos.ne'] at m
  have t:G.res G.v⁻¹ ≤ V.volumeUnit := le_max_right ..
  rw [volumeUnit]
  rw [dim_prod,m]
  rw [max_eq_left, two_mul]
  linarith [V.volumeUnit_pos]
namespace Flag
variable (X Y X' Y' : V.Flag)
lemma npair_prod :
    (X.prod Y).npair (X'.prod Y') = (X.npair X' + Y.npair Y')/2:=by
  simp only [npair_eq,pair_prod,volume_pair m]
  ring
lemma nd_prod :
    ((X.prod Y).nd (X'.prod Y'))^2 = ((X.nd X')^2 + (Y.nd Y')^2)/2:=by
  simp only [nd_sq,d_sq_pair,pair_prod,volume_pair m]
  ring
lemma nd₁_prod :
    (X.prod Y).nd₁ (X'.prod Y') = (X.nd₁ X' + Y.nd₁ Y')/2:=by
  simp only [nd₁_eq,d₁_prod,volume_pair m]
  ring
end Flag
end HX.Obj
namespace Pas.Board.Covers
variable {S:NSA.Obj.{0}} [HIdx S] {b:Board S V} {ok}
  (h:b.Covers ok) (p:Bit S)
variable (X Y:V.Flag)
lemma send_def:h.send p X = (h.relay p).move (X.prod X) := rfl
lemma send_add:h.send p (X+Y) = h.send p X + h.send p Y:=by
  simp only [send_def, ← Iso.move_add, Flag.add_prod]
lemma send_shift (a ma):h.send p (X.shift a ma) = (h.send p X).shift a ma:=by
  simp only [send_def, ← Iso.move_shift, Flag.shift_prod]
lemma send_scale (a ma):h.send p (X.scale a ma) = (h.send p X).scale a ma:=by
  simp only [send_def, ← Iso.move_scale, Flag.scale_prod]
lemma send_within {X:V.Flag} {a b} (w:X.Within a b) :
    (h.send p X).Within a b :=
  (w.prod w).move _
lemma send_box {X:V.Flag} {a} (w:X.box a):(h.send p X).box a :=
  h.send_within p w
include m
lemma send_np:(h.send p X).npair (h.send p Y) = X.npair Y:=by
  rw [send_def,send_def,Iso.npair_move,Flag.npair_prod m]; ring
open scoped HX.Sizes
lemma send_nd:(h.send p X).nd (h.send p Y) = X.nd Y:=by
  rw [send_def,send_def,Iso.nd_move]
  apply (sq_eq_sq₀ (Flag.nd_nonneg ..) (Flag.nd_nonneg ..)).mp
  rw [Flag.nd_prod m]; ring
lemma send_nd₁:(h.send p X).nd₁ (h.send p Y) = X.nd₁ Y:=by
  rw [send_def,send_def,Iso.nd₁_move,Flag.nd₁_prod m]; ring
end Pas.Board.Covers
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.RankCircuits.Torque.Spar.Margin
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
namespace Pas
namespace Port
variable {S A:Type*}
abbrev Margin (x:Port S A) (s:S) :=
  {t:S // x.get t = x.get s}
def margin (x:Port S A) (s):Port S (x.Margin s) where
  get i := ⟨x.put i (x.get s),by simp⟩
  put i t := x.put t.1 (x.get i)
  put_get _:=by simp
  put_put _ _ _:=by simp
  get_put _ t:=by
    apply Subtype.ext
    show x.put (x.put t.val _) (x.get s) = t.val
    simp [← t.property]
lemma margin_orth (x:Port S A) (s):x.Orth (x.margin s) where
  free _ _:=by apply Subtype.ext; exact x.put_put ..
  other _ _ := x.get_put ..
  put _ _ _:=by simp [margin]
end Port
variable {S A I:NSA.Obj.{0}}
open NSA.Pin21
def Margin (x:HP S A) (s:S):NSA.Obj :=
  obj (ad (ad (ad (ad start S) A) x) s) (fun q => Port.Margin q.1.2 q.2)
set_option maxHeartbeats 900000 in
def margin (x:HP S A) (s:S):HP S (Margin x s):=by
  refine (im (ad (ad (ad (ad start S) A) x) s) _).pick ?_
  rintro ⟨⟨⟨⟨_,S⟩,A⟩,x⟩,s⟩
  exact x.margin s
set_option maxHeartbeats 900000 in
lemma margin_orth (x:HP S A) (s:S):hpOrth x (margin x s):=by
  refine (ask (ad (ad (ad (ad start S) A) x) s) _).use ?_
  rintro ⟨⟨⟨⟨_,S⟩,A⟩,x⟩,s⟩
  exact x.margin_orth s
instance (x:HP S A) (s:S):Nonempty (Margin x s) := ⟨margin x s s⟩
def Margin.val {x:HP S A} {s} (i:Margin x s):S:=by
  refine (im (ad (ad (ad (ad (ad start S) A) x) s) i) _).pick ?_
  rintro ⟨⟨⟨⟨⟨_,S⟩,A⟩,x⟩,s⟩,i⟩
  exact i.val
set_option maxHeartbeats 1100000 in
instance [HIdx S] (x:HP S A) (s:S):HIdx (Margin x s):=by
  constructor
  · refine (im (ad (ad (ad (ad (ad start S) A) x) s) (idxFin (I:=S))) _).pick ?_
    rintro ⟨⟨⟨⟨⟨_,S⟩,A⟩,x⟩,s⟩,f⟩
    letI:Fintype S := f
    exact Fintype.ofFinite (x.Margin s)
  · refine (im (ad (ad (ad (ad start S) A) x) s) _).pick ?_
    rintro ⟨⟨⟨⟨_,S⟩,A⟩,x⟩,s⟩
    exact Classical.typeDecidableEq (x.Margin s)
set_option maxHeartbeats 1800000 in
lemma hpFree.margin_at {x:HP S A} {f:(NSA.Arr (S) (I))} (h:hpFree x f) {s} (i:Margin x s) :
    Pas.atPort (margin x s) f i = iconst _ (f (Margin.val i)):=by
  apply arr_ext
  intro t
  rw [atPort_apply,iconst_apply]
  have e:hpPut (margin x s) t i = hpPut x (Margin.val i) (x t):=by
    refine (ask (ad (ad (ad (ad (ad (ad start S) A) x) s) i) t) _).use ?_
    intro u
    rfl
  rw [e,←atPort_apply,h.atPort]
end Pas
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.EllipticRank.Ambient.Blues.Wash
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square Gate Gems FQ
open DeskTheory
namespace Production
variable (P:Production) {B:P.Shape} (x:P.Ore B)
abbrev Row := Desk P.theater.P (P.floor x).Ω
def Attends (d:P.Row x) :=
  ∀ i, ((P.floor x).desk i).2.Carries id d ((P.floor x).sym i)
namespace Panel
variable {P} {S:P.Shape} (F:P.Panel S)
abbrev Swab := F.T → (P.floor x).Ω → P.Chord P.shard
def dye (f:B.Hom S):F.Swab x :=
  fun j t => P.sing (F.voiced x f t j)
variable {x}
def belt (A:P.Col) (c:F.Swab x):F.Swab x :=
  fun j t => P.play A (c j t)
variable [PrismAPI]
def wash (d:P.Row x) (s:Stamp):AddSubgroup (F.Swab x) := {
  carrier := {c | ∀ j, (P.shade s).check d (c j)}
  zero_mem' _ := (P.shade s).zero
, add_mem' ha hb _ := (P.shade s).add (ha _) (hb _)
  neg_mem' ha _ := (P.shade s).neg (ha _) }
lemma wash_mono (d:P.Row x) {s t} (h:t ≤ s):F.wash d s ≤ F.wash d t :=
  fun _ a j => P.shade_mono h (a j)
lemma belt_clean {d:P.Row x} {s c} (h:c ∈ F.wash d s) (A) :
    F.belt A c ∈ F.wash d s :=
  fun j => P.shade_play s A (h j)
lemma dye_clean {d:P.Row x} {f:B.Hom S} (h:d.Vanish (P.hear x f)) (s) :
    F.dye x f ∈ F.wash d s :=
  fun j => (P.shade s).vanish (h.comp fun y => P.sing (F.replay y j))
set_option synthInstance.maxSize 2048 in
lemma paints {k g} {l:Flyer P.toScenery}
    (m:Projects x (F.lot k) g)
    (stamp:l.Print (P.item k).sku P.tix) (cover:P.Curtained)
    {d} (ready:P.Attends x d) :
    F.dye x ((F.spool (.inr 0)).comp g) -
      ∑ i, F.belt (l.A i) (F.dye x ((F.spool (.inl i)).comp g)) ∈
        F.wash d l.s:=by
  intro j
  obtain ⟨i,s,h,u,b⟩ := F.active m stamp cover j
  convert (P.shade l.s).carry u.flicker ((ready i).comp (fun a => l.flicker (s a))) using 1
  funext t
  simp only [dye,belt,Pi.sub_apply,Finset.sum_apply,b]
  rfl
set_option synthInstance.maxSize 2048 in
lemma paints_one {k g} {l:Flyer P.toScenery}
    (m:Projects x (F.lot k) g)
    (stamp:l.Print (P.item k).sku P.tix) (cover:P.Curtained)
    {d} (ready:P.Attends x d)
    (i) (other:∀ j ≠ i, F.dye x ((F.spool (.inl j)).comp g) ∈ F.wash d l.s) :
    F.dye x ((F.spool (.inr 0)).comp g) -
      F.belt (l.A i) (F.dye x ((F.spool (.inl i)).comp g)) ∈ F.wash d l.s:=by
  classical
  have h := F.paints m stamp cover ready
  rw [←Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_add_eq_sub_sub] at h
  have step {a b} (h:a-b ∈ F.wash d l.s) (k:b ∈ F.wash d l.s) :
      a ∈ F.wash d l.s:=by simpa using (F.wash d l.s).add_mem h k
  apply step h
  exact (F.wash d l.s).sum_mem fun j hj => F.belt_clean (other j (Finset.mem_erase.mp hj).1) _
end Panel
end Production
end Casting
end EllipticRank
end NumberTheory
end OAI
end
end
-- OAI.NumberTheory.EllipticRank.Ambient.Radio.Relay
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
open Gate Gems FQ NumberField WPrism DeskTheory
open OAI.NumberTheory.RankCircuits.Flow (Test)
namespace Production
variable (P:Production) {R S T:P.Shape} {r:Voice R} {s:Voice S} {q:Voice T}
def Relay (f:R.Hom S) (a:P.frame.Cmd r) (b:P.frame.Cmd s):Prop :=
  ∀ v, (a v).pull r.code = (b v).pull (s.code ∘ fun u i => f (u i))
lemma Relay.refl (a:P.frame.Cmd r):P.Relay LinearMap.id a a := fun _ => rfl
variable {P} in
lemma Relay.trans {f:R.Hom S} {g:S.Hom T}
    {a:P.frame.Cmd r} {b:P.frame.Cmd s} {c:P.frame.Cmd q}
    (h:P.Relay f a b) (k:P.Relay g b c) :
    P.Relay (g.comp f) a c:=by
  intro v
  rw [h,← Test.pull_pull,k,Test.pull_pull]
  rfl
lemma Relay.fst (a:P.frame.Cmd r) (s:Voice S) :
    P.Relay (LinearMap.fst ..) (P.frame.stereo a (0:P.frame.Cmd s)) a:=by
  intro v
  rw [Frame.stereo,Pi.zero_apply,Test.zero_pull,add_zero,Test.pull_pull]
  rfl
lemma Relay.snd (r:Voice R) (b:P.frame.Cmd s) :
    P.Relay (LinearMap.snd ..) (P.frame.stereo (0:P.frame.Cmd r) b) b:=by
  intro v
  rw [Frame.stereo,Pi.zero_apply,Test.zero_pull,zero_add,Test.pull_pull]
  rfl
variable {P}
lemma Relay.heard {f:R.Hom S} {a:P.frame.Cmd r} {b:P.frame.Cmd s}
    (h:P.Relay f a b) {p:Nat.Primes} (hp:p ∈ P.primes)
    (x:P.Ore R) (v:FinEmb P.K p) :
    P.earshot x a v =
      (((b (P.emb hp v)).shift P.frame.depth).retime (P.n * ·)).pull (s.code ∘ P.hear x f):=by
  simp [earshot, hp]
  erw [← Test.pull_pull,← Test.pull_retime,
    ← Test.pull_shift,h,Test.pull_shift,Test.pull_retime,Test.pull_pull]
  rfl
end Production
end OAI.NumberTheory.EllipticRank.Casting
end
end
-- OAI.NumberTheory.EllipticRank.Ambient.Tide.Siren
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
open NumberField WPrism DeskTheory Gate Gems FQ
open OAI.NumberTheory.RankCircuits.Flow (Test)
namespace Scenery
variable (z:Scenery) {p:Nat.Primes} (A:z.Port p)
  {I T:Type} [Finite I] [Finite T] (X:A.Land I) {α:Type}
lemma klaxon_retime (v h) (x:α → T → z.Tape I) (f:ℝ → ℝ) :
    (z.klaxon A X v h x).retime f = z.klaxon A X v (f h) x:=by
  simp only [klaxon, Scanner.scan, Ray.radio, Test.sum_retime]
  rfl
end Scenery
namespace Production
variable (P:Production) {p:Nat.Primes} (A:P.Port p)
  {I T:Type} [Finite I] [Finite T] {R:P.Shape} {r:Voice R}
abbrev BandRead (T I:Type) (r:Voice R) := r.Band →+ (T → P.Tape I)
variable (f:P.BandRead T I r) (X:A.Land I)
def siren:P.frame.Cmd r
  | ⟨⟨q,v⟩,_⟩ =>
    if e:p = q then
      (e ▸ (fun w => P.klaxon A X w 0 f):FinEmb P.K q → Sheet P.scene q r.Band) v
    else 0
lemma valid_siren (h:P.Inked):P.frame.Valid (P.siren A f X):=by
  rintro ⟨⟨q,v⟩,hv⟩
  by_cases e:p = q
  · subst q
    simp only [siren,dite_true,↓reduceDIte]
    refine ⟨P.klaxon_additive A X v 0 f,P.klaxon_bounded A X v 0 f, ?_⟩
    refine Qualified.sum (fun _ _ => Qualified.sum fun _ _ => Qualified.sum fun _ _ u m => ?_)
    cases Test.mem_probe.mp m
    exact h _ _ rfl
  · simp [siren,e]
abbrev broadcast (x:P.Ore R) (f:P.BandRead T I r) :=
  f ∘ (r.code ∘ P.call x)
lemma siren_emb (hp:p ∈ P.primes) (v:FinEmb P.K p) :
    P.siren A f X (P.emb hp v) = P.klaxon A X v 0 f:=by
  simp [siren, show (P.emb hp v).val = ⟨p, v⟩ from rfl]
  rfl
lemma siren_heard (hp:p ∈ P.primes) (x:P.Ore R) (v:FinEmb P.K p) :
    P.earshot x (P.siren A f X) v = P.klaxon A X v P.scanTime (P.broadcast x f):=by
  simp only [earshot]
  simp [hp, siren_emb]
  change (((P.klaxon A X v 0 f).shift _).retime _).pull _ = _
  rw [Scenery.klaxon_shift,zero_add,Scenery.klaxon_retime,mul_comm,Scenery.klaxon_pull]
  rfl
lemma siren_fee (hp:p ∈ P.primes) (x:P.Ore R) :
    P.fee x p (P.siren A f X) =
      P.dialFee p (fun v => P.alarmFee A X v (P.floor x) (P.broadcast x f)):=by
  unfold fee; simp_rw [P.siren_heard _ f X hp]; rfl
end Production
end OAI.NumberTheory.EllipticRank.Casting
end
end
-- OAI.NumberTheory.EllipticRank.Down.Hose
section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth NSA.Pin21
variable {S A:Obj.{0}}
lemma hose [Testable S] [Nonempty S] [HFinite S] [HFinite A] (x:HP S A):Testable A:=by
  have h:(hcard A:(fixed Real)) ≤ hcard S:=by
    obtain ⟨s⟩ := ‹Nonempty S›
    have f:IsHFinite S := Fact.out
    revert f
    refine (Pin21.ask (ad (ad (ad (ad start S) A) x) s) _).use ?_
    rintro ⟨⟨⟨⟨_,S⟩,A⟩,x⟩,s⟩ f
    letI := f
    exact_mod_cast Nat.card_le_card_of_injective _ (x.put_injective s)
  rw [testable_iff_card]
  exact Grow.trans (Grow.of_abs_le (by
    rw [abs_of_nonneg (trop_hnatCast _),abs_of_nonneg (trop_hnatCast _)]
    exact h)) (testable_card S)
instance [Testable S] [HIdx S] (x:HP S A) (s:S):Testable (Margin x s) :=
  have:Nonempty S := ⟨s⟩
  hose (margin x s)
end OAI.NumberTheory.RankCircuits.Pas
end
-- OAI.NumberTheory.EllipticRank.LEX.Enlarge
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open OAI.NumberTheory.RankCircuits.Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField
namespace Env
variable {E:Env}
namespace Trace
structure Extends (τ σ:E.Trace):Prop where
  sub:τ.roots ⊆ σ.roots
  preserves {v X Y x} : τ.Discount v X Y x → σ.Discount v X Y x
variable {τ σ:E.Trace}
lemma Extends.refl:τ.Extends τ := ⟨fun _ m => m,id⟩
lemma Extends.trans {ρ} (h:τ.Extends σ) (j:σ.Extends ρ):τ.Extends ρ :=
  ⟨h.sub.trans j.sub, fun l => j.preserves (h.preserves l)⟩
lemma Knows.persist {A B} (h:τ.Knows A B) (e:τ.Extends σ):σ.Knows A B where
  based l := h.based (Set.Subset.trans e.sub l)
  free d v := e.preserves (h.free d v)
lemma May.persist {A B x} (h:τ.May A B x) (e:τ.Extends σ):σ.May A B x :=
  fun v => e.preserves (h v)
lemma Extends.of_prolog (f:Clock → Clock) (tf:Tendsto f σ.far τ.far)
    (u:∀ κ, τ.origin (f κ) = σ.origin κ)
    (l:∀ c κ, τ.prolog c (f κ) ≤ σ.prolog c κ)
    (sub:τ.roots ⊆ σ.roots):τ.Extends σ where
  sub := sub
  preserves:=by
    intro v X Y x h δ lt
    filter_upwards [h δ lt] with c g
    filter_upwards [tf.eventually g] with κ k
    intro T
    specialize k (T + widen (σ.prolog c κ))
    rw [← add_assoc, ← add_assoc Y T, add_comm (X + T), add_comm (Y + T),
      bill_eq,bill_eq,u] at k
    rw [bill_eq,bill_eq]
    have r := Test.widen_mono (P := E.port v) (l c κ)
    have a (Z:Test (E.port v) E.Ω) :
        c.q v (σ.origin κ) (widen (τ.prolog c (f κ)) + (widen (σ.prolog c κ) + Z)) =
          c.q v (σ.origin κ) (widen (σ.prolog c κ) + Z) :=
      le_antisymm
        (c.mono _ _ (Test.add_le.mpr ⟨r.trans Test.fst_le,le_rfl⟩))
        (c.mono _ _ Test.snd_le)
    rw [a,a] at k
    linarith only [k]
def tail (τ:E.Trace) (κ:Clock):Clock := fun i => κ (τ.rows.length + i)
lemma tendsto_tail (τ:E.Trace):Tendsto τ.tail τ.far (fast 2):=by
  unfold tail far
  induction τ.rows.length with
  | zero => simp only [Nat.zero_add]; exact tendsto_id
  | succ n ih =>
    have rest:Tendsto Clock.rest (fast (n+2+1)) (fast (n+2)):=by
      intro S h
      exact fast.succ.mpr (.of_forall fun _ => h)
    refine (ih.comp rest).congr (fun κ => funext fun i => ?_)
    exact congrArg κ (show n+i+1 = n.succ+i by omega)
variable {s:Finset E.Root}
lemma extends_start (h:s ⊆ τ.roots):(start s).Extends τ :=
  .of_prolog τ.tail τ.tendsto_tail (fun _ => rfl)
    (fun c κ => by rw [prolog,frozen_start,add_zero]; exact Test.fst_le) h
section
variable (τ:E.Trace) (s:Finset E.Root)
lemma roots_enlarge [DecidableEq E.Root] : (τ.enlarge s).roots = τ.roots ∪ s:=by
  ext; simp [enlarge]
@[simp] lemma mem_roots_enlarge (r) :
    r ∈ (τ.enlarge s).roots ↔ r ∈ τ.roots ∨ r ∈ s:=by simp [enlarge]
@[simp] lemma rows_enlarge:(τ.enlarge s).rows = τ.rows := rfl
@[simp] lemma earned_enlarge:(τ.enlarge s).earned = τ.earned := rfl
@[simp] lemma enlarge_empty:τ.enlarge ∅ = τ:=by cases τ; simp [enlarge, Finset.union_empty]
lemma left_sub:τ.roots ⊆ (τ.enlarge s).roots:=by simp [enlarge, Finset.subset_union_left]
lemma right_sub:s ⊆ (τ.enlarge s).roots:=by simp [enlarge, Finset.subset_union_right]
lemma extends_left:τ.Extends (τ.enlarge s) :=
  .of_prolog id tendsto_id (fun _ => rfl) (fun _ _ => le_rfl) (left_sub ..)
lemma extends_right:(start s).Extends (τ.enlarge s) := extends_start (right_sub ..)
end
lemma ext (r:τ.roots = σ.roots) (l:τ.rows = σ.rows)
    (e:τ.earned = σ.earned):τ = σ:=by cases τ; cases σ; congr
lemma enlarge_eq (r:s ⊆ τ.roots):τ.enlarge s = τ:=by
  classical
  exact ext (by rw [roots_enlarge,Finset.union_eq_left.mpr r]) rfl rfl
lemma enlarge_union [DecidableEq E.Root] (τ:E.Trace) (s t) :
    τ.enlarge (s ∪ t) = (τ.enlarge s).enlarge t :=
  ext (by simp [roots_enlarge,Finset.union_assoc]) rfl rfl
lemma enlarge_comm (τ:E.Trace) (s t) :
    (τ.enlarge s).enlarge t = (τ.enlarge t).enlarge s:=by
  classical
  rw [← enlarge_union, ← enlarge_union, Finset.union_comm]
lemma start_enlarge [DecidableEq E.Root] (s t:Finset E.Root) :
    (start s).enlarge t = start (s ∪ t) :=
  ext (by rw [roots_enlarge,roots_start,roots_start]) rfl rfl
lemma Supported.enlarge (h:τ.Supported) (s):(τ.enlarge s).Supported :=
  fun _ m => (h _ m).mono (τ.left_sub s)
variable {c d:E.Chart} {v:E.Mode} {X Y:Test (E.port v) E.Ω} {A B:Exact E.Ω}
lemma bill_union [DecidableEq E.Spot] (g:Disjoint τ.roots s)
    (l:τ.Holds c) (r:d.Sound) (dis:Disjoint c d) (h:Scoped c X) (k:Scoped d Y) (κ) :
    (τ.enlarge s).bill (c ∪ d) v (X+Y) κ =
      τ.bill c v X κ + (start s).bill d v Y (τ.tail κ):=by
  classical
  have f:(τ.enlarge s).fee κ = τ.fee κ + τ.w κ * ∑ r ∈ s, r.e:=by
    unfold fee
    rw [roots_enlarge, rows_enlarge, Finset.sum_union g, mul_add, add_right_comm]; rfl
  rw [bill_start, bill, bill, f, ← add_assoc]
  change (Chart.inc _ v (τ.w κ) (τ.z κ) (widen (τ.frozen κ) + X + Y) - _) +
    τ.credit v = _ + (d.inc v (τ.w κ) (τ.z κ) _ - τ.w κ * _)
  rw [Chart.union_inc dis l.sound r _ _ _ ((Scoped.widen_iff.mpr (l.frozen κ)).add h) k]
  ring
lemma Limit.enlarge {x y} (l:τ.Limit v X x) (r:(start s).Limit v Y y)
    (t:τ.Supported) (g:Disjoint τ.roots s) (h:Based τ.roots X) (k:Based s Y) :
    (τ.enlarge s).Limit v (X+Y) (x+y):=by
  classical
  obtain ⟨c,⟨_,cw⟩,hc,xc⟩ :=
    (eventually_canvas.and ((t.canvas (Set.Subset.refl _)).and h.canvas)).exists
  obtain ⟨d,⟨rd,dw⟩,yd⟩ := (eventually_canvas.and k.canvas).exists
  have dis := hc.sound.disjoint rd cw dw (Finset.disjoint_coe.mpr g)
  have hu:(τ.enlarge s).Holds (c ∪ d) :=
    ⟨hc.sound.union rd, fun _ m => (hc.rows _ m).mono Finset.subset_union_left⟩
  have hd:(start s).Holds d := ⟨rd,by simp⟩
  rw [hu.limit_iff ((xc.mono Finset.subset_union_left).add (yd.mono Finset.subset_union_right))]
  exact (((hc.limit_iff xc).mp l).add
    (((hd.limit_iff yd).mp r).comp τ.tendsto_tail)).congr
      fun _ => (bill_union g hc rd dis xc yd _).symm
lemma Valid.enlarge (l:τ.Valid v X) (r:(start s).Valid v Y) (g:Disjoint τ.roots s) :
    (τ.enlarge s).Valid v (X+Y) where
  supported := l.supported.enlarge _
  based := (l.based.mono (left_sub ..)).add (r.based.mono (right_sub ..))
  base:=by
    rw [Test.add_stamp]
    simpa using! l.base.enlarge r.base l.supported g (l.stamp 0).based (r.stamp 0).based
  solid:=by
    rw [Test.add_solid,Test.add_stamp]
    simpa using! l.solid.enlarge r.solid l.supported g (l.solid_valid.stamp 0).based
      (r.solid_valid.stamp 0).based
lemma Valid.enlarge_q (l:τ.Valid v X) (r:(start s).Valid v Y) (g:Disjoint τ.roots s) :
    (τ.enlarge s).q v (X+Y) = τ.q v X + (start s).q v Y :=
  (l.limit.enlarge r.limit l.supported g l.based r.based).q_eq
lemma good_iff:τ.Good A ↔ ∀ v, τ.Valid v (widen A):=by
  refine ⟨Good.valid, fun h => ?_⟩
  have c:τ.Valid none A:=by
    have b := h none
    erw [Test.widen_plain A] at b
    exact b
  exact ⟨c.supported,c.based,fun v => by simpa using! (h v).base⟩
lemma Good.enlarge (l:τ.Good A) (r:(start s).Good B) (g:Disjoint τ.roots s) :
    (τ.enlarge s).Good (A+B) :=
  good_iff.mpr fun v => by rw [map_add]; exact (l.valid v).enlarge (r.valid v) g
lemma Good.enlarge_p (l:τ.Good A) (r:(start s).Good B) (g:Disjoint τ.roots s) :
    (τ.enlarge s).p (A+B) = τ.p A + (start s).p B :=
  l.cold.enlarge_q r.cold g
lemma Valid.spectate (l:τ.Valid v X) (r:(start s).Good B) (g:Disjoint τ.roots s) :
    (τ.enlarge s).q v (X + widen (B.stamp 0)) = τ.q v X:=by
  rw [l.enlarge_q ((r.stamp 0).valid _) g,r.at_zero,add_zero]
lemma Good.zero (l:τ.Good A):τ.p (A.stamp 0) = 0 := l.cold.at_zero
lemma Good.spectate (l:τ.Good A) (r:(start s).Good B) (g:Disjoint τ.roots s) :
    (τ.enlarge s).p (A + B.stamp 0) = τ.p A:=by
  rw [l.enlarge_p (r.stamp 0) g,r.zero,add_zero]
end Trace
end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
namespace WdB106
open OAI.NumberTheory.RankCircuits.NSA
noncomputable section
universe u v w
variable {A:Type u} {B:Type v} {C:Type w}
private def mapH (s:Hy A) (f:A → B):Hy B :=
  (germEquiv _).symm (GermKit.G.map f (germEquiv _ s))
private theorem mapH_rep {j:ShelfModel.Stage} {s:Hy A} {a:ShelfModel.Sample → A}
    (h:Rep j s a) (f:A → B):Rep j (mapH s f) (fun i => f (a i)):=by
  apply rep_hy.mpr
  rw [mapH,Equiv.apply_symm_apply,rep_hy.mp h]
  rfl
private theorem mapH_comp (s:Hy A) (f:A → B) (g:B → C) :
    mapH (mapH s f) g = mapH s (fun i => g (f i)):=by
  obtain ⟨j,a,h⟩ := GermKit.g_surj _ (germEquiv _ s)
  have hs:Rep j s a := rep_hy.mpr h.symm
  exact payload_inj ((mapH_rep (mapH_rep hs f) g).trans (mapH_rep hs (fun i => g (f i))).symm)
private theorem mapH_id (s:Hy A):mapH s id = s:=by
  obtain ⟨j,a,h⟩ := GermKit.g_surj _ (germEquiv _ s)
  have hs:Rep j s a := rep_hy.mpr h.symm
  exact payload_inj ((mapH_rep hs id).trans hs.symm)
private theorem mapH_const (s:Hy A) (b:B):mapH s (fun _ => b) = std b:=by
  obtain ⟨j,a,h⟩ := GermKit.g_surj _ (germEquiv _ s)
  exact payload_inj ((mapH_rep (rep_hy.mpr h.symm) (fun _ => b)).trans (rep_std j b).symm)
private theorem pairH_exists (s:Hy A) (F:A → Type v) {I:Obj.{v}} (x:I)
    (e:I = mapH s F) : ∃ z:Hy (Sigma F), mapH z Sigma.fst = s ∧
      ∃ (j:ShelfModel.Stage) (a:ShelfModel.Sample → Sigma F),
        Rep j z a ∧ Rep j x (fun i => (a i).2):=by
  obtain ⟨j,a,h⟩ := GermKit.g_surj _ (germEquiv _ s)
  have h₀:Rep j s a := rep_hy.mpr h.symm
  have h₁:Rep j I (fun i => F (a i)) := e.symm ▸ mapH_rep h₀ F
  obtain ⟨r,y,hy⟩ := h₁.exists_rep x
  let p:ShelfModel.Sample → Sigma F := fun i => ⟨a (r i),y i⟩
  exact ⟨germ r.stage p,payload_inj ((mapH_rep (rep_germ r.stage p) Sigma.fst).trans (h₀.reidx r).symm),
    r.stage,p,rep_germ _ _,hy⟩
private def pairH (s:Hy A) (F:A → Type v) {I:Obj.{v}} (x:I)
    (e:I = mapH s F):Hy (Sigma F) :=
  (pairH_exists s F x e).choose
private theorem mapH_pair (s:Hy A) (F:A → Type v) {I:Obj.{v}} (x:I)
    (e:I = mapH s F) (g:A → C) :
    mapH (pairH s F x e) (fun p => g p.1) = mapH s g:=by
  rw [← mapH_comp _ Sigma.fst g]
  exact congrArg (fun q => mapH q g) (pairH_exists s F x e).choose_spec.1
private def readH (s:Hy A) (F:A → Type v) (f:∀ a, F a)
    {I:Obj.{v}} (e:I = mapH s F):I:=by
  have h : ∃ x:I, ∃ (j:ShelfModel.Stage) (a:ShelfModel.Sample → A),
      Rep j s a ∧ Rep j x (fun i => f (a i)):=by
    obtain ⟨j,a,h⟩ := GermKit.g_surj _ (germEquiv _ s)
    have h₀:Rep j s a := rep_hy.mpr h.symm
    have h₁:Rep j I (fun i => F (a i)) := e.symm ▸ mapH_rep h₀ F
    obtain ⟨x,hx⟩ := h₁.exists_represented (fun i => f (a i))
    exact ⟨x,j,a,h₀,hx⟩
  exact h.choose
private def zipH (x:Hy A) (y:Hy B):Hy (A × B) :=
  (germEquiv _).symm (GermKit.G.map₂ Prod.mk (germEquiv _ x) (germEquiv _ y))
private theorem mapH_fst (x:Hy A) (y:Hy B) (f:A → C) :
    mapH (zipH x y) (fun p => f p.1) = mapH x f:=by
  obtain ⟨j,a,b,h,k⟩ := GermKit.pair_surj (germEquiv _ x) (germEquiv _ y)
  unfold mapH zipH
  rw [Equiv.apply_symm_apply,← h,← k]
  rfl
private def valH (s:Hy A) (f:A → GermKit.D.{v}) {I:Obj.{v}}
    (e:I = mapH s (fun i => (f i).type)):I :=
  readH s (fun i => (f i).type) (fun i => (f i).val) e
private def tyH (s:Hy A) (F:A → Type v):Obj.{v} := mapH s F
private theorem readH_rep {s:Hy A} (F:A → Type v) (f:∀ a, F a)
    {I:Obj.{v}} (e:I = mapH s F)
    {j:ShelfModel.Stage} {a:ShelfModel.Sample → A} (h:Rep j s a) :
    Rep j (readH s F f e) (fun i => f (a i)):=by
  have d : ∃ k, ∃ b:ShelfModel.Sample → A, Rep k s b ∧
      Rep k (readH s F f e) (fun i => f (b i)):=by
    have hex : ∃ x:I, ∃ k, ∃ b:ShelfModel.Sample → A, Rep k s b ∧
        Rep k x (fun i => f (b i)):=by
      have hi:Rep j I (fun i => F (a i)) := e.symm ▸ mapH_rep h F
      obtain ⟨x,hx⟩ := hi.exists_represented (fun i => f (a i))
      exact ⟨x,j,a,h,hx⟩
    exact hex.choose_spec
  obtain ⟨k,b,hb,hf⟩ := d
  refine Eq.trans hf ?_
  change GermKit.G.map (fun z => GermKit.D.mk (F z) (f z)) (GermKit.g k b) =
    GermKit.G.map (fun z => GermKit.D.mk (F z) (f z)) (GermKit.g j a)
  rw [← rep_hy.mp hb, ← rep_hy.mp h]

open Filter ShelfModel
private theorem some_inj {q r:GermKit.G A}
    (h:GermKit.G.map some q = GermKit.G.map some r):q = r:=by
  obtain ⟨j,x,y,ex,ey⟩ := GermKit.pair_surj q r
  rw [← ex, ← ey] at h ⊢
  have ht:GermKit.g j (fun i => some (x i)) = GermKit.g j (fun i => some (y i)) := h
  exact GermKit.geq.mpr ((GermKit.geq.mp ht).mono fun _ e => Option.some.inj e)
private theorem pairH_rep {s:Hy A} (F:A → Type v) {I:Obj.{v}} {x:I}
    (e:I = mapH s F) {j:Stage} {a:Sample → A}
    {b:∀ i, F (a i)} (hs:Rep j s a) (hx:Rep j x b) :
    Rep j (pairH s F x e) (fun i => (⟨a i,b i⟩ : Sigma F)):=by
  obtain ⟨he,k,c,hc,hx'⟩ := (pairH_exists s F x e).choose_spec
  have hs' : Rep k s (fun i => (c i).1) := he ▸ mapH_rep hc Sigma.fst
  have hk := Transfer.Prog.models_push A F I (mapH s some) x _ _
    (rep_hy.mp (mapH_rep hs' some)) hx'
  have hj := Transfer.Prog.models_push A F I (mapH s some) x _ _
    (rep_hy.mp (mapH_rep hs some)) hx
  unfold Transfer.Prog.Models at hk hj
  refine rep_hy.mpr ((rep_hy.mp hc).trans ?_)
  exact some_inj (hk.symm.trans hj)

private theorem zip_rep {j:Stage} {x:Hy A} {y:Hy B} {a:Sample → A} {b:Sample → B}
    (h:Rep j x a) (k:Rep j y b):Rep j (zipH x y) (fun i => (a i,b i)):=by
  apply rep_hy.mpr
  rw [zipH,Equiv.apply_symm_apply,rep_hy.mp h,rep_hy.mp k]
  rfl
end
end WdB106
open WdB106
-- OAI.NumberTheory.RankCircuits.Torque.Relay.Led
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
namespace Pas
variable {S:NSA.Obj.{0}}
namespace Bit
variable (p:Bit S)
section
open NSA.Pin21
def wink (i:Bool) (r:(fixed Real)):Paint S:=by
  refine (im (ad (ad (ad start S) p) r) _).pick ?_
  rintro ⟨⟨⟨_,S⟩,p⟩,r⟩
  exact fun s => if p.get s = i then r else 0
private def cross106 (i j:Bool):zMat S:=by
  refine (im (ad (ad start S) p) _).pick ?_
  exact fun w => cross w.2 i j
private def shade106 (i:Bool):Swatch S:=by
  refine (im (ad (ad start S) p) _).pick ?_
  exact fun w s => w.2.get s == i
private def put106 (i:Bool) {A:Obj} (f:NSA.Arr S A):NSA.Arr S A:=by
  refine (im (ad (ad (ad (ad start S) A) p) f) _).pick ?_
  exact fun w s => w.2 (w.1.2.put s i)
private theorem pick_rep106 {Γ:Type 1} {C:Context Γ} {I:Obj}
    (d:Image C I) (f:∀ t,d.ty t) {k a} (h:C.valid k a) :
    Rep k (d.pick f) (fun i => f (a i)):=by
  unfold Image.pick
  exact Transfer.Prog.rep_read _ _ _ _ _ _ _ (C.sound h)
set_option maxHeartbeats 500000 in
private theorem cross_eq106 (i j:Bool):p.leg i j = cross106 p i j:=by
  try rfl
  all_goals
    obtain ⟨k,a,g⟩ := (ad (ad start S) p).ok
    have e:HP S (fixed Bool) = mapH S (fun S => Port S Bool) :=
      payload_inj (((im (ad (ad start S) p) (HP S (fixed Bool))).val.get g).trans
        (mapH_rep g.1.2 (fun S => Port S Bool)).symm)
    let w := pairH S (fun S => Port S Bool) p e
    have r := pairH_rep (fun S => Port S Bool) e g.1.2 g.2
    have h := readH_rep (s:=w) (I:=zMat S) (fun w => Matrix w.1 w.1 ℤ)
      (fun w => cross w.2 i j) (payload_inj
        (((im (ad (ad start S) p) (zMat S)).val.get g).trans
         (mapH_rep r (fun w => Matrix w.1 w.1 ℤ)).symm)) r
    have t := pick_rep106 (im (ad (ad start S) p) (zMat S)) (fun w => cross w.2 i j) g
    exact payload_inj (h.trans t.symm)
set_option maxHeartbeats 500000 in
private theorem shade_eq106 (i:Bool):p.tint i = shade106 p i:=by
  try rfl
  all_goals
    obtain ⟨k,a,g⟩ := (ad (ad start S) p).ok
    have e:HP S (fixed Bool) = mapH S (fun S => Port S Bool) :=
      payload_inj (((im (ad (ad start S) p) (HP S (fixed Bool))).val.get g).trans
        (mapH_rep g.1.2 (fun S => Port S Bool)).symm)
    let w := pairH S (fun S => Port S Bool) p e
    have r := pairH_rep (fun S => Port S Bool) e g.1.2 g.2
    have h := readH_rep (s:=w) (I:=Swatch S) (fun w => w.1 → Bool)
      (fun w => fun s => w.2.get s == i) (payload_inj
        (((im (ad (ad start S) p) (Swatch S)).val.get g).trans
         (mapH_rep r (fun w => w.1 → Bool)).symm)) r
    have t := pick_rep106 (im (ad (ad start S) p) (Swatch S)) (by rintro ⟨⟨_,S⟩,p⟩ s; exact p.get s == i) g
    exact payload_inj (h.trans t.symm)
set_option maxHeartbeats 600000 in
private theorem put_eq106 (i:Bool) {A:Obj} (f:NSA.Arr S A) :
    p.take i f = put106 p i f:=by
  try rfl
  all_goals
    obtain ⟨k,a,g⟩ := (ad (ad (ad (ad start S) A) p) f).ok
    have e:HP S (fixed Bool) = mapH S (fun S => Port S Bool) :=
      payload_inj (((im (ad (ad (ad (ad start S) A) p) f) (HP S (fixed Bool))).val.get g).trans
        (mapH_rep g.1.1.1.2 (fun S => Port S Bool)).symm)
    let w := pairH S (fun S => Port S Bool) p e
    have r := pairH_rep (fun S => Port S Bool) e g.1.1.1.2 g.1.2
    have q := zip_rep r g.1.1.2
    have e' : NSA.Arr S A = mapH (zipH w A) (fun w => w.1.1 → w.2) :=
      payload_inj (((im (ad (ad (ad (ad start S) A) p) f) (NSA.Arr S A)).val.get g).trans
        (mapH_rep q (fun w => w.1.1 → w.2)).symm)
    let y := pairH (zipH w A) (fun w => w.1.1 → w.2) f e'
    have u := pairH_rep (fun w => w.1.1 → w.2) e' q g.2
    have h := readH_rep (s:=y) (I:=NSA.Arr S A) (fun w => w.1.1.1 → w.1.2)
      (fun w s => w.2 (w.1.1.2.put s i)) (payload_inj
        (((im (ad (ad (ad (ad start S) A) p) f) (NSA.Arr S A)).val.get g).trans
        (mapH_rep u (fun w => w.1.1.1 → w.1.2)).symm)) u
    have t := pick_rep106 (im (ad (ad (ad (ad start S) A) p) f) (NSA.Arr S A)) (by rintro ⟨⟨⟨⟨_,S⟩,A⟩,p⟩,f⟩ s; exact f (p.put s i)) g
    exact payload_inj (h.trans t.symm)
set_option maxHeartbeats 620000 in
set_option synthInstance.maxSize 2048 in
lemma wink_take (i j r):p.take j (p.wink i r) = iconst S (if j=i then r else 0):=by
  rw [put_eq106]
  split <;> rename_i e
  · refine (ask (ad (ad (ad start S) p) r) _).use ?_
    rintro ⟨⟨⟨_,S⟩,p⟩,r⟩
    funext s
    simp [e]
  · refine (ask (ad (ad (ad start S) p) r) _).use ?_
    rintro ⟨⟨⟨_,S⟩,p⟩,r⟩
    funext s
    simp [e]
set_option maxHeartbeats 400000 in
private theorem wink_cases (i r) (s:S):p.wink i r s = r ∨ p.wink i r s = 0:=by
  refine (ask (ad (ad (ad (ad start S) p) r) s) _).use ?_
  rintro ⟨⟨⟨⟨_,S⟩,p⟩,r⟩,s⟩
  dsimp
  split <;> simp
set_option synthInstance.maxSize 2048 in
lemma wink_bound (i r) (s) : |p.wink i r s| ≤ |r|:=by
  rcases p.wink_cases i r s with e|e <;> simp [e]
set_option synthInstance.maxSize 2048 in
lemma wink_nonneg (i) {r} (hr:0 ≤ r) (s):0 ≤ p.wink i r s:=by
  rcases p.wink_cases i r s with e|e <;> simp [e,hr]
end
set_option maxHeartbeats 650000 in
set_option synthInstance.maxSize 2048 in
lemma wink_tones [HIdx S] (i r):tones (p.wink i r) ≤ 2:=by
  open NSA.Pin21 in
    refine (ask (ad (ad (ad (ad start S) p) r) (HIdx.idxFin (I:=S))) _).use ?_
  rintro ⟨⟨⟨⟨_,S⟩,p⟩,r⟩,h⟩
  letI := h
  dsimp
  norm_cast
  apply le_trans _ ((Finset.card_insert_le r {0}).trans (by simp))
  apply Finset.card_le_card
  intro x hx
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hx
  split <;> simp
set_option synthInstance.maxSize 2048 in
lemma wink_print [HIdx S] {G:Scale} (g:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (1) (G.v))
    (i) {r} (hr:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (r) (1)):Printable G (p.wink i r):=by
  refine ⟨(p.wink_tones ..).trans G.two_le,fun s => (p.wink_bound i r s).trans ?_⟩
  exact (hr.trans_much g).abs_lt.le.trans (abs_of_pos (zero_lt_two.trans_le G.two_le)).le
end Bit
namespace Board
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj} [HIdx S]
variable (b:Board S V) (p:Bit S)
def band (i:Bool) := (b.leg p i i).range
namespace Covers
variable {b} {ok} (h:b.Covers ok)
include h
set_option synthInstance.maxSize 2048 in
lemma send_striped (f:Paint S) {X:V.Flag} (x:b.Striped f X)
    (Y:Bool → V.Flag) (y:∀ i, b.Striped (p.take i f) (Y i)) :
    h.send p X = (Y false).prod (Y true) :=
  h.send_eq p X Y (fun i j => x.image h (y j) (h.ok_leg ..) (p.fits_send i j _))
    (fun i j => (y i).image h x (h.ok_leg ..) (p.fits_recv i j _))
set_option synthInstance.maxSize 2048 in
lemma band_striped (i) :
    b.Striped (p.wink i 1) (b.band p i).flag:=by
  intro t
  rw [Sub.cut_flag]
  split
  · symm; apply h.patch_bot
    intro s; (have := p.wink_bound i 1 s; first | assumption | positivity | grind)
  split
  · symm; apply h.patch_top
    intro s; exact le_trans (by assumption) (p.wink_nonneg i zero_le_one s)
  · unfold band
    rw [leg_diag]
    rename_i l u
    suffices patch (p.wink i 1) t = p.tint i by rw [this]
    rw [Bit.shade_eq106]
    revert l u
    open NSA.Pin21 in
      refine (NSA.Pin21.ask (ad (ad (ad start S) p) t) _).use ?_
    rintro ⟨⟨⟨_,S⟩,p⟩,t⟩ l u
    funext s
    dsimp
    apply Bool.eq_iff_iff.mpr
    split <;> simp_all
set_option synthInstance.maxSize 2048 in
lemma send_wink (i) (r:(fixed Real)) (m:G.Mod r) {X:V.Flag}
    (x:b.Striped (p.wink i r) X) :
    h.send p X = if i then (0:V.Flag).prod (V.const r m)
      else (V.const r m).prod (0:V.Flag):=by
  rw [h.send_striped p _ x (fun j => if j=i then V.const r m else 0)]
  · cases i <;> rfl
  · intro j
    rw [p.wink_take]
    split
    · exact h.stripe_const
    · exact h.stripe_const
set_option synthInstance.maxSize 2048 in
lemma send_band (i) :
    h.send p (b.band p i).flag =
    if i then (0:V.Flag).prod (V.const 1 G.mod_one)
    else (V.const 1 G.mod_one).prod (0:V.Flag) :=
  h.send_wink p i 1 _ (h.band_striped p i)
set_option synthInstance.maxSize 2048 in
lemma band_dim (i) :
    (b.band p i).dim + (b.band p i).dim = V.dim:=by
  have e := congrArg Flag.tr (h.send_band p i)
  rw [send_def,Iso.tr_move,Flag.tr_prod,Sub.indicator_tr] at e
  cases i <;> simpa using e
set_option synthInstance.maxSize 2048 in
lemma sling (v u:V.Aut)
    (warp:∀ i, u.hom * (b.leg p i false * (v.hom * b.leg p false false)) =
      b.leg p i true * (v.hom * b.leg p false false)) :
    h.send p (v.move (b.band p false).flag) = u.graph.flag:=by
  have g (i) (x:V.El ⊤) (hx:(v.image (b.band p false)).contains x) :
      u (b.leg p i false x) = b.leg p i true x:=by
    obtain ⟨y,my,rfl⟩ := Hom.mem_image.mp hx
    obtain ⟨z,rfl⟩ := Hom.mem_range.mp my
    simp only [← Hom.mul_apply, warp i]
  apply Obj.Flag.ext
  intro t
  rw [send_def,Iso.cut_move,Flag.cut_prod,Iso.cut_move,Sub.cut_flag,Sub.cut_flag]
  split
  · rw [Hom.image_bot,Flag.Duo.bot,Hom.image_bot]
  split
  · simp only [Hom.image_top,Iso.range_eq,Flag.Duo.top]
  apply Sub.eq_of_le_of_dim_ge
  · rw [Hom.image_le_iff]
    intro w hw
    rw [Sub.mem_prod] at hw
    rw [h.relay_hom,remix_apply,Hom.pair_mem_graph,Hom.apply_add,g _ _ hw.1,g _ _ hw.2]
  · rw [Iso.dim_image, Sub.dim_prod,Iso.dim_image,h.band_dim,Hom.dim_graph]
end Covers
end Board
end Pas
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.RankCircuits.Torque.Spar.Tack
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
namespace Ink
variable [PlaceAPI] {z:Archive}
  {s:Slot} {F:Cab z} {q:HParam} {k l:Steps z} {x y w:Paint z.Spect}
set_option synthInstance.maxSize 2048 in
structure Rig (F:Cab z) (s:Slot) (k:Steps z):Prop where
  good:s.Good gS
  small (i):Grow (2) (phase s.a (k i)) (1)
  free:hpFree F.air.home k
set_option synthInstance.maxSize 2048 in
structure Breeze (F:Cab z) (s:Slot) (x:Paint z.Spect):Prop where
  good:s.Good gS
  small (i):Grow (2) (x i) (hsqrt s.a)
  free:hpFree F.air.home x
abbrev puff (F:Cab z) (s:Slot) (x:Paint z.Spect) :=
  F.torch.swing s F.air.home x
def tack (F:Cab z) (s:Slot) (q:HParam) (k:Steps z) (x:Paint z.Spect) :=
  F.torch.mast s k • puff F s x • F.lamp s q
set_option synthInstance.maxSize 2048 in
lemma legal_tack (F:Cab z):Legal (tack F):=by
  refine legal_fun fun _ _ s=>plot_fun fun _ r _ q=>plot_fun fun _ t _ k=>plot_fun fun I u _ x=>?_
  have a:=((s.reindex r).reindex t).reindex u
  have g:=Flag.legal_smul.map (z.main.legal_X.map a)
  exact (g.app ((F.torch.legal_mast.map a).app (k.reindex u))).app
    ((g.app ((((F.torch.legal_swing.map a).app (legal_auto _ I)).app (legal_auto F.air.home I)).app x)).app
      ((F.legal_lamp.map a).app ((q.reindex t).reindex u)))
section
omit [PlaceAPI]
set_option synthInstance.maxSize 2048 in
lemma phase_add (a:(fixed Real)) (i j:(fixed Int)) :
    phase a (i+j) = phase a i + phase a j:=by unfold phase; rw [hintCast_add,add_div,add_div]
set_option synthInstance.maxSize 2048 in
lemma phase_sub (a:(fixed Real)) (i j:(fixed Int)) :
    phase a (i-j) = phase a i - phase a j:=by unfold phase; rw [hintCast_sub,sub_div,sub_div]
set_option synthInstance.maxSize 2048 in
lemma Ready.good (r:Ready s):s.Good gS := Slot.good37 r.1 (QS_strictMono.monotone (by decide:200000≤1000000))
set_option synthInstance.maxSize 2048 in
lemma live (h:s.Good gS):z.main.Live s := z.main.live (Slot.later35 h.1 (QS_strictMono.monotone (by decide:1000000≤200000000)))
end
set_option synthInstance.maxSize 2048 in
lemma Rig.load (h:Rig F s k):LoadsRaw k:=by
  intro i
  have b:(QS 25000000).Mod (hsqrt s.a):=h.good.1.1.root24.mono
    (QS_strictMono.monotone (by decide:1000000≤25000000))
  have p:0<hsqrt s.a:=by
    have u:=trop_hsqrt s.a
    rw [max_eq_left s.a_pos.le] at u
    exact lt_of_le_of_ne u.1 (fun e=>by rw [←e,zero_pow (by decide)] at u;exact s.a_pos.ne u.2)
  have t:Grow pasFuel (phase s.a (k i)*hsqrt s.a) 1:=by
    simpa only [mul_one] using Grow.mul (Grow.weaken (h.small i)) (Grow.change b (QS_cmp 25000000).1)
  have v:=t.mul (Grow.refl shearBase)
  rwa [phase,div_mul_cancel₀ _ p.ne',div_mul_cancel₀ _ (expU_large 5119).1.ne',one_mul] at v
set_option synthInstance.maxSize 2048 in
lemma Rig.zero (F:Cab z) (h:s.Good gS):Rig F s 0 :=
  ⟨h,fun _ => by simp [phase]; exact Grow.zero _,hpFree.zero _⟩
set_option synthInstance.maxSize 2048 in
lemma Rig.const (F:Cab z) (h:s.Good gS) {i} (hi:Grow (2) (phase s.a i) (1)) :
    Rig F s (iconst _ i) :=
  ⟨h,fun _ => by rw [iconst_apply]; exact hi,hpFree.const _ _⟩
set_option synthInstance.maxSize 2048 in
lemma Rig.add (h:Rig F s k) (g:Rig F s l):Rig F s (k+l) :=
  ⟨h.good,fun i => by rw [Arr.add_apply,phase_add]; exact (h.small i).add (g.small i),
   h.free.add g.free⟩
set_option synthInstance.maxSize 2048 in
lemma Rig.sub (h:Rig F s k) (g:Rig F s l):Rig F s (k-l) :=
  ⟨h.good,fun i => by rw [Arr.sub_apply,phase_sub]; rw [sub_eq_add_neg];exact (h.small i).add (Grow.trans (Grow.of_abs_le (abs_neg _).le) (g.small i)),
   by rw [sub_eq_add_neg]; exact h.free.add g.free.neg⟩
lemma Breeze.zero (F:Cab z) (h:s.Good gS):Breeze F s 0 :=
  ⟨h,fun _ => by simp; exact Grow.zero _,by
    have w:(0:Paint z.Spect)=iconst _ (0:Hy ℝ):=by apply arr_ext;intro i;simp
    rw [w]; exact hpFree.const _ _⟩
lemma Breeze.const (F:Cab z) (h:s.Good gS) {u} (hi:Grow (2) (u) (hsqrt s.a)) :
    Breeze F s (iconst _ u) :=
  ⟨h,fun _ => by rw [iconst_apply]; exact hi,hpFree.const _ _⟩
lemma Breeze.ready (h:Breeze F s x):Pas.Ready F.air.home (tickMany x) :=
  .tick vol_volLong h.free (fun i => (h.small i).weaken.trans
    (Grow.change h.good.1.1.root24 (Grow.change (Scale.le_def.mp (show gS≤QS 25000000 from
       QS_strictMono.monotone (by decide:1000000≤25000000))) (QS_cmp 25000000).1)))
lemma Breeze.caravan (h:Breeze F s x) :
    Caravan (fun r => puff F r x) (fun _ _ K => K.swing F.torch F.air.home x) :=
  .swing F.torch h.ready
lemma Breeze.mast (h:Breeze F s x) (g:Rig F s k) :
    Commute (puff F s x) (F.torch.mast s k) := by
  have t := F.torch.trio (live h.good)
  exact t.mast.move_fire t.gun_mast h.ready g.load g.free
lemma puff_zero (F:Cab z) (h:s.Good gS):puff F s 0 = 1 := by
  have e:(0:Paint z.Spect) = iconst _ 0 := by first | rfl | simp [std_add,std_mul,std_neg]
  rw [e]
  exact F.glide_zero (live h)
lemma tack_zero (F:Cab z) (h:s.Good gS) (q k) :
    tack F s q k 0 = F.torch.mast s k • F.lamp s q := by rw [tack,puff_zero F h,one_smul]
lemma tack_nil (F:Cab z) (h:s.Good gS) (q x) :
    tack F s q 0 x = puff F s x • F.lamp s q := by
  rw [tack,(F.torch.trio (live h)).mast_zero,one_smul]
variable {A:NSA.Obj.{0}} [HIdx A] {p:HP z.Spect A}
lemma lamp_ramp (F:Cab z) (h:s.Good gS) (n:NS q) (p:HP z.Spect A) :
    Ramp ((z.helm s).focus p) (F.lamp s q) (fun _ => F.lamp s q) :=
  (F.lamp_linen (Slot.good37 h (QS_strictMono.monotone (by decide:1000000≤30000000))) n).ramp_port p
lemma puff_ramp (h:Breeze F s x) (n:NS q) (o:hpOrth F.air.home p) :
    Ramp ((z.helm s).focus p) (puff F s x • F.lamp s q)
      (fun i => puff F s (atPort p x i) • F.lamp s q) :=
  (lamp_ramp F h.good n p).smul ((F.torch.trio (live h.good)).gun.route_glide h.ready o)
lemma tack_ramp (g:Rig F s k) (h:Breeze F s x) (n:NS q) (o:hpOrth F.air.home p) :
    Ramp ((z.helm s).focus p) (tack F s q k x)
      (fun i => tack F s q (atPort p k i) (atPort p x i)) :=
  (puff_ramp h n o).smul ((F.torch.trio (live h.good)).mast.route_port g.load p)
end Ink
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.EllipticRank.Ambient.Blues.Headset
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square Gate Gems FQ
open DeskTheory
namespace Production.Panel
variable {P:Production} {S:P.Shape} (F:P.Panel S)
  {B:P.Shape} (x:P.Ore B)
open Real
def Tight (w:ℝ) (f:B.Hom S) :=
  ∀ a, F.Box w (F.voiced x f a)
variable {x F} {w u:ℝ} {f g:B.Hom S}
lemma Tight.mono (h:F.Tight x w f) (l:w ≤ u):F.Tight x u f :=
  fun a => (h a).mono l
lemma from_box {line:(P.floor x).Ω → F.Line}
    (box:∀ a, F.Box w (line a))
    (room:2 * exp w < (2:ℝ)^P.dial.k)
    (eq:∀ a i, F.record (line a) i = P.hear x f a i) :
    F.Tight x w f ∧ F.voiced x f = line := by
  have e:F.voiced x f = line := by
    funext a; change F.replay _ = _
    rw [←funext (eq a), (box a).replay_record room]
  exact ⟨by unfold Tight; rw [e]; exact box, e⟩
set_option synthInstance.maxSize 2048 in
lemma dye_sub (h:F.Tight x w f) (k:F.Tight x w g)
    (room:2 * exp (w+1) < (2:ℝ)^P.dial.k) :
    F.Tight x (w+1) (f-g) ∧
      F.dye x (f-g) = F.dye x f - F.dye x g := by
  have e := from_box (F := F) (x := x) (f := f-g)
    (line := fun a => F.voiced x f a - F.voiced x g a)
    (fun a => by simpa [sub_eq_add_neg] using (h a).add (k a).neg)
    room (fun a i => by rw [map_sub,voiced_record,voiced_record]; rfl)
  refine ⟨e.1, ?_⟩
  funext j a
  simp only [dye,e.2,Pi.sub_apply,map_sub]
lemma dye_track (h:F.Tight x w f)
    {A:Matrix P.L P.L P.K} (ok:Integral A)
    (room:2 * exp (w + (rowHt A + 2*P.kit.surcharge)) < (2:ℝ)^P.dial.k) :
    let g := (F.strut (P.kit.table A)).comp f
    F.Tight x (w + (rowHt A + 2*P.kit.surcharge)) g ∧
      F.dye x g = F.belt (fun _ => A) (F.dye x f) := by
  intro g
  have e := from_box (F := F) (x := x) (f := g)
    (fun a => (h a).mix (F.budgeted_track ok))
    room (fun a i => by rw [mix_record,voiced_record]; rfl)
  refine ⟨e.1, ?_⟩
  funext j a v σ
  simp only [dye,e.2,belt]
  change Frost.spray (F.mix (P.kit.table A) (F.voiced x f a) j v) σ = _
  rw [mix_track]
  exact Track.coe_act ok _
end Panel
end Production
end Casting
end EllipticRank
end NumberTheory
end OAI
end
end
-- OAI.NumberTheory.EllipticRank.Ambient.Blues.Rebound
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square Gate Gems FQ
open DeskTheory
namespace Production
variable (P:Production) {R S T:P.Shape} (x:P.Ore R)
set_option synthInstance.maxSize 2048 in
structure StepsTo (f:R.Hom S) (d:P.Row x):Prop where
  attends:P.Attends x d
  off:d.Vanish (P.hear x f)
  pays:d.H (P.hear x f) = 0
  dom:d.ctx.Dom id (P.floor x) id
  eq:d.e + (P.floor x).ent (P.hear x f) = (P.floor x).ent id
theorem steps [Laws P.theater.P] (f:R.Hom S) :
    ∃ d, P.StepsTo x f d := by
  have:Grading P.script.P := (‹Laws P.theater.P›).toGrading
  obtain ⟨a,h⟩ := Grading.merge (P.floor x)
  obtain ⟨k,_,t,_⟩ := Grading.reveal a (P.hear x f)
  refine ⟨k, fun i => ?_, t.vanish, t.trivial,
    t.dom.trans (h.dom id), ?_⟩
  · exact (h.carry i).trans (t.carry.comp ((P.floor x).sym i))
  · erw [t.e, ←h.H, ←h.H, sub_add_cancel]
def crowd :=
  ((P.floor x).prod (P.floor x)).ent (fun a => P.call x a.1 + P.call x a.2) / P.stage.E P.shard
def tOh (d:P.Row x) (g:R.Hom T) :=
  d.H (P.hear x g) / P.stage.E P.shard
variable {P x} [Laws P.theater.P] {f:R.Hom S} {d:P.Row x}
set_option maxHeartbeats 1400000 in
theorem StepsTo.bounds (h:P.StepsTo x f d) (g:R.Hom T) :
    P.heardEnt x LinearMap.id +
      P.heardEnt x (show R.Hom (Gems.Shape.prod S T) from f.prod g)
      ≤ P.heardEnt x f + P.crowd x + P.tOh x d g := by
  have:Flow.Laws P.script.P.flow := DeskTheory.Proof.Kit.flow_laws P.script.kit
  simp only [heardEnt,crowd,tOh,←add_div]
  apply div_le_div_of_nonneg_right _ (P.stage.E_pos _).le
  change (P.floor x).ent (P.call x) + _ ≤ _
  rw [show (P.floor x).ent (P.call x) = (P.floor x).ent id
      from (P.floor x).ent_comp_eq (P.call_injective x) id,
      ←h.eq, add_comm (Desk.e d), add_assoc, add_assoc]
  apply add_le_add le_rfl
  have low := Flow.Deck.ent_change
    (Flow.Deck.mk d.ctx 0 (P.call x))
    (Flow.Deck.mk (P.floor x) 0 (P.call x))
    (show R.Label →+ (Gems.Shape.prod S T).Label from {
      toFun a i := f.prod g (a i)
      map_zero' := by funext; simp
      map_add' _ _ := by funext; simp })
  erw [Flow.Deck.map_mk,Flow.Deck.map_mk,Flow.Deck.add_mk] at low
  simp only [Flow.Deck.ent_mk] at low
  rw [show d.e = d.ctx.ent (P.call x)
      from (d.ctx.ent_comp_eq (P.call_injective x) id).symm]
  erw [Flow.Deck.ent_mk] at low
  apply low.trans
  apply add_le_add
  · exact h.dom.2 _ (fun a b => P.call x a + P.call x b)
  · apply (d.ctx.ent_comp_le (fun c:S.Label × T.Label => fun i => (c.1 i,c.2 i))
      (fun a => (P.hear x f a,P.hear x g a))).trans
    simpa only [show d.ctx.ent (P.hear x f) = 0 from h.pays, zero_add]
      using d.ctx.ent_pair_le (P.hear x f) (P.hear x g)
end Production
end Casting
end EllipticRank
end NumberTheory
end OAI
end
end
-- OAI.NumberTheory.EllipticRank.Ambient.Tide.Cleat
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
open NumberField WPrism DeskTheory Gate Gems FQ
open OAI.NumberTheory.RankCircuits.Flow (Test)
namespace Scenery
variable (z:Scenery) {p:Nat.Primes} (A:z.Port p)
  {I T:Type} [Finite I] [Finite T]
omit [Finite I] in
lemma quay_crates (j:ℕ) (v) :
    z.quay A (A.crates j I) v =
      (z.horn A v).pad j (I × Arch z.K) := by
  funext i
  let c:A.Chip := ⟨v,i⟩
  rw [quay, Atlas.crates, c.P.trace_crate ⟨j,c.D.d⟩, Pane.flat_plinth]
  rfl
variable [law:Laws z.theater.P]
include law in
lemma cleat {w:ℝ} {j:ℕ} (hj:j ≤ A.k) (bw:w+2 ≤ j * ell p)
    {s c x} (h:z.Focus (T := T) (I := I) s w c x)
    {α:Type} (g:c.Ω → α) (v:FinEmb z.K p) :
    Pays c v (z.klaxon A (A.crates j I) v z.scanTime x)
      (Test.exact z.scanTime g) 0 := by
  letI fl:Flow.Laws z.theater.P.flow := z.theater.kit.flow_laws
  let := Fintype.ofFinite T
  let := Fintype.ofFinite I
  rw [klaxon_eq, z.quay_crates]
  let t (a:T):Sheet z.scene p c.Ω :=
    Test.exact z.scanTime (digit p j ∘ (fun i => x i a))
  have nn:0 ≤ z.scanTime := by
    unfold scanTime
    have := z.depth_fit.1; positivity
  apply Pays.smaller (G:=z.theater.P) (u:=∑ a,t a)
  · refine Pays.gratis (G:=z.theater.P) (f:=t) (fun a=>?_) Finset.univ
    have e := @Scanner.pad_free _ _ _ _ _ _ _ _ _ _ _ (z.horn A v)
      _ _ _ _ z.theater.P c v fl law.toProbing (A.fits v _) nn (fun i => x i a) j hj
    apply Pays.enlarge (G:=z.theater.P) e
    exact Test.le_total (fun b => (z.horn A v).scan _ (fun i => x i b) _) _
  · apply Test.exact_le.mpr
    intro i k ag
    refine congrArg g (h.inj (funext fun a => funext fun r => Tin.mod_inj ?_
      (congrFun (ag.eq (Test.le_total t a)) r)))
    apply (abs_sub _ _).trans_lt
    apply (add_le_add (h.box i a r) (h.box k a r)).trans_lt
    suffices Real.exp (w+2) ≤ (↑(p.val^j:ℕ):ℝ) by
      refine lt_of_lt_of_le ?_ this
      rw [Real.exp_add]; nlinarith [Real.exp_pos w,Real.add_one_le_exp 2]
    apply (Real.exp_le_exp.mpr bw).trans
    rw [Real.exp_nat_mul,WPrism.ell, Real.exp_log (prime_pos p), Nat.cast_pow]
end Scenery
namespace Production
variable (P:Production) {p:Nat.Primes} {R:P.Shape} {r:Voice R}
lemma tap_heard (hp:p ∈ P.primes) {S} (g:R.Hom S) (x:P.Ore R)
    (v:FinEmb P.K p) :
    P.earshot x (P.frame.tap r g) v = Test.exact P.scanTime (P.hear x g) := by
  simp [earshot, hp]
  erw [Frame.tap,Test.exact_shift,Test.exact_retime,
    Test.exact_pull,zero_add,mul_comm]
  apply congrArg (Test.exact _)
  funext i a
  change g (r.cast (r.code (P.call x i)) a) = _
  rw [Voice.cast_code]
variable [Laws P.theater.P]
lemma siren_cleat (hp:p ∈ P.primes) {A:P.Port p}
    {T I:Type} [Finite I] [Finite T]
    {x:P.Ore R} {f:P.BandRead T I r} {j:ℕ} {w}
    (hj:j ≤ A.k) (bw:w+2 ≤ j * ell p)
    {s} (h:P.Focus s w (P.floor x) (P.broadcast x f)) :
    P.Bonus x p (P.siren A f (A.crates j I)) (P.frame.tap r LinearMap.id) := by
  intro v
  rw [P.tap_heard hp,P.siren_heard _ _ _ hp]
  exact P.cleat _ hj bw h _ v
end Production
end OAI.NumberTheory.EllipticRank.Casting
end
end
-- OAI.NumberTheory.EllipticRank.Ambient.Tide.Delay
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
open NumberField WPrism DeskTheory Gate Gems FQ
local instance landLE106 {k₀:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ}
    {A:Atlas k₀ p n b} {I:Type} : LE (A.Land I) :=
  inferInstanceAs (LE (∀ c:A.Chip, c.P.Rack I))
open OAI.NumberTheory.RankCircuits.Flow (Test)
namespace Scenery
variable (z:Scenery) {p:Nat.Primes} (A:z.Port p)
  {I:Type} (d:A.Chip → ℕ) {X:A.Land I}
open Atlas
lemma quay_time (c:A.Chip) (y) :
    y ∈ z.quay A ((time d).pull X) c.v c.i ↔
      c.P.u ^ d c • y ∈ z.quay A X c.v c.i := by
  obtain ⟨x,rfl⟩ := (xray z.kit.b).surjective y
  rw [quay,quay, ← map_smul, xray_flat,xray_flat]
  change c.P.U ^ d c • c.P.push x ∈ X c ↔
    c.P.push (c.P.u ^ d c • x) ∈ X c
  rw [← map_smul]
  congr! 2
  change (algebraMap _ _ c.P.u) ^ d c • x = _
  rw [← map_pow, algebraMap_smul]
open Spectrum
lemma fits_less (v) {a:ℝ} (ha:0 ≤ a) :
    (z.horn A v).Fits (z.scanTime-a) :=
  fun i => (mul_le_mul_of_nonneg_left (sub_le_self _ ha) (A.g.cell i).pos'.le).trans
    (A.fits v z.wf i)
lemma reads_time [Fintype I] (h:A.sea I ≤ X) {α:Type} (v)
    (w:World z.scene p α) (x:α → I × Arch z.K → ℤ) :
    let M := z.horn A v
    M.Reads (z.scanTime) w x (z.quay A ((time d).pull X) v) ↔
      ∀ i, ∀ r ∈ (M.ray i).D.dual (z.quay A X v i),
        (A.P v).u ^ d ⟨v,i⟩ • r ∈ (M.ray i).hears (z.scanTime) w x :=
  forall_congr' fun i => Pane.turn _ (z.quay_floor A h v i)
    (Ray.hear_floor _ (A.fits v z.wf i) w x) _ (z.quay_time A d ⟨v,i⟩)
variable [Laws z.theater.P] {c:z.StageDoor} [Fintype I] {T:Type} [Finite T]
lemma checks {v b} (fit:(z.horn A v).Fits b)
    (x:c.Ω → T → z.Tape I) (X:A.Land I) :
    Checks c v (z.klaxon A X v b x)
      (fun w => ∀ j, (z.horn A v).Reads b w (fun i => x i j) (z.quay A X v)) := by
  let := Fintype.ofFinite T
  rw [klaxon_eq]
  letI fl:Flow.Laws z.theater.P.flow := z.theater.kit.flow_laws
  exact Checks.sum (G:=z.theater.P) fun j => Scanner.checks (G:=z.theater.P) _ fit _ _
end Scenery
namespace Production
variable (P:Production) {p:Nat.Primes} (A:P.Port p)
  {R:P.Shape} {r:Voice R}
  {I T:Type} [Finite I] [Finite T] (x:P.Ore R) (f:P.BandRead T I r)
abbrev delay (t:P.frame.Cmd r) (a:ℝ):P.frame.Cmd r :=
  fun v => (t v).shift (-a)
lemma delayed (hp:p ∈ P.primes) (X:A.Land I) (a:ℝ) (v:FinEmb P.K p) :
    P.earshot x (P.delay (P.siren A f X) a) v =
      P.klaxon A X v (P.scanTime-a*P.n) (P.broadcast x f) := by
  simp [earshot, hp, delay, siren_emb]
  change ((((P.klaxon A X v 0 f).shift (-a)).shift _).retime _).pull _ = _
  rw [Test.shift_shift,Scenery.klaxon_shift,zero_add,Scenery.klaxon_retime,
    neg_add_eq_sub,mul_comm,sub_mul,Scenery.klaxon_pull]
  rfl
variable [Laws P.theater.P] (hp:p ∈ P.primes)
  (d:A.Chip → ℕ) {a:ℝ} {X:A.Land I} (h:A.sea I ≤ X) (ha:0 ≤ a*P.n)
include hp h ha
lemma delay_lo (lo:∀ c:A.Chip, a*P.n*c.cell.b ≤ d c * c.P.μ) :
    P.Bonus x p (P.delay (P.siren A f X) a)
      (P.siren A f ((Atlas.time d).pull X)) := by
  let := Fintype.ofFinite I
  intro v
  rw [P.delayed _ _ _ hp,P.siren_heard _ _ _ hp]
  refine (P.checks A (P.fits_less A v ha) _ _).implies
    (P.checks A (A.fits v P.wf) _ _) (fun w k j => ?_)
  exact (P.reads_time A d h v w _).mpr fun i _ hr =>
    Ray.played_lo _ ha (lo ⟨v,i⟩) (k j i hr)
lemma delay_hi (hi:∀ c:A.Chip, d c * c.P.μ ≤ a*P.n*c.cell.a) :
    P.Bonus x p (P.siren A f ((Atlas.time d).pull X))
      (P.delay (P.siren A f X) a) := by
  let := Fintype.ofFinite I
  intro v
  rw [P.delayed _ _ _ hp,P.siren_heard _ _ _ hp]
  refine (P.checks A (A.fits v P.wf) _ _).implies
    (P.checks A (P.fits_less A v ha) _ _) (fun w k j i _ hr => ?_)
  exact Ray.played_hi _ ha (hi ⟨v,i⟩)
    ((P.reads_time A d h v w _).mp (k j) i _ hr)
end Production
end OAI.NumberTheory.EllipticRank.Casting
end
end
-- OAI.NumberTheory.EllipticRank.LEX.Gain
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open OAI.NumberTheory.RankCircuits.Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField
namespace Env
variable {E:Env}
local instance cabLaunchInst0158x1:(fun {t:Sort _} (_:t) => t) (@Kit.flow_laws) := @Kit.flow_laws
lemma manifest_fee (E:Env) {F:Type} [Finite F] [Nonempty F] (X:Exact F) :
    E.C.fees.total (manifest E.S E.K X) = 0 := by
  induction X using Test.plain_induction with
  | zero => rw [map_zero]; rfl
  | exact => rw [manifest_exact]; rfl
  | add _ _ i j => rw [map_add,fees_add,i,j,add_zero]
namespace Chart
variable (c:E.Chart)
abbrev reel := Kit.rig c.ctx 0
lemma reel_ready:c.reel.Ready := Kit.rig_ready _
def manifestAt (u) (X:Exact E.Ω) :=
  manifest E.S E.K (((X.dil E.D).pull c.emb).shift (-(E.D * u)))
lemma up (v:E.Mode) (u) (X:Exact E.Ω) :
    c.q v u (widen X) =
      c.reel.up (flavor v) (c.manifestAt u X) / E.Z := by
  rw [q,Test.widen_dil,Test.widen_pull,
    ← c.ctx.Q_shift _ _ _ (-(E.D * u)),
    show (fun _:c.ctx.I => E.D*u + -(E.D*u)) = 0 from funext fun _ => add_neg_cancel _,
    Test.widen_shift,Kit.Q_widen]
  rfl
set_option maxHeartbeats 900000 in
lemma cold (u) (X:Exact E.Ω) :
    c.q none u X = c.reel.price .cold (c.manifestAt u X) / E.Z := by
  have h:=c.up none u X
  erw [Test.widen_plain X] at h
  exact h.trans (congrArg (· / E.Z) (c.reel_ready.roll.up_cold _))
lemma bounded (v:E.Mode) : ∃ b, ∀ u X, c.q none u X - c.q v u (widen X) ≤ b := by
  refine ⟨(Fintype.card (Arch E.K) * E.C.fees.total (c.reel.shot 0).cfg +
    c.reel.price (flavor v) 0) / E.Z, fun u X => ?_⟩
  have g:(c.manifestAt u X).Good := good_manifest _ _ _
  have i := c.reel_ready.roll.lower (flavor v) g
  have no:E.C.fees.total (Config.pull c.reel.port (c.manifestAt u X)) = 0 := by
    unfold manifestAt
    erw [← manifest_pull, manifest_fee E]
  rw [Reel.trial_cfg, fees_add, no, add_zero] at i
  erw [cold,up,← sub_div,Reel.up]
  exact div_le_div_of_nonneg_right (by linarith only [i]) E.Z_pos.le
end Chart
namespace Trace
variable {τ:E.Trace} {A:Exact E.Ω} {v:E.Mode}
lemma Good.gap_zero (g:τ.Good A) (v):τ.gap (A.stamp 0) v = 0 := by
  rw [gap,g.zero,g.at_zero,sub_self]
lemma Good.gap_grows (g:τ.Good A) (v) :
    MonotoneOn (fun s => τ.gap (A.dil s) v) (Set.Ici 0) := by
  intro a ha b hb l
  obtain ⟨t,ht,rfl⟩ := exists_nonneg_add_of_le l
  have i := ((g.dil (a+t)).valid (some v)).stitch
    ((g.dil a).valid _) ((g.dil t).cold) (Test.stitch_widen_dil ..)
  unfold gap
  dsimp only
  rw [g.scale ha,g.scale hb,add_mul]
  rw [g.scale ht] at i
  linarith only [i]
lemma Good.gap_bounded (g:τ.Good A) (v) :
    ∃ b, ∀ s, τ.gap (A.dil s) v ≤ b := by
  obtain ⟨c,r,m⟩ := (g.supported.charts.and g.based.charts).exists
  obtain ⟨b,h⟩ := c.bounded (some v)
  refine ⟨b - τ.earned v, fun s => ?_⟩
  have u:Scoped c (A.dil s) := Scoped.dil_iff.mpr m
  refine le_of_tendsto (((g.dil s).cold.tendsto r u).sub
    (((g.dil s).valid (some v)).tendsto r (Scoped.widen_iff.mpr u))) ?_
  refine .of_forall fun κ => ?_
  rw [bill_cold, bill_eq, ← map_add,credit_some]
  linarith only [h (τ.origin κ) (τ.prolog c κ + A.dil s)]
lemma Good.gap_nonneg (g:τ.Good A) (v):0 ≤ τ.gap A v := by
  simpa [g.gap_zero] using! g.gap_grows v (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_one) zero_le_one
lemma Good.cold_bound (g:τ.Good A) (v):τ.q v (widen A) ≤ τ.p A := by
  cases v
  · erw [Test.widen_plain A]
  · exact sub_nonneg.mp (g.gap_nonneg _)
lemma Good.gain_limit (g:τ.Good A) (v) :
    Tendsto (fun s => τ.gap (A.dil s) v) atTop (𝓝 (τ.gain A v)) := by
  let f (s) := τ.gap (A.dil (max 0 s)) v
  have m:Monotone f := fun _ _ l =>
    g.gap_grows v (Set.mem_Ici.mpr (le_max_left ..)) (Set.mem_Ici.mpr (le_max_left ..)) (max_le_max le_rfl l)
  have bd:BddAbove (Set.range f) := by
    obtain ⟨b,h⟩ := g.gap_bounded v
    exact ⟨b, Set.forall_mem_range.mpr (fun _ => h _)⟩
  have l:Tendsto (fun s => τ.gap (A.dil s) v) atTop (𝓝 (⨆ s, f s)) := by
    apply (tendsto_atTop_ciSup m bd).congr'
    filter_upwards [eventually_ge_atTop 0] with s hs
    simp [f,max_eq_right hs]
  rwa [gain,l.limUnder_eq]
lemma Good.le_gain (g:τ.Good A) (v) {r:ℝ} (h:0 ≤ r) :
    τ.gap (A.dil r) v ≤ τ.gain A v :=
  ge_of_tendsto (g.gain_limit v) ((eventually_ge_atTop r).mono fun _ l =>
    g.gap_grows v h (h.trans l) l)
lemma Good.gain_nonneg (g:τ.Good A) (v):0 ≤ τ.gain A v := by
  simpa [g.gap_zero] using! g.le_gain v le_rfl
end Trace
end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
-- OAI.NumberTheory.EllipticRank.LEX.Roster
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open OAI.NumberTheory.RankCircuits.Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField
namespace Env
variable {E:Env}
abbrev Roster (E:Env) (c:Ctx E.flow) := E.Batch (Kit.item c)
namespace Roster
variable {c:Ctx E.flow} (x:E.Roster c)
abbrev chart := Chart.roots x.roots
def vec := c.symbols.symm ∘ x.sym
@[simp] lemma sym_vec (i):c.sym i ∘ x.vec = (x.seat i).sym :=
  funext fun ω => congrFun (c.symbols.apply_symm_apply (x.sym ω)) i
lemma uses_vec:Uses x.chart x.vec := x.uses.map _
lemma on_vec:On x.roots x.vec := x.on_roots.map _
def idx:c.I ≃ x.chart.ctx.I :=
  Equiv.ofBijective (fun i => ⟨Spot.root (x.root i),Chart.mem_roots.mpr (x.mem i)⟩)
    (by
      constructor
      · exact fun _ _ e => x.inj (Spot.root.inj (congrArg Subtype.val e))
      · rintro ⟨p,m⟩
        obtain ⟨r,l,rfl⟩ := Finset.mem_map.mp m
        change r ∈ (x.roots:Set E.Root) at l
        rw [Batch.coe_roots] at l
        obtain ⟨i,rfl⟩ := l
        exact ⟨i,rfl⟩)
def symEq:x.chart.ctx.Ω ≃ c.Ω :=
  ((Equiv.piCongrLeft (fun p:x.chart.ctx.I => p.val.Sym) x.idx).symm.trans
    (Equiv.piCongrRight (fun i => (x.seat i).read))).trans c.symbols.symm
lemma symEq_sym (i:c.I) (ω) :
    c.sym i (x.symEq ω) = (x.seat i).read (x.chart.ctx.sym (x.idx i) ω) := by
  exact congrFun (c.symbols.apply_symm_apply (fun j => (x.seat j).read (x.chart.ctx.sym (x.idx j) ω))) i
lemma vec_emb:x.vec ∘ x.chart.emb = x.symEq := by
  funext ω
  apply c.symbols.injective
  funext i
  change (c.sym i ∘ x.vec) _ = c.sym i _
  rw [symEq_sym,sym_vec]
  exact congrArg _ (Chart.emb_at (x.idx i).2 ω)
lemma vec_surjective:Function.Surjective x.vec :=
  Function.Surjective.of_comp (by rw [x.vec_emb]; exact x.symEq.surjective)
abbrev backing (i) :
    (Kit.item x.chart.ctx (x.idx i)).Ω ≃ (Kit.item c i).Ω := (E.code _).back
def labEq:Kit.labels x.chart.ctx ≃ Kit.labels c :=
  (Equiv.piCongrLeft (fun p => (Kit.item x.chart.ctx p).Ω) x.idx).symm.trans
    (Equiv.piCongrRight x.backing)
open Config
lemma iso (s) :
    (Kit.rig x.chart.ctx s).Iso (Kit.rig c (s ∘ x.idx)) x.symEq x.labEq where
  port := by
    funext r
    apply c.symbols.injective
    funext i
    change c.sym i (x.symEq _) = c.sym i ((Kit.rig _ _).port _)
    rw [symEq_sym,Kit.rig_sym,Kit.rig_sym]
    exact (x.seat i).iso.comm _
  shot κ := by
    rw [Kit.rig_shot,Kit.rig_shot,map_sum]
    symm
    apply Fintype.sum_equiv x.idx
    intro i
    have q:(Kit.item x.chart.ctx (x.idx i)).reel.Iso
        (Kit.item c i).reel (x.seat i).read (x.backing i) := (x.seat i).iso
    rw [q.shot, ← Shot.pull_shift, Shot.pull_pull, Shot.pull_pull]
    rfl
lemma atQ (v:E.Mode) (s:E.Spot → ℝ) (T:Test (E.port v) c.Ω) :
    x.chart.atQ v s (T.pull x.vec) =
      c.Q v (fun i => E.D * s (x.idx i).val) (T.dil E.D) / E.Z := by
  rw [Chart.atQ,Test.pull_dil,Test.pull_pull,vec_emb,Kit.Q_eq,Kit.Q_eq]
  refine congrArg (· / E.Z) ?_
  exact Lab.pay_iso _ (x.iso _) (Kit.rig_run c _) _
lemma chart_q (v:E.Mode) (u:ℝ) (T:Test (E.port v) c.Ω) :
    x.chart.q v u (T.pull x.vec) =
      c.Q v (fun _ => E.D * u) (T.dil E.D) / E.Z :=
  atQ x v (fun _ => u) T
lemma feed_le_reveals (t:E.Spot → ℝ) (s:c.I → ℝ)
    (e:∀ i, t (x.idx i).val = s i) {P:Flow.Ports} :
    widen (J := P) (x.chart.feed t) ≤ (c.reveals s).pull x.vec := by
  rw [Chart.feed,map_sum,Test.sum_le]
  suffices j:∀ p:x.chart.ctx.I,
      Test.exact (t p.val) p.val.sym ≤ (c.reveals (P := P) s).pull x.vec by
    intro p m
    rw [widen_exact]
    exact j ⟨p,m⟩
  intro p
  obtain ⟨i,rfl⟩ := x.idx.surjective p
  rw [e]
  refine le_trans ?_ (Test.pull_mono (c.exact_sym_le s i) x.vec)
  rw [Test.exact_pull,sym_vec]
  exact Test.exact_le.mpr fun _ _ a => (x.seat i).read.injective (a.eq le_rfl)
lemma feed_value (t:E.Spot → ℝ) :
    ∑ p ∈ x.chart, t p * p.e =
      ∑ i, t (x.idx i).val * E.rate (Kit.item c i) := by
  rw [← Finset.sum_attach]
  symm
  refine Fintype.sum_equiv x.idx _ _ fun i => ?_
  exact congrArg (_ * ·) (x.seat i).e.symm
lemma exists_feed (s:c.I → ℝ) :
    ∃ t:E.Spot → ℝ, ∀ i, t (x.idx i).val = s i := by
  let f (i) := (x.idx i).val
  have h:Function.Injective f := fun _ _ e => x.idx.injective (Subtype.ext e)
  exact ⟨Function.extend f s 0,fun _ => h.extend_apply ..⟩
end Roster
namespace Trace
variable {τ:E.Trace} {v:E.Mode} {X Y:Test (E.port v) E.Ω}
lemma Valid.q_congr (V:τ.Valid v X) (l:X ≤ Y) (r:Y ≤ X) :
    τ.q v X = τ.q v Y := by
  have W := V.equivalent (Test.stamp_mono _ r) (Test.stamp_mono _ l)
  exact le_antisymm (V.mono W l) (W.mono V r)
lemma Good.p_congr {A B} (g:τ.Good A) (l:A ≤ B) (r:B ≤ A):τ.p A = τ.p B :=
  g.cold.q_congr l r
lemma start_feed {s:Finset E.Root} (h:Scoped (Chart.roots s) X)
    (t) (l:widen ((Chart.roots s).feed t) ≤ X) :
    (start s).Valid v X ∧
    (start s).q v X = (Chart.roots s).atQ v t X + ∑ p ∈ Chart.roots s, t p * p.e := by
  have V:(start s).Valid v X :=
    valid_start h.roots_based (by simpa using! Test.stamp_mono 0 l)
  exact ⟨V, (V.q_congr Test.snd_le (Test.add_le.mpr ⟨l,le_rfl⟩)).trans (start_q h t)⟩
end Trace
namespace Roster
variable {c:Ctx E.flow} (x:E.Roster c)
open Trace
lemma start_raw (v:E.Mode) (s) {T:Test (E.port v) c.Ω} (h:c.reveals s ≤ T) :
    (start x.roots).Valid v (T.pull x.vec) ∧
    (start x.roots).q v (T.pull x.vec) =
      c.Q v (fun i => E.D * s i) (T.dil E.D) / E.Z + ∑ i, s i * E.rate (Kit.item c i) := by
  obtain ⟨t,e⟩ := x.exists_feed s
  obtain ⟨V,q⟩ := start_feed (Scoped.pull x.uses_vec T) t
    ((x.feed_le_reveals t s e).trans (Test.pull_mono h x.vec))
  refine ⟨V,q.trans ?_⟩
  rw [x.atQ,x.feed_value]
  simp only [e]
local instance cabLaunchInst0163x1:(fun {t:Sort _} (_:t) => t) (@Kit.flow_laws) := @Kit.flow_laws
lemma start_price (v:E.Mode) (s) (T:Test (E.port v) c.Ω) :
    (start x.roots).q v ((c.reveals s + T).pull x.vec) =
      c.Q v (fun i => E.D * s i) (T.dil E.D) / E.Z + ∑ i, s i * E.rate (Kit.item c i) := by
  rw [(x.start_raw v s Test.fst_le).2, Test.add_dil,
    show (c.reveals (P := E.port v) s).dil E.D = c.reveals (fun i => E.D * s i) by
      simp [Flow.Ctx.reveals],
    (add_comm) (c.reveals _), c.Q_add_eq _ _ Test.snd_le]
lemma feed_vec (d):rootsTest x.roots d ≤ tap x.vec d := by
  have h:c.reveals (fun _ => d) ≤ Test.exact d (P := plain) (@id c.Ω) :=
    Test.sum_le.mpr fun _ _ => Test.exact_le.mpr fun _ _ a => congrArg _ (a.eq le_rfl)
  simpa [tap] using! (x.feed_le_reveals (fun _ => d) _ (fun _ => rfl)).trans (Test.pull_mono h _)
lemma good_vec (d):(start x.roots).Good (tap x.vec d) :=
  good_start (Based.exact_iff.mpr x.on_vec) (x.feed_vec _)
lemma starts_zero (v:E.Mode) (T:Test (E.port v) c.Ω) :
    (start x.roots).q v (Test.exact 0 x.vec + T.pull x.vec) =
      c.Q v 0 (T.dil E.D) / E.Z := by
  let Y:Test (E.port v) c.Ω := Test.exact 0 id
  have l:c.reveals 0 ≤ Y :=
    Test.sum_le.mpr fun _ _ => Test.exact_le.mpr fun _ _ a => congrArg _ (a.eq le_rfl)
  have q := (x.start_raw v 0 (T := Y + T) (l.trans Test.fst_le)).2
  have z:c.Q v 0 (Y + T.dil E.D) = c.Q v 0 (T.dil E.D) := by
    rw [add_comm]
    exact c.Q_add_eq _ _ ((c.exact_id_le_reveals (fun _ => le_rfl)).trans Test.snd_le)
  simpa [Y,z,show (fun _:c.I => (0:ℝ)) = 0 from rfl] using! q
lemma H_start {F:Type} (f:c.Ω → F) :
    (start x.roots).H (tap x.vec) (f ∘ x.vec) = c.ent f * (E.D / E.Z) := by
  refine (x.starts_zero none (.exact 1 f)).trans ?_
  have e:c.Q none 0 ((Test.exact 1 f).dil E.D) = E.D * c.ent f := by
    simpa only [smul_zero,Test.dil,Flow.Ctx.ent] using! Kit.cold_scale c 0 (.exact 1 f) E.D_pos.le
  rw [e]; ring
end Roster
end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
-- OAI.NumberTheory.RankCircuits.Torque.Relay.Hook
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
namespace Prism.Rotor
variable {S:NSA.Obj.{0}} {m:(fixed Nat)} (D:Rotor S m)
abbrev plug:Bit S := D.bit
def tail (i:Bool) := D.plug.take i D.k
variable [HIdx S]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxSize 2048 in
lemma warp_leg (i) :
    D.warp * (D.plug.leg i false * (D.encode * D.plug.leg false false)) =
    D.plug.leg i true * (D.encode * D.plug.leg false false) := by
  simp only [Bit.cross_eq106,← mul_assoc]
  open NSA.Pin21 in
    refine (NSA.Pin21.ask (ad (ad (ad (ad (ad start S) m) D) (HIdx.idxFin (I:=S))) (HIdx.idxDec (I:=S))) _).use ?_
  rintro ⟨⟨⟨⟨⟨_,S⟩,m⟩,D⟩,h⟩,d⟩
  letI := h
  letI := d
  exact D.rail.warp_identity _
end Prism.Rotor
set_option synthInstance.maxSize 2048 in
lemma Archive.wire (z:Archive) {s} (a:z.main.Live s) :
    (z.helm s).Covers LoadsMat :=
  (z.cold_fueled a).toCovers
namespace Prism.Rotor
variable {z:Archive} (T:Torch z) {m:(fixed Nat)}
  (D:Rotor z.Spect m) (s:Slot)
def hook:(z.main.X s).Aut :=
  (T.yaw s (D.tail true))⁻¹ * ((z.helm s).shift D.page D.gap * T.yaw s (D.tail false))
def lift:(z.main.X s).Aut :=
  T.yaw s (-D.k) * D.pulse z s
set_option synthInstance.maxSize 2048 in
lemma lift_sorted :
    (D.lift T s).move (D.sorted z s (natural _)) = D.gate T s := by
  exact mul_smul (T.yaw s (-D.k)) (D.pulse z s) (D.sorted z s _)
variable {s} (a:z.main.Live s)
include a
set_option synthInstance.maxSize 2048 in
lemma through_leg (i j) (R:(z.main.X s).End) :
    (z.helm s).leg D.plug i j * ((D.lift T s).hom * R) =
      ((T.yaw s (D.tail j))⁻¹).hom *
        ((z.helm s).leg D.plug i j * ((D.pulse z s).hom * R)) := by
  have h:SemiconjBy ((z.helm s).leg D.plug i j) (T.yaw s D.k).hom
      (T.yaw s (D.tail j)).hom :=
    (T.rigged a).fits (D.plug.load_leg ..) (T.pivot_safe _) (T.pivot_safe _)
      ((D.plug.fits_send i j D.k).harmonic_pivot _)
  rw [lift,Iso.hom_mul,(T.trio a).yaw_neg,mul_assoc,← mul_assoc,(Board.semi_hom_inv h).eq,
    mul_assoc]
namespace Valid
variable {D} {t:(fixed Real)} (h:D.Valid t) (w:D.Sized)
include h w
set_option synthInstance.maxSize 2048 in
lemma hook_leg (i) :
    (D.hook T s).hom * ((z.helm s).leg D.plug i false *
      ((D.lift T s).hom * (z.helm s).leg D.plug false false)) =
    (z.helm s).leg D.plug i true *
      ((D.lift T s).hom * (z.helm s).leg D.plug false false) := by
  rw [D.through_leg T a, D.through_leg T a, ← mul_assoc, ← Iso.hom_mul,
    hook, mul_assoc,mul_inv_cancel_right,Iso.hom_mul,mul_assoc]
  congr 1
  have b := z.wire a
  have E:(D.pulse z s).hom = (z.helm s).seat D.encode := h.pulse w a
  have W:((z.helm s).shift D.page D.gap).hom = (z.helm s).seat D.warp :=
    (z.cold_fueled a).shift_seat (h.ready w)
  have j := h.encode_load w
  have k := D.plug.load_leg
  rw [E,W]
  unfold Board.leg
  have r := j.mul (k false false)
  rw [← b.mul j (k false false), ← b.mul (k i false) r, ← b.mul (k i true) r,
    ← b.mul (show LoadsMat D.warp from (h.ready w).matrix) ((k i false).mul r),
    D.warp_leg]
set_option synthInstance.maxSize 2048 in
lemma sling :
    (z.wire a).send D.plug ((D.lift T s).move ((z.helm s).band D.plug false).flag) =
      (D.hook T s).graph.flag :=
  (z.wire a).sling _ _ _ (h.hook_leg T a w)
end Valid
end Prism.Rotor
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.RankCircuits.Torque.Spar.Dinghy
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
namespace Ink
set_option synthInstance.maxSize 2048 in
lemma veer {G} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj} {u v:V.Aut} (h:Commute u v) (X:V.Flag) :
    u • v • X = v • u • X := by rw [← mul_smul,h.eq,mul_smul]
set_option synthInstance.maxSize 2048 in
lemma act_nd₁ {G} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj} (u:V.Aut) (X Y:V.Flag) :
    Flag.nd₁ (u • X) (u • Y) = Flag.nd₁ X Y :=
  u.nd₁_move X Y
variable [PlaceAPI] {z:Archive}
  {s:Slot} {F:Cab z} {q:HParam} {k l:Steps z} {x y w:Paint z.Spect}
variable {δ θ:(fixed Real)}
omit [PlaceAPI] in
set_option synthInstance.maxSize 2048 in
lemma neat_vertical (h:s.Good gS) {u:(z.main.X s).Aut}
    (n:Neat u):Vertical z s u := by
  rintro f (rfl|⟨p,i,m,_,rfl⟩)
  · simp
  · have d:z.main.Cheap (z.main.powMat p i) := z.main.fee35 (m.mono (pin_d z))
    exact n (link_scalar (live h) d)
set_option synthInstance.maxSize 2048 in
lemma tack_still (F:Cab z) (r:Ready s) (n:NS q) (k x) :
    Still z s (tack F s q k x) :=
  ((lamp_floats F r n).toStill.move (neat_vertical r.good (Neat.swing ..))).move
    (neat_vertical r.good (Neat.mast ..))
omit [PlaceAPI] in
set_option synthInstance.maxSize 2048 in
lemma peak_exists {S:NSA.Obj.{0}} [f:HFinite S] (i:S) (s:Slot) (k:Shift S) :
    ∃ j:S, ∀ i, |phase s.a (k i)| ≤ |phase s.a (k j)| := by
  have : Nonempty S:=⟨i⟩
  let v : Paint S:=by
    open NSA.Pin21 in
      refine (im (ad (ad (ad (ad start S) k) s.a) shearBase) _).pick ?_
    rintro ⟨⟨⟨⟨_,S⟩,k⟩,a⟩,b⟩ i
    exact |(k i:ℝ)/b/Real.sqrt a|
  have e (j:S):v j=|phase s.a (k j)|:=by
    unfold v phase
    open NSA.Pin21 in
      refine (Pin21.ask (ad (ad (ad (ad (ad start S) k) s.a) shearBase) j) _).use ?_
    rintro ⟨⟨⟨⟨⟨_,S⟩,k⟩,a⟩,b⟩,j⟩
    rfl
  classical
  let pick (S:Type) (a:S) (v:S→ℝ):S:=if h:∃ j,∀ i,v i≤v j then h.choose else a
  let j:S:=by
    open NSA.Pin21 in
      refine (im (ad (ad (ad start S) i) v) _).pick ?_
    exact fun r=>pick _ r.1.2 r.2
  refine ⟨j,fun a=>?_⟩
  rw [←e,←e]
  have u:IsHFinite S:=f.out
  revert u
  open NSA.Pin21 in
    refine (Pin21.ask (ad (ad (ad (ad start S) i) v) a) _).use ?_
  rintro ⟨⟨⟨⟨_,S⟩,i⟩,v⟩,a⟩ h
  letI := h
  have:Nonempty S:=⟨i⟩
  have r:=Finite.exists_max v
  change v a≤v (pick S i v)
  rw [show pick S i v=r.choose from dif_pos r]
  exact r.choose_spec a

def flaw (z:Archive) (q:HParam) :=
  std (coarseK z.E) * (q.dome z.E).swap.charge
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 760000 in
lemma girder_cross (n:NS q) (a:Rig F s k) (b:Rig F s l) (c:Breeze F s x)
    (d:Kindling δ) :
    AlmostLE (2) ((F.torch.girder s δ (l-k) • tack F s q k x).nd₁ (tack F s q l x)) (
          z.main.G.res (flaw z q * δ)) := by
  let y := F.lamp s q
  let M := F.torch.mast s
  let U := F.torch.girder s δ (l-k)
  have r := b.sub a
  have h := live (z:=z) c.good
  have u:Commute (puff F s x) U :=
    (F.torch.tuned_girder h d).move_fire (F.torch.girder_gun h d).symm
      c.ready r.load r.free
  have v:Commute U (M k) :=
    F.torch.girder_mast h d r.load a.load
  rw [tack,tack,veer (c.mast a).symm,veer (c.mast b).symm,veer u.symm,act_nd₁,veer v]
  have lft := F.lamp_slip c.good n a.load r.load
  rw [add_sub_cancel,mul_smul] at lft
  have tr := (M k • U • y).nd₁_triangle (M k • M (l-k) • y) (M l • y)
  rw [act_nd₁,Flag.nd₁_comm (U • y)] at tr
  unfold flaw
  have ld:=F.girder_nd₁ c.good d n r.load
  have u₁:AlmostLE 2 ((M k • M (l-k) • y).nd₁ (M l • y)) 0:=by
    refine AlmostLE.trans (AlmostLE.of_le ((M k • M (l-k) • y).nd₁_le_nd (M l • y))) ?_
    apply AlmostEq.le
    rw [AlmostEq,sub_zero]
    exact fun e=>lft (Grow.weaken e)
  apply AlmostLE.trans (AlmostLE.of_le tr)
  have m:AlmostLE 2 ((M (l-k) • y).nd₁ (U • y)) (z.main.G.res (flaw z q * δ)):=
    fun e=>ld (Grow.weaken e)
  simpa only [add_zero,flaw] using AlmostLE.add m u₁
def fee (z:Archive) (θ δ:(fixed Real)):(fixed Real) :=
  std (coarseK z.E) * θ^2 / δ
set_option synthInstance.maxSize 2048 in
lemma Rig.freight (a:Rig F s k) (d:Kindling δ)
    (p:∀ i, |phase s.a (k i)| ≤ θ) (m:Grow (2) (θ) (1)) :
    z.main.Freight s (F.torch.girder s δ k).hom (fee z θ δ * s.mu) :=
  F.torch.girder_freight d a.good.1 m.weaken p
set_option synthInstance.maxSize 2048 in
lemma Rig.budget (a:Rig F s k) (d:Kindling δ)
    (p:∀ i, |phase s.a (k i)| ≤ θ) (m:Grow (2) (θ) (1)) :
    (z.torque.body s 0).Budget z.main.u (z.torque.body s 0)
      (F.torch.girder s δ k).hom (fee z θ δ * s.mu) :=
  (a.freight d p m).sq z.torque z.main.u.mod_zero z.torque.ready_coat
private lemma log106:1≤hsqrt packetLog ∧ gS.Mod (hsqrt packetLog):=by
  have l:=(logQ_large 10000003).1
  have h:=(logQ_large 10000003).2.1.abs_lt
  rw [abs_one,abs_of_pos l] at h
  have p:=trop_hsqrt packetLog
  refine ⟨by nlinarith only [p.1,p.2.trans (max_eq_left l.le),h],Scale.Mod.root24 ?_⟩
  have t:=Grow.trans_much (K36.same packetLog) (logQ_large 10000003).2.2
  exact Grow.trans (Grow.of_abs_le t.abs_lt.le) (N36.mq (by decide:0≤1000000))
set_option maxHeartbeats 610000 in
set_option synthInstance.maxSize 2048 in
lemma Rig.cheap (a:Rig F s k) (d:Kindling δ) (c:Much (2) (1) (δ * hsqrt packetLog)) :
    Much (2) ((z.fixture.bank s).pole (z.fixture.bank s) (F.torch.girder s δ k).hom) (flood z s) := by
  obtain ⟨j,p⟩ := peak_exists (Classical.ofNonempty) s k
  have m:Grow 2 |phase s.a (k j)| 1 :=
    Grow.trans (Grow.of_abs_le (abs_abs _).le) (a.small j)
  have u:(z.fixture.bank s).Budget z.main.u (z.fixture.bank s)
      (F.torch.girder s δ k).hom (fee z |phase s.a (k j)| δ * s.mu) :=
    (a.freight d p m).raw z.main.u.mod_zero z.fixture.worn_base
  have n := (z.fixture.bank s).pole_nonneg (z.fixture.bank s) (F.torch.girder s δ k).hom
  let t:=hsqrt packetLog
  let f:=fee z |phase s.a (k j)| δ
  have v:=Slot.miMu37 a.good
  have p:0<δ:=(inv_pos.mpr (Q_pos _)).trans_le d.1
  have t₀:0<t:=zero_lt_one.trans_le log106.1
  have mt:gS.Mod (s.mu*t):=(Slot.mu35 a.good.1).mul log106.2
  have vt:gS.Mod (s.mu*t)⁻¹:=by
    rw [mul_inv];exact v.mul (B35.down gS.mod_one (inv_pos.mpr t₀).le (inv_le_one_of_one_le₀ log106.1))
  have nt:=C38.nz vt (mul_pos s.mu_pos t₀)
  apply ((Foam.Matches.of_val z.main.G _).iff_much
    (Foam.Matches.of_res _ _ (mt.mono (gS_G z))) (Foam.Matches.ofNat _ 2)
    (C38.nz (vt.mono (gS_G z)) (mul_pos s.mu_pos t₀))).mpr
  have sf:Much 2 (f*s.mu) (s.mu*t):=by
    intro r
    have k':=r.mul (Grow.refl (δ*s.mu⁻¹))
    rw [show s.mu*t*(δ*s.mu⁻¹)=δ*t by field_simp [s.mu_pos.ne'],
      show f*s.mu*(δ*s.mu⁻¹)=std (coarseK z.E)*|phase s.a (k j)|^2 by
        unfold f fee;field_simp [s.mu_pos.ne',p.ne']] at k'
    apply c
    exact k'.trans (by simpa only [one_mul,one_pow,mul_one] using (grow_std (coarseK z.E)).mul (m.pow 2))
  have q:gS≤z.main.u:=QS_strictMono.monotone (by decide:1000000≤200000000)
  have q':gS≤z.main.h:=QS_strictMono.monotone (by decide:1000000≤400000000)
  have aux {x:Hy ℝ} (h:gS.Tiny x):Much 2 x (s.mu*t):=fun r=>nt (r.weaken.trans_much h)
  let x:=((z.fixture.bank s).pole (z.fixture.bank s) (F.torch.girder s δ k).hom).val
  have hi:Much 2 (max (x-f*s.mu) 0) (s.mu*t):=aux (Scale.Tiny.mono u.2 q)
  have lo:Much 2 (max (0-x) 0) (s.mu*t):=aux (Scale.Tiny.mono n q')
  rcases le_total 0 x with hx|hx
  · refine Grow.trans_much (Grow.of_abs_le ?_) (hi.add sf)
    rw [abs_of_nonneg hx]
    exact (sub_le_iff_le_add.mp (le_max_left _ _)).trans (le_abs_self _)
  · apply Grow.trans_much _ lo
    exact Grow.of_abs_le (by rw [abs_of_nonpos hx,zero_sub];exact (le_max_left _ _).trans (le_abs_self _))
omit [PlaceAPI] in
set_option synthInstance.maxSize 2048 in
lemma flaw_limited (n:NS q):Grow (2) (flaw z q) (1) := by
  unfold flaw
  simpa only [mul_one] using (grow_std (coarseK z.E)).mul (charge_rate (HParam.ns_dome z.E n).pan_swap).1
set_option synthInstance.maxSize 2048 in
lemma Floats.retack (h:Floats z s (tack F s q k x)) (r:Ready s) (n:NS q)
    (a:Rig F s k) (b:Rig F s l) (c:Breeze F s x) :
    Floats z s (tack F s q l x) := by
  let δ := (hsqrt (hsqrt packetLog))⁻¹
  let w:=hsqrt (hsqrt packetLog)
  have t:0<hsqrt packetLog:=zero_lt_one.trans_le log106.1
  have r₂:w^2=hsqrt packetLog:=(trop_hsqrt _).2.trans (max_eq_left t.le)
  have wp:0<w:=lt_of_le_of_ne (trop_hsqrt _).1 (fun e=>by rw [←e,zero_pow (by decide)] at r₂;exact t.ne r₂)
  have wl:Much 2 1 w:=by
    intro v
    apply (logQ_large 10000003).2.1
    have u:=(v.pow 2).pow 2
    rwa [r₂,(trop_hsqrt _).2,max_eq_left (logQ_large 10000003).1.le,one_pow,one_pow] at u
  have g:Much 2 δ 1:=by
    intro v
    change Grow 2 1 w⁻¹ at v
    exact wl (by simpa only [one_mul,inv_mul_cancel₀ wp.ne'] using v.mul (Grow.refl w))
  have d:Kindling δ:=by
    refine ⟨(inv_le_inv₀ (Q_pos _) wp).mpr ?_,g.grow⟩
    have l:=((K36.same packetLog).trans_much (logQ_large 10000003).2.2).abs_lt
    rw [abs_of_pos (logQ_large _).1,abs_of_pos (Q_pos _)] at l
    have v:=wl.abs_lt
    rw [abs_one,abs_of_pos wp] at v
    have o:=r₂
    have a:hsqrt packetLog^2=packetLog:=(trop_hsqrt _).2.trans (max_eq_left (logQ_large _).1.le)
    have a₁:w≤hsqrt packetLog:=by nlinarith only [o,v]
    have a₂:hsqrt packetLog≤packetLog:=by nlinarith only [a,a₁,v]
    exact a₁.trans (a₂.trans (l.le.trans (Q_strictMono.monotone (by decide:0≤1600))))
  have big:Much 2 1 (δ*hsqrt packetLog):=by
    change Much 2 1 (w⁻¹*hsqrt packetLog)
    rwa [←r₂,sq,←mul_assoc,inv_mul_cancel₀ wp.ne',one_mul]
  apply Floats.of_approx (tack_still F r n l x)
  intro e p m
  have f := h.move (neat_vertical r.good (Neat.cold ..)) ((b.sub a).cheap d big)
  refine ⟨F.torch.girder s δ (l-k) • tack F s q k x,f,?_⟩
  rw [Flag.nd₁_comm]
  have h:Much (2) (flaw z q * δ) (1) := by
    rw [mul_comm];exact g.mul_bounded (flaw_limited n)
  have b₀:=girder_cross n a b c d
  have t₀:Much 2 (z.main.G.res (flaw z q*δ)) 1:=
    ((Foam.Matches.of_res _ _ (B35.unif h.grow z.main.G)).iff_much
      (Foam.Matches.one _) (Foam.Matches.ofNat _ 2) (fun v=>v (Grow.refl _))).mpr h
  have t₁:=Much.add b₀ t₀
  exact (sub_le_iff_le_add.mp (le_max_left _ _)).trans ((le_abs_self _).trans
    ((show Much 2 _ e from fun r=>t₁ (m.trans r)).abs_lt.le.trans (abs_of_pos p).le))
set_option synthInstance.maxSize 2048 in
lemma floats_zero (r:Ready s) (n:NS q) (a:Rig F s k) :
    Floats z s (tack F s q k 0) := by
  apply Floats.retack _ r n (.zero F r.good) a (.zero F r.good)
  rw [tack_nil F r.good,puff_zero F r.good,one_smul]
  exact lamp_floats F r n
end Ink
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.RankCircuits.Torque.Spar.Range
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
open NSA.Pin21
namespace Ink
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 640000 in
lemma limited {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj} {S:NSA.Obj.{0}} [HIdx S] [Testable S] [Nonempty S]
    {b:Board S V} {X Y:V.Flag} {u v:S → V.Flag}
    (f:Ramp b X u) (g:Ramp b Y v)
    (h:∀ i, Grow (2) ((u i).nd (v i)) (1)) :
    Grow (2) (X.nd Y) (1) := by
  by_contra hu
  let P := HDist.unif S
  let F := fun i => (u i).unitPt.d (v i).unitPt ^2
  have aux (u v:S → V.unitView.Pt) (a:Legal u) (b:Legal v) :
      Legal (fun i => (u i).d (v i) ^2) :=
    legal_fun fun J _ i => (Scale.legal_pow 2).map
      (((Arena.Pt.legal_d.map (legal_auto V.unitView J)).app (a.map i)).app (b.map i))
  have l:Legal F := aux _ _ f.reg g.reg
  have a:rexpect P F ≤ X.nd Y ^2/2 := by
    rw [← rexpect_const P (X.nd Y ^2/2)]
    apply reval_mono _ l
    · exact legal_fun fun I _ _=>legal_auto _ I
    · intro i
      have m:Much 2 1 (X.nd Y):=hu
      have d:=(((h i).add (h i)).trans_much m).abs_lt
      change (u i).nd (v i)^2 ≤ _
      rw [←two_mul,abs_mul,abs_of_pos (by norm_num : (0:G.R)<2)] at d
      nlinarith only [sq_abs ((u i).nd (v i)),sq_abs (X.nd Y),sq_nonneg ((u i).nd (v i)),
        pow_le_pow_left₀ (mul_nonneg zero_le_two (abs_nonneg _)) d.le 2]
  have e:Much 2 (X.nd Y^2-rexpect P F) 1:=fun w=>f.parcel.d_sq g.parcel (Grow.weaken w)
  have d:1 < |X.nd Y|:=by simpa using (show Much 2 1 (X.nd Y) from hu).abs_lt
  apply hu
  refine Grow.trans (Grow.of_abs_le ?_) (e.grow.add e.grow)
  exact le_trans (by nlinarith only [a,d,sq_abs (X.nd Y)]) (le_abs_self _)
variable [PlaceAPI] {z:Archive}
  {s:Slot} {F:Cab z} {q:HParam} {k l:Steps z} {x y w:Paint z.Spect}
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 640000 in
lemma as_orbit (F:Cab z) (n:NS q) {u:(fixed Real)} (b:Grow (2) (u) (hsqrt s.a)) :
    ∃ p, NS p ∧ F.move s u q = F.orbit s p := by
  let p := q.shear (u / hsqrt s.a - q.θ)
  have t:p.θ = u / hsqrt s.a ∧ p.h = q.h ∧ p.v = q.v ∧ p.c = q.c := by
    unfold p
    generalize u / hsqrt s.a = y
    refine (Pin21.ask (ad (ad start q) y) _).use ?_
    rintro ⟨⟨_,q⟩,y⟩
    simp [Param.shear]
  have r:hsqrt s.a≠0:=by
    intro e
    have a:=(trop_hsqrt s.a).2
    rw [e,zero_pow (by decide),max_eq_left s.a_pos.le] at a
    exact s.a_pos.ne a
  refine ⟨p,HParam.ns_iff.mpr ?_,?_⟩
  · rw [t.1,t.2.1,t.2.2.1,t.2.2.2]
    obtain ⟨i,j,k,l⟩:=HParam.ns_iff.mp n
    exact ⟨i,j,by simpa only [div_eq_mul_inv,mul_inv_cancel₀ r] using b.mul (Grow.refl (hsqrt s.a)⁻¹),l⟩
  · rw [Cab.orbit,t.1,div_mul_cancel₀ _ r,Cab.move,Cab.move]
    unfold p; rw [Cab.lamp_shear]
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 640000 in
lemma scalar_bound (pas:F.PAS) (g:s.Good gS) (e:Much (2) (s.ell) (1))
    {q' : HParam} (n:NS q) (n' : NS q') {u v:(fixed Real)}
    (b:Grow (2) (u) (hsqrt s.a)) (c:Grow (2) (v) (hsqrt s.a)) :
    Grow (2) ((F.move s u q).nd (F.move s v q')) (1) := by
  obtain ⟨p,np,h⟩ := as_orbit F n b
  obtain ⟨p',np',h'⟩ := as_orbit F n' c
  rw [h,h']
  have a := pas.upper g e np np'
  have t:Grow (2) (HParam.ρ (std z.rankR) p p') (1) := by
    rw [HParam.ρ]
    have u:=HParam.dsq_bdd (grow_std z.rankR) np np'
    have v:=trop_hsqrt (HParam.dsq (std z.rankR) p p')
    have w:Grow 2 (max (HParam.dsq (std z.rankR) p p') 0) 1:=by
      rcases le_total 0 (HParam.dsq (std z.rankR) p p') with h|h
      · rwa [max_eq_left h]
      rw [max_eq_right h];exact Grow.zero _
    rw [←v.2] at w
    refine Grow.trans (Grow.of_abs_le ?_) (w.add (Grow.refl _))
    rw [abs_of_nonneg v.1]; exact le_trans (by nlinarith only [sq_nonneg (hsqrt (HParam.dsq (std z.rankR) p p')-1)]) (le_abs_self _)
  have m:=((Foam.Matches.of_res _ _ (B35.unif t z.main.G)).iff_grow (Foam.Matches.one _)
    (Foam.Matches.ofNat _ 2) (fun p=>p (Grow.refl _))).mpr t
  have d:=Much.grow a
  refine Grow.trans (Grow.of_abs_le ?_) (m.add d)
  rw [abs_of_nonneg (Flag.nd_nonneg ..)]
  exact (sub_le_iff_le_add'.mp (le_max_left _ _)).trans (le_abs_self _)
set_option synthInstance.maxSize 2048 in
lemma tack_bound (pas:F.PAS) (e:Much (2) (s.ell) (1))
    {q' : HParam} (n:NS q) (n' : NS q')
    (b:Breeze F s x) (c:Breeze F s y) (k) :
    Grow (2) ((tack F s q k x).nd (tack F s q' k y)) (1) := by
  rw [tack,tack,nd_act]
  have o := margin_orth F.air.home Classical.ofNonempty
  apply limited (puff_ramp b n o) (puff_ramp c n' o)
  intro i
  rw [b.free.margin_at,c.free.margin_at]
  exact scalar_bound pas b.good e n n' (b.small _) (c.small _)
end Ink
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.RankCircuits.Torque.Spar.Spool
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
open NSA.Pin21
namespace Ink
def pull (b:ℝ) (p:Nat.Primes) (x:ℝ) (k:ℤ) :=
  ⌊x*b⌋ + (k-⌊x*b⌋) % (p.val:ℤ)
set_option synthInstance.maxSize 2048 in
lemma pull_add (b:ℝ) (p:Nat.Primes) (x:ℝ) (k:ℤ) :
    pull b p x (k+p.val) = pull b p x k := by
  unfold pull; rw [add_sub_right_comm,Int.add_emod_right]
set_option synthInstance.maxSize 2048 in
lemma pull_bound (b:ℝ) (p:Nat.Primes) (x:ℝ) (k:ℤ) :
    (p.val:ℤ) ∣ pull b p x k - k ∧
    |(pull b p x k:ℝ) - x*b| ≤ p.val := by
  let j := ⌊x*b⌋
  refine ⟨⟨-((k-j)/p.val),?_⟩,?_⟩
  · unfold pull
    linear_combination Int.emod_add_mul_ediv (k-j) p.val
  have g:0 < (p.val:ℤ) := by exact_mod_cast p.property.pos
  have n := Int.emod_nonneg (k-j) g.ne'
  have m := Int.emod_lt_of_pos (k-j) g
  have a:(0:ℝ)≤((k-j) % p.val:ℤ):=by exact_mod_cast n
  have u:(((k-j) % p.val:ℤ):ℝ)<p.val:=by exact_mod_cast m
  have r:(1:ℝ)≤p.val:=by exact_mod_cast p.property.pos
  unfold pull
  rw [Int.cast_add,abs_le]
  constructor <;> linarith only [a,u,r,Int.floor_le (x*b),Int.lt_floor_add_one (x*b)]
def spool {S:NSA.Obj.{0}} (k:Shift S) (w:Paint S) (p:HPrime):Shift S :=
  by
    refine (im (ad (ad (ad (ad (ad start S) k) w) shearBase) p) _).pick ?_
    rintro ⟨⟨⟨⟨⟨_,S⟩,k⟩,w⟩,b⟩,p⟩ i
    exact pull b p (w i) (k i)
variable [PlaceAPI] {z:Archive}
  {s:Slot} {F:Cab z} {q:HParam} {k l:Steps z} {x y w:Paint z.Spect}
variable {p:HPrime}
section
omit [PlaceAPI]
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 640000 in
lemma spool_per {S:NSA.Obj.{0}} {m} {D:Rotor S m} {w:Paint S}
    (f:hpFree D.strip w) (p):D.Periodic p (spool D.k w p) := by
  revert f
  refine (Pin21.ask (ad (ad (ad (ad (ad (ad start S) m) D) w) p) shearBase) _).use ?_
  rintro ⟨⟨⟨⟨⟨⟨_,S⟩,m⟩,D⟩,w⟩,p⟩,b⟩ f i
  exact ⟨_, pull_add _ _ (w i), fun j => congrArg (pull _ p · _) (f i j)⟩
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 640000 in
private lemma pull106 {S:Obj} (k:Shift S) (w:Paint S) (p:HPrime) (i:S) :
    (p.nat:(fixed Int)) ∣ spool k w p i - k i ∧
    |(spool k w p i:(fixed Real)) - w i*shearBase| ≤ p.num := by
  refine (Pin21.ask (ad (ad (ad (ad (ad (ad start S) k) w) p) i) shearBase) _).use ?_
  rintro ⟨⟨⟨⟨⟨⟨_,S⟩,k⟩,w⟩,p⟩,i⟩,b⟩
  exact pull_bound b p (w i) (k i)
lemma spool_bound (k:Steps z) (w) (p:HPrime) (i:z.Spect) :
    (p.nat:(fixed Int)) ∣ spool k w p i - k i ∧
    |(spool k w p i:(fixed Real)) - w i*shearBase| ≤ p.num :=
  pull106 k w p i
def Agree (s:Slot) (k:Steps z) (x w:Paint z.Spect) :=
  ∀ i, Much (2) ((k i:(fixed Real))/shearBase + x i - w i) (hsqrt s.a)
set_option synthInstance.maxSize 2048 in
lemma Agree.turn (h:Agree s k x w) (j:Shot z s p) (i:z.Spect) :
    Much (2) (((spool k w p i:(fixed Real)) - k i)/shearBase - x i) (hsqrt s.a) := by
  have o:Much (2) (((spool k w p i:(fixed Real)) - w i*shearBase)/shearBase) (hsqrt s.a) := by
    intro v
    have e:=v.mul (Grow.refl shearBase)
    rw [div_mul_cancel₀ _ (expU_large 5119).1.ne'] at e
    have g:=j.ready.good.1
    have b:=Grow.change (g.1.root24.mul g.2.1) (QS_cmp 1000000).1
    have l:=Grow.change b (Grow.base_of_le
      ((abs_of_pos (Q_pos _)).le.trans ((Q_strictMono.monotone (by decide:1000000≤10000003)).trans (le_abs_self _))))
    have r:=Grow.mul (Grow.weaken e) l
    rw [mul_one,mul_comm (hsqrt s.a) shearBase, mul_assoc,←mul_assoc (hsqrt s.a),←sq,
      (trop_hsqrt s.a).2,max_eq_left s.a_pos.le,mul_inv_cancel₀ s.a_pos.ne',mul_one] at r
    apply (Q_expU_gap 10000003 5119).2
    exact r.trans (Grow.trans (Grow.of_abs_le ((spool_bound k w p i).2.trans
      (j.large.1.2.trans (le_abs_self _)))) (Grow.base_of_le le_rfl))
  rw [show ((spool k w p i:(fixed Real)) - k i)/shearBase - x i =
    ((spool k w p i:(fixed Real)) - w i*shearBase)/shearBase -
    ((k i:(fixed Real))/shearBase + x i - w i) from by
      rw [sub_div,sub_div,mul_div_cancel_right₀ _ (expU_large 5119).1.ne'];ring]
  rw [sub_eq_add_neg]
  exact Much.add o ((Grow.of_abs_le (abs_neg _).le).trans_much (h i))
end
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 640000 in
private lemma spool_free106 {S A:Obj} {x:HP S A} {k:Shift S} {w:Paint S}
    (f:hpFree x w) (g:hpFree x k) (p:HPrime):hpFree x (spool k w p):=by
  revert f g
  refine (Pin21.ask (ad (ad (ad (ad (ad (ad (ad start S) A) x) k) w) p) shearBase) _).use ?_
  rintro ⟨⟨⟨⟨⟨⟨⟨_,S⟩,A⟩,x⟩,k⟩,w⟩,p⟩,b⟩ f g i t
  exact congrArg₂ (pull b p) (f i t) (g i t)
lemma Agree.rig (h:Agree s k x w) (j:Shot z s p)
    (a:Rig F s k) (b:Breeze F s x) (f:hpFree F.air.home w) :
    Rig F s (spool k w p-k) := by
  refine ⟨a.good,fun i => ?_,?_⟩
  · rw [Arr.sub_apply,phase,hintCast_sub,div_eq_mul_inv _ (hsqrt s.a)]
    have r:=((h.turn j i).grow.add (b.small i)).mul (Grow.refl (hsqrt s.a)⁻¹)
    rw [sub_add_cancel,mul_inv_cancel₀ (show hsqrt s.a ≠ 0 by
      intro e;have u:=(trop_hsqrt s.a).2;rw [e,zero_pow (by decide),max_eq_left s.a_pos.le] at u
      exact s.a_pos.ne u)] at r
    exact r
  · rw [sub_eq_add_neg];exact (spool_free106 f a.free p).add a.free.neg
end Ink
end OAI.NumberTheory.RankCircuits
end
end
end
