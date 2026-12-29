import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.B014Ramp
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
open OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
-- OAI.NumberTheory.RankCircuits.Backpost.Track
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Arena
open NSA Dynamo
variable {g: Scale} {A B: Arena g} {V: A.Obj} {W: B.Obj}
set_option synthInstance.maxSize 2048 in
structure Track (V: A.Obj) (W: B.Obj) where
  Ticket: V.Pt → W.Pt → g.R → Prop
  nonneg {x y c} : Ticket x y c → 0 ≤ c
  zero: Ticket 0 0 0
  shift {x y c} : Ticket x y c → ∀ a,Ticket (x.shift a) (y.shift a) c
  add {x y c x' y' d} : Ticket x y c → Ticket x' y' d →
    ∃ b,Ticket (x + x') (y + y') b ∧ b ≤ c+d
  scale {x y c} : Ticket x y c → ∀ {a: g.R},0 < a → Ticket (a • x) (a • y) (a*c)
  sort {x y c x' y' d} : Ticket x y c → Ticket x' y' d →
    ∃ b e,Ticket (x ⊓ x') (y ⊓ y') b ∧ Ticket (x ⊔ x') (y ⊔ y') e ∧ b+e ≤ c+d
  owe_zero {x y c x' y' d} : Ticket x y c → Ticket x' y' d →
    x.owe x' 0 = y.owe y' 0
namespace Track
variable (t: Track V W)
set_option synthInstance.maxSize 2048 in
abbrev Link (x y) := t.Ticket x y 0
set_option synthInstance.maxSize 2048 in
theorem const (a) : t.Link (V.const a) (W.const a) := by
  simpa using t.shift t.zero a
set_option synthInstance.maxSize 2048 in
def symm: Track W V where
  Ticket y x:= t.Ticket x y
  nonneg:= t.nonneg
  zero:= t.zero
  shift:= t.shift
  add:= t.add
  scale:= t.scale
  sort:= t.sort
  owe_zero h k:= (t.owe_zero h k).symm
set_option synthInstance.maxSize 2048 in
@[simp] theorem symm_symm: t.symm.symm = t:= rfl
set_option synthInstance.maxSize 2048 in
theorem ticket_symm {x y c} : t.symm.Ticket y x c ↔ t.Ticket x y c:= Iff.rfl
variable {t} {x x' : V.Pt} {y y' : W.Pt} {c c' : g.R}
namespace Ticket
variable (h: t.Ticket x y c) (k: t.Ticket x' y' c')
include h
set_option synthInstance.maxSize 2048 in
theorem flip: t.symm.Ticket y x c:= h
set_option synthInstance.maxSize 2048 in
theorem nonneg: 0 ≤ c:= t.nonneg h
set_option synthInstance.maxSize 2048 in
theorem shift (a) : t.Ticket (x.shift a) (y.shift a) c:= t.shift h a
set_option synthInstance.maxSize 2048 in
theorem scale {a: g.R} (p: 0 ≤ a) : t.Ticket (a • x) (a • y) (a*c) := by
  rcases p.eq_or_lt with rfl|p
  · simpa using t.zero
  · exact t.scale h p
include k
set_option synthInstance.maxSize 2048 in
theorem seg {a: g.R} (p: 0 ≤ a) (q: a ≤ 1) :
    ∃ b,t.Ticket (x.seg x' a) (y.seg y' a) b ∧ b ≤ (1-a)*c+a*c' := by
  rw [x.seg_eq x' p q,y.seg_eq y' p q]
  exact t.add (h.scale (sub_nonneg.mpr q)) (k.scale p)
set_option synthInstance.maxSize 2048 in
theorem owe (a) : x.owe x' a = y.owe y' a:= by
  simpa [Pt.owe_shift] using t.owe_zero (h.shift a) k
set_option synthInstance.maxSize 2048 in
theorem tail (a) : x.tail x' a = y.tail y' a:= by
  apply le_antisymm <;> apply Pt.tail_le_of_owe_le <;> intro a _ <;> rw [h.owe k]
set_option synthInstance.maxSize 2048 in
theorem d: x.d x' = y.d y' := by
  apply le_antisymm <;> apply Pt.d_le_of_owe_le <;> intro a _
  all_goals simp only [h.owe k,k.owe h,le_rfl]
set_option synthInstance.maxSize 2048 in
theorem d₁: x.d₁ x' = y.d₁ y' := by
  unfold Pt.d₁; rw [h.owe k,k.owe h]
set_option synthInstance.maxSize 2048 in
theorem le_iff: x ≤ x' ↔ y ≤ y' := by
  simpa using (show x.owe x' 0 = 0 ↔ y.owe y' 0 = 0 by rw [h.owe k])
set_option synthInstance.maxSize 2048 in
theorem eq_iff: x = x' ↔ y = y' := by rw [← Pt.d_eq_zero,h.d k,Pt.d_eq_zero]
omit k
set_option synthInstance.maxSize 2048 in
theorem unique (k: t.Ticket x y' c') : y = y' := (h.eq_iff k).mp rfl
set_option synthInstance.maxSize 2048 in
theorem box_iff (a) : x.box a ↔ y.box a :=
  and_congr ((t.const _).le_iff h) (h.le_iff (t.const _))
set_option synthInstance.maxSize 2048 in
theorem norm: x.norm = y.norm:= h.d t.zero
set_option synthInstance.maxSize 2048 in
include k in
theorem pair: x.pair x' = y.pair y' := by
  have e:=x.d_sq x'
  rw [h.d k,h.norm,k.norm,y.d_sq y'] at e
  linarith only [e]
set_option synthInstance.maxSize 2048 in
theorem tr: x.tr = y.tr:= by simpa using h.pair (t.const 1)
end Ticket
set_option synthInstance.maxSize 2048 in
theorem mass (t: Track V W) : V.mass = W.mass:= by simpa using (t.const 1).tr
namespace Link
variable (h: t.Link x y) (k: t.Link x' y')
include h
set_option synthInstance.maxSize 2048 in
theorem symm: t.symm.Link y x:= h
set_option synthInstance.maxSize 2048 in
theorem shift (a) : t.Link (x.shift a) (y.shift a) := t.shift h a
set_option synthInstance.maxSize 2048 in
theorem smul (a: g.R) : t.Link (a • x) (a • y) := by
  rcases lt_or_ge 0 a with p|p
  · simpa using t.scale h p
  · have v {A:Arena g} {V:A.Obj} (z:V.Pt):a • z=0:=by
      let j:=z.joint z
      apply (j.rep_eq (j.rep_smul a j.rep_X) j.rep_zero).mpr
      exact j.of_all fun _ _=>by simp [max_eq_right p]
    rw [v x,v y]
    exact t.zero
include k
set_option synthInstance.maxSize 2048 in
theorem add: t.Link (x + x') (y + y') := by
  obtain ⟨b,l,m⟩ := t.add h k
  rwa [show b = 0 by linarith [l.nonneg]] at l
set_option synthInstance.maxSize 2048 in
theorem seg (a: g.R) : t.Link (x.seg x' a) (y.seg y' a) := by
  unfold Pt.seg; exact (h.smul _).add (k.smul _)
set_option synthInstance.maxSize 2048 in
private theorem lattice :
    t.Link (x ⊓ x') (y ⊓ y') ∧ t.Link (x ⊔ x') (y ⊔ y') := by
  obtain ⟨b,e,l,r,m⟩ := t.sort h k
  have: b = 0 ∧ e = 0:= by constructor <;> linarith [l.nonneg,r.nonneg]
  rcases this with ⟨rfl,rfl⟩
  exact ⟨l,r⟩
set_option synthInstance.maxSize 2048 in
theorem inf: t.Link (x ⊓ x') (y ⊓ y') := (lattice h k).1
set_option synthInstance.maxSize 2048 in
theorem sup: t.Link (x ⊔ x') (y ⊔ y') := (lattice h k).2
set_option synthInstance.maxSize 2048 in
omit k in
theorem clip (a) : t.Link (x.clip a) (y.clip a) :=
  (h.sup (t.const _)).inf (t.const _)
end Link
end Track
end OAI.NumberTheory.RankCircuits.Arena
end
end
-- OAI.NumberTheory.RankCircuits.Tunnel.Bar
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Tunnel
open NSA Growth HX HX.Obj
variable {G g: Scale} {κC: HX.Sig G} {C: HX G κC} {κD: HX.Sig G} {D: HX G κD} {V: C.View g} {W: D.View g}
set_option synthInstance.maxSize 2048 in
structure Bar (V: C.View g) (W: D.View g) where
  send: CutMap V.carrier W.carrier
  fee: V.carrier.Sub → G.R
  legal: Legal fee
namespace Bar
set_option synthInstance.maxSize 2048 in
instance: Law (Bar V W)
    ((C.zoneSpace.hom D.zoneSpace).prod
     (C.zoneSpace.hom (Space.witness (internalSpace Dyn.{0})))) :=
  Law.pull fun b => (b.send,b.fee)
set_option synthInstance.maxSize 2048 in
instance: AllLegal (Bar V W) := ⟨fun b I =>
  ⟨(show Legal b.send by solve_by_elim [legal_all,Legal.app]) I,b.legal I⟩⟩
set_option synthInstance.maxSize 2048 in
theorem legal_mk: Legal (@mk G g _ C _ D) := by
  refine legal_fun fun _ _ _=>plot_fun fun _ _ _ _=>plot_fun fun _ _ _ x=>plot_fun fun _ r _ y=>plot_fun fun _ s _ _=>?_
  exact ⟨(x.reindex r).reindex s,y.reindex s⟩
set_option synthInstance.maxSize 2048 in
theorem legal_send: Legal (@send G g _ C _ D) := by
  exact legal_fun fun _ _ _=>plot_fun fun _ _ _ _=>plot_fun fun _ _ _ h=>h.1
set_option synthInstance.maxSize 2048 in
theorem legal_fee: Legal (@fee G g _ C _ D) := by
  exact legal_fun fun _ _ _=>plot_fun fun _ _ _ _=>plot_fun fun _ _ _ h=>h.2
variable (b: Bar V W)
set_option synthInstance.maxSize 2048 in
def charge (X: V.carrier.Flag) := X.lift b.fee
set_option synthInstance.maxSize 2048 in
theorem legal_charge: Legal (@charge G g _ C _ D) := by
  refine legal_fun fun _ _ v=>plot_fun fun _ r _ w=>plot_fun fun _ s _ f=>plot_fun fun _ t _ x=>?_
  have y:=((legal_fee.map ((v.reindex r).reindex s)).app (w.reindex s)).app f
  exact ((Flag.legal_lift.map (Chart.legal_carrier.map (((v.reindex r).reindex s).reindex t))).app x).app (y.reindex t)
set_option synthInstance.maxSize 2048 in
structure Good: Prop where
  gap: g < G
  top: AlmostEq (G.res g.v) (b.fee ⊤) (0)
  bot: AlmostEq (G.res g.v) (b.fee ⊥) (0)
  lower u: AlmostLE (G.res g.v) (0) (b.fee u)
  sort {X Y: V.carrier.Flag} : X.Fits g → Y.Fits g →
    AlmostLE (G.res g.v) (b.charge (X ⊓ Y) + b.charge (X ⊔ Y)) (b.charge X + b.charge Y)
  add {X Y: V.carrier.Flag} : X.Fits g → Y.Fits g →
    AlmostLE (G.res g.v) (b.charge (X+Y)) (b.charge X + b.charge Y)
  leak: ∃ m: Scale,g < m ∧ m ≤ G ∧
    ∀ (u v: V.carrier.Sub),m.Mod (b.fee u) → m.Mod (b.fee v) →
      AlmostEq (G.res g.v) (W.rel ((b.send u).leak (b.send v))) (V.rel (u.leak v))
set_option synthInstance.maxSize 2048 in
def Ticket (x: V.Pt) (y: W.Pt) (c: g.R) : Prop :=
  ∃ X,V.Projects X x ∧ W.Projects (b.send.map X) y ∧
       AlmostLE g.v ((b.charge X).val) (c.val)
set_option synthInstance.maxSize 2048 in
theorem zero: b.Ticket 0 0 0 :=
  ⟨0,.zero V,by rw [CutMap.map_zero]; exact .zero W,by rw [charge,Flag.lift_zero]; simp only [Scale.R.val_zero];exact AlmostLE.refl _⟩
variable {b} {X: V.carrier.Flag} {x: V.Pt} {y: W.Pt} {c d: g.R}
set_option synthInstance.maxSize 2048 in
theorem raise (e: b.Ticket x y c) (le: c ≤ d) : b.Ticket x y d:= by
  obtain ⟨X,p,q,t⟩ := e; exact ⟨X,p,q,t.trans (Scale.R.le_iff.mp le)⟩
set_option synthInstance.maxSize 2048 in
theorem distant (h: X.Fits g) {t} (l: ¬g.Mod t) :
    X.cut t = (0: V.carrier.Flag).cut t:= by
  exact h.far l
private lemma bm14 {t:Hy ℝ} (u:g≤G) (m:g.Mod t):Grow (G.res g.v).val t 1:=by
  have h:AlmostEq (G.res g.v).val g.v (G.res g.v).val:=
    fun q=>Scale.res_approx (Scale.le_def.mp u) (q.change (G.res g.v).mod)
  exact Grow.change m (AlmostEq.bounded h (Grow.base_of_le le_rfl))
private lemma bd14 {s t:G.R} (u:g≤G) (h:AlmostLE (G.res g.v) s t):AlmostLE g.v s.val t.val:=by
  intro e
  apply h
  apply (RTrop.grow _ 1 (max (s-t) 0)).mpr
  rw [Scale.R.val_one,Scale.R.val_max,Scale.R.val_sub,Scale.R.val_zero]
  exact Grow.change e (bm14 u (B35.selfMod g))
namespace Good
variable (k: b.Good)
include k
set_option synthInstance.maxSize 2048 in
theorem floor (h: X.Fits g) : AlmostLE (G.res g.v) (0) (b.charge X) := by
  unfold charge
  rw [Flag.lift_layer X _ b.legal]
  refine Piece.Layer.right (R:=OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (G.res g.v)) ?_
  intro t
  dsimp only [Piece.Layer.Rule.Goal]
  rw [Piece.zero_val,Flag.density_val]
  by_cases m: g.Mod t
  · right;refine ⟨?_,bm14 k.gap.le m⟩
    rw [Flag.cut_zero];split
    · exact almost_shift k.top.le (k.lower (X.cut t)) (by ring)
    · exact almost_shift k.bot.le (k.lower (X.cut t)) (by ring)
  · left;rw [h.far m,sub_self]
set_option synthInstance.maxSize 2048 in
theorem nonneg (e: b.Ticket x y c) : 0 ≤ c :=
  by
    obtain ⟨X,p,_,t⟩:=e
    have w:=bd14 k.gap.le (k.floor p.fits)
    rw [Scale.R.val_zero] at w
    rw [Scale.R.le_iff,Scale.R.val_zero]
    exact AlmostLE.trans w t
set_option synthInstance.maxSize 2048 in
theorem shift (e: b.Ticket x y c) (a) : b.Ticket (x.shift a) (y.shift a) c:= by
  obtain ⟨X,p,q,t⟩ := e
  refine ⟨_,p.shift (by rw [sub_self];exact g.tiny_zero) (V.up_val a),by rw [CutMap.map_shift]; exact q.shift (by rw [sub_self];exact g.tiny_zero) _,?_⟩
  unfold charge at *
  rw [X.lift_shift _ _ _ b.legal]
  have r:=((k.top.sub k.bot).mul_left (D37.grow k.gap.le (B35.resMod k.gap.le a.mod)))
  have e:AlmostLE (G.res g.v) (X.lift b.fee+G.res a.val*(b.fee ⊤-b.fee ⊥)) (X.lift b.fee):=by
    simpa using (AlmostLE.refl (g:=G.res g.v) (X.lift b.fee)).add r.le
  exact (bd14 k.gap.le e).trans t
set_option synthInstance.maxSize 2048 in
theorem scale (e: b.Ticket x y c) {a} (n: 0 ≤ a) :
    b.Ticket (a • x) (a • y) (a*c) := by
  obtain ⟨X,p,q,t⟩ := e
  refine ⟨_,p.scale (by rw [sub_self];exact g.tiny_zero) (V.up_val a),by rw [CutMap.map_scale]; exact q.scale (by rw [sub_self];exact g.tiny_zero) _,?_⟩
  have w:= k.floor p.fits
  unfold charge at *
  rw [X.lift_scale _ _ _ b.legal]
  let u:= max (G.res a.val) 0
  let v:= X.lift b.fee
  change AlmostLE g.v ((u*v).val) (_)
  have A:g.res u.val=a ∧ g.Mod u.val:=by
    have h:=B35.resMod k.gap.le a.mod
    unfold u
    rw [Scale.R.val_max,Scale.R.val_zero,Scale.res_max h g.mod_zero,Scale.res_zero,
      Scale.res_eq (AlmostEq.symm (Scale.Tiny.mono (Scale.res_approx (V.up_val a)) k.gap.le) : AlmostEq g.v _ a.val),max_eq_left n]
    exact ⟨rfl,h.max g.mod_zero⟩
  have B:g.res v.val≤c ∧ g.Mod v.val:=by
    have l:=bd14 k.gap.le w
    rw [Scale.R.val_zero] at l
    have r:=B35.bounded g.mod_zero c.mod l t
    exact ⟨Scale.R.le_iff.mpr ((Scale.res_approx r).symm.le.trans t),r⟩
  have C: g.res (u*v).val ≤ a*c:= by
    rw [Scale.R.val_mul,Scale.res_mul A.2 B.2,A.1]
    exact mul_le_mul_of_nonneg_left B.1 n
  have r:g.Mod (u*v).val:=by rw [Scale.R.val_mul];exact A.2.mul B.2
  exact (Scale.res_approx r).le.trans (Scale.R.le_iff.mp C)
set_option synthInstance.maxSize 2048 in
theorem clip_le (h: X.Fits g) {a} (m: g.Mod a) (ma: G.Mod a:= by solve_by_elim [Scale.mod_one,Scale.mod_zero,Scale.Mod.mul,Scale.Mod.add,Scale.Mod.sub,Scale.Mod.pow,Scale.Mod.abs,Scale.Tiny.mod]) :
    AlmostLE (G.res g.v) (b.charge (X.clip a ma)) (b.charge X) := by
  unfold charge
  rw [Flag.lift_layer _ _ b.legal,Flag.lift_layer _ _ b.legal]
  refine Piece.Layer.both (R:=OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (G.res g.v)) ?_
  intro t
  dsimp only [Piece.Layer.Rule.Goal]
  rw [Flag.density_val,Flag.density_val]
  rw [Flag.cut_clip]
  split
  · by_cases u: g.Mod t
    · right;exact ⟨almost_shift k.bot.le (k.lower (X.cut t)) (by ring),bm14 k.gap.le u⟩
    · left
      rename_i v
      have e:¬t≤0:=by
        intro w
        exact u (by simpa using (m.neg.of_between (neg_nonneg.mpr w) (neg_le_neg v.le)).neg)
      rw [distant h u,Flag.cut_zero,ite_eq_right e]
  split
  · by_cases u: g.Mod t
    · right;exact ⟨almost_shift k.top.le (k.lower (X.cut t)) (by ring),bm14 k.gap.le u⟩
    · left; rw [distant h u,Flag.cut_zero,ite_eq_left (by grind)]
  · left; exact le_rfl
set_option synthInstance.maxSize 2048 in
theorem clipped (e: b.Ticket x y c) {a} (m: g.Mod a) (n: 0 ≤ a) :
    ∃ X,V.Projects X (x.clip (g.res a)) ∧
      W.Projects (b.send.map X) (y.clip (g.res a)) ∧ X.box a ∧
      AlmostLE g.v ((b.charge X).val) (c.val) := by
  obtain ⟨X,p,q,t⟩ := e
  refine ⟨_,p.clip (Scale.res_approx m) (V.up m),by rw [CutMap.map_clip]; exact q.clip (Scale.res_approx m) _,
    X.clip_box n,?_⟩
  exact (bd14 k.gap.le (k.clip_le p.fits m (V.up m))).trans t
end Good
end Bar
end OAI.NumberTheory.RankCircuits.Tunnel
end
end
-- OAI.NumberTheory.RankCircuits.Backpost.Tube
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Arena
open NSA Dynamo
variable {g: Scale} {A B: Arena g} {V: A.Obj} {W: B.Obj}
namespace Track
variable (t: Track V W)
set_option synthInstance.maxSize 2048 in
def tariff: Tariff V where
  rate x c:= ∃ y,t.Ticket x y c
  nonneg h:= h.choose_spec.nonneg
  zero:= ⟨_,t.zero⟩
  shift h a:= ⟨_,t.shift h.choose_spec a⟩
  seg h k _ p q:= by
    obtain ⟨b,l,m⟩ := h.choose_spec.seg k.choose_spec p q
    exact ⟨b,⟨_,l⟩,m⟩
  sort h k:= by
    obtain ⟨b,e,l,r,m⟩ := t.sort h.choose_spec k.choose_spec
    exact ⟨b,e,⟨_,l⟩,⟨_,r⟩,m⟩
set_option synthInstance.maxSize 2048 in
structure Best (x u: V.Pt) (y: W.Pt) (c: g.R) : Prop where
  ticket: t.Ticket u y c
  le {v z a} : t.Ticket v z a → c + u.d x ^ 2/2 ≤ a + v.d x ^ 2/2
namespace Best
variable {t} {x u: V.Pt} {y: W.Pt} {c: g.R} (h: t.Best x u y c)
include h
set_option synthInstance.maxSize 2048 in
theorem best: t.tariff.Best .unary (fun _ => x) u c :=
  ⟨⟨_,h.ticket⟩,fun k => by simpa using h.le k.choose_spec⟩
set_option synthInstance.maxSize 2048 in
theorem unique {u' y' c'} (k: t.Best x u' y' c') : u = u' ∧ y = y' ∧ c = c' :=
  let ⟨a,b⟩ := h.best.unique k.best
  ⟨a,(h.ticket.eq_iff k.ticket).mp a,b⟩
end Best
set_option synthInstance.maxSize 2048 in
def Runs {I: NSA.Obj} {v: I → A.Obj} {w: I → B.Obj}
    (f: ∀ i,Track (v i) (w i)) (x: ∀ i,(v i).Pt) :=
  ∃ (u: ∀ i,(v i).Pt) (y: ∀ i,(w i).Pt) (c: I → g.R),
    Legal u ∧ Legal y ∧ Legal c ∧ ∀ i,(f i).Best (x i) (u i) (y i) (c i)
set_option synthInstance.maxSize 2048 in
def Open:= ∀ (I: Probe) (x: I → V.Pt),Legal x → Runs (fun _ => t) x
set_option synthInstance.maxSize 2048 in
theorem Open.exists_best {t: Track V W} (h: t.Open) (x: V.Pt) : ∃ u y c,t.Best x u y c:= by
  let I: Probe:= .solo
  obtain ⟨_,_,_,_,_,_,k⟩ := h I (fun _: I => x) (legal_fun fun _ _ _=>legal_auto x _)
  exact ⟨_,_,_,k (std .unit)⟩
set_option synthInstance.maxSize 2048 in
def Pays {I: NSA.Obj.{3}} {v: I → A.Obj} {w: I → B.Obj}
    (f: ∀ i,Track (v i) (w i)) (x: ∀ i,(v i).Pt) :=
  ∀ (u: ∀ i,(v i).Pt) (y: ∀ i,(w i).Pt) (c: I → g.R),
    (∀ i,(f i).Best (x i) (u i) (y i) (c i)) →
    Penalty (fun i => c i + (u i).d (x i)^2/2)
set_option synthInstance.maxSize 2048 in
def Ready:= ∀ (I: NSA.Obj.{3}) (x: I → V.Pt),Richly x → Pays (fun _ => t) x
end Track
set_option synthInstance.maxSize 2048 in
structure Tube (V: A.Obj) (W: B.Obj) extends Track V W where
  forward: toTrack.Open
  backward: toTrack.symm.Open
  pays: toTrack.Ready
  pays' : toTrack.symm.Ready
namespace Tube
variable (t: Tube V W)
set_option synthInstance.maxSize 2048 in
def symm: Tube W V:= ⟨t.toTrack.symm,t.backward,t.forward,t.pays',t.pays⟩
set_option synthInstance.maxSize 2048 in
@[simp] theorem symm_symm: t.symm.symm = t:= rfl
set_option synthInstance.maxSize 2048 in
theorem exists_issue (x: V.Pt) :
    ∃ r: V.Pt × W.Pt × g.R,t.Best x r.1 r.2.1 r.2.2 :=
  let ⟨_,_,_,h⟩ := t.forward.exists_best x; ⟨(_,_,_),h⟩
set_option synthInstance.maxSize 2048 in
def issue (x: V.Pt) := (t.exists_issue x).choose
set_option synthInstance.maxSize 2048 in
theorem issue_best (x: V.Pt) : t.Best x (t.issue x).1 (t.issue x).2.1 (t.issue x).2.2 :=
  (t.exists_issue x).choose_spec
set_option synthInstance.maxSize 2048 in
def logSpace (A B: Arena g) :=
  (A.ptSpace.hom (A.ptSpace.prod (B.ptSpace.prod (Space.witness (internalSpace Dyn.{0}))))).prod
  (gates (fun p: Σ V: A.Obj,Σ W: B.Obj,Tube V W => p.1) (penaltyClub g) (fun p x =>
    (p.2.2.issue x).2.2 + (p.2.2.issue x).1.d x ^ 2/2))
set_option synthInstance.maxSize 2048 in
def space (A B: Arena g) := (logSpace A B).prod (logSpace B A)
set_option synthInstance.maxSize 2048 in
instance: Law (Tube V W) (space A B) where
  code t:= ((Law.code t.issue,⟨_,_,t⟩),(Law.code t.symm.issue,⟨_,_,t.symm⟩))
set_option synthInstance.maxSize 2048 in
theorem legal_issue: Legal (@issue _ A B) := by
  (apply legal_fun; intro I v _lv; apply plot_fun; intro wdI2 wdR2 w _lw; have _lv:= _lv.reindex wdR2; let v:= fun i => v (wdR2 i); apply plot_fun; intro wdI4 wdR4 t ht; have _lv:= _lv.reindex wdR4; let v:= fun i => v (wdR4 i); have _lw:= _lw.reindex wdR4; let w:= fun i => w (wdR4 i))
  exact ht.1.1
set_option synthInstance.maxSize 2048 in
theorem legal_symm: Legal (@symm _ A B) := by
  (apply legal_fun; intro I v _lv; apply plot_fun; intro wdI2 wdR2 w _lw; have _lv:= _lv.reindex wdR2; let v:= fun i => v (wdR2 i); apply plot_fun; intro wdI4 wdR4 t ht; have _lv:= _lv.reindex wdR4; let v:= fun i => v (wdR4 i); have _lw:= _lw.reindex wdR4; let w:= fun i => w (wdR4 i))
  exact ⟨ht.2,ht.1⟩
set_option synthInstance.maxSize 2048 in
theorem plot {I: Probe} {v: I → A.Obj} {w: I → B.Obj}
    (f: ∀ i,Tube (v i) (w i))
    (go: ∀ (J: Probe) (r: Arr J I) (x: ∀ j,(v (r j)).Pt),Legal x →
      Track.Runs (fun j => (f (r j)).toTrack) x)
    (back: ∀ (J: Probe) (r: Arr J I) (y: ∀ j,(w (r j)).Pt),Legal y →
      Track.Runs (fun j => (f (r j)).symm.toTrack) y)
    (gp: ∀ (J: NSA.Obj.{3}) (r: Arr J I) (x: ∀ j,(v (r j)).Pt),Richly x →
      Track.Pays (fun j => (f (r j)).toTrack) x)
    (bp: ∀ (J: NSA.Obj.{3}) (r: Arr J I) (y: ∀ j,(w (r j)).Pt),Richly y →
      Track.Pays (fun j => (f (r j)).symm.toTrack) y) : Plot f:= by
  have p {A B: Arena g} {v: I → A.Obj} {w: I → B.Obj} (f: ∀ i,Tube (v i) (w i))
      (go: ∀ (J: Probe) (r: Arr J I) (x: ∀ j,(v (r j)).Pt),Legal x →
        Track.Runs (fun j => (f (r j)).toTrack) x) : Plot (fun i => (f i).issue) := by
    refine plot_fun fun J r x hx => ?_
    obtain ⟨u,y,c,lu,ly,lc,k⟩ := go J r x hx.asLegal
    rw [show (fun j => (f (r j)).issue (x j)) = (fun j => (u j,y j,c j)) from funext fun j =>
      let e:= ((f (r j)).issue_best _).unique (k j); Prod.ext e.1 (Prod.ext e.2.1 e.2.2)]
    exact ⟨lu.map (plot_id J),ly.map (plot_id J),lc.map (plot_id J)⟩
  refine ⟨⟨p f go,?_⟩,⟨p (fun i => (f i).symm) back,?_⟩⟩
  · rintro J _ ⟨r,rfl⟩ x hx
    exact gp J r x hx _ _ _ (fun j => (f (r j)).issue_best _)
  · rintro J _ ⟨r,rfl⟩ x hx
    exact bp J r x hx _ _ _ (fun j => (f (r j)).symm.issue_best _)
set_option synthInstance.maxSize 2048 in
instance: AllLegal (Tube V W) :=
  ⟨fun t _ => plot (fun _ => t) (fun J _ => t.forward J) (fun J _ => t.backward J)
    (fun J _ => t.pays J) (fun J _ => t.pays' J)⟩
private lemma lissue14 (t:Tube V W):Legal t.issue:=
  ((legal_issue.app (legal_all V)).app (legal_all W)).app (legal_all t)
set_option synthInstance.maxSize 2048 in
def envelope: Envelope V where
  P x:= (t.issue x).1
  rent x:= (t.issue x).2.2
  lp:= legal_fun fun _ _ x=>plot_fst ((lissue14 t).map x)
  lr:= legal_fun fun _ _ x=>plot_snd (plot_snd ((lissue14 t).map x))
  penalty J x hx:= t.pays J x hx _ _ _ (fun _ => t.issue_best _)
  rep:= ⟨t.tariff,fun x => (t.issue_best x).best⟩
set_option synthInstance.maxSize 2048 in
def ship (x: V.Pt) := (t.issue x).2.1
set_option synthInstance.maxSize 2048 in
theorem legal_envelope: Legal (@envelope _ A B) := by
  (apply legal_fun; intro I v hv; apply plot_fun; intro wdI2 wdR2 w hw; have hv:= hv.reindex wdR2; let v:= fun i => v (wdR2 i); apply plot_fun; intro wdI4 wdR4 t ht; have hv:= hv.reindex wdR4; let v:= fun i => v (wdR4 i); have hw:= hw.reindex wdR4; let w:= fun i => w (wdR4 i))
  have e:=((legal_issue.map hv).app hw).app ht
  apply Envelope.plot hv <;> dsimp only [envelope]
  · exact plot_fun fun _ r _ x=>plot_fst ((e.reindex r).app x)
  · exact plot_fun fun _ r _ x=>plot_snd (plot_snd ((e.reindex r).app x))
  · intro J r; exact ht.1.2 J r (by solve_by_elim [isInternal_arr,isInternal_const,Legal.internal,legal_all,legal_ieval_const,Legal.app])
set_option synthInstance.maxSize 2048 in
theorem legal_ship: Legal (@ship _ A B) := by
  refine legal_fun fun _ _ v=>plot_fun fun _ r _ w=>plot_fun fun _ s _ t=>plot_fun fun _ u _ x=>?_
  have e:=((legal_issue.map ((v.reindex r).reindex s)).app (w.reindex s)).app t
  exact plot_fst (plot_snd ((e.reindex u).app x))
variable (x z: V.Pt)
set_option synthInstance.maxSize 2048 in
theorem best: t.Best x (t.envelope.P x) (t.ship x) (t.envelope.rent x) :=
  t.issue_best x
set_option synthInstance.maxSize 2048 in
theorem ticket: t.Ticket (t.envelope.P x) (t.ship x) (t.envelope.rent x) :=
  (t.best x).ticket
set_option synthInstance.maxSize 2048 in
theorem gap {u y c} (h: t.Ticket u y c) :
    t.envelope.D x + (t.envelope.P x).d u ^ 2/2 ≤ c + u.d x ^ 2/2:= by
  rw [t.envelope.D_eq]
  simpa using (t.best x).best.gap ⟨_,h⟩
set_option synthInstance.maxSize 2048 in
theorem D_le {y c} (h: t.Ticket x y c) : t.envelope.D x ≤ c:= by
  have:= t.gap x h
  rw [x.d_self] at this;linarith [sq_nonneg ((t.envelope.P x).d x)]
set_option synthInstance.maxSize 2048 in
theorem link_iff (y) : t.Link x y ↔ t.envelope.D x = 0 ∧ t.ship x = y:= by
  have k (e: t.envelope.D x = 0) : t.Link x (t.ship x) := by
    have f:= t.envelope.fixed_of_zero x e
    have r:t.envelope.rent x=0:=by simpa [t.envelope.D_eq,f] using e
    simpa only [f,r] using t.ticket x
  constructor
  · intro h
    have e:= le_antisymm (t.D_le x h) (t.envelope.D.nonneg _)
    exact ⟨e,(k e).unique h⟩
  · rintro ⟨e,rfl⟩
    exact k e
set_option synthInstance.maxSize 2048 in
theorem link (e: t.envelope.D x = 0) : t.Link x (t.ship x) :=
  (t.link_iff ..).mpr ⟨e,rfl⟩
set_option synthInstance.maxSize 2048 in
@[simp] theorem ship_const (a) : t.ship (V.const a) = W.const a :=
  ((t.link_iff ..).mp (t.const a)).2
set_option synthInstance.maxSize 2048 in
@[simp] theorem ship_zero: t.ship 0 = 0:= t.ship_const 0
set_option synthInstance.maxSize 2048 in
@[simp] theorem ship_shift (a) : t.ship (x.shift a) = (t.ship x).shift a :=
  ((t.ticket _).eq_iff ((t.ticket x).shift a)).mp (t.envelope.P_shift x a)
set_option synthInstance.maxSize 2048 in
theorem ship_mono: Monotone t.ship :=
  fun _ _ h => ((t.ticket _).le_iff (t.ticket _)).mp (t.envelope.mono h)
set_option synthInstance.maxSize 2048 in
@[simp] theorem ship_tr: (t.ship x).tr = x.tr:= by rw [← (t.ticket x).tr,t.envelope.tr]
set_option synthInstance.maxSize 2048 in
theorem ship_box {x: V.Pt} {a} (h: x.box a) : (t.ship x).box a :=
  ((t.ticket x).box_iff _).mp (t.envelope.box h)
set_option synthInstance.maxSize 2048 in
theorem ship_d: (t.ship x).d (t.ship z) ≤ x.d z:= by
  rw [← (t.ticket x).d (t.ticket z)]
  exact t.envelope.d ..
set_option synthInstance.maxSize 2048 in
theorem ship_owe (a) : (t.ship x).owe (t.ship z) a ≤ x.owe z a:= by
  rw [← (t.ticket x).owe (t.ticket z)]
  exact t.envelope.owe ..
set_option synthInstance.maxSize 2048 in
theorem ship_tail (a) : (t.ship x).tail (t.ship z) a ≤ x.tail z a:= by
  rw [← (t.ticket x).tail (t.ticket z)]
  exact t.envelope.tail ..
set_option synthInstance.maxSize 2048 in
theorem ship_d₁: (t.ship x).d₁ (t.ship z) ≤ x.d₁ z:= by
  rw [← (t.ticket x).d₁ (t.ticket z)]
  exact t.envelope.d₁ ..
end Tube
end OAI.NumberTheory.RankCircuits.Arena
end
end
-- OAI.NumberTheory.RankCircuits.Tunnel.Margin
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Tunnel
open NSA Growth HX HX.Obj
variable {G g: Scale} {κC: HX.Sig G} {C: HX G κC} {κD: HX.Sig G} {D: HX G κD} {V: C.View g} {W: D.View g}
namespace Bar
variable {b: Bar V W} {X: V.carrier.Flag}
variable {x x' : V.Pt} {y y' : W.Pt} {c d: g.R}
variable {s: Grain G}
set_option synthInstance.maxSize 2048 in
theorem round
    (lo: g.Mod s.lo) (hi: g.Mod s.hi) {t} (tiny: g.Tiny t) (f: s.Fine t)
    (w: X.Within s.lo s.hi) (p: V.Projects X x) (q: W.Projects (b.send.map X) y)
    (z: AlmostLE g.v ((b.charge X).val) (c.val)) :
    ∃ A,V.Projects A x ∧ W.Projects (b.send.map A) y ∧ A.On s ∧
      AlmostLE g.v ((b.charge A).val) (c.val) := by
  obtain ⟨r,h⟩ := s.exists_pick_cut X b.fee b.legal
  refine ⟨_,?_,?_,X.round_on r,?_⟩
  · exact ⟨(X.round_on r).within.fits lo hi,(V.project_round w r tiny f).trans p.eq⟩
  · rw [CutMap.map_round]
    exact ⟨((b.send.map X).round_on r).within.fits lo hi,
      (W.project_round (w.map _) r tiny f).trans q.eq⟩
  · have: b.charge (X.round r) ≤ b.charge X:= w.round_lift_le r _ h b.legal
    exact (AlmostLE.of_le (Scale.R.val_le.mpr this)).trans z
namespace Good
variable (k: b.Good)
include k
set_option synthInstance.maxSize 2048 in
theorem grid {a} (m: g.Mod a) (lo: s.lo = -a) (hi: s.hi = a)
    {t} (tiny: g.Tiny t) (f: s.Fine t) (e: b.Ticket x y c) :
    ∃ A,V.Projects A (x.clip (g.res a)) ∧ W.Projects (b.send.map A) (y.clip (g.res a)) ∧
      A.On s ∧ AlmostLE g.v ((b.charge A).val) (c.val) := by
  obtain ⟨X,p,q,w,z⟩ := k.clipped e m (by have v:=s.lo_le_hi;rw [lo,hi] at v;linarith)
  exact round (by rw [lo];exact m.neg) (by rw [hi];exact m) tiny f (by rw [lo,hi]; exact w) p q z
variable {m: Scale}
set_option synthInstance.maxSize 2048 in
omit k in
private lemma small14 {u:G.R} (t:AlmostEq (G.res g.v) u 0) (m:Scale):m.Mod u.val:=by
  have h:Much (G.res g.v) (u-0) 1:=t
  have j:=h.abs_lt
  rw [abs_one,sub_zero] at j
  exact D37.ma (by rw [Scale.R.val_one];exact m.mod_one) j.le
set_option maxHeartbeats 950000 in
theorem brisk (e: b.Ticket x y c) (lt: g < m) (le: m ≤ G) :
    ∃ A,V.Projects A x ∧ W.Projects (b.send.map A) y ∧
      ∀ t,m.Mod (b.fee (A.cut t)) := by
  obtain ⟨X,p,q,z⟩ := e
  obtain ⟨a,n,r,w⟩ := p.fits.bound
  have ra:=r.add g.mod_one
  have mi:=inv_pos.mpr m.v_pos
  have ml:m.v⁻¹≤1:=inv_le_one_of_one_le₀ (one_le_two.trans m.two_le)
  have im:m.Mod m.v⁻¹:=K36.rise mi.le ml
  let s:=Grain.mesh G (-(a+1)) (a+1) m.v⁻¹ (by linarith) mi (ra.neg.mono V.le) (ra.mono V.le)
    (by rw [inv_inv];exact Scale.le_def.mp le)
  have h:s.HasMesh (-(a+1)) (a+1) (min (a+1- -(a+1)) (m.v⁻¹/2)) m.v⁻¹:=Grain.mesh_spec
  have l:= h.lo; have u:= h.hi
  obtain ⟨A,p',q',o,z'⟩:=round (by rw [l];exact ra.neg) (by rw [u];exact ra) (B35.bigInv (Scale.lt_def.mp lt)) h.fine
    (by rw [l,u];exact w.mono (by linarith)) p q z
  refine ⟨A,p',q',fun t => ?_⟩
  rcases s.cases t with h₀ | h₁ | ⟨_,hit⟩
  · rw [o.low h₀];exact small14 k.top m
  · rw [o.high h₁];exact small14 k.bot m
  have floor v:-1≤b.fee (A.cut v):=by
    have e:Much (G.res g.v) (max (0-b.fee (A.cut v)) 0) 1:=k.lower _
    have r:=e.abs_lt
    rw [abs_one,abs_of_nonneg (le_max_right ..)] at r
    linarith only [r,le_max_left (0-b.fee (A.cut v)) 0]
  let d:=m.v⁻¹/2
  have dp:0<d:=half_pos mi
  have dm:m.Mod d:=K36.rise dp.le (by unfold d;linarith)
  have di:m.Mod d⁻¹:=by unfold d;rw [inv_div,div_inv_eq_mul];exact (B35.twoMod _).mul (B35.selfMod _)
  have hf:s.MassFloor (G.res d):=by
    have eqm:=min_eq_right (show m.v⁻¹/2≤a+1- -(a+1) by linarith only [n,ml])
    have v:=h.massFloor (by rw [eqm];exact dm.mono le)
    rw [eqm] at v
    exact v
  have j:=o.mass_le_lift hf b.fee (-1) (fun _ _=>floor _) hit.inside b.legal
  unfold charge at z'
  have fl:=bd14 k.gap.le (k.floor p'.fits)
  rw [Scale.R.val_zero] at fl
  have zc: m.Mod (A.lift b.fee).val:=(B35.bounded g.mod_zero c.mod fl z').mono lt.le
  have ms:=B35.resMod le (ra.mono lt.le)
  have mn:=B35.resMod le (ra.neg.mono lt.le)
  rw [←u] at ms
  rw [←l] at mn
  have eq:G.res d⁻¹ * G.res d=1:=by rw [←Scale.res_mul (di.mono le) (dm.mono le),inv_mul_cancel₀ dp.ne',Scale.res_one]
  have ip:0≤G.res d⁻¹:=by
    rw [←Scale.res_zero (G:=G)]
    exact Piece.resMonoSand G.mod_zero (di.mono le) (inv_nonneg.mpr dp.le)
  have v:=mul_le_mul_of_nonneg_left j ip
  rw [←mul_assoc,eq,one_mul] at v
  have mo:m.Mod (-1:G.R).val:=by rw [Scale.R.val_neg,Scale.R.val_one];exact m.mod_one.neg
  have f:=D37.md (g:=m) (by
    rw [Scale.R.val_mul,Scale.R.val_sub,Scale.R.val_sub,Scale.R.val_sub,Scale.R.val_mul,
      Scale.R.val_mul,Scale.R.val_mul,Scale.R.val_sub]
    exact (B35.resMod le di).mul ((zc.sub ((mn.mul (small14 k.top m)).sub (ms.mul (small14 k.bot m)))).sub
      ((ms.sub mn).mul mo))) (sub_nonneg.mpr (floor t)) v
  rw [Scale.R.val_sub] at f
  have ff:=f.add mo
  rw [sub_add_cancel] at ff
  exact ff
set_option synthInstance.maxSize 2048 in
theorem owe0 (e: b.Ticket x y c) (e' : b.Ticket x' y' d) :
    y.owe y' 0 = x.owe x' 0:= by
  obtain ⟨m,lt,le,L⟩ := k.leak
  obtain ⟨A,p,q,a⟩ := k.brisk e lt le
  obtain ⟨B,r,s,bm⟩ := k.brisk e' lt le
  have: AlmostEq (G.res g.v) (W.rel ((b.send.map A).over (b.send.map B))) (V.rel (A.over B)) := by
    unfold Chart.rel
    rw [Flag.over_layer,Flag.over_layer,←Piece.integral_div,←Piece.integral_div]
    refine Piece.Layer.both (R:=OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (G.res g.v)) ?_
    intro t
    dsimp only [Piece.Layer.Rule.Goal]
    rw [Piece.div_val,Piece.div_val,Flag.overDensity_val,Flag.overDensity_val]
    by_cases u: g.Mod t
    · right;rw [CutMap.cut_map,CutMap.cut_map];exact ⟨L _ _ (a t) (bm t),bm14 k.gap.le u⟩
    · left; rw [distant q.fits u,distant s.fits u,distant p.fits u,distant r.fits u]; simp
  rw [←(q.over s).2,←(p.over r).2]
  exact (Scale.res_eq_iff (q.over s).1 (p.over r).1).mpr
    ((bd14 k.gap.le this.le).antisymm (bd14 k.gap.le this.symm.le))
set_option synthInstance.maxSize 2048 in
theorem owe (e: b.Ticket x y c) (e' : b.Ticket x' y' d) (t) :
    y.owe y' t = x.owe x' t:= by
  simpa [Arena.Pt.owe_shift] using k.owe0 (k.shift e t) e'
open Arena
set_option synthInstance.maxSize 2048 in
theorem le (e: b.Ticket x y c) (e' : b.Ticket x' y' d) :
    y ≤ y' ↔ x ≤ x' := by
  rw [show y ≤ y' ↔ y.owe y' 0 = 0 by simp,k.owe0 e e']; simp
set_option synthInstance.maxSize 2048 in
theorem dist (e: b.Ticket x y c) (e' : b.Ticket x' y' d) :
    y.d y' = x.d x' := by
  apply le_antisymm <;> apply Pt.d_le_of_owe_le <;>
    intro <;> simp [k.owe e e',k.owe e' e]
set_option synthInstance.maxSize 2048 in
theorem norm (e: b.Ticket x y c) : y.norm = x.norm:= k.dist e b.zero
set_option synthInstance.maxSize 2048 in
theorem pair (e: b.Ticket x y c) (e' : b.Ticket x' y' d) :
    y.pair y' = x.pair x' := by
  have:= y.d_sq y'
  rw [k.dist e e',k.norm e,k.norm e',x.d_sq] at this; linarith
set_option synthInstance.maxSize 2048 in
theorem tr (e: b.Ticket x y c) : y.tr = x.tr:= by
  simpa using k.pair e (k.shift b.zero 1)
variable {v: g.R} {z: W.Pt}
set_option synthInstance.maxSize 2048 in
theorem add_eq (e: b.Ticket x y c) (e' : b.Ticket x' y' d)
    (t: b.Ticket (x+x') z v) : z = y+y' := by
  have p:= z.pair_superadd_right y y'
  rw [k.pair t e,k.pair t e'] at p
  rw [← Pt.d_eq_zero]
  have s:= z.d_sq (y+y')
  rw [Pt.norm_add_sq,k.norm t,k.norm e,k.norm e',k.pair e e',← Pt.norm_add_sq] at s
  rw [show (x+x').pair x + (x+x').pair x' = (x+x').norm^2 by
    let j:=x.joint x'
    have a:=j.rep_add j.rep_X j.rep_Y
    exact j.stat_eq (j.stat_add (j.stat_pair a j.rep_X) (j.stat_pair a j.rep_Y)) (j.stat_norm a)
      (j.of_all fun _ _=>by ring)] at p
  nlinarith [sq_nonneg (z.d (y+y'))]
set_option synthInstance.maxSize 2048 in
theorem sup_tr (e: b.Ticket x y c) (e' : b.Ticket x' y' d) :
    (y ⊔ y').tr = (x ⊔ x').tr:= by
  simpa [Pt.owe_eq,k.tr e'] using k.owe0 e e'
set_option synthInstance.maxSize 2048 in
theorem inf_tr (e: b.Ticket x y c) (e' : b.Ticket x' y' d) :
    (y ⊓ y').tr = (x ⊓ x').tr:= by
  linarith [k.tr e,k.tr e',k.sup_tr e e',x.tr_inf_add_tr_sup x',y.tr_inf_add_tr_sup y']
set_option synthInstance.maxSize 2048 in
theorem sup_eq (e: b.Ticket x y c) (e' : b.Ticket x' y' d)
    (t: b.Ticket (x ⊔ x') z v) : y ⊔ y' = z:= by
  apply Pt.eq_of_le_of_tr_ge (sup_le ((k.le e t).mpr le_sup_left) ((k.le e' t).mpr le_sup_right))
  rw [k.sup_tr e e',k.tr t]
set_option synthInstance.maxSize 2048 in
theorem inf_eq (e: b.Ticket x y c) (e' : b.Ticket x' y' d)
    (t: b.Ticket (x ⊓ x') z v) : z = y ⊓ y' := by
  apply Pt.eq_of_le_of_tr_ge (le_inf ((k.le t e).mpr inf_le_left) ((k.le t e').mpr inf_le_right))
  rw [k.inf_tr e e',k.tr t]
set_option synthInstance.maxSize 2048 in
theorem ticket_add (e: b.Ticket x y c) (e' : b.Ticket x' y' d) :
    b.Ticket (x+x') (y+y') (c+d) := by
  obtain ⟨A,p,_,h⟩ := id e
  obtain ⟨B,q,_,l⟩ := id e'
  let z:= W.project _ ((p.add q).fits.map b.send)
  have t: b.Ticket (x+x') z (c+d) :=
    ⟨_,p.add q,W.projects_project ..,by
      have v:=bd14 k.gap.le (k.add p.fits q.fits)
      rw [Scale.R.val_add] at v ⊢
      exact v.trans (h.add l)⟩
  rwa [← k.add_eq e e' t]
set_option synthInstance.maxSize 2048 in
theorem ticket_sort (e: b.Ticket x y c) (e' : b.Ticket x' y' d) :
    ∃ i j,b.Ticket (x ⊓ x') (y ⊓ y') i ∧ b.Ticket (x ⊔ x') (y ⊔ y') j ∧ i+j ≤ c+d:= by
  obtain ⟨A,p,_,h⟩ := id e
  obtain ⟨B,q,_,l⟩ := id e'
  have g₁:= k.floor (p.inf q).fits
  have g₂:= k.floor (p.sup q).fits
  have g₃:= k.sort p.fits q.fits
  have r:=bd14 k.gap.le g₁
  have s:=bd14 k.gap.le g₂
  have w:=bd14 k.gap.le g₃
  rw [Scale.R.val_zero] at r s
  rw [Scale.R.val_add,Scale.R.val_add] at w
  have z:=w.trans (h.add l)
  have u:=c.mod.add d.mod
  have m₁:=B35.bounded g.mod_zero u r (almost_shift z s (by ring))
  have m₂:=B35.bounded g.mod_zero u s (almost_shift z r (by ring))
  have t: b.Ticket (x ⊓ x') (W.project _ ((p.inf q).fits.map b.send))
      (g.res (b.charge (A ⊓ B))) := ⟨_,p.inf q,W.projects_project ..,(Scale.res_approx m₁).le⟩
  have u: b.Ticket (x ⊔ x') (W.project _ ((p.sup q).fits.map b.send))
      (g.res (b.charge (A ⊔ B))) := ⟨_,p.sup q,W.projects_project ..,(Scale.res_approx m₂).le⟩
  rw [← k.inf_eq e e' t,k.sup_eq e e' u]
  refine ⟨_,_,t,u,Scale.R.le_iff.mpr ?_⟩
  rw [Scale.R.val_add,Scale.R.val_add]
  exact ((Scale.res_approx m₁).symm.le.add (Scale.res_approx m₂).symm.le).trans z
end Good
end Bar
end OAI.NumberTheory.RankCircuits.Tunnel
end
end
-- OAI.NumberTheory.RankCircuits.Backpost.Couples
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Arena
open NSA
variable {g: Scale} {A B: Arena g} {V: A.Obj} {W: B.Obj}
namespace Track
set_option synthInstance.maxSize 2048 in
def Couples (t: Track V W) (i: V.Aut) (j: W.Aut) :=
  ∀ x y c,t.Ticket (i x) (j y) c ↔ t.Ticket x y c
set_option synthInstance.maxSize 2048 in
theorem couples_one (t: Track V W) : t.Couples 1 1:= fun _ _ _ => Iff.rfl
namespace Couples
variable {t: Track V W} {i i' : V.Aut} {j j' : W.Aut} (h: t.Couples i j)
include h
theorem mul (k: t.Couples i' j') : t.Couples (i*i') (j*j') :=
  fun _ _ _ => (h ..).trans (k ..)
theorem symm: t.symm.Couples j i:= fun _ _ _ => h _ _ _
theorem inv: t.Couples i⁻¹ j⁻¹:= by
  intro x y c
  simpa using (h (i⁻¹ x) (j⁻¹ y) c).symm
variable {x u: V.Pt} {y: W.Pt} {c: g.R}
theorem ticket (k: t.Ticket x y c) : t.Ticket (i x) (j y) c:= (h ..).mpr k
theorem link (k: t.Link x y) : t.Link (i x) (j y) := h.ticket k
theorem best (k: t.Best x u y c) : t.Best (i x) (i u) (j y) c where
  ticket:= h.ticket k.ticket
  le {v _ _} e:= by
    rw [i.d,show v.d (i x) = (i⁻¹ v).d x by rw [← i.d (i⁻¹ v),i.apply_inv_apply]]
    exact k.le (h.inv.ticket e)
end Couples
end Track
namespace Tube
variable (t: Tube V W) {i: V.Aut} {j: W.Aut} (h: t.Couples i j) (x: V.Pt)
include h
theorem map_P: t.envelope.P (i x) = i (t.envelope.P x) :=
  ((t.best _).unique (h.best (t.best x))).1
theorem map_ship: t.ship (i x) = j (t.ship x) :=
  ((t.best _).unique (h.best (t.best x))).2.1
theorem map_rent: t.envelope.rent (i x) = t.envelope.rent x :=
  ((t.best _).unique (h.best (t.best x))).2.2
theorem map_D: t.envelope.D (i x) = t.envelope.D x:= by
  rw [t.envelope.D_eq,t.envelope.D_eq,t.map_P h,t.map_rent h,i.d]
theorem owe_P (a) : (i (t.envelope.P x)).owe (t.envelope.P x) a ≤ (i x).owe x a:= by
  rw [← t.map_P h]
  exact t.envelope.owe ..
theorem owe_ship (a) : (j (t.ship x)).owe (t.ship x) a ≤ (i x).owe x a:= by
  rw [← t.map_ship h]
  exact t.ship_owe ..
end Tube
end OAI.NumberTheory.RankCircuits.Arena
end
end
-- OAI.NumberTheory.RankCircuits.Tunnel.Gantry
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Tunnel
open NSA Growth HX HX.Obj
variable {G g: Scale} {κC: HX.Sig G} {C: HX G κC} {κD: HX.Sig G} {D: HX G κD} {V: C.View g} {W: D.View g}
namespace Bar
def perch (_: g ≤ G) (x: G.R) (a: g.R) :=
  g.res (min (max x.val 0) a.val)
private lemma pm14 (x:G.R) (a:g.R):g.Mod (min (max x.val 0) a.val):=
  B35.bounded (g.mod_zero.min a.mod) a.mod
    (AlmostLE.of_le (min_le_min (le_max_right ..) le_rfl)) (AlmostLE.of_le (min_le_right ..))
theorem legal_perch: Legal (@perch G g) := by
  refine legal_fun fun _ l _=>plot_fun fun _ t _ hv=>plot_fun fun _ r _ ha=>?_
  have hx:=hv.reindex r
  obtain ⟨f,e⟩ := hx.asLegal.approxRes
  obtain ⟨h,u⟩ := ha.asLegal.approxRes
  exact plot_iff_legal.mpr (legal_of_approx (fun i => min (max (f i) 0) (h i))
    (legal_fun fun _ _ z=>(Scale.legal_map₂ min |>.map
      (((Scale.legal_map₂ max).map ((legal_ieval_const f).map z)).app (legal_auto _ _))).app
        ((legal_ieval_const h).map z)) (fun i=>by
    have q:AlmostEq g.v (f i) _:=Scale.Tiny.mono (e i) (l (t (r i)))
    exact (((q.max (AlmostEq.refl _)).min (u i))).trans (Scale.res_approx (pm14 _ _))))
structure Minimized (b: Bar V W) (f: V.Pt → W.Pt → g.R)
    (x: V.Pt) (y: W.Pt) (c: g.R) : Prop where
  ticket: b.Ticket x y c
  le {s t d} : b.Ticket s t d → c + f x y ≤ d + f s t
variable {I: NSA.Obj.{3}} {v: I → C.View g} {w: I → D.View g}
structure Ready (b: ∀ i,Bar (v i) (w i)) : Prop where
  left: Petit v
  right: Petit w
  petit: Petit b
  send: SendsRich (fun i => (b i).send.toFun)
  fee: PenaltyOn (fun i => (b i).fee)
theorem Ready.pull {b: ∀ i,Bar (v i) (w i)} (p: Ready b) {J: NSA.Obj.{3}} (u: J → I)
    (hu: IsInternal u:= by solve_by_elim [isInternal_arr,isInternal_const,Legal.internal,legal_all,legal_ieval_const,Legal.app]) : Ready (fun j => b (u j)) :=
  ⟨p.left.pull u hu,p.right.pull u hu,p.petit.pull u hu,
    fun _ _ hv => p.send _ _ (hu.comp hv),fun _ _ hv => p.fee _ _ (hu.comp hv)⟩
private lemma ca14 (h:Petit v):Petit (fun i=>(v i).carrier):=
  ⟨legal_fun fun _ _ z=>Chart.legal_carrier.map (h.legal.map z),
    h.small.mp fun _ _ e=>by rw [eq_of_heq e]⟩
private lemma ze14 (h:Petit v):Richly (fun i=>(0:(v i).Pt)):=
  (C.views g).rich_petit h ⟨legal_fun fun _ _ z=>Arena.Pt.legal_zero.map (h.legal.map z),
    h.small.mp fun _ _ e=>by rw [eq_of_heq e]⟩
private lemma end14 {b:∀i,Bar (v i) (w i)} (p:Ready b) (f:∀X:C.Obj,X.Sub) (l:Legal f):
    TwoWay (fun i=>(b i).fee (f (v i).carrier)):=by
  apply Global.twoWay;apply Petit.global
  refine ⟨legal_fun fun _ _ z=>?_,((p.left.small.and p.right.small).and p.petit.small).mp ?_⟩
  · have x:=p.left.legal.map z
    exact (((legal_fee.map x).app (p.right.legal.map z)).app (p.petit.legal.map z)).app
      (l.map (Chart.legal_carrier.map x))
  · intro i j h
    have a:∀{x x':C.View g} {y y':D.View g} {b:Bar x y} {c:Bar x' y'},x=x'→y=y'→HEq b c→
        HEq (b.fee (f x.carrier)) (c.fee (f x'.carrier)):=by
      rintro _ _ _ _ _ _ rfl rfl h;rw [eq_of_heq h]
    exact a (eq_of_heq h.1.1) (eq_of_heq h.1.2) h.2
private theorem Ready.penalty_perch [C.Wealth] {b: ∀ i,Bar (v i) (w i)} (le: g ≤ G)
    (k: ∀ i,(b i).Good) (p: Ready b)
    {X: ∀ i,(v i).carrier.Flag} (hX: Richly X) (m: ∀ i,(X i).Fits g) (a: g.R) :
    Penalty (fun i => perch le ((b i).charge (X i)) a) := by
  have h: Penalty (fun i => (b i).charge (X i)) :=
    Flag.penalty_lift hX p.fee (end14 p _ Sub.legal_top) (end14 p _ Sub.legal_bot)
  have s: Penalty (fun i => min ((b i).charge (X i)) (G.res a.val)) := h.min (TwoWay.const _).penalty
  apply s.coarsen le
  intro i
  rw [Scale.R.val_min]
  have r:=bd14 le ((k i).floor (m i))
  rw [Scale.R.val_zero] at r
  have e:AlmostEq g.v ((b i).charge (X i)).val (max ((b i).charge (X i)).val 0):=
    (AlmostLE.of_le (le_max_left ..)).antisymm ((AlmostLE.refl _).max_lub r)
  have u:AlmostEq g.v (G.res a.val).val a.val:=
    AlmostEq.symm (Scale.Tiny.mono (Scale.res_approx (a.mod.mono le)) le)
  exact (e.min u).trans (Scale.res_approx (pm14 _ _))
structure Optimum (b: ∀ i,Bar (v i) (w i)) (f: ∀ i,(v i).Pt → (w i).Pt → g.R) : Prop where
  solved [Testable I] :
    ∃ (x: ∀ i,(v i).Pt) (y: ∀ i,(w i).Pt) (c: I → g.R),Legal x ∧ Legal y ∧ Legal c ∧
      ∀ i,(b i).Minimized (f i) (x i) (y i) (c i)
  penalty (x: ∀ i,(v i).Pt) (y: ∀ i,(w i).Pt) (c: I → g.R) :
    (∀ i,(b i).Minimized (f i) (x i) (y i) (c i)) →
      Penalty (fun i => c i + f i (x i) (y i))
set_option maxHeartbeats 1600000 in
theorem optimize [C.FullStock] [D.Wealth] (gap: g < G) {b: ∀ i,Bar (v i) (w i)}
    (rb: Ready b) (k: ∀ i,(b i).Good)
    (f: ∀ i,(v i).Pt → (w i).Pt → g.R)
    (nn: ∀ i x y,0 ≤ f i x y) {a: g.R} (n: 0 ≤ a)
    (clip: ∀ i x y,f i (x.clip a) (y.clip a) ≤ f i x y)
    (pf: ∀ (J: NSA.Obj.{3}) (r: J → I),IsInternal r →
      ∀ (x: ∀ j,(v (r j)).Pt) (y: ∀ j,(w (r j)).Pt),Richly x → Richly y →
      TwoWay (fun j => f (r j) (x j) (y j))) :
    Optimum b f:= by
  obtain ⟨s,lo,hi,h⟩ := Grain.exists_fine G (-a.val) a.val G.v⁻¹ (neg_le_self (D37.lo n)) (inv_pos.mpr G.v_pos)
    (a.mod.neg.mono gap.le) (a.mod.mono gap.le) (by rw [inv_inv];exact B35.selfMod _)
  have ma:g.Mod s.lo:=by rw [lo];exact a.mod.neg
  have mb:g.Mod s.hi:=by rw [hi];exact a.mod
  let Plank i:= {A: (v i).carrier.Flag // A.On s}
  have fits i (A: Plank i) := A.2.within.fits (g:=g) ma mb
  let l i (A: Plank i) := (v i).project _ (fits i A)
  let r i (A: Plank i) := (w i).project _ ((fits i A).map (b i).send)
  have lv:= rb.left
  have lw:= rb.right
  have lb:= rb.petit
  obtain ⟨m,hm⟩ := (pf I (fun i => i) IsInternal.id (fun _=>0) (fun _=>0)
    (ze14 lv) (ze14 lw)).reward.bdd_above
  let p i (A: Plank i) := perch gap.le ((b i).charge A.1) (m+1)
  have stocked: Stocked Plank :=
    (Flag.minted_on_petit _ _ (ca14 lv) ⟨legalK _,Knotted.const _⟩).stocked
  let cost i (A: Plank i) := p i A + f i (l i A) (r i A)
  have cp: PenaltyOn cost:= by
    intro J u hu X hX
    have hc:= rb.pull u hu
    apply Penalty.add
    · exact Ready.penalty_perch _ (fun j => k (u j)) hc hX.subtype_val (fun _ => fits ..) _
    · apply TwoWay.penalty
      apply pf J u hu
      · exact Arena.Obj.rich_project hc.left hX.subtype_val
      · apply Arena.Obj.rich_project hc.right
        exact Flag.rich_map (ca14 hc.right) hc.send hX.subtype_val
  have valid i (A: Plank i) (lo: cost i A ≤ f i 0 0) :
      (b i).Ticket (l i A) (r i A) (p i A) := by
    refine ⟨_,(v i).projects_project ..,(w i).projects_project ..,?_⟩
    have pc: p i A ≤ m:= ((le_add_of_nonneg_right (nn i _ _)).trans lo).trans (hm i)
    unfold p at pc ⊢
    unfold perch at pc
    rcases le_total (max ((b i).charge A.1).val 0) (m+1).val with u|u
    · exact (AlmostLE.of_le (le_max_left ..)).trans ((AlmostLE.of_le (min_eq_left u).ge).trans
        (Scale.res_approx (pm14 _ _)).le)
    rw [min_eq_right u,Scale.res_val] at pc
    linarith only [pc]
  have best i x y d (e: (b i).Ticket x y d) :
      ∃ A,cost i A ≤ d + f i x y:= by
    have g₁:= (k i).grid a.mod lo hi (B35.bigInv (Scale.lt_def.mp gap)) h e
    rw [Scale.res_val] at g₁
    obtain ⟨A,x',y',o,q⟩ := g₁
    refine ⟨⟨A,o⟩,add_le_add ?_ ?_⟩
    · change perch _ _ _ ≤ _
      have l:=Scale.R.le_iff.mp ((k i).nonneg e)
      rw [Scale.R.val_zero] at l
      exact Scale.R.le_iff.mpr ((Scale.res_approx (pm14 _ _)).symm.le.trans
        ((AlmostLE.of_le (min_le_left ..)).trans (q.max_lub l)))
    · simpa only [l,r,x'.eq,y'.eq] using clip i x y
  constructor
  · intro _
    obtain ⟨X,lX,opt⟩ := stocked.min cost cp
    refine ⟨fun i => l i (X i),fun i => r i (X i),fun i => p i (X i),
      ?_,?_,?_,fun i=>?_⟩
    · exact legal_fun fun _ _ z=>((Arena.Obj.legal_project.map (lv.legal.map z)).app
        (lX.map z)).app (plot_proof _)
    · refine legal_fun fun _ _ z=>?_
      have v:=lv.legal.map z
      have w:=lw.legal.map z
      have c:=((legal_send.map v).app w).app (lb.legal.map z)
      have e:=(((CutMap.legal_map.map (Chart.legal_carrier.map v)).app (Chart.legal_carrier.map w)).app c).app (lX.map z)
      exact ((Arena.Obj.legal_project.map w).app e).app (plot_proof _)
    · refine legal_fun fun _ _ z=>?_
      have ch:=(((legal_charge.map (lv.legal.map z)).app (lw.legal.map z)).app (lb.legal.map z)).app (lX.map z)
      exact ((legal_perch.map (plot_proof _)).app ch).app (legal_auto _ _)
    have m x y d (e: (b i).Ticket x y d) : cost i (X i) ≤ d + f i x y :=
      let ⟨_,z⟩ := best i x y d e; (opt i _).trans z
    exact ⟨valid _ _ (by simpa using m _ _ _ (b i).zero),m _ _ _⟩
  · intro x y c h
    have opt i A: c i + f i (x i) (y i) ≤ cost i A:= by
      rcases le_total (cost i A) (f i 0 0) with u|u
      · exact (h i).le (valid i A u)
      · exact ((h i).le (b i).zero).trans (by simpa)
    exact stocked.penalty cost opt
      (fun i => let ⟨_,z⟩ := best i _ _ _ (h i).ticket; ⟨_,z.antisymm (opt ..)⟩) cp
end Bar
end OAI.NumberTheory.RankCircuits.Tunnel
end
end
-- OAI.NumberTheory.RankCircuits.Tunnel.Kiln
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth NSA.Pin35
namespace Arena
variable {g: Scale} {A: Arena g} {V: A.Obj}
structure Kiln (p: V.Pt → Prop) : Prop where
  const (t) : p (V.const t)
  add {x y} : p x → p y → p (x+y)
  smul {x} : p x → ∀ t: g.R,p (t • x)
  clip {x} : p x → ∀ t,p (x.clip t)
  closed (x) : (∀ ε,0 < ε → ∃ y,p y ∧ x.d y ≤ ε) → p x
  stack {I: NSA.Obj.{0}} [Testable I] (x: I → V.Pt) (r: I → (fixed ℕ)) (a: I → Prop) :
    Legal x → Legal r → Legal a →
    (∀ i,a i → g.Mod (r i)) →
    (∀ i,a i → p (x i) ∨ ∃ j k t,a j ∧ a k ∧ r j < r i ∧ r k < r i ∧
      0 ≤ t ∧ t ≤ 1 ∧ x i = (x j).seg (x k) t) →
    ∀ i,a i → p (x i)
theorem Kiln.of_convex {L: V.Pt → g.R}
    (legal_L: Legal L) (convex_L: Convex L) (nonneg: ∀ x,0 ≤ L x)
    (zero_const: ∀ t,L (V.const t) = 0) (le_clip: ∀ x t,L (x.clip t) ≤ L x)
    (s: ∀ x,L x = 0 → ∀ t: g.R,L (t • x) = 0)
    (h: ∀ x: V.Pt,(∀ ε,0 < ε → ∃ y,L y = 0 ∧ x.d y ≤ ε) → L x = 0) :
    Kiln fun x => L x = 0 where
  const:= zero_const
  smul:= s _
  closed:= h
  clip e _:= le_antisymm ((le_clip ..).trans e.le) (nonneg _)
  add {x y} hx hy:= by
    rw [show x+y = (2:g.R) • x.seg y (1/2) by
      let j:=x.joint y
      refine (j.rep_eq (j.rep_add j.rep_X j.rep_Y) (j.rep_smul _ (j.rep_seg _ j.rep_X j.rep_Y))).mpr ?_
      apply j.of_all
      intro a b
      rw [max_eq_left (by norm_num),max_eq_left (by norm_num),min_eq_left (by norm_num)]
      ring]
    have bound:= convex_L x y (t:= 1/2) (by linarith) (by linarith)
    rw [hx,hy,mul_zero,mul_zero,add_zero] at bound
    exact s _ (le_antisymm bound (nonneg _)) _
  stack x r a lx lr la rm st j aj:= by
    refine le_antisymm (rankDescent (f:=fun i => L (x i)) (r:=fun i => r i)
      la (legal_fun fun _ _ z=>Lift.plot_map (fun n:ℕ=>(n:ℝ)) (lr.map z)) rm
      (legal_fun fun _ _ z=>legal_L.map (lx.map z)) ?_ j aj) (nonneg _)
    intro i ai b
    obtain ⟨k,l,t,ak,al,u,v,p,q,e⟩ := (st i ai).resolve_left b.ne'
    have lower m (am: a m) (w: r m < r i) : g.res (r m) < g.res (r i) := by
      have v:(r m:Hy ℝ)+1≤r i:=by
        generalize r m=x at w ⊢;generalize r i=y at w ⊢
        revert w;refine (ask (ad (ad start x) y) _).use ?_
        rintro ⟨⟨_,x⟩,y⟩ w;dsimp at *;exact_mod_cast Nat.succ_le_of_lt w
      have q:=B35.res ((rm m am).add g.mod_one) (rm i ai) v
      rw [Scale.res_add (rm m am) g.mod_one,Scale.res_one] at q
      exact lt_of_lt_of_le (lt_add_one _) q
    rw [e]
    rcases le_total (L (x l)) (L (x k)) with n|n
    · exact ⟨k,ak,lower k ak u,by linarith only [convex_L (x k) (x l) p q,mul_le_mul_of_nonneg_left n p]⟩
    exact ⟨l,al,lower l al v,by linarith only [convex_L (x k) (x l) p q,mul_le_mul_of_nonneg_left n (sub_nonneg.mpr q)]⟩
theorem Loss.kiln (L: Loss V)
    (s: ∀ x,L x = 0 → ∀ t: g.R,L (t • x) = 0)
    (h: ∀ x: V.Pt,(∀ ε,0 < ε → ∃ y,L y = 0 ∧ x.d y ≤ ε) → L x = 0) :
    Kiln fun x => L x = 0 :=
  Kiln.of_convex L.legal_to L.convex L.nonneg L.const L.clip s h
end Arena
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.RankCircuits.Assembly.Post
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open NSA Growth HX HX.Obj Square Igneous Freeze VF
variable [PlaceAPI] {z: Archive}
open ScaleSeq
section
omit [PlaceAPI]
abbrev deskScale:= QS 30000
abbrev thread: (fixed ℝ) := (Q 100000)⁻¹
def Needle (s: Slot) :=
  Grow 2 s.a 1 ∧ Grow 2 1 s.a ∧ Grow 2 s.ell thread ∧ Grow 2 thread s.ell ∧ s.t=thread
def Limp (s: Slot) :=
  s.Good (QS 90000) ∧ Much 2 s.ell 1 ∧ Much 2 s.self s.mu
def aim (s: Slot) (u: ℝ) : (fixed ℤ) :=
  Pas.drive * Pas.ticks (std u * hsqrt s.a)
theorem aim_zero (s) : aim s 0 = 0:= by
  unfold aim
  rw [std_zero,zero_mul,Pas.ticks_zero,mul_zero]
set_option maxHeartbeats 800000 in
theorem phase_aim {s} (h: Needle s) (u: ℝ) :
    HasSt (phase s.a (aim s u)) u:= by
  unfold aim phase
  rw [hintCast_mul,mul_comm (Pas.drive:(fixed ℝ)),mul_div_assoc,←Pas.tick_def]
  change AlmostEq 2 _ (std u)
  have w:=(trop_hsqrt s.a).1
  have k:=(trop_hsqrt s.a).2.trans (max_eq_left s.a_pos.le)
  have p:hsqrt s.a≠0:=fun e=>s.a_pos.ne' (by rw [←k,e];ring)
  have q:Grow 2 (hsqrt s.a) 1:=by
    apply Grow.trans _ (h.1.add (Grow.refl 1))
    apply Grow.of_abs_le
    rw [abs_of_nonneg w,abs_of_nonneg (add_nonneg s.a_pos.le zero_le_one)]
    nlinarith [sq_nonneg (hsqrt s.a-1)]
  have l:Grow 2 (hsqrt s.a)⁻¹ 1:=by
    have v:=q.mul (Grow.refl (hsqrt s.a))
    rw [←sq,k,one_mul] at v
    exact Grow.inv_bounded (h.2.1.trans v)
  have t:Grow 2 (std u:Hy ℝ) 1:=EmbedStd.bounded u
  have e:AlmostEq 2 ((Pas.ticks (std u*hsqrt s.a):Hy ℝ)*Pas.tick) (std u*hsqrt s.a):=by
    have x:=t.mul q
    rw [one_mul] at x
    have y:=(Pas.ticks36 _ x.weaken).1
    intro r
    exact y (r.weaken.trans (Grow.of_abs_le (abs_abs _).ge))
  rw [div_eq_mul_inv]
  simpa [mul_assoc,p] using e.mul_right l
end
namespace Cab
variable (F: Cab z)
def rod (s: Slot) (j: (fixed ℤ)) := F.torch.mast s (iconst _ j)
theorem legal_rod: Legal F.rod:= by
  refine legal_fun fun _ _ a=>plot_fun fun I r _ j=>?_
  have s:=a.reindex r
  apply (((Pas.Dial.legal_fire.map (legal_auto z.Spect I)).app (z.main.legal_X.map s)).app (F.torch.legal_mast.map s)).app
  unfold iconst
  exact plot_read _ _ _ (plot_push _ _ (legal_auto _ _) j)
theorem rod_zero {s} (h: z.main.Live s) : F.rod s 0 = 1:= by
  unfold rod
  rw [show iconst z.Spect (0:fixed ℤ)=0 by apply arr_ext;intro i;rw [iconst_apply,Arr.zero_apply]]
  exact (F.torch.trio h).mast_zero
def frame (s: Slot) (u: ℝ) (p: Param) :=
  F.rod s (aim s u) • F.orbit s (std (p.shear (-u)))
theorem frame_zero {s} (h: z.main.Live s) (p: Param) :
    F.frame s 0 p = F.orbit s (std p) := by
  rw [frame,aim_zero,F.rod_zero h,one_smul,neg_zero,p.shear_zero]
theorem frame_self {s} (h: z.main.Live s) (p: Param) :
    F.frame s p.θ p = F.rod s (aim s p.θ) • F.lamp s (std p) := by
  have q:HParam.θ (std (p.shear (-p.θ)))=0:=by
    refine (Pin27.mapStd Param.θ _).trans ?_
    simp [Param.shear]
  rw [frame,F.orbit_zero h q,show std (p.shear (-p.θ))=HParam.shear (std p) (std (-p.θ)) from
    (Pin27.mapStd₂ Param.shear p (-p.θ)).symm,F.lamp_shear]
structure Gauges: Prop where
  needle {s} : Needle s → ∀ (u: ℝ) (p: Param) (e: ℝ),0 < e →
    Gauge (z.torque.body s 0) (F.orbit s (std p)).unitPt (F.frame s u p).unitPt e e
  limp {s} : Limp s → ∃ c: ℝ → ℝ,∀ (p: Param) (e: ℝ),0 < e →
    Gauge (z.torque.body s 0) (F.lamp s (std p)).unitPt (F.orbit s (std p)).unitPt
      e (c (Param.J z.rankR p) / e)
end Cab
end OAI.NumberTheory.RankCircuits.Assembly
end
end
-- OAI.NumberTheory.RankCircuits.Assembly.Sheet
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open Filter Real
open NSA Growth
open scoped Topology
open Param St
variable {g: Scale} {A: Arena g} {V: A.Obj}
variable {r: ℝ} {W: Param → V.Pt}
def Short (r: ℝ) (W: Param → V.Pt) : Prop :=
  ∀ p q, AlmostLE 2 ((W p).d (W q)) (g.ofReal (ρ r p q))
def Sheet (r: ℝ) (W: Param → V.Pt) : Prop :=
  ∀ p q,HasSt ((W p).d (W q)) (ρ r p q)
def Slip (W: Param → V.Pt) : Prop :=
  ∀ p q k, AlmostEq 2 ((W (p.shear k)).d (W (q.shear k))) ((W p).d (W q))
theorem Sheet.short (s: Sheet r W) : Short r W :=
  fun p q => AlmostEq.le (s p q)
theorem Sheet.slip (s: Sheet r W) : Slip W:= by
  intro p q k
  apply ((s _ _).eq (s _ _)).mp
  simp
private lemma bound14 {x y:g.R} (p:0≤x) (h:x≤y) (m:Grow 2 y 1):Grow 2 x 1:=
  (Grow.of_abs_le ((abs_of_nonneg p).le.trans (h.trans (le_abs_self _)))).trans m
private lemma pow14 {x:g.R} (m:Grow 2 x 1):Grow 2 (x^2) 1:=by simpa using m.pow 2
private lemma mul14 {x y:g.R} (m:Grow 2 x 1) (n:Grow 2 y 1):Grow 2 (x*y) 1:=by simpa using m.mul n
namespace Short
theorem finite (s: Short r W) (p q) : Grow 2 ((W p).d (W q)) 1:= by
  have h:Much 2 (max ((W p).d (W q)-g.ofReal (ρ r p q)) 0) 1:=s p q
  exact bound14 ((W p).d_nonneg _) (sub_le_iff_le_add.mp (le_max_left ..))
    (h.grow.add (HasSt.ofReal g _).bdd)
theorem le (s: Short r W) (p q) : sts ((W p).d (W q)) ≤ ρ r p q:= by
  apply ((has_sts (s.finite p q)).le (HasSt.ofReal g _)).mpr
  exact s p q
theorem nonneg (s: Short r W) (p q) : 0 ≤ sts ((W p).d (W q)) := by
  apply (HasSt.zero.le (has_sts (s.finite p q))).mpr
  exact AlmostLE.of_le ((W p).d_nonneg _)
theorem eq_iff (s: Short r W) (hr: 0 < r) (p q) :
    sts ((W p).d (W q)) ^ 2 = dsq r p q ↔ HasSt ((W p).d (W q)) (ρ r p q) := by
  rw [← sq_ρ hr,sq_eq_sq₀ (s.nonneg p q) (ρ_nonneg ..)]
  rw [(has_sts (s.finite p q)).eq (HasSt.ofReal g _)]
  rfl
theorem shadow (s: Short r W) (hr: 0 < r) (h: Slip W) :
    Shadow r (fun p q => sts ((W p).d (W q))) where
  hr:= hr
  nonneg:= s.nonneg
  symm p q:= by rw [(W p).d_comm]
  tri p q t:= by
    apply ((has_sts (s.finite p t)).le ((has_sts (s.finite p q)).add (has_sts (s.finite q t)))).mpr
    exact AlmostLE.of_le ((W p).d_triangle _ _)
  le p q:=by rw [← sq_ρ hr];exact pow_le_pow_left₀ (s.nonneg p q) (s.le p q) _
  shift p q k:= by
    apply ((has_sts (s.finite (p.shear k) (q.shear k))).eq (has_sts (s.finite p q))).mpr
    exact h p q k
  quad p q a b:= by
    have d (p q):= (has_sts (s.finite p q)).pow 2
    apply (((d p q).add (d a b)).le ((((d p a).add (d p b)).add (d q a)).add (d q b))).mpr
    refine AlmostLE.of_le ?_
    have v:=(W p).d_quad (W a) (W b) (W q)
    rw [(W a).d_comm (W q),(W b).d_comm (W q)] at v
    linarith only [v,sq_nonneg ((W p).d (W a) - (W q).d (W b))]
theorem null (s: Short r W) (hr: 0 < r) (h: Slip W)
    (e: ∀ p q: Param,(∀ t,J r (p.chord q t) = J r p) →
      HasSt ((W p).d (W q)) (ρ r p q)) : Sheet r W:= by
  intro p q
  rw [← s.eq_iff hr]
  exact (s.shadow hr h).exhaust_null (fun _ _ k => (s.eq_iff hr ..).mpr (e _ _ k)) p q
theorem cone (s: Short r W) (hr: 0 < r) (h: Slip W)
    (l: ∀ p q,J r p * exp (-√(b r) * sts ((W p).d (W q))) ≤ J r q)
    (e: ∀ p q: Param,p.θ = q.θ → HasSt ((W p).d (W q)) (ρ r p q)) :
    Sheet r W:= by
  intro p q
  rw [← s.eq_iff hr]
  exact (s.shadow hr h).exhaust_cone l (fun _ _ k => (s.eq_iff hr ..).mpr (e _ _ k)) p q
theorem uitail (s: Short r W) (e: ∀ p q: Param,p.θ = q.θ → (W p).UITail (W q))
    (p q) : (W p).UITail (W q) := by
  intro b hb hb'
  apply tiny_of_le_real
  intro a ha
  obtain ⟨t,ht,h⟩ := detour r p (q.θ-p.θ) ha
  let u:= t.shear (q.θ-p.θ)
  have hu: u.θ = q.θ:= by simp [u,shear]; linarith
  have k:= (W p).tail_triangle (W t) (W q) (-(b/2)) (-(b/2))
  rw [show -(b/2)+-(b/2)=-b by ring] at k
  have j:= (W t).tail_triangle (W u) (W q) 0 (-(b/2))
  rw [zero_add] at j
  have l:= lt_of_le_of_lt (s.le t u) h
  have x:=((has_sts (s.finite t u)).lt (HasSt.ofReal g a)).mp l
  change _ ≤ g.ofReal a
  have p₀: 0 ≤ b/2:= by positivity
  have p₁:Much 2 1 (b/2):=by
    intro z;apply hb'
    simpa only [add_halves] using z.add z
  rw [abs_of_nonneg (Arena.Pt.tail_nonneg ..)]
  apply le_of_not_gt
  intro r
  apply x
  have e₁:=e p t ht p₀ p₁
  have e₂:=e u q hu p₀ p₁
  apply Grow.trans_much _ (e₁.add e₂)
  apply Grow.of_abs_le
  rw [abs_of_nonneg (le_max_right ..)]
  exact max_le (by linarith only [k,j,r,(W t).tail_le_d (W u),le_abs_self ((W p).tail (W t) (-(b/2))+(W u).tail (W q) (-(b/2)))]) (abs_nonneg _)
theorem ui (s: Short r W) (e: ∀ p q: Param,p.θ = q.θ → (W p).UI (W q))
    (p q) : (W p).UI (W q) :=
  ⟨s.uitail (fun _ _ h => (e _ _ h).pos) p q,s.uitail (fun _ _ h => (e _ _ h).pos) q p⟩
theorem finite_tail (s: Short r W) (m: Grow 2 (V.mass) 1) (p q) (u: ℝ) :
    Grow 2 ((W p).tail (W q) (g.ofReal u)) 1:= by
  have h: (W p).tail (W q) (g.ofReal u)^2 ≤
      2 * ((W p).d (W q)^2 + g.ofReal u ^2 * V.mass) := by
    let j:=(W p).joint (W q)
    apply j.stat_le (j.stat_tail _ j.rep_X j.rep_Y)
      (j.stat_mul 2 (j.stat_add (j.stat_d j.rep_X j.rep_Y) (j.stat_mul _ j.stat_mass)))
    apply j.of_all
    intro x y
    rw [mul_one]
    rcases le_total (x-y+g.ofReal u) 0 with l|l
    · rw [max_eq_right l,zero_pow (by decide:2≠0)];positivity
    rw [max_eq_left l];linarith [sq_nonneg (x-y-g.ofReal u)]
  have w:=mul14 (show Grow 2 (2:g.R) 1 from (HasSt.ofNat 2).bdd) ((pow14 (s.finite p q)).add
    (mul14 (pow14 (HasSt.ofReal g u).bdd) m))
  exact bound14 (Arena.Pt.tail_nonneg ..) (by linarith only [h,sq_nonneg ((W p).tail (W q) (g.ofReal u)),sq_nonneg ((W p).tail (W q) (g.ofReal u)-1)])
    (w.add (Grow.refl 1))
end Short
def TailSlip (W: Param → V.Pt) : Prop :=
  ∀ p q k (u: ℝ), AlmostEq 2 ((W (p.shear k)).tail (W (q.shear k)) (g.ofReal u)) ((W p).tail (W q) (g.ofReal u))
namespace Sheet
theorem chord (s: Sheet r W) (p q) {t: ℝ} (ht: 0 ≤ t) (ht' : t ≤ 1) :
    Much 2 (((W p).seg (W q) (g.ofReal t)).d (W (p.chord q t))) 1:= by
  have e: (1-t) * ρ r p (p.chord q t)^2 + t * ρ r q (p.chord q t)^2
      - t*(1-t)*ρ r p q^2 = 0:= by
    have a:= ρ_chord r p q 0 t
    have b:= ρ_chord r p q 1 t
    rw [chord_zero] at a; rw [chord_one] at b
    rw [a,b,mul_pow,mul_pow,sq_abs,sq_abs]
    ring
  have v:=HasSt.ofReal g t
  have l:0≤g.ofReal t:=by rw [←St.cast_zero g];exact (EmbedStd.le (K:=g.R) 0 t).mpr ht
  have w:g.ofReal t≤1:=by rw [←St.cast_one g];exact (EmbedStd.le (K:=g.R) t 1).mpr ht'
  have z:=(((HasSt.one.sub v).mul ((s p (p.chord q t)).pow 2)).add
    (v.mul ((s q (p.chord q t)).pow 2))).sub ((v.mul (HasSt.one.sub v)).mul ((s p q).pow 2))
  rw [e,HasSt,EmbedStd.zero] at z
  apply D37.sq
  unfold OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq at z
  rw [sub_zero] at z
  apply Grow.trans_much _ z
  apply Grow.of_abs_le
  rw [abs_of_nonneg (sq_nonneg _)]
  exact ((W p).d_seg_sq (W q) (W (p.chord q t)) l w).trans (le_abs_self _)
private theorem seg_tail (X Y: V.Pt) {t: g.R} (ht: 0 ≤ t) (ht' : t ≤ 1) (u: g.R) :
    X.tail (X.seg Y t) (t*u) = t * X.tail Y u:= by
  apply (sq_eq_sq₀ (X.tail_nonneg ..) (mul_nonneg ht (X.tail_nonneg ..))).mp
  rw [mul_pow]
  let j:=X.joint Y
  apply j.stat_eq (j.stat_tail _ j.rep_X (j.rep_seg _ j.rep_X j.rep_Y))
    (j.stat_mul _ (j.stat_tail _ j.rep_X j.rep_Y))
  apply j.of_all
  intro x y
  rw [max_eq_left ht,min_eq_left ht',← mul_pow,
    show x-((1-t)*x+t*y)+t*u=t*(x-y+u) by ring,mul_max_of_nonneg _ _ ht,mul_zero]
theorem profile (s: Sheet r W) (h: TailSlip W) (m: Grow 2 (V.mass) 1) :
    Profile r (fun p q u => sts ((W p).tail (W q) (g.ofReal u))) where
  shear p q k u:= by
    apply ((has_sts (s.short.finite_tail m _ _ _)).eq (has_sts (s.short.finite_tail m p q u))).mpr
    exact h p q k u
  lip p q a b u:= by
    apply (((has_sts (s.short.finite_tail m p q u)).sub (has_sts (s.short.finite_tail m a b u))).abs.le
      ((s p a).add (s q b))).mpr
    exact AlmostLE.of_le ((W p).abs_tail_sub _ _ _ _)
  stretch p q t ht u:= by
    let b:= p.chord q t
    have e: p.chord b t⁻¹ = q:= by
      have:= chord_chord p q 0 t (t⁻¹)
      rwa [chord_zero,show (1-t⁻¹)*0 + t⁻¹*t = 1 by rw [mul_zero,zero_add,inv_mul_cancel₀ (zero_lt_one.trans_le ht).ne'],chord_one] at this
    change sts ((W p).tail (W b) _) = _
    apply ((has_sts (s.short.finite_tail m p b (t*u))).eq
      ((HasSt.ofReal g t).mul (has_sts (s.short.finite_tail m p q u)))).mpr
    rw [St.cast_mul]
    have d:=s.chord p b (t:=t⁻¹) (inv_nonneg.mpr (zero_le_one.trans ht)) (inv_le_one_of_one_le₀ ht)
    rw [e,St.cast_inv] at d
    have h₁:1≤g.ofReal t:=by rw [←St.cast_one g];exact (EmbedStd.le (K:=g.R) 1 t).mpr ht
    have h₂:0<g.ofReal t:=zero_lt_one.trans_le h₁
    have f:= seg_tail (W p) (W b) (t:=(g.ofReal t)⁻¹)
      (inv_pos.mpr h₂).le (inv_le_one_of_one_le₀ h₁) (g.ofReal t*g.ofReal u)
    rw [inv_mul_cancel_left₀ h₂.ne'] at f
    have k:= (W p).abs_tail_sub ((W p).seg (W b) (g.ofReal t)⁻¹) (W p) (W q) (g.ofReal u)
    rw [Arena.Pt.d_self] at k
    have l: (W p).tail (W b) (g.ofReal t*g.ofReal u) = g.ofReal t *
        (W p).tail ((W p).seg (W b) (g.ofReal t)⁻¹) (g.ofReal u) := by rw [f,mul_inv_cancel_left₀ h₂.ne']
    rw [l]
    refine AlmostEq.mul_left ?_ (HasSt.ofReal g t).bdd
    rw [zero_add] at k
    exact Grow.trans_much (Grow.of_abs_le (k.trans (le_abs_self _))) d
theorem shear_law (s: Sheet r W) (h: TailSlip W) (m: Grow 2 (V.mass) 1) {k: ℝ} (hk: k ≠ 0)
    (p: Param) :
    ∃ w > (0:ℝ),dsq r p (p.shear k) = 2*w^2 ∧
    ∀ u: ℝ, AlmostEq 2 ((W p).tail (W (p.shear k)) (g.ofReal (w*u))) (g.ofReal w * (W (y 0)).tail (W diagTest) (g.ofReal u)) := by
  obtain ⟨w,hw,e,j⟩ := (s.profile h m).angular (p:=p) (q:=p.shear k)
    (by simp [shear]; exact hk) rfl (by simp [shear,row,SPD.logdet_hv])
  refine ⟨w,hw,e,fun u => ?_⟩
  exact ((has_sts (s.short.finite_tail m p (p.shear k) (w*u))).eq
    ((HasSt.ofReal g w).mul (has_sts (s.short.finite_tail m (y 0) diagTest u)))).mp (j u)
end Sheet
theorem TailSlip.slip (h: TailSlip W) (s: Short r W) : Slip W:= by
  intro p q k
  have a:= h p q k 0
  have b:= h q p k 0
  rw [St.cast_zero] at a b
  have e (X Y: V.Pt) : X.d Y ^ 2 = X.tail Y 0 ^ 2 + Y.tail X 0 ^ 2:= by
    let j:=X.joint Y
    apply j.stat_eq (j.stat_d j.rep_X j.rep_Y)
      (j.stat_add (j.stat_tail 0 j.rep_X j.rep_Y) (j.stat_tail 0 j.rep_Y j.rep_X))
    apply j.of_all
    intro x y
    simp only [add_zero]
    rcases le_total x y with l|l
    · rw [max_eq_right (sub_nonpos.mpr l),max_eq_left (sub_nonneg.mpr l)];ring
    rw [max_eq_left (sub_nonneg.mpr l),max_eq_right (sub_nonpos.mpr l)];ring
  have f: AlmostEq 2 ((W (p.shear k)).d (W (q.shear k)) ^ 2) ((W p).d (W q) ^ 2) := by
    rw [e,e]
    have t (p q):Grow 2 ((W p).tail (W q) 0) 1:=
      bound14 (Arena.Pt.tail_nonneg ..) ((W p).tail_le_d _) (s.finite p q)
    exact (a.pow (t _ _) 2).add (b.pow (t _ _) 2)
  apply ((has_sts (s.finite (p.shear k) (q.shear k))).eq (has_sts (s.finite p q))).mp
  apply (sq_eq_sq₀ (s.nonneg _ _) (s.nonneg _ _)).mp
  exact (((has_sts (s.finite (p.shear k) (q.shear k))).pow 2).eq
    ((has_sts (s.finite p q)).pow 2)).mpr f
end OAI.NumberTheory.RankCircuits.Assembly
end
end
-- OAI.NumberTheory.RankCircuits.Assembly.Tilt
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth HX HX.Obj Square
namespace Assembly
open Square Curve
variable {G: Scale} {κC: HX.Sig G} {C: HX G κC} {κH: HX.Sig G} {H: HX G κH} {t: Roof G} {w: Curve C H t}
  {V: C.Obj} {V' : HPrime → H.Obj}
structure Normal (w: Curve C H t) (V: C.Obj) : Prop where
  floor: Grow (G.res t.r.v) (1) (V.volumeUnit)
  unit: V.volumeUnit = V.dim
structure Quiet (a: w.Bundle V V') : Prop extends Normal w V where
  vol: Much 2 (a.vol / V.volumeUnit) 1
abbrev view (u: V.Aut) := V.unitView.act u
lemma view_symm (u: V.Aut) : view u.symm = (view u).symm :=
  Arena.Obj.move_symm (V:=V.unitView) (W:=V.unitView) u rfl
lemma view_gap (u: V.Aut) (P Q: V.unitView.Pt) (r) :
    (view u P).gap (view u Q) r = P.gap Q r:= by
  simp [Arena.Pt.gap,Arena.Pt.oweCut]
structure Exchange.Good (a: w.Bundle V V') (u: V.Aut) (k: (fixed ℝ)) (fee: G.R)
    (X Y X' Y' : V.Flag) : Prop where
  left: X'.Nudged X k
  right: Y'.Nudged Y k
  x: Much 2 (X'.unitPt.d (X.unitPt.grab ((view u).symm Y.unitPt) (G.res k))) 1
  y: Much 2 (Y'.unitPt.d (Y.unitPt.grab (view u X.unitPt) (G.res k))) 1
  price: AlmostLE 2 (a.height X' + a.height Y') (a.height X + a.height Y + fee)
def Steers (a: w.Bundle V V') (P Q: V.unitView.Pt) (k miss charge: ℝ) :=
  ∃ u: V.Aut,
    Capped ((view u P).gap Q (2 * G.ofReal k)) miss ∧
    ∀ X Y: V.Flag,X.Fits t.r → Y.Fits t.r → ∃ X' Y',
      Exchange.Good a u (std k) (2 * G.ofReal k * G.ofReal charge) X Y X' Y'
variable {a: w.Bundle V V'} {P Q: V.unitView.Pt} {miss charge: ℝ}
lemma Steers.symm {k} (h: Steers a P Q k miss charge) : Steers a Q P k miss charge:= by
  obtain ⟨u,c,f⟩ := h
  refine ⟨u.symm,?_,?_⟩
  ·
    rwa [Arena.Pt.gap_comm,← view_gap u,view_symm,Arena.Obj.Iso.apply_symm]
  intro X Y x y
  obtain ⟨S,T,g⟩ := f Y X y x
  exact ⟨_,_,g.right,g.left,by rw [view_symm,Arena.Obj.Iso.symm_symm]; exact g.y,
    by rw [view_symm]; exact g.x,by simpa only [add_comm] using g.price⟩
lemma view_unitPt (u: V.Aut) (X: V.Flag) :
    view u X.unitPt = (u.move X).unitPt :=
  Arena.Obj.move_project (V:=V.unitView) (W:=V.unitView) u rfl X.fits_same
namespace Exchange
private theorem nudge_close (u: V.Aut) (X Y X' : V.Flag)
    {k} (p: 0 < k) (f: Grow 2 (k) 1) (m: G.Mod k)
    (n: X'.Nudged X k)
    (d: Much 2 (X'.nd₁ (X.shift (-k) m.neg ⊔ u.move Y ⊓ X.shift k m)) 1) :
    Much 2 (X'.unitPt.d (X.unitPt.grab (view u Y.unitPt) (G.res k))) 1:= by
  have n' : (X.shift (-k) m.neg ⊔ u.move Y ⊓ X.shift k m).Nudged X k :=
    Flag.Nudged.of_bracket (mk:=m) le_sup_left
      (sup_le (Flag.shift_mono le_rfl (by linarith only [p])) inf_le_right)
  have h:= ((n.close f).trans (n'.symm.close f)).tiny_nd d
  rwa [Flag.nd,Flag.unitPt_sup,Flag.unitPt_inf,Flag.unitPt_shift,Flag.unitPt_shift,
    Scale.res_neg,← view_unitPt] at h
theorem good [C.Compact] [w.Graded]
    (q: Quiet a)
    {Z: (Obj.prod V V).Flag} (u: V.Aut) (z: Z.Within 0 1)
    (zd: Much 2 (Z.d₁ u.graph.flag / V.volumeUnit) 1)
    {fee: G.R} (zf: AlmostLE 2 (-(Square.Curve.Bundle.prod a a).dg Z / V.volumeUnit) (fee))
    {X Y: V.Flag} (x: X.Fits t.r) (y: Y.Fits t.r)
    {k: (fixed ℝ)} (p: 0 < k) (f: Grow 2 (k) 1) (m: G.Mod k) :
    Good a u k (2*G.res k*fee) X Y (fst X Y Z k m) (snd X Y Z k m) := by
  obtain ⟨l,r⟩ := radius (mk:=m) X Y p.le z
  have b:= div_le_div_of_nonneg_right (approx (mk:=m) (Z:=Z) X Y u p)
    V.volumeUnit_pos.le
  rw [add_div,← Flag.nd₁_eq,← Flag.nd₁_eq,mul_div_assoc] at b
  have km:Grow 2 (G.res k) 1:=by
    have e:=B35.resMod (bot_le:(⊥:Scale)≤G) (show (⊥:Scale).Mod k from by rwa [Scale.Mod,Scale.v_bot])
    rw [Scale.Mod,Scale.v_bot] at e
    rwa [RTrop.grow,Scale.R.val_ofNat,Scale.R.val_one]
  have n:Much 2 (2*G.res k*(Z.d₁ u.graph.flag/V.volumeUnit)) 1:=by
    rw [mul_comm]
    exact zd.mul_bounded (by simpa only [two_mul] using km.add km)
  refine ⟨l,r,?_,?_,?_⟩
  · rw [← view_symm]
    apply nudge_close _ _ _ _ p f m l
    refine Grow.trans_much (Grow.of_abs_le ?_) n
    rw [abs_of_nonneg (Flag.nd₁_nonneg ..)]
    exact ((le_add_of_nonneg_right (Flag.nd₁_nonneg ..)).trans b).trans (le_abs_self _)
  · apply nudge_close _ _ _ _ p f m r
    refine Grow.trans_much (Grow.of_abs_le ?_) n
    rw [abs_of_nonneg (Flag.nd₁_nonneg ..)]
    exact ((le_add_of_nonneg_left (Flag.nd₁_nonneg ..)).trans b).trans (le_abs_self _)
  have g:= t.gaps
  have i:= a.dg_exchange a (x.up g.2.1.le) (y.up g.2.1.le)
    (z.fits t.h.mod_zero t.h.mod_one) p.le (Grow.change f (B35.twoMod t.h))
  have md:Grow (G.res t.h.v) 1 V.volumeUnit:=
    Grow.change q.floor (D37.grow g.2.2.le (B35.resMod g.2.2.le (Scale.le_def.mp g.2.1.le)))
  have j:=i.mul_right_nonneg (inv_pos.mpr V.volumeUnit_pos).le md.inv_bounded
  have v:= q.vol
  have kn:0≤G.res k:=B35.nonneg m p.le
  simp only [Bundle.height,div_eq_mul_inv] at v zf ⊢
  have e:= zf.mul_left_nonneg kn km
  have vp:Much 2 (G.res k * (a.vol * V.volumeUnit⁻¹)) 1:=by rw [mul_comm];exact v.mul_bounded km
  have d:AlmostLE 2 (G.res k * (a.vol * V.volumeUnit⁻¹)) 0:=by
    apply AlmostEq.le
    change Much 2 (_-0) 1
    rwa [sub_zero]
  have down {g x y:G.R} (h:AlmostLE g x y):AlmostLE 2 x y:=fun r=>h r.weaken
  have j2:=down j
  exact almost_shift j2 ((e.add d).add (e.add d)) (by ring)
end Exchange
theorem Gauge.steers [C.Compact] [w.Graded]
    (h: Gauge a P Q miss charge) (q: Quiet a)
    {k: ℝ} (pk: 0 < k) : Steers a P Q k miss charge:= by
  obtain ⟨u,Z,c,z,d,f⟩ := h (2*k) (by positivity)
  rw [St.cast_mul,St.cast_ofNat] at c
  refine ⟨u,c,fun X Y x y => ?_⟩
  have p:0<(std k:Hy ℝ):=by
    rw [←show std (0:ℝ)=(0:Hy ℝ) from rfl]
    exact (EmbedStd.lt (K:=Hy ℝ) 0 k).mpr pk
  rw [← Scale.res_std k]
  exact ⟨_,_,Exchange.good q u z d f x y p (EmbedStd.bounded _) (G.ofReal k).mod⟩
end Assembly
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.RankCircuits.Echo.Exposure
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
namespace Aperture
variable (r: Aperture) (z: Station) (s: Slot)
def plate (F: (z.V r.w).Flag) : (r.chamber z).Flag :=
  (r.panel_surj z).push ((z.sec r.w).dy r.p F)
def plateCut (U: (z.V r.w).Sub) :=
  (r.panel z).image ((z.sec r.w).red r.p U)
open Classical in
def φ (F: (z.X s).Flag) : (r.chamber z).Flag :=
  if h: r.Fits z s then h.shutter_surj.push (z.dyHome s r.p .canon F) else 0
def φCut (U: (z.X s).Sub) :=
  (r.shutter z s).image (z.paint s r.p .canon U)
set_option maxHeartbeats 620000 in
set_option synthInstance.maxSize 2048 in
theorem legal_plate: Legal (fun r => plate r z):=by
  refine legal_fun fun _ R x=>plot_fun fun _ s _ f=>?_
  have v:=x.reindex s
  have w:=legal_w.map v
  have p:=legal_p.map v
  have l:=z.legal_Vy.map w
  have d:=((((Curve.Bundle.legal_dy (W:=z.curve)).map (z.legal_V.map w)).app l).app (z.legal_sec.map w)).app
    (plot_proof (fun _=>(inferInstance:z.curve.Sound)))
  exact ((((Hom.Surjective.legal_push.map (l.app p)).app ((legal_chamber z).map v)).app
    ((legal_panel z).map v)).app (plot_proof fun i=>(R (s i)).panel_surj z)).app ((d.app p).app f)
set_option maxHeartbeats 620000 in
set_option synthInstance.maxSize 2048 in
theorem legal_plateCut: Legal (fun r => plateCut r z):=by
  refine legal_fun fun _ _ x=>plot_fun fun _ r _ f=>?_
  have v:=x.reindex r
  have w:=legal_w.map v
  have p:=legal_p.map v
  have l:=z.legal_Vy.map w
  have d:=(((Curve.Bundle.legal_red (W:=z.curve)).map (z.legal_V.map w)).app l).app (z.legal_sec.map w)
  exact (((Hom.legal_image.map (l.app p)).app ((legal_chamber z).map v)).app
    ((legal_panel z).map v)).app ((d.app p).app f)
set_option maxHeartbeats 620000 in
set_option synthInstance.maxSize 2048 in
theorem legal_φ: Legal (fun r => φ r z):=by
  classical
  refine legal_fun fun _ _ x=>plot_fun fun _ u _ b=>plot_fun fun I r _ f=>?_
  have v:=(x.reindex u).reindex r
  have p:=legal_p.map v
  have k:=b.reindex r
  have m:=legal_auto Mode.canon I
  have y:=((z.legal_Y.map k).app p).app m
  have c:=(legal_chamber z).map v
  have d:=(((z.legal_dyHome.map k).app p).app m).app f
  have j:=((legal_shutter (z:=z)).map v).app k
  unfold φ
  refine plot_dite (((legal_Fits z).map v).app k) (plot_fun fun _ t h _=>?_)
    (plot_fun fun _ t _ _=>Obj.Flag.legal_zero.map (c.reindex t))
  exact ((((Hom.Surjective.legal_push.map (y.reindex t)).app (c.reindex t)).app
    (j.reindex t)).app (plot_proof fun i=>(h i).shutter_surj)).app (d.reindex t)
set_option maxHeartbeats 620000 in
set_option synthInstance.maxSize 2048 in
private lemma pc14:Legal (fun r=>φCut r z):=by
  refine legal_fun fun _ _ x=>plot_fun fun _ u _ k=>plot_fun fun I r _ f=>?_
  have v:=(x.reindex u).reindex r
  have p:=legal_p.map v
  have m:=legal_auto Mode.canon I
  have y:=((z.legal_Y.map (k.reindex r)).app p).app m
  have d:=(((z.legal_paint.map (k.reindex r)).app p).app m).app f
  have j:=((legal_shutter (z:=z)).map v).app (k.reindex r)
  exact (((Hom.legal_image.map y).app ((legal_chamber z).map v)).app j).app d
theorem legal_φCut: Legal (fun r => φCut r z):=
  pc14 z
variable {r z s}
theorem OK.cut_plate (h: r.OK z) (F t) :
    (r.plate z F).cut t = r.plateCut z (F.cut t) := by
  rw [plate,Hom.Surjective.cut_push,(z.sec r.w).cut_dy h.has,plateCut]
theorem Fits.cut_φ (h: r.Fits z s) (F t) :
    (r.φ z s F).cut t = r.φCut z s (F.cut t) := by
  rw [φ,dite_eq_left h,Hom.Surjective.cut_push,z.cut_dyHome _ h.ok.has,φCut]
def OK.plateMap (h: r.OK z) : CutMap (z.V r.w) (r.chamber z) :=
  (r.panel_surj z).cutMap.comp ((z.sec r.w).dye h.has)
def Fits.φMap (h: r.Fits z s) : CutMap (z.X s) (r.chamber z) :=
  h.shutter_surj.cutMap.comp ((z.home s .canon).dye h.ok.has)
theorem OK.legal_plateMap: Legal (fun r (h: OK r z) => h.plateMap) := by
  exact legal_fun fun _ _ x=>plot_fun fun _ r _ _=>(legal_plateCut z).map (x.reindex r)
theorem Fits.legal_φMap: Legal (fun r s (h: Fits r z s) => h.φMap) := by
  exact legal_fun fun _ _ x=>plot_fun fun _ r _ y=>plot_fun fun _ t _ _=>((pc14 z).map ((x.reindex r).reindex t)).app (y.reindex t)
theorem OK.plate_eq (h: r.OK z) : r.plate z = h.plateMap.map:= by
  funext F; apply Obj.Flag.ext;intro t; exact h.cut_plate F t
theorem Fits.φ_eq (h: r.Fits z s) : r.φ z s = h.φMap.map:= by
  funext F; apply Obj.Flag.ext;intro t; exact h.cut_φ F t
variable {w h: (fixed ℝ)}
theorem CanTrim.trim_φCut (t: r.CanTrim z w h) (f: r.Fits z s) (U) :
    (r.trim z w h).image (r.φCut z s U) = (r.crop w h).φCut z s U:= by
  rw [φCut,φCut,←Hom.image_comp,t.trim_shutter f]
theorem CanTrim.trim_φ (t: r.CanTrim z w h) (f: r.Fits z s) (F) :
    t.trim_surj.push (r.φ z s F) = (r.crop w h).φ z s F:= by
  apply Obj.Flag.ext;intro cut
  rw [Hom.Surjective.cut_push,f.cut_φ,(t.crop_fits f).cut_φ,t.trim_φCut f]
theorem CanTrim.trim_depth_plateCut (t: r.CanTrim z r.w h) (U) :
    (r.trim z r.w h).image (r.plateCut z U) = (r.crop r.w h).plateCut z U:= by
  rw [plateCut,plateCut,←Hom.image_comp,t.trim_depth_panel]
theorem CanTrim.trim_depth_plate (t: r.CanTrim z r.w h) (F) :
    t.trim_surj.push (r.plate z F) = (r.crop r.w h).plate z F:= by
  apply Obj.Flag.ext;intro cut
  rw [Hom.Surjective.cut_push,t.1.cut_plate,t.crop_ok.cut_plate,t.trim_depth_plateCut]
variable {a: z.G.R}
namespace OK
variable (u: r.OK z) (ha: r.depth z ≤ a)
include u ha
def panelBar (_u: r.OK z) (ha: r.depth z ≤ a) :
    Hom ((z.Vy r.w r.p).bar a) (r.chamber z) :=
  (r.panel z).barDesc ((Obj.rollIm_anti _ ha).trans (r.panel_roll z))
omit u ha in
set_option maxHeartbeats 620000 in
set_option synthInstance.maxSize 2048 in
theorem legal_panelBar: Legal (fun r  (u: OK r z) a ha => u.panelBar (a:= a) ha) := by
  refine legal_fun fun _ _ x=>plot_fun fun _ r _ _=>plot_fun fun _ t _ y=>plot_fun fun _ v _ _=>?_
  have m:=((x.reindex r).reindex t).reindex v
  have w:=(z.legal_Vy.map (legal_w.map m)).app (legal_p.map m)
  exact ((((Hom.legal_barDesc.map w).app ((legal_chamber z).map m)).app (y.reindex v)).app
    ((legal_panel z).map m)).app (plot_proof _)
theorem panelBar_toBar :
    (u.panelBar ha).comp ((z.Vy r.w r.p).toBar a) = r.panel z:= by
  apply Hom.ext;intro x; simp [panelBar]
theorem panelBar_surj: (u.panelBar ha).Surjective:= by
  apply epi_outer (f:= (z.Vy r.w r.p).toBar a)
  rw [u.panelBar_toBar ha]
  exact r.panel_surj z
end OK
namespace Fits
variable (u: r.Fits z s) (ha: r.depth z ≤ a)
include u ha
def shutterBar (u: r.Fits z s) (ha: r.depth z ≤ a) :
    Hom ((z.Y s r.p .canon).bar a) (r.chamber z) :=
  (r.shutter z s).barDesc ((Obj.rollIm_anti _ ha).trans u.shutter_roll)
omit u ha in
set_option maxHeartbeats 620000 in
set_option synthInstance.maxSize 2048 in
theorem legal_shutterBar: Legal (fun r s (u: Fits r z s) a ha => u.shutterBar (a:= a) ha) := by
  refine legal_fun fun _ _ x=>plot_fun fun _ e _ k=>plot_fun fun _ r _ _=>plot_fun fun _ t _ y=>plot_fun fun I v _ _=>?_
  have m:=(((x.reindex e).reindex r).reindex t).reindex v
  have l:=((k.reindex r).reindex t).reindex v
  have w:=((z.legal_Y.map l).app (legal_p.map m)).app (legal_auto Mode.canon I)
  exact ((((Hom.legal_barDesc.map w).app ((legal_chamber z).map m)).app (y.reindex v)).app
    (((legal_shutter (z:=z)).map m).app l)).app (plot_proof _)
theorem shutterBar_toBar :
    (u.shutterBar ha).comp ((z.Y s r.p .canon).toBar a) = r.shutter z s:= by
  apply Hom.ext;intro x; simp [shutterBar]
theorem shutterBar_surj: (u.shutterBar ha).Surjective:= by
  apply epi_outer (f:= (z.Y s r.p .canon).toBar a)
  rw [u.shutterBar_toBar ha]
  exact u.shutter_surj
end Fits
namespace OK
variable (u: r.OK z)
theorem panelBar_image (ha: r.depth z ≤ a) (U) :
    (u.panelBar ha).image ((z.sec r.w).barRed r.p a U) = r.plateCut z U:= by
  rw [Curve.Bundle.barRed,←Hom.image_comp,u.panelBar_toBar]
  rfl
theorem panelBar_push (ha: r.depth z ≤ a) (F) :
    (u.panelBar_surj ha).push ((z.sec r.w).barDy r.p a F) = r.plate z F:= by
  apply Obj.Flag.ext;intro cut
  rw [Hom.Surjective.cut_push,(z.sec r.w).cut_barDy _ _ u.has,u.cut_plate,u.panelBar_image]
include u
theorem plateCut_leak (U V) :
    (r.plateCut z U).leak (r.plateCut z V) ≤ r.depth z * U.leak V:= by
  rw [←u.panelBar_image le_rfl,←u.panelBar_image le_rfl]
  exact (Hom.leak_image_le ..).trans
    (((z.sec r.w).barDye_homothetic u.has (r.depth_nonneg z) (r.depth_le z)).leak _ _)
theorem plate_over (F G) : (r.plate z F).over (r.plate z G) ≤ r.depth z * F.over G:= by
  rw [Obj.Flag.over_layer,Obj.Flag.over_layer,←Piece.integral_smul]
  apply Piece.integral_le
  intro t
  rw [Obj.Flag.overDensity_val,Piece.smul_val,Obj.Flag.overDensity_val]
  rw [u.cut_plate,u.cut_plate]
  exact u.plateCut_leak _ _
theorem plate_d₁ (F G) : (r.plate z F).d₁ (r.plate z G) ≤ r.depth z * F.d₁ G:= by
  rw [Obj.Flag.d₁,Obj.Flag.d₁,mul_add]
  exact add_le_add (u.plate_over ..) (u.plate_over ..)
end OK
namespace Fits
variable (u: r.Fits z s)
theorem shutterBar_image (ha: r.depth z ≤ a) (U) :
    (u.shutterBar ha).image ((z.home s .canon).barRed r.p a U) = r.φCut z s U:= by
  rw [Curve.Bundle.barRed,←Hom.image_comp,u.shutterBar_toBar]
  rfl
theorem shutterBar_push (ha: r.depth z ≤ a) (F) :
    (u.shutterBar_surj ha).push ((z.home s .canon).barDy r.p a F) = r.φ z s F:= by
  apply Obj.Flag.ext;intro cut
  rw [Hom.Surjective.cut_push,(z.home s .canon).cut_barDy _ _ u.ok.has,u.cut_φ,u.shutterBar_image]
include u
theorem φCut_leak (U V) :
    (r.φCut z s U).leak (r.φCut z s V) ≤ r.depth z * U.leak V:= by
  rw [←u.shutterBar_image le_rfl,←u.shutterBar_image le_rfl]
  exact (Hom.leak_image_le ..).trans
    (((z.home s .canon).barDye_homothetic u.ok.has (r.depth_nonneg z) (r.depth_le z)).leak _ _)
theorem φ_over (F G) : (r.φ z s F).over (r.φ z s G) ≤ r.depth z * F.over G:= by
  rw [Obj.Flag.over_layer,Obj.Flag.over_layer,←Piece.integral_smul]
  apply Piece.integral_le
  intro t
  rw [Obj.Flag.overDensity_val,Piece.smul_val,Obj.Flag.overDensity_val]
  rw [u.cut_φ,u.cut_φ]
  exact u.φCut_leak _ _
theorem φ_d₁ (F G) : (r.φ z s F).d₁ (r.φ z s G) ≤ r.depth z * F.d₁ G:= by
  rw [Obj.Flag.d₁,Obj.Flag.d₁,mul_add]
  exact add_le_add (u.φ_over ..) (u.φ_over ..)
end Fits
end Aperture
end OAI.NumberTheory.RankCircuits.Square
end
end
-- OAI.NumberTheory.RankCircuits.Pas.Cockpit.Depth
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth Square Pas
namespace Square.Station
open Classical
variable (z: Station) {p: HPrime}
open NSA.Pin27 NSA.ShelfModel NF FlightRep Filter
private abbrev D14:=Σ _:(Σ _:Root StationField,Nat.Primes),Type
private abbrev M14 (s:D14):=Box s.1.1.2 s.2 s.1.2
private abbrev B14:=Σ s:Sigma M14,M14 s.1
private abbrev T14:=Σ _:B14,ℕ
private def args14 {p} (A B:z.localMat p) (e:Hy ℕ):=
  push _ (fun _=>ℕ) (fixed ℕ)
    (push _ (fun s:Sigma M14=>M14 s.1) (z.localMat p)
      (push _ M14 (z.localMat p) (push _ (fun _=>Type) (fixed (Type 0)) (env₂ z.k p) z.L) A) B) e
private def dp14 (t:T14):Prop:=
  ∀ v σ i j,‖verticalAt v σ (t.1.1.2 v σ i j-t.1.2 v σ i j)‖≤(t.1.1.1.1.2.val:ℝ)⁻¹^t.2
private def tn14 (t:T14):Prop:=
  ∀ v σ,clipMat (verticalAt v σ) t.2 (t.1.1.2 v σ)=clipMat (verticalAt v σ) t.2 (t.1.2 v σ)
def MatchDepth (e: (fixed ℕ)) (A B: z.localMat p) : Prop :=
  readProp _ dp14 (args14 z A B e)
def MatchTint (e: (fixed ℕ)) (A B: z.localMat p) : Prop :=
  readProp _ tn14 (args14 z A B e)
variable {z} {A B: z.localMat p}
set_option maxHeartbeats 650000 in
lemma matchTint_iff (e) (ha: z.OkLocal A) (hb: z.OkLocal B) :
    z.MatchTint e A B ↔ z.MatchDepth e A B:= by
  obtain ⟨s,K,N,q,X,Y,_,k,n,m,u,v,_,d⟩:=getL z.toParams p A B B
  obtain ⟨r,E,f⟩:=(rep_std s ℕ).exists_rep e
  have w:=models_push _ M14 _ _ A _ X (models_push _ (fun _=>Type) (fixed (Type 0)) _ _ _ N (model₂ k m) n) u
  have o:=models_push _ (fun s:Sigma M14=>M14 s.1) _ _ B _ Y w v
  have g:=models_push _ (fun _=>ℕ) (fixed ℕ) _ _ _ _ (o.reidx r) f
  refine (tr_readProp _ tn14 _ _ g).trans (Iff.trans ?_ (tr_readProp _ dp14 _ _ g).symm)
  apply eventually_congr
  filter_upwards [(ol (k.reidx r) (n.reidx r) (m.reidx r) (u.reidx r)).mp ha,(ol (k.reidx r) (n.reidx r) (m.reidx r) (v.reidx r)).mp hb] with t l h
  exact forall₂_congr fun a b=>clipMat_eq (E t) (w:=verticalAt a b) (l a b) (h a b)
set_option maxHeartbeats 1100000 in
lemma MatchDepth.gain {e} (h: z.MatchDepth e A B) :
    z.OkLocal (z.vertical p (z.powMat p (-(e: (fixed ℤ)))) * (A-B)) := by
  obtain ⟨s,K,N,q,X,Y,_,k,n,m,u,v,_,d⟩:=getL z.toParams p A B B
  obtain ⟨r,E,f⟩:=(rep_std s ℕ).exists_rep e
  have w:=models_push _ M14 _ _ A _ X (models_push _ (fun _=>Type) (fixed (Type 0)) _ _ _ N (model₂ k m) n) u
  have o:=models_push _ (fun s:Sigma M14=>M14 s.1) _ _ B _ Y w v
  have g:=models_push _ (fun _=>ℕ) (fixed ℕ) _ _ _ _ (o.reidx r) f
  have a:=k.reidx r
  have b:=n.reidx r
  have c:=m.reidx r
  have d':∀ i,Finite (N (r i)):=fun i=>d (r i)
  have sub:Rep s (A-B) (fun i=>X i-Y i):=rep_read _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
      (models_push _ _ _ _ _ _ _ (model₂ k (rep_fin k m)) (rep_Gal k)) n) u) v)
  have l:=Lift.rep_map (Neg.neg:ℤ→ℤ) (Lift.rep_map (fun e:ℕ=>(e:ℤ)) f)
  have j:Rep r.stage (z.k.primePow p (-(e:fixed ℤ))) (fun i=>((q (r i)).val:(K (r i)).K)^(-(E i:ℤ))):=
    rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (model₂ a c) l)
  have t:=rep_mat a b b
  have y:=rep_iconst (rep_fin a c) (rep_arr (rep_Gal a) t)
    (rep_iconst (rep_Gal a) t (rep_matrixSMul a b b j (rep_matrixOne a b)))
  apply (ol a b c (loc a b c y (sub.reidx r) z.finite.out d')).mpr
  filter_upwards [(tr_readProp _ dp14 _ _ g).mp h] with i h
  intro v σ u w
  letI:=d' i
  letI:=Fintype.ofFinite (N (r i))
  rw [←verticalAt_apply]
  have p':=(q (r i)).prop.pos
  have t':=(inv_mul_le_one₀ (by positivity:0<((q (r i)).val:ℝ)⁻¹^E i)).mpr (h v σ u w)
  simpa [FlightRep.prod,cp_norm_p] using t' 
lemma MatchDepth.dvd {e} (h: z.MatchDepth e A B) :
    ∃ C,z.OkLocal C ∧ A-B = z.vertical p (z.powMat p e) * C:= by
  refine ⟨_,h.gain,?_⟩
  rw [← Params.table_assoc,← z.vertical_mul,← z.powMat_add,add_neg_cancel,
    z.powMat_zero,z.vertical_one,z.one_mulL]
end Square.Station
namespace Pas.Deck
variable {z: Archive} {p: HPrime} {X: z.main.H.Obj} {K: Deck z p X}
variable {e: (fixed ℕ)} {A B: z.main.localMat p}
lemma spin_congr (he: K.depth e = 0) (ha: z.main.OkLocal A)
    (hb: z.main.OkLocal B) (h: z.main.MatchDepth e A B) :
    K.spin A = K.spin B:= by
  obtain ⟨C,hc,eq⟩ := h.dvd
  rw [← sub_eq_zero,← K.spin_sub ha hb,eq,K.spin_mul (.depth _) hc,← depth,he,zero_mul]
lemma spin_clip (he: K.depth e = 0) (ha: z.main.OkLocal A)
    (hb: z.main.OkLocal B) (h: z.main.MatchTint e A B) :
    K.spin A = K.spin B :=
  spin_congr he ha hb ((Station.matchTint_iff e ha hb).mp h)
end Pas.Deck
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.RankCircuits.Pas.Cockpit.Hot
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth Square Pas
open Igneous Igneous.Freeze
namespace Archive
variable (z: Archive) (p: HPrime)
def hitch (P: zMat z.Spect) : z.main.localMat p :=
  z.main.vertical p (z.k.hawser (Rest z) P)
lemma hitch_eq (P) : z.hitch p P = z.main.vertical p (z.hawser.map P) := rfl
lemma hitch_ok (P) : z.main.OkLocal (z.hitch p P) :=
  z.main.okLocal_vertical.mpr (Params.OK.integralAt (z.hawser.ok P) p)
lemma hitch_one: z.hitch p 1 = 1:= by rw [hitch_eq,z.hawser.map_one,z.main.vertical_one]
lemma hitch_mul (P Q) : z.hitch p (P*Q) = z.hitch p P * z.hitch p Q:= by
  rw [hitch_eq,z.hawser.map_mul,z.main.vertical_mul,hitch_eq,hitch_eq]
lemma hitch_add (P Q) : z.hitch p (P+Q) = z.hitch p P + z.hitch p Q:= by
  rw [hitch_eq,z.hawser.map_add,z.main.vertical_add,hitch_eq,hitch_eq]
lemma hitch_unit {P Q} (e: P*Q=1) : z.main.UnitLocal (z.hitch p P) :=
  ⟨z.hitch_ok _ _,_,z.hitch_ok p Q,by rw [← hitch_mul,e,hitch_one]⟩
set_option maxHeartbeats 450000 in
private lemma hitch14:Legal z.hitch:=by
  refine legal_fun fun _ _ p=>plot_fun fun I r P v=>?_
  have q:=p.reindex r
  have g:Plot (fun i=>z.k.hawser (Rest z) (P i)):=by
    unfold NF.hawser NF.strand
    apply plot_read;apply plot_push
    · exact (legal_all _).plot
    apply plot_read;apply plot_push
    · exact (legal_all _).plot
    exact v
  unfold hitch Params.vertical Params.atPrime Params.vert iconst
  apply plot_read;apply plot_push
  · apply plot_push
    · apply plot_push
      · exact legal_auto _ _
      · exact plot_readType _ _ (plot_push _ _ (legal_auto _ _) q)
    · exact legal_auto _ _
  · exact plot_read _ _ _ (plot_push _ _ (legal_auto _ _) g)
end Archive
variable {z: Archive} (T: Torch z)
namespace Igneous.Freeze
lemma Cooled.unitLocal {p: HPrime} {u: Swarm z} (hu: Cooled p u)
    (h: TestPrime z.E p) : z.main.UnitLocal (z.main.atPrime p (T.branch u)) :=
  ⟨z.main.okLocal_atPrime.mpr (hu.integral T h),_,
   z.main.okLocal_atPrime.mpr (hu.inv.integral T h),
   by rw [← z.main.atPrime_mul,← T.branch_mul,hu.mul_inv,T.branch_one,z.main.atPrime_one]⟩
end Igneous.Freeze
namespace Pas.Deck
open HX.Obj.Iso
variable {p: HPrime} {X: z.main.H.Obj} (K: Deck z p X)
def helm: Board z.Spect X where
  seat P:= K.spin (z.hitch p P)
  mount P _:= K.unit (z.hitch p P)
  seat_legal:=legal_fun fun _ _ x=>K.legal.map ((z.hitch14.app (legal_all p)).map x)
  mount_legal:=legal_fun fun I _ x=>plot_fun fun _ r _ _=>
    (((((legal_unit.map (legal_auto p I)).app (legal_auto X I)).app (legal_auto K I)).app
      ((z.hitch14.app (legal_all p)).map x)).reindex r)
lemma seat_eq (P) : K.helm.seat P = K.spin (z.hitch p P) := rfl
theorem legal_helm: Legal (@helm z) := by
  refine legal_fun fun _ _ p=>plot_fun fun _ r _ x=>plot_fun fun _ u _ k=>?_
  have s:=(p.reindex r).reindex u
  have t:=x.reindex u
  have v:=z.hitch14.map s
  have b:=((legal_spin.map s).app t).app k
  have a:=((legal_unit.map s).app t).app k
  exact ⟨plot_fun fun _ j _ y=>(b.reindex j).app ((v.reindex j).app y),
    plot_fun fun _ j _ y=>plot_fun fun _ l _ _=>((a.reindex j).app ((v.reindex j).app y)).reindex l⟩
lemma covers: K.helm.Covers (fun _ => True) where
  cheap:= fun _ => trivial
  add _ _:= by rw [seat_eq,z.hitch_add,K.spin_add (z.hitch_ok ..) (z.hitch_ok ..)]; rfl
  mul _ _:= by rw [seat_eq,z.hitch_mul,K.spin_mul (z.hitch_ok ..) (z.hitch_ok ..)]; rfl
  one:= by rw [seat_eq,z.hitch_one,K.spin_one]
  mount _ _ e _:= K.unit_hom (z.hitch_unit p e)
lemma fueled: K.helm.Fueled :=
  ⟨K.covers.weaken LoadsMat.of_limited (fun _=>trivial)⟩
lemma retag_helm [PlaceAPI] (j) : (K.retag j).helm = K.helm:= by
  unfold helm; congr 1
  · funext P; exact K.retag_vert ..
  · funext P Q; unfold unit
    split
    · exact hom_injective (K.retag_vert ..)
    · rfl
def wind (u: Swarm z) : X.Aut:= K.unit (z.main.atPrime p (T.branch u))
theorem legal_wind: Legal (@wind z T) := by
  refine legal_fun fun _ _ p=>plot_fun fun _ r _ x=>plot_fun fun _ u _ k=>plot_fun fun I j y m=>?_
  have q:=((p.reindex r).reindex u).reindex j
  have f:=((legal_unit.map q).app ((x.reindex u).reindex j)).app (k.reindex j)
  have g:Plot (fun i=>T.branch (y i)):=by
    unfold Torch.branch
    apply plot_read;apply plot_push
    · exact (legal_all _).plot
    exact m
  apply f.app
  unfold Params.atPrime iconst
  apply plot_read;apply plot_push
  · apply plot_push
    · apply plot_push
      · exact legal_auto _ _
      · exact plot_readType _ _ (plot_push _ _ (legal_auto _ _) q)
    · exact legal_auto _ _
  exact g
variable {u v: Swarm z}
lemma wind_one: K.wind T 1 = 1:= by
  rw [wind,T.branch_one,z.main.atPrime_one,K.unit_one]
lemma wind_hom (hu: Cooled p u) :
    (K.wind T u).hom = K.spin (z.main.atPrime p (T.branch u)) :=
  K.unit_hom (hu.unitLocal T K.test)
lemma wind_mul (hu: Cooled p u) (hv: Cooled p v) :
    K.wind T (u*v) = K.wind T u * K.wind T v:= by
  unfold wind
  rw [T.branch_mul,z.main.atPrime_mul,K.unit_mul (hu.unitLocal T K.test) (hv.unitLocal T K.test)]
lemma wind_comm (hu: Cooled p u) (hv: Cooled p v) : Commute (K.wind T u) (K.wind T v) := by
  show _ * _ = _ * _
  rw [← K.wind_mul T hu hv,← K.wind_mul T hv hu,
    show u*v=v*u from arr_ext fun _=>arr_ext fun _=>arr_ext fun _=>by
      simp only [NF.stack_mul,NF.rows_mul,NF.row_mul]
      exact Harp.readMulComm ..]
lemma wind_harmonic {P} (hu: Cooled p u) (hv: Cooled p v) (h: Harmonic P u v) :
    SemiconjBy (K.helm.seat P) (K.wind T u).hom (K.wind T v).hom:= by
  show _ * _ = _ * _
  rw [seat_eq,K.wind_hom T hu,K.wind_hom T hv]
  rw [← K.spin_mul (z.hitch_ok _ _) (hu.unitLocal T K.test).1,
    ← K.spin_mul (hv.unitLocal T K.test).1 (z.hitch_ok _ _)]
  unfold Archive.hitch Params.vertical
  rw [← z.main.atPrime_mul,← z.main.atPrime_mul,T.branch_hawser P u v h]
lemma rigged: Rigged K.helm (K.wind T) where
  fuel:= K.fueled
  one:= K.wind_one T
  mul hu hv _:= K.wind_mul T (hu.cooled K.test) (hv.cooled K.test)
  commute hu hv:= K.wind_comm T (hu.cooled K.test) (hv.cooled K.test)
  fits _ hu hv:= K.wind_harmonic T (hu.cooled K.test) (hv.cooled K.test)
private lemma pv14:Legal T.pivot:=by
  refine legal_fun fun _ _ h=>?_
  unfold Torch.pivot
  apply plot_read
  repeat' first | assumption | exact (legal_all _).plot | apply plot_push
private lemma fl14:Legal (fun k=>uniform (T.flag k)):=by
  refine legal_fun fun P k h=>?_
  have e:Plot (fun i=>T.flag (k i)):=by
    unfold Torch.flag Torch.flagAt
    apply plot_read
    repeat' first | assumption | exact (legal_all _).plot | apply plot_push
  unfold uniform iconst
  apply plot_read
  apply plot_push
  · exact (legal_all _).plot
  · exact e
private lemma tb14 {B:NSA.Obj.{0}} {f:B→B→B} (t:NF.TabOp f) {I:Probe} {x y:I→B} (a:Plot x) (b:Plot y):
    Plot (fun i=>f (x i) (y i)):=by
  obtain ⟨x,rfl⟩:=a.internal
  obtain ⟨y,rfl⟩:=b.internal
  simp_rw [←(NF.tabLaw f t).2 x y]
  exact plot_arr _
private lemma rk14:Legal T.rock:=by
  refine legal_fun fun _ _ h=>?_
  exact tb14 (NF.tabLaw _ (NF.tabLaw _ (NF.tabLaw _ (NF.cellMul z.k)).1).1).1
    ((pv14 T).map h) ((fl14 T).map h)
def gun: Dial z.Spect X:= ⟨fun k => K.wind T (T.rock k),legal_fun fun I _ x=>
    ((((legal_wind T).map (legal_auto p I)).app (legal_auto X I)).app (legal_auto K I)).app ((rk14 T).map x)⟩
def mast: Dial z.Spect X:= ⟨fun k => K.wind T (uniform (T.flag k)),legal_fun fun I _ x=>
    ((((legal_wind T).map (legal_auto p I)).app (legal_auto X I)).app (legal_auto K I)).app ((fl14 T).map x)⟩
def yaw: Dial z.Spect X:= ⟨fun k => K.wind T (T.pivot k),legal_fun fun I _ x=>
    ((((legal_wind T).map (legal_auto p I)).app (legal_auto X I)).app (legal_auto K I)).app ((pv14 T).map x)⟩
theorem legal_gun: Legal (@gun z T) := by
  refine legal_fun fun _ _ p=>plot_fun fun _ r _ x=>plot_fun fun _ u _ k=>?_
  have f:=(((legal_wind T).map ((p.reindex r).reindex u)).app (x.reindex u)).app k
  exact plot_fun fun _ j _ v=>(f.reindex j).app ((rk14 T).map v)
theorem legal_mast: Legal (@mast z T) := by
  refine legal_fun fun _ _ p=>plot_fun fun _ r _ x=>plot_fun fun _ u _ k=>?_
  have f:=(((legal_wind T).map ((p.reindex r).reindex u)).app (x.reindex u)).app k
  exact plot_fun fun _ j _ v=>(f.reindex j).app ((fl14 T).map v)
theorem legal_yaw: Legal (@yaw z T) := by
  refine legal_fun fun _ _ p=>plot_fun fun _ r _ x=>plot_fun fun _ u _ k=>?_
  have f:=(((legal_wind T).map ((p.reindex r).reindex u)).app (x.reindex u)).app k
  exact plot_fun fun _ j _ v=>(f.reindex j).app ((pv14 T).map v)
variable {m: (fixed ℕ)} (x: HP z.Spect (HFin m))
abbrev roll (k: Steps z) := K.helm.move (K.gun T) x k
abbrev swing (w) := K.helm.glide (K.gun T) x w
theorem legal_roll: Legal (@roll z T) := by
  refine legal_fun fun _ _ p=>plot_fun fun _ r _ v=>plot_fun fun _ s _ k=>
    plot_fun fun _ t _ m=>plot_fun fun _ u _ x=>plot_fun fun I w _ y=>?_
  have a:=((((p.reindex r).reindex s).reindex t).reindex u).reindex w
  have b:=(((v.reindex s).reindex t).reindex u).reindex w
  have c:=((k.reindex t).reindex u).reindex w
  have d:=(m.reindex u).reindex w
  have e:=((legal_helm.map a).app b).app c
  have f:=(((legal_gun T).map a).app b).app c
  exact ((((((Board.legal_move.map b).app (legal_auto z.Spect I)).app d).app e).app f).app (x.reindex w)).app y
theorem legal_swing: Legal (@swing z T) := by
  refine legal_fun fun _ _ p=>plot_fun fun _ r _ v=>plot_fun fun _ s _ k=>
    plot_fun fun _ t _ m=>plot_fun fun _ u _ x=>plot_fun fun I w _ y=>?_
  have a:=((((p.reindex r).reindex s).reindex t).reindex u).reindex w
  have b:=(((v.reindex s).reindex t).reindex u).reindex w
  have c:=((k.reindex t).reindex u).reindex w
  have d:=(m.reindex u).reindex w
  have e:=((legal_helm.map a).app b).app c
  have f:=(((legal_gun T).map a).app b).app c
  exact ((((((Board.legal_glide.map b).app (legal_auto z.Spect I)).app d).app e).app f).app (x.reindex w)).app y
lemma trio: Trio K.helm (K.gun T) (K.mast T) (K.yaw T) :=
  (K.rigged T).trio T _ _ _ (fun _=>rfl) (fun _=>rfl) (fun _=>rfl)
end Pas.Deck
namespace Igneous.Freeze.Torch
open NSA.Pin35 in
set_option maxHeartbeats 650000 in
private lemma bound14 (I:NSA.Obj.{0}) (k:Arr I (fixed ℤ)) (a b c d:Hy ℝ) (h:IsHFinite I):
    ∃r:Hy ℝ,∀i,a*((k i:Hy ℝ)/b)^2/c*d≤r:=by
  revert h
  refine (ask (ad (ad (ad (ad (ad (ad start I) k) a) b) c) d) _).use ?_
  rintro ⟨⟨⟨⟨⟨⟨_,I⟩,k⟩,a⟩,b⟩,c⟩,d⟩ h
  let f:I→ℝ:=fun i=>a*((k i:ℝ)/b)^2/c*d
  exact ⟨_,le_ciSup (Set.finite_range f).bddAbove⟩
lemma stub_bound (k: Steps z) : ∃ r,∀ i,T.stub (k i) ≤ r:= by
  simp_rw [T.stub_formula]
  exact bound14 z.Spect k _ _ _ _ (inferInstance:HFinite z.Spect).out
lemma rock_cooled {p} (hp: TestPrime z.E p) (k) : Cooled p (T.rock k) := by
  obtain ⟨_,h⟩ := T.stub_bound k
  exact (T.rock_signal h).cooled hp
lemma flag_cooled {p} (hp: TestPrime z.E p) (k) : Cooled p (uniform (T.flag k)) := by
  obtain ⟨_,h⟩ := T.stub_bound k
  exact (T.flag_signal h).cooled hp
end Igneous.Freeze.Torch
namespace Pas.Deck
variable {p: HPrime} {X: z.main.H.Obj} (K: Deck z p X)
lemma gun_eq (k) : K.gun T k = K.wind T (T.rock k) := rfl
lemma mast_eq (k) : K.mast T k = K.wind T (uniform (T.flag k)) := rfl
lemma yaw_eq (k) : K.yaw T k = K.wind T (T.pivot k) := rfl
lemma gun_hom (k) : (K.gun T k).hom = K.spin (z.main.atPrime p (T.branch (T.rock k))) :=
  K.wind_hom T (T.rock_cooled K.test k)
lemma mast_hom (k) :
    (K.mast T k).hom = K.spin (z.main.vertical p (T.vertical (T.flag k))) := by
  rw [mast_eq,K.wind_hom T (T.flag_cooled K.test k),T.branch_uniform]
lemma retag_mast [PlaceAPI] (j) : (K.retag j).mast T = K.mast T:= by
  have h (k) : (K.retag j).mast T k = K.mast T k :=
    HX.Obj.Iso.hom_injective (by rw [mast_hom,mast_hom,retag_vert])
  unfold mast; congr 1; exact funext h
lemma yaw_hom (k) : (K.yaw T k).hom = K.spin (z.main.atPrime p (T.branch (T.pivot k))) :=
  K.wind_hom T ((T.pivot_safe k).cooled K.test)
lemma gun_eq_yaw (k) : K.gun T k = K.yaw T k * K.mast T k :=
  K.wind_mul T ((T.pivot_safe k).cooled K.test) (T.flag_cooled K.test k)
lemma retag_tuned [PlaceAPI] (j) : K.helm.Tuned ((K.retag j).gun T) := by
  rw [← K.retag_helm j]
  exact ((K.retag j).trio T).gun
lemma retag_roll [PlaceAPI] (j) {m} (x: HP z.Spect (HFin m)) (k) :
    (K.retag j).roll T x k = K.helm.move ((K.retag j).gun T) x k:= by
  rw [roll,K.retag_helm]
end Pas.Deck
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.RankCircuits.Pas.Seam
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj VF
namespace Assembly.Cab
variable [PlaceAPI] {z: Archive} (F: Cab z)
structure PAS: Prop where
 compose {s: Slot} {p: HParam} {x y: (fixed ℝ)}
   (hs: s.Good gS) (hp: NS p)
   (hx: Grow (Q 20000000) (x) (1)) (hy: Grow (Q 20000000) (y) (1)) :
   Much (z.main.G.res (Q 1300)) ((F.glide s x • F.move s y p).nd (F.move s (x+y) p)) (1)
 upper {s: Slot} {p q: HParam}
   (hs: s.Good gS) (narrow: Much 2 s.ell 1)
   (hp: NS p) (hq: NS q) :
   AlmostLE 2 ((F.orbit s p).nd (F.orbit s q)) (z.main.G.res (HParam.ρ (std z.rankR) p q))
 thicker {s t: Slot} {p q: HParam}
   (hs: s.Good gS) (ht: t.Good gS) (ha: s.a = t.a) (hb: s.b = t.b)
   (narrow: Much 2 s.ell 1) (thicker: s.t ≤ t.t)
   (hp: NS p) (hq: NS q) :
   AlmostLE 2 ((F.orbit s p).nd (F.orbit s q)) ((F.orbit t p).nd (F.orbit t q))
end Assembly.Cab
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.RankCircuits.Torque.Ink.Calm
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth Square Curve Bundle HX HX.Obj
open Tally
namespace Square.Curve.Bundle
open Assembly.Exchange
variable {G: Scale} {κC: HX.Sig G} {C: HX G κC} {κH: HX.Sig G} {H: HX G κH} {t: Roof G} {w: Curve C H t}
  {X Y: C.Obj} {X' Y' : HPrime → H.Obj}
  {x: w.Bundle X X'} {y: w.Bundle Y Y'}
  {b: G.R} {U: X.Flag} {V: Y.Flag}
structure Calm (x: w.Bundle X X') (b: G.R) (U: X.Flag) : Prop where
  pos: 0 < b
  unit: Grow (G.res t.r.v) (1) (b) ∧ Grow (G.res t.r.v) (b) (1)
  vol: Much (2) (x.vol) (b)
  fits: U.Fits t.r
  mod: t.r.Mod (x.dg U)
  guard {L: X.Flag} : L.Close U → Much (2) (max (x.dg L - x.dg U) 0) (b)
structure Cheap (x: w.Bundle X X') (b: G.R) (U: X.Flag) : Prop where
  boxed: ∃ c,Grow (2) (c) (1) ∧ U.box c
  low: Much (2) (max (-(x.dg U)) 0) (b)
private lemma mr14 {k:Hy ℝ} (m:Grow 2 k 1):Grow 2 (G.res k) 1:=by
  have e:=B35.resMod (bot_le:(⊥:Scale)≤G) (show (⊥:Scale).Mod k from by rwa [Scale.Mod,Scale.v_bot])
  rw [Scale.Mod,Scale.v_bot] at e
  rwa [RTrop.grow,Scale.R.val_ofNat,Scale.R.val_one]
private lemma mt14 {x y:G.R} (f:Grow 2 x 1) (m:Much 2 y b):Much 2 (x*y) b:=by
  intro e
  have r:=f.mul (Grow.refl y)
  rw [one_mul] at r
  exact m (e.trans r)
private lemma mx14 {x y:G.R} (m:Much 2 x b) (h:y≤x):Much 2 (max y 0) b:=by
  apply Grow.trans_much _ m
  apply Grow.of_abs_le
  rw [abs_of_nonneg (le_max_right ..)]
  exact max_le (h.trans (le_abs_self _)) (abs_nonneg _)
private lemma mb14 {x y:G.R} (m:Much 2 x b) (h:|y|≤x):Much 2 y b:=
  Grow.trans_much (Grow.of_abs_le (h.trans (le_abs_self _))) m
private lemma mv14 {x:G.R} (m:Much 2 x b):Much 2 |x| b:=
  Grow.trans_much (Grow.of_abs_le (abs_abs _).le) m
private lemma mg14 {z:G.R} (m:Much 2 z b) (u:Grow (G.res t.r.v) b 1):t.r.Mod z.val:=by
  have e:=(C38.changeG (t.gaps.2.1.le.trans t.gaps.2.2.le)).mp ((Grow.weaken m.grow).trans u)
  rw [Scale.R.val_one] at e
  exact e
private lemma md14 {g x y:G.R} (u:Grow g 1 b) (a:AlmostLE g x y):Much 2 (max (x-y) 0) b:=
  fun h=>a (u.trans h.weaken)
private lemma mu14 (u:Grow (G.res t.r.v) 1 b):Grow (G.res t.h.v) 1 b:=
  Grow.change u (D37.grow t.gaps.2.2.le (B35.resMod t.gaps.2.2.le (Scale.le_def.mp t.gaps.2.1.le)))
namespace Calm
theorem replace (h: x.Calm b U) {L: X.Flag} (close: L.Close U)
    (low: Much (2) (max (x.dg U - x.dg L) 0) (b)) : x.Calm b L where
  pos:= h.pos
  unit:= h.unit
  vol:= h.vol
  fits:= close.fits h.fits
  mod:=by
    have m:=mg14 (t:=t) (h.guard close) h.unit.2
    have n:=mg14 (t:=t) low h.unit.2
    rw [Scale.R.val_max,Scale.R.val_sub,Scale.R.val_zero] at m n
    exact B35.bounded (h.mod.sub n) (h.mod.add m)
      (AlmostLE.of_le (by linarith only [le_max_left ((x.dg U).val-(x.dg L).val) 0]))
      (AlmostLE.of_le (by linarith only [le_max_left ((x.dg L).val-(x.dg U).val) 0]))
  guard {M} mc:=mx14 ((h.guard (mc.trans close)).add low) (by
    linarith only [le_max_left (x.dg M-x.dg U) 0,le_max_left (x.dg U-x.dg L) 0])
variable [C.Compact] [w.Graded]
theorem move (h: x.Calm b U) (u: Iso X Y)
    (v: Much (2) (y.vol) (b)) (p: Much (2) (x.pole y u.hom) (b)) : y.Calm b (u.move U) where
  pos:= h.pos
  unit:= h.unit
  vol:= v
  fits:= h.fits.map u.cutMap
  mod:=by
    have d:=x.dg_move_mod y u h.fits t.fast (mg14 (t:=t) p h.unit.2)
    rw [Scale.R.val_sub] at d
    have v:=h.mod.sub d
    rw [sub_sub_cancel] at v
    exact v
  guard {L} close:= by
    have pi:= x.pole_inverse y u.hom u.symm.hom (by apply Hom.ext;intro z;simp) (by apply Hom.ext;intro z;simp)
    obtain ⟨k,kp,kf,n⟩ := close
    have c:= n.move u.symm
    rw [u.symm_move_move] at c
    have d:= x.dg_relative y (h.fits.up t.gaps.2.1.le) c u kp kf.weaken
    rw [u.move_symm_move] at d
    have a:=h.guard (c.close kf)
    have e:AlmostEq (G.res t.h.v) (x.pole y u.hom - x.vol) (y.pole x u.symm.hom - y.vol):=
      (C38.same t.gaps.2.2.le).mpr pi
    have r:Much 2 (x.pole y u.hom-x.vol-(y.pole x u.symm.hom-y.vol)) b:=
      fun q=>e ((mu14 (t:=t) h.unit.1).trans q.weaken)
    have m:Much 2 (x.pole y u.hom+y.pole x u.symm.hom) b:=by
      convert ((p.add p).add v).add ((Grow.trans_much (Grow.of_abs_le (abs_neg _).le) h.vol).add
        (Grow.trans_much (Grow.of_abs_le (abs_neg _).le) r)) using 1
      ring
    have i:=md14 (mu14 (t:=t) h.unit.1) d
    apply mx14 ((i.add (mt14 (mr14 kf) m)).add a)
    generalize y.dg L-y.dg (u.move U)=z
    generalize x.dg (u.symm.move L)-x.dg U=q
    generalize G.res k*(x.pole y u.hom+y.pole x u.symm.hom)=w
    linarith only [le_abs_self (z-q),le_max_left (|z-q|-w) 0,le_max_left q 0]
theorem exchange (h: x.Calm b U) (g: y.Calm b V)
    {Z: (Obj.prod X Y).Flag} (bounds: Z.Within 0 1)
    (cheap: (Square.Curve.Bundle.prod x y).Cheap b Z)
    {k: (fixed ℝ)} (p: 0 ≤ k) (f: Grow (2) (k) (1)) :
    x.Calm b (fst U V Z k f.weaken) ∧ y.Calm b (snd U V Z k f.weaken) := by
  have n:= radius (X:= U) (Y:= V) (mk:= show G.Mod k from f.weaken) p bounds
  have a:= n.1.close f
  have c:= n.2.close f
  have m:= t.gaps.2.1.le
  have d:= x.dg_exchange y (h.fits.up m) (g.fits.up m)
    (bounds.fits t.h.mod_zero t.h.mod_one) p f.weaken
  have j:=md14 (mu14 (t:=t) h.unit.1) d
  have z:=mt14 (mr14 (G:=G) f) ((h.vol.add g.vol).add (cheap.low.add cheap.low))
  have n:0≤G.res k:=B35.nonneg f.weaken p
  have e:=mul_le_mul_of_nonneg_left (show x.vol+y.vol-2*(x.prod y).dg Z≤
    x.vol+y.vol+(max (-(x.prod y).dg Z) 0+max (-(x.prod y).dg Z) 0) by
      linarith only [le_max_left (-(x.prod y).dg Z) 0]) n
  have v:=g.guard c
  have u:=h.guard a
  let P:=fst U V Z k (G:=G) f.weaken
  let Q:=snd U V Z k (G:=G) f.weaken
  have ij:=le_max_left (x.dg U+y.dg V-(x.dg P+y.dg Q+G.res k*(x.vol+y.vol-2*(x.prod y).dg Z))) 0
  exact ⟨h.replace a (mx14 ((j.add z).add v) (by linarith only [ij,e,le_max_left (y.dg Q-y.dg V) 0])),
    g.replace c (mx14 ((j.add z).add u) (by linarith only [ij,e,le_max_left (x.dg P-x.dg U) 0]))⟩
end Calm
variable {L: X.Flag}
theorem Cheap.close (cheap: x.Cheap b L) (U: X.Flag) : (U+L).Close U:= by
  obtain ⟨c,f,b⟩ := cheap.boxed
  obtain ⟨l,r⟩ := (Flag.within_iff _ _ _ (G:=G) (B35.unif f G).neg (B35.unif f G)).mp b
  rw [←Flag.zero_shift] at l r
  simpa using ((Flag.Nudged.refl U).add (Flag.Nudged.of_bracket l r)).close (by rw [zero_add];exact f)
theorem Cheap.fits (cheap: x.Cheap b L) (g) : L.Fits g :=
  let ⟨_,f,h⟩:=cheap.boxed;h.fits f.weaken
variable [C.Compact]
theorem Cheap.scale (cheap: x.Cheap b L) {k: (fixed ℝ)} (f: Grow (2) (k) (1)) :
    x.Cheap b (L.scale k (B35.unif f G)) where
  boxed:=by
    obtain ⟨c,m,h⟩:=cheap.boxed
    have v:Grow 2 (max k 0) 1:=by
      rw [max_def];split
      · exact Grow.zero _
      · exact f
    exact ⟨_,by simpa only [one_mul] using v.mul m,h.scale k (B35.unif f G)⟩
  low:=by
    rw [dg_scale]
    have v:Grow 2 (max (G.res k) 0) 1:=by
      rw [max_def];split
      · exact Grow.zero _
      · exact mr14 f
    apply mx14 (mt14 v cheap.low)
    rw [←mul_neg]
    exact mul_le_mul_of_nonneg_left (le_max_left ..) (le_max_right ..)
variable [w.Graded]
theorem Calm.add (h: x.Calm b U) (cheap: x.Cheap b L) :
    x.Calm b (U+L) := by
  apply h.replace (cheap.close _)
  have d:=md14 (mu14 (t:=t) h.unit.1) (x.dg_add (h.fits.up t.gaps.2.1.le) (cheap.fits _))
  apply mx14 (d.add cheap.low)
  linarith only [le_max_left (x.dg U+x.dg L-x.dg (U+L)) 0,le_max_left (-x.dg L) 0]
theorem Calm.cost (h: x.Calm b U) (cheap: x.Cheap b L) : Much (2) (x.dg L) (b) := by
  have d:=md14 (mu14 (t:=t) h.unit.1) (x.dg_add (h.fits.up t.gaps.2.1.le) (cheap.fits _))
  have e:=h.guard (cheap.close U)
  apply mb14 ((d.add e).add cheap.low)
  apply abs_le.mpr
  constructor <;> linarith only [le_max_left (x.dg U+x.dg L-x.dg (U+L)) 0,le_max_left (x.dg (U+L)-x.dg U) 0,
    le_max_left (-x.dg L) 0,le_max_right (-x.dg L) 0,le_max_right (x.dg U+x.dg L-x.dg (U+L)) 0,le_max_right (x.dg (U+L)-x.dg U) 0]
theorem Calm.waived (h: x.Calm b U) (cheap: x.Cheap b L)
    {φ} (w: x.Waives φ) :
    Much (2) (max ((U+L).lift φ - U.lift φ - L.lift φ) 0) (b) := by
  have d:= w.add h.fits (cheap.fits _) h.mod (mg14 (t:=t) (h.cost cheap) h.unit.2) (h.add cheap).mod
  apply mx14 (((md14 h.unit.1 d).add (h.guard (cheap.close U))).add cheap.low)
  linarith only [le_max_left (x.dg U-U.lift φ+(x.dg L-L.lift φ)-(x.dg (U+L)-(U+L).lift φ)) 0,
    le_max_left (x.dg (U+L)-x.dg U) 0,le_max_left (-x.dg L) 0]
set_option maxHeartbeats 970000 in
theorem Arrow.calm {f f'} (ar: x.Arrow y f f')
    (vol: x.vol = 0) (upper: ∀ a,x.d a ≤ 0)
    (p: 0 < b) (unit: Grow (G.res t.r.v) (1) (b) ∧ Grow (G.res t.r.v) (b) (1))
    (v: Much (2) (y.vol) (b))
    (low: Much (2) (max (-(x.dg U)) 0) (b))
    (fits: U.Fits t.r) (fy: V.Fits t.r)
    (push: ∀ r,V.cut r = f.image (U.cut r)) : y.Calm b V:= by
  have lx: Legal X' := x.legal_hot
  have ly: Legal Y' := y.legal_hot
  have g:= t.gaps;have u:=g.2.1.le.trans g.2.2.le
  have main (L: Y.Flag) (fit: L.Fits t.r) (le: L ≤ V) :
      Much (2) (max (y.dg L - y.dg V) 0) (b) := by
    have i: AlmostLE (G.res t.r.v) (x.dg U + y.dg L) (y.dg V) := by
      unfold dg
      rw [Flag.lift_layer U _ (x.ld38 _),Flag.lift_layer L _ (y.ld38 _),Flag.lift_layer V _ (y.ld38 _),←Piece.integral_add]
      refine Piece.Layer.both (R:=OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (G.res t.r.v)) ?_
      intro r
      dsimp only [Piece.Layer.Rule.Goal]
      rw [Piece.add_val,Flag.density_val,Flag.density_val,Flag.density_val]
      by_cases m: t.r.Mod r
      · right
        refine ⟨?_,C38.rise u m⟩
        have z: x.d ((0: X.Flag).cut r) = 0:= by
          rw [Flag.cut_zero]; split <;> simp [vol]
        have e:= ar.grade (U.cut r) (L.cut r)
        rw [Hom.pass,←push,sup_of_le_left (le r)] at e
        have q:AlmostLE (G.res t.r.v) (x.d (U.cut r)+y.d (L.cut r))
            (x.d (f.stop (U.cut r) (L.cut r))+y.d (V.cut r)):=
          (C38.pass u).mpr (B35.weaken g.2.1.le e)
        rw [z,sub_zero]
        exact almost_shift q (AlmostLE.of_le (upper (f.stop (U.cut r) (L.cut r)))) (by ring)
      · left
        rw [fits.far m,fit.far m,fy.far m]; simp
    apply mx14 ((md14 unit.1 i).add low)
    linarith only [le_max_left (x.dg U+y.dg L-y.dg V) 0,le_max_left (-x.dg U) 0]
  refine ⟨p,unit,v,fy,?_,?_⟩
  · obtain ⟨r,n,m,w⟩ := fy.bound
    have mG:=m.mono u
    have l:=main (Y.const (-r) mG.neg) (Flag.fits_const m.neg) ((Flag.within_iff _ _ _ mG.neg mG).mp w).1
    rw [dg_const] at l
    have a:=y.dg_window_upper u m.neg m w (neg_le_self n) (k:=t.fast)
      (c:=y.cap) (fun r _ _=>AlmostLE.of_le (y.d_le_cap (V.cut r)))
    have q:=mg14 (t:=t) l unit.2
    rw [Scale.R.val_max,Scale.R.val_sub,Scale.R.val_zero] at q
    have z:=(C38.pass u).mp a
    rw [Scale.R.val_sub,Scale.R.val_mul _ y.cap,Scale.R.val_sub] at z
    have m₁: t.r.Mod (y.dg V-G.res (-r)*y.vol).val:=by
      rw [Scale.R.val_sub]
      exact B35.bounded q.neg (((B35.resMod u m).sub (B35.resMod u m.neg)).mul y.mod_cap)
        (AlmostLE.of_le (by linarith only [le_max_left ((G.res (-r)*y.vol).val-(y.dg V).val) 0])) z
    have j: t.r.Mod (G.res (-r)*y.vol).val:=by
      rw [Scale.R.val_mul];exact (B35.resMod u m.neg).mul (mg14 (t:=t) v unit.2)
    rw [Scale.R.val_sub] at m₁
    have r:=m₁.add j
    rw [sub_add_cancel] at r
    exact r
  · intro L cl
    have fit:= cl.fits fy
    obtain ⟨k,_,m,n⟩ := cl
    have d:=B35.unif m G
    have a:=main (L.shift (-k) d.neg) (fit.shift (B35.unif m t.r).neg) (n.shift_le d)
    rw [dg_shift] at a
    have e:=mt14 (mr14 (G:=G) m) v
    rw [Scale.res_neg] at a
    apply mx14 (a.add e)
    linarith only [le_max_left (y.dg L+-G.res k*y.vol-y.dg V) 0]
end Square.Curve.Bundle
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.RankCircuits.Tunnel.Hearthway
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth
namespace Arena.Tube
variable {g: Scale} {A B: Arena g} {V: A.Obj} {W: B.Obj} (t: Tube V W)
def OpenEnd (x: V.Pt) := t.Link x (t.ship x)
theorem open_end (x) : t.OpenEnd x ↔ ∃ y,t.Link x y:= by
  simp [OpenEnd,t.link_iff]
theorem open_kiln: Kiln t.OpenEnd:= by
  have e: t.OpenEnd = fun x => t.envelope.D x = 0:= by
    ext x; simp [OpenEnd,t.link_iff]
  rw [e]
  refine t.envelope.D.kiln (fun x h a => ?_) (fun x h => ?_)
  · exact ((t.link_iff ..).mp ((t.link x h).smul a)).1
  by_contra n
  have p:= (t.envelope.D.nonneg _).lt_of_ne (Ne.symm n)
  obtain ⟨y,k,l⟩ := h (min (t.envelope.D x) 1) (lt_min p zero_lt_one)
  have z:=t.gap x (t.link y k)
  rw [y.d_comm x] at z
  have b:=le_trans l (min_le_left ..)
  have v:=le_trans l (min_le_right ..)
  nlinarith only [z,p,b,v,x.d_nonneg y,sq_nonneg ((t.envelope.P x).d y)]
theorem transport_kiln {p: W.Pt → Prop} (K: Kiln p) :
    Kiln fun x => t.Link x (t.ship x) ∧ p (t.ship x) := by
  have enough {x y} (l: t.Link x y) (h: p y) :
      t.Link x (t.ship x) ∧ p (t.ship x) := by
    rw [((t.link_iff ..).mp l).2]; exact ⟨l,h⟩
  constructor
  · exact fun _ => enough (t.const _) (K.const _)
  · exact fun x y => enough (x.1.add y.1) (K.add x.2 y.2)
  · exact fun x _ => enough (x.1.smul _) (K.smul x.2 _)
  · exact fun x _ => enough (x.1.clip _) (K.clip x.2 _)
  · intro x h
    exact ⟨t.open_kiln.closed x fun ε e =>
        let ⟨_,y,d⟩ := h ε e; ⟨_,y.1,d⟩,
      K.closed _ fun ε e => let ⟨_,y,d⟩ := h ε e; ⟨_,y.2,(t.ship_d ..).trans d⟩⟩
  intro I _ x r a lx lr la m h
  have l: ∀ i,a i → t.Link (x i) (t.ship (x i)) :=
    t.open_kiln.stack _ _ _ lx lr la m fun i u => (h i u).imp And.left id
  refine fun i u => ⟨l i u,K.stack (fun j => t.ship (x j)) _ _ (legal_fun fun _ _ z=>(((legal_ship.map (legal_auto V _)).app (legal_auto W _)).app (legal_auto t _)).app (lx.map z)) lr la m ?_ i u⟩
  intro b v
  rcases h b v with k|⟨j,k,w,p,q,m,n,f,g,e⟩
  · exact .inl k.2
  right
  refine ⟨j,k,w,p,q,m,n,f,g,?_⟩
  rw [e]
  exact ((t.link_iff ..).mp ((l j p).seg (l k q) w)).2
end Arena.Tube
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.RankCircuits.Tunnel.Subway
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Tunnel
open NSA Growth HX HX.Obj
variable {G g: Scale} {κC: HX.Sig G} {C: HX G κC} {κD: HX.Sig G} {D: HX G κD} {V: C.View g} {W: D.View g}
namespace Bar
open Arena
def track (b: Bar V W) (k: b.Good) : Track V W where
  Ticket:= b.Ticket
  nonneg:= k.nonneg
  zero:= b.zero
  shift:= k.shift
  add e e' := ⟨_,k.ticket_add e e',le_rfl⟩
  scale e _ p:= k.scale e p.le
  sort:= k.ticket_sort
  owe_zero e e' := (k.owe0 e e').symm
variable [C.FullStock] [D.Wealth] [Fact (g < G)]
section
variable {I: NSA.Obj.{3}} {v: I → C.View g} {w: I → D.View g}
    {b: ∀ i,Bar (v i) (w i)}
theorem forward (r: Ready b) (k: ∀ i,(b i).Good)
    {p: ∀ i,(v i).Pt} (l: Legal p) :
    (Testable I → Track.Runs (fun i => ((b i).track (k i))) p) ∧
    (Richly p → Track.Pays (fun i => ((b i).track (k i))) p) := by
  suffices rich_case: Richly p → (Testable I → Track.Runs (fun i => ((b i).track (k i))) p) ∧
      Track.Pays (fun i => ((b i).track (k i))) p from
    ⟨fun t => (rich_case ((C.views g).rich_petit r.left l.petit)).1 t,fun h => (rich_case h).2⟩
  intro hp
  obtain ⟨a,n,e⟩ := Pt.bounded_large r.left.legal l
  have h:= optimize Fact.out r k
    (fun i x _ => x.d (p i)^2 /2) (fun _ _ _=>div_nonneg (sq_nonneg _) zero_le_two) n (fun i x _ => by
      have:= x.d_clip (p i) a; rw [(e i).clip] at this; exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (Pt.d_nonneg ..) this 2) zero_le_two) (by
      intro J u hu x y hx _
      simp only [div_eq_mul_inv]
      exact (Pt.twoway_d_sq hx (hp.pull u hu)).mul_right (.const _))
  constructor
  · intro _
    obtain ⟨_,_,_,lx,ly,lc,h⟩ := h.solved
    exact ⟨_,_,_,lx,ly,lc,fun i => ⟨(h i).ticket,fun t => (h i).le t⟩⟩
  · exact fun _ _ _ u => h.penalty _ _ _ (fun i => ⟨(u i).ticket,fun t => (u i).le t⟩)
theorem backward (r: Ready b) (k: ∀ i,(b i).Good)
    {p: ∀ i,(w i).Pt} (l: Legal p) :
    (Testable I → Track.Runs (fun i => ((b i).track (k i)).symm) p) ∧
    (Richly p → Track.Pays (fun i => ((b i).track (k i)).symm) p) := by
  suffices rich_case: Richly p → (Testable I → Track.Runs (fun i => ((b i).track (k i)).symm) p) ∧
      Track.Pays (fun i => ((b i).track (k i)).symm) p from
    ⟨fun t => (rich_case ((D.views g).rich_petit r.right l.petit)).1 t,fun h => (rich_case h).2⟩
  intro hp
  obtain ⟨a,n,e⟩ := Pt.bounded_large r.right.legal l
  have h:= optimize Fact.out r k
    (fun i _ x => x.d (p i)^2 /2) (fun _ _ _=>div_nonneg (sq_nonneg _) zero_le_two) n (fun i _ x => by
      have:= x.d_clip (p i) a; rw [(e i).clip] at this; exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (Pt.d_nonneg ..) this 2) zero_le_two) (by
      intro J u hu x y _ hx
      simp only [div_eq_mul_inv]
      exact (Pt.twoway_d_sq hx (hp.pull u hu)).mul_right (.const _))
  constructor
  · intro _
    obtain ⟨_,_,_,lx,ly,lc,h⟩ := h.solved
    exact ⟨_,_,_,ly,lx,lc,fun i => ⟨(h i).ticket,fun t => (h i).le t⟩⟩
  · exact fun _ _ _ u => h.penalty _ _ _ (fun i => ⟨(u i).ticket,fun t => (u i).le t⟩)
end
def tube (b: Bar V W) (k: b.Good) (r: Ready (fun _: Probe.solo => b)) : Tube V W where
  toTrack:= b.track k
  forward _ _ l:= (forward (r.pull (fun _ => std .unit)) (fun _ => k) l).1 inferInstance
  backward _ _ l:= (backward (r.pull (fun _ => std .unit)) (fun _ => k) l).1 inferInstance
  pays _ _ h:= (forward (r.pull (fun _ => std .unit)) (fun _ => k) h.legal).2 h
  pays' _ _ h:= (backward (r.pull (fun _ => std .unit)) (fun _ => k) h.legal).2 h
theorem plot_tube {I: Probe} {v: I → C.View g} {w: I → D.View g}
    {b: ∀ i,Bar (v i) (w i)} (h: Ready b)
    {k: ∀ i,(b i).Good} {r: ∀ i,Ready (fun _: Probe.solo => b i)} :
    Plot (fun i => (b i).tube (k i) (r i)) :=
  Tube.plot _
    (fun _ u _ l => (forward (h.pull u) (fun j => k (u j)) l).1 inferInstance)
    (fun _ u _ l => (backward (h.pull u) (fun j => k (u j)) l).1 inferInstance)
    (fun _ u _ m => (forward (h.pull u) (fun j => k (u j)) m.legal).2 m)
    (fun _ u _ m => (backward (h.pull u) (fun j => k (u j)) m.legal).2 m)
end Bar
end OAI.NumberTheory.RankCircuits.Tunnel
end
end
