import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D064
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D065
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D066
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual
open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)
variable {S:Scene} {L:Type} [NormedField L]
open Chip
variable {K α:Type} [Field K] [Finite α] [Nonempty α] {v:K →+* L} {W:World S v α}
 {z w:Sig S L α}
namespace World
variable {F:Frame S} {U V:Set F.M} {s:Gates F} {f:Fence F}
 {x y:ℝ}
lemma recover (hx:W.Eval x z) (hy:W.Eval y z)
  (h:F.Window U) {b:ℝ}
  (known: ∀V,IsCell V→V⊆U→ ∀t:ℝ,(∀k∈V,t≤b+(y-x)*k.fst)→
   ‖W.e x F V (W.val x z)‖ ≤exp (-t)):
  ‖W.e y F U (W.val y z)‖ ≤exp (-b):=by
 refine le_exp_slack fun ε he=> ?_
 obtain ⟨i,hi⟩:=h.bounded
 obtain ⟨T,m⟩:=mesh F i (by positivity:0<(ε/2)/(|y-x|+1))
 let:=W.ultra y
 refine m.use (glue (W.action y) F (W.val y z) _) h.cell hi ?_
 intro j hj V hV vu vj
 have osc (k) (hk:k∈V): |(y-x)*(k.fst-j.a)| ≤ ε/2:=by
  have h:=(m.tiny j hj).2.2
  have u:=(vj hk).1
  have v:=(vj hk).2
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr u.le)]
  have h₀:=(lt_div_iff₀ (by positivity:0< |y-x|+1)).mp h
  nlinarith only [h₀,mul_le_mul_of_nonneg_left v.le (abs_nonneg (y-x)),u,v]
 exact transport_bound hx hy hV
  (known V hV vu (b+(y-x)*j.a-ε/2) (fun k hk=>by linarith only [(abs_le.mp (osc k hk)).1]))
  (fun k hk=>by linarith only [(abs_le.mp (osc k hk)).2])
lemma across (F:Frame S) {lo hi:ℝ} (l:0<lo) (r:0<hi)
   {P} (g:Glues F P) {U} (h:IsCell U)
   (out: ∀V,IsCell V→V⊆U→(∀k∈V,k.fst∉ Ioo lo hi)→P V)
   (inside: ∀V,lo<hi→IsCell V→V⊆U→(∀k∈V,k.fst∈ Ioo lo hi)→P V):
   P U:=by
 rcases lt_or_ge lo hi with m|m
 · have c:IsCut U F.H lo:=⟨h,F.H_ne_zero,fun _=>l.ne'⟩
   refine g c (out _ c.left inter_subset_left ?_) ?_
   · simp only [mem_inter_iff,mem_half,F.inner_H];exact fun _ hk b=>hk.2.not_gt b.1
   have d:IsCut (U∩half (-F.H) (-lo)) F.H hi:=
     ⟨c.flip.left,F.H_ne_zero,fun _=>r.ne'⟩
   apply g d
   · refine inside _ m d.left (fun _ hk=>hk.1.1) ?_
     simp only [mem_inter_iff,mem_half,inner_neg_left,F.inner_H,neg_lt_neg_iff]
     exact fun _ hk=>⟨hk.1.2,hk.2⟩
   · refine out _ d.flip.left (fun _ hk=>hk.1.1) ?_
     simp only [mem_inter_iff,mem_half,inner_neg_left,F.inner_H,neg_lt_neg_iff]
     exact fun _ hk b=>hk.2.not_gt b.2
 · exact out _ h subset_rfl (by simp [Ioo_eq_empty_of_le m])
end World
end OAI.NumberTheory.RankCircuits.Virtual
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual
open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)
variable {S:Scene} {L:Type} [NormedField L]
open Chip
variable {K α:Type} [Field K] [Finite α] [Nonempty α] {v:K →+* L} {W:World S v α}
 {z w:Sig S L α}
namespace World
variable {F:Frame S} {U V:Set F.M} {s:Gates F} {f:Fence F}
 {x y:ℝ}
variable (W)
lemma tap_leaf {f:α→L} {q} (h:W.c.Holds q f) {a}
  (g: ∀i, ‖f i‖ ≤exp (-a)):W.Tap (ofFun f) (rod q a):=
 tap_held (Eventually.of_forall fun _=>⟨h,g⟩)
lemma eval_leaf {f:α→L} (h:W.c.Holds (S.core x) f):W.Eval x (ofFun f):=
 let ⟨c,_,b⟩:=leaf_bound f
 let ⟨a,g⟩:=exp_bound c
 ⟨a,W.tap_leaf h (fun i=>(b i).trans g)⟩
omit [Finite α] in
lemma selector (x): ∃r:α→α,W.c.Holds (S.core x) r∧
  ∀f:α→L,W.c.Holds (S.core x) f→f∘r= f:=by
 let view (i) (f:{f:α→L // W.c.Holds (S.core x) f}):=f.1 i
 let r:=(Function.invFun view)∘view
 have held:W.c.Holds (S.core x) view:=fun _ _ h=>funext fun f=>f.2 h
 exact ⟨r,held.comp _,fun f hf=>funext fun i=>congrFun
  (Function.invFun_eq (f:=view) (b:=view i) ⟨_,rfl⟩) ⟨f,hf⟩⟩
def pick (x):=(W.selector x).choose
omit [Finite α] in
lemma holds_pick (x):W.c.Holds (S.core x) (W.pick x):=(W.selector x).choose_spec.1
def picked (x):(α→L)→ₐ[L] (W.yard x).Part:=
 ((IsScalarTower.toAlgHom L (α→L) (Sig S L α)).comp
  (AlgHom.pi fun i=>Pi.evalAlgHom L (fun _=>L) (W.pick x i))).codRestrict
   (W.yard x).bounded (fun f=>W.eval_leaf (f:=f∘W.pick x) ((W.holds_pick x).comp f))
def leaf (x):(α→L)→ₐ[L] W.A x:=(W.point x).comp (W.picked x)
lemma leaf_eq (x) (f):W.leaf x f=W.val x (ofFun (f∘W.pick x)):=
 (W.eval_leaf (f:=f∘W.pick x) ((W.holds_pick x).comp f)).val.symm
lemma norm_leaf (x) (f) (c) (hc:0≤c) (g: ∀i, ‖f i‖ ≤c): ‖W.leaf x f‖ ≤c:=by
 rw [leaf_eq]
 exact exp_test hc fun _ ha=>
  (W.tap_leaf ((W.holds_pick x).comp f) (fun _=>(g _).trans ha.le)).norm_le
def value (x):=(W.room x).eval (W.leaf x)
def profile (x) (u):= ‖W.value x u‖
lemma realistic (x):Realizable.{1} (W.profile x):=
 realize_lift ((W.room x).realizes _ (W.norm_leaf x))
lemma value_leaf {f:α→L} (h:W.c.Holds (S.core x) f):
  W.value x (.leaf f)=W.val x (ofFun f):=by
 have hr:f∘W.pick x= f:=(W.selector x).choose_spec.2 _ h
 rw [value,Room.eval,leaf_eq,hr]
lemma value_add (x) (u v):
 W.value x (.add u v)=W.value x u+W.value x v:=by simp [value,Room.eval]
lemma value_mul (x) (u v):
 W.value x (.mul u v)=W.value x u*W.value x v:=by simp [value,Room.eval]
lemma value_cut (x) (h:IsCell U) (u):
 W.value x (.cut F U h u)=W.e x F U (W.value x u):=by rw [value,Room.eval];rfl
lemma joint_value {u:Word S L α} (hx:u.All (W.c.Holds (S.core x)))
  (hy:u.All (W.c.Holds (S.core y))):
  ∃z,W.Eval x z∧W.val x z=W.value x u∧W.Eval y z∧W.val y z=W.value y u:=by
 induction u with
 | leaf=>exact ⟨_,W.eval_leaf hx,(W.value_leaf hx).symm,
   W.eval_leaf hy,(W.value_leaf hy).symm⟩
 | add _ _ ih jh=>
  obtain ⟨z,hz,eqz,hz',eqz'⟩:=ih hx.1 hy.1
  obtain ⟨w,hw,eqw,hw',eqw'⟩:=jh hx.2 hy.2
  rw [value_add,value_add,←eqz,←eqw,←eqz',←eqw']
  exact ⟨_,hz.add hw,hz.val_add hw,hz'.add hw',hz'.val_add hw'⟩
 | mul _ _ ih jh=>
  obtain ⟨z,hz,eqz,hz',eqz'⟩:=ih hx.1 hy.1
  obtain ⟨w,hw,eqw,hw',eqw'⟩:=jh hx.2 hy.2
  rw [value_mul,value_mul,←eqz,←eqw,←eqz',←eqw']
  exact ⟨_,hz.mul hw,hz.val_mul hw,hz'.mul hw',hz'.val_mul hw'⟩
 | cut F U h _ ih=>
  obtain ⟨z,hz,eq,hz',eq'⟩:=ih hx hy
  obtain ⟨s,p⟩:=path h
  obtain ⟨w,_,g⟩:=joint p hz hz'
  rw [value_cut,value_cut,←eq,←eq']
  exact ⟨w,g⟩
lemma profile_transport {u:Word S L α} (hx:u.All (W.c.Holds (S.core x)))
  (hy:u.All (W.c.Holds (S.core y))) (h:IsCell U)
  (d:ℝ) (hd: ∀k∈U,(y-x)*k.fst≤d):
  W.profile y (u.cut F U h)≤exp d*W.profile x (u.cut F U h):=by
 obtain ⟨z,hz,eq,hz',eq'⟩:=W.joint_value hx hy
 rw [profile,profile,value_cut,value_cut,←eq,←eq']
 exact transport hz hz' h hd
lemma profile_wall (x) (u:F.M) (g:α→L)
  (hx:W.c.Holds (S.core x) g) (hu:W.c.Holds (Scene.shift x (F.site u)) g)
  (hg: ∀i, ‖g i‖ ≤1) (h:IsCell U) (b:ℝ) (hb: ∀k∈U,b≤ ⟪u,k⟫):
  W.profile x ((Word.leaf g).cut F U h)≤exp (-b):=by
 rw [profile,value_cut,value_leaf W hx]
 have hu' :W.c.Holds (F.site (u+x•F.H)) g:=by rw [Frame.site,Frame.H,F.apt.site_shift];exact hu
 refine (W.tap_leaf (a:=0) hu' (by simpa)).lower_bound h (W.eval_leaf hx) b ?_
 intro k hk
 rw [inner_add_left,real_inner_smul_left,Frame.inner_H]
 linarith only [hb k hk]
end World
end OAI.NumberTheory.RankCircuits.Virtual
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- Selected terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
-- openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
section
open HX.Obj
variable {G:Scale} {κ:Sig G} {C:HX G κ} {o:Obs G}
variable {X Y Z X' Y' Z' :C.Obj}
variable {r:Trace X X'} {s:Trace Y Y'} {t:Trace Z Z'}
variable {L U:X.Sub} {K V:Y.Sub}
variable {f:(HX.Hom (X) (Y))} {f' :(HX.Hom (X') (Y'))}
variable [C.Rolls]
set_option synthInstance.maxSize 2048 in
theorem Mounts.cost {S T:X.Sub} {p:(HX.Hom (S.obj) (Y))} {q:(HX.Hom (T.obj) (Z))} {g}
  (h:Mounts (Hom.id X) g p q)
  {B} (a:Wrap p B) (b:Wrap q B):
  Z.dim-g.range.dim=T.dim-S.dim:=by
 have i:S≤T:=fun _ _ k=>h.moves (Hom.mem_image.mpr ⟨_,k,by simp⟩)
 have range:g.range=q.image (T.inc.preimage S):=by
  apply HX.Obj.Sub.ext
  intro z
  rw [Hom.mem_range,Hom.mem_image]
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨x,rfl⟩:=a.onto y
    obtain ⟨t,e,k⟩:=h.lift x
    exact ⟨_,by simp [e],k⟩
  rintro ⟨t,s,rfl⟩
  obtain ⟨w,e,k⟩:=h.lift (S.inObj _ (Hom.mem_preimage.mp s))
  obtain rfl:w= t:=T.inc_injective (by simp [e])
  exact ⟨_,k.symm⟩
 have ker:q.ker≤T.inc.preimage S:=by
  rw [b.ker]
  intro _ x k
  exact Hom.mem_preimage.mpr (a.swells (T.inc.apply_mem_rollIm k))
 have d:=q.dim_inf_ker_add_image (T.inc.preimage S)
 rw [inf_eq_right.mpr ker,←range,←T.inc_injective.dim_image (T.inc.preimage S),
  Hom.image_preimage,T.inc_range,inf_eq_right.mpr i] at d
 have e:=q.dim_ker_add_range
 rw [b.onto.range,Sub.dim_top] at e
 change _=T.dim at e
 linarith
end
open HX.Obj
namespace Span
variable {z:Plates true} [Rooted z] (b:Span z)
set_option synthInstance.maxSize 2048 in
instance flight:FlightPage b.paper:=
 ⟨z.flies_zero,z.flies_add,z.flies_neg,z.flies_mul,z.flies_res,z.flies_ok,
   z.flies_sep,z.flies_coherent,z.flies_twist,z.sub_shape,z.sub_sep,z.sub_ratio⟩
variable {s p} (hs:z.Live s) (hp:z.Has p)
include hs hp
set_option synthInstance.maxSize 2048 in
theorem double_free:
  (b.paper.Y₂ s p).Free (show b.paper.G.R from (2*z.B:z.G.R)) (b.amount*z.G.res s.mu):=by
 rw [amount,sub_mul]
 exact (b.fy₂ hs hp).free (z.free_Y₂_mass hs hp) (b.syncL.free_knot₂ hs hp) (b.syncU.free_knot₂ hs hp)
set_option synthInstance.maxSize 2048 in
theorem wraps (q m):Wrap (b.paper.pour s p q m) z.B:=
 (b.pour_port hs hp q m).wrap (b.fy₂ hs hp)
  (by
   rw [drip_allot b.syncL hs hp,drip_allot b.syncU hs hp]
   exact b.fy hs hp m)
  (z.wrap_pour hs hp (allot_seat ..) m)
  (z.free_Y₂_mass hs hp) (b.syncU.free_knot₂ hs hp)
set_option synthInstance.maxSize 2048 in
theorem ledger (m):
  b.paper.cost s p m=
   (b.paper.tray s p 0 m).dim-
    (show b.paper.G.R from ((3*z.B/2)*(b.amount*z.G.res s.mu):z.G.R)):=by
 change b.flood _ _ _=(b.basin _ _ _ _).dim-_
 have d:(b.hot₂ s p).dim=_:=(b.double_free hs hp).dim
 rw [flood,ite_eq_left (And.intro hs hp),d]
 change (b.basin s p 0 m).dim-(3/4:z.G.R)*(2*z.B*(b.amount*z.G.res s.mu))=
  (b.basin s p 0 m).dim-(3*z.B/2)*(b.amount*z.G.res s.mu)
 ring
variable {q m n} (hq:b.paper.Seat q) (hm:b.paper.Valid m) (hn:b.paper.Valid n)
include hm
set_option synthInstance.maxSize 2048 in
theorem short_free:
  (b.paper.Y s p m).Free z.B (b.amount*z.G.res s.mu):=by
 rw [amount,sub_mul]
 exact (b.fy hs hp m).free (z.free_Y_mass hs hp (b.valid hm))
  (b.syncL.free_knot hs hp m) (b.syncU.free_knot hs hp m)
include hn
set_option synthInstance.maxSize 2048 in
theorem sends_change (j:z.Sub s p m n):
  Sends (b.ry s p m) (b.ry s p n) (z.changeY s p m n) (b.paper.changeY s p m n):=
 b.sends_fly hs hp hm hn j
include hq
set_option synthInstance.maxSize 2048 in
theorem spills (j:z.Sub s p m n):
  Mounts (Hom.id _) (b.paper.changeY s p m n)
   (b.paper.pour s p q m) (b.paper.pour s p q n):=
 (b.port hs hp hq hm).mount (b.port hs hp hq hn)
  (Sends.id (b.fy₂ hs hp).toPartial) (b.sends_change hs hp hm hn j)
  (z.pour_sub hs hp (b.seat hq) (b.valid hm) (b.valid hn) j)
set_option synthInstance.maxSize 2048 in
theorem fee (j:z.Sub s p m n):
  (b.paper.Y s p n).dim-(b.paper.changeY s p m n).range.dim=
   (b.paper.tray s p q n).dim-(b.paper.tray s p q m).dim:=
 (b.spills hs hp hq hm hn j).cost (b.wraps hs hp ..) (b.wraps hs hp ..)
omit hq
set_option synthInstance.maxSize 2048 in
theorem invoice (j:z.Sub s p m n):
  (b.paper.Y s p n).dim-(b.paper.changeY s p m n).range.dim=
   b.paper.cost s p n-b.paper.cost s p m:=by
 rw [b.fee hs hp b.paper.zero_seat hm hn j,b.ledger hs hp,b.ledger hs hp]
 ring
set_option synthInstance.maxSize 2048 in
theorem change_range (j:z.Sub s p m n):
  (b.paper.changeY s p m n).range=(b.ry s p n).down (z.changeY s p m n).range:=by
 have h:=b.sends_change hs hp hm hn j
 have r:=b.fy hs hp m
 have v:=b.fy hs hp n
 exact h.range_down r v <| Hom.saturation
  (z.free_Y_mass hs hp (b.valid hm)) (z.free_Y_mass hs hp (b.valid hn))
  (b.syncU.free_knot hs hp _) (b.syncU.free_knot hs hp _)
  (half_lt_self z.B_pos) (z.change_half hs hp (b.valid hm) (b.valid hn) j) (h.high r v)
include hq
set_option synthInstance.maxSize 2048 in
theorem tray_diff:
  (b.paper.tray s p q n).dim-(b.paper.tray s p q m).dim=
   b.paper.cost s p n-b.paper.cost s p m:=by
 have e {a d} (ha:b.paper.Valid a) (hd:b.paper.Valid d) (j:z.Sub s p a d):
   (b.paper.tray s p q d).dim-(b.paper.tray s p q a).dim=
    b.paper.cost s p d-b.paper.cost s p a:=
  (b.fee hs hp hq ha hd j).symm.trans (b.invoice hs hp ha hd j)
 have hr:=hm.twist (b.paper.mod_gapBill hs hp hm hn)
 linarith [e hr hn (z.sub_gapBill ..),e hr hm (z.sub_twist ..)]
end Span
end OAI.NumberTheory.RankCircuits.Square
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- Selected terms adapted from Yao Xu,cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
open OAI.NumberTheory.RankCircuits.NSA renaming fixed → Hf
open OAI.NumberTheory.RankCircuits.NSA.Plot renaming app → pA, asLegal → pK
open OAI.NumberTheory.RankCircuits.NSA renaming legal_auto → lC, legal_ieval_const → lI, plot_fun → pF
noncomputable section
namespace OAI.NumberTheory
namespace EllipticRank.Low
section
open RankCircuits RankCircuits.NSA RankCircuits.Growth
open RankCircuits.HX
open Obj Cable
namespace Booth
variable (b:Booth) {a c:b.W}
set_option synthInstance.maxSize 2048 in
def emit (p) (V:b.J→(b.lane a p).Sub) (hV:Legal V):Film b.hot a:=
 ⟨fun k=>(b.flash a p (b.label k)).image (V (isnd k)),by exact fun I=>pF fun J r x a_1=>pA (pA (pA (pA (Hom.legal_image J) (lC (lane b a p) J)) (pA (pA (legal_lane b J) (lC a J)) (pA (legal_label b J) ‹Plot x›))) (pA (pA (pA (legal_flash b J) (lC a J)) (lC p J)) (pA (legal_label b J) ‹Plot x›))) (pA (hV J) (Transfer.Prog.plot_read ((ρ:(_:(_:PUnit.{1})×Type)×Type)× ρ.1.2× ρ.2) (fun ρ=>ρ.1.2) (fun ρ=>ρ.2.2) (Transfer.Prog.plot_push ((_:(_:PUnit.{1})×Type)×Type) (fun ρ=>ρ.1.2× ρ.2) (lC (Transfer.Prog.push ((_:PUnit.{1})×Type) (fun ρ=>Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty (Booth.I b)) (Booth.J b)) J) ‹Plot x›)))⟩
set_option synthInstance.maxSize 2048 in
theorem plot_emit {P:Probe}{A:P→b.W}{p:P→b.P}
  {V:∀ i,b.J→(b.lane (A i) (p i)).Sub}
  {h:∀ i,Legal (V i)} (hA:Plot A) (hp:Plot p) (hV:Plot V):
  Plot (fun i=>b.emit (p i) (V i) (h i)):=by
 change Plot (fun i k=>(b.flash (A i) (p i) (b.label k)).image (V i (isnd k)))
 exact pF fun J r x a=>
    pA
     (pA
      (pA
       (pA (Hom.legal_image J)
        (pA
         (pA (legal_lane b J)
          (pA (pK hA J) (pA (lI r J) (plot_id J))))
         (pA (pK hp J) (pA (lI r J) (plot_id J)))))
       (pA
        (pA (legal_lane b J)
         (pA (pK hA J) (pA (lI r J) (plot_id J))))
        (pA (legal_label b J) ‹Plot x›)))
      (pA
       (pA
        (pA (legal_flash b J)
         (pA (pK hA J) (pA (lI r J) (plot_id J))))
        (pA (pK hp J) (pA (lI r J) (plot_id J))))
       (pA (legal_label b J) ‹Plot x›)))
     (pA (pA (pK hV J) (pA (lI r J) (plot_id J)))
      (Transfer.Prog.plot_read ((ρ:(_:(_:PUnit.{1})×Type)×Type)× ρ.1.2× ρ.2)
       (fun ρ=>ρ.1.2) (fun ρ=>ρ.2.2)
       (Transfer.Prog.plot_push ((_:(_:PUnit.{1})×Type)×Type) (fun ρ=>ρ.1.2× ρ.2)
        (lC
         (Transfer.Prog.push ((_:PUnit.{1})×Type) (fun ρ=>Type) (GermKit.U.standard Type)
          (Transfer.Prog.push PUnit.{1} (fun ρ=>Type) (GermKit.U.standard Type)
           Transfer.Prog.empty (I b))
          (Booth.J b))
         J)
        ‹Plot x›)))
variable {p:b.P}{V:b.J→(b.lane a p).Sub}
open Classical
set_option synthInstance.maxSize 2048 in
theorem zone_flash (U:(b.lane a p).Sub) (l):
   ((b.flash a p l).image U).zone=
    if p=l then U.zone else (b.lane a l).den:=by
 split
 · subst l;rw [flash_self]
   have e:(Hom.id _).image U=U:=by apply Sub.ext;intro;simp [Hom.mem_image]
   rw [e]
 · have off:b.flash a p l=0:=by
    change (if h:p=l then Hom.ofEq (congrArg (b.lane a) h) else 0)=_
    exact dif_neg ‹p≠l›
   rw [off]
   have e:(0:(HX.Hom (_) (b.lane a l))).image U= ⊥:=by apply Sub.ext;intro;simp [Hom.mem_image,eq_comm]
   rw [e];rfl
set_option synthInstance.maxSize 2048 in
theorem frame_emit (hV:Legal V) (k):
  (b.emit p V hV).frame k=
   if p=b.label k then (V (isnd k)).zone else (b.hot.room a k).den:=
 b.zone_flash ..
local instance {G:Scale}{I:NSA.Obj} [h:G.Small I]:(⊤ :Obs G).q.Small I:=topSmall
set_option synthInstance.maxSize 2048 in
theorem montage_emit (hV:Legal V):
   (b.emit p V hV).montage=(b.pad a p).image (Sub.pi V):=by
 symm
 refine Sub.eq_of_le_of_dim_ge ?_ ?_
 · rw [Sub.le_iff]
   intro x w;obtain ⟨x,hx,rfl⟩:=Hom.mem_image.mp w
   rw [Sub.mem_pi (hA:=by exact fun I=>pF fun J r x a_1=>lC (lane b a p) J) (hU:=by exact fun I=>hV I)] at hx
   rw [Film.mem_montage]
   intro k;rw [get_pad]
   exact Hom.mem_image.mpr ⟨_,hx _,rfl⟩
 rw [(b.mono_pad ..).dim_image,Film.montage,
   Sub.dim_pi (hA:=by exact fun I=>pA (Hall.legal_room (hot b) I) (lC a I)) (hU:=by exact fun I=>pA (pA (Film.legal_still_fn I) (lC a I)) (lC (emit b p V hV) I)) (b.emit p V hV).still,Scale.sum_prod (by exact fun I=>pF fun J r x a_1=>pA (pA (Sub.legal_dim J) (pA (pA (Hall.legal_room (hot b) J) (lC a J)) ‹Plot x›)) (pA (pA (pA (Film.legal_still_fn J) (lC a J)) (lC (emit b p V hV) J)) ‹Plot x›))]
 let d:=(Sub.pi V).dim
 have cell (k):((b.emit p V hV).still k).dim=
     if p=b.label k then (V (isnd k)).dim else 0:=by
   change ((b.emit p V hV).frame k).dim-((b.lane a (b.label k)).den).dim=_
   rw [frame_emit]
   split
   · rename_i e;rw [←e];rfl
   · exact sub_self _
 simp_rw [cell]
 have rows (i:b.I):
     Scale.sum (fun j:b.J=>if p=b.label (ipair i j) then
      (V (isnd (ipair i j))).dim else 0)=
       if p= ival i then d else 0:=by
   by_cases h:p= ival i
   · simp only [label,ifst_ipair,isnd_ipair,if_pos h]
     exact (Sub.dim_pi (hA:=by exact fun I=>pF fun J r x a_1=>lC (lane b a p) J) (hU:=by exact fun I=>hV I) V).symm
   · simp only [label,ifst_ipair,if_neg h,Scale.sum_const,mul_zero]
 simp_rw [rows]
 by_cases k:∃ i:b.I,p= ival i
 · obtain ⟨i,h⟩:=k
   have e (j:b.I):p= ival j↔i=j:=by rw [h];exact ⟨ival_inj,by rintro rfl;rfl⟩
   simp only [e]
   exact le_of_eq (Scale.sum_spike i d)
 · simp only [if_neg (fun h=>k ⟨_,h⟩),Scale.sum_const,mul_zero]
   exact Sub.dim_nonneg _
end Booth
end
section
open RankCircuits RankCircuits.NSA RankCircuits.Growth
open RankCircuits.HX
open Obj Cable
namespace Booth
variable (b:Booth) {a c:b.reel.sig.Wire}
set_option synthInstance.maxSize 2048 in
def paint (p) {X:b.Q.C.Obj} (U:X.Sub):(b.oven p X).Sub:=
 ⟨b.Q.red p U.zone,b.Q.red_mono p U.lo,b.Q.red_mono p U.hi⟩
set_option synthInstance.maxSize 2048 in
theorem legal_paint:Legal (@paint b):=by unfold paint;exact fun (I:Probe)=>pF fun (J:Probe) (r:NSA.Obj.El ((NSA.Arr (↑J) (↑I)))) (x:NSA.Obj.El ↑J→NSA.Obj.El b.P) (a:Plot x)=>pF fun (J_1:Probe) (r:NSA.Obj.El ((NSA.Arr (↑J_1) (↑J)))) (x_1:NSA.Obj.El ↑J_1→HX.Obj b.Q.C) (a:Plot x_1)=>pF fun (J_2:Probe) (r_1:NSA.Obj.El ((NSA.Arr (↑J_2) (↑J_1)))) (x_2:(j:NSA.Obj.El ↑J_2)→Obj.Sub (x_1 (ieval r_1 j))) (a:Plot x_2)=>pA (pA (pA (pA (Sub.legal_mk J_2) (pA (pA (legal_oven b J_2) (pA (pK ‹Plot x› J_2) (pA (lI r J_2) (pA (lI r_1 J_2) (plot_id J_2))))) (pA (pK ‹Plot x_1› J_2) (pA (lI r_1 J_2) (plot_id J_2))))) (pA (pA (pA (b.Q.legal_red J_2) (pA (pK ‹Plot x› J_2) (pA (lI r J_2) (pA (lI r_1 J_2) (plot_id J_2))))) (pA (legal_wire J_2) (pA (pA (legal_oven b J_2) (pA (pK ‹Plot x› J_2) (pA (lI r J_2) (pA (lI r_1 J_2) (plot_id J_2))))) (pA (pK ‹Plot x_1› J_2) (pA (lI r_1 J_2) (plot_id J_2)))))) (pA (pA (Sub.legal_zone J_2) (pA (pK ‹Plot x_1› J_2) (pA (lI r_1 J_2) (plot_id J_2)))) ‹Plot x_2›))) (plot_proof fun (i:NSA.Obj.El ↑J_2)=>(fun (b:Booth) (p:NSA.Obj.El b.P) {X:HX.Obj b.Q.C} (U:Obj.Sub X)=> QBar.red_mono b.Q.toQBar p U.lo) b (x (ieval r (ieval r_1 i))) (x_2 i))) (plot_proof fun (i:NSA.Obj.El ↑J_2)=>(fun (b:Booth) (p:NSA.Obj.El b.P) {X:HX.Obj b.Q.C} (U:Obj.Sub X)=> QBar.red_mono b.Q.toQBar p U.hi) b (x (ieval r (ieval r_1 i))) (x_2 i))
set_option synthInstance.maxSize 2048 in
theorem paint_free {p} (hp:p∈b.labels) {X:b.Q.C.Obj} (U:X.Sub):
  (b.paint p U).Free b.D U.dim:=
 Sub.free_obj.mp (b.oven_free hp U.obj)
set_option synthInstance.maxSize 2048 in
def dye (p:b.P) (U:Film b.cold a):Film b.hot a:=
 b.emit p (fun j=>b.paint p (U.still j)) (by exact fun I=>pF fun J r x a_1=>pA (pA (pA (legal_paint b J) (lC p J)) (lC (bay a) J)) (pA (pA (pA (Film.legal_still_fn J) (lC a J)) (lC U J)) ‹Plot x›))
set_option synthInstance.maxSize 2048 in
theorem legal_dye:Legal (@dye b):=by unfold dye;exact fun I=>pF fun J r x a=>pF fun J_1 r x_1 a=>pF fun J_2 r_1 x_2 a=>plot_emit b (pA (pK ‹Plot x› J_2) (pA (lI r J_2) (pA (lI r_1 J_2) (plot_id J_2)))) (pA (pK ‹Plot x_1› J_2) (pA (lI r_1 J_2) (plot_id J_2))) (pF fun J_3 r_2 x_3 a=>pA (pA (pA (legal_paint b J_3) (pA (pK ‹Plot x_1› J_3) (pA (lI r_1 J_3) (pA (lI r_2 J_3) (plot_id J_3))))) (pA (legal_bay J_3) (pA (pK ‹Plot x› J_3) (pA (lI r J_3) (pA (lI r_1 J_3) (pA (lI r_2 J_3) (plot_id J_3))))))) (pA (pA (pA (Film.legal_still_fn J_3) (pA (pK ‹Plot x› J_3) (pA (lI r J_3) (pA (lI r_1 J_3) (pA (lI r_2 J_3) (plot_id J_3)))))) (pA (pK ‹Plot x_2› J_3) (pA (lI r_2 J_3) (plot_id J_3)))) ‹Plot x_3›))
open Classical in
set_option synthInstance.maxSize 2048 in
theorem frame_dye (p) (U:Film b.cold a) (k):
  (b.dye p U).frame k=
   if p=b.label k then b.Q.red p (U.frame (isnd k)) else (b.hot.room a k).den:=
 b.frame_emit _ k
set_option synthInstance.maxSize 2048 in
@[simp] theorem dye_bot (p):b.dye p (⊥ :Film b.cold a)= ⊥:=by
 refine Film.byFrame fun k=>?_
 rw [frame_dye];split
 · subst p;rfl
 · rfl
set_option synthInstance.maxSize 2048 in
theorem dye_off {p} (hp:p∉b.labels) (U:Film b.cold a):b.dye p U= ⊥:=by
 refine Film.byFrame fun k=>?_
 rw [frame_dye,ite_eq_right (fun (e:p=b.label k)=>hp (e.symm ▸ b.active k))];rfl
set_option synthInstance.maxSize 2048 in
private theorem draftLegal (p) (U:Film b.cold a):Legal (fun j=>b.paint p (U.still j)):=
 legal_fun fun J _ h=>pA (pA (pA (legal_paint b J)
  (lC p J)) (lC (bay a) J))
  (pA (pA (pA (Film.legal_still_fn J) (lC a J)) (lC U J)) h)
set_option synthInstance.maxSize 2048 in
def draft (p) (U:Film b.cold a):(b.tune.film (b.lane a p)).Sub:=
 Sub.pi fun j=>b.paint p (U.still j)
set_option synthInstance.maxSize 2048 in
theorem draft_zone (p) (U:Film b.cold a):
  (b.draft p U).zone=b.Q.red p U.montage.zone:=by
 rw [draft,Sub.zone_pi (hA:=legal_fun fun J _ _=>lC (b.lane a p) J) (hU:=b.draftLegal p U),Film.montage_zone,b.Q.red_pi p U.frame (fun I=>pF fun J _ _ _=>lC (core a) J)
  (fun I=>pA (pA (Film.legal_frame I) (lC a I)) (lC U I))];rfl
set_option synthInstance.maxSize 2048 in
theorem montage_dye (p) (U:Film b.cold a):
  (b.dye p U).montage=(b.pad a p).image (b.draft p U):=
 b.montage_emit _
set_option synthInstance.maxSize 2048 in
theorem dye_free {p} (hp:p∈b.labels) (U:Film b.cold a):
  (b.dye p U).montage.Free b.D U.montage.dim:=by
 have ha:Legal (b.cold.room a):=fun I=>pA (Hall.legal_room b.cold I) (lC a I)
 have hu:Legal U.still:=fun I=>pA (pA (Film.legal_still_fn I) (lC a I)) (lC U I)
 rw [montage_dye,Sub.free_image_iff (b.mono_pad ..),Film.montage,Sub.dim_pi U.still ha hu]
 exact Sub.free_pi b.Q.depth_nonneg (fun j=>b.paint_free hp (U.still j))
  (legal_fun fun J _ _=>lC (b.lane a p) J) (b.draftLegal p U)
  (legal_fun fun J _ h=>pA (pA (Sub.legal_dim J) (ha.map h)) (hu.map h))
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 660000 in
theorem stock_dye {I:NSA.Obj.{3}}{P:Probe} (g:I→P)
   (A:P→b.W) (p:P→b.P)
   {U:∀ i,Film b.cold (A (g i))}
   (hg:IsInternal g) (hA:Legal A) (hp:Legal p)
   (hU:b.s.spool.Stock U):
   (Hot.spool (h:=b.hot) b.q).Stock (fun i=>b.dye (p (g i)) (U i)):=by
 refine ⟨fun _=>trivial,?_⟩
 intro K u hu k hk
 letI:Testable b.I:=Scale.Small.testable b.L b.I
 letI:Testable b.J:=Scale.Small.testable b.G b.J
 letI:Testable b.Kicks:=testable_prod b.I b.J
 have push:=b.pair.reduce (a:=fun i=>core (A i)) _ p (hg.comp hu) (legal_fun fun _ _ h=>legal_core.plot.app (hA.plot.app h)) hp
   (hU.rush _ hu (fun i=>isnd (k i)) ((@legal_isnd b.I b.J).internal.comp hk))
 refine b.pair.hot.piece (fun i=>p (g (u i))=b.label (k i)) ?_ ?_ ?_
   push (((Hot.spool (h:=b.hot) b.q).wall hA).1 _ (hg.comp hu) _ hk)
 · have w:=hp.internal.comp (hg.comp hu)
   have y:=b.legal_label.internal.comp hk
   exact Boxed.eq_pred w.boxed y.boxed
 · intro i h;exact ⟨by rw [frame_dye,ite_eq_left h],le_rfl⟩
 · intro i h;exact ⟨by rw [frame_dye,ite_eq_right h];rfl,le_rfl⟩
end Booth
end
section
open RankCircuits RankCircuits.NSA RankCircuits.Growth
open RankCircuits.HX
open Obj Cable
namespace Booth
variable (b:Booth) {a c:b.W}
set_option synthInstance.maxSize 2048 in
theorem leak_image_zone {G:Scale}{K:Sig G}{H:HX G K}{X Y:H.Obj}
  {f:K.Arr X.wire Y.wire} (d:Descends X Y f) (U:X.Sub) (V:Y.Sub):
  (d.hom.image U).leak V=(U.zone.image f).leak V.zone:=by
 rw [←Sub.leak_zone,d.zone_image,Zone.leak_eq,Zone.leak_eq,
  sup_assoc,sup_eq_right.mpr V.lo]
set_option synthInstance.maxSize 2048 in
theorem cold_wash (U:Film b.cold a) (f:b.reel.sig.Arr a c) (V:Film b.cold c):
  (U.image f).montage.leak V.montage=
   (U.montage.zone.image (b.cold.boost f)).leak V.montage.zone:=by
 rw [Film.montage_image,←b.cold.packs_hom,leak_image_zone]
set_option synthInstance.maxSize 2048 in
theorem hot_wash (p) (U:Film b.cold a) (f:b.reel.sig.Arr a c) (V:Film b.cold c):
  ((b.dye p U).image f).montage.leak (b.dye p V).montage=
   ((b.Q.red p U.montage.zone).image (b.cold.boost f)).leak
    (b.Q.red p V.montage.zone):=by
 rw [Film.montage_image,montage_dye,montage_dye,←Hom.image_comp,shift_pad,
  Hom.image_comp,(b.mono_pad ..).leak_image,Tune.shot]
 have la:Legal (fun _:b.J=>b.lane a p):=legal_fun fun J _ _=>lC (b.lane a p) J
 have lc:Legal (fun _:b.J=>b.lane c p):=legal_fun fun J _ _=>lC (b.lane c p) J
 let desc:=Descends.block (fun _:b.J=>b.descLane f p) la lc (legal_fun fun J _ _=>lC _ J)
 have e:desc.hom=Hom.block (fun _:b.J=>b.wireLane f p):=Descends.hom_block (fun _:b.J=>b.descLane f p) la lc (legal_fun fun J _ _=>lC _ J)
 rw [←e,leak_image_zone,draft_zone,draft_zone]
 rfl
set_option synthInstance.maxSize 2048 in
theorem dye_arrow (p) (U:Film b.cold a) (f:b.reel.sig.Arr a c) (V:Film b.cold c)
  (k:(HX.LeAt (b.t.zoom ⊤) ((U.image f).montage) (V.montage))):
  (HX.LeAt (b.t.zoom ⊤) (((b.dye p U).image f).montage) ((b.dye p V).montage)):=by
 have g:b.t.Span ((U.image f).montage.leak V.montage) 0:=by
  simpa [Film.incl_top.mp k] using ((U.image f).span_leak (t:=b.t) V)
 rw [cold_wash] at g
 have:∃ d,b.t.Fix (b.Q.active p) d:=by
  unfold QBar.active
  split
  · exact ⟨_,b.money⟩
  · exact ⟨_,b.t.fix0⟩
 obtain ⟨_,w⟩:=this
 have h:=w.times g
 rw [mul_zero] at h
 rw [Sub.leAt_iff_vanish,hot_wash]
 exact ((h.pinch (Zone.leak_nonneg ..) (b.Q.leak_image_red_le ..)).vanish ⊤).mpr
  (vanish_top.mpr rfl)
set_option synthInstance.maxSize 2048 in
theorem dye_incl (p) {U V:Film b.cold a} (k:(HX.LeAt (b.t.zoom ⊤) (U.montage) (V.montage))):
  (HX.LeAt (b.t.zoom ⊤) ((b.dye p U).montage) ((b.dye p V).montage)):=by
 have img {h:Hall b.reel} (Z:(h.box a).Sub):(Hom.id _).image Z=Z:=by
  apply Sub.ext;intro;simp [Hom.mem_image]
 simpa [img] using b.dye_arrow p U (Knobs.id a) V (by simpa [img])
end Booth
end
section
open RankCircuits RankCircuits.NSA RankCircuits.Growth
open RankCircuits.HX
open Obj Cable
namespace Booth
variable (b:Booth) {a c:b.W}
set_option synthInstance.maxSize 2048 in
def red (p:b.P) (u:b.C.Zone a):b.H.Zone a:=
 b.q.showFilm b.t (b.dye p (Screens.exists_rep u).choose)
set_option synthInstance.maxSize 2048 in
theorem red_screen (p) {U:Film b.cold a}{u:b.C.Zone a} (e:Screens U u):
  Screens (b.dye p U) (b.red p u):=
 let k:=(Screens.exists_rep u).choose_spec.same e
 (b.q.screen b.t _).change ⟨b.dye_incl p k.1,b.dye_incl p k.2⟩
set_option synthInstance.maxSize 2048 in
theorem legal_red:Legal (@red b):=by
 suffices h:∀ (I:Probe) (x:NSA.Obj.El ↑I→W b),Plot x→ ∀(x_1:NSA.Obj.El ↑I→NSA.Obj.El b.P),Plot x_1→ ∀(x_2:(i:NSA.Obj.El ↑I)→(C b).Zone (x i)),Plot x_2→Plot fun i=>red b (x_1 i) (x_2 i) from fun I=>pF
  fun J r x a=>pF fun J_1 r x_1 a=>pF fun J_2 r_1 x_2 a=>h J_2 (fun j=>x (ieval r (ieval r_1 j))) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) (fun j=>x_1 (ieval r_1 j)) (Plot.reindex ‹Plot x_1› r_1) x_2 ‹Plot x_2›
 refine fun I a ha p hp u hu=>(?_:Plot fun i=>red b (p i) (u i))
 obtain ⟨_,_,e⟩:=Screens.plot.mp hu
 exact Screens.plot.mpr ⟨_,by (rename_i p4_1 p4_2;exact pA (pA (pA (legal_dye b I) ha) hp) ‹Plot p4_1›),fun i=>b.red_screen _ (e i)⟩
set_option synthInstance.maxSize 2048 in
theorem rich_red {I:NSA.Obj.{3}}{P:Probe} (g:I→P)
  (A:P→b.W) (p:P→b.P)
  {u:∀ i,b.C.Zone (A (g i))}
  (hg:IsInternal g) (hA:Legal A) (hp:Legal p)
  (hu:b.C.rplot u):
  b.H.rplot (fun i=>b.red (p (g i)) (u i)):=
 let ⟨_,hU,e⟩:=Screens.rplot.mp hu
 Screens.rplot.mpr ⟨_,b.stock_dye g A p hg hA hp hU,fun i=>b.red_screen _ (e i)⟩
set_option synthInstance.maxSize 2048 in
theorem d_nonneg:0≤b.d:=b.t.fix0.le b.money b.Q.depth_nonneg
set_option synthInstance.maxSize 2048 in
theorem free_red {p} (hp:p∈b.labels) (u:b.C.Zone a):
  (b.red p u).obj.Free b.d u.dim:=by
 refine ⟨b.d_nonneg,fun x=>?_⟩
 have lhs:((⊤ :(b.red p u).obj.Sub).roll x).dim=((b.red p u).roll x).dim:=by
  simp [Sub.dim,Sub.zone_roll,Sub.zone_top,Zone.obj]
  rfl
 rw [lhs]
 obtain ⟨U,e⟩:=Screens.exists_rep u
 obtain ⟨X,w⟩:=b.t.lift_fix x
 have h:=(b.money.sub (w.max b.t.fix0)).max b.t.fix0
 apply ((b.red_screen p e).roll w).dim.eq (h.times e.dim)
 erw [Film.montage_roll (b.dye p U)]
 exact (b.dye_free hp U).dim_roll X
set_option synthInstance.maxSize 2048 in
abbrev bar:QBar b.L b.P b.labels b.d b.reel.sig where
 C:=b.C
 H:=b.H
 red p {_} u:=b.red p u
 legal_red:=by exact fun I=>pF fun J r x a=>pF fun J_1 r x_1 a=>pF fun J_2 r_1 x_2 a=>pA (pA (pA (legal_red b J_2) (pA (pK ‹Plot x_1› J_2) (pA (lI r_1 J_2) (plot_id J_2)))) (pA (pK ‹Plot x› J_2) (pA (lI r J_2) (pA (lI r_1 J_2) (plot_id J_2))))) ‹Plot x_2›
 depth_nonneg:=b.d_nonneg
 free_red h:=b.free_red h
 red_off {p} h {_} u:=by
  obtain ⟨_,e⟩:=Screens.exists_rep u
  have w:=b.red_screen p e
  rw [b.dye_off h] at w
  exact w.unique Screens.bot
 red_carries p {_ _} u f v h:=
  let ⟨_,e⟩:=Screens.exists_rep u
  let ⟨_,k⟩:=Screens.exists_rep v
  (((b.red_screen p e).image f).le_iff (b.red_screen p k)).mpr
   (b.dye_arrow p _ f _ (((e.image f).le_iff k).mp h))
end Booth
end
section
open RankCircuits RankCircuits.NSA RankCircuits.Growth
open RankCircuits.HX
open Obj Cable
namespace Booth
variable (b:Booth) {a c:b.W}
variable (U:Film b.cold a) (f:b.reel.sig.Arr a c)
set_option synthInstance.maxSize 2048 in
def total:=b.Q.ht U.montage.zone
set_option synthInstance.maxSize 2048 in
theorem total_nonneg:0≤b.total U:=b.Q.ht_nonneg _
set_option synthInstance.maxSize 2048 in
theorem total_sum:b.total U= Scale.sum (fun j=>b.Q.ht (U.frame j)):=by
 rw [total,Film.montage_zone,b.Q.ht_pi U.frame
  (hW:=fun I=>pF fun J _ _ _=>lC (core a) J)
  (hU:=fun I=>pA (pA (Film.legal_frame I) (lC a I)) (lC U I))]
set_option synthInstance.maxSize 2048 in
theorem bay_floor (a:b.W):b.Q.ht (bay a).den=0:=by
 apply le_antisymm _ (b.Q.ht_nonneg _)
 apply (b.Q.ht_image_le ..).trans
 have:b.G.Small (Cable.J a):=(Cable.small (r:=b.reel) (self:=a)).mono b.le
 rw [b.Q.ht_pi (fun _:Cable.J a=>b.tape.den),Scale.sum_const,b.floor,mul_zero]
set_option synthInstance.maxSize 2048 in
@[simp] theorem total_bot (a:b.W):b.total (⊥ :Film b.cold a)=0:=by
 rw [total_sum]
 change Scale.sum (fun _=>b.Q.ht (bay a).den)=0
 rw [Scale.sum_const,b.bay_floor,mul_zero]
set_option synthInstance.maxSize 2048 in
theorem total_lag:b.total (b.s.lag U)≤b.total U:=by
 rw [total_sum,total_sum]
 obtain ⟨k,e⟩:=b.s.lag_sum
  (f:=fun j=>b.Q.ht (U.frame j)) (g:=fun j=>b.Q.ht ((b.s.lag U).frame j))
  (by exact fun I=>pF fun J r x a_1=>pA (pA (QGauge.legal_ht b.Q J) (lC (core a) J)) (pA (pA (pA (Film.legal_frame J) (lC a J)) (lC U J)) ‹Plot x›))
   (by exact fun I=>pF fun J r x a_1=>pA (pA (QGauge.legal_ht b.Q J) (lC (core a) J)) (pA (pA (pA (Film.legal_frame J) (lC a J)) (lC (Shoot.lag (s b) U) J)) ‹Plot x›))
  (fun j=>by rw [b.s.frame_lag];split;exact b.bay_floor a;rfl)
 rw [←e]
 exact le_add_of_nonneg_right (b.Q.ht_nonneg _)
set_option synthInstance.maxSize 2048 in
theorem total_prod (V:Film b.cold c):b.total (U.prod V)=b.total U+b.total V:=by
 rw [total_sum,total_sum,total_sum,←Scale.sum_add]
 · congr 1
   funext j
   rw [Film.frame_prod]
   exact b.Q.ht_prod ..
 exacts [fun I=>pF fun J r x a_1=>pA (pA (QGauge.legal_ht b.Q J) (lC (core a) J)) (pA (pA (pA (Film.legal_frame J) (lC a J)) (lC U J)) ‹Plot x›),fun I=>pF
   fun J r x a=>pA (pA (QGauge.legal_ht b.Q J) (lC (core c) J)) (pA (pA (pA (Film.legal_frame J) (lC c J)) (lC V J)) ‹Plot x›)]
set_option synthInstance.maxSize 2048 in
def voucher:=
 Scale.sumOn b.labels (fun p=>
  b.D*(U.image f).montage.dim-((b.dye p U).image f).montage.dim)
set_option synthInstance.maxSize 2048 in
theorem total_grade:
  b.total (U.ker f)+b.total (U.image f)≤b.total U∧
  b.total (U.ker f)+b.total (U.image f)+b.voucher U f≤(1+b.Q.δ)*b.total U:=by
 let Z:Film b.cold c:= ⊥
 have im:(U.image f).montage.zone=
   U.montage.zone.image (b.cold.boost f)⊔Z.montage.zone:=by
  rw [Film.montage_image,←b.cold.packs_hom,Descends.zone_image]
  simp [Z]
 have k:(U.ker f).montage.zone=
   U.montage.zone.whereIn (b.cold.boost f) Z.montage.zone:=by
  rw [Film.ker,Film.montage_inf,Film.montage_pre,Sub.zone_inf,
   ←b.cold.packs_hom,Descends.zone_preimage]
  apply Zone.ext;intro
  simp [Z]
  exact fun hx _=>U.montage.hi hx
 have zero:b.Q.ht Z.montage.zone=0:=b.total_bot c
 have plain:=b.Q.ht_whereIn_plain U.montage.zone (b.cold.boost f) Z.montage.zone
 have rebate:=b.Q.ht_whereIn U.montage.zone (b.cold.boost f) Z.montage.zone
 rw [zero,add_zero,←k,←im] at plain rebate
 refine ⟨plain,?_⟩
 simp only [←b.cold_wash,←b.hot_wash] at rebate
 simp only [Z,dye_bot,Film.montage_bot,Sub.leak_bot] at rebate
 exact rebate
end Booth
end
end EllipticRank.Low
namespace RankCircuits.PF
section
open OAI.NumberTheory.Transcendence.Tensor
open Real (log exp)
open Filter Topology
variable {S:Scene}{K:Type} [Field K]
def N (n:ℕ):ℝ:=n+1
def date (n:ℕ):ℕ:=(n+1)^8
def η (n:ℕ):ℝ:=(N n^4)⁻¹
def κ (n:ℕ):ℝ:=N n^6
lemma Npos (n):0<N n:=by unfold N;positivity
lemma date_pos (n):0<date n:=by unfold date;positivity
lemma ηpos (n):0< η n:=by unfold η;have:=Npos n;positivity
lemma κpos (n):0< κ n:=by unfold κ;have:=Npos n;positivity
lemma large_N:Tendsto N atTop atTop:=
 tendsto_atTop_mono (fun n=>by unfold N;linarith) tendsto_natCast_atTop_atTop
lemma large_date:Tendsto date atTop atTop:=
 (tendsto_pow_atTop (by decide:(8:ℕ)≠0)).comp (tendsto_add_atTop_nat 1)
lemma date_eq (n):(date n:ℝ)=N n^8:=by simp [date,N]
lemma log_date (n):log (date n)≤8*N n:=by
 rw [date_eq,Real.log_pow]
 norm_num;linarith [Real.log_le_sub_one_of_pos (Npos n)]
lemma small_η:Tendsto η atTop (𝓝 0):=
 ((tendsto_pow_atTop (by decide:(4:ℕ)≠0)).comp large_N).inv_tendsto_atTop
def phase (C:Chart S) (c:ℝ) (n:ℕ):Temp C.P:=
 ⟨min (max 0 (c/date n)) C.P.μ,le_min (le_max_left ..) C.P.μpos.le,min_le_right ..⟩
lemma phase_eventually (C:Chart S) {c:ℝ} (hc:0≤c):
  ∀ᶠ n in atTop,(phase C c n).val=c/date n:=by
 have t:Tendsto (fun n=>c/(date n:ℝ)) atTop (𝓝 0):=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp large_date)
 filter_upwards [t.eventually (ge_mem_nhds C.P.μpos)] with n hn
 dsimp [phase]
 rw [max_eq_right (by positivity),min_eq_left hn]
lemma phase_zero (C:Chart S) (n):phase C 0 n=C.P.frozen:=
 Subtype.ext (by simp [phase,Market.frozen,C.P.μpos.le])
lemma phase_pos (C:Chart S) {c:ℝ} (hc:0<c) (n):0<(phase C c n).val:=by
 dsimp [phase];exact lt_min ((show 0<c/(date n:ℝ) from by exact div_pos hc (Nat.cast_pos.mpr (date_pos n))).trans_le
  (le_max_right ..)) C.P.μpos
structure Listing (S:Scene) (K:Type) [Field K] where
 I:Type
 [fintype:Fintype I]
 menu:I→Menu S K
instance cabLaunchInst1329x1:(fun {t:Sort _} (_:t)=>t) (@Listing.fintype):= @Listing.fintype
variable (C:Chart S) (n:ℕ)
def Card.stock (g:Card S K):Bundle C.Site K:=
 (g.rate/ κ n)•lot (dpack ((g.round (date n)).lay.map (C.name∘g.site))
  (g.round (date n)).nonzero (g.round (date n)).integral)
def Menu.game (m:Menu S K):Game C.Site K (Option m.I) where
 lot a:=a.elim 0 (fun i=>(m.card i).stock C n)
 nn:=by
  rintro (_|i)
  · exact le_rfl
  · exact smul_nonneg (div_nonneg (m.card i).pos.le (κpos n).le) (lot_nn _)
 score a:=(a.elim m.floor (fun i=>(m.card i).score (date n)))/ κ n
namespace Listing
variable (l:Listing S K)
abbrev Acts:=(i:l.I)→Option (l.menu i).I
instance:Fintype l.Acts:=Fintype.ofFinite _
def game:Game C.Site K l.Acts where
 lot a:= ∑i,((l.menu i).game C n).lot (a i)
 nn _:=Finset.sum_nonneg (fun i _=>((l.menu i).game C n).nn _)
 score a:= ∑i,((l.menu i).game C n).score (a i)
def empty:Listing S K:=⟨Empty,Empty.elim⟩
def pay (c:ℝ):Listing S K:=⟨l.I,fun i=>(l.menu i).pay c⟩
lemma pay_lot (c:ℝ):((l.pay c).game C n).lot=(l.game C n).lot:=rfl
end Listing
abbrev LocalPrice (C:Chart S) (a:Air K) (c:ℝ) (n:ℕ):=
 QPrice C.Site a.v a.na (c/date n)
abbrev Air.State (a:Air K) (S:Scene) (c:ℝ):=PF.State S a.v a.na c
abbrev Air.Rep (a:Air K) (S:Scene) (c:ℝ):=PF.Rep S a.v a.na c
variable (a:Air K) {c:ℝ}
def Air.mark (p:LocalPrice C a c n):a.State S c:=
 ⟨date n,date_pos n,p.pull C.name⟩
lemma Menu.reward (m:Menu S K) (p:LocalPrice C a c n) (j):
  κ n*(m.game C n).reward (a.ticket p) j= m.action a.σ (a.mark C n p) j:=by
 cases j with
 | none=>
  simp only [Game.reward,game,Option.elim_none,map_zero,action]
  have:=κpos n;field_simp<;> simp
 | some i=>
  simp only [Game.reward,game,Option.elim_some,action,Card.stock,map_smul,Air.ticket_pack,
   smul_eq_mul,Card.play,Round.cost,Air.mark]
  have cancel (d r m x:ℝ) (hd:0<d):
    d*(r/d*x+m/d)= m+r*x:=by
   field_simp
   ring
  erw [Layout.map_comp]
  exact cancel (κ n) (m.card i).rate ((m.card i).score (date n)) _ (κpos n)
lemma Listing.play (l:Listing S K) (p:LocalPrice C a c n):
   κ n*(l.game C n).play (a.ticket p)= ∑i,(l.menu i).play a.σ (a.mark C n p):=by
 have he (j):κ n*(l.game C n).reward (a.ticket p) j=
    ∑i,(l.menu i).action a.σ (a.mark C n p) (j i):=by
   simp_rw [←Menu.reward]
   simp only [Game.reward,game,map_sum,←Finset.mul_sum,Finset.sum_add_distrib]
 choose b hb using fun i=>Finite.exists_max ((l.menu i).action a.σ (a.mark C n p))
 apply le_antisymm
 · rw [←le_div_iff₀' (κpos n)]
   refine ciSup_le (fun j=>(le_div_iff₀' (κpos n)).mpr ?_)
   rw [he]
   exact Finset.sum_le_sum fun i _=>Menu.le_play ..
 · apply le_trans _ (mul_le_mul_of_nonneg_left ((l.game C n).le_play _ b) (κpos n).le)
   rw [he]
   exact Finset.sum_le_sum fun i _=>ciSup_le (hb i)
lemma Card.format_date (g:Card S K):
  ∃B,∀ᶠ n in atTop,fmt (g.round (date n)).X≤B*N n:=by
 obtain ⟨d,hd⟩:=g.format
 refine ⟨|d| *8,?_⟩
 filter_upwards [large_date.eventually hd] with n hn
 have h:=Real.log_nonneg (by exact_mod_cast date_pos n:1≤(date n:ℝ))
 rw [fmt]
 linarith only [hn,mul_le_mul_of_nonneg_right (le_abs_self d) h,
  mul_le_mul_of_nonneg_left (log_date n) (abs_nonneg d)]
lemma Listing.small (l:Listing S K):
  ∃B,0≤B∧ ∀ᶠ n in atTop,∀j,
   bulk ((l.game C n).lot j)≤B*(N n/ κ n):=by
 have one (m:Menu S K) (i:Option m.I):
   ∃B,∀ᶠ n in atTop,bulk ((m.game C n).lot i)≤B*(N n/ κ n):=by
  cases i with
  | none=>exact ⟨0,.of_forall fun _=>by simp [Menu.game]⟩
  | some i=>
   obtain ⟨d,h⟩:=(m.card i).format_date
   refine ⟨(m.card i).rate*d,?_⟩
   filter_upwards [h] with n hn
   simp only [Menu.game,Option.elim_some,Card.stock,map_smul,smul_eq_mul,bulk_pack]
   have:=κpos n
   have hp:=(m.card i).pos
   apply (mul_le_mul_of_nonneg_left hn (div_nonneg hp.le this.le)).trans_eq
   ring
 choose g hg using fun (j:l.Acts) i=>one (l.menu i) (j i)
 obtain ⟨b,hb⟩:=(Set.finite_range fun j=>∑ i,g j i).bddAbove
 refine ⟨|b|,abs_nonneg _,eventually_all.mpr fun j=>?_⟩
 filter_upwards [eventually_all.mpr (hg j)] with n hn
 simp only [game,map_sum]
 apply (Finset.sum_le_sum (fun i _=>hn i)).trans
 rw [←Finset.sum_mul]
 exact mul_le_mul_of_nonneg_right
  ((hb (Set.mem_range_self j)).trans (le_abs_self _)) (by exact div_nonneg (Npos n).le (κpos n).le)
def compRate:Place K→ℝ→ℝ
 | .arch _=>id
 | .fin _=>fun _=>0
lemma Listing.compensate (l:Listing S K) (w:Place K) (hc:0≤c):
  ∀ᶠ n in atTop,∀j,
   (phase C c n).val*(warm w).height (phase C c n) ((l.game C n).lot j)+
    (l.game C n).score j≤((l.pay (compRate w c)).game C n).score j:=by
 have menu (m:Menu S K) (j:Option m.I):∀ᶠ n in atTop,
   (phase C c n).val*(warm w).height (phase C c n) ((m.game C n).lot j)+
   (m.game C n).score j≤((m.pay (compRate w c)).game C n).score j:=by
  cases j with
  | none=>exact .of_forall fun _=>by simp [Menu.game,Menu.pay]
  | some i=>
   filter_upwards [large_date.eventually (m.card i).arch,phase_eventually C hc] with n hn hk
   let r:=(m.card i).round (date n)
   have pay_score:((m.pay (compRate w c)).game C n).score (some i)=
     ((m.card i).score (date n)+compRate w c*(m.card i).bill)/ κ n:=rfl
   refine le_trans ?_ pay_score.ge
   simp only [Menu.game,Option.elim_some,Card.stock,map_smul,
    smul_eq_mul,Air.height_pack,hk]
   let v w:=((warm w).session (phase C c n)).ht ((warm w).σ∘r.tensor)
   have est w b (h:∀ x,(warm w).v ((warm w).σ (r.tensor x))≤exp b):v w≤b:=
    ((warm w).session _).ht_le ((warm w).nz r.nonzero) h
   cases w with
   | arch σ=>
    have high:=est (.arch σ) _ (hn σ)
    dsimp only [compRate,id]
    rw [←mul_assoc]
    apply (add_le_add (mul_le_mul_of_nonneg_left high
     (by have:=κpos n;have hp:=(m.card i).pos;positivity)) (le_rfl)).trans
    apply le_of_eq
    have h1:=(m.card i).pos
    have h2:=κpos n
    have h3:0<(date n:ℝ):=by exact_mod_cast date_pos n
    field_simp
    ring
   | fin e=>
    have high:=est (.fin e) 0 fun x=>by
     rw [Real.exp_zero]
     exact finEmb_norm_le_one e.2 ⟨_,r.integral x⟩
    dsimp only [compRate]
    have:=κpos n
    have hp:=(m.card i).pos
    have hd:=date_pos n
    rw [zero_mul,add_zero]
    exact add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos (by positivity)
     (mul_nonpos_of_nonneg_of_nonpos (div_nonneg hp.le this.le) high))
 apply eventually_all.mpr
 intro j
 filter_upwards [eventually_all.mpr fun i=>menu (l.menu i) (j i)] with n hn
 simp only [game,pay,map_sum,Finset.mul_sum,←Finset.sum_add_distrib]
 exact Finset.sum_le_sum fun i _=>hn i
end
section
open OAI.NumberTheory.Transcendence.Tensor
open Real (log exp)
open Filter Topology
variable {S:Scene}{K:Type} [Field K]
open scoped Classical
lemma height_line {D V:Type}{P:Market V D} (a:Air K) (k:Temp P) (x y):
  a.height k (line K x y)=0:=by
 change a.height k ((log 2)⁻¹•lot (dpack (Layout.wire x y Bool) (wire_nz K)
  (by intro i;simp only [wire];split;exact isIntegral_one;exact isIntegral_zero)))=0
 rw [map_smul,Air.height_pack]
 have e:(⨆ i,(a.session k).v ((a.σ∘wire Bool K) i))=1:=by
  apply le_antisymm
  · refine ciSup_le (fun i=>?_)
    simp only [Function.comp_apply,wire]
    split<;> simp
  · apply le_trans _ (le_ciSup (Set.finite_range _).bddAbove (true,true))
    simp [wire]
 rw [Session.ht,e,Real.log_one,smul_zero]
lemma wire_height (C:Chart S) (a:Air K) (k:Temp C.P) (μ:Toss C.Move) (r):
  a.height k ((C.reservoir K r).stock μ)=0:=by
 simp only [Chart.reservoir,Game.stock,Toss.linear]
 refine Eq.trans (μ.avg_congr ?_) (μ.const _)
 intro m _
 cases m<;> simp [Chart.wires,Chart.base,Chart.lineV,height_line]
lemma wire_bound (K:Type) [Field K] (C:Chart S):
  ∃B,0≤B∧ ∀r μ,bulk ((C.reservoir K r).stock μ)≤B:=by
 obtain ⟨b,h⟩:=(Set.finite_range (fun m=>bulk (C.wires K m))).bddAbove
 refine ⟨|b|,abs_nonneg _,fun r μ=>?_⟩
 rw [Game.stock,Toss.linear]
 exact μ.le (fun i=>(h (Set.mem_range_self i)).trans (le_abs_self _))
variable [NumberField K]
inductive Valid:Air K→ℝ→Prop
 | base:Valid (cold K) 0
 | place (w:Place K) {c} (hc:0<c):Valid (warm w) c
lemma Valid.nn {a:Air K}{c} (h:Valid a c):0≤c:=by cases h;rfl;positivity
lemma Valid.mode {a:Air K}{c} (h:Valid a c):Mode a.σ a.v a.na c:=by
 cases h with
 | base=>exact Mode.cold (arch0 K)
 | place w hc=>
  cases w with
  | arch σ=>exact Mode.arch σ _ hc
  | fin e=>exact Mode.fin e.2 _ hc
variable (C:Chart S)
lemma solo_compare {a:Air K}{c} (hv:Valid a c):
  ∃D,∀ᶠ n in atTop,∀μ,
   |(C.reservoir K (η n)).solo a (phase C c n) μ-
    (C.reservoir K (η n)).solo (cold K) C.P.frozen μ| ≤D/date n:=by
 cases hv with
 | base=>exact ⟨0,.of_forall fun _ _=>by simp [phase_zero]⟩
 | @place w c hc=>
  obtain ⟨s,hs⟩: ∃s,w∈ spots s:=by
   cases w with
   | arch=>exact ⟨∅,by simp⟩
   | fin e=>exact ⟨{e},by simp⟩
  obtain ⟨B,hB,bd⟩:=wire_bound K C
  let d:=c*C.P.tax*B
  have dn:0≤d:=by unfold d;have:=C.P.tax_pos;positivity
  refine ⟨((spots s).card+1)*d,?_⟩
  filter_upwards [phase_eventually C hc.le] with n hn μ
  let x:=(C.reservoir K (η n)).stock μ
  have hx:=(C.reservoir K (η n)).stock_nn μ
  have err (v):
    0≤((cold K).Q C.P.frozen x+d/date n)-(warm v).Q (phase C c n) x:=by
   have:=(warm v).Q_upper (phase C c n) hx
   rw [wire_height,hn] at this
   unfold d
   have hn':=mul_le_mul_of_nonneg_left (bd (η n) μ)
    (show 0≤c/(date n:ℝ)*C.P.tax by have:=C.P.tax_pos;positivity)
   simp only [div_eq_mul_inv] at hn' this ⊢
   linarith only [this,hn']
  have one:=Finset.single_le_sum (fun v _=>err v) hs
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,
   Finset.sum_const (b:=d/date n),nsmul_eq_mul] at one
  simp only [Game.solo,add_sub_add_right_eq_sub]
  change |(warm w).Q _ x-(cold K).Q _ x| ≤_
  have hprod:=Air.Q_product _ (phase_pos C hc n) s (show 0≤x from hx)
  have hp:0≤d/(date n:ℝ):=by positivity
  have hp':=mul_nonneg (Nat.cast_nonneg (α:=ℝ) (spots s).card) hp
  have he:=err w
  simp only [div_eq_mul_inv] at one he hp hp' ⊢
  rw [abs_le]
  constructor<;>linarith only [he,one,hprod,hp,hp']
def baseline (K:Type) [Field K][NumberField K] (n:ℕ):=
 (C.reservoir K (η n)).pot (Game.zero C.Site K) (cold K) C.P.frozen
def book (a:Air K) (c:ℝ) (l:Listing S K) (n:ℕ):ℝ:=
 κ n*((C.reservoir K (η n)).pot (l.game C n) a (phase C c n)-
  baseline C K n)
lemma κ_small (D:ℝ):Tendsto (fun n=>κ n*(D/date n)) atTop (𝓝 0):=by
 have e n:κ n*(D/date n)=D/N n^2:=by
  have h:=Npos n
  rw [κ,date_eq];field_simp
 simp_rw [e]
 exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide)).comp large_N)
lemma book_empty {a:Air K}{c} (hv:Valid a c):
  Tendsto (book C a c Listing.empty) atTop (𝓝 0):=by
 obtain ⟨D,hD⟩:=solo_compare C hv
 apply squeeze_zero_norm' (a:=fun n=>κ n*(D/date n)) _ (κ_small D)
 filter_upwards [hD] with n hn
 let G:=C.reservoir K (η n)
 let H:=(Listing.empty (K:=K)).game C n
 let k:=phase C c n
 have e (μ ν):G.winnings H a k μ ν= G.solo a k μ:=by
  have h1:H.lot= fun _=>0:=by
   funext i
   simp [H,Listing.game,Listing.empty]
   exact Finset.sum_eq_zero fun j _=>Empty.elim j
  have h2:H.score= fun _=>0:=by
   funext i
   simp [H,Listing.game,Listing.empty]
   exact Finset.sum_eq_zero fun j _=>Empty.elim j
  simp [Game.winnings,Game.solo,Game.stock,h1,h2,Toss.const]
 rw [book,Real.norm_eq_abs,abs_mul,abs_of_pos (κpos n)]
 apply mul_le_mul_of_nonneg_left _ (κpos n).le
 obtain ⟨μ,ν,he⟩:=G.pot_attained H a k
 obtain ⟨v,hv⟩:=G.solo_attained (cold K) C.P.frozen
 unfold baseline
 rw [abs_le]
 constructor<;>linarith only [he,hv,(abs_le.mp (hn v)).1,(abs_le.mp (hn μ)).2,
  e μ ν,e v ν,G.solo_le (cold K) C.P.frozen μ,G.le_pot H a k v ν]
lemma book_product (l:Listing S K) {c} (hc:0<c) (n:ℕ) (s:Finset (FinPlace K)):
  ∑_∈ spots s,book C (cold K) 0 l n≤ ∑w∈ spots s,book C (warm w) c l n:=by
 simp only [book,phase_zero,←Finset.mul_sum,Finset.sum_sub_distrib]
 apply mul_le_mul_of_nonneg_left _ (κpos n).le
 exact sub_le_sub (Game.pot_product _ _ _ (phase_pos C hc n) s) (le_refl _)
lemma book_upper (l:Listing S K) {c} (hc:0<c) (w:Place K) {δ} (hδ:0< δ):
  ∀ᶠ n in atTop,book C (warm w) c l n≤
   book C (cold K) 0 (l.pay (compRate w c)) n+ δ:=by
 obtain ⟨B,_,hB⟩:=wire_bound K C
 obtain ⟨b,bn,hb⟩:=l.small C
 let D:=c*C.P.tax*(B+b)
 filter_upwards [l.compensate C w hc.le,phase_eventually C hc.le,hb,
  (κ_small D).eventually (ge_mem_nhds hδ)] with n cost temp bd small
 let G:=C.reservoir K (η n)
 let H:=l.game C n
 let H':Game _ _ l.Acts:=(l.pay (compRate w c)).game C n
 let k:=phase C c n
 obtain ⟨μ,ν,eq⟩:=G.pot_attained H (warm w) k
 have le:=G.le_pot H' (cold K) C.P.frozen μ ν
 rw [Game.winnings,show H'.stock=H.stock from rfl] at le
 have charge:
   k.val*(warm w).height k (H.stock ν)+ ν.avg H.score≤ ν.avg H'.score:=by
  rw [Game.stock,Toss.linear,←Toss.mul,←Toss.add]
  exact ν.mono cost
 have size:bulk (G.stock μ+H.stock ν)≤B+b:=by
  rw [map_add]
  apply add_le_add (hB _ _)
  rw [Game.stock,Toss.linear]
  apply le_trans (ν.le bd)
  have:N n≤ κ n:=le_self_pow₀ (by unfold N;linarith) (by decide)
  exact mul_le_of_le_one_right bn (by exact (div_le_one (κpos n)).mpr this)
 have up:=(warm w).Q_upper k (add_nonneg (G.stock_nn μ) (H.stock_nn ν))
 have zero:(warm w).height k (G.stock μ)=0:=wire_height ..
 rw [map_add,zero,zero_add,mul_add,←mul_assoc _ C.P.tax] at up
 have error:k.val*C.P.tax*bulk (G.stock μ+H.stock ν)≤D/date n:=by
  unfold D
  apply (mul_le_mul_of_nonneg_left size (mul_nonneg k.property.1 C.P.tax_pos.le)).trans_eq
  rw [show k.val=_ from temp]
  ring
 have bound:G.pot H (warm w) k≤ G.pot H' (cold K) C.P.frozen+D/date n:=by
  rw [Game.winnings] at eq
  linarith only [eq,le,charge,error,up]
 rw [book,book,phase_zero]
 change κ n*(G.pot H (warm w) k-_)≤ κ n*(G.pot H' (cold K) C.P.frozen-_)+_
 linarith only [mul_le_mul_of_nonneg_left bound (κpos n).le,small]
lemma slack (b d:ℝ):
  ∀ᶠ n in atTop,b*(N n/ κ n)+d/date n≤ η n/10:=by
 have t:Tendsto (fun n=>b/N n+d* η n) atTop (𝓝 0):=by
  simpa using (tendsto_const_nhds (x:=b) |>.div_atTop large_N).add (small_η.const_mul d)
 filter_upwards [t.eventually (ge_mem_nhds (by norm_num:(0:ℝ)<1/10))] with n hn
 have h:=mul_le_mul_of_nonneg_right hn (ηpos n).le
 rw [show 1/10* η n= η n/10 by ring] at h
 apply h.trans_eq'
 have hp:=Npos n
 rw [date_eq,κ,η];field_simp
lemma book_difference {a:Air K}{c} (hv:Valid a c)
  (l l':Listing S K):
  ∀ᶠ n in atTop,∃p:LocalPrice C a c n,C.Sound p.dist (η n)∧
   book C a c l n-book C a c l' n≤
    (∑i,(l.menu i).play a.σ (a.mark C n p))-
    (∑i,(l'.menu i).play a.σ (a.mark C n p))+ η n:=by
 obtain ⟨D,hD⟩:=solo_compare C hv
 obtain ⟨b,hb,e⟩:=l.small C
 obtain ⟨b',hb',e'⟩:=l'.small C
 filter_upwards [hD,e,e',slack (C.P.spread*(b+b')) (2*D),
  small_η.eventually (ge_mem_nhds C.pos),phase_eventually C hv.nn] with n bd s s' err small temp
 have diff:=Game.difference (C.reservoir K (η n)) (l.game C n) (l'.game C n)
  a (phase C c n) (B:=(b+b')*(N n/ κ n))
  (fun j=>(s j).trans (mul_le_mul_of_nonneg_right (by exact le_add_of_nonneg_right hb') (div_nonneg (Npos n).le (κpos n).le)))
  (fun j=>(s' j).trans (mul_le_mul_of_nonneg_right (by exact le_add_of_nonneg_left hb) (div_nonneg (Npos n).le (κpos n).le)))
  (sub_lt_self _ (by exact div_pos (ηpos n) (κpos n):0< η n/ κ n))
 rw [temp] at diff
 obtain ⟨p,μ,near,maximal,val⟩:=diff
 have stay:μ .stay≠0:=C.interior (K:=K) μ (ηpos n) small (fun ν=>by
  have h₁:=near ν
  have h₂:=(abs_le.mp (bd μ)).2
  have h₃:=(abs_le.mp (bd ν)).1
  simp only [div_eq_mul_inv] at err h₁ h₂ h₃
  linarith only [err,h₁,h₂,h₃])
 refine ⟨p,C.sound a p (ηpos n).le (μ.maximal maximal stay),?_⟩
 rw [←Listing.play,←Listing.play]
 unfold book
 have h:=mul_le_mul_of_nonneg_left val (κpos n).le
 rw [mul_sub,mul_div_cancel₀ _ (κpos n).ne'] at h
 linarith only [h]
omit [NumberField K] in
lemma local_nonempty {a:Air K}{c} (hc:0≤c) (n):Nonempty (LocalPrice C a c n):=by
 let k:Temp C.P:=⟨C.P.μ,C.P.μpos.le,le_rfl⟩
 let G:=Game.zero C.Site K
 obtain ⟨p,_⟩:=G.winner G a k
 let d:=(c/date n)/k.val
 have hk:0<k.val:=C.P.μpos
 unfold LocalPrice
 rw [←show d*k.val=c/date n from div_mul_cancel₀ _ hk.ne']
 exact ⟨p.scale (div_nonneg (by positivity) hk.le)⟩
end
section
open OAI.NumberTheory.Transcendence.Tensor
open Real (log exp)
open Filter Topology
variable {S:Scene}{K:Type} [Field K]
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical
lemma cool {D ι:Type} [Fintype D][Nonempty D]
  {v:AbsoluteValue K ℝ}{na:Bool}{k:ι→ℝ}
  (arch:na= false→ ∀n:ℕ,v n=n)
  (u:Ultrafilter ι) (p:∀ i,QPrice D v na (k i))
  (hk:Tendsto k u (𝓝 0))
  (z:D) (hb:∀ x,∃B,∀ᶠ i in u.toFilter,(p i).dist z x≤B):
  ∃W:Finset D→ℝ,∃q:Price W (trivAV K),
    ∀x y,Tendsto (fun i=>(p i).dist x y) u (𝓝 (q.d x y)):=by
 choose B hB using hb
 let b:=B z+ ∑x,B x
 have width:∀ᶠ i in u.toFilter,(p i).width Finset.univ≤b:=by
  filter_upwards [eventually_all.mpr hB] with i hi
  exact ((p i).width_le_star z _).trans
    (add_le_add (hi z) (Finset.sum_le_sum fun x _=>hi x))
 have entry (c:WithBot ℝ):
    Tendsto (fun i=>scaleBot (k i) c) u (𝓝 (scaleBot 0 c)):=by
  induction c with
  | bot=>simp
  | coe x=>
    simp only [scaleBot_coe]
    exact (WithBot.isEmbedding_coe.continuous.tendsto _).comp (hk.mul_const x)
 let val {X:Type} [Finite X] (L:Layout D X) (T):=
  limUnder u (fun i=>(p i).val L T)
 have tend {X:Type} [Finite X] (L:Layout D X) (T):
    Tendsto (fun i=>(p i).val L T) u (𝓝 (val L T)):=by
  have cap (c):∀ᶠ i in u.toFilter,scaleBot (k i) c≤(↑(1:ℝ):WithBot ℝ):=
    (entry c).eventually (ge_mem_nhds (by
      induction c<;> simp [scaleBot]))
  have bv:∀ᶠ i in u.toFilter,(p i).val L T∈ Set.Icc ⊥ ((↑(1:ℝ):WithBot ℝ)+(↑(b*fmt X):WithBot ℝ)):=by
    filter_upwards [width,eventually_all.mpr fun x=>cap (logBot (v (T x)))] with i hi e
    refine ⟨bot_le,?_⟩
    exact ((p i).val_le_of_entry_le Finset.univ_nonempty (by simp) e).trans
      (add_le_add le_rfl (WithBot.coe_le_coe.mpr (mul_le_mul_of_nonneg_right hi (fmt_nonneg _))))
  obtain ⟨y,_,hy⟩:=isCompact_Icc.ultrafilter_le_nhds (u.map _) (le_principal_iff.mpr bv)
  exact tendsto_nhds_limUnder ⟨y,hy⟩
 let Q:QPrice D v true 0:={
  val
  val_eq_bot:=by
    intro X _ L T
    constructor
    · intro h
      funext x
      have:=le_of_tendsto_of_tendsto' (entry _) (tend L T) fun i=>(p i).entry_le_val L T x
      simpa [h] using this
    · rintro rfl
      exact tendsto_nhds_unique (tend L _) (by simp)
  val_tmul:=fun L N T U=>tendsto_nhds_unique (tend ..)
    (by simpa only [QPrice.val_tmul] using (tend L T).add (tend N U))
  val_smul:=fun L c T=>tendsto_nhds_unique (tend ..)
    (by simpa only [QPrice.val_smul] using (entry (logBot (v c))).add (tend L T))
  mono_kernel:=by
    intro X Y _ _ L M T U f hf hi h
    cases na
    · have a:=arch rfl (Fintype.card Y+1)
      have z0:scaleBot 0 (logBot (v (Fintype.card Y+1:ℕ)))=0:=by
       rw [a,logBot_of_ne_zero (by positivity),scaleBot_coe,zero_mul,WithBot.coe_zero]
      rw [←zero_add (val L T),←z0]
      refine le_of_tendsto_of_tendsto' (tend ..) ((entry _).add (tend ..)) (fun i=>?_)
      refine (p i).bounded_kernel _ hf (fun x=>ColumnBound.false_iff.mpr ?_) h
      rw [a]
      exact (Finset.sum_le_sum (fun y _=>ColumnBound.true_iff.mp (hi x) y)).trans (by simp)
    · exact le_of_tendsto_of_tendsto' (tend ..) (tend ..) (fun i=>(p i).mono_kernel hf hi h)
  binary:=by
    intro _ _
    refine ⟨b*log 2,?_⟩
    intro X _ L _ T U
    refine le_of_tendsto_of_tendsto (tend ..) (((tend L T).max (tend L U)).add_const _) ?_
    filter_upwards [width] with i hi
    exact ((p i).val_add_le (L:=L) Finset.univ_nonempty (by simp) T U).trans
      (add_le_add le_rfl (WithBot.coe_le_coe.mpr (mul_le_mul_of_nonneg_right hi log2pos.le)))
 }
 have e (x):scaleBot 0 (logBot (v x))=logBot (trivAV K x):=by
  rcases eq_or_ne x 0 with rfl | h
  · simp
  rw [logBot_of_ne_zero (v.pos h).ne',scaleBot_coe]
  simp [trivAV,h]
 refine ⟨_,Q.toPrice (trivAV_ultra _) e,fun x y=>?_⟩
 have h:=tend (Layout.wire x y Bool) (wire Bool K)
 change Tendsto _ _ (𝓝 (Q.val _ _)) at h
 simp only [QPrice.val_wire,Nat.card_eq_fintype_card,Fintype.card_bool,Nat.cast_ofNat] at h
 have t:Tendsto (fun i=>(p i).dist x y*log 2) u (𝓝 (Q.dist x y*log 2)):=
  WithBot.isEmbedding_coe.tendsto_nhds_iff.mpr h
 change Tendsto _ _ (𝓝 (Q.dist x y))
 simpa [log2pos.ne'] using t.div_const (log 2)
end
section
open OAI.NumberTheory.Transcendence.Tensor
open Real (log exp)
open Filter Topology
variable {S:Scene}{K:Type} [Field K]
open OAI.NumberTheory.ExtendedRiemannHypothesis WireGeometry Set
open scoped Classical
variable [Price.Geometry]
section
variable {D:Type}{W:Finset D→ℝ}{v:AbsoluteValue K ℝ} (p:Price W v)
def OnLine (a b z:D) (x:ℝ):Prop:=p.d a z=x∧p.d z b= p.d a b-x
lemma line_bound {a b z y:D}{x r s:ℝ}
  (hl:0< p.d a b) (hz:OnLine p a b z x)
  (ha:p.d a y≤r) (hb:p.d y b≤ s):
  p.d z y^2≤
   (1-x/p.d a b)*(r^2-x^2)+(x/p.d a b)*(s^2-(p.d a b-x)^2):=by
 let t:=x/p.d a b
 have ht:t∈ Icc 0 1:=by
  exact ⟨div_nonneg (by linarith [hz.1,p.d_nonneg a z]) hl.le,
   (div_le_one hl).mpr (by linarith [hz.2,p.d_nonneg z b])⟩
 have bet:Between p.d a b z t:=by constructor<;>(unfold t;field_simp<;>linarith [hz.1,hz.2])
 have h:=Price.Geometry.cat p ht bet y
 rw [p.d_comm b y] at h
 apply h.trans
 have ee:(1-t)*r^2+t*s^2-t*(1-t)*p.d a b^2=
   (1-t)*(r^2-x^2)+t*(s^2-(p.d a b-x)^2):=by
  unfold t;field_simp;ring
 rw [←ee]
 have ha':=pow_le_pow_left₀ (p.d_nonneg ..) ha 2
 have hb':=pow_le_pow_left₀ (p.d_nonneg ..) hb 2
 exact sub_le_sub
  (add_le_add (mul_le_mul_of_nonneg_left ha' (sub_nonneg.mpr ht.2))
   (mul_le_mul_of_nonneg_left hb' ht.1)) le_rfl
lemma line_dist {a b z y:D}{x u:ℝ}
   (hl:0< p.d a b) (hz:OnLine p a b z x) (hy:OnLine p a b y u):
   p.d z y= |x-u|:=by
 apply le_antisymm
 · apply le_of_sq_le_sq _ (abs_nonneg _)
   apply (line_bound p hl hz hy.1.le hy.2.le).trans
   rw [sq_abs]
   apply le_of_eq;field_simp;ring
 rw [abs_le];constructor<;>linarith only [p.d_triangle a z y,p.d_triangle a y z,p.d_comm z y,hz.1,hy.1]
lemma line_stable {a b z y:D}{x r:ℝ}
  (hl:0< p.d a b) (hz:OnLine p a b z x) (hr:0≤r)
  (ha:p.d a y≤x+r) (hb:p.d y b≤ p.d a b-x+r):
  p.d z y^2≤(2*p.d a b+r)*r:=by
 have h0:0≤x:=hz.1 ▸ p.d_nonneg ..
 have h1:x≤ p.d a b:=by linarith only [hz.2,p.d_nonneg z b]
 let t:=x/p.d a b
 have ht:t∈ Icc 0 1:=by constructor<;>(first | exact div_nonneg h0 hl.le | exact (div_le_one hl).mpr h1)
 let k:=(2*p.d a b+r)*r
 have cap (s) (hs:s≤ p.d a b):(s+r)^2-s^2≤k:=by unfold k;linarith only [mul_le_mul_of_nonneg_right hs hr]
 apply (line_bound p hl hz ha hb).trans
 apply le_trans (add_le_add
  (mul_le_mul_of_nonneg_left (cap x h1) (sub_nonneg.mpr ht.2))
  (mul_le_mul_of_nonneg_left (cap _ (by linarith)) ht.1))
 linarith
end
omit [Price.Geometry] in
lemma pair_diff {D:Type} (d:D→D→ℝ) (comm:∀ x y,d x y=d y x)
  (tri:∀ x y z,d x z≤d x y+d y z) (x y z w):
  |d x y-d z w| ≤d x z+d y w:=by
 rw [abs_le]
 constructor<;>linarith only [comm x z,comm y w,tri x z y,tri z w y,tri z x w,tri x y w]
namespace Chart
variable (C:Chart S) (n:ℕ) {v:AbsoluteValue K ℝ}{na:Bool}{k:ℝ}
def Ready (x:S.Site):=x∈range S.core→x.1∈C.H
def shift:=10*C.R/N n^2
omit [Price.Geometry] in
lemma shift_pos:0<C.shift n:=by (unfold shift;have:=Npos n;have hR:0<C.R:=(by linarith [C.big]);positivity)
structure Close (p:QPrice C.Site v na k) (q:QPrice S.Site v na k):Prop where
 dist {x y} (hx:C.Ready x) (hy:C.Ready y):
  |q.dist x y-p.dist (C.name x) (C.name y)| ≤2*C.shift n
 real {D X:Type} [Finite X] (L:Layout D X) (T:X→K)
   (f:D→S.Site) (hf:∀ d,C.Ready (f d)):
  |q.real (L.map f) T-(p.pull C.name).real (L.map f) T| ≤C.shift n*fmt X
 core:na= true→ ∀x∈ Icc (-C.R) (C.R-1),∀y∈ Icc (-C.R) (C.R-1),
  q.dist (S.core x) (S.core y)=Dist.dist x y
def l:C.Site:= .inl C.L
def r:C.Site:= .inl C.U
omit [Price.Geometry] in
lemma Sound.length {C:Chart S}{d}{e} (h:C.Sound d e):
  C.A≤d C.l C.r∧d C.l C.r≤3*C.R:=by
 have:=h.visible C.L C.U
 rw [C.length] at this
 unfold l r
 unfold A;constructor<;>linarith only [C.small,C.big,(abs_le.mp this).1,(abs_le.mp this).2]
lemma relocate (p:QPrice C.Site v na k) (hp:C.Sound p.dist (η n))
   (hv:na= true→IsNonarchimedean v) (hk:0≤k):
   ∃q,C.Close n p q:=by
 have hs:=(C.shift_pos n).le
 cases na
 · refine ⟨p.pull C.name,?_,?_,by simp⟩
   · intro x y hx hy
     rw [QPrice.pull_dist]
     rw [sub_self,abs_zero];positivity
   · intros;rw [sub_self,abs_zero];exact mul_nonneg hs (fmt_nonneg _)
 obtain ⟨w,hw,ew⟩:=QPrice.exists_target (hv rfl) hk
 let p₀:=p.toPrice hw ew
 let d:=p.dist C.l C.r
 have low:C.A≤d:=hp.length.1
 have pos:0<d:=C.Apos.trans_le low
 have high:d≤3*C.R:=hp.length.2
 let t (x:ℝ):=min 1 (max 0 ((x+C.R)/d))
 obtain ⟨W,Q,e,b⟩:=Price.Geometry.insert_many p₀ (fun _=>C.l) (fun _=>C.r) t
   (fun _=>⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩)
 let q:=QPrice.ofPrice Q hk ew
 have eqd:q.dist=Q.d:=by
   funext x y
   exact QPrice.ofPrice_width _ _ _ (by simp)
 have ext (x y):Q.d (.inl x) (.inl y)= p.dist x y:=e.d ..
 have len:Q.d (.inl C.l) (.inl C.r)=d:=ext ..
 have hl:0<Q.d (.inl C.l) (.inl C.r):=len.symm ▸ pos
 let f (x:S.Site):C.Site⊕ ℝ:=
   if x∈range S.core then .inr x.1 else .inl (C.name x)
 have fc (x:ℝ):f (S.core x)= .inr x:=by
   unfold f;rw [ite_eq_left (mem_range_self x)];rfl
 have line x (hx:x∈ Icc (-C.R) (C.R-1)):
     OnLine Q (.inl C.l) (.inl C.r) (f (S.core x)) (x+C.R):=by
   have td:t x=(x+C.R)/d:=by
     unfold t
     rw [max_eq_right (by exact div_nonneg (by linarith [hx.1]) pos.le),min_eq_right (by apply (div_le_one pos).mpr;unfold A at low;linarith [hx.2,C.small])]
   rw [fc]
   obtain ⟨h1,h2⟩:=b x
   constructor
   · rw [h1,len,td];field_simp
   rw [h2,len,td];field_simp<;>ring
 have move (x) (hx:C.Ready x):
     Q.d (f x) (.inl (C.name x))≤C.shift n:=by
   by_cases h:x∈range S.core
   swap
   · unfold f;rwa [ite_eq_right h,Q.d_self]
   obtain ⟨y,rfl⟩:=h
   let z:C.H:=⟨y,hx (mem_range_self _)⟩
   change Q.d (f (S.core z)) (.inl (C.name (S.core z)))≤_
   rw [C.name_core _ z.property]
   refine le_of_sq_le_sq ((line_stable Q hl
     (line _ ⟨(C.lo z).le,(C.hi z).le⟩) (ηpos n).le
     (by rw [ext];exact hp.left z)
     (by rw [ext,ext];exact hp.right z)).trans ?_) hs
   have hn:η n≤1:=inv_le_one_of_one_le₀ (one_le_pow₀ (by unfold N;linarith))
   rw [len,show C.shift n^2=(10*C.R)^2* η n by unfold shift η;ring]
   exact mul_le_mul_of_nonneg_right (by nlinarith [C.big]) (ηpos n).le
 refine ⟨q.pull f,?_,?_,?_⟩
 · intro x y hx hy
   rw [QPrice.pull_dist,eqd,←ext]
   apply (pair_diff _ Q.d_comm Q.d_triangle ..).trans
   exact (add_le_add (move x hx) (move y hy)).trans_eq (two_mul _).symm
 · intro D X _ L T g hg
   have real (M:Layout C.Site X):q.real (M.map Sum.inl) T= p.real M T:=
     congrArg (WithBot.unbotD 0) (e M T)
   rw [QPrice.pull_real,QPrice.pull_real,←real]
   simp only [←Layout.map_comp]
   exact q.move_le _ _ _ _ (by rw [eqd];exact fun i _=>move _ (hg i))
 · intro _ x hx y hy
   rw [QPrice.pull_dist,eqd,line_dist Q hl (line x hx) (line y hy),add_sub_add_right_eq_sub,Real.dist_eq]
end Chart
end
end RankCircuits.PF
namespace RankCircuits.Por
section
open Growth NSA St MeasureTheory Velo
open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
variable [PlaceAPI]
 {z:Archive}{F:Cab z}{ξ ε:(Hf ℝ)}{r:Grove}
section
omit [PlaceAPI]
variable {G:Scale}{κC:HX.Sig G}{C:HX G κC} [C.Rolls] {X Y:C.Obj}
set_option synthInstance.maxSize 2048 in
lemma roll_dead {f:(HX.Hom (X) (Y))} (s:f.Surjective) {t}
  (p:X.rollIm t≤ f.ker):Y.rollIm t= ⊥:=by
 rw [←Hom.preimage_bot,←Hom.image_le,Hom.image_rollIm,
   s.range,Sub.roll_top] at p
 exact bot_unique p
set_option synthInstance.maxSize 2048 in
lemma dead_image {t} (e:Y.rollIm t= ⊥) (f:(HX.Hom (X) (Y))) (U):
  f.image (VF.seen t U)= f.image U:=by
 rw [VF.seen,f.image_sup,Hom.image_rollIm]
 apply sup_eq_left.mpr
 exact (Sub.roll_le_rollIm ..).trans (by rw [e];exact bot_le)
end
namespace Stage
variable (S:Stage F ξ ε r)
 {a b:Slot}{i j:ℤ}{w h:(Hf ℝ)}
set_option synthInstance.maxSize 2048 in
abbrev reel (_S:Stage F ξ ε r) (w t):=(F.ret y₀).reel r.p w (t/ ε⁻¹)
private lemma resGrow93 {A:Scale}{a b:NSA.fixed ℝ} (u:Grow 2 a b) (h:A.Mod b):
  Grow 2 (A.res a) (A.res b):=by
 have f:A.Mod a:=Grow.trans u.weaken h
 have t:A.Mod 2:=by simpa only [one_add_one_eq_two] using A.mod_one.add A.mod_one
 obtain ⟨n,hn⟩:=u
 have q:=t.max t.abs
 have r:=(Scale.res_le_iff f.abs ((q.pow n).mul h.abs)).mpr (AlmostLE.of_le hn)
 refine ⟨n,?_⟩
 rw [Scale.res_abs f,Scale.res_mul (q.pow n) h.abs,Scale.res_pow q,Scale.res_max t t.abs,
  Scale.res_abs t,Scale.res_abs h] at r
 simpa only [Scale.res_ofNat] using r
private lemma inv93 {x k:NSA.fixed ℝ} (p:0<x) (a:Grow k 1 x):
  Grow k x⁻¹ 1:=by
 obtain ⟨n,h⟩:=a
 refine ⟨n,?_⟩
 rw [abs_inv,abs_one,mul_one,inv_le_iff_one_le_mul₀ (abs_pos.mpr p.ne')]
 simpa only [abs_one,mul_comm] using h
private lemma step93 {x t:NSA.fixed ℝ} (D:Step t) (X:Size x t):
  VF.Regular x:=by
 have q:(QS 1000).Mod (Q 1000):=(QS_cmp 1000).2
 have y:gS.Mod (Q 1000):=q.mono (QS_strictMono.monotone (by decide:1000≤1000000))
 have h2:gS.Mod 2:=by simpa only [one_add_one_eq_two] using gS.mod_one.add gS.mod_one
 exact ⟨X.1,(X.2.1.trans D.2.1).weaken,
  (inv93 X.1 (D.2.2.trans X.2.2.weaken)).mono_scale (h2.max y.abs)⟩
omit [PlaceAPI] in
private lemma res93 {x:NSA.fixed ℝ} (m:gS.Mod x) (z:Archive):
  gS.Mod (z.main.G.res x).val:=by
 have a:gS.Tiny (x-(z.main.G.res x).val):=
  Scale.Tiny.mono (G:=z.main.G) (Scale.res_approx (m.mono (VF.gS_G z))) (VF.gS_G z)
 simpa only [sub_sub_cancel] using m.sub a.mod
private lemma fare93 {x y t:NSA.fixed ℝ} (D:Step t) (X:Size x t)
   {k:Scale} (p:gS≤k) (l:k.Tiny (x-y)):Size y t:=by
 have a:=step93 D X
 have v:=((l.mono p).abs.mul_mod a.2.2)
 have positive:0<x:=a.1
 have w:=(v.add v).abs_lt
 rw [abs_one,abs_of_nonneg (by positivity:0≤ |x-y| *x⁻¹+ |x-y| *x⁻¹),
   ←add_mul,←div_eq_mul_inv,div_lt_one a.1] at w
 have j:=le_abs_self (x-y)
 have i:=neg_le_abs (x-y)
 have u:0<y:=by linarith
 refine ⟨u,?_,X.2.2.trans ?_⟩
 · apply Grow.trans (y:=x+x) _ (X.2.1.add X.2.1)
   apply Grow.of_abs_le
   rw [abs_of_pos u,abs_of_pos (add_pos X.1 X.1)]
   linarith
 · apply Grow.trans (y:=y+y) _ ((Grow.refl y).add (Grow.refl y))
   apply Grow.of_abs_le
   rw [abs_of_pos X.1,abs_of_pos (add_pos u u)]
   linarith
include S
set_option synthInstance.maxSize 2048 in
lemma regular (W:Size w ε):VF.Regular w:=step93 S.e W
set_option synthInstance.maxSize 2048 in
lemma inspect (H:Size h ε):VF.Inspection z r.p h:=
 ⟨S.has,r.num.2.1.weaken,H.1.le,(S.regular H).2.1⟩
variable {X:z.main.H.Obj}
set_option synthInstance.maxSize 2048 in
lemma ey (ha:r.Tag ε i a) (W:Size w ε) (H:Size h ε) (l:a.t*r.p.log≤w) (t):
  (HX.EqAt (NSA.Scale.eye (gS) _) (VF.seen (z.main.G.res h) ((z.main.ey a r.p w).image (S.reel w t))) (VF.seen (z.main.G.res h) ((S.root ha).flag.cut t))):=by
 rw [S.root_cut,S.cut_cold]
 exact S.dawn.ey_reel (S.inspect H) (S.sound ha) (S.regular W).sized (RankCircuits.Growth.AlmostLE.of_le l) _
set_option synthInstance.maxSize 2048 in
lemma ey_image (ha:r.Tag ε i a) (f:(HX.Hom (r.full z.main a) (X)))
  (W:Size w ε) (l:a.t*r.p.log≤w)
  (H:Size h ε) (e:X.rollIm (z.main.G.res h)= ⊥) (t):
  (HX.EqAt (NSA.Scale.eye (gS) _) ((f.comp (z.main.ey a r.p w)).image (S.reel w t)) (f.image ((S.root ha).flag.cut t))):=by
 simpa only [Hom.image_comp,dead_image e] using ee_image f (S.ey ha W H l t)
set_option synthInstance.maxSize 2048 in
lemma root_agree (ha:r.Tag ε i a) (hb:r.Tag ε j b)
  {f:(HX.Hom (r.full z.main a) (X))}{g:(HX.Hom (r.full z.main b) (X))}
  (H:Size h ε) (e:X.rollIm (z.main.G.res h)= ⊥)
  (p:∀ x,z.main.Width x→f.comp (z.main.ey a r.p x)= g.comp (z.main.ey b r.p x))
  (t):
  (HX.EqAt (NSA.Scale.eye (gS) _) (f.image ((S.root ha).flag.cut t)) (g.image ((S.root hb).flag.cut t))):=by
 have W:Size (a.t*r.p.log+b.t*r.p.log) ε:=(S.width ha).plus (S.width hb)
 refine (S.ey_image ha f W (le_add_of_nonneg_right (S.width hb).1.le) H e t).symm.trans ?_
 rw [p _ ((S.regular W).width z)]
 exact S.ey_image hb g W (le_add_of_nonneg_left (S.width ha).1.le) H e t
set_option synthInstance.maxSize 2048 in
lemma res_wire (ha:r.Tag ε i a) (hb:r.Tag ε i b) (l:b≤a)
  (H:Size h ε) (e:X.rollIm (z.main.G.res h)= ⊥)
  {M:S.Machine X}{g} (p:Wire (S.root hb) M g):
  Wire (S.root ha) M (g.comp (z.main.resY a b r.p .canon)):=by
 refine ⟨p.epi.comp (z.main.resY_surj_canon (S.live ha) l S.has),
  p.link.comp (((S.land ha).link_res l (S.land hb)).retag _),fun t=>?_⟩
 apply EqAt.trans _ (p.cut t)
 apply S.root_agree ha hb H e
 intro x hx
 rw [Hom.comp_assoc,z.main.resY_ey (S.live ha) l S.has hx]
set_option synthInstance.maxSize 2048 in
lemma bar_res (ha:r.Tag ε i a) (hb:r.Tag ε i b) (l:b≤a) (H:Size h ε):
  Bridge (S.bar ha H) (S.bar hb H) ((z.main.resY a b r.p .canon).bar (z.main.G.res h)):=by
 unfold bar
 apply Wire.bridge
 apply (S.inlet ha h).cancel
 convert S.res_wire ha hb l H (S.bar_block hb H).free.kill (S.inlet hb h) using 1
 apply Hom.ext;intro;rw [Hom.comp_apply,Hom.comp_apply];exact Hom.bar_toBar ..
variable (ha:r.Tag ε i a) (hb:r.Tag ε j b) (ij:i<j)
include ha hb ij
set_option synthInstance.maxSize 2048 in
lemma lens_dead:(z.main.Lens a b r.p).rollIm (z.main.G.res (S.kill a b))= ⊥:=
 roll_dead (S.lo_wire ha hb ij).epi (S.killed ha hb ij)
set_option synthInstance.maxSize 2048 in
lemma hi_wire:Wire (S.root hb) (S.lensM ha hb ij) (z.main.hi a b r.p):=
 ⟨z.main.hi_surj (S.pairing ha hb ij),S.hi_link ha hb ij,fun t=>
   (S.root_agree hb ha (S.kill_size ha hb) (S.lens_dead ha hb ij)
     (fun _ h=>(z.main.lo_ey (S.pairing ha hb ij) h).symm) t).trans
    ((S.lo_wire ha hb ij).cut t)⟩
set_option synthInstance.maxSize 2048 in
lemma hi (H:Size h ε) (f:(HX.Hom (r.tube z.main b h) (z.main.Lens a b r.p)))
  (e:f.comp (r.into z.main b h)=z.main.hi a b r.p):
  Bridge (S.bar hb H) (S.lens ha hb ij) f:=
 ((S.inlet hb h).cancel (by rw [e];exact S.hi_wire ha hb ij)).bridge
set_option synthInstance.maxSize 2048 in
lemma focus {a' b'} (ha':r.Tag ε i a') (hb':r.Tag ε j b') (la:a'≤a) (lb:b'≤b):
  Bridge (S.lens ha hb ij) (S.lens ha' hb' ij) (z.main.focus a b a' b' r.p):=by
 unfold lens
 apply Wire.bridge
 apply (S.lo_wire ha hb ij).cancel
 rw [(z.main.focus_comm (S.pairing ha hb ij) la lb (S.pairing ha' hb' ij)).1]
 exact S.res_wire ha ha' la (S.kill_size ha' hb') (S.lens_dead ha' hb' ij)
  (S.lo_wire ha' hb' ij)
end Stage
end
section
open Growth NSA St MeasureTheory Velo
open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
variable [PlaceAPI]
 {z:Archive}{F:Cab z}{ξ ε:(Hf ℝ)}{r:Grove}
set_option synthInstance.maxSize 2048 in
abbrev Grove.room (r:Grove) (z:Station) (w h):=(r.pane w h).chamber z
namespace Stage
variable (S:Stage F ξ ε r)
 {a b:Slot}{i j:ℤ}{w h:(Hf ℝ)}
set_option synthInstance.maxSize 2048 in
lemma shutter_ker (ha:r.Tag ε i a) (f:(r.pane w h).Fits z.main a) {e}
  (bill:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z.main.sharp.v) (w) (z.main.fare r.p (e:(Hf ℕ)))):
  ((r.pane w h).shutter z.main a).ker=
   ((S.root ha).deck.depth e).range⊔(r.full z.main a).rollIm (z.main.G.res h):=by
 rw [f.shutter_ker bill,f.ok.depth,S.root_depth]
set_option synthInstance.maxSize 2048 in
private lemma relay (K:Deck z r.p (r.room z.main w h))
  (ha:r.Tag ε i a) (hb:r.Tag ε j b)
  (f:(r.pane w h).Fits z.main a) (g:(r.pane w h).Fits z.main b) (ij:i<j):
  (S.root ha).deck.Link K ((r.pane w h).shutter z.main a)↔
   (S.root hb).deck.Link K ((r.pane w h).shutter z.main b):=by
 have pair:=S.pairing ha hb ij
 have see:(r.pane w h).Sees z.main a b:=⟨f,g,_,pair⟩
 rw [←see.iris_lo,←see.iris_hi]
 have l:=(S.lo_wire ha hb ij).link
 have k:=S.hi_link ha hb ij
 exact ⟨fun h=>(l.cancel (z.main.lo_surj pair) h).comp k,
  fun h=>(k.cancel (z.main.hi_surj pair) h).comp l⟩
variable (W:Size w ε) (H:Size h ε)
include W H
set_option synthInstance.maxSize 2048 in
lemma exists_deck:
  ∃K:Deck z r.p (r.room z.main w h),
   ∀{i a} (ha:r.Tag ε i a),(r.pane w h).Fits z.main a→
    (S.root ha).deck.Link K ((r.pane w h).shutter z.main a):=by
 obtain ⟨a,ha,f,_⟩:=S.fitting W H 0
 have closed:(S.root ha).deck.Closed ((r.pane w h).shutter z.main a).ker:=by
  rw [S.shutter_ker ha f f.ok.step]
  exact .sup ((S.root ha).deck.link_depth _).closed_range (closed_rollIm ..)
 refine ⟨(S.root ha).deck.down f.shutter_surj closed,?_⟩
 intro j b hb g
 obtain ⟨c,hc,k,_⟩:=S.fitting W H (max 0 j+1)
 rw [S.relay _ hb hc g k (by omega),←S.relay _ ha hc f k (by omega)]
 exact Deck.link_down ..
set_option synthInstance.maxSize 2048 in
def rectM:S.Machine (r.room z.main w h) where
 deck:=(S.exists_deck W H).choose
 flag:=(r.pane w h).plate z.main (S.sectionY w)
 fit:=by
  rw [(S.ok W H).plate_eq]
  exact (S.section_fits _).map _
set_option synthInstance.maxSize 2048 in
lemma shutter_link (ha:r.Tag ε i a) (f:(r.pane w h).Fits z.main a):
  (S.root ha).deck.Link (S.rectM W H).deck ((r.pane w h).shutter z.main a):=
 (S.exists_deck W H).choose_spec ha f
set_option synthInstance.maxSize 2048 in
lemma rect_block:S.Block w h (r.room z.main w h):=by
 refine ⟨W,H,?_⟩
 have u:=S.ok W H
 have x:=u.free
 rw [u.depth] at x
 exact x
set_option synthInstance.maxSize 2048 in
def rect:Body S.board (r.room z.main w h):=
 (S.rectM W H).body (S.rect_block W H).sized
set_option synthInstance.maxSize 2048 in
lemma rect_mass:(S.rect W H).mass= span ε w*span ε h:=
 (S.rect_block W H).mass _
set_option synthInstance.maxSize 2048 in
lemma rect_cut (t):
  (S.rect W H).base.cut t=
   (r.pane w h).plateCut z.main ((S.sectionY w).cut t):=
 (S.ok W H).cut_plate _ _
end Stage
end
section
open Growth NSA St MeasureTheory Velo
open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
variable [PlaceAPI]
 {z:Archive}{F:Cab z}{ξ ε:(Hf ℝ)}{r:Grove}
namespace Stage
variable (S:Stage F ξ ε r)
 {a b:Slot}{i j:ℤ}{w h:(Hf ℝ)}
omit [PlaceAPI] in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1400000 in
private lemma approximate {v:z.main.G.R}{x y:(Hf ℝ)}
  (X:gS.Mod x) (Y:gS.Mod y)
  (m:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (gS.v) (v.val) (x*y)):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z.main.G.res gS.v) (v) (z.main.G.res x*z.main.G.res y):=by
 have k:=VF.gS_G z
 rw [←Scale.res_mul (X.mono k) (Y.mono k)]
 have a:gS.Tiny (x*y-(z.main.G.res (x*y)).val):=
  Scale.Tiny.mono (G:=z.main.G) (Scale.res_approx ((X.mul Y).mono k)) k
 have d:gS.Tiny (v.val-(z.main.G.res (x*y)).val):=by
  simpa only [sub_add_sub_cancel] using (Scale.Tiny.add m a)
 intro bad
 exact d (Grow.change (show Grow (z.main.G.res gS.v).val 1
  (v.val-(z.main.G.res (x*y)).val) from bad) (res93 (show gS.Mod gS.v from Scale.mod_iff.mpr ⟨1,by rw [pow_one,abs_of_pos gS.v_pos]⟩) z))
set_option synthInstance.maxSize 2048 in
abbrev film (_S:Stage F ξ ε r) (w):=z.main.arc r.p w r.a r.b
set_option synthInstance.maxSize 2048 in
def dens (_S:Stage F ξ ε r) (t):=
 z.main.G.res ((F.ret y₀).density (t/ ε⁻¹))
set_option synthInstance.maxSize 2048 in
lemma arc_tag (W:Size w ε) (ha:r.Tag ε i a):
  z.main.arc r.p w a.a a.b= S.film w:=
 (S.ok W W).arc (ha.aligned w w) ((S.regular W).width z)
include S
set_option synthInstance.maxSize 2048 in
lemma range_free (W:Size w ε):
  (S.film w).range.Free z.main.B (S.rate w):=by
 have o:=S.ok W W
 exact z.main.arc_free o.has ((S.regular W).width z) o.pos o.le o.band
set_option synthInstance.maxSize 2048 in
lemma density_slot (ha:r.Tag ε i a) (t):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z.main.G.res gS.v) (((S.cold a).cut t).dim) (S.rate (a.t*r.p.log)*S.dens t):=by
 have m:gS.Mod a.mu:=by
  apply (S.sound ha).1.2.2.mul
  exact Grow.of_abs_le (by rw [abs_of_pos a.ell_pos,abs_one];exact a.ell_lt.le)
 rw [S.cut_cold,S.rate_bar ha,dens]
 let u:=t/ ε⁻¹
 have d:=((F.ret y₀).density_bound u).2.2
 have q:=S.dawn.densityY (VF.good_pin (S.sound ha)) m u
 exact approximate m d q
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1400000 in
lemma reel_arc (W:Size w ε) (H:Size h ε) (t):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z.main.G.res gS.v) (VF.mass (z.main.G.res h) ((S.film w).image (S.reel w t))) (
   z.main.G.res h*(S.rate w*S.dens t))∧
  (HX.LeAt (NSA.Scale.eye (gS) _) ((S.film w).image (S.reel w t)) (VF.seen (z.main.G.res h) (S.reel w t))):=by
 have o:=S.ok W H
 have v:VF.SliceOK r.p r.a r.b:=⟨o.pos,o.le,o.band⟩
 obtain ⟨m,k⟩:=S.dawn.arc_reel (S.inspect H) (S.regular W) v (t/ ε⁻¹)
 refine ⟨?_,(LeAt.of_le le_sup_left).trans k⟩
 rw [mul_right_comm,mul_assoc] at m
 rw [mul_left_comm (VF.share _ _ _),←mul_assoc w] at m
 change OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (_) ((VF.mass _ ((S.film w).image (S.reel w t))).val) (h*(w*r.panelMass*_)) at m
 have d:=((F.ret y₀).density_bound (t/ ε⁻¹)).2.2
 have g:=S.e
 have p:=S.mat
 have x:=S.xi
 have b:gS.Mod (w*r.panelMass):=(S.regular W).2.1.mul (step93 x p).2.1
 rw [rate,dens,←Scale.res_mul (b.mono (VF.gS_G z)) (d.mono (VF.gS_G z))]
 exact approximate (S.regular H).2.1 (b.mul d) m
end Stage
end
section
open Growth NSA St MeasureTheory Velo
open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
variable [PlaceAPI]
 {z:Archive}{F:Cab z}{ξ ε:(Hf ℝ)}{r:Grove}
namespace Stage
variable (S:Stage F ξ ε r)
 {a b:Slot}{i j:ℤ}{w h:(Hf ℝ)}
set_option synthInstance.maxSize 2048 in
abbrev scan (_S:Stage F ξ ε r) (a:Slot) (w d):=
 (r.into z.main a d).comp (z.main.ey a r.p w)
set_option synthInstance.maxSize 2048 in
lemma scan_pass (ha:r.Tag ε i a) (W:Size w ε) (l:a.t*r.p.log≤w)
  (H:Size h ε) (t):
  (HX.LeAt (NSA.Scale.eye (gS) _) (VF.seen (z.main.G.res h) (S.reel w t)) ((S.scan a w h).preimage ((S.bar ha H).base.cut t))):=by
 rw [←Hom.image_leAt,dead_image (S.bar_block ha H).free.kill]
 exact (S.ey_image ha _ W l H (S.bar_block ha H).free.kill t).1
variable (ha:r.Tag ε i a) (hb:r.Tag ε j b) (ij:i<j)
 (W:Size w ε) (width:w=a.t*r.p.log+b.t*r.p.log)
include ha hb ij W width
set_option synthInstance.maxSize 2048 in
lemma joint {s}{x:(r.full z.main a).El s}{y:(r.full z.main b).El s}
  (match_:z.main.lo a b r.p x=z.main.hi a b r.p y):
  ∃c,(((S.film w).range).contains (c))∧z.main.ey a r.p w c=x∧z.main.ey b r.p w c=y:=by
 rw [←S.arc_tag W ha]
 exact (Aperture.lens_match_iff (S.pairing ha hb ij) ((S.regular W).width z)
  (by rw [add_mul,width]) x y).mp match_
set_option synthInstance.maxSize 2048 in
lemma suffix_range (d):
  ((HX.Obj.prod (r.tube z.main a d) (r.tube z.main b d))).rollIm (z.main.G.res (S.kill a b))≤
   ((S.scan a w d).pair (S.scan b w d)).image (S.film w).range:=by
 intro s c hc
 rw [mem_rollIm,El.exists_pair] at hc
 obtain ⟨x,y,rfl⟩:=hc
 obtain ⟨x,rfl⟩:=(S.inlet ha d).epi x
 obtain ⟨y,rfl⟩:=(S.inlet hb d).epi y
 have k (u:(z.main.Lens a b r.p).El s):u.roll (z.main.G.res (S.kill a b))=0:=by
  rw [←Sub.mem_bot,←S.lens_dead ha hb ij]
  exact mem_rollIm.mpr ⟨_,rfl⟩
 rw [El.pair_roll,←Hom.apply_roll,←Hom.apply_roll]
 obtain ⟨c,m,h,i⟩:=S.joint ha hb ij W width (x:=x.roll (z.main.G.res (S.kill a b)))
  (y:=y.roll (z.main.G.res (S.kill a b))) (by rw [Hom.apply_roll,Hom.apply_roll,k,k])
 rw [←h,←i]
 refine Hom.mem_image.mpr ⟨_,m,?_⟩
 simp [scan]
set_option synthInstance.maxSize 2048 in
lemma lift {d} (D:Size d ε) (H:Size h ε) (e:d=h+S.kill a b) (t):
   HX.LeAt (NSA.Scale.eye gS _) ((S.film w).range⊓((S.scan a w d).pair (S.scan b w d)).preimage
     (((S.bar ha D).base.cut t).prod ((S.bar hb D).base.cut t))) (VF.seen (z.main.G.res h) (S.reel w t)):=by
 have q:=S.kill_size ha hb
 have eq:z.main.G.res d=z.main.G.res h+z.main.G.res (S.kill a b):=by
   rw [e,Scale.res_add (S.mod_size H) (S.mod_size q)]
 have rate:S.rate (a.t*r.p.log)+S.rate (b.t*r.p.log)= S.rate w:=by
   rw [width,S.rate_add (S.width ha) (S.width hb)]
 have bars:=(S.bar_block ha D).free.prod (S.bar_block hb D).free
 rw [rate] at bars
 have v:=(S.bar_free ha D t).prod (S.bar_free hb D t)
 have rg:=S.suffix_range ha hb ij W width d
 refine (surcharge S.board (z.main.free_Vy S.has ((S.regular W).width z)) (S.range_free W)
   bars v (S.pos H).le (S.below H) (by rw [eq];exact le_add_of_nonneg_right (S.pos q).le)
   (by simpa only [show z.main.G.res d-z.main.G.res h=_ from (sub_eq_iff_eq_add'.mpr eq)]
    using rg)
   (.of_le ((S.film w).image_le_range (S.reel w t))) ?_ ?_).trans
   (eye_from (S.reel_arc W H t).2 (.of_le le_sup_right))
 · refine (S.reel_arc W D t).2.trans ?_
   intro x hx
   simpa using And.intro (S.scan_pass ha W (width.symm ▸ le_add_of_nonneg_right (S.width hb).1.le) D t hx) (S.scan_pass hb W (width.symm ▸ le_add_of_nonneg_left (S.width ha).1.le) D t hx)
 · have de:=AlmostEq.add (S.density_slot ha t) (S.density_slot hb t)
   rw [←add_mul,rate] at de
   have m:=(VF.edge_v (VF.gS_G z)).1
   have p:Grow (z.main.G.res gS.v).val gS.v 1:=
    Grow.trans (Grow.weaken m) (Grow.base_of_le (le_refl _))
   have v:Grow (z.main.G.res gS.v) (z.main.G.res h) 1:=
    show Grow (z.main.G.res gS.v).val (z.main.G.res h).val 1 from
     Grow.change (res93 (S.regular H).2.1 z) p
   exact AlmostEq.le (AlmostEq.trans (AlmostEq.mul_left de v)
    (AlmostEq.symm (S.reel_arc W H t).1))
set_option synthInstance.maxSize 2048 in
lemma socket (H:Size h ε) (t)
  {y:(r.full z.main b).El (gS.eye z.main.G)}
  (hy:(((S.root hb).flag.cut t).contains (y)))
  (zero:z.main.hi a b r.p y=0):
  ∃c,((VF.seen (z.main.G.res h) (S.reel w t)).contains (c))∧
    z.main.ey a r.p w c=0∧z.main.ey b r.p w c=y:=by
 obtain ⟨c,m,e,g⟩:=S.joint ha hb ij W width (x:=0) ((Hom.apply_zero _).trans zero.symm)
 let d:=h+S.kill a b
 have D:Size d ε:=H.plus (S.kill_size ha hb)
 refine ⟨c,S.lift ha hb ij W width D H rfl t (Sub.mem_inf.mpr ⟨m,?_⟩),e,g⟩
 simp [scan,e,g]
 exact Hom.mem_image.mpr ⟨_,hy,rfl⟩
end Stage
end
section
open Growth NSA St MeasureTheory Velo
open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
variable [PlaceAPI]
 {z:Archive}{F:Cab z}{ξ ε:(Hf ℝ)}{r:Grove}
namespace Stage
variable (S:Stage F ξ ε r)
 {a b:Slot}{i j:ℤ}{w h:(Hf ℝ)}
variable (W:Size w ε) (H:Size h ε)
set_option synthInstance.maxSize 2048 in
lemma rect_reel (t):
  (S.rect W H).base.cut t=((r.pane w h).panel z.main).image (S.reel w t):=by
 rw [S.rect_cut,S.cut_section]
 rfl
set_option synthInstance.maxSize 2048 in
lemma density_rect (t):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z.main.G.res gS.v) (((S.rect W H).base.cut t).dim) (S.area w h*S.dens t):=by
 rw [S.rect_reel,Aperture.panel_dim,(S.ok W H).depth,area,mul_assoc]
 exact (S.reel_arc W H t).1
set_option synthInstance.maxSize 2048 in
lemma shutter (ha:r.Tag ε i a) (f:(r.pane w h).Fits z.main a):
  Wire (S.root ha) (S.rectM W H) ((r.pane w h).shutter z.main a):=by
 refine ⟨f.shutter_surj,S.shutter_link W H ha f,fun t=>?_⟩
 have X:=S.width ha
 have dead:=(S.rect_block W H).free.kill
 apply (S.ey_image ha _ X le_rfl H dead t).symm.trans
 change (HX.EqAt (NSA.Scale.eye (gS) _) (_) ((S.rect W H).base.cut t))
 rw [S.rect_reel,f.shutter_ey f.wide f.ww,Hom.image_comp,
  ←dead_image dead,←dead_image dead _ (S.reel w t)]
 exact ee_image _ (S.dawn.cut_reel (S.inspect H) (S.regular W) (S.regular X).sized f.ww _)
set_option synthInstance.maxSize 2048 in
lemma bar_shutter (ha:r.Tag ε i a) (f:(r.pane w h).Fits z.main a)
  {d} (D:Size d ε) (u:(HX.Hom (r.tube z.main a d) (r.room z.main w h)))
  (e:u.comp (r.into z.main a d)=(r.pane w h).shutter z.main a):
  Bridge (S.bar ha D) (S.rect W H) u:=
 ((S.inlet ha d).cancel (by rw [e];exact S.shutter W H ha f)).bridge
set_option synthInstance.maxSize 2048 in
lemma hatch (ha:r.Tag ε i a) (f:(r.pane w h).Fits z.main a):
   ∃u,Bridge (S.bar ha H) (S.rect W H) u:=
 let le:=f.ok.depth.le
 ⟨f.shutterBar le,S.bar_shutter W H ha f _ _ (f.shutterBar_toBar le)⟩
variable {u d:(Hf ℝ)}
include S W H in
set_option synthInstance.maxSize 2048 in
lemma trimmer (U:Size u ε) (D:Size d ε) (x:u≤w) (y:d≤h):
 (r.pane w h).CanTrim z.main u d:=⟨S.ok W H,U.1.le,x,D.1.le,y⟩
set_option synthInstance.maxSize 2048 in
lemma trim_wire (U:Size u ε) (D:Size d ε) (x:u≤w) (y:d≤h):
  Wire (S.rectM W H) (S.rectM U D) ((r.pane w h).trim z.main u d):=by
 obtain ⟨_,ha,f,_⟩:=S.fitting W H 0
 have t:=S.trimmer W H U D x y
 apply (S.shutter W H ha f).cancel
 rw [t.trim_shutter f]
 exact S.shutter U D ha (t.crop_fits f)
set_option synthInstance.maxSize 2048 in
lemma trim (U:Size u ε) (D:Size d ε) (x:u≤w) (y:d≤h):
  Bridge (S.rect W H) (S.rect U D) ((r.pane w h).trim z.main u d):=
 (S.trim_wire W H U D x y).bridge
set_option synthInstance.maxSize 2048 in
lemma length_split {v e} (U:Size u ε) (D:Size d ε) (V:Size v ε) (E:Size e ε)
  (areas:S.area w h= S.area u d+S.area v e) (t):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (S.board.prec) (((S.rect W H).base.cut t).dim) (
   ((S.rect U D).base.cut t).dim+((S.rect V E).base.cut t).dim):=by
 refine AlmostLE.trans (AlmostEq.le (S.density_rect W H t)) ?_
 rw [areas,add_mul]
 exact AlmostEq.le (AlmostEq.symm (AlmostEq.add (S.density_rect U D t) (S.density_rect V E t)))
set_option synthInstance.maxSize 2048 in
lemma horizontal {e} (D:Size d ε) (E:Size e ε) (sum:h=d+e):
  Split (S.rect W H) (S.rect W D) (S.rect W E) ((r.pane w h).trim z.main w d):=by
 refine (S.rect_block W H).split (S.rect_block W D) (S.rect_block W E) sum
  (S.trim W H W D le_rfl (sum.symm ▸ le_add_of_nonneg_right E.1.le)) (S.trim W H W E le_rfl (sum.symm ▸ le_add_of_nonneg_left D.1.le))
  (S.length_split W H W D W E ?_)
 rw [area,area,area,sum,Scale.res_add (S.mod_size D) (S.mod_size E),add_mul]
end Stage
end
section
open Growth NSA St MeasureTheory Velo
open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
variable [PlaceAPI]
 {z:Archive}{F:Cab z}{ξ ε:(Hf ℝ)}{r:Grove}
omit [PlaceAPI] in
set_option synthInstance.maxSize 2048 in
lemma bar_kernel {G:Scale}{κC:HX.Sig G}{C:HX G κC} [C.Rolls] {X Y:C.Obj}
  {f:(HX.Hom (X) (Y))} (p:f.Surjective) {d s}{x:(X.bar d).El s} (h:(((f.bar d).ker).contains (x))):
  ∃y,((f.ker).contains (y))∧X.toBar d y=x:=by
 obtain ⟨x,rfl⟩:=X.toBar_surjective d x
 rw [Hom.mem_ker,Hom.bar_toBar,←Hom.mem_ker,toBar_ker] at h
 rw [←Sub.roll_top,←p.range,←Hom.image_rollIm] at h
 obtain ⟨y,k,e⟩:=Hom.mem_image.mp h
 rw [←toBar_ker,Hom.mem_ker] at k
 exact ⟨x-y,by rw [Hom.mem_ker,f.apply_sub,e,sub_self],by rw [Hom.apply_sub,k,sub_zero]⟩
namespace Stage
variable (S:Stage F ξ ε r)
 {a b:Slot}{i j:ℤ}{w h:(Hf ℝ)}
variable {c:Slot}
 (ha:r.Tag ε i a) (hb:r.Tag ε i b) (hc:r.Tag ε j c)
 (ij:i<j) (ab:a≤b)
 (H:Size h ε)
 {l:(HX.Hom (r.tube z.main b h) (z.main.Lens b c r.p))}
 (desc:l.comp (r.into z.main b h)=z.main.lo b c r.p)
include S ha hb hc ij ab desc
set_option synthInstance.maxSize 2048 in
lemma next_kernel:
  (((z.main.resY b a r.p Mode.canon)).bar (z.main.G.res h)).ker≤(((z.main.focus b c a c r.p)).comp l).ker:=by
 intro s x hx
 obtain ⟨y,m,rfl⟩:=bar_kernel
  (z.main.resY_surj_canon (S.live hb) ab S.has) hx
 rw [Hom.mem_ker,Hom.comp_apply,←l.comp_apply,desc,←Hom.comp_apply,
  (z.main.focus_comm (S.pairing hb hc ij) ab le_rfl (S.pairing ha hc ij)).1,
  Hom.comp_apply,Hom.mem_ker.mp m,Hom.apply_zero]
set_option synthInstance.maxSize 2048 in
lemma stride_small {d} (step:d=(c.t-(b.t-a.t))*r.p.log/c.b):
  l.ker⊓(((z.main.resY b a r.p Mode.canon)).bar (z.main.G.res h)).ker≤
   (r.tube z.main b h).rollIm (z.main.G.res d):=by
 intro s x hx
 obtain ⟨m,k⟩:=Sub.mem_inf.mp hx
 obtain ⟨y,g,rfl⟩:=bar_kernel
  (z.main.resY_surj_canon (S.live hb) ab S.has) k
 rw [Hom.mem_ker,←l.comp_apply,desc,←Hom.mem_ker] at m
 rw [step]
 exact Hom.apply_mem_rollIm _
  (z.main.lo_ker_layer (S.pairing hb hc ij) ab (ha.same hb) (Sub.mem_inf.mpr ⟨m,g⟩))
set_option synthInstance.maxSize 2048 in
lemma stride_diamond (small:b.t<a.t+c.t) (t):
   (HX.LeAt (NSA.Scale.eye (gS) _) (l.image ((S.bar hb H).base.cut t)⊓((z.main.focus b c a c r.p)).ker) (l.image ((S.bar hb H).base.cut t⊓(((z.main.resY b a r.p Mode.canon)).bar (z.main.G.res h)).ker))):=by
 intro x m
 obtain ⟨i,k⟩:=Sub.mem_inf.mp m
 have low:=(S.lo hb hc ij H l desc).cut S.board.o t
 have high:=(S.hi_wire hb hc ij).cut t
 obtain ⟨y,v,rfl⟩:=Hom.mem_image.mp (high.2 (low.1 i))
 rw [Hom.mem_ker,←Hom.comp_apply,
   (z.main.focus_comm (S.pairing hb hc ij) ab le_rfl (S.pairing ha hc ij)).2,
   z.main.resY_self (S.live hc) S.has z.main.valid_canon,Hom.comp_id] at k
 have W:Size (a.t*r.p.log+c.t*r.p.log) ε:=(S.width ha).plus (S.width hc)
 obtain ⟨p,m,z₀,e⟩:=S.socket ha hc ij W rfl H t v k
 have f:b.t*r.p.log≤_:=(mul_lt_mul_of_pos_right small r.log.1).le
 rw [add_mul] at f
 have u:=(S.regular W).width z
 refine Hom.mem_image.mpr ⟨_,Sub.mem_inf.mpr ⟨Hom.mem_preimage.mp
   (S.scan_pass hb W f H t m),?_⟩,?_⟩
 · rw [Hom.mem_ker,scan,Hom.comp_apply,Hom.bar_toBar,←((z.main.resY b a r.p Mode.canon)).comp_apply,
    z.main.resY_ey (S.live hb) ab S.has u,z₀,Hom.apply_zero]
 · rw [scan,Hom.comp_apply,←l.comp_apply,desc,←Hom.comp_apply,
    z.main.lo_ey (S.pairing hb hc ij) u,Hom.comp_apply,e]
omit desc
set_option synthInstance.maxSize 2048 in
lemma stride
   (ready:∀ {h} (H:Size h ε),(S.bar hb H).Ready)
   (small:b.t<a.t+c.t)
   {d} (D:Size d ε) (step:d=(c.t-(b.t-a.t))*r.p.log/c.b)
   {f} (p:PL f) (nn:0≤ f):
   (S.bar hb D).price f-(S.bar ha D).price f≤
     (S.lens hb hc ij).price f-(S.lens ha hc ij).price f:=by
 let t:=S.kill b c
 have T:=S.kill_size hb hc
 let h:=d+t
 have H:Size h ε:=D.plus T
 have eq:z.main.G.res h=z.main.G.res d+z.main.G.res t:=
   Scale.res_add (S.mod_size D) (S.mod_size T)
 have le:z.main.G.res d≤z.main.G.res h:=by
   rw [eq];exact le_add_of_nonneg_right (S.pos T).le
 have le':z.main.G.res t≤z.main.G.res h:=by
   rw [eq];exact le_add_of_nonneg_left (S.pos D).le
 let l:=(z.main.lo b c r.p).barDesc
   ((Obj.rollIm_anti _ le').trans (S.killed hb hc ij))
 have desc:l.comp (r.into z.main b h)=z.main.lo b c r.p:=by
   apply Hom.ext;intro;rw [Hom.comp_apply];exact Hom.barDesc_toBar ..
 have thinner:=S.bar_res hb ha ab H
 have e:=(S.bar_split ha H D T le rfl).price (thinner.ready (ready H)) p
 rw [eq_sub_of_add_eq e.symm,sub_sub_eq_add_sub,add_sub_right_comm]
 refine increment (S.lo hb hc ij H l desc) (S.focus hb hc ij ha hc ab le_rfl)
   thinner (S.bar_cut hb H D le) (S.bar_cut ha H T le')
   (S.next_kernel ha hb hc ij ab desc)
   ?_ (S.stride_diamond ha hb hc ij ab H desc small) (z.main.G.res d)
   ?_ ?_ ?_ (ready H) p nn
 · rw [barCut_ker]
   exact S.stride_small ha hb hc ij ab desc step
 · rw [barCut_ker]
 · intro x
   rw [barCut_ker]
   exact ((S.bar_free hb H x).inf_rollIm (S.bar_block hb H).free _).le
 · rw [barCut_ker,(S.bar_block ha H).free.ker,show z.main.G.res h-z.main.G.res d=
     z.main.G.res t from sub_eq_iff_eq_add'.mpr eq]
end Stage
end
section
open Growth NSA St MeasureTheory Velo
open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
variable [PlaceAPI]
 {z:Archive}{F:Cab z}{ξ ε:(Hf ℝ)}{r:Grove}
namespace Stage
variable (S:Stage F ξ ε r)
 {a b:Slot}{i j:ℤ}{w h:(Hf ℝ)}
variable (W:Size w ε) (H:Size h ε)
set_option synthInstance.maxSize 2048 in
abbrev shift:=(S.rectM W H).deck.depth
set_option synthInstance.maxSize 2048 in
private lemma stable_origin {e:(Hf ℕ)} (m:gS.Mod (z.main.fare r.p e)) (t):
  (HX.LeAt (NSA.Scale.eye (gS) _) ((S.shift W H e).image ((S.rectM W H).flag.cut t)) ((S.rectM W H).flag.cut t)):=by
 obtain ⟨a,ha,f,_⟩:=S.fitting W H 0
 let U:=(S.cold a).cut t
 let V:=(z.main.ver a (z.main.powMat r.p e)).image U
 have scalar:z.main.Stable a gS U:=by
  rw [show U=_ from S.cut_cold a t]
  exact (S.dawn.stable (VF.good_pin (S.sound ha)) _).weaken (VF.gS_brisk.le.trans VF.brisk_pin.le)
 have le:(HX.LeAt (NSA.Scale.eye (gS) _) (V) (U)):=scalar.scalar.pow m
 have proj:
   (HX.LeAt (NSA.Scale.eye (gS) _) ((r.pane w h).φCut z.main a V) ((r.pane w h).φCut z.main a U)):=by
  rw [Sub.leAt_eye]
  have p:=f.φCut_leak V U
  rw [f.ok.depth] at p
  change _≤z.main.G.res h*_ at p
  have g:=le.tiny.mul_mod (res93 (S.regular H).2.1 z)
  refine Grow.trans_much (Grow.of_abs_le ?_) g
  rw [mul_comm,abs_of_nonneg (Scale.R.val_le.mpr (Sub.leak_nonneg _ _))]
  exact (Scale.R.val_le.mpr p).trans (le_abs_self _)
 have wire:=S.shutter W H ha f
 refine (eye_image _ (wire.cut t).2).trans (LeAt.trans ?_ (wire.cut t).1)
 unfold shift
 rw [←Hom.image_comp,←wire.link.depth,Hom.image_comp,S.root_depth,S.root_cut]
 exact (LeAt.of_le (Hom.image_mono _
  ((z.main.vlModel (S.live ha) S.has z.main.valid_canon).power
    (m.mono (VF.gS_brisk.le.trans (VF.brisk_pin.le.trans (VF.pin_d z)))) U))).trans proj
set_option synthInstance.maxSize 2048 in
lemma stable_shift {e:(Hf ℕ)} (m:gS.Mod (z.main.fare r.p e)) (k t):
  (HX.LeAt (NSA.Scale.eye (gS) _) ((S.shift W H e).image ((S.rect W H).sub k t)) ((S.rect W H).sub k t)):=by
 dsimp only [Body.sub,rect,Machine.body]
 erw [Machine.run_cut,←Hom.image_comp,
   (S.across_act ((S.rectM W H).deck.link_depth e) k).eq,Hom.image_comp]
 exact eye_image _ (S.stable_origin W H m t)
variable {u v:(Hf ℝ)}{e k:(Hf ℕ)}
set_option synthInstance.maxSize 2048 in
lemma shift_range (U:Size u ε) (uw:u≤w)
  (bill:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z.main.sharp.v) (u) (z.main.fare r.p e)):
  (S.shift W H e).range=((r.pane w h).trim z.main u h).ker:=by
 obtain ⟨a,ha,f,_⟩:=S.fitting W H 0
 have trim:=S.trimmer W H U H uw le_rfl
 have g:(r.pane u h).Fits z.main a:=trim.crop_fits f
 rw [←f.shutter_surj.image_preimage ((r.pane w h).trim z.main u h).ker,
   ←Hom.preimage_bot,←Hom.preimage_comp,trim.trim_shutter f,Hom.preimage_bot,
   S.shutter_ker ha g bill,Hom.image_sup,Hom.image_rollIm,
   ←Hom.image_top ((S.root ha).deck.depth e),←Hom.image_comp,
   (S.shutter_link W H ha f).depth,Hom.image_comp,Hom.image_top,f.shutter_surj.range,
   Hom.image_top,Sub.roll_top,(S.rect_block W H).free.kill,sup_bot_eq]
set_option synthInstance.maxSize 2048 in
lemma shift_zero (bill:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z.main.sharp.v) (w) (z.main.fare r.p e)):
  S.shift W H e=0:=by
 apply Hom.ext;intro x
 have p:=(S.shift W H e).apply_mem_range x
 rw [S.shift_range W H W le_rfl bill,(S.ok W H).trim_self,Hom.mem_ker,Hom.id_apply] at p
 rw [p,Hom.zero_apply]
omit [PlaceAPI] in
set_option synthInstance.maxSize 2048 in
private lemma tail_eq {G:Scale}{κC:HX.Sig G}{C:HX G κC}{X Y Z:C.Obj}
   {f:(HX.Hom (X) (Y))}{g:(HX.Hom (X) (Z))}{a b:X.End}
   (p:f.Surjective) (q:g.Surjective) (r:a.range= f.ker) (s:b.range= g.ker)
   (e:a*b=0) (dim:X.dim=Y.dim+Z.dim):
   a.ker= g.ker:=by
 symm
 apply Sub.eq_of_le_of_dim_ge
 · rw [←s]
   intro _ _ h
   obtain ⟨x,rfl⟩:=Hom.mem_range.mp h
   rw [Hom.mem_ker,←Hom.mul_apply,e,Hom.zero_apply]
 · have c:=f.dim_ker_add_range
   have d:=g.dim_ker_add_range
   rw [p.range,Sub.dim_top,←r] at c
   rw [q.range,Sub.dim_top] at d
   linarith [a.dim_ker_add_range]
set_option synthInstance.maxSize 2048 in
lemma vertical (U:Size u ε) (V:Size v ε) (sum:w=u+v):
  Split (S.rect W H) (S.rect U H) (S.rect V H) ((r.pane w h).trim z.main u h):=by
 have a:u≤w:=sum.symm ▸ le_add_of_nonneg_right V.1.le
 have b:v≤w:=sum.symm ▸ le_add_of_nonneg_left U.1.le
 have areas:S.area w h= S.area u h+S.area v h:=by
  rw [sum,area,S.rate_add U V,mul_add];rfl
 have T:=S.trim W H U H a le_rfl
 have R:=S.trim W H V H b le_rfl
 let e:=z.main.step r.p u
 let k:=z.main.step r.p v
 have l:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z.main.sharp.v) (u) (z.main.fare r.p e):=(S.ok U H).step
 have m:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z.main.sharp.v) (v) (z.main.fare r.p k):=(S.ok V H).step
 have zero:S.shift W H e*S.shift W H k=0:=by
  rw [←Deck.depth_add]
  apply S.shift_zero
  erw [sum,hnatCast_add,z.main.fare_add]
  exact AlmostEq.add l m
 have head:=S.shift_range W H U a l
 have tail:=tail_eq T.epi R.epi head (S.shift_range W H V b m) zero (by
  rw [(S.rect_block W H).dim,(S.rect_block U H).dim,(S.rect_block V H).dim,areas])
 exact (Shifter.ofEnd _ head.le tail).split T R (S.stable_shift W H ((S.regular (fare93 S.e U ((VF.gS_G z).trans z.main.sharp_ge) l)).2.1))
  (S.length_split W H U H V H areas)
set_option synthInstance.maxSize 2048 in
lemma rooted:F.Rooted (S.rectM W H).deck (S.rect W H).base:=by
 obtain ⟨a,ha,f,_⟩:=S.fitting W H 0
 have L:=S.shutter W H ha f
 let e:=z.main.step r.p w
 have bill:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z.main.sharp.v) (w) (z.main.fare r.p e):=(S.ok W H).step
 have y:Size (z.main.fare r.p e) ε:=fare93 S.e W ((VF.gS_G z).trans z.main.sharp_ge) bill
 refine ⟨a,S.land ha,e,_,L.epi,_,S.mod,y₀,S.sound ha,r.log.2.1.weaken,?_,?_,
   by
     have q:Grow (Q 20000000) (Q 1000) 1:=Grow.trans
       (Grow.of_abs_le (by rw [abs_of_pos (Q_pos _),abs_of_pos (scale_pos _)];exact (Q_strictMono.monotone (by decide:1000≤20000000)).trans ((le_abs_self _).trans (le_max_right ..))))
       (Grow.scale_self _)
     have t:Grow (Q 20000000) 2 1:=by
       simpa only [one_add_one_eq_two] using Grow.add (g:=Q 20000000) (Grow.refl 1) (Grow.refl 1)
     apply (S.e.2.2.trans y.2.2.weaken).mono_scale
     rw [scale,abs_of_pos (Q_pos _)]
     rcases le_total 2 (Q 1000) with e|e
     · rw [max_eq_right e];exact q
     · rw [max_eq_left e];exact t,?_,S.shift_zero W H bill,Span.base_NS,inv93 S.e.1 S.e.2.2,?_⟩
 · have k:(S.root ha).deck=(S.land ha).deck:=by
     dsimp only [root]
     rw [show std (0:ℤ)=0 by simp,Deck.retag_zero]
   rw [←k]
   exact L.link
 · have cast:((e:(Hf ℤ)):(Hf ℝ))=e:=hintCast_hnatCast _
   have:(e:(Hf ℝ))≤Pas.volLong:=by
     have jp:=Q_large 10000000
     have jq:1≤Q 10000000:=by
       have a:=jp.2.abs_lt.le
       rwa [abs_one,abs_of_pos jp.1] at a
     have f:=y.2.1.trans S.e.2.1
     have u:2*z.main.fare r.p e≤Q 10000000:=by
       rw [two_mul]
       apply le_of_not_gt
       intro j
       exact jp.2 (Grow.trans (Grow.of_abs_le (by
        rw [abs_of_pos jp.1,abs_of_pos (jp.1.trans j)]
        exact j.le)) (f.add f))
     have pw:0< pencilWidth:=Q_pos _
     have b:=u.trans (le_self_pow₀ jq (by decide:(20:ℕ)≠0))
     rw [Params.fare,z.main_n,pencilWidthN_cast,cast,←mul_div_assoc] at b
     rw [Pas.volLong_real,mul_comm]
     have t:=(div_le_iff₀ pw).mp b
     by_cases h:0≤(e:NSA.fixed ℝ)
     · linarith [mul_le_mul_of_nonneg_left r.p.log_bounds.1 h]
     · exact (le_of_not_ge h).trans (mul_nonneg (pow_nonneg jp.1.le _) pw.le)
   exact hnatCast_le.mp this
 · rw [(S.rect_block W H).dim]
   unfold area rate
   have hm:=(step93 S.xi S.mat).2.1.mono (VF.gS_G z)
   have hg:Grow 2 a.nu a.mu:=by
     obtain ⟨n,j⟩:=(S.sector ha).1.2.2
     rw [abs_one,abs_of_pos a.a_pos] at j
     refine ⟨n,?_⟩
     rw [abs_of_pos a.nu_pos,abs_of_pos a.mu_pos]
     apply a.nu_bounds.2.trans
     rw [div_le_iff₀ a.a_pos,mul_right_comm _ a.mu a.a]
     exact le_mul_of_one_le_left a.mu_pos.le j
   rw [←Scale.res_mul (S.mod_size H) ((S.mod_size W).mul hm)]
   apply resGrow93 _ ((S.mod_size H).mul ((S.mod_size W).mul hm))
   exact (y.2.1.trans H.2.2).mul
     (hg.trans ((ha.2.2.2.1.trans W.2.2).mul ((S.sector ha).2.1.2.1.trans S.mat.2.2)))
 · convert L.near (S.rect_block W H).sized using 2
   · rfl
   apply HX.Obj.Flag.ext;intro
   rw [Flag.cut_scale (inv_pos.mpr S.e.1),Hom.Surjective.cut_push,Hom.Surjective.cut_push,
       S.root_cut,S.cut_cold,z.main.cut_dyHome _ S.has]
   rfl
end Stage
end
end RankCircuits.Por
namespace RankCircuits.Sharp
section
open Encoder Stage Real
variable {K:Type} [Field K] {Ω:Type}
namespace Token
abbrev Slot (A:ℝ):Type:=Set.Icc (1/A) A
structure Sound {A:ℝ} (t:ℝ) (w:Watch K Ω)
  (v:Ω→K) (x:Bool→Slot A→Ω→K)
  (k:ℕ) (a:ℝ) (y:Bool→Ω→K):Prop where
 cross {c:w.R.Hue}{i j}:(∀u,c.Like (w.e (x i u)) (w.e (x j u)))→
  c.Like (w.e (y i)) (w.e (y j))
 base {c:w.R.Hue}{i}:(∀u,c.Like (w.e (x i u)) (w.e v))→
  c.Like (w.e (y i)) (w.e v)
 track {T:w.R.Track}{i} (z:ℝ):T.On 0 (w.e v)→
  (∀u:Slot A,T.Window 1 (z+log u.val) (exp (-4*t)) (w.e (x i u)))→
  T.Window k (z+a) (radius t k) (w.e (y i))
variable {A t:ℝ}{w:Watch K Ω}{v:Ω→K}{x:Bool→Slot A→Ω→K}
lemma Sound.leaf (ht:32≤ t) (u:Slot A) {b}
  (e:|log u.val-b| ≤0.001*radius t 1):
  Sound t w v x 1 b (fun i=>x i u):=by
 refine ⟨fun h=>h u,fun h=>h u,?_⟩
 intro T i z _ g p hp
 have gap:2*radius t 1≤exp (-4*t):=by
  rw [radius,Nat.cast_one,div_one,show-4*t= t+(-5*t) by ring,exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith only [ht,add_one_le_exp t]) (exp_pos _).le
 apply g u p
 refine le_trans ?_ gap
 rw [abs_le] at hp e ⊢
 constructor<;>linarith only [hp.1,hp.2,e.1,e.2]
lemma Sound.zero (a):Sound t w v x 0 a (fun _=>v):=
 ⟨fun _=>.refl _,fun _=>.refl _,fun _ h _=>h.window⟩
lemma Sound.join (ht:32≤ t) {k a b}
   (m:∀ s,Allocation k s) {d:Bool→Children (Ω→K)}{y}
   (zero:∀ s j,(m s).n j=0→ ∀i,d i s j=v)
   (good:∀ (s:Share) (j),
    Sound t w v x ((m s).n j) (a+log (s.val j)) (fun i=>d i s j))
   (h:Correct (precision t k) w v d y)
   (e:|a-b| ≤0.001*radius t k):
   Sound t w v x k b y:=by
 refine ⟨fun g=>h.cross fun s j=>(good s j).cross g,
   fun g=>h.base fun s j=>(good s j).base g,?_⟩
 intro T i z hv g p hp
 apply h.track
 intro s
 refine ⟨(m s).n,(m s).total,fun _=>(m s).zero ht,?_⟩
 intro j q hq
 rcases Nat.eq_zero_or_pos ((m s).n j) with e0|pos
 · rw [e0,zero s j e0]
   exact hv q
 · exact (good s j).track (i:=i) z hv g q
    ((m s).window ht pos p.pos (by
     rw [abs_le] at hp e ⊢
     constructor<;>linarith only [hp.1,hp.2,e.1,e.2]) q.pos hq)
lemma allow {C:ℝ} (hC:1≤C) (hA:reserve C≤A) (ht:A≤ t)
   {k} (hk:1≤k) (m:∀ s,Allocation k s)
   {d:Children (Ω→K)}{thin}{z:Zoom K}
   (zero:∀ s j,(m s).n j=0→d s j=v)
   (width:∀ s j,Width z (cost A t thin ((m s).n j)) (d s j-v)):
   Allows z C (precision t k) (cost A t thin k) v d:=by
 have ht':=((reserve_big C).trans hA).trans ht
 refine ⟨fun s j h=>zero s j ((m s).zero ht' h),?_⟩
 intro s
 obtain ⟨a,b,ha,hb,g,p⟩:=pay hC hA ht hk (m s) thin
 refine ⟨a,b,ha,hb,?_,p⟩
 intro j
 rcases Nat.eq_zero_or_pos ((m s).n j) with e|pos
 · rw [zero s j e,sub_self]
   exact .zero
 · exact (width s j).mono (g _ pos)
end Token
namespace Game
variable [CharZero K] (G:Game K) [G.Live] {σ:Arch K}{C A t:ℝ}
open Token
theorem grow_sign (hf:Fuel (.focus σ) C)
   (hA:reserve C≤A) (ht:A≤ t)
   (thin:Bool→Bool)
   {v:G.Signal} (hv:Sign v)
   {x:Bool→Slot A→G.Signal}
   (hx:∀ i u,Width (.focus σ) (cost A t (thin i) 1) (x i u-v))
   {n:ℕ} (hn:1≤n) {b} (hb:Center n b):
   G.Get t (fun U=>
     ∃y:Bool→G.Signal,
       (∀i,Width (.focus σ) (cost A t (thin i) n) (y i-v))∧
       ∀w∈U,Sound t w v x n b y):=by
 have ht':=((reserve_big C).trans hA).trans ht
 let P (U:G.Scope) (k:ℕ) (a:ℝ):=
   ∃y:Bool→G.Signal,
     (∀i,Width (.focus σ) (cost A t (thin i) k) (y i-v))∧
     ∀w∈U,Sound t w v x k a y
 refine (share ht' P ?_ ?_ (n+1) (by omega)).map
   (fun _ h=>h n (by omega) hn b hb)
 · rintro _ _ sub _ _ ⟨y,g,s⟩
   exact ⟨y,g,fun w hw=>s w (sub hw)⟩
 intro k hk a ha U ih
 by_cases leaf:k=1
 · subst k
   let u:Slot A:=⟨exp a,ha.leaf hA⟩
   exact Get.pure fun _ _ _ e=>
     ⟨fun i=>x i u,fun i=>hx i u,
       fun _ _=>.leaf ht' u (by simpa only [u,log_exp])⟩
 let m (s:Share):Allocation k s:=(allocate (by omega) s).some
 have child (s:Share) (j:Fin 3):
     ∃y:Bool→G.Signal,
       ((m s).n j=0→ ∀i,y i=v)∧
       (∀i,Width (.focus σ) (cost A t (thin i) ((m s).n j)) (y i-v))∧
       ∀w∈U,Sound t w v x ((m s).n j) (a+log (s.val j)) y:=by
   rcases Nat.eq_zero_or_pos ((m s).n j) with e|pos
   · rw [e]
     exact ⟨fun _=>v,fun _ _=>rfl,fun _=>by rw [sub_self];exact .zero,fun _ _=>.zero _⟩
   · obtain ⟨y,h⟩:=ih _ ((m s).lt hk j) pos _ ((m s).center pos ha)
     exact ⟨y,fun _=>by omega,h⟩
 choose d zero width good using child
 refine (G.correct hf (precision_big ht' hk) hv (x:=fun i s j=>d s j i)
   (fun i=>allow hf.big hA ht hk m (fun s j e=>zero s j e i)
     (fun s j=>width s j i))).map ?_
 rintro V ⟨y,hy,cy⟩ sub b e
 exact ⟨y,hy,fun w hw=>.join ht' m zero (fun s j=>good s j w (sub hw)) (cy w hw) e⟩
end Game
def Bit (v:Ω→K):= ∀i,v i=0∨v i=1
namespace Token
def signed (v:Ω→K):=1+(-2:K)•v
lemma sign {v:Ω→K} (h:Bit v):Sign (signed v):=by
 intro i
 rcases h i with g|g
 · left;simp [signed,g]
 · right;simp [signed,g];ring
def back (v:Ω→K):=(-2:K)⁻¹•(v-1)
variable [CharZero K] {w:Watch K Ω}{A t:ℝ}{c:w.R.Hue}{x₁ x₂:Ω→K}
lemma forward_back (v:Ω→K):back (signed v)=v:=by
 rw [back,signed,add_sub_cancel_left,inv_smul_smul₀ (by norm_num:(-2:K)≠0)]
omit [CharZero K] in
lemma signed_like (h:c.Like (w.e x₁) (w.e x₂)):
  c.Like (w.e (signed x₁)) (w.e (signed x₂)):=by
 simp only [signed,map_add,map_smul]
 exact .add (.refl _) (h.smul _)
omit [CharZero K] in
lemma back_like (h:c.Like (w.e x₁) (w.e x₂)):
  c.Like (w.e (back x₁)) (w.e (back x₂)):=by
 simp only [back,map_smul,map_sub]
 exact (h.sub (.refl _)).smul _
lemma scale {x:Bool→Slot A→Ω→K}{k:ℕ}{a v y}
   (h:Sound t w (signed v) (fun i u=>signed (x i u)) k a y):
   Sound t w v x k a (fun i=>back (y i)):=by
 refine ⟨fun g=>back_like (h.cross fun u=>signed_like (g u)),?_,?_⟩
 · intro c i g
   simpa only [forward_back] using back_like (h.base (i:=i) fun u=>signed_like (g u))
 · intro T i z hv hx
   rw [back,map_smul,map_sub,map_one]
   refine .smul (.sub (h.track z ?_ ?_) .one) _
   · intro p
     rw [signed,map_add,map_one,map_smul,map_add,p.one,map_smul,zero_add]
     exact T.scalar _ _ (hv p) _
   · intro u
     rw [signed,map_add,map_one,map_smul]
     exact .add .one ((hx u).smul _)
def allowance (A t:ℝ) (thin:Bool):=if thin then-A*t^2 else 100*t
omit [CharZero K] in
lemma cost_forward {σ:Arch K} (hA:1000≤A) (ht:A≤ t) {thin}
  (hx:Width (.focus σ) (allowance A t thin) (x₁-x₂)):
  Width (.focus σ) (cost A t thin 1) (signed x₁-signed x₂):=by
 rw [signed,signed,add_sub_add_left_eq_sub,←smul_sub,neg_smul,two_smul K]
 exact (hx.add hx).neg.mono (one hA ht thin)
lemma cost_back {σ:Arch K} (hA:32≤A) (ht:A≤ t) {thin k}
  (hx:Width (.focus σ) (cost A t thin k) (x₁-signed x₂)):
  Width (.focus σ) (tokError k A t thin) (back x₁-x₂):=by
 rw [←forward_back x₂,back,back,←smul_sub,sub_sub_sub_cancel_right]
 exact hx.half.mono (cost_le hA ht thin k)
end Token
open Token
theorem Game.grow [CharZero K] (G:Game K) [G.Live]
  {σ:Arch K}{C A t:ℝ} (hf:Fuel (.focus σ) C)
  (hA:reserve C≤A) (ht:A≤ t)
  {m L:ℕ} (hm:1≤ m) (hle:m≤L) (hle':L≤2*m)
  (thin:Bool→Bool)
  {v:G.Signal} (hv:Bit v)
  {x:Bool→Slot A→G.Signal}
  (hx:∀ i u,Width (.focus σ) (allowance A t (thin i)) (x i u-v)):
  G.Get t (fun U=>
    ∃y:Bool→G.Signal,
     (∀i,Width (.focus σ) (tokError m A t (thin i)) (y i-v))∧
     ∀w∈U,Sound t w v x m (log L) y):=by
 refine (G.grow_sign hf hA ht thin (sign hv)
  (fun i u=>cost_forward ((reserve1000 C).trans hA) ht (hx i u))
  hm (.root hm hle hle')).map ?_
 rintro U ⟨y,width,h⟩
 exact ⟨_,fun i=>cost_back ((reserve_big C).trans hA) ht (width i),
  fun w hw=>scale (h w hw)⟩
end
section
variable {K:Type} [Field K]
def Watch.push {Ω Ω':Type} (w:Watch K Ω) (f:Ω→Ω'):
  Watch K Ω' where
 R:=w.R
 e:=w.e.comp
  { toFun:=fun x=>x∘f
    map_one':=rfl
    map_mul':=fun _ _=>rfl
    map_zero':=rfl
    map_add':=fun _ _=>rfl
    commutes':=fun _=>rfl }
 pos _:=w.pos _
 root _:=w.root _
namespace Game
variable {I:Type}
def product (G:I→Game K):Game K where
 Ω:=(i:I)×(G i).Ω
 State:=(i:I)→(G i).State
 sees s:={v | ∃i,∃w∈(G i).sees (s i),v=w.push (fun t=>⟨i,t⟩)}
 Step s t c:= ∀i,(G i).Step (s i) (t i) c
 narrower h _:=by
  rintro ⟨i,w,g,e⟩
  exact ⟨i,w,(G i).narrower (h i) g,e⟩
 refl _ i:=(G i).refl _
 mono h e i:=(G i).mono (h i) e
 add h k i:=(G i).add (h i) (k i)
namespace product
variable {G:I→Game K}
abbrev inj (G:I→Game K) (i):(G i).Ω→(product G).Ω:=fun t=>⟨i,t⟩
lemma sees {s:(product G).State}{i}{w:Watch K (G i).Ω}
   (h:w∈(G i).sees (s i)):
   w.push (inj G i)∈(product G).sees s:=
 ⟨i,w,h,rfl⟩
abbrev glue (x:∀ i,(G i).Signal):(product G).Signal:=
 fun t=>x t.1 t.2
instance [∀i,(G i).Live]:(product G).Live where
 compact {g x} hg hx l:=by
  intro s
  choose t step h using fun i=>
    Live.compact (G:=G i) (s:=x∘inj G i) hg (fun _=>hx _) l (s i)
  refine ⟨t,step,?_⟩
  intro U sub v hv
  obtain ⟨i,w,hw,rfl⟩:=sub hv
  exact h i _ Set.Subset.rfl w hw
 split {g x} hg hx l a:=by
  intro s
  choose t step h using fun i=>
    Live.split (G:=G i) (s:=x∘inj G i) hg (fun _=>hx _) l a (s i)
  choose p q e hp hq sp using fun i=>h i _ Set.Subset.rfl
  refine ⟨t,step,fun U sub=>⟨glue p,glue q,?_,fun r=>hp r.1 r.2,fun r=>hq r.1 r.2,?_⟩⟩
  · funext r;exact congrFun (e r.1) r.2
  · intro v hv
    obtain ⟨i,w,hw,rfl⟩:=sub hv
    exact sp i w hw
end product
end Game
open Encoder Real
namespace Token
structure Request (addr:Address K) {A:ℝ}{Ω:Type} (v:Ω→K)
  (x:Bool→Slot A→Ω→K):Prop where
 bit:Bit v
 point i u j:x i u j-v j∈addr.pool∧
  (Zoom.focus addr.focus).Bound (allowance A addr.t (i || addr.thin)) (x i u j-v j)
lemma Request.width {addr:Address K}{A:ℝ}{Ω:Type}{v:Ω→K}
  {x:Bool→Slot A→Ω→K} (h:Request addr v x) (i u):
  Width (.focus addr.focus) (allowance A addr.t (i || addr.thin)) (x i u-v) where
 finite:=addr.pool.finite_toSet.subset (by rintro _ ⟨j,rfl⟩;exact (h.point i u j).1)
 integral j:=(h.point i u j).2.integral
 norm j:=(h.point i u j).2.norm
def Vocabulary (A:ℝ) (m L:ℕ) (addr:Address K) (F:Finset K):=
 ∀(G:Game K),G.Live→ ∀(v:G.Signal) (x:Bool→Slot A→G.Signal),
  Request addr v x→G.Get addr.t (fun U=>
   ∃y:Bool→G.Signal,
    (∀i j,y i j-v j∈ F∧(Zoom.focus addr.focus).Bound
     (tokError m A addr.t (i || addr.thin)) (y i j-v j))∧
    ∀w∈U,Sound addr.t w v x m (log L) y)
open Game Game.product
variable [CharZero K] {C A:ℝ}{m L:ℕ}
theorem vocabulary (addr:Address K)
   (hf:Fuel (.focus addr.focus) C) (hA:reserve C≤A) (ht:A≤addr.t)
   (hm:1≤ m) (hle:m≤L) (hle':L≤2*m):
   ∃F,Vocabulary A m L addr F:=by
 classical
 by_contra bad
 unfold Vocabulary at bad
 push Not at bad
 choose G live v x req fail using bad
 unfold Get Win at fail
 simp only [not_forall] at fail
 choose s fail using fail
 let V:=glue v
 let X i u:=glue (G:=G) (fun F=>x F i u)
 have r:Request addr V X:=⟨fun t=>(req t.1).bit t.2,
   fun i u t=>(req t.1).point i u t.2⟩
 obtain ⟨t,step,h⟩:=
   (product G).grow hf hA ht hm hle hle' (fun i=>i || addr.thin)
    r.bit r.width s
 obtain ⟨y,hy,sound⟩:=h _ Set.Subset.rfl
 have finite:=Set.finite_iUnion (fun i=>(hy i).finite)
 let F:=finite.toFinset
 refine fail F ⟨t F,step F,?_⟩
 intro U sub
 refine ⟨fun i=>y i∘inj G F,?_,?_⟩
 · intro i j
   exact ⟨finite.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨i,inj G F j,rfl⟩),
    (hy i).bound (inj G F j)⟩
 · intro w hw
   have h':=sound _ (product.sees (s:=t) (sub hw))
   exact ⟨h'.cross,h'.base,h'.track⟩
theorem responses (hf:∀ σ:Arch K,Fuel (.focus σ) C)
  (hA:reserve C≤A)
  (hm:1≤ m) (hle:m≤L) (hle':L≤2*m):
  ∃R:Responses K,∀addr:Address K,A≤addr.t→Vocabulary A m L addr (R addr):=by
 classical
 choose! R h using fun (addr:Address K) (ht:A≤addr.t)=>
  vocabulary addr (hf _) hA ht hm hle hle'
 exact ⟨R,h⟩
end Token
end
section
namespace Lane
open Real NumberField Module Encoder Stage Token
variable {K:Type} [Field K] {R:Stage K}{Ω:Type}
 {d:Design K}{m L:ℕ}{ϖ:𝓞 K}{soft:Bool}{a g:ℝ}{b:Band}
structure Supply (soft:Bool) (a:ℝ) (b:Band) (g:ℝ)
  (msg:(d.M→𝓞 K)→R.A) (X:d.I→R.A)
  (T:R.Track) (z:ℝ):Prop where
 base v:T.On 0 (msg v)
 sensor {u:ℝ}{i:d.I}:0<u→Supplies soft a g b u (d.band i)→
  T.Window 1 (z+log u) (exp (-4*g)) (X i)
structure Upshot (l:Layout L d) (ϖ:𝓞 K)
  (soft:Bool) (m:ℕ) (a:ℝ) (b:Band) (g:ℝ)
  (msg:(d.M→𝓞 K)→R.A) (X:d.I→R.A)
  (Y Z:R.A):Prop where
 track {T:R.Track} (o:R.Point):
  Supply soft a b g msg X T (log o.r-log L)→T.port m o.r (o.e Y)
 specialize (h:R.Hue):
  (∀i,h.Like (X i) (msg (d.goal i)))→h.Like Y Z
 decode (h:R.Hue):
  (∀i,h.Like (X i) (msg (d.center i)))→
  ∃U:Fin L→R.A,
   (∀j,Crown.Pure L (msg (l.p j)) (U j))∧
   h.Like Y ((∑j,((ϖ:K)^j.val)•U j)+
    (2^(l.k*L):K)•msg l.r)
structure Front (l:Layout L d) (ϖ:𝓞 K)
  (soft:Bool) (m:ℕ) (a:ℝ) (b:Band) (g:ℝ)
  (msg:(d.M→𝓞 K)→R.A) (X:d.I→R.A)
  (P:R.A):Prop where
 track {T:R.Track} (o:R.Point):
  Supply soft a b g msg X T (log o.r-log L)→T.port m o.r (o.e P)
 decode (h:R.Hue):
  (∀i,h.Like (X i) (msg (d.center i)))→
  ∃U:Fin L→R.A,
   (∀j,Crown.Pure L (msg (l.p j)) (U j))∧
   h.Like P (∑j,((ϖ:K)^j.val)•U j)
structure Input (d:Design K) (Ω:Type) where
 msg:Ω→d.M
 x:d.I→Ω→𝓞 K
 admissible i s:Admissible d i (x i s-d.center i (msg s))
variable {l:Layout L d}
abbrev Input.message (dta:Input d Ω) (w:Watch K Ω) (v:d.M→𝓞 K):=
 w.oe (v∘dta.msg)
abbrev Input.sensor (dta:Input d Ω) (w:Watch K Ω) (i:d.I):=
 w.oe (dta.x i)
def Input.bit (dta:Input d Ω) (j:l.T):Ω→K:=
 fun s=>l.bit j (dta.msg s)
structure Boost (dta:Input d Ω) (w:Watch K Ω)
  (soft:Bool) (m:ℕ) (a:ℝ) (b:Band) (g:ℝ)
  (j:l.T) (y:Bool→Ω→K):Prop where
 track {T:w.R.Track} (o:w.R.Point):
  Supply soft a b g (dta.message w) (dta.sensor w) T (log o.r-log L)→
  T.port m o.r (o.e (w.e (y false)))
 specialize (h:w.R.Hue):
  (∀i,h.Like (dta.sensor w i) (dta.message w (d.goal i)))→
  h.Like (w.e (y false)) (w.e (y true))
 bit (h:w.R.Hue):
  (∀i,h.Like (dta.sensor w i) (dta.message w (d.center i)))→
  h.Like (w.e (y false)) (w.e (dta.bit j))
variable [NumberField K] (G:Game K) [G.Live]
 {A B C:ℝ}{table:Responses K}
open Game
def frontWidth (l:Layout L d) (B g:ℝ):=
 L*l.z+B*L*(g+log L)
lemma front (f:Crown.Fuel ϖ) (hs:Scale m L a) (hg:32≤ g)
   (valid:l.Valid ϖ soft m a b g A f.B C table)
   (dta:Input d G.Ω):
   G.Get (g+1) (fun U=>
    ∃p:G.Ω→𝓞 K,
     (∀s (σ:Arch K),‖σ (p s)‖ ≤exp (frontWidth l f.B g))∧
     (∀w∈U,Front l ϖ soft m a b g (dta.message w) (dta.sensor w) (w.oe p))):=by
 choose i supply center sm using valid.pre
 have hx j s (σ:Arch K):‖σ (dta.x (i j) s)‖ ≤exp l.z:=by
   simpa only [add_sub_cancel] using
    sm j (dta.msg s) _ (dta.admissible (i j) s) σ
 refine (f.integral G hs hg hx (p:=fun j=>l.p j∘dta.msg)
   (fun j s=>valid.size j (dta.msg s))
   (t:=fun j=>tint ϖ m j) Crown.Fuel.tint_factor).map ?_
 rintro U ⟨p,wp,h⟩
 have hl:1≤L:=hs.pos.trans_le hs.lower
 refine ⟨p,fun s σ=>(wp s σ).trans (exp_le_exp.mpr ?_),?_⟩
 · have hl' :0≤log L:=log_nonneg (by exact_mod_cast hl)
   unfold frontWidth
   refine add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg L)) (add_nonneg (by linarith only [hg]) hl'))
   unfold Crown.Fuel.B
   linarith only [f.budget_ok]
 intro w hw
 constructor
 · intro T o sup
   refine (h w hw).track T o ?_ (fun j=>sup.base (l.p j))
   intro j
   simpa only [log_one,add_zero] using sup.sensor zero_lt_one (supply j)
 · intro c cmp
   refine (h w hw).specialize c ?_
   intro j
   have eq:liftO (d.center (i j)∘dta.msg)=
     (tint ϖ m j:K)•liftO (l.p j∘dta.msg):=by
    funext s;simp [liftO,center]
   simpa only [Input.message,Watch.oe,eq,map_smul] using cmp (i j)
def Sized (dta:Input d Ω) (m:ℕ) (A:ℝ) (table:Responses K)
  (j:l.T) (y:Bool→Ω→K):=
 ∀h s,
  y h s-dta.bit j s∈ table (l.atTok j)∧
  (Zoom.focus (l.atTok j).focus).Bound
   (tokError m A (l.atTok j).t (h || (l.atTok j).thin)) (y h s-dta.bit j s)
omit [NumberField K] in
private lemma feed_size {c:K}{addr:Address K} (hc:Half c)
   (x:𝓞 K) {w} (h:c*x∈addr.pool∧ ‖addr.focus (c*x)‖ ≤exp w):
   c*x∈addr.pool∧(Zoom.focus addr.focus).Bound w (c*x):=
 ⟨h.1,hc.mul (.integral x),fun _ e=>(show _=addr.focus from e) ▸ h.2⟩
lemma boost (hA:1≤A) (hs:Scale m L a)
   (valid:l.Valid ϖ soft m a b g A B C table)
   (dta:Input d G.Ω) (j:l.T)
   (vocab:Vocabulary A m L (l.atTok j) (table (l.atTok j))):
   G.Get (l.atTok j).t (fun U=>
     ∃y,Sized dta m A table j y∧
      ∀w∈U,Boost dta w soft m a b g j y):=by
 choose i supplies c hc using
   fun u:Slot A=>valid.booster j u.val u.property.1 u.property.2
 let X:Bool→d.I→G.Ω→𝓞 K:=fun t i=>
   if t then d.goal i∘dta.msg else dta.x i
 have bit:Bit (dta.bit j):=by
   intro s
   rcases valid.bits j (dta.msg s) with h|h<;> simp [Input.bit,h]
 have eq (u:Slot A):
     dta.bit j=c u•liftO (d.center (i u)∘dta.msg):=
   funext fun s=>((hc u).center (dta.msg s)).symm
 let x t u:=c u•liftO (X t (i u))
 have req:Request (l.atTok j) (dta.bit j) x:=by
   refine ⟨bit,?_⟩
   intro t u s
   have e:x t u s-dta.bit j s=
      c u*((X t (i u) s-d.center (i u) (dta.msg s):𝓞 K):K):=by
     rw [eq u]
     simp [x,liftO,mul_sub]
   rw [e]
   apply feed_size (hc u).half
   cases t
   · exact (hc u).normal _ (dta.admissible _ _)
   · exact (hc u).special _
 refine (vocab G inferInstance _ x req).map ?_
 rintro U ⟨y,sy,g⟩
 refine ⟨y,sy,fun w hw=>?_⟩
 constructor
 · intro T o sup
   have mb:T.On 0 (w.e (dta.bit j)):=by
     let v (s:d.M):𝓞 K:=l.bit j s
     have e:dta.bit j=liftO (v∘dta.msg):=by
      funext s;simp [Input.bit,liftO,v]
     rw [e];exact sup.base v
   refine (g w hw).track (log o.r-log L) mb ?_ o ?_
   · intro u
     have pos:0<u.val:=(one_div_pos.mpr (by (first | positivity | nlinarith):0<A)).trans_le u.property.1
     dsimp only [x]
     rw [map_smul]
     exact ((sup.sensor pos (supplies u)).shrink
      (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (valid.tokens j) (by norm_num)))).smul _
   · rw [sub_add_cancel,sub_self,abs_zero]
     exact (radius_pos _ hs.pos).le
 · intro h cmp
   apply (g w hw).cross
   intro u
   simp only [x,map_smul]
   exact (cmp (i u)).smul _
 · intro h cmp
   apply (g w hw).base
   intro u
   rw [eq u]
   simp only [x,map_smul]
   exact (cmp (i u)).smul _
def targetWidth (d:Design K) (soft:Bool) (L:ℕ) (g C:ℝ) (special:Bool):=
 d.v+L*if soft && !special then C*g else exp (-g)
lemma assemble
  (valid:l.Valid ϖ soft m a b g A B C table)
  (dta:Input d Ω)
  (p:Ω→𝓞 K)
  (wp:∀ s (σ:Arch K),‖σ (p s)‖ ≤exp (frontWidth l B g))
  (y:l.T→Bool→Ω→K)
  (wy:∀ j,Sized dta m A table j (y j))
  (t:Bool):
  ∃z:Ω→𝓞 K,(∀s,Cube (targetWidth d soft L g C t) (z s))∧
   liftO z=liftO p+(2^(l.k*L):K)• ∑j,l.coeff j•y j t:=by
 choose z eq cube using fun s=>valid.output (p s) (wp s)
  (dta.msg s) t (fun j=>y j t s-dta.bit j s)
  (fun j=>⟨(wy j t s).1,(wy j t s).2.integral⟩)
  (fun j=>(wy j t s).2.norm _ rfl)
 refine ⟨z,cube,?_⟩
 funext s
 simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,
  Finset.sum_apply,liftO,eq,Layout.answer,mul_sub,
  Finset.sum_sub_distrib,Input.bit,valid.repr,add_sub_cancel]
lemma combine
  (valid:l.Valid ϖ soft m a b g A B C table)
  (dta:Input d Ω) (w:Watch K Ω)
  {p:w.R.A}
  (hp:Front l ϖ soft m a b g (dta.message w) (dta.sensor w) p)
  {y:l.T→Bool→Ω→K}
  (hy:∀ j,Boost dta w soft m a b g j (y j))
  {z:Bool→w.R.A}
  (eq:∀ t,z t= p+(2^(l.k*L):K)• ∑j,l.coeff j•w.e (y j t)):
  Upshot l ϖ soft m a b g (dta.message w) (dta.sensor w) (z false) (z true) where
 track {T} o sup:=by
  rw [eq,map_add,map_smul,map_sum]
  refine (hp.track o sup).add (T.scalar _ _ (Port.sum _ ?_) _)
  intro j _
  rw [map_smul]
  exact T.scalar _ _ ((hy j).track o sup) _
 specialize h cmp:=by
  rw [eq,eq]
  exact .add (.refl _) (.smul (.sum (fun j _=>((hy j).specialize h cmp).smul _)) _)
 decode h cmp:=by
  obtain ⟨u,pu,e⟩:=hp.decode h cmp
  have bit:liftO (l.r∘dta.msg)= ∑j,l.coeff j•dta.bit j:=by
    funext s;simp [Input.bit,liftO,valid.repr]
  refine ⟨u,pu,?_⟩
  simp only [eq,Input.message,Watch.oe,bit,map_sum,map_smul]
  exact e.add (.smul (.sum (fun j _=>((hy j).bit h cmp).smul _)) _)
theorem perturb (f:Crown.Fuel ϖ) (hs:Scale m L a) (hA:32≤A) (hg:A≤ g)
   (vocab:∀ addr:Address K,A≤addr.t→Vocabulary A m L addr (table addr))
   (valid:l.Valid ϖ soft m a b g A f.B C table)
   (dta:Input d G.Ω):
   G.Win (0.9*(finrank ℚ K*L*exp (-g))) (fun U=>
    ∃z:Bool→G.Ω→𝓞 K,
     (∀t s,Cube (targetWidth d soft L g C t) (z t s))∧
     ∀w∈U,Upshot l ϖ soft m a b g
      (dta.message w) (dta.sensor w) (w.oe (z false)) (w.oe (z true))):=by
 refine (((front G f hs (hA.trans hg) valid dta).win.both (Win.batch
   (fun j=>(boost G (by (first | positivity | nlinarith)) hs valid dta j
    (vocab _ (hg.trans (valid.tokens j)))).win))).weaken ?_).map ?_
 · have hl:1≤L:=hs.pos.trans_le hs.lower
   have d0:0< finrank ℚ K:=Module.finrank_pos
   have e:exp (-(g+1))≤0.4*(finrank ℚ K*L*exp (-g)):=by
    have hd:(1:ℝ)≤ finrank ℚ K:=by exact_mod_cast (show 1≤ finrank ℚ K from d0)
    have hL:(1:ℝ)≤L:=by exact_mod_cast hl
    have c:exp (-1)≤0.4:=by
     rw [exp_neg, ←one_div,div_le_iff₀ (exp_pos _)]
     linarith only [exp_one_gt_d9]
    rw [show-(g+1)= -1+ -g by ring,exp_add]
    exact (mul_le_mul_of_nonneg_right c (exp_pos _).le).trans
     (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (exp_pos _).le (one_le_mul_of_one_le_of_one_le hd hL)) (by norm_num))
   linarith only [e,valid.budget]
 rintro U ⟨⟨p,wp,h⟩,k⟩
 choose y wy hy using k
 choose z wz eq using assemble valid dta p wp y wy
 refine ⟨z,wz,fun w hw=>combine valid dta w (h w hw)
   (fun j=>hy j w hw) (z:=fun t=>w.oe (z t)) ?_⟩
 intro t
 simp only [Watch.oe,eq,map_add,map_smul,map_sum]
end Lane
end
section
open NumberField Encoder Real Spectrum
namespace Radio
variable {K:Type} [Field K][NumberField K][IsGalois ℚ K]
 {S:Scene}{p:Nat.Primes}{α:Type} [Finite α]
 (u:Radio K S p α)
variable {ϖ:𝓞 K}{soft:Bool}{m L:ℕ}{a g:ℝ}{b:Band}
 {d:Design K}{l:Layout L d}
def Chord (l:Layout L d) (ϖ:𝓞 K) (soft:Bool) (m:ℕ)
  (a:ℝ) (b:Band) (g:ℝ)
  (msg:α→d.M) (x:d.I→α→𝓞 K) (y z:α→𝓞 K):=
 Lane.Upshot l ϖ soft m a b g
  (fun v=>u.hear (v∘msg)) (fun i=>u.hear (x i)) (u.hear y) (u.hear z)
variable {u}{msg:α→d.M}{x:d.I→α→𝓞 K}{y z:α→𝓞 K}
lemma Chord.routed
   (h:u.Chord l ϖ soft m a b g msg x y z)
   (hs:Scale m L a):
   u.Routed soft m L a b b (exp (-g))
    (fun v:d.M→𝓞 K=>v∘msg) d.band x y:=
 ⟨hs,(exp_pos _).le,fun _ o base sensor=>
   Lane.Upshot.track h o ⟨base,fun _ supply s near=>
    (Routed.routing (hs.pos.trans_le hs.lower) o.pos s.pos near supply).elim
     (sensor _ s)⟩⟩
lemma Chord.tie
  (h:u.Chord l ϖ soft m a b g msg x y z)
  (c:u.R.Hue) (tie:∀ i,u.Frozen c (x i-d.goal i∘msg)):
  u.Frozen c (y-z):=
 (u.like ..).mp (Lane.Upshot.specialize h c (fun i=>(u.like ..).mpr (tie i)))
variable {u:Radio K S two α}{r:ℕ}
lemma Decoder.resolve (dec:u.Decoder ϖ r)
  (k:ℕ) (f:Fin L→α→𝓞 K) (boost:α→𝓞 K)
  (lift:∀ j a b,(2:𝓞 K)^k∣ f j a-f j b→f j a= f j b)
  (z:Fin L→u.R.A)
  (pure:∀ j,Crown.Pure L (u.hear (f j)) (z j))
  (quiet:dec.hue.ink.On ((∑j,(ϖ:K)^j.val•z j)+(2^(k*L):K)•u.hear boost)):
  (∀j,u.Frozen dec.hue (f j))∧u.Frozen dec.hue boost:=by
 let g:= ∑j,(ϖ:K)^j.val•z j
 let t:=(2^(k*L):K)•u.hear boost
 have lg:dec.layers.Level 0 g:=
  Stage.Layers.Level.sum (fun j _=>
   (dec.decoding.power j.val ((pure j).level _ _ (dec.level_zero _))).lower (Nat.zero_le _))
 have lt:dec.layers.Level (L*(k*r)) t:=by
  rw [←mul_assoc,mul_comm L k]
  exact dec.level_two_pow (k*L) boost
 have paid:dec.layers.Level (L*(k*r)) g:=
  dec.decoding.transfer (Stage.Port.On.neg lt) lg (by
   rw [Stage.Hue.Like,sub_neg_eq_add];exact quiet)
 have hf j:u.Frozen dec.hue (f j):=
  (dec.frozen_quiet _).mpr (dec.quiet_of_digit k _
   (dec.decoding.recover pure (fun _=>dec.level_zero _) paid j) (lift j))
 have hg:dec.hue.ink.On g:=
  Stage.Port.On.sum (fun j _=>
   ((pure j).quiet _ ((u.frozen_oa ..).mp (hf j))).smul dec.hue.ideal.scalar _)
 change dec.hue.ink.On (g+t) at quiet
 have ht:dec.hue.ink.On t:=by simpa using quiet.sub hg
 refine ⟨hf,(u.frozen_oa ..).mpr ?_⟩
 have hb:=ht.smul dec.hue.ideal.scalar ((2:K)^(k*L))⁻¹
 dsimp only [t] at hb
 rwa [inv_smul_smul₀ (pow_ne_zero _ (by norm_num:(2:K)≠0))] at hb
lemma octave (c:Band) (h:2*c.a<c.b):
  ∃k:Band,k.Inside c∧2*k.a<k.b:=by
 obtain ⟨d,lo,hi⟩:=exists_between h
 obtain ⟨e,he,he'⟩:=exists_between (show c.a<d/2 by (first | positivity | nlinarith))
 have pos:=c.pos.trans he
 exact ⟨⟨e,d,pos,by (first | positivity | nlinarith)⟩,⟨he,hi⟩,show 2*e<d by (first | positivity | nlinarith)⟩
variable [PrismAPI] {A B C:ℝ}{table:Responses K}
lemma Chord.collapse (dec:u.Decoder ϖ r)
  (h:u.Chord l ϖ soft m a b g msg x y z)
  (valid:l.Valid ϖ soft m a b g A B C table)
  (v:FinEmb K two)
  (installed:∀ i∈d.pad,∃c:Band,2*c.a<c.b∧
    u.Tagged v c 1 (d.goal i∘msg))
  (tie:∀ i,u.Frozen dec.hue (x i-d.goal i∘msg))
  (gone:u.Frozen dec.hue z):
  u.Frozen dec.hue msg∧ ∀i,u.Frozen dec.hue (x i):=by
 have pad (i):u.Frozen dec.hue ((d.goal-d.center) i∘msg):=by
  by_cases hi:i∈d.pad
  · obtain ⟨c,big,hc⟩:=installed i hi
    obtain ⟨j,hj,big⟩:=octave c big
    rw [dec.frozen_quiet]
    refine dec.pad (d.center i∘msg) _ (fun s=>valid.divisible i hi (msg s))
     (fun s=>(valid.gap i (msg s)).imp_right And.right) v j big ?_
    rw [show d.center i∘msg+(d.goal-d.center) i∘msg=d.goal i∘msg by ext;simp]
    exact fun F=>(u.tagged_iff ..).mp hc F j hj
  · have e s:=(valid.gap i s).resolve_right (fun hh=>hi hh.1)
    exact fun _ _ _=>(e _).trans (e _).symm
 have cmp i:dec.hue.Like (u.hear (x i)) (u.hear (d.center i∘msg)):=
  ((u.like ..).mpr (tie i)).trans ((u.like ..).mpr (pad i))
 have hy:dec.hue.ink.On (u.hear y):=
  ((u.like ..).mpr (h.tie dec.hue tie)).ink ((u.frozen_oa ..).mp gone)
 obtain ⟨front,pure,agreement⟩:=Lane.Upshot.decode h dec.hue cmp
 obtain ⟨hp,hb⟩:=dec.resolve l.k (fun j=>l.p j∘msg) (l.r∘msg)
  (fun j s t=>valid.lift j (msg s) (msg t)) front pure (agreement.symm.ink hy)
 have hm:u.Frozen dec.hue msg:=fun _ _ blind=>
  valid.injective (Prod.ext (hb blind)
    (Prod.ext (funext (fun j=>hp j blind)) (funext (fun i=>pad i blind))))
 exact ⟨hm,fun i s t blind=>by simpa [hm blind] using tie i blind⟩
end Radio
end
end RankCircuits.Sharp
end OAI.NumberTheory
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical
open Filter Topology NumberField PF
structure Inner (K L:Type) [Field K] [Field L] where
 σ:K →+* L
 v:AbsoluteValue L ℝ
 k:ℝ
 mode:Mode σ v true k
namespace Inner
variable {S:Scene} {K L:Type} [Field K] [Field L]
variable (d:Inner K L)
def cold (σ:Arch K):Inner K ℂ:=⟨σ,trivAV ℂ,0,.cold σ⟩
def fin {p} (v:FinEmb K p):Inner K (Cp p):=
 ⟨v,NormedField.toAbsoluteValue _,1,.fin v 1 zero_lt_one⟩
lemma k_nn:0≤d.k:=by cases d with | mk _ _ _ h=>cases h<;> first | exact le_rfl | exact le_of_lt ‹_›
include d in
lemma algClosed:IsAlgClosed L:=by
 cases d with | mk _ _ _ h=>cases h<;> infer_instance
lemma ultra:IsNonarchimedean d.v:=by
 cases d with | mk _ _ _ h=>
 cases h
 · exact trivAV_ultra _
 · exact fun x y=>IsUltrametricDist.norm_add_le_max x y
lemma small (x:𝓞 K):d.v (d.σ x)≤1:=by
 cases d with | mk _ _ _ h=>
 cases h
 · rename_i σ
   by_cases h:σ x=0<;> simp [trivAV,h]
 · rename_i _ _ v _
   exact finEmb_norm_le_one v x
abbrev State (S:Scene):=PF.State S d.v true d.k
abbrev Rep (S:Scene):=PF.Rep S d.v true d.k
variable (i:d.State S)
lemma kt:0≤d.k/i.t:=div_nonneg d.k_nn (by positivity)
def w:=(QPrice.exists_target d.ultra (d.kt i)).choose
lemma w_spec:IsNonarchimedean (d.w i)∧
  ∀c,scaleBot (d.k/i.t) (logBot (d.v c))=logBot (d.w i c):=
 (QPrice.exists_target d.ultra (d.kt i)).choose_spec
def price:=i.price.toPrice (w_spec d i).1 (w_spec d i).2
lemma log_w (x:L):
   Real.log (d.w i x)=d.k*Real.log (d.v x)/i.t:=by
 by_cases hx:x=0
 · simp [hx]
 have h:=(d.w_spec i).2 x
 rw [logBot_of_ne_zero (by simpa),logBot_of_ne_zero (by simpa),scaleBot_coe,
   WithBot.coe_eq_coe] at h
 rw [←h]
 ring
lemma integral (x:𝓞 K):d.w i (d.σ x)≤1:=by
 rw [←logBot_le_logBot ((d.w i).nonneg _) zero_le_one, ←(d.w_spec i).2]
 simpa using scaleBot_mono (d.kt i) (logBot_mono (d.v.nonneg _) (d.small x))
abbrev market:=sectorMarket (d.price i)
lemma width {s:Finset S.Site} (hs:s.Nonempty):(d.market i).q.width s= i.price.width s:=
 sector_width _ hs
@[simp] lemma dist_market (p q:S.Site):(d.market i).q.dist p q= i.price.dist p q:=by
 unfold QPrice.dist
 exact d.width i (by simp)
end Inner
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end
